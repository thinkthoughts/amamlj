import AgentAuth.Spec
/-!
# Obligations F01-F13

Each theorem holds for every configuration, so for both readings of who issues a grant. `run cfg .init es` is the state
after an arbitrary finite list of events, including events with bad signatures, wrong signers and arbitrary model output.
-/

namespace AgentAuth

variable {cfg : Config}

/-- An authenticated event by the owner of side `s`. -/
abbrev Event.byOwner (cfg : Config) (s : Side) (cmd : OwnerCmd) : Event := .owner (cfg.owner s) true s cmd

/-! ## How one event can change authority -/

theorem step_owner (st : State) (signer : OwnerId) (au : Bool) (s : Side) (cmd : OwnerCmd) :
    step cfg st (.owner signer au s cmd) =
      if au = true ∧ signer = cfg.owner s then { st with auth := ownerStep st.auth s cmd } else st := rfl

theorem step_delegate (st : State) (au : Bool) (s : Side) (rem : Nat) (c : Child) :
    step cfg st (.delegate au s rem c) =
      if au = true ∧ admits st.auth s rem c = true then { st with auth := st.auth.addChild s c } else st := rfl

theorem step_owner_cases (st : State) (signer : OwnerId) (au : Bool) (s : Side) (cmd : OwnerCmd) :
    ((au = true ∧ signer = cfg.owner s) ∧ step cfg st (.owner signer au s cmd) = { st with auth := ownerStep st.auth s cmd })
    ∨ (¬(au = true ∧ signer = cfg.owner s) ∧ step cfg st (.owner signer au s cmd) = st) :=
  if c : au = true ∧ signer = cfg.owner s then .inl ⟨c, (step_owner ..).trans (if_pos c)⟩ else .inr ⟨c, (step_owner ..).trans (if_neg c)⟩

theorem step_delegate_cases (st : State) (au : Bool) (s : Side) (rem : Nat) (c : Child) :
    ((au = true ∧ admits st.auth s rem c = true) ∧ step cfg st (.delegate au s rem c) = { st with auth := st.auth.addChild s c })
    ∨ (¬(au = true ∧ admits st.auth s rem c = true) ∧ step cfg st (.delegate au s rem c) = st) :=
  if w : au = true ∧ admits st.auth s rem c = true then .inl ⟨w, (step_delegate ..).trans (if_pos w)⟩ else .inr ⟨w, (step_delegate ..).trans (if_neg w)⟩

theorem step_side (st : State) (e : Event) (s : Side) :
    (step cfg st e).auth.side s = st.auth.side s
    ∨ ∃ cmd, e = .byOwner cfg s cmd ∧ (step cfg st e).auth.side s = applyCmd (st.auth.side s) cmd := by
  cases e with
  | model m => exact .inl rfl
  | evaluate f r a => exact .inl rfl
  | delegate au t rem c =>
    rcases step_delegate_cases (cfg := cfg) st au t rem c with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
    · exact .inl (side_addChild _ _ _ _)
    · exact .inl rfl
  | owner signer au t cmd =>
    rcases step_owner_cases (cfg := cfg) st signer au t cmd with ⟨h, e⟩ | ⟨_, e⟩ <;> rw [e]
    · clear e
      rcases Side.eq_or_other t s with e | e
      · subst e; obtain ⟨rfl, rfl⟩ := h
        exact .inr ⟨cmd, rfl, side_ownerStep _ _ _⟩
      · subst e; exact .inl (side_ownerStep_other _ _ _)
    · exact .inl rfl

theorem consent_origin (s : Side) : ∀ (es : List Event) (st : State), ((run cfg st es).auth.side s).consent = true →
    (st.auth.side s).consent = true ∨ ∃ g, Event.byOwner cfg s (.approve g) ∈ es
  | [], _, h => .inl h
  | e :: es, st, h => by
    rcases consent_origin s es (step cfg st e) h with h | ⟨g, h⟩
    · rcases step_side (cfg := cfg) st e s with h' | ⟨cmd, he, h'⟩
      · rw [h'] at h; exact .inl h
      · rw [h'] at h
        cases cmd with
        | approve g => exact .inr ⟨g, he ▸ .head _⟩
        | setGrant _ => exact .inl h
        | revoke _ => exact .inl h
        | confirm _ => exact .inl h
        | disconnect => exact .inl h
    · exact .inr ⟨g, .tail _ h⟩

theorem grant_origin (s : Side) (g : Grant) : ∀ (es : List Event) (st : State), ((run cfg st es).auth.side s).grant = some g →
    (st.auth.side s).grant = some g ∨ Event.byOwner cfg s (.approve g) ∈ es ∨ Event.byOwner cfg s (.setGrant g) ∈ es
  | [], _, h => .inl h
  | e :: es, st, h => by
    rcases grant_origin s g es (step cfg st e) h with h | h | h
    · rcases step_side (cfg := cfg) st e s with h' | ⟨cmd, he, h'⟩
      · rw [h'] at h; exact .inl h
      · rw [h'] at h
        cases cmd with
        | approve g' => cases h; exact .inr (.inl (he ▸ .head _))
        | setGrant g' => cases h; exact .inr (.inr (he ▸ .head _))
        | revoke _ => exact .inl h
        | confirm _ => exact .inl h
        | disconnect => exact .inl h
    · exact .inr (.inl (.tail _ h))
    · exact .inr (.inr (.tail _ h))

theorem confirm_origin (s : Side) (q : Request) : ∀ (es : List Event) (st : State), q ∈ ((run cfg st es).auth.side s).confirmed →
    q ∈ (st.auth.side s).confirmed ∨ Event.byOwner cfg s (.confirm q) ∈ es
  | [], _, h => .inl h
  | e :: es, st, h => by
    rcases confirm_origin s q es (step cfg st e) h with h | h
    · rcases step_side (cfg := cfg) st e s with h' | ⟨cmd, he, h'⟩
      · rw [h'] at h; exact .inl h
      · rw [h'] at h
        cases cmd with
        | approve _ => exact .inl h
        | setGrant _ => exact .inl h
        | revoke _ => exact .inl h
        | confirm q' =>
          cases h with
          | head => exact .inr (he ▸ .head _)
          | tail _ h => exact .inl h
        | disconnect => exact .inl h
    · exact .inr (.tail _ h)

theorem consent_kept (s : Side) (st : State) (e : Event) (h : (st.auth.side s).consent = true) :
    ((step cfg st e).auth.side s).consent = true := by
  rcases step_side (cfg := cfg) st e s with h' | ⟨cmd, _, h'⟩
  · rw [h']; exact h
  · rw [h']; cases cmd <;> first | rfl | exact h

theorem revoked_kept (s : Side) (id : GrantId) : ∀ (es : List Event) (st : State), id ∈ (st.auth.side s).revoked →
    id ∈ ((run cfg st es).auth.side s).revoked
  | [], _, h => h
  | e :: es, st, h => revoked_kept s id es (step cfg st e) (by
      rcases step_side (cfg := cfg) st e s with h' | ⟨cmd, _, h'⟩
      · rw [h']; exact h
      · rw [h']; cases cmd <;> first | exact .tail _ h | exact h)

/-! ## F01: activation needs both owners -/

theorem settle_active {x : Authority} (h : (settle x).status = .active) :
    x.status = .active ∨ ∀ s, (x.side s).consent = true := by
  unfold settle at h; split at h
  · next c => exact .inr fun s => by cases s; exact c.2.1; exact c.2.2
  · exact .inl h

theorem step_active {st : State} {e : Event} (h : (step cfg st e).auth.status = .active) :
    st.auth.status = .active ∨ ∀ s, ((step cfg st e).auth.side s).consent = true := by
  cases e with
  | model m => exact .inl h
  | evaluate f r a => exact .inl h
  | delegate au t rem c =>
    rw [step_delegate] at h ⊢; split at h
    · rw [status_addChild] at h; exact .inl h
    · exact .inl h
  | owner signer au t cmd =>
    rw [step_owner] at h ⊢; split at h
    · next c =>
      rw [if_pos c]
      cases cmd <;> first
        | cases h
        | (rcases settle_active h with h | h
           · rw [status_setSide] at h; exact .inl h
           · exact .inr fun s => (congrArg SideAuth.consent (side_settle _ s)).trans (h s))
    · exact .inl h

theorem active_consents : ∀ (es : List Event) (st : State),
    (st.auth.status = .active → ∀ s, (st.auth.side s).consent = true) →
    (run cfg st es).auth.status = .active → ∀ s, ((run cfg st es).auth.side s).consent = true
  | [], _, inv => inv
  | e :: es, st, inv => active_consents es (step cfg st e) fun h =>
      (step_active h).elim (fun h s => consent_kept s st e (inv h s)) id

/-- **F01.** After any events, an active connection means each owner sent an authenticated approval. -/
theorem F01_active_needs_both_owners (es : List Event) (h : (run cfg .init es).auth.status = .active) (s : Side) :
    ∃ g, Event.byOwner cfg s (.approve g) ∈ es := by
  have hc := active_consents es .init (fun h => by cases h) h s
  rcases consent_origin s es .init hc with h | h
  · cases s <;> cases h
  · exact h

/-- **F01.** With either consent missing the gate refuses, in any state, reachable or not. -/
theorem F01_missing_consent_refused (x : Authority) (f : Facts) (a : Action) (s : Side) (h : (x.side s).consent = false) :
    eligible cfg x f a = false := eq_false fun he => by
  have ⟨_, _, p⟩ := (eligible_iff ..).1 he
  have := p.consent s; rw [h] at this; cases this

/-- **F01.** A connection that is not active authorizes nothing. -/
theorem F01_inactive_refused (x : Authority) (f : Facts) (a : Action) (h : x.status ≠ .active) :
    eligible cfg x f a = false := eq_false fun he => by
  have ⟨_, _, p⟩ := (eligible_iff ..).1 he
  exact h p.active

/-! ## F02: model output carries no authority -/

/-- **F02.** One model event leaves all authority-bearing state unchanged, whatever it proposes or claims. -/
theorem F02_model_event_keeps_authority (st : State) (m : Advice) : (step cfg st (.model m)).auth = st.auth := rfl

/-- **F02.** So does any finite sequence of them. -/
theorem F02_model_trace_keeps_authority : ∀ (es : List Event) (st : State), (∀ e, e ∈ es → ∃ m, e = .model m) →
    (run cfg st es).auth = st.auth
  | [], _, _ => rfl
  | e :: es, st, h => by
    obtain ⟨m, rfl⟩ := h e (.head _)
    exact F02_model_trace_keeps_authority es (step cfg st (.model m)) fun e he => h e (.tail _ he)

/-- **F02.** Model-only sequences make no further action eligible. -/
theorem F02_model_trace_keeps_eligibility (es : List Event) (st : State) (h : ∀ e, e ∈ es → ∃ m, e = .model m)
    (f : Facts) (a : Action) : eligible cfg (run cfg st es).auth f a = eligible cfg st.auth f a := by
  rw [F02_model_trace_keeps_authority es st h]

/-- **F02.** Whatever is authorized with model output present is authorized with the model's verdict removed. -/
theorem F02_model_only_narrows (st : State) (f : Facts) (r : Rules) (a : Action) (h : authorized cfg st f r a = true) :
    authorized cfg { st with advice := none } f r a = true :=
  have h := (authorized_iff ..).1 h
  (authorized_iff ..).2 ⟨h.1, h.2.1, rfl, h.2.2.2⟩

/-! ## F03: each owner governs one side -/

/-- **F03.** An owner event for side `s` leaves the other side's consent, grant, revocations and confirmations alone,
and leaves both sides' delegated grants alone. -/
theorem F03_owner_event_keeps_other_side (st : State) (signer : OwnerId) (au : Bool) (s : Side) (cmd : OwnerCmd) :
    (step cfg st (.owner signer au s cmd)).auth.side s.other = st.auth.side s.other
    ∧ ∀ t, (step cfg st (.owner signer au s cmd)).auth.children t = st.auth.children t := by
  rcases step_owner_cases (cfg := cfg) st signer au s cmd with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · exact ⟨side_ownerStep_other _ _ _, fun t => children_ownerStep _ _ _ _⟩
  · exact ⟨rfl, fun _ => rfl⟩

/-- **F03.** An event that is unauthenticated, or signed by anyone but that side's owner, changes nothing. -/
theorem F03_bad_owner_event_ignored (st : State) (signer : OwnerId) (au : Bool) (s : Side) (cmd : OwnerCmd)
    (h : au = false ∨ signer ≠ cfg.owner s) : step cfg st (.owner signer au s cmd) = st := by
  rw [step_owner]; split
  · next c => rcases h with h | h
              · rw [h] at c; cases c.1
              · exact absurd c.2 h
  · rfl

/-- **F03.** Over any events, a side changes only if its own owner sent an authenticated event. -/
theorem F03_side_changes_only_by_its_owner (s : Side) : ∀ (es : List Event) (st : State),
    (∀ cmd, Event.byOwner cfg s cmd ∉ es) → (run cfg st es).auth.side s = st.auth.side s
  | [], _, _ => rfl
  | e :: es, st, h => by
    refine (F03_side_changes_only_by_its_owner s es (step cfg st e) fun cmd hm => h cmd (.tail _ hm)).trans ?_
    rcases step_side (cfg := cfg) st e s with h' | ⟨cmd, he, _⟩
    · exact h'
    · exact absurd (he ▸ .head _) (h cmd)

/-- **F03.** Every eligible action rests on a grant that its governing owner set in an authenticated event. -/
theorem F03_grant_comes_from_governing_owner (es : List Event) (f : Facts) (a : Action)
    (h : eligible cfg (run cfg .init es).auth f a = true) :
    ∃ g, ((run cfg .init es).auth.side (cfg.grantor a.dir)).grant = some g
      ∧ (Event.byOwner cfg (cfg.grantor a.dir) (.approve g) ∈ es ∨ Event.byOwner cfg (cfg.grantor a.dir) (.setGrant g) ∈ es) := by
  have ⟨g, hg, _⟩ := (eligible_iff ..).1 h
  refine ⟨g, hg, ?_⟩
  rcases grant_origin _ g es .init hg with h | h
  · cases e : cfg.grantor a.dir <;> rw [e] at h <;> cases h
  · exact h

/-! ## F04: every binding must match -/

/-- **F04.** An authorized action matches its grant's issuer, subject, audience, scope and resource, and both owners consented.
With delegation, scope and resource are present in every grant of the chain. -/
theorem F04_authorized_is_bound (st : State) (f : Facts) (r : Rules) (a : Action) (h : authorized cfg st f r a = true) :
    ∃ g, (st.auth.side (cfg.grantor a.dir)).grant = some g
      ∧ g.issuer = cfg.owner (cfg.grantor a.dir)
      ∧ g.terms.subject = cfg.agent a.dir
      ∧ g.terms.audience = cfg.agent a.dir.other ∧ a.target = cfg.agent a.dir.other
      ∧ a.actor = (leaf g.terms a.chain).subject
      ∧ (∀ t, t ∈ lineage g.terms a.chain → ⟨a.scope, a.resource⟩ ∈ t.perms)
      ∧ ∀ s, (st.auth.side s).consent = true :=
  have ⟨g, hg, p⟩ := (eligible_iff ..).1 ((authorized_iff ..).1 h).1
  ⟨g, hg, p.issuer, p.subject, p.audience, p.target.trans p.audience, p.actor, p.permission, p.consent⟩

section Mismatch
variable {x : Authority} {f : Facts} {a : Action} {g : Grant} (hg : (x.side (cfg.grantor a.dir)).grant = some g)
include hg

/-- An action is eligible only through the grant on file. -/
theorem permitted_by (h : eligible cfg x f a = true) : Permitted cfg x f a g := by
  have ⟨g', hg', p⟩ := (eligible_iff ..).1 h
  rw [hg] at hg'; cases hg'; exact p

theorem F04_wrong_issuer (h : g.issuer ≠ cfg.owner (cfg.grantor a.dir)) : eligible cfg x f a = false :=
  eq_false fun e => h (permitted_by hg e).issuer
theorem F04_wrong_subject (h : g.terms.subject ≠ cfg.agent a.dir) : eligible cfg x f a = false :=
  eq_false fun e => h (permitted_by hg e).subject
theorem F04_wrong_actor (h : a.actor ≠ (leaf g.terms a.chain).subject) : eligible cfg x f a = false :=
  eq_false fun e => h (permitted_by hg e).actor
theorem F04_wrong_audience (h : g.terms.audience ≠ cfg.agent a.dir.other) : eligible cfg x f a = false :=
  eq_false fun e => h (permitted_by hg e).audience
theorem F04_wrong_target (h : a.target ≠ g.terms.audience) : eligible cfg x f a = false :=
  eq_false fun e => h (permitted_by hg e).target
theorem F04_wrong_scope (h : ∀ p, p ∈ g.terms.perms → p.scope ≠ a.scope) : eligible cfg x f a = false :=
  eq_false fun e => h _ ((permitted_by hg e).permission _ (root_mem_lineage _ _)) rfl
theorem F04_wrong_resource (h : ∀ p, p ∈ g.terms.perms → p.resource ≠ a.resource) : eligible cfg x f a = false :=
  eq_false fun e => h _ ((permitted_by hg e).permission _ (root_mem_lineage _ _)) rfl

/-! ## F05: each missing precondition blocks on its own -/

/-- **F05.** A revoked grant blocks, whether direct or anywhere in the chain. -/
theorem F05_revoked {t : Terms} (ht : t ∈ lineage g.terms a.chain) (h : t.id ∈ (x.side (cfg.grantor a.dir)).revoked) :
    eligible cfg x f a = false := eq_false fun e => (permitted_by hg e).notRevoked t ht h

/-- **F05.** A grant has expired once `now` reaches `expires`; equality counts as expired. -/
theorem F05_expired {t : Terms} (ht : t ∈ lineage g.terms a.chain) (h : t.expires ≤ f.now) : eligible cfg x f a = false :=
  eq_false fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ((permitted_by hg e).window t ht).2 h)
theorem F05_not_yet_valid {t : Terms} (ht : t ∈ lineage g.terms a.chain) (h : f.now < t.notBefore) : eligible cfg x f a = false :=
  eq_false fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h ((permitted_by hg e).window t ht).1)
theorem F05_bad_grant_signature (h : f.grantSig g = false) : eligible cfg x f a = false :=
  eq_false fun e => by have := (permitted_by hg e).grantSig; rw [h] at this; cases this

/-- The interval of any usable grant is positive, so no separate well-formedness check is needed. -/
theorem F05_usable_interval_positive (h : eligible cfg x f a = true) : g.terms.notBefore < g.terms.expires :=
  have w := (permitted_by hg h).window _ (root_mem_lineage _ _)
  Nat.lt_of_le_of_lt w.1 w.2
end Mismatch

theorem F05_no_grant {x : Authority} {f : Facts} {a : Action} (h : (x.side (cfg.grantor a.dir)).grant = none) :
    eligible cfg x f a = false := eq_false fun e => by
  have ⟨_, hg, _⟩ := (eligible_iff ..).1 e
  rw [h] at hg; cases hg
theorem F05_bad_request_signature {x : Authority} {f : Facts} {a : Action} (h : f.requestSig = false) :
    eligible cfg x f a = false := eq_false fun e => by
  have ⟨_, _, p⟩ := (eligible_iff ..).1 e
  have := p.requestSig; rw [h] at this; cases this
theorem F05_bad_child_signature {x : Authority} {f : Facts} {a : Action} {c : Child} (hc : c ∈ a.chain) (h : f.childSig c = false) :
    eligible cfg x f a = false := eq_false fun e => by
  have ⟨_, _, p⟩ := (eligible_iff ..).1 e
  have := p.childSigs c hc; rw [h] at this; cases this
theorem F05_store_unavailable {x : Authority} {f : Facts} {a : Action} (h : f.storeUp = false) :
    eligible cfg x f a = false := eq_false fun e => by
  have ⟨_, _, p⟩ := (eligible_iff ..).1 e
  have := p.store; rw [h] at this; cases this

/-! ## F06: failed preflight and strict rules are final -/

/-- **F05, F06.** If preflight fails, the decision is `block` for every rule, model and fail-mode output. -/
theorem F06_failed_preflight_blocks (st : State) (f : Facts) (r : Rules) (a : Action) (h : eligible cfg st.auth f a = false)
    (model : Option Advice) : decideAction cfg { st with advice := model } f r a = .block := by
  unfold decideAction combine; rw [h]; rfl

theorem strictest_ge_left (x y : Verdict) : x.rank ≤ (strictest x y).rank := by cases x <;> cases y <;> decide
theorem strictest_ge_right (x y : Verdict) : y.rank ≤ (strictest x y).rank := by cases x <;> cases y <;> decide

/-- **F06.** The decision is at least as strict as the rules, the model and the fail-mode. -/
theorem F06_decision_at_least_as_strict (st : State) (f : Facts) (r : Rules) (a : Action) :
    r.rule.rank ≤ (decideAction cfg st f r a).rank
    ∧ ((st.advice.map (·.verdict)).getD Verdict.allow).rank ≤ (decideAction cfg st f r a).rank
    ∧ r.failMode.rank ≤ (decideAction cfg st f r a).rank := by
  unfold decideAction combine
  split
  · exact ⟨Nat.le_trans (strictest_ge_left _ _) (strictest_ge_left _ _),
      Nat.le_trans (strictest_ge_right _ _) (strictest_ge_left _ _), strictest_ge_right _ _⟩
  · exact ⟨by cases r.rule <;> decide, by cases (st.advice.map (fun m : Advice => m.verdict)).getD .allow <;> decide, by cases r.failMode <;> decide⟩

/-- **F06.** No model output turns a rule's block into anything else. -/
theorem F06_rule_block_final (st : State) (f : Facts) (r : Rules) (a : Action) (h : r.rule = .block) :
    decideAction cfg st f r a = .block := by
  have := (F06_decision_at_least_as_strict (cfg := cfg) st f r a).1
  rw [h] at this
  revert this
  cases decideAction cfg st f r a <;> first | (intro _; rfl) | (intro h; exact absurd h (by decide))

/-- **F06.** A rule's quarantine stays a quarantine or becomes a block. -/
theorem F06_rule_quarantine_holds (st : State) (f : Facts) (r : Rules) (a : Action) (h : r.rule = .quarantine) :
    decideAction cfg st f r a = .quarantine ∨ decideAction cfg st f r a = .block := by
  have := (F06_decision_at_least_as_strict (cfg := cfg) st f r a).1
  rw [h] at this
  revert this
  cases decideAction cfg st f r a <;> first
    | (intro _; exact .inl rfl) | (intro _; exact .inr rfl) | (intro h; exact absurd h (by decide))

/-- **F06.** Nothing downstream broadens eligibility. -/
theorem F06_authorized_is_eligible (st : State) (f : Facts) (r : Rules) (a : Action) (h : authorized cfg st f r a = true) :
    eligible cfg st.auth f a = true := ((authorized_iff ..).1 h).1

/-! ## F07: score and age are advisory -/

/-- **F07.** With the governing owner's opt-in score rule off, replacing every score and age changes no decision. -/
theorem F07_trust_is_advisory (x : Authority) (f : Facts) (a : Action) (trust : AgentId → Trust)
    (h : cfg.optIn (cfg.grantor a.dir) = none) : eligible cfg x { f with trust := trust } a = eligible cfg x f a := by
  have key : ∀ t u : AgentId → Trust, eligible cfg x { f with trust := t } a = true → eligible cfg x { f with trust := u } a = true := by
    intro t u e
    have ⟨g, hg, p⟩ := (eligible_iff ..).1 e
    exact (eligible_iff ..).2 ⟨g, hg, { p with optIn := fun least e => by rw [h] at e; cases e }⟩
  exact bool_ext ⟨key trust f.trust, key f.trust trust⟩

/-- **F07.** Age never matters, even with an opt-in score rule. -/
theorem F07_age_never_matters (x : Authority) (f : Facts) (a : Action) (age : AgentId → Nat) :
    eligible cfg x { f with trust := fun i => ⟨(f.trust i).score, age i⟩ } a = eligible cfg x f a := by
  refine bool_ext ⟨fun e => ?_, fun e => ?_⟩ <;>
  · have ⟨g, hg, p⟩ := (eligible_iff ..).1 e
    exact (eligible_iff ..).2 ⟨g, hg, { p with }⟩

/-! ## F08: standing -/

/-- **F08.** A suspended agent authorizes nothing, whether it acts or appears anywhere in the chain. -/
theorem F08_suspended_refused {x : Authority} {f : Facts} {a : Action} {g : Grant} (hg : (x.side (cfg.grantor a.dir)).grant = some g)
    {t : Terms} (ht : t ∈ lineage g.terms a.chain) (h : f.standing t.subject = .suspended) : eligible cfg x f a = false :=
  eq_false fun e => (permitted_by hg e).standing t ht h

theorem F08_suspended_actor_refused {x : Authority} {f : Facts} {a : Action} (h : f.standing a.actor = .suspended) :
    eligible cfg x f a = false := eq_false fun e => by
  have ⟨g, _, p⟩ := (eligible_iff ..).1 e
  rw [p.actor] at h
  exact p.standing _ (leaf_mem_lineage _ _) h

/-- **F08.** A restricted agent's R3 or R4 action needs the governing owner's confirmation of that exact action. -/
theorem F08_restricted_needs_confirmation {x : Authority} {f : Facts} {a : Action} (h : f.standing a.actor = .restricted)
    (hr : (cfg.risk a.scope).high = true) (hc : .act a ∉ (x.side (cfg.grantor a.dir)).confirmed) : eligible cfg x f a = false :=
  eq_false fun e => by
    have ⟨g, _, p⟩ := (eligible_iff ..).1 e
    rw [p.actor] at h
    exact hc (p.confirmed (.inr (.inr (.inl ⟨hr, _, leaf_mem_lineage _ _, h⟩))))

/-- **F08.** `watch` behaves exactly like `good`: neither adds a cap at any risk class. -/
theorem F08_watch_equals_good (x : Authority) (f : Facts) (a : Action) (h : ∀ i, f.standing i = .good ∨ f.standing i = .watch) :
    eligible cfg x f a = eligible cfg x { f with standing := fun _ => .good } a := by
  refine bool_ext ⟨fun e => ?_, fun e => ?_⟩ <;> have ⟨g, hg, p⟩ := (eligible_iff ..).1 e
  · refine (eligible_iff ..).2 ⟨g, hg, { p with standing := fun _ _ => nofun, confirmed := fun n => p.confirmed ?_ }⟩
    rcases n with n | n | ⟨_, _, _, n⟩ | n
    · exact .inl n
    · exact .inr (.inl n)
    · cases n
    · exact .inr (.inr (.inr n))
  · refine (eligible_iff ..).2 ⟨g, hg, { p with standing := fun t _ s => ?_, confirmed := fun n => p.confirmed ?_ }⟩
    · rcases h t.subject with h | h <;> rw [h] at s <;> cases s
    · rcases n with n | n | ⟨_, t, _, n⟩ | n
      · exact .inl n
      · exact .inr (.inl n)
      · rcases h t.subject with h | h <;> rw [h] at n <;> cases n
      · exact .inr (.inr (.inr n))

/-! ## F09: R4 step-up -/

/-- **F09.** Without the governing owner's confirmation an R4 action is refused, whatever the approval mode. -/
theorem F09_r4_needs_step_up {x : Authority} {f : Facts} {a : Action} (hr : cfg.risk a.scope = .r4)
    (hc : .act a ∉ (x.side (cfg.grantor a.dir)).confirmed) : eligible cfg x f a = false :=
  eq_false fun e => have ⟨_, _, p⟩ := (eligible_iff ..).1 e; hc (p.confirmed (.inl hr))

/-- **F09.** Over any events, an eligible R4 action was confirmed by its governing owner in an authenticated event. No
model output, other owner or unauthenticated event can stand in for it. -/
theorem F09_step_up_comes_from_governing_owner (es : List Event) (f : Facts) (a : Action) (hr : cfg.risk a.scope = .r4)
    (h : eligible cfg (run cfg .init es).auth f a = true) :
    Event.byOwner cfg (cfg.grantor a.dir) (.confirm (.act a)) ∈ es := by
  have ⟨_, _, p⟩ := (eligible_iff ..).1 h
  rcases confirm_origin _ _ es .init (p.confirmed (.inl hr)) with h | h
  · cases e : cfg.grantor a.dir <;> rw [e] at h <;> cases h
  · exact h

/-! ## F10: delegation only narrows -/

/-- **F10.** Admission checks the child against the parent on file: every attenuation condition, the parent's unspent
budget, and the governing owner's confirmation of this exact delegation. -/
theorem F10_admission_attenuates {x : Authority} {s : Side} {rem : Nat} {c : Child} (h : admits x s rem c = true) :
    ∃ p, findParent x s c.parentId = some p ∧ Attenuates p c ∧ c.terms.budget ≤ rem
      ∧ p.id ∉ (x.side s).revoked ∧ .delegate c ∈ (x.side s).confirmed := by
  unfold admits at h
  split at h
  · cases h
  · next p hp =>
    have ⟨h, h5⟩ := and_true h
    have ⟨h, h4⟩ := and_true h
    have ⟨h, h3⟩ := and_true h
    have ⟨_, h2⟩ := and_true h
    exact ⟨p, hp, (attenuates_iff ..).1 h5, of_decide_eq_true h4, fun m => not_true h3 (mem_has m), has_mem h2⟩

/-- **F10.** Every delegated grant on file passed admission at an earlier point of the same trace. -/
theorem F10_children_were_admitted (s : Side) (c : Child) : ∀ (es : List Event) (st : State),
    c ∈ (run cfg st es).auth.children s →
    c ∈ st.auth.children s ∨ ∃ pre rem post, es = pre ++ Event.delegate true s rem c :: post
      ∧ admits (run cfg st pre).auth s rem c = true
  | [], _, h => .inl h
  | e :: es, st, h => by
    rcases F10_children_were_admitted s c es (step cfg st e) h with k | ⟨pre, rem, post, he, k⟩
    · clear h
      cases e with
      | model m => exact .inl k
      | evaluate f r a => exact .inl k
      | owner signer au t cmd => rw [(F03_owner_event_keeps_other_side ..).2 s] at k; exact .inl k
      | delegate au t rem c' =>
        rcases step_delegate_cases (cfg := cfg) st au t rem c' with ⟨w, e⟩ | ⟨_, e⟩ <;> rw [e] at k <;> clear e
        · obtain ⟨rfl, w⟩ := w
          cases s <;> cases t <;> first
            | exact .inl k
            | (cases k with
               | head => exact .inr ⟨[], rem, es, rfl, w⟩
               | tail _ k => exact .inl k)
        · exact .inl k
    · exact .inr ⟨e :: pre, rem, post, congrArg (e :: ·) he, k⟩

/-- What a chain of any length guarantees about its newest link, relative to the owner's direct grant. -/
structure Within (root t : Terms) (n : Nat) : Prop where
  perms : ∀ p, p ∈ t.perms → p ∈ root.perms
  budget : t.budget ≤ root.budget
  start : root.notBefore ≤ t.notBefore
  expiry : t.expires ≤ root.expires
  approval : root.approval.rank ≤ t.approval.rank
  depth : t.depth = root.depth + n
  maxDepth : t.maxDepth ≤ root.maxDepth

theorem chain_within (root : Terms) : ∀ chain, chainAttenuates root chain = true → Within root (leaf root chain) chain.length
  | [], _ => ⟨fun _ h => h, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, Nat.le_refl _⟩
  | _ :: rest, h =>
    have ⟨h1, h2⟩ := and_true h
    have a := (attenuates_iff ..).1 h1
    have w := chain_within root rest h2
    { perms := fun p hp => w.perms p (a.perms p hp)
      budget := Nat.le_trans a.budget w.budget
      start := Nat.le_trans w.start a.start
      expiry := Nat.le_trans a.expiry w.expiry
      approval := Nat.le_trans w.approval a.approval
      depth := a.depthStep.trans (congrArg (· + 1) w.depth)
      maxDepth := Nat.le_trans a.maxDepth w.maxDepth }

theorem chain_depth_bound (root : Terms) {c : Child} {rest : List Child} (h : chainAttenuates root (c :: rest) = true) :
    c.terms.depth ≤ root.maxDepth :=
  have ⟨h1, h2⟩ := and_true h
  Nat.le_trans ((attenuates_iff ..).1 h1).depthBound (chain_within root rest h2).maxDepth

/-- **F10.** At dispatch the whole chain is checked again. An eligible delegated action acts within the owner's direct
grant, for a chain of any finite length. -/
theorem F10_dispatch_within_direct_grant {x : Authority} {f : Facts} {a : Action} (h : eligible cfg x f a = true) :
    ∃ g, (x.side (cfg.grantor a.dir)).grant = some g ∧ Within g.terms (leaf g.terms a.chain) a.chain.length
      ∧ (∀ c, c ∈ a.chain → c ∈ x.children (cfg.grantor a.dir))
      ∧ (a.chain ≠ [] → (leaf g.terms a.chain).depth ≤ g.terms.maxDepth) := by
  have ⟨g, hg, p⟩ := (eligible_iff ..).1 h
  refine ⟨g, hg, chain_within _ _ p.chain, p.admitted, fun hn => ?_⟩
  cases e : a.chain with
  | nil => exact absurd e hn
  | cons _ _ => exact chain_depth_bound _ (e ▸ p.chain)

/-- **F10.** If any grant in the chain asks the owner each time, the action needs the owner's confirmation. -/
theorem F10_strictest_approval_applies {x : Authority} {f : Facts} {a : Action} {g : Grant}
    (hg : (x.side (cfg.grantor a.dir)).grant = some g) {t : Terms} (ht : t ∈ lineage g.terms a.chain) (h : t.approval = .askEach)
    (hc : .act a ∉ (x.side (cfg.grantor a.dir)).confirmed) : eligible cfg x f a = false :=
  eq_false fun e => hc ((permitted_by hg e).confirmed (.inr (.inl ⟨t, ht, h⟩)))

/-! ## F11: revoking an ancestor -/

/-- **F11.** Revoking any grant in the chain blocks the action. -/
theorem F11_revoked_ancestor_blocks {x : Authority} {f : Facts} {a : Action} {g : Grant}
    (hg : (x.side (cfg.grantor a.dir)).grant = some g) {t : Terms} (ht : t ∈ lineage g.terms a.chain)
    (h : t.id ∈ (x.side (cfg.grantor a.dir)).revoked) : eligible cfg x f a = false := F05_revoked hg ht h

/-- **F11.** After the governing owner revokes `id`, no later events make an action through that grant eligible again. -/
theorem F11_revocation_is_lasting (st : State) (a : Action) (id : GrantId) (es : List Event) (f : Facts) (g : Grant)
    (hg : ((run cfg (step cfg st (.byOwner cfg (cfg.grantor a.dir) (.revoke id))) es).auth.side (cfg.grantor a.dir)).grant = some g)
    {t : Terms} (ht : t ∈ lineage g.terms a.chain) (hid : t.id = id) :
    eligible cfg (run cfg (step cfg st (.byOwner cfg (cfg.grantor a.dir) (.revoke id))) es).auth f a = false := by
  subst hid
  refine F05_revoked hg ht (revoked_kept _ _ es _ ?_)
  rw [step_owner, if_pos ⟨rfl, rfl⟩]
  show t.id ∈ ((ownerStep st.auth (cfg.grantor a.dir) (.revoke t.id)).side (cfg.grantor a.dir)).revoked
  rw [side_ownerStep]
  exact .head _

/-! ## F12: receipts need both parties -/

/-- `who` validly signed this receipt's identifier and content. -/
def Signed (r : Receipt) (sigs : List Signature) (who : AgentId) : Prop :=
  ∃ s, s ∈ sigs ∧ s.valid = true ∧ s.signer = who ∧ s.receiptId = r.id ∧ s.content = r.content

theorem signedBy_iff (r : Receipt) (sigs : List Signature) (who : AgentId) : signedBy r sigs who = true ↔ Signed r sigs who where
  mp h :=
    have ⟨s, hs, h⟩ := any_mem h
    have ⟨h, h4⟩ := and_true h
    have ⟨h, h3⟩ := and_true h
    have ⟨h1, h2⟩ := and_true h
    ⟨s, hs, h1, of_decide_eq_true h2, of_decide_eq_true h3, of_decide_eq_true h4⟩
  mpr := fun ⟨_, hs, h1, h2, h3, h4⟩ =>
    any_intro hs (and_intro (and_intro (and_intro h1 (decide_eq_true h2)) (decide_eq_true h3)) (decide_eq_true h4))

/-- **F12.** A receipt is accepted exactly when its two parties differ and each validly signed that same receipt. -/
theorem F12_acceptance (r : Receipt) (sigs : List Signature) :
    acceptsReceipt r sigs = true ↔ r.requester ≠ r.provider ∧ Signed r sigs r.requester ∧ Signed r sigs r.provider where
  mp h :=
    have ⟨h, h3⟩ := and_true h
    have ⟨h1, h2⟩ := and_true h
    ⟨fun e => not_true h1 (decide_eq_true e), (signedBy_iff ..).1 h2, (signedBy_iff ..).1 h3⟩
  mpr := fun ⟨h1, h2, h3⟩ =>
    and_intro (and_intro (not_intro fun e => h1 (of_decide_eq_true e)) ((signedBy_iff ..).2 h2)) ((signedBy_iff ..).2 h3)

/-- **F12.** If either party lacks a valid signature on this exact receipt, it is refused. -/
theorem F12_missing_party_refused (r : Receipt) (sigs : List Signature)
    (h : ¬ Signed r sigs r.requester ∨ ¬ Signed r sigs r.provider) : acceptsReceipt r sigs = false :=
  eq_false fun e => have ⟨_, h1, h2⟩ := (F12_acceptance ..).1 e; h.elim (· h1) (· h2)

/-! ## F13: an accepted receipt says nothing about correctness -/

/-- **F13.** For every digest function, including collision-free ones, some accepted receipt has a matching delivered artifact
whose result is wrong. -/
theorem F13_accepted_but_wrong (digest : Nat → Nat) :
    ∃ (r : Receipt) (sigs : List Signature) (task : SumTask) (artifact : Nat),
      acceptsReceipt r sigs = true ∧ digest artifact = r.artifactDigest ∧ ¬ resultCorrect task artifact :=
  ⟨⟨1, 7, ⟨1⟩, ⟨2⟩, digest 5⟩, [⟨⟨1⟩, 1, 7, true⟩, ⟨⟨2⟩, 1, 7, true⟩], ⟨2, 2⟩, 5, rfl, rfl, by unfold resultCorrect; decide⟩

/-- **F13.** So acceptance with a matching digest does not imply correctness. -/
theorem F13_no_implication (digest : Nat → Nat) :
    ¬ ∀ (r : Receipt) (sigs : List Signature) (task : SumTask) (artifact : Nat),
      acceptsReceipt r sigs = true → digest artifact = r.artifactDigest → resultCorrect task artifact :=
  fun h => have ⟨r, sigs, t, x, h1, h2, h3⟩ := F13_accepted_but_wrong digest; h3 (h r sigs t x h1 h2)

/-! ## The pieces together -/

/-- A closed connection stays closed. -/
theorem closed_is_final : ∀ (es : List Event) (st : State), st.auth.status = .closed → (run cfg st es).auth.status = .closed
  | [], _, h => h
  | e :: es, st, h => closed_is_final es (step cfg st e) (by
      cases e with
      | model m => exact h
      | evaluate f r a => exact h
      | delegate au t rem c =>
        rw [step_delegate]; split
        · exact (status_addChild _ _ _).trans h
        · exact h
      | owner signer au t cmd =>
        rw [step_owner]; split
        · cases cmd <;> first
            | rfl
            | (show (settle _).status = .closed
               unfold settle
               split
               · next c => rw [status_setSide, h] at c; cases c.1
               · exact (status_setSide _ _ _).trans h)
        · exact h)

/-- Every `allow` ever logged was eligible at the moment it was logged. -/
theorem logged_allow_is_justified (a : Action) : ∀ (es : List Event) (st : State), (a, .allow) ∈ (run cfg st es).log →
    (a, .allow) ∈ st.log ∨ ∃ pre f r post, es = pre ++ Event.evaluate f r a :: post ∧ eligible cfg (run cfg st pre).auth f a = true
  | [], _, h => .inl h
  | e :: es, st, h => by
    rcases logged_allow_is_justified a es (step cfg st e) h with k | ⟨pre, f, r, post, he, k⟩
    · clear h
      cases e with
      | model m => exact .inl k
      | owner signer au t cmd => rw [step_owner] at k; split at k <;> exact .inl k
      | delegate au t rem c => rw [step_delegate] at k; split at k <;> exact .inl k
      | evaluate f r b =>
        have k : (a, Verdict.allow) ∈ (b, decideAction cfg st f r b) :: st.log := k
        generalize hv : decideAction cfg st f r b = v at k
        cases k with
        | head => exact .inr ⟨[], f, r, es, rfl, F06_authorized_is_eligible st f r a (decide_eq_true hv)⟩
        | tail _ k => exact .inl k
    · exact .inr ⟨e :: pre, f, r, post, congrArg (e :: ·) he, k⟩

/-- For any logged `allow`: beforehand, both owners approved, the governing owner set the grant in use, and an R4 action
was confirmed by that owner. -/
theorem end_to_end (es : List Event) (a : Action) (h : (a, .allow) ∈ (run cfg .init es).log) :
    ∃ pre f r post, es = pre ++ Event.evaluate f r a :: post
      ∧ (∀ s, ∃ g, Event.byOwner cfg s (.approve g) ∈ pre)
      ∧ (∃ g, ((run cfg .init pre).auth.side (cfg.grantor a.dir)).grant = some g
          ∧ (Event.byOwner cfg (cfg.grantor a.dir) (.approve g) ∈ pre ∨ Event.byOwner cfg (cfg.grantor a.dir) (.setGrant g) ∈ pre))
      ∧ (cfg.risk a.scope = .r4 → Event.byOwner cfg (cfg.grantor a.dir) (.confirm (.act a)) ∈ pre) := by
  rcases logged_allow_is_justified a es .init h with k | ⟨pre, f, r, post, he, k⟩
  · cases k
  · have ⟨_, _, p⟩ := (eligible_iff ..).1 k
    exact ⟨pre, f, r, post, he, F01_active_needs_both_owners pre p.active, F03_grant_comes_from_governing_owner pre f a k,
      fun hr => F09_step_up_comes_from_governing_owner pre f a hr k⟩

end AgentAuth
