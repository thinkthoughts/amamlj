import AgentAuth.Lemmas
/-!
Proposition-level specifications, and proofs that the executable decisions match them exactly.
-/

namespace AgentAuth

/-- What it means for `c` to attenuate its parent `p` (§5.6). -/
structure Attenuates (p : Terms) (c : Child) : Prop where
  link : c.parentId = p.id
  delegator : c.delegator = p.subject
  audience : c.terms.audience = p.audience
  delegable : p.delegable = true
  perms : ∀ x, x ∈ c.terms.perms → x ∈ p.perms
  budget : c.terms.budget ≤ p.budget
  start : p.notBefore ≤ c.terms.notBefore
  expiry : c.terms.expires ≤ p.expires
  depthStep : c.terms.depth = p.depth + 1
  depthBound : c.terms.depth ≤ p.maxDepth
  maxDepth : c.terms.maxDepth ≤ p.maxDepth
  approval : p.approval.rank ≤ c.terms.approval.rank

theorem AttCheck.mem_all (k : AttCheck) : k ∈ AttCheck.all := by
  cases k <;> repeat (first | exact .head _ | apply List.Mem.tail)

theorem attCheck_of (h : attenuates p c = true) (k : AttCheck) : attCheck p c k = true := all_mem h k k.mem_all

theorem attenuates_iff (p : Terms) (c : Child) : attenuates p c = true ↔ Attenuates p c where
  mp h := {
    link := of_decide_eq_true (attCheck_of h .link)
    delegator := of_decide_eq_true (attCheck_of h .delegator)
    audience := of_decide_eq_true (attCheck_of h .audience)
    delegable := attCheck_of h .delegable
    perms := fun x hx => has_mem (all_mem (attCheck_of h .perms) x hx)
    budget := of_decide_eq_true (attCheck_of h .budget)
    start := of_decide_eq_true (attCheck_of h .start)
    expiry := of_decide_eq_true (attCheck_of h .expiry)
    depthStep := of_decide_eq_true (attCheck_of h .depthStep)
    depthBound := of_decide_eq_true (attCheck_of h .depthBound)
    maxDepth := of_decide_eq_true (attCheck_of h .maxDepth)
    approval := of_decide_eq_true (attCheck_of h .approval) }
  mpr h := all_intro fun k _ => by
    cases k
    case link => exact decide_eq_true h.link
    case delegator => exact decide_eq_true h.delegator
    case audience => exact decide_eq_true h.audience
    case delegable => exact h.delegable
    case perms => exact all_intro fun x hx => mem_has (h.perms x hx)
    case budget => exact decide_eq_true h.budget
    case start => exact decide_eq_true h.start
    case expiry => exact decide_eq_true h.expiry
    case depthStep => exact decide_eq_true h.depthStep
    case depthBound => exact decide_eq_true h.depthBound
    case maxDepth => exact decide_eq_true h.maxDepth
    case approval => exact decide_eq_true h.approval

/-- When the governing owner must confirm this exact action. -/
def NeedsConfirmation (cfg : Config) (f : Facts) (g : Grant) (a : Action) : Prop :=
  cfg.risk a.scope = .r4
  ∨ (∃ t, t ∈ lineage g.terms a.chain ∧ t.approval = .askEach)
  ∨ ((cfg.risk a.scope).high = true ∧ ∃ t, t ∈ lineage g.terms a.chain ∧ f.standing t.subject = .restricted)
  ∨ ((cfg.risk a.scope).high = true ∧ (g.mode = .askMe ∨ (g.mode = .fullAccess ∧ a.chain ≠ [])))

theorem needsConfirmation_iff (cfg : Config) (f : Facts) (g : Grant) (a : Action) :
    needsConfirmation cfg f g a = true ↔ NeedsConfirmation cfg f g a where
  mp h := by
    rcases or_true h with h | h
    · rcases or_true h with h | h
      · rcases or_true h with h | h
        · exact .inl (of_decide_eq_true h)
        · have ⟨t, ht, h⟩ := any_mem h
          exact .inr (.inl ⟨t, ht, of_decide_eq_true h⟩)
      · have ⟨hr, h⟩ := and_true h
        have ⟨t, ht, h⟩ := any_mem h
        exact .inr (.inr (.inl ⟨hr, t, ht, of_decide_eq_true h⟩))
    · have ⟨hr, h⟩ := and_true h
      refine .inr (.inr (.inr ⟨hr, ?_⟩))
      rcases or_true h with h | h
      · exact .inl (of_decide_eq_true h)
      · have ⟨hm, hc⟩ := and_true h
        refine .inr ⟨of_decide_eq_true hm, fun e => ?_⟩
        rw [e] at hc; cases hc
  mpr h := by
    rcases h with h | ⟨t, ht, h⟩ | ⟨hr, t, ht, h⟩ | ⟨hr, h⟩
    · exact or_left (or_left (or_left (decide_eq_true h)))
    · exact or_left (or_left (or_right (any_intro ht (decide_eq_true h))))
    · exact or_left (or_right (and_intro hr (any_intro ht (decide_eq_true h))))
    · refine or_right (and_intro hr ?_)
      rcases h with h | ⟨h, hc⟩
      · exact or_left (decide_eq_true h)
      · refine or_right (and_intro (decide_eq_true h) ?_)
        cases e : a.chain with
        | nil => exact absurd e hc
        | cons _ _ => rfl

/-- Everything that must hold for grant `g` to permit action `a` (§§5, 6.2). -/
structure Permitted (cfg : Config) (x : Authority) (f : Facts) (a : Action) (g : Grant) : Prop where
  requestSig : f.requestSig = true
  store : f.storeUp = true
  limits : f.limitsOk = true
  active : x.status = .active
  consent : ∀ s, (x.side s).consent = true
  issuer : g.issuer = cfg.owner (cfg.grantor a.dir)
  subject : g.terms.subject = cfg.agent a.dir
  audience : g.terms.audience = cfg.agent a.dir.other
  target : a.target = g.terms.audience
  actor : a.actor = (leaf g.terms a.chain).subject
  permission : ∀ t, t ∈ lineage g.terms a.chain → ⟨a.scope, a.resource⟩ ∈ t.perms
  grantSig : f.grantSig g = true
  childSigs : ∀ c, c ∈ a.chain → f.childSig c = true
  window : ∀ t, t ∈ lineage g.terms a.chain → t.notBefore ≤ f.now ∧ f.now < t.expires
  notRevoked : ∀ t, t ∈ lineage g.terms a.chain → t.id ∉ (x.side (cfg.grantor a.dir)).revoked
  admitted : ∀ c, c ∈ a.chain → c ∈ x.children (cfg.grantor a.dir)
  chain : chainAttenuates g.terms a.chain = true
  budget : ∀ t, t ∈ lineage g.terms a.chain → a.amount ≤ t.budget ∧ a.amount ≤ f.remaining t.id
  notDenied : ∀ t, t ∈ lineage g.terms a.chain → t.approval ≠ .deny
  standing : ∀ t, t ∈ lineage g.terms a.chain → f.standing t.subject ≠ .suspended
  confirmed : NeedsConfirmation cfg f g a → .act a ∈ (x.side (cfg.grantor a.dir)).confirmed
  optIn : ∀ least, cfg.optIn (cfg.grantor a.dir) = some least → least ≤ (f.trust a.actor).score

theorem Check.mem_all (k : Check) : k ∈ Check.all := by
  cases k <;> repeat (first | exact .head _ | apply List.Mem.tail)

theorem eligible_checks {cfg : Config} {x : Authority} {f : Facts} {a : Action} (h : eligible cfg x f a = true) :
    ∃ g, (x.side (cfg.grantor a.dir)).grant = some g ∧ ∀ k, check cfg x f a g k = true := by
  unfold eligible eligibleW at h
  split at h
  · cases h
  · next g hg => exact ⟨g, hg, fun k => all_mem h k k.mem_all⟩

theorem permitted_of_checks {cfg : Config} {x : Authority} {f : Facts} {a : Action} {g : Grant}
    (h : ∀ k, check cfg x f a g k = true) : Permitted cfg x f a g where
  requestSig := h .requestSig
  store := h .store
  limits := h .limits
  active := of_decide_eq_true (h .active)
  consent s := by
    rcases Side.eq_or_other (cfg.grantor a.dir) s with e | e
    · rw [e]; exact h .consentGrantor
    · rw [e]; exact h .consentOther
  issuer := of_decide_eq_true (h .issuer)
  subject := of_decide_eq_true (h .subject)
  audience := of_decide_eq_true (and_true (h .audience)).1
  target := of_decide_eq_true (and_true (h .audience)).2
  actor := of_decide_eq_true (h .actor)
  permission t ht := has_mem (all_mem (h .permission) t ht)
  grantSig := h .grantSig
  childSigs c hc := all_mem (h .childSigs) c hc
  window t ht := have w := and_true (all_mem (h .window) t ht); ⟨of_decide_eq_true w.1, of_decide_eq_true w.2⟩
  notRevoked t ht hm := not_true (all_mem (h .notRevoked) t ht) (mem_has hm)
  admitted c hc := has_mem (all_mem (h .admitted) c hc)
  chain := h .chain
  budget t ht := have w := and_true (all_mem (h .budget) t ht); ⟨of_decide_eq_true w.1, of_decide_eq_true w.2⟩
  notDenied t ht e := not_true (all_mem (h .notDenied) t ht) (decide_eq_true e)
  standing t ht e := not_true (all_mem (h .standing) t ht) (decide_eq_true e)
  confirmed hn := (or_true (h .confirmed)).elim (fun h => absurd ((needsConfirmation_iff ..).2 hn) (not_true h)) has_mem
  optIn least e := by
    have h := h .optIn
    unfold check at h
    rw [e] at h
    exact of_decide_eq_true h

theorem checks_of_permitted {cfg : Config} {x : Authority} {f : Facts} {a : Action} {g : Grant}
    (h : Permitted cfg x f a g) (k : Check) : check cfg x f a g k = true := by
  cases k
  case requestSig => exact h.requestSig
  case store => exact h.store
  case limits => exact h.limits
  case active => exact decide_eq_true h.active
  case consentGrantor => exact h.consent _
  case consentOther => exact h.consent _
  case issuer => exact decide_eq_true h.issuer
  case subject => exact decide_eq_true h.subject
  case audience => exact and_intro (decide_eq_true h.audience) (decide_eq_true h.target)
  case actor => exact decide_eq_true h.actor
  case permission => exact all_intro fun t ht => mem_has (h.permission t ht)
  case grantSig => exact h.grantSig
  case childSigs => exact all_intro h.childSigs
  case window => exact all_intro fun t ht => and_intro (decide_eq_true (h.window t ht).1) (decide_eq_true (h.window t ht).2)
  case notRevoked => exact all_intro fun t ht => not_intro fun e => h.notRevoked t ht (has_mem e)
  case admitted => exact all_intro fun c hc => mem_has (h.admitted c hc)
  case chain => exact h.chain
  case budget => exact all_intro fun t ht => and_intro (decide_eq_true (h.budget t ht).1) (decide_eq_true (h.budget t ht).2)
  case notDenied => exact all_intro fun t ht => not_intro fun e => h.notDenied t ht (of_decide_eq_true e)
  case standing => exact all_intro fun t ht => not_intro fun e => h.standing t ht (of_decide_eq_true e)
  case confirmed =>
    show (!needsConfirmation cfg f g a || _) = true
    cases e : needsConfirmation cfg f g a
    · rfl
    · exact mem_has (h.confirmed ((needsConfirmation_iff ..).1 e))
  case optIn =>
    unfold check
    cases e : cfg.optIn (cfg.grantor a.dir) with
    | none => rfl
    | some least => exact decide_eq_true (h.optIn least e)

/-- The executable gate decides exactly the specification. -/
theorem eligible_iff (cfg : Config) (x : Authority) (f : Facts) (a : Action) :
    eligible cfg x f a = true ↔ ∃ g, (x.side (cfg.grantor a.dir)).grant = some g ∧ Permitted cfg x f a g where
  mp h := let ⟨g, hg, hk⟩ := eligible_checks h; ⟨g, hg, permitted_of_checks hk⟩
  mpr := fun ⟨g, hg, hp⟩ => by
    unfold eligible eligibleW
    rw [hg]
    exact all_intro fun k _ => checks_of_permitted hp k

/-- `authorized` is a plain `allow`, which needs eligibility and no stricter runtime verdict. -/
theorem authorized_iff (cfg : Config) (st : State) (f : Facts) (r : Rules) (a : Action) :
    authorized cfg st f r a = true ↔
      eligible cfg st.auth f a = true ∧ r.rule = .allow ∧ (st.advice.map (·.verdict)).getD .allow = .allow ∧ r.failMode = .allow := by
  unfold authorized decideAction combine
  cases eligible cfg st.auth f a <;> cases r.rule <;> cases (st.advice.map (·.verdict)).getD .allow <;> cases r.failMode <;> decide

end AgentAuth
