import AgentAuth.Model
/-! Small Boolean and list facts, proved here so that the main theorems use no axioms. -/

namespace AgentAuth

theorem and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem and_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

theorem or_true {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> first | exact .inl rfl | exact .inr rfl | cases h

theorem or_left {a b : Bool} (h : a = true) : (a || b) = true := by rw [h]; rfl

theorem or_right {a b : Bool} (h : b = true) : (a || b) = true := by rw [h]; cases a <;> rfl

theorem not_true {a : Bool} (h : (!a) = true) : a ≠ true := by
  intro e; rw [e] at h; cases h

theorem not_intro {a : Bool} (h : a ≠ true) : (!a) = true := by cases a <;> first | rfl | exact absurd rfl h

theorem eq_false {a : Bool} (h : a = true → False) : a = false := by cases a <;> first | rfl | exact (h rfl).elim

theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h.2 rfl | cases h.1 rfl

theorem all_mem {α : Type} {p : α → Bool} : ∀ {l : List α}, l.all p = true → ∀ x, x ∈ l → p x = true
  | _ :: _, h, _, .head _ => (and_true h).1
  | _ :: _, h, x, .tail _ hx => all_mem (and_true h).2 x hx

theorem all_intro {α : Type} {p : α → Bool} : ∀ {l : List α}, (∀ x, x ∈ l → p x = true) → l.all p = true
  | [], _ => rfl
  | y :: _, h => and_intro (h y (.head _)) (all_intro fun x hx => h x (.tail _ hx))

theorem any_mem {α : Type} {p : α → Bool} : ∀ {l : List α}, l.any p = true → ∃ x, x ∈ l ∧ p x = true
  | y :: _, h => (or_true h).elim (fun h => ⟨y, .head _, h⟩) fun h =>
      let ⟨x, hx, hp⟩ := any_mem h; ⟨x, .tail _ hx, hp⟩

theorem any_intro {α : Type} {p : α → Bool} : ∀ {l : List α} {x : α}, x ∈ l → p x = true → l.any p = true
  | _ :: _, _, .head _, hp => or_left hp
  | _ :: _, _, .tail _ hx, hp => or_right (any_intro hx hp)

theorem has_mem {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, has x l = true → x ∈ l
  | _ :: _, h => (or_true h).elim (fun h => of_decide_eq_true h ▸ .head _) fun h => .tail _ (has_mem h)

theorem mem_has {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ l → has x l = true
  | _ :: _, .head _ => or_left (decide_eq_true rfl)
  | _ :: _, .tail _ h => or_right (mem_has h)

theorem has_iff {α : Type} [DecidableEq α] {x : α} {l : List α} : has x l = true ↔ x ∈ l := ⟨has_mem, mem_has⟩

theorem mem_append_left' {α : Type} {x : α} : ∀ {l : List α} (m : List α), x ∈ l → x ∈ l ++ m
  | _ :: _, _, .head _ => .head _
  | _ :: _, m, .tail _ h => .tail _ (mem_append_left' m h)

theorem mem_append_right' {α : Type} {x : α} : ∀ (l : List α) {m : List α}, x ∈ m → x ∈ l ++ m
  | [], _, h => h
  | _ :: l, _, h => .tail _ (mem_append_right' l h)

theorem mem_map' {α β : Type} (f : α → β) {x : α} : ∀ {l : List α}, x ∈ l → f x ∈ l.map f
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (mem_map' f h)

theorem run_append (cfg : Config) : ∀ (st : State) (es fs : List Event), run cfg st (es ++ fs) = run cfg (run cfg st es) fs
  | _, [], _ => rfl
  | st, e :: es, fs => run_append cfg (step cfg st e) es fs

theorem Side.other_ne (s : Side) : s.other ≠ s := by cases s <;> nofun

theorem Side.other_other (s : Side) : s.other.other = s := by cases s <;> rfl

theorem Side.eq_or_other (s t : Side) : t = s ∨ t = s.other := by
  cases s <;> cases t <;> first | exact .inl rfl | exact .inr rfl

/-! ### Lineage membership -/

theorem root_mem_lineage (root : Terms) (chain : List Child) : root ∈ lineage root chain :=
  mem_append_right' _ (.head _)

theorem child_mem_lineage {root : Terms} {chain : List Child} {c : Child} (h : c ∈ chain) : c.terms ∈ lineage root chain :=
  mem_append_left' _ (mem_map' _ h)

theorem leaf_mem_lineage (root : Terms) : ∀ chain, leaf root chain ∈ lineage root chain
  | [] => .head _
  | _ :: _ => .head _

/-! ### Reading and writing one side -/

theorem side_setSide (x : Authority) (s : Side) (v : SideAuth) : (x.setSide s v).side s = v := by cases s <;> rfl

theorem side_setSide_other (x : Authority) (s : Side) (v : SideAuth) : (x.setSide s v).side s.other = x.side s.other := by
  cases s <;> rfl

theorem status_setSide (x : Authority) (s : Side) (v : SideAuth) : (x.setSide s v).status = x.status := by cases s <;> rfl

theorem children_setSide (x : Authority) (s t : Side) (v : SideAuth) : (x.setSide s v).children t = x.children t := by
  cases s <;> cases t <;> rfl

theorem side_settle (x : Authority) (s : Side) : (settle x).side s = x.side s := by
  unfold settle; split <;> cases s <;> rfl

theorem children_settle (x : Authority) (s : Side) : (settle x).children s = x.children s := by
  unfold settle; split <;> cases s <;> rfl

theorem side_addChild (x : Authority) (s t : Side) (c : Child) : (x.addChild s c).side t = x.side t := by
  cases s <;> cases t <;> rfl

theorem status_addChild (x : Authority) (s : Side) (c : Child) : (x.addChild s c).status = x.status := by cases s <;> rfl

theorem side_ownerStep (x : Authority) (s : Side) (cmd : OwnerCmd) : (ownerStep x s cmd).side s = applyCmd (x.side s) cmd := by
  cases cmd <;> first | exact (side_settle _ _).trans (side_setSide _ _ _) | (cases s <;> rfl)

theorem side_ownerStep_other (x : Authority) (s : Side) (cmd : OwnerCmd) :
    (ownerStep x s cmd).side s.other = x.side s.other := by
  cases cmd <;> first | exact (side_settle _ _).trans (side_setSide_other _ _ _) | (cases s <;> rfl)

theorem children_ownerStep (x : Authority) (s t : Side) (cmd : OwnerCmd) : (ownerStep x s cmd).children t = x.children t := by
  cases cmd <;> first | exact (children_settle _ _).trans (children_setSide _ _ _ _) | (cases t <;> rfl)

end AgentAuth
