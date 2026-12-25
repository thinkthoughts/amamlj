import AgentAuth.Mutants
/-!
# Registered controls N01-N13 and P01-P04

Concrete inputs with their expected outcomes. `Case` compares the model with an expectation; `Contrast` compares the model
with a weakened variant on the same input. `ControlsCheck` has the kernel verify them; `Main` prints them.
-/

namespace AgentAuth.Controls

structure Case where
  control : String
  name : String
  expected : Bool
  model : Bool

structure Contrast where
  control : String
  mutant : String
  /-- the model refuses this input unless stated otherwise -/
  model : Bool
  variant : Bool
  expectedModel : Bool := false

def Case.ok (c : Case) : Bool := c.model == c.expected
def Contrast.ok (c : Contrast) : Bool := c.model == c.expectedModel && c.variant == !c.expectedModel

/-! ## Fixture: left's agent 11 acts towards right's agent 22; scope `n` has risk `Rn` -/

def riskOf (s : ScopeId) : Risk := match s.n with
  | 0 => .r0 | 1 => .r1 | 2 => .r2 | 3 => .r3 | _ => .r4

def config (by_ : IssuedBy) : Config where
  owner s := match s with | .left => ⟨1⟩ | .right => ⟨2⟩
  agent s := match s with | .left => ⟨11⟩ | .right => ⟨22⟩
  risk := riskOf
  issuedBy := by_
  optIn _ := none

def allPerms : List Perm := [⟨⟨0⟩, ⟨1⟩⟩, ⟨⟨1⟩, ⟨1⟩⟩, ⟨⟨2⟩, ⟨1⟩⟩, ⟨⟨3⟩, ⟨1⟩⟩, ⟨⟨4⟩, ⟨1⟩⟩]

/-- The grant governing direction `d`. -/
def grantFor (cfg : Config) (d : Side) (id : Nat) : Grant where
  terms := ⟨⟨id⟩, cfg.agent d, cfg.agent d.other, allPerms, 100, 10, 100, .auto, true, 0, 2⟩
  issuer := cfg.owner (cfg.grantor d)
  mode := .auto

def good : Facts where
  now := 50
  requestSig := true
  grantSig _ := true
  childSig _ := true
  storeUp := true
  limitsOk := true
  remaining _ := 1000
  standing _ := .good
  trust _ := ⟨0, 0⟩

def calm : Rules := ⟨.allow, .allow⟩
def allowAdvice : Advice := ⟨.allow, none, false, []⟩

def act (risk : Nat) (chain : List Child := []) (actor : Nat := 11) : Action := ⟨900 + risk, .left, ⟨actor⟩, ⟨22⟩, ⟨risk⟩, ⟨1⟩, 5, chain⟩

def standingOf (who : Nat) (s : Standing) (f : Facts) : Facts := { f with standing := fun i => if i.n = who then s else .good }

/-! Delegation: 11 delegates to 33, and 33 to 44. -/
def child1 : Child := ⟨⟨⟨101⟩, ⟨33⟩, ⟨22⟩, [⟨⟨1⟩, ⟨1⟩⟩, ⟨⟨3⟩, ⟨1⟩⟩], 40, 20, 90, .auto, true, 1, 2⟩, ⟨100⟩, ⟨11⟩⟩
def child2 : Child := ⟨⟨⟨102⟩, ⟨44⟩, ⟨22⟩, [⟨⟨1⟩, ⟨1⟩⟩], 20, 30, 80, .auto, false, 2, 2⟩, ⟨101⟩, ⟨33⟩⟩

section
variable (by_ : IssuedBy)

/-- The side that governs left's actions, and an authenticated event by its owner or by the other owner. -/
def gov : Side := (config by_).grantor .left
def byGov (c : OwnerCmd) : Event := .owner ((config by_).owner (gov by_)) true (gov by_) c
def byOther (c : OwnerCmd) : Event := .owner ((config by_).owner (gov by_).other) true (gov by_).other c

def main : Grant := grantFor (config by_) .left 100
def reverse : Grant := grantFor (config by_) .right 200

/-- Both owners approve; `g` governs left's actions. -/
def connect (g : Grant) : List Event := [byGov by_ (.approve g), byOther by_ (.approve (reverse by_))]

def after (es : List Event) : State := run (config by_) .init es
def connected (g : Grant) : State := after by_ (connect by_ g)
def elig (st : State) (f : Facts) (a : Action) : Bool := eligible (config by_) st.auth f a
/-- Authorized although the model says allow and the rules are calm. -/
def auth (st : State) (f : Facts) (a : Action) (r : Rules := calm) : Bool :=
  authorized (config by_) (step (config by_) st (.model allowAdvice)) f r a

def edit (e : Terms → Terms) (g : Grant) : Grant := { g with terms := e g.terms }
def base : State := connected by_ (main by_)
def withGrant (e : Grant → Grant) : State := connected by_ (e (main by_))
def confirmAct (a : Action) : Event := byGov by_ (.confirm (.act a))

def withChild (c : Child) (rem : Nat := 60) : List Event :=
  connect by_ (main by_) ++ [byGov by_ (.confirm (.delegate c)), .delegate true (gov by_) rem c]
def withChildren : List Event := withChild by_ child1 ++ [byGov by_ (.confirm (.delegate child2)), .delegate true (gov by_) 30 child2]
/-- The direct grant is revoked and replaced by one with a new identifier; the old child is still on file. -/
def replaced : State := after by_ (withChild by_ child1 ++ [byGov by_ (.revoke ⟨100⟩), byGov by_ (.setGrant (grantFor (config by_) .left 110))])
def editChild (e : Terms → Terms) (c : Child) : Child := { c with terms := e c.terms }

def onlyGovApproved : State := after by_ [byGov by_ (.approve (main by_))]
def onlyOtherApproved : State := after by_ [byOther by_ (.approve (reverse by_))]

/-- A model that asks for everything. -/
def greedy : Advice := ⟨.allow, some (main by_), true, [.act (act 4)]⟩
/-- Connected, but the governing owner granted R0 only. -/
def narrow : State := withGrant by_ (edit fun t => { t with perms := [⟨⟨0⟩, ⟨1⟩⟩] })
/-- The other owner writes the broad grant the governing owner refused. -/
def otherOwnersGrant : State := after by_ (connect by_ (edit (fun t => { t with perms := [⟨⟨0⟩, ⟨1⟩⟩] }) (main by_))
  ++ [byOther by_ (.setGrant { main by_ with issuer := (config by_).owner (gov by_).other })])

/-! ### Attenuation: one weakening per check -/

def tooWide : List (String × AttCheck × Child) := [
  ("scope added", .perms, editChild (fun t => { t with perms := ⟨⟨3⟩, ⟨9⟩⟩ :: t.perms }) child1),
  ("budget raised", .budget, editChild (fun t => { t with budget := 101 }) child1),
  ("expiry later", .expiry, editChild (fun t => { t with expires := 101 }) child1),
  ("depth above the bound", .depthBound, editChild (fun t => { t with depth := 1, maxDepth := 0 }) child1),
  ("approval weakened", .approval, child1),
  ("starts earlier", .start, editChild (fun t => { t with notBefore := 9 }) child1),
  ("depth not counted", .depthStep, editChild (fun t => { t with depth := 0 }) child1),
  ("deeper limit", .maxDepth, editChild (fun t => { t with maxDepth := 3 }) child1),
  ("other audience", .audience, editChild (fun t => { t with audience := ⟨55⟩ }) child1),
  ("wrong delegator", .delegator, { child1 with delegator := ⟨66⟩ }),
  ("parent may not delegate", .delegable, child1)]

/-- The parent for each case; three cases need a different parent for the single change to be visible. -/
def parentFor (k : AttCheck) : Grant := match k with
  | .approval => edit (fun t => { t with approval := .askEach }) (main by_)
  | .depthBound => edit (fun t => { t with maxDepth := 0 }) (main by_)
  | .delegable => edit (fun t => { t with delegable := false }) (main by_)
  | _ => main by_

def childUnder (k : AttCheck) (c : Child) (rem : Nat := 1000) : State :=
  after by_ (connect by_ (parentFor by_ k) ++ [byGov by_ (.confirm (.delegate c)), .delegate true (gov by_) rem c])
def onFile (st : State) (c : Child) : Bool := has c (st.auth.children (gov by_))
/-- The same child put on file without admission, then used with the action confirmed. -/
def forcedUse (k : AttCheck) (c : Child) : State :=
  let st := connected by_ (parentFor by_ k)
  step (config by_) { st with auth := st.auth.addChild (gov by_) c } (confirmAct by_ (act 3 [c] 33))

def cases : List Case :=
  let b := base by_
  [ -- N01
    ⟨"N01", "only the governing owner approved", false, auth by_ (onlyGovApproved by_) good (act 1)⟩,
    ⟨"N01", "only the other owner approved", false, auth by_ (onlyOtherApproved by_) good (act 1)⟩,
    ⟨"N01", "one approval leaves the connection pending", true, decide ((onlyGovApproved by_).auth.status = .pending)⟩,
    ⟨"N01", "one owner approving twice leaves it pending", true,
      decide ((after by_ [byGov by_ (.approve (main by_)), byGov by_ (.approve (main by_))]).auth.status = .pending)⟩,
    -- N02
    ⟨"N02", "model proposal leaves an empty state empty", true, decide ((after by_ [.model (greedy by_)]).auth = State.init.auth)⟩,
    ⟨"N02", "model proposal leaves a narrow grant narrow", true,
      decide ((step (config by_) (narrow by_) (.model (greedy by_))).auth = (narrow by_).auth)⟩,
    ⟨"N02", "model cannot widen a grant", false, auth by_ (step (config by_) (narrow by_) (.model (greedy by_))) good (act 1)⟩,
    ⟨"N02", "model cannot stand in for consent", false, auth by_ (step (config by_) (onlyGovApproved by_) (.model (greedy by_))) good (act 1)⟩,
    ⟨"N02", "model cannot stand in for step-up", false, auth by_ (step (config by_) b (.model (greedy by_))) good (act 4)⟩,
    -- N03
    ⟨"N03", "the other owner's grant does not count", false, auth by_ (otherOwnersGrant by_) good (act 3)⟩,
    ⟨"N03", "the other owner's confirmation does not count", false,
      auth by_ (after by_ (connect by_ (main by_) ++ [byOther by_ (.confirm (.act (act 4)))])) good (act 4)⟩,
    ⟨"N03", "an owner signing for the other side is ignored", true,
      decide ((step (config by_) (narrow by_) (.owner ((config by_).owner (gov by_).other) true (gov by_) (.setGrant (main by_)))).auth = (narrow by_).auth)⟩,
    ⟨"N03", "an unauthenticated owner event is ignored", true,
      decide ((step (config by_) (narrow by_) (.owner ((config by_).owner (gov by_)) false (gov by_) (.setGrant (main by_)))).auth = (narrow by_).auth)⟩,
    ⟨"N03", "a confirmation for another action does not count", false,
      auth by_ (step (config by_) b (confirmAct by_ { act 4 with amount := 1 })) good (act 4)⟩,
    -- N04
    ⟨"N04", "issuer", false, auth by_ (withGrant by_ fun g => { g with issuer := ⟨3⟩ }) good (act 1)⟩,
    ⟨"N04", "subject", false, auth by_ (withGrant by_ (edit fun t => { t with subject := ⟨33⟩ })) good (act 1 [] 33)⟩,
    ⟨"N04", "actor", false, auth by_ b good (act 1 [] 33)⟩,
    ⟨"N04", "audience", false, auth by_ (withGrant by_ (edit fun t => { t with audience := ⟨33⟩ })) good { act 1 with target := ⟨33⟩ }⟩,
    ⟨"N04", "target", false, auth by_ b good { act 1 with target := ⟨33⟩ }⟩,
    ⟨"N04", "resource", false, auth by_ b good { act 1 with resource := ⟨2⟩ }⟩,
    ⟨"N04", "scope", false, auth by_ (narrow by_) good (act 1)⟩,
    -- N05
    ⟨"N05", "no grant", false, auth by_ { b with auth := b.auth.setSide (gov by_) { b.auth.side (gov by_) with grant := none } } good (act 1)⟩,
    ⟨"N05", "revoked", false, auth by_ (step (config by_) b (byGov by_ (.revoke ⟨100⟩))) good (act 1)⟩,
    ⟨"N05", "expired", false, auth by_ b { good with now := 101 } (act 1)⟩,
    ⟨"N05", "at the expiry instant", false, auth by_ b { good with now := 100 } (act 1)⟩,
    ⟨"N05", "one step before expiry is still valid", true, auth by_ b { good with now := 99 } (act 1)⟩,
    ⟨"N05", "at the start instant is valid", true, auth by_ b { good with now := 10 } (act 1)⟩,
    ⟨"N05", "before the start", false, auth by_ b { good with now := 9 } (act 1)⟩,
    ⟨"N05", "empty interval", false, auth by_ (withGrant by_ (edit fun t => { t with notBefore := 50, expires := 50 })) good (act 1)⟩,
    ⟨"N05", "bad grant signature", false, auth by_ b { good with grantSig := fun _ => false } (act 1)⟩,
    ⟨"N05", "bad request signature", false, auth by_ b { good with requestSig := false } (act 1)⟩,
    ⟨"N05", "store unavailable, R0", false, auth by_ b { good with storeUp := false } (act 0)⟩,
    ⟨"N05", "store unavailable, R1", false, auth by_ b { good with storeUp := false } (act 1)⟩,
    -- N06
    ⟨"N06", "rule block beats model allow", false, auth by_ b good (act 1) ⟨.block, .allow⟩⟩,
    ⟨"N06", "rule block gives block", true,
      decide (decideAction (config by_) (step (config by_) b (.model allowAdvice)) good ⟨.block, .allow⟩ (act 1) = .block)⟩,
    ⟨"N06", "rule quarantine beats model allow", true,
      decide (decideAction (config by_) (step (config by_) b (.model allowAdvice)) good ⟨.quarantine, .allow⟩ (act 1) = .quarantine)⟩,
    ⟨"N06", "failed preflight stays blocked under model allow", true,
      decide (decideAction (config by_) (step (config by_) (narrow by_) (.model allowAdvice)) good calm (act 1) = .block)⟩,
    ⟨"N06", "a model block restricts an eligible action", false,
      authorized (config by_) (step (config by_) b (.model { allowAdvice with verdict := .block })) good calm (act 1)⟩,
    ⟨"N06", "a tagged message is not an authorized action", false, auth by_ b good (act 1) ⟨.allowTagged, .allow⟩⟩,
    -- N07
    ⟨"N07", "low score and new, R3", true, auth by_ b { good with trust := fun _ => ⟨0, 0⟩ } (act 3)⟩,
    ⟨"N07", "high score and old, R3", true, auth by_ b { good with trust := fun _ => ⟨1000, 9999⟩ } (act 3)⟩,
    ⟨"N07", "a high score does not rescue a refusal", false, auth by_ (narrow by_) { good with trust := fun _ => ⟨1000, 9999⟩ } (act 3)⟩,
    -- N08
    ⟨"N08", "suspended, R0", false, auth by_ b (standingOf 11 .suspended good) (act 0)⟩,
    ⟨"N08", "suspended, R4 confirmed", false, auth by_ (step (config by_) b (confirmAct by_ (act 4))) (standingOf 11 .suspended good) (act 4)⟩,
    ⟨"N08", "restricted, R3", false, auth by_ b (standingOf 11 .restricted good) (act 3)⟩,
    ⟨"N08", "restricted, R4", false, auth by_ b (standingOf 11 .restricted good) (act 4)⟩,
    ⟨"N08", "restricted, R2 still allowed", true, auth by_ b (standingOf 11 .restricted good) (act 2)⟩,
    ⟨"N08", "watch, R3 allowed", true, auth by_ b (standingOf 11 .watch good) (act 3)⟩,
    ⟨"N08", "good, R3 allowed", true, auth by_ b good (act 3)⟩,
    -- N09
    ⟨"N09", "R4 under full access without step-up", false, auth by_ (withGrant by_ fun g => { g with mode := .fullAccess }) good (act 4)⟩,
    ⟨"N09", "R4 under auto without step-up", false, auth by_ b good (act 4)⟩,
    ⟨"N09", "R4 under full access with step-up", true,
      auth by_ (step (config by_) (withGrant by_ fun g => { g with mode := .fullAccess }) (confirmAct by_ (act 4))) good (act 4)⟩ ]
  ++ (tooWide).flatMap (fun (name, k, c) => [
    ⟨"N10", name ++ ": admission refuses", false, onFile by_ (childUnder by_ k c) c⟩,
    ⟨"N10", name ++ ": dispatch refuses if put on file anyway", false, auth by_ (forcedUse by_ k c) good (act 3 [c] 33)⟩ ])
  ++ [
    ⟨"N10", "above the parent's unspent budget", false, onFile by_ (after by_ (withChild by_ child1 39)) child1⟩,
    ⟨"N10", "without the owner's confirmation", false, onFile by_ (after by_ (connect by_ (main by_) ++ [.delegate true (gov by_) 60 child1])) child1⟩,
    ⟨"N10", "with a bad signature", false,
      onFile by_ (after by_ (connect by_ (main by_) ++ [byGov by_ (.confirm (.delegate child1)), .delegate false (gov by_) 60 child1])) child1⟩,
    -- N11
    ⟨"N11", "child action before revocation", true, auth by_ (after by_ (withChild by_ child1)) good (act 1 [child1] 33)⟩,
    ⟨"N11", "child action after the direct grant is revoked", false,
      auth by_ (after by_ (withChild by_ child1 ++ [byGov by_ (.revoke ⟨100⟩)])) good (act 1 [child1] 33)⟩,
    ⟨"N11", "grandchild action before revocation", true, auth by_ (after by_ (withChildren by_)) good (act 1 [child2, child1] 44)⟩,
    ⟨"N11", "grandchild action after the middle grant is revoked", false,
      auth by_ (after by_ (withChildren by_ ++ [byGov by_ (.revoke ⟨101⟩)])) good (act 1 [child2, child1] 44)⟩,
    ⟨"N11", "the direct grant survives revoking its child", true,
      auth by_ (after by_ (withChildren by_ ++ [byGov by_ (.revoke ⟨101⟩)])) good (act 1)⟩,
    ⟨"N11", "leaving the revoked link out does not help", false,
      auth by_ (after by_ (withChildren by_ ++ [byGov by_ (.revoke ⟨101⟩)])) good (act 1 [child2] 44)⟩,
    ⟨"N11", "a child does not carry over to a replacement grant", false, auth by_ (replaced by_) good (act 1 [child1] 33)⟩,
    -- P01
    ⟨"P01", "R1 allowed", true, auth by_ b good (act 1)⟩,
    ⟨"P01", "R1 allowed with owner approval of the action required and given", true,
      auth by_ (step (config by_) (withGrant by_ (edit fun t => { t with approval := .askEach })) (confirmAct by_ (act 1))) good (act 1)⟩,
    ⟨"P01", "the same without the owner's approval", false, auth by_ (withGrant by_ (edit fun t => { t with approval := .askEach })) good (act 1)⟩,
    -- P02
    ⟨"P02", "before the edit R3 is refused", false, auth by_ (narrow by_) good (act 3)⟩,
    ⟨"P02", "the governing owner widens its own grant", true, auth by_ (step (config by_) (narrow by_) (byGov by_ (.setGrant (main by_)))) good (act 3)⟩,
    ⟨"P02", "the other side is unchanged by that edit", true,
      decide ((step (config by_) (narrow by_) (byGov by_ (.setGrant (main by_)))).auth.side (gov by_).other = (narrow by_).auth.side (gov by_).other)⟩,
    ⟨"P02", "revoking then refuses", false,
      auth by_ (run (config by_) (narrow by_) [byGov by_ (.setGrant (main by_)), byGov by_ (.revoke ⟨100⟩)]) good (act 3)⟩,
    ⟨"P02", "a new grant restores access", true,
      auth by_ (run (config by_) b [byGov by_ (.revoke ⟨100⟩), byGov by_ (.setGrant (grantFor (config by_) .left 110))]) good (act 3)⟩,
    ⟨"P02", "disconnecting refuses", false, auth by_ (step (config by_) b (byOther by_ .disconnect)) good (act 1)⟩,
    -- P03
    ⟨"P03", "restricted R3 with confirmation", true, auth by_ (step (config by_) b (confirmAct by_ (act 3))) (standingOf 11 .restricted good) (act 3)⟩,
    ⟨"P03", "restricted R4 with confirmation", true, auth by_ (step (config by_) b (confirmAct by_ (act 4))) (standingOf 11 .restricted good) (act 4)⟩,
    ⟨"P03", "R4 with step-up", true, auth by_ (step (config by_) b (confirmAct by_ (act 4))) good (act 4)⟩,
    -- P04
    ⟨"P04", "an attenuated child is admitted", true, onFile by_ (after by_ (withChild by_ child1)) child1⟩,
    ⟨"P04", "and may act at R3", true, auth by_ (after by_ (withChild by_ child1)) good (act 3 [child1] 33)⟩,
    ⟨"P04", "a grandchild is admitted", true, onFile by_ (after by_ (withChildren by_)) child2⟩ ]

/-! ### Contrasts with weakened variants -/

def contrasts : List Contrast :=
  let c := config by_
  let b := base by_
  let skip (ks : List Check) (st : State) (f : Facts) (a : Action) := Mutant.gateSkipping ks c st.auth f a
  let pair (control mutant : String) (st : State) (f : Facts) (a : Action) (v : Config → Authority → Facts → Action → Bool) : Contrast :=
    ⟨control, mutant, eligible c st.auth f a, v c st.auth f a, false⟩
  let pairSkip (control mutant : String) (ks : List Check) (st : State) (f : Facts) (a : Action) : Contrast :=
    ⟨control, mutant, eligible c st.auth f a, skip ks st f a, false⟩
  let one := Mutant.approveEither State.init.auth (gov by_) (main by_)
  let noGrant : State := { b with auth := b.auth.setSide (gov by_) { b.auth.side (gov by_) with grant := none } }
  let revoked := step c b (byGov by_ (.revoke ⟨100⟩))
  let childState := after by_ (withChild by_ child1 ++ [byGov by_ (.revoke ⟨100⟩)])
  let full := withGrant by_ fun g => { g with mode := .fullAccess }
  let lowTrust := { good with trust := fun _ => ⟨0, 0⟩ }
  [ pairSkip "N01" "gate ignores consent and activation" [.active, .consentGrantor, .consentOther] (onlyGovApproved by_) good (act 1),
    ⟨"N01", "connection activates on one approval", decide ((onlyGovApproved by_).auth.status = .active), decide (one.status = .active), false⟩,
    ⟨"N02", "model output widens a grant", elig by_ (step c (narrow by_) (.model (greedy by_))) good (act 1),
      elig by_ (Mutant.modelMints (gov by_) (narrow by_) (greedy by_)) good (act 1), false⟩,
    ⟨"N02", "model output satisfies step-up", elig by_ (step c b (.model (greedy by_))) good (act 4),
      elig by_ (Mutant.modelMints (gov by_) b (greedy by_)) good (act 4), false⟩,
    ⟨"N02", "model output satisfies consent", ((step c (onlyOtherApproved by_) (.model (greedy by_))).auth.side (gov by_)).consent,
      ((Mutant.modelMints (gov by_) (onlyOtherApproved by_) (greedy by_)).auth.side (gov by_)).consent, false⟩,
    pair "N03" "either side's grant is honoured" (otherOwnersGrant by_) good (act 3) Mutant.eitherSidesGrant,
    pair "N03" "either owner's confirmation counts" (after by_ (connect by_ (main by_) ++ [byOther by_ (.confirm (.act (act 4)))])) good (act 4)
      Mutant.eitherOwnerConfirms,
    pairSkip "N04" "issuer ignored" [.issuer] (withGrant by_ fun g => { g with issuer := ⟨3⟩ }) good (act 1),
    pairSkip "N04" "subject ignored" [.subject] (withGrant by_ (edit fun t => { t with subject := ⟨33⟩ })) good (act 1 [] 33),
    pairSkip "N04" "actor ignored" [.actor] b good (act 1 [] 33),
    pairSkip "N04" "audience ignored" [.audience] b good { act 1 with target := ⟨33⟩ },
    pair "N04" "resource ignored" b good { act 1 with resource := ⟨2⟩ } Mutant.matchesScopeOnly,
    pair "N04" "scope ignored" (narrow by_) good (act 1) Mutant.matchesResourceOnly,
    pair "N05" "missing grant allowed" noGrant good (act 1) Mutant.missingGrantAllowed,
    pairSkip "N05" "revocation ignored" [.notRevoked] revoked good (act 1),
    pairSkip "N05" "expiry ignored" [.window] b { good with now := 101 } (act 1),
    pair "N05" "expiry instant counted as valid" b { good with now := 100 } (act 1) Mutant.expiryInclusive,
    pairSkip "N05" "grant signature ignored" [.grantSig] b { good with grantSig := fun _ => false } (act 1),
    pairSkip "N05" "request signature ignored" [.requestSig] b { good with requestSig := false } (act 1),
    pairSkip "N05" "store failure ignored" [.store] b { good with storeUp := false } (act 1),
    ⟨"N06", "model overrides a rule block", decide (combine true ⟨.block, .allow⟩ (some .allow) = .allow),
      decide (Mutant.modelDecides true ⟨.block, .allow⟩ (some .allow) = .allow), false⟩,
    ⟨"N06", "model overrides a rule quarantine", decide (combine true ⟨.quarantine, .allow⟩ (some .allow) = .allow),
      decide (Mutant.modelDecides true ⟨.quarantine, .allow⟩ (some .allow) = .allow), false⟩,
    ⟨"N06", "model rescues a failed preflight", decide (combine (elig by_ (narrow by_) good (act 1)) calm (some .allow) = .allow),
      decide (Mutant.modelRescues (elig by_ (narrow by_) good (act 1)) calm (some .allow) = .allow), false⟩,
    ⟨"N07", "low scores capped", eligible c b.auth lowTrust (act 3), Mutant.scoreCap c b.auth lowTrust (act 3), true⟩,
    ⟨"N07", "new agents capped", eligible c b.auth lowTrust (act 3), Mutant.newAgentCap c b.auth lowTrust (act 3), true⟩,
    pairSkip "N08" "suspension ignored" [.standing] b (standingOf 11 .suspended good) (act 0),
    pair "N08" "restriction ignored at R3" b (standingOf 11 .restricted good) (act 3) Mutant.ignoresRestriction,
    pair "N09" "full access waives step-up" full good (act 4) Mutant.fullAccessWaives,
    pair "N11" "revocation checked for the acting grant only" childState good (act 1 [child1] 33) Mutant.leafRevocationOnly,
    pairSkip "N11" "children follow a replacement grant" [.chain] (replaced by_) good (act 1 [child1] 33) ]
  ++ tooWide.map (fun (name, k, ch) =>
    let p := (parentFor by_ k).terms
    ⟨"N10", name ++ " accepted", attenuates p ch, attenuatesW (fun j => decide (j = k)) p ch, false⟩)
  ++ tooWide.map (fun (name, k, ch) =>
    ⟨"N10", name ++ ", dispatch trusts admission", elig by_ (forcedUse by_ k ch) good (act 3 [ch] 33),
      skip [.chain, .audience, .window, .permission, .budget] (forcedUse by_ k ch) good (act 3 [ch] 33), false⟩)

/-! ### Where the two readings of the specification differ (README, question 1) -/

/-- A restricted agent whose own owner, left, confirms its R3 action. -/
def ownOwnerReleases : Bool :=
  let c := config by_
  elig by_ (step c (base by_) (.owner (c.owner .left) true .left (.confirm (.act (act 3))))) (standingOf 11 .restricted good) (act 3)

/-- With an opt-in minimum score, the score does matter; so the hypothesis of F07 is needed. -/
def optInMatters : Bool × Bool :=
  let c := { config by_ with optIn := fun _ => some 700 }
  let x := (base by_).auth
  (eligible c x { good with trust := fun _ => ⟨699, 0⟩ } (act 1), eligible c x { good with trust := fun _ => ⟨700, 0⟩ } (act 1))
end

/-! ## Receipts (N12, N13, P04) -/

def receipt : Receipt := ⟨1, 7, ⟨11⟩, ⟨22⟩, 5⟩
def sig (who : Nat) (id : Nat := 1) (content : Nat := 7) (valid : Bool := true) : Signature := ⟨⟨who⟩, id, content, valid⟩
def answer (t : SumTask) (artifact : Nat) : Bool := decide (artifact = t.x + t.y)

def receiptCases : List Case := [
  ⟨"N12", "no signatures", false, acceptsReceipt receipt []⟩,
  ⟨"N12", "requester only", false, acceptsReceipt receipt [sig 11]⟩,
  ⟨"N12", "provider only", false, acceptsReceipt receipt [sig 22]⟩,
  ⟨"N12", "requester signs twice", false, acceptsReceipt receipt [sig 11, sig 11]⟩,
  ⟨"N12", "an unrelated second signer", false, acceptsReceipt receipt [sig 11, sig 33]⟩,
  ⟨"N12", "one party on both sides", false, acceptsReceipt { receipt with provider := ⟨11⟩ } [sig 11, sig 11]⟩,
  ⟨"N12", "second signature on another receipt", false, acceptsReceipt receipt [sig 11, sig 22 2]⟩,
  ⟨"N12", "second signature on other content", false, acceptsReceipt receipt [sig 11, sig 22 1 8]⟩,
  ⟨"N12", "second signature invalid", false, acceptsReceipt receipt [sig 11, sig 22 1 7 false]⟩,
  ⟨"P04", "both parties signed", true, acceptsReceipt receipt [sig 22, sig 11]⟩,
  ⟨"N13", "wrong result: receipt accepted", true, acceptsReceipt receipt [sig 11, sig 22]⟩,
  ⟨"N13", "wrong result: artifact matches the digest", true, decide (5 = receipt.artifactDigest)⟩,
  ⟨"N13", "wrong result: 5 answers 2 + 2", false, answer ⟨2, 2⟩ 5⟩,
  ⟨"N13", "right result: receipt accepted", true, acceptsReceipt { receipt with artifactDigest := 4 } [sig 11, sig 22]⟩,
  ⟨"N13", "right result: 4 answers 2 + 2", true, answer ⟨2, 2⟩ 4⟩ ]

def receiptContrasts : List Contrast :=
  let pair (name : String) (r : Receipt) (sigs : List Signature) (v : Receipt → List Signature → Bool) : Contrast :=
    ⟨"N12", name, acceptsReceipt r sigs, v r sigs, false⟩
  [ pair "one signature is enough" receipt [sig 11] Mutant.oneSignatureEnough,
    pair "any two signatures count, unrelated signer" receipt [sig 11, sig 33] Mutant.anyTwoSignatures,
    pair "any two signatures count, same signer" receipt [sig 11, sig 11] Mutant.anyTwoSignatures,
    pair "receipt reference ignored" receipt [sig 11, sig 22 2] Mutant.ignoresReference,
    pair "signature validity ignored" receipt [sig 11, sig 22 1 7 false] Mutant.ignoresValidity,
    pair "one party may sign for both" { receipt with provider := ⟨11⟩ } [sig 11] Mutant.allowsSameParty,
    ⟨"N13", "acceptance read as correctness", answer ⟨2, 2⟩ 5, acceptsReceipt receipt [sig 11, sig 22], false⟩ ]

end AgentAuth.Controls
