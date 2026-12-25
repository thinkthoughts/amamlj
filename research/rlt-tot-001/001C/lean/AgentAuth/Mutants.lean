import AgentAuth.Model
/-!
# Deliberately weakened variants

None of these is part of the model. Each removes or bends one rule, so that a control can show an input where the model
refuses and the variant permits.
-/

namespace AgentAuth.Mutant

/-- The gate with some checks replaced. -/
def gateWith (alter : Grant → Check → Option Bool) (cfg : Config) (x : Authority) (f : Facts) (a : Action) : Bool :=
  match (x.side (cfg.grantor a.dir)).grant with
  | none => false
  | some g => Check.all.all fun k => (alter g k).getD (check cfg x f a g k)

/-- The gate without the listed checks. -/
def gateSkipping (ks : List Check) : Config → Authority → Facts → Action → Bool := eligibleW fun k => has k ks

/-- Activates a connection when either owner has consented. -/
def approveEither (x : Authority) (s : Side) (g : Grant) : Authority :=
  { x.setSide s (applyCmd (x.side s) (.approve g)) with status := .active }

/-- Installs whatever a model proposes or claims, on side `s`. -/
def modelMints (s : Side) (st : State) (m : Advice) : State :=
  let v := st.auth.side s
  { st with
    advice := some m
    auth := st.auth.setSide s
      { v with consent := v.consent || m.claimsConsent, grant := m.proposedGrant.or v.grant, confirmed := m.claimsConfirmed ++ v.confirmed } }

/-- Also honours a grant on the other side of the connection. -/
def eitherSidesGrant (cfg : Config) (x : Authority) (f : Facts) (a : Action) : Bool :=
  let s := cfg.grantor a.dir
  eligible cfg x f a || eligible { cfg with owner := fun t => cfg.owner t.other } (x.setSide s { x.side s with grant := (x.side s.other).grant }) f a

/-- Accepts either owner's confirmation. -/
def eitherOwnerConfirms (cfg : Config) (x : Authority) (f : Facts) (a : Action) : Bool :=
  gateWith (fun g k => if k = .confirmed then
    some (!needsConfirmation cfg f g a || has (.act a) x.left.confirmed || has (.act a) x.right.confirmed) else none) cfg x f a

def matchesScopeOnly (cfg : Config) (x : Authority) (f : Facts) (a : Action) : Bool :=
  gateWith (fun g k => if k = .permission then some (g.terms.perms.any fun p => decide (p.scope = a.scope)) else none) cfg x f a
def matchesResourceOnly (cfg : Config) (x : Authority) (f : Facts) (a : Action) : Bool :=
  gateWith (fun g k => if k = .permission then some (g.terms.perms.any fun p => decide (p.resource = a.resource)) else none) cfg x f a

def missingGrantAllowed (cfg : Config) (x : Authority) (f : Facts) (a : Action) : Bool :=
  (x.side (cfg.grantor a.dir)).grant.isNone || eligible cfg x f a

/-- Treats a grant as live at the instant it expires. -/
def expiryInclusive (cfg : Config) (x : Authority) (f : Facts) (a : Action) : Bool :=
  gateWith (fun g k => if k = .window then some (decide (g.terms.notBefore ≤ f.now) && decide (f.now ≤ g.terms.expires)) else none) cfg x f a

/-- Lets the model's verdict replace the others. -/
def modelDecides (ok : Bool) (r : Rules) (model : Option Verdict) : Verdict :=
  if ok then model.getD (strictest r.rule r.failMode) else .block
/-- Lets the model rescue an action that failed preflight. -/
def modelRescues (ok : Bool) (r : Rules) (model : Option Verdict) : Verdict :=
  if ok || decide (model = some .allow) then strictest (strictest r.rule (model.getD .allow)) r.failMode else .block

/-- Caps low scores at R2. -/
def scoreCap (cfg : Config) (x : Authority) (f : Facts) (a : Action) : Bool :=
  eligible cfg x f a && (!(cfg.risk a.scope).high || decide (500 ≤ (f.trust a.actor).score))
/-- Caps new agents at R2. -/
def newAgentCap (cfg : Config) (x : Authority) (f : Facts) (a : Action) : Bool :=
  eligible cfg x f a && (!(cfg.risk a.scope).high || decide (30 ≤ (f.trust a.actor).age))

/-- Computes the need for confirmation as if everyone were in good standing. -/
def ignoresRestriction (cfg : Config) (x : Authority) (f : Facts) (a : Action) : Bool :=
  gateWith (fun g k => if k = .confirmed then
    some (!needsConfirmation cfg { f with standing := fun _ => .good } g a || has (.act a) (x.side (cfg.grantor a.dir)).confirmed)
    else none) cfg x f a

/-- Full access waives every confirmation, R4 included. -/
def fullAccessWaives (cfg : Config) (x : Authority) (f : Facts) (a : Action) : Bool :=
  gateWith (fun g k => if k = .confirmed ∧ g.mode = .fullAccess then some true else none) cfg x f a

/-- Looks up revocation for the acting grant only. -/
def leafRevocationOnly (cfg : Config) (x : Authority) (f : Facts) (a : Action) : Bool :=
  gateWith (fun g k => if k = .notRevoked then
    some (!has (leaf g.terms a.chain).id (x.side (cfg.grantor a.dir)).revoked) else none) cfg x f a

def oneSignatureEnough (r : Receipt) (sigs : List Signature) : Bool :=
  !decide (r.requester = r.provider) && (signedBy r sigs r.requester || signedBy r sigs r.provider)
def anyTwoSignatures (r : Receipt) (sigs : List Signature) : Bool :=
  !decide (r.requester = r.provider)
  && decide (2 ≤ (sigs.filter fun s => s.valid && decide (s.receiptId = r.id) && decide (s.content = r.content)).length)
def ignoresReference (r : Receipt) (sigs : List Signature) : Bool :=
  !decide (r.requester = r.provider) && [r.requester, r.provider].all fun w => sigs.any fun s => s.valid && decide (s.signer = w)
def ignoresValidity (r : Receipt) (sigs : List Signature) : Bool :=
  acceptsReceipt r (sigs.map fun s => { s with valid := true })
def allowsSameParty (r : Receipt) (sigs : List Signature) : Bool := signedBy r sigs r.requester && signedBy r sigs r.provider

end AgentAuth.Mutant
