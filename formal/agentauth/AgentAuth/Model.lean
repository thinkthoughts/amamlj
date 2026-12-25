/-!
# An abstract model of two-owner agent authorization

An independent model of a slice of the published AMAMLJ v0.4 specification. It is original work: section numbers in the
comments point to the pinned specification and no text is copied from it.

Everything here is executable. Signatures, stores, clocks and rule engines are *inputs* (`Facts`, `Rules`, the
`authentic` flags on events). The model says what follows from those inputs; whether a real system computes them
correctly is outside it. Times, amounts, depths and identifiers are unbounded natural numbers.
-/

namespace AgentAuth

/-- Executable list membership. Core's instance would bring in `propext`; `has_iff` in `Lemmas` ties this to `∈`. -/
def has {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: l => decide (x = y) || has x l

/-! ## Identifiers -/

structure OwnerId where n : Nat deriving DecidableEq, Repr
structure AgentId where n : Nat deriving DecidableEq, Repr
structure GrantId where n : Nat deriving DecidableEq, Repr
structure ScopeId where n : Nat deriving DecidableEq, Repr
structure ResourceId where n : Nat deriving DecidableEq, Repr

/-- The two parties to a connection. An action's direction is the side that sends it. -/
inductive Side | left | right deriving DecidableEq, Repr

def Side.other : Side → Side
  | .left => .right
  | .right => .left

/-! ## Ordered finite classes -/

/-- Risk classes (§5.1). -/
inductive Risk | r0 | r1 | r2 | r3 | r4 deriving DecidableEq, Repr

def Risk.high : Risk → Bool
  | .r3 | .r4 => true
  | _ => false

/-- Standing (§4.5). -/
inductive Standing | good | watch | restricted | suspended deriving DecidableEq, Repr

/-- Approval strictness on a grant, least strict first (§5.6). -/
inductive Approval | auto | askEach | deny deriving DecidableEq, Repr

def Approval.rank : Approval → Nat
  | .auto => 0 | .askEach => 1 | .deny => 2

/-- The issuing owner's approval mode (§5.4). -/
inductive Mode | askMe | auto | fullAccess deriving DecidableEq, Repr

/-- Runtime verdicts, least strict first (§6.6). -/
inductive Verdict | allow | allowTagged | sanitize | askOwner | quarantine | block deriving DecidableEq, Repr

def Verdict.rank : Verdict → Nat
  | .allow => 0 | .allowTagged => 1 | .sanitize => 2 | .askOwner => 3 | .quarantine => 4 | .block => 5

def strictest (x y : Verdict) : Verdict := if x.rank ≤ y.rank then y else x

/-! ## Grants and delegated grants -/

/-- One permission. Matching is exact; the published pattern language is not modeled. -/
structure Perm where
  scope : ScopeId
  resource : ResourceId
deriving DecidableEq, Repr

/-- What direct and delegated grants have in common (§5.3). -/
structure Terms where
  id : GrantId
  subject : AgentId
  audience : AgentId
  perms : List Perm
  budget : Nat
  notBefore : Nat
  expires : Nat
  approval : Approval
  /-- carries the scope that permits further delegation -/
  delegable : Bool
  depth : Nat
  maxDepth : Nat
deriving DecidableEq, Repr

/-- A grant issued directly by an owner. -/
structure Grant where
  terms : Terms
  issuer : OwnerId
  mode : Mode
deriving DecidableEq, Repr

/-- A grant delegated by an agent out of its own grant. -/
structure Child where
  terms : Terms
  parentId : GrantId
  delegator : AgentId
deriving DecidableEq, Repr

/-- A requested action. `chain` lists the delegated grants relied on, newest first; `[]` means the direct grant. -/
structure Action where
  id : Nat
  dir : Side
  actor : AgentId
  target : AgentId
  scope : ScopeId
  resource : ResourceId
  amount : Nat
  chain : List Child
deriving DecidableEq, Repr

/-- What an owner confirms one at a time: an exact action, or an exact delegation. -/
inductive Request
  | act (a : Action)
  | delegate (c : Child)
deriving DecidableEq, Repr

/-! ## Configuration, authority and state -/

/-- Which side's owner issues the grant for an action. The specification supports both readings (README, question 1), so
every theorem is proved for both. -/
inductive IssuedBy | receiver | sender deriving DecidableEq, Repr

structure Config where
  owner : Side → OwnerId
  agent : Side → AgentId
  risk : ScopeId → Risk
  issuedBy : IssuedBy
  /-- An owner's opt-in minimum score for the grants it issues. `none` is the default (§4.5). -/
  optIn : Side → Option Nat

/-- The side whose owner governs actions sent by `d`. -/
def Config.grantor (cfg : Config) (d : Side) : Side :=
  match cfg.issuedBy with
  | .receiver => d.other
  | .sender => d

inductive Status | pending | active | closed deriving DecidableEq, Repr

/-- The authority one owner has given. Only that owner may change it. -/
structure SideAuth where
  consent : Bool
  grant : Option Grant
  revoked : List GrantId
  confirmed : List Request
deriving DecidableEq, Repr

structure Authority where
  status : Status
  left : SideAuth
  right : SideAuth
  /-- delegated grants admitted under each side's grant -/
  leftChildren : List Child
  rightChildren : List Child
deriving DecidableEq, Repr

def Authority.side (x : Authority) : Side → SideAuth
  | .left => x.left
  | .right => x.right

def Authority.children (x : Authority) : Side → List Child
  | .left => x.leftChildren
  | .right => x.rightChildren

def Authority.setSide (x : Authority) (s : Side) (v : SideAuth) : Authority :=
  match s with
  | .left => { x with left := v }
  | .right => { x with right := v }

def Authority.addChild (x : Authority) (s : Side) (c : Child) : Authority :=
  match s with
  | .left => { x with leftChildren := c :: x.leftChildren }
  | .right => { x with rightChildren := c :: x.rightChildren }

/-- Untrusted model output. The last three fields let it ask for authority it must not get. -/
structure Advice where
  verdict : Verdict
  proposedGrant : Option Grant
  claimsConsent : Bool
  claimsConfirmed : List Request
deriving DecidableEq, Repr

structure State where
  auth : Authority
  /-- latest model output; read only by the runtime combiner -/
  advice : Option Advice
  /-- evaluated actions, newest first -/
  log : List (Action × Verdict)
deriving DecidableEq, Repr

def SideAuth.empty : SideAuth := ⟨false, none, [], []⟩
def State.init : State := ⟨⟨.pending, .empty, .empty, [], []⟩, none, []⟩

/-! ## External facts -/

structure Trust where
  score : Nat
  age : Nat
deriving DecidableEq, Repr

/-- Trusted inputs about one evaluation. The model does not establish any of them. -/
structure Facts where
  now : Nat
  /-- the request signature is valid, its key is live and it is not a replay -/
  requestSig : Bool
  grantSig : Grant → Bool
  childSig : Child → Bool
  /-- the revocation and nonce stores can be read -/
  storeUp : Bool
  /-- rate, size and account limits hold -/
  limitsOk : Bool
  /-- unspent budget of a grant -/
  remaining : GrantId → Nat
  standing : AgentId → Standing
  /-- advisory only -/
  trust : AgentId → Trust

structure Rules where
  rule : Verdict
  failMode : Verdict
deriving DecidableEq, Repr

/-! ## Delegation (§5.6) -/

inductive AttCheck
  | link | delegator | audience | delegable | perms | budget | start | expiry | depthStep | depthBound | maxDepth | approval
deriving DecidableEq, Repr

def AttCheck.all : List AttCheck :=
  [.link, .delegator, .audience, .delegable, .perms, .budget, .start, .expiry, .depthStep, .depthBound, .maxDepth, .approval]

def attCheck (p : Terms) (c : Child) : AttCheck → Bool
  | .link => decide (c.parentId = p.id)
  | .delegator => decide (c.delegator = p.subject)
  | .audience => decide (c.terms.audience = p.audience)
  | .delegable => p.delegable
  | .perms => c.terms.perms.all fun x => has x p.perms
  | .budget => decide (c.terms.budget ≤ p.budget)
  | .start => decide (p.notBefore ≤ c.terms.notBefore)
  | .expiry => decide (c.terms.expires ≤ p.expires)
  | .depthStep => decide (c.terms.depth = p.depth + 1)
  | .depthBound => decide (c.terms.depth ≤ p.maxDepth)
  | .maxDepth => decide (c.terms.maxDepth ≤ p.maxDepth)
  | .approval => decide (p.approval.rank ≤ c.terms.approval.rank)

/-- `skip` switches checks off, for the mutants. The model itself uses `attenuates`. -/
def attenuatesW (skip : AttCheck → Bool) (p : Terms) (c : Child) : Bool :=
  AttCheck.all.all fun k => skip k || attCheck p c k

def attenuates : Terms → Child → Bool := attenuatesW fun _ => false

/-- The grant that acts: the newest link, or the direct grant. -/
def leaf (root : Terms) : List Child → Terms
  | [] => root
  | c :: _ => c.terms

/-- Every link attenuates the one before it, back to the direct grant. -/
def chainAttenuates (root : Terms) : List Child → Bool
  | [] => true
  | c :: rest => attenuates (leaf root rest) c && chainAttenuates root rest

/-- Every grant relied on, the direct grant last. -/
def lineage (root : Terms) (chain : List Child) : List Terms := chain.map (·.terms) ++ [root]

/-! ## Deterministic eligibility (§6.2) -/

def inWindow (now : Nat) (t : Terms) : Bool := decide (t.notBefore ≤ now) && decide (now < t.expires)

/-- Does this action need the governing owner's own confirmation? R4 always does. A restricted agent anywhere in the
chain makes R3 need it too. Full access covers only grants the owner issued directly. -/
def needsConfirmation (cfg : Config) (f : Facts) (g : Grant) (a : Action) : Bool :=
  decide (cfg.risk a.scope = .r4)
  || (lineage g.terms a.chain).any (fun t => decide (t.approval = .askEach))
  || ((cfg.risk a.scope).high && (lineage g.terms a.chain).any (fun t => decide (f.standing t.subject = .restricted)))
  || ((cfg.risk a.scope).high && (decide (g.mode = .askMe) || (decide (g.mode = .fullAccess) && !a.chain.isEmpty)))

inductive Check
  | requestSig | store | limits | active | consentGrantor | consentOther | issuer | subject | audience | actor
  | permission | grantSig | childSigs | window | notRevoked | admitted | chain | budget | notDenied | standing | confirmed | optIn
deriving DecidableEq, Repr

def Check.all : List Check :=
  [.requestSig, .store, .limits, .active, .consentGrantor, .consentOther, .issuer, .subject, .audience, .actor,
   .permission, .grantSig, .childSigs, .window, .notRevoked, .admitted, .chain, .budget, .notDenied, .standing, .confirmed, .optIn]

def check (cfg : Config) (x : Authority) (f : Facts) (a : Action) (g : Grant) : Check → Bool
  | .requestSig => f.requestSig
  | .store => f.storeUp
  | .limits => f.limitsOk
  | .active => decide (x.status = .active)
  | .consentGrantor => (x.side (cfg.grantor a.dir)).consent
  | .consentOther => (x.side (cfg.grantor a.dir).other).consent
  | .issuer => decide (g.issuer = cfg.owner (cfg.grantor a.dir))
  | .subject => decide (g.terms.subject = cfg.agent a.dir)
  | .audience => decide (g.terms.audience = cfg.agent a.dir.other) && decide (a.target = g.terms.audience)
  | .actor => decide (a.actor = (leaf g.terms a.chain).subject)
  | .permission => (lineage g.terms a.chain).all fun t => has ⟨a.scope, a.resource⟩ t.perms
  | .grantSig => f.grantSig g
  | .childSigs => a.chain.all f.childSig
  | .window => (lineage g.terms a.chain).all (inWindow f.now)
  | .notRevoked => (lineage g.terms a.chain).all fun t => !has t.id (x.side (cfg.grantor a.dir)).revoked
  | .admitted => a.chain.all fun c => has c (x.children (cfg.grantor a.dir))
  | .chain => chainAttenuates g.terms a.chain
  | .budget => (lineage g.terms a.chain).all fun t => decide (a.amount ≤ t.budget) && decide (a.amount ≤ f.remaining t.id)
  | .notDenied => (lineage g.terms a.chain).all fun t => !decide (t.approval = .deny)
  | .standing => (lineage g.terms a.chain).all fun t => !decide (f.standing t.subject = .suspended)
  | .confirmed => !needsConfirmation cfg f g a || has (Request.act a) (x.side (cfg.grantor a.dir)).confirmed
  | .optIn => match cfg.optIn (cfg.grantor a.dir) with
    | none => true
    | some least => decide (least ≤ (f.trust a.actor).score)

/-- `skip` switches checks off, for the mutants. The model itself uses `eligible`. -/
def eligibleW (skip : Check → Bool) (cfg : Config) (x : Authority) (f : Facts) (a : Action) : Bool :=
  match (x.side (cfg.grantor a.dir)).grant with
  | none => false
  | some g => Check.all.all fun k => skip k || check cfg x f a g k

def eligible : Config → Authority → Facts → Action → Bool := eligibleW fun _ => false

/-! ## Runtime combiner (§6.6) -/

/-- An ineligible action is blocked. Otherwise the strictest of rules, model and fail-mode wins. -/
def combine (ok : Bool) (r : Rules) (model : Option Verdict) : Verdict :=
  if ok then strictest (strictest r.rule (model.getD .allow)) r.failMode else .block

def decideAction (cfg : Config) (st : State) (f : Facts) (r : Rules) (a : Action) : Verdict :=
  combine (eligible cfg st.auth f a) r (st.advice.map (·.verdict))

/-- Only a plain `allow` authorizes an action. A tagged or sanitized message does not. -/
def authorized (cfg : Config) (st : State) (f : Facts) (r : Rules) (a : Action) : Bool :=
  decide (decideAction cfg st f r a = .allow)

/-! ## Events -/

inductive OwnerCmd
  /-- consent to the connection and set one's own grant -/
  | approve (g : Grant)
  /-- replace one's own grant without consenting -/
  | setGrant (g : Grant)
  | revoke (id : GrantId)
  | confirm (r : Request)
  | disconnect
deriving DecidableEq, Repr

inductive Event
  /-- `signer` claims to act for `side`; `authentic` is the external signature verdict -/
  | owner (signer : OwnerId) (authentic : Bool) (side : Side) (cmd : OwnerCmd)
  /-- an agent delegates under `side`'s grant; `remaining` is the parent's unspent budget -/
  | delegate (authentic : Bool) (side : Side) (remaining : Nat) (c : Child)
  | model (m : Advice)
  | evaluate (f : Facts) (r : Rules) (a : Action)

def applyCmd (v : SideAuth) : OwnerCmd → SideAuth
  | .approve g => { v with consent := true, grant := some g }
  | .setGrant g => { v with grant := some g }
  | .revoke id => { v with revoked := id :: v.revoked }
  | .confirm r => { v with confirmed := r :: v.confirmed }
  | .disconnect => v

/-- A pending connection becomes active once both owners have consented. `closed` is final. -/
def settle (x : Authority) : Authority :=
  if x.status = .pending ∧ x.left.consent = true ∧ x.right.consent = true then { x with status := .active } else x

def ownerStep (x : Authority) (s : Side) (cmd : OwnerCmd) : Authority :=
  match cmd with
  | .disconnect => { x with status := .closed }
  | cmd => settle (x.setSide s (applyCmd (x.side s) cmd))

/-- The parent a delegation names: the direct grant or an admitted child. -/
def findParent (x : Authority) (s : Side) (id : GrantId) : Option Terms :=
  match (x.side s).grant with
  | none => none
  | some g => if g.terms.id = id then some g.terms else ((x.children s).find? fun c => decide (c.terms.id = id)).map (·.terms)

/-- Admission of a delegated grant. Delegating is itself an R4 scope, so the governing owner must confirm it. -/
def admits (x : Authority) (s : Side) (remaining : Nat) (c : Child) : Bool :=
  match findParent x s c.parentId with
  | none => false
  | some p =>
    decide (x.status = .active) && has (Request.delegate c) (x.side s).confirmed
    && !has p.id (x.side s).revoked && decide (c.terms.budget ≤ remaining) && attenuates p c

def step (cfg : Config) (st : State) : Event → State
  | .owner signer authentic s cmd =>
    if authentic = true ∧ signer = cfg.owner s then { st with auth := ownerStep st.auth s cmd } else st
  | .delegate authentic s remaining c =>
    if authentic = true ∧ admits st.auth s remaining c = true then { st with auth := st.auth.addChild s c } else st
  | .model m => { st with advice := some m }
  | .evaluate f r a => { st with log := (a, decideAction cfg st f r a) :: st.log }

def run (cfg : Config) (st : State) (es : List Event) : State := es.foldl (step cfg) st

/-! ## Two-party receipts (§4.1) -/

structure Receipt where
  id : Nat
  /-- reference to the receipt content that is signed -/
  content : Nat
  requester : AgentId
  provider : AgentId
  artifactDigest : Nat
deriving DecidableEq, Repr

/-- One signature, already checked by an external verifier. -/
structure Signature where
  signer : AgentId
  receiptId : Nat
  content : Nat
  valid : Bool
deriving DecidableEq, Repr

def signedBy (r : Receipt) (sigs : List Signature) (who : AgentId) : Bool :=
  sigs.any fun s => s.valid && decide (s.signer = who) && decide (s.receiptId = r.id) && decide (s.content = r.content)

def acceptsReceipt (r : Receipt) (sigs : List Signature) : Bool :=
  !decide (r.requester = r.provider) && signedBy r sigs r.requester && signedBy r sigs r.provider

/-- What a delivered artifact claims, and whether the claim is true. The task is to add two numbers. -/
structure SumTask where
  x : Nat
  y : Nat
deriving DecidableEq, Repr

/-- Stated without reference to receipts, signatures or digests. -/
def resultCorrect (t : SumTask) (artifact : Nat) : Prop := artifact = t.x + t.y

end AgentAuth
