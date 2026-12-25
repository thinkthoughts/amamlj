import AgentAuth.Theorems

open AgentAuth

namespace IndependentReview

def cfg (issued : IssuedBy) : Config where
  owner := fun s => match s with | .left => ⟨101⟩ | .right => ⟨202⟩
  agent := fun s => match s with | .left => ⟨11⟩ | .right => ⟨22⟩
  risk := fun s => if s.n = 4 then .r4 else .r0
  issuedBy := issued
  optIn := fun _ => none

def terms (id : Nat) (subject audience : AgentId) : Terms where
  id := ⟨id⟩
  subject := subject
  audience := audience
  perms := [⟨⟨1⟩, ⟨9⟩⟩, ⟨⟨4⟩, ⟨9⟩⟩]
  budget := 12
  notBefore := 10
  expires := 100
  approval := .auto
  delegable := true
  depth := 0
  maxDepth := 3

def grantFor (c : Config) (s : Side) : Grant :=
  let dir := match c.issuedBy with | .sender => s | .receiver => s.other
  ⟨terms (match s with | .left => 301 | .right => 302) (c.agent dir) (c.agent dir.other), c.owner s, .auto⟩

def own (c : Config) (s : Side) (cmd : OwnerCmd) : Event :=
  .owner (c.owner s) true s cmd

def approve (c : Config) (s : Side) : Event := own c s (.approve (grantFor c s))
def active (c : Config) : State := run c State.init [approve c .left, approve c .right]
def one (c : Config) : State := run c State.init [approve c .left]

def facts : Facts where
  now := 20
  requestSig := true
  grantSig := fun _ => true
  childSig := fun _ => true
  storeUp := true
  limitsOk := true
  remaining := fun _ => 12
  standing := fun _ => .good
  trust := fun _ => ⟨99, 0⟩

def rules : Rules := ⟨.allow, .allow⟩

def low : Action where
  id := 501
  dir := .left
  actor := ⟨11⟩
  target := ⟨22⟩
  scope := ⟨1⟩
  resource := ⟨9⟩
  amount := 2
  chain := []

def high : Action := { low with scope := ⟨4⟩ }

def allow (c : Config) (s : State) (a : Action) : Bool :=
  authorized c s facts rules a

def advice (v : Verdict) (c : Config) : Advice :=
  ⟨v, some (grantFor c .left), true, [.act high]⟩

def c1 : Child where
  terms := { terms 401 ⟨31⟩ ⟨22⟩ with depth := 1, expires := 90, budget := 7 }
  parentId := ⟨301⟩
  delegator := ⟨11⟩

def c2 : Child where
  terms := { terms 402 ⟨41⟩ ⟨22⟩ with depth := 2, expires := 80, budget := 5, delegable := false }
  parentId := ⟨401⟩
  delegator := ⟨31⟩

def chained : Action := { low with actor := ⟨41⟩, chain := [c2, c1] }
def senderCfg := cfg .sender

def withChain : State :=
  run senderCfg (active senderCfg)
    [own senderCfg .left (.confirm (.delegate c1)), .delegate true .left 12 c1,
     own senderCfg .left (.confirm (.delegate c2)), .delegate true .left 7 c2]

def root := grantFor senderCfg .left
def newID : Grant := { root with terms := { root.terms with id := ⟨999⟩ } }
def sameID : Grant := { root with terms := { root.terms with expires := 101 } }

def receipt : Receipt := ⟨71, 72, ⟨11⟩, ⟨22⟩, 73⟩
def sigs : List Signature := [⟨⟨11⟩, 71, 72, true⟩, ⟨⟨22⟩, 71, 72, true⟩]

def shared : Config := { senderCfg with owner := fun _ => ⟨303⟩ }
def optCfg : Config := { senderCfg with optIn := fun _ => some 100 }

def checksFor (c : Config) (label : String) : List (String × Bool × Bool) :=
  let a := active c
  let g := c.grantor .left
  let confirmed := step c a (own c g (.confirm (.act high)))
  let wrong := step c a (own c g.other (.confirm (.act high)))
  let blocked := step c a (.model (advice .block c))
  [ (label ++ "/C01-one", allow c (one c) low, false),
    (label ++ "/C01-both", allow c a low, true),
    (label ++ "/C02-no-consent", allow c (run c (one c) [.model (advice .allow c), .model (advice .allow c)]) low, false),
    (label ++ "/C02-block", allow c blocked low, false),
    (label ++ "/C02-restore", allow c (step c blocked (.model (advice .allow c))) low, true),
    (label ++ "/C03-wrong-owner", allow c wrong high, false),
    (label ++ "/C03-right-owner", allow c confirmed high, true),
    (label ++ "/C03-other-action", allow c confirmed { high with id := 502 }, false),
    (label ++ "/C04-start", eligible c a.auth { facts with now := 10 } low, true),
    (label ++ "/C04-expiry", eligible c a.auth { facts with now := 100 } low, false),
    (label ++ "/C04-store", eligible c a.auth { facts with storeUp := false } low, false) ]

def checks : List (String × Bool × Bool) :=
  checksFor senderCfg "sender" ++ checksFor (cfg .receiver) "receiver" ++
  [ ("C05-chain", allow senderCfg withChain chained, true),
    ("C05-middle-revoked", allow senderCfg (step senderCfg withChain (own senderCfg .left (.revoke ⟨401⟩))) chained, false),
    ("C05-new-root-id", allow senderCfg (step senderCfg withChain (own senderCfg .left (.setGrant newID))) chained, false),
    ("C06-same-root-id", allow senderCfg (step senderCfg withChain (own senderCfg .left (.setGrant sameID))) chained, true),
    ("C07-opt-in-99", eligible optCfg (active optCfg).auth facts low, false),
    ("C07-opt-in-100", eligible optCfg (active optCfg).auth { facts with trust := fun _ => ⟨100, 0⟩ } low, true),
    ("C08-bilateral", acceptsReceipt receipt sigs, true),
    ("C08-reference-modified", acceptsReceipt { receipt with content := 74 } sigs, false),
    ("C08-unbound-digest", acceptsReceipt { receipt with artifactDigest := 74 } sigs, true),
    ("C09-shared-id-one", allow shared (one shared) low, false),
    ("C09-shared-id-both", allow shared (active shared) low, true) ]

#eval checks
#eval checks.length
example : checks.all (fun x => x.2.1 == x.2.2) = true := by decide +kernel

end IndependentReview
