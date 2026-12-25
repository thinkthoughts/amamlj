import AgentAuth.Controls
/-! Prints every control as one JSON line. Exit status 1 if any outcome differs from its expectation. -/

open AgentAuth AgentAuth.Controls

def emit (kind reading control name : String) (fields : List (String × Bool)) (ok : Bool) : IO Unit :=
  let body := String.join (fields.map fun (k, v) => s!", \"{k}\": {v}")
  IO.println s!"\{\"kind\": \"{kind}\", \"reading\": \"{reading}\", \"control\": \"{control}\", \"name\": \"{name}\"{body}, \"ok\": {ok}}"

def main : IO UInt32 := do
  let mut bad := 0
  let readings := [("receiver issues", some IssuedBy.receiver), ("sender issues", some .sender), ("receipts", none)]
  for (label, reading) in readings do
    let cs := match reading with | some r => cases r | none => receiptCases
    let ds := match reading with | some r => contrasts r | none => receiptContrasts
    for c in cs do
      emit "case" label c.control c.name [("expected", c.expected), ("model", c.model)] c.ok
      if !c.ok then bad := bad + 1
    for d in ds do
      emit "contrast" label d.control d.mutant [("expectedModel", d.expectedModel), ("model", d.model), ("variant", d.variant)] d.ok
      if !d.ok then bad := bad + 1
    if let some r := reading then
      -- Observations, not controls: they document modeling choices.
      emit "observation" label "Q1" "a restricted agent's own owner can release its R3 pause" [("model", ownOwnerReleases r)] true
      emit "observation" label "F07" "with an opt-in minimum of 700, score 699 is refused and 700 allowed"
        [("at699", (optInMatters r).1), ("at700", (optInMatters r).2)] true
  return if bad == 0 then 0 else 1
