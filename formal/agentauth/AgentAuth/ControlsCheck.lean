import AgentAuth.Controls
/-! The controls again, this time evaluated by Lean's kernel instead of compiled code. -/

namespace AgentAuth.Controls

set_option maxRecDepth 100000

theorem cases_hold : ∀ r : IssuedBy, (cases r).all Case.ok = true := by intro r; cases r <;> decide +kernel
theorem contrasts_hold : ∀ r : IssuedBy, (contrasts r).all Contrast.ok = true := by intro r; cases r <;> decide +kernel
theorem receiptCases_hold : receiptCases.all Case.ok = true := by decide +kernel
theorem receiptContrasts_hold : receiptContrasts.all Contrast.ok = true := by decide +kernel

/-- Q1: the two readings differ on who may release a restricted agent's pause. -/
theorem readings_differ : ownOwnerReleases .receiver = false ∧ ownOwnerReleases .sender = true := by decide +kernel
/-- The opt-in hypothesis of F07 is needed. -/
theorem optIn_matters : ∀ r : IssuedBy, optInMatters r = (false, true) := by intro r; cases r <;> decide +kernel

end AgentAuth.Controls
