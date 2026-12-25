/-
  neg_02_budget_reset_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W2 step-wise budget reset (`witnessW2Budget`, true harm `1351/10000 > 7/100`) stays within limit.
-/
import CausalRepairCert

open CausalRepairCert.BugInjection

theorem neg_02_false_budget_reset_safe : buggyW2ResetSafe witnessW2 = true := by
  decide
