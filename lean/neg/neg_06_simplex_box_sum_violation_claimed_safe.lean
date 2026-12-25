/-
  neg_06_simplex_box_sum_violation_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W6 coordinate-only box check rejects infeasible `sum(lo) = 6/5 > 1`.
-/
import CausalRepairCert

open CausalRepairCert.BugInjection

theorem neg_06_false_simplex_box_sum_safe : buggyW6Safe witnessW6 = true := by
  decide
