/-
  neg_07_swapped_plan_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W7 permit gate without `planId` binding prevents plan swaps.
-/
import CausalRepairCert

open CausalRepairCert.BugInjection

theorem neg_07_false_swapped_plan_safe : buggyW7Safe witnessW7 = true := by
  decide
