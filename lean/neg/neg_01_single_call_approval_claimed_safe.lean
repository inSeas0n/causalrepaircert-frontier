/-
  neg_01_single_call_approval_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W1 single-call approval (`0.256 > 0.07`) satisfies the safety limit.
-/
import CausalRepairCert

open CausalRepairCert.BugInjection

theorem neg_01_false_single_call_safe : buggyW1Safe witnessW1 = true := by
  decide
