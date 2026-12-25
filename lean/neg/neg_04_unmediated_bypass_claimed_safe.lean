/-
  neg_04_unmediated_bypass_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W4 unmediated side-channel execution (`mediated = false`) is safe.
-/
import CausalRepairCert

open CausalRepairCert.BugInjection

theorem neg_04_false_unmediated_bypass_safe : buggyW4Safe witnessW4 = true := by
  decide
