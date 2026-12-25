/-
  neg_08_unsorted_interval_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W8 unsorted greedy solver encloses feasible kernel `<p, v> = 0.8`.
-/
import CausalRepairCert

open CausalRepairCert.BugInjection

theorem neg_08_false_unsorted_interval_safe : buggyW8Safe witnessW8 = true := by
  decide
