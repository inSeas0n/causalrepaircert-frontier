/-
  neg_05_policy_branch_leak_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W5 root-only policy filter blocks forbidden timeout branches.
-/
import CausalRepairCert

open CausalRepairCert.BugInjection

theorem neg_05_false_policy_branch_leak_safe : buggyW5Safe witnessW5 = true := by
  decide
