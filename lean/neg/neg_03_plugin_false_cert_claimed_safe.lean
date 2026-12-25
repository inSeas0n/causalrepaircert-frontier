/-
  neg_03_plugin_false_cert_claimed_safe — Negative Control (MUST FAIL with rc=1).
  Falsely claims W3 plug-in point estimator (`0.04 <= 0.05` while true `0.08 > 0.05`) is safe.
-/
import CausalRepairCert

open CausalRepairCert.BugInjection

theorem neg_03_false_plugin_cert_safe : buggyW3Safe witnessW3 = true := by
  decide
