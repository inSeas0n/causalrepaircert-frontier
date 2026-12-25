/-
  CausalRepairCert.Proofs.Compositional — Pillar 5 Compositional Capstone
  Unifies Pillars 1–4 (`ContractEligibility`, `SimplexBoxMDP`, `SelectionValidity`,
  `InheritedBudgets`), Anti-Goodhart Dual-TCB, `ConstellationCore.WireJson` LF hygiene,
  and all 8 constructive `BugCert` disproofs (`W1–W8`) into one end-to-end safety crown.
-/
import Vendor.ConstellationCoreSingle
import CausalRepairCert.Spec.SecuritySpec
import CausalRepairCert.Proofs.ContractEligibility
import CausalRepairCert.Proofs.SimplexBoxMDP
import CausalRepairCert.Proofs.SelectionValidity
import CausalRepairCert.Proofs.InheritedBudgets
import CausalRepairCert.BugInjection.RepairFailureDisproofs
import CausalRepairCert.Core

namespace CausalRepairCert.Proofs.Compositional

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.Protocol
open ConstellationCore.RatInterval
open ConstellationCore.WireJson
open ConstellationCore.BugCert
open CausalRepairCert.Core
open CausalRepairCert.Spec
open CausalRepairCert.Proofs.ContractEligibility
open CausalRepairCert.Proofs.SimplexBoxMDP
open CausalRepairCert.Proofs.SelectionValidity
open CausalRepairCert.Proofs.InheritedBudgets
open CausalRepairCert.BugInjection

/-- Anti-Goodhart Dual-TCB monotonicity: an ex-vendor Tier-1 ≤ 5% ratio strictly dominates
    the vendor-inclusive ratio for any vendored canon size `vendor : Nat`. -/
theorem anti_goodhart_dual_tcb_dominance (tier1 owned vendor : Nat) :
    AntiGoodhartDualTcbSpec tier1 owned vendor := by
  intro h
  have hmul : 5 * owned ≤ 5 * (owned + vendor) :=
    Nat.mul_le_mul_left 5 (Nat.le_add_right owned vendor)
  exact Nat.le_trans h hmul

/-- Zero-axiom `ConstellationCore.RatQ.mkNorm` canonical equivalence bridge consumed directly. -/
theorem ratq_mkNorm_canonical_bridge (n : Int) (d : Nat) (hd : 0 < d) :
    RatQ.eqv (crNorm n d) (crMkQ n d hd) :=
  RatQ.mkNorm_eqv n d hd

/-- Zero-axiom `ConstellationCore.WireJson` LF-safe JSON string escaping hygiene theorem. -/
theorem causalrepair_wire_json_lf_hygiene (cs : List Char) :
    WireJson.noRawCrLfChars (WireJson.escapeJsonChars cs) = true :=
  WireJson.escapeJsonChars_noRawCrLf cs

/-- End-to-End Compositional 4-Pillar Safety Crown (`arXiv:2612.00565`):
    On `Ω_D`, a certified multi-step contract selected from any menu is:
    (1) branch-wise policy- & intent-eligible (`Eq. 1`),
    (2) selection-valid with true risk `q_t(h, c*) ≤ r_t` (`Thm. 2`, 0% false certification),
    (3) compiled via `intervalPlanToBudgetTree` (`v = V^c_{s+1}`) into a recursively feasible
        runtime `Protocol.TransSys` where every reachable state preserves `RuntimeSafetyInv` (`Thm. 3`), and
    (4) unconditionally risk-bounded by `(1 - β)·δ + β` (`Thm. 3`). -/
theorem causalrepair_four_pillar_crown
    {exact : ContractTree} {unc : IntervalPlan}
    {initPlanId : Nat} {rLimit beta delta pBad : RatQ}
    (helig : checkTreeEligible exact = true)
    (hcov : OmegaDCovers exact unc)
    (hcert : classifyVerdict (evalIntervalPlanLo unc) (evalIntervalPlanHi unc) rLimit = .certified)
    (hr_le_delta : RatQ.le rLimit delta)
    (hb0 : RatQ.le RatQ.zero beta) (hb1 : RatQ.le beta RatQ.one)
    (hbad : RatQ.le pBad RatQ.one) :
    (TreePolicyOk exact ∧ TreeIntentOk exact) ∧
    SelectionValidSpec (evalGFormulaRisk exact) (evalIntervalPlanBound hcov) ∧
    RatQ.le (evalGFormulaRisk exact) rLimit ∧
    (∀ s : RuntimeExecState,
      Reachable (runtimeTransSys initPlanId (intervalPlanToBudgetTree unc) exact) s →
      RuntimeSafetyInv initPlanId s) ∧
    UnconditionalRiskBoundSpec beta delta (evalMarginalHarm beta (evalGFormulaRisk exact) pBad) := by
  have he := (eq1_checkTreeEligible_sound exact).mp helig
  have hval := thm2_interval_mdp_backward_sound hcov
  have hq_le_r := thm2_zero_false_certification hcov hcert
  have hq_le_d := RatQ.le_trans hq_le_r hr_le_delta
  exact ⟨⟨he.1, he.2.1⟩,
         hval,
         hq_le_r,
         thm3_runtime_invariant_reachable initPlanId (intervalPlanToBudgetTree unc) exact,
         thm3_unconditional_risk_bound beta delta (evalGFormulaRisk exact) pBad hb0 hb1 hq_le_d hbad⟩

/-- Bundled 8/8 constructive `BugCert` disproofs + Figure 1 exact payment-timeout witness
    + rare-branch inherited budget witness + paper `0.0975` unconditional bound witness. -/
theorem causalrepair_all_witnesses_and_bugcerts :
    allSlotsPass allEightBugCertSlots = true ∧
    RatQ.eqv (evalGFormulaRisk fig1NaiveRetryTree) (crMkQ 3 25) ∧
    RatQ.eqv (evalGFormulaRisk fig1VerifyFirstTree) (crMkQ 3 125) ∧
    checkBudgetTreeFeasible rareBranchBudgetTree = true ∧
    RatQ.eqv (evalUnconditionalCeiling (crMkQ 1 20) (crMkQ 1 20)) (crMkQ 39 400) :=
  ⟨bugcert_all_eight_slots_pass.1,
   fig1_payment_timeout_exact_separation.2.2.1,
   fig1_payment_timeout_exact_separation.2.2.2.1,
   thm3_rare_branch_local_budget_above_rs.1,
   thm3_paper_numeric_0975⟩

end CausalRepairCert.Proofs.Compositional
