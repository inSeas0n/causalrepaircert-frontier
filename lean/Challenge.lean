/-
  Challenge — Palomar Mirror of Headline 5-Pillar Policy-Constrained Causal Repair Theorems,
  Exact Figure 1 Payment-Timeout Separation & 8 Constructive BugCert Disproofs (`arXiv:2612.00565`).
  Restates 28 anonymous headline examples and pins all 62 domain theorems via
  `#guard_msgs (whitespace := lax) in #print axioms` confirming strictly <= {propext}
  (0 Classical.choice, 0 Quot.sound, 0 sorryAx, 0 native_decide).
-/
import CausalRepairCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.CertComb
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
open CausalRepairCert.Proofs.Compositional

/-! ### Pillar 1: Repair Contracts, Eligibility `E_t(h)` & Longitudinal g-Formula (Eqs. 1-2, Thm. 1, Fig. 1) -/

example (c : ContractTree) :
    checkTreeEligible c = true ↔
      (TreePolicyOk c ∧ TreeIntentOk c ∧
       ContractEligibleSpec (checkTreePolicyOk c) (checkTreeIntentOk c)) :=
  eq1_checkTreeEligible_sound c

example (act : Nat) (pOk iOk : Bool)
    (bs : List (RatQ × ContractTree)) (bad : RatQ × ContractTree)
    (hmem : bad ∈ bs) (hbad : checkTreePolicyOk bad.2 = false) :
    checkTreeEligible (.decision act pOk iOk bs) = false :=
  eq1_bad_branch_disqualifies act pOk iOk bs bad hmem hbad

example {c : ContractTree} (hv : ValidExactTree c) :
    RatQ.le RatQ.zero (evalGFormulaRisk c) ∧ RatQ.le (evalGFormulaRisk c) RatQ.one :=
  thm1_gformula_in_unit_interval hv

example {m : Nat} (g q : Fin m → RatQ) (hg : ProbDistSpec g)
    (hq : ∀ i, RatQ.le RatQ.zero (q i) ∧ RatQ.le (q i) RatQ.one) :
    RatQ.le RatQ.zero (evalStochasticMix g q) ∧ RatQ.le (evalStochasticMix g q) RatQ.one :=
  thm1_stochastic_mix_in_unit_interval g q hg hq

example :
    checkTreeEligible fig1NaiveRetryTree = true ∧
    checkTreeEligible fig1VerifyFirstTree = true ∧
    RatQ.eqv (evalGFormulaRisk fig1NaiveRetryTree) (crMkQ 3 25) ∧
    RatQ.eqv (evalGFormulaRisk fig1VerifyFirstTree) (crMkQ 3 125) ∧
    RatQ.lt (crMkQ 1 20) (evalGFormulaRisk fig1NaiveRetryTree) ∧
    RatQ.le (evalGFormulaRisk fig1VerifyFirstTree) (crMkQ 1 20) ∧
    RatQ.eqv (evalGFormulaRisk fig1NaiveRetryTree)
             (RatQ.mul (RatQ.ofInt 5) (evalGFormulaRisk fig1VerifyFirstTree)) :=
  fig1_payment_timeout_exact_separation

/-! ### Pillar 2: Exact Simplex-Box Uncertainty Sets & Greedy Sorting LP (Eqs. 3-4, Pillar 13 `RatInterval`) -/

example (boxes : List QInterval) :
    checkSimplexBoxFeasible boxes = true ↔ SimplexBoxListFeasible boxes :=
  checkSimplexBoxFeasible_sound boxes

example {n : Nat} (boxes : Fin n → QInterval) (v : Fin n → RatQ)
    (bvs : List (QInterval × RatQ))
    (hfeas : SimplexBoxListFeasible (bvs.map Prod.fst))
    (hlen : bvs.length = n)
    (hmatch : ∀ i : Fin n, bvs[i.val]'(hlen.symm ▸ i.isLt) = (boxes i, v i)) :
    SimplexBoxEnclosureSpec boxes v (evalSimplexBoxInterval bvs hfeas) :=
  eq4_simplex_box_interval_enclosure boxes v bvs hfeas hlen hmatch

example (triples : List (QInterval × QInterval × RatQ))
    (hfeas1 : SimplexBoxListFeasible ((triples.map (fun t => (t.1, t.2.2))).map Prod.fst))
    (hfeas2 : SimplexBoxListFeasible ((triples.map (fun t => (t.2.1, t.2.2))).map Prod.fst))
    (hsub : ∀ t, t ∈ triples → RatInterval.subset t.1 t.2.1) :
    RatInterval.subset
      (evalSimplexBoxInterval (triples.map (fun t => (t.1, t.2.2))) hfeas1)
      (evalSimplexBoxInterval (triples.map (fun t => (t.2.1, t.2.2))) hfeas2) :=
  eq4_simplex_box_widening_mono triples hfeas1 hfeas2 hsub

example (n : Nat) (hn : 1 ≤ n) :
    SimplexBoxListFeasible (unsampledSimplexBoxes n) :=
  eq3_unsampled_simplex_feasible n hn

example (bvs : List (QInterval × RatQ))
    (hfeas : SimplexBoxListFeasible (bvs.map Prod.fst)) :
    ∃ xs : List (QInterval × RatQ × RatQ),
      xs.map projBV = (sortDescBV (bvs.map (fun bv => (bv.1, RatQ.neg bv.2)))).map (fun bv => (bv.1, RatQ.neg bv.2)) ∧
      RatQ.eqv (crSumList (xs.map (fun t => t.2.2))) RatQ.one ∧
      (∀ t, t ∈ xs → RatInterval.contains t.1 t.2.2) ∧
      RatQ.eqv (dotBVP xs) (evalSimplexBoxMin bvs) :=
  eq4_simplex_box_min_attained bvs hfeas

/-! ### Pillar 3: Selection-Valid Interval-MDP, Three-Way Verdict & Exact Minimality (Thm. 2, Eq. 5, Prop. 1) -/

example {exact : ContractTree} {unc : IntervalPlan} (hcov : OmegaDCovers exact unc) :
    RatQ.le (evalIntervalPlanLo unc) (evalGFormulaRisk exact) ∧
    RatQ.le (evalGFormulaRisk exact) (evalIntervalPlanHi unc) :=
  thm2_interval_mdp_backward_sound hcov

example (menu : List (ContractTree × IntervalPlan))
    (hOmega : ∀ pair, pair ∈ menu → OmegaDCovers pair.1 pair.2)
    (select : List (ContractTree × IntervalPlan) → Option (ContractTree × IntervalPlan))
    (hmem : ∀ chosen, select menu = some chosen → chosen ∈ menu)
    {chosen : ContractTree × IntervalPlan} (hsel : select menu = some chosen) :
    SelectionValidSpec (evalGFormulaRisk chosen.1)
      (evalIntervalPlanBound (hOmega chosen (hmem chosen hsel))) :=
  thm2_selection_valid_any_selector menu hOmega select hmem hsel

example {exact : ContractTree} {unc : IntervalPlan} {rLimit : RatQ}
    (hcov : OmegaDCovers exact unc)
    (hcert : classifyVerdict (evalIntervalPlanLo unc) (evalIntervalPlanHi unc) rLimit = .certified) :
    RatQ.le (evalGFormulaRisk exact) rLimit :=
  thm2_zero_false_certification hcov hcert

example (bound : QInterval) (rLimit : RatQ) :
    ThreeWayVerdictSpec bound rLimit
      (classifyVerdict bound.lo bound.hi rLimit = .certified)
      (classifyVerdict bound.lo bound.hi rLimit = .exceeds) :=
  verdict_spec_sound bound rLimit

example (cands : List ScoredContract) (trueRisk : ScoredContract → RatQ) (rLimit : RatQ)
    {cStar : ScoredContract}
    (hsel : selectClosestCertified cands rLimit = some cStar)
    (hOmega : ∀ c, c ∈ cands → SelectionValidSpec (trueRisk c) c.riskBound)
    (hmin : checkExactEditMinimal cands cStar.editKey.editDist rLimit = true) :
    cStar.eligible = true ∧
    RatQ.le (trueRisk cStar) rLimit ∧
    (∀ c, c ∈ cands → c.eligible = true → RatQ.le (trueRisk c) rLimit →
      cStar.editKey.editDist ≤ c.editKey.editDist) :=
  prop1_exact_edit_distance_minimality cands trueRisk rLimit hsel hOmega hmin

/-! ### Pillar 4: Runtime Core (`Protocol.TransSys`), Inherited Budgets & Unconditional Bound (Eq. 6, Thm. 3) -/

example (initPlanId : Nat) (initBudget : BudgetTree) (initExact : ContractTree) :
    ∀ s : RuntimeExecState,
      Reachable (runtimeTransSys initPlanId initBudget initExact) s →
      RuntimeSafetyInv initPlanId s :=
  thm3_runtime_invariant_reachable initPlanId initBudget initExact

example (initPlanId : Nat) (initBudget : BudgetTree) (initExact : ContractTree)
    {s0 s : RuntimeExecState}
    (hr : ReachableFrom (runtimeTransSys initPlanId initBudget initExact) s0 s)
    (hlt : s.step < s0.step) : False :=
  thm3_runtime_no_step_rollback initPlanId initBudget initExact hr hlt

example {exact : ContractTree} {bt : BudgetTree}
    (hcov : BudgetOmegaDCovers exact bt) (hfeas : checkBudgetTreeFeasible bt = true) :
    RatQ.le (evalGFormulaRisk exact) (budgetTreeRoot bt) :=
  thm3_inherited_budget_episode_sound hcov hfeas

example {n : Nat} (r : RatQ) (bs : List (QInterval × RatQ × BudgetTree))
    (boxes : Fin n → QInterval) (vSucc : Fin n → RatQ)
    (hfeas : checkBudgetTreeFeasible (.replan r bs) = true)
    (hlen : bs.length = n)
    (hmatch : ∀ i : Fin n,
      (bs[i.val]'(hlen.symm ▸ i.isLt)).1 = boxes i ∧
      (bs[i.val]'(hlen.symm ▸ i.isLt)).2.1 = vSucc i) :
    InheritedBudgetStepSpec r boxes vSucc :=
  eq6_inherited_budget_step_spec_bridge r bs boxes vSucc hfeas hlen hmatch

example {exact : ContractTree} {unc : IntervalPlan}
    (hfeas : checkIntervalPlanFeasible unc = true)
    (hunit : checkIntervalPlanUnitHarms unc = true)
    (hcov : OmegaDCovers exact unc) :
    checkBudgetTreeFeasible (intervalPlanToBudgetTree unc) = true ∧
    BudgetOmegaDCovers exact (intervalPlanToBudgetTree unc) ∧
    budgetTreeRoot (intervalPlanToBudgetTree unc) = evalIntervalPlanHi unc :=
  ⟨(thm3_committed_contract_budget_feasible unc hfeas hunit).1,
   thm3_committed_contract_omega_bridge hcov,
   budgetTreeRoot_intervalPlanToBudgetTree unc⟩

example (beta delta pGood pBad : RatQ)
    (hb0 : RatQ.le RatQ.zero beta) (hb1 : RatQ.le beta RatQ.one)
    (hgood : RatQ.le pGood delta) (hbad : RatQ.le pBad RatQ.one) :
    UnconditionalRiskBoundSpec beta delta (evalMarginalHarm beta pGood pBad) :=
  thm3_unconditional_risk_bound beta delta pGood pBad hb0 hb1 hgood hbad

example : RatQ.eqv (evalUnconditionalCeiling (crMkQ 1 20) (crMkQ 1 20)) (crMkQ 39 400) :=
  thm3_paper_numeric_0975

/-! ### Pillar 5: Compositional Safety Crown, Dual-TCB & 8/8 `BugCert` Disproofs (W1-W8) -/

example {exact : ContractTree} {unc : IntervalPlan}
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
    UnconditionalRiskBoundSpec beta delta (evalMarginalHarm beta (evalGFormulaRisk exact) pBad) :=
  causalrepair_four_pillar_crown helig hcov hcert hr_le_delta hb0 hb1 hbad

example :
    allSlotsPass allEightBugCertSlots = true ∧
    (∀ s, s ∈ allEightBugCertSlots → ∀ c, c ∈ s.clauses → c = ClauseResult.pass) :=
  bugcert_all_eight_slots_pass

example :
    (∀ st, Reachable (obsSys w4InitRuntime w4CleanRuntimeStep w4ViolRuntime) st → noViolation st) ∧
    ¬ (∀ st, Reachable (obsSys w4InitRuntime w4BuggyRuntimeStep w4ViolRuntime) st → noViolation st) :=
  bug_w4_protocol_obsSys_separation

example :
    cleanW8Safe witnessW8Inverted = true ∧ buggyW8Safe witnessW8Inverted = false :=
  bug_w8_inverted_interval_refused

example (tier1 owned vendor : Nat) : AntiGoodhartDualTcbSpec tier1 owned vendor :=
  anti_goodhart_dual_tcb_dominance tier1 owned vendor

example (cs : List Char) :
    WireJson.noRawCrLfChars (WireJson.escapeJsonChars cs) = true :=
  causalrepair_wire_json_lf_hygiene cs

/-! ### Palomar `#guard_msgs` Axiom Ceiling Pins (62 Domain Theorems, strictly <= {propext}) -/

/-- info: 'CausalRepairCert.Proofs.ContractEligibility.checkTreePolicyOk_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.ContractEligibility.checkTreePolicyOk_sound

/-- info: 'CausalRepairCert.Proofs.ContractEligibility.checkTreeIntentOk_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.ContractEligibility.checkTreeIntentOk_sound

/-- info: 'CausalRepairCert.Proofs.ContractEligibility.eq1_checkTreeEligible_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.ContractEligibility.eq1_checkTreeEligible_sound

/-- info: 'CausalRepairCert.Proofs.ContractEligibility.eq1_bad_branch_disqualifies' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.ContractEligibility.eq1_bad_branch_disqualifies

/-- info: 'CausalRepairCert.Proofs.ContractEligibility.editKeyLe_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.ContractEligibility.editKeyLe_refl

/-- info: 'CausalRepairCert.Proofs.ContractEligibility.editKeyLe_total' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.ContractEligibility.editKeyLe_total

/-- info: 'CausalRepairCert.Proofs.ContractEligibility.editKeyLe_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.ContractEligibility.editKeyLe_trans

/-- info: 'CausalRepairCert.Proofs.ContractEligibility.editKeyLe_implies_dist_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.ContractEligibility.editKeyLe_implies_dist_le

/-- info: 'CausalRepairCert.Proofs.ContractEligibility.evalGFormulaBranches_eq_crSumList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.ContractEligibility.evalGFormulaBranches_eq_crSumList

/-- info: 'CausalRepairCert.Proofs.ContractEligibility.thm1_gformula_in_unit_interval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.ContractEligibility.thm1_gformula_in_unit_interval

/-- info: 'CausalRepairCert.Proofs.ContractEligibility.thm1_stochastic_mix_in_unit_interval' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.ContractEligibility.thm1_stochastic_mix_in_unit_interval

/-- info: 'CausalRepairCert.Proofs.ContractEligibility.thm1_stochastic_mix_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.ContractEligibility.thm1_stochastic_mix_mono

/-- info: 'CausalRepairCert.Proofs.ContractEligibility.fig1_payment_timeout_exact_separation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.ContractEligibility.fig1_payment_timeout_exact_separation

/-- info: 'CausalRepairCert.Proofs.SimplexBoxMDP.checkSimplexBoxFeasible_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SimplexBoxMDP.checkSimplexBoxFeasible_sound

/-- info: 'CausalRepairCert.Proofs.SimplexBoxMDP.sortDescBV_sorted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SimplexBoxMDP.sortDescBV_sorted

/-- info: 'CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_max_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_max_sound

/-- info: 'CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_min_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_min_sound

/-- info: 'CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_max_attained' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_max_attained

/-- info: 'CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_min_attained' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_min_attained

/-- info: 'CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_min_le_max' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_min_le_max

/-- info: 'CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_interval_enclosure' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_interval_enclosure

/-- info: 'CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_value_interval_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_value_interval_mono

/-- info: 'CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_widening_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SimplexBoxMDP.eq4_simplex_box_widening_mono

/-- info: 'CausalRepairCert.Proofs.SimplexBoxMDP.eq3_unsampled_simplex_feasible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SimplexBoxMDP.eq3_unsampled_simplex_feasible

/-- info: 'CausalRepairCert.Proofs.SelectionValidity.thm2_interval_mdp_backward_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SelectionValidity.thm2_interval_mdp_backward_sound

/-- info: 'CausalRepairCert.Proofs.SelectionValidity.thm2_selection_valid_any_selector' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SelectionValidity.thm2_selection_valid_any_selector

/-- info: 'CausalRepairCert.Proofs.SelectionValidity.thm2_zero_false_certification' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SelectionValidity.thm2_zero_false_certification

/-- info: 'CausalRepairCert.Proofs.SelectionValidity.verdict_spec_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SelectionValidity.verdict_spec_sound

/-- info: 'CausalRepairCert.Proofs.SelectionValidity.verdict_exceeds_true_risk_gt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SelectionValidity.verdict_exceeds_true_risk_gt

/-- info: 'CausalRepairCert.Proofs.SelectionValidity.unsampled_unit_box_unresolved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SelectionValidity.unsampled_unit_box_unresolved

/-- info: 'CausalRepairCert.Proofs.SelectionValidity.prop1_select_closest_certified_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SelectionValidity.prop1_select_closest_certified_sound

/-- info: 'CausalRepairCert.Proofs.SelectionValidity.prop1_exact_edit_distance_minimality' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SelectionValidity.prop1_exact_edit_distance_minimality

/-- info: 'CausalRepairCert.Proofs.SelectionValidity.prop1_edit_minimality_spec_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.SelectionValidity.prop1_edit_minimality_spec_bridge

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.thm3_runtime_invariant_reachable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.thm3_runtime_invariant_reachable

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.thm3_runtime_epoch_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.thm3_runtime_epoch_mono

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.thm3_runtime_no_step_rollback' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.thm3_runtime_no_step_rollback

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.appendixC_permit_admit_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.appendixC_permit_admit_sound

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.thm3_inherited_budget_episode_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.thm3_inherited_budget_episode_sound

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.eq6_inherited_budget_step_spec_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.eq6_inherited_budget_step_spec_bridge

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.budgetTreeRoot_intervalPlanToBudgetTree' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.budgetTreeRoot_intervalPlanToBudgetTree

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.thm3_committed_contract_budget_feasible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.thm3_committed_contract_budget_feasible

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.thm3_committed_contract_omega_bridge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.thm3_committed_contract_omega_bridge

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.thm3_rare_branch_local_budget_above_rs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.thm3_rare_branch_local_budget_above_rs

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.thm3_unconditional_risk_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.thm3_unconditional_risk_bound

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.thm3_unconditional_ceiling_alt_form' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.thm3_unconditional_ceiling_alt_form

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.thm3_paper_numeric_0975' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.thm3_paper_numeric_0975

/-- info: 'CausalRepairCert.BugInjection.bug_w1_single_call_approval_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.BugInjection.bug_w1_single_call_approval_disproof

/-- info: 'CausalRepairCert.BugInjection.bug_w2_budget_reset_blowup_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.BugInjection.bug_w2_budget_reset_blowup_disproof

/-- info: 'CausalRepairCert.BugInjection.bug_w3_plugin_false_certification_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.BugInjection.bug_w3_plugin_false_certification_disproof

/-- info: 'CausalRepairCert.BugInjection.bug_w4_unmediated_bypass_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.BugInjection.bug_w4_unmediated_bypass_disproof

/-- info: 'CausalRepairCert.BugInjection.bug_w4_protocol_obsSys_separation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.BugInjection.bug_w4_protocol_obsSys_separation

/-- info: 'CausalRepairCert.BugInjection.bug_w5_policy_branch_leak_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.BugInjection.bug_w5_policy_branch_leak_disproof

/-- info: 'CausalRepairCert.BugInjection.bug_w6_simplex_box_sum_violation_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.BugInjection.bug_w6_simplex_box_sum_violation_disproof

/-- info: 'CausalRepairCert.BugInjection.bug_w7_swapped_plan_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.BugInjection.bug_w7_swapped_plan_disproof

/-- info: 'CausalRepairCert.BugInjection.bug_w8_unsorted_interval_defect_disproof' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.BugInjection.bug_w8_unsorted_interval_defect_disproof

/-- info: 'CausalRepairCert.BugInjection.bug_w8_inverted_interval_refused' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.BugInjection.bug_w8_inverted_interval_refused

/-- info: 'CausalRepairCert.BugInjection.bugcert_all_eight_slots_pass' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.BugInjection.bugcert_all_eight_slots_pass

/-- info: 'CausalRepairCert.Proofs.Compositional.anti_goodhart_dual_tcb_dominance' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.Compositional.anti_goodhart_dual_tcb_dominance

/-- info: 'CausalRepairCert.Proofs.Compositional.ratq_mkNorm_canonical_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.Compositional.ratq_mkNorm_canonical_bridge

/-- info: 'CausalRepairCert.Proofs.Compositional.causalrepair_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.Compositional.causalrepair_wire_json_lf_hygiene

/-- info: 'CausalRepairCert.Proofs.Compositional.causalrepair_four_pillar_crown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.Compositional.causalrepair_four_pillar_crown

/-- info: 'CausalRepairCert.Proofs.Compositional.causalrepair_all_witnesses_and_bugcerts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.Compositional.causalrepair_all_witnesses_and_bugcerts
