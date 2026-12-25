/-
  VerifyAxioms — Exhaustive `#guard_msgs` Axiom Audit Across All 115 Public Project Theorems
  Verifies strictly `<= {propext}` (0 Classical.choice, 0 Quot.sound, 0 sorryAx, 0 native_decide).
-/
import CausalRepairCert

/-- info: 'CausalRepairCert.Core.crInt_mul_right_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crInt_mul_right_comm

/-- info: 'CausalRepairCert.Core.crInt_add_right_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crInt_add_right_comm

/-- info: 'CausalRepairCert.Core.crInt_neg_le_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crInt_neg_le_neg

/-- info: 'CausalRepairCert.Core.crInt_mul_nonneg_of_nonpos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crInt_mul_nonneg_of_nonpos

/-- info: 'CausalRepairCert.Core.crEqv_neg_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crEqv_neg_congr

/-- info: 'CausalRepairCert.Core.crEqv_add_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crEqv_add_congr

/-- info: 'CausalRepairCert.Core.crEqv_sub_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crEqv_sub_congr

/-- info: 'CausalRepairCert.Core.crEqv_mul_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crEqv_mul_congr

/-- info: 'CausalRepairCert.Core.crLe_of_eqv_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crLe_of_eqv_left

/-- info: 'CausalRepairCert.Core.crLe_of_eqv_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crLe_of_eqv_right

/-- info: 'CausalRepairCert.Core.crLt_of_eqv_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crLt_of_eqv_left

/-- info: 'CausalRepairCert.Core.crLt_of_eqv_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crLt_of_eqv_right

/-- info: 'CausalRepairCert.Core.crAdd_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crAdd_zero

/-- info: 'CausalRepairCert.Core.crZero_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crZero_add

/-- info: 'CausalRepairCert.Core.crAdd_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crAdd_assoc

/-- info: 'CausalRepairCert.Core.crAdd_neg_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crAdd_neg_self

/-- info: 'CausalRepairCert.Core.crSub_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crSub_self

/-- info: 'CausalRepairCert.Core.crNeg_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crNeg_neg

/-- info: 'CausalRepairCert.Core.crNeg_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crNeg_add

/-- info: 'CausalRepairCert.Core.crMul_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crMul_one

/-- info: 'CausalRepairCert.Core.crOne_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crOne_mul

/-- info: 'CausalRepairCert.Core.crMul_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crMul_zero

/-- info: 'CausalRepairCert.Core.crZero_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crZero_mul

/-- info: 'CausalRepairCert.Core.crMul_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crMul_assoc

/-- info: 'CausalRepairCert.Core.crNeg_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crNeg_mul

/-- info: 'CausalRepairCert.Core.crMul_neg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crMul_neg

/-- info: 'CausalRepairCert.Core.crMul_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crMul_add

/-- info: 'CausalRepairCert.Core.crAdd_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crAdd_mul

/-- info: 'CausalRepairCert.Core.crMul_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crMul_sub

/-- info: 'CausalRepairCert.Core.crSub_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crSub_mul

/-- info: 'CausalRepairCert.Core.crAdd_sub_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crAdd_sub_cancel

/-- info: 'CausalRepairCert.Core.crSub_add_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crSub_add_cancel

/-- info: 'CausalRepairCert.Core.crSub_le_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crSub_le_sub

/-- info: 'CausalRepairCert.Core.crSub_nonneg_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crSub_nonneg_iff

/-- info: 'CausalRepairCert.Core.crLe_sub_iff_add_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crLe_sub_iff_add_le

/-- info: 'CausalRepairCert.Core.crSub_le_iff_le_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crSub_le_iff_le_add

/-- info: 'CausalRepairCert.Core.crMul_nonneg_of_nonpos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crMul_nonneg_of_nonpos

/-- info: 'CausalRepairCert.Core.crLe_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crLe_total

/-- info: 'CausalRepairCert.Core.crNot_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crNot_le_of_lt

/-- info: 'CausalRepairCert.Core.crLt_of_not_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crLt_of_not_le

/-- info: 'CausalRepairCert.Core.crLe_of_not_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crLe_of_not_lt

/-- info: 'CausalRepairCert.Core.crContains_of_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crContains_of_eqv

/-- info: 'CausalRepairCert.Core.crSumFinRatQ_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crSumFinRatQ_congr

/-- info: 'CausalRepairCert.Core.crSumFinRatQ_le_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crSumFinRatQ_le_sum

/-- info: 'CausalRepairCert.Core.crSumFinRatQ_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crSumFinRatQ_add

/-- info: 'CausalRepairCert.Core.crSumFinRatQ_mul_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crSumFinRatQ_mul_right

/-- info: 'CausalRepairCert.Core.crSumList_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crSumList_nonneg

/-- info: 'CausalRepairCert.Core.crSumList_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crSumList_append

/-- info: 'CausalRepairCert.Core.crSumList_eqv_sumFinRatQ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crSumList_eqv_sumFinRatQ

/-- info: 'CausalRepairCert.Core.crScaleBox_contains' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crScaleBox_contains

/-- info: 'CausalRepairCert.Core.crMem_map_of_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crMem_map_of_mem

/-- info: 'CausalRepairCert.Core.crExists_of_mem_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crExists_of_mem_map

/-- info: 'CausalRepairCert.Core.crGetElem_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Core.crGetElem_map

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

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.thm3_runtime_invariant_reachable' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.thm3_runtime_invariant_reachable

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.thm3_runtime_epoch_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.thm3_runtime_epoch_mono

/-- info: 'CausalRepairCert.Proofs.InheritedBudgets.thm3_runtime_no_step_rollback' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms CausalRepairCert.Proofs.InheritedBudgets.thm3_runtime_no_step_rollback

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
