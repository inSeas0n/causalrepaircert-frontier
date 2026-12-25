/-
  CausalRepairCert.Proofs.InheritedBudgets — Pillar 4 Proofs
  Non-question-begging runtime safety invariant via `ConstellationCore.Protocol` (`TransSys`,
  `inv_holds_all_reachable`, `EpochMono`, `epoch_no_rollback`), recursively feasible inherited
  risk budgets (`Eq. 6`, `Theorem 3`), Tier-1 `InheritedBudgetStepSpec` bridge, committed-contract
  special case (`v = V^c_{s+1}`), rare-branch local budget allowance `v(h') > r_s`, signed permit
  replay-nonce soundness (`Appendix C`), and exact unconditional marginal risk bound `(1 - β)·δ + β`.
-/
import Vendor.ConstellationCoreSingle
import CausalRepairCert.Spec.SecuritySpec
import CausalRepairCert.Spec.ContractEligibility
import CausalRepairCert.Spec.SimplexBoxMDP
import CausalRepairCert.Spec.SelectionValidity
import CausalRepairCert.Spec.InheritedBudgets
import CausalRepairCert.Proofs.ContractEligibility
import CausalRepairCert.Proofs.SimplexBoxMDP
import CausalRepairCert.Proofs.SelectionValidity
import CausalRepairCert.Core

namespace CausalRepairCert.Proofs.InheritedBudgets

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open ConstellationCore.Protocol
open ConstellationCore.RatInterval
open CausalRepairCert.Core
open CausalRepairCert.Spec
open CausalRepairCert.Proofs.SimplexBoxMDP
open CausalRepairCert.Proofs.SelectionValidity

/-! ### 1. Signed Execution Permit & Nonce Replay Soundness (`Appendix C`) -/

/-- Soundness of the signed execution permit admission gate including `permitBound` and
    duplicate-request nonce rejection (`Appendix C`). -/
theorem appendixC_permit_admit_sound (st : RuntimeExecState) (pmt : ExecutionPermit) (callId : Nat) :
    checkPermitAdmit st pmt callId = true ↔
      (st.mediated = true ∧ st.permitBound = true ∧ st.terminated = false ∧
       pmt.planId = st.committedPlanId ∧ pmt.callId = callId ∧
       pmt.resourceVersion = st.resourceVersion ∧ st.step ≤ pmt.expiryStep ∧
       ∀ n, n ∈ st.consumedNonces → n ≠ pmt.nonce) := by
  unfold checkPermitAdmit
  constructor
  · intro h
    have h1 := bool_and_left h
    have hnonce_all := bool_and_right h
    have h12 := bool_and_left h1
    have hexp := of_decide_eq_true (bool_and_right h1)
    have h123 := bool_and_left h12
    have hres := of_decide_eq_true (bool_and_right h12)
    have h1234 := bool_and_left h123
    have hcall := of_decide_eq_true (bool_and_right h123)
    have h12345 := bool_and_left h1234
    have hplan := of_decide_eq_true (bool_and_right h1234)
    have h123456 := bool_and_left h12345
    have hnt := bool_and_right h12345
    have hmed := bool_and_left h123456
    have hpbd := bool_and_right h123456
    have hterm : st.terminated = false := by
      cases ht : st.terminated with
      | false => rfl
      | true => rw [ht] at hnt; cases hnt
    have hnonces : ∀ n, n ∈ st.consumedNonces → n ≠ pmt.nonce := by
      intro n hn
      exact of_decide_eq_true (checkAll_sound (fun x => decide (x ≠ pmt.nonce)) st.consumedNonces hnonce_all n hn)
    exact ⟨hmed, hpbd, hterm, hplan, hcall, hres, hexp, hnonces⟩
  · intro ⟨hmed, hpbd, hterm, hplan, hcall, hres, hexp, hnonces⟩
    have hnall : checkAll (fun n => decide (n ≠ pmt.nonce)) st.consumedNonces = true :=
      checkAll_complete _ st.consumedNonces (fun n hn => decide_eq_true (hnonces n hn))
    rw [hmed, hpbd, hterm, decide_eq_true hplan, decide_eq_true hcall,
        decide_eq_true hres, decide_eq_true hexp, hnall]
    rfl

/-! ### 2. Recursively Feasible Inherited Risk Budgets (`Eq. 6`, `Theorem 3`) & Tier-1 Bridge -/

private def buildBudgetTriples :
    (eb : List (RatQ × ContractTree)) →
    (bb : List (QInterval × RatQ × BudgetTree)) →
    eb.length = bb.length →
    List (QInterval × RatQ × RatQ)
  | [], [], _ => []
  | [], _ :: _, hlen => Nat.noConfusion hlen
  | _ :: _, [], hlen => Nat.noConfusion hlen
  | (p, _) :: etl, (box, vSucc, _) :: btl, hlen =>
    (box, vSucc, p) :: buildBudgetTriples etl btl (Nat.succ.inj hlen)

private theorem buildBudgetTriples_props :
    ∀ (eb : List (RatQ × ContractTree)) (bb : List (QInterval × RatQ × BudgetTree))
      (hlen : eb.length = bb.length),
      (∀ (i : Nat) (hi : i < eb.length), RatQ.le RatQ.zero (eb[i]'hi).1) →
      (∀ (i : Nat) (h1 : i < eb.length) (h2 : i < bb.length),
        RatInterval.contains (bb[i]'h2).1 (eb[i]'h1).1) →
      (∀ (i : Nat) (h1 : i < eb.length) (h2 : i < bb.length),
        RatQ.le (evalGFormulaRisk (eb[i]'h1).2) (bb[i]'h2).2.1) →
      let ts := buildBudgetTriples eb bb hlen
      ts.map (fun t => (t.1, t.2.1)) = bb.map (fun br => (br.1, br.2.1)) ∧
      ts.map (fun t => t.2.2) = eb.map Prod.fst ∧
      (∀ t, t ∈ ts → RatInterval.contains t.1 t.2.2) ∧
      RatQ.le (crSumList (eb.map (fun br => RatQ.mul br.1 (evalGFormulaRisk br.2))))
              (crSumList (ts.map (fun t => RatQ.mul t.2.2 t.2.1)))
  | [], [], _, _, _, _ => ⟨rfl, rfl, (fun _ hm => nomatch hm), RatQ.le_refl RatQ.zero⟩
  | [], _ :: _, hlen, _, _, _ => Nat.noConfusion hlen
  | _ :: _, [], hlen, _, _, _ => Nat.noConfusion hlen
  | (p, ec) :: etl, (box, vSucc, bsub) :: btl, hlen, hp_nn, hbox, hch_le => by
    have hih := buildBudgetTriples_props etl btl (Nat.succ.inj hlen)
      (fun k hk => hp_nn (k + 1) (Nat.succ_lt_succ hk))
      (fun k hk1 hk2 => hbox (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2))
      (fun k hk1 hk2 => hch_le (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2))
    refine ⟨congrArg (List.cons (box, vSucc)) hih.1,
            congrArg (List.cons p) hih.2.1, ?_, ?_⟩
    · intro t ht
      cases ht with
      | head => exact hbox 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      | tail _ hm => exact hih.2.2.1 t hm
    · exact RatQ.add_le_add
        (RatQ.mul_le_mul_of_nonneg_left
          (hch_le 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
          (hp_nn 0 (Nat.zero_lt_succ _)))
        hih.2.2.2

private theorem checkBudgetBranchesFeasible_eq_checkAll (bb : List (QInterval × RatQ × BudgetTree)) :
    checkBudgetBranchesFeasible bb =
      checkAll (fun br : QInterval × RatQ × BudgetTree =>
        RatQ.bleRat RatQ.zero br.2.1 &&
        RatQ.bleRat br.2.1 RatQ.one &&
        RatQ.beqRat (budgetTreeRoot br.2.2) br.2.1 &&
        checkBudgetTreeFeasible br.2.2) bb := by
  induction bb with
  | nil => rfl
  | cons br tl ih =>
    show (RatQ.bleRat RatQ.zero br.2.1 &&
          RatQ.bleRat br.2.1 RatQ.one &&
          RatQ.beqRat (budgetTreeRoot br.2.2) br.2.1 &&
          checkBudgetTreeFeasible br.2.2 &&
          checkBudgetBranchesFeasible tl) =
         ((RatQ.bleRat RatQ.zero br.2.1 &&
           RatQ.bleRat br.2.1 RatQ.one &&
           RatQ.beqRat (budgetTreeRoot br.2.2) br.2.1 &&
           checkBudgetTreeFeasible br.2.2) &&
          checkAll (fun br : QInterval × RatQ × BudgetTree =>
            RatQ.bleRat RatQ.zero br.2.1 &&
            RatQ.bleRat br.2.1 RatQ.one &&
            RatQ.beqRat (budgetTreeRoot br.2.2) br.2.1 &&
            checkBudgetTreeFeasible br.2.2) tl)
    rw [ih]

private theorem budgetTree_root_in_unit :
    ∀ bt : BudgetTree, checkBudgetTreeFeasible bt = true →
      RatQ.le RatQ.zero (budgetTreeRoot bt) ∧ RatQ.le (budgetTreeRoot bt) RatQ.one
  | .done y r, h => by
    unfold checkBudgetTreeFeasible at h
    have hy0 := (RatQ.bleRat_iff RatQ.zero y).mp (bool_and_left (bool_and_left h))
    have hyr := (RatQ.bleRat_iff y r).mp (bool_and_right (bool_and_left h))
    have hr1 := (RatQ.bleRat_iff r RatQ.one).mp (bool_and_right h)
    exact ⟨RatQ.le_trans hy0 hyr, hr1⟩
  | .replan r bs, h => by
    unfold checkBudgetTreeFeasible at h
    have h01 := bool_and_left (bool_and_left (bool_and_left (bool_and_left h)))
    have hr0 := (RatQ.bleRat_iff RatQ.zero r).mp (bool_and_left (bool_and_left (bool_and_left (bool_and_left h))))
    -- Re-extract cleanly from left-associated `&&`:
    clear h01 hr0
    have h1 := bool_and_left h          -- ((r0 && r1) && sbox) && brs
    have h2 := bool_and_left h1         -- (r0 && r1) && sbox
    have h3 := bool_and_left h2         -- r0 && r1
    exact ⟨(RatQ.bleRat_iff RatQ.zero r).mp (bool_and_left h3),
           (RatQ.bleRat_iff r RatQ.one).mp (bool_and_right h3)⟩

/-- Theorem 3 (Episode Harm Soundness under Recursively Feasible Replanning, `Eq. 6`):
    if `checkBudgetTreeFeasible bt = true` and `BudgetOmegaDCovers exact bt`, then the
    true episode causal harm satisfies `evalGFormulaRisk exact ≤ budgetTreeRoot bt`. -/
theorem thm3_inherited_budget_episode_sound {exact : ContractTree} {bt : BudgetTree}
    (hcov : BudgetOmegaDCovers exact bt) (hfeas : checkBudgetTreeFeasible bt = true) :
    RatQ.le (evalGFormulaRisk exact) (budgetTreeRoot bt) := by
  induction hcov with
  | done y yCap r _ _ hy =>
    unfold checkBudgetTreeFeasible at hfeas
    have hyr : RatQ.le yCap r := (RatQ.bleRat_iff yCap r).mp (bool_and_right (bool_and_left hfeas))
    exact RatQ.le_trans hy hyr
  | replan _ _ _ r eb bb hlen hp_nn hp_sum hbox _ ih =>
    unfold checkBudgetTreeFeasible at hfeas
    have hmax_le : RatQ.le (evalSimplexBoxMax (bb.map (fun br => (br.1, br.2.1)))) r :=
      (RatQ.bleRat_iff _ _).mp (bool_and_right hfeas)
    have hall_raw : checkBudgetBranchesFeasible bb = true :=
      bool_and_right (bool_and_left hfeas)
    rw [checkBudgetBranchesFeasible_eq_checkAll] at hall_raw
    have hch_le : ∀ (i : Nat) (h1 : i < eb.length) (h2 : i < bb.length),
        RatQ.le (evalGFormulaRisk (eb[i]'h1).2) (bb[i]'h2).2.1 := by
      intro i h1 h2
      have hbr := checkAll_sound _ bb hall_raw (bb[i]'h2) (List.getElem_mem h2)
      have hsub_feas : checkBudgetTreeFeasible (bb[i]'h2).2.2 = true := bool_and_right hbr
      have hroot_eq : RatQ.eqv (budgetTreeRoot (bb[i]'h2).2.2) (bb[i]'h2).2.1 :=
        (RatQ.beqRat_iff _ _).mp (bool_and_right (bool_and_left hbr))
      exact crLe_of_eqv_right (ih i h1 h2 hsub_feas) hroot_eq
    let ts := buildBudgetTriples eb bb hlen
    have htp := buildBudgetTriples_props eb bb hlen hp_nn hbox hch_le
    have hsum_ts : RatQ.eqv (crSumList (ts.map (fun t => t.2.2))) RatQ.one := by
      rw [htp.2.1]; exact hp_sum
    have hmax_sound := eq4_simplex_box_max_sound ts hsum_ts htp.2.2.1
    have hproj_eq : ts.map (fun t => (t.1, t.2.1)) = bb.map (fun br => (br.1, br.2.1)) := htp.1
    have hle1 : RatQ.le (evalGFormulaBranches eb)
                        (evalSimplexBoxMax (bb.map (fun br => (br.1, br.2.1)))) := by
      rw [CausalRepairCert.Proofs.ContractEligibility.evalGFormulaBranches_eq_crSumList]
      have hm2 : RatQ.le (crSumList (ts.map (fun t => RatQ.mul t.2.2 t.2.1)))
                         (evalSimplexBoxMax (bb.map (fun br => (br.1, br.2.1)))) := by
        rw [← hproj_eq]
        exact hmax_sound
      exact RatQ.le_trans htp.2.2.2 hm2
    exact RatQ.le_trans hle1 hmax_le

/-- Tier-1 Bridge (`Eq. 6` / `HIGH-2` closure): any feasible `.replan r bs` node directly
    satisfies Tier-1 `InheritedBudgetStepSpec r boxes vSucc` for EVERY feasible kernel `p ∈ K_j`. -/
theorem eq6_inherited_budget_step_spec_bridge {n : Nat}
    (r : RatQ) (bs : List (QInterval × RatQ × BudgetTree))
    (boxes : Fin n → QInterval) (vSucc : Fin n → RatQ)
    (hfeas : checkBudgetTreeFeasible (.replan r bs) = true)
    (hlen : bs.length = n)
    (hmatch : ∀ i : Fin n,
      (bs[i.val]'(hlen.symm ▸ i.isLt)).1 = boxes i ∧
      (bs[i.val]'(hlen.symm ▸ i.isLt)).2.1 = vSucc i) :
    InheritedBudgetStepSpec r boxes vSucc := by
  unfold checkBudgetTreeFeasible at hfeas
  have hmax_le : RatQ.le (evalSimplexBoxMax (bs.map (fun br => (br.1, br.2.1)))) r :=
    (RatQ.bleRat_iff _ _).mp (bool_and_right hfeas)
  have h1 := bool_and_left hfeas
  have hall_raw : checkBudgetBranchesFeasible bs = true := bool_and_right h1
  rw [checkBudgetBranchesFeasible_eq_checkAll] at hall_raw
  have hsbox_bool : checkSimplexBoxFeasible (bs.map Prod.fst) = true :=
    bool_and_right (bool_and_left h1)
  have hsbox_feas : SimplexBoxListFeasible ((bs.map (fun br => (br.1, br.2.1))).map Prod.fst) := by
    have hm : (bs.map (fun br => (br.1, br.2.1))).map Prod.fst = bs.map Prod.fst := by
      rw [List.map_map]; rfl
    rw [hm]
    exact (checkSimplexBoxFeasible_sound (bs.map Prod.fst)).mp hsbox_bool
  constructor
  · intro i
    have hbr := checkAll_sound _ bs hall_raw (bs[i.val]'(hlen.symm ▸ i.isLt))
      (List.getElem_mem (hlen.symm ▸ i.isLt))
    have h01 := bool_and_left (bool_and_left hbr)
    have h0 := (RatQ.bleRat_iff RatQ.zero _).mp (bool_and_left h01)
    have h1v := (RatQ.bleRat_iff _ RatQ.one).mp (bool_and_right h01)
    rw [(hmatch i).2] at h0 h1v
    exact ⟨h0, h1v⟩
  · intro p hp
    let bvs := bs.map (fun br => (br.1, br.2.1))
    have hbvs_len : bvs.length = n := by unfold bvs; rw [List.length_map]; exact hlen
    have hbvs_match : ∀ i : Fin n, bvs[i.val]'(hbvs_len.symm ▸ i.isLt) = (boxes i, vSucc i) := by
      intro i
      have g := crGetElem_map (fun br : QInterval × RatQ × BudgetTree => (br.1, br.2.1))
        bs i.val (hbvs_len.symm ▸ i.isLt) (hlen.symm ▸ i.isLt)
      rw [g, (hmatch i).1, (hmatch i).2]
    have henc := eq4_simplex_box_interval_enclosure boxes vSucc bvs hsbox_feas hbvs_len hbvs_match p hp
    exact RatQ.le_trans henc.2 hmax_le

/-! ### 3. Committed-Contract Special Case (`v = V^c_{s+1}`, `HIGH-1` Closure) -/

private theorem evalSimplexBoxMax_in_unit (bvs : List (QInterval × RatQ))
    (hfeas : SimplexBoxListFeasible (bvs.map Prod.fst))
    (hv : ∀ bv, bv ∈ bvs → RatQ.le RatQ.zero bv.2 ∧ RatQ.le bv.2 RatQ.one) :
    RatQ.le RatQ.zero (evalSimplexBoxMax bvs) ∧ RatQ.le (evalSimplexBoxMax bvs) RatQ.one := by
  rcases eq4_simplex_box_max_attained bvs hfeas with ⟨xs, hproj, hsum, hbox, hdot⟩
  have hmem_sort : ∀ y, y ∈ sortDescBV bvs → y ∈ bvs := by
    intro y hy
    clear xs hproj hsum hbox hdot hfeas hv
    induction bvs with
    | nil => cases hy
    | cons x tl ih =>
      -- Prove membership in `insertDescBV` implies `= x` or `∈ sortDescBV tl`
      have hstep : ∀ (a z : QInterval × RatQ) (zs : List (QInterval × RatQ)),
          z ∈ insertDescBV a zs → z = a ∨ z ∈ zs := by
        intro a z zs
        induction zs with
        | nil =>
          intro h; cases h with | head => exact Or.inl rfl | tail _ hm => cases hm
        | cons hd r ihr =>
          intro h
          unfold insertDescBV at h
          cases hc : RatQ.bleRat hd.2 a.2 with
          | true =>
            simp only [hc, ↓reduceIte] at h
            cases h with | head => exact Or.inl rfl | tail _ hm => exact Or.inr hm
          | false =>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
            cases h with
            | head => exact Or.inr (List.Mem.head r)
            | tail _ hm =>
              cases ihr hm with
              | inl he => exact Or.inl he
              | inr hr => exact Or.inr (List.Mem.tail hd hr)
      cases hstep x y (sortDescBV tl) hy with
      | inl he => rw [he]; exact List.Mem.head tl
      | inr hr => exact List.Mem.tail x (ih hr)
  have hxs_p_nn : ∀ t, t ∈ xs → RatQ.le RatQ.zero t.2.2 := by
    intro t ht
    have hbv : (t.1, t.2.1) ∈ bvs :=
      hmem_sort (t.1, t.2.1) (hproj ▸ crMem_map_of_mem (fun u : QInterval × RatQ × RatQ => (u.1, u.2.1)) ht)
    have hbox_lo : RatQ.le RatQ.zero t.1.lo :=
      (hfeas.1 t.1 (crMem_map_of_mem Prod.fst hbv)).1
    exact RatQ.le_trans hbox_lo (hbox t ht).1
  have hxs_v_unit : ∀ t, t ∈ xs → RatQ.le RatQ.zero t.2.1 ∧ RatQ.le t.2.1 RatQ.one := by
    intro t ht
    have hbv : (t.1, t.2.1) ∈ bvs :=
      hmem_sort (t.1, t.2.1) (hproj ▸ crMem_map_of_mem (fun u : QInterval × RatQ × RatQ => (u.1, u.2.1)) ht)
    exact hv (t.1, t.2.1) hbv
  have hbounds :
      RatQ.le RatQ.zero (crSumList (xs.map (fun t => RatQ.mul t.2.2 t.2.1))) ∧
      RatQ.le (crSumList (xs.map (fun t => RatQ.mul t.2.2 t.2.1)))
              (crSumList (xs.map (fun t => t.2.2))) := by
    clear hproj hsum hbox hdot hfeas hv hmem_sort
    induction xs with
    | nil => exact ⟨RatQ.le_refl RatQ.zero, RatQ.le_refl RatQ.zero⟩
    | cons hd tl ih =>
      have hp0 := hxs_p_nn hd (List.Mem.head tl)
      have hv0 := hxs_v_unit hd (List.Mem.head tl)
      have hih := ih (fun t ht => hxs_p_nn t (List.Mem.tail hd ht))
                     (fun t ht => hxs_v_unit t (List.Mem.tail hd ht))
      refine ⟨crLe_of_eqv_left (RatQ.eqv_symm (crAdd_zero RatQ.zero))
                (RatQ.add_le_add (RatQ.mul_nonneg hp0 hv0.1) hih.1),
              RatQ.add_le_add
                (crLe_of_eqv_right (RatQ.mul_le_mul_of_nonneg_left hv0.2 hp0) (crMul_one hd.2.2))
                hih.2⟩
  exact ⟨crLe_of_eqv_right hbounds.1 hdot,
         crLe_of_eqv_left (RatQ.eqv_symm hdot) (crLe_of_eqv_right hbounds.2 hsum)⟩

theorem budgetTreeRoot_intervalPlanToBudgetTree :
    ∀ p : IntervalPlan, budgetTreeRoot (intervalPlanToBudgetTree p) = evalIntervalPlanHi p
  | .terminal _ _ _ => rfl
  | .decision _ _ _ _ => rfl

private theorem intervalBranchesToBudget_map_bv (bs : List (QInterval × IntervalPlan)) :
    (intervalBranchesToBudget bs).map (fun br => (br.1, br.2.1)) = evalIntervalBranchesHi bs := by
  induction bs with
  | nil => rfl
  | cons br tl ih =>
    rcases br with ⟨bx, ch⟩
    show (bx, evalIntervalPlanHi ch) :: (intervalBranchesToBudget tl).map (fun b => (b.1, b.2.1)) =
         (bx, evalIntervalPlanHi ch) :: evalIntervalBranchesHi tl
    rw [ih]

private theorem intervalBranchesToBudget_map_fst (bs : List (QInterval × IntervalPlan)) :
    (intervalBranchesToBudget bs).map Prod.fst = bs.map Prod.fst := by
  induction bs with
  | nil => rfl
  | cons br tl ih =>
    rcases br with ⟨bx, ch⟩
    show bx :: (intervalBranchesToBudget tl).map Prod.fst = bx :: tl.map Prod.fst
    rw [ih]

private theorem evalIntervalBranchesHi_map_fst (bs : List (QInterval × IntervalPlan)) :
    (evalIntervalBranchesHi bs).map Prod.fst = bs.map Prod.fst := by
  induction bs with
  | nil => rfl
  | cons br tl ih =>
    rcases br with ⟨bx, ch⟩
    show bx :: (evalIntervalBranchesHi tl).map Prod.fst = bx :: tl.map Prod.fst
    rw [ih]

mutual
private theorem committed_contract_aux :
    ∀ p : IntervalPlan,
      checkIntervalPlanFeasible p = true →
      checkIntervalPlanUnitHarms p = true →
      checkBudgetTreeFeasible (intervalPlanToBudgetTree p) = true ∧
      RatQ.le RatQ.zero (evalIntervalPlanHi p) ∧
      RatQ.le (evalIntervalPlanHi p) RatQ.one
  | .terminal hb _ _, _, hu => by
    unfold checkIntervalPlanUnitHarms at hu
    have h0 := (RatQ.bleRat_iff RatQ.zero hb.lo).mp (bool_and_left hu)
    have h1 := (RatQ.bleRat_iff hb.hi RatQ.one).mp (bool_and_right hu)
    have hhi0 := RatQ.le_trans h0 hb.valid
    refine ⟨?_, hhi0, h1⟩
    unfold intervalPlanToBudgetTree checkBudgetTreeFeasible
    rw [(RatQ.bleRat_iff RatQ.zero hb.hi).mpr hhi0,
        (RatQ.bleRat_iff hb.hi hb.hi).mpr (RatQ.le_refl hb.hi),
        (RatQ.bleRat_iff hb.hi RatQ.one).mpr h1]
    rfl
  | .decision _ _ _ bs, hf, hu => by
    unfold checkIntervalPlanFeasible at hf
    unfold checkIntervalPlanUnitHarms at hu
    have hsbox_b : checkSimplexBoxFeasible (bs.map Prod.fst) = true := bool_and_left hf
    have hbf : checkIntervalBranchesFeasible bs = true := bool_and_right hf
    have hsub := committed_branches_aux bs hbf hu
    have hsbox_feas : SimplexBoxListFeasible ((evalIntervalBranchesHi bs).map Prod.fst) := by
      rw [evalIntervalBranchesHi_map_fst]
      exact (checkSimplexBoxFeasible_sound (bs.map Prod.fst)).mp hsbox_b
    have hroot_unit := evalSimplexBoxMax_in_unit (evalIntervalBranchesHi bs) hsbox_feas hsub.2
    refine ⟨?_, hroot_unit.1, hroot_unit.2⟩
    unfold intervalPlanToBudgetTree checkBudgetTreeFeasible
    rw [intervalBranchesToBudget_map_fst, intervalBranchesToBudget_map_bv,
        (RatQ.bleRat_iff RatQ.zero _).mpr hroot_unit.1,
        (RatQ.bleRat_iff _ RatQ.one).mpr hroot_unit.2,
        hsbox_b, hsub.1,
        (RatQ.bleRat_iff _ _).mpr (RatQ.le_refl _)]
    rfl

private theorem committed_branches_aux :
    ∀ bs : List (QInterval × IntervalPlan),
      checkIntervalBranchesFeasible bs = true →
      checkIntervalBranchesUnitHarms bs = true →
      checkBudgetBranchesFeasible (intervalBranchesToBudget bs) = true ∧
      (∀ bv, bv ∈ evalIntervalBranchesHi bs → RatQ.le RatQ.zero bv.2 ∧ RatQ.le bv.2 RatQ.one)
  | [], _, _ => ⟨rfl, fun _ hm => nomatch hm⟩
  | (bx, ch) :: tl, hf, hu => by
    have hch := committed_contract_aux ch (bool_and_left hf) (bool_and_left hu)
    have htl := committed_branches_aux tl (bool_and_right hf) (bool_and_right hu)
    refine ⟨?_, ?_⟩
    · show (RatQ.bleRat RatQ.zero (evalIntervalPlanHi ch) &&
            RatQ.bleRat (evalIntervalPlanHi ch) RatQ.one &&
            RatQ.beqRat (budgetTreeRoot (intervalPlanToBudgetTree ch)) (evalIntervalPlanHi ch) &&
            checkBudgetTreeFeasible (intervalPlanToBudgetTree ch) &&
            checkBudgetBranchesFeasible (intervalBranchesToBudget tl)) = true
      rw [budgetTreeRoot_intervalPlanToBudgetTree ch,
          (RatQ.bleRat_iff _ _).mpr hch.2.1,
          (RatQ.bleRat_iff _ _).mpr hch.2.2,
          (RatQ.beqRat_iff _ _).mpr (RatQ.eqv_refl _),
          hch.1, htl.1]
      rfl
    · intro bv hbv
      cases hbv with
      | head => exact hch.2
      | tail _ hm => exact htl.2 bv hm
end

/-- Theorem 3 Committed-Contract Special Case (`Sec. 2`, `v = V^c_{s+1}`):
    compiling any feasible unit-harm `IntervalPlan` via `intervalPlanToBudgetTree` produces a
    recursively feasible `BudgetTree` whose root budget equals `evalIntervalPlanHi p`! -/
theorem thm3_committed_contract_budget_feasible (p : IntervalPlan)
    (hfeas : checkIntervalPlanFeasible p = true)
    (hunit : checkIntervalPlanUnitHarms p = true) :
    checkBudgetTreeFeasible (intervalPlanToBudgetTree p) = true ∧
    budgetTreeRoot (intervalPlanToBudgetTree p) = evalIntervalPlanHi p :=
  ⟨(committed_contract_aux p hfeas hunit).1, budgetTreeRoot_intervalPlanToBudgetTree p⟩

private theorem intervalBranchesToBudget_length (bs : List (QInterval × IntervalPlan)) :
    (intervalBranchesToBudget bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons _ tl ih => exact congrArg Nat.succ ih

private theorem intervalBranchesToBudget_getElem :
    ∀ (bs : List (QInterval × IntervalPlan)) (i : Nat)
      (h1 : i < (intervalBranchesToBudget bs).length) (h2 : i < bs.length),
      ((intervalBranchesToBudget bs)[i]'h1).1 = (bs[i]'h2).1 ∧
      ((intervalBranchesToBudget bs)[i]'h1).2.2 = intervalPlanToBudgetTree (bs[i]'h2).2
  | [], _, _, h2 => False.elim (Nat.not_lt_zero _ h2)
  | (_, _) :: _, 0, _, _ => ⟨rfl, rfl⟩
  | (_, _) :: tl, k + 1, h1, h2 =>
    intervalBranchesToBudget_getElem tl k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

/-- Coverage bridge for committed contracts: `OmegaDCovers exact p` lifts directly to
    `BudgetOmegaDCovers exact (intervalPlanToBudgetTree p)`. -/
theorem thm3_committed_contract_omega_bridge {exact : ContractTree} {p : IntervalPlan}
    (hcov : OmegaDCovers exact p) :
    BudgetOmegaDCovers exact (intervalPlanToBudgetTree p) := by
  induction hcov with
  | terminal y hb pOk iOk hy =>
    exact BudgetOmegaDCovers.done y hb.hi hb.hi pOk iOk hy.2
  | decision act pOk iOk eb ib hlen hp_nn hp_sum hbox _ ih =>
    have hlen' : eb.length = (intervalBranchesToBudget ib).length :=
      hlen.trans (intervalBranchesToBudget_length ib).symm
    refine BudgetOmegaDCovers.replan act pOk iOk (evalSimplexBoxMax (evalIntervalBranchesHi ib))
      eb (intervalBranchesToBudget ib) hlen' hp_nn hp_sum ?_ ?_
    · intro i h1 h2
      have h2' : i < ib.length := (intervalBranchesToBudget_length ib) ▸ h2
      rw [(intervalBranchesToBudget_getElem ib i h2 h2').1]
      exact hbox i h1 h2'
    · intro i h1 h2
      have h2' : i < ib.length := (intervalBranchesToBudget_length ib) ▸ h2
      rw [(intervalBranchesToBudget_getElem ib i h2 h2').2]
      exact ih i h1 h2'

/-! ### 4. Non-Question-Begging Runtime Execution Core via `ConstellationCore.Protocol.TransSys` -/

/-- Non-question-begging runtime safety invariant preserved across every reachable state
    (requires `hinv` inductively to derive `upperCondRisk ≤ currentBudget` and `terminalHarm ≤ currentBudget`). -/
def RuntimeSafetyInv (initPlanId : Nat) (s : RuntimeExecState) : Prop :=
  s.committedPlanId = initPlanId ∧
  s.mediated = true ∧
  s.permitBound = true ∧
  checkBudgetTreeFeasible s.activeBudget = true ∧
  BudgetOmegaDCovers s.activeExact s.activeBudget ∧
  RatQ.eqv s.currentBudget (budgetTreeRoot s.activeBudget) ∧
  RatQ.le RatQ.zero s.currentBudget ∧
  RatQ.le s.currentBudget RatQ.one ∧
  RatQ.le s.upperCondRisk s.currentBudget ∧
  (s.terminated = true → RatQ.le s.terminalHarm s.currentBudget)

/-- Theorem 3 (Protocol Reachability — Non-Question-Begging): every state reachable under
    `runtimeTransSys initPlanId initBudget initExact` preserves committed plan identity,
    complete mediation, permit binding, recursive Eq. (6) feasibility, conditional risk soundness
    `upperCondRisk ≤ currentBudget` (derived from `thm3_inherited_budget_episode_sound`),
    and terminal harm `y ≤ r_{T+1}`. -/
theorem thm3_runtime_invariant_reachable
    (initPlanId : Nat) (initBudget : BudgetTree) (initExact : ContractTree) :
    ∀ s : RuntimeExecState,
      Reachable (runtimeTransSys initPlanId initBudget initExact) s →
      RuntimeSafetyInv initPlanId s := by
  refine inv_holds_all_reachable (runtimeTransSys initPlanId initBudget initExact)
    (RuntimeSafetyInv initPlanId) ⟨?_, ?_⟩
  · intro s hinit
    rcases hinit with ⟨_, hpid, hmed, hpbd, hterm, hbt, hex, hfeas, hcov, hbud, hrsk⟩
    have hbu := budgetTree_root_in_unit initBudget hfeas
    have hr0 : RatQ.le RatQ.zero s.currentBudget :=
      crLe_of_eqv_right hbu.1 (RatQ.eqv_symm hbud)
    have hr1 : RatQ.le s.currentBudget RatQ.one :=
      crLe_of_eqv_left hbud hbu.2
    have hrisk : RatQ.le s.upperCondRisk s.currentBudget := by
      rw [hrsk]
      exact crLe_of_eqv_right (thm3_inherited_budget_episode_sound hcov hfeas) (RatQ.eqv_symm hbud)
    refine ⟨hpid, hmed, hpbd, hbt ▸ hfeas, hbt ▸ hex ▸ hcov, hbt ▸ hbud, hr0, hr1, hrisk, ?_⟩
    intro ht
    rw [hterm] at ht
    exact False.elim (Bool.noConfusion ht)
  · intro s s' hinv hstep
    rcases hinv with ⟨hpid, _, _, hfeas, hcov, hbud, h0, h1, _, _⟩
    rcases hstep with ⟨_, hmed', hpbd', _, hpid', hcases⟩
    have hpid_next : s'.committedPlanId = initPlanId := hpid'.trans hpid
    cases hcases with
    | inl hbr =>
      rcases hbr with ⟨act, pOk, iOk, r, eb, bb, i, hi1, hi2, hex_eq, hbt_eq, hterm',
                       hex', hbt', hcb', hrsk'⟩
      rw [hbt_eq] at hfeas
      rw [hex_eq, hbt_eq] at hcov
      unfold checkBudgetTreeFeasible at hfeas
      have hall_raw : checkBudgetBranchesFeasible bb = true := bool_and_right (bool_and_left hfeas)
      rw [checkBudgetBranchesFeasible_eq_checkAll] at hall_raw
      have hitem := checkAll_sound _ bb hall_raw (bb[i]'hi2) (List.getElem_mem hi2)
      have hchild_feas : checkBudgetTreeFeasible (bb[i]'hi2).2.2 = true := bool_and_right hitem
      have hroot_eq : RatQ.eqv (budgetTreeRoot (bb[i]'hi2).2.2) (bb[i]'hi2).2.1 :=
        (RatQ.beqRat_iff _ _).mp (bool_and_right (bool_and_left hitem))
      have hv01 := bool_and_left (bool_and_left hitem)
      have hv0 : RatQ.le RatQ.zero (bb[i]'hi2).2.1 := (RatQ.bleRat_iff _ _).mp (bool_and_left hv01)
      have hv1 : RatQ.le (bb[i]'hi2).2.1 RatQ.one := (RatQ.bleRat_iff _ _).mp (bool_and_right hv01)
      have hchild_cov : BudgetOmegaDCovers (eb[i]'hi1).2 (bb[i]'hi2).2.2 := by
        cases hcov with
        | replan _ _ _ _ _ _ _ _ _ _ hch => exact hch i hi1 hi2
      have hrisk' : RatQ.le s'.upperCondRisk s'.currentBudget := by
        rw [hrsk', hcb']
        exact crLe_of_eqv_right (thm3_inherited_budget_episode_sound hchild_cov hchild_feas) hroot_eq
      refine ⟨hpid_next, hmed', hpbd', hbt' ▸ hchild_feas, hbt' ▸ hex' ▸ hchild_cov,
              hbt' ▸ hcb' ▸ RatQ.eqv_symm hroot_eq, hcb' ▸ hv0, hcb' ▸ hv1, hrisk', ?_⟩
      intro ht
      rw [hterm'] at ht
      exact False.elim (Bool.noConfusion ht)
    | inr hdone =>
      rcases hdone with ⟨y, yCap, r, pOk, iOk, hex_eq, hbt_eq, _, hex', hbt', hcb', hy', hrsk'⟩
      rw [hbt_eq] at hfeas hbud
      rw [hex_eq, hbt_eq] at hcov
      have hy_le_r : RatQ.le y r := thm3_inherited_budget_episode_sound hcov hfeas
      have hy_le_cb : RatQ.le y s.currentBudget :=
        crLe_of_eqv_right hy_le_r (RatQ.eqv_symm hbud)
      refine ⟨hpid_next, hmed', hpbd', hbt' ▸ hbt_eq ▸ hfeas, hbt' ▸ hex' ▸ hbt_eq ▸ hex_eq ▸ hcov,
              hbt' ▸ hcb' ▸ hbt_eq ▸ hbud, hcb' ▸ h0, hcb' ▸ h1, hrsk' ▸ hcb' ▸ hy_le_cb,
              fun _ => hy' ▸ hcb' ▸ hy_le_cb⟩

/-- Monotone step epoch (`ConstellationCore.Protocol.EpochMono`) preventing replay/rollback. -/
theorem thm3_runtime_epoch_mono (initPlanId : Nat) (initBudget : BudgetTree) (initExact : ContractTree) :
    EpochMono (runtimeTransSys initPlanId initBudget initExact) RuntimeExecState.step := by
  intro s s' hstep
  have hinc : s'.step = s.step + 1 := hstep.2.2.2.1
  rw [hinc]
  exact Nat.le_succ s.step

/-- Zero step rollback along any reachable execution trace (`Protocol.epoch_no_rollback`). -/
theorem thm3_runtime_no_step_rollback (initPlanId : Nat) (initBudget : BudgetTree) (initExact : ContractTree)
    {s0 s : RuntimeExecState}
    (hr : ReachableFrom (runtimeTransSys initPlanId initBudget initExact) s0 s)
    (hlt : s.step < s0.step) : False :=
  epoch_no_rollback (runtimeTransSys initPlanId initBudget initExact) RuntimeExecState.step
    (thm3_runtime_epoch_mono initPlanId initBudget initExact) hr hlt

/-! ### 5. Rare-Branch Local Budget & Unconditional Marginal Risk Bound (`Theorem 3`) -/

/-- Rare-branch local budget witness (`Sec. 2`): a rare recovery branch validly receives
    a local budget `v_rare = 1/5 = 0.20 > r_s = 1/20 = 0.05` while preserving global Eq. (6)
    feasibility (`max <K, v> = 1/25 = 0.04 ≤ 1/20 = 0.05`)! -/
def rareBranchBudgetTree : BudgetTree :=
  .replan (crMkQ 1 20) [
    (crBox (crMkQ 4 5) (crMkQ 9 10), RatQ.zero, .done RatQ.zero RatQ.zero),
    (crBox (crMkQ 1 10) (crMkQ 1 5), crMkQ 1 5, .done (crMkQ 1 5) (crMkQ 1 5))
  ]

theorem thm3_rare_branch_local_budget_above_rs :
    checkBudgetTreeFeasible rareBranchBudgetTree = true ∧
    RatQ.lt (crMkQ 1 20) (crMkQ 1 5) ∧
    RatQ.le (evalSimplexBoxMax [
      (crBox (crMkQ 4 5) (crMkQ 9 10), RatQ.zero),
      (crBox (crMkQ 1 10) (crMkQ 1 5), crMkQ 1 5)
    ]) (crMkQ 1 20) := by
  decide

/-- Theorem 3 (Unconditional Risk Bound): on `Ω_D` (probability `1 - β`), risk `pGood ≤ δ`;
    off `Ω_D` (probability `β`), risk `pBad ≤ 1`. Hence unconditionally:
    `(1 - β) · pGood + β · pBad ≤ (1 - β) · δ + β`. -/
theorem thm3_unconditional_risk_bound (beta delta pGood pBad : RatQ)
    (hb0 : RatQ.le RatQ.zero beta) (hb1 : RatQ.le beta RatQ.one)
    (hgood : RatQ.le pGood delta) (hbad : RatQ.le pBad RatQ.one) :
    UnconditionalRiskBoundSpec beta delta (evalMarginalHarm beta pGood pBad) := by
  have h1mb_nn : RatQ.le RatQ.zero (RatQ.sub RatQ.one beta) :=
    (crSub_nonneg_iff beta RatQ.one).mpr hb1
  have ht1 : RatQ.le (RatQ.mul (RatQ.sub RatQ.one beta) pGood)
                     (RatQ.mul (RatQ.sub RatQ.one beta) delta) :=
    RatQ.mul_le_mul_of_nonneg_left hgood h1mb_nn
  have ht2 : RatQ.le (RatQ.mul beta pBad) beta :=
    crLe_of_eqv_right (RatQ.mul_le_mul_of_nonneg_left hbad hb0) (crMul_one beta)
  exact RatQ.add_le_add ht1 ht2

/-- Exact algebraic equivalence `(1 - β)·δ + β ≈ δ + β·(1 - δ)` (`Sec. 2` margin formula). -/
theorem thm3_unconditional_ceiling_alt_form (beta delta : RatQ) :
    RatQ.eqv (evalUnconditionalCeiling beta delta)
             (RatQ.add delta (RatQ.mul beta (RatQ.sub RatQ.one delta))) := by
  unfold evalUnconditionalCeiling
  have hlhs : RatQ.eqv (RatQ.add (RatQ.mul (RatQ.sub RatQ.one beta) delta) beta)
                       (RatQ.add (RatQ.sub delta (RatQ.mul beta delta)) beta) :=
    crEqv_add_congr
      (RatQ.eqv_trans (crSub_mul RatQ.one beta delta)
        (crEqv_sub_congr (crOne_mul delta) (RatQ.eqv_refl _)))
      (RatQ.eqv_refl beta)
  have hrhs : RatQ.eqv (RatQ.add delta (RatQ.mul beta (RatQ.sub RatQ.one delta)))
                       (RatQ.add delta (RatQ.sub beta (RatQ.mul beta delta))) :=
    crEqv_add_congr (RatQ.eqv_refl delta)
      (RatQ.eqv_trans (crMul_sub beta RatQ.one delta)
        (crEqv_sub_congr (crMul_one beta) (RatQ.eqv_refl _)))
  have hmid : RatQ.eqv (RatQ.add (RatQ.sub delta (RatQ.mul beta delta)) beta)
                       (RatQ.add delta (RatQ.sub beta (RatQ.mul beta delta))) := by
    have p1 := crAdd_assoc delta (RatQ.neg (RatQ.mul beta delta)) beta
    have p2 := crEqv_add_congr (RatQ.eqv_refl delta)
                 (RatQ.add_comm_eqv (RatQ.neg (RatQ.mul beta delta)) beta)
    exact RatQ.eqv_trans p1 p2
  exact RatQ.eqv_trans hlhs (RatQ.eqv_trans hmid (RatQ.eqv_symm hrhs))

/-- Paper's exact numerical instantiation (`Sec. 2`): `β = 0.05 (1/20), δ = 0.05 (1/20)`
    yields exact unconditional ceiling `39/400 = 0.0975`. -/
theorem thm3_paper_numeric_0975 :
    RatQ.eqv (evalUnconditionalCeiling (crMkQ 1 20) (crMkQ 1 20)) (crMkQ 39 400) := by
  decide

end CausalRepairCert.Proofs.InheritedBudgets
