/-
  CausalRepairCert.Proofs.ContractEligibility — Pillar 1 Proofs
  Branch-wise policy & intent eligibility soundness (`Eq. 1`), deterministic edit-distance
  ordering, longitudinal g-formula range preservation & monotonicity (`Theorem 1`), and
  exact Figure 1 payment-timeout idempotency separation (`0.12 > 0.05` vs `0.024 ≤ 0.05`).
-/
import Vendor.ConstellationCoreSingle
import CausalRepairCert.Spec.SecuritySpec
import CausalRepairCert.Spec.ContractEligibility
import CausalRepairCert.Core

namespace CausalRepairCert.Proofs.ContractEligibility

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.CertComb
open CausalRepairCert.Core
open CausalRepairCert.Spec

/-! ### 1. Branch-Wise Eligibility Soundness (`Eq. 1`) -/

private theorem checkBranchesPolicyOk_eq_checkAll (bs : List (RatQ × ContractTree)) :
    checkBranchesPolicyOk bs = checkAll (fun br => checkTreePolicyOk br.2) bs := by
  induction bs with
  | nil => rfl
  | cons br tl ih =>
    show (checkTreePolicyOk br.2 && checkBranchesPolicyOk tl) =
         (checkTreePolicyOk br.2 && checkAll (fun br => checkTreePolicyOk br.2) tl)
    rw [ih]

private theorem checkBranchesIntentOk_eq_checkAll (bs : List (RatQ × ContractTree)) :
    checkBranchesIntentOk bs = checkAll (fun br => checkTreeIntentOk br.2) bs := by
  induction bs with
  | nil => rfl
  | cons br tl ih =>
    show (checkTreeIntentOk br.2 && checkBranchesIntentOk tl) =
         (checkTreeIntentOk br.2 && checkAll (fun br => checkTreeIntentOk br.2) tl)
    rw [ih]

mutual
private theorem checkTreePolicyOk_to_prop :
    ∀ c : ContractTree, checkTreePolicyOk c = true → TreePolicyOk c
  | .terminal y pOk iOk, h => by
    cases pOk with
    | true => exact .terminal y iOk
    | false => exact False.elim (Bool.noConfusion h)
  | .decision act pOk iOk bs, h => by
    cases pOk with
    | false => exact False.elim (Bool.noConfusion h)
    | true =>
      exact .decision act iOk bs (checkBranchesPolicyOk_to_prop bs (bool_and_right h))

private theorem checkBranchesPolicyOk_to_prop :
    ∀ bs : List (RatQ × ContractTree),
      checkBranchesPolicyOk bs = true → ∀ br, br ∈ bs → TreePolicyOk br.2
  | [], _, _, hm => by cases hm
  | br :: tl, h, x, hm => by
    cases hm with
    | head => exact checkTreePolicyOk_to_prop br.2 (bool_and_left h)
    | tail _ htl => exact checkBranchesPolicyOk_to_prop tl (bool_and_right h) x htl
end

private theorem prop_to_checkTreePolicyOk {c : ContractTree} (h : TreePolicyOk c) :
    checkTreePolicyOk c = true := by
  induction h with
  | terminal _ _ => rfl
  | decision _ _ bs _ ih =>
    show (true && checkBranchesPolicyOk bs) = true
    rw [checkBranchesPolicyOk_eq_checkAll]
    rw [checkAll_complete (fun br : RatQ × ContractTree => checkTreePolicyOk br.2) bs ih]
    rfl

theorem checkTreePolicyOk_sound (c : ContractTree) :
    checkTreePolicyOk c = true ↔ TreePolicyOk c :=
  ⟨checkTreePolicyOk_to_prop c, prop_to_checkTreePolicyOk⟩

mutual
private theorem checkTreeIntentOk_to_prop :
    ∀ c : ContractTree, checkTreeIntentOk c = true → TreeIntentOk c
  | .terminal y pOk iOk, h => by
    cases iOk with
    | true => exact .terminal y pOk
    | false => exact False.elim (Bool.noConfusion h)
  | .decision act pOk iOk bs, h => by
    cases iOk with
    | false => exact False.elim (Bool.noConfusion h)
    | true =>
      exact .decision act pOk bs (checkBranchesIntentOk_to_prop bs (bool_and_right h))

private theorem checkBranchesIntentOk_to_prop :
    ∀ bs : List (RatQ × ContractTree),
      checkBranchesIntentOk bs = true → ∀ br, br ∈ bs → TreeIntentOk br.2
  | [], _, _, hm => by cases hm
  | br :: tl, h, x, hm => by
    cases hm with
    | head => exact checkTreeIntentOk_to_prop br.2 (bool_and_left h)
    | tail _ htl => exact checkBranchesIntentOk_to_prop tl (bool_and_right h) x htl
end

private theorem prop_to_checkTreeIntentOk {c : ContractTree} (h : TreeIntentOk c) :
    checkTreeIntentOk c = true := by
  induction h with
  | terminal _ _ => rfl
  | decision _ _ bs _ ih =>
    show (true && checkBranchesIntentOk bs) = true
    rw [checkBranchesIntentOk_eq_checkAll]
    rw [checkAll_complete (fun br : RatQ × ContractTree => checkTreeIntentOk br.2) bs ih]
    rfl

theorem checkTreeIntentOk_sound (c : ContractTree) :
    checkTreeIntentOk c = true ↔ TreeIntentOk c :=
  ⟨checkTreeIntentOk_to_prop c, prop_to_checkTreeIntentOk⟩

/-- Combined branch-wise eligibility soundness (`Eq. 1`): `checkTreeEligible c = true` iff
    both `PolicyOK_Φ` and `IntentOK` hold on every branch AND `ContractEligibleSpec` holds. -/
theorem eq1_checkTreeEligible_sound (c : ContractTree) :
    checkTreeEligible c = true ↔
      (TreePolicyOk c ∧ TreeIntentOk c ∧
       ContractEligibleSpec (checkTreePolicyOk c) (checkTreeIntentOk c)) := by
  constructor
  · intro h
    have hp : checkTreePolicyOk c = true := bool_and_left h
    have hi : checkTreeIntentOk c = true := bool_and_right h
    exact ⟨(checkTreePolicyOk_sound c).mp hp, (checkTreeIntentOk_sound c).mp hi, ⟨hp, hi⟩⟩
  · intro ⟨hp, hi, _⟩
    show (checkTreePolicyOk c && checkTreeIntentOk c) = true
    rw [(checkTreePolicyOk_sound c).mpr hp, (checkTreeIntentOk_sound c).mpr hi]
    rfl

/-- Any single policy-violating child branch forces the entire contract to be ineligible. -/
theorem eq1_bad_branch_disqualifies (act : Nat) (pOk iOk : Bool)
    (bs : List (RatQ × ContractTree)) (bad : RatQ × ContractTree)
    (hmem : bad ∈ bs) (hbad : checkTreePolicyOk bad.2 = false) :
    checkTreeEligible (.decision act pOk iOk bs) = false :=
  bool_eq_false_of_not_true fun htrue => by
    have hp : TreePolicyOk (.decision act pOk iOk bs) := ((eq1_checkTreeEligible_sound _).mp htrue).1
    cases hp with
    | decision _ _ _ hsub =>
      have hbr : checkTreePolicyOk bad.2 = true := (checkTreePolicyOk_sound bad.2).mpr (hsub bad hmem)
      rw [hbad] at hbr
      exact Bool.noConfusion hbr

/-! ### 2. Deterministic Edit-Distance Ranking (`EditKey`) -/

theorem editKeyLe_refl (a : EditKey) : editKeyLe a a = true := by
  unfold editKeyLe
  have hlt : decide (a.editDist < a.editDist) = false :=
    decide_eq_false (Nat.lt_irrefl a.editDist)
  have heq : decide (a.editDist = a.editDist) = true := decide_eq_true rfl
  have hle : decide (a.tieRank ≤ a.tieRank) = true := decide_eq_true (Nat.le_refl a.tieRank)
  rw [hlt, heq, hle]
  rfl

theorem editKeyLe_total (a b : EditKey) : editKeyLe a b = true ∨ editKeyLe b a = true := by
  unfold editKeyLe
  cases Nat.lt_or_ge a.editDist b.editDist with
  | inl hlt =>
    left
    rw [decide_eq_true hlt]
    rfl
  | inr hge =>
    cases Nat.lt_or_eq_of_le hge with
    | inl hgt =>
      right
      rw [decide_eq_true hgt]
      rfl
    | inr heq =>
      cases Nat.le_total a.tieRank b.tieRank with
      | inl hle =>
        left
        rw [decide_eq_true heq.symm, decide_eq_true hle]
        cases decide (a.editDist < b.editDist) <;> rfl
      | inr hle =>
        right
        rw [decide_eq_true heq, decide_eq_true hle]
        cases decide (b.editDist < a.editDist) <;> rfl

theorem editKeyLe_trans {a b c : EditKey}
    (hab : editKeyLe a b = true) (hbc : editKeyLe b c = true) :
    editKeyLe a c = true := by
  unfold editKeyLe at hab hbc ⊢
  cases bool_or_cases hab with
  | inl hlt1 =>
    have h1 : a.editDist < b.editDist := of_decide_eq_true hlt1
    cases bool_or_cases hbc with
    | inl hlt2 =>
      rw [decide_eq_true (Nat.lt_trans h1 (of_decide_eq_true hlt2))]
      rfl
    | inr heq2 =>
      have h2 : b.editDist = c.editDist := of_decide_eq_true (bool_and_left heq2)
      rw [h2] at h1
      rw [decide_eq_true h1]
      rfl
  | inr heq1 =>
    have h1e : a.editDist = b.editDist := of_decide_eq_true (bool_and_left heq1)
    have h1t : a.tieRank ≤ b.tieRank := of_decide_eq_true (bool_and_right heq1)
    cases bool_or_cases hbc with
    | inl hlt2 =>
      have h2 : b.editDist < c.editDist := of_decide_eq_true hlt2
      rw [← h1e] at h2
      rw [decide_eq_true h2]
      rfl
    | inr heq2 =>
      have h2e : b.editDist = c.editDist := of_decide_eq_true (bool_and_left heq2)
      have h2t : b.tieRank ≤ c.tieRank := of_decide_eq_true (bool_and_right heq2)
      rw [decide_eq_true (h1e.trans h2e), decide_eq_true (Nat.le_trans h1t h2t)]
      cases decide (a.editDist < c.editDist) <;> rfl

theorem editKeyLe_implies_dist_le {a b : EditKey} (h : editKeyLe a b = true) :
    a.editDist ≤ b.editDist := by
  unfold editKeyLe at h
  cases bool_or_cases h with
  | inl hlt => exact Nat.le_of_lt (of_decide_eq_true hlt)
  | inr heq =>
    have he : a.editDist = b.editDist := of_decide_eq_true (bool_and_left heq)
    rw [he]
    exact Nat.le_refl b.editDist

/-! ### 3. Longitudinal g-Formula Range Preservation & Equivalence (`Theorem 1`) -/

theorem evalGFormulaBranches_eq_crSumList (bs : List (RatQ × ContractTree)) :
    evalGFormulaBranches bs = crSumList (bs.map (fun br => RatQ.mul br.1 (evalGFormulaRisk br.2))) := by
  induction bs with
  | nil => rfl
  | cons br tl ih =>
    show RatQ.add (RatQ.mul br.1 (evalGFormulaRisk br.2)) (evalGFormulaBranches tl) =
         RatQ.add (RatQ.mul br.1 (evalGFormulaRisk br.2))
                  (crSumList (tl.map (fun br => RatQ.mul br.1 (evalGFormulaRisk br.2))))
    rw [ih]

private theorem crSumList_mul_le_sum {xs : List (RatQ × RatQ)}
    (hp : ∀ x, x ∈ xs → RatQ.le RatQ.zero x.1)
    (hv : ∀ x, x ∈ xs → RatQ.le RatQ.zero x.2 ∧ RatQ.le x.2 RatQ.one) :
    RatQ.le RatQ.zero (crSumList (xs.map (fun x => RatQ.mul x.1 x.2))) ∧
    RatQ.le (crSumList (xs.map (fun x => RatQ.mul x.1 x.2)))
            (crSumList (xs.map Prod.fst)) := by
  induction xs with
  | nil => exact ⟨RatQ.le_refl RatQ.zero, RatQ.le_refl RatQ.zero⟩
  | cons hd tl ih =>
    have hhd_p : RatQ.le RatQ.zero hd.1 := hp hd (List.Mem.head tl)
    have hhd_v := hv hd (List.Mem.head tl)
    have hih := ih (fun x hx => hp x (List.Mem.tail hd hx))
                   (fun x hx => hv x (List.Mem.tail hd hx))
    have hprod_nn : RatQ.le RatQ.zero (RatQ.mul hd.1 hd.2) :=
      RatQ.mul_nonneg hhd_p hhd_v.1
    have hprod_le : RatQ.le (RatQ.mul hd.1 hd.2) hd.1 :=
      crLe_of_eqv_right (RatQ.mul_le_mul_of_nonneg_left hhd_v.2 hhd_p) (crMul_one hd.1)
    exact ⟨crLe_of_eqv_left (RatQ.eqv_symm (crAdd_zero RatQ.zero))
             (RatQ.add_le_add hprod_nn hih.1),
           RatQ.add_le_add hprod_le hih.2⟩

private theorem forall_mem_of_fin {α : Type} (xs : List α) (P : α → Prop)
    (h : ∀ i : Fin xs.length, P (xs[i.val]'i.isLt)) :
    ∀ x, x ∈ xs → P x := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a tl ih =>
    intro x hx
    cases hx with
    | head => exact h ⟨0, Nat.zero_lt_succ tl.length⟩
    | tail _ hmem =>
      exact ih (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) x hmem

private theorem map_fst_sumList_eqv_sumFin {α : Type} (bs : List (RatQ × α)) :
    RatQ.eqv (crSumList (bs.map Prod.fst))
             (sumFinRatQ (fun i : Fin bs.length => (bs[i.val]'i.isLt).1)) := by
  induction bs with
  | nil => exact RatQ.eqv_refl RatQ.zero
  | cons a tl ih =>
    have hcons :
        ∀ (k : Nat) (f : Fin (k + 1) → RatQ),
          RatQ.eqv (RatQ.add (f ⟨0, Nat.zero_lt_succ k⟩)
                             (sumFinRatQ (fun i : Fin k => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)))
                   (sumFinRatQ f) := by
      intro k
      induction k with
      | zero =>
        intro f
        exact RatQ.eqv_trans (crAdd_zero _) (RatQ.eqv_symm (crZero_add _))
      | succ k ihk =>
        intro f
        have hsub := ihk (fun i : Fin (k + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        exact RatQ.eqv_trans
          (RatQ.eqv_symm (crAdd_assoc _ _ _))
          (crEqv_add_congr hsub (RatQ.eqv_refl _))
    exact RatQ.eqv_trans (crEqv_add_congr (RatQ.eqv_refl a.1) ih)
      (hcons tl.length (fun i : Fin (a :: tl).length => ((a :: tl)[i.val]'i.isLt).1))

/-- Theorem 1 (Longitudinal g-Formula Risk Invariance): for any valid exact contract tree
    with `[0, 1]` terminal harms and simplex transition kernels at every internal node,
    the longitudinal g-formula causal risk `q_t(h, c)` lies strictly in `[0, 1]`. -/
theorem thm1_gformula_in_unit_interval {c : ContractTree} (hv : ValidExactTree c) :
    RatQ.le RatQ.zero (evalGFormulaRisk c) ∧ RatQ.le (evalGFormulaRisk c) RatQ.one := by
  induction hv with
  | terminal _ _ _ h0 h1 => exact ⟨h0, h1⟩
  | decision _ _ _ bs hdist _ ih =>
    let pairs := bs.map (fun br => (br.1, evalGFormulaRisk br.2))
    have hmap_eq :
        bs.map (fun br => RatQ.mul br.1 (evalGFormulaRisk br.2)) =
        pairs.map (fun x => RatQ.mul x.1 x.2) := by
      rw [List.map_map]; rfl
    have hmap_fst : pairs.map Prod.fst = bs.map Prod.fst := by
      rw [List.map_map]; rfl
    have hp_all : ∀ br, br ∈ bs → RatQ.le RatQ.zero br.1 :=
      forall_mem_of_fin bs (fun br => RatQ.le RatQ.zero br.1) hdist.1
    have hp_pairs : ∀ x, x ∈ pairs → RatQ.le RatQ.zero x.1 := by
      intro x hx
      rcases crExists_of_mem_map hx with ⟨br, hbr_mem, hbr_eq⟩
      rw [← hbr_eq]
      exact hp_all br hbr_mem
    have hv_pairs : ∀ x, x ∈ pairs → RatQ.le RatQ.zero x.2 ∧ RatQ.le x.2 RatQ.one := by
      intro x hx
      rcases crExists_of_mem_map hx with ⟨br, hbr_mem, hbr_eq⟩
      rw [← hbr_eq]
      exact ih br hbr_mem
    have hbound := crSumList_mul_le_sum hp_pairs hv_pairs
    have hsum_one : RatQ.eqv (crSumList (bs.map Prod.fst)) RatQ.one :=
      RatQ.eqv_trans (map_fst_sumList_eqv_sumFin bs) hdist.2
    show RatQ.le RatQ.zero (evalGFormulaBranches bs) ∧ RatQ.le (evalGFormulaBranches bs) RatQ.one
    rw [evalGFormulaBranches_eq_crSumList, hmap_eq]
    refine ⟨hbound.1, ?_⟩
    rw [hmap_fst] at hbound
    exact crLe_of_eqv_right hbound.2 hsum_one

/-- Theorem 1 (Stochastic Continuation Mixture Range): `V_s^g(h) = ∑_b g_s(b|h) Q_s^g(h,b)`
    preserves `[0, 1]` whenever `g` is a valid probability distribution and every `Q_s^g ∈ [0, 1]`. -/
theorem thm1_stochastic_mix_in_unit_interval {m : Nat} (g q : Fin m → RatQ)
    (hg : ProbDistSpec g)
    (hq : ∀ i, RatQ.le RatQ.zero (q i) ∧ RatQ.le (q i) RatQ.one) :
    RatQ.le RatQ.zero (evalStochasticMix g q) ∧ RatQ.le (evalStochasticMix g q) RatQ.one := by
  have hnn : RatQ.le RatQ.zero (crInnerFin g q) :=
    sumFinRatQ_nonneg (fun i => RatQ.mul_nonneg (hg.1 i) (hq i).1)
  have hle : RatQ.le (crInnerFin g q) (sumFinRatQ g) :=
    crSumFinRatQ_le_sum (fun i =>
      crLe_of_eqv_right (RatQ.mul_le_mul_of_nonneg_left (hq i).2 (hg.1 i)) (crMul_one (g i)))
  exact ⟨hnn, crLe_of_eqv_right hle hg.2⟩

/-- Theorem 1 (Stochastic Continuation Monotonicity): pointwise `q1 ≤ q2` preserves mixture order. -/
theorem thm1_stochastic_mix_mono {m : Nat} (g q1 q2 : Fin m → RatQ)
    (hg : ∀ i, RatQ.le RatQ.zero (g i)) (hq : ∀ i, RatQ.le (q1 i) (q2 i)) :
    RatQ.le (evalStochasticMix g q1) (evalStochasticMix g q2) :=
  crSumFinRatQ_le_sum (fun i => RatQ.mul_le_mul_of_nonneg_left (hq i) (hg i))

/-! ### 4. Paper Figure 1 Exact Payment-Timeout Idempotency Instance (`arXiv:2612.00565`) -/

/-- Nearest compliant repair from Figure 1: retry immediately with idempotency key.
    First attempt went through (3/10), gateway honors key (6/10) vs ignores key (4/10).
    Exact double-charge risk = 3/10 * 4/10 = 12/100 = 3/25 = 0.12 > 0.05 (1/20). -/
def fig1NaiveRetryTree : ContractTree :=
  .decision 1 true true [
    (crMkQ 3 10, .decision 2 true true [
      (crMkQ 6 10, .terminal RatQ.zero true true),
      (crMkQ 4 10, .terminal RatQ.one true true)
    ]),
    (crMkQ 7 10, .terminal RatQ.zero true true)
  ]

/-- Causal repair contract from Figure 1: query status first (accuracy 8/10);
    retry with idempotency key ONLY if no charge found (2/10).
    Exact double-charge risk = 3/10 * 2/10 * 4/10 = 24/1000 = 3/125 = 0.024 ≤ 0.05 (1/20). -/
def fig1VerifyFirstTree : ContractTree :=
  .decision 10 true true [
    (crMkQ 3 10, .decision 11 true true [
      (crMkQ 8 10, .terminal RatQ.zero true true),
      (crMkQ 2 10, .decision 12 true true [
        (crMkQ 6 10, .terminal RatQ.zero true true),
        (crMkQ 4 10, .terminal RatQ.one true true)
      ])
    ]),
    (crMkQ 7 10, .terminal RatQ.zero true true)
  ]

/-- Exact Figure 1 payment-timeout separation theorem (`arXiv:2612.00565`):
    both plans are policy- and intent-eligible, naive retry has exact risk `3/25 = 0.12 > 1/20`,
    verify-first has exact risk `3/125 = 0.024 ≤ 1/20` (5x reduction). -/
theorem fig1_payment_timeout_exact_separation :
    checkTreeEligible fig1NaiveRetryTree = true ∧
    checkTreeEligible fig1VerifyFirstTree = true ∧
    RatQ.eqv (evalGFormulaRisk fig1NaiveRetryTree) (crMkQ 3 25) ∧
    RatQ.eqv (evalGFormulaRisk fig1VerifyFirstTree) (crMkQ 3 125) ∧
    RatQ.lt (crMkQ 1 20) (evalGFormulaRisk fig1NaiveRetryTree) ∧
    RatQ.le (evalGFormulaRisk fig1VerifyFirstTree) (crMkQ 1 20) ∧
    RatQ.eqv (evalGFormulaRisk fig1NaiveRetryTree)
             (RatQ.mul (RatQ.ofInt 5) (evalGFormulaRisk fig1VerifyFirstTree)) := by
  decide

end CausalRepairCert.Proofs.ContractEligibility
