/-
  CausalRepairCert.Proofs.SelectionValidity — Pillar 3 Proofs
  Backward induction over simultaneous coverage event `Omega_D` proving Theorem 2
  (selection-valid risk intervals with 0% false certification), three-way verdict
  soundness & trichotomy, Eq. (5) closest-certified selector validity, and
  Proposition 1 exact edit-distance minimality.
-/
import Vendor.ConstellationCoreSingle
import CausalRepairCert.Spec.SecuritySpec
import CausalRepairCert.Spec.ContractEligibility
import CausalRepairCert.Spec.SimplexBoxMDP
import CausalRepairCert.Spec.SelectionValidity
import CausalRepairCert.Proofs.ContractEligibility
import CausalRepairCert.Proofs.SimplexBoxMDP
import CausalRepairCert.Core

namespace CausalRepairCert.Proofs.SelectionValidity

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open ConstellationCore.RatInterval
open CausalRepairCert.Core
open CausalRepairCert.Spec
open CausalRepairCert.Proofs.SimplexBoxMDP

/-! ### 1. Simultaneous Coverage Event `OmegaDCovers` & Backward Induction (`Theorem 2`) -/

/-- Simultaneous coverage event `Ω_D` relating a true exact contract tree to an interval-MDP
    contract tree: terminal harms lie in terminal boxes, and at every reachable decision node,
    the true transition probabilities lie inside the node's simplex-box `K_j` (`Eq. 3`). -/
inductive OmegaDCovers : ContractTree → IntervalPlan → Prop where
  | terminal (y : RatQ) (hb : QInterval) (pOk iOk : Bool)
      (hy : RatInterval.contains hb y) :
      OmegaDCovers (.terminal y pOk iOk) (.terminal hb pOk iOk)
  | decision (act : Nat) (pOk iOk : Bool)
      (eb : List (RatQ × ContractTree)) (ib : List (QInterval × IntervalPlan))
      (hlen : eb.length = ib.length)
      (hp_nn : ∀ (i : Nat) (hi : i < eb.length), RatQ.le RatQ.zero (eb[i]'hi).1)
      (hp_sum : RatQ.eqv (crSumList (eb.map Prod.fst)) RatQ.one)
      (hbox : ∀ (i : Nat) (h1 : i < eb.length) (h2 : i < ib.length),
        RatInterval.contains (ib[i]'h2).1 (eb[i]'h1).1)
      (hchild : ∀ (i : Nat) (h1 : i < eb.length) (h2 : i < ib.length),
        OmegaDCovers (eb[i]'h1).2 (ib[i]'h2).2) :
      OmegaDCovers (.decision act pOk iOk eb) (.decision act pOk iOk ib)

/-- Proof-carrying builder for `(box, childQInterval, trueChildRisk, trueProb)` quads. -/
private def buildQuads :
    (eb : List (RatQ × ContractTree)) →
    (ib : List (QInterval × IntervalPlan)) →
    eb.length = ib.length →
    (∀ (i : Nat) (h1 : i < eb.length) (h2 : i < ib.length),
      RatQ.le (evalIntervalPlanLo (ib[i]'h2).2) (evalGFormulaRisk (eb[i]'h1).2) ∧
      RatQ.le (evalGFormulaRisk (eb[i]'h1).2) (evalIntervalPlanHi (ib[i]'h2).2)) →
    List (QInterval × QInterval × RatQ × RatQ)
  | [], [], _, _ => []
  | [], _ :: _, hlen, _ => Nat.noConfusion hlen
  | _ :: _, [], hlen, _ => Nat.noConfusion hlen
  | (p, ec) :: etl, (box, ic) :: itl, hlen, hch =>
    let hc0 := hch 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    let childIv : QInterval := ⟨evalIntervalPlanLo ic, evalIntervalPlanHi ic, RatQ.le_trans hc0.1 hc0.2⟩
    (box, childIv, evalGFormulaRisk ec, p) ::
      buildQuads etl itl (Nat.succ.inj hlen)
        (fun k hk1 hk2 => hch (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2))

private theorem buildQuads_maps :
    ∀ (eb : List (RatQ × ContractTree)) (ib : List (QInterval × IntervalPlan))
      (hlen : eb.length = ib.length)
      (hch : ∀ (i : Nat) (h1 : i < eb.length) (h2 : i < ib.length),
        RatQ.le (evalIntervalPlanLo (ib[i]'h2).2) (evalGFormulaRisk (eb[i]'h1).2) ∧
        RatQ.le (evalGFormulaRisk (eb[i]'h1).2) (evalIntervalPlanHi (ib[i]'h2).2)),
      let qs := buildQuads eb ib hlen hch
      qs.map (fun t => t.2.2.2) = eb.map Prod.fst ∧
      qs.map (fun t => RatQ.mul t.2.2.2 t.2.2.1) = eb.map (fun br => RatQ.mul br.1 (evalGFormulaRisk br.2)) ∧
      qs.map (fun t => (t.1, t.2.1.lo)) = ib.map (fun br => (br.1, evalIntervalPlanLo br.2)) ∧
      qs.map (fun t => (t.1, t.2.1.hi)) = ib.map (fun br => (br.1, evalIntervalPlanHi br.2)) ∧
      (∀ t, t ∈ qs → RatInterval.contains t.2.1 t.2.2.1)
  | [], [], _, _ => ⟨rfl, rfl, rfl, rfl, fun _ hm => by cases hm⟩
  | [], _ :: _, hlen, _ => Nat.noConfusion hlen
  | _ :: _, [], hlen, _ => Nat.noConfusion hlen
  | (p, ec) :: etl, (box, ic) :: itl, hlen, hch => by
    have hih := buildQuads_maps etl itl (Nat.succ.inj hlen)
      (fun k hk1 hk2 => hch (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2))
    refine ⟨congrArg (List.cons p) hih.1,
            congrArg (List.cons (RatQ.mul p (evalGFormulaRisk ec))) hih.2.1,
            congrArg (List.cons (box, evalIntervalPlanLo ic)) hih.2.2.1,
            congrArg (List.cons (box, evalIntervalPlanHi ic)) hih.2.2.2.1, ?_⟩
    intro t ht
    cases ht with
    | head => exact hch 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    | tail _ hm => exact hih.2.2.2.2 t hm

private theorem buildQuads_p_props :
    ∀ (eb : List (RatQ × ContractTree)) (ib : List (QInterval × IntervalPlan))
      (hlen : eb.length = ib.length)
      (hch : ∀ (i : Nat) (h1 : i < eb.length) (h2 : i < ib.length),
        RatQ.le (evalIntervalPlanLo (ib[i]'h2).2) (evalGFormulaRisk (eb[i]'h1).2) ∧
        RatQ.le (evalGFormulaRisk (eb[i]'h1).2) (evalIntervalPlanHi (ib[i]'h2).2)),
      (∀ (i : Nat) (hi : i < eb.length), RatQ.le RatQ.zero (eb[i]'hi).1) →
      (∀ (i : Nat) (h1 : i < eb.length) (h2 : i < ib.length),
        RatInterval.contains (ib[i]'h2).1 (eb[i]'h1).1) →
      ∀ t, t ∈ buildQuads eb ib hlen hch →
        RatQ.le RatQ.zero t.2.2.2 ∧ RatInterval.contains t.1 t.2.2.2
  | [], [], _, _, _, _, _, hm => by cases hm
  | [], _ :: _, hlen, _, _, _, _, _ => Nat.noConfusion hlen
  | _ :: _, [], hlen, _, _, _, _, _ => Nat.noConfusion hlen
  | (_, _) :: etl, (_, _) :: itl, hlen, hch, hp_nn, hbox, t, hm => by
    cases hm with
    | head =>
      exact ⟨hp_nn 0 (Nat.zero_lt_succ _), hbox 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)⟩
    | tail _ htl =>
      exact buildQuads_p_props etl itl (Nat.succ.inj hlen)
        (fun k hk1 hk2 => hch (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2))
        (fun k hk => hp_nn (k + 1) (Nat.succ_lt_succ hk))
        (fun k hk1 hk2 => hbox (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2))
        t htl

private theorem evalIntervalBranchesLo_eq_map (ib : List (QInterval × IntervalPlan)) :
    evalIntervalBranchesLo ib = ib.map (fun br => (br.1, evalIntervalPlanLo br.2)) := by
  induction ib with
  | nil => rfl
  | cons br tl ih =>
    show (br.1, evalIntervalPlanLo br.2) :: evalIntervalBranchesLo tl =
         (br.1, evalIntervalPlanLo br.2) :: tl.map (fun br => (br.1, evalIntervalPlanLo br.2))
    rw [ih]

private theorem evalIntervalBranchesHi_eq_map (ib : List (QInterval × IntervalPlan)) :
    evalIntervalBranchesHi ib = ib.map (fun br => (br.1, evalIntervalPlanHi br.2)) := by
  induction ib with
  | nil => rfl
  | cons br tl ih =>
    show (br.1, evalIntervalPlanHi br.2) :: evalIntervalBranchesHi tl =
         (br.1, evalIntervalPlanHi br.2) :: tl.map (fun br => (br.1, evalIntervalPlanHi br.2))
    rw [ih]

/-- Theorem 2a (Backward-Induction Risk Interval Soundness on `Ω_D`):
    if `OmegaDCovers exact unc`, then `evalIntervalPlanLo unc ≤ evalGFormulaRisk exact ≤ evalIntervalPlanHi unc`. -/
theorem thm2_interval_mdp_backward_sound {exact : ContractTree} {unc : IntervalPlan}
    (hcov : OmegaDCovers exact unc) :
    RatQ.le (evalIntervalPlanLo unc) (evalGFormulaRisk exact) ∧
    RatQ.le (evalGFormulaRisk exact) (evalIntervalPlanHi unc) := by
  induction hcov with
  | terminal _ _ _ _ hy => exact hy
  | decision _ _ _ eb ib hlen hp_nn hp_sum hbox _ ih =>
    let qs := buildQuads eb ib hlen ih
    have hm := buildQuads_maps eb ib hlen ih
    have hp := buildQuads_p_props eb ib hlen ih hp_nn hbox
    have hsum_q : RatQ.eqv (crSumList (qs.map (fun t => t.2.2.2))) RatQ.one := by
      rw [hm.1]; exact hp_sum
    have hmono := eq4_simplex_box_value_interval_mono qs hsum_q
      (fun t ht => (hp t ht).1) (fun t ht => (hp t ht).2) hm.2.2.2.2
    rw [hm.2.1, hm.2.2.1, hm.2.2.2.1] at hmono
    show RatQ.le (evalSimplexBoxMin (evalIntervalBranchesLo ib)) (evalGFormulaBranches eb) ∧
         RatQ.le (evalGFormulaBranches eb) (evalSimplexBoxMax (evalIntervalBranchesHi ib))
    rw [evalIntervalBranchesLo_eq_map, evalIntervalBranchesHi_eq_map,
        CausalRepairCert.Proofs.ContractEligibility.evalGFormulaBranches_eq_crSumList]
    exact hmono

/-- Constructive Pillar 13 `QInterval` bound `[L_t(h,c), U_t(h,c)]` induced on `Ω_D`. -/
def evalIntervalPlanBound {exact : ContractTree} {unc : IntervalPlan}
    (hcov : OmegaDCovers exact unc) : QInterval :=
  let h := thm2_interval_mdp_backward_sound hcov
  ⟨evalIntervalPlanLo unc, evalIntervalPlanHi unc, RatQ.le_trans h.1 h.2⟩

/-- Theorem 2b (Simultaneous Selection Validity — Zero Post-Selection False Certification):
    on the joint coverage event `Ω_D` over ANY finite menu of candidate contracts, ANY
    data-dependent selector returning a member of the menu preserves `L ≤ q ≤ U`! -/
theorem thm2_selection_valid_any_selector
    (menu : List (ContractTree × IntervalPlan))
    (hOmega : ∀ pair, pair ∈ menu → OmegaDCovers pair.1 pair.2)
    (select : List (ContractTree × IntervalPlan) → Option (ContractTree × IntervalPlan))
    (hmem : ∀ chosen, select menu = some chosen → chosen ∈ menu)
    {chosen : ContractTree × IntervalPlan} (hsel : select menu = some chosen) :
    SelectionValidSpec (evalGFormulaRisk chosen.1)
      (evalIntervalPlanBound (hOmega chosen (hmem chosen hsel))) :=
  thm2_interval_mdp_backward_sound (hOmega chosen (hmem chosen hsel))

/-- Corollary (`Theorem 2`, Zero False-Certification Rate on `Ω_D`):
    if any selector picks a contract certified at `rLimit` (`U ≤ rLimit`), then its true
    causal risk satisfies `q_t(h, c*) ≤ rLimit`. -/
theorem thm2_zero_false_certification
    {exact : ContractTree} {unc : IntervalPlan} {rLimit : RatQ}
    (hcov : OmegaDCovers exact unc)
    (hcert : classifyVerdict (evalIntervalPlanLo unc) (evalIntervalPlanHi unc) rLimit = .certified) :
    RatQ.le (evalGFormulaRisk exact) rLimit := by
  unfold classifyVerdict at hcert
  cases hle : RatQ.bleRat (evalIntervalPlanHi unc) rLimit with
  | true =>
    exact RatQ.le_trans (thm2_interval_mdp_backward_sound hcov).2 ((RatQ.bleRat_iff _ _).mp hle)
  | false =>
    rw [hle] at hcert
    cases hlt : RatQ.bltRat rLimit (evalIntervalPlanLo unc) with
    | true => rw [hlt] at hcert; cases hcert
    | false => rw [hlt] at hcert; cases hcert

/-! ### 2. Three-Way Verdict Soundness & Trichotomy (`Sec. 2`) -/

theorem verdict_spec_sound (bound : QInterval) (rLimit : RatQ) :
    ThreeWayVerdictSpec bound rLimit
      (classifyVerdict bound.lo bound.hi rLimit = .certified)
      (classifyVerdict bound.lo bound.hi rLimit = .exceeds) := by
  unfold ThreeWayVerdictSpec classifyVerdict
  constructor
  · constructor
    · intro h
      cases h1 : RatQ.bleRat bound.hi rLimit with
      | true => exact (RatQ.bleRat_iff _ _).mp h1
      | false =>
        rw [h1] at h
        cases h2 : RatQ.bltRat rLimit bound.lo with
        | true => rw [h2] at h; cases h
        | false => rw [h2] at h; cases h
    · intro hle
      rw [(RatQ.bleRat_iff _ _).mpr hle]; rfl
  · constructor
    · intro h
      cases h1 : RatQ.bleRat bound.hi rLimit with
      | true => rw [h1] at h; cases h
      | false =>
        rw [h1] at h
        cases h2 : RatQ.bltRat rLimit bound.lo with
        | true => exact (RatQ.bltRat_iff _ _).mp h2
        | false => rw [h2] at h; cases h
    · intro hlt
      have hnot : RatQ.bleRat bound.hi rLimit = false :=
        bool_eq_false_of_not_true fun h1 =>
          crNot_le_of_lt (RatQ.lt_of_lt_of_le hlt bound.valid) ((RatQ.bleRat_iff _ _).mp h1)
      rw [hnot, (RatQ.bltRat_iff _ _).mpr hlt]; rfl

theorem verdict_exceeds_true_risk_gt {exact : ContractTree} {unc : IntervalPlan} {rLimit : RatQ}
    (hcov : OmegaDCovers exact unc)
    (hex : classifyVerdict (evalIntervalPlanLo unc) (evalIntervalPlanHi unc) rLimit = .exceeds) :
    RatQ.lt rLimit (evalGFormulaRisk exact) := by
  have hspec := verdict_spec_sound (evalIntervalPlanBound hcov) rLimit
  exact RatQ.lt_of_lt_of_le (hspec.2.mp hex) (thm2_interval_mdp_backward_sound hcov).1

/-- Unsampled-state `[0, 1]` enclosure is strictly `.unresolved` for any interior threshold
    `0 < rLimit < 1` (never falsely certifies!). -/
theorem unsampled_unit_box_unresolved (rLimit : RatQ)
    (h0 : RatQ.lt RatQ.zero rLimit) (h1 : RatQ.lt rLimit RatQ.one) :
    classifyVerdict crUnitBox.lo crUnitBox.hi rLimit = .unresolved := by
  unfold classifyVerdict crUnitBox
  have hb1 : RatQ.bleRat RatQ.one rLimit = false :=
    bool_eq_false_of_not_true fun h => crNot_le_of_lt h1 ((RatQ.bleRat_iff _ _).mp h)
  have hb2 : RatQ.bltRat rLimit RatQ.zero = false :=
    bool_eq_false_of_not_true fun h => crNot_le_of_lt h0 (RatQ.le_of_lt ((RatQ.bltRat_iff _ _).mp h))
  rw [hb1, hb2]; rfl

/-! ### 3. Closest-Certified Selector (`Eq. 5`) & Exact Edit-Distance Minimality (`Proposition 1`) -/

private theorem pickCloser_mem (a b : ScoredContract) :
    pickCloser a b = a ∨ pickCloser a b = b := by
  unfold pickCloser
  cases editKeyLe a.editKey b.editKey with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl

private theorem pickCloser_le_left (a b : ScoredContract) :
    editKeyLe (pickCloser a b).editKey a.editKey = true := by
  unfold pickCloser
  cases h : editKeyLe a.editKey b.editKey with
  | true => exact ProofHelpers.editKeyLe_refl_local a.editKey
  | false =>
    cases ProofHelpers.editKeyLe_total_local a.editKey b.editKey with
    | inl h1 => exact False.elim (Bool.noConfusion (h.symm.trans h1))
    | inr h2 => exact h2
where
  ProofHelpers.editKeyLe_refl_local := CausalRepairCert.Proofs.ContractEligibility.editKeyLe_refl
  ProofHelpers.editKeyLe_total_local := CausalRepairCert.Proofs.ContractEligibility.editKeyLe_total

private theorem pickCloser_le_right (a b : ScoredContract) :
    editKeyLe (pickCloser a b).editKey b.editKey = true := by
  unfold pickCloser
  cases h : editKeyLe a.editKey b.editKey with
  | true => exact h
  | false => exact CausalRepairCert.Proofs.ContractEligibility.editKeyLe_refl b.editKey

/-- Proposition 1 (Part 1 — Certified Closest Contract):
    `selectClosestCertified cands rLimit = some cStar` guarantees `cStar ∈ cands`,
    `cStar.eligible = true`, `cStar.riskBound.hi ≤ rLimit`, and `editKeyLe cStar c` for every
    other eligible certified candidate `c ∈ cands`. -/
theorem prop1_select_closest_certified_sound (cands : List ScoredContract) (rLimit : RatQ)
    {cStar : ScoredContract} (hsel : selectClosestCertified cands rLimit = some cStar) :
    cStar ∈ cands ∧
    cStar.eligible = true ∧
    RatQ.le cStar.riskBound.hi rLimit ∧
    (∀ c, c ∈ cands → c.eligible = true →
      classifyVerdict c.riskBound.lo c.riskBound.hi rLimit = .certified →
      editKeyLe cStar.editKey c.editKey = true) := by
  induction cands generalizing cStar with
  | nil => cases hsel
  | cons c rest ih =>
    unfold selectClosestCertified at hsel
    cases hok : (c.eligible && decide (classifyVerdict c.riskBound.lo c.riskBound.hi rLimit = .certified)) with
    | false =>
      rw [hok] at hsel
      have hres := ih hsel
      refine ⟨List.Mem.tail c hres.1, hres.2.1, hres.2.2.1, ?_⟩
      intro x hx hel hcert
      cases hx with
      | head =>
        have ht : (c.eligible && decide (classifyVerdict c.riskBound.lo c.riskBound.hi rLimit = .certified)) = true := by
          rw [hel, decide_eq_true hcert]; rfl
        exact False.elim (Bool.noConfusion (hok.symm.trans ht))
      | tail _ hmem => exact hres.2.2.2 x hmem hel hcert
    | true =>
      rw [hok] at hsel
      have hc_el : c.eligible = true := bool_and_left hok
      have hc_cert : classifyVerdict c.riskBound.lo c.riskBound.hi rLimit = .certified :=
        of_decide_eq_true (bool_and_right hok)
      have hc_hi : RatQ.le c.riskBound.hi rLimit :=
        (verdict_spec_sound c.riskBound rLimit).1.mp hc_cert
      cases hrest : selectClosestCertified rest rLimit with
      | none =>
        rw [hrest] at hsel
        have heq : c = cStar := Option.some.inj hsel
        subst heq
        refine ⟨List.Mem.head rest, hc_el, hc_hi, ?_⟩
        intro x hx hel hcert
        cases hx with
        | head => exact CausalRepairCert.Proofs.ContractEligibility.editKeyLe_refl c.editKey
        | tail _ hmem =>
          -- Impossible: if x ∈ rest were eligible & certified, selectClosestCertified rest ≠ none
          have hne : selectClosestCertified rest rLimit ≠ none := by
            clear hsel hc_el hc_cert hc_hi hok hrest ih
            induction rest with
            | nil => cases hmem
            | cons r rs ihr =>
              unfold selectClosestCertified
              cases hmem with
              | head =>
                have ht : (x.eligible && decide (classifyVerdict x.riskBound.lo x.riskBound.hi rLimit = .certified)) = true := by
                  rw [hel, decide_eq_true hcert]; rfl
                rw [ht]
                cases selectClosestCertified rs rLimit <;> intro h <;> cases h
              | tail _ hm =>
                have hne_rs := ihr hm
                cases (r.eligible && decide (classifyVerdict r.riskBound.lo r.riskBound.hi rLimit = .certified)) with
                | true =>
                  cases selectClosestCertified rs rLimit <;> intro h <;> cases h
                | false => exact hne_rs
          exact False.elim (hne hrest)
      | some best =>
        rw [hrest] at hsel
        have heq : pickCloser c best = cStar := Option.some.inj hsel
        have hbest := ih hrest
        subst heq
        have hmem_c : pickCloser c best ∈ c :: rest := by
          cases pickCloser_mem c best with
          | inl h => rw [h]; exact List.Mem.head rest
          | inr h => rw [h]; exact List.Mem.tail c hbest.1
        have hel_c : (pickCloser c best).eligible = true := by
          cases pickCloser_mem c best with
          | inl h => rw [h]; exact hc_el
          | inr h => rw [h]; exact hbest.2.1
        have hhi_c : RatQ.le (pickCloser c best).riskBound.hi rLimit := by
          cases pickCloser_mem c best with
          | inl h => rw [h]; exact hc_hi
          | inr h => rw [h]; exact hbest.2.2.1
        refine ⟨hmem_c, hel_c, hhi_c, ?_⟩
        intro x hx hel hcert
        cases hx with
        | head => exact pickCloser_le_left c best
        | tail _ hm =>
          exact CausalRepairCert.Proofs.ContractEligibility.editKeyLe_trans
            (pickCloser_le_right c best) (hbest.2.2.2 x hm hel hcert)

/-- Proposition 1 (Part 2 — Exact Problem 1 Edit-Distance Minimality):
    when `checkExactEditMinimal cands cStar.editKey.editDist rLimit = true` and `Ω_D` encloses
    every candidate's true risk `trueRisk c`, ANY eligible candidate whose TRUE risk is `≤ rLimit`
    must have `cStar.editKey.editDist ≤ c.editKey.editDist` — solving Problem 1 EXACTLY! -/
theorem prop1_exact_edit_distance_minimality
    (cands : List ScoredContract) (trueRisk : ScoredContract → RatQ) (rLimit : RatQ)
    {cStar : ScoredContract}
    (hsel : selectClosestCertified cands rLimit = some cStar)
    (hOmega : ∀ c, c ∈ cands → SelectionValidSpec (trueRisk c) c.riskBound)
    (hmin : checkExactEditMinimal cands cStar.editKey.editDist rLimit = true) :
    cStar.eligible = true ∧
    RatQ.le (trueRisk cStar) rLimit ∧
    (∀ c, c ∈ cands → c.eligible = true → RatQ.le (trueRisk c) rLimit →
      cStar.editKey.editDist ≤ c.editKey.editDist) := by
  have h1 := prop1_select_closest_certified_sound cands rLimit hsel
  have hstar_risk : RatQ.le (trueRisk cStar) rLimit :=
    RatQ.le_trans (hOmega cStar h1.1).2 h1.2.2.1
  refine ⟨h1.2.1, hstar_risk, ?_⟩
  intro c hc hel hrisk
  cases Nat.lt_or_ge c.editKey.editDist cStar.editKey.editDist with
  | inr hge => exact hge
  | inl hlt =>
    have hchk := checkAll_sound _ cands hmin c hc
    have hcond : (c.eligible && decide (c.editKey.editDist < cStar.editKey.editDist)) = true := by
      rw [hel, decide_eq_true hlt]; rfl
    rw [hcond] at hchk
    have hex : classifyVerdict c.riskBound.lo c.riskBound.hi rLimit = .exceeds :=
      of_decide_eq_true hchk
    have hgt : RatQ.lt rLimit c.riskBound.lo := (verdict_spec_sound c.riskBound rLimit).2.mp hex
    have htrue_gt : RatQ.lt rLimit (trueRisk c) :=
      RatQ.lt_of_lt_of_le hgt (hOmega c hc).1
    exact False.elim (crNot_le_of_lt htrue_gt hrisk)

/-- Bridge from `checkExactEditMinimal` directly to Tier-1 `EditMinimalitySpec`. -/
theorem prop1_edit_minimality_spec_bridge (cands : List ScoredContract) (dStar : Nat) (rLimit : RatQ)
    (hmin : checkExactEditMinimal cands dStar rLimit = true) :
    EditMinimalitySpec dStar
      ((cands.filter (fun c => c.eligible)).map (fun c => (c.editKey.editDist, c.riskBound)))
      rLimit := by
  intro item hmem hlt
  rcases crExists_of_mem_map hmem with ⟨c, hc_filt, hitem_eq⟩
  rcases List.mem_filter.mp hc_filt with ⟨hc_mem, hc_el⟩
  rw [← hitem_eq] at hlt ⊢
  have hchk := checkAll_sound _ cands hmin c hc_mem
  have hcond : (c.eligible && decide (c.editKey.editDist < dStar)) = true := by
    rw [hc_el, decide_eq_true hlt]; rfl
  rw [hcond] at hchk
  exact (verdict_spec_sound c.riskBound rLimit).2.mp (of_decide_eq_true hchk)

end CausalRepairCert.Proofs.SelectionValidity
