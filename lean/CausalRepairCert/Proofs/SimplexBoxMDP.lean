/-
  CausalRepairCert.Proofs.SimplexBoxMDP — Pillar 2 Proofs
  Exact rational simplex-box feasibility (`Eq. 3`), primal feasibility & global optimality of
  exact greedy-sorting LP over Pillar 13 `ConstellationCore.RatInterval.QInterval` (`Eq. 4`),
  tight `[L_j, U_j]` enclosure for EVERY feasible kernel `K ∈ K_j`, interval monotonicity
  under box widening (`RatInterval.subset`), and unsampled full-simplex `[0, 1]` enclosure.
-/
import Vendor.ConstellationCoreSingle
import CausalRepairCert.Spec.SecuritySpec
import CausalRepairCert.Spec.SimplexBoxMDP
import CausalRepairCert.Core

namespace CausalRepairCert.Proofs.SimplexBoxMDP

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.CertComb
open ConstellationCore.RatInterval
open CausalRepairCert.Core
open CausalRepairCert.Spec

/-! ### 1. Simplex-Box Feasibility Checker Soundness (`Eq. 3`) -/

theorem checkSimplexBoxFeasible_sound (boxes : List QInterval) :
    checkSimplexBoxFeasible boxes = true ↔ SimplexBoxListFeasible boxes := by
  unfold checkSimplexBoxFeasible SimplexBoxListFeasible
  constructor
  · intro h
    have h12 := bool_and_left h
    have h3 := (RatQ.bleRat_iff _ _).mp (bool_and_right h)
    have h1 := bool_and_left h12
    have h2 := (RatQ.bleRat_iff _ _).mp (bool_and_right h12)
    refine ⟨?_, h2, h3⟩
    intro b hb
    have hbm := checkAll_sound
      (fun x : QInterval => RatQ.bleRat RatQ.zero x.lo && RatQ.bleRat x.hi RatQ.one)
      boxes h1 b hb
    exact ⟨(RatQ.bleRat_iff _ _).mp (bool_and_left hbm),
           (RatQ.bleRat_iff _ _).mp (bool_and_right hbm)⟩
  · intro ⟨hall, hlo, hhi⟩
    have h1 : checkAll (fun x : QInterval => RatQ.bleRat RatQ.zero x.lo && RatQ.bleRat x.hi RatQ.one)
                boxes = true :=
      checkAll_complete _ boxes fun b hb => by
        have h := hall b hb
        rw [(RatQ.bleRat_iff _ _).mpr h.1, (RatQ.bleRat_iff _ _).mpr h.2]
        rfl
    rw [h1, (RatQ.bleRat_iff _ _).mpr hlo, (RatQ.bleRat_iff _ _).mpr hhi]
    rfl

/-! ### 2. Structural Descending-Sort Invariants (Zero `Quot.sound`, Zero `Classical.choice`) -/

/-- Descending order on `(box, value)` pairs: every tail value is `≤` the head value. -/
def SortedDescBV : List (QInterval × RatQ) → Prop
  | [] => True
  | x :: tl => (∀ y, y ∈ tl → RatQ.le y.2 x.2) ∧ SortedDescBV tl

/-- Structural insertion of a `(box, value, prob)` triple descending by `value`. -/
def insertDescBVP (item : QInterval × RatQ × RatQ) :
    List (QInterval × RatQ × RatQ) → List (QInterval × RatQ × RatQ)
  | [] => [item]
  | hd :: tl =>
    if RatQ.bleRat hd.2.1 item.2.1 then item :: hd :: tl
    else hd :: insertDescBVP item tl

/-- Structural insertion sort of `(box, value, prob)` triples descending by `value`. -/
def sortDescBVP : List (QInterval × RatQ × RatQ) → List (QInterval × RatQ × RatQ)
  | [] => []
  | x :: xs => insertDescBVP x (sortDescBVP xs)

def projBV (t : QInterval × RatQ × RatQ) : QInterval × RatQ := (t.1, t.2.1)

private theorem insertDescBVP_map_proj (x : QInterval × RatQ × RatQ)
    (xs : List (QInterval × RatQ × RatQ)) :
    (insertDescBVP x xs).map projBV = insertDescBV (projBV x) (xs.map projBV) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    unfold insertDescBVP
    cases h : RatQ.bleRat hd.2.1 x.2.1 with
    | true =>
      simp only [↓reduceIte, List.map_cons, insertDescBV, projBV, h]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, insertDescBV, projBV, h, ih]

private theorem sortDescBVP_map_proj (xs : List (QInterval × RatQ × RatQ)) :
    (sortDescBVP xs).map projBV = sortDescBV (xs.map projBV) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [sortDescBVP, List.map_cons, sortDescBV, insertDescBVP_map_proj, ih]

private theorem mem_insertDescBV {x y : QInterval × RatQ} {xs : List (QInterval × RatQ)}
    (h : y ∈ insertDescBV x xs) : y = x ∨ y ∈ xs := by
  induction xs with
  | nil =>
    cases h with
    | head => exact Or.inl rfl
    | tail _ hm => cases hm
  | cons hd tl ih =>
    unfold insertDescBV at h
    cases hcmp : RatQ.bleRat hd.2 x.2 with
    | true =>
      simp only [hcmp, ↓reduceIte] at h
      cases h with
      | head => exact Or.inl rfl
      | tail _ hm => exact Or.inr hm
    | false =>
      simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at h
      cases h with
      | head => exact Or.inr (List.Mem.head tl)
      | tail _ hm =>
        cases ih hm with
        | inl heq => exact Or.inl heq
        | inr htl => exact Or.inr (List.Mem.tail hd htl)

private theorem insertDescBV_sorted (x : QInterval × RatQ) (xs : List (QInterval × RatQ))
    (hs : SortedDescBV xs) : SortedDescBV (insertDescBV x xs) := by
  induction xs with
  | nil => exact ⟨(fun _ hm => nomatch hm), trivial⟩
  | cons hd tl ih =>
    unfold insertDescBV
    cases hcmp : RatQ.bleRat hd.2 x.2 with
    | true =>
      simp only [↓reduceIte]
      have hle : RatQ.le hd.2 x.2 := (RatQ.bleRat_iff hd.2 x.2).mp hcmp
      refine ⟨?_, hs⟩
      intro y hy
      cases hy with
      | head => exact hle
      | tail _ hm => exact RatQ.le_trans (hs.1 y hm) hle
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬ RatQ.le hd.2 x.2 := fun hle =>
        Bool.noConfusion (hcmp.symm.trans ((RatQ.bleRat_iff hd.2 x.2).mpr hle))
      have hxle : RatQ.le x.2 hd.2 := RatQ.le_of_lt (crLt_of_not_le hnot)
      refine ⟨?_, ih hs.2⟩
      intro y hy
      cases mem_insertDescBV hy with
      | inl heq => rw [heq]; exact hxle
      | inr hm => exact hs.1 y hm

theorem sortDescBV_sorted (xs : List (QInterval × RatQ)) : SortedDescBV (sortDescBV xs) := by
  induction xs with
  | nil => trivial
  | cons x tl ih => exact insertDescBV_sorted x (sortDescBV tl) ih

private theorem crSumList_insertDescBV_map (f : QInterval × RatQ → RatQ)
    (x : QInterval × RatQ) (xs : List (QInterval × RatQ)) :
    RatQ.eqv (crSumList ((insertDescBV x xs).map f))
             (RatQ.add (f x) (crSumList (xs.map f))) := by
  induction xs with
  | nil => exact RatQ.eqv_refl _
  | cons hd tl ih =>
    unfold insertDescBV
    cases RatQ.bleRat hd.2 x.2 with
    | true => exact RatQ.eqv_refl _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, crSumList]
      have h1 := crEqv_add_congr (RatQ.eqv_refl (f hd)) ih
      have h2 := RatQ.eqv_symm (crAdd_assoc (f hd) (f x) (crSumList (tl.map f)))
      have h3 := crEqv_add_congr (RatQ.add_comm_eqv (f hd) (f x)) (RatQ.eqv_refl (crSumList (tl.map f)))
      have h4 := crAdd_assoc (f x) (f hd) (crSumList (tl.map f))
      exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 h4))

private theorem crSumList_sortDescBV_map (f : QInterval × RatQ → RatQ)
    (xs : List (QInterval × RatQ)) :
    RatQ.eqv (crSumList ((sortDescBV xs).map f)) (crSumList (xs.map f)) := by
  induction xs with
  | nil => exact RatQ.eqv_refl RatQ.zero
  | cons x tl ih =>
    exact RatQ.eqv_trans (crSumList_insertDescBV_map f x (sortDescBV tl))
      (crEqv_add_congr (RatQ.eqv_refl (f x)) ih)

private theorem crSumList_insertDescBVP_map (f : QInterval × RatQ × RatQ → RatQ)
    (x : QInterval × RatQ × RatQ) (xs : List (QInterval × RatQ × RatQ)) :
    RatQ.eqv (crSumList ((insertDescBVP x xs).map f))
             (RatQ.add (f x) (crSumList (xs.map f))) := by
  induction xs with
  | nil => exact RatQ.eqv_refl _
  | cons hd tl ih =>
    unfold insertDescBVP
    cases RatQ.bleRat hd.2.1 x.2.1 with
    | true => exact RatQ.eqv_refl _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, crSumList]
      have h1 := crEqv_add_congr (RatQ.eqv_refl (f hd)) ih
      have h2 := RatQ.eqv_symm (crAdd_assoc (f hd) (f x) (crSumList (tl.map f)))
      have h3 := crEqv_add_congr (RatQ.add_comm_eqv (f hd) (f x)) (RatQ.eqv_refl (crSumList (tl.map f)))
      have h4 := crAdd_assoc (f x) (f hd) (crSumList (tl.map f))
      exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (RatQ.eqv_trans h3 h4))

private theorem crSumList_sortDescBVP_map (f : QInterval × RatQ × RatQ → RatQ)
    (xs : List (QInterval × RatQ × RatQ)) :
    RatQ.eqv (crSumList ((sortDescBVP xs).map f)) (crSumList (xs.map f)) := by
  induction xs with
  | nil => exact RatQ.eqv_refl RatQ.zero
  | cons x tl ih =>
    exact RatQ.eqv_trans (crSumList_insertDescBVP_map f x (sortDescBVP tl))
      (crEqv_add_congr (RatQ.eqv_refl (f x)) ih)

private theorem mem_insertDescBVP {x y : QInterval × RatQ × RatQ}
    {xs : List (QInterval × RatQ × RatQ)} (h : y ∈ insertDescBVP x xs) :
    y = x ∨ y ∈ xs := by
  induction xs with
  | nil =>
    cases h with
    | head => exact Or.inl rfl
    | tail _ hm => cases hm
  | cons hd tl ih =>
    unfold insertDescBVP at h
    cases hcmp : RatQ.bleRat hd.2.1 x.2.1 with
    | true =>
      simp only [hcmp, ↓reduceIte] at h
      cases h with
      | head => exact Or.inl rfl
      | tail _ hm => exact Or.inr hm
    | false =>
      simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at h
      cases h with
      | head => exact Or.inr (List.Mem.head tl)
      | tail _ hm =>
        cases ih hm with
        | inl heq => exact Or.inl heq
        | inr htl => exact Or.inr (List.Mem.tail hd htl)

private theorem mem_sortDescBVP_of_mem {y : QInterval × RatQ × RatQ}
    {xs : List (QInterval × RatQ × RatQ)} (h : y ∈ sortDescBVP xs) : y ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x tl ih =>
    cases mem_insertDescBVP h with
    | inl heq => rw [heq]; exact List.Mem.head tl
    | inr hm => exact List.Mem.tail x (ih hm)

/-! ### 3. Primal Feasibility of Greedy Allocator (`pMax ∈ K_j`) -/

private theorem greedyAllocSorted_dot_eqv (rem : RatQ) (xs : List (QInterval × RatQ)) :
    RatQ.eqv (crDotList (greedyAllocSorted rem xs) (xs.map Prod.snd))
             (greedyDotSorted rem xs) := by
  induction xs generalizing rem with
  | nil => exact RatQ.eqv_refl RatQ.zero
  | cons hd tl ih =>
    rcases hd with ⟨b, v⟩
    let addMass := RatQ.minQ rem (RatInterval.width b)
    have h1 : crDotList (greedyAllocSorted rem ((b, v) :: tl)) (((b, v) :: tl).map Prod.snd) =
              RatQ.add (RatQ.mul (RatQ.add b.lo addMass) v)
                       (crDotList (greedyAllocSorted (RatQ.sub rem addMass) tl) (tl.map Prod.snd)) := rfl
    have h2 : greedyDotSorted rem ((b, v) :: tl) =
              RatQ.add (RatQ.mul (RatQ.add b.lo addMass) v)
                       (greedyDotSorted (RatQ.sub rem addMass) tl) := rfl
    rw [h1, h2]
    exact crEqv_add_congr (RatQ.eqv_refl _) (ih (RatQ.sub rem addMass))

private theorem crAdd_sub_add_sub (a b c d : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.sub a b) (RatQ.sub c d))
             (RatQ.sub (RatQ.add a c) (RatQ.add b d)) := by
  have p1 : RatQ.eqv (RatQ.add (RatQ.add a (RatQ.neg b)) (RatQ.add c (RatQ.neg d)))
                     (RatQ.add (RatQ.add a c) (RatQ.add (RatQ.neg b) (RatQ.neg d))) := by
    have s1 := crAdd_assoc a (RatQ.neg b) (RatQ.add c (RatQ.neg d))
    have s2 : RatQ.eqv (RatQ.add (RatQ.neg b) (RatQ.add c (RatQ.neg d)))
                       (RatQ.add c (RatQ.add (RatQ.neg b) (RatQ.neg d))) :=
      RatQ.eqv_trans (RatQ.eqv_symm (crAdd_assoc (RatQ.neg b) c (RatQ.neg d)))
        (RatQ.eqv_trans (crEqv_add_congr (RatQ.add_comm_eqv (RatQ.neg b) c) (RatQ.eqv_refl (RatQ.neg d)))
          (crAdd_assoc c (RatQ.neg b) (RatQ.neg d)))
    exact RatQ.eqv_trans s1
      (RatQ.eqv_trans (crEqv_add_congr (RatQ.eqv_refl a) s2)
        (RatQ.eqv_symm (crAdd_assoc a c (RatQ.add (RatQ.neg b) (RatQ.neg d)))))
  exact RatQ.eqv_trans p1 (crEqv_add_congr (RatQ.eqv_refl (RatQ.add a c)) (RatQ.eqv_symm (crNeg_add b d)))

private theorem sumWidth_eqv_sub (xs : List (QInterval × RatQ)) :
    RatQ.eqv (crSumList (xs.map (fun bv => RatInterval.width bv.1)))
             (RatQ.sub (crSumList (xs.map (fun bv => bv.1.hi)))
                       (crSumList (xs.map (fun bv => bv.1.lo)))) := by
  induction xs with
  | nil => exact RatQ.eqv_symm (crSub_self RatQ.zero)
  | cons hd tl ih =>
    let a := hd.1.hi
    let b := hd.1.lo
    let sw := crSumList (tl.map (fun bv => RatInterval.width bv.1))
    let shi := crSumList (tl.map (fun bv => bv.1.hi))
    let slo := crSumList (tl.map (fun bv => bv.1.lo))
    have h1 : RatQ.eqv (RatQ.add (RatQ.sub a b) sw) (RatQ.add (RatQ.sub a b) (RatQ.sub shi slo)) :=
      crEqv_add_congr (RatQ.eqv_refl (RatQ.sub a b)) ih
    have h2 : RatQ.eqv (RatQ.add (RatQ.sub a b) (RatQ.sub shi slo)) (RatQ.sub (RatQ.add a shi) (RatQ.add b slo)) :=
      crAdd_sub_add_sub a b shi slo
    exact RatQ.eqv_trans h1 h2

private theorem greedyAllocSorted_length (rem : RatQ) (xs : List (QInterval × RatQ)) :
    (greedyAllocSorted rem xs).length = xs.length := by
  induction xs generalizing rem with
  | nil => rfl
  | cons _ tl ih => exact congrArg Nat.succ (ih _)

private theorem greedyAllocSorted_feasible (rem : RatQ) (xs : List (QInterval × RatQ))
    (hrem_nn : RatQ.le RatQ.zero rem)
    (hrem_le : RatQ.le rem (crSumList (xs.map (fun bv => RatInterval.width bv.1)))) :
    RatQ.eqv (crSumList (greedyAllocSorted rem xs))
             (RatQ.add (crSumList (xs.map (fun bv => bv.1.lo))) rem) ∧
    (∀ (i : Nat) (hi1 : i < (greedyAllocSorted rem xs).length) (hi2 : i < xs.length),
      RatInterval.contains (xs[i]'hi2).1 ((greedyAllocSorted rem xs)[i]'hi1)) := by
  induction xs generalizing rem with
  | nil =>
    have hzero : RatQ.eqv rem RatQ.zero := RatQ.le_antisymm_eqv hrem_le hrem_nn
    refine ⟨RatQ.eqv_trans (RatQ.eqv_symm (crZero_add RatQ.zero))
              (crEqv_add_congr (RatQ.eqv_refl RatQ.zero) (RatQ.eqv_symm hzero)),
            fun _ _ hi2 => False.elim (Nat.not_lt_zero _ hi2)⟩
  | cons hd tl ih =>
    let w := RatInterval.width hd.1
    let add := RatQ.minQ rem w
    let rem' := RatQ.sub rem add
    have hw_nn : RatQ.le RatQ.zero w := RatInterval.width_nonneg hd.1
    have hadd_nn : RatQ.le RatQ.zero add := by
      unfold add RatQ.minQ
      cases RatQ.bleRat rem w <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact hw_nn
      · exact hrem_nn
    have hadd_le_rem : RatQ.le add rem := RatQ.minQ_le_left rem w
    have hadd_le_w : RatQ.le add w := RatQ.minQ_le_right rem w
    have hrem'_nn : RatQ.le RatQ.zero rem' := (crSub_nonneg_iff add rem).mpr hadd_le_rem
    have hrem'_le : RatQ.le rem' (crSumList (tl.map (fun bv => RatInterval.width bv.1))) := by
      unfold rem' add RatQ.minQ
      cases hcmp : RatQ.bleRat rem w with
      | true =>
        simp only [↓reduceIte]
        have hzero : RatQ.eqv (RatQ.sub rem rem) RatQ.zero := crSub_self rem
        exact crLe_of_eqv_left hzero (crSumList_nonneg fun x hx => by
          rcases crExists_of_mem_map hx with ⟨bv, _, hbv⟩
          rw [← hbv]
          exact RatInterval.width_nonneg bv.1)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (crSub_le_iff_le_add rem w _).mpr
          (crLe_of_eqv_right hrem_le (RatQ.add_comm_eqv w _))
    have hih := ih rem' hrem'_nn hrem'_le
    have hsum :
        RatQ.eqv (RatQ.add (RatQ.add hd.1.lo add) (crSumList (greedyAllocSorted rem' tl)))
                 (RatQ.add (RatQ.add hd.1.lo (crSumList (tl.map (fun bv => bv.1.lo)))) rem) := by
      have s1 := crEqv_add_congr (RatQ.eqv_refl (RatQ.add hd.1.lo add)) hih.1
      have s2 : RatQ.eqv (RatQ.add (RatQ.add hd.1.lo add)
                                   (RatQ.add (crSumList (tl.map (fun bv => bv.1.lo))) rem'))
                         (RatQ.add (RatQ.add hd.1.lo (crSumList (tl.map (fun bv => bv.1.lo))))
                                   (RatQ.add add rem')) := by
        have p1 := crAdd_assoc hd.1.lo add (RatQ.add (crSumList (tl.map (fun bv => bv.1.lo))) rem')
        have p2 : RatQ.eqv (RatQ.add add (RatQ.add (crSumList (tl.map (fun bv => bv.1.lo))) rem'))
                           (RatQ.add (crSumList (tl.map (fun bv => bv.1.lo))) (RatQ.add add rem')) :=
          RatQ.eqv_trans (RatQ.eqv_symm (crAdd_assoc add _ rem'))
            (RatQ.eqv_trans (crEqv_add_congr (RatQ.add_comm_eqv add _) (RatQ.eqv_refl rem'))
              (crAdd_assoc _ add rem'))
        exact RatQ.eqv_trans p1
          (RatQ.eqv_trans (crEqv_add_congr (RatQ.eqv_refl hd.1.lo) p2)
            (RatQ.eqv_symm (crAdd_assoc hd.1.lo _ (RatQ.add add rem'))))
      have s3 : RatQ.eqv (RatQ.add add rem') rem :=
        RatQ.eqv_trans (RatQ.add_comm_eqv add rem') (crSub_add_cancel rem add)
      exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 (crEqv_add_congr (RatQ.eqv_refl _) s3))
    refine ⟨hsum, ?_⟩
    intro i hi1 hi2
    cases i with
    | zero =>
      refine ⟨crLe_of_eqv_left (RatQ.eqv_symm (crAdd_zero hd.1.lo))
                (RatQ.add_le_add (RatQ.le_refl hd.1.lo) hadd_nn), ?_⟩
      have hhi : RatQ.le (RatQ.add hd.1.lo add) (RatQ.add hd.1.lo w) :=
        RatQ.add_le_add (RatQ.le_refl hd.1.lo) hadd_le_w
      have hlo_w : RatQ.eqv (RatQ.add hd.1.lo w) hd.1.hi :=
        RatQ.eqv_trans (RatQ.add_comm_eqv hd.1.lo w) (crSub_add_cancel hd.1.hi hd.1.lo)
      exact crLe_of_eqv_right hhi hlo_w
    | succ k =>
      exact hih.2 k (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)

/-! ### 4. Constructive Global Optimality via `peelExcess` (Zero `Quot.sound`, Arbitrary `n`) -/

private def peelExcess (gap : RatQ) :
    List (QInterval × RatQ × RatQ) → List (QInterval × RatQ × RatQ)
  | [] => []
  | (b, v, p) :: tl =>
    let take := RatQ.minQ gap (RatQ.sub p b.lo)
    (b, v, RatQ.sub p take) :: peelExcess (RatQ.sub gap take) tl

private def sumExcess (xs : List (QInterval × RatQ × RatQ)) : RatQ :=
  crSumList (xs.map (fun t => RatQ.sub t.2.2 t.1.lo))

def dotBVP (xs : List (QInterval × RatQ × RatQ)) : RatQ :=
  crSumList (xs.map (fun t => RatQ.mul t.2.2 t.2.1))

private theorem peelExcess_map_proj (gap : RatQ) (xs : List (QInterval × RatQ × RatQ)) :
    (peelExcess gap xs).map projBV = xs.map projBV := by
  induction xs generalizing gap with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨b, v, p⟩
    simp only [peelExcess, List.map_cons, projBV, ih]

private theorem peelExcess_props (gap : RatQ) (vCap : RatQ) (xs : List (QInterval × RatQ × RatQ))
    (hgap_nn : RatQ.le RatQ.zero gap)
    (hgap_le : RatQ.le gap (sumExcess xs))
    (hboxes : ∀ t, t ∈ xs → RatInterval.contains t.1 t.2.2)
    (hvle : ∀ t, t ∈ xs → RatQ.le t.2.1 vCap) :
    (∀ t, t ∈ peelExcess gap xs → RatInterval.contains t.1 t.2.2) ∧
    RatQ.eqv (sumExcess (peelExcess gap xs)) (RatQ.sub (sumExcess xs) gap) ∧
    RatQ.le (dotBVP xs) (RatQ.add (dotBVP (peelExcess gap xs)) (RatQ.mul gap vCap)) := by
  induction xs generalizing gap with
  | nil =>
    have hgz : RatQ.eqv gap RatQ.zero := RatQ.le_antisymm_eqv hgap_le hgap_nn
    refine ⟨(fun _ hm => nomatch hm),
            RatQ.eqv_trans (RatQ.eqv_symm (crSub_self RatQ.zero))
              (crEqv_sub_congr (RatQ.eqv_refl RatQ.zero) (RatQ.eqv_symm hgz)), ?_⟩
    have hmul0 : RatQ.eqv (RatQ.mul gap vCap) RatQ.zero :=
      RatQ.eqv_trans (crEqv_mul_congr hgz (RatQ.eqv_refl vCap)) (crZero_mul vCap)
    have hadd0 : RatQ.eqv (RatQ.add RatQ.zero (RatQ.mul gap vCap)) RatQ.zero :=
      RatQ.eqv_trans (crZero_add _) hmul0
    exact RatQ.le_of_eqv (RatQ.eqv_symm hadd0)
  | cons hd tl ih =>
    rcases hd with ⟨b, v, p⟩
    have hbp := hboxes (b, v, p) (List.Mem.head tl)
    have hv_hd := hvle (b, v, p) (List.Mem.head tl)
    let avail := RatQ.sub p b.lo
    let take := RatQ.minQ gap avail
    let gap' := RatQ.sub gap take
    have hav_nn : RatQ.le RatQ.zero avail := (crSub_nonneg_iff b.lo p).mpr hbp.1
    have htake_nn : RatQ.le RatQ.zero take := by
      unfold take RatQ.minQ
      cases RatQ.bleRat gap avail <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact hav_nn
      · exact hgap_nn
    have htake_le_gap : RatQ.le take gap := RatQ.minQ_le_left gap avail
    have htake_le_av : RatQ.le take avail := RatQ.minQ_le_right gap avail
    have hgap'_nn : RatQ.le RatQ.zero gap' := (crSub_nonneg_iff take gap).mpr htake_le_gap
    have hgap'_le : RatQ.le gap' (sumExcess tl) := by
      unfold gap' take RatQ.minQ
      cases hcmp : RatQ.bleRat gap avail with
      | true =>
        simp only [↓reduceIte]
        exact crLe_of_eqv_left (crSub_self gap) (crSumList_nonneg fun x hx => by
          rcases crExists_of_mem_map hx with ⟨t, ht_mem, ht_eq⟩
          rw [← ht_eq]
          exact (crSub_nonneg_iff t.1.lo t.2.2).mpr (hboxes t (List.Mem.tail _ ht_mem)).1)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (crSub_le_iff_le_add gap avail (sumExcess tl)).mpr
          (crLe_of_eqv_right hgap_le (RatQ.add_comm_eqv avail (sumExcess tl)))
    have hih := ih gap' hgap'_nn hgap'_le
      (fun t ht => hboxes t (List.Mem.tail _ ht))
      (fun t ht => hvle t (List.Mem.tail _ ht))
    have hhead_box : RatInterval.contains b (RatQ.sub p take) := by
      constructor
      · have h1 := (crLe_sub_iff_add_le take p b.lo).mp htake_le_av
        exact (crLe_sub_iff_add_le b.lo p take).mpr (crLe_of_eqv_left (RatQ.add_comm_eqv b.lo take) h1)
      · have h1 : RatQ.le (RatQ.sub p take) p :=
          (crSub_le_iff_le_add p take p).mpr
            (crLe_of_eqv_left (RatQ.eqv_symm (crAdd_zero p))
              (RatQ.add_le_add (RatQ.le_refl p) htake_nn))
        exact RatQ.le_trans h1 hbp.2
    have hsum_eq :
        RatQ.eqv (RatQ.add (RatQ.sub (RatQ.sub p take) b.lo) (sumExcess (peelExcess gap' tl)))
                 (RatQ.sub (RatQ.add avail (sumExcess tl)) gap) := by
      have hhead_ex : RatQ.eqv (RatQ.sub (RatQ.sub p take) b.lo) (RatQ.sub avail take) := by
        have s1 := crAdd_assoc p (RatQ.neg take) (RatQ.neg b.lo)
        have s2 := crEqv_add_congr (RatQ.eqv_refl p) (RatQ.add_comm_eqv (RatQ.neg take) (RatQ.neg b.lo))
        have s3 := RatQ.eqv_symm (crAdd_assoc p (RatQ.neg b.lo) (RatQ.neg take))
        exact RatQ.eqv_trans s1 (RatQ.eqv_trans s2 s3)
      have h1 := crEqv_add_congr hhead_ex hih.2.1
      have hrearr : ∀ a t s g : RatQ,
          RatQ.eqv (RatQ.add (RatQ.sub a t) (RatQ.sub s (RatQ.sub g t)))
                   (RatQ.sub (RatQ.add a s) g) := by
        intro a t s g
        have hneg_sub : RatQ.eqv (RatQ.neg (RatQ.sub g t)) (RatQ.add (RatQ.neg g) t) := by
          have p1 := crNeg_add g (RatQ.neg t)
          rw [crNeg_neg] at p1
          exact p1
        have p2 := crEqv_add_congr (RatQ.eqv_refl (RatQ.sub a t))
                     (crEqv_add_congr (RatQ.eqv_refl s) hneg_sub)
        have p3 : RatQ.eqv (RatQ.add (RatQ.add a (RatQ.neg t)) (RatQ.add s (RatQ.add (RatQ.neg g) t)))
                           (RatQ.add (RatQ.add a s) (RatQ.add (RatQ.neg t) (RatQ.add (RatQ.neg g) t))) := by
          have q1 := crAdd_assoc a (RatQ.neg t) (RatQ.add s (RatQ.add (RatQ.neg g) t))
          have q2 : RatQ.eqv (RatQ.add (RatQ.neg t) (RatQ.add s (RatQ.add (RatQ.neg g) t)))
                             (RatQ.add s (RatQ.add (RatQ.neg t) (RatQ.add (RatQ.neg g) t))) :=
            RatQ.eqv_trans (RatQ.eqv_symm (crAdd_assoc (RatQ.neg t) s _))
              (RatQ.eqv_trans (crEqv_add_congr (RatQ.add_comm_eqv (RatQ.neg t) s) (RatQ.eqv_refl _))
                (crAdd_assoc s (RatQ.neg t) _))
          exact RatQ.eqv_trans q1 (RatQ.eqv_trans (crEqv_add_congr (RatQ.eqv_refl a) q2)
            (RatQ.eqv_symm (crAdd_assoc a s _)))
        have p4 : RatQ.eqv (RatQ.add (RatQ.neg t) (RatQ.add (RatQ.neg g) t)) (RatQ.neg g) := by
          have q1 := crEqv_add_congr (RatQ.eqv_refl (RatQ.neg t)) (RatQ.add_comm_eqv (RatQ.neg g) t)
          have q2 := RatQ.eqv_symm (crAdd_assoc (RatQ.neg t) t (RatQ.neg g))
          have q3 := crEqv_add_congr (RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg t) t) (crAdd_neg_self t))
                       (RatQ.eqv_refl (RatQ.neg g))
          exact RatQ.eqv_trans q1 (RatQ.eqv_trans q2 (RatQ.eqv_trans q3 (crZero_add (RatQ.neg g))))
        exact RatQ.eqv_trans p2 (RatQ.eqv_trans p3 (crEqv_add_congr (RatQ.eqv_refl _) p4))
      exact RatQ.eqv_trans h1 (hrearr avail take (sumExcess tl) gap)
    have hdot_le :
        RatQ.le (RatQ.add (RatQ.mul p v) (dotBVP tl))
                (RatQ.add (RatQ.add (RatQ.mul (RatQ.sub p take) v) (dotBVP (peelExcess gap' tl)))
                          (RatQ.mul gap vCap)) := by
      have hp_split : RatQ.eqv (RatQ.mul p v)
          (RatQ.add (RatQ.mul (RatQ.sub p take) v) (RatQ.mul take v)) :=
        RatQ.eqv_trans (crEqv_mul_congr (RatQ.eqv_symm (crSub_add_cancel p take)) (RatQ.eqv_refl v))
          (crAdd_mul (RatQ.sub p take) take v)
      have htake_v : RatQ.le (RatQ.mul take v) (RatQ.mul take vCap) :=
        RatQ.mul_le_mul_of_nonneg_left hv_hd htake_nn
      have hhead_le : RatQ.le (RatQ.mul p v)
          (RatQ.add (RatQ.mul (RatQ.sub p take) v) (RatQ.mul take vCap)) :=
        crLe_of_eqv_left hp_split (RatQ.add_le_add (RatQ.le_refl _) htake_v)
      have hcomb := RatQ.add_le_add hhead_le hih.2.2
      have hrearr :
          RatQ.eqv (RatQ.add (RatQ.add (RatQ.mul (RatQ.sub p take) v) (RatQ.mul take vCap))
                             (RatQ.add (dotBVP (peelExcess gap' tl)) (RatQ.mul gap' vCap)))
                   (RatQ.add (RatQ.add (RatQ.mul (RatQ.sub p take) v) (dotBVP (peelExcess gap' tl)))
                             (RatQ.mul gap vCap)) := by
        have p1 := crAdd_assoc (RatQ.mul (RatQ.sub p take) v) (RatQ.mul take vCap)
                     (RatQ.add (dotBVP (peelExcess gap' tl)) (RatQ.mul gap' vCap))
        have p2 : RatQ.eqv (RatQ.add (RatQ.mul take vCap)
                                     (RatQ.add (dotBVP (peelExcess gap' tl)) (RatQ.mul gap' vCap)))
                           (RatQ.add (dotBVP (peelExcess gap' tl))
                                     (RatQ.add (RatQ.mul take vCap) (RatQ.mul gap' vCap))) :=
          RatQ.eqv_trans (RatQ.eqv_symm (crAdd_assoc _ _ _))
            (RatQ.eqv_trans (crEqv_add_congr (RatQ.add_comm_eqv _ _) (RatQ.eqv_refl _))
              (crAdd_assoc _ _ _))
        have p3 : RatQ.eqv (RatQ.add (RatQ.mul take vCap) (RatQ.mul gap' vCap))
                           (RatQ.mul gap vCap) :=
          RatQ.eqv_trans (RatQ.eqv_symm (crAdd_mul take gap' vCap))
            (crEqv_mul_congr
              (RatQ.eqv_trans (RatQ.add_comm_eqv take gap') (crSub_add_cancel gap take))
              (RatQ.eqv_refl vCap))
        exact RatQ.eqv_trans p1
          (RatQ.eqv_trans (crEqv_add_congr (RatQ.eqv_refl _)
            (RatQ.eqv_trans p2 (crEqv_add_congr (RatQ.eqv_refl _) p3)))
            (RatQ.eqv_symm (crAdd_assoc _ _ _)))
      exact crLe_of_eqv_right hcomb hrearr
    refine ⟨?_, hsum_eq, hdot_le⟩
    intro t ht
    cases ht with
    | head => exact hhead_box
    | tail _ hm => exact hih.1 t hm

private theorem greedyDotSorted_zero (rem : RatQ) (hzero : RatQ.eqv rem RatQ.zero)
    (xs : List (QInterval × RatQ)) :
    RatQ.eqv (greedyDotSorted rem xs)
             (crSumList (xs.map (fun bv => RatQ.mul bv.1.lo bv.2))) := by
  induction xs generalizing rem with
  | nil => exact RatQ.eqv_refl RatQ.zero
  | cons hd tl ih =>
    let w := RatInterval.width hd.1
    have hw_nn : RatQ.le RatQ.zero w := RatInterval.width_nonneg hd.1
    have hrem_le_w : RatQ.le rem w := crLe_of_eqv_left hzero hw_nn
    have hmin_eq : RatQ.minQ rem w = rem := by
      unfold RatQ.minQ
      rw [(RatQ.bleRat_iff rem w).mpr hrem_le_w]
      rfl
    have hsub_zero : RatQ.eqv (RatQ.sub rem (RatQ.minQ rem w)) RatQ.zero := by
      rw [hmin_eq]
      exact crSub_self rem
    have hhead_eq : RatQ.eqv (RatQ.mul (RatQ.add hd.1.lo (RatQ.minQ rem w)) hd.2)
                             (RatQ.mul hd.1.lo hd.2) := by
      rw [hmin_eq]
      exact crEqv_mul_congr
        (RatQ.eqv_trans (crEqv_add_congr (RatQ.eqv_refl hd.1.lo) hzero) (crAdd_zero hd.1.lo))
        (RatQ.eqv_refl hd.2)
    exact crEqv_add_congr hhead_eq (ih _ hsub_zero)

private theorem dotBVP_le_lo_add_excess_mul (vCap : RatQ) (xs : List (QInterval × RatQ × RatQ))
    (hboxes : ∀ t, t ∈ xs → RatInterval.contains t.1 t.2.2)
    (hvle : ∀ t, t ∈ xs → RatQ.le t.2.1 vCap) :
    RatQ.le (dotBVP xs)
            (RatQ.add (crSumList (xs.map (fun t => RatQ.mul t.1.lo t.2.1)))
                      (RatQ.mul (sumExcess xs) vCap)) := by
  induction xs with
  | nil =>
    have h0 := crZero_mul vCap
    exact RatQ.le_of_eqv (RatQ.eqv_symm (RatQ.eqv_trans (crZero_add _) h0))
  | cons hd tl ih =>
    rcases hd with ⟨b, v, p⟩
    have hbp := hboxes (b, v, p) (List.Mem.head tl)
    have hv_hd := hvle (b, v, p) (List.Mem.head tl)
    have hih := ih (fun t ht => hboxes t (List.Mem.tail _ ht))
                   (fun t ht => hvle t (List.Mem.tail _ ht))
    have hd_nn : RatQ.le RatQ.zero (RatQ.sub p b.lo) := (crSub_nonneg_iff b.lo p).mpr hbp.1
    have hp_split : RatQ.eqv (RatQ.mul p v)
        (RatQ.add (RatQ.mul b.lo v) (RatQ.mul (RatQ.sub p b.lo) v)) :=
      RatQ.eqv_trans
        (crEqv_mul_congr
          (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.add_comm_eqv b.lo (RatQ.sub p b.lo))
            (crSub_add_cancel p b.lo)))
          (RatQ.eqv_refl v))
        (crAdd_mul b.lo (RatQ.sub p b.lo) v)
    have hhead_le : RatQ.le (RatQ.mul p v)
        (RatQ.add (RatQ.mul b.lo v) (RatQ.mul (RatQ.sub p b.lo) vCap)) :=
      crLe_of_eqv_left hp_split
        (RatQ.add_le_add (RatQ.le_refl _) (RatQ.mul_le_mul_of_nonneg_left hv_hd hd_nn))
    have hcomb := RatQ.add_le_add hhead_le hih
    have hrearr :
        RatQ.eqv (RatQ.add (RatQ.add (RatQ.mul b.lo v) (RatQ.mul (RatQ.sub p b.lo) vCap))
                           (RatQ.add (crSumList (tl.map (fun t => RatQ.mul t.1.lo t.2.1)))
                                     (RatQ.mul (sumExcess tl) vCap)))
                 (RatQ.add (RatQ.add (RatQ.mul b.lo v)
                                     (crSumList (tl.map (fun t => RatQ.mul t.1.lo t.2.1))))
                           (RatQ.mul (RatQ.add (RatQ.sub p b.lo) (sumExcess tl)) vCap)) := by
      have p1 := crAdd_assoc (RatQ.mul b.lo v) (RatQ.mul (RatQ.sub p b.lo) vCap)
                   (RatQ.add (crSumList (tl.map (fun t => RatQ.mul t.1.lo t.2.1)))
                             (RatQ.mul (sumExcess tl) vCap))
      have p2 : RatQ.eqv (RatQ.add (RatQ.mul (RatQ.sub p b.lo) vCap)
                                   (RatQ.add (crSumList (tl.map (fun t => RatQ.mul t.1.lo t.2.1)))
                                             (RatQ.mul (sumExcess tl) vCap)))
                         (RatQ.add (crSumList (tl.map (fun t => RatQ.mul t.1.lo t.2.1)))
                                   (RatQ.add (RatQ.mul (RatQ.sub p b.lo) vCap)
                                             (RatQ.mul (sumExcess tl) vCap))) :=
        RatQ.eqv_trans (RatQ.eqv_symm (crAdd_assoc _ _ _))
          (RatQ.eqv_trans (crEqv_add_congr (RatQ.add_comm_eqv _ _) (RatQ.eqv_refl _))
            (crAdd_assoc _ _ _))
      have p3 := RatQ.eqv_symm (crAdd_mul (RatQ.sub p b.lo) (sumExcess tl) vCap)
      exact RatQ.eqv_trans p1
        (RatQ.eqv_trans (crEqv_add_congr (RatQ.eqv_refl (RatQ.mul b.lo v))
          (RatQ.eqv_trans p2 (crEqv_add_congr (RatQ.eqv_refl _) p3)))
          (RatQ.eqv_symm (crAdd_assoc _ _ _)))
    exact crLe_of_eqv_right hcomb hrearr

/-- Clean induction on `bvs : List (QInterval × RatQ)` so `peelExcess` matches `ih` directly! -/
private theorem greedyDotSorted_optimal_gen :
    ∀ (bvs : List (QInterval × RatQ)) (xs : List (QInterval × RatQ × RatQ)) (rem : RatQ),
      xs.map projBV = bvs →
      SortedDescBV bvs →
      RatQ.le RatQ.zero rem →
      RatQ.eqv (sumExcess xs) rem →
      (∀ t, t ∈ xs → RatInterval.contains t.1 t.2.2) →
      RatQ.le (dotBVP xs) (greedyDotSorted rem bvs)
  | [], [], _, _, _, _, _, _ => RatQ.le_refl RatQ.zero
  | [], _ :: _, _, heq, _, _, _, _ => nomatch heq
  | _ :: _, [], _, heq, _, _, _, _ => nomatch heq
  | (b0, v0) :: btl, (b, v, p) :: tl, rem, heq, hsort, hrem_nn, hsum, hboxes => by
    have hhd_eq : (b, v) = (b0, v0) := (List.cons.inj heq).1
    have htl_eq : tl.map projBV = btl := (List.cons.inj heq).2
    have hb_eq : b = b0 := congrArg Prod.fst hhd_eq
    have hv_eq : v = v0 := congrArg Prod.snd hhd_eq
    subst hb_eq
    subst hv_eq
    have hbp := hboxes (b, v, p) (List.Mem.head tl)
    have hv_tl : ∀ t, t ∈ tl → RatQ.le t.2.1 v := by
      intro t ht
      have hm : projBV t ∈ btl := htl_eq ▸ crMem_map_of_mem projBV ht
      exact hsort.1 (projBV t) hm
    let w := RatInterval.width b
    let d_p := RatQ.sub p b.lo
    have hdp_le_w : RatQ.le d_p w := crSub_le_sub hbp.2 (RatQ.le_refl b.lo)
    cases hcmp : RatQ.bleRat rem w with
    | true =>
      have hmin : RatQ.minQ rem w = rem := by unfold RatQ.minQ; rw [hcmp]; rfl
      have hrem'_zero : RatQ.eqv (RatQ.sub rem (RatQ.minQ rem w)) RatQ.zero := by
        rw [hmin]; exact crSub_self rem
      have htail_g := greedyDotSorted_zero (RatQ.sub rem (RatQ.minQ rem w)) hrem'_zero btl
      have htail_le := dotBVP_le_lo_add_excess_mul v tl
        (fun t ht => hboxes t (List.Mem.tail _ ht)) hv_tl
      have hmap_lo :
          btl.map (fun bv => RatQ.mul bv.1.lo bv.2) =
          tl.map (fun t => RatQ.mul t.1.lo t.2.1) := by
        rw [← htl_eq, List.map_map]; rfl
      have hp_split : RatQ.eqv (RatQ.mul p v)
          (RatQ.add (RatQ.mul b.lo v) (RatQ.mul d_p v)) :=
        RatQ.eqv_trans
          (crEqv_mul_congr
            (RatQ.eqv_symm (RatQ.eqv_trans (RatQ.add_comm_eqv b.lo d_p) (crSub_add_cancel p b.lo)))
            (RatQ.eqv_refl v))
          (crAdd_mul b.lo d_p v)
      have hlhs_le :
          RatQ.le (RatQ.add (RatQ.mul p v) (dotBVP tl))
                  (RatQ.add (RatQ.add (RatQ.mul b.lo v) (RatQ.mul d_p v))
                            (RatQ.add (crSumList (tl.map (fun t => RatQ.mul t.1.lo t.2.1)))
                                      (RatQ.mul (sumExcess tl) v))) :=
        RatQ.add_le_add (RatQ.le_of_eqv hp_split) htail_le
      have hrhs_eqv :
          RatQ.eqv (RatQ.add (RatQ.add (RatQ.mul b.lo v) (RatQ.mul d_p v))
                             (RatQ.add (crSumList (tl.map (fun t => RatQ.mul t.1.lo t.2.1)))
                                       (RatQ.mul (sumExcess tl) v)))
                   (greedyDotSorted rem ((b, v) :: btl)) := by
        have hstep1 :
            RatQ.eqv (RatQ.add (RatQ.add (RatQ.mul b.lo v) (RatQ.mul d_p v))
                               (RatQ.add (crSumList (tl.map (fun t => RatQ.mul t.1.lo t.2.1)))
                                         (RatQ.mul (sumExcess tl) v)))
                     (RatQ.add (RatQ.add (RatQ.mul b.lo v)
                                         (RatQ.add (RatQ.mul d_p v) (RatQ.mul (sumExcess tl) v)))
                               (crSumList (tl.map (fun t => RatQ.mul t.1.lo t.2.1)))) := by
          have q1 := crAdd_assoc (RatQ.mul b.lo v) (RatQ.mul d_p v)
                       (RatQ.add (crSumList (tl.map (fun t => RatQ.mul t.1.lo t.2.1)))
                                 (RatQ.mul (sumExcess tl) v))
          have q2 := crEqv_add_congr (RatQ.eqv_refl (RatQ.mul d_p v))
                       (RatQ.add_comm_eqv (crSumList (tl.map (fun t => RatQ.mul t.1.lo t.2.1)))
                         (RatQ.mul (sumExcess tl) v))
          have q3 := RatQ.eqv_symm (crAdd_assoc (RatQ.mul d_p v) (RatQ.mul (sumExcess tl) v)
                       (crSumList (tl.map (fun t => RatQ.mul t.1.lo t.2.1))))
          have q4 := RatQ.eqv_symm (crAdd_assoc (RatQ.mul b.lo v)
                       (RatQ.add (RatQ.mul d_p v) (RatQ.mul (sumExcess tl) v))
                       (crSumList (tl.map (fun t => RatQ.mul t.1.lo t.2.1))))
          exact RatQ.eqv_trans q1
            (RatQ.eqv_trans (crEqv_add_congr (RatQ.eqv_refl _) (RatQ.eqv_trans q2 q3)) q4)
        have hhead_merge :
            RatQ.eqv (RatQ.add (RatQ.mul b.lo v)
                               (RatQ.add (RatQ.mul d_p v) (RatQ.mul (sumExcess tl) v)))
                     (RatQ.mul (RatQ.add b.lo (RatQ.minQ rem w)) v) := by
          rw [hmin]
          have h1 := crEqv_add_congr (RatQ.eqv_refl (RatQ.mul b.lo v))
                       (RatQ.eqv_trans (RatQ.eqv_symm (crAdd_mul d_p (sumExcess tl) v))
                         (crEqv_mul_congr hsum (RatQ.eqv_refl v)))
          exact RatQ.eqv_trans h1 (RatQ.eqv_symm (crAdd_mul b.lo rem v))
        have htail_back :
            RatQ.eqv (crSumList (tl.map (fun t => RatQ.mul t.1.lo t.2.1)))
                     (greedyDotSorted (RatQ.sub rem (RatQ.minQ rem w)) btl) := by
          rw [← hmap_lo]
          exact RatQ.eqv_symm htail_g
        exact RatQ.eqv_trans hstep1 (crEqv_add_congr hhead_merge htail_back)
      exact crLe_of_eqv_right hlhs_le hrhs_eqv
    | false =>
      have hmin : RatQ.minQ rem w = w := by unfold RatQ.minQ; rw [hcmp]; rfl
      have hw_le_rem : RatQ.le w rem :=
        RatQ.le_of_lt (crLt_of_not_le fun h => Bool.noConfusion (hcmp.symm.trans ((RatQ.bleRat_iff rem w).mpr h)))
      let gap := RatQ.sub w d_p
      let rem' := RatQ.sub rem w
      have hgap_nn : RatQ.le RatQ.zero gap := (crSub_nonneg_iff d_p w).mpr hdp_le_w
      have hrem'_nn : RatQ.le RatQ.zero rem' := (crSub_nonneg_iff w rem).mpr hw_le_rem
      have hgap_le_tl : RatQ.le gap (sumExcess tl) := by
        have h1 : RatQ.le w (RatQ.add d_p (sumExcess tl)) := crLe_of_eqv_right hw_le_rem (RatQ.eqv_symm hsum)
        exact (crSub_le_iff_le_add w d_p (sumExcess tl)).mpr
          (crLe_of_eqv_right h1 (RatQ.add_comm_eqv d_p (sumExcess tl)))
      have hpeel := peelExcess_props gap v tl hgap_nn hgap_le_tl
        (fun t ht => hboxes t (List.Mem.tail _ ht)) hv_tl
      have htl'_proj : (peelExcess gap tl).map projBV = btl := by
        rw [peelExcess_map_proj, htl_eq]
      have htl'_sum : RatQ.eqv (sumExcess (peelExcess gap tl)) rem' := by
        have hstep : RatQ.eqv (RatQ.sub (sumExcess tl) (RatQ.sub w d_p))
                              (RatQ.sub (RatQ.add d_p (sumExcess tl)) w) := by
          have hneg : RatQ.eqv (RatQ.neg (RatQ.sub w d_p)) (RatQ.add (RatQ.neg w) d_p) := by
            have p1 := crNeg_add w (RatQ.neg d_p)
            rw [crNeg_neg] at p1
            exact p1
          have p2 := crEqv_add_congr (RatQ.eqv_refl (sumExcess tl)) hneg
          have p3 := RatQ.eqv_symm (crAdd_assoc (sumExcess tl) (RatQ.neg w) d_p)
          have p4 := RatQ.add_comm_eqv (RatQ.add (sumExcess tl) (RatQ.neg w)) d_p
          have p5 := RatQ.eqv_symm (crAdd_assoc d_p (sumExcess tl) (RatQ.neg w))
          exact RatQ.eqv_trans p2 (RatQ.eqv_trans p3 (RatQ.eqv_trans p4 p5))
        exact RatQ.eqv_trans hpeel.2.1 (RatQ.eqv_trans hstep (crEqv_sub_congr hsum (RatQ.eqv_refl w)))
      have hih := greedyDotSorted_optimal_gen btl (peelExcess gap tl) rem'
        htl'_proj hsort.2 hrem'_nn htl'_sum hpeel.1
      have h1 := RatQ.add_le_add (RatQ.le_refl (RatQ.mul p v)) hpeel.2.2
      have hp_gap : RatQ.eqv (RatQ.add p gap) (RatQ.add b.lo w) := by
        have hneg : RatQ.eqv (RatQ.neg d_p) (RatQ.add (RatQ.neg p) b.lo) := by
          have q1 := crNeg_add p (RatQ.neg b.lo)
          rw [crNeg_neg] at q1
          exact q1
        have q2 := crEqv_add_congr (RatQ.eqv_refl p) (crEqv_add_congr (RatQ.eqv_refl w) hneg)
        have q3 : RatQ.eqv (RatQ.add p (RatQ.add w (RatQ.add (RatQ.neg p) b.lo)))
                           (RatQ.add (RatQ.add p (RatQ.neg p)) (RatQ.add w b.lo)) := by
          have r1 := crEqv_add_congr (RatQ.eqv_refl w) (RatQ.add_comm_eqv (RatQ.neg p) b.lo)
          have r2 := RatQ.eqv_symm (crAdd_assoc w b.lo (RatQ.neg p))
          have r3 := RatQ.add_comm_eqv (RatQ.add w b.lo) (RatQ.neg p)
          have r4 := crEqv_add_congr (RatQ.eqv_refl p) (RatQ.eqv_trans r1 (RatQ.eqv_trans r2 r3))
          have r5 := RatQ.eqv_symm (crAdd_assoc p (RatQ.neg p) (RatQ.add w b.lo))
          exact RatQ.eqv_trans r4 r5
        have q4 := RatQ.eqv_trans (crEqv_add_congr (crAdd_neg_self p) (RatQ.add_comm_eqv w b.lo))
                     (crZero_add (RatQ.add b.lo w))
        exact RatQ.eqv_trans q2 (RatQ.eqv_trans q3 q4)
      have hrearr :
          RatQ.eqv (RatQ.add (RatQ.mul p v)
                             (RatQ.add (dotBVP (peelExcess gap tl)) (RatQ.mul gap v)))
                   (RatQ.add (RatQ.mul (RatQ.add b.lo (RatQ.minQ rem w)) v)
                             (dotBVP (peelExcess gap tl))) := by
        rw [hmin]
        have r1 := crEqv_add_congr (RatQ.eqv_refl (RatQ.mul p v))
                     (RatQ.add_comm_eqv (dotBVP (peelExcess gap tl)) (RatQ.mul gap v))
        have r2 := RatQ.eqv_symm (crAdd_assoc (RatQ.mul p v) (RatQ.mul gap v) (dotBVP (peelExcess gap tl)))
        have r3 := crEqv_add_congr
                     (RatQ.eqv_trans (RatQ.eqv_symm (crAdd_mul p gap v))
                       (crEqv_mul_congr hp_gap (RatQ.eqv_refl v)))
                     (RatQ.eqv_refl (dotBVP (peelExcess gap tl)))
        exact RatQ.eqv_trans r1 (RatQ.eqv_trans r2 r3)
      have h2 := crLe_of_eqv_right h1 hrearr
      have h3 : RatQ.le (RatQ.add (RatQ.mul (RatQ.add b.lo (RatQ.minQ rem w)) v)
                                  (dotBVP (peelExcess gap tl)))
                        (greedyDotSorted rem ((b, v) :: btl)) := by
        show RatQ.le _ (RatQ.add (RatQ.mul (RatQ.add b.lo (RatQ.minQ rem w)) v)
                                 (greedyDotSorted (RatQ.sub rem (RatQ.minQ rem w)) btl))
        rw [hmin]
        exact RatQ.add_le_add (RatQ.le_refl _) hih
      exact RatQ.le_trans h2 h3

/-! ### 5. Main Pillar 2 Theorems: Soundness, Tightness, Valid `QInterval` & Monotonicity -/

private theorem sumExcess_eqv_sub (xs : List (QInterval × RatQ × RatQ)) :
    RatQ.eqv (sumExcess xs)
             (RatQ.sub (crSumList (xs.map (fun t => t.2.2)))
                       (crSumList (xs.map (fun t => t.1.lo)))) := by
  induction xs with
  | nil => exact RatQ.eqv_symm (crSub_self RatQ.zero)
  | cons hd tl ih =>
    have h1 := crEqv_add_congr (RatQ.eqv_refl (RatQ.sub hd.2.2 hd.1.lo)) ih
    have hrearr : ∀ a b c d : RatQ,
        RatQ.eqv (RatQ.add (RatQ.sub a b) (RatQ.sub c d))
                 (RatQ.sub (RatQ.add a c) (RatQ.add b d)) := by
      intro a b c d
      have p1 : RatQ.eqv (RatQ.add (RatQ.add a (RatQ.neg b)) (RatQ.add c (RatQ.neg d)))
                         (RatQ.add (RatQ.add a c) (RatQ.add (RatQ.neg b) (RatQ.neg d))) := by
        have s1 := crAdd_assoc a (RatQ.neg b) (RatQ.add c (RatQ.neg d))
        have s2 : RatQ.eqv (RatQ.add (RatQ.neg b) (RatQ.add c (RatQ.neg d)))
                           (RatQ.add c (RatQ.add (RatQ.neg b) (RatQ.neg d))) :=
          RatQ.eqv_trans (RatQ.eqv_symm (crAdd_assoc (RatQ.neg b) c (RatQ.neg d)))
            (RatQ.eqv_trans (crEqv_add_congr (RatQ.add_comm_eqv (RatQ.neg b) c) (RatQ.eqv_refl (RatQ.neg d)))
              (crAdd_assoc c (RatQ.neg b) (RatQ.neg d)))
        exact RatQ.eqv_trans s1
          (RatQ.eqv_trans (crEqv_add_congr (RatQ.eqv_refl a) s2)
            (RatQ.eqv_symm (crAdd_assoc a c (RatQ.add (RatQ.neg b) (RatQ.neg d)))))
      exact RatQ.eqv_trans p1 (crEqv_add_congr (RatQ.eqv_refl (RatQ.add a c)) (RatQ.eqv_symm (crNeg_add b d)))
    exact RatQ.eqv_trans h1 (hrearr _ _ _ _)

/-- Exact greedy-sort maximization soundness (`Eq. 4`): for EVERY feasible kernel `p ∈ K_j`,
    `<p, v> ≤ evalSimplexBoxMax bvs`. -/
theorem eq4_simplex_box_max_sound (xs : List (QInterval × RatQ × RatQ))
    (hp_sum : RatQ.eqv (crSumList (xs.map (fun t => t.2.2))) RatQ.one)
    (hboxes : ∀ t, t ∈ xs → RatInterval.contains t.1 t.2.2) :
    RatQ.le (dotBVP xs) (evalSimplexBoxMax (xs.map projBV)) := by
  let xsS := sortDescBVP xs
  let bvs := xs.map projBV
  let bvsS := sortDescBV bvs
  have hproj : xsS.map projBV = bvsS := sortDescBVP_map_proj xs
  have hsort : SortedDescBV bvsS := sortDescBV_sorted bvs
  have hboxesS : ∀ t, t ∈ xsS → RatInterval.contains t.1 t.2.2 :=
    fun t ht => hboxes t (mem_sortDescBVP_of_mem ht)
  have hdot_eqv : RatQ.eqv (dotBVP xs) (dotBVP xsS) :=
    RatQ.eqv_symm (crSumList_sortDescBVP_map (fun t => RatQ.mul t.2.2 t.2.1) xs)
  have hsum_pS : RatQ.eqv (crSumList (xsS.map (fun t => t.2.2))) RatQ.one :=
    RatQ.eqv_trans (crSumList_sortDescBVP_map (fun t => t.2.2) xs) hp_sum
  have hlo_map : bvsS.map (fun bv => bv.1.lo) = xsS.map (fun t => t.1.lo) := by
    rw [← hproj, List.map_map]; rfl
  have hsum_ex : RatQ.eqv (sumExcess xsS) (boxRemMass bvsS) := by
    unfold boxRemMass
    rw [hlo_map]
    exact RatQ.eqv_trans (sumExcess_eqv_sub xsS) (crEqv_sub_congr hsum_pS (RatQ.eqv_refl _))
  have hrem_nn : RatQ.le RatQ.zero (boxRemMass bvsS) := by
    have hnn : RatQ.le RatQ.zero (sumExcess xsS) :=
      crSumList_nonneg fun x hx => by
        rcases crExists_of_mem_map hx with ⟨t, ht_mem, ht_eq⟩
        rw [← ht_eq]
        exact (crSub_nonneg_iff t.1.lo t.2.2).mpr (hboxesS t ht_mem).1
    exact crLe_of_eqv_right hnn hsum_ex
  exact crLe_of_eqv_left hdot_eqv
    (greedyDotSorted_optimal_gen bvsS xsS (boxRemMass bvsS) hproj hsort hrem_nn hsum_ex hboxesS)

/-- Exact greedy-sort minimization soundness (`Eq. 4`): for EVERY feasible kernel `p ∈ K_j`,
    `evalSimplexBoxMin bvs ≤ <p, v>`. -/
theorem eq4_simplex_box_min_sound (xs : List (QInterval × RatQ × RatQ))
    (hp_sum : RatQ.eqv (crSumList (xs.map (fun t => t.2.2))) RatQ.one)
    (hboxes : ∀ t, t ∈ xs → RatInterval.contains t.1 t.2.2) :
    RatQ.le (evalSimplexBoxMin (xs.map projBV)) (dotBVP xs) := by
  let xsNeg := xs.map (fun t => (t.1, RatQ.neg t.2.1, t.2.2))
  have hp_neg : RatQ.eqv (crSumList (xsNeg.map (fun t => t.2.2))) RatQ.one := by
    have hm : xsNeg.map (fun t => t.2.2) = xs.map (fun t => t.2.2) := by
      rw [List.map_map]; rfl
    rw [hm]; exact hp_sum
  have hboxes_neg : ∀ t, t ∈ xsNeg → RatInterval.contains t.1 t.2.2 := by
    intro t ht
    rcases crExists_of_mem_map ht with ⟨u, hu, heq⟩
    rw [← heq]
    exact hboxes u hu
  have hmax := eq4_simplex_box_max_sound xsNeg hp_neg hboxes_neg
  have hproj_neg : xsNeg.map projBV = (xs.map projBV).map (fun bv => (bv.1, RatQ.neg bv.2)) := by
    rw [List.map_map, List.map_map]; rfl
  rw [hproj_neg] at hmax
  have hdot_neg : RatQ.eqv (dotBVP xsNeg) (RatQ.neg (dotBVP xs)) := by
    clear hp_sum hboxes hp_neg hboxes_neg hmax hproj_neg
    induction xs with
    | nil => exact RatQ.eqv_refl RatQ.zero
    | cons hd tl ih =>
      exact RatQ.eqv_trans (crEqv_add_congr (crMul_neg hd.2.2 hd.2.1) ih)
        (RatQ.eqv_symm (crNeg_add _ _))
  have h1 := RatQ.neg_le_neg (crLe_of_eqv_left (RatQ.eqv_symm hdot_neg) hmax)
  rw [crNeg_neg] at h1
  exact h1

/-- Constructive zip of `List (QInterval × RatQ)` with `List RatQ` into triples. -/
private def zipBVP : List (QInterval × RatQ) → List RatQ → List (QInterval × RatQ × RatQ)
  | [], _ => []
  | (b, v) :: btl, ps =>
    match ps with
    | [] => []
    | p :: ptl => (b, v, p) :: zipBVP btl ptl

private theorem zipBVP_props (bvs : List (QInterval × RatQ)) (ps : List RatQ)
    (hlen : ps.length = bvs.length) :
    (zipBVP bvs ps).map projBV = bvs ∧
    (zipBVP bvs ps).map (fun t => t.2.2) = ps ∧
    RatQ.eqv (dotBVP (zipBVP bvs ps)) (crDotList ps (bvs.map Prod.snd)) ∧
    ((∀ (i : Nat) (hi1 : i < ps.length) (hi2 : i < bvs.length),
        RatInterval.contains (bvs[i]'hi2).1 (ps[i]'hi1)) →
      ∀ t, t ∈ zipBVP bvs ps → RatInterval.contains t.1 t.2.2) := by
  induction bvs generalizing ps with
  | nil =>
    cases ps with
    | nil => exact ⟨rfl, rfl, RatQ.eqv_refl RatQ.zero, fun _ _ hm => nomatch hm⟩
    | cons _ _ => exact Nat.noConfusion hlen
  | cons hd btl ih =>
    cases ps with
    | nil => exact Nat.noConfusion hlen
    | cons p ptl =>
      have hih := ih ptl (Nat.succ.inj hlen)
      refine ⟨congrArg (List.cons hd) hih.1,
              congrArg (List.cons p) hih.2.1,
              crEqv_add_congr (RatQ.eqv_refl (RatQ.mul p hd.2)) hih.2.2.1, ?_⟩
      intro hall t ht
      cases ht with
      | head => exact hall 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      | tail _ hm =>
        exact hih.2.2.2 (fun k hk1 hk2 => hall (k + 1) (Nat.succ_lt_succ hk1) (Nat.succ_lt_succ hk2)) t hm

/-- Primal attainment: for any feasible simplex-box `bvs`, there exists a primal witness
    `pMax` inside every box summing to `1` whose inner product equals `evalSimplexBoxMax bvs`. -/
theorem eq4_simplex_box_max_attained (bvs : List (QInterval × RatQ))
    (hfeas : SimplexBoxListFeasible (bvs.map Prod.fst)) :
    ∃ xs : List (QInterval × RatQ × RatQ),
      xs.map projBV = sortDescBV bvs ∧
      RatQ.eqv (crSumList (xs.map (fun t => t.2.2))) RatQ.one ∧
      (∀ t, t ∈ xs → RatInterval.contains t.1 t.2.2) ∧
      RatQ.eqv (dotBVP xs) (evalSimplexBoxMax bvs) := by
  let bvsS := sortDescBV bvs
  let rem := boxRemMass bvsS
  have hlo_eqv : RatQ.eqv (crSumList (bvsS.map (fun bv => bv.1.lo)))
                          (crSumList ((bvs.map Prod.fst).map QInterval.lo)) := by
    have h2 : (bvs.map Prod.fst).map QInterval.lo = bvs.map (fun bv => bv.1.lo) := by
      rw [List.map_map]; rfl
    rw [h2]; exact crSumList_sortDescBV_map (fun bv => bv.1.lo) bvs
  have hhi_eqv : RatQ.eqv (crSumList (bvsS.map (fun bv => bv.1.hi)))
                          (crSumList ((bvs.map Prod.fst).map QInterval.hi)) := by
    have h2 : (bvs.map Prod.fst).map QInterval.hi = bvs.map (fun bv => bv.1.hi) := by
      rw [List.map_map]; rfl
    rw [h2]; exact crSumList_sortDescBV_map (fun bv => bv.1.hi) bvs
  have hrem_nn : RatQ.le RatQ.zero rem :=
    (crSub_nonneg_iff _ RatQ.one).mpr (crLe_of_eqv_left hlo_eqv hfeas.2.1)
  have hrem_le_w : RatQ.le rem (crSumList (bvsS.map (fun bv => RatInterval.width bv.1))) := by
    have hhi1 : RatQ.le RatQ.one (crSumList (bvsS.map (fun bv => bv.1.hi))) :=
      crLe_of_eqv_right hfeas.2.2 (RatQ.eqv_symm hhi_eqv)
    exact crLe_of_eqv_right (crSub_le_sub hhi1 (RatQ.le_refl _)) (RatQ.eqv_symm (sumWidth_eqv_sub bvsS))
  let ps := greedyAllocSorted rem bvsS
  have hgp := greedyAllocSorted_feasible rem bvsS hrem_nn hrem_le_w
  have hlen : ps.length = bvsS.length := greedyAllocSorted_length rem bvsS
  let xs := zipBVP bvsS ps
  have hzp := zipBVP_props bvsS ps hlen
  refine ⟨xs, hzp.1, ?_, hzp.2.2.2 hgp.2, ?_⟩
  · rw [hzp.2.1]
    exact RatQ.eqv_trans hgp.1
      (RatQ.eqv_trans (RatQ.add_comm_eqv _ rem) (crSub_add_cancel RatQ.one _))
  · exact RatQ.eqv_trans hzp.2.2.1 (greedyAllocSorted_dot_eqv rem bvsS)

/-- Primal attainment for minimum (`LOW-3` completeness): for any feasible simplex-box `bvs`,
    there exists a primal witness `pMin` inside every box summing to `1` whose inner product
    equals `evalSimplexBoxMin bvs`. -/
theorem eq4_simplex_box_min_attained (bvs : List (QInterval × RatQ))
    (hfeas : SimplexBoxListFeasible (bvs.map Prod.fst)) :
    ∃ xs : List (QInterval × RatQ × RatQ),
      xs.map projBV = (sortDescBV (bvs.map (fun bv => (bv.1, RatQ.neg bv.2)))).map (fun bv => (bv.1, RatQ.neg bv.2)) ∧
      RatQ.eqv (crSumList (xs.map (fun t => t.2.2))) RatQ.one ∧
      (∀ t, t ∈ xs → RatInterval.contains t.1 t.2.2) ∧
      RatQ.eqv (dotBVP xs) (evalSimplexBoxMin bvs) := by
  let bvsNeg := bvs.map (fun bv => (bv.1, RatQ.neg bv.2))
  have hfeasNeg : SimplexBoxListFeasible (bvsNeg.map Prod.fst) := by
    have hm : bvsNeg.map Prod.fst = bvs.map Prod.fst := by rw [List.map_map]; rfl
    rw [hm]; exact hfeas
  rcases eq4_simplex_box_max_attained bvsNeg hfeasNeg with ⟨xsNeg, hproj, hsum, hbox, hdot⟩
  let xs := xsNeg.map (fun t => (t.1, RatQ.neg t.2.1, t.2.2))
  have hproj' : xs.map projBV = (sortDescBV bvsNeg).map (fun bv => (bv.1, RatQ.neg bv.2)) := by
    rw [← hproj, List.map_map, List.map_map]; rfl
  have hsum' : RatQ.eqv (crSumList (xs.map (fun t => t.2.2))) RatQ.one := by
    have hm : xs.map (fun t => t.2.2) = xsNeg.map (fun t => t.2.2) := by rw [List.map_map]; rfl
    rw [hm]; exact hsum
  have hbox' : ∀ t, t ∈ xs → RatInterval.contains t.1 t.2.2 := by
    intro t ht; rcases crExists_of_mem_map ht with ⟨u, hu, heq⟩; rw [← heq]; exact hbox u hu
  have hdot_neg : RatQ.eqv (dotBVP xs) (RatQ.neg (dotBVP xsNeg)) := by
    clear hfeas hfeasNeg hproj hsum hbox hdot hproj' hsum' hbox'
    induction xsNeg with
    | nil => exact RatQ.eqv_refl RatQ.zero
    | cons hd tl ih =>
      exact RatQ.eqv_trans (crEqv_add_congr (crMul_neg hd.2.2 hd.2.1) ih)
        (RatQ.eqv_symm (crNeg_add _ _))
  exact ⟨xs, hproj', hsum', hbox', RatQ.eqv_trans hdot_neg (crEqv_neg_congr hdot)⟩

/-- Constructive validity `L_j ≤ U_j` for every feasible simplex-box (proving the exact
    greedy enclosure forms a valid Pillar 13 `RatInterval.QInterval`!). -/
theorem eq4_simplex_box_min_le_max (bvs : List (QInterval × RatQ))
    (hfeas : SimplexBoxListFeasible (bvs.map Prod.fst)) :
    RatQ.le (evalSimplexBoxMin bvs) (evalSimplexBoxMax bvs) := by
  let rem := boxRemMass bvs
  have hlo_map : bvs.map (fun bv => bv.1.lo) = (bvs.map Prod.fst).map QInterval.lo := by
    rw [List.map_map]; rfl
  have hhi_map : bvs.map (fun bv => bv.1.hi) = (bvs.map Prod.fst).map QInterval.hi := by
    rw [List.map_map]; rfl
  have hrem_nn : RatQ.le RatQ.zero rem := by
    unfold rem boxRemMass
    rw [hlo_map]
    exact (crSub_nonneg_iff _ RatQ.one).mpr hfeas.2.1
  have hrem_le_w : RatQ.le rem (crSumList (bvs.map (fun bv => RatInterval.width bv.1))) := by
    have h1 : RatQ.le RatQ.one (crSumList (bvs.map (fun bv => bv.1.hi))) := by
      rw [hhi_map]; exact hfeas.2.2
    exact crLe_of_eqv_right (crSub_le_sub h1 (RatQ.le_refl _)) (RatQ.eqv_symm (sumWidth_eqv_sub bvs))
  let ps := greedyAllocSorted rem bvs
  have hgp := greedyAllocSorted_feasible rem bvs hrem_nn hrem_le_w
  let xs := zipBVP bvs ps
  have hzp := zipBVP_props bvs ps (greedyAllocSorted_length rem bvs)
  have hsum1 : RatQ.eqv (crSumList (xs.map (fun t => t.2.2))) RatQ.one := by
    rw [hzp.2.1]
    exact RatQ.eqv_trans hgp.1 (RatQ.eqv_trans (RatQ.add_comm_eqv _ rem) (crSub_add_cancel RatQ.one _))
  have hbox := hzp.2.2.2 hgp.2
  have hlo := eq4_simplex_box_min_sound xs hsum1 hbox
  have hhi := eq4_simplex_box_max_sound xs hsum1 hbox
  rw [hzp.1] at hlo hhi
  exact RatQ.le_trans hlo hhi

/-- Constructive Pillar 13 `RatInterval.QInterval` exact enclosure `[L_j, U_j]` for a feasible
    simplex-box `bvs`. -/
def evalSimplexBoxInterval (bvs : List (QInterval × RatQ))
    (hfeas : SimplexBoxListFeasible (bvs.map Prod.fst)) : QInterval :=
  ⟨evalSimplexBoxMin bvs, evalSimplexBoxMax bvs, eq4_simplex_box_min_le_max bvs hfeas⟩

private theorem sumFinRatQ_of_list_eqv {n : Nat} (ys : List RatQ) (hyl : ys.length = n)
    (g : Fin n → RatQ)
    (hel : ∀ (k : Nat) (hk : k < n), RatQ.eqv (ys[k]'(hyl.symm ▸ hk)) (g ⟨k, hk⟩)) :
    RatQ.eqv (sumFinRatQ (fun i : Fin ys.length => ys[i.val]'i.isLt)) (sumFinRatQ g) := by
  subst hyl
  exact crSumFinRatQ_congr fun i => hel i.val i.isLt

private theorem getElem_of_list_eq {α : Type} {xs ys : List α} (h : xs = ys)
    {i : Nat} (hx : i < xs.length) (hy : i < ys.length) :
    xs[i]'hx = ys[i]'hy := by
  subst h; rfl

/-- Full Pillar 2 Headline Theorem (`Eq. 4` + Pillar 13 `RatInterval` Enclosure):
    for EVERY feasible transition kernel `p ∈ K_j`, the exact greedy-sorting interval
    `evalSimplexBoxInterval bvs hfeas` encloses `<p, v>` (`L_j ≤ <p, v> ≤ U_j`). -/
theorem eq4_simplex_box_interval_enclosure {n : Nat}
    (boxes : Fin n → QInterval) (v : Fin n → RatQ)
    (bvs : List (QInterval × RatQ))
    (hfeas : SimplexBoxListFeasible (bvs.map Prod.fst))
    (hlen : bvs.length = n)
    (hmatch : ∀ i : Fin n, bvs[i.val]'(hlen.symm ▸ i.isLt) = (boxes i, v i)) :
    SimplexBoxEnclosureSpec boxes v (evalSimplexBoxInterval bvs hfeas) := by
  intro p hp
  let ps : List RatQ := List.ofFn p
  have hps_len_n : ps.length = n := List.length_ofFn
  have hps_len : ps.length = bvs.length := hps_len_n.trans hlen.symm
  let xs := zipBVP bvs ps
  have hzp := zipBVP_props bvs ps hps_len
  have hps_sum : RatQ.eqv (crSumList ps) RatQ.one := by
    have h1 := crSumList_eqv_sumFinRatQ ps
    have h2 : RatQ.eqv (sumFinRatQ (fun i : Fin ps.length => ps[i.val]'i.isLt)) (sumFinRatQ p) :=
      sumFinRatQ_of_list_eqv ps hps_len_n p fun k hk => by
        have hget : ps[k]'(hps_len_n.symm ▸ hk) = p ⟨k, hk⟩ := List.getElem_ofFn (hps_len_n.symm ▸ hk)
        rw [hget]
        exact RatQ.eqv_refl (p ⟨k, hk⟩)
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 hp.1.2)
  have hxs_sum : RatQ.eqv (crSumList (xs.map (fun t => t.2.2))) RatQ.one := by
    rw [hzp.2.1]; exact hps_sum
  have hxs_boxes : ∀ t, t ∈ xs → RatInterval.contains t.1 t.2.2 :=
    hzp.2.2.2 fun i hi1 hi2 => by
      have hi_n : i < n := hlen ▸ hi2
      have h1 : (bvs[i]'hi2).1 = boxes ⟨i, hi_n⟩ := congrArg Prod.fst (hmatch ⟨i, hi_n⟩)
      have h2 : ps[i]'hi1 = p ⟨i, hi_n⟩ := List.getElem_ofFn hi1
      rw [h1, h2]
      exact hp.2 ⟨i, hi_n⟩
  have hdot_fin : RatQ.eqv (dotBVP xs) (crInnerFin p v) := by
    have h1 := crSumList_eqv_sumFinRatQ (xs.map (fun t => RatQ.mul t.2.2 t.2.1))
    have hxs_len : xs.length = n := by
      have hm := congrArg List.length hzp.1
      rw [List.length_map] at hm
      exact hm.trans hlen
    have hmap_len : (xs.map (fun t => RatQ.mul t.2.2 t.2.1)).length = n := by
      rw [List.length_map]; exact hxs_len
    have hget_xs : ∀ (k : Nat) (hk : k < n),
        (xs[k]'(hxs_len.symm ▸ hk)).1 = boxes ⟨k, hk⟩ ∧
        (xs[k]'(hxs_len.symm ▸ hk)).2.1 = v ⟨k, hk⟩ ∧
        (xs[k]'(hxs_len.symm ▸ hk)).2.2 = p ⟨k, hk⟩ := by
      intro k hk
      have hpr : projBV (xs[k]'(hxs_len.symm ▸ hk)) = (boxes ⟨k, hk⟩, v ⟨k, hk⟩) := by
        have g1 : (xs.map projBV)[k]'(by rw [List.length_map]; exact hxs_len.symm ▸ hk) =
                  projBV (xs[k]'(hxs_len.symm ▸ hk)) := crGetElem_map projBV xs k _ _
        have g2 : (xs.map projBV)[k]'(by rw [List.length_map]; exact hxs_len.symm ▸ hk) =
                  bvs[k]'(hlen.symm ▸ hk) := getElem_of_list_eq hzp.1 _ _
        rw [← g1, g2]
        exact hmatch ⟨k, hk⟩
      have hpv : (xs[k]'(hxs_len.symm ▸ hk)).2.2 = p ⟨k, hk⟩ := by
        have g1 : (xs.map (fun t : QInterval × RatQ × RatQ => t.2.2))[k]'(by rw [List.length_map]; exact hxs_len.symm ▸ hk) =
                  (xs[k]'(hxs_len.symm ▸ hk)).2.2 := crGetElem_map (fun t : QInterval × RatQ × RatQ => t.2.2) xs k _ _
        have g2 : (xs.map (fun t => t.2.2))[k]'(by rw [List.length_map]; exact hxs_len.symm ▸ hk) =
                  ps[k]'(hps_len_n.symm ▸ hk) := getElem_of_list_eq hzp.2.1 _ _
        rw [← g1, g2]
        exact List.getElem_ofFn (hps_len_n.symm ▸ hk)
      exact ⟨congrArg Prod.fst hpr, congrArg Prod.snd hpr, hpv⟩
    exact RatQ.eqv_trans h1
      (sumFinRatQ_of_list_eqv (xs.map (fun t => RatQ.mul t.2.2 t.2.1)) hmap_len
        (fun i => RatQ.mul (p i) (v i)) fun k hk => by
          rw [crGetElem_map (fun t : QInterval × RatQ × RatQ => RatQ.mul t.2.2 t.2.1) xs k _ (hxs_len.symm ▸ hk)]
          have hg := hget_xs k hk
          rw [hg.2.1, hg.2.2]
          exact RatQ.eqv_refl _)
  have hlo := eq4_simplex_box_min_sound xs hxs_sum hxs_boxes
  have hhi := eq4_simplex_box_max_sound xs hxs_sum hxs_boxes
  rw [hzp.1] at hlo hhi
  exact crContains_of_eqv hdot_fin ⟨hlo, hhi⟩

/-- Interval-valued successor monotonicity (`Eq. 4`): if every successor value `v_k` lies inside
    a Pillar 13 interval `vBox_k`, then for every `p ∈ K_j`,
    `evalSimplexBoxMin(boxes, vLo) ≤ <p, v> ≤ evalSimplexBoxMax(boxes, vHi)`. -/
theorem eq4_simplex_box_value_interval_mono
    (xs : List (QInterval × QInterval × RatQ × RatQ))
    (hp_sum : RatQ.eqv (crSumList (xs.map (fun t => t.2.2.2))) RatQ.one)
    (hp_nn : ∀ t, t ∈ xs → RatQ.le RatQ.zero t.2.2.2)
    (hboxes : ∀ t, t ∈ xs → RatInterval.contains t.1 t.2.2.2)
    (hvboxes : ∀ t, t ∈ xs → RatInterval.contains t.2.1 t.2.2.1) :
    RatQ.le (evalSimplexBoxMin (xs.map (fun t => (t.1, t.2.1.lo))))
            (crSumList (xs.map (fun t => RatQ.mul t.2.2.2 t.2.2.1))) ∧
    RatQ.le (crSumList (xs.map (fun t => RatQ.mul t.2.2.2 t.2.2.1)))
            (evalSimplexBoxMax (xs.map (fun t => (t.1, t.2.1.hi)))) := by
  let xsLo := xs.map (fun t => (t.1, t.2.1.lo, t.2.2.2))
  let xsHi := xs.map (fun t => (t.1, t.2.1.hi, t.2.2.2))
  have hlo_le_mid : RatQ.le (dotBVP xsLo) (crSumList (xs.map (fun t => RatQ.mul t.2.2.2 t.2.2.1))) := by
    clear hp_sum hboxes
    induction xs with
    | nil => exact RatQ.le_refl RatQ.zero
    | cons hd tl ih =>
      exact RatQ.add_le_add
        (RatQ.mul_le_mul_of_nonneg_left (hvboxes hd (List.Mem.head tl)).1 (hp_nn hd (List.Mem.head tl)))
        (ih (fun t ht => hp_nn t (List.Mem.tail _ ht)) (fun t ht => hvboxes t (List.Mem.tail _ ht)))
  have hmid_le_hi : RatQ.le (crSumList (xs.map (fun t => RatQ.mul t.2.2.2 t.2.2.1))) (dotBVP xsHi) := by
    clear hp_sum hboxes hlo_le_mid
    induction xs with
    | nil => exact RatQ.le_refl RatQ.zero
    | cons hd tl ih =>
      exact RatQ.add_le_add
        (RatQ.mul_le_mul_of_nonneg_left (hvboxes hd (List.Mem.head tl)).2 (hp_nn hd (List.Mem.head tl)))
        (ih (fun t ht => hp_nn t (List.Mem.tail _ ht)) (fun t ht => hvboxes t (List.Mem.tail _ ht)))
  have hsum_lo : RatQ.eqv (crSumList (xsLo.map (fun t => t.2.2))) RatQ.one := by
    have hm : xsLo.map (fun t => t.2.2) = xs.map (fun t => t.2.2.2) := by rw [List.map_map]; rfl
    rw [hm]; exact hp_sum
  have hsum_hi : RatQ.eqv (crSumList (xsHi.map (fun t => t.2.2))) RatQ.one := by
    have hm : xsHi.map (fun t => t.2.2) = xs.map (fun t => t.2.2.2) := by rw [List.map_map]; rfl
    rw [hm]; exact hp_sum
  have hbox_lo : ∀ t, t ∈ xsLo → RatInterval.contains t.1 t.2.2 := by
    intro t ht; rcases crExists_of_mem_map ht with ⟨u, hu, heq⟩; rw [← heq]; exact hboxes u hu
  have hbox_hi : ∀ t, t ∈ xsHi → RatInterval.contains t.1 t.2.2 := by
    intro t ht; rcases crExists_of_mem_map ht with ⟨u, hu, heq⟩; rw [← heq]; exact hboxes u hu
  have hmin := eq4_simplex_box_min_sound xsLo hsum_lo hbox_lo
  have hmax := eq4_simplex_box_max_sound xsHi hsum_hi hbox_hi
  have hp_lo : xsLo.map projBV = xs.map (fun t => (t.1, t.2.1.lo)) := by rw [List.map_map]; rfl
  have hp_hi : xsHi.map projBV = xs.map (fun t => (t.1, t.2.1.hi)) := by rw [List.map_map]; rfl
  rw [hp_lo] at hmin
  rw [hp_hi] at hmax
  exact ⟨RatQ.le_trans hmin hlo_le_mid, RatQ.le_trans hmid_le_hi hmax⟩

private def insertDescBBV (item : QInterval × QInterval × RatQ) :
    List (QInterval × QInterval × RatQ) → List (QInterval × QInterval × RatQ)
  | [] => [item]
  | hd :: tl =>
    if RatQ.bleRat hd.2.2 item.2.2 then item :: hd :: tl
    else hd :: insertDescBBV item tl

private def sortDescBBV :
    List (QInterval × QInterval × RatQ) → List (QInterval × QInterval × RatQ)
  | [] => []
  | x :: xs => insertDescBBV x (sortDescBBV xs)

private theorem insertDescBBV_map_left (x : QInterval × QInterval × RatQ)
    (xs : List (QInterval × QInterval × RatQ)) :
    (insertDescBBV x xs).map (fun t => (t.1, t.2.2)) =
    insertDescBV (x.1, x.2.2) (xs.map (fun t => (t.1, t.2.2))) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [insertDescBBV, List.map_cons, insertDescBV]
    cases RatQ.bleRat hd.2.2 x.2.2 <;> simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, ih]

private theorem sortDescBBV_map_left (xs : List (QInterval × QInterval × RatQ)) :
    (sortDescBBV xs).map (fun t => (t.1, t.2.2)) =
    sortDescBV (xs.map (fun t => (t.1, t.2.2))) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [sortDescBBV, List.map_cons, sortDescBV, insertDescBBV_map_left, ih]

private theorem insertDescBBV_map_right (x : QInterval × QInterval × RatQ)
    (xs : List (QInterval × QInterval × RatQ)) :
    (insertDescBBV x xs).map (fun t => (t.2.1, t.2.2)) =
    insertDescBV (x.2.1, x.2.2) (xs.map (fun t => (t.2.1, t.2.2))) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [insertDescBBV, List.map_cons, insertDescBV]
    cases RatQ.bleRat hd.2.2 x.2.2 <;> simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, ih]

private theorem sortDescBBV_map_right (xs : List (QInterval × QInterval × RatQ)) :
    (sortDescBBV xs).map (fun t => (t.2.1, t.2.2)) =
    sortDescBV (xs.map (fun t => (t.2.1, t.2.2))) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [sortDescBBV, List.map_cons, sortDescBV, insertDescBBV_map_right, ih]

private theorem mem_insertDescBBV {x y : QInterval × QInterval × RatQ}
    {xs : List (QInterval × QInterval × RatQ)} (h : y ∈ insertDescBBV x xs) :
    y = x ∨ y ∈ xs := by
  induction xs with
  | nil =>
    cases h with
    | head => exact Or.inl rfl
    | tail _ hm => cases hm
  | cons hd tl ih =>
    unfold insertDescBBV at h
    cases hcmp : RatQ.bleRat hd.2.2 x.2.2 with
    | true =>
      simp only [hcmp, ↓reduceIte] at h
      cases h with
      | head => exact Or.inl rfl
      | tail _ hm => exact Or.inr hm
    | false =>
      simp only [hcmp, Bool.false_eq_true, ↓reduceIte] at h
      cases h with
      | head => exact Or.inr (List.Mem.head tl)
      | tail _ hm =>
        cases ih hm with
        | inl heq => exact Or.inl heq
        | inr htl => exact Or.inr (List.Mem.tail hd htl)

private theorem mem_sortDescBBV_of_mem {y : QInterval × QInterval × RatQ}
    {xs : List (QInterval × QInterval × RatQ)} (h : y ∈ sortDescBBV xs) : y ∈ xs := by
  induction xs with
  | nil => cases h
  | cons x tl ih =>
    cases mem_insertDescBBV h with
    | inl heq => rw [heq]; exact List.Mem.head tl
    | inr hm => exact List.Mem.tail x (ih hm)

private theorem zipBVP_self (xs : List (QInterval × RatQ × RatQ)) :
    zipBVP (xs.map projBV) (xs.map (fun t => t.2.2)) = xs := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨b, v, p⟩
    simp only [List.map_cons, projBV, zipBVP, ih]

private theorem evalSimplexBoxMax_widening_mono
    (triples : List (QInterval × QInterval × RatQ))
    (hfeas1 : SimplexBoxListFeasible ((triples.map (fun t => (t.1, t.2.2))).map Prod.fst))
    (hsub : ∀ t, t ∈ triples → RatInterval.subset t.1 t.2.1) :
    RatQ.le (evalSimplexBoxMax (triples.map (fun t => (t.1, t.2.2))))
            (evalSimplexBoxMax (triples.map (fun t => (t.2.1, t.2.2)))) := by
  let bvs1 := triples.map (fun t => (t.1, t.2.2))
  let bvs2 := triples.map (fun t => (t.2.1, t.2.2))
  let tS := sortDescBBV triples
  have hL : tS.map (fun t => (t.1, t.2.2)) = sortDescBV bvs1 := sortDescBBV_map_left triples
  have hR : tS.map (fun t => (t.2.1, t.2.2)) = sortDescBV bvs2 := sortDescBBV_map_right triples
  have hsubS : ∀ t, t ∈ tS → RatInterval.subset t.1 t.2.1 :=
    fun t ht => hsub t (mem_sortDescBBV_of_mem ht)
  rcases eq4_simplex_box_max_attained bvs1 hfeas1 with ⟨xs1, hproj1, hsum1, hbox1, hdot1⟩
  let ps := xs1.map (fun t => t.2.2)
  have hlen1 : ps.length = (sortDescBV bvs1).length := by
    have hm := congrArg List.length hproj1
    rw [List.length_map] at hm
    unfold ps; rw [List.length_map]; exact hm
  have hlen_tS : tS.length = (sortDescBV bvs1).length := by
    have hm := congrArg List.length hL
    rw [List.length_map] at hm
    exact hm
  have hlen2 : ps.length = (sortDescBV bvs2).length := by
    have hm := congrArg List.length hR
    rw [List.length_map] at hm
    exact hlen1.trans (hlen_tS.symm.trans hm)
  let xs2 := zipBVP (sortDescBV bvs2) ps
  have hzp2 := zipBVP_props (sortDescBV bvs2) ps hlen2
  have hsum2 : RatQ.eqv (crSumList (xs2.map (fun t => t.2.2))) RatQ.one := by
    rw [hzp2.2.1]; exact hsum1
  have hbox2 : ∀ t, t ∈ xs2 → RatInterval.contains t.1 t.2.2 :=
    hzp2.2.2.2 fun i hi1 hi2 => by
      have hi_tS : i < tS.length := by
        have hm := congrArg List.length hR
        rw [List.length_map] at hm
        exact hm ▸ hi2
      have hi_xs1 : i < xs1.length := by
        unfold ps at hi1; rw [List.length_map] at hi1; exact hi1
      have hsub_i : RatInterval.subset (tS[i]'hi_tS).1 (tS[i]'hi_tS).2.1 :=
        hsubS (tS[i]'hi_tS) (List.getElem_mem hi_tS)
      have hb1_eq : (xs1[i]'hi_xs1).1 = (tS[i]'hi_tS).1 := by
        have g1 : (xs1.map projBV)[i]'(by rw [List.length_map]; exact hi_xs1) = projBV (xs1[i]'hi_xs1) :=
          crGetElem_map projBV xs1 i _ _
        have g2 : (tS.map (fun t : QInterval × QInterval × RatQ => (t.1, t.2.2)))[i]'(by rw [List.length_map]; exact hi_tS) =
                  ((tS[i]'hi_tS).1, (tS[i]'hi_tS).2.2) :=
          crGetElem_map (fun t : QInterval × QInterval × RatQ => (t.1, t.2.2)) tS i _ _
        have g3 : (xs1.map projBV)[i]'(by rw [List.length_map]; exact hi_xs1) =
                  (tS.map (fun t : QInterval × QInterval × RatQ => (t.1, t.2.2)))[i]'(by rw [List.length_map]; exact hi_tS) :=
          getElem_of_list_eq (hproj1.trans hL.symm) _ _
        exact congrArg Prod.fst (g1.symm.trans (g3.trans g2))
      have hb2_eq : ((sortDescBV bvs2)[i]'hi2).1 = (tS[i]'hi_tS).2.1 := by
        have g2 : (tS.map (fun t : QInterval × QInterval × RatQ => (t.2.1, t.2.2)))[i]'(by rw [List.length_map]; exact hi_tS) =
                  ((tS[i]'hi_tS).2.1, (tS[i]'hi_tS).2.2) :=
          crGetElem_map (fun t : QInterval × QInterval × RatQ => (t.2.1, t.2.2)) tS i _ _
        have g3 : (sortDescBV bvs2)[i]'hi2 =
                  (tS.map (fun t : QInterval × QInterval × RatQ => (t.2.1, t.2.2)))[i]'(by rw [List.length_map]; exact hi_tS) :=
          getElem_of_list_eq hR.symm _ _
        exact congrArg Prod.fst (g3.trans g2)
      have hp_eq : ps[i]'hi1 = (xs1[i]'hi_xs1).2.2 :=
        crGetElem_map (fun t : QInterval × RatQ × RatQ => t.2.2) xs1 i _ _
      have hcont1 : RatInterval.contains (tS[i]'hi_tS).1 (ps[i]'hi1) := by
        rw [hp_eq, ← hb1_eq]
        exact hbox1 (xs1[i]'hi_xs1) (List.getElem_mem hi_xs1)
      rw [hb2_eq]
      exact RatInterval.contains_of_subset hsub_i hcont1
  have hvals_eq : (sortDescBV bvs1).map Prod.snd = (sortDescBV bvs2).map Prod.snd := by
    rw [← hL, ← hR, List.map_map, List.map_map]; rfl
  have hdot_eq : RatQ.eqv (dotBVP xs1) (dotBVP xs2) := by
    have hre : xs1 = zipBVP (sortDescBV bvs1) ps := by
      rw [← hproj1]
      exact (zipBVP_self xs1).symm
    have hz1 := zipBVP_props (sortDescBV bvs1) ps hlen1
    have hd1 : RatQ.eqv (dotBVP xs1) (crDotList ps ((sortDescBV bvs1).map Prod.snd)) := by
      rw [hre]; exact hz1.2.2.1
    rw [hvals_eq] at hd1
    exact RatQ.eqv_trans hd1 (RatQ.eqv_symm hzp2.2.2.1)
  have hlo_map2 : (sortDescBV bvs2).map (fun bv => bv.1.lo) = xs2.map (fun t => t.1.lo) := by
    rw [← hzp2.1, List.map_map]; rfl
  have hsum_ex2 : RatQ.eqv (sumExcess xs2) (boxRemMass (sortDescBV bvs2)) := by
    unfold boxRemMass
    rw [hlo_map2]
    exact RatQ.eqv_trans (sumExcess_eqv_sub xs2) (crEqv_sub_congr hsum2 (RatQ.eqv_refl _))
  have hrem2_nn : RatQ.le RatQ.zero (boxRemMass (sortDescBV bvs2)) := by
    have hnn : RatQ.le RatQ.zero (sumExcess xs2) :=
      crSumList_nonneg fun x hx => by
        rcases crExists_of_mem_map hx with ⟨t, ht, hteq⟩
        rw [← hteq]
        exact (crSub_nonneg_iff t.1.lo t.2.2).mpr (hbox2 t ht).1
    exact crLe_of_eqv_right hnn hsum_ex2
  have hopt2 := greedyDotSorted_optimal_gen (sortDescBV bvs2) xs2 (boxRemMass (sortDescBV bvs2))
    hzp2.1 (sortDescBV_sorted bvs2) hrem2_nn hsum_ex2 hbox2
  exact crLe_of_eqv_left (RatQ.eqv_trans (RatQ.eqv_symm hdot1) hdot_eq) hopt2

/-- Box-widening monotonicity (`RatInterval.subset`): widening every probability box
    `b1_k ⊆ b2_k` for fixed successor values `v_k` widens the resulting optimal `[L_j, U_j]`
    interval (`RatInterval.subset`). -/
theorem eq4_simplex_box_widening_mono
    (triples : List (QInterval × QInterval × RatQ))
    (hfeas1 : SimplexBoxListFeasible ((triples.map (fun t => (t.1, t.2.2))).map Prod.fst))
    (hfeas2 : SimplexBoxListFeasible ((triples.map (fun t => (t.2.1, t.2.2))).map Prod.fst))
    (hsub : ∀ t, t ∈ triples → RatInterval.subset t.1 t.2.1) :
    RatInterval.subset
      (evalSimplexBoxInterval (triples.map (fun t => (t.1, t.2.2))) hfeas1)
      (evalSimplexBoxInterval (triples.map (fun t => (t.2.1, t.2.2))) hfeas2) := by
  constructor
  · let tNeg := triples.map (fun t => (t.1, t.2.1, RatQ.neg t.2.2))
    have hfeas1_neg : SimplexBoxListFeasible ((tNeg.map (fun t => (t.1, t.2.2))).map Prod.fst) := by
      have hm : (tNeg.map (fun t => (t.1, t.2.2))).map Prod.fst =
                (triples.map (fun t => (t.1, t.2.2))).map Prod.fst := by
        rw [List.map_map, List.map_map, List.map_map]; rfl
      rw [hm]; exact hfeas1
    have hsub_neg : ∀ t, t ∈ tNeg → RatInterval.subset t.1 t.2.1 := by
      intro t ht; rcases crExists_of_mem_map ht with ⟨u, hu, heq⟩; rw [← heq]; exact hsub u hu
    have hmax_neg := evalSimplexBoxMax_widening_mono tNeg hfeas1_neg hsub_neg
    have hm1 : tNeg.map (fun t => (t.1, t.2.2)) =
               (triples.map (fun t => (t.1, t.2.2))).map (fun bv => (bv.1, RatQ.neg bv.2)) := by
      rw [List.map_map, List.map_map]; rfl
    have hm2 : tNeg.map (fun t => (t.2.1, t.2.2)) =
               (triples.map (fun t => (t.2.1, t.2.2))).map (fun bv => (bv.1, RatQ.neg bv.2)) := by
      rw [List.map_map, List.map_map]; rfl
    rw [hm1, hm2] at hmax_neg
    exact RatQ.neg_le_neg hmax_neg
  · exact evalSimplexBoxMax_widening_mono triples hfeas1 hsub

/-- Unsampled-state full-simplex feasibility: for any `n ≥ 1`, `unsampledSimplexBoxes n`
    (all `[0, 1]`) is simplex-box feasible. -/
theorem eq3_unsampled_simplex_feasible (n : Nat) (hn : 1 ≤ n) :
    SimplexBoxListFeasible (unsampledSimplexBoxes n) := by
  unfold unsampledSimplexBoxes SimplexBoxListFeasible
  have hmem_unit : ∀ b, b ∈ List.replicate n crUnitBox → RatQ.le RatQ.zero b.lo ∧ RatQ.le b.hi RatQ.one := by
    intro b hb
    have heq : b = crUnitBox := List.eq_of_mem_replicate hb
    rw [heq]
    exact ⟨RatQ.le_refl RatQ.zero, RatQ.le_refl RatQ.one⟩
  have hlo_zero : ∀ k : Nat, RatQ.eqv (crSumList ((List.replicate k crUnitBox).map QInterval.lo)) RatQ.zero := by
    intro k
    induction k with
    | zero => exact RatQ.eqv_refl RatQ.zero
    | succ k ihk =>
      exact RatQ.eqv_trans (crEqv_add_congr (RatQ.eqv_refl RatQ.zero) ihk) (crAdd_zero RatQ.zero)
  have hhi_ge_one : ∀ k : Nat, 1 ≤ k →
      RatQ.le RatQ.one (crSumList ((List.replicate k crUnitBox).map QInterval.hi)) := by
    intro k hk
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero 0 hk)
    | succ m =>
      have htail_nn : RatQ.le RatQ.zero (crSumList ((List.replicate m crUnitBox).map QInterval.hi)) :=
        crSumList_nonneg fun x hx => by
          rcases crExists_of_mem_map hx with ⟨b, hb, hbe⟩
          rw [← hbe, List.eq_of_mem_replicate hb]
          exact by decide
      exact crLe_of_eqv_left (RatQ.eqv_symm (crAdd_zero RatQ.one))
        (RatQ.add_le_add (RatQ.le_refl RatQ.one) htail_nn)
  exact ⟨hmem_unit, crLe_of_eqv_left (hlo_zero n) (by decide), hhi_ge_one n hn⟩

end CausalRepairCert.Proofs.SimplexBoxMDP
