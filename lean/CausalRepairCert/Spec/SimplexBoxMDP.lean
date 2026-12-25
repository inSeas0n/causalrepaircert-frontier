/-
  CausalRepairCert.Spec.SimplexBoxMDP — Pillar 2 Tier-2 Executable Model
  Exact rational simplex-box uncertainty sets `K_j = { p ∈ Δ(S_j) : l_jk ≤ p_k ≤ u_jk }` (`Eq. 3`)
  directly over Pillar 13 `ConstellationCore.RatInterval.QInterval`, plus exact greedy-sorting
  linear-program solvers for `max_{K ∈ K_j} <K, v>` and `min_{K ∈ K_j} <K, v>` (`Eq. 4`).
-/
import Vendor.ConstellationCoreSingle
import CausalRepairCert.Spec.SecuritySpec
import CausalRepairCert.Core

namespace CausalRepairCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.CertComb
open ConstellationCore.RatInterval
open CausalRepairCert.Core

/-- Check that every box `[l_k, u_k]` lies within `[0, 1]` and satisfies `∑ l_k ≤ 1 ≤ ∑ u_k`. -/
def checkSimplexBoxFeasible (boxes : List QInterval) : Bool :=
  checkAll (fun b => RatQ.bleRat RatQ.zero b.lo && RatQ.bleRat b.hi RatQ.one) boxes &&
  RatQ.bleRat (crSumList (boxes.map QInterval.lo)) RatQ.one &&
  RatQ.bleRat RatQ.one (crSumList (boxes.map QInterval.hi))

/-- Propositional feasibility of a finite list of `QInterval` probability boxes (`Eq. 3`). -/
def SimplexBoxListFeasible (boxes : List QInterval) : Prop :=
  (∀ b, b ∈ boxes → RatQ.le RatQ.zero b.lo ∧ RatQ.le b.hi RatQ.one) ∧
  RatQ.le (crSumList (boxes.map QInterval.lo)) RatQ.one ∧
  RatQ.le RatQ.one (crSumList (boxes.map QInterval.hi))

/-- Pure structural insertion into a list of `(QInterval, value)` pairs sorted descending by `value`. -/
def insertDescBV (item : QInterval × RatQ) : List (QInterval × RatQ) → List (QInterval × RatQ)
  | [] => [item]
  | hd :: tl =>
    if RatQ.bleRat hd.2 item.2 then item :: hd :: tl
    else hd :: insertDescBV item tl

/-- Pure structural insertion sort (descending by successor value `v`, zero `Quot.sound`). -/
def sortDescBV : List (QInterval × RatQ) → List (QInterval × RatQ)
  | [] => []
  | x :: xs => insertDescBV x (sortDescBV xs)

/-- Greedy remaining-mass allocator over descending-sorted `(box, value)` pairs:
    assigns `p_k = lo_k + min(rem, width(box_k))` and returns the allocated probabilities. -/
def greedyAllocSorted (rem : RatQ) : List (QInterval × RatQ) → List RatQ
  | [] => []
  | (b, _) :: tl =>
    let addMass := RatQ.minQ rem (RatInterval.width b)
    RatQ.add b.lo addMass :: greedyAllocSorted (RatQ.sub rem addMass) tl

/-- Exact greedy value of `max_{K ∈ K_j} <K, v>` on a sorted list of `(box, v)` pairs. -/
def greedyDotSorted (rem : RatQ) : List (QInterval × RatQ) → RatQ
  | [] => RatQ.zero
  | (b, v) :: tl =>
    let addMass := RatQ.minQ rem (RatInterval.width b)
    RatQ.add (RatQ.mul (RatQ.add b.lo addMass) v)
             (greedyDotSorted (RatQ.sub rem addMass) tl)

/-- Remaining probability mass `1 - ∑ l_k` above lower bounds. -/
def boxRemMass (bvs : List (QInterval × RatQ)) : RatQ :=
  RatQ.sub RatQ.one (crSumList (bvs.map (fun bv => bv.1.lo)))

/-- Exact simplex-box maximization LP: `U_j = max_{K ∈ K_j} <K, v>` (`Eq. 4`). -/
def evalSimplexBoxMax (bvs : List (QInterval × RatQ)) : RatQ :=
  let sorted := sortDescBV bvs
  greedyDotSorted (boxRemMass sorted) sorted

/-- Exact simplex-box minimization LP: `L_j = min_{K ∈ K_j} <K, v> = -max_{K ∈ K_j} <K, -v>`. -/
def evalSimplexBoxMin (bvs : List (QInterval × RatQ)) : RatQ :=
  RatQ.neg (evalSimplexBoxMax (bvs.map (fun bv => (bv.1, RatQ.neg bv.2))))

/-- Unsampled-state full-simplex default: every successor gets `[0, 1]` (`Sec. 2`). -/
def unsampledSimplexBoxes (n : Nat) : List QInterval :=
  List.replicate n crUnitBox

end CausalRepairCert.Spec
