/-
  CausalRepairCert.Core — Exact Rational Algebra, List/Fin Sum Bridges & RatInterval Helpers
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, zero sorryAx).
  Axiom ceiling: strictly <= {propext}.
-/
import Vendor.ConstellationCoreSingle
import CausalRepairCert.Spec.SecuritySpec

namespace CausalRepairCert.Core

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.RatInterval
open CausalRepairCert.Spec

/-! ### Exact Rational & Interval Constructors -/

/-- Canonical positive-denominator rational constructor via `ConstellationCore.RatQ.mkQ`. -/
def crMkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ :=
  RatQ.mkQ n d hd

/-- Canonical GCD-normalized rational constructor via `ConstellationCore.RatQ.mkNorm`. -/
def crNorm (n : Int) (d : Nat) : RatQ :=
  RatQ.mkNorm n d

/-- Unit probability interval `[0, 1]` as a Pillar 13 `RatInterval.QInterval`. -/
def crUnitBox : QInterval :=
  ⟨RatQ.zero, RatQ.one, by decide⟩

/-- Build a `QInterval` with decidable `lo ≤ hi` proof. -/
def crBox (lo hi : RatQ) (h : RatQ.le lo hi := by decide) : QInterval :=
  ⟨lo, hi, h⟩

/-! ### Elementary `Int` & `RatQ` Ring/Order Lemmas (Zero `Classical.choice`, Zero `Quot.sound`) -/

theorem crInt_mul_right_comm (a b c : Int) : a * b * c = a * c * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

theorem crInt_add_right_comm (a b c : Int) : a + b + c = a + c + b := by
  rw [Int.add_assoc, Int.add_comm b c, ← Int.add_assoc]

theorem crInt_neg_le_neg {a b : Int} (h : a ≤ b) : -b ≤ -a :=
  Int.neg_le_neg h

theorem crInt_mul_nonneg_of_nonpos {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0) : (0 : Int) ≤ a * b := by
  have ha' : (0 : Int) ≤ -a := by
    have h := Int.neg_le_neg ha
    simpa using h
  have hb' : (0 : Int) ≤ -b := by
    have h := Int.neg_le_neg hb
    simpa using h
  have hprod : (0 : Int) ≤ (-a) * (-b) := RatQ.int_mul_nonneg ha' hb'
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hprod
  exact hprod

theorem crEqv_neg_congr {a b : RatQ} (h : RatQ.eqv a b) : RatQ.eqv (RatQ.neg a) (RatQ.neg b) := by
  show (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  rw [Int.neg_mul, Int.neg_mul, h]

theorem crEqv_add_congr {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.add a c) (RatQ.add b d) :=
  RatQ.le_antisymm_eqv
    (RatQ.add_le_add (RatQ.le_of_eqv hab) (RatQ.le_of_eqv hcd))
    (RatQ.add_le_add (RatQ.le_of_eqv (RatQ.eqv_symm hab)) (RatQ.le_of_eqv (RatQ.eqv_symm hcd)))

theorem crEqv_sub_congr {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.sub a c) (RatQ.sub b d) :=
  crEqv_add_congr hab (crEqv_neg_congr hcd)

theorem crEqv_mul_congr {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.mul a c) (RatQ.mul b d) := by
  show (a.num * c.num) * ((b.den * d.den : Nat) : Int) =
       (b.num * d.num) * ((a.den * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul]
  rw [RatQ.int_mul4 a.num c.num (b.den : Int) (d.den : Int),
      RatQ.int_mul4 b.num d.num (a.den : Int) (c.den : Int)]
  rw [hab, hcd]

theorem crLe_of_eqv_left {a b c : RatQ} (hab : RatQ.eqv a b) (hbc : RatQ.le b c) :
    RatQ.le a c :=
  RatQ.le_trans (RatQ.le_of_eqv hab) hbc

theorem crLe_of_eqv_right {a b c : RatQ} (hab : RatQ.le a b) (hbc : RatQ.eqv b c) :
    RatQ.le a c :=
  RatQ.le_trans hab (RatQ.le_of_eqv hbc)

theorem crLt_of_eqv_left {a b c : RatQ} (hab : RatQ.eqv a b) (hbc : RatQ.lt b c) :
    RatQ.lt a c :=
  RatQ.lt_of_le_of_lt (RatQ.le_of_eqv hab) hbc

theorem crLt_of_eqv_right {a b c : RatQ} (hab : RatQ.lt a b) (hbc : RatQ.eqv b c) :
    RatQ.lt a c :=
  RatQ.lt_of_lt_of_le hab (RatQ.le_of_eqv hbc)

theorem crAdd_zero (a : RatQ) : RatQ.eqv (RatQ.add a RatQ.zero) a := by
  show (a.num * ((1 : Nat) : Int) + 0 * (a.den : Int)) * (a.den : Int) =
       a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.natCast_one, Int.mul_one, Int.zero_mul, Int.add_zero, Nat.mul_one]

theorem crZero_add (a : RatQ) : RatQ.eqv (RatQ.add RatQ.zero a) a :=
  RatQ.eqv_trans (RatQ.add_comm_eqv RatQ.zero a) (crAdd_zero a)

theorem crAdd_assoc (a b c : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.add a b) c) (RatQ.add a (RatQ.add b c)) := by
  show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
        c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * ((b.den * c.den : Nat) : Int) +
        (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
       ((a.den * b.den * c.den : Nat) : Int)
  rw [Nat.mul_assoc a.den b.den c.den]
  apply congrArg (fun z => z * ((a.den * (b.den * c.den) : Nat) : Int))
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  rw [Int.mul_assoc a.num (b.den : Int) (c.den : Int)]
  rw [crInt_mul_right_comm b.num (a.den : Int) (c.den : Int)]
  rw [← Int.mul_assoc c.num (a.den : Int) (b.den : Int),
      crInt_mul_right_comm c.num (a.den : Int) (b.den : Int)]
  rw [Int.add_assoc]

theorem crAdd_neg_self (a : RatQ) : RatQ.eqv (RatQ.add a (RatQ.neg a)) RatQ.zero := by
  show (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * ((1 : Nat) : Int) =
       0 * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg, Int.sub_self, Int.zero_mul, Int.zero_mul]

theorem crSub_self (a : RatQ) : RatQ.eqv (RatQ.sub a a) RatQ.zero :=
  crAdd_neg_self a

theorem crNeg_neg (a : RatQ) : RatQ.neg (RatQ.neg a) = a := by
  cases a with
  | mk n d hp =>
    show RatQ.mk (- -n) d hp = RatQ.mk n d hp
    rw [Int.neg_neg]

theorem crNeg_add (a b : RatQ) :
    RatQ.eqv (RatQ.neg (RatQ.add a b)) (RatQ.add (RatQ.neg a) (RatQ.neg b)) := by
  show (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int) =
       ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem crMul_one (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.one) a := by
  show (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_one, Nat.mul_one]

theorem crOne_mul (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.one a) a :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.one a) (crMul_one a)

theorem crMul_zero (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.zero) RatQ.zero := by
  show (a.num * 0) * ((1 : Nat) : Int) = 0 * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem crZero_mul (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.zero a) RatQ.zero :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.zero a) (crMul_zero a)

theorem crMul_assoc (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.mul a b) c) (RatQ.mul a (RatQ.mul b c)) := by
  show (a.num * b.num * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * (b.num * c.num)) * ((a.den * b.den * c.den : Nat) : Int)
  rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem crNeg_mul (a b : RatQ) : RatQ.eqv (RatQ.mul (RatQ.neg a) b) (RatQ.neg (RatQ.mul a b)) := by
  show ((-a.num) * b.num) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_mul]

theorem crMul_neg (a b : RatQ) : RatQ.eqv (RatQ.mul a (RatQ.neg b)) (RatQ.neg (RatQ.mul a b)) := by
  show (a.num * (-b.num)) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_neg]

theorem crMul_add (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.add b c)) (RatQ.add (RatQ.mul a b) (RatQ.mul a c)) := by
  show (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
       ((a.den * b.den * (a.den * c.den) : Nat) : Int) =
       (a.num * b.num * ((a.den * c.den : Nat) : Int) +
        a.num * c.num * ((a.den * b.den : Nat) : Int)) *
       ((a.den * (b.den * c.den) : Nat) : Int)
  rw [Int.mul_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
      Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 :
      a.num * (b.num * (c.den : Int)) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int))) =
      a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num b.num (c.den : Int)]
    rw [Int.mul_assoc (a.num * b.num) (c.den : Int)]
    rw [Int.mul_assoc (a.num * b.num) ((a.den : Int) * (c.den : Int))]
    apply congrArg (fun z => a.num * b.num * z)
    rw [Int.mul_comm (c.den : Int), Int.mul_assoc ((a.den : Int) * (b.den : Int)),
        Int.mul_comm ((a.den : Int) * (c.den : Int)) (c.den : Int)]
    rw [Int.mul_comm ((a.den : Int) * (b.den : Int)), Int.mul_assoc]
    rw [Int.mul_assoc (a.den : Int) (c.den : Int), Int.mul_comm (c.den : Int) ((a.den : Int) * (b.den : Int))]
    rw [Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
    rw [← Int.mul_assoc (c.den : Int) (a.den : Int), Int.mul_comm (c.den : Int) (a.den : Int)]
  have h2 :
      a.num * (c.num * (b.den : Int)) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int))) =
      a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num c.num (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) ((a.den : Int) * (b.den : Int))]
    apply congrArg (fun z => a.num * c.num * z)
    rw [Int.mul_comm (b.den : Int), Int.mul_assoc ((a.den : Int) * (b.den : Int))]
    rw [Int.mul_assoc (a.den : Int) (c.den : Int) (b.den : Int), Int.mul_comm (c.den : Int) (b.den : Int)]
  rw [h1, h2]

theorem crAdd_mul (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.add a b) c) (RatQ.add (RatQ.mul a c) (RatQ.mul b c)) :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv (RatQ.add a b) c)
    (RatQ.eqv_trans (crMul_add c a b)
      (crEqv_add_congr (RatQ.mul_comm_eqv c a) (RatQ.mul_comm_eqv c b)))

theorem crMul_sub (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.sub b c)) (RatQ.sub (RatQ.mul a b) (RatQ.mul a c)) :=
  RatQ.eqv_trans (crMul_add a b (RatQ.neg c))
    (crEqv_add_congr (RatQ.eqv_refl _) (crMul_neg a c))

theorem crSub_mul (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.sub a b) c) (RatQ.sub (RatQ.mul a c) (RatQ.mul b c)) :=
  RatQ.eqv_trans (crAdd_mul a (RatQ.neg b) c)
    (crEqv_add_congr (RatQ.eqv_refl _) (crNeg_mul b c))

theorem crAdd_sub_cancel (a b : RatQ) : RatQ.eqv (RatQ.sub (RatQ.add a b) b) a := by
  have h1 : RatQ.eqv (RatQ.add (RatQ.add a b) (RatQ.neg b))
                     (RatQ.add a (RatQ.add b (RatQ.neg b))) := crAdd_assoc a b (RatQ.neg b)
  have h2 : RatQ.eqv (RatQ.add a (RatQ.add b (RatQ.neg b))) (RatQ.add a RatQ.zero) :=
    crEqv_add_congr (RatQ.eqv_refl a) (crAdd_neg_self b)
  exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 (crAdd_zero a))

theorem crSub_add_cancel (a b : RatQ) : RatQ.eqv (RatQ.add (RatQ.sub a b) b) a := by
  have h1 : RatQ.eqv (RatQ.add (RatQ.add a (RatQ.neg b)) b)
                     (RatQ.add a (RatQ.add (RatQ.neg b) b)) := crAdd_assoc a (RatQ.neg b) b
  have h2 : RatQ.eqv (RatQ.add (RatQ.neg b) b) RatQ.zero :=
    RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg b) b) (crAdd_neg_self b)
  exact RatQ.eqv_trans h1
    (RatQ.eqv_trans (crEqv_add_congr (RatQ.eqv_refl a) h2) (crAdd_zero a))

theorem crSub_le_sub {a b c d : RatQ} (hab : RatQ.le a b) (hcd : RatQ.le d c) :
    RatQ.le (RatQ.sub a c) (RatQ.sub b d) :=
  RatQ.add_le_add hab (RatQ.neg_le_neg hcd)

theorem crSub_nonneg_iff (a b : RatQ) : RatQ.le RatQ.zero (RatQ.sub b a) ↔ RatQ.le a b := by
  rw [RatQ.zero_le_iff]
  show (0 : Int) ≤ b.num * (a.den : Int) + (-a.num) * (b.den : Int) ↔
       a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  rw [Int.neg_mul, ← Int.sub_eq_add_neg]
  exact Int.sub_nonneg

theorem crLe_sub_iff_add_le (a b c : RatQ) :
    RatQ.le a (RatQ.sub b c) ↔ RatQ.le (RatQ.add a c) b := by
  constructor
  · intro h
    have h1 := RatQ.add_le_add h (RatQ.le_refl c)
    exact crLe_of_eqv_right h1 (crSub_add_cancel b c)
  · intro h
    have h1 := RatQ.add_le_add h (RatQ.le_refl (RatQ.neg c))
    exact crLe_of_eqv_left (RatQ.eqv_symm (crAdd_sub_cancel a c)) h1

theorem crSub_le_iff_le_add (a b c : RatQ) :
    RatQ.le (RatQ.sub a b) c ↔ RatQ.le a (RatQ.add c b) := by
  constructor
  · intro h
    have h1 := RatQ.add_le_add h (RatQ.le_refl b)
    exact crLe_of_eqv_left (RatQ.eqv_symm (crSub_add_cancel a b)) h1
  · intro h
    have h1 := RatQ.add_le_add h (RatQ.le_refl (RatQ.neg b))
    exact crLe_of_eqv_right h1 (crAdd_sub_cancel c b)

theorem crMul_nonneg_of_nonpos {a b : RatQ} (ha : RatQ.le a RatQ.zero) (hb : RatQ.le b RatQ.zero) :
    RatQ.le RatQ.zero (RatQ.mul a b) := by
  have ha' : a.num ≤ 0 := by
    have h : a.num * ((1 : Nat) : Int) ≤ 0 * (a.den : Int) := ha
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul] at h
    exact h
  have hb' : b.num ≤ 0 := by
    have h : b.num * ((1 : Nat) : Int) ≤ 0 * (b.den : Int) := hb
    rw [Int.natCast_one, Int.mul_one, Int.zero_mul] at h
    exact h
  rw [RatQ.zero_le_iff]
  exact crInt_mul_nonneg_of_nonpos ha' hb'

theorem crLe_total (a b : RatQ) : RatQ.le a b ∨ RatQ.le b a := by
  cases h : RatQ.bleRat a b with
  | true => exact Or.inl ((RatQ.bleRat_iff a b).mp h)
  | false =>
    have hnot : ¬ RatQ.le a b := by
      intro hle
      have ht := (RatQ.bleRat_iff a b).mpr hle
      exact Bool.noConfusion (h.symm.trans ht)
    exact Or.inr (Int.le_of_lt (Int.not_le.mp hnot))

theorem crNot_le_of_lt {a b : RatQ} (hlt : RatQ.lt a b) (hle : RatQ.le b a) : False :=
  Int.not_lt.mpr hle hlt

theorem crLt_of_not_le {a b : RatQ} (h : ¬ RatQ.le a b) : RatQ.lt b a :=
  Int.not_le.mp h

theorem crLe_of_not_lt {a b : RatQ} (h : ¬ RatQ.lt a b) : RatQ.le b a :=
  Int.not_lt.mp h

theorem crContains_of_eqv {iv : QInterval} {x y : RatQ}
    (hxy : RatQ.eqv x y) (hx : RatInterval.contains iv x) :
    RatInterval.contains iv y :=
  ⟨crLe_of_eqv_right hx.1 hxy, crLe_of_eqv_left (RatQ.eqv_symm hxy) hx.2⟩

/-! ### `LinAlg.sumFinRatQ` & `List` Sum Bridges -/

/-- Structural list sum over `RatQ` for decision trees & greedy LP proofs. -/
def crSumList : List RatQ → RatQ
  | [] => RatQ.zero
  | x :: xs => RatQ.add x (crSumList xs)

/-- Exact list inner product `∑ p_i * v_i`. -/
def crDotList : List RatQ → List RatQ → RatQ
  | [], _ => RatQ.zero
  | p :: ps, vs =>
    match vs with
    | [] => RatQ.zero
    | v :: vs' => RatQ.add (RatQ.mul p v) (crDotList ps vs')

theorem crSumFinRatQ_congr {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, RatQ.eqv (f i) (g i)) :
    RatQ.eqv (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ n ih =>
    exact crEqv_add_congr (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem crSumFinRatQ_le_sum {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, RatQ.le (f i) (g i)) :
    RatQ.le (sumFinRatQ f) (sumFinRatQ g) := by
  induction n with
  | zero => exact RatQ.le_refl RatQ.zero
  | succ n ih =>
    exact RatQ.add_le_add (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem crSumFinRatQ_add {n : Nat} (f g : Fin n → RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.add (f i) (g i)))
             (RatQ.add (sumFinRatQ f) (sumFinRatQ g)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (crAdd_zero RatQ.zero)
  | succ n ih =>
    let fl := fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let gl := fun i : Fin n => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let fn := f ⟨n, Nat.lt_succ_self n⟩
    let gn := g ⟨n, Nat.lt_succ_self n⟩
    have hstep : RatQ.eqv (RatQ.add (sumFinRatQ (fun i => RatQ.add (fl i) (gl i))) (RatQ.add fn gn))
                          (RatQ.add (RatQ.add (sumFinRatQ fl) (sumFinRatQ gl)) (RatQ.add fn gn)) :=
      crEqv_add_congr (ih fl gl) (RatQ.eqv_refl _)
    have hrearr :
        ∀ a b c d : RatQ,
          RatQ.eqv (RatQ.add (RatQ.add a b) (RatQ.add c d))
                   (RatQ.add (RatQ.add a c) (RatQ.add b d)) := by
      intro a b c d
      have h1 := crAdd_assoc a b (RatQ.add c d)
      have h2 : RatQ.eqv (RatQ.add b (RatQ.add c d)) (RatQ.add c (RatQ.add b d)) := by
        have p1 := RatQ.eqv_symm (crAdd_assoc b c d)
        have p2 := crEqv_add_congr (RatQ.add_comm_eqv b c) (RatQ.eqv_refl d)
        have p3 := crAdd_assoc c b d
        exact RatQ.eqv_trans p1 (RatQ.eqv_trans p2 p3)
      have h3 := crEqv_add_congr (RatQ.eqv_refl a) h2
      have h4 := RatQ.eqv_symm (crAdd_assoc a c (RatQ.add b d))
      exact RatQ.eqv_trans h1 (RatQ.eqv_trans h3 h4)
    exact RatQ.eqv_trans hstep (hrearr _ _ _ _)

theorem crSumFinRatQ_mul_right {n : Nat} (f : Fin n → RatQ) (c : RatQ) :
    RatQ.eqv (sumFinRatQ (fun i => RatQ.mul (f i) c))
             (RatQ.mul (sumFinRatQ f) c) := by
  induction n with
  | zero => exact RatQ.eqv_symm (crZero_mul c)
  | succ n ih =>
    have h1 := crEqv_add_congr
      (ih (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (RatQ.eqv_refl (RatQ.mul (f ⟨n, Nat.lt_succ_self n⟩) c))
    exact RatQ.eqv_trans h1 (RatQ.eqv_symm (crAdd_mul _ _ c))

theorem crSumList_nonneg {xs : List RatQ} (h : ∀ x, x ∈ xs → RatQ.le RatQ.zero x) :
    RatQ.le RatQ.zero (crSumList xs) := by
  induction xs with
  | nil => exact RatQ.le_refl RatQ.zero
  | cons a tl ih =>
    have ha : RatQ.le RatQ.zero a := h a (List.Mem.head tl)
    have htl : RatQ.le RatQ.zero (crSumList tl) := ih (fun x hx => h x (List.Mem.tail a hx))
    exact crLe_of_eqv_left (RatQ.eqv_symm (crAdd_zero RatQ.zero)) (RatQ.add_le_add ha htl)

theorem crSumList_append (xs ys : List RatQ) :
    RatQ.eqv (crSumList (xs ++ ys)) (RatQ.add (crSumList xs) (crSumList ys)) := by
  induction xs with
  | nil => exact RatQ.eqv_symm (crZero_add (crSumList ys))
  | cons a tl ih =>
    exact RatQ.eqv_trans (crEqv_add_congr (RatQ.eqv_refl a) ih)
      (RatQ.eqv_symm (crAdd_assoc a (crSumList tl) (crSumList ys)))

theorem crSumList_eqv_sumFinRatQ (xs : List RatQ) :
    RatQ.eqv (crSumList xs) (sumFinRatQ (fun i : Fin xs.length => xs[i.val]'i.isLt)) := by
  induction xs with
  | nil => exact RatQ.eqv_refl RatQ.zero
  | cons a tl ih =>
    -- Prove by reversing `snoc` vs `cons`: relate `sumFinRatQ` on `a :: tl`
    suffices hstep :
        ∀ (k : Nat) (f : Fin (k + 1) → RatQ),
          RatQ.eqv (RatQ.add (f ⟨0, Nat.zero_lt_succ k⟩)
                             (sumFinRatQ (fun i : Fin k => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)))
                   (sumFinRatQ f) by
      have h1 := crEqv_add_congr (RatQ.eqv_refl a) ih
      exact RatQ.eqv_trans h1 (hstep tl.length (fun i : Fin (a :: tl).length => (a :: tl)[i.val]'i.isLt))
    intro k
    induction k with
    | zero =>
      intro f
      exact RatQ.eqv_trans (crAdd_zero _) (RatQ.eqv_symm (crZero_add _))
    | succ k ihk =>
      intro f
      have hsub := ihk (fun i : Fin (k + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      show RatQ.eqv
        (RatQ.add (f ⟨0, Nat.zero_lt_succ (k + 1)⟩)
          (RatQ.add (sumFinRatQ (fun i : Fin k => f ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ i.isLt)⟩))
                    (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩)))
        (RatQ.add (sumFinRatQ (fun i : Fin (k + 1) => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                  (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩))
      exact RatQ.eqv_trans
        (RatQ.eqv_symm (crAdd_assoc _ _ _))
        (crEqv_add_congr hsub (RatQ.eqv_refl _))

/-- Exact rational inner product over a list of `(p_i, v_i)` pairs via `LinAlg.sumFinRatQ`. -/
def crListInnerFin (ps : List (RatQ × RatQ)) : RatQ :=
  sumFinRatQ (fun i : Fin ps.length => RatQ.mul (ps[i.val]'i.isLt).1 (ps[i.val]'i.isLt).2)

/-- Nonnegative scalar scaling of a `QInterval` (`0 ≤ w → w · [lo, hi] = [w·lo, w·hi]`). -/
def crScaleBox (w : RatQ) (hw : RatQ.le RatQ.zero w) (iv : QInterval) : QInterval :=
  ⟨RatQ.mul w iv.lo, RatQ.mul w iv.hi, RatQ.mul_le_mul_of_nonneg_left iv.valid hw⟩

theorem crScaleBox_contains (w : RatQ) (hw : RatQ.le RatQ.zero w) {iv : QInterval} {x : RatQ}
    (hx : RatInterval.contains iv x) :
    RatInterval.contains (crScaleBox w hw iv) (RatQ.mul w x) :=
  ⟨RatQ.mul_le_mul_of_nonneg_left hx.1 hw, RatQ.mul_le_mul_of_nonneg_left hx.2 hw⟩

/-! ### Zero-Axiom Constructive `List` Map Helpers (Zero `Quot.sound`, Zero `Classical.choice`) -/

theorem crMem_map_of_mem {α β : Type} (f : α → β) {a : α} {xs : List α} (h : a ∈ xs) :
    f a ∈ xs.map f := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head => exact List.Mem.head _
    | tail _ hm => exact List.Mem.tail _ (ih hm)

theorem crExists_of_mem_map {α β : Type} {f : α → β} {b : β} {xs : List α} (h : b ∈ xs.map f) :
    ∃ a, a ∈ xs ∧ f a = b := by
  induction xs with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head => exact ⟨hd, List.Mem.head tl, rfl⟩
    | tail _ hm =>
      rcases ih hm with ⟨a, ha, heq⟩
      exact ⟨a, List.Mem.tail hd ha, heq⟩

theorem crGetElem_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (h1 : i < (xs.map f).length) (h2 : i < xs.length),
      (xs.map f)[i]'h1 = f (xs[i]'h2)
  | [], _, _, h2 => False.elim (Nat.not_lt_zero _ h2)
  | _ :: _, 0, _, _ => rfl
  | _ :: tl, k + 1, h1, h2 =>
      crGetElem_map f tl k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

end CausalRepairCert.Core
