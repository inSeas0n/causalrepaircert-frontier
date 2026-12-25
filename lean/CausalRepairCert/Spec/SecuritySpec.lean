/-
  CausalRepairCert.Spec.SecuritySpec — Tier-1 Normative Declarative Specification
  Imports ONLY vendored `Vendor.ConstellationCoreSingle` (zero Tier-2 project imports).
  Pure `Prop` declarations with zero `ite` branches inside `Prop` and zero orphaned specs.
  Grounded verbatim in Singh, Ganguly, Chen, Goel, Zhang, Hariri et al. (2026-11-30),
  "Policy-Constrained Causal Repair for Tool-Using Agents" (arXiv:2612.00565).
-/
import Vendor.ConstellationCoreSingle

namespace CausalRepairCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.RatInterval

/-- Exact rational inner product `<p, v>` over `Fin n` via `ConstellationCore.LinAlg.sumFinRatQ`. -/
def crInnerFin {n : Nat} (p v : Fin n → RatQ) : RatQ :=
  sumFinRatQ (fun i => RatQ.mul (p i) (v i))

/-- Valid finite probability distribution `p ∈ Δ(Fin n)` (`p_i ≥ 0` and `∑ p_i ≈ 1`). -/
def ProbDistSpec {n : Nat} (p : Fin n → RatQ) : Prop :=
  (∀ i : Fin n, RatQ.le RatQ.zero (p i)) ∧
  RatQ.eqv (sumFinRatQ p) RatQ.one

/-- Exact simplex-box uncertainty set `K_j = { p ∈ Δ(S_j) : l_jk ≤ p_k ≤ u_jk }` (`Eq. 3`),
    encoded directly via Pillar 13 `ConstellationCore.RatInterval.QInterval`. -/
def SimplexBoxSpec {n : Nat} (boxes : Fin n → QInterval) (p : Fin n → RatQ) : Prop :=
  ProbDistSpec p ∧ ∀ i : Fin n, RatInterval.contains (boxes i) (p i)

/-- Sound interval enclosure `[L_j, U_j]` of `<K, v>` simultaneously for every `K ∈ K_j` (`Eq. 4`). -/
def SimplexBoxEnclosureSpec {n : Nat} (boxes : Fin n → QInterval) (v : Fin n → RatQ)
    (enc : QInterval) : Prop :=
  ∀ p : Fin n → RatQ, SimplexBoxSpec boxes p → RatInterval.contains enc (crInnerFin p v)

/-- Branch-wise policy and intent eligibility `E_t(h)` (`Eq. 1`). -/
def ContractEligibleSpec (policyOk intentOk : Bool) : Prop :=
  policyOk = true ∧ intentOk = true

/-- Simultaneous selection-valid causal risk enclosure `L_t(h,c) ≤ q_t(h,c) ≤ U_t(h,c)` (`Thm. 2`). -/
def SelectionValidSpec (risk : RatQ) (bound : QInterval) : Prop :=
  RatInterval.contains bound risk

/-- Three-way certification verdict semantics (`certified` / `exceeds` / `unresolved`, Sec. 2). -/
def ThreeWayVerdictSpec (bound : QInterval) (rLimit : RatQ)
    (isCertified isExceeds : Prop) : Prop :=
  (isCertified ↔ RatQ.le bound.hi rLimit) ∧
  (isExceeds ↔ RatQ.lt rLimit bound.lo)

/-- Exact edit-distance minimality condition (`Prop. 1`): every closer eligible contract has `L > r_t`. -/
def EditMinimalitySpec (dStar : Nat) (cands : List (Nat × QInterval)) (rLimit : RatQ) : Prop :=
  ∀ item, item ∈ cands → item.1 < dStar → RatQ.lt rLimit item.2.lo

/-- Recursively feasible inherited risk budget step (`Eq. 6`, `Thm. 3`):
    `v(h') ∈ [0, 1]` and `∀ K ∈ K_j, <K, v> ≤ r_s`. -/
def InheritedBudgetStepSpec {n : Nat} (rCurr : RatQ)
    (boxes : Fin n → QInterval) (vSucc : Fin n → RatQ) : Prop :=
  (∀ i : Fin n, RatQ.le RatQ.zero (vSucc i) ∧ RatQ.le (vSucc i) RatQ.one) ∧
  (∀ p : Fin n → RatQ, SimplexBoxSpec boxes p → RatQ.le (crInnerFin p vSucc) rCurr)

/-- Unconditional marginal episode risk bound `P(Y = 1) ≤ (1 - β) · δ + β` (`Thm. 3`). -/
def UnconditionalRiskBoundSpec (beta delta pHarm : RatQ) : Prop :=
  RatQ.le pHarm (RatQ.add (RatQ.mul (RatQ.sub RatQ.one beta) delta) beta)

/-- Anti-Goodhart Dual-TCB dominance: ex-vendor Tier-1 ≤ 5% strictly implies inclusive ≤ 5%. -/
def AntiGoodhartDualTcbSpec (tier1 owned vendor : Nat) : Prop :=
  tier1 * 100 ≤ 5 * owned → tier1 * 100 ≤ 5 * (owned + vendor)

end CausalRepairCert.Spec
