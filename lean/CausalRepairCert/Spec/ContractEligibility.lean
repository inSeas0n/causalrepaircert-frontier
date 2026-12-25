/-
  CausalRepairCert.Spec.ContractEligibility — Pillar 1 Tier-2 Executable Model
  Multi-step repair contracts `c = (b, g^c)` as finite decision trees, branch-wise policy +
  intent eligibility `E_t(h)` (Eq. 1), deterministic edit-distance ordering, and longitudinal
  g-formula causal risk recursion (Eq. 2, Theorem 1, Figure 1 payment-timeout instance).
-/
import Vendor.ConstellationCoreSingle
import CausalRepairCert.Spec.SecuritySpec
import CausalRepairCert.Core

namespace CausalRepairCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.LinAlg
open ConstellationCore.CertComb
open CausalRepairCert.Core

/-- Multi-step repair contract `c = (b, g^c)` with exact transition probabilities at each branch. -/
inductive ContractTree where
  | terminal (harm : RatQ) (policyOk : Bool) (intentOk : Bool)
  | decision (actionId : Nat) (policyOk : Bool) (intentOk : Bool)
             (branches : List (RatQ × ContractTree))

mutual
/-- Branch-wise policy compliance across every reachable node of a contract tree (`PolicyOK_Φ`). -/
def checkTreePolicyOk : ContractTree → Bool
  | .terminal _ pOk _ => pOk
  | .decision _ pOk _ bs => pOk && checkBranchesPolicyOk bs

def checkBranchesPolicyOk : List (RatQ × ContractTree) → Bool
  | [] => true
  | br :: tl => checkTreePolicyOk br.2 && checkBranchesPolicyOk tl
end

mutual
/-- Branch-wise intent preservation across every reachable node of a contract tree (`IntentOK`). -/
def checkTreeIntentOk : ContractTree → Bool
  | .terminal _ _ iOk => iOk
  | .decision _ _ iOk bs => iOk && checkBranchesIntentOk bs

def checkBranchesIntentOk : List (RatQ × ContractTree) → Bool
  | [] => true
  | br :: tl => checkTreeIntentOk br.2 && checkBranchesIntentOk tl
end

/-- Combined branch-wise eligibility predicate `c ∈ E_t(h)` (`Eq. 1`). -/
def checkTreeEligible (c : ContractTree) : Bool :=
  checkTreePolicyOk c && checkTreeIntentOk c

/-- Recursive propositional branch-wise policy compliance. -/
inductive TreePolicyOk : ContractTree → Prop where
  | terminal (y : RatQ) (iOk : Bool) : TreePolicyOk (.terminal y true iOk)
  | decision (act : Nat) (iOk : Bool) (bs : List (RatQ × ContractTree))
      (hsub : ∀ br, br ∈ bs → TreePolicyOk br.2) :
      TreePolicyOk (.decision act true iOk bs)

/-- Recursive propositional branch-wise intent preservation. -/
inductive TreeIntentOk : ContractTree → Prop where
  | terminal (y : RatQ) (pOk : Bool) : TreeIntentOk (.terminal y pOk true)
  | decision (act : Nat) (pOk : Bool) (bs : List (RatQ × ContractTree))
      (hsub : ∀ br, br ∈ bs → TreeIntentOk br.2) :
      TreeIntentOk (.decision act pOk true bs)

mutual
/-- Exact longitudinal g-formula causal risk recursion `q_t(h, c)` (`Theorem 1`, `Eq. 2`). -/
def evalGFormulaRisk : ContractTree → RatQ
  | .terminal harm _ _ => harm
  | .decision _ _ _ bs => evalGFormulaBranches bs

def evalGFormulaBranches : List (RatQ × ContractTree) → RatQ
  | [] => RatQ.zero
  | br :: tl => RatQ.add (RatQ.mul br.1 (evalGFormulaRisk br.2)) (evalGFormulaBranches tl)
end

/-- Stochastic continuation mixture `V_s^g(h) = ∑_b g_s(b | h) Q_s^g(h, b)` (`Theorem 1`). -/
def evalStochasticMix {m : Nat} (g : Fin m → RatQ) (q : Fin m → RatQ) : RatQ :=
  crInnerFin g q

/-- Well-formedness of a contract tree's exact transition kernels and terminal `[0, 1]` harms. -/
inductive ValidExactTree : ContractTree → Prop where
  | terminal (harm : RatQ) (pOk iOk : Bool)
      (h0 : RatQ.le RatQ.zero harm) (h1 : RatQ.le harm RatQ.one) :
      ValidExactTree (.terminal harm pOk iOk)
  | decision (act : Nat) (pOk iOk : Bool) (bs : List (RatQ × ContractTree))
      (hdist : ProbDistSpec (fun i : Fin bs.length => (bs[i.val]'i.isLt).1))
      (hchildren : ∀ br, br ∈ bs → ValidExactTree br.2) :
      ValidExactTree (.decision act pOk iOk bs)

/-- Deterministic edit-distance + tie-breaker key `(editDist, tieRank)` (`Sec. 2`). -/
structure EditKey where
  editDist : Nat
  tieRank : Nat
deriving DecidableEq, Repr

/-- Strict lexicographic comparison on `EditKey` for deterministic candidate ranking. -/
def editKeyLt (a b : EditKey) : Bool :=
  decide (a.editDist < b.editDist) ||
    (decide (a.editDist = b.editDist) && decide (a.tieRank < b.tieRank))

/-- Non-strict lexicographic comparison `a ≤ b` on `EditKey`. -/
def editKeyLe (a b : EditKey) : Bool :=
  decide (a.editDist < b.editDist) ||
    (decide (a.editDist = b.editDist) && decide (a.tieRank ≤ b.tieRank))

end CausalRepairCert.Spec
