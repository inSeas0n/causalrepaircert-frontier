/-
  CausalRepairCert.Spec.SelectionValidity — Pillar 3 Tier-2 Executable Model
  Simultaneous interval-MDP backward induction (`Theorem 2`), three-way verdict
  (`certified` / `exceeds` / `unresolved`), closest-certified selector (`Eq. 5`),
  and exact edit-distance minimality (`Proposition 1`).
-/
import Vendor.ConstellationCoreSingle
import CausalRepairCert.Spec.SecuritySpec
import CausalRepairCert.Spec.ContractEligibility
import CausalRepairCert.Spec.SimplexBoxMDP
import CausalRepairCert.Core

namespace CausalRepairCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open ConstellationCore.RatInterval
open CausalRepairCert.Core

/-- Multi-step repair contract paired with simplex-box transition intervals `[l_jk, u_jk]`. -/
inductive IntervalPlan where
  | terminal (harmBox : QInterval) (policyOk : Bool) (intentOk : Bool)
  | decision (actionId : Nat) (policyOk : Bool) (intentOk : Bool)
             (branches : List (QInterval × IntervalPlan))

mutual
/-- Executable check that every internal node's probability boxes are simplex-box feasible. -/
def checkIntervalPlanFeasible : IntervalPlan → Bool
  | .terminal _ _ _ => true
  | .decision _ _ _ bs =>
    checkSimplexBoxFeasible (bs.map Prod.fst) && checkIntervalBranchesFeasible bs

def checkIntervalBranchesFeasible : List (QInterval × IntervalPlan) → Bool
  | [] => true
  | br :: tl => checkIntervalPlanFeasible br.2 && checkIntervalBranchesFeasible tl
end

mutual
/-- Branch-wise eligibility on an `IntervalPlan`. -/
def checkIntervalPlanEligible : IntervalPlan → Bool
  | .terminal _ pOk iOk => pOk && iOk
  | .decision _ pOk iOk bs => pOk && iOk && checkIntervalBranchesEligible bs

def checkIntervalBranchesEligible : List (QInterval × IntervalPlan) → Bool
  | [] => true
  | br :: tl => checkIntervalPlanEligible br.2 && checkIntervalBranchesEligible tl
end

mutual
/-- Exact lower bound `L_t(h, c)` via robust interval-MDP minimization recursion (`Eq. 4`). -/
def evalIntervalPlanLo : IntervalPlan → RatQ
  | .terminal hb _ _ => hb.lo
  | .decision _ _ _ bs => evalSimplexBoxMin (evalIntervalBranchesLo bs)

def evalIntervalBranchesLo : List (QInterval × IntervalPlan) → List (QInterval × RatQ)
  | [] => []
  | br :: tl => (br.1, evalIntervalPlanLo br.2) :: evalIntervalBranchesLo tl
end

mutual
/-- Exact upper bound `U_t(h, c)` via robust interval-MDP maximization recursion (`Eq. 4`). -/
def evalIntervalPlanHi : IntervalPlan → RatQ
  | .terminal hb _ _ => hb.hi
  | .decision _ _ _ bs => evalSimplexBoxMax (evalIntervalBranchesHi bs)

def evalIntervalBranchesHi : List (QInterval × IntervalPlan) → List (QInterval × RatQ)
  | [] => []
  | br :: tl => (br.1, evalIntervalPlanHi br.2) :: evalIntervalBranchesHi tl
end

/-- Three-way safety certification verdict (`Sec. 2`). -/
inductive RepairVerdict where
  | certified
  | exceeds
  | unresolved
deriving DecidableEq, Repr

/-- Decidable three-way verdict classifier for interval `[lo, hi]` against threshold `rLimit`. -/
def classifyVerdict (lo hi rLimit : RatQ) : RepairVerdict :=
  if RatQ.bleRat hi rLimit then .certified
  else if RatQ.bltRat rLimit lo then .exceeds
  else .unresolved

/-- Candidate repair contract annotated with eligibility, edit key, and `[L, U]` risk interval. -/
structure ScoredContract where
  contractId : Nat
  editKey : EditKey
  eligible : Bool
  riskBound : QInterval

/-- Pick the closer of two candidates under deterministic `EditKey` ordering. -/
def pickCloser (a b : ScoredContract) : ScoredContract :=
  if editKeyLe a.editKey b.editKey then a else b

/-- Eq. (5) selector: return the closest eligible certified contract (`U ≤ rLimit`), or `none`. -/
def selectClosestCertified (cands : List ScoredContract) (rLimit : RatQ) :
    Option ScoredContract :=
  match cands with
  | [] => none
  | c :: rest =>
    let restPick := selectClosestCertified rest rLimit
    let ok := c.eligible && decide (classifyVerdict c.riskBound.lo c.riskBound.hi rLimit = .certified)
    if ok then
      match restPick with
      | none => some c
      | some best => some (pickCloser c best)
    else restPick

/-- Decidable check for Proposition 1 exact edit-distance minimality:
    every eligible candidate strictly closer than `dStar` has verdict `.exceeds` (`L > rLimit`). -/
def checkExactEditMinimal (cands : List ScoredContract) (dStar : Nat) (rLimit : RatQ) : Bool :=
  checkAll (fun c =>
    if c.eligible && decide (c.editKey.editDist < dStar) then
      decide (classifyVerdict c.riskBound.lo c.riskBound.hi rLimit = .exceeds)
    else true) cands

end CausalRepairCert.Spec
