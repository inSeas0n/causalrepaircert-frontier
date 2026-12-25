/-
  CausalRepairCert.Spec.InheritedBudgets — Pillar 4 Tier-2 Executable Model
  Runtime execution core over `ConstellationCore.Protocol` (`TransSys`, `EpochMono`),
  committed contracts (`intervalPlanToBudgetTree`: `v = V^c_{s+1}`), recursively feasible
  inherited risk budgets (`Eq. 6`, `Theorem 3`), signed execution permits with replay-nonce
  protection (`Appendix C`), and unconditional risk bound `(1 - β)·δ + β`.
-/
import Vendor.ConstellationCoreSingle
import CausalRepairCert.Spec.SecuritySpec
import CausalRepairCert.Spec.ContractEligibility
import CausalRepairCert.Spec.SimplexBoxMDP
import CausalRepairCert.Spec.SelectionValidity
import CausalRepairCert.Core

namespace CausalRepairCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open ConstellationCore.Protocol
open ConstellationCore.RatInterval
open CausalRepairCert.Core

/-- Signed runtime execution permit binding an action to plan, call, resource version, expiry & nonce. -/
structure ExecutionPermit where
  planId : Nat
  callId : Nat
  resourceVersion : Nat
  expiryStep : Nat
  nonce : Nat
deriving DecidableEq, Repr

/-- Finite-horizon inherited-risk-budget replanning tree (`Eq. 6`, `Theorem 3`). -/
inductive BudgetTree where
  | done (harm : RatQ) (finalBudget : RatQ)
  | replan (budget : RatQ) (branches : List (QInterval × RatQ × BudgetTree))

/-- Root budget `r_s` of an inherited-budget tree. -/
def budgetTreeRoot : BudgetTree → RatQ
  | .done _ r => r
  | .replan r _ => r

mutual
/-- Executable recursive feasibility check for Eq. (6):
    `max_{K ∈ K_j} <K, v> ≤ r_s`, `v_k ∈ [0, 1]`, `r_{s+1} = v_k`, and `r_{T+1} ≥ y`. -/
def checkBudgetTreeFeasible : BudgetTree → Bool
  | .done y r =>
    RatQ.bleRat RatQ.zero y && RatQ.bleRat y r && RatQ.bleRat r RatQ.one
  | .replan r bs =>
    RatQ.bleRat RatQ.zero r && RatQ.bleRat r RatQ.one &&
    checkSimplexBoxFeasible (bs.map Prod.fst) &&
    checkBudgetBranchesFeasible bs &&
    RatQ.bleRat (evalSimplexBoxMax (bs.map (fun br => (br.1, br.2.1)))) r

def checkBudgetBranchesFeasible : List (QInterval × RatQ × BudgetTree) → Bool
  | [] => true
  | br :: tl =>
    RatQ.bleRat RatQ.zero br.2.1 &&
    RatQ.bleRat br.2.1 RatQ.one &&
    RatQ.beqRat (budgetTreeRoot br.2.2) br.2.1 &&
    checkBudgetTreeFeasible br.2.2 &&
    checkBudgetBranchesFeasible tl
end

mutual
/-- Committed-contract compilation (`Sec. 2`, `v = V^c_{s+1}`): turns any `IntervalPlan`
    into a deterministic `BudgetTree` whose root budget equals `evalIntervalPlanHi`. -/
def intervalPlanToBudgetTree : IntervalPlan → BudgetTree
  | .terminal hb _ _ => .done hb.hi hb.hi
  | .decision _ _ _ bs => .replan (evalSimplexBoxMax (evalIntervalBranchesHi bs))
      (intervalBranchesToBudget bs)

def intervalBranchesToBudget :
    List (QInterval × IntervalPlan) → List (QInterval × RatQ × BudgetTree)
  | [] => []
  | (bx, child) :: tl =>
    (bx, evalIntervalPlanHi child, intervalPlanToBudgetTree child) :: intervalBranchesToBudget tl
end

mutual
/-- Check that all terminal harm boxes in an `IntervalPlan` lie within `[0, 1]`. -/
def checkIntervalPlanUnitHarms : IntervalPlan → Bool
  | .terminal hb _ _ => RatQ.bleRat RatQ.zero hb.lo && RatQ.bleRat hb.hi RatQ.one
  | .decision _ _ _ bs => checkIntervalBranchesUnitHarms bs

def checkIntervalBranchesUnitHarms : List (QInterval × IntervalPlan) → Bool
  | [] => true
  | br :: tl => checkIntervalPlanUnitHarms br.2 && checkIntervalBranchesUnitHarms tl
end

/-- Runtime execution state monitored by the causal repair core (`Protocol.TransSys`). -/
structure RuntimeExecState where
  step : Nat
  committedPlanId : Nat
  resourceVersion : Nat
  currentBudget : RatQ
  upperCondRisk : RatQ
  mediated : Bool
  permitBound : Bool
  terminated : Bool
  terminalHarm : RatQ
  consumedNonces : List Nat
  activeBudget : BudgetTree
  activeExact : ContractTree

/-- Decidable admission gate for a signed execution permit against the active runtime state
    including duplicate-request nonce replay rejection (`Appendix C`). -/
def checkPermitAdmit (st : RuntimeExecState) (pmt : ExecutionPermit) (proposedCallId : Nat) : Bool :=
  st.mediated &&
  st.permitBound &&
  (!st.terminated) &&
  decide (pmt.planId = st.committedPlanId) &&
  decide (pmt.callId = proposedCallId) &&
  decide (pmt.resourceVersion = st.resourceVersion) &&
  decide (st.step ≤ pmt.expiryStep) &&
  checkAll (fun n => decide (n ≠ pmt.nonce)) st.consumedNonces

/-- Coverage event `Ω_D` aligning an exact execution tree with an inherited-budget tree. -/
inductive BudgetOmegaDCovers : ContractTree → BudgetTree → Prop where
  | done (y yCap r : RatQ) (pOk iOk : Bool) (hy : RatQ.le y yCap) :
      BudgetOmegaDCovers (.terminal y pOk iOk) (.done yCap r)
  | replan (act : Nat) (pOk iOk : Bool) (r : RatQ)
      (eb : List (RatQ × ContractTree))
      (bb : List (QInterval × RatQ × BudgetTree))
      (hlen : eb.length = bb.length)
      (hp_nn : ∀ (i : Nat) (hi : i < eb.length), RatQ.le RatQ.zero (eb[i]'hi).1)
      (hp_sum : RatQ.eqv (crSumList (eb.map Prod.fst)) RatQ.one)
      (hbox : ∀ (i : Nat) (h1 : i < eb.length) (h2 : i < bb.length),
        RatInterval.contains (bb[i]'h2).1 (eb[i]'h1).1)
      (hchild : ∀ (i : Nat) (h1 : i < eb.length) (h2 : i < bb.length),
        BudgetOmegaDCovers (eb[i]'h1).2 (bb[i]'h2).2.2) :
      BudgetOmegaDCovers (.decision act pOk iOk eb) (.replan r bb)

/-- Exact unconditional marginal risk ceiling `(1 - β) · δ + β` (`Theorem 3`). -/
def evalUnconditionalCeiling (beta delta : RatQ) : RatQ :=
  RatQ.add (RatQ.mul (RatQ.sub RatQ.one beta) delta) beta

/-- Exact marginal harm under coverage failure probability `β`, good-event risk `pGood`,
    and failure-event risk `pBad`: `(1 - β) · pGood + β · pBad`. -/
def evalMarginalHarm (beta pGood pBad : RatQ) : RatQ :=
  RatQ.add (RatQ.mul (RatQ.sub RatQ.one beta) pGood) (RatQ.mul beta pBad)

/-- Non-question-begging runtime step relation coupled directly to `checkPermitAdmit` and
    stepping down an actual branch of `activeBudget` / `activeExact` (never asserting post-state
    risk bounds verbatim — those are derived inductively via `thm3_inherited_budget_episode_sound`). -/
def runtimeStep (s s' : RuntimeExecState) : Prop :=
  (∃ pmt callId, checkPermitAdmit s pmt callId = true ∧
    s'.consumedNonces = pmt.nonce :: s.consumedNonces) ∧
  s'.mediated = true ∧
  s'.permitBound = true ∧
  s'.step = s.step + 1 ∧
  s'.committedPlanId = s.committedPlanId ∧
  ((∃ (act : Nat) (pOk iOk : Bool) (r : RatQ)
      (eb : List (RatQ × ContractTree)) (bb : List (QInterval × RatQ × BudgetTree))
      (i : Nat) (h1 : i < eb.length) (h2 : i < bb.length),
      s.activeExact = .decision act pOk iOk eb ∧
      s.activeBudget = .replan r bb ∧
      s'.terminated = false ∧
      s'.activeExact = (eb[i]'h1).2 ∧
      s'.activeBudget = (bb[i]'h2).2.2 ∧
      s'.currentBudget = (bb[i]'h2).2.1 ∧
      s'.upperCondRisk = evalGFormulaRisk (eb[i]'h1).2) ∨
   (∃ (y yCap r : RatQ) (pOk iOk : Bool),
      s.activeExact = .terminal y pOk iOk ∧
      s.activeBudget = .done yCap r ∧
      s'.terminated = true ∧
      s'.activeExact = s.activeExact ∧
      s'.activeBudget = s.activeBudget ∧
      s'.currentBudget = s.currentBudget ∧
      s'.terminalHarm = y ∧
      s'.upperCondRisk = y))

/-- Runtime safety transition system initialized at committed `initPlanId` and feasible `initBudget`
    covered by `initExact` on `Ω_D`. -/
def runtimeTransSys (initPlanId : Nat) (initBudget : BudgetTree) (initExact : ContractTree) :
    TransSys RuntimeExecState where
  init := fun s =>
    s.step = 0 ∧
    s.committedPlanId = initPlanId ∧
    s.mediated = true ∧
    s.permitBound = true ∧
    s.terminated = false ∧
    s.activeBudget = initBudget ∧
    s.activeExact = initExact ∧
    checkBudgetTreeFeasible initBudget = true ∧
    BudgetOmegaDCovers initExact initBudget ∧
    RatQ.eqv s.currentBudget (budgetTreeRoot initBudget) ∧
    s.upperCondRisk = evalGFormulaRisk initExact
  step := runtimeStep

end CausalRepairCert.Spec
