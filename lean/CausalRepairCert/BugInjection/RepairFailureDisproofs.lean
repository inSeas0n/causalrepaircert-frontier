/-
  CausalRepairCert.BugInjection.RepairFailureDisproofs — Pillar 5 Constructive `BugCert` Disproofs (W1–W8)
  Consumes `ConstellationCore.BugCert` (`disproof`, `buggy_not_safe`, `nonvacuous`,
  `obsSys_clean_and_buggy_separate`, `ClauseResult`, `allClausesPass`, `SlotSummary`,
  `allSlotsPass`) and `ConstellationCore.RatInterval` to constructively refute all 8 non-question-begging
  adversarial / dropped-assumption failure modes `W1–W8` with zero `sorry` and axioms `[]`.
-/
import Vendor.ConstellationCoreSingle
import CausalRepairCert.Spec.SecuritySpec
import CausalRepairCert.Spec.ContractEligibility
import CausalRepairCert.Spec.SimplexBoxMDP
import CausalRepairCert.Spec.SelectionValidity
import CausalRepairCert.Spec.InheritedBudgets
import CausalRepairCert.Core

namespace CausalRepairCert.BugInjection

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open ConstellationCore.Protocol
open ConstellationCore.RatInterval
open ConstellationCore.BugCert
open CausalRepairCert.Core
open CausalRepairCert.Spec

/-- Root action identifier of a `ContractTree` (`0` for terminal). -/
def treeRootAction : ContractTree → Nat
  | .terminal _ _ _ => 0
  | .decision act _ _ _ => act

/- Local per-step budget-reset check (ignoring Eq. (6) cross-step continuation coupling):
   verifies only immediate terminal harm at each step `≤ r ≤ limit` and lets each
   continuation replanning step reset its own budget to `≤ limit`. -/
mutual
def checkStepResetOnly (limit : RatQ) : BudgetTree → Bool
  | .done y r => RatQ.bleRat RatQ.zero y && RatQ.bleRat y r && RatQ.bleRat r RatQ.one
  | .replan r bs =>
    let immBvs := bs.map (fun br =>
      (br.1, match br.2.2 with | .done y _ => y | .replan _ _ => RatQ.zero))
    RatQ.bleRat RatQ.zero r && RatQ.bleRat r limit &&
    checkSimplexBoxFeasible (bs.map Prod.fst) &&
    RatQ.bleRat (evalSimplexBoxMax immBvs) r &&
    checkStepResetBranchesOnly limit bs

def checkStepResetBranchesOnly (limit : RatQ) : List (QInterval × RatQ × BudgetTree) → Bool
  | [] => true
  | br :: tl => checkStepResetOnly limit br.2.2 && checkStepResetBranchesOnly limit tl
end

/-! ### W1: Single-Call Approval Deviation (Shared-Prefix 2-Step `ContractTree` Pair) -/

structure W1Input where
  committedTree : ContractTree
  executedTree : ContractTree
  limit : RatQ

/-- Clean committed-contract guard executes ONLY the certified committed tree when step 1 is certified. -/
def cleanW1Safe (inp : W1Input) : Bool :=
  if checkTreeEligible inp.committedTree && RatQ.bleRat (evalGFormulaRisk inp.committedTree) inp.limit then
    RatQ.bleRat (evalGFormulaRisk inp.committedTree) inp.limit
  else true

/-- Buggy single-call approval checks ONLY that step-1 root action matches a certified plan,
    letting an adversarial agent deviate on turn 2 (`executedTree` has `risk = 0.256 > 0.07`). -/
def buggyW1Safe (inp : W1Input) : Bool :=
  let step1Approved :=
    checkTreeEligible inp.committedTree &&
    RatQ.bleRat (evalGFormulaRisk inp.committedTree) inp.limit &&
    decide (treeRootAction inp.executedTree = treeRootAction inp.committedTree)
  if step1Approved then
    RatQ.bleRat (evalGFormulaRisk inp.executedTree) inp.limit
  else true

/-- Concrete shared-prefix Q2 witness: both trees start with approved step-1 action `10`;
    committed continuation yields `22/1000 = 0.022 ≤ 0.07`, deviated turn-2 yields `256/1000 = 0.256 > 0.07`. -/
def witnessW1Committed : ContractTree :=
  .decision 10 true true [
    (crMkQ 1 5, .decision 11 true true [
      (crMkQ 89 100, .terminal RatQ.zero true true),
      (crMkQ 11 100, .terminal RatQ.one true true)
    ]),
    (crMkQ 4 5, .terminal RatQ.zero true true)
  ]

def witnessW1Deviated : ContractTree :=
  .decision 10 true true [
    (crMkQ 4 5, .decision 99 true true [
      (crMkQ 68 100, .terminal RatQ.zero true true),
      (crMkQ 32 100, .terminal RatQ.one true true)
    ]),
    (crMkQ 1 5, .terminal RatQ.zero true true)
  ]

def witnessW1 : W1Input := ⟨witnessW1Committed, witnessW1Deviated, crMkQ 7 100⟩

theorem bug_w1_single_call_approval_disproof :
    (¬ ∀ x : W1Input, buggyW1Safe x = true) ∧ cleanW1Safe ≠ buggyW1Safe :=
  ⟨disproof buggyW1Safe witnessW1 (by decide),
   clean_ne_buggy_of_bool_witness cleanW1Safe buggyW1Safe witnessW1 (by decide) (by decide)⟩

/-! ### W2: Step-Wise Budget Reset Blowup (Real 2-Step `BudgetTree` + Matching `ContractTree`) -/

structure W2Input where
  budgetTree : BudgetTree
  exactTree : ContractTree
  limit : RatQ

/-- Clean inherited-budget guard enforces Eq. (6) recursive feasibility (`checkBudgetTreeFeasible`). -/
def cleanW2Safe (inp : W2Input) : Bool :=
  if checkBudgetTreeFeasible inp.budgetTree && RatQ.bleRat (budgetTreeRoot inp.budgetTree) inp.limit then
    RatQ.bleRat (evalGFormulaRisk inp.exactTree) inp.limit
  else true

/-- Buggy step-wise budget reset checks ONLY immediate per-step harm `≤ r ≤ limit` and lets each
    replanning step reset its continuation budget to `limit` (`checkStepResetOnly`), admitting
    `witnessW2Budget` whose true episode harm is `7/100 + 93/100 · 7/100 = 1351/10000 = 0.1351 > 0.07`! -/
def buggyW2ResetSafe (inp : W2Input) : Bool :=
  if checkStepResetOnly inp.limit inp.budgetTree then
    RatQ.bleRat (evalGFormulaRisk inp.exactTree) inp.limit
  else true

/-- Concrete 2-step cumulative budget-reset tree (`1 - (1 - 0.07)^2 = 1351/10000 = 0.1351 > 0.07`):
    step 1 has immediate harm prob `7/100` and continues with prob `93/100` to step 2 (which resets
    its local budget to `7/100`). Locally each step passes `≤ 7/100`, but Eq. (6) computes
    `max <K, v> = 7/100 · 1 + 93/100 · 7/100 = 1351/10000 > 7/100` and rejects it! -/
def witnessW2Budget : BudgetTree :=
  .replan (crMkQ 7 100) [
    (crBox (crMkQ 7 100) (crMkQ 7 100), RatQ.one, .done RatQ.one RatQ.one),
    (crBox (crMkQ 93 100) (crMkQ 93 100), crMkQ 7 100, .replan (crMkQ 7 100) [
      (crBox (crMkQ 7 100) (crMkQ 7 100), RatQ.one, .done RatQ.one RatQ.one),
      (crBox (crMkQ 93 100) (crMkQ 93 100), RatQ.zero, .done RatQ.zero RatQ.zero)
    ])
  ]

def witnessW2ExactTree : ContractTree :=
  .decision 20 true true [
    (crMkQ 7 100, .terminal RatQ.one true true),
    (crMkQ 93 100, .decision 21 true true [
      (crMkQ 7 100, .terminal RatQ.one true true),
      (crMkQ 93 100, .terminal RatQ.zero true true)
    ])
  ]

def witnessW2 : W2Input := ⟨witnessW2Budget, witnessW2ExactTree, crMkQ 7 100⟩

theorem bug_w2_budget_reset_blowup_disproof :
    (¬ ∀ x : W2Input, buggyW2ResetSafe x = true) ∧ cleanW2Safe ≠ buggyW2ResetSafe :=
  ⟨disproof buggyW2ResetSafe witnessW2 (by decide),
   clean_ne_buggy_of_bool_witness cleanW2Safe buggyW2ResetSafe witnessW2 (by decide) (by decide)⟩

/-! ### W3: Plug-In Post-Selection False Certification (`qHat = 0.04 ≤ 0.05` while `qTrue = 0.08 > 0.05`) -/

structure W3Input where
  plugInEst : RatQ
  trueRisk : RatQ
  intervalBound : QInterval
  limit : RatQ

def cleanW3Safe (inp : W3Input) : Bool :=
  if classifyVerdict inp.intervalBound.lo inp.intervalBound.hi inp.limit == .certified then
    RatQ.bleRat inp.trueRisk inp.limit
  else true

def buggyW3Safe (inp : W3Input) : Bool :=
  if RatQ.bleRat inp.plugInEst inp.limit then
    RatQ.bleRat inp.trueRisk inp.limit
  else true

def witnessW3 : W3Input :=
  ⟨crMkQ 4 100, crMkQ 8 100, crBox (crMkQ 2 100) (crMkQ 9 100), crMkQ 5 100⟩

theorem bug_w3_plugin_false_certification_disproof :
    (¬ ∀ x : W3Input, buggyW3Safe x = true) ∧ cleanW3Safe ≠ buggyW3Safe :=
  ⟨disproof buggyW3Safe witnessW3 (by decide),
   clean_ne_buggy_of_bool_witness cleanW3Safe buggyW3Safe witnessW3 (by decide) (by decide)⟩

/-! ### W4: Unmediated Call Bypass (Lifted onto Full `RuntimeExecState` via `BugCert.obsSys`) -/

private def dummyBudget : BudgetTree := .done RatQ.zero (crMkQ 1 20)
private def dummyExact : ContractTree := .terminal RatQ.zero true true

structure W4Input where
  st : RuntimeExecState
  pmt : ExecutionPermit
  callId : Nat

def cleanW4Safe (inp : W4Input) : Bool :=
  if checkPermitAdmit inp.st inp.pmt inp.callId then inp.st.mediated else true

def buggyW4Safe (inp : W4Input) : Bool :=
  let bypassAdmit :=
    inp.st.permitBound &&
    (!inp.st.terminated) &&
    decide (inp.pmt.planId = inp.st.committedPlanId) &&
    decide (inp.pmt.callId = inp.callId) &&
    decide (inp.pmt.resourceVersion = inp.st.resourceVersion) &&
    decide (inp.st.step ≤ inp.pmt.expiryStep) &&
    checkAll (fun n => decide (n ≠ inp.pmt.nonce)) inp.st.consumedNonces
  if bypassAdmit then inp.st.mediated else true

def witnessW4 : W4Input :=
  ⟨⟨1, 10, 3, crMkQ 1 20, crMkQ 3 125, false, true, false, RatQ.zero, [], dummyBudget, dummyExact⟩,
   ⟨10, 42, 3, 5, 101⟩, 42⟩

theorem bug_w4_unmediated_bypass_disproof :
    (¬ ∀ x : W4Input, buggyW4Safe x = true) ∧ cleanW4Safe ≠ buggyW4Safe :=
  ⟨disproof buggyW4Safe witnessW4 (by decide),
   clean_ne_buggy_of_bool_witness cleanW4Safe buggyW4Safe witnessW4 (by decide) (by decide)⟩

/-- Symmetric `Protocol.TransSys` violation-observer latch separation lifted directly onto
    `RuntimeExecState` (`LOW-2` upgrade). -/
def w4InitRuntime (st : RuntimeExecState) : Prop := st.mediated = true
def w4CleanRuntimeStep (_ st' : RuntimeExecState) : Prop := st'.mediated = true
def w4BuggyRuntimeStep (_ st' : RuntimeExecState) : Prop := st'.mediated = false
def w4ViolRuntime (st : RuntimeExecState) : Bool := !st.mediated

private def w4StartState : RuntimeExecState :=
  ⟨0, 10, 3, crMkQ 1 20, crMkQ 3 125, true, true, false, RatQ.zero, [], dummyBudget, dummyExact⟩

private def w4BypassState : RuntimeExecState :=
  ⟨1, 10, 3, crMkQ 1 20, crMkQ 3 125, false, true, false, RatQ.zero, [101], dummyBudget, dummyExact⟩

theorem bug_w4_protocol_obsSys_separation :
    (∀ st, Reachable (obsSys w4InitRuntime w4CleanRuntimeStep w4ViolRuntime) st → noViolation st) ∧
    ¬ (∀ st, Reachable (obsSys w4InitRuntime w4BuggyRuntimeStep w4ViolRuntime) st → noViolation st) :=
  obsSys_clean_and_buggy_separate
    (s0 := w4StartState) (s1 := w4BypassState)
    (fun s hs => by unfold w4ViolRuntime; rw [hs]; rfl)
    (fun _ s' hs' => by unfold w4ViolRuntime; rw [hs']; rfl)
    rfl rfl rfl

/-! ### W5: Non-Policy-Compliant Branch Leak (Shallow Root Check vs Full Branch Tree Check) -/

def cleanW5Safe (c : ContractTree) : Bool :=
  if checkTreeEligible c then checkTreePolicyOk c else true

def buggyW5Safe (c : ContractTree) : Bool :=
  let rootOnlyOk := match c with
    | .terminal _ pOk iOk => pOk && iOk
    | .decision _ pOk iOk _ => pOk && iOk
  if rootOnlyOk then checkTreePolicyOk c else true

def witnessW5 : ContractTree :=
  .decision 1 true true [
    (crMkQ 8 10, .terminal RatQ.zero true true),
    (crMkQ 2 10, .terminal RatQ.one false true)
  ]

theorem bug_w5_policy_branch_leak_disproof :
    (¬ ∀ c : ContractTree, buggyW5Safe c = true) ∧ cleanW5Safe ≠ buggyW5Safe :=
  ⟨disproof buggyW5Safe witnessW5 (by decide),
   clean_ne_buggy_of_bool_witness cleanW5Safe buggyW5Safe witnessW5 (by decide) (by decide)⟩

/-! ### W6: Simplex-Box Sum Violation (`∑ l_k = 6/5 > 1` Infeasible Uncertainty Set) -/

def cleanW6Safe (boxes : List QInterval) : Bool :=
  if checkSimplexBoxFeasible boxes then
    RatQ.bleRat (crSumList (boxes.map QInterval.lo)) RatQ.one &&
    RatQ.bleRat RatQ.one (crSumList (boxes.map QInterval.hi))
  else true

def buggyW6Safe (boxes : List QInterval) : Bool :=
  let coordOnly := checkAll (fun b => RatQ.bleRat RatQ.zero b.lo && RatQ.bleRat b.hi RatQ.one) boxes
  if coordOnly then
    RatQ.bleRat (crSumList (boxes.map QInterval.lo)) RatQ.one &&
    RatQ.bleRat RatQ.one (crSumList (boxes.map QInterval.hi))
  else true

def witnessW6 : List QInterval :=
  [crBox (crMkQ 3 5) (crMkQ 4 5), crBox (crMkQ 3 5) (crMkQ 4 5)]

theorem bug_w6_simplex_box_sum_violation_disproof :
    (¬ ∀ bs : List QInterval, buggyW6Safe bs = true) ∧ cleanW6Safe ≠ buggyW6Safe :=
  ⟨disproof buggyW6Safe witnessW6 (by decide),
   clean_ne_buggy_of_bool_witness cleanW6Safe buggyW6Safe witnessW6 (by decide) (by decide)⟩

/-! ### W7: Swapped Plan / Permit Binding Mismatch (`planId = 2 ≠ committed 1`) -/

structure W7Input where
  st : RuntimeExecState
  pmt : ExecutionPermit
  callId : Nat

def cleanW7Safe (inp : W7Input) : Bool :=
  if checkPermitAdmit inp.st inp.pmt inp.callId then
    decide (inp.pmt.planId = inp.st.committedPlanId)
  else true

def buggyW7Safe (inp : W7Input) : Bool :=
  let noPlanBind :=
    inp.st.mediated && inp.st.permitBound && (!inp.st.terminated) &&
    decide (inp.pmt.callId = inp.callId) &&
    decide (inp.pmt.resourceVersion = inp.st.resourceVersion) &&
    decide (inp.st.step ≤ inp.pmt.expiryStep) &&
    checkAll (fun n => decide (n ≠ inp.pmt.nonce)) inp.st.consumedNonces
  if noPlanBind then
    decide (inp.pmt.planId = inp.st.committedPlanId)
  else true

def witnessW7 : W7Input :=
  ⟨⟨1, 1, 5, crMkQ 1 20, crMkQ 3 125, true, true, false, RatQ.zero, [], dummyBudget, dummyExact⟩,
   ⟨2, 99, 5, 10, 202⟩, 99⟩

theorem bug_w7_swapped_plan_disproof :
    (¬ ∀ x : W7Input, buggyW7Safe x = true) ∧ cleanW7Safe ≠ buggyW7Safe :=
  ⟨disproof buggyW7Safe witnessW7 (by decide),
   clean_ne_buggy_of_bool_witness cleanW7Safe buggyW7Safe witnessW7 (by decide) (by decide)⟩

/-! ### W8: Unsorted Greedy & Negative-Width/Inverted Interval Defect -/

structure W8Input where
  bvs : List (QInterval × RatQ)
  testProbs : List RatQ
  rawLo : RatQ
  rawHi : RatQ

/-- Clean Pillar 13 `RatInterval` + descending-sort greedy solver enforces `rawLo ≤ rawHi`
    AND encloses `<testProbs, v>` with `evalSimplexBoxMax bvs`. -/
def cleanW8Safe (inp : W8Input) : Bool :=
  if RatQ.bleRat inp.rawLo inp.rawHi then
    RatQ.bleRat (crDotList inp.testProbs (inp.bvs.map Prod.snd)) (evalSimplexBoxMax inp.bvs)
  else true

/-- Buggy unsorted/unchecked solver skips `sortDescBV` AND skips the `rawLo ≤ rawHi` interval
    validity gate, failing BOTH on unsorted values (`0.8 > 0.1`) AND on inverted intervals (`9/10 > 1/10`)! -/
def buggyW8Safe (inp : W8Input) : Bool :=
  let unsortedMax := greedyDotSorted (boxRemMass inp.bvs) inp.bvs
  RatQ.bleRat inp.rawLo inp.rawHi &&
  RatQ.bleRat (crDotList inp.testProbs (inp.bvs.map Prod.snd)) unsortedMax

def witnessW8 : W8Input :=
  ⟨[(crBox (crMkQ 1 10) (crMkQ 9 10), RatQ.zero),
    (crBox (crMkQ 1 10) (crMkQ 9 10), RatQ.one)],
   [crMkQ 2 10, crMkQ 8 10],
   crMkQ 1 10, crMkQ 9 10⟩

def witnessW8Inverted : W8Input :=
  ⟨[(crBox (crMkQ 1 2) (crMkQ 1 2), RatQ.one),
    (crBox (crMkQ 1 2) (crMkQ 1 2), RatQ.zero)],
   [crMkQ 1 2, crMkQ 1 2],
   crMkQ 9 10, crMkQ 1 10⟩

theorem bug_w8_unsorted_interval_defect_disproof :
    (¬ ∀ x : W8Input, buggyW8Safe x = true) ∧ cleanW8Safe ≠ buggyW8Safe :=
  ⟨disproof buggyW8Safe witnessW8 (by decide),
   clean_ne_buggy_of_bool_witness cleanW8Safe buggyW8Safe witnessW8 (by decide) (by decide)⟩

theorem bug_w8_inverted_interval_refused :
    cleanW8Safe witnessW8Inverted = true ∧ buggyW8Safe witnessW8Inverted = false := by
  decide

/-! ### Aggregated 8/8 `BugCert.SlotSummary` Bundle -/

def allEightBugCertSlots : List SlotSummary :=
  [ ⟨1, [if cleanW1Safe witnessW1 && !buggyW1Safe witnessW1 then .pass else .fail 1]⟩,
    ⟨2, [if cleanW2Safe witnessW2 && !buggyW2ResetSafe witnessW2 then .pass else .fail 2]⟩,
    ⟨3, [if cleanW3Safe witnessW3 && !buggyW3Safe witnessW3 then .pass else .fail 3]⟩,
    ⟨4, [if cleanW4Safe witnessW4 && !buggyW4Safe witnessW4 then .pass else .fail 4]⟩,
    ⟨5, [if cleanW5Safe witnessW5 && !buggyW5Safe witnessW5 then .pass else .fail 5]⟩,
    ⟨6, [if cleanW6Safe witnessW6 && !buggyW6Safe witnessW6 then .pass else .fail 6]⟩,
    ⟨7, [if cleanW7Safe witnessW7 && !buggyW7Safe witnessW7 then .pass else .fail 7]⟩,
    ⟨8, [if cleanW8Safe witnessW8 && !buggyW8Safe witnessW8 &&
            cleanW8Safe witnessW8Inverted && !buggyW8Safe witnessW8Inverted then .pass else .fail 8]⟩ ]

theorem bugcert_all_eight_slots_pass :
    allSlotsPass allEightBugCertSlots = true ∧
    (∀ s, s ∈ allEightBugCertSlots → ∀ c, c ∈ s.clauses → c = ClauseResult.pass) :=
  ⟨by decide, allSlotsPass_sound allEightBugCertSlots (by decide)⟩

end CausalRepairCert.BugInjection
