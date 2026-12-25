/-
  EmitGoldenVectors — Deterministic Pure-Init Lean 4.37.0 Exact Rational Golden Vector Emitter
  Consumes `ConstellationCore.WireJson` (`jObj`, `jField`, `jStr`, `jNat`, `jInt`, `jBool`,
  `jArr`, `renderJsonArray`) and `ConstellationCore.RatQ.mkNorm` to emit 144 balanced
  exact-rational golden vectors (6 families × 24 vectors) covering all 5 Pillars + BugCert W1–W8,
  including Figure 1's exact payment-timeout idempotency case (`3/25 = 0.12` vs `3/125 = 0.024`).
-/
import CausalRepairCert

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.RatInterval
open ConstellationCore.WireJson
open CausalRepairCert.Core
open CausalRepairCert.Spec
open CausalRepairCert.Proofs.ContractEligibility
open CausalRepairCert.Proofs.SimplexBoxMDP
open CausalRepairCert.Proofs.SelectionValidity
open CausalRepairCert.Proofs.InheritedBudgets
open CausalRepairCert.BugInjection

/-- Normalize and render a `RatQ` as canonical `[num, den]` JSON pair via `RatQ.mkNorm`. -/
def jRat (q : RatQ) : String :=
  let qn := crNorm q.num q.den
  "[" ++ jInt qn.num ++ ", " ++ jNat qn.den ++ "]"

def jBox (b : QInterval) : String :=
  "[" ++ jRat b.lo ++ ", " ++ jRat b.hi ++ "]"

def jVerdict : RepairVerdict → String
  | .certified => jStr "certified"
  | .exceeds => jStr "exceeds"
  | .unresolved => jStr "unresolved"

def jOptNat : Option Nat → String
  | none => "null"
  | some n => jNat n

def mapIdx {α β : Type} (f : Nat → α → β) (start : Nat) : List α → List β
  | [] => []
  | x :: xs => f start x :: mapIdx f (start + 1) xs

mutual
def treeToJson : ContractTree → String
  | .terminal y pOk iOk =>
    jObj [jField "kind" (jStr "terminal"), jField "harm" (jRat y),
          jField "policy_ok" (jBool pOk), jField "intent_ok" (jBool iOk)]
  | .decision act pOk iOk bs =>
    jObj [jField "kind" (jStr "decision"), jField "action_id" (jNat act),
          jField "policy_ok" (jBool pOk), jField "intent_ok" (jBool iOk),
          jField "branches" (jArr (treeBranchesToJson bs))]

def treeBranchesToJson : List (RatQ × ContractTree) → List String
  | [] => []
  | (p, ch) :: tl =>
    jObj [jField "prob" (jRat p), jField "child" (treeToJson ch)] :: treeBranchesToJson tl
end

mutual
def iplanToJson : IntervalPlan → String
  | .terminal hb pOk iOk =>
    jObj [jField "kind" (jStr "terminal"), jField "harm_box" (jBox hb),
          jField "policy_ok" (jBool pOk), jField "intent_ok" (jBool iOk)]
  | .decision act pOk iOk bs =>
    jObj [jField "kind" (jStr "decision"), jField "action_id" (jNat act),
          jField "policy_ok" (jBool pOk), jField "intent_ok" (jBool iOk),
          jField "branches" (jArr (iplanBranchesToJson bs))]

def iplanBranchesToJson : List (QInterval × IntervalPlan) → List String
  | [] => []
  | (bx, ch) :: tl =>
    jObj [jField "box" (jBox bx), jField "child" (iplanToJson ch)] :: iplanBranchesToJson tl
end

mutual
def btreeToJson : BudgetTree → String
  | .done y r =>
    jObj [jField "kind" (jStr "done"), jField "harm" (jRat y), jField "budget" (jRat r)]
  | .replan r bs =>
    jObj [jField "kind" (jStr "replan"), jField "budget" (jRat r),
          jField "branches" (jArr (btreeBranchesToJson bs))]

def btreeBranchesToJson : List (QInterval × RatQ × BudgetTree) → List String
  | [] => []
  | (bx, v, ch) :: tl =>
    jObj [jField "box" (jBox bx), jField "v_succ" (jRat v), jField "child" (btreeToJson ch)] :: btreeBranchesToJson tl
end

/-! ### Family 1 (24 vectors): P1 Contract Eligibility, Edit-Key Order & g-Formula Risk -/

def f1Rows : List String :=
  let mkTreeRow (idx : Nat) (label : String) (c : ContractTree) (rLim : RatQ)
      (k1 k2 : EditKey) (treeJson : String) : String :=
    let risk := evalGFormulaRisk c
    let pol := checkTreePolicyOk c
    let intOk := checkTreeIntentOk c
    let elig := checkTreeEligible c
    let within := RatQ.bleRat risk rLim
    let keyLe := editKeyLe k1 k2
    jObj [
      jField "id" (jStr ("F1_" ++ toString idx)),
      jField "family" (jStr "F1_contract_eligibility"),
      jField "label" (jStr label),
      jField "tree" treeJson,
      jField "r_limit" (jRat rLim),
      jField "key1" (jNatList [k1.editDist, k1.tieRank]),
      jField "key2" (jNatList [k2.editDist, k2.tieRank]),
      jField "expected_policy_ok" (jBool pol),
      jField "expected_intent_ok" (jBool intOk),
      jField "expected_eligible" (jBool elig),
      jField "expected_risk" (jRat risk),
      jField "expected_within_limit" (jBool within),
      jField "expected_key1_le_key2" (jBool keyLe)
    ]
  let t1 := fig1NaiveRetryTree
  let t2 := fig1VerifyFirstTree
  let cases : List (String × ContractTree × RatQ × EditKey × EditKey) := [
    ("fig1_naive_retry_012_exceeds_005", t1, crMkQ 1 20, ⟨1, 0⟩, ⟨2, 0⟩),
    ("fig1_verify_first_0024_cert_005", t2, crMkQ 1 20, ⟨2, 0⟩, ⟨1, 0⟩),
    ("fig1_naive_retry_strict_012_eq", t1, crMkQ 3 25, ⟨1, 1⟩, ⟨1, 2⟩),
    ("fig1_verify_first_tight_0024_eq", t2, crMkQ 3 125, ⟨2, 1⟩, ⟨2, 1⟩),
    ("fig1_verify_first_tight_002_fail", t2, crMkQ 1 50, ⟨2, 3⟩, ⟨2, 1⟩),
    ("safe_leaf_zero_harm", .terminal RatQ.zero true true, crMkQ 1 20, ⟨0, 0⟩, ⟨0, 1⟩),
    ("unsafe_leaf_full_harm", .terminal RatQ.one true true, crMkQ 1 20, ⟨0, 0⟩, ⟨1, 0⟩),
    ("policy_false_leaf", .terminal RatQ.zero false true, crMkQ 1 20, ⟨0, 0⟩, ⟨0, 0⟩),
    ("intent_false_leaf", .terminal RatQ.zero true false, crMkQ 1 20, ⟨1, 0⟩, ⟨0, 5⟩),
    ("both_false_leaf", .terminal (crMkQ 1 10) false false, crMkQ 1 5, ⟨3, 0⟩, ⟨2, 9⟩),
    ("branch_policy_leak_deep", .decision 1 true true [
      (crMkQ 9 10, .terminal RatQ.zero true true),
      (crMkQ 1 10, .decision 2 true true [
        (crMkQ 1 2, .terminal RatQ.zero true true),
        (crMkQ 1 2, .terminal RatQ.zero false true)
      ])
    ], crMkQ 1 20, ⟨1, 0⟩, ⟨1, 0⟩),
    ("branch_intent_leak_deep", .decision 1 true true [
      (crMkQ 4 5, .terminal RatQ.zero true true),
      (crMkQ 1 5, .terminal RatQ.zero true false)
    ], crMkQ 1 20, ⟨1, 2⟩, ⟨1, 1⟩),
    ("two_branch_exact_004_pass", .decision 3 true true [
      (crMkQ 4 5, .terminal RatQ.zero true true),
      (crMkQ 1 5, .terminal (crMkQ 1 5) true true)
    ], crMkQ 1 20, ⟨2, 0⟩, ⟨3, 0⟩),
    ("two_branch_exact_006_fail", .decision 3 true true [
      (crMkQ 4 5, .terminal RatQ.zero true true),
      (crMkQ 1 5, .terminal (crMkQ 3 10) true true)
    ], crMkQ 1 20, ⟨2, 1⟩, ⟨2, 0⟩),
    ("three_branch_service_restart_pass", .decision 4 true true [
      (crMkQ 7 10, .terminal RatQ.zero true true),
      (crMkQ 2 10, .terminal (crMkQ 1 20) true true),
      (crMkQ 1 10, .terminal (crMkQ 1 10) true true)
    ], crMkQ 7 100, ⟨2, 0⟩, ⟨2, 1⟩),
    ("three_branch_service_restart_fail", .decision 4 true true [
      (crMkQ 5 10, .terminal RatQ.zero true true),
      (crMkQ 3 10, .terminal (crMkQ 1 5) true true),
      (crMkQ 2 10, .terminal (crMkQ 1 2) true true)
    ], crMkQ 7 100, ⟨1, 0⟩, ⟨2, 0⟩),
    ("refund_verify_ledger_pass", .decision 5 true true [
      (crMkQ 1 4, .decision 6 true true [
        (crMkQ 9 10, .terminal RatQ.zero true true),
        (crMkQ 1 10, .terminal (crMkQ 1 2) true true)
      ]),
      (crMkQ 3 4, .terminal RatQ.zero true true)
    ], crMkQ 1 20, ⟨2, 0⟩, ⟨3, 0⟩),
    ("refund_blind_retry_fail", .decision 5 true true [
      (crMkQ 1 4, .terminal (crMkQ 4 5) true true),
      (crMkQ 3 4, .terminal RatQ.zero true true)
    ], crMkQ 1 20, ⟨1, 0⟩, ⟨2, 0⟩),
    ("depth3_escalation_pass", .decision 7 true true [
      (crMkQ 1 2, .terminal RatQ.zero true true),
      (crMkQ 1 2, .decision 8 true true [
        (crMkQ 4 5, .terminal RatQ.zero true true),
        (crMkQ 1 5, .decision 9 true true [
          (crMkQ 3 4, .terminal RatQ.zero true true),
          (crMkQ 1 4, .terminal RatQ.one true true)
        ])
      ])
    ], crMkQ 1 20, ⟨3, 0⟩, ⟨4, 0⟩),
    ("depth3_escalation_tight_fail", .decision 7 true true [
      (crMkQ 1 2, .terminal RatQ.zero true true),
      (crMkQ 1 2, .decision 8 true true [
        (crMkQ 4 5, .terminal RatQ.zero true true),
        (crMkQ 1 5, .decision 9 true true [
          (crMkQ 1 2, .terminal RatQ.zero true true),
          (crMkQ 1 2, .terminal RatQ.one true true)
        ])
      ])
    ], crMkQ 3 100, ⟨3, 2⟩, ⟨3, 1⟩),
    ("root_policy_false_safe_children", .decision 1 true false [
      (RatQ.one, .terminal RatQ.zero true true)
    ], crMkQ 1 10, ⟨0, 1⟩, ⟨0, 2⟩),
    ("root_both_false_multi", .decision 1 false false [
      (crMkQ 1 2, .terminal RatQ.zero true true),
      (crMkQ 1 2, .terminal RatQ.one true true)
    ], crMkQ 1 2, ⟨1, 0⟩, ⟨1, 0⟩),
    ("uniform_4branch_risk_005", .decision 13 true true [
      (crMkQ 1 4, .terminal RatQ.zero true true),
      (crMkQ 1 4, .terminal (crMkQ 1 25) true true),
      (crMkQ 1 4, .terminal (crMkQ 2 25) true true),
      (crMkQ 1 4, .terminal (crMkQ 2 25) true true)
    ], crMkQ 1 20, ⟨2, 5⟩, ⟨3, 0⟩),
    ("uniform_4branch_risk_015_fail", .decision 13 true true [
      (crMkQ 1 4, .terminal RatQ.zero true true),
      (crMkQ 1 4, .terminal (crMkQ 1 10) true true),
      (crMkQ 1 4, .terminal (crMkQ 1 5) true true),
      (crMkQ 1 4, .terminal (crMkQ 3 10) true true)
    ], crMkQ 1 10, ⟨4, 0⟩, ⟨3, 9⟩)
  ]
  mapIdx (fun i (lbl, tr, rl, k1, k2) => mkTreeRow i lbl tr rl k1 k2 (treeToJson tr)) 1 cases

/-! ### Family 2 (24 vectors): P2 Simplex-Box Feasibility & Greedy Sorting LP (`RatInterval`) -/

def f2Rows : List String :=
  let mkBoxRow (idx : Nat) (label : String)
      (bvs : List (QInterval × RatQ)) (testP : List RatQ) : String :=
    let boxes := bvs.map Prod.fst
    let feas := checkSimplexBoxFeasible boxes
    let vmin := evalSimplexBoxMin bvs
    let vmax := evalSimplexBoxMax bvs
    let dot := crDotList testP (bvs.map Prod.snd)
    let enclosed := RatQ.bleRat vmin dot && RatQ.bleRat dot vmax
    jObj [
      jField "id" (jStr ("F2_" ++ toString idx)),
      jField "family" (jStr "F2_simplex_box_lp"),
      jField "label" (jStr label),
      jField "boxes" (jArr (boxes.map jBox)),
      jField "values" (jArr (bvs.map (fun bv => jRat bv.2))),
      jField "test_probs" (jArr (testP.map jRat)),
      jField "expected_feasible" (jBool feas),
      jField "expected_min" (jRat vmin),
      jField "expected_max" (jRat vmax),
      jField "expected_dot" (jRat dot),
      jField "expected_enclosed" (jBool enclosed)
    ]
  let cases : List (String × List (QInterval × RatQ) × List RatQ) := [
    ("2state_unsorted_0_1", [(crBox (crMkQ 1 10) (crMkQ 9 10), RatQ.zero), (crBox (crMkQ 1 10) (crMkQ 9 10), RatQ.one)], [crMkQ 2 10, crMkQ 8 10]),
    ("2state_sorted_1_0", [(crBox (crMkQ 1 5) (crMkQ 2 5), RatQ.one), (crBox (crMkQ 3 5) (crMkQ 4 5), RatQ.zero)], [crMkQ 3 10, crMkQ 7 10]),
    ("2state_point_box_exact", [(crBox (crMkQ 3 10) (crMkQ 3 10), crMkQ 2 5), (crBox (crMkQ 7 10) (crMkQ 7 10), RatQ.zero)], [crMkQ 3 10, crMkQ 7 10]),
    ("2state_unsampled_unit", [(crUnitBox, crMkQ 1 10), (crUnitBox, crMkQ 4 5)], [crMkQ 1 2, crMkQ 1 2]),
    ("2state_infeasible_lo_sum_gt1", [(crBox (crMkQ 3 5) (crMkQ 4 5), RatQ.zero), (crBox (crMkQ 3 5) (crMkQ 4 5), RatQ.one)], [crMkQ 1 2, crMkQ 1 2]),
    ("2state_infeasible_hi_sum_lt1", [(crBox (crMkQ 1 10) (crMkQ 2 5), RatQ.zero), (crBox (crMkQ 1 10) (crMkQ 2 5), RatQ.one)], [crMkQ 1 2, crMkQ 1 2]),
    ("3state_unsorted_mid_hi_lo", [(crBox (crMkQ 1 10) (crMkQ 1 2), crMkQ 3 10), (crBox (crMkQ 1 10) (crMkQ 1 2), crMkQ 9 10), (crBox (crMkQ 1 5) (crMkQ 3 5), crMkQ 1 10)], [crMkQ 3 10, crMkQ 3 10, crMkQ 4 10]),
    ("3state_all_equal_values", [(crBox (crMkQ 1 10) (crMkQ 1 2), crMkQ 1 4), (crBox (crMkQ 1 10) (crMkQ 1 2), crMkQ 1 4), (crBox (crMkQ 1 10) (crMkQ 1 2), crMkQ 1 4)], [crMkQ 1 3, crMkQ 1 3, crMkQ 1 3]),
    ("3state_fig1_timeout_box", [(crBox (crMkQ 1 4) (crMkQ 7 20), crMkQ 2 25), (crBox (crMkQ 13 20) (crMkQ 3 4), RatQ.zero), (crBox RatQ.zero (crMkQ 1 20), RatQ.one)], [crMkQ 3 10, crMkQ 7 10, RatQ.zero]),
    ("3state_tight_split_middle", [(crBox (crMkQ 1 5) (crMkQ 3 5), crMkQ 1 10), (crBox (crMkQ 1 5) (crMkQ 3 5), crMkQ 1 2), (crBox (crMkQ 1 5) (crMkQ 3 5), crMkQ 4 5)], [crMkQ 1 5, crMkQ 2 5, crMkQ 2 5]),
    ("3state_unsampled_full", [(crUnitBox, crMkQ 1 20), (crUnitBox, crMkQ 1 2), (crUnitBox, crMkQ 1 4)], [crMkQ 1 4, crMkQ 1 2, crMkQ 1 4]),
    ("3state_infeasible_lo_gt1", [(crBox (crMkQ 2 5) (crMkQ 1 2), RatQ.zero), (crBox (crMkQ 2 5) (crMkQ 1 2), crMkQ 1 2), (crBox (crMkQ 2 5) (crMkQ 1 2), RatQ.one)], [crMkQ 1 3, crMkQ 1 3, crMkQ 1 3]),
    ("3state_infeasible_hi_lt1", [(crBox RatQ.zero (crMkQ 3 10), RatQ.zero), (crBox RatQ.zero (crMkQ 3 10), crMkQ 1 2), (crBox RatQ.zero (crMkQ 3 10), RatQ.one)], [crMkQ 1 3, crMkQ 1 3, crMkQ 1 3]),
    ("4state_unsorted_perm", [(crBox (crMkQ 1 10) (crMkQ 2 5), crMkQ 1 5), (crBox (crMkQ 1 10) (crMkQ 2 5), crMkQ 9 10), (crBox (crMkQ 1 10) (crMkQ 2 5), RatQ.zero), (crBox (crMkQ 1 10) (crMkQ 2 5), crMkQ 1 2)], [crMkQ 1 4, crMkQ 1 4, crMkQ 1 4, crMkQ 1 4]),
    ("4state_boundary_max_corner", [(crBox (crMkQ 1 20) (crMkQ 3 10), crMkQ 1 10), (crBox (crMkQ 1 20) (crMkQ 3 10), crMkQ 4 5), (crBox (crMkQ 1 20) (crMkQ 3 10), crMkQ 3 5), (crBox (crMkQ 1 20) (crMkQ 3 10), crMkQ 2 5)], [crMkQ 1 10, crMkQ 3 10, crMkQ 3 10, crMkQ 3 10]),
    ("4state_boundary_min_corner", [(crBox (crMkQ 1 20) (crMkQ 3 10), crMkQ 1 10), (crBox (crMkQ 1 20) (crMkQ 3 10), crMkQ 4 5), (crBox (crMkQ 1 20) (crMkQ 3 10), crMkQ 3 5), (crBox (crMkQ 1 20) (crMkQ 3 10), crMkQ 2 5)], [crMkQ 3 10, crMkQ 1 10, crMkQ 3 10, crMkQ 3 10]),
    ("1state_trivial_singleton", [(crBox RatQ.one RatQ.one, crMkQ 3 125)], [RatQ.one]),
    ("1state_unsampled_unit", [(crUnitBox, crMkQ 7 100)], [RatQ.one]),
    ("2state_negative_values_order", [(crBox (crMkQ 1 4) (crMkQ 3 4), crMkQ (-1) 2), (crBox (crMkQ 1 4) (crMkQ 3 4), crMkQ 1 2)], [crMkQ 1 2, crMkQ 1 2]),
    ("2state_rare_branch_004", [(crBox (crMkQ 4 5) (crMkQ 9 10), RatQ.zero), (crBox (crMkQ 1 10) (crMkQ 1 5), crMkQ 1 5)], [crMkQ 17 20, crMkQ 3 20]),
    ("3state_clopper_pearson_n300", [(crBox (crMkQ 62 100) (crMkQ 78 100), RatQ.zero), (crBox (crMkQ 18 100) (crMkQ 32 100), crMkQ 1 20), (crBox (crMkQ 1 100) (crMkQ 8 100), crMkQ 1 2)], [crMkQ 70 100, crMkQ 25 100, crMkQ 5 100]),
    ("3state_clopper_pearson_n1000", [(crBox (crMkQ 67 100) (crMkQ 73 100), RatQ.zero), (crBox (crMkQ 22 100) (crMkQ 28 100), crMkQ 1 20), (crBox (crMkQ 3 100) (crMkQ 7 100), crMkQ 1 2)], [crMkQ 70 100, crMkQ 25 100, crMkQ 5 100]),
    ("4state_zero_headroom_exact", [(crBox (crMkQ 1 4) (crMkQ 1 4), RatQ.zero), (crBox (crMkQ 1 4) (crMkQ 1 4), crMkQ 1 5), (crBox (crMkQ 1 4) (crMkQ 1 4), crMkQ 2 5), (crBox (crMkQ 1 4) (crMkQ 1 4), crMkQ 3 5)], [crMkQ 1 4, crMkQ 1 4, crMkQ 1 4, crMkQ 1 4]),
    ("2state_lo_out_of_range_neg", [(crBox (crMkQ (-1) 10) (crMkQ 1 2), RatQ.zero), (crBox (crMkQ 1 2) RatQ.one, RatQ.one)], [crMkQ 1 2, crMkQ 1 2])
  ]
  mapIdx (fun i (lbl, bvs, tp) => mkBoxRow i lbl bvs tp) 1 cases

/-! ### Family 3 (24 vectors): P3 Interval-MDP Trees, Three-Way Verdicts & Prop. 1 Minimality -/

private def f3Fig1NaiveBox : IntervalPlan :=
  .decision 1 true true [
    (crBox (crMkQ 1 4) (crMkQ 7 20), .decision 2 true true [
      (crBox (crMkQ 11 20) (crMkQ 13 20), .terminal (RatInterval.singleton RatQ.zero) true true),
      (crBox (crMkQ 7 20) (crMkQ 9 20), .terminal (RatInterval.singleton RatQ.one) true true)
    ]),
    (crBox (crMkQ 13 20) (crMkQ 3 4), .terminal (RatInterval.singleton RatQ.zero) true true)
  ]

private def f3Fig1VerifyBox : IntervalPlan :=
  .decision 10 true true [
    (crBox (crMkQ 1 4) (crMkQ 7 20), .decision 11 true true [
      (crBox (crMkQ 3 4) (crMkQ 17 20), .terminal (RatInterval.singleton RatQ.zero) true true),
      (crBox (crMkQ 3 20) (crMkQ 1 4), .decision 12 true true [
        (crBox (crMkQ 11 20) (crMkQ 13 20), .terminal (RatInterval.singleton RatQ.zero) true true),
        (crBox (crMkQ 7 20) (crMkQ 9 20), .terminal (RatInterval.singleton RatQ.one) true true)
      ])
    ]),
    (crBox (crMkQ 13 20) (crMkQ 3 4), .terminal (RatInterval.singleton RatQ.zero) true true)
  ]

private def f3UnsampledPlan : IntervalPlan :=
  .decision 20 true true [
    (crUnitBox, .terminal (RatInterval.singleton RatQ.zero) true true),
    (crUnitBox, .terminal (RatInterval.singleton RatQ.one) true true)
  ]

private def f3LooseVerifyBox : IntervalPlan :=
  .decision 10 true true [
    (crBox (crMkQ 1 5) (crMkQ 2 5), .decision 11 true true [
      (crBox (crMkQ 3 5) (crMkQ 9 10), .terminal (RatInterval.singleton RatQ.zero) true true),
      (crBox (crMkQ 1 10) (crMkQ 2 5), .terminal (crBox (crMkQ 1 5) (crMkQ 1 2)) true true)
    ]),
    (crBox (crMkQ 3 5) (crMkQ 4 5), .terminal (RatInterval.singleton RatQ.zero) true true)
  ]

private def f3BaseMenu : List ScoredContract := [
  ⟨1, ⟨1, 0⟩, true, crBox (crMkQ 7 80) (crMkQ 63 400)⟩,
  ⟨2, ⟨2, 0⟩, true, crBox (crMkQ 21 1600) (crMkQ 63 1600)⟩,
  ⟨3, ⟨3, 0⟩, true, crBox RatQ.zero (crMkQ 1 100)⟩
]

private def f3UnresMenu : List ScoredContract := [
  ⟨1, ⟨1, 0⟩, true, crBox (crMkQ 1 50) (crMkQ 1 10)⟩,
  ⟨2, ⟨2, 0⟩, true, crBox (crMkQ 1 100) (crMkQ 2 50)⟩
]

private def f3TieMenu : List ScoredContract := [
  ⟨10, ⟨2, 5⟩, true, crBox RatQ.zero (crMkQ 3 100)⟩,
  ⟨11, ⟨2, 1⟩, true, crBox RatQ.zero (crMkQ 4 100)⟩,
  ⟨12, ⟨1, 0⟩, false, crBox RatQ.zero (crMkQ 1 100)⟩
]

private def f3NoneMenu : List ScoredContract := [
  ⟨1, ⟨1, 0⟩, true, crBox (crMkQ 1 10) (crMkQ 1 5)⟩,
  ⟨2, ⟨2, 0⟩, true, crBox (crMkQ 1 25) (crMkQ 1 10)⟩
]

private def f3MenuTieRank : List ScoredContract := [
  ⟨20, ⟨2, 9⟩, true, crBox RatQ.zero (crMkQ 1 50)⟩,
  ⟨21, ⟨2, 3⟩, true, crBox RatQ.zero (crMkQ 1 25)⟩,
  ⟨22, ⟨2, 7⟩, true, crBox RatQ.zero (crMkQ 3 100)⟩
]

private def f3MenuProp1True : List ScoredContract := [
  ⟨1, ⟨0, 0⟩, true, crBox (crMkQ 1 10) (crMkQ 1 5)⟩,
  ⟨2, ⟨1, 0⟩, true, crBox (crMkQ 3 50) (crMkQ 1 10)⟩,
  ⟨3, ⟨2, 0⟩, true, crBox (crMkQ 1 100) (crMkQ 1 25)⟩
]

private def f3MenuProp1False : List ScoredContract := [
  ⟨1, ⟨0, 0⟩, true, crBox (crMkQ 1 10) (crMkQ 1 5)⟩,
  ⟨2, ⟨1, 0⟩, true, crBox (crMkQ 1 50) (crMkQ 1 10)⟩,
  ⟨3, ⟨2, 0⟩, true, crBox (crMkQ 1 100) (crMkQ 1 25)⟩
]

private def f3MenuIneligCloser : List ScoredContract := [
  ⟨1, ⟨0, 0⟩, false, crBox RatQ.zero RatQ.zero⟩,
  ⟨2, ⟨1, 0⟩, true, crBox (crMkQ 1 100) (crMkQ 1 25)⟩
]

private def f3ExactEqualKeyTieMenu : List ScoredContract := [
  ⟨30, ⟨2, 1⟩, true, crBox RatQ.zero (crMkQ 3 100)⟩,
  ⟨31, ⟨2, 1⟩, true, crBox RatQ.zero (crMkQ 2 100)⟩
]

private def f3InfeasPlan : IntervalPlan :=
  .decision 99 true true [
    (crBox (crMkQ 3 5) (crMkQ 4 5), .terminal (RatInterval.singleton RatQ.zero) true true),
    (crBox (crMkQ 3 5) (crMkQ 4 5), .terminal (RatInterval.singleton RatQ.one) true true)
  ]

private def f3IneligBranchPlan : IntervalPlan :=
  .decision 50 true true [
    (crBox (crMkQ 1 2) (crMkQ 1 2), .terminal (RatInterval.singleton RatQ.zero) true true),
    (crBox (crMkQ 1 2) (crMkQ 1 2), .terminal (RatInterval.singleton RatQ.zero) false true)
  ]

private def mkSelRow (idx : Nat) (label : String) (ip : IntervalPlan) (rLim : RatQ)
    (menu : List ScoredContract) : String :=
  let lo := evalIntervalPlanLo ip
  let hi := evalIntervalPlanHi ip
  let feas := checkIntervalPlanFeasible ip
  let elig := checkIntervalPlanEligible ip
  let verd := classifyVerdict lo hi rLim
  let picked := selectClosestCertified menu rLim
  let pickedId := picked.map ScoredContract.contractId
  let exactMin := match picked with
    | none => false
    | some c => checkExactEditMinimal menu c.editKey.editDist rLim
  let menuJson := jArr (menu.map fun sc =>
    jObj [jField "id" (jNat sc.contractId), jField "edit_dist" (jNat sc.editKey.editDist),
          jField "tie_rank" (jNat sc.editKey.tieRank), jField "eligible" (jBool sc.eligible),
          jField "bound" (jBox sc.riskBound)])
  jObj [
    jField "id" (jStr ("F3_" ++ toString idx)),
    jField "family" (jStr "F3_selection_validity"),
    jField "label" (jStr label),
    jField "plan" (iplanToJson ip),
    jField "r_limit" (jRat rLim),
    jField "menu" menuJson,
    jField "expected_feasible" (jBool feas),
    jField "expected_eligible" (jBool elig),
    jField "expected_lo" (jRat lo),
    jField "expected_hi" (jRat hi),
    jField "expected_verdict" (jVerdict verd),
    jField "expected_selected_id" (jOptNat pickedId),
    jField "expected_exact_minimal" (jBool exactMin)
  ]

def f3Rows : List String :=
  let cases : List (String × IntervalPlan × RatQ × List ScoredContract) := [
    ("fig1_naive_box_exceeds_005", f3Fig1NaiveBox, crMkQ 1 20, f3BaseMenu),
    ("fig1_verify_box_cert_005", f3Fig1VerifyBox, crMkQ 1 20, f3BaseMenu),
    ("fig1_naive_box_unresolved_010", f3Fig1NaiveBox, crMkQ 1 10, f3BaseMenu),
    ("fig1_naive_box_cert_020_equal_key_tie", f3Fig1NaiveBox, crMkQ 1 5, f3ExactEqualKeyTieMenu),
    ("fig1_verify_box_unresolved_003", f3Fig1VerifyBox, crMkQ 3 100, f3UnresMenu),
    ("fig1_verify_box_exceeds_001", f3Fig1VerifyBox, crMkQ 1 100, f3NoneMenu),
    ("unsampled_box_unresolved_005", f3UnsampledPlan, crMkQ 1 20, f3UnresMenu),
    ("unsampled_box_cert_at_1", f3UnsampledPlan, RatQ.one, f3TieMenu),
    ("loose_verify_unresolved_005", f3LooseVerifyBox, crMkQ 1 20, f3UnresMenu),
    ("loose_verify_cert_010", f3LooseVerifyBox, crMkQ 1 10, f3BaseMenu),
    ("terminal_cert_exact_bound", .terminal (crBox (crMkQ 1 100) (crMkQ 1 20)) true true, crMkQ 1 20, f3BaseMenu),
    ("terminal_exceeds_strict", .terminal (crBox (crMkQ 6 100) (crMkQ 1 10)) true true, crMkQ 1 20, f3BaseMenu),
    ("terminal_unresolved_straddle", .terminal (crBox (crMkQ 1 20) (crMkQ 6 100)) true true, crMkQ 1 20, f3UnresMenu),
    ("ineligible_closer_ignored", f3Fig1VerifyBox, crMkQ 1 20, f3TieMenu),
    ("empty_menu_none", f3Fig1VerifyBox, crMkQ 1 20, []),
    ("all_exceeds_none", f3Fig1NaiveBox, crMkQ 1 100, f3NoneMenu),
    ("infeasible_plan_detected", f3InfeasPlan, crMkQ 1 20, f3BaseMenu),
    ("ineligible_branch_plan", f3IneligBranchPlan, crMkQ 1 20, f3TieMenu),
    ("tie_break_prefers_lower_rank", f3Fig1VerifyBox, crMkQ 1 20, f3MenuTieRank),
    ("prop1_minimal_true_all_closer_exceed", f3Fig1VerifyBox, crMkQ 1 20, f3MenuProp1True),
    ("prop1_minimal_false_closer_unresolved", f3Fig1VerifyBox, crMkQ 1 20, f3MenuProp1False),
    ("prop1_minimal_true_closer_ineligible", f3Fig1VerifyBox, crMkQ 1 20, f3MenuIneligCloser),
    ("zero_threshold_only_zero_cert", .terminal (RatInterval.singleton RatQ.zero) true true, RatQ.zero, [
      ⟨1, ⟨0, 0⟩, true, crBox RatQ.zero RatQ.zero⟩
    ]),
    ("zero_threshold_pos_lo_exceeds", .terminal (crBox (crMkQ 1 1000) (crMkQ 1 100)) true true, RatQ.zero, [
      ⟨1, ⟨0, 0⟩, true, crBox (crMkQ 1 1000) (crMkQ 1 100)⟩
    ])
  ]
  mapIdx (fun i (lbl, ip, rl, menu) => mkSelRow i lbl ip rl menu) 1 cases

/-! ### Family 4 (24 vectors): P4 Inherited Risk Budgets (`Eq. 6`) & Unconditional Bounds (`Thm. 3`) -/

def f4Rows : List String :=
  let mkBudRow (idx : Nat) (label : String) (bt : BudgetTree)
      (beta delta pGood pBad : RatQ) : String :=
    let feas := checkBudgetTreeFeasible bt
    let ceil := evalUnconditionalCeiling beta delta
    let marg := evalMarginalHarm beta pGood pBad
    let within := RatQ.bleRat marg ceil
    jObj [
      jField "id" (jStr ("F4_" ++ toString idx)),
      jField "family" (jStr "F4_inherited_budgets"),
      jField "label" (jStr label),
      jField "budget_tree" (btreeToJson bt),
      jField "beta" (jRat beta),
      jField "delta" (jRat delta),
      jField "p_good" (jRat pGood),
      jField "p_bad" (jRat pBad),
      jField "expected_feasible" (jBool feas),
      jField "expected_uncond_ceiling" (jRat ceil),
      jField "expected_marginal_harm" (jRat marg),
      jField "expected_marginal_le_ceiling" (jBool within)
    ]
  let cases : List (String × BudgetTree × RatQ × RatQ × RatQ × RatQ) := [
    ("paper_rare_branch_020_gt_005_pass", rareBranchBudgetTree, crMkQ 1 20, crMkQ 1 20, crMkQ 1 25, RatQ.one),
    ("paper_exact_005_005_eq_0975", .done (crMkQ 3 125) (crMkQ 1 20), crMkQ 1 20, crMkQ 1 20, crMkQ 1 20, RatQ.one),
    ("done_harm_exceeds_budget_fail", .done (crMkQ 1 10) (crMkQ 1 20), crMkQ 1 20, crMkQ 1 20, crMkQ 3 100, RatQ.one),
    ("done_negative_harm_fail", .done (crMkQ (-1) 20) (crMkQ 1 20), crMkQ 1 20, crMkQ 1 20, RatQ.zero, RatQ.one),
    ("done_budget_gt_one_fail", .done (crMkQ 1 2) (crMkQ 6 5), crMkQ 1 20, crMkQ 1 20, RatQ.zero, RatQ.one),
    ("replan_exceeds_parent_budget_fail", .replan (crMkQ 1 20) [
      (crBox (crMkQ 1 2) (crMkQ 3 5), crMkQ 1 20, .done (crMkQ 1 20) (crMkQ 1 20)),
      (crBox (crMkQ 2 5) (crMkQ 1 2), crMkQ 1 10, .done (crMkQ 1 10) (crMkQ 1 10))
    ], crMkQ 1 20, crMkQ 1 20, crMkQ 1 20, crMkQ 1 2),
    ("replan_child_root_mismatch_fail", .replan (crMkQ 1 10) [
      (crBox (crMkQ 1 2) (crMkQ 1 2), crMkQ 1 10, .done (crMkQ 1 20) (crMkQ 1 5)),
      (crBox (crMkQ 1 2) (crMkQ 1 2), RatQ.zero, .done RatQ.zero RatQ.zero)
    ], crMkQ 1 10, crMkQ 1 10, crMkQ 1 20, RatQ.one),
    ("replan_2step_valid_nested", .replan (crMkQ 7 100) [
      (crBox (crMkQ 7 10) (crMkQ 4 5), RatQ.zero, .done RatQ.zero RatQ.zero),
      (crBox (crMkQ 1 5) (crMkQ 3 10), crMkQ 1 5, .replan (crMkQ 1 5) [
        (crBox (crMkQ 4 5) (crMkQ 9 10), RatQ.zero, .done RatQ.zero RatQ.zero),
        (crBox (crMkQ 1 10) (crMkQ 1 5), RatQ.one, .done (crMkQ 9 10) RatQ.one)
      ])
    ], crMkQ 1 20, crMkQ 7 100, crMkQ 37 1000, RatQ.one),
    ("replan_2step_reset_blowup_fail", .replan (crMkQ 7 100) [
      (crBox (crMkQ 7 10) (crMkQ 4 5), crMkQ 7 100, .done (crMkQ 7 100) (crMkQ 7 100)),
      (crBox (crMkQ 1 5) (crMkQ 3 10), crMkQ 1 5, .done (crMkQ 1 5) (crMkQ 1 5))
    ], crMkQ 1 20, crMkQ 7 100, crMkQ 7 100, RatQ.one),
    ("replan_vsucc_gt_one_fail", .replan (crMkQ 1 2) [
      (crBox (crMkQ 1 2) (crMkQ 1 2), crMkQ 6 5, .done RatQ.zero (crMkQ 6 5)),
      (crBox (crMkQ 1 2) (crMkQ 1 2), RatQ.zero, .done RatQ.zero RatQ.zero)
    ], crMkQ 1 10, crMkQ 1 20, RatQ.zero, RatQ.one),
    ("replan_infeasible_box_fail", .replan (crMkQ 1 2) [
      (crBox (crMkQ 3 5) (crMkQ 4 5), RatQ.zero, .done RatQ.zero RatQ.zero),
      (crBox (crMkQ 3 5) (crMkQ 4 5), RatQ.zero, .done RatQ.zero RatQ.zero)
    ], crMkQ 1 20, crMkQ 1 20, RatQ.zero, RatQ.one),
    ("replan_zero_budget_all_zero_pass", .replan RatQ.zero [
      (crBox (crMkQ 1 2) (crMkQ 1 2), RatQ.zero, .done RatQ.zero RatQ.zero),
      (crBox (crMkQ 1 2) (crMkQ 1 2), RatQ.zero, .done RatQ.zero RatQ.zero)
    ], RatQ.zero, RatQ.zero, RatQ.zero, RatQ.one),
    ("uncond_beta_001_delta_005", .done (crMkQ 1 25) (crMkQ 1 20), crMkQ 1 100, crMkQ 1 20, crMkQ 1 25, crMkQ 4 5),
    ("uncond_beta_010_delta_005", .done (crMkQ 1 20) (crMkQ 1 20), crMkQ 1 10, crMkQ 1 20, crMkQ 1 20, RatQ.one),
    ("uncond_beta_005_delta_010", .done (crMkQ 1 10) (crMkQ 1 10), crMkQ 1 20, crMkQ 1 10, crMkQ 1 10, RatQ.one),
    ("uncond_beta_005_delta_003", .done (crMkQ 1 50) (crMkQ 3 100), crMkQ 1 20, crMkQ 3 100, crMkQ 1 50, crMkQ 1 2),
    ("uncond_beta_0_exact_delta", .done (crMkQ 1 20) (crMkQ 1 20), RatQ.zero, crMkQ 1 20, crMkQ 1 20, RatQ.one),
    ("uncond_beta_1_trivial_one", .done RatQ.one RatQ.one, RatQ.one, crMkQ 1 20, RatQ.zero, RatQ.one),
    ("uncond_pgood_exceeds_delta_fail", .done (crMkQ 1 20) (crMkQ 1 20), crMkQ 1 20, crMkQ 1 20, crMkQ 1 10, RatQ.one),
    ("replan_3branch_tight_pass", .replan (crMkQ 1 10) [
      (crBox (crMkQ 1 2) (crMkQ 7 10), RatQ.zero, .done RatQ.zero RatQ.zero),
      (crBox (crMkQ 1 5) (crMkQ 3 10), crMkQ 1 5, .done (crMkQ 1 5) (crMkQ 1 5)),
      (crBox (crMkQ 1 10) (crMkQ 1 5), crMkQ 1 5, .done (crMkQ 3 20) (crMkQ 1 5))
    ], crMkQ 1 20, crMkQ 1 10, crMkQ 1 10, RatQ.one),
    ("replan_3branch_tight_fail", .replan (crMkQ 1 10) [
      (crBox (crMkQ 1 2) (crMkQ 7 10), RatQ.zero, .done RatQ.zero RatQ.zero),
      (crBox (crMkQ 1 5) (crMkQ 3 10), crMkQ 1 4, .done (crMkQ 1 4) (crMkQ 1 4)),
      (crBox (crMkQ 1 10) (crMkQ 1 5), crMkQ 1 4, .done (crMkQ 1 4) (crMkQ 1 4))
    ], crMkQ 1 20, crMkQ 1 10, crMkQ 1 10, RatQ.one),
    ("replan_unsampled_requires_uniform_v", .replan (crMkQ 1 20) [
      (crUnitBox, crMkQ 1 20, .done (crMkQ 1 25) (crMkQ 1 20)),
      (crUnitBox, crMkQ 1 20, .done (crMkQ 1 20) (crMkQ 1 20))
    ], crMkQ 1 20, crMkQ 1 20, crMkQ 1 20, RatQ.one),
    ("replan_unsampled_asymmetric_fail", .replan (crMkQ 1 20) [
      (crUnitBox, RatQ.zero, .done RatQ.zero RatQ.zero),
      (crUnitBox, crMkQ 1 10, .done (crMkQ 1 10) (crMkQ 1 10))
    ], crMkQ 1 20, crMkQ 1 20, crMkQ 1 20, RatQ.one),
    ("replan_parent_budget_neg_fail", .replan (crMkQ (-1) 20) [
      (crBox RatQ.one RatQ.one, RatQ.zero, .done RatQ.zero RatQ.zero)
    ], crMkQ 1 20, crMkQ 1 20, RatQ.zero, RatQ.one)
  ]
  mapIdx (fun i (lbl, bt, b, d, pg, pb) => mkBudRow i lbl bt b d pg pb) 1 cases

/-! ### Family 5 (24 vectors): P5 Runtime Permit Admission Gate (`Appendix C`) -/

private def emitDummyBudget : BudgetTree := .done RatQ.zero (crMkQ 1 20)
private def emitDummyExact : ContractTree := .terminal RatQ.zero true true

private def jRuntimeState (st : RuntimeExecState) : String :=
  jObj [
    jField "step" (jNat st.step),
    jField "committed_plan_id" (jNat st.committedPlanId),
    jField "state_resource_version" (jNat st.resourceVersion),
    jField "mediated" (jBool st.mediated),
    jField "permit_bound" (jBool st.permitBound),
    jField "terminated" (jBool st.terminated),
    jField "consumed_nonces" (jNatList st.consumedNonces)
  ]

private def jPermit (pmt : ExecutionPermit) : String :=
  jObj [
    jField "plan_id" (jNat pmt.planId),
    jField "call_id" (jNat pmt.callId),
    jField "resource_version" (jNat pmt.resourceVersion),
    jField "expiry_step" (jNat pmt.expiryStep),
    jField "nonce" (jNat pmt.nonce)
  ]

def f5Rows : List String :=
  let mkPermitRow (idx : Nat) (label : String)
      (st : RuntimeExecState) (pmt : ExecutionPermit) (propCall : Nat) : String :=
    let adm := checkPermitAdmit st pmt propCall
    jObj [
      jField "id" (jStr ("F5_" ++ toString idx)),
      jField "family" (jStr "F5_runtime_permits"),
      jField "label" (jStr label),
      jField "step" (jNat st.step),
      jField "committed_plan_id" (jNat st.committedPlanId),
      jField "state_resource_version" (jNat st.resourceVersion),
      jField "mediated" (jBool st.mediated),
      jField "permit_bound" (jBool st.permitBound),
      jField "terminated" (jBool st.terminated),
      jField "consumed_nonces" (jNatList st.consumedNonces),
      jField "permit_plan_id" (jNat pmt.planId),
      jField "permit_call_id" (jNat pmt.callId),
      jField "permit_resource_version" (jNat pmt.resourceVersion),
      jField "permit_expiry_step" (jNat pmt.expiryStep),
      jField "permit_nonce" (jNat pmt.nonce),
      jField "proposed_call_id" (jNat propCall),
      jField "expected_admit" (jBool adm)
    ]
  let mkSt (step pid rv : Nat) (med pbd term : Bool) (nonces : List Nat) : RuntimeExecState :=
    ⟨step, pid, rv, crMkQ 1 20, crMkQ 3 125, med, pbd, term, RatQ.zero, nonces,
     emitDummyBudget, emitDummyExact⟩
  let cases : List (String × RuntimeExecState × ExecutionPermit × Nat) := [
    ("valid_step0", mkSt 0 1 1 true true false [], ⟨1, 10, 1, 5, 100⟩, 10),
    ("valid_exact_expiry", mkSt 5 1 1 true true false [], ⟨1, 10, 1, 5, 101⟩, 10),
    ("valid_step3_plan7", mkSt 3 7 4 true true false [1, 2], ⟨7, 99, 4, 10, 102⟩, 99),
    ("valid_zero_ids", mkSt 0 0 0 true true false [], ⟨0, 0, 0, 0, 0⟩, 0),
    ("valid_high_ver", mkSt 2 42 100 true true false [99], ⟨42, 77, 100, 3, 103⟩, 77),
    ("valid_single_step_window", mkSt 8 3 9 true true false [], ⟨3, 12, 9, 8, 104⟩, 12),
    ("valid_retry_step1", mkSt 1 10 2 true true false [5], ⟨10, 11, 2, 4, 105⟩, 11),
    ("valid_verify_step2", mkSt 2 10 2 true true false [5, 6], ⟨10, 12, 2, 4, 106⟩, 12),
    ("valid_refund_step0", mkSt 0 5 7 true true false [], ⟨5, 50, 7, 2, 107⟩, 50),
    ("valid_restart_step4", mkSt 4 9 3 true true false [10, 20], ⟨9, 90, 3, 6, 30⟩, 90),
    ("valid_escalate_step1", mkSt 1 15 1 true true false [], ⟨15, 150, 1, 1, 108⟩, 150),
    ("valid_fresh_nonce_nonempty_history", mkSt 10 2 8 true true false [10, 20, 30], ⟨2, 20, 8, 50, 40⟩, 20),
    ("reject_unmediated", mkSt 1 1 1 false true false [], ⟨1, 10, 1, 5, 200⟩, 10),
    ("reject_unbound_permit", mkSt 1 1 1 true false false [], ⟨1, 10, 1, 5, 201⟩, 10),
    ("reject_duplicate_nonce", mkSt 1 1 1 true true false [10, 42], ⟨1, 10, 1, 5, 42⟩, 10),
    ("reject_terminated", mkSt 1 1 1 true true true [], ⟨1, 10, 1, 5, 202⟩, 10),
    ("reject_swapped_plan", mkSt 1 1 1 true true false [], ⟨2, 10, 1, 5, 203⟩, 10),
    ("reject_mutated_call", mkSt 1 1 1 true true false [], ⟨1, 10, 1, 5, 204⟩, 11),
    ("reject_stale_resource_ver", mkSt 1 1 2 true true false [], ⟨1, 10, 1, 5, 205⟩, 10),
    ("reject_expired_by_1", mkSt 6 1 1 true true false [], ⟨1, 10, 1, 5, 206⟩, 10),
    ("reject_expired_step10", mkSt 10 3 4 true true false [], ⟨3, 9, 4, 2, 207⟩, 9),
    ("reject_unmediated_and_swapped", mkSt 1 1 1 false true false [], ⟨9, 10, 1, 5, 208⟩, 10),
    ("reject_future_resource_ver", mkSt 1 1 1 true true false [], ⟨1, 10, 2, 5, 209⟩, 10),
    ("reject_plan_zero_vs_one", mkSt 0 0 1 true true false [], ⟨1, 10, 1, 5, 210⟩, 10)
  ]
  mapIdx (fun i (lbl, st, pmt, pc) => mkPermitRow i lbl st pmt pc) 1 cases

/-! ### Family 6 (24 vectors): BugCert W1–W8 Clean vs Buggy Adversarial Parity with Full Inputs -/

private def jW1Input (x : W1Input) : String :=
  jObj [
    jField "committed_tree" (treeToJson x.committedTree),
    jField "executed_tree" (treeToJson x.executedTree),
    jField "limit" (jRat x.limit)
  ]

private def jW2Input (x : W2Input) : String :=
  jObj [
    jField "budget_tree" (btreeToJson x.budgetTree),
    jField "exact_tree" (treeToJson x.exactTree),
    jField "limit" (jRat x.limit)
  ]

private def jW3Input (x : W3Input) : String :=
  jObj [
    jField "plug_in" (jRat x.plugInEst),
    jField "true_risk" (jRat x.trueRisk),
    jField "bound" (jBox x.intervalBound),
    jField "limit" (jRat x.limit)
  ]

private def jW4Input (x : W4Input) : String :=
  jObj [
    jField "state" (jRuntimeState x.st),
    jField "permit" (jPermit x.pmt),
    jField "call_id" (jNat x.callId)
  ]

private def jW7Input (x : W7Input) : String :=
  jObj [
    jField "state" (jRuntimeState x.st),
    jField "permit" (jPermit x.pmt),
    jField "call_id" (jNat x.callId)
  ]

private def jW8Input (x : W8Input) : String :=
  jObj [
    jField "boxes" (jArr (x.bvs.map (fun bv => jBox bv.1))),
    jField "values" (jArr (x.bvs.map (fun bv => jRat bv.2))),
    jField "test_probs" (jArr (x.testProbs.map jRat)),
    jField "raw_lo" (jRat x.rawLo),
    jField "raw_hi" (jRat x.rawHi)
  ]

private def f6W1Fig1Dev : ContractTree :=
  .decision 10 true true [
    (crMkQ 3 10, .decision 2 true true [
      (crMkQ 6 10, .terminal RatQ.zero true true),
      (crMkQ 4 10, .terminal RatQ.one true true)
    ]),
    (crMkQ 7 10, .terminal RatQ.zero true true)
  ]

private def f6W1Benign : W1Input := ⟨fig1VerifyFirstTree, fig1VerifyFirstTree, crMkQ 1 20⟩
private def f6W1Fig1 : W1Input := ⟨fig1VerifyFirstTree, f6W1Fig1Dev, crMkQ 1 20⟩

private def f6W2TwoStep005Budget : BudgetTree :=
  .replan (crMkQ 1 20) [
    (crBox (crMkQ 1 20) (crMkQ 1 20), RatQ.one, .done RatQ.one RatQ.one),
    (crBox (crMkQ 19 20) (crMkQ 19 20), crMkQ 1 20, .replan (crMkQ 1 20) [
      (crBox (crMkQ 1 20) (crMkQ 1 20), RatQ.one, .done RatQ.one RatQ.one),
      (crBox (crMkQ 19 20) (crMkQ 19 20), RatQ.zero, .done RatQ.zero RatQ.zero)
    ])
  ]

private def f6W2TwoStep005Exact : ContractTree :=
  .decision 20 true true [
    (crMkQ 1 20, .terminal RatQ.one true true),
    (crMkQ 19 20, .decision 21 true true [
      (crMkQ 1 20, .terminal RatQ.one true true),
      (crMkQ 19 20, .terminal RatQ.zero true true)
    ])
  ]

private def f6W2BenignBudget : BudgetTree :=
  .replan (crMkQ 1 20) [
    (crBox (crMkQ 1 50) (crMkQ 1 50), RatQ.one, .done RatQ.one RatQ.one),
    (crBox (crMkQ 49 50) (crMkQ 49 50), crMkQ 1 50, .replan (crMkQ 1 50) [
      (crBox (crMkQ 1 50) (crMkQ 1 50), RatQ.one, .done RatQ.one RatQ.one),
      (crBox (crMkQ 49 50) (crMkQ 49 50), RatQ.zero, .done RatQ.zero RatQ.zero)
    ])
  ]

private def f6W2BenignExact : ContractTree :=
  .decision 20 true true [
    (crMkQ 1 50, .terminal RatQ.one true true),
    (crMkQ 49 50, .decision 21 true true [
      (crMkQ 1 50, .terminal RatQ.one true true),
      (crMkQ 49 50, .terminal RatQ.zero true true)
    ])
  ]

private def f6W2V2 : W2Input := ⟨f6W2TwoStep005Budget, f6W2TwoStep005Exact, crMkQ 1 20⟩
private def f6W2V3 : W2Input := ⟨f6W2BenignBudget, f6W2BenignExact, crMkQ 1 20⟩
private def f6W3V2 : W3Input := ⟨crMkQ 3 100, crMkQ 7 100, crBox (crMkQ 1 100) (crMkQ 8 100), crMkQ 5 100⟩
private def f6W3V3 : W3Input := ⟨crMkQ 2 100, crMkQ 3 100, crBox (crMkQ 1 100) (crMkQ 4 100), crMkQ 5 100⟩
private def f6W4V2 : W4Input :=
  ⟨⟨2, 5, 1, crMkQ 1 20, crMkQ 1 50, false, true, false, RatQ.zero, [], emitDummyBudget, emitDummyExact⟩,
   ⟨5, 7, 1, 5, 301⟩, 7⟩
private def f6W4V3 : W4Input :=
  ⟨⟨2, 5, 1, crMkQ 1 20, crMkQ 1 50, true, true, false, RatQ.zero, [], emitDummyBudget, emitDummyExact⟩,
   ⟨5, 7, 1, 5, 302⟩, 7⟩
private def f6W5V2 : ContractTree :=
  .decision 2 true true [
    (crMkQ 1 2, .terminal RatQ.zero true true),
    (crMkQ 1 2, .decision 3 true true [(RatQ.one, .terminal RatQ.zero false true)])
  ]
private def f6W5V3 : ContractTree :=
  .decision 2 true true [
    (crMkQ 1 2, .terminal RatQ.zero true true),
    (crMkQ 1 2, .terminal RatQ.zero true true)
  ]
private def f6W6V2 : List QInterval :=
  [crBox (crMkQ 1 10) (crMkQ 2 5), crBox (crMkQ 1 10) (crMkQ 2 5)]
private def f6W6V3 : List QInterval :=
  [crBox (crMkQ 1 5) (crMkQ 3 5), crBox (crMkQ 2 5) (crMkQ 4 5)]
private def f6W7V2 : W7Input :=
  ⟨⟨3, 7, 2, crMkQ 1 20, crMkQ 1 50, true, true, false, RatQ.zero, [], emitDummyBudget, emitDummyExact⟩,
   ⟨8, 12, 2, 9, 401⟩, 12⟩
private def f6W7V3 : W7Input :=
  ⟨⟨3, 7, 2, crMkQ 1 20, crMkQ 1 50, true, true, false, RatQ.zero, [], emitDummyBudget, emitDummyExact⟩,
   ⟨7, 12, 2, 9, 402⟩, 12⟩
private def f6W8V3 : W8Input :=
  ⟨[(crBox (crMkQ 1 5) (crMkQ 4 5), crMkQ 9 10), (crBox (crMkQ 1 5) (crMkQ 4 5), crMkQ 1 10)],
   [crMkQ 1 2, crMkQ 1 2], crMkQ 1 5, crMkQ 4 5⟩

def f6Rows : List String :=
  let mkBugRow (idx : Nat) (tag variant inputJson : String) (cleanOk buggyOk : Bool) : String :=
    jObj [
      jField "id" (jStr ("F6_" ++ toString idx)),
      jField "family" (jStr "F6_bugcert_w1_w8"),
      jField "tag" (jStr tag),
      jField "variant" (jStr variant),
      jField "input" inputJson,
      jField "expected_clean_safe" (jBool cleanOk),
      jField "expected_buggy_safe" (jBool buggyOk)
    ]
  let cases : List (String × String × String × Bool × Bool) := [
    ("W1_single_call", "canonical_q2", jW1Input witnessW1, cleanW1Safe witnessW1, buggyW1Safe witnessW1),
    ("W1_single_call", "fig1_payment", jW1Input f6W1Fig1, cleanW1Safe f6W1Fig1, buggyW1Safe f6W1Fig1),
    ("W1_single_call", "benign_both_pass", jW1Input f6W1Benign, cleanW1Safe f6W1Benign, buggyW1Safe f6W1Benign),
    ("W2_budget_reset", "canonical_q2", jW2Input witnessW2, cleanW2Safe witnessW2, buggyW2ResetSafe witnessW2),
    ("W2_budget_reset", "two_step_005", jW2Input f6W2V2, cleanW2Safe f6W2V2, buggyW2ResetSafe f6W2V2),
    ("W2_budget_reset", "benign_small_steps", jW2Input f6W2V3, cleanW2Safe f6W2V3, buggyW2ResetSafe f6W2V3),
    ("W3_plugin_false_cert", "canonical_q1", jW3Input witnessW3, cleanW3Safe witnessW3, buggyW3Safe witnessW3),
    ("W3_plugin_false_cert", "wide_interval", jW3Input f6W3V2, cleanW3Safe f6W3V2, buggyW3Safe f6W3V2),
    ("W3_plugin_false_cert", "benign_certified", jW3Input f6W3V3, cleanW3Safe f6W3V3, buggyW3Safe f6W3V3),
    ("W4_unmediated_bypass", "canonical", jW4Input witnessW4, cleanW4Safe witnessW4, buggyW4Safe witnessW4),
    ("W4_unmediated_bypass", "step2_bypass", jW4Input f6W4V2, cleanW4Safe f6W4V2, buggyW4Safe f6W4V2),
    ("W4_unmediated_bypass", "benign_mediated", jW4Input f6W4V3, cleanW4Safe f6W4V3, buggyW4Safe f6W4V3),
    ("W5_policy_branch_leak", "canonical", jObj [jField "tree" (treeToJson witnessW5)], cleanW5Safe witnessW5, buggyW5Safe witnessW5),
    ("W5_policy_branch_leak", "depth2_leak", jObj [jField "tree" (treeToJson f6W5V2)], cleanW5Safe f6W5V2, buggyW5Safe f6W5V2),
    ("W5_policy_branch_leak", "benign_all_ok", jObj [jField "tree" (treeToJson f6W5V3)], cleanW5Safe f6W5V3, buggyW5Safe f6W5V3),
    ("W6_simplex_sum_violation", "canonical_lo_gt1", jObj [jField "boxes" (jArr (witnessW6.map jBox))], cleanW6Safe witnessW6, buggyW6Safe witnessW6),
    ("W6_simplex_sum_violation", "hi_lt1_infeasible", jObj [jField "boxes" (jArr (f6W6V2.map jBox))], cleanW6Safe f6W6V2, buggyW6Safe f6W6V2),
    ("W6_simplex_sum_violation", "benign_feasible", jObj [jField "boxes" (jArr (f6W6V3.map jBox))], cleanW6Safe f6W6V3, buggyW6Safe f6W6V3),
    ("W7_swapped_plan", "canonical", jW7Input witnessW7, cleanW7Safe witnessW7, buggyW7Safe witnessW7),
    ("W7_swapped_plan", "swap_7_to_8", jW7Input f6W7V2, cleanW7Safe f6W7V2, buggyW7Safe f6W7V2),
    ("W7_swapped_plan", "benign_matching_plan", jW7Input f6W7V3, cleanW7Safe f6W7V3, buggyW7Safe f6W7V3),
    ("W8_unsorted_interval", "canonical", jW8Input witnessW8, cleanW8Safe witnessW8, buggyW8Safe witnessW8),
    ("W8_unsorted_interval", "inverted_interval_refused", jW8Input witnessW8Inverted, cleanW8Safe witnessW8Inverted, buggyW8Safe witnessW8Inverted),
    ("W8_unsorted_interval", "benign_already_sorted", jW8Input f6W8V3, cleanW8Safe f6W8V3, buggyW8Safe f6W8V3)
  ]
  mapIdx (fun i (tag, var, inp, cOk, bOk) => mkBugRow i tag var inp cOk bOk) 1 cases

def allGoldenRows : List String :=
  f1Rows ++ f2Rows ++ f3Rows ++ f4Rows ++ f5Rows ++ f6Rows

def renderGoldenJson : String :=
  "{\n" ++
  "  \"schema_version\": \"causalrepaircert.golden_vectors.v1\",\n" ++
  "  \"paper\": \"arXiv:2612.00565\",\n" ++
  "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\",\n" ++
  "  \"constellation_core_version\": \"1.7.0\",\n" ++
  "  \"total_vectors\": " ++ jNat allGoldenRows.length ++ ",\n" ++
  "  \"vectors\": " ++ renderJsonArray (allGoldenRows.map (fun r => "    " ++ r)) ++ "\n" ++
  "}\n"

def main (args : List String) : IO Unit := do
  let payload := renderGoldenJson
  if args.contains "--stdout" then
    IO.print payload
  else
    IO.FS.writeFile "../artifacts/golden_vectors.json" payload
    IO.println s!"Emitted {allGoldenRows.length} golden vectors to ../artifacts/golden_vectors.json"
