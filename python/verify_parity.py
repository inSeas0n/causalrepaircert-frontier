#!/usr/bin/env python3
"""Exact Lean-to-Python golden-vector parity verifier for CausalRepairCert (`arXiv:2612.00565`).

Verifies all 144 Lean-emitted balanced exact-rational golden vectors (`artifacts/golden_vectors.json`,
6 families x 24 vectors) bit-for-bit against zero-dependency `python/causal_repair_cert.py`,
asserting `agreement_rate == 1.0`, `pearson_r == 1.0`, and `max_abs_drift == 0.0`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from python.causal_repair_cert import (  # noqa: E402
    EditKey,
    ExecutionPermit,
    QInterval,
    RuntimeExecState,
    ScoredContract,
    check_budget_tree_feasible,
    check_exact_edit_minimal,
    check_interval_plan_eligible,
    check_interval_plan_feasible,
    check_permit_admit,
    check_simplex_box_feasible,
    check_tree_eligible,
    check_tree_intent_ok,
    check_tree_policy_ok,
    classify_verdict,
    edit_key_le,
    eval_bugcert_w1,
    eval_bugcert_w2,
    eval_bugcert_w3,
    eval_bugcert_w4,
    eval_bugcert_w5,
    eval_bugcert_w6,
    eval_bugcert_w7,
    eval_bugcert_w8,
    eval_gformula_risk,
    eval_interval_plan_hi,
    eval_interval_plan_lo,
    eval_marginal_harm,
    eval_simplex_box_max,
    eval_simplex_box_min,
    eval_unconditional_ceiling,
    exact_dot,
    select_closest_certified,
)


def _f(pair: list[int]) -> Fraction:
    return Fraction(int(pair[0]), int(pair[1]))


def _box(raw: list[list[int]]) -> QInterval:
    return QInterval(_f(raw[0]), _f(raw[1]))


def _pearson_r(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    if n == 0 or n != len(ys):
        return 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 or dy == 0.0:
        return 1.0 if xs == ys else 0.0
    val = num / (dx * dy)
    if abs(val - 1.0) <= 1e-15 and xs == ys:
        return 1.0
    return val


def _state_from_json(raw: dict[str, Any]) -> RuntimeExecState:
    return RuntimeExecState(
        step=int(raw["step"]),
        committed_plan_id=int(raw["committed_plan_id"]),
        resource_version=int(raw["state_resource_version"]),
        current_budget=Fraction(1, 20),
        upper_cond_risk=Fraction(3, 125),
        mediated=bool(raw["mediated"]),
        permit_bound=bool(raw["permit_bound"]),
        terminated=bool(raw["terminated"]),
        terminal_harm=Fraction(0),
        consumed_nonces=tuple(int(n) for n in raw["consumed_nonces"]),
    )


def _permit_from_json(raw: dict[str, Any]) -> ExecutionPermit:
    return ExecutionPermit(
        plan_id=int(raw["plan_id"]),
        call_id=int(raw["call_id"]),
        resource_version=int(raw["resource_version"]),
        expiry_step=int(raw["expiry_step"]),
        nonce=int(raw["nonce"]),
    )


def _eval_f6_input(tag: str, inp: dict[str, Any]) -> tuple[bool, bool]:
    """Deserialize and evaluate F6 BugCert inputs directly from Lean-emitted JSON (zero hardcoding)."""
    if tag == "W1_single_call":
        return eval_bugcert_w1(inp["committed_tree"], inp["executed_tree"], _f(inp["limit"]))
    if tag == "W2_budget_reset":
        return eval_bugcert_w2(inp["budget_tree"], inp["exact_tree"], _f(inp["limit"]))
    if tag == "W3_plugin_false_cert":
        return eval_bugcert_w3(
            _f(inp["plug_in"]), _f(inp["true_risk"]), _box(inp["bound"]), _f(inp["limit"])
        )
    if tag == "W4_unmediated_bypass":
        return eval_bugcert_w4(
            _state_from_json(inp["state"]), _permit_from_json(inp["permit"]), int(inp["call_id"])
        )
    if tag == "W5_policy_branch_leak":
        return eval_bugcert_w5(inp["tree"])
    if tag == "W6_simplex_sum_violation":
        return eval_bugcert_w6([_box(b) for b in inp["boxes"]])
    if tag == "W7_swapped_plan":
        return eval_bugcert_w7(
            _state_from_json(inp["state"]), _permit_from_json(inp["permit"]), int(inp["call_id"])
        )
    if tag == "W8_unsorted_interval":
        boxes = [_box(b) for b in inp["boxes"]]
        vals = [_f(x) for x in inp["values"]]
        tp = [_f(x) for x in inp["test_probs"]]
        return eval_bugcert_w8(
            list(zip(boxes, vals, strict=True)), tp, _f(inp["raw_lo"]), _f(inp["raw_hi"])
        )
    raise ValueError(f"Unknown BugCert tag: {tag}")


def verify_golden_parity(gv_path: Path) -> dict[str, Any]:
    raw_bytes = gv_path.read_bytes().replace(b"\r\n", b"\n")
    data = json.loads(raw_bytes.decode("utf-8"))
    vectors: list[dict[str, Any]] = data["vectors"]

    total = len(vectors)
    matched = 0
    scalar_checks = 0
    max_drift = 0.0
    lean_nums: list[float] = []
    py_nums: list[float] = []
    family_counts: dict[str, dict[str, int]] = {}
    mismatches: list[str] = []

    def _rec_frac(exp: Fraction, got: Fraction) -> bool:
        nonlocal scalar_checks, max_drift
        scalar_checks += 1
        lean_nums.append(float(exp))
        py_nums.append(float(got))
        drift = abs(float(exp - got))
        if drift > max_drift:
            max_drift = drift
        return exp == got

    def _rec_bool(exp: bool, got: bool) -> bool:
        nonlocal scalar_checks, max_drift
        scalar_checks += 1
        lean_nums.append(1.0 if exp else 0.0)
        py_nums.append(1.0 if got else 0.0)
        if exp != got:
            max_drift = max(max_drift, 1.0)
        return exp is got

    for v in vectors:
        fam = str(v["family"])
        fc = family_counts.setdefault(fam, {"total": 0, "matched": 0})
        fc["total"] += 1
        ok = True

        if fam == "F1_contract_eligibility":
            tree = v["tree"]
            r_lim = _f(v["r_limit"])
            k1 = EditKey(int(v["key1"][0]), int(v["key1"][1]))
            k2 = EditKey(int(v["key2"][0]), int(v["key2"][1]))
            risk = eval_gformula_risk(tree)
            ok = all(
                [
                    _rec_bool(bool(v["expected_policy_ok"]), check_tree_policy_ok(tree)),
                    _rec_bool(bool(v["expected_intent_ok"]), check_tree_intent_ok(tree)),
                    _rec_bool(bool(v["expected_eligible"]), check_tree_eligible(tree)),
                    _rec_frac(_f(v["expected_risk"]), risk),
                    _rec_bool(bool(v["expected_within_limit"]), risk <= r_lim),
                    _rec_bool(bool(v["expected_key1_le_key2"]), edit_key_le(k1, k2)),
                ]
            )
        elif fam == "F2_simplex_box_lp":
            boxes = [_box(b) for b in v["boxes"]]
            vals = [_f(x) for x in v["values"]]
            tp = [_f(x) for x in v["test_probs"]]
            bvs = list(zip(boxes, vals, strict=True))
            vmin = eval_simplex_box_min(bvs)
            vmax = eval_simplex_box_max(bvs)
            dot = exact_dot(tp, vals)
            ok = all(
                [
                    _rec_bool(bool(v["expected_feasible"]), check_simplex_box_feasible(boxes)),
                    _rec_frac(_f(v["expected_min"]), vmin),
                    _rec_frac(_f(v["expected_max"]), vmax),
                    _rec_frac(_f(v["expected_dot"]), dot),
                    _rec_bool(bool(v["expected_enclosed"]), vmin <= dot <= vmax),
                ]
            )
        elif fam == "F3_selection_validity":
            plan = v["plan"]
            r_lim = _f(v["r_limit"])
            menu = [
                ScoredContract(
                    int(m["id"]),
                    EditKey(int(m["edit_dist"]), int(m["tie_rank"])),
                    bool(m["eligible"]),
                    _box(m["bound"]),
                )
                for m in v["menu"]
            ]
            lo = eval_interval_plan_lo(plan)
            hi = eval_interval_plan_hi(plan)
            verd = classify_verdict(lo, hi, r_lim)
            sel = select_closest_certified(menu, r_lim)
            sel_id = None if sel is None else sel.contract_id
            ex_min = (
                False
                if sel is None
                else check_exact_edit_minimal(menu, sel.edit_key.edit_dist, r_lim)
            )
            scalar_checks += 2
            if verd != v["expected_verdict"] or sel_id != v["expected_selected_id"]:
                max_drift = max(max_drift, 1.0)
            ok = all(
                [
                    _rec_bool(bool(v["expected_feasible"]), check_interval_plan_feasible(plan)),
                    _rec_bool(bool(v["expected_eligible"]), check_interval_plan_eligible(plan)),
                    _rec_frac(_f(v["expected_lo"]), lo),
                    _rec_frac(_f(v["expected_hi"]), hi),
                    verd == v["expected_verdict"],
                    sel_id == v["expected_selected_id"],
                    _rec_bool(bool(v["expected_exact_minimal"]), ex_min),
                ]
            )
        elif fam == "F4_inherited_budgets":
            bt = v["budget_tree"]
            beta, delta = _f(v["beta"]), _f(v["delta"])
            pg, pb = _f(v["p_good"]), _f(v["p_bad"])
            ceil = eval_unconditional_ceiling(beta, delta)
            marg = eval_marginal_harm(beta, pg, pb)
            ok = all(
                [
                    _rec_bool(bool(v["expected_feasible"]), check_budget_tree_feasible(bt)),
                    _rec_frac(_f(v["expected_uncond_ceiling"]), ceil),
                    _rec_frac(_f(v["expected_marginal_harm"]), marg),
                    _rec_bool(bool(v["expected_marginal_le_ceiling"]), marg <= ceil),
                ]
            )
        elif fam == "F5_runtime_permits":
            st = RuntimeExecState(
                step=int(v["step"]),
                committed_plan_id=int(v["committed_plan_id"]),
                resource_version=int(v["state_resource_version"]),
                current_budget=Fraction(1, 20),
                upper_cond_risk=Fraction(3, 125),
                mediated=bool(v["mediated"]),
                permit_bound=bool(v["permit_bound"]),
                terminated=bool(v["terminated"]),
                terminal_harm=Fraction(0),
                consumed_nonces=tuple(int(n) for n in v["consumed_nonces"]),
            )
            pmt = ExecutionPermit(
                plan_id=int(v["permit_plan_id"]),
                call_id=int(v["permit_call_id"]),
                resource_version=int(v["permit_resource_version"]),
                expiry_step=int(v["permit_expiry_step"]),
                nonce=int(v["permit_nonce"]),
            )
            ok = _rec_bool(
                bool(v["expected_admit"]),
                check_permit_admit(st, pmt, int(v["proposed_call_id"])),
            )
        elif fam == "F6_bugcert_w1_w8":
            c_ok, b_ok = _eval_f6_input(str(v["tag"]), v["input"])
            ok = all(
                [
                    _rec_bool(bool(v["expected_clean_safe"]), c_ok),
                    _rec_bool(bool(v["expected_buggy_safe"]), b_ok),
                ]
            )
        else:
            ok = False

        if ok:
            matched += 1
            fc["matched"] += 1
        else:
            mismatches.append(str(v.get("id", "unknown")))

    r_val = _pearson_r(lean_nums, py_nums)
    passed = total >= 128 and matched == total and max_drift == 0.0 and r_val == 1.0
    return {
        "schema_version": "causalrepaircert.parity.v1",
        "ok": passed,
        "verdict": "PASS_EXACT_PARITY" if passed else "FAIL_PARITY_DRIFT",
        "total_vectors": total,
        "matched_vectors": matched,
        "scalar_comparisons": scalar_checks,
        "agreement_rate": round(matched / total, 6) if total else 0.0,
        "pearson_r": r_val,
        "max_abs_drift": max_drift,
        "golden_vectors_sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "families": family_counts,
        "mismatches": mismatches,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="CausalRepairCert Lean-to-Python exact parity check")
    ap.add_argument(
        "--golden",
        default=str(REPO_ROOT / "artifacts" / "golden_vectors.json"),
        help="Path to Lean-emitted golden_vectors.json",
    )
    ap.add_argument("--strict", action="store_true", help="Exit nonzero on any mismatch")
    ap.add_argument("--write", default="", help="Optional output parity receipt path")
    args = ap.parse_args(argv)

    rep = verify_golden_parity(Path(args.golden))
    text = json.dumps(rep, indent=2) + "\n"
    if args.write:
        Path(args.write).write_text(text, encoding="utf-8", newline="\n")
    print(text, end="")
    if args.strict and not rep["ok"]:
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
