"""Core mathematical, parity, and statistical tests for CausalRepairCert (`arXiv:2612.00565`)."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path

import pytest

from python.causal_repair_cert import (
    EditKey,
    ExecutionPermit,
    QInterval,
    RuntimeExecState,
    ScoredContract,
    build_fig1_payment_timeout_trees,
    check_budget_tree_feasible,
    check_exact_edit_minimal,
    check_permit_admit,
    check_simplex_box_feasible,
    check_tree_eligible,
    classify_verdict,
    clopper_pearson_rational_box,
    eval_gformula_risk,
    eval_marginal_harm,
    eval_simplex_box_interval,
    eval_simplex_box_max,
    eval_simplex_box_min,
    eval_unconditional_ceiling,
    hoeffding_rational_box,
    select_closest_certified,
    simultaneous_simplex_boxes,
)
from python.verify_parity import verify_golden_parity
from scripts.channel1_connectome_audit import run_channel1_audit

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_fig1_payment_timeout_exact_rational_separation() -> None:
    naive, verify = build_fig1_payment_timeout_trees()
    assert check_tree_eligible(naive) is True
    assert check_tree_eligible(verify) is True
    r_naive = eval_gformula_risk(naive)
    r_verify = eval_gformula_risk(verify)
    assert r_naive == Fraction(3, 25)  # 0.12
    assert r_verify == Fraction(3, 125)  # 0.024
    assert r_naive > Fraction(1, 20)
    assert r_verify <= Fraction(1, 20)
    assert r_naive == 5 * r_verify


def test_simplex_box_enclosure_and_widening_monotonicity() -> None:
    narrow = [
        (QInterval(Fraction(1, 5), Fraction(3, 10)), Fraction(1, 10)),
        (QInterval(Fraction(2, 5), Fraction(3, 5)), Fraction(9, 10)),
        (QInterval(Fraction(1, 5), Fraction(3, 10)), Fraction(1, 2)),
    ]
    wide = [
        (QInterval(Fraction(1, 10), Fraction(2, 5)), Fraction(1, 10)),
        (QInterval(Fraction(3, 10), Fraction(7, 10)), Fraction(9, 10)),
        (QInterval(Fraction(1, 10), Fraction(2, 5)), Fraction(1, 2)),
    ]
    assert check_simplex_box_feasible([b for b, _ in narrow])
    assert check_simplex_box_feasible([b for b, _ in wide])
    iv_n = eval_simplex_box_interval(narrow)
    iv_w = eval_simplex_box_interval(wide)
    assert iv_n.subset(iv_w)
    # Test interior feasible kernel p = [1/4, 1/2, 1/4]
    dot = Fraction(1, 4) * Fraction(1, 10) + Fraction(1, 2) * Fraction(9, 10) + Fraction(1, 4) * Fraction(1, 2)
    assert iv_n.contains(dot)
    assert iv_w.contains(dot)


def test_clopper_pearson_and_hoeffding_outward_rational_boxes() -> None:
    cp = clopper_pearson_rational_box(300, 1000, Fraction(1, 120))
    ho = hoeffding_rational_box(300, 1000, Fraction(1, 120))
    assert cp.contains(Fraction(3, 10))
    assert ho.contains(Fraction(3, 10))
    # Clopper-Pearson is strictly tighter than Hoeffding at p=0.3, n=1000
    assert cp.width < ho.width
    # Unsampled returns exact [0, 1]
    assert clopper_pearson_rational_box(0, 0, Fraction(1, 20)) == QInterval.unit()
    assert hoeffding_rational_box(0, 0, Fraction(1, 20)) == QInterval.unit()
    # Simultaneous boxes preserve simplex feasibility
    boxes = simultaneous_simplex_boxes([300, 500, 200], Fraction(1, 20), 6)
    assert check_simplex_box_feasible(boxes)


def test_three_way_verdict_and_prop1_exact_minimality() -> None:
    r_lim = Fraction(1, 20)
    assert classify_verdict(Fraction(1, 100), Fraction(1, 20), r_lim) == "certified"
    assert classify_verdict(Fraction(3, 50), Fraction(1, 10), r_lim) == "exceeds"
    assert classify_verdict(Fraction(1, 25), Fraction(3, 50), r_lim) == "unresolved"
    assert classify_verdict(Fraction(0), Fraction(1), r_lim) == "unresolved"

    menu = [
        ScoredContract(1, EditKey(1, 0), True, QInterval(Fraction(7, 80), Fraction(63, 400))),
        ScoredContract(2, EditKey(2, 0), True, QInterval(Fraction(21, 1600), Fraction(63, 1600))),
        ScoredContract(3, EditKey(3, 0), True, QInterval(Fraction(0), Fraction(1, 100))),
    ]
    picked = select_closest_certified(menu, r_lim)
    assert picked is not None
    assert picked.contract_id == 2
    assert check_exact_edit_minimal(menu, picked.edit_key.edit_dist, r_lim) is True


def test_inherited_budget_rare_branch_and_unconditional_0975() -> None:
    tree = {
        "kind": "replan",
        "budget": Fraction(1, 20),
        "branches": [
            {
                "box": QInterval(Fraction(4, 5), Fraction(9, 10)),
                "v_succ": Fraction(0),
                "child": {"kind": "done", "harm": Fraction(0), "budget": Fraction(0)},
            },
            {
                "box": QInterval(Fraction(1, 10), Fraction(1, 5)),
                "v_succ": Fraction(1, 5),  # > 1/20 local allowance
                "child": {"kind": "done", "harm": Fraction(1, 5), "budget": Fraction(1, 5)},
            },
        ],
    }
    assert check_budget_tree_feasible(tree) is True
    ceil = eval_unconditional_ceiling(Fraction(1, 20), Fraction(1, 20))
    assert ceil == Fraction(39, 400)  # 0.0975 exact
    assert eval_marginal_harm(Fraction(1, 20), Fraction(3, 125), Fraction(1)) <= ceil


def test_runtime_permit_admission_all_fields() -> None:
    st = RuntimeExecState(
        step=2,
        committed_plan_id=7,
        resource_version=4,
        current_budget=Fraction(1, 20),
        upper_cond_risk=Fraction(3, 125),
        mediated=True,
        permit_bound=True,
        terminated=False,
        terminal_harm=Fraction(0),
        consumed_nonces=(10, 20),
    )
    ok_pmt = ExecutionPermit(plan_id=7, call_id=11, resource_version=4, expiry_step=5, nonce=30)
    assert check_permit_admit(st, ok_pmt, 11) is True
    assert check_permit_admit(st, ok_pmt, 12) is False
    assert check_permit_admit(st, ExecutionPermit(8, 11, 4, 5, 30), 11) is False
    assert check_permit_admit(st, ExecutionPermit(7, 11, 3, 5, 30), 11) is False
    assert check_permit_admit(st, ExecutionPermit(7, 11, 4, 1, 30), 11) is False
    # Duplicate nonce replay rejected (Appendix C)
    assert check_permit_admit(st, ExecutionPermit(7, 11, 4, 5, 20), 11) is False
    # Unbound permit state rejected
    st_unbound = RuntimeExecState(
        step=2,
        committed_plan_id=7,
        resource_version=4,
        current_budget=Fraction(1, 20),
        upper_cond_risk=Fraction(3, 125),
        mediated=True,
        permit_bound=False,
        terminated=False,
        terminal_harm=Fraction(0),
        consumed_nonces=(),
    )
    assert check_permit_admit(st_unbound, ok_pmt, 11) is False


def test_clopper_pearson_large_n_and_tiny_alpha_no_overflow_or_underflow() -> None:
    # Paper Q3/Q1 sample regimes: n = 3,000 and n = 32,000 (previously OverflowError at n >= 1029)
    cp3k = clopper_pearson_rational_box(900, 3000, Fraction(1, 120))
    assert cp3k.contains(Fraction(3, 10))
    assert cp3k.width < Fraction(1, 20)

    cp32k = clopper_pearson_rational_box(9600, 32000, Fraction(1, 120))
    assert cp32k.contains(Fraction(3, 10))
    assert cp32k.width < Fraction(1, 50)

    # Extreme tiny alpha = 10^-100 MUST NOT underflow to degenerate point interval [k/n, k/n]
    tiny_alpha = Fraction(1, 10**100)
    cp_tiny = clopper_pearson_rational_box(50, 100, tiny_alpha)
    assert cp_tiny.contains(Fraction(1, 2))
    assert cp_tiny.lo < Fraction(1, 10)
    assert cp_tiny.hi > Fraction(9, 10)

    ho_tiny = hoeffding_rational_box(50, 100, tiny_alpha)
    assert ho_tiny == QInterval.unit()


def test_select_closest_certified_equal_edit_key_tie_matches_lean() -> None:
    menu = [
        ScoredContract(30, EditKey(2, 1), True, QInterval(Fraction(0), Fraction(3, 100))),
        ScoredContract(31, EditKey(2, 1), True, QInterval(Fraction(0), Fraction(2, 100))),
    ]
    picked = select_closest_certified(menu, Fraction(1, 20))
    assert picked is not None
    # Lean pickCloser keeps the first candidate on equal EditKey
    assert picked.contract_id == 30


def test_input_validation_guards_raise_value_error() -> None:
    with pytest.raises(ValueError, match="alpha"):
        clopper_pearson_rational_box(5, 10, Fraction(0))
    with pytest.raises(ValueError, match="alpha"):
        hoeffding_rational_box(5, 10, Fraction(1))
    with pytest.raises(ValueError, match="grid_den"):
        clopper_pearson_rational_box(5, 10, Fraction(1, 20), grid_den=0)
    with pytest.raises(ValueError, match="non-negative"):
        simultaneous_simplex_boxes([-1, 10], Fraction(1, 20), 2)
    with pytest.raises(ValueError, match="total_coords_m_k"):
        simultaneous_simplex_boxes([5, 5], Fraction(1, 20), 1)
    with pytest.raises(ValueError, match="Unsupported"):
        simultaneous_simplex_boxes([5, 5], Fraction(1, 20), 2, method="invalid")
    with pytest.raises(ValueError, match="Infeasible"):
        eval_simplex_box_interval(
            [
                (QInterval(Fraction(3, 5), Fraction(4, 5)), Fraction(0)),
                (QInterval(Fraction(3, 5), Fraction(4, 5)), Fraction(1)),
            ]
        )


def test_qinterval_rejects_inverted_endpoints() -> None:
    with pytest.raises(ValueError, match="Invalid QInterval"):
        QInterval(Fraction(3, 4), Fraction(1, 4))


def test_golden_vectors_exact_144_parity() -> None:
    rep = verify_golden_parity(REPO_ROOT / "artifacts" / "golden_vectors.json")
    assert rep["ok"] is True
    assert rep["verdict"] == "PASS_EXACT_PARITY"
    assert rep["total_vectors"] == 144
    assert rep["matched_vectors"] == 144
    assert rep["agreement_rate"] == 1.0
    assert rep["pearson_r"] == 1.0
    assert rep["max_abs_drift"] == 0.0
    assert rep["mismatches"] == []


def test_channel1_connectome_audit_fixture_passes() -> None:
    rep = run_channel1_audit(force_fixture=True)
    assert rep["ok"] is True
    assert rep["read_only"] is True
    assert rep["zero_external_writes"] is True
    assert rep["gpu_vram_mib"] == 0
    assert rep["false_certifications"] == 0
    assert rep["scenarios_evaluated"] == 5


def test_simplex_box_min_le_max_random_deterministic_grid() -> None:
    for lo_num in (0, 1, 2):
        for hi_num in (4, 5, 6):
            boxes = [
                QInterval(Fraction(lo_num, 10), Fraction(hi_num, 10)),
                QInterval(Fraction(lo_num, 10), Fraction(hi_num, 10)),
                QInterval(Fraction(lo_num, 10), Fraction(hi_num, 10)),
            ]
            if check_simplex_box_feasible(boxes):
                bvs = list(
                    zip(boxes, [Fraction(1, 5), Fraction(9, 10), Fraction(1, 10)], strict=True)
                )
                assert eval_simplex_box_min(bvs) <= eval_simplex_box_max(bvs)
