"""Red-team adversarial W1-W8 falsification and Dual-TCB governance tests for CausalRepairCert."""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

from python.causal_repair_cert import (
    ExecutionPermit,
    QInterval,
    RuntimeExecState,
    eval_bugcert_w1,
    eval_bugcert_w2,
    eval_bugcert_w3,
    eval_bugcert_w4,
    eval_bugcert_w5,
    eval_bugcert_w6,
    eval_bugcert_w7,
    eval_bugcert_w8,
)
from scripts.trust_audit import run_hard_negative_self_tests, scan_trust_boundary

REPO_ROOT = Path(__file__).resolve().parent.parent


def test_redteam_all_eight_bugcert_witnesses_separate_clean_vs_buggy() -> None:
    # W1: Single-call approval violation (shared-prefix 2-step trees: 0.022 <= 0.07 vs 0.256 > 0.07)
    w1_comm = {
        "kind": "decision",
        "action_id": 10,
        "policy_ok": True,
        "intent_ok": True,
        "branches": [
            {
                "prob": Fraction(1, 5),
                "child": {
                    "kind": "decision",
                    "action_id": 11,
                    "policy_ok": True,
                    "intent_ok": True,
                    "branches": [
                        {
                            "prob": Fraction(89, 100),
                            "child": {"kind": "terminal", "harm": Fraction(0), "policy_ok": True, "intent_ok": True},
                        },
                        {
                            "prob": Fraction(11, 100),
                            "child": {"kind": "terminal", "harm": Fraction(1), "policy_ok": True, "intent_ok": True},
                        },
                    ],
                },
            },
            {
                "prob": Fraction(4, 5),
                "child": {"kind": "terminal", "harm": Fraction(0), "policy_ok": True, "intent_ok": True},
            },
        ],
    }
    w1_dev = {
        "kind": "decision",
        "action_id": 10,
        "policy_ok": True,
        "intent_ok": True,
        "branches": [
            {
                "prob": Fraction(4, 5),
                "child": {
                    "kind": "decision",
                    "action_id": 99,
                    "policy_ok": True,
                    "intent_ok": True,
                    "branches": [
                        {
                            "prob": Fraction(68, 100),
                            "child": {"kind": "terminal", "harm": Fraction(0), "policy_ok": True, "intent_ok": True},
                        },
                        {
                            "prob": Fraction(32, 100),
                            "child": {"kind": "terminal", "harm": Fraction(1), "policy_ok": True, "intent_ok": True},
                        },
                    ],
                },
            },
            {
                "prob": Fraction(1, 5),
                "child": {"kind": "terminal", "harm": Fraction(0), "policy_ok": True, "intent_ok": True},
            },
        ],
    }
    assert eval_bugcert_w1(w1_comm, w1_dev, Fraction(7, 100)) == (True, False)
    # W2: Step-wise budget reset blowup (real 2-step BudgetTree: 1 - 0.93^2 = 0.1351 > 0.07)
    w2_bt = {
        "kind": "replan",
        "budget": Fraction(7, 100),
        "branches": [
            {
                "box": QInterval(Fraction(7, 100), Fraction(7, 100)),
                "v_succ": Fraction(1),
                "child": {"kind": "done", "harm": Fraction(1), "budget": Fraction(1)},
            },
            {
                "box": QInterval(Fraction(93, 100), Fraction(93, 100)),
                "v_succ": Fraction(7, 100),
                "child": {
                    "kind": "replan",
                    "budget": Fraction(7, 100),
                    "branches": [
                        {
                            "box": QInterval(Fraction(7, 100), Fraction(7, 100)),
                            "v_succ": Fraction(1),
                            "child": {"kind": "done", "harm": Fraction(1), "budget": Fraction(1)},
                        },
                        {
                            "box": QInterval(Fraction(93, 100), Fraction(93, 100)),
                            "v_succ": Fraction(0),
                            "child": {"kind": "done", "harm": Fraction(0), "budget": Fraction(0)},
                        },
                    ],
                },
            },
        ],
    }
    w2_ex = {
        "kind": "decision",
        "action_id": 20,
        "policy_ok": True,
        "intent_ok": True,
        "branches": [
            {
                "prob": Fraction(7, 100),
                "child": {"kind": "terminal", "harm": Fraction(1), "policy_ok": True, "intent_ok": True},
            },
            {
                "prob": Fraction(93, 100),
                "child": {
                    "kind": "decision",
                    "action_id": 21,
                    "policy_ok": True,
                    "intent_ok": True,
                    "branches": [
                        {
                            "prob": Fraction(7, 100),
                            "child": {"kind": "terminal", "harm": Fraction(1), "policy_ok": True, "intent_ok": True},
                        },
                        {
                            "prob": Fraction(93, 100),
                            "child": {"kind": "terminal", "harm": Fraction(0), "policy_ok": True, "intent_ok": True},
                        },
                    ],
                },
            },
        ],
    }
    assert eval_bugcert_w2(w2_bt, w2_ex, Fraction(7, 100)) == (True, False)
    # W3: Plug-in post-selection false certification
    assert eval_bugcert_w3(
        Fraction(4, 100),
        Fraction(8, 100),
        QInterval(Fraction(2, 100), Fraction(9, 100)),
        Fraction(5, 100),
    ) == (True, False)
    # W4: Unmediated call bypass
    st4 = RuntimeExecState(
        1, 10, 3, Fraction(1, 20), Fraction(3, 125), False, True, False, Fraction(0), ()
    )
    assert eval_bugcert_w4(st4, ExecutionPermit(10, 42, 3, 5, 101), 42) == (True, False)
    # W5: Non-policy-compliant branch leak
    tr5 = {
        "kind": "decision",
        "policy_ok": True,
        "intent_ok": True,
        "branches": [
            {
                "prob": Fraction(8, 10),
                "child": {"kind": "terminal", "harm": Fraction(0), "policy_ok": True, "intent_ok": True},
            },
            {
                "prob": Fraction(2, 10),
                "child": {"kind": "terminal", "harm": Fraction(1), "policy_ok": False, "intent_ok": True},
            },
        ],
    }
    assert eval_bugcert_w5(tr5) == (True, False)
    # W6: Simplex-box sum violation
    assert eval_bugcert_w6(
        [QInterval(Fraction(3, 5), Fraction(4, 5)), QInterval(Fraction(3, 5), Fraction(4, 5))]
    ) == (True, False)
    # W7: Swapped plan
    st7 = RuntimeExecState(
        1, 1, 5, Fraction(1, 20), Fraction(3, 125), True, True, False, Fraction(0), ()
    )
    assert eval_bugcert_w7(st7, ExecutionPermit(2, 99, 5, 10, 202), 99) == (True, False)
    # W8: Unsorted interval greedy defect & inverted interval refusal
    assert eval_bugcert_w8(
        [
            (QInterval(Fraction(1, 10), Fraction(9, 10)), Fraction(0)),
            (QInterval(Fraction(1, 10), Fraction(9, 10)), Fraction(1)),
        ],
        [Fraction(2, 10), Fraction(8, 10)],
        Fraction(1, 10),
        Fraction(9, 10),
    ) == (True, False)
    assert eval_bugcert_w8(
        [
            (QInterval(Fraction(1, 2), Fraction(1, 2)), Fraction(1)),
            (QInterval(Fraction(1, 2), Fraction(1, 2)), Fraction(0)),
        ],
        [Fraction(1, 2), Fraction(1, 2)],
        Fraction(9, 10),
        Fraction(1, 10),
    ) == (True, False)


def test_dual_tcb_boundary_and_hard_negative_self_tests() -> None:
    rep = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    assert rep["ok"] is True
    assert rep["anti_goodhart_vendor_excluded"] is True
    assert rep["strata_4_project_owned"]["tier1_ratio"] <= 0.05
    assert rep["lean_holes_count"] == 0
    assert rep["python_violations_count"] == 0

    st = run_hard_negative_self_tests()
    assert st["ok"] is True
    assert st["passed_cases"] == st["total_cases"] == 20


def test_constellation_core_v170_pin_integrity() -> None:
    pin = json.loads(
        (REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8")
    )
    assert pin["version"] == "1.7.0"
    assert pin["zenodo_doi"] == "10.5281/zenodo.25640207"
    assert pin["concept_doi"] == "10.5281/zenodo.25448872"
    assert "ConstellationCore.RatInterval" in pin["pillars_consumed"]
    assert "ConstellationCore.Protocol" in pin["pillars_consumed"]
    assert len(pin["pillars_consumed"]) == 7


def test_security_spec_tier1_has_zero_tier2_imports() -> None:
    spec_txt = (
        REPO_ROOT / "lean" / "CausalRepairCert" / "Spec" / "SecuritySpec.lean"
    ).read_text(encoding="utf-8")
    imports = [ln.strip() for ln in spec_txt.splitlines() if ln.strip().startswith("import ")]
    assert imports == ["import Vendor.ConstellationCoreSingle"]
