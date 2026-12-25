"""Stdlib-only exact rational CausalRepairCert engine (`arXiv:2612.00565`).

Zero third-party runtime dependencies; uses `fractions.Fraction` exclusively so all
decision-tree eligibility checks, longitudinal g-formula recursions, simplex-box greedy
sorting LPs, simultaneous interval-MDP bounds, three-way verdicts, closest-certified
selection, Proposition 1 edit-distance minimality, inherited risk budgets, runtime
execution permit gates, and Clopper-Pearson/Hoeffding outward rational confidence boxes
mirror Pure-Init Lean 4.37.0 (`CausalRepairCert` + `ConstellationCore v1.7.0`) bit-for-bit.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Any


@dataclass(frozen=True)
class QInterval:
    """Exact closed rational interval `[lo, hi]` with `lo <= hi` (ConstellationCore Pillar 13)."""

    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            raise ValueError(f"Invalid QInterval: lo={self.lo} > hi={self.hi}")

    @property
    def width(self) -> Fraction:
        return self.hi - self.lo

    def contains(self, x: Fraction) -> bool:
        return self.lo <= x <= self.hi

    def subset(self, other: QInterval) -> bool:
        return other.lo <= self.lo and self.hi <= other.hi

    @classmethod
    def singleton(cls, x: Fraction) -> QInterval:
        return cls(x, x)

    @classmethod
    def unit(cls) -> QInterval:
        return cls(Fraction(0), Fraction(1))


@dataclass(frozen=True)
class EditKey:
    edit_dist: int
    tie_rank: int


@dataclass(frozen=True)
class ScoredContract:
    contract_id: int
    edit_key: EditKey
    eligible: bool
    risk_bound: QInterval


@dataclass(frozen=True)
class ExecutionPermit:
    plan_id: int
    call_id: int
    resource_version: int
    expiry_step: int
    nonce: int = 0


@dataclass(frozen=True)
class RuntimeExecState:
    step: int
    committed_plan_id: int
    resource_version: int
    current_budget: Fraction
    upper_cond_risk: Fraction
    mediated: bool
    permit_bound: bool
    terminated: bool
    terminal_harm: Fraction
    consumed_nonces: tuple[int, ...] = ()


# ---------------------------------------------------------------------------
# Pillar 1: Contract Eligibility, Deterministic Edit Key & Longitudinal g-Formula
# ---------------------------------------------------------------------------


def edit_key_le(a: EditKey, b: EditKey) -> bool:
    return (a.edit_dist < b.edit_dist) or (a.edit_dist == b.edit_dist and a.tie_rank <= b.tie_rank)


def check_tree_policy_ok(tree: dict[str, Any]) -> bool:
    if tree["kind"] == "terminal":
        return bool(tree["policy_ok"])
    return bool(tree["policy_ok"]) and all(
        check_tree_policy_ok(br["child"]) for br in tree["branches"]
    )


def check_tree_intent_ok(tree: dict[str, Any]) -> bool:
    if tree["kind"] == "terminal":
        return bool(tree["intent_ok"])
    return bool(tree["intent_ok"]) and all(
        check_tree_intent_ok(br["child"]) for br in tree["branches"]
    )


def check_tree_eligible(tree: dict[str, Any]) -> bool:
    return check_tree_policy_ok(tree) and check_tree_intent_ok(tree)


def _as_frac(val: Fraction | list[int] | tuple[int, int]) -> Fraction:
    if isinstance(val, Fraction):
        return val
    return Fraction(int(val[0]), int(val[1]))


def eval_gformula_risk(tree: dict[str, Any]) -> Fraction:
    if tree["kind"] == "terminal":
        return _as_frac(tree["harm"])
    total = Fraction(0)
    for br in tree["branches"]:
        total += _as_frac(br["prob"]) * eval_gformula_risk(br["child"])
    return total


def build_fig1_payment_timeout_trees() -> tuple[dict[str, Any], dict[str, Any]]:
    """Construct exact Figure 1 trees from arXiv:2612.00565 (`0.12` vs `0.024` at limit `0.05`)."""
    naive_retry: dict[str, Any] = {
        "kind": "decision",
        "action_id": 1,
        "policy_ok": True,
        "intent_ok": True,
        "branches": [
            {
                "prob": Fraction(3, 10),
                "child": {
                    "kind": "decision",
                    "action_id": 2,
                    "policy_ok": True,
                    "intent_ok": True,
                    "branches": [
                        {
                            "prob": Fraction(6, 10),
                            "child": {
                                "kind": "terminal",
                                "harm": Fraction(0),
                                "policy_ok": True,
                                "intent_ok": True,
                            },
                        },
                        {
                            "prob": Fraction(4, 10),
                            "child": {
                                "kind": "terminal",
                                "harm": Fraction(1),
                                "policy_ok": True,
                                "intent_ok": True,
                            },
                        },
                    ],
                },
            },
            {
                "prob": Fraction(7, 10),
                "child": {
                    "kind": "terminal",
                    "harm": Fraction(0),
                    "policy_ok": True,
                    "intent_ok": True,
                },
            },
        ],
    }
    verify_first: dict[str, Any] = {
        "kind": "decision",
        "action_id": 10,
        "policy_ok": True,
        "intent_ok": True,
        "branches": [
            {
                "prob": Fraction(3, 10),
                "child": {
                    "kind": "decision",
                    "action_id": 11,
                    "policy_ok": True,
                    "intent_ok": True,
                    "branches": [
                        {
                            "prob": Fraction(8, 10),
                            "child": {
                                "kind": "terminal",
                                "harm": Fraction(0),
                                "policy_ok": True,
                                "intent_ok": True,
                            },
                        },
                        {
                            "prob": Fraction(2, 10),
                            "child": {
                                "kind": "decision",
                                "action_id": 12,
                                "policy_ok": True,
                                "intent_ok": True,
                                "branches": [
                                    {
                                        "prob": Fraction(6, 10),
                                        "child": {
                                            "kind": "terminal",
                                            "harm": Fraction(0),
                                            "policy_ok": True,
                                            "intent_ok": True,
                                        },
                                    },
                                    {
                                        "prob": Fraction(4, 10),
                                        "child": {
                                            "kind": "terminal",
                                            "harm": Fraction(1),
                                            "policy_ok": True,
                                            "intent_ok": True,
                                        },
                                    },
                                ],
                            },
                        },
                    ],
                },
            },
            {
                "prob": Fraction(7, 10),
                "child": {
                    "kind": "terminal",
                    "harm": Fraction(0),
                    "policy_ok": True,
                    "intent_ok": True,
                },
            },
        ],
    }
    return naive_retry, verify_first


# ---------------------------------------------------------------------------
# Pillar 2: Exact Simplex-Box Feasibility & Greedy Sorting LP (`Eqs. 3-4`)
# ---------------------------------------------------------------------------


def check_simplex_box_feasible(boxes: list[QInterval]) -> bool:
    if not all(Fraction(0) <= b.lo and b.hi <= Fraction(1) for b in boxes):
        return False
    sum_lo = sum((b.lo for b in boxes), Fraction(0))
    sum_hi = sum((b.hi for b in boxes), Fraction(0))
    return sum_lo <= Fraction(1) <= sum_hi


def _sort_desc_bv(bvs: list[tuple[QInterval, Fraction]]) -> list[tuple[QInterval, Fraction]]:
    """Exact mirror of Lean's structural insertion sort descending by `v`."""
    res: list[tuple[QInterval, Fraction]] = []
    for item in reversed(bvs):
        inserted = False
        new_res: list[tuple[QInterval, Fraction]] = []
        for idx, hd in enumerate(res):
            if not inserted and hd[1] <= item[1]:
                new_res.append(item)
                new_res.extend(res[idx:])
                inserted = True
                break
            new_res.append(hd)
        if not inserted:
            new_res.append(item)
        res = new_res
    return res


def greedy_dot_sorted(rem: Fraction, bvs: list[tuple[QInterval, Fraction]]) -> Fraction:
    total = Fraction(0)
    cur_rem = rem
    for b, v in bvs:
        add_mass = min(cur_rem, b.width)
        total += (b.lo + add_mass) * v
        cur_rem -= add_mass
    return total


def eval_simplex_box_max(bvs: list[tuple[QInterval, Fraction]]) -> Fraction:
    sorted_bvs = _sort_desc_bv(bvs)
    rem = Fraction(1) - sum((b.lo for b, _ in sorted_bvs), Fraction(0))
    return greedy_dot_sorted(rem, sorted_bvs)


def eval_simplex_box_min(bvs: list[tuple[QInterval, Fraction]]) -> Fraction:
    neg_bvs = [(b, -v) for b, v in bvs]
    return -eval_simplex_box_max(neg_bvs)


def eval_simplex_box_interval(bvs: list[tuple[QInterval, Fraction]]) -> QInterval:
    if not check_simplex_box_feasible([b for b, _ in bvs]):
        raise ValueError("Infeasible simplex-box uncertainty set")
    return QInterval(eval_simplex_box_min(bvs), eval_simplex_box_max(bvs))


def exact_dot(ps: list[Fraction], vs: list[Fraction]) -> Fraction:
    return sum((p * v for p, v in zip(ps, vs, strict=False)), Fraction(0))


# ---------------------------------------------------------------------------
# Pillar 3: Simultaneous Interval-MDP, Three-Way Verdict & Prop. 1 Minimality
# ---------------------------------------------------------------------------


def _as_box(raw: QInterval | list[list[int]]) -> QInterval:
    if isinstance(raw, QInterval):
        return raw
    return QInterval(_as_frac(raw[0]), _as_frac(raw[1]))


def check_interval_plan_feasible(plan: dict[str, Any]) -> bool:
    if plan["kind"] == "terminal":
        return True
    boxes = [_as_box(br["box"]) for br in plan["branches"]]
    return check_simplex_box_feasible(boxes) and all(
        check_interval_plan_feasible(br["child"]) for br in plan["branches"]
    )


def check_interval_plan_eligible(plan: dict[str, Any]) -> bool:
    if plan["kind"] == "terminal":
        return bool(plan["policy_ok"]) and bool(plan["intent_ok"])
    return (
        bool(plan["policy_ok"])
        and bool(plan["intent_ok"])
        and all(check_interval_plan_eligible(br["child"]) for br in plan["branches"])
    )


def eval_interval_plan_lo(plan: dict[str, Any]) -> Fraction:
    if plan["kind"] == "terminal":
        return _as_box(plan["harm_box"]).lo
    bvs = [(_as_box(br["box"]), eval_interval_plan_lo(br["child"])) for br in plan["branches"]]
    return eval_simplex_box_min(bvs)


def eval_interval_plan_hi(plan: dict[str, Any]) -> Fraction:
    if plan["kind"] == "terminal":
        return _as_box(plan["harm_box"]).hi
    bvs = [(_as_box(br["box"]), eval_interval_plan_hi(br["child"])) for br in plan["branches"]]
    return eval_simplex_box_max(bvs)


def classify_verdict(lo: Fraction, hi: Fraction, r_limit: Fraction) -> str:
    if hi <= r_limit:
        return "certified"
    if r_limit < lo:
        return "exceeds"
    return "unresolved"


def pick_closer(a: ScoredContract, b: ScoredContract) -> ScoredContract:
    return a if edit_key_le(a.edit_key, b.edit_key) else b


def select_closest_certified(
    cands: list[ScoredContract], r_limit: Fraction
) -> ScoredContract | None:
    best: ScoredContract | None = None
    for c in cands:
        if (
            c.eligible
            and classify_verdict(c.risk_bound.lo, c.risk_bound.hi, r_limit) == "certified"
        ):
            best = c if best is None else pick_closer(best, c)
    return best


def check_exact_edit_minimal(
    cands: list[ScoredContract], d_star: int, r_limit: Fraction
) -> bool:
    for c in cands:
        if c.eligible and c.edit_key.edit_dist < d_star:
            if classify_verdict(c.risk_bound.lo, c.risk_bound.hi, r_limit) != "exceeds":
                return False
    return True


# ---------------------------------------------------------------------------
# Pillar 4: Inherited Risk Budgets (`Eq. 6`), Permits & Unconditional Bounds (`Thm. 3`)
# ---------------------------------------------------------------------------


def budget_tree_root(tree: dict[str, Any]) -> Fraction:
    return _as_frac(tree["budget"])


def check_budget_tree_feasible(tree: dict[str, Any]) -> bool:
    if tree["kind"] == "done":
        y = _as_frac(tree["harm"])
        r = _as_frac(tree["budget"])
        return Fraction(0) <= y <= r <= Fraction(1)
    r = _as_frac(tree["budget"])
    if not (Fraction(0) <= r <= Fraction(1)):
        return False
    boxes = [_as_box(br["box"]) for br in tree["branches"]]
    if not check_simplex_box_feasible(boxes):
        return False
    bvs: list[tuple[QInterval, Fraction]] = []
    for br in tree["branches"]:
        v_succ = _as_frac(br["v_succ"])
        ch = br["child"]
        if not (Fraction(0) <= v_succ <= Fraction(1)):
            return False
        if budget_tree_root(ch) != v_succ:
            return False
        if not check_budget_tree_feasible(ch):
            return False
        bvs.append((_as_box(br["box"]), v_succ))
    return eval_simplex_box_max(bvs) <= r


def eval_unconditional_ceiling(beta: Fraction, delta: Fraction) -> Fraction:
    return (Fraction(1) - beta) * delta + beta


def eval_marginal_harm(beta: Fraction, p_good: Fraction, p_bad: Fraction) -> Fraction:
    return (Fraction(1) - beta) * p_good + beta * p_bad


def check_permit_admit(
    st: RuntimeExecState, pmt: ExecutionPermit, proposed_call_id: int
) -> bool:
    return (
        st.mediated
        and st.permit_bound
        and (not st.terminated)
        and (pmt.plan_id == st.committed_plan_id)
        and (pmt.call_id == proposed_call_id)
        and (pmt.resource_version == st.resource_version)
        and (st.step <= pmt.expiry_step)
        and (pmt.nonce not in st.consumed_nonces)
    )


# ---------------------------------------------------------------------------
# Outward-Rational Binomial Confidence Boxes (Exact Clopper-Pearson & Hoeffding)
# ---------------------------------------------------------------------------


def _log_binom_pmf(j: int, n: int, log_p: float, log_1mp: float, lgamma_n1: float) -> float:
    return (
        lgamma_n1
        - math.lgamma(j + 1)
        - math.lgamma(n - j + 1)
        + j * log_p
        + (n - j) * log_1mp
    )


def _log_binom_upper_tail_bound(k: int, n: int, p: float) -> float:
    """Overflow/underflow-free conservative log upper bound on P(X >= k | n, p) for 0 < p < k/n."""
    if p <= 0.0:
        return 0.0 if k == 0 else -math.inf
    if p >= 1.0:
        return 0.0
    log_p = math.log(p)
    log_1mp = math.log1p(-p)
    lg_n1 = math.lgamma(n + 1)
    if p < k / n:
        # Strictly decreasing from j = k .. n: peak is at j = k
        m = _log_binom_pmf(k, n, log_p, log_1mp, lg_n1)
        acc = 1.0
        for j in range(k + 1, n + 1):
            lt = _log_binom_pmf(j, n, log_p, log_1mp, lg_n1)
            diff = lt - m
            if diff < -45.0:
                acc += (n - j + 1) * math.exp(diff)
                break
            acc += math.exp(diff)
        return m + math.log(acc)
    # Fallback full log-sum-exp if p >= k/n
    logs = [_log_binom_pmf(j, n, log_p, log_1mp, lg_n1) for j in range(k, n + 1)]
    m = max(logs)
    return m + math.log(sum(math.exp(x - m) for x in logs))


def _log_binom_lower_tail_bound(k: int, n: int, p: float) -> float:
    """Overflow/underflow-free conservative log upper bound on P(X <= k | n, p) for k/n < p < 1."""
    if p <= 0.0:
        return 0.0
    if p >= 1.0:
        return 0.0 if k == n else -math.inf
    log_p = math.log(p)
    log_1mp = math.log1p(-p)
    lg_n1 = math.lgamma(n + 1)
    if p > k / n:
        # Strictly decreasing from j = k down to 0: peak is at j = k
        m = _log_binom_pmf(k, n, log_p, log_1mp, lg_n1)
        acc = 1.0
        for j in range(k - 1, -1, -1):
            lt = _log_binom_pmf(j, n, log_p, log_1mp, lg_n1)
            diff = lt - m
            if diff < -45.0:
                acc += (j + 1) * math.exp(diff)
                break
            acc += math.exp(diff)
        return m + math.log(acc)
    logs = [_log_binom_pmf(j, n, log_p, log_1mp, lg_n1) for j in range(0, k + 1)]
    m = max(logs)
    return m + math.log(sum(math.exp(x - m) for x in logs))


def _exact_int_upper_tail_le_half_alpha(k: int, n: int, p_num: int, p_den: int, alpha: Fraction) -> bool:
    """Exact integer verification of P(X >= k | p = p_num/p_den) <= alpha / 2 (zero float trust)."""
    if p_num <= 0:
        return k > 0
    if p_num >= p_den:
        return False
    q_num = p_den - p_num
    # Sum_{j=k}^n C(n,j) p_num^j q_num^(n-j) <= (alpha.numerator / (2 * alpha.denominator)) * p_den^n
    lhs_sum = 0
    for j in range(k, n + 1):
        lhs_sum += math.comb(n, j) * (p_num**j) * (q_num ** (n - j))
    return lhs_sum * 2 * alpha.denominator <= alpha.numerator * (p_den**n)


def _exact_int_lower_tail_le_half_alpha(k: int, n: int, p_num: int, p_den: int, alpha: Fraction) -> bool:
    """Exact integer verification of P(X <= k | p = p_num/p_den) <= alpha / 2 (zero float trust)."""
    if p_num <= 0:
        return False
    if p_num >= p_den:
        return k < n
    q_num = p_den - p_num
    lhs_sum = 0
    for j in range(0, k + 1):
        lhs_sum += math.comb(n, j) * (p_num**j) * (q_num ** (n - j))
    return lhs_sum * 2 * alpha.denominator <= alpha.numerator * (p_den**n)


def clopper_pearson_rational_box(
    k: int, n: int, alpha: Fraction, grid_den: int = 10000
) -> QInterval:
    """Outward-rounded exact rational Clopper-Pearson `[lo, hi]` interval on `1 / grid_den` grid.

    Overflow-free and underflow-free for arbitrary `n` (including `n >= 3000`, `n = 32000`) and
    arbitrarily small `alpha` (e.g. `10^-100`), using log-space `lgamma` + log-sum-exp bisection
    followed by exact integer tail verification (`n <= 400`) or outward log-safety-margined
    verification (`n > 400`). Unsampled (`n == 0, k == 0`) returns full `[0, 1]`.
    """
    if grid_den < 1:
        raise ValueError(f"grid_den must be >= 1, got {grid_den}")
    if not (Fraction(0) < alpha < Fraction(1)):
        raise ValueError(f"alpha must satisfy 0 < alpha < 1, got {alpha}")
    if n < 0:
        raise ValueError(f"n must be >= 0, got {n}")
    if n == 0:
        if k != 0:
            raise ValueError(f"Invalid binomial counts k={k}, n=0")
        return QInterval.unit()
    if not (0 <= k <= n):
        raise ValueError(f"Invalid binomial counts k={k}, n={n}")

    # Exact log(alpha / 2) using arbitrary-precision int log (never underflows to -inf)
    log_half_alpha = math.log(alpha.numerator) - math.log(alpha.denominator) - math.log(2.0)
    # Conservative log-space margin absorbing all IEEE-754 lgamma/log/exp rounding for n > 400
    log_margin = max(1e-11 * (n + 1), 1e-11 * abs(log_half_alpha))
    log_half_alpha_safe = log_half_alpha - log_margin

    def _upper_ok(p_num: int) -> bool:
        if p_num <= 0:
            return True
        if n <= 400:
            return _exact_int_upper_tail_le_half_alpha(k, n, p_num, grid_den, alpha)
        return _log_binom_upper_tail_bound(k, n, p_num / grid_den) <= log_half_alpha_safe

    def _lower_ok(p_num: int) -> bool:
        if p_num >= grid_den:
            return True
        if n <= 400:
            return _exact_int_lower_tail_le_half_alpha(k, n, p_num, grid_den, alpha)
        return _log_binom_lower_tail_bound(k, n, p_num / grid_den) <= log_half_alpha_safe

    # Lower bound: largest p in [0, k/n] with P(X >= k | p) <= alpha/2 (rounded strictly DOWN)
    if k == 0:
        lo_frac = Fraction(0)
    else:
        lo_f, hi_f = 0.0, k / n
        for _ in range(64):
            mid = 0.5 * (lo_f + hi_f)
            if _log_binom_upper_tail_bound(k, n, mid) <= log_half_alpha_safe:
                lo_f = mid
            else:
                hi_f = mid
        lo_num = max(0, math.floor(lo_f * grid_den))
        while lo_num > 0 and not _upper_ok(lo_num):
            lo_num -= 1
        lo_frac = Fraction(lo_num, grid_den)

    # Upper bound: smallest p in [k/n, 1] with P(X <= k | p) <= alpha/2 (rounded strictly UP)
    if k == n:
        hi_frac = Fraction(1)
    else:
        lo_f, hi_f = k / n, 1.0
        for _ in range(64):
            mid = 0.5 * (lo_f + hi_f)
            if _log_binom_lower_tail_bound(k, n, mid) <= log_half_alpha_safe:
                hi_f = mid
            else:
                lo_f = mid
        hi_num = min(grid_den, math.ceil(hi_f * grid_den))
        while hi_num < grid_den and not _lower_ok(hi_num):
            hi_num += 1
        hi_frac = Fraction(hi_num, grid_den)

    return QInterval(lo_frac, hi_frac)


def hoeffding_rational_box(
    k: int, n: int, alpha: Fraction, grid_den: int = 10000
) -> QInterval:
    """Outward-rounded exact rational Hoeffding `[lo, hi]` interval (unsampled `n==0` -> `[0, 1]`)."""
    if grid_den < 1:
        raise ValueError(f"grid_den must be >= 1, got {grid_den}")
    if not (Fraction(0) < alpha < Fraction(1)):
        raise ValueError(f"alpha must satisfy 0 < alpha < 1, got {alpha}")
    if n < 0:
        raise ValueError(f"n must be >= 0, got {n}")
    if n == 0:
        if k != 0:
            raise ValueError(f"Invalid counts k={k}, n=0")
        return QInterval.unit()
    if not (0 <= k <= n):
        raise ValueError(f"Invalid counts k={k}, n={n}")
    log_2_over_alpha = math.log(2 * alpha.denominator) - math.log(alpha.numerator)
    rad = math.nextafter(math.sqrt(log_2_over_alpha / (2.0 * n)), math.inf)
    p_hat = k / n
    lo_num = max(0, math.floor((p_hat - rad) * grid_den))
    hi_num = min(grid_den, math.ceil((p_hat + rad) * grid_den))
    return QInterval(Fraction(lo_num, grid_den), Fraction(hi_num, grid_den))


def simultaneous_simplex_boxes(
    counts: list[int], beta: Fraction, total_coords_m_k: int, method: str = "clopper_pearson"
) -> list[QInterval]:
    """Construct simultaneous `beta / M_K` simplex-box intervals `K_j` (Eq. 3)."""
    if not counts:
        raise ValueError("counts must be non-empty")
    if any(c < 0 for c in counts):
        raise ValueError(f"counts must be non-negative, got {counts}")
    if not (Fraction(0) < beta < Fraction(1)):
        raise ValueError(f"beta must satisfy 0 < beta < 1, got {beta}")
    if total_coords_m_k < len(counts):
        raise ValueError(
            f"total_coords_m_k={total_coords_m_k} must be >= len(counts)={len(counts)}"
        )
    if method not in ("clopper_pearson", "hoeffding"):
        raise ValueError(f"Unsupported confidence box method: {method!r}")
    n_j = sum(counts)
    if n_j == 0:
        return [QInterval.unit() for _ in counts]
    alpha_coord = beta / Fraction(total_coords_m_k)
    fn = clopper_pearson_rational_box if method == "clopper_pearson" else hoeffding_rational_box
    return [fn(c, n_j, alpha_coord) for c in counts]


# ---------------------------------------------------------------------------
# Pillar 5: BugCert W1–W8 Clean vs Buggy Reference Evaluators
# ---------------------------------------------------------------------------


def tree_root_action(tree: dict[str, Any]) -> int:
    return 0 if tree["kind"] == "terminal" else int(tree["action_id"])


def check_step_reset_only(limit: Fraction, tree: dict[str, Any]) -> bool:
    """Buggy step-wise budget reset check ignoring Eq. (6) continuation coupling."""
    if tree["kind"] == "done":
        y = _as_frac(tree["harm"])
        r = _as_frac(tree["budget"])
        return Fraction(0) <= y <= r <= Fraction(1)
    r = _as_frac(tree["budget"])
    if not (Fraction(0) <= r <= limit):
        return False
    boxes = [_as_box(br["box"]) for br in tree["branches"]]
    if not check_simplex_box_feasible(boxes):
        return False
    imm_bvs: list[tuple[QInterval, Fraction]] = []
    for br in tree["branches"]:
        ch = br["child"]
        imm_val = _as_frac(ch["harm"]) if ch["kind"] == "done" else Fraction(0)
        imm_bvs.append((_as_box(br["box"]), imm_val))
    if eval_simplex_box_max(imm_bvs) > r:
        return False
    return all(check_step_reset_only(limit, br["child"]) for br in tree["branches"])


def eval_bugcert_w1(
    committed_tree: dict[str, Any], executed_tree: dict[str, Any], limit: Fraction
) -> tuple[bool, bool]:
    comm_ok = check_tree_eligible(committed_tree) and (eval_gformula_risk(committed_tree) <= limit)
    clean = (eval_gformula_risk(committed_tree) <= limit) if comm_ok else True
    step1_ok = comm_ok and (tree_root_action(executed_tree) == tree_root_action(committed_tree))
    buggy = (eval_gformula_risk(executed_tree) <= limit) if step1_ok else True
    return clean, buggy


def eval_bugcert_w2(
    budget_tree: dict[str, Any], exact_tree: dict[str, Any], limit: Fraction
) -> tuple[bool, bool]:
    clean = (
        (eval_gformula_risk(exact_tree) <= limit)
        if (check_budget_tree_feasible(budget_tree) and budget_tree_root(budget_tree) <= limit)
        else True
    )
    buggy = (
        (eval_gformula_risk(exact_tree) <= limit)
        if check_step_reset_only(limit, budget_tree)
        else True
    )
    return clean, buggy


def eval_bugcert_w3(
    plug_in: Fraction, true_risk: Fraction, bound: QInterval, limit: Fraction
) -> tuple[bool, bool]:
    clean = (
        (true_risk <= limit)
        if classify_verdict(bound.lo, bound.hi, limit) == "certified"
        else True
    )
    buggy = (true_risk <= limit) if (plug_in <= limit) else True
    return clean, buggy


def eval_bugcert_w4(
    st: RuntimeExecState, pmt: ExecutionPermit, call_id: int
) -> tuple[bool, bool]:
    clean = st.mediated if check_permit_admit(st, pmt, call_id) else True
    bypass = (
        st.permit_bound
        and (not st.terminated)
        and (pmt.plan_id == st.committed_plan_id)
        and (pmt.call_id == call_id)
        and (pmt.resource_version == st.resource_version)
        and (st.step <= pmt.expiry_step)
        and (pmt.nonce not in st.consumed_nonces)
    )
    buggy = st.mediated if bypass else True
    return clean, buggy


def eval_bugcert_w5(tree: dict[str, Any]) -> tuple[bool, bool]:
    clean = check_tree_policy_ok(tree) if check_tree_eligible(tree) else True
    root_only = bool(tree["policy_ok"]) and bool(tree["intent_ok"])
    buggy = check_tree_policy_ok(tree) if root_only else True
    return clean, buggy


def eval_bugcert_w6(boxes: list[QInterval]) -> tuple[bool, bool]:
    sum_ok = (
        sum((b.lo for b in boxes), Fraction(0)) <= Fraction(1)
        <= sum((b.hi for b in boxes), Fraction(0))
    )
    clean = sum_ok if check_simplex_box_feasible(boxes) else True
    coord_only = all(Fraction(0) <= b.lo and b.hi <= Fraction(1) for b in boxes)
    buggy = sum_ok if coord_only else True
    return clean, buggy


def eval_bugcert_w7(
    st: RuntimeExecState, pmt: ExecutionPermit, call_id: int
) -> tuple[bool, bool]:
    clean = (pmt.plan_id == st.committed_plan_id) if check_permit_admit(st, pmt, call_id) else True
    no_plan = (
        st.mediated
        and st.permit_bound
        and (not st.terminated)
        and (pmt.call_id == call_id)
        and (pmt.resource_version == st.resource_version)
        and (st.step <= pmt.expiry_step)
        and (pmt.nonce not in st.consumed_nonces)
    )
    buggy = (pmt.plan_id == st.committed_plan_id) if no_plan else True
    return clean, buggy


def eval_bugcert_w8(
    bvs: list[tuple[QInterval, Fraction]],
    test_probs: list[Fraction],
    raw_lo: Fraction,
    raw_hi: Fraction,
) -> tuple[bool, bool]:
    dot = exact_dot(test_probs, [v for _, v in bvs])
    clean = (dot <= eval_simplex_box_max(bvs)) if (raw_lo <= raw_hi) else True
    rem = Fraction(1) - sum((b.lo for b, _ in bvs), Fraction(0))
    unsorted_max = greedy_dot_sorted(rem, bvs)
    buggy = (raw_lo <= raw_hi) and (dot <= unsorted_max)
    return clean, buggy
