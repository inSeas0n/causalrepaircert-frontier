# Blind Deep Review Audit Report — `CausalRepairCert` (`v1.0.0`, `arXiv:2612.00565`)

**Repository:** `causalrepaircert-frontier` (`#96 CausalRepairCert-Frontier`, `v1.0.0`)  
**Reviewer Mode:** Independent read-only Blind Deep Review (`research` subagent, `0 B` GPU)  
**Final Verdict:** **`PASS`** (Round 2: `0` Critical · `0` High · `0` Medium · `0` Regressions)

---

## 1. Round-1 Audit Summary (`FAIL_REMEDIATION_REQUIRED`)

Round 1 independently inspected the baseline repository (`109` theorems, `56` Challenge pins, `144/144` parity, `6/6` `trust_audit` self-tests) and raised **15 actionable findings** (1 Critical, 7 High, 4 Medium, 3 Low):

| ID | Severity | Summary | Remediation Applied | Round-2 Status |
| :--- | :---: | :--- | :--- | :---: |
| **CRITICAL-1** | Critical | `clopper_pearson_rational_box` overflowed float64 at `n >= 1029` and risked underflow at tiny `alpha`. | Rewritten in log-space (`math.lgamma` + monotonic log-sum-exp, arbitrary-precision `math.log(num) - math.log(den)`), zero-float exact integer verification for `n <= 400`, conservative outward log safety margin for `n > 400`, `math.nextafter` in `hoeffding_rational_box`; verified at `n = 3000`, `n = 32000`, `alpha = 10^-100`, `10^-400`. | **CLOSED** |
| **HIGH-1** | High | Committed-contract special case `v = V^c_{s+1}` not formally compiled into `BudgetTree`. | Added `intervalPlanToBudgetTree`, `checkIntervalPlanUnitHarms`, `budgetTreeRoot_intervalPlanToBudgetTree`, `thm3_committed_contract_budget_feasible`, and `thm3_committed_contract_omega_bridge`; wired into `causalrepair_four_pillar_crown` & `Challenge.lean`. | **CLOSED** |
| **HIGH-2** | High | Tier-1 `InheritedBudgetStepSpec` in `SecuritySpec.lean` lacked a proof bridge. | Proved `eq6_inherited_budget_step_spec_bridge` bridging `.replan r bs` to `InheritedBudgetStepSpec` (`0` orphaned definitions in `SecuritySpec.lean`). | **CLOSED** |
| **HIGH-3** | High | `runtimeStep` / `RuntimeSafetyInv` asserted post-state risk bounds verbatim without coupling to `checkPermitAdmit` or `BudgetTree` transitions. | Rewrote `runtimeStep` to require `checkPermitAdmit s pmt callId = true` + replay-nonce consumption + branch transition on `activeBudget`/`activeExact`, deriving post-state risk soundness inductively via `thm3_inherited_budget_episode_sound` and preserving `committedPlanId = initPlanId`. | **CLOSED** |
| **HIGH-4** | High | `F6_bugcert_w1_w8` golden vectors omitted structured inputs; `verify_parity.py` used a hardcoded witness table. | Serialized complete structured `"input"` payloads for all `24/24` `F6` rows in `lean/EmitGoldenVectors.lean`; deleted hardcoded lookup table in `python/verify_parity.py` to deserialize `v["input"]` directly. | **CLOSED** |
| **HIGH-5** | High | `select_closest_certified` tie-break (`pick_closer(c, best)`) selected last instead of Lean's first candidate on equal `EditKey`. | Fixed to `pick_closer(best, c)` in `python/causal_repair_cert.py`; added `F3_4` equal-`EditKey` tie vector (`[(30,2,1),(31,2,1)] -> 30`) and pytest regression test. | **CLOSED** |
| **HIGH-6** | High | `W1` & `W2` `BugCert` disproofs operated on flat rational inputs instead of structured `ContractTree` / `BudgetTree` witnesses. | Rewrote `W1` over shared-prefix 2-step `ContractTree` pair (`0.022 <= 0.07` vs `0.256 > 0.07`) and `W2` over real 2-step `BudgetTree` (`1 - 0.93^2 = 1351/10000 > 0.07`, admitted by `checkStepResetOnly` vs rejected by Eq. 6 `checkBudgetTreeFeasible`). | **CLOSED** |
| **HIGH-7** | High | `scripts/trust_audit.py` missed Lean (`axiom`/`unsafe`/`opaque`/`partial`/`extern`/`csimp`) and Python AST (`importlib`/`pickle`/`marshal`/`ctypes`/`compile`/bare aliases/`getattr`/`shell=1`) bypasses. | Expanded `LEAN_HOLE_RE` and Python AST alias/module/builtin/getattr/`shell=` auditing + `20/20` hard-negative self-tests while preserving `0`-LOC delta vs `rc trust-audit boundary`. | **CLOSED** |
| **MEDIUM-1** | Medium | Missing validation guards on invalid `alpha`, `grid_den`, negative `counts`, `total_coords_m_k`, `method`, and infeasible `eval_simplex_box_interval`. | Added strict `ValueError` validation guards and unit tests across all functions. | **CLOSED** |
| **MEDIUM-2** | Medium | Missing replay-nonce & `permitBound` checks in `checkPermitAdmit`; Assumption 1 & deterministic-continuation scope needed explicit boundaries in `docs/REPORT.md`. | Added `ExecutionPermit.nonce`, `RuntimeExecState.consumedNonces`, `permitBound` + nonce replay checks (Lean, Python, F5 vectors, pytest) and expanded `docs/REPORT.md` Section 4. | **CLOSED** |
| **MEDIUM-3** | Medium | `verify_all.py` did not recompute `comparator_hash`, check exact `file_sha256` keyset, or verify `SHA256SUMS.txt`. | Added recomputed `comparator_hash`, exact `collect_file_sha256` keyset equality, and full `SHA256SUMS.txt` verification in `scripts/verify_all.py`. | **CLOSED** |
| **MEDIUM-4** | Medium | Channel-1 telemetry anchor counts were not consumed by any scenario; missing `sqlite3.Error`/`OSError` fallback. | Added `S5_connectome_ev_telemetry_anchor` consuming empirical RO EV counts directly into Clopper–Pearson interval evaluation + targeted `(sqlite3.Error, OSError)` fallback. | **CLOSED** |
| **LOW-1** | Low | `formalization.yaml` truncated paper authors to first 6 of 19. | Listed all 19 verified authors of `arXiv:2612.00565` in `formalization.yaml`. | **CLOSED** |
| **LOW-2** | Low | `W4` `obsSys` used `Bool` instead of `RuntimeExecState`; `W8` lacked explicit inverted-interval refusal theorem. | Lifted `W4` `obsSys` onto `RuntimeExecState`; added `witnessW8Inverted` and `bug_w8_inverted_interval_refused` (pinned in `Challenge.lean` & `F6_23`). | **CLOSED** |
| **LOW-3** | Low | Missing primal minimum attainment (`eq4_simplex_box_min_attained`); CI vs local SQLite reproducibility note. | Proved & pinned `eq4_simplex_box_min_attained` (`[propext]`); documented local RO SQLite vs CI `--force-fixture` reproducibility in `docs/REPORT.md`. | **CLOSED** |

---

## 2. Round-2 Independent Verification Receipts (`0 B` GPU)

- **Pure-`Init` Lean `4.37.0`:** `59/59` Lake jobs PASS (`-DwarningAsError=true -Dwarn.sorry=true`, `0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`).
- **Exhaustive Axiom Audit (`lean/VerifyAxioms.lean`):** `115/115` audited project-owned public theorems (`35 []`, `80 [propext]`, `0` missing, `0` extra).
- **Palomar Mirror (`lean/Challenge.lean`):** `28` anonymous headline examples + `62` `#guard_msgs` axiom pins (`31 []`, `31 [propext]`).
- **Adversarial Controls:** `8/8` constructive `BugCert` disproofs (`W1–W8` + `bug_w8_inverted_interval_refused`) + `8/8` lowercase `lean/neg/neg_01..08.lean` genuine kernel refutations (`rc = 1`).
- **Exact Golden-Vector Parity (`python/verify_parity.py --strict`):** `144/144` vectors (`600` scalar checks, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, full deserialized `F6` inputs, `emit_golden_vectors --stdout` bit-exact with disk).
- **Anti-Goodhart Dual-TCB & Governance:** Tier-1 `35 / 7,592 = 0.4610% <= 5.00%` ex-vendor (`4,806` vendored `ConstellationCoreSingle.lean` `v1.7.0` excluded; `12,398` full-repo LOC, `0.2823%`); **`0`-LOC delta** vs `rc trust-audit boundary` (`9,513` Lean, `2,885` Python); `20/20` hard-negative AST/Lean self-tests PASS; `rc trust-audit reuse-audit --require-core-pin --strict` = **`PIN_VERIFIED`** (`v1.7.0`, `49` canon refs across `7/13` pillars, `0` duplicates).
- **Channel-1 Read-Only Audit:** `PASS_CHANNEL1_CAUSAL_REPAIR_AUDIT`, `5/5` scenarios (incl. live RO EV anchor `S5`), `0` false certifications, `0` external writes, `0 B` GPU.
- **Static Quality & Tests:** `ruff check` (`0` errors), `ty check` (`0` diagnostics), `pytest` (`17/17` PASS), `SHA256SUMS.txt` verified, `0` BOM / `0` CRLF / `0` host paths / `0` banned strings.

**Round-2 Sign-Off:** **`PASS`** — Ready for local checkpoint commit and serial parent publish-gate verification.
