<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# CausalRepairCert: Pure-Init Lean 4.37.0 Policy-Constrained Causal Repair for Tool-Using Agents (`arXiv:2612.00565`)

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="CausalRepairCert v1.0.0: Pure-Init Lean 4.37.0 Policy-Constrained Causal Repair for Tool-Using Agents (arXiv:2612.00565)" src="assets/hero-light.svg" width="900">
  </picture>
</p>

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![ConstellationCore v1.7.0](https://img.shields.io/badge/ConstellationCore-v1.7.0%20(7%2F13%20Pillars)-0D7A44)](https://doi.org/10.5281/zenodo.25640207)
[![Exact Parity](https://img.shields.io/badge/Golden%20Vectors-144%2F144%20(r%3D1.0)-7C3AED)](artifacts/golden_vectors.json)
[![BugCert](https://img.shields.io/badge/BugCert-8%2F8%20Disproofs%20%7C%208%2F8%20neg-EA4335)](lean/CausalRepairCert/BugInjection/RepairFailureDisproofs.lean)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-0.4610%25-C5221F)](docs/TRUSTED_BASE.md)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25642391.svg)](https://doi.org/10.5281/zenodo.25642391)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) formalization and stdlib-only exact rational Python verification suite for **Vikash Singh, Debargha Ganguly, Weicong Chen, Aman Goel, Yanyan Zhang, Mohsen Hariri et al. (`arXiv:2612.00565`, `2026-11-30`)**, *"Policy-Constrained Causal Repair for Tool-Using Agents"*.

Consumes verbatim vendored **[`ConstellationCore v1.7.0`](https://doi.org/10.5281/zenodo.25640207)** (Concept DOI [`10.5281/zenodo.25448872`](https://doi.org/10.5281/zenodo.25448872)) across **7/13 pillars** (`RatInterval` Pillar 13 flagship, `RatQ`, `Protocol`, `LinAlg`, `CertComb`, `WireJson`, `BugCert`; `49` canon refs, `0` duplicates). Proves **115 audited project-owned public theorems** (`35` zero-axiom `[]`, `80` `[propext]`) in Lean and pins **62 domain theorems** with **28 anonymous headline examples** in `lean/Challenge.lean`.

Refutes **8/8 constructive `BugCert` adversarial failure modes (`W1–W8`)** and **8/8 lowercase `lean/neg/` negative controls**, verifies **144/144 Lean-emitted exact rational golden vectors** (`600` scalar comparisons, `r = 1.0`, `0.0` drift, full serialized `W1–W8` inputs, including Figure 1's exact payment-timeout case `0.12 > 0.05` vs. `0.024 <= 0.05`), and executes a strictly read-only Channel-1 Connectome audit (`5` scenarios including live RO EV telemetry anchor, `0` external writes, `0 B` GPU).

---

## Five-Pillar Exact Formalization (`arXiv:2612.00565`)

| Pillar | Lean Module (`lean/CausalRepairCert/`) | Formalized Results | Axioms (`[]` / `[propext]`) |
| :---: | :--- | :--- | :---: |
| **P1** | `Spec/ContractEligibility.lean` + `Proofs/` | Multi-step finite decision-tree repair contracts `c = (b, g^c)`, branch-wise `PolicyOK` + `IntentOK` eligibility `E_t(h)` (Eq. 1), deterministic `EditKey` total order, longitudinal g-formula `[0, 1]` range & monotonicity (Thm. 1), and Figure 1 exact payment-timeout separation (`3/25 = 0.12` vs `3/125 = 0.024`). | `10 / 3` (13) |
| **P2** | `Spec/SimplexBoxMDP.lean` + `Proofs/` | Exact rational simplex-box sets `K_j = { p in Delta(S_j) : l_jk <= p_k <= u_jk }` (Eq. 3) over Pillar 13 `RatInterval.QInterval`, primal attainment (both `max` & `min`) and global optimality of greedy descending-value sorting for `max/min <K, v>` (Eq. 4) at arbitrary finite dimension `n`, value-interval & box-widening monotonicity (`RatInterval.subset`), and unsampled `[0, 1]` feasibility. | `0 / 11` (11) |
| **P3** | `Spec/SelectionValidity.lean` + `Proofs/` | Backward induction over simultaneous coverage event `Omega_D` proving selection-valid bounds `L_t(h,c) <= q_t(h,c) <= U_t(h,c)` across arbitrary data-dependent selectors (Thm. 2, `0%` false certification), three-way verdict (`certified`/`exceeds`/`unresolved`), Eq. (5) closest-certified selector, and exact Problem 1 edit-distance minimality (Prop. 1). | `0 / 9` (9) |
| **P4** | `Spec/InheritedBudgets.lean` + `Proofs/` | Runtime execution core over `ConstellationCore.Protocol` (`TransSys`, `inv_holds_all_reachable`, `EpochMono`, `epoch_no_rollback`) coupled to `checkPermitAdmit` (incl. replay-nonce rejection), committed-contract compilation (`intervalPlanToBudgetTree`, `v = V^c_{s+1}`), Tier-1 `InheritedBudgetStepSpec` bridge, recursively feasible inherited risk budgets (Eq. 6, Thm. 3) with rare-branch allowance `v(h') = 0.20 > r_s = 0.05`, and unconditional marginal risk bound `(1 - beta) * delta + beta` (`0.0975` at `beta = delta = 0.05`). | `7 / 6` (13) |
| **P5** | `BugInjection/RepairFailureDisproofs.lean` + `Proofs/Compositional.lean` | End-to-end 4-pillar compositional safety crown, Anti-Goodhart Dual-TCB dominance, `RatQ.mkNorm` & `WireJson` LF hygiene, `RuntimeExecState`-lifted `BugCert.obsSys` separation, and **8/8 constructive `BugCert` disproofs (`W1–W8`)** (shared-prefix `W1`, 2-step `BudgetTree` `W2`, inverted-interval `W8`). | `14 / 2` (16) |
| **Core** | `Core.lean` | Exact division-free `RatQ` ring/order algebra, `LinAlg.sumFinRatQ` & list-sum bridges, `RatInterval` scaling, and zero-axiom `List` map/indexing helpers (eliminating `Quot.sound` and `Classical.choice`). | `4 / 49` (53) |

---

## Verified Metrics (`0 B` GPU)

- **Lean 4.37.0 (`lake_dir = "lean"`):** `17` positive modules (`16` owned + `1` verbatim vendored `ConstellationCoreSingle.lean` `v1.7.0`, `59/59` Lake jobs, `0` warnings, `0 sorry`, `0` Mathlib).
- **Axiom Audit (`lean/VerifyAxioms.lean`):** `115` project-owned public theorems (`35 []`, `80 [propext]`, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 native_decide`).
- **Palomar Mirror (`lean/Challenge.lean`):** `28` anonymous headline `example`s + `62` `#guard_msgs` axiom pins (`31 []`, `31 [propext]`), hashed into `comparator.json` and `comparator/causalrepaircert.json`.
- **Adversarial Controls:** `8/8` constructive `BugCert` disproofs (`W1–W8`, plus `bug_w8_inverted_interval_refused`) + `8/8` lowercase `lean/neg/neg_01..08.lean` genuine kernel refutations (`rc = 1`).
- **Exact Golden Parity:** `144/144` Lean-emitted vectors (`600` scalar `Fraction`/bool comparisons across 6 balanced families with full deserialized `F6` inputs, `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`, `PASS_EXACT_PARITY`).
- **Anti-Goodhart Dual-TCB:** Tier-1 `SecuritySpec.lean` = `35 / 7,592` project-owned LOC (**`0.4610% <= 5.00%`** ex-vendor; `4,806` vendored canon excluded; `12,398` full-repo LOC, `0.2823%`; **`0`-LOC delta** vs. `rc trust-audit boundary` on both Lean `9,513` and Python `2,885`; `20/20` AST & Lean hard-negative self-tests).
- **Reuse Audit (`rc trust-audit reuse-audit --require-core-pin --strict`):** `PIN_VERIFIED` (`v1.7.0`, `49` canon refs across `7/13` pillars, `0` duplicate candidates, `0` errors).
- **Python Quality:** `0` `ruff` issues, `0` `ty` diagnostics, `17/17` `pytest` tests PASS, `0` third-party runtime dependencies.

---

## Quickstart Verification

```bash
# Run from the repository root (causalrepaircert-frontier/)
export CUDA_VISIBLE_DEVICES=-1 ELAN_NO_UPDATE=1 PYTHONUTF8=1 PYTHONDONTWRITEBYTECODE=1

# 1. Build Pure-Init Lean 4.37.0 proofs, axiom pins & golden vector emitter
(cd lean && lake build && lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean Challenge.lean)

# 2. Verify 144/144 Lean-to-Python exact rational golden parity
python -B python/verify_parity.py --strict

# 3. Run deterministic single-entry verifier (Lean + 8/8 neg + 144/144 parity + Dual-TCB + pins + Channel-1)
python -B scripts/verify_all.py --strict

# 4. Run Dual-TCB self-tests, linter, typechecker & pytest suite
python -B scripts/trust_audit.py boundary --repo . --self-test --pretty
ruff check --no-cache python/ scripts/ tests/
ty check python/ scripts/ tests/
pytest tests/ -v -p no:cacheprovider
```

---

## Attribution, Disclosure & License

Authored by **Jordan D. Endres** (`Independent Researcher`, Madison, WI; ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X); [`jordanendres.com`](https://jordanendres.com)) with AI assistance from Antigravity (`Gemini 4 Neon (XHigh)`). Independent personal research; not affiliated with, endorsed by, or sponsored by Vikash Singh, Debargha Ganguly, Weicong Chen, Aman Goel, Yanyan Zhang, Mohsen Hariri, their institutions, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.

- **Code:** [MIT License](LICENSE)
- **Data & Verification Receipts:** [CC0-1.0](LICENSE-DATA-CC0)
- **Documentation & Technical Report:** [CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0)
