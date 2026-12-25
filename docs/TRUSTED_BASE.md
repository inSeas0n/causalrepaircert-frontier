# CausalRepairCert Trusted Computing Base & Anti-Goodhart Dual-TCB Audit

**Date:** `2026-12-25` · **Version:** `1.0.0` · **Policy:** Anti-Goodhart Dual-TCB (`anti_goodhart_vendor_excluded = true`, Tier-1 ceiling `<= 5.00%` ex-vendor)

---

## 1. Five-Strata Disjoint LOC Partition (`artifacts/trust_boundary_report.json`)

To prevent Goodhart inflation of the Tier-1 specification denominator via large vendored libraries, `scripts/trust_audit.py` enforces the `<= 5.00%` human-audit ceiling strictly over **project-owned code** (`Strata 1–4 = 7,592 LOC`), while reporting the verbatim vendored proof canon (`Stratum 5 = 4,806 LOC`) transparently in the full-repository sum:

| Stratum | Scope | Files | Stripped Code LOC | Share of Project-Owned | Share of Full Repo |
| :---: | :--- | :---: | :---: | :---: | :---: |
| **1** | **Tier-1 Normative Spec** (`lean/CausalRepairCert/Spec/SecuritySpec.lean`) | 1 | **35** | **0.4610%** (`<= 5.00%`) | 0.2823% |
| **2** | **Tier-2 Executable Models** (`lean/CausalRepairCert/Spec/{P1..P4}.lean`) | 4 | **344** | 4.5311% | 2.7746% |
| **3** | **Disjoint Lean Proofs & Harnesses** (`Proofs/`, `BugInjection/`, `Core`, `Challenge`, `VerifyAxioms`, `EmitGoldenVectors`, `CausalRepairCert`) | 11 | **4,328** | 57.0074% | 34.9089% |
| **4** | **Safe Host Python** (`python/`, `scripts/`, `tests/`) | 9 | **2,885** | 38.0005% | 23.2699% |
| — | **Project-Owned Subtotal (`Strata 1–4`, Ex-Vendor Denominator)** | **25** | **7,592** | **100.0000%** | **61.2357%** |
| **5** | **Vendored Proof Canon** (`lean/Vendor/ConstellationCoreSingle.lean` `v1.7.0`) | 1 | **4,806** | *excluded* | 38.7643% |
| — | **Full Repository Total (`Strata 1–5`, excl. `lean/neg/`)** | **26** | **12,398** | — | **100.0000%** |

- **Transitive Tier-1 Import Closure:** `lean/CausalRepairCert/Spec/SecuritySpec.lean` imports **only** `Vendor.ConstellationCoreSingle` (zero imports from any Tier-2 module), so its transitive project-owned Tier-1 closure is identically **35 LOC** (`0.4610% <= 5.00%`).
- **Lean Holes & Forbidden Python AST Ops:** `0` `sorry`/`sorryAx`/`admit`/`native_decide`/`ofReduceBool`/`trustCompiler`/`implemented_by`/`axiom`/`unsafe`/`opaque`/`partial`/`extern`/`csimp`; `0` `eval`/`exec`/`compile`/`__import__` (calls or bare refs), `importlib`/`pickle`/`marshal`/`ctypes`, aliased `os.{system,popen,exec*,spawn*}`, dangerous `getattr`, or non-`False` `shell=` kwargs.
- **Hard-Negative Scanner Self-Tests (`scripts/trust_audit.py self-test`):** **20/20 PASS** (anti-Goodhart vendor exclusion, Lean lexer `--`/quote/prime traps, all 6 Lean trust-bypass keywords `axiom`/`unsafe`/`opaque`/`partial`/`@[extern]`/`@[csimp]`, benign `re.compile` acceptance, bare `eval` alias, `compile`, `importlib`, `pickle`/`marshal`, `ctypes`, aliased `os.system`, dangerous `getattr`, and `shell=1`/`shell=flag`).

---

## 2. Exact Per-File LOC Breakdown

| File | Stratum | Code LOC |
| :--- | :--- | :---: |
| `lean/CausalRepairCert/Spec/SecuritySpec.lean` | Stratum 1 (Tier-1 Spec) | 35 |
| `lean/CausalRepairCert/Spec/ContractEligibility.lean` | Stratum 2 (Tier-2 Model) | 70 |
| `lean/CausalRepairCert/Spec/SimplexBoxMDP.lean` | Stratum 2 (Tier-2 Model) | 47 |
| `lean/CausalRepairCert/Spec/SelectionValidity.lean` | Stratum 2 (Tier-2 Model) | 82 |
| `lean/CausalRepairCert/Spec/InheritedBudgets.lean` | Stratum 2 (Tier-2 Model) | 145 |
| `lean/CausalRepairCert.lean` | Stratum 3 (Disjoint Proofs) | 13 |
| `lean/CausalRepairCert/Core.lean` | Stratum 3 (Disjoint Proofs) | 378 |
| `lean/CausalRepairCert/Proofs/ContractEligibility.lean` | Stratum 3 (Disjoint Proofs) | 327 |
| `lean/CausalRepairCert/Proofs/SimplexBoxMDP.lean` | Stratum 3 (Disjoint Proofs) | 1,293 |
| `lean/CausalRepairCert/Proofs/SelectionValidity.lean` | Stratum 3 (Disjoint Proofs) | 357 |
| `lean/CausalRepairCert/Proofs/InheritedBudgets.lean` | Stratum 3 (Disjoint Proofs) | 557 |
| `lean/CausalRepairCert/BugInjection/RepairFailureDisproofs.lean` | Stratum 3 (Disjoint Proofs) | 266 |
| `lean/CausalRepairCert/Proofs/Compositional.lean` | Stratum 3 (Disjoint Proofs) | 71 |
| `lean/Challenge.lean` | Stratum 3 (Disjoint Proofs) | 239 |
| `lean/VerifyAxioms.lean` | Stratum 3 (Disjoint Proofs) | 116 |
| `lean/EmitGoldenVectors.lean` | Stratum 3 (Disjoint Proofs) | 711 |
| `python/__init__.py` | Stratum 4 (Safe Host Python) | 0 |
| `python/causal_repair_cert.py` | Stratum 4 (Safe Host Python) | 618 |
| `python/verify_parity.py` | Stratum 4 (Safe Host Python) | 308 |
| `scripts/build_comparator.py` | Stratum 4 (Safe Host Python) | 94 |
| `scripts/channel1_connectome_audit.py` | Stratum 4 (Safe Host Python) | 663 |
| `scripts/trust_audit.py` | Stratum 4 (Safe Host Python) | 461 |
| `scripts/verify_all.py` | Stratum 4 (Safe Host Python) | 302 |
| `tests/test_causal_repair_cert.py` | Stratum 4 (Safe Host Python) | 216 |
| `tests/test_red_team_and_governance.py` | Stratum 4 (Safe Host Python) | 223 |
| `lean/Vendor/ConstellationCoreSingle.lean` | Stratum 5 (Vendored Canon `v1.7.0`) | 4,806 |

---

## 3. Exact Reconciliation with `rc trust-audit boundary` & `reuse-audit`

- **`rc trust-audit boundary . --exclude-dir neg --pretty` (`artifacts/rc_trust_boundary_receipt.json`):**
  - Verdict: `PASS_BOUNDARY_WITHIN_BUDGET`, `beta_audit = 0.0%`, `sorry_count = 0`, `boundary_loc = 0`, `files_scanned = 26`.
  - **Lean LOC:** `rc` reports `9,513` machine-verified Lean LOC vs. `35 + 344 + 4,328 + 4,806 = 9,513` in `scripts/trust_audit.py` (**`0`-LOC delta**).
  - **Python LOC:** `rc` reports `2,885` safe-host Python LOC vs. `2,885` in `scripts/trust_audit.py` (**`0`-LOC delta**).
  - **Total LOC:** `rc` reports `12,398` vs. `12,398` (**`0`-LOC delta**).
- **`rc trust-audit reuse-audit --require-core-pin --strict` (`artifacts/rc_reuse_audit_receipt.json`):**
  - `pin_status = PIN_VERIFIED`, `version = 1.7.0` (Version DOI `10.5281/zenodo.25640207`, Concept DOI `10.5281/zenodo.25448872`), `sha256 = f1261bfb6b39d71161e673a1c447171d803416b15adb33073d1473a6ceac169b`, `total_canon_refs = 49` across **7/13 pillars** (`RatQ` 13, `RatInterval` 11, `CertComb` 9, `LinAlg` 7, `Protocol` 4, `WireJson` 3, `BugCert` 2), `duplicate_candidate_count = 0`, `error_count = 0`.
