# Security Policy

## Scope & Defensive-Only Verification Posture

`CausalRepairCert` is a defensive-only formal verification and cross-language parity repository certifying Policy-Constrained Causal Repair for tool-using agents (`arXiv:2612.00565`) in Pure-`Init` Lean `4.37.0` + `ConstellationCore v1.7.0` paired with a zero-dependency exact-rational Python reference engine.

- **Fail-closed safety certification:** Exact rational simplex-box interval-MDP enclosures and signed execution permit checks reject single-call approvals, step-wise budget resets, plug-in post-selection false certification, unmediated side-channel calls, branch-level policy violations, infeasible probability boxes, swapped plans, and unsorted/inverted intervals.
- **Read-only local telemetry audit:** `scripts/channel1_connectome_audit.py` operates strictly read-only (`?mode=ro` on a disposable snapshot + `PRAGMA query_only = ON`, `0` mutations to external state or SQLite stores, `0 B` GPU) and emits path-redacted receipts with a deterministic offline CI fallback fixture.
- **Zero external network calls:** All proofs, golden parity checks, red-team tests, and verification scripts run deterministically offline (`0` network mutations, `0` exploit payloads).

## Reporting a Security or Soundness Issue

For soundness defects, Dual-TCB scanner gaps, or reproducibility bugs in `CausalRepairCert` verification artifacts, please contact **Jordan D. Endres** (`jdendres93@gmail.com`).
