# Stage 453: the period rung — Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** A certificate-producing period rung (towers mod m) measured on all 2,772 engine rows, plus the finite-index theorem in the build.

**Architecture:** Lean finite index (Task 1); `stage453_period.py` + tests (Task 2); lefford census + hard y (Task 3); write-up (Task 4).

**Tech Stack:** Lean 4; Python 3 probes (lefford for the census).

**Spec:** `docs/superpowers/specs/2026-12-06-period-rung-design.md`

## Global Constraints

- Every `separated` verdict carries a certificate accepted by `stage447_sep.check` on the exact pair.
- Existing functions and committed outputs unchanged.
- Local single-process, memguarded; each test < 1.5 GB, < 60 s. Lefford `~/ccp/s453/`, ≤ 32 workers via `poolguard.Pool`, nothing left running. Commit explicit paths only, never `__pycache__`.
- Lean: axioms `[propext, Quot.sound]` only, Audit pin, no sorry/native_decide/Classical.

## Review Focus

1. A period `separated` whose certificate is not re-checked — Task 2 test (tampered certificate → not separated).
2. Convertible pair separated (unsound) — Task 2 test on Stage 451 convertible controls (never `separated`).
3. Residue-equal pair separated at that m — not unsound (certificates are checked) but contradicts R20; Task 3 reports every instance.
4. `Classical` sneaking into the Lean file through `decide`/`if` on Props — Task 1 `#print axioms` pin.
5. Census claims beyond measured rows — Task 3 lists undecided/capped rows explicitly.

---

### Task 1: Finite index in the build
**Files:** Create `CombinatorCalculusPlayground/Universality/FiniteIndex.lean` (from `probes/prototypes/stage453/FiniteIndex.lean`); add import to the root/aggregate module that builds Universality; Audit pin in `Audit.lean`.
- [ ] Remove `open Classical`: make `sig` use a `Bool` test that is computable (e.g. `decide` on a `DecidablePred` built from list membership over `Nat`) — the statement of `finite_index` unchanged.
- [ ] `lake build` clean; `#print axioms TreeAut.finite_index` = `[propext, Quot.sound]` (or fewer) pinned in Audit; commit.

### Task 2: The period rung
**Files:** Create `probes/stage453_period.py`, `probes/test_stage453_period.py`.
**Interfaces (produces):** `TAbs(K, thr, per)`; `period_separate(t, u, K, m, thr=1, caps=None) -> (verdict, info)` with verdict ∈ {'separated','merged','same','cap'} and info carrying `cert` (a `stage447_sep.Cert`) when separated, `states`; `PERIOD_LADDER = [(K, m) for K in (4,5,6) for m in (2,3,4,5)]`; `period_fast(t, u, ladder=PERIOD_LADDER, caps=None) -> dict(verdict, K, m, states, cert)`; a CLI `run(setname, out, start, count)` writing JSONL rows like Stage 452's census.
- [ ] Failing tests: y06 `1.1~0.1` separated at K=4, m=2 with a cert `check` accepts; y06 `3.3~1.3` (residues equal mod 2) not separated at (4,2) but separated at (4,3); tampered cert (one transition edited) → `check` False and `period_separate` never returns separated without `check`; 5 Stage 451 convertible controls never separated by `period_fast`; determinism (same states/verdict twice).
- [ ] Implement (promote `tabs.py`'s `TAbs`/`tcomplete`; no imports from `prototypes/`); local smoke on y06 n ≤ 5; commit.

### Task 3: Census (lefford) + hard y
**Files:** Create `probes/stage453_census.py`, `probes/stage453_census.out`, records `probes/prototypes/stage453/census.jsonl.gz`.
- [ ] Run `period_fast` on all 2,772 rows of `engine_ext.txt`; then hard y (y00, y14, y17 + any y with 0 separated) at K up to 8 with larger caps.
- [ ] `.out`: totals; per-y minimal K and m-profile; residue-law check (violations listed); comparison with `stage452_kcensus` (newly decided / still undecided rows listed); cap reasons. Every `separated` row's cert was `check`ed (count it). Commit; lefford idle.

### Task 4: Write-up
**Files:** notes (§46), CONJECTURES (R20-law registered only if supported; state scope), STATUS, LAB_NOTEBOOK, `probes/prototypes/stage453/README.md`; memory after merge.
- [ ] Statements match the `.out` exactly; labels [kernel]/[checked]/[measured]/[conjecture]; commit.
