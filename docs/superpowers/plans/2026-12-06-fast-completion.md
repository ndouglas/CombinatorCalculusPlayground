# Stage 454: fast completion + two-lane census — Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Semantics-preserving speedups of the certificate machinery, then the open engine rows re-run with both lanes.

**Architecture:** speed fixes + differential tests (Task 1); two-lane census on lefford (Task 2); write-up (Task 3).

**Tech Stack:** Python 3 probes; lefford for the census.

**Spec:** `docs/superpowers/specs/2026-12-06-fast-completion-design.md`

## Global Constraints

- Every `separated` verdict carries a certificate accepted by `stage447_sep.check` on the exact pair.
- Pre-454 algorithms kept as `*_ref`; fast versions proven equal by differential tests; all existing tests unchanged and green.
- Local single-process, memguarded; each test < 1.5 GB, < 60 s. Lefford `~/ccp/s454/`, ≤ 32 workers via `poolguard.Pool`, nothing left running. Commit explicit paths only, never `__pycache__`.

## Review Focus

1. Fast `check` accepting a cert `check_ref` rejects (soundness) — Task 1 differential test on tampered certs (several tamper kinds: transition target, reach pair removed, steps edited).
2. Fast completion building a different automaton (states/transitions/reach) — Task 1 equality test on ≥ 50 rows across y classes.
3. Early-exit reach used where the full reach is needed for the certificate — Task 1 test: cert built after early exit equals the full-reach cert.
4. Census double counting across lanes/stages — Task 2 summariser test.
5. Claims beyond measured rows — Task 2 lists still-open rows and the neither-lane y.

---

### Task 1: Speed fixes + differential tests
**Files:** Modify `probes/stage447_sep.py`; create `probes/test_stage454_fast.py`. Reference implementation from R21 scratch `probes/prototypes/stage454/fastc.py` (copy, don't import).
- [ ] Failing differential tests (equality on ≥ 50 rows/certs from committed records: stage447/449/450/452/453 cert files or regenerated small pairs; tampered certs: both checks False).
- [ ] Implement; keep `_ref` versions; timing note (y00 (4,2) before/after) in the report; existing test files green; commit.

### Task 2: Two-lane census (lefford)
**Files:** Create `probes/stage454_census.py`, `probes/test_stage454_census.py`, `probes/stage454_census.out`, `probes/prototypes/stage454/census.jsonl.gz`.
- [ ] Open rows = 2,772 minus rows separated in 452 or 453 records. Lane A: (0,K) fast lane on rows of y it already reaches. Lane B: period rung with the fixes per spec Goal 2 schedule. Per-row wall-clock guard recording `timeout`.
- [ ] `.out`: union totals (452 ∪ 453 ∪ 454), per lane, per y; still-open rows; neither-lane y; run parameters; checked-cert count. Commit; lefford idle.

### Task 3: Write-up
**Files:** notes §47, CONJECTURES, STATUS, LAB_NOTEBOOK, `probes/prototypes/stage454/README.md`.
- [ ] Numbers match the `.out`; labels [checked]/[measured]/[conjecture]; commit.
