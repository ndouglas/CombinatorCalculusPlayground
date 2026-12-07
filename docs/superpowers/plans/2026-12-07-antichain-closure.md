# Stage 458: exact antichain reach closure — Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** An exact, differential-tested antichain reach closure in `stage447_sep`, optional in the period rung.

**Architecture:** closure + tests + option (Task 1); write-up (Task 2).

**Tech Stack:** Python 3 probes.

**Spec:** `docs/superpowers/specs/2026-12-07-antichain-closure-design.md`

## Global Constraints

- Every `separated` verdict carries a certificate accepted by `stage447_sep.check` on the exact pair.
- Defaults and existing outputs unchanged; new closure opt-in.
- Local single-process, memguarded; each test < 1.5 GB, < 60 s. Commit explicit paths only, never `__pycache__` or `.pkl`.

## Review Focus

1. Antichain closure returning a set different from `common_pairs_ref` (soundness of certs) — differential tests, real + random.
2. Early-exit hit without a genuine common term — test: witness runs contain both targets.
3. Antichain pruning dropping a non-maximal set whose product is needed — random tests with nondeterministic rows.
4. Option leaking into defaults — test default path unchanged.
5. Memory blow-up on large antichains — cap with a clear exception (no silent wrong answer).

---

### Task 1: Antichain closure
**Files:** Modify `probes/stage447_sep.py`, `probes/stage453_period.py`; create `probes/test_stage458_antichain.py`. Reference: `probes/prototypes/stage458/anti.py`, `verify.py`, `rtest.py` (copy, don't import).
- [ ] Failing differential tests (spec Goal 1–2), then implement; run test_stage447*, 453*, 454* green; timing note (y06 hs, y00 TAbs (4,2) if feasible) in report; commit.

### Task 2: Write-up
**Files:** notes §51, LAB_NOTEBOOK, STATUS, `probes/prototypes/stage458/README.md`.
- [ ] Numbers match R25 and Task 1 report; labels; commit.
