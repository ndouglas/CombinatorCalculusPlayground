# Stage 434: Symbolic Certificates — Implementation Plan

Plan: `docs/superpowers/plans/2026-12-02-symbolic-certificates.md`; design: `docs/superpowers/specs/2026-12-02-symbolic-certificates-design.md`.

## Stage 1: Certificate probe
**Goal**: `probes/stage434_certs.py` — symbolic rounds, slots, six-rule mismatch certificates per `d` (slot chosen per `d`), term table with verified prefixes, Lean emitters.
**Success Criteria**: 39 of 40 `y` certified (the `q = 2` `y` fails); per-`d` slot choice reproduced (`d = 3` at `s = 1` for `S (S (S S S)) S (S S)`); 1,097 of 1,101 terms kept, the dropped ones listed in `probes/stage434_certs.out`.
**Tests**: `probes/test_stage434_certs.py` (10 tests).
**Status**: Complete

## Stage 2: Symbolic terms
**Goal**: `Universality/Symbolic.lean` — `STerm`, `subst`, `sHeadStep?`, the substitution lemma.
**Success Criteria**: `sHeadStepsN_sound`, `subst_sapps`, `subst_srename` proved and pinned; `lake build` clean.
**Tests**: `lake build`; `#print axioms` pins in `Audit.lean`.
**Status**: Not Started

## Stage 3: hslot / mismatch generalisation
**Goal**: `Layer2Round.hslot` a head reduction; `Layer2Slots.mismatch` chooses its slot per `d`; generic proofs and hand instances adapted.
**Success Criteria**: `lake build` clean, pins unchanged.
**Tests**: `lake build`; `Audit.lean`.
**Status**: Not Started

## Stage 4: Certificate checker + soundness
**Goal**: `Universality/Certificates.lean` — `sKind`, `Cert`, `wAlts`, `checkCert`, `σc`, `checkCert_sound`.
**Success Criteria**: `checkCert_sound`, `not_joinable_hnf_arity`, `joinable_hnf_args` proved and pinned.
**Tests**: `lake build`; `Audit.lean`.
**Status**: Not Started

## Stage 5: y-instances
**Goal**: `Universality/Sawtooth2Y.lean` (generated) — `Layer2Round`/`Layer2Slots` for the 39 certified `y` by `decide`.
**Success Criteria**: builds within budget; cross-checks against `holdY`/`compY`; pins.
**Tests**: `lake build` (timed).
**Status**: Not Started

## Stage 6: Per-term theorems
**Goal**: `Universality/Sawtooth2Terms/RowNN.lean` (generated) and the summary `rows12_16_no_recurrence`.
**Success Criteria**: every certified, verified term instantiated; build within budget; pins; Python suite green.
**Tests**: `lake build`; `python3 -m pytest probes/ -q`.
**Status**: Not Started

## Stage 7: Write-up
**Goal**: notes §27, `CONJECTURES.md`, `STATUS.md`, `LAB_NOTEBOOK.md`, design status line; delete this file.
**Success Criteria**: documents agree with the built code.
**Tests**: review.
**Status**: Not Started
