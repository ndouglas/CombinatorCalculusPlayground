# Theorem S — sawtooth non-periodicity (Stage 431)

Detailed plan: `docs/superpowers/plans/2026-12-01-sawtooth-theorem.md`; design: `docs/superpowers/specs/2026-12-01-sawtooth-theorem-design.md`.

## Stage 1: Engine probe and reading search (plan Tasks 1–2)
**Goal**: Tested parametric dynamics of the `T₀` engine; the first-difference path for same-cycle items.
**Success Criteria**: `test_stage431_engine.py` (6 tests) and `test_stage431_reading.py` pass; `stage431_reading.out` has a `PATH-SUMMARY`.
**Tests**: as listed in the plan.
**Status**: Not Started

## Stage 2: Head normalisation and kind invariants (Tasks 3–4)
**Goal**: `Universality/HeadNorm.lean`: `headSteps_of_hnf`, `NoHnf.of_headInvariant`, `hnf2_of_joinable`, `NoHnf.of_joinable`, `not_joinable_of_noHnf_hnf2`, audit-pinned.
**Success Criteria**: `lake build` clean; pins `[propext, Quot.sound]`.
**Tests**: the pins.
**Status**: Not Started

## Stage 3: The engine in Lean (Tasks 5a–5c, 6)
**Goal**: `Universality/Sawtooth.lean`: towers, four transitions, explicit stream, `sawEng_noHnf`, `sawChain`, cycle indices; canonicity lemma.
**Success Criteria**: `lake build` clean; pins.
**Tests**: `decide`-checked prefix; pins.
**Status**: Not Started

## Stage 4: The counter reading (Task 7, written after Stage 1)
**Goal**: `sawItem_not_joinable`.
**Success Criteria**: pinned, no hypotheses.
**Tests**: pin.
**Status**: Not Started

## Stage 5: Assembly and write-up (Tasks 8–9)
**Goal**: `sawtooth_nonperiodic`, `sawtooth_no_recurrence`; notes §24, ledgers, memory.
**Success Criteria**: pins; ledgers updated; this file deleted.
**Tests**: pins, pytest green.
**Status**: Not Started
