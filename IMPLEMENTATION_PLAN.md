# Stage 433: Theorem S' (2-leaf-layer sawtooth never recurs)

Engine `F(j, b, y) = T'_j c (T'_{b+1} c) y`, `c = S (S S) (S S)`, `T'_0 x = x`, `T'_{n+1} x = S S (T'_n x)`.
Two instances: hold-out `y = S (S (S (S S))) S` and companion `y = S S S (S (S S) (S S))`.

## Stage 1: Engine probe
**Goal**: Pin the engine dynamics, the round property of both `y`, and the kind table; print the Lean literals later stages copy.
**Success Criteria**: symbolic round of each `y` matches concrete blocks; 4-step engine round and 1-step reset hold; predicted stream equals the concrete stream; kind and reading sanity checks pass.
**Tests**: `probes/test_stage433_engine2.py` (11 tests); output in `probes/stage433_engine2.out`.
**Status**: Complete

## Stage 2: Generic engine in Lean + HeadNorm lemmas
**Goal**: Define `F`, `W`, the tower and the engine round/reset as Lean head-reduction lemmas, generic in `y`.
**Success Criteria**: lake build passes; round lemma (4 head steps) and reset lemma (1 head step) proved.
**Tests**: the Lean lemmas themselves; no `sorry`.
**Status**: Not Started

## Stage 3: Explicit stream
**Goal**: Define the explicit stream of states `(j, b)` and the block each emits, generic in the round property of `y`.
**Success Criteria**: the stream of the engine term equals the explicit stream (machine-checked).
**Tests**: Lean theorem stating stream equality; instances check the round-property hypotheses.
**Status**: Not Started

## Stage 4: The reading
**Goal**: Derive the reading (shift by q-2, slot mismatch) that distinguishes later positions from earlier ones.
**Success Criteria**: reading lemmas proved for kinds of the block slots.
**Tests**: Lean lemmas; kind tables from the probe as reference.
**Status**: Not Started

## Stage 5: Theorem S' generic
**Goal**: Prove generically that the engine stream never recurs.
**Success Criteria**: theorem S' proved from the round property and reading hypotheses.
**Tests**: Lean theorem; no `sorry`.
**Status**: Not Started

## Stage 6: Instance hold-out
**Goal**: Discharge the hypotheses for `y = S (S (S (S S))) S` (ry = 6, q = 3).
**Success Criteria**: hold-out term never recurs, machine-checked.
**Tests**: Lean instance theorem; literals from `stage433_engine2.out`.
**Status**: Not Started

## Stage 7: Instance companion
**Goal**: Discharge the hypotheses for `y = S S S (S (S S) (S S))` (ry = 13, q = 5).
**Success Criteria**: companion term never recurs, machine-checked.
**Tests**: Lean instance theorem; literals from `stage433_engine2.out`.
**Status**: Not Started

## Stage 8: Write-up
**Goal**: Record Theorem S' and its two instances in the project notes.
**Success Criteria**: notes updated; plan file removed once all stages are complete.
**Tests**: n/a (documentation).
**Status**: Not Started
