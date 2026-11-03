# Stage 426: the descent, machine-checked relative to an hnf oracle

Goal (notes §5, §14 "the hypothesis `hno`"): from `NoHnf E` and `KFree E`, construct a permanent stream
`IsStream G b c` with `eng G b 0 = E` and every engine head-divergent, so that Theorems B and C apply to every
head-divergent S-term and not only to streams given as data. The only classical content is the existence of an
hnf oracle; the development takes the oracle as a parameter and uses no axiom beyond `[propext, Quot.sound]`
(no `Classical.choice`: sequences are built by `Nat.rec` and a `WellFounded.fix` least-witness search).

New file `CombinatorCalculusPlayground/Universality/Descent.lean`, imported from `ItemGrowth.lean`'s consumers
(`CombinatorCalculusPlayground.lean`, `Audit.lean`).

## Stage 1: oracle, root chains, least witness
**Goal**: `HnfOracle`, `RootChainN`, `TopTerm`, `Good`, `rootIter` and its invariant; constructive `findLeast`.
**Success Criteria**: `lake build` green; `#print axioms` of every theorem is `[propext, Quot.sound]` or none.
**Tests**: `Audit.lean` pins for `Descent.findLeast_spec`, `RootChainN.rootChain`, `rootIter_good`.
**Status**: Complete

## Stage 2: one round
**Goal**: from a good engine the oracle round ends (`exists_stop`), the least stopping index gives a `Round`.
**Success Criteria**: `descendRound : GoodEng → GoodEng × Term` with `descendRound_round : Round …`.
**Tests**: Audit pin for `descendRound_round`.
**Status**: Complete

## Stage 3: the stream and the corollaries
**Goal**: `exists_stream`, `items_unbounded_of_noHnf`, Theorem C package for arbitrary no-hnf terms; notes §20,
ledgers, Audit pins.
**Success Criteria**: pins `[propext, Quot.sound]`; notes/CONJECTURES/LAB_NOTEBOOK/STATUS updated; plan file removed.
**Status**: In Progress (Lean done; notes pending)
