# Theorem S′: the 2-leaf-layer sawtooth engine — design (implemented by plan docs/superpowers/plans/2026-12-02-layer2-sawtooth-theorem.md; the reading was derived, not searched)

Written 2026-12-02 after the 16-leaf row closed (notes §25) and the Stage 432 reconnaissance
(`probes/stage432_layer2_engine.py`). The user has not yet seen this document; the calls in it are
mine and are listed at the end.

## Target theorem

Let `c = S (S S) (S S)`, `T'_0 x = x`, `T'_{n+1} x = S S (T'_n x)` (the 2-leaf layer), and

```
E(k, b, y) = S S (T'_k c) (T'_b c) y        R(b, y) = c (T'_b c) y
```

Two terms of the rows are instances of this engine (Stage 432):

| term | leaves | `y` | items per round | period | row status |
|---|---|---|---|---|---|
| `S (S (S S) (S S)) (S S S) (S (S S) (S S))` | 14 | `S S S c` | 5 | 5 | closed by one pair; refill pair `(26, 31)` agrees to 4M at window 40 (§21, §24) |
| `S (S (S (S S))) (S (S S)) (S S) (S (S (S (S S))) S)` | 16 | `S (S (S (S S))) S` | 3 | 3 | closed only at node 609,297 with budget 4M (§25) |

**Theorem S′ (2-leaf-layer sawtooth non-periodicity).** For each of the two terms, with permanent
stream `c₁, c₂, …` and engines `E₀, E₁, …`: for every `j` and `p ≥ 1` there is `i ≥ j` with
`¬ Joinable (c i) (c (i + p))`, and `¬ Joinable (E j) (E (j + p))`.

As Theorem S: Lean theorems in `Universality/`, axioms `[propext, Quot.sound]`, pinned in
`Audit.lean`, no `sorry`, no hypotheses (explicit stream, canonicity lemma for the oracle descent).

**Classification (Stage 432, `probes/stage432_classify.out`).** All 1,101 open sawtooths of rows
12–16 run this engine with this core: 181 with a fixed trailing argument `y` (30 distinct `y`; the two
terms above among them), 919 in a nested variant whose trailing argument alternates between a fixed
`y₀` and an engine state `E(a, b′, y₀)`, and one period-8 term that is neither. No 3-leaf-layer
instance occurs among the open terms.

**Shape of the theorem.** The round is `E(k+1, b, y) ⟶h⁴ y · E(k, b, y) · (T'_{b-1} c y E(k, b, y))`:
the engine hands `y` the next state `Z` and one item `W`. So the engine lemmas are generic in `y` given a
*round property* of `y` — `y Z W ⟶h* apps Z (l Z W)` for a fixed list-valued `l` and all `Z`, `W` —
and Theorem S′ is stated for every `y` with that property (plus `KFree y` and whatever the reading
needs), then instantiated for the two terms by verifying the round property of their `y` (concrete
reductions, `Z` and `W` opaque). **Verified after the draft (scratch reducer, `Z`, `W` opaque atoms,
2026-12-02):** both `y` have the property and it does not depend on `b` (no tower unfolding):

| `y` | head steps | `l Z W` (the items appended to `Z`, in order) |
|---|---|---|
| `S (S (S (S S))) S` | 6 | `W`, `Z (S Z) W`, `Z (S Z) (S Z (Z (S Z))) W` |
| `S S S c` | 13 | `Z (S S Z) (c Z)`, `Z (S S Z) (c Z) (S S (Z (S S Z) (c Z))) (Z (Z (S S Z) (c Z)))`, `Z (S S Z) (c Z) (Z (Z (S S Z) (c Z))) (Z (S S Z) (c Z) (S S (Z (S S Z) (c Z))) (Z (Z (S S Z) (c Z))))`, `Z (c Z) (Z (S S Z) (c Z))`, `W` |

So the list length is the period (3 and 5), `W` is the first item for the first `y` and the last for the
second, and every item of both lists contains `Z` (the engine state replays at depth one).

**Secondary target.** The other 179 fixed-`y` instances follow from the generic theorem by verifying
their `y`'s round property and reading; the plan includes a batch of them only if the per-`y` cost is
a few lines (Stage 1 measures it). **Checked after the draft:** every one of the 29 distinct `y` has the
round property with `Z`, `W` opaque — the head becomes `Z` within 2–18 head steps with 2–8 items, `W`
always among them — so the generic theorem applies to all 181 fixed-`y` instances; what remains per `y`
is the reading. The nested variant is a non-goal of this plan (see below).

## Why this and why now

- The two terms are the only ones in five rows whose refill pairs resisted the lazy comparison
  beyond 400,000 nodes, at either window. §24 left the companion "unexplained"; §25 found the
  hold-out is its sibling. Theorem S explains the 3-leaf-layer sawtooth; the 2-leaf layer is the
  other layer the censuses produced (§23: the period-4 families), so after this theorem both layers
  that occur through 16 leaves have a machine-checked non-periodicity proof.
- The engine is the same two-counter machine as Theorem S's with the layer `S (S S)` replaced by
  `S S`, so the proof skeleton (engine transitions, six-shape invariant, explicit stream, canonicity,
  counter reading, assembly) is known, and `HeadNorm.lean`, the kind invariants, `items_canonical`
  and Theorem C are reused unchanged. The user's question of Stage 430 — whether the non-periodicity
  argument lives at a level of abstraction above any census — is tested a second time: if the reading
  is again "the phase of a replay", the invariant is a property of the engine family, not of `T₀`.
- The rows are over (§23 decision). A theorem is now the only way to say anything about a sawtooth.

## Goals

- Theorem S′ for both instances, machine-checked, unconditional.
- The engine layer (`E`, `R`, towers, the transitions that do not depend on `y`) generic in `y`.
- The classification of §Target recorded in notes §26 with the per-`y` census of the 181 fixed-`y` terms.
- Notes §26, ledgers, memory.

## Non-goals

- An abstract theorem over an unspecified layer term (`L` in place of `S S`/`S (S S)`): the round
  dynamics are concrete reductions, and two instances are not yet enough to see the right
  abstraction. Record in §26 what the two proofs share verbatim; that is the input for such a theorem.
- The nested variant (919 terms) and the period-8 outlier: a separate design once the fixed-`y` theorem exists.
- Any change to Theorem S's files beyond factoring a definition both proofs use (e.g. a tower
  parameterised by the layer term).

## Anti-goals

- A hypothesis-laden statement (`h14`, oracle, `TopTerm`): the explicit stream again.
- A proof that works only for one `y` where the statement is generic: a lemma stated for all `y`
  must be proved for all `y`.
- Duplicating `HeadNorm.lean` or the kind invariants.
- Census outputs or probe data as evidence in the Lean proof: probes locate paths; Lean checks.

## Constraints

- Lean 4 v4.28.0, no Mathlib; `lake build` clean; `python3 -m pytest probes/ -q` green.
- Probes: `from poolguard import Pool` for anything multi-process; single-process probes exempt;
  heavy runs on lefford via shellchecked run scripts.
- Worktree at `~/.config/superpowers/worktrees/CombinatorCalculusPlayground/`; subagent-driven
  development; plain single Bash commands inside the worktree session (memory
  `worktree-session-bash`).

## The mathematics as decided

### 1. Engine (observed 2026-12-02; Stage 1 verifies with tests)

With `E`, `R` as above and `y` arbitrary:

```
R(b, y)        ⟶h   E(b, b+1, y)                      (one step: c (T'_b c) y → S S (T'_b c) (S S (T'_b c)) y)
E(k+1, b, y)   ⟶h*  E(k, b, y) · ⟨items⟩              (the countdown round)
E(0, b, y)     ⟶h*  R(b, y)    · ⟨items⟩              (the bottom round)
```

**Uniform form (verified with `y` opaque after the draft; my call for the Lean layer).** Since
`T'_{k+1} c = S S (T'_k c)`, put `F(j, b, y) = T'_j c (T'_b c) y`; then `E(k, b, y) = F(k+1, b, y)` and
`R(b, y) = F(0, b, y)`, and the three transitions are two:

```
F(j+1, b, y)   ⟶h⁴  y · F(j, b, y) · (T'_{b-1} c y F(j, b, y))     (b ≥ 1; countdown and bottom rounds alike)
F(0, b, y)     ⟶h   F(b+1, b+1, y)                                 (the reset: no items)
```

Cycle `b` runs `j = b+1, …, 1` (`b+1` rounds), each round emitting `l Z W` with `Z = F(j, b, y)`,
`W = T'_{b-1} c y Z`. One round lemma with `j`, `b`, `y` variables replaces the countdown/bottom pair.

The round hands the head to `y`: `S S x z y → z y (x z y)`, then `T'_b c = S S (T'_{b-1} c)` gives
`S S t y X → y X (t y X)`. So the number of items per round, the round's head-step count and the
item shapes depend on `y` — but every item is `apps E′ l` or `apps (S S (T'_1 c) y) [E′]` for the
engine state `E′` the round ends in (observed for both `y`; Stage 1 pins the lists). For
`y = q = S (S (S (S S))) S`: three items per round, every round; the 16-leaf term reaches `E(0, 2, q)`
after 16 head steps over four prefix items (it is `R(1, q)` with one prefix item after 5 head steps).
For `y = S S S c`: five items per round; the 14-leaf term head-reduces in one step to `R(0, S S S c) = c c y`
with no prefix item. Cycle `b` (fixed tower `T'_b`) has `b` countdown rounds and the bottom round.

### 2. Head divergence of the engines

Reuse `NoHnf.of_headInvariant` with a shape set: the engine shapes `E(k, b, y)`, `R(b, y)` and the
intermediate shapes of one round (per `y`; Theorem S needed six). Alternative if the per-`y` round
is long: `NoHnf.of_headSteps_to` from the round lemma plus `KFree y`.

### 3. The explicit stream and canonicity

A `SawSt`-style state machine per instance (prefix | countdown `k b`), `sawRound`/`sawChain`
analogues, `cycleStart`, `items_canonical` applied as in §24. The two instances share the
machine with `y` and the per-round item lists as parameters; only the prefix differs.

### 4. Reading the counter (Stage 1 search, as §5 of the Theorem S design)

The items carry `E(k, b, y)` as an argument at depth one, so comparing items `p` apart across a refill
compares `E(k, b, y)` with `E(k′, b′, y)` for `(k, b) ≠ (k′, b′)` under a context that hands them to
`y`. The 16-leaf pair `(42, 45)` separated at node 609,297 at window 12 — far deeper than any
3-leaf-layer pair — so the kind difference is deep in the INF tree; `stage431_reading.py`'s search
(peel path, kind at the end) is rerun for this engine with the window and horizon raised. Fallback,
as before: the stream reading (`E(k, b, y)` and `E(k′, b′, y)` have streams with different cycle
lengths; two peels and Theorem C's `IsStream.no_recurrence_of_not_joinable`).

### 5. Assembly

As §6 of the Theorem S design: the witness pair is the first two items `p` apart in a cycle large
enough that both lie in it and the reading applies; `saw_recurrence_periodic` analogue; corollary.

## Staging (for the plan)

1. Probe: engine table with tests (both `y`), the round property of each `y` with `Z`, `W` opaque (now
   known, see "Shape of the theorem"; the probe pins the lists under test), and the reading search for
   both `y` (lefford if slow). Outputs committed.
2. Lean: 2-leaf tower (or the tower parameterised by its layer), `E`, `R`, generic transitions, the
   per-`y` round lemmas by `decide`/`rfl` through `headStep?` where concrete and by induction where
   `k`, `b` vary; engines `NoHnf`.
3. Lean: explicit streams, canonicity, item arithmetic.
4. Lean: the reading; Theorem S′ and corollary for both instances; audit pins.
5. Notes §26, ledgers, memory; the classification's verdict on further instances.

## Left to the builder

- File organisation (`Universality/Sawtooth2.lean` suggested; shared definitions moved to a
  `SawtoothCommon.lean` only if Theorem S's file would otherwise be edited in more than one place).
- Whether `tower` is generalised by a layer parameter or duplicated as `tower2`.
- Tactics; the exact per-round lists (from Stage 1).

## Calls I made (the user has not confirmed these)

- Target both instances in one plan, sharing the engine layer; the classification probe is in
  scope, the abstract layer theorem is not.
- The explicit-stream formulation again (no oracle).
- Stage 1 before any Lean statement about the round (its open question — does the round depend on `b`? —
  is answered: it does not, for both `y`).
- The uniform `F(j, b, y)` form for the Lean engine layer (§1).
- Lean deliverable; paper residue only where disproportionate (as before).

## Risks

- The per-`y` round is longer than Theorem S's 3-step round (the head passes through `y`); if the
  symbolic round proof balloons, prove the round for the shape set directly (the §2 alternative).
- The reading depth (609,297 lazy nodes) may mean the kind difference sits at depth three or more;
  the stream-reading fallback does not depend on depth.
- The classification may show the two instances are the whole family (fine) or that most period-4
  terms are a third `y` (then the plan grows by one instance; a ruling, not a stall).
