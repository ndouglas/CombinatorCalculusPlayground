# The sawtooth non-periodicity theorem — design

Stages 416–430 reduced the only known route to an "equal infinitary normal form, not convertible"
pair (the Y/Θ mechanism of λ-calculus) to an ENGINE RECURRENCE `E_j ~ E_{j+p}` in the descent of a
head-divergent S-term, and Theorem C (`IsStream.periodic_of_recurrence`) showed that such a
recurrence makes the permanent stream periodic up to convertibility. The row censuses refute
recurrences term by term by exhibiting one separated pair `c_i ≁ c_{i+p}` — but only for
recurrences that start BEFORE that pair, and only for the periods tried. The slowest streams, the
sawtooth countdowns, are exactly the ones a lazy comparison sees worst (Stage 430: the count is the
number of permanent items of a sub-descent, invisible to a 12-item window). This document specifies
a machine-checked theorem that closes the question for one sawtooth term at EVERY start and EVERY
period, and the infrastructure it needs.

## Target theorem

Let `T₀ = S S S (S (S S)) (S (S S)) S` (11 leaves, the first sawtooth family of Stage 418) with
permanent stream `c₁, c₂, …` and engines `E₀, E₁, …` (`E_j ⟶h* E_{j+n} c_{j+n} ⋯ c_{j+1}`).

**Theorem S (sawtooth non-periodicity).** For every `j` and every `p ≥ 1` there is `i ≥ j` with
`¬ Joinable (c i) (c (i + p))`.

**Corollary (no engine recurrence).** For every `j` and `p ≥ 1`, `¬ Joinable (E j) (E (j + p))`.
(§9's `engine_recurrence` runs the other way — recurrence ⟹ self-prefixing — so nothing about
self-prefixing follows; the corollary is exactly "the descent of `T₀` never cycles".)

Both are to be Lean theorems in `CombinatorCalculusPlayground/Universality/`, axioms
`[propext, Quot.sound]` only, footprints pinned in `Audit.lean`, no `sorry`, no new hypotheses
(no Theorem 14, no `TopTerm`, no oracle: the stream of `T₀` is given explicitly, not through the
Stage 426 descent).

## Why this and why now

- **Coverage.** The censuses never tested a recurrence starting inside a late countdown (item
  300+). Theorem S is uniform in `j` and `p`; it is the first result of the programme that rules
  out recurrence at every start for an infinite stream (C31's content for one term).
- **The abstraction jump (the user's conjecture).** The separating observation is not a finite
  reduction fact about `c_i`: it is a reading of a COUNTER off the infinitary normal form of `c_i`
  (the number of leading items of one kind in a sub-stream). Conversion invariants of this type —
  computed from the INF tree at depth > 1, not from normal forms — are what a decision procedure for
  no-hnf terms would have to use. Theorem S is the worked instance.
- **Infrastructure.** The repo has no proof that any CONCRETE term is `NoHnf`: head divergence is
  only ever a hypothesis. Theorem S forces a head-normalisation lemma (below), after which concrete
  head-divergence proofs are routine. That lemma is useful far beyond the sawtooth.
- **The censuses are over** (decision of 2026-12-01: row 16 is the last). This is the next thing.

## Goals

1. Theorem S and its corollary, machine-checked as stated.
2. A reusable head-normalisation lemma and kind-invariance lemmas (hnf arity and no-hnf are
   conversion invariants; hnf arguments are convertible).
3. A symbolic (parametric) description of the `T₀` engine — states, items, refill — verified
   against the concrete run over several cycles before anything is proved about it.
4. Notes §25, CONJECTURES/STATUS/LAB_NOTEBOOK entries, memory update.

## Non-goals

- The 2-leaf-layer sawtooths (period-4/5 blocks; the 14-leaf period-5 companion). Their counts are
  tiny (1–4) and their separation mechanism is not the window; they are a follow-up once the 3-leaf
  case is done and the invariants exist.
- Any statement about all sawtooths, C31 in general, or C30.
- Changing the census tools or re-running rows (row 16's pipeline continues on lefford untouched).

## Anti-goals (would make this a failure even if it type-checks)

- A proof that is secretly a finite computation per pair (bounded `i`, `p`); the theorem must be
  uniform in `i` and `p` with the counter dynamics proved by induction on the cycle number.
- `sorry`, `native_decide`, new axioms, or an unpinned footprint.
- A paper-only proof when the Lean proof is within reach; conversely, burning weeks on a Lean
  detail that a one-paragraph paper argument settles — flag it, record it as paper residue, move on.
- Probes without `poolguard` or run on the laptop when heavy.

## Constraints

- Lean 4, no Mathlib; the project's `Term`, `Step`/`Steps`, `Joinable`, `confluence`, `NoHnf`,
  `HeadStep`/`HeadSteps`, `apps`, peeling (`joinable_app_iff_of_noHnf`, `joinable_apps_of_noHnf`),
  `IsStream`/Theorem C (`ItemGrowth.lean`).
- Project norms: TDD (probe tests under `probes/test_*.py`; Lean statements before proofs),
  incremental commits, `IMPLEMENTATION_PLAN.md` with 3–5 stages, subagent-driven execution,
  shellcheck for launch scripts, lefford for anything heavier than a minute.
- Ledgers: `docs/rta97-notes.md` §25, `CONJECTURES.md`, `STATUS.md`, `LAB_NOTEBOOK.md`.

## The mathematics as decided

### 1. Head normalisation (new infrastructure)

**Lemma HN.** If `t ⟶* w` with `spineLength w ≤ 2` then `HeadSteps t w'` for some `w'` with
`spineLength w' ≤ 2`. Equivalently `NoHnf t` follows from "no head reduct of `t` has spine length
≤ 2".

Proof route (my call): every step of a K-free term is either THE head step (unique) or a step inside
a spine argument; an argument step commutes with the head step (`t ⟶ₐ t' ⟶h u'` gives
`t ⟶h u ⟶* u'` by arguments-only steps); induction on the number of head steps from `t'` to an hnf.
Scope: K-free terms suffice (the sawtooth is K-free; `KFree` is preserved by reduction). The
builder may prove it for all terms if that is no harder.

**Invariant-set corollary.** If `P` is a predicate on terms with `P t → 3 ≤ spineLength t` and
`P t → HeadStep t t' → P t'`, then `P t → NoHnf t`. This is how every concrete head-divergence
claim below is discharged.

### 2. Kind invariants (new, small)

For `Joinable t u`: (a) `t ⟶* S a b` implies `u ⟶* S a' b'` with `Joinable a a'`, `Joinable b b'`;
likewise for `S a` and `S`; (b) `NoHnf t` implies `NoHnf u`; (c) hence a no-hnf term is never
joinable with a term that reaches a head normal form, and hnf arity is a conversion invariant. All
by `confluence` plus "no root redex at spine length ≤ 2".

### 3. Sub-stream invariants (existing)

`joinable_app_iff_of_noHnf'` and `joinable_apps_of_noHnf` already give: if `X ⟶* E a_n ⋯ a_1` and
`Y ⟶* F b_n ⋯ b_1` with `NoHnf E`, `NoHnf F`, then `Joinable X Y` implies `Joinable a_i b_i` for
all `i`. Combined with §2 this makes "the number of leading items of kind K in the stream of the
node at path π" a conversion invariant, for any finite path π through the INF tree.

### 4. The engine of `T₀` (observed in a scratch run on 2026-12-01; Stage 1 verifies it with tests)

Write `w = S (S (S S)) (S (S S))` (the common core), `T_0 x = x`, `T_{n+1} x = S (S S) (T_n x)`, and

    A(k, B)   = S (S S) (T_k w) (T_B w) S            (countdown engine, counter k, fixed tower B)
    R(B)      = w (T_B w) S                           (refill engine)
    Item(j,B) = S (S S) (T_{B-1} w) (S (S S) (T_j w) (T_B w)) S    (countdown item)
    Item'(B)  = S (S S) (T_{B-1} w) (w (T_B w)) S                  (refill item)

Observed head-reduction dynamics (every head step of the first 8,900 is accounted for):

    T₀            ⟶h²⁶  R(1) c₆ ⋯ c₁                 (six prefix items, not towers)
    R(B)          ⟶h¹   A(B, B+1)
    A(k+1, B)     ⟶h³   A(k, B) · Item(k, B)
    A(0, B)       ⟶h³   R(B) · Item'(B)

So cycle `B ≥ 2` runs `A(B-1, B) → … → A(0, B) → R(B)`, pushing `Item(B-2, B), …, Item(0, B), Item'(B)`
(`B` items, `3B + 1` head steps), and hands over to cycle `B + 1`. The countdown gets one item longer
per cycle, the fixed tower one layer higher — Theorem B's growth, now explicit. Note that an item is
itself an engine of the same family: `Item(j, B) = A(B-1, B)` with the third argument `T_B w`
replaced by `Z_j = S (S S) (T_j w) (T_B w)`, so its own permanent stream is
`Z_j (T_{B-2} w Z_j) S, …, Z_j (T_1 w Z_j) S, Z_j (w Z_j) S`, then the stream of `w Z_j S`.

Stage 1 turns this table into a tested probe (`probes/stage431_engine.py` + `probes/test_stage431_engine.py`):
build the parametric terms, head-step them with `stage416_hc.head_step`, and assert the four
transitions for `B = 2 … 60` and every `k`; assert that the concrete stream of `T₀` equals the
predicted item sequence for the first 3,000 items. The Lean statements of Stage 4 are these four
transitions and nothing else.

### 5. Reading the counter (the heart; the reading path is a hypothesis for Stage 1 to settle)

What the theorem needs is only: for every `B ≥ 3` and `j ≠ j' < B - 1`,
`¬ Joinable (Item(j, B)) (Item(j', B))` — the assembly compares items of ONE cycle, so the fixed
tower never has to be read (the builder check pointed this out; the earlier plan to read `B` is
dropped).

Stage 430 measured that `Item(j, B)` and `Item(j', B)` separate at BFS depth 4 of the lazy tree
(paths `(1, 1, 30, 36)`, `(1, 1, 31, 36)`, `(1, 1, 35, 37)` for `B = 36`), the last two indices
near `B`, with the kinds "hnf with two arguments" vs "no-hnf". The naive model "a sub-stream with
exactly `j` items of one kind, then another kind" does NOT obviously fit these paths (builder check,
question 2); the count may be readable only at an index that depends on `B` as well as `j`, or
through a longer peeling chain.

Stage 1 therefore also delivers the READING: a path of peelings and kind observations, parametric
in `(j, B)`, under which `Item(j, B)` and `Item(j', B)` show different kinds for all `j ≠ j'`. The
tool is the §4 dynamics: every node on the path is an engine of a known parametric family (the
items of `Item(j, B)` are `Z_j (T_i w Z_j) S`, whose head sequence is three towers interleaving),
so the path can be found by running the concrete lazy tree for several `(j, B)` and reading the
tower heights off the nodes with `stage430_towers.describe`, then checked for all `B ≤ 60`.

Go/no-go after Stage 1: if a parametric finite-depth reading exists, Stages 3–5 formalise it. If
none is found at depth ≤ 6, the fallback is the STREAM reading: compare the two items' whole
permanent streams by induction along §4's dynamics (the `j`-th level of `Z_j`'s tower is consumed at
a `j`-dependent round), which needs no path but a longer Lean induction. Either way the work
continues; the builder reports which branch it took and why.

What must be proved about every node on the chosen path, in both items: head divergence (for the
peel) or an hnf (for the kind). Head divergence of a parametric family is discharged by §1's
invariant-set corollary with the family's own transition table — the same shape of lemma as Stage
4, one per family on the path. Budget: each such family is one Lean lemma; if the path needs more
than four families, prefer the stream reading.

### 6. Assembly

For given `j₀` and `p ≥ 1`: pick a cycle `B ≥ p + 3` whose first item index exceeds `j₀` (the
item index of `Item(B-2, B)` is `6 + Σ_{B' < B} B'`, explicit). Then `c_i = Item(B-2, B)` and
`c_{i+p} = Item(B-2-p, B)` are two items of one cycle with different counters, and §5 gives
`¬ Joinable`. The corollary follows from `joinable_apps_of_noHnf` applied to
`E_j ⟶h* E_{j+p} c_{j+p} ⋯ c_{j+1}` (the §4 chains), or from `IsStream.block_shift` if the explicit
stream is packaged as an `IsStream` — builder's choice.

**What "the stream of `T₀`" means (builder check, question 1).** The theorem is stated for the
explicit stream of §4 (engines `A(k,B)`/`R(B)`, items as listed), not for the Stage 426 oracle
descent. That is enough to be a statement about `T₀` itself because of a CANONICITY lemma (new,
small, to be proved in Stage 5): if `T₀ ⟶* E c_n ⋯ c_1` and `T₀ ⟶* F d_m ⋯ d_1` with `NoHnf E`,
`NoHnf F`, `n ≤ m`, then `c_i ~ d_i` for `i ≤ n` and `E ~ F d_m ⋯ d_{n+1}` (confluence plus
`Steps.app_of_noHnf` on both sides: the common reduct is one term whose bottom `n` arguments
are read twice). So every decomposition of `T₀`'s head sequence with head-divergent engines has
the same items up to convertibility, and "no engine recurrence" holds for every such
decomposition — in particular for the oracle descent, without proving it is the least-stop one.

**Hypotheses (builder check, question 3).** The target is unconditional. An intermediate milestone
"Theorem S modulo hypothesis X" is acceptable ONLY in the project's existing style — X an explicit
Lean hypothesis of the theorem (as `h14` is for Theorem B), named in the notes as paper residue
with the paper argument written out. Expected residue candidates: none; Lemma HN and the per-family
head-divergence lemmas are finite inductions. The CLAUDE.md three-attempts rule applies per lemma:
after three failed proof strategies, the implementer records what failed and the controller
decides between a hypothesis and a different route; no stage has a wall-clock limit.

**General invariant or instance (builder check, question 4).** Instance only: the Lean proof is a
fixed chain of peelings and kind observations for these families. The general "number of leading
items of one kind at a path of the INF tree is a conversion invariant" is stated and proved on
paper in notes §24 as the conceptual content; formalising INF-tree paths is a non-goal here.

## Staging (for the plan)

1. Engine probe (verify the §4 table with tests) and the counter-reading search (§5), Python,
   outputs committed; local if it runs in minutes, else lefford.
2. Lean: head normalisation + invariant-set corollary + kind invariants (`Universality/HeadNorm.lean`,
   audit-pinned).
3. Lean: towers, count-reading lemma, item injectivity (`Universality/Sawtooth.lean`).
4. Lean: the `T₀` engine — the four transitions of §4, the explicit stream, its engines `NoHnf`
   via the invariant set, the item-index arithmetic.
5. Assembly (Theorem S, corollary, canonicity lemma), audit pins, notes §24, ledgers, memory.

## Left to the builder

- Proof tactics and file organisation; whether to add a computable `headStep?` with a soundness
  lemma so that concrete chains are by `rfl`/`decide` and only the parametric steps need induction
  (recommended).
- The exact parametric forms (from Stage 1).
- Whether Lemma HN is stated for all terms or K-free terms only.

## Calls I made (the user has not confirmed these)

- Target is the first 11-leaf family only; the 2-leaf-layer families are deferred.
- The four answers to the builder check (§§5–6): explicit stream plus canonicity; the reading path
  is a Stage 1 hypothesis with a stream-reading fallback; hypotheses only in the `h14` style; the
  invariant is formalised for the instance only.
- Lean, not paper, is the deliverable; paper residue only where a Lean detail is disproportionate.
- The explicit-stream formulation (no oracle, no `TopTerm`), so the theorem is unconditional.
- Stage 1 as a probe before any Lean statement about the engine.

## Risks

- The §4 table comes from one scratch run read by eye; Stage 1's tests are the check. (The
  refill turned out to be a single head step, so the earlier worry about a non-uniform refill is
  gone.)
- The count-reading path is the real risk (§5); the fallback is the stream reading.
- Long head-reduction chains in Lean. Mitigation: computable head step + `rfl` for the concrete
  parts; induction only where a parameter varies.
- Lemma HN is a standardisation-type argument; if the commutation proof balloons, fall back to
  proving `NoHnf` for the specific families directly by an all-reducts invariant (every reduct of
  `Eng(m,k)` is `Eng'` with the same spine shape) — heavier per family but no commutation.
