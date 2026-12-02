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

**Corollary (no engine recurrence).** For every `j` and `p ≥ 1`, `¬ Joinable (E j) (E (j + p))`;
hence no engine of `T₀` is self-prefixing (§9 claim 3, `engine_recurrence`).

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

### 4. The engine of `T₀` (symbolic anatomy, Stage 1 of the plan)

Stage 430 found the countdown items to be `S (S S) (T_a c) (S (S S) (T_k u) (T_b v)) S` with
`T_n x = S (S S) (T_{n-1} x)`, `T_0 x = x`, `k` falling by one per item, `a` and `b` rising by one
per cycle, cores `c, u, v` fixed. What is NOT yet known symbolically: the engine state between
items, the refill transition (how the cycle-`m` engine with `k = 0` becomes the cycle-`m+1` engine,
and which items it emits on the way), the first cycle at which the parametric form holds, and the
exact path and kinds that read `k`, `a`, `b` off an item's INF tree.

Stage 1 is a PROBE, not a proof: a symbolic head-reduction tool that treats tower heights as
parameters (or, at the builder's choice, runs the concrete engine across cycles `m₀ … m₀+5` and
fits/verifies a parametric form against every state). Its output is a table: `Eng(m, k)`,
`Item(m, k)`, the refill chain `Eng(m, 0) ⟶h* Eng(m+1, k₀(m+1)) · (refill items)`, the countdown
length as a function of `m`, and the count-reading path with its kinds. The Lean statements of
Stages 3–4 are transcribed from that table; nothing is guessed.

### 5. Tower injectivity (the heart)

**Lemma (count reading).** In the context that Stage 1 identifies (a tower applied to fixed
arguments, inside a fixed path of the item's INF tree), the sub-stream consists of exactly `k`
items of one kind followed by an item of a different kind (Stage 430: hnf with two arguments vs
no-hnf). Proved by induction on `k` for the parametric family: `T_{k+1} u a⃗` head-reduces to
(a fixed item) applied under `T_k u a⃗'`, and the core `T_0 u a⃗ = u a⃗` reaches a different kind.

**Lemma (item injectivity).** `Joinable (Item (m, k)) (Item (m', k'))` implies `m = m'` and
`k = k'`: read `k` from the varying tower and `a` (hence `m`) from a fixed tower, both via §§2–3 and
the count-reading lemma.

### 6. Assembly

For given `j`, `p`: countdown lengths grow without bound (one longer per cycle), so some cycle
`m ≥ m₀` beyond `j` has a countdown longer than `p`; take `i` and `i + p` both countdown items of
that cycle (same `m`, different `k`); item injectivity gives `¬ Joinable`. The corollary follows
from Theorem C's `IsStream.block_shift` (or directly from `joinable_apps_of_noHnf` on
`E_j ⟶h* E_{j+p} c⃗` — builder's choice, whichever matches the explicit stream more cheaply) and
`engine_recurrence`.

## Staging (for the plan)

1. Symbolic anatomy probe (Python, tests, output committed; local if it runs in minutes, else
   lefford).
2. Lean: head normalisation + invariant-set corollary + kind invariants (`Universality/HeadNorm.lean`,
   audit-pinned).
3. Lean: towers, count-reading lemma, item injectivity (`Universality/Sawtooth.lean`).
4. Lean: the `T₀` engine — explicit stream, head-step chains, countdown and refill by induction on
   the cycle; the stream's engines are `NoHnf` via the invariant set.
5. Assembly (Theorem S, corollary), audit pins, notes §25, ledgers, memory.

## Left to the builder

- Proof tactics and file organisation; whether to add a computable `headStep?` with a soundness
  lemma so that concrete chains are by `rfl`/`decide` and only the parametric steps need induction
  (recommended).
- The exact parametric forms (from Stage 1).
- Whether Lemma HN is stated for all terms or K-free terms only.

## Calls I made (the user has not confirmed these)

- Target is the first 11-leaf family only; the 2-leaf-layer families are deferred.
- Lean, not paper, is the deliverable; paper residue only where a Lean detail is disproportionate.
- The explicit-stream formulation (no oracle, no `TopTerm`), so the theorem is unconditional.
- Stage 1 as a probe before any Lean statement about the engine.

## Risks

- The refill transition may not be uniformly parametric in `m` (e.g. depends on `m mod 2`).
  Stage 1 checks at least six cycles; a non-uniform but eventually periodic-in-form transition
  still works (case split on the residue).
- The count-reading path might shift with `m`. Acceptable if parametric.
- Long head-reduction chains in Lean. Mitigation: computable head step + `rfl` for the concrete
  parts; induction only where a parameter varies.
- Lemma HN is a standardisation-type argument; if the commutation proof balloons, fall back to
  proving `NoHnf` for the specific families directly by an all-reducts invariant (every reduct of
  `Eng(m,k)` is `Eng'` with the same spine shape) — heavier per family but no commutation.
