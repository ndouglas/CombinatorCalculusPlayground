# Stage 444: the level-1 exposure lemma — an unapplied inert subterm of a head-divergent term is absorbed, or some copy of it reaches a permanent item (design)

Status: implemented (Stage 444, branch `exposure` on `main` c4ad99c; Tasks 1–4 done). Goal 3 delivered as the
general theorem, no fallback: `exposure_level1` (modulo `HnfOracle` + `TopTerm`, used only to build the stream; the
core `IsStream.exposure` needs neither), with `Exposed` stated along the stream's items via `Carries` (E0 included).
DEVIATIONS: the measure is `fnSize` (operator function-part leaves) dropping strictly once per round, not `leafCount p`
per root step. This closes the sketch's gap at zero-root-step rounds and round boundaries; the rounds come from the
stream, not from root-step recurrence. The Lemma R pin is `MRootChain.rsub` (marked chain) at `[propext]`, with
`UA_rsub` also `[propext]`. Scope: Absorbed means every residual copy is applied; Exposed means at least one copy
reaches an item (others may stay in the operator). Goal 4: the probe's outcome `nf` is printed `hnf-exposure` (an upper bound on literal
normal-form exposure: the non-carrying arguments are not normalised). Goal 5: C32 split into C32-L1 (theorem) and
C32-deep (open; no level-to-level handle in the probe); notes §37. Written by the controller under the Stage 433 autonomy ruling and
the user's standing instructions ("always merge when done"). Source: the (I9) reconnaissance
(`docs/rta97-i9-recon-2026-12-04.md`; scripts under `probes/prototypes/stage444/`): its §C paper proof and §D
infrastructure plan are what this stage formalises. Every figure quoted is Python-only scratch unless it is a theorem below.

## Intent and the why

C32 (CONJECTURES, Stage 442) is the twin rigidity / exposure conjecture; its general form says: *a residual of an inert
subterm that is never applied cannot stay in the non-permanent (operator) part of a head-divergent term forever — it
reaches a permanent item* (this stage proves it at level 1 for the occurrence as a whole: some copy reaches an item;
see Status). CONJECTURES recorded that "no proof idea exists yet" for the "held forever" exclusion. The I9
reconnaissance found the idea and tested it: along the head reduction of any K-free head-divergent term, root steps recur
(suffix minima of the spine length are attained); at a root step `S p q b · c₁ ⋯ c_B` the unapplied residuals outside the
permanent items lie in `{p, q, b}`; a root step whose predecessor is not a root step comes from `S S y z → S z (y z)`
(the project's `HeadSteps.hnf_shape`), so there `q = y p` and any residual in `p` is also in `q`, whence it is carried by
the bottom `q b` until the round ends (`TopTerm`) and lands in a permanent item (*exposed*); the only way to keep a
residual in `p` alone is a run of consecutive root steps, along which `|p|` strictly decreases (`p'` is the first
argument of `p`), which cannot go on forever. Hence: *either from some step on no unapplied residual exists (absorbed), or
some permanent item contains one (exposed)*. Measured: 0 of 68,601 holding runs held (max holding time 25 head steps);
`|p|` decreased in 3,271 of 3,271 carrying transitions; the two structural facts held on ≈ 11.7 M root steps. This is
the "held in the engine" exclusion — level 1 of C32(b). It is not the deep form (an exposed item may itself hold or
absorb, and nothing bounds the number of levels); that remains C32-deep, and a Python probe of it is the stage's third
task so the next decision is measured.

The theorem is stated, like `exists_stream` and Theorem B, modulo an `HnfOracle` and `TopTerm`.

## Goals

1. **Marked terms and the lift** (`Universality/Exposure.lean`, new; imports `Twins` for `Ctx`/`fill`, `Descent`,
   `ItemGrowth`, `SelfPrefix`, `HeadNorm`, `Symbolic`):
   - the inert subterm is a K-free `Term` `y` (the theorem is for ANY K-free `y`; the twin instance is a corollary);
     marked terms are `Ctx` (`hole | S | app`), `fill C y`; `Ctx.ofS : Term → Ctx` embedding a K-free term hole-free
     with `fill (ofS t) y = t`;
   - `UA : Ctx → Bool` — "has an unapplied residual": `UA hole = false` (a bare hole in argument position is counted by
     its parent), with `UA (app q b) = (q ≠ hole ∧ UA q) ∨ (b = hole) ∨ UA b`, `UA S = false` — i.e. a hole is unapplied
     exactly when it is the ARGUMENT of an application (the builder fixes the exact recursion so that `UA C = true ↔`
     some occurrence of `hole` in `C` is the `x` of some `app f x`); a hole that is the function of an application is
     applied;
   - `mHeadStep? (y : Term) : Ctx → Option Ctx` mirroring `HeadStep` on marked terms with **unmarking**: when the hole
     reaches the head position the step is taken on `ofS y` in its place (the residual is then applied/consumed and
     no longer tracked); soundness `mHeadStep?_sound : mHeadStep? y C = some C' → HeadStep (fill C y) (fill C' y)` and
     completeness `mHeadStep?_complete : HeadStep (fill C y) u → ∃ C', mHeadStep? y C = some C' ∧ fill C' y = u` (by
     `HeadStep.det`); hence every head reduction of `fill C y` lifts to marked terms (`HeadSteps.lift`);
   - `UA` is **absorbing**: `UA C = false → mHeadStep? y C = some C' → UA C' = false` (no step creates an unapplied
     residual from none).
2. **The root-step facts on marked terms:**
   - fact (a): along a marked head reduction to a marked hnf `S p q`, either literal or `q = app y' p` for some marked
     `y'` (the marked `HeadSteps.hnf_shape`), hence `UA p → UA q` in the non-literal case;
   - fact (b)/the measure: consecutive root steps `S p q b → p b (q b)` with the next root redex `S p' q'` inside
     `p b`: `p'` is a proper subterm of `p` (as `Ctx`), so `leafCount p' < leafCount p`;
   - Lemma R (bottom carry): sharpen `RootChain.subterm` to a **right-spine** subterm (`RSub b b'`), so `UA b → UA b'`
     along a `RootChain`: an unapplied residual in the bottom stays unapplied to the end of the round, where the bottom
     is a permanent item.
3. **The theorem.** `theorem exposure_level1 (O : HnfOracle) (htop : TopTerm) {y : Term} (hy : KFree y) {C : Ctx}
   (hK : KFree (fill C y)) (hE : NoHnf (fill C y)) : (∃ n C', marked head reduction of length n from C reaches C' with
   UA C' = false) ∨ (∃ k, UA (marked item k) = true)` where the items are those of the stream `exists_stream O htop hK
   hE` gives (the builder states the marked item precisely: the stream's `c k` is `fill (C_k) y` for the marked lift of
   the stream's construction, or, more simply, the theorem is stated along the oracle's own round structure
   (`descendRound`, `RootChain`) — whichever makes the proof go through; the statement must say "some permanent item
   of SOME round contains an unapplied residual", with "permanent item" = an item `c k` of an `IsStream` reached from
   `fill C y`). Proof per the I9 §C sketch: well-founded descent on `leafCount p` at root steps where only `p` carries;
   fact (a) for the non-literal case (useful step ⇒ Lemma R ⇒ exposed at the round's end by `TopTerm`); the "absorbed"
   branch when no residual is left. Pins: `exposure_level1`, `UA_absorbing`, `RootChain.rsub` (`[propext, Quot.sound]`).
   **Corollary (twins):** `exposure_twin` for `y := twin₁` — no stronger content, but it is the statement C32(b)-L1
   refers to.
   **Fallback (ruled):** if the main theorem stalls after honest effort (≈ 2 days of agent work), deliver every lemma
   proved (the lift, `UA_absorbing`, the marked `hnf_shape`, Lemma R, the measure's decrease) pinned, plus a precise
   statement of the remaining gap; the stage still ships Goals 4–5.
4. **The C32-deep probe** (`probes/stage444_deep.py` + tests; Python only): the peel recursion on residuals — for each
   exposed item, recurse: is the residual exposed at a NORMAL-FORM node (the C32(b) conclusion), absorbed, or passed to a
   deeper item? Measure on the I9 data sets (the 4,092 ≤ 11-leaf terms with planted `Y`, the 735 sub-engines, 2,000
   random): levels to normal-form exposure vs absorption vs budget; and test candidate level-to-level measures (the
   exposed item's carrying shape E1/E2/R; the item's size; the number of residual copies) for monotonicity. Report in
   `probes/stage444_deep.out`. This decides whether C32-deep has a handle.
5. **Write-up:** CONJECTURES — split C32 into **C32-L1** (now a theorem modulo `HnfOracle`+`TopTerm`: `exposure_level1`;
   or, under the fallback, "paper proof + the proved lemmas") and **C32-deep** (open; the probe's findings); notes §37
   (the idea, the theorem, its exact hypotheses and what "modulo TopTerm" means here as for Theorem B; the holding-time
   census and the two facts labelled scratch; the C32-deep probe results; the queue); STATUS, LAB_NOTEBOOK, the memory
   file; the I9 report committed (done at design time).

## Non-goals / anti-goals

- No proof of C32-deep or of C30; no claim that level 1 bounds anything in depth.
- No change to existing modules beyond the root import and Audit (`Twins.Ctx` is reused, not modified; if `Ctx` needs
  a new lemma it goes in `Exposure.lean`).
- No position-based residual relation on `Term` (ruled: `Ctx` is the marked-term type).

## Constraints

- Axioms `[propext, Quot.sound]` only; no `sorry`, `native_decide`, `Classical`; the oracle and `TopTerm` enter only as
  hypotheses, exactly as in `exists_stream`; well-founded recursion/descent is allowed (it is not a tower parameter).
- Probes single-process, memory-disciplined; new test files < 1.5 GB alone.
- Committed Stage 437–443 artefacts unchanged.

## The mathematics as decided

See "Intent". The three ingredients and their Lean sources: root steps recur and the residue at a root step lies in
`{p, q, b}` (the oracle's round structure, `Descent.lean`); `HeadSteps.hnf_shape` gives `q = y p` for a non-literal
approach to a root redex; `RootChain.subterm` sharpened to right-spine subterms carries an unapplied residual in the
bottom to the round's permanent item; `TopTerm` ends every round; the measure `|p|` at consecutive carrying root steps
decreases because the next root redex's first argument is the first argument of the previous `p`. "Unapplied" is a
syntactic property of marked terms preserved by head steps that do not touch the residual and destroyed only by applying
it (absorbing).

## Expected result

`exposure_level1` (or the ruled fallback); the C32 split recorded; the C32-deep probe's measured verdict.

## What is left to the builder

The exact `UA` recursion and the exact form of the theorem's "exposed" disjunct; the marked-step function's shape (follow
`sHeadStep?` in `Symbolic.lean`); whether `leafCount` or `size` is the measure; the probe's recursion bounds; the §37
prose.
