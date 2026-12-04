# Stage 443: twin separation in the 2-leaf sawtooth — the first family whose INF-agreement depth grows without bound (G7 scratch law `b + 3 + [j = 0]`, measured to `b ≤ 6`) proved non-convertible (design)

Status: implemented (Stage 443, branch `twin-sep` on `main` f4364dc; Tasks 1–3 done; `saw2F_twin_sep` proved for ALL `j`, `b`,
no fallback; write-up notes §36; H8 recorded as C31 evidence; C32 unchanged). CORRECTION: "The mathematics as decided"
and Goal 1 assume the W(0) item `y (S S y) Z` exposes `S (S S y) (S (S S y))` by head reduction; it does not — the item
is head-divergent with no closed-form round, its `NoHnf` needs a Stage 437 template witness (`eKind_sound`; n₀ 54 / 34),
and the exposure is its stream item 5 from the end (aligned index 7 of 22 / 13 items).
Written by the controller under the Stage 433 autonomy ruling
and the user's standing instructions ("always merge when done"). Sources: the (G7) spike (`docs/rta97-g7-spike-2026-12-04.md`
§B the sawtooth exposure-depth law, §C the Lean plan for "Stage 443"), the (H8) C31 search (`docs/rta97-h8-spike-2026-12-04.md`,
committed by this stage; scripts under `probes/prototypes/stage443/`), and Stage 442's `Universality/Twins.lean`.

## Intent and the why

C30 — equal infinitary normal forms (INF) imply convertibility — is the open content of RTA #97 in the project's picture
(notes §35). A proof would have to separate, by a finite argument, every pair of non-convertible terms whose INFs agree to
any finite depth. The project has never machine-checked such a separation for a *family* whose agreement depth is
unbounded: the certificates of Stages 434–441 separate pairs at bounded symbolic depth, and `twin_ne` (Stage 442) separates
two normal forms. The G7 spike measured the first natural such family: for the twin pair `y₁ = S (S (S S) S) (S S S)`,
`y₂ = S (S S (S S S)) (S (S S S) S)` (`twin₁`, `twin₂`), the 2-leaf-layer sawtooth engines `F(j, b, y₁)` and `F(j, b, y₂)`
(`saw2F j b twin₁/₂`) are head-divergent, their streams agree to INF depth `b + 3 + [j = 0]`, and they separate exactly there,
at the normal forms `S (S S y₁) (S (S S y₁))` versus `S (S S y₂) (S (S S y₂))` (twin-only, laws measured to `b ≤ 6`). This stage
proves `saw2F_twin_sep : ∀ j b, ¬ Joinable (saw2F j b twin₁) (saw2F j b twin₂)` in Lean: a peel chain of length `b + 3 + [j = 0]`
built from the project's own lemmas, with the W-countdown handled by induction on `b`. It is a C30 *instance* family, not
C30; its value is the method (a finite peel argument through an unboundedly deep agreement, the shape branch (b) of C32
needs) and a first machine-checked data point for the rigidity conjecture. The stage also records the (H8) result as C31
evidence: no reduct-spiral among 223 million (subterm, reduct) pairs of the 4,092 head-divergent terms ≤ 11 leaves and a
quarter of the 12-leaf ones, screening *convertible* spine prefixes (the earlier census tested only literal or size-bounded
reducts).

## Goals

1. **The symbolic peel chain, derived and checked** (`probes/stage443_twinsep.py` + tests): for general `(j, b)`, the exact
   sequence of lemma applications that takes the pair `(F(j, b, y₁), F(j, b, y₂))` to the exposure: the reset when `j = 0`
   (`saw2F_reset`), the round (`saw2F_round`: `F(j+1, b, y) ⟶h* Z₁ · l(Z₁, W(b, y, Z₁))` with `Z₁ = F(j, b, y)`; `l` is the
   twin's item list — both twins have the round property, `q` to be read off), the peel of a block item through
   `joinable_apps_of_noHnf`/`joinable_aligned` (engines are `NoHnf`: `saw2F_noHnf`), the W-countdown `W(m+1, y, Z) ⟶h*
   Z · l(Z, W(m, y, Z))` (`saw2W_succ`) peeled `b` times, `W(0, y, Z) ⟶h* Z · [y (S S y) Z, y Z (y (S S y) Z)]` (`saw2W_zero`),
   and the final items that normalise to `S (S S yᵢ) (S (S S yᵢ))`. The probe follows this chain concretely for `j ≤ 3`,
   `b ≤ 6` with real reduction (each claimed head reduction checked; each peel position checked to hold the same item index
   on both sides; the final items checked to be the claimed distinct normal forms), and prints the chain as a Lean-style
   proof plan (which lemma at which step, which item index). Its tests pin the chain length `b + 3 + [j = 0]` and the final
   normal forms for the checked range. This is Task 1; it is the proof plan Task 2 implements, and it must say precisely
   which position is peeled at each step (the item of `l(Z, W)` that carries `W`, i.e. slot `sW`, until the countdown ends,
   then the slot that exposes `y`).
2. **The Lean theorem** (`Universality/TwinSep.lean`, new): `Layer2Round twin₁ (lOf lsym₁) q` and `Layer2Round twin₂ … q`
   instances by `decide` through `Layer2Round.ofSym` (the `yS`/`yC` emitted pattern; the probe emits the literals);
   `saw2W_twin_countdown` (the countdown lemma, by induction on `b` — ruled admissible: `b` is the engine family's cycle
   index, a numeral parameter of concrete terms, not a symbolic tower height of the certificate language); the separation
   `saw2F_twin_sep (j b : Nat) : ¬ Joinable (saw2F j b twin₁) (saw2F j b twin₂)` assembled from the chain, ending with a
   `twin_ne`-style normal-form mismatch (`stepOnce_none_normal rfl` for the two exposure normal forms, `Joinable.steps_nf`,
   `NormalForm.steps_eq`, `decide` on inequality). Pins: `saw2F_twin_sep` (`[propext, Quot.sound]`). **Fallback (ruled):** if
   the general-`b` proof stalls after the builder's honest effort (≈ 2 days), deliver `saw2F_twin_sep_b` for `b ∈ {1, 2, 3}`
   and all `j` (explicit chains), pinned, and record exactly where the induction failed.
3. **Write-up**: notes §36 (the theorem, its method and its meaning — a C30 instance family, what it does and does not say
   about C32/C30; the (H8) result as C31 evidence with the precise statement of the newly covered region, the filters'
   soundness argument, and the weak join stage; the queue), `CONJECTURES.md` (Stage 443 entry; a C31 evidence line citing
   H8; C32 unchanged), `STATUS.md`, `LAB_NOTEBOOK.md`, the memory file.

## Non-goals / anti-goals

- Not C32, not C30; no residual tracking; no general exposure lemma.
- No change to `Twins.lean`, `Sawtooth2.lean`, `Certificates.lean` beyond nothing (new module only; the `Layer2Round` instances
  live in the new module); no extension of the H8 search.
- No claim that the family is "the" obstruction to C30; it is the first proved separation of a family whose INF-agreement depth grows without bound (that growth is the G7 scratch law; the theorem is non-convertibility).

## Constraints

- Axioms `[propext, Quot.sound]` only; no `sorry`, `native_decide`, `Classical`; induction only on the family index `b` (and
  on `j` if the reset needs it), never on a symbolic tower parameter; instances by `decide`.
- Probes single-process, memory-disciplined (hash-consed stores reset per item; ≤ 3,000 head steps; capped rendering); the
  new test file < 1.5 GB alone.
- Committed Stage 437–442 artefacts unchanged.

## The mathematics as decided

Two head-divergent engines are joinable only if their aligned items are joinable (`joinable_apps_of_noHnf`); peeling the
item that carries the W-term follows the countdown `W(b) → W(b−1) → … → W(0)`, each step a head reduction of the item to
an engine-headed spine whose aligned items are again comparable; after `b` steps `W(0)` yields the items `y (S S y) Z` and
`y Z (y (S S y) Z)`, where the twin appears applied in every item but one position whose head reduction exposes `S (S S y)
(S (S S y))`, a normal form in which the twin is unapplied — distinct for `y₁` and `y₂` because the twins are distinct
normal forms. The chain is finite for each `b` and its length grows with `b`, so the INF agreement depth of the family is
unbounded while each member is separated by a finite argument: exactly what a C30 proof needs in general and what C32's
branch (b) asserts for twins.

## Expected result

`saw2F_twin_sep` for all `j, b` (or the ruled fallback); the C31 evidence recorded; no census figure changes.

## What is left to the builder

The exact chain (Task 1 derives it); `q` and `lsym` for the twins; the countdown lemma's statement; how the exposure item
index is chosen at each step; the §36 prose.
