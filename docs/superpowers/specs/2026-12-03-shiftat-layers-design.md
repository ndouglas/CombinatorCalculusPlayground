# Stage 436: `ShiftAt` — the layered shift theory and the engine-shift certificate rule (design)

Status: implemented by plan docs/superpowers/plans/2026-12-03-shiftat-layers.md (with its Task 3b amendment, the
`q = 2` layered route `checkLayersW` / `Layer2Slots.ofWLayers`, which this design omitted; write-up: notes §29). Stage (A1) of the next-stage queue (notes §27/§28; the user's "Let's do B, then check those two rules",
2026-12-03). Written by the controller under the Stage 433 autonomy ruling; branch `layer2-rules` on `main` (fbc06f6,
Stages 433–435 merged). Builds on Theorem S″ (`Universality/Sawtooth2.lean`, notes §28) and the certificate checker
(`Universality/Certificates.lean`, notes §27). Source of the analysis: the rules research of 2026-12-03 (scratch
`rules_report.md`; condensed in notes §28 "What remains").

## Intent and the why

After Stage 435, a trailing argument `y` with the round property is covered when one certificate exists: a slot
certificate at distance `q − 2` (q ≥ 3) or a direct W-base certificate (q = 2). The rules research found two sound
ways to get more, both using nothing but the engine's own rounds: (R2) rounding one side twice turns a distance-`2`
slot certificate into the base case; (engShift) a pair `Z a⃗` versus `Z' a⃗'` whose heads are the two engine atoms and
whose argument-count gap has a residue mod `q` with an already-proved shift lemma is refutable outright. Both are
instances of one theory: **`ShiftAt y d`** — "no engine of cycle index ≥ 1 is convertible with another under exactly
`d` extra items" — which is closed under `d ↦ d + q` (one more round) and under `d ↦ q − d` (two rounds against one),
is proved from a slot certificate at distance `d` (the Stage 434 argument, now for any `d`), and gives the base case
of the W-reading at `d = q − 2`. The checker gains one rule, `engShift`, sound under the valuation that Stage 435's
constructors already use (the two engine atoms are engines of cycle index ≥ 1), with the distances proved so far as
a parameter; certificates are checked in layers, each layer allowed to use the distances the previous ones proved.

Expected coverage (rules research, depth 7, ≤ 12 leaves): 234 more of the 801 uncovered `y` (51 by the `q − d`
closure alone, 183 by `engShift`), 97.6 % → 98.3 %; the remaining 567 need a head-divergence theory for the
divergent sub-engines (stage (A2), surveyed in parallel). No new term ≤ 16 leaves is affected: all 40 census `y` are
already covered, so this stage changes the theory and the census, not the per-term instances.

## Goals

1. **`ShiftAt` and its closure** (`Sawtooth2.lean`, generic section under `hR`):
   ```
   def ShiftAt (y : Term) (d : Nat) : Prop :=
     ∀ j b j' b' (ds : List Term), 1 ≤ b → 1 ≤ b' → ds.length = d →
       ¬ Joinable (saw2F j b y) (apps (saw2F j' b' y) ds)
   theorem shiftAt_add_q (hR) (hd : ShiftAt y d) : ShiftAt y (d + q)          -- one round of the shorter side
   theorem shiftAt_symm  (hR) (hd : ShiftAt y d) (h0 : 0 < d) (hdq : d < q) : ShiftAt y (q - d)
                                                                           -- two rounds of the shorter side against one
   theorem shiftAt_of_mismatch (hR) (s d) (hs : s + d < q) (hmis : ∀ j b j' b', 1 ≤ b → 1 ≤ b' →
       ¬ Joinable ((l (saw2F j b y) (saw2W b y (saw2F j b y))).getD s S)
                  ((l (saw2F j' b' y) (saw2W b' y (saw2F j' b' y))).getD (s + d) S)) : ShiftAt y d
                                                                           -- saw2_shift, for any d (1 ≤ d ≤ q − 1)
   ```
   `hmis` is stated over **engines only** (`saw2_shift` only ever uses it there; the old ∀ `Z Z'` form implies it, so
   `ofShift`/`ofMismatch`/the hand instances are unchanged). This matters because `engShift` is sound only under the
   engine valuation, so a layer whose certificate uses `engShift` can discharge the engine form and nothing stronger.
   ```
   theorem Layer2Slots.ofShiftAt (hR) (hq : 3 ≤ q) (h : ShiftAt y (q - 2)) : Layer2Slots y l q
   ```
   `saw2_shift` and `Layer2Slots.ofShift` are restated through these (`ofShift = ofShiftAt ∘ shiftAt_of_mismatch` at
   `d = q − 2`); `ofMismatch` and the hand instances are unchanged in statement. Every Theorem S′/S″ statement unchanged.
   Proof of `shiftAt_symm`: from `Z ~ Z' ds` (`|ds| = k`, `0 < k < q`), round `Z'` once and `Z` twice
   (`saw2F_round_any` twice), then `joinable_apps_of_headSteps` with `T := Z' ds` (`E := Z₁'`, `l₁ := l' ++ ds`,
   length `q + k`), `U := Z` (`F := Z₂`, `ds₁ := take (q − k) l₂`, `ds₂ := drop (q − k) l₂ ++ l₁`): it yields
   `Joinable Z₁' (Z₂ · take (q − k) l₂)`, refuted by `hd` (`|take (q − k) l₂| = q − k`; both engines have cycle index
   ≥ 1). Proof of `shiftAt_add_q`: round the shorter side once and peel `q` items. Proof of `ofShiftAt`: the Stage 435
   base-case argument up to `Z ~ Z' · take (q − 2) l'`, then `h`.
2. **The `engShift` rule** (`Certificates.lean`):
   - `Cert` gains `| engShift`; `checkCert` gains a first parameter `D : List Nat` (threaded through recursion
     unchanged) and the clause
     ```
     | .engShift => match sKind 200 x, sKind 200 x' with
       | some (.div h as), some (.div h' as') =>
           h < 2 && h' < 2 && D.contains ((max as.length as'.length - min as.length as'.length) % q)
       | _, _ => false
     ```
     where `q` is a further parameter of `checkCert` (the round length; `lsym.length` in every use). `D` never
     contains `0`.
   - `checkCert_sound_gen` gains the hypothesis
     `hE : ∀ d ∈ D, ∀ (h h' : Nat) (as as' : List Term), h < 2 → h' < 2 → (max as.length as'.length - min as.length
     as'.length) % q = d → ¬ Joinable (apps (σ h) as) (apps (σ h') as')` and the one new case.
   - A new instance `checkCert_sound_eng (hR) (hy) (hy') (hlv) (hl) (hD : ∀ d ∈ D, ShiftAt y d) (fuel) (c) (x x')
     (hc : checkCert D q ysym lsym fuel x x' c = true) (j b j' b') (hb : 1 ≤ b) (hb' : 1 ≤ b') :
     ¬ Joinable (subst (σc y b b' (saw2F j b y) (saw2F j' b' y)) x) (subst (σc y b b' (saw2F j b y) (saw2F j' b' y)) x')`
     — the `σc` valuation specialised to engines, with `q = lsym.length` tied to the round — discharges `hE` by
     `joinable_apps_of_noHnf` (both engines `NoHnf`), `shiftAt_add_q` iterated (the gap is `d + m q`), symmetry for
     the order of the two sides, and `hD`. The existing `checkCert_sound` (arbitrary `Z Z'`) stays for `D = []`
     (`hE` is vacuous), so `ofShiftCert`/`ofWCert` keep their proofs; the layered constructor uses `_eng`.
     `engShift` is a leaf rule (no fuel, no recursion): the soundness induction takes it as a new base case.
   - All existing certificates stay valid with `D = []` (the new clause is the only use of `D`); the existing
     constructors `ofShiftCert`, `ofWCert` pass `D := []` and keep their call shapes (the `(by decide)` proofs in the
     generated files are regenerated only if a signature changes — the builder keeps the emitted call shapes stable
     or regenerates `Sawtooth2Y.lean` once; `Sawtooth2Terms*` are untouched).
3. **Layered certificates** (`Certificates.lean`):
   ```
   def closeD (q : Nat) (D : List Nat) (d : Nat) : List Nat     -- insert d and q − d (each in 1 … q − 1), dedup
   def checkLayers (ysym) (lsym) (q : Nat) : List Nat → List (Nat × Nat × Cert) → Bool
     | D, [] => D.contains (q - 2)
     | D, (d, s, c) :: rest =>
         (1 ≤ d && d ≤ q - 1 && s + d < q &&
          checkCert D q ysym lsym 7 (leftSlot lsym s) (rightSlot lsym (s + d)) c) && checkLayers (closeD q D d) rest
   theorem Layer2Slots.ofLayers (hR) (ysym) (hy) (hy') (hlv) (hq : 3 ≤ q) (certs : List (Nat × Nat × Cert))
       (hc : checkLayers ysym lsym q [] certs = true) : Layer2Slots y (lOf lsym) q
   ```
   Soundness: induction over `certs` with the invariant `∀ e ∈ D, ShiftAt y e` (`closeD` is sound by
   `shiftAt_symm`); each layer's certificate gives `ShiftAt y d` by `shiftAt_of_mismatch` + `checkCert_sound` with
   that `D`; the end gives `ofShiftAt`. `ofShiftCert` becomes the one-layer case (kept as a thin wrapper or replaced
   in the emitter — builder's choice, with the generated file regenerated once if replaced).
4. **Probe `probes/stage436_shiftat.py`** (imports `stage434_certs`, `stage435_wbase`): the Python twin of the new
   `checkCert` (a COPY of Stage 434's `check_cert`/`_search` with the `D`, `q` parameters and the `engShift` clause —
   checked before the `fuel == 0` early return, as in Lean — rather than an edit of the shared `stage434_certs.py`,
   whose tests pin the old behaviour) and of `checkLayers`/`closeD`; a layered search `certify_layers(ystr)`: `D := ∅`; repeat — for
   each `d ∈ 1 … q − 1` not yet in `D`, search a certificate (depth ≤ 7) for some `s < q − d` with the current `D`
   (the search gains the `engShift` move); add every `d` found, close under `q − d`; until no change; success iff
   `q − 2 ∈ D`; the emitted certificate list is the layers in the order found. `certify2(ystr)`: Stage 435's
   `certify1` first (route `shift`/`direct`), then `certify_layers` (route `layers`). `census N` with the new
   criterion (classes `ok:shift`, `ok:direct`, `ok:layers`, `uncertified`). Tests: the twin rejects altered layered
   certificates (a wrong `d`, a wrong residue, a layer moved before the one it depends on); `closeD` symmetric; the
   40 census `y` still certified by `certify1` (no change); three named `y` from the rules research certified by
   `layers` only (one via `q − d` closure, two via `engShift`; the builder picks them from a `census 10` run and
   pins them); `census 7` counts pinned. Output `probes/stage436_shiftat.out` with the `census 12` summary appended
   once (expected: 32,300 + 234 covered; report the actual).
5. **Instances:** none new (no census `y` needs layers). `Audit.lean` Stage 436 block: `ShiftAt` lemmas, `ofShiftAt`,
   `Layer2Slots.ofLayers`, `checkCert_sound` (new statement); every axiom print `[propext, Quot.sound]`.
6. **Write-up:** notes §29 (the `ShiftAt` theory, the rule, the layered search, the census numbers, what remains:
   the divergent sub-engines → stage (A2)); CONJECTURES, STATUS, LAB_NOTEBOOK; the §28 "What remains" paragraph gets a
   marker; the next-stage queue: (A2) only.

## Non-goals / anti-goals

- Rule (i) (divergent-stream comparison) in any form; a head-divergence theory for sub-engines (stage (A2)).
- New per-term instances; anything beyond the `y`-census numbers; C30/C31 in general.
- Anti-goal: an `engShift` rule that fires on residue `0`, or a valuation hypothesis the constructors cannot
  discharge (`checkCert_sound`'s `hD` must be met by `checkLayers`' invariant, nothing else).

## Constraints

As Stages 433–435: Lean `v4.28.0`, no Mathlib, axioms `[propext, Quot.sound]`, pins in `Audit.lean`, `lake build` clean
at every commit, pytest green (suite 50 + new tests), probes single-process; the 12-leaf census (~3–5 min) runs once
for the write-up, never in tests. The generated instance files build in the Stage 435 budget.

## The mathematics as decided

### 1. `ShiftAt` is the right object

`saw2_shift` (Stage 435) is `ShiftAt y (q − 2)` proved from one slot certificate; `saw2_wreading`'s base case needs
exactly `ShiftAt y (q − 2)`. The two closure lemmas are the two sound rules: `shiftAt_add_q` is the "count modulo
`q`" of engShift, `shiftAt_symm` is R2 (a distance-`2` certificate gives `ShiftAt 2`, hence `ShiftAt (q − 2)`). The
residue `0` is genuinely false (`ShiftAt y 0` fails by reflexivity, `j = j'`, `b = b'`, `ds = []`; and `saw2F_round`, `F(j+1, b, y) ~ F(j, b, y) · l`, refutes `ShiftAt y q`), so `closeD` never inserts `0` or
`q`, and `engShift` requires the residue to be in `D`.

### 2. Soundness of `engShift` under `σc`

Under `σc y b b' Z Z'` with `Z = saw2F j b y`, `Z' = saw2F j' b' y`, `1 ≤ b, b'`: for `x = sapps (var h) as`,
`x' = sapps (var h') as'` with `h, h' < 2` after `sKind` (symbolic head steps are head steps of the instance,
`sHeadStepsN_sound`), `Joinable (subst x) (subst x')` gives, by `joinable_apps_of_noHnf` with the drop alignment,
`Joinable (σ h) (apps (σ h') (take k as'))` where `k = |as'| − |as|` (or the mirror image), and `ShiftAt y k` refutes
it; `k = d + m q` with `d ∈ D` by `shiftAt_add_q` iterated `m` times. Both `σ h`, `σ h'` are engines of cycle index
≥ 1, as `ShiftAt` requires. The case `h = h'` is included (`j' = j`, `b' = b`).

### 3. Layering is acyclic by construction

`checkLayers` threads `D` left to right: a layer's certificate may use only distances proved by earlier layers. The
invariant `∀ e ∈ D, ShiftAt y e` holds initially (`D = []`) and is preserved by `closeD` (`shiftAt_symm`) and by each
layer (`shiftAt_of_mismatch` with `checkCert_sound` at the current `D`).

## What is left to the builder

- Whether `checkCert`'s new parameters are explicit arguments or a small structure; the exact `omega` bookkeeping of
  the alignments; the names of helper lemmas.
- Whether `ofShiftCert` stays as a wrapper (no regeneration) or the emitter switches every `y` to `ofLayers`.
- The three pinned `layers`-only `y` and the `census 7` counts (from the probe's own runs).
