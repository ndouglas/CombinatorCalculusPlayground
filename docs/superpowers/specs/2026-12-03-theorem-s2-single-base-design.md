# Stage 435: Theorem S″ — Theorem S′ for `q ≥ 2` with a single base-case hypothesis (design)

Status: implemented by plan docs/superpowers/plans/2026-12-03-theorem-s2-single-base.md (write-up: notes §28). Chosen by the user on 2026-12-03 ("Let's do B, then check those two rules"); written by the controller
under the Stage 433 autonomy ruling (built on the unmerged branches `layer2-sawtooth` → `layer2-certificates`; this
stage on `layer2-q2`). Builds on Theorem S′ (`Universality/Sawtooth2.lean`, notes §26) and the symbolic certificates
(`Universality/Certificates.lean`, notes §27).

## Intent and the why

Theorem S′ excludes the `q = 2` family (`y = S S (S S c)`, 3 of the 794 open sawtooths of rows 12–16, and 5,938 of the
33,101 round-property `y` with ≤ 12 leaves — 18 %) because its reading is a *shift by `q − 2`*, which is zero for
`q = 2`. Reading the Lean proof again shows where `q ≥ 3` is really used: the slot-mismatch hypothesis
`Layer2Slots.mismatch` enters only through `saw2_shift`, and `saw2_shift` is called only once — in the base case of the
W-reading (`saw2_wreading`, `m = 0`), where `W(0, y, Z) ⟶h⁵ Z [2 items]` is compared with `W(1, y, Z') ⟶h* Z' [q items]`
and the `q − 2` surplus items are pushed into one more round of the engines. Everything else (`saw2_same_cycle`,
`saw2_engines_nonperiodic`, `saw2_no_recurrence`, `saw2_blocks_nonperiodic`, `saw2_nonperiodic_mul`,
`saw2_nonperiodic`) needs only `q ≥ 1`.

Two consequences. (1) Of the `q − 1` slot certificates Stage 434 checks per `y`, only the one at distance `d = q − 2`
is used; 401 of the 579 round-property `y` (≤ 12 leaves) that Stage 434's search left uncertified have exactly that
one certificate. (2) For `q = 2` the base case can be certified *directly*: the pair `W(0, y, Z)` versus `W(1, y, Z')`
is a symbolic pair the Stage 434 checker already speaks (left: the `saw2W_zero` reduct in `var 0`; right: the W-atom
`var 3`), and the search finds a depth-5 certificate for the census's `q = 2` `y` (and for 663 of the 714 `q = 2` `y`
with ≤ 10 leaves). So: replace `Layer2Slots.mismatch` by the single hypothesis the proof uses, give it two certified
routes, and Theorem S′ becomes Theorem S″ for every `y` with the round property and `q ≥ 2` — covering all 794 open
sawtooths of rows 12–16.

## Goals

1. **`Layer2Round.q3` becomes `q2 : 2 ≤ q`.** Of the five uses of `hR.q3` in `Sawtooth2.lean` (`saw2F_noHnf`,
   `saw2_shift`, the `saw2_wreading` base case, `saw2C_block`, `saw2_nonperiodic_mul`), four need only `q ≥ 1` or
   `q ≥ 2` and the fifth is the base case this design replaces; adapt them. The three places that set the field
   change too: `holdRound`, `compRound` (`by decide`) and `Layer2Round.ofSym` in `Certificates.lean`, whose
   hypothesis `hq : 3 ≤ q` becomes `hq : 2 ≤ q` (without this the `q = 2` `y` gets no `Layer2Round`).
2. **`Layer2Slots` becomes the base case.** The single field
   `wbase : ∀ j b j' b', 1 ≤ b → 1 ≤ b' → ¬ Joinable (saw2W 0 y (saw2F j b y)) (saw2W 1 y (saw2F j' b' y))`.
   `saw2_wreading`'s base case is `hS.wbase`; the old base-case argument becomes a constructor
   `Layer2Slots.ofMismatch (hR) (hq : 3 ≤ q) (hM : Layer2Mismatch y l q)` where `Layer2Mismatch` is the old structure
   (`mismatch` for every `d`, kept so that the hand instances `holdSlots`, `compSlots` need only a rename), and more
   finely `Layer2Slots.ofShift (hR) (hq : 3 ≤ q) (s) (hs : s + (q - 2) < q) (hmis : ∀ b b' Z Z', … ¬ Joinable
   ((l Z (saw2W b y Z)).getD s S) ((l Z' (saw2W b' y Z')).getD (s + (q - 2)) S))` — the one-distance version
   (`saw2_shift` restated with `ds₁.length = q - 2`, or kept general under `hmis`). Every theorem statement of Theorem
   S′ is unchanged (weaker hypotheses ⇒ stronger theorems).
3. **Two certified routes in `Certificates.lean`.**
   - `Layer2Slots.ofShiftCert hR ysym hy hy' hlv (hq : 3 ≤ q) (s : Nat) (c : Cert)
     (hc : (decide (s + (q - 2) < q) && checkCert ysym lsym 7 (leftSlot lsym s) (rightSlot lsym (s + (q - 2))) c) = true)`
     — one slot certificate at distance `q − 2` (replaces `checkSlots`/`Layer2Slots.ofCerts`).
   - `Layer2Slots.ofWCert hR ysym hy hy' hlv (c : Cert) (hc : checkCert ysym lsym 7 (wbaseLeft ysym) (.var 3) c = true)`
     with `wbaseLeft ysym := sapps (.var 0) [ysym (S S ysym) (var 0), ysym (var 0) (ysym (S S ysym) (var 0))]`, the
     symbolic reduct of `saw2W_zero` (`W(0, y, Z) = c y Z ⟶h⁵ Z (y (S S y) Z) (y Z (y (S S y) Z))`), and a lemma
     `wbaseLeft_subst : subst (σc y b b' Z Z') (wbaseLeft ysym) = apps Z [app (app y (app (app S S) y)) Z,
     app (app y Z) (app (app y (app (app S S) y)) Z)]` (from `hy`, `hy'`). Soundness: `checkCert_sound` at `b = 1`,
     `b' = 1` (so `subst σc (.var 3) = saw2W 1 y Z'`), `Z := saw2F j b y`, `Z' := saw2F j' b' y`, then
     `Joinable.of_steps (saw2W_zero …)` transfers the refutation to `saw2W 0 y Z`.
   - `checkSlots`, `checkSlots_spec`, `Layer2Slots.ofCerts` are removed (their pins too).
4. **Probe `probes/stage435_wbase.py`** (imports `stage434_certs`): for every `y` of the Stage 434 table (40, now
   including the `q = 2` `y`), the one certificate it needs — the shift certificate at `d = q − 2` if `q ≥ 3` (the
   Stage 434 search restricted to that distance), else the direct W-base certificate (`find_cert` on
   `(wbase_left(ysym), 'v3')`); a `census N` mode classifying every closed `y` with ≤ N leaves (the scratch census of
   2026-12-03, with the new criterion: round property, both slots, `q ≥ 2`, and one certificate by either route — the
   direct route is tried for every `y` without a shift certificate); emitters `emit-y` / `emit-terms` producing the
   new instance shapes (one certificate per `y`; `yNNS := Layer2Slots.ofShiftCert … (by decide)` or
   `Layer2Slots.ofWCert … (by decide)`); all 794 distinct terms kept. Tests: the 40 certificates re-checked by the
   Python twin and rejected when altered; the `q = 2` `y`'s direct certificate has depth 5; the hold-out's shift
   certificate is at `d = 1`, the companion's at `d = 3`; `census 7` reproduces fixed small counts; the term table
   has 794 rows with a verified prefix each (sample of the stream check as Stage 434).
5. **Generated instances regenerated:** `Universality/Sawtooth2Y.lean` (40 `y`), `Universality/Sawtooth2Terms/RowNN.lean`
   and `Sawtooth2Terms.lean` (794 terms; `allTerms_length = 794`; `rows12_16_no_recurrence` now literally every open
   sawtooth of rows 12–16); the hand instances in `Sawtooth2.lean` adapted (`holdSlots`, `compSlots` via `ofMismatch`
   or restricted to `d = q − 2`); `Audit.lean` pins updated (new: `Layer2Slots.ofShiftCert`, `Layer2Slots.ofWCert`,
   `Layer2Slots.ofMismatch`, `wbaseLeft_subst`; removed: `Layer2Slots.ofCerts`; `saw2_shift` stays pinned if it stays
   a lemma, else its pin goes); every axiom print `[propext, Quot.sound]` or `[propext]`. The three new terms
   renumber the later `tNNNN` (the emitter sorts by leaf count): the emitted cross-checks (hold-out, companion) and the
   `Audit.lean` comments naming them are regenerated/updated, not assumed.
7. **The Stage 434 emitters are retired:** once `checkSlots`/`Layer2Slots.ofCerts` are gone, `stage434_certs.py`'s
   `emit-y`/`emit-terms` would write Lean that does not compile. Its CLI modes `emit-y`/`emit-terms` exit with a
   message pointing to `stage435_wbase.py`; the functions stay (the Stage 434 tests that use them keep passing);
   `stage434_certs.out` is unchanged committed evidence.
6. **Write-up:** notes §28 (Theorem S″: the single base case; the `q = 2` reading as the direct certificate; the
   coverage numbers of the `y`-census under the new criterion through 12 leaves; what remains: the `y` without either
   certificate — rules (i) and (ii) of the 2026-12-03 reconnaissance), CONJECTURES, STATUS, LAB_NOTEBOOK, memory;
   the Stage 434 notes get a one-line marker ("only `d = q − 2` is used — see §28"). The write-up squares the old
   scratch note that the `q = 2` family's "same-cycle engines do not separate within 300,000 nodes" with the theorem:
   that was a breadth-first budget (the separation lies `b` tower storeys plus one reset deep), not evidence of a
   recurrence. The `census` mode's numbers through 12 leaves are run once for the write-up (they use the new
   criterion, so they differ from the scratch census by design: shift-only and direct certificates now count); the
   `census 7` test pins the probe's own counts after a one-time sanity check against the scratch census classes
   (`round:hnf`, `round:Whead`, `round:limit`, `slots:noH`, `slots:noW` must agree exactly, the certified/uncertified
   split may not).

## Non-goals / anti-goals

- Rules (i) (divergent-stream comparison) and (ii) (non-self-prefixing) — the next stage; the `y` lacking either
  certificate stay uncovered and are counted.
- The 3-leaf-layer engine (Theorem S); C30/C31 in general; anything beyond the `y`-census numbers.
- Anti-goal: keeping `checkSlots` alive "for compatibility" — the per-`d` list was overkill and goes.

## Constraints

As Stages 433–434: Lean `v4.28.0`, no Mathlib, axioms `[propext, Quot.sound]`, pins in `Audit.lean`, `lake build`
clean at every commit, probes single-process (the term table is seconds; the census through 12 leaves is ~3 minutes
and is run once for the write-up, not in the tests), pytest green (suite 41 + new tests). Generated files build in
the Stage 434 budget (Row16 ≈ 15 s).

## The mathematics as decided

### 1. Where `q ≥ 3` was used

`Layer2Slots.mismatch` → `saw2_shift` (only use) → `saw2_wreading` base case (only use). The base case compares
`W(0, y, Z) ⟶h⁵ Z [a, b]` (`saw2W_zero`) with `W(1, y, Z') ⟶h* Z' (l Z' (W(0, y, Z')))` (`saw2W_succ`): peeling the
last two items leaves `Z ~ Z' · take (q − 2) l'`, and `saw2_shift` rounds both engines once more
(`saw2F_round_any`) to pair slot `s` of the new block with slot `s + (q − 2)`. For `q = 2` there is no surplus and the
pair is `Z ~ Z'` with two aligned item pairs — refutable only by looking inside the items, which is what a direct
certificate does (for the census `y`: `unfoldR [peel 1 (peel 1 (peel 0 (peel 0 hnfVsDiv)))]`).

### 2. The new hypothesis and its two routes

```
structure Layer2Slots (y) (l) (q) : Prop where
  wbase : ∀ j b j' b', 1 ≤ b → 1 ≤ b' → ¬ Joinable (saw2W 0 y (saw2F j b y)) (saw2W 1 y (saw2F j' b' y))

structure Layer2Mismatch (y) (l) (q) : Prop where        -- the old Layer2Slots, verbatim
  mismatch : ∀ d, 1 ≤ d → d ≤ q - 1 → ∃ s, s + d < q ∧ ∀ b b' Z Z', … ¬ Joinable (slot s) (slot (s + d))

theorem Layer2Slots.ofShift (hR : Layer2Round y l q) (hq : 3 ≤ q) (s : Nat) (hs : s + (q - 2) < q)
    (hmis : ∀ b b' Z Z', 1 ≤ b → 1 ≤ b' → NoHnf Z → KFree Z → NoHnf Z' → KFree Z' →
      ¬ Joinable ((l Z (saw2W b y Z)).getD s S) ((l Z' (saw2W b' y Z')).getD (s + (q - 2)) S)) :
    Layer2Slots y l q                                     -- the old base-case proof, d := q − 2
theorem Layer2Slots.ofMismatch (hR) (hq : 3 ≤ q) (hM : Layer2Mismatch y l q) : Layer2Slots y l q
```

`saw2_shift` stays (generic section, under `hmis`-shaped hypotheses rather than `hS`), or is inlined into `ofShift`;
the builder decides, keeping it provable as it is now.

### 3. The direct certificate

`wbaseLeft ysym` as in Goal 3. The pair `(wbaseLeft ysym, .var 3)` under `σc y 1 1 Z Z'`: left is
`apps Z [y (S S y) Z, y Z (y (S S y) Z)]` (closed `ysym` substitutes to `y` by `subst_closed`), right is
`saw2W 1 y Z'`. `checkCert_sound` needs `1 ≤ b`, `1 ≤ b'`: take both `1`. The W-atom `var 3` unfolds by `wAlts`'s
`k = 0` rule (one round, `saw2W_succ` with `m = 0`), giving `Z' (l Z' (var 5))` with `var 5 ↦ saw2W 0 y Z'` — exactly
`W(1, y, Z') ⟶h* Z' (l Z' (W(0, y, Z')))`. Nothing in the checker changes.

### 4. The probe's one-certificate search

For `q ≥ 3`: `find_cert` over `s = 0 … q − (q − 2) − 1 = 1` at distance `q − 2` (first success). If none, or if
`q = 2`: `find_cert(ysym, lsym, wbase_left(ysym), 'v3')`. A `y` is certified if either succeeds. Emitted shape per `y`:
`yNNcert : Nat × Cert` (shift, `s` and `c`) or `yNNcert : Cert` (direct), and `yNNS` by the matching constructor.

## What is left to the builder

- Whether `saw2_shift` is kept as a lemma or folded into `ofShift`; names of the small helper lemmas.
- The exact `decide`/`rfl` shapes in the emitted files (as Stage 434: `by decide` on the checker, `rfl` on literals).
- Test sample sizes (as Stage 434).
