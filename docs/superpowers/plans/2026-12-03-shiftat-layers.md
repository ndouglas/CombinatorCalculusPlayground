# `ShiftAt` layers Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Make the engine's shift lemma a first-class theory (`ShiftAt y d`, closed under `d + q` and `q − d`), add
the `engShift` certificate rule and layered certificate checking, and measure the gain on the 12-leaf `y`-census.

**Architecture:** `Sawtooth2.lean` gets `ShiftAt` and its three lemmas and restates `saw2_shift`/`ofShift` through
them; `Certificates.lean` threads `D : List Nat` and `q` through `checkCert`, adds the `engShift` leaf rule, the
engine-valuation soundness instance `checkCert_sound_eng`, and `closeD`/`checkLayers`/`Layer2Slots.ofLayers`; a new
probe `stage436_shiftat.py` copies the Stage 434 checker/search with the new rule, runs the layered search, the census,
and emits a small Lean example file that checks three layered certificates by `decide`.

**Tech Stack:** Lean 4 `v4.28.0` (no Mathlib, `lake build`), Python 3 probes (`python3 -m pytest probes/ -q`).

**Spec:** `docs/superpowers/specs/2026-12-03-shiftat-layers-design.md`

## Global Constraints

- Axioms of every pinned theorem `[propext, Quot.sound]` or `[propext]`; no `sorry`, `native_decide`, `Classical`;
  pins in `CombinatorCalculusPlayground/Audit.lean` (new Stage 436 block after the Stage 435 block).
- `lake build` clean at every commit; pytest green at every commit (50 before this plan).
- Every Theorem S′/S″ statement unchanged; `Layer2Slots.ofShift`, `ofMismatch`, `ofShiftCert`, `ofWCert` keep their
  signatures; the generated files `Sawtooth2Y.lean`, `Sawtooth2Terms*.lean` are NOT regenerated and must keep
  compiling (the `(by decide)` call shapes stay).
- `checkCert`'s existing rules behave identically for `D = []`; `engShift` never fires on residue `0`; `closeD` inserts
  only values in `1 … q − 1`.
- Probes single-process; the 12-leaf census (~3–5 min) is run once for the write-up, never in tests.
- Branch `layer2-rules`, worktree `~/.config/superpowers/worktrees/CombinatorCalculusPlayground/layer2-rules`.

## Review Focus

- A layered certificate list in the wrong order (a layer using a distance proved by a LATER layer) must be rejected by
  both twins. (Task 3 test `test_layers_out_of_order_rejected`; Task 2's `checkLayers` threads `D` left to right.)
- `engShift` on a pair whose gap residue is `0` or not in `D` must be rejected. (Task 3 test
  `test_engshift_residue_rejected`; Task 2 clause.)
- `engShift` where one head is a W-atom (var ≥ 2), not an engine atom, must be rejected. (Task 3 same test; Task 2
  clause `h < 2 && h' < 2`.)
- `closeD q D d` with `d = q − d` (q even, d = q/2) inserts one value, no duplicate; with `d ≥ q` inserts nothing.
  (Task 3 test `test_closeD`.)
- The three `layers`-only `y` must fail `certify1` and pass `certify2` with route `layers`, and their emitted Lean
  examples must close by `decide`. (Task 3 tests + Task 3 step 7 Lean file.)

---

### Task 1: `ShiftAt` in `Sawtooth2.lean`

**Files:**
- Modify: `CombinatorCalculusPlayground/Universality/Sawtooth2.lean` (the reading section: `saw2_shift` ≈ line 388,
  `Layer2Slots.ofShift`, `ofMismatch`; add the `ShiftAt` block before `saw2_shift`)
- Modify: `CombinatorCalculusPlayground/Audit.lean` (Stage 436 block)

**Interfaces:**
- Consumes: `saw2F_round_any hR j b hb : ∃ j₁ b₁, 1 ≤ b₁ ∧ HeadSteps (saw2F j b y) (apps (saw2F j₁ b₁ y) (l … ))`,
  `joinable_apps_of_headSteps`, `saw2F_noHnf`, `hR.length`, `List.take_append_drop`.
- Produces (all in the generic section under `hR : Layer2Round y l q`, before `variable (hS)`):
  - `def ShiftAt (y : Term) (d : Nat) : Prop := ∀ j b j' b' (ds : List Term), 1 ≤ b → 1 ≤ b' → ds.length = d →
    ¬ Joinable (saw2F j b y) (apps (saw2F j' b' y) ds)`
  - `theorem shiftAt_add_q (hd : ShiftAt y d) : ShiftAt y (d + q)`
  - `theorem shiftAt_symm (hd : ShiftAt y d) (h0 : 0 < d) (hdq : d < q) : ShiftAt y (q - d)`
  - `theorem shiftAt_of_mismatch (s d : Nat) (hs : s + d < q) (hmis : ∀ j b j' b', 1 ≤ b → 1 ≤ b' →
    ¬ Joinable ((l (saw2F j b y) (saw2W b y (saw2F j b y))).getD s S)
    ((l (saw2F j' b' y) (saw2W b' y (saw2F j' b' y))).getD (s + d) S)) : ShiftAt y d`
  - `theorem Layer2Slots.ofShiftAt (hq : 3 ≤ q) (h : ShiftAt y (q - 2)) : Layer2Slots y l q`
  - `saw2_shift` restated as `shiftAt_of_mismatch` applied (keep the name as a one-line alias with its current
    signature if the Stage 435 Audit pin's statement must stay; otherwise retarget the pin); `Layer2Slots.ofShift :=
    ofShiftAt hq (shiftAt_of_mismatch s (q - 2) hs (fun j b j' b' hb hb' => hmis b b' _ _ hb hb' (saw2F_noHnf hR _ _)
    (saw2F_kfree _ _ hR.kfree) (saw2F_noHnf hR _ _) (saw2F_kfree _ _ hR.kfree)))` — same signature as today.

- [ ] **Step 1: Write the block.** `ShiftAt`, the three lemmas, `ofShiftAt`, restate `saw2_shift`/`ofShift`
(`ofMismatch`, `holdSlots`, `compSlots` unchanged). Proof sketches: spec §1 (and the builder check's simpler
`shiftAt_symm`: round `Z` once, peel `ds` against `drop d l₁`, obtaining `Z' ~ Z₁ · take d l₁`, i.e. one round
suffices — use whichever closes).

- [ ] **Step 2: Build.** `lake build` → clean (the generated files untouched).

- [ ] **Step 3: Audit.** Stage 436 block: pins for `shiftAt_add_q`, `shiftAt_symm`, `shiftAt_of_mismatch`,
`Layer2Slots.ofShiftAt`; expected `[propext, Quot.sound]`. `lake build` → clean.

- [ ] **Step 4: Commit.**

```bash
git add CombinatorCalculusPlayground/Universality/Sawtooth2.lean CombinatorCalculusPlayground/Audit.lean
git commit -m "Stage 436: ShiftAt — the engine shift lemma as a theory closed under d+q and q−d; saw2_shift/ofShift restated through it"
```

### Task 2: `engShift`, `checkCert_sound_eng`, layered checking in `Certificates.lean`

**Files:**
- Modify: `CombinatorCalculusPlayground/Universality/Certificates.lean` (`Cert` ≈ line 44, `checkCert` ≈ 69,
  `checkCert_sound_gen` and `checkCert_sound` ≈ 500–565, the three smoke `example`s ≈ 130–135, the instance section)
- Modify: `CombinatorCalculusPlayground/Audit.lean`

**Interfaces:**
- Consumes: Task 1's `ShiftAt`, `shiftAt_add_q`, `shiftAt_symm`, `shiftAt_of_mismatch`, `Layer2Slots.ofShiftAt`;
  `joinable_apps_of_noHnf`, `sKind`/`SKind.div`, `σc`, `leftSlot`/`rightSlot`/`leftSlot_subst`/`rightSlot_subst`.
- Produces:
  - `Cert` gains `| engShift`.
  - `checkCert (D : List Nat) (q : Nat) (ysym) (lsym) (fuel) (x x') (c) : Bool` — `D`, `q` first, threaded unchanged
    through every recursive call (incl. `checkAlts`); new clause exactly as spec Goal 2 (`h < 2 && h' < 2 &&
    D.contains ((max as.length as'.length - min as.length as'.length) % q)`), placed with the fuel-free leaf rules.
  - `checkCert_sound_gen` gains `(hE : ∀ d ∈ D, ∀ (h h' : Nat) (as as' : List Term), h < 2 → h' < 2 →
    (max as.length as'.length - min as.length as'.length) % q = d → ¬ Joinable (apps (σ h) as) (apps (σ h') as'))`
    and the `engShift` case.
  - `checkCert_sound` (arbitrary `Z Z'`) now takes `D := []` implicitly: statement `checkCert [] q ysym lsym fuel x x'
    c = true → …` with `q` any (`hE` vacuous).
  - `checkCert_sound_eng (hR : Layer2Round y (lOf lsym) q) (ysym) (hy) (hy') (hlv) (D) (hD : ∀ d ∈ D, ShiftAt y d)
    (fuel) (c) (x x') (hc : checkCert D q ysym lsym fuel x x' c = true) (j b j' b') (hb : 1 ≤ b) (hb' : 1 ≤ b') :
    ¬ Joinable (subst (σc y b b' (saw2F j b y) (saw2F j' b' y)) x) (subst (σc y b b' (saw2F j b y) (saw2F j' b' y)) x')`.
  - `def closeD (q : Nat) (D : List Nat) (d : Nat) : List Nat` (insert `d` if `1 ≤ d < q`, then `q − d` if
    `1 ≤ q − d < q`, each only if absent).
  - `def checkLayers (ysym) (lsym) (q) : List Nat → List (Nat × Nat × Cert) → Bool` as spec Goal 3.
  - `theorem Layer2Slots.ofLayers (hR) (ysym) (hy) (hy') (hlv) (hq : 3 ≤ q) (certs : List (Nat × Nat × Cert))
    (hc : checkLayers ysym lsym q [] certs = true) : Layer2Slots y (lOf lsym) q` (invariant lemma
    `checkLayers_sound : (∀ e ∈ D, ShiftAt y e) → checkLayers … D certs = true → ShiftAt y (q - 2)` by induction on
    `certs`).
  - `Layer2Slots.ofShiftCert`/`ofWCert`: unchanged signatures; internally `checkCert []`.

- [ ] **Step 1: Thread `D`, `q`; add the rule and `hE`.** Update the smoke `example`s. `lake build` → clean, generated
files compile unchanged.

- [ ] **Step 2: `checkCert_sound_eng`, `closeD`, `checkLayers`, `checkLayers_sound`, `Layer2Slots.ofLayers`.**
`lake build` → clean.

- [ ] **Step 3: Audit.** Pins: `checkCert_sound` (new statement), `checkCert_sound_eng`, `checkLayers_sound`,
`Layer2Slots.ofLayers`; expected `[propext, Quot.sound]`. `lake build` → clean.

- [ ] **Step 4: Commit.**

```bash
git add CombinatorCalculusPlayground/Universality/Certificates.lean CombinatorCalculusPlayground/Audit.lean
git commit -m "Stage 436: engShift rule with D and q threaded through checkCert; checkCert_sound_eng; closeD/checkLayers/Layer2Slots.ofLayers"
```

### Task 3: The probe — layered search, census, Lean examples

**Files:**
- Create: `probes/stage436_shiftat.py`, `probes/test_stage436_shiftat.py`, `probes/stage436_shiftat.out`,
  `CombinatorCalculusPlayground/Universality/Sawtooth2Layers.lean` (emitted), one import line in
  `CombinatorCalculusPlayground.lean`
- Modify: `CombinatorCalculusPlayground/Audit.lean` (pins for the three example theorems)

**Interfaces:**
- Consumes: `stage434_certs` (`skind`, `aligned`, `w_alts`, `unfolded`, `left_slot`, `right_slot`, `sym_round`,
  `slots`, `sym_parse`, `cert_depth`, `lean_sterm`, `lean_cert`, `ys_table`, `y_name`, `lean_literal`),
  `stage435_wbase` (`certify1`, `classify`, `terms`, `wbase_left`), Task 2's Lean names.
- Produces:
  - `check_cert(D, q, ysym, lsym, fuel, x, xp, cert)` and `_search(D, q, ysym, lsym, x, xp, depth)` /
    `find_cert(D, q, …, maxdepth=7)`: copies of Stage 434's with the `engShift` clause/move (checked before the
    `fuel == 0` return; the search tries `('engShift',)` when both heads are engine atoms and the residue is in `D`).
  - `close_d(q, D, d) -> list` (same order/semantics as Lean `closeD`).
  - `check_layers(ysym, lsym, q, certs) -> bool` (twin of `checkLayers` from `D = []`).
  - `certify_layers(ystr) -> dict` with `q, lsym, layers: [(d, s, c)], D, ok`; the fixpoint search of spec Goal 4.
  - `certify2(ystr) -> dict` with `route ∈ {'shift','direct','layers',None}`, `ok`.
  - `classify2(ystr)`: Stage 435's classes with `ok:layers` added (tried only when `certify1` fails).
  - `census(N)` as Stage 435's with the new class; `emit_examples(path, ys)`: a Lean file with, for each given `y`,
    `yLNN`, `yLNNsym`, `yLNNl`, `yLNNg`, `yLNNR := Layer2Round.ofSym …` (Stage 435 shape), `yLNNcerts : List (Nat × Nat
    × Cert)`, `theorem yLNNS : Layer2Slots yLNN (lOf yLNNl) q := Layer2Slots.ofLayers yLNNR yLNNsym (by decide) rfl
    (by decide) (by decide) yLNNcerts (by decide)`.
  - CLI: summary (`.out`), `census N`, `emit-examples PATH`.

- [ ] **Step 1: Pick the three `y`.** Run `python3 -c` over `stage435_wbase.terms(n)` for `n ≤ 10`: the first `y`
with `certify1` failing and `certify_layers` succeeding whose layers use only the closure (`q − d`) — call it `Y_SYM`;
the first two whose layers contain an `engShift` certificate — `Y_ENG1`, `Y_ENG2`. Record the literals; if fewer
than three exist at ≤ 10 leaves, extend to 11 and say so in the report.

- [ ] **Step 2: Write the failing tests** `probes/test_stage436_shiftat.py` (expected 8 tests):

```python
def test_closeD():                       # q=6: close(6,[],2) == [2,4]; close(6,[],3) == [3]; close(6,[2,4],4) == [2,4]; close(6,[],6) == []
def test_forty_census_y_unchanged():     # all 40 ys_table y: certify2 route in ('shift','direct'), same as certify1
def test_symmetry_only_y():              # certify1(Y_SYM) not ok; certify2 route 'layers'; no 'engShift' in its layers
def test_engshift_y():                   # for Y_ENG1, Y_ENG2: route 'layers'; some layer certificate contains ('engShift',)
def test_layers_out_of_order_rejected(): # reverse Y_ENG1's layer list -> check_layers False (if the first layer needs D)
def test_engshift_residue_rejected():    # a hand-built pair ('v0' with k args, 'v1' with k+q args) rejected with D=[]; also when one head is 'v2'
def test_altered_layer_rejected():       # change one layer's d or s -> check_layers False
def test_census_classes_small():         # census(7): same non-certificate class counts as Stage 435's census test; ok:layers == 0 at n ≤ 7 (or the actual pinned value)
```

- [ ] **Step 3: Run to verify they fail.** `python3 -m pytest probes/test_stage436_shiftat.py -q` → ImportError.

- [ ] **Step 4: Implement the probe.** The search's `engShift` move: when `skind(x) = ('div', h, as)`,
`skind(xp) = ('div', h', as')`, `h, h' < 2`, `(abs(len(as) − len(as')) % q) in D` → certificate `('engShift',)`.
`certify_layers`: `D = []`; loop: for `d in 1..q−1` not in `D`: for `s in range(q − d)`: `c = find_cert(D, q, …,
left_slot(lsym, s), right_slot(lsym, s + d))`; on success append `(d, s, c)` and `D = close_d(q, D, d)`; until a full
pass adds nothing; `ok = (q − 2) in D`. Verify every produced list with `check_layers` before returning (raise if not).

- [ ] **Step 5: Run to verify they pass.** → 8 passed. Full suite → 58 passed.

- [ ] **Step 6: Output.** `python3 probes/stage436_shiftat.py > probes/stage436_shiftat.out` (the 40-row table with
`certify2` routes, the three example `y` with their layers).

- [ ] **Step 7: Lean examples.** `python3 probes/stage436_shiftat.py emit-examples CombinatorCalculusPlayground/Universality/Sawtooth2Layers.lean`
with the three `y`; add `import CombinatorCalculusPlayground.Universality.Sawtooth2Layers` to
`CombinatorCalculusPlayground.lean`; `lake build` → clean; Audit pins for `yL00S`, `yL01S`, `yL02S`
(`[propext, Quot.sound]`). By hand (not committed): alter one layer's `d` in the file → `decide` fails; revert.

- [ ] **Step 8: Commit.**

```bash
git add probes/stage436_shiftat.py probes/test_stage436_shiftat.py probes/stage436_shiftat.out CombinatorCalculusPlayground/Universality/Sawtooth2Layers.lean CombinatorCalculusPlayground.lean CombinatorCalculusPlayground/Audit.lean
git commit -m "Stage 436: layered certificate search with engShift, census with the new criterion, three layered instances checked by decide"
```

### Task 4: Write-up

**Files:**
- Modify: `docs/rta97-notes.md` (new §29 after §28; marker in §28 "What remains"), `CONJECTURES.md` (Stage 436 entry
  after Stage 435's; queue → (A2) only), `STATUS.md` (one sentence after the Stage 435 sentence), `LAB_NOTEBOOK.md`
  (entry), the spec's Status line, `probes/stage436_shiftat.out` (append the `census 12` summary).

**Interfaces:** Consumes the numbers of Tasks 1–3 and one run of `python3 probes/stage436_shiftat.py census 12`
(expected covered 32,300 + ≈ 234, uncovered ≈ 567; report the actual; the five non-certificate classes must equal
12 / 13,449 / 28,353 / 7,582 / 3).

- [ ] **Step 1: Census once**, appended to the `.out` with a "(computed)" total line as Stage 435 did.
- [ ] **Step 2: Notes §29** "`ShiftAt`: the shift theory and the engine-shift rule (Stage 436)": the theory and its two
closures (R2 = `shiftAt_symm`, engShift = `shiftAt_add_q` + the rule), the layered checker and why it is acyclic, the
three example `y` with their layers, the census table (shift / direct / layers / uncovered), footprint; what remains:
the 567 → stage (A2) (one sentence pointing at the divergent sub-engines; no numbers from the survey unless committed).
- [ ] **Step 3: Ledgers** (CONJECTURES, STATUS, LAB_NOTEBOOK, spec status). Queue: (A2) only.
- [ ] **Step 4: Verify and commit.** `lake build` clean; pytest 58.

```bash
git add docs/rta97-notes.md CONJECTURES.md STATUS.md LAB_NOTEBOOK.md docs/superpowers/specs/2026-12-03-shiftat-layers-design.md probes/stage436_shiftat.out
git commit -m "Stage 436 write-up: ShiftAt (notes §29), ledgers, census through 12 leaves"
```

### Task 3b (plan amendment, ruled 2026-12-03): the `q = 2` layered route

**Why:** Task 3's census gained 69 `y`, not the expected 234: the 165 `q = 2` gains of the rules research need the
direct W-base pair checked with `D = {1}` (`ShiftAt y 1` from a `d = 1` slot certificate), and no constructor covered
that (`ofLayers` ends with `q − 2 ∈ D`, `ofWCert` uses `D = []`). The spec omitted this route.

**Files:**
- Modify: `CombinatorCalculusPlayground/Universality/Certificates.lean` (after `Layer2Slots.ofLayers`),
  `probes/stage436_shiftat.py`, `probes/test_stage436_shiftat.py`, `probes/stage436_shiftat.out`,
  `CombinatorCalculusPlayground/Universality/Sawtooth2Layers.lean` (re-emitted with a fourth example `yL03`),
  `CombinatorCalculusPlayground/Audit.lean` (pins `checkLayersW_sound`/`Layer2Slots.ofWLayers`, `yL03S`).

**Interfaces:**
- Consumes: Task 2's `checkCert D q …`, `closeD`, `checkLayers_sound`'s per-layer argument, `checkCert_sound_eng`,
  `wbaseLeft`, `wbaseLeft_subst`, `Layer2Slots.ofWCert`'s proof (the `b = b' = 1` instance).
- Produces:
  - `def checkLayersW (ysym) (lsym) (q : Nat) : List Nat → List (Nat × Nat × Cert) → Cert → Bool`
    `| D, [], c => checkCert D q ysym lsym 7 (wbaseLeft ysym) (.var 3) c`
    `| D, (d, s, c') :: rest, c => (1 ≤ d && d ≤ q - 1 && s + d < q && checkCert D q ysym lsym 7 (leftSlot lsym s)
    (rightSlot lsym (s + d)) c') && checkLayersW (closeD q D d) rest c`
  - `theorem checkLayersW_sound (hR) … (hD : ∀ e ∈ D, ShiftAt y e) (hc : checkLayersW ysym lsym q D certs c = true) :
    Layer2Slots y (lOf lsym) q` (or directly the `wbase` field) — the layers as in `checkLayers_sound` (share the
    per-layer lemma), then `ofWCert`'s argument with `checkCert_sound_eng` at `b = b' = 1` under the final `D`.
  - `theorem Layer2Slots.ofWLayers (hR) (ysym) (hy) (hy') (hlv) (certs : List (Nat × Nat × Cert)) (c : Cert)
    (hc : checkLayersW ysym lsym q [] certs c = true) : Layer2Slots y (lOf lsym) q` — no `3 ≤ q`.
  - Probe: `check_layers_w(ysym, lsym, q, certs, c)` twin; `certify_layers` extended: after the layer fixpoint, if
    `q − 2 ∉ D` (always for `q = 2`), search the direct pair `(wbase_left(ysym), 'v3')` with the final `D`; result
    `route = 'wlayers'`, `cert = c`; `certify2`/`classify2` gain `ok:wlayers`; `emit_examples` emits
    `theorem yLNNS : … := Layer2Slots.ofWLayers yLNNR yLNNsym (by decide) rfl (by decide) yLNNcerts yLNNcert (by decide)`
    for that route (`def yLNNcert : Cert`).

- [ ] **Step 1: Tests first** (3 new in `test_stage436_shiftat.py`, suite 61): `test_wlayers_q2_y` (the first `q = 2` `y`
at ≤ 10 leaves with `certify1` not ok and `certify2` route `'wlayers'`; its layers are `[(1, 0, c)]`-shaped and the
direct certificate contains `('engShift',)`); `test_wlayers_twin_rejects` (the direct certificate under `D = []` is
rejected; a wrong layer `d` is rejected); `test_census_classes_small` updated if `census(7)` changes (pin the new
counts). Run → fail.
- [ ] **Step 2: Lean** (`checkLayersW`, soundness, `ofWLayers`; smoke `example`s as Task 2's style). `lake build` → clean.
- [ ] **Step 3: Probe** (twin, search, emitter). Tests → 61 passed.
- [ ] **Step 4: Re-emit** `Sawtooth2Layers.lean` with `yL03` (the `q = 2` `y`); Audit pins; `lake build` → clean;
by-hand mutant of `yL03cert` rejected (report the line; revert by re-emitting).
- [ ] **Step 5: `.out`** regenerated; `census 12` rerun by Task 4 (not here).
- [ ] **Step 6: Commit** `"Stage 436: the q = 2 layered route — checkLayersW / Layer2Slots.ofWLayers, wlayers search, fourth decide-checked example"`.
