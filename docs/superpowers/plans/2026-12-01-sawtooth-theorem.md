# Sawtooth Non-Periodicity Theorem Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Machine-check Theorem S — the permanent stream of `T₀ = S S S (S (S S)) (S (S S)) S` is non-periodic up to convertibility from every start and for every period — and its corollary that no engine of `T₀` recurs.

**Architecture:** Two Python probes first pin the engine's parametric dynamics (tested against the concrete head sequence) and search for the counter-reading path. Then three Lean files: `HeadNorm.lean` (head normalisation: an infinite head sequence proves `NoHnf`; kind invariants under `Joinable`), `Sawtooth.lean` (towers, the four engine transitions, the explicit stream and its `NoHnf` engines, the reading, Theorem S) and a canonicity lemma making the explicit stream THE stream of `T₀`. Assembly reuses `joinable_apps_of_noHnf` from `ItemGrowth.lean`.

**Tech Stack:** Lean 4 (`leanprover/lean4:v4.28.0`, no Mathlib, `lake build`); Python 3 probes under `probes/` using `stage416_hc` (hash-consed terms) and `pytest`.

**Spec:** `docs/superpowers/specs/2026-12-01-sawtooth-theorem-design.md`

## Global Constraints

- Lean axioms `[propext, Quot.sound]` only; every new theorem that Theorem S depends on gets a `#guard_msgs in #print axioms` pin in `CombinatorCalculusPlayground/Audit.lean`; no `sorry`, no `native_decide`, no new axioms.
- New Lean files are imported from `CombinatorCalculusPlayground.lean` (after line 42, `Universality.Descent`) and from `Audit.lean` (after line 21); `lake build` must pass at every commit.
- Python: probes import `stage416_hc as H`; heavy runs (> 1 minute) go to lefford via a shellchecked `run_*.sh`; new multi-process probes use `from poolguard import Pool` (none planned here — these probes are single-process).
- Tests: `python3 -m pytest probes/ -q` (currently 12 pass) must stay green; Lean statements are written before proofs (TDD = statement + `sorry` compiles, then proof, then pin).
- Commits: small, each compiles, message says why; never `--no-verify`.
- Term notation: `w = S (S (S S)) (S (S S))`; `tower 0 x = x`, `tower (n+1) x = S (S S) (tower n x)`; engines and items in the spec's §4 with the fixed tower indexed as `b+1` (so no Nat subtraction):
  `sawA k b = S (S S) (tower k w) (tower (b+1) w) S`, `sawR b = w (tower (b+1) w) S`,
  `sawItem j b = S (S S) (tower b w) (S (S S) (tower j w) (tower (b+1) w)) S`,
  `sawItem' b = S (S S) (tower b w) (w (tower (b+1) w)) S`.
  Transitions (spec §4 in this indexing): `sawR b ⟶h sawA (b+1) (b+1)`; `sawA (k+1) b ⟶h³ sawA k b · sawItem k b`; `sawA 0 b ⟶h³ sawR b · sawItem' b`; `T₀ ⟶h²⁶ sawR 0 · c₆ ⋯ c₁`.

## Review Focus

1. `headSteps_of_hnf` (Task 3) must hold for the K-free fragment it is stated on; a `K_red` step is a root step that is not a `HeadStep`, so the step split lemma must refuse it via `KFree` — test: the split lemma is stated with `KFree t` and the proof's `K_red` case closes by `cases hK`.
2. The commutation lemma must handle an argument step INSIDE `x` of the head redex `S f g x`, where `x` is duplicated: the result needs two argument steps, so `ArgSteps` (closure), not a single `ArgStep` — test: `argStep_headStep` is stated with `ArgSteps u u'` and the `root` case constructs a two-step path when the step is in `x`.
3. The invariant set for `NoHnf` of the engines must contain the two intermediate states of each three-step round, not only `sawA`/`sawR`; head reduction is deterministic, so one missing state breaks `hnext` — test: `sawEngine_noHnf` is proved from a predicate with all eight shapes and `HeadStep.det`.
4. The prefix chain `T₀ ⟶h²⁶ …` and the six prefix items are concrete terms copied from Task 1's printout; a transcription slip would make `headStepsN 26 T0 = some _` false — test: `decide` on that equality in Task 5, and the Python test `test_prefix_items_match_lean_literals` compares the same literals.
5. Theorem S's index witness must satisfy `j₀ ≤ i` AND place both `i` and `i+p` inside one cycle's countdown; off-by-one here silently weakens the theorem — test: `cycleStart_ge` and `state_countdown_shift` in Task 5c are stated with the exact inequalities and Task 8's proof uses them (no `omega` over opaque defs).

---

### Task 1: Engine probe — the parametric dynamics, tested

**Files:**
- Create: `probes/stage431_engine.py`
- Test: `probes/test_stage431_engine.py`

**Interfaces:**
- Consumes: `stage416_hc.app, S, head_step, spine, show`; `stage417_decreasing.parse`.
- Produces: `W`, `tower(n, x)`, `sawA(k, b)`, `sawR(b)`, `sawItem(j, b)`, `sawItemR(b)` (all hash-consed terms, `b`-indexing as in Global Constraints); `head_steps(t, n) -> term` (n head steps, raises if an hnf is hit); `predicted_stream(n_items) -> list[term]` (bottom first: six prefix items then cycles `b = 0, 1, 2, …` each contributing `sawItem (b-1) b … sawItem 0 b, sawItemR b` — cycle `b` has `b+1` items; cycle 0 is just `sawItemR 0`); `PREFIX_ITEMS` (the six concrete prefix items, bottom first); `lean_literal(t) -> str` (renders a term as Lean, `app (app S S) S` style, using `S`/`app`).

- [ ] **Step 1: Write the failing tests**

```python
# probes/test_stage431_engine.py
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
from stage417_decreasing import parse
import stage431_engine as E

T0 = parse("S S S (S (S S)) (S (S S)) S")

def test_refill_is_one_head_step():
    for b in range(0, 60):
        assert H.head_step(E.sawR(b)) == E.sawA(b + 1, b + 1)

def test_countdown_round_is_three_head_steps():
    for b in range(0, 60):
        for k in range(0, b + 2):
            assert E.head_steps(E.sawA(k + 1, b), 3) == H.app(E.sawA(k, b), E.sawItem(k, b))

def test_bottom_round_is_three_head_steps():
    for b in range(0, 60):
        assert E.head_steps(E.sawA(0, b), 3) == H.app(E.sawR(b), E.sawItemR(b))

def test_prefix_is_26_head_steps_over_six_items():
    t = E.head_steps(T0, 26)
    sp = H.spine(t)
    assert H.unspine(sp[:-6]) == E.sawR(0)
    assert sp[-6:][::-1] == E.PREFIX_ITEMS   # bottom first

def test_predicted_stream_matches_concrete_stream():
    items = H.permanent_items(T0, 9000)
    pred = E.predicted_stream(len(items))
    assert len(items) >= 3000
    assert pred == items

def test_lean_literal_round_trip():
    assert E.lean_literal(H.app(H.S, H.app(H.S, H.S))) == "app S (app S S)"
```

- [ ] **Step 2: Run the tests to verify they fail**

Run: `python3 -m pytest probes/test_stage431_engine.py -q`
Expected: FAIL (ImportError: no module `stage431_engine`).

- [ ] **Step 3: Implement `probes/stage431_engine.py`**

Builders as plain compositions of `H.app`; `head_steps(t, n)` loops `H.head_step` and raises `ValueError(f"hnf after {i} steps")` on `None`; `predicted_stream(n)` generates prefix then cycles until `n` items; `PREFIX_ITEMS` computed at import by `head_steps(T0, 26)` and reading the bottom six spine args (not typed in by hand); `lean_literal` recursive. `if __name__ == '__main__':` prints the four transitions for `b ≤ 10` in tower notation and the six prefix items as Lean literals (this printout is what Task 5 copies).

- [ ] **Step 4: Run the tests to verify they pass**

Run: `python3 -m pytest probes/test_stage431_engine.py -q`
Expected: 6 passed (the stream test takes under a minute locally; if longer, lower 9000 to 6000 and 3000 to 2000 in both the test and this plan).

- [ ] **Step 5: Run the probe, commit**

```bash
cd probes && python3 stage431_engine.py > stage431_engine.out && cd ..
git add probes/stage431_engine.py probes/test_stage431_engine.py probes/stage431_engine.out
git commit -m "Stage 431: the sawtooth engine is a two-parameter family (3-step countdown round, 1-step refill, 26-step prefix), tested against 3,000 concrete items"
```

### Task 2: Reading-path search probe

**Files:**
- Create: `probes/stage431_reading.py`
- Test: `probes/test_stage431_reading.py`

**Interfaces:**
- Consumes: Task 1 builders; `stage416_hc.lazy_compare` (set `HC_LZ_ITEMS`/`HC_LZ_HORIZON` in `os.environ` BEFORE importing `stage416_hc`, to `b + 8` and `10 * (b + 8)`), `stage416_hc.node`, `stage430_towers.describe, layers3, first_difference`.
- Produces: `stage431_reading.out`: for `b ∈ {6, 8, 10, 12, 16, 20, 30, 40}` and the pairs `(j, j') ∈ {(b-1, b-2), (b-1, 0), (3, 2), (1, 0)}` with `j, j' ≤ b-1`: the BFS first-difference depth, path, node kinds, and the tower description (`describe(·, layers3, 5)`) of EVERY node along the path in both trees. Plus a `PATH-SUMMARY` block: for each `b`, the path as a tuple and the kinds at the difference, so the controller can read the parametric form `path(j, b)` off the table.
- The function `reading_table(b, j, j2) -> dict(depth, path, kinds, nodes_t, nodes_u)` is the testable unit.

- [ ] **Step 1: Write the failing test**

```python
# probes/test_stage431_reading.py
import os, sys
os.environ.setdefault("HC_LZ_ITEMS", "20"); os.environ.setdefault("HC_LZ_HORIZON", "200")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage431_reading as R

def test_consecutive_items_of_cycle_8_separate_within_budget():
    r = R.reading_table(8, 7, 6)
    assert r["depth"] is not None and r["depth"] <= 6
    assert r["kinds"][0] != r["kinds"][1]
    assert len(r["nodes_t"]) == r["depth"] + 1
```

- [ ] **Step 2: Run the test to verify it fails**

Run: `python3 -m pytest probes/test_stage431_reading.py -q`
Expected: FAIL (ImportError).

- [ ] **Step 3: Implement `probes/stage431_reading.py`**

`reading_table` runs `first_difference(sawItem(j,b), sawItem(j2,b), budget=200_000)` and then walks the returned path in both trees with `H.node` (children of a no-hnf node are its permanent items, children of an hnf node its arguments — follow `stage430_towers.first_difference`'s own child convention exactly) collecting `describe` strings. Main loop prints the table and the `PATH-SUMMARY` block; it must finish locally in under ten minutes for all listed `b` (if not, drop `b = 40` and note it in the output).

- [ ] **Step 4: Run the test, then the probe**

Run: `python3 -m pytest probes/test_stage431_reading.py -q` → 1 passed.
Run: `cd probes && timeout 900 python3 stage431_reading.py > stage431_reading.out; cd ..` → the file ends with `PATH-SUMMARY` and no traceback.

- [ ] **Step 5: Commit**

```bash
git add probes/stage431_reading.py probes/test_stage431_reading.py probes/stage431_reading.out
git commit -m "Stage 431: counter-reading search — first-difference paths and node anatomy for same-cycle sawtooth items"
```

**Controller amendment point.** After this task the controller reads `stage431_reading.out`, writes the parametric path and kinds into spec §5, and writes Task 7 below (the reading lemmas) with exact statements. If no parametric path of depth ≤ 6 exists for all tested `b`, Task 7 is written as the stream-reading fallback of spec §5 instead. Tasks 3–6 and 8 do not depend on this choice.

### Task 3: Head normalisation — `Universality/HeadNorm.lean`, part 1

**Files:**
- Create: `CombinatorCalculusPlayground/Universality/HeadNorm.lean`
- Modify: `CombinatorCalculusPlayground.lean:42` (add `import CombinatorCalculusPlayground.Universality.HeadNorm` after `Descent`), `CombinatorCalculusPlayground/Audit.lean:21` (same import) and its end (pins).

**Interfaces:**
- Consumes: `Term`, `Step`, `Steps`, `KFree`, `KFree.of_step` (`SFragment.lean:54`), `spineLength`, `HeadStep`/`HeadSteps` (`SelfPrefix.lean:177-183`), `NoHnf` (`InfSpine.lean:56`).
- Produces (exact statements):

```lean
inductive ArgStep : Term → Term → Prop
  | here {t a a' : Term} : a ⟶ a' → ArgStep (app t a) (app t a')
  | left {t t' a : Term} : ArgStep t t' → ArgStep (app t a) (app t' a)
inductive ArgSteps : Term → Term → Prop
  | refl (t : Term) : ArgSteps t t
  | tail {t u v : Term} : ArgStep t u → ArgSteps u v → ArgSteps t v
theorem ArgStep.spineLength {t t' : Term} (h : ArgStep t t') : spineLength t' = spineLength t
theorem ArgSteps.spineLength {t t' : Term} (h : ArgSteps t t') : spineLength t' = spineLength t
theorem Step.head_or_arg {t t' : Term} (hK : KFree t) (h : t ⟶ t') : HeadStep t t' ∨ ArgStep t t'
theorem HeadStep.det {t u v : Term} (h1 : HeadStep t u) (h2 : HeadStep t v) : u = v
theorem argStep_headStep {t t' u' : Term} (h1 : ArgStep t t') (h2 : HeadStep t' u') :
    ∃ u, HeadStep t u ∧ ArgSteps u u'
theorem argSteps_headStep {t t' u' : Term} (h1 : ArgSteps t t') (h2 : HeadStep t' u') :
    ∃ u, HeadStep t u ∧ ArgSteps u u'
theorem argSteps_headSteps {t' w' : Term} (h2 : HeadSteps t' w') :
    ∀ {t : Term}, ArgSteps t t' → ∃ w, HeadSteps t w ∧ ArgSteps w w'
theorem headSteps_of_hnf {t w : Term} (hK : KFree t) (h : t ⟶* w) (hw : spineLength w ≤ 2) :
    ∃ w', HeadSteps t w' ∧ spineLength w' ≤ 2
theorem NoHnf.of_headSeq {t : Term} (hK : KFree t) (h : ∀ w, HeadSteps t w → 3 ≤ spineLength w) : NoHnf t
theorem NoHnf.of_headInvariant {t : Term} (hK : KFree t) (P : Term → Prop)
    (h3 : ∀ s, P s → 3 ≤ spineLength s) (hnext : ∀ s, P s → ∃ s', HeadStep s s' ∧ P s')
    (ht : P t) : NoHnf t
```

- [ ] **Step 1: Write the statements with `sorry` bodies, build**

Run: `lake build` → succeeds with `sorry` warnings only for `HeadNorm.lean`.

- [ ] **Step 2: Prove them in the listed order**

`Step.head_or_arg`: induction on `h`; `K_red` closes by `cases hK` (the `K` leaf is not `KFree`); `S_red` is `HeadStep.root`; `appL` uses the IH on the left and `KFree.app` inversion; `appR` is `ArgStep.here`. `HeadStep.det`: induction on `h1`, `cases h2` (an `arg` step cannot be a `root` step because `root`'s source `S f g x` has an `S` of spine 2 on the left, where `arg` would need a head step of `app (app S f) g`, impossible by `HeadStep.not_app_S`-style inversion). `argStep_headStep`: induction on `h2`; `root` case: invert `h1` on `app (app (app S f) g) x` (three sub-cases: step in `x` gives `ArgSteps` of length two, in `g` or `f` length one; the fourth, `ArgStep (app S f)` further left, is impossible); `arg` case: `here` gives `ArgSteps.tail (ArgStep.here _) (ArgSteps.refl _)` on the new argument, `left` uses the IH. `argSteps_headStep`: induction on `h1`. `argSteps_headSteps`: induction on `h2` generalising `t`. `headSteps_of_hnf`: induction on `h` with `hK` carried by `KFree.of_step`; the `tail s rest` case splits `s` by `Step.head_or_arg`. `NoHnf.of_headSeq`: unfold `NoHnf`, contrapositive via `headSteps_of_hnf`. `NoHnf.of_headInvariant`: show `∀ w, HeadSteps t w → P w` by induction on `HeadSteps` using `hnext` and `HeadStep.det`, then `h3`.

- [ ] **Step 3: Build, pin, commit**

Append to `Audit.lean`:
```lean
-- Stage 431: head normalisation — an infinite head sequence proves head divergence (`Universality/HeadNorm.lean`).
/-- info: 'headSteps_of_hnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms headSteps_of_hnf
/-- info: 'NoHnf.of_headInvariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoHnf.of_headInvariant
```
(If a pin reports fewer axioms, e.g. `[]` or `[propext]`, copy the reported list into the doc-string: the pin must match exactly.)
Run: `lake build` → success, no `sorry`.
```bash
git add CombinatorCalculusPlayground/Universality/HeadNorm.lean CombinatorCalculusPlayground.lean CombinatorCalculusPlayground/Audit.lean
git commit -m "Stage 431: head normalisation — argument steps commute with head steps, so an infinite head sequence proves NoHnf (first route to concrete head-divergence proofs)"
```

### Task 4: Kind invariants — `HeadNorm.lean`, part 2

**Files:**
- Modify: `CombinatorCalculusPlayground/Universality/HeadNorm.lean` (append), `Audit.lean` (pins).

**Interfaces:**
- Consumes: `Joinable` (`Reachability.lean:413`), `confluence` (`Confluence.lean:208`), `Steps.app_of_noHnf`, `NoHnf`.
- Produces:

```lean
theorem Steps.hnf2_shape {a b v : Term} (h : app (app S a) b ⟶* v) :
    ∃ a' b', v = app (app S a') b' ∧ (a ⟶* a') ∧ (b ⟶* b')
theorem Steps.spine_le_two {u v : Term} (h : u ⟶* v) (hu : spineLength u ≤ 2) : spineLength v ≤ 2
theorem hnf2_of_joinable {t u a b : Term} (h : Joinable t u) (ht : t ⟶* app (app S a) b) :
    ∃ a' b', (u ⟶* app (app S a') b') ∧ Joinable a a' ∧ Joinable b b'
theorem NoHnf.of_joinable {t u : Term} (ht : NoHnf t) (h : Joinable t u) : NoHnf u
theorem not_joinable_of_noHnf_hnf2 {t u a b : Term} (ht : NoHnf t) (hu : u ⟶* app (app S a) b) :
    ¬ Joinable t u
```

- [ ] **Step 1: Statements with `sorry`, build.**
- [ ] **Step 2: Prove.** `hnf2_shape`: induction on `Steps`, single-step inversion (`S_red`/`K_red` need spine ≥ 3 or a `K` head, impossible; `appL` recurses into `app S a` whose only step is `appR`; `appR` steps `b`). `spine_le_two`: case on `u` (`S`, `app S a`, `app (app S a) b`, else spine ≥ 3) and the shape lemmas (`app S a ⟶* v` gives `v = app S a'`; `S ⟶* v` gives `v = S`). `hnf2_of_joinable`: `confluence` of `ht` with the join, then `hnf2_shape`. `NoHnf.of_joinable`: given `u ⟶* u'`, join `u'` with the common reduct by `confluence`, apply `ht` to the result, and conclude by `spine_le_two` contrapositive. `not_joinable_of_noHnf_hnf2`: `NoHnf.of_joinable` then `(·).self` on `app (app S a) b` is `2`, contradiction.
- [ ] **Step 3: Build, pin `hnf2_of_joinable`, `NoHnf.of_joinable`, `not_joinable_of_noHnf_hnf2`, commit** `"Stage 431: hnf arity and head divergence are conversion invariants (confluence)"`.

### Task 5a: Towers and the four engine transitions — `Universality/Sawtooth.lean`

**Files:**
- Create: `CombinatorCalculusPlayground/Universality/Sawtooth.lean`
- Modify: `CombinatorCalculusPlayground.lean`, `Audit.lean` (import after `HeadNorm`).

**Interfaces:**
- Consumes: `HeadStep`, `HeadSteps`, `HeadSteps.trans` (`ItemGrowth.lean:189`), `DecidableEq Term`, Task 1's printout `probes/stage431_engine.out` (prefix items as Lean literals).
- Produces:

```lean
def sawW : Term := app (app S (app S (app S S))) (app S (app S S))
def tower : Nat → Term → Term
  | 0, x => x
  | n + 1, x => app (app S (app S S)) (tower n x)
def sawA (k b : Nat) : Term := app (app (app (app S (app S S)) (tower k sawW)) (tower (b+1) sawW)) S
def sawR (b : Nat) : Term := app (app sawW (tower (b+1) sawW)) S
def sawItem (j b : Nat) : Term :=
  app (app (app (app S (app S S)) (tower b sawW)) (app (app (app S (app S S)) (tower j sawW)) (tower (b+1) sawW))) S
def sawItem' (b : Nat) : Term := app (app (app (app S (app S S)) (tower b sawW)) (app sawW (tower (b+1) sawW))) S
def sawT0 : Term := app (app (app (app (app S S) S) (app S (app S S))) (app S (app S S))) S
def sawPrefix : List Term := [c₁, …, c₆]   -- six literals from stage431_engine.out, BOTTOM item first
def headStep? : Term → Option Term            -- the unique head step, or none
def headStepsN : Nat → Term → Option Term     -- iterate
theorem headStep?_sound {t u : Term} (h : headStep? t = some u) : HeadStep t u
theorem headStepsN_sound {n : Nat} {t u : Term} (h : headStepsN n t = some u) : HeadSteps t u
theorem sawR_step (b : Nat) : HeadSteps (sawR b) (sawA (b+1) (b+1))
theorem sawA_succ_round (k b : Nat) : HeadSteps (sawA (k+1) b) (app (sawA k b) (sawItem k b))
theorem sawA_zero_round (b : Nat) : HeadSteps (sawA 0 b) (app (sawR b) (sawItem' b))
theorem sawT0_prefix : HeadSteps sawT0 (apps (sawR 0) sawPrefix.reverse)
```
(`apps E [c₆, …, c₁]` applies `c₆` first; check against `blk`'s convention in `ItemGrowth.lean:225` — the deepest argument is the EARLIEST item, so `sawPrefix.reverse` with `sawPrefix` bottom-first is right: bottom item `c₁` is the outermost argument. The implementer verifies this reading on the Python side with `H.spine` before writing it.)

- [ ] **Step 1: Statements with `sorry`; `lake build`.**
- [ ] **Step 2: Prove.** `headStep?` by pattern matching on the spine: `app (app (app S f) g) x ↦ some (app (app f x) (app g x))`, `app t a ↦ (headStep? t).map (· a)` otherwise, `S`/`K` ↦ `none`; soundness by induction. `sawT0_prefix`: `headStepsN_sound (by decide)` (if `decide` times out, use `by rfl` on the `Option` equality after `simp only [headStepsN, headStep?]`, or raise `maxRecDepth`). The three parametric rounds: unfold `tower (k+1)`/`tower (b+1)` with `show`, then `HeadSteps.tail (HeadStep.arg _ (HeadStep.root _ _ _)) …` three times (`sawR_step` once); `rfl` closes the final term equality.
- [ ] **Step 3: Build, commit** `"Stage 431: the sawtooth engine in Lean — towers, the four head-reduction transitions, 26-step prefix by computation"`.

### Task 5b: Head divergence of the engines

**Files:**
- Modify: `Sawtooth.lean` (append), `Audit.lean`.

**Interfaces:**
- Consumes: `NoHnf.of_headInvariant` (Task 3), `HeadStep.det`, `NoHnf.apps` (`SelfPrefix.lean:68`), `HeadSteps.congApps`.
- Produces:

```lean
def SawShape : Term → Prop   -- the eight bare engine shapes:
  -- sawA k b; its two successors inside a round (k+1 → k): S S (T_{b+1} w) (T_{k+1} w (T_{b+1} w)) S and
  -- S (T_{k+1} w (T_{b+1} w)) (T_{b+1} w (T_{k+1} w (T_{b+1} w))) S; sawR b; the two successors of sawA 0 b:
  -- S S (T_{b+1} w) (w (T_{b+1} w)) S and S (w (T_{b+1} w)) (T_{b+1} w (w (T_{b+1} w))) S; written as
  -- ∃ k b, t = … disjunctions (six shapes suffice; "eight" in Review Focus counts sawA/sawR twice).
def SawState (t : Term) : Prop := ∃ e as, SawShape e ∧ t = apps e as
theorem sawShape_spine {e : Term} (h : SawShape e) : 3 ≤ spineLength e
theorem sawShape_next {e : Term} (h : SawShape e) : ∃ e' as, SawShape e' ∧ HeadStep e (apps e' as)
theorem sawA_kfree (k b : Nat) : KFree (sawA k b)
theorem sawR_kfree (b : Nat) : KFree (sawR b)
theorem sawA_noHnf (k b : Nat) : NoHnf (sawA k b)
theorem sawR_noHnf (b : Nat) : NoHnf (sawR b)
```

- [ ] **Step 1: Statements with `sorry`; build.**
- [ ] **Step 2: Prove.** `sawShape_next` is six explicit head steps (the round lemmas' individual steps); `SawState` is closed under `HeadStep` via `HeadStep.arg` through `as` (lemma: `HeadStep e e' → HeadStep (apps e as) (apps e' as)`, induction on `as`), and `apps e' as'` re-associates with `apps_append`-style equations (`apps (apps e as₁) as₂ = apps e (as₁ ++ as₂)`, prove if absent). `sawA_noHnf`: `NoHnf.of_headInvariant` with `P := SawState`, `hK` from `sawA_kfree` (induction on towers: `tower_kfree`).
- [ ] **Step 3: Build, pin `sawA_noHnf`, `sawR_noHnf`, commit** `"Stage 431: every sawtooth engine is head-divergent (invariant set of six parametric shapes)"`.

### Task 5c: The explicit stream and its index arithmetic

**Files:**
- Modify: `Sawtooth.lean` (append), `Audit.lean`.

**Interfaces:**
- Consumes: Tasks 5a–5b; `apps`, `blk` (`ItemGrowth.lean:226`).
- Produces:

```lean
inductive SawSt | prefix (n : Fin 6) | countdown (k b : Nat) | refill (b : Nat)
def sawNext : SawSt → SawSt       -- prefix n ↦ prefix (n+1) or refill 0; refill b ↦ countdown (b+1) (b+1)... see below
def sawSt : Nat → SawSt           -- iterate from `prefix 0`
def sawEng : Nat → Term           -- engine ABOVE item n: prefix stages use the 26-step prefix's intermediate
                                  -- engines? NO — simpler: define sawEng only through the states
def sawC : Nat → Term             -- item n (n ≥ 1), sawC 0 unused (= S)
theorem sawEng_zero : sawEng 0 = sawT0
theorem sawRound (n : Nat) : HeadSteps (sawEng n) (app (sawEng (n+1)) (sawC (n+1)))
theorem sawChain (j n : Nat) : HeadSteps (sawEng j) (apps (sawEng (j+n)) (blk sawC j n))
theorem sawEng_noHnf (n : Nat) : NoHnf (sawEng n)
def cycleStart (b : Nat) : Nat    -- index n with sawSt n = countdown b b (first countdown state of cycle b)
theorem sawSt_cycleStart (b : Nat) : sawSt (cycleStart b) = .countdown b b
theorem sawSt_countdown_shift (b m : Nat) (hm : m ≤ b) : sawSt (cycleStart b + m) = .countdown (b - m) b
theorem sawC_of_countdown {n k b : Nat} (h : sawSt n = .countdown (k+1) b) : sawC (n+1) = sawItem k b
theorem cycleStart_ge (b : Nat) : b ≤ cycleStart b
```
State machine (decided here): `sawEng n` for `n ≤ 6` is the engine the 26-step prefix leaves above item `n` — to avoid six separate prefix engines, make the prefix ONE round: declare the stream's engine 0 to be `sawT0` with a single round of SIX items? `blk`/`Round` are one item per round, so instead set `sawEng 0 := sawT0` and `sawEng 1 … sawEng 6` to the concrete engines read off `headStepsN` at the step where each prefix item becomes permanent (the implementer finds those six step counts with `probes/stage431_engine.py` — add a `PREFIX_ENGINES` printout to it in this task, with a test asserting `head_steps(T0, s_i)`'s spine bottom `i` args are the first `i` prefix items). Then `countdown k b` has engine `sawA k b` and emits `sawItem (k-1) b` going to `countdown (k-1) b` for `k ≥ 1`; `countdown 0 b` has engine `sawA 0 b`, emits `sawItem' b`, goes to `refill b`; `refill b` has engine `sawR b`, emits NOTHING but... a round must emit one item — so merge: the refill step is folded into the `countdown 0 b` round: `sawA 0 b ⟶h³ sawR b · sawItem' b ⟶h¹ sawA (b+1) (b+1) · sawItem' b`, so `countdown 0 b` goes directly to `countdown (b+1) (b+1)` in one round of four head steps, and `SawSt` needs no `refill` constructor. Decided: `SawSt = prefix (Fin 6) | countdown (k b : Nat)`; `sawNext (countdown 0 b) = countdown (b+1) (b+1)`; `sawNext (prefix 5) = countdown 1 1`? Check: the prefix ends at `sawR 0` which steps to `sawA 1 1`, so after six prefix items the state is `countdown 1 1` with engine `sawA 1 1` (fold the `sawR 0` step into the prefix: `sawT0 ⟶h²⁷ sawA 1 1 · c₆ ⋯ c₁`; adjust `sawT0_prefix` in Task 5a to 27 steps and `sawA 1 1` — do this now and keep Task 5a's test in Python in sync: `test_prefix_is_27_head_steps_to_sawA_1_1`).
`cycleStart b` = `6 + Σ_{b' = 1}^{b-1} (b' + 1)`, defined recursively (`cycleStart 1 = 6`, `cycleStart (b+1) = cycleStart b + b + 1`; `cycleStart 0` unused, define as 6).

- [ ] **Step 1: Add the `PREFIX_ENGINES` printout and test to Task 1's probe; run; commit.**
- [ ] **Step 2: Statements with `sorry`; build.**
- [ ] **Step 3: Prove** `sawRound` by cases on `sawSt n` (prefix: the concrete chains by `headStepsN_sound (by decide)`; countdown `k+1`: `sawA_succ_round`; countdown `0`: `sawA_zero_round.trans (sawR_step.congApp _)` — note `HeadSteps.congArg` in `ItemGrowth.lean:195`); `sawChain` by induction on `n` as in `IsStream.headSteps` (`ItemGrowth.lean:231`); `sawEng_noHnf` from Task 5b (prefix engines: `NoHnf.of_headSeq`? no — the prefix engines are head reducts of `sawT0` that reach `sawA 1 1 · items`, so use `NoHnf` of `sawA 1 1`, `NoHnf.apps`, and the fact that a term head-reducing to a `NoHnf` term is `NoHnf`: lemma `NoHnf.of_headSteps_to {t u} (hK : KFree t) (h : HeadSteps t u) (hu : NoHnf u) : NoHnf t` via `NoHnf.of_headSeq` and `HeadStep.det` — add to `HeadNorm.lean`); index lemmas by induction on `b`/`m`.
- [ ] **Step 4: Build, pin `sawChain`, `sawEng_noHnf`, commit** `"Stage 431: the explicit permanent stream of the sawtooth, its head chains, head-divergent engines, cycle indices"`.

### Task 6: Canonicity of the stream

**Files:**
- Modify: `Sawtooth.lean` (append) or `ItemGrowth.lean` (if the lemma is generic — decided: generic, in `ItemGrowth.lean` after `joinable_apps_of_noHnf`, line 299 ff.), `Audit.lean`.

**Interfaces:**
- Consumes: `joinable_apps_of_noHnf`, `NoHnf.apps`, `confluence`, `JoinList`.
- Produces:

```lean
theorem apps_append (t : Term) (as bs : List Term) : apps t (as ++ bs) = apps (apps t as) bs
theorem items_canonical {T E F : Term} {cs ds₁ ds₂ : List Term} (hE : NoHnf E) (hF : NoHnf F)
    (hl : cs.length = ds₂.length) (h1 : T ⟶* apps E cs) (h2 : T ⟶* apps F (ds₁ ++ ds₂)) :
    Joinable E (apps F ds₁) ∧ JoinList cs ds₂
theorem saw_items_canonical {F : Term} {ds₁ ds₂ : List Term} (n : Nat) (hF : NoHnf F)
    (hl : (blk sawC 0 n).length = ds₂.length) (h2 : sawT0 ⟶* apps F (ds₁ ++ ds₂)) :
    Joinable (sawEng n) (apps F ds₁) ∧ JoinList (blk sawC 0 n) ds₂
```

- [ ] **Step 1: Statements with `sorry`; build.** - [ ] **Step 2: Prove** (`confluence h1 h2`, rewrite with `apps_append`, `joinable_apps_of_noHnf hE (hF.apps ds₁)`). - [ ] **Step 3: Build, pin `items_canonical`, commit** `"Stage 431: canonicity — any head-divergent decomposition of a term has the same items up to convertibility"`.

### Task 7: The counter reading (written by the controller after Task 2)

**Files:** `Sawtooth.lean` (append), `Audit.lean`.

**Interfaces:**
- Produces, whatever the route: `theorem sawItem_not_joinable (b j j' : Nat) (hj : j < b) (hj' : j' < b) (hne : j ≠ j') : ¬ Joinable (sawItem j b) (sawItem j' b)`.
- The controller fills in: the parametric path, the per-family head-divergence lemmas (each in the style of Task 5b with its own shape predicate), the hnf lemmas (`∃ a c, X ⟶* app (app S a) c`, by `headStepsN_sound`/explicit chains), and the chain of `joinable_app_iff_of_noHnf'`/`hnf2_of_joinable` applications ending in `not_joinable_of_noHnf_hnf2`. Steps follow the Task 3 pattern (statements, build, proofs, pin, commit). If Task 2 found no path, the stream-reading fallback of spec §5 is written here instead.

### Task 8: Theorem S and the corollary

**Files:** `Sawtooth.lean` (append), `Audit.lean`.

**Interfaces:**
- Consumes: `sawItem_not_joinable` (Task 7), `sawChain`, `sawEng_noHnf`, `sawSt_cycleStart`, `sawSt_countdown_shift`, `sawC_of_countdown`, `cycleStart_ge`, `joinable_apps_of_noHnf`, `JoinList`.
- Produces:

```lean
theorem sawtooth_nonperiodic (j₀ p : Nat) (hp : 1 ≤ p) :
    ∃ i, j₀ ≤ i ∧ ¬ Joinable (sawC i) (sawC (i + p))
theorem saw_recurrence_periodic {j p : Nat} (hp : 1 ≤ p) (hrec : Joinable (sawEng j) (sawEng (j + p))) :
    ∀ i, j < i → Joinable (sawC i) (sawC (i + p))
theorem sawtooth_no_recurrence (j p : Nat) (hp : 1 ≤ p) : ¬ Joinable (sawEng j) (sawEng (j + p))
```

- [ ] **Step 1: Statements with `sorry`; build.**
- [ ] **Step 2: Prove.** `sawtooth_nonperiodic`: take `b := max j₀ (p + 1)` (so `p ≤ b - 1` and `cycleStart b ≥ b ≥ j₀` by `cycleStart_ge`), `i := cycleStart b + 1`; then `sawC i = sawItem (b-1) b` and `sawC (i+p) = sawItem (b-1-p) b` by `sawSt_countdown_shift` and `sawC_of_countdown`, and `sawItem_not_joinable` with `hne` from `p ≥ 1`. `saw_recurrence_periodic`: from `hrec` and `sawChain j p`, `sawChain (j+p) p`, `joinable_apps_of_noHnf (sawEng_noHnf _) (sawEng_noHnf _)` (lengths equal by `blk` length lemma — prove `blk_length` if absent) gives the next-block recurrence and `JoinList`; induction on the block index as in `IsStream.periodic_of_recurrence` (`ItemGrowth.lean:359`), then `Nat.div_add_mod` to locate `i`. `sawtooth_no_recurrence`: `sawtooth_nonperiodic (j+1) p hp` gives `i > j`; contradiction with `saw_recurrence_periodic`.
- [ ] **Step 3: Build, pin all three, commit** `"Stage 431: Theorem S — the sawtooth stream is non-periodic up to convertibility from every start; its engines never recur"`.

### Task 9: Write-up and close-out

**Files:**
- Modify: `docs/rta97-notes.md` (append §24), `CONJECTURES.md` (Stage 431 entry), `STATUS.md` (one sentence after the Stage 429/430 sentence), `LAB_NOTEBOOK.md` (entry), `IMPLEMENTATION_PLAN.md` (delete), memory file `rta97-theorem-b.md` + `MEMORY.md` (controller does the memory update, not the implementer).

- [ ] **Step 1: Notes §24 "Theorem S: the sawtooth stream never recurs (Stage 431)"** — statement, the engine table, the reading path with its kinds, the paper statement of the general path-counter invariant (spec §6, last paragraph), the canonicity lemma and why the theorem is about `T₀`, what remains (2-leaf-layer families; C31 in general), footprint line.
- [ ] **Step 2: Ledger entries** in the existing style (see `CONJECTURES.md` "### Stage 429/430" and `STATUS.md` line 591).
- [ ] **Step 3: `lake build`, `python3 -m pytest probes/ -q`, delete `IMPLEMENTATION_PLAN.md`, commit** `"Stage 431 write-up: Theorem S (notes §24), ledgers; plan complete"`.
