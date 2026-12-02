# Theorem S′ (2-leaf-layer sawtooth engine) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Machine-check Theorem S′ — for every trailing argument `y` with the *round property*, the 2-leaf-layer sawtooth engine `F(j, b, y) = T'_j c (T'_{b+1} c) y` never recurs and its block stream is non-periodic up to convertibility — and instantiate it for the 16-leaf hold-out (`y = S (S (S (S S))) S`) and the 14-leaf companion (`y = S S S c`), with the canonicity lemma making the explicit stream THE stream of each term.

**Architecture:** One Python probe pins the engine, the two round properties (symbolically, with `Z`, `W` opaque) and the reading's kind table, all tested against the concrete head sequences. One new Lean file `Universality/Sawtooth2.lean` holds the engine generic in `y` (a `Layer2Round` structure carries `y`'s round property), the explicit stream from any start state, the reading (three lemmas: *shift*, *W-reading*, *same cycle*), the generic theorems, and the two instances. Three small generic lemmas go into `HeadNorm.lean`. The reading needs NO search: a tower-height mismatch between two cycles shifts one stream by `q − 2` items, and a shift by a non-multiple of `q` pairs two block slots whose shapes differ in hnf arity (verified numerically on 2026-12-02 with `lazy_compare`: every slot pair separates at depth 1, the engine shift at node 15/27, the W-reading at 15 → 415 → 4,874 → 54,609 nodes for `b = 0 … 3`).

**Tech Stack:** Lean 4 (`leanprover/lean4:v4.28.0`, no Mathlib, `lake build`); Python 3 probes under `probes/` using `stage416_hc` (hash-consed terms), `stage431_engine` (`head_steps`, `lean_literal`) and `pytest`.

**Spec:** `docs/superpowers/specs/2026-12-02-layer2-sawtooth-theorem-design.md` (the spec's §4 "reading search" is superseded by the derived reading below; the spec's uniform `F` form is the engine used here).

## Global Constraints

- Lean axioms `[propext, Quot.sound]` only; every theorem the instances depend on gets a `#guard_msgs in #print axioms` pin in `CombinatorCalculusPlayground/Audit.lean`; no `sorry`, no `native_decide`, no new axioms; `lake build` passes at every commit.
- New Lean file imported from `CombinatorCalculusPlayground.lean` (after line 44, `Universality.Sawtooth`) and `Audit.lean` (after line 23). `Universality/Sawtooth.lean` is not edited (its `tower` is the 3-leaf layer; this plan defines `tower2`).
- Python: `python3 -m pytest probes/ -q` (currently 21 pass) stays green; probes are single-process (no `poolguard` needed); the probe runs locally in under ten minutes.
- Commits small, each compiles, messages say why; never `--no-verify`. `IMPLEMENTATION_PLAN.md` (created in Task 1) tracks the stage status and is deleted in the last task.
- Notation (indexing chosen so no Nat subtraction appears in a definition): `c₂ = S (S S) (S S)`, `tower2 0 x = x`, `tower2 (n+1) x = S S (tower2 n x)`;
  `saw2F j b y = tower2 j c₂ (tower2 (b+1) c₂) y` (the engine; the fixed tower is `T'_{b+1}`, so `b` is the cycle index from 0),
  `saw2W b y Z = tower2 b c₂ y Z` (the item the engine hands to `y` together with the next state).
  Transitions: `saw2F (j+1) b y ⟶h⁴ y (saw2F j b y) (saw2W b y (saw2F j b y))`; `saw2F 0 b y ⟶h saw2F (b+2) (b+1) y` (reset, no items);
  round property of `y`: `y Z W ⟶h* apps Z (l Z W)` with `(l Z W).length = q ≥ 3` for all `Z`, `W`.
  `apps E [a₁, …, aₙ] = E a₁ ⋯ aₙ`: the FIRST list element is the innermost application = the LATEST item; `blk` and `saw2Flat` follow this (latest first).
- Stream states are pairs `(j, b) : Nat × Nat` with engine `saw2E y (j, b) = saw2F (j+1) b y` (so every state has a round available); `saw2Next (j+1, b) = (j, b)`, `saw2Next (0, b) = (b+1, b+1)`; cycle `b` has `b+1` rounds; the block emitted by state `(j, b)` is `saw2Block y l (j, b) = l (saw2F j b y) (saw2W b y (saw2F j b y))`.

## Review Focus

1. List order: the probe's `permanent_items` are earliest-first, `apps` lists are latest-first; a reversed literal would make `test_predicted_stream_matches_concrete_stream` (Task 1) fail and `saw2C_block` (Task 5) false — test: Task 1 compares `instantiate(sym_block)[::-1]` with the concrete block, Task 5 states `saw2C_block` with `.reverse`.
2. The round property by `rfl` through `headStepsN` with free `Z`, `W`: every intermediate term is `S`-headed, so the matcher never cases on `Z`/`W`; if `rfl` still fails the fallback is explicit `HeadStep.root`/`HeadStep.arg` steps — test: `holdRound.round` and `compRound.round` (Tasks 6, 7) are closed by `headStepsN_sound rfl` or the explicit chain, never by `sorry`.
3. `NoHnf.of_headCycle` demands a FIRST explicit head step from every `P`-state; the reset state `saw2F 0 b y` has exactly one (the reset) and then `HeadSteps.refl` — test: `saw2F_noHnf` (Task 2) is proved for all `j` including `j = 0`.
4. Cycle-index arithmetic from a start state `(j₀, b₀)`: `saw2CycleStart s₀ 0 = j₀ + 1` is the index of state `(b₀+1, b₀+1)` — test: `saw2St_cycleStart` (Task 3) and the hold-out instance check `saw2St (1,1) 2 = (2, 2)` by `decide` (Task 6).
5. The non-periodicity witness must land in a cycle `b > p` with index `≥ n₀` — test: `saw2CycleStart_ge` (Task 3) and the proof of `saw2_engines_nonperiodic` (Task 5) with `k := n₀ + p` and `b := b₀ + k + 1`.

---

### Task 1: Engine probe — engine table, round properties, kind table, tested

**Files:**
- Create: `probes/stage433_engine2.py`, `IMPLEMENTATION_PLAN.md`
- Test: `probes/test_stage433_engine2.py`

**Interfaces:**
- Consumes: `stage416_hc` (`app, S, head_step, spine, unspine, permanent_items, node, lazy_compare, LV`), `stage417_decreasing.parse`, `stage431_engine.head_steps, lean_literal`.
- Produces:
  - Hash-consed builders `C2`, `tower2(n, x)`, `F(j, b, y)`, `W(b, y, Z)` (plan notation); `block(j, b, y, ry) -> list` (the `l`-list of the round `F(j+1,b,y) → apps F(j,b,y) l`, in **apps order, latest first**, obtained by `4 + ry` head steps and stripping the spine of `F(j,b,y)`; raises if the spine prefix is not `F(j,b,y)`); `predicted_stream(prefix, s0, n_items, y, ry) -> list` (earliest first: `prefix` (earliest first) then, for states `s0, next(s0), …`, each block reversed); `next(s)`.
  - A symbolic reducer with atoms: `sym_parse(str)`, `sym_head_step(t)`, `sym_round(y_str) -> (steps, [items])` (head-reduces `y Z W` with atoms `Z`, `W` until the head is `Z`; items in apps order), `sym_lean(t) -> str` (renders with `app`, `S`, `Z`, `W`), `instantiate(sym, Z, W) -> hc term`.
  - Constants: `HOLD_T`, `HOLD_Y = 'S (S (S (S S))) S'`, `COMP_T`, `COMP_Y = 'S S S (S (S S) (S S))'`, `RY = {HOLD_Y: 6, COMP_Y: 13}`.
  - `kinds_table(y, ry, j, b) -> list[list]` — for each slot of `block(j, b, y, ry)` (apps order) the kinds `H.node(child)[0]` of its first six children.

- [ ] **Step 1: Write the failing tests**

```python
# probes/test_stage433_engine2.py
import os, sys
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
import pytest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
from stage417_decreasing import parse
import stage433_engine2 as E

@pytest.fixture(autouse=True)
def unfrozen():
    H.BASE[0] = 0   # as in test_stage431_engine: the engine terms are permanent

YS = [(E.HOLD_Y, 6, 3), (E.COMP_Y, 13, 5)]

def test_round_property_symbolic():
    for ys, ry, q in YS:
        steps, items = E.sym_round(ys)
        assert steps == ry and len(items) == q

def test_round_property_hold_out_literal():
    _, items = E.sym_round(E.HOLD_Y)
    assert [E.sym_lean(t) for t in items] == [
        "W", "app (app Z (app S Z)) W",
        "app (app (app Z (app S Z)) (app (app S Z) (app Z (app S Z)))) W"]

def test_round_property_companion_slot_shapes():
    _, items = E.sym_round(E.COMP_Y)
    assert E.sym_lean(items[0]) == "app (app Z (app (app S S) Z)) (app (app (app S (app S S)) (app S S)) Z)"
    assert E.sym_lean(items[4]) == "W"
    assert E.sym_lean(items[3]) == "app (app Z (app (app (app S (app S S)) (app S S)) Z)) " + "(" + E.sym_lean(items[0]) + ")"

def test_symbolic_round_instantiates_to_concrete_block():
    for ys, ry, q in YS:
        y = parse(ys); _, items = E.sym_round(ys)
        for b in range(0, 6):
            for j in range(0, b + 3):
                Z = E.F(j, b, y); W = E.W(b, y, Z)
                assert [E.instantiate(t, Z, W) for t in items] == E.block(j, b, y, ry)

def test_engine_round_is_four_steps_then_y():
    for ys, ry, q in YS:
        y = parse(ys)
        for b in range(0, 30):
            for j in range(0, b + 3):
                t = E.head_steps(E.F(j + 1, b, y), 4)
                assert t == H.app(H.app(y, E.F(j, b, y)), E.W(b, y, E.F(j, b, y)))

def test_reset_is_one_step():
    for ys, _, _ in YS:
        y = parse(ys)
        for b in range(0, 60):
            assert H.head_step(E.F(0, b, y)) == E.F(b + 2, b + 1, y)

def test_prefixes():
    y = parse(E.HOLD_Y); t = E.head_steps(parse(E.HOLD_T), 6)
    assert H.spine(t)[:-1] == H.spine(E.F(2, 1, y)) and len(E.HOLD_PREFIX) == 1
    y = parse(E.COMP_Y)
    assert E.head_steps(parse(E.COMP_T), 2) == E.F(1, 0, y) and E.COMP_PREFIX == []

def test_predicted_stream_matches_concrete_stream():
    for ts, ys, ry, s0, prefix in [(E.HOLD_T, E.HOLD_Y, 6, (1, 1), E.HOLD_PREFIX),
                                    (E.COMP_T, E.COMP_Y, 13, (0, 0), E.COMP_PREFIX)]:
        items = H.permanent_items(parse(ts), 9000)
        assert len(items) >= 1000
        assert E.predicted_stream(prefix, s0, len(items), parse(ys), ry) == items

def test_kind_table_hold_out():
    y = parse(E.HOLD_Y); k = E.kinds_table(y, 6, 3, 2)
    assert [row[1][0] for row in k] == ['L', 'H', 'H'] and k[1][1] == ('H', 1) and k[2][1] == ('H', 2)

def test_kind_table_companion():
    y = parse(E.COMP_Y); k = E.kinds_table(y, 13, 3, 2)
    assert [row[0] for row in k] == [('H', 2), ('L', 12), ('L', 12), ('L', 12), ('L', 12)]

def test_reading_sanity():
    for ys, ry, q in YS:
        y = parse(ys)
        l = E.block(3, 2, y, ry); lp = E.block(5, 3, y, ry)
        for d in range(1, q):
            assert H.lazy_compare(l[0], lp[d], 1000)[0] == 'differs'
        Z, Zp = E.F(2, 2, y), E.F(4, 3, y)
        assert H.lazy_compare(Z, H.app(Zp, E.W(2, y, Zp)), 1000)[0] == 'differs'
        for b in range(0, 3):
            assert H.lazy_compare(E.W(b, y, E.F(1, b, y)), E.W(b + 1, y, E.F(1, b + 1, y)), 20000)[0] == 'differs'
        assert H.lazy_compare(E.F(2, 1, y), E.F(1, 1, y), 20000)[0] == 'differs'
```

- [ ] **Step 2: Run the tests to verify they fail**

Run: `python3 -m pytest probes/test_stage433_engine2.py -q` → FAIL (ImportError: no module `stage433_engine2`).

- [ ] **Step 3: Implement `probes/stage433_engine2.py`**

Header comment: Stage 433, the 2-leaf-layer engine in the plan's indexing. `HOLD_T = 'S (S (S (S S))) (S (S S)) (S S) (S (S (S (S S))) S)'`, `COMP_T = 'S (S (S S) (S S)) (S S S) (S (S S) (S S))'`. `HOLD_PREFIX` computed at import: the bottom spine argument of `head_steps(parse(HOLD_T), 6)` (a one-element list); `COMP_PREFIX = []`. Symbolic terms are nested tuples `('app', f, x)` or atom strings (`'S'`, `'Z'`, `'W'`); `sym_head_step` fires the head redex `S f g x → f x (g x)` only. `predicted_stream(prefix, s0, n, y, ry)` loops states and appends `block(j, b, y, ry)[::-1]`. `kinds_table` uses `H.node`. `if __name__ == '__main__':` prints, as Lean literals: `holdY`, `compY`, the two `l` functions as `fun Z W => [...]` (via `sym_lean`), `holdT`, `compT`, the hold-out prefix item, the kinds tables for `(j, b) = (3, 2)`, and the reading-sanity node counts (`lazy_compare` with budget 300000 for W-reading `b = 0..3` and same-cycle engines `b = 1, 2`). This printout is what Tasks 6–7 copy.

- [ ] **Step 4: Run the tests to verify they pass**

Run: `python3 -m pytest probes/test_stage433_engine2.py -q` → 11 passed (the stream test takes about a minute; if more than three minutes, lower 9000/3000 to 6000/2000 in test and plan).

- [ ] **Step 5: Run the probe, create `IMPLEMENTATION_PLAN.md`, commit**

```bash
cd probes && python3 stage433_engine2.py > stage433_engine2.out && cd ..
```
`IMPLEMENTATION_PLAN.md`: the CLAUDE.md template with stages = Tasks 1–8 of this plan (name, goal, success criteria, tests, status); mark Task 1 Complete.
```bash
git add probes/stage433_engine2.py probes/test_stage433_engine2.py probes/stage433_engine2.out IMPLEMENTATION_PLAN.md
git commit -m "Stage 433: the 2-leaf-layer engine probe — round properties of both y pinned symbolically, engine table and streams tested, kind table for the reading"
```

### Task 2: Generic engine in Lean — `Universality/Sawtooth2.lean` part 1, plus three `HeadNorm.lean` lemmas

**Files:**
- Create: `CombinatorCalculusPlayground/Universality/Sawtooth2.lean` (imports `Universality.Sawtooth`)
- Modify: `CombinatorCalculusPlayground/Universality/HeadNorm.lean` (append), `CombinatorCalculusPlayground.lean:44`, `CombinatorCalculusPlayground/Audit.lean:23` and its end (pins).

**Interfaces:**
- Consumes: `HeadStep.root/arg`, `HeadSteps.refl/tail/trans/congArg/congApps`, `HeadStep.det`, `HeadStep.spine_ge_three`, `NoHnf.of_headSeq`, `NoHnf.of_headSteps_to`, `NoHnf.of_joinable`, `NoHnf.apps/app`, `hnf2_of_joinable`, `Steps.hnf2_shape`, `KFree`, `apps`, `apps_append`, `HeadStep.apps`, `headStep?`, `headStepsN`, `headStepsN_sound` (all in `HeadNorm.lean`/`Sawtooth.lean`/`SelfPrefix.lean`/`ItemGrowth.lean`).
- Produces (exact statements):

```lean
-- HeadNorm.lean (append)
/-- A K-free term all of whose head reducts lie on a head path between `P`-states is head-divergent:
every `P`-state takes at least one head step and reaches a `P`-state again. -/
theorem NoHnf.of_headCycle {t : Term} (hK : KFree t) (P : Term → Prop)
    (hnext : ∀ s, P s → ∃ s₁ s', HeadStep s s₁ ∧ HeadSteps s₁ s' ∧ P s') (ht : P t) : NoHnf t
theorem not_joinable_of_noHnf_hnf1 {t u a : Term} (hK : KFree u) (ht : NoHnf t) (hu : u ⟶* app S a) : ¬ Joinable t u
theorem not_joinable_hnf1_hnf2 {a b c : Term} : ¬ Joinable (app S a) (app (app S b) c)

-- Sawtooth2.lean
def saw2c : Term := app (app S (app S S)) (app S S)
def tower2 : Nat → Term → Term
  | 0, x => x
  | n + 1, x => app (app S S) (tower2 n x)
def saw2F (j b : Nat) (y : Term) : Term := app (app (tower2 j saw2c) (tower2 (b+1) saw2c)) y
def saw2W (b : Nat) (y Z : Term) : Term := app (app (tower2 b saw2c) y) Z
/-- `y` has the round property with item list `l` of constant length `q ≥ 3`; slot `sW` of the list is `W`
itself and slot `sH` is `Z` applied to a fixed list `g Z W` of length `r`. -/
structure Layer2Round (y : Term) (l : Term → Term → List Term) (q : Nat) where
  sW : Nat
  sH : Nat
  g : Term → Term → List Term
  r : Nat
  kfree : KFree y
  q3 : 3 ≤ q
  length : ∀ Z W, (l Z W).length = q
  round : ∀ Z W, HeadSteps (app (app y Z) W) (apps Z (l Z W))
  sW_lt : sW < q
  wslot : ∀ Z W, (l Z W).getD sW S = W
  sH_lt : sH < q
  hslot : ∀ Z W, (l Z W).getD sH S = apps Z (g Z W)
  g_length : ∀ Z W, (g Z W).length = r
theorem tower2_succ (n : Nat) (x : Term) : tower2 (n+1) x = app (app S S) (tower2 n x)   -- rfl
theorem saw2F_step (j b : Nat) (y : Term) :
    HeadStep (saw2F (j+1) b y) (app (app (app S (tower2 (b+1) saw2c)) (app (tower2 j saw2c) (tower2 (b+1) saw2c))) y)
theorem saw2F_round_eng (j b : Nat) (y : Term) :
    HeadSteps (saw2F (j+1) b y) (app (app y (saw2F j b y)) (saw2W b y (saw2F j b y)))      -- 4 head steps
theorem saw2F_reset (b : Nat) (y : Term) : HeadStep (saw2F 0 b y) (saw2F (b+2) (b+1) y)
theorem saw2c_kfree : KFree saw2c
theorem tower2_kfree {x : Term} (hx : KFree x) (n : Nat) : KFree (tower2 n x)
theorem saw2F_kfree (j b : Nat) {y : Term} (hy : KFree y) : KFree (saw2F j b y)
theorem saw2W_kfree (b : Nat) {y Z : Term} (hy : KFree y) (hZ : KFree Z) : KFree (saw2W b y Z)
theorem saw2W_succ_eng (m : Nat) (y Z : Term) :
    HeadSteps (saw2W (m+1) y Z) (app (app y Z) (saw2W m y Z))                                   -- 2 head steps
theorem saw2W_zero (y Z : Term) :
    HeadSteps (saw2W 0 y Z) (apps Z [app (app y (app (app S S) y)) Z, app (app y Z) (app (app y (app (app S S) y)) Z)])  -- 5 head steps

section
variable {y : Term} {l : Term → Term → List Term} {q : Nat} (hR : Layer2Round y l q)
theorem saw2F_round (j b : Nat) :
    HeadSteps (saw2F (j+1) b y) (apps (saw2F j b y) (l (saw2F j b y) (saw2W b y (saw2F j b y))))
theorem saw2W_succ (m : Nat) (Z : Term) : HeadSteps (saw2W (m+1) y Z) (apps Z (l Z (saw2W m y Z)))
theorem saw2F_noHnf (j b : Nat) : NoHnf (saw2F j b y)
theorem saw2W_noHnf (m : Nat) {Z : Term} (hZ : NoHnf Z) (hZk : KFree Z) : NoHnf (saw2W m y Z)
end
```

- [ ] **Step 1: Statements with `sorry` bodies; add the imports; `lake build`** → succeeds with `sorry` warnings only in the two files. Section variables that a proof uses but the statement does not mention (`hR`, later `hS`, `hT`) must be brought in with `include hR` (section-wide) or `include hR in theorem …`; Lean 4 drops unmentioned variables otherwise.
- [ ] **Step 2: Prove.** `NoHnf.of_headCycle`: first `∀ w, HeadSteps t w → ∃ s', P s' ∧ HeadSteps w s'` by induction on `HeadSteps t w` (base: `⟨t, ht, refl⟩`; step `w ⟶h w'`: from the IH's `HeadSteps w s'`, if it is `refl` then `P w` and `hnext` gives a path whose first step is `w ⟶h w'` by `HeadStep.det`; otherwise its first step is `w ⟶h w'` by `HeadStep.det` and the rest is the witness); then `NoHnf.of_headSeq`: a reduct `w` with a `P`-successor either equals it (then `hnext` gives a step) or has a first step; either way `HeadStep.spine_ge_three`. `not_joinable_of_noHnf_hnf1`: `NoHnf.of_joinable hK ht h` then `.self` on `app S a` (`spineLength = 1`). `not_joinable_hnf1_hnf2`: `hnf2_of_joinable h.symm (Steps.refl _)` gives `app S a ⟶* app (app S a') b'`, impossible by `Steps.app_S_shape` (make it non-private or re-prove: a reduct of `app S a` is `app S a'`). `saw2F_step`/`saw2F_round_eng`/`saw2F_reset`/`saw2W_succ_eng`/`saw2W_zero`: explicit `HeadStep.root` under `HeadStep.arg` (the redex is always at the spine head with the trailing arguments carried by `arg`); check each against the plan's Global Constraints line by hand first. `saw2F_round`: `(saw2F_round_eng j b y).trans (hR.round _ _)`. `saw2W_succ` likewise. `saw2F_noHnf`: `NoHnf.of_headCycle (saw2F_kfree j b hR.kfree) (fun t => ∃ j b as, t = apps (saw2F j b y) as)` — `hnext` for `j+1`: first step `(saw2F_step …).apps as`, rest `(saw2F_round …)` lifted by `HeadSteps.congApps` and `apps_append`; for `0`: first step `(saw2F_reset b y).apps as`, rest `HeadSteps.refl`. `saw2W_noHnf`: `m+1`: `NoHnf.of_headSteps_to (saw2W_kfree …) (saw2W_succ hR m Z) (hZ.apps _)`; `0`: same with `saw2W_zero`.
- [ ] **Step 3: Build, pin, commit.** Pins (`Audit.lean`, in the Stage 431 style, header comment `-- Stage 433: …`): `NoHnf.of_headCycle`, `saw2F_noHnf`, `saw2W_noHnf`. Update `IMPLEMENTATION_PLAN.md`.
```bash
git add CombinatorCalculusPlayground/Universality/Sawtooth2.lean CombinatorCalculusPlayground/Universality/HeadNorm.lean CombinatorCalculusPlayground.lean CombinatorCalculusPlayground/Audit.lean IMPLEMENTATION_PLAN.md
git commit -m "Stage 433: the 2-leaf-layer engine in Lean, generic in the trailing argument — towers, the 4-step round, the reset, head divergence by a head-cycle invariant"
```

### Task 3: The explicit stream from any start state

**Files:** `Sawtooth2.lean` (append), `Audit.lean` (pins), `IMPLEMENTATION_PLAN.md`.

**Interfaces:**
- Consumes: Task 2; `joinable_apps_of_noHnf`, `JoinList`, `Joinable.of_steps/symm/trans`, `HeadStep.apps`, `HeadSteps.congApps`, `apps_append`.
- Produces (inside the `hR` section):

```lean
def saw2Next : Nat × Nat → Nat × Nat
  | (j+1, b) => (j, b)
  | (0, b) => (b+1, b+1)
def saw2E (y : Term) : Nat × Nat → Term | (j, b) => saw2F (j+1) b y
def saw2Block (y : Term) (l : Term → Term → List Term) : Nat × Nat → List Term
  | (j, b) => l (saw2F j b y) (saw2W b y (saw2F j b y))
theorem saw2E_round (s : Nat × Nat) : HeadSteps (saw2E y s) (apps (saw2E y (saw2Next s)) (saw2Block y l s))
theorem saw2E_noHnf (s) : NoHnf (saw2E y s)
theorem saw2Block_length (s) : (saw2Block y l s).length = q
def saw2St (s₀ : Nat × Nat) : Nat → Nat × Nat
  | 0 => s₀
  | n + 1 => saw2Next (saw2St s₀ n)
/-- the items of rounds `n+m-1, …, n`, latest first -/
def saw2Flat (y) (l) (s₀ : Nat × Nat) (n : Nat) : Nat → List Term
  | 0 => []
  | m + 1 => saw2Block y l (saw2St s₀ (n + m)) ++ saw2Flat y l s₀ n m
theorem saw2Flat_length (s₀ n m) : (saw2Flat y l s₀ n m).length = q * m
theorem saw2Flat_split (s₀ n m k) : saw2Flat y l s₀ n (m + k) = saw2Flat y l s₀ (n + m) k ++ saw2Flat y l s₀ n m
theorem saw2Chain (s₀ n m) : HeadSteps (saw2E y (saw2St s₀ n)) (apps (saw2E y (saw2St s₀ (n+m))) (saw2Flat y l s₀ n m))
theorem saw2St_snd_mono (s₀ n) : s₀.2 ≤ (saw2St s₀ n).2
theorem saw2St_countdown (s₀ n j b m) (h : saw2St s₀ n = (j, b)) (hm : m ≤ j) : saw2St s₀ (n + m) = (j - m, b)
/-- index of the first state `(b₀+k+1, b₀+k+1)` of cycle `b₀+k+1`, from start `(j₀, b₀)` -/
def saw2CycleStart (s₀ : Nat × Nat) : Nat → Nat
  | 0 => s₀.1 + 1
  | k + 1 => saw2CycleStart s₀ k + (s₀.2 + k + 2)
theorem saw2St_cycleStart (s₀ k) : saw2St s₀ (saw2CycleStart s₀ k) = (s₀.2 + k + 1, s₀.2 + k + 1)
theorem saw2CycleStart_ge (s₀ k) : k ≤ saw2CycleStart s₀ k
theorem saw2_block_shift {s s' : Nat × Nat} (h : Joinable (saw2E y s) (saw2E y s')) :
    Joinable (saw2E y (saw2Next s)) (saw2E y (saw2Next s')) ∧ JoinList (saw2Block y l s) (saw2Block y l s')
theorem saw2_recurrence_periodic {s₀ : Nat × Nat} {n p : Nat}
    (h : Joinable (saw2E y (saw2St s₀ n)) (saw2E y (saw2St s₀ (n + p)))) :
    ∀ i, n ≤ i → Joinable (saw2E y (saw2St s₀ i)) (saw2E y (saw2St s₀ (i + p))) ∧
      JoinList (saw2Block y l (saw2St s₀ i)) (saw2Block y l (saw2St s₀ (i + p)))
```

- [ ] **Step 1: Statements with `sorry`; build.**
- [ ] **Step 2: Prove.** `saw2E_round` by cases on `s`: `(j+1, b)`: `saw2F_round hR (j+1) b`; `(0, b)`: `(saw2F_round hR 0 b).trans (HeadSteps.tail ((saw2F_reset b y).apps _) (HeadSteps.refl _))`. `saw2Chain` by induction on `m` as `sawChain` (`Sawtooth.lean:361`), with `apps_append`. `saw2St_countdown` by induction on `m` (`saw2Next (j+1, b) = (j, b)`); `saw2St_cycleStart` by induction on `k`: base `saw2St s₀ (s₀.1 + 1)`: countdown `s₀.1` steps from `(s₀.1, s₀.2)` to `(0, s₀.2)` then one `saw2Next`; step: countdown `s₀.2 + k + 1` steps from `(b, b)` to `(0, b)` then one step to `(b+1, b+1)` — rewrite `saw2CycleStart s₀ (k+1) = (saw2CycleStart s₀ k + (s₀.2+k+1)) + 1`. `saw2_block_shift`: `saw2E_round` on both, `Joinable.of_steps`, `joinable_apps_of_noHnf (saw2E_noHnf _) (saw2E_noHnf _) (by simp [saw2Block_length])`. `saw2_recurrence_periodic`: induction on `i - n` (or on `i` with `n ≤ i`), each step `saw2_block_shift`; note `saw2St s₀ (i+1) = saw2Next (saw2St s₀ i)` is `rfl` and `saw2St s₀ (i+1+p) = saw2Next (saw2St s₀ (i+p))` needs `Nat.add_right_comm`.
- [ ] **Step 3: Build, pin `saw2Chain`, `saw2_recurrence_periodic`, commit** `"Stage 433: the explicit stream of the 2-leaf-layer engine from any start state — rounds, blocks, chains, cycle indices; engine recurrence makes the block stream periodic"`. Update `IMPLEMENTATION_PLAN.md`.

### Task 4: The reading — shift, W-reading, same cycle

**Files:** `Sawtooth2.lean` (append), `Audit.lean`, `IMPLEMENTATION_PLAN.md`.

**The mechanism (derived and checked numerically 2026-12-02).** Two engines `Z`, `Z'` with `Z` compared against `Z' · ds₁` (`1 ≤ |ds₁| ≤ q−1`): one round each gives `apps Z₁ l₁` versus `apps Z₁' (l₁' ++ ds₁)`; peeling `q` items pairs slot `0` of `l₁` with slot `d = |ds₁|` of `l₁'`, two block slots of different shape (`Layer2Slots.mismatch`). Towers `m` and `m+1`: `saw2W m y Z ⟶h* apps Z (l Z (saw2W (m-1) y Z))` for `m ≥ 1` but `saw2W 0 y Z ⟶h* apps Z [A₁, A₂]` (two items), so comparing `saw2W m y Z` with `saw2W (m+1) y Z'` descends `m` times through the `W`-slot (`wslot`) and ends in the shift lemma with `|ds₁| = q − 2`. Two states of one cycle `b ≥ 1` with counters `k > k'`: after `k'` rounds the first is `saw2F (k−k') b y` and the second has reset to `saw2F (b+2) (b+1) y`; one more round each hands `y` the items `saw2W b y Z₁` and `saw2W (b+1) y Z₂` — the W-reading at `m = b`.

**Interfaces:**
- Consumes: Tasks 2–3; `joinable_apps_of_noHnf`, `JoinList`, `List.take_append_drop`, `List.getD` lemmas (`List.getD_eq_getElem?_getD`, `List.getElem?_append_left/right`, `List.getElem?_drop` or equivalents in core).
- Produces:

```lean
structure Layer2Slots (y : Term) (l : Term → Term → List Term) (q : Nat) : Prop where
  mismatch : ∀ d, 1 ≤ d → d ≤ q - 1 → ∀ (b b' : Nat) (Z Z' : Term), 1 ≤ b → 1 ≤ b' →
    NoHnf Z → KFree Z → NoHnf Z' → KFree Z' →
    ¬ Joinable ((l Z (saw2W b y Z)).getD 0 S) ((l Z' (saw2W b' y Z')).getD d S)
theorem JoinList.getD {as bs : List Term} (h : JoinList as bs) (i : Nat) (hi : i < as.length) :
    Joinable (as.getD i S) (bs.getD i S)
theorem joinable_apps_of_headSteps {T U E F : Term} {l₁ ds₁ ds₂ : List Term} (hE : NoHnf E) (hF : NoHnf F)
    (hl : l₁.length = ds₂.length) (hT : HeadSteps T (apps E l₁)) (hU : HeadSteps U (apps F (ds₁ ++ ds₂)))
    (h : Joinable T U) : Joinable E (apps F ds₁) ∧ JoinList l₁ ds₂
-- inside the hR section, with (hS : Layer2Slots y l q):
theorem saw2F_round_any (j b : Nat) (hb : 1 ≤ b) :
    ∃ j₁ b₁, 1 ≤ b₁ ∧ HeadSteps (saw2F j b y) (apps (saw2F j₁ b₁ y) (l (saw2F j₁ b₁ y) (saw2W b₁ y (saw2F j₁ b₁ y))))
theorem saw2_shift (j b j' b' : Nat) (hb : 1 ≤ b) (hb' : 1 ≤ b') (ds₁ : List Term)
    (hd : 1 ≤ ds₁.length) (hd' : ds₁.length ≤ q - 1) : ¬ Joinable (saw2F j b y) (apps (saw2F j' b' y) ds₁)
theorem saw2_wreading (m j b j' b' : Nat) (hb : 1 ≤ b) (hb' : 1 ≤ b') :
    ¬ Joinable (saw2W m y (saw2F j b y)) (saw2W (m+1) y (saw2F j' b' y))
theorem saw2_same_cycle (b k k' : Nat) (hb : 1 ≤ b) (hk : k' < k) : ¬ Joinable (saw2F k b y) (saw2F k' b y)
```

- [ ] **Step 1: Statements with `sorry`; build.**
- [ ] **Step 2: Prove.** `joinable_apps_of_headSteps`: rewrite `apps F (ds₁ ++ ds₂) = apps (apps F ds₁) ds₂` (`apps_append`), then `joinable_apps_of_noHnf hE (hF.apps ds₁) hl` on `((Joinable.of_steps hT.steps).symm.trans h).trans (Joinable.of_steps hU.steps)` (as `joinList_of_headSteps`, `Sawtooth.lean:676`). `saw2F_round_any`: `j+1`: `⟨j, b, hb, saw2F_round hR j b⟩`; `0`: `⟨b+1, b+1, _, HeadSteps.tail (saw2F_reset b y) (saw2F_round hR (b+1) (b+1))⟩`. `saw2_shift`: `intro h`; `round_any` on both; set `d := ds₁.length`, `l₁' := l Z₁' W₁'`; `l₁' ++ ds₁ = l₁'.take d ++ (l₁'.drop d ++ ds₁)` (`List.take_append_drop`, `List.append_assoc`); lengths: `(l₁'.drop d ++ ds₁).length = (q - d) + d = q = l₁.length` (`List.length_drop`, `hR.length`, `Nat.sub_add_cancel`); `joinable_apps_of_headSteps` with `hU := (round).congApps ds₁` rewritten by `apps_append`; from the `JoinList` take `.getD 0` (`0 < q`) and rewrite `(l₁'.drop d ++ ds₁).getD 0 S = l₁'.getD d S` (`d < q`); contradiction with `hS.mismatch d hd hd' b₁ b₁' Z₁ Z₁' …` (`NoHnf`/`KFree` of the engines from Task 2). `saw2_wreading` by induction on `m` (the engines are fixed): `0`: `saw2W_zero` versus `saw2W_succ hR 0 Z'`; split `l Z' (saw2W 0 y Z') = take (q-2) ++ drop (q-2)` (`|drop| = 2`); `joinable_apps_of_headSteps` gives `Joinable Z (apps Z' (take (q-2) …))`; `saw2_shift` with `ds₁ := take (q-2) …` (`1 ≤ q - 2` from `hR.q3`). `m+1`: `saw2W_succ` on both, equal lengths (`ds₁ := []`), `JoinList.getD hR.sW` with `hR.wslot` twice gives `Joinable (saw2W m y Z) (saw2W (m+1) y Z')`, the IH. `saw2_same_cycle`: `intro h`; case `k' = 0`: `saw2F k b y = saw2F (k-1+1) b y ⟶h* apps (saw2F (k-1) b y) l₁` (`saw2F_round`) and `saw2F 0 b y ⟶h apps (saw2F (b+2) (b+1) y) [] ⟶h* apps (saw2F (b+1) (b+1) y) l₂` (`saw2F_reset`, `saw2F_round`); case `k' = k''+1`: `saw2Chain` from states `(k-1, b)` and `(k'', b)` for `k'` rounds (`saw2St_countdown` places the first at `(k-1-k', b)` and the second — `k'' + 1` rounds from `(k'', b)` — at `(b+1, b+1)`; equal flat lengths), `joinable_apps_of_noHnf` gives `Joinable (saw2F (k-k') b y) (saw2F (b+2) (b+1) y)`, then one `saw2F_round` each. In both cases finish by `JoinList.getD hR.sW` + `hR.wslot` → `Joinable (saw2W b y Z₁) (saw2W (b+1) y Z₂)` → `saw2_wreading b`. Keep `Nat` subtraction out of statements by writing `k = k' + 1 + d` (`Nat.exists_eq_add_of_lt`).
- [ ] **Step 3: Build, pin `saw2_shift`, `saw2_wreading`, `saw2_same_cycle`, commit** `"Stage 433: the reading — a tower mismatch shifts the item stream by q-2, a shifted block pairs two slots of different hnf arity; states of one cycle with different counters are not convertible"`. Update `IMPLEMENTATION_PLAN.md`.

### Task 5: Theorem S′, generic — engines, blocks, items, canonicity

**Files:** `Sawtooth2.lean` (append), `Audit.lean`, `IMPLEMENTATION_PLAN.md`.

**Interfaces:**
- Consumes: Tasks 3–4; `items_canonical` (`Sawtooth.lean:469`), `Joinable.trans`, `List.reverse_append`, `List.getD` lemmas.
- Produces (inside the `hR`, `hS` section):

```lean
theorem saw2_engines_nonperiodic (s₀ : Nat × Nat) (n₀ p : Nat) (hp : 1 ≤ p) :
    ∃ i, n₀ ≤ i ∧ ¬ Joinable (saw2E y (saw2St s₀ i)) (saw2E y (saw2St s₀ (i + p)))
theorem saw2_no_recurrence (s₀ : Nat × Nat) (n p : Nat) (hp : 1 ≤ p) :
    ¬ Joinable (saw2E y (saw2St s₀ n)) (saw2E y (saw2St s₀ (n + p)))
theorem saw2_blocks_nonperiodic (s₀) (n₀ p) (hp : 1 ≤ p) :
    ∃ i, n₀ ≤ i ∧ ¬ JoinList (saw2Block y l (saw2St s₀ i)) (saw2Block y l (saw2St s₀ (i + p)))
-- the stream of a term T that head-reduces to the engine of s₀ above a prefix (latest first):
variable {T : Term} {s₀ : Nat × Nat} {pre : List Term} (hT : HeadSteps T (apps (saw2E y s₀) pre))   -- `prefix` is a Lean keyword
def saw2Items (y l s₀ pre) (n : Nat) : List Term := saw2Flat y l s₀ 0 n ++ pre
theorem saw2T_chain (n) : HeadSteps T (apps (saw2E y (saw2St s₀ n)) (saw2Items y l s₀ pre n))
theorem saw2T_items_canonical {F : Term} {ds₁ ds₂ : List Term} (n : Nat) (hF : NoHnf F)
    (hl : (saw2Items y l s₀ pre n).length = ds₂.length) (h2 : T ⟶* apps F (ds₁ ++ ds₂)) :
    Joinable (saw2E y (saw2St s₀ n)) (apps F ds₁) ∧ JoinList (saw2Items y l s₀ pre n) ds₂
/-- item `i` (1-based, earliest first): `saw2Items i` holds at least `i` items since `q ≥ 1` -/
def saw2C (y l s₀ pre) (i : Nat) : Term := (saw2Items y l s₀ pre i).reverse.getD (i - 1) S
theorem saw2C_block (n t : Nat) (ht : t < q) :
    saw2C y l s₀ pre (pre.length + q * n + t + 1) = (saw2Block y l (saw2St s₀ n)).reverse.getD t S
theorem saw2_nonperiodic (n₀ p : Nat) (hp : 1 ≤ p) :
    ¬ (∀ i, n₀ ≤ i → Joinable (saw2C y l s₀ pre i) (saw2C y l s₀ pre (i + p)))
/-- the same-slot witness at distance `q * p` (constructive) -/
theorem saw2_nonperiodic_mul (n₀ p : Nat) (hp : 1 ≤ p) :
    ∃ i, n₀ ≤ i ∧ ¬ Joinable (saw2C y l s₀ pre i) (saw2C y l s₀ pre (i + q * p))
```

- [ ] **Step 1: Statements with `sorry`; build.**
- [ ] **Step 2: Prove.** `saw2_engines_nonperiodic`: `k := n₀ + p`, `i := saw2CycleStart s₀ k` (`n₀ ≤ i` by `saw2CycleStart_ge`), `b := s₀.2 + k + 1`; `saw2St s₀ i = (b, b)` and `saw2St s₀ (i + p) = (b - p, b)` (`saw2St_countdown`, `p ≤ b`); engines `saw2F (b+1) b y` and `saw2F (b-p+1) b y`; `saw2_same_cycle b (b+1) (b-p+1) (by omega) (by omega)`. `saw2_no_recurrence`: `(saw2_recurrence_periodic h i hi).1` against `saw2_engines_nonperiodic s₀ hs₀ n p hp`. `saw2_blocks_nonperiodic`: same witness; a `JoinList` of the two blocks gives, at slot `hR.sH`, `Joinable (apps (saw2F b b y) (hR.g …)) (apps (saw2F (b-p) b y) (hR.g …))`; `joinable_apps_of_noHnf` (lengths both `hR.r`) gives `Joinable (saw2F b b y) (saw2F (b-p) b y)`; `saw2_same_cycle`. `saw2T_chain`: `hT.trans ((saw2Chain hR s₀ 0 n).congApps pre)` with `apps_append` and `saw2Items`. `saw2T_items_canonical`: `items_canonical (saw2E_noHnf _) hF hl (saw2T_chain n).steps h2`. `saw2C_block`: unfold; `saw2Items _ (pre.length + q*n + t + 1) = saw2Flat … 0 (N) ++ pre` with `N = pre.length + q*n + t + 1 ≥ n + 1`; `saw2Flat_split` with `N = n + 1 + (N - n - 1)` splits off `saw2Flat … (n+1) _ ++ (saw2Block (saw2St s₀ n) ++ saw2Flat … 0 n)`; reverse (`List.reverse_append`) and index: the reversed list is `pre.reverse ++ (saw2Flat 0 n).reverse ++ (block n).reverse ++ …` and position `pre.length + q*n + t` lands in `(block n).reverse` at offset `t` (`List.getElem?_append_right/left`, `saw2Flat_length`, `List.length_reverse`). `saw2_nonperiodic_mul` is proved first (period `q * p`, explicit same-slot witness): take `k := n₀ + p + pre.length + 1`, `nᵢ := saw2CycleStart s₀ k`, `b := s₀.2 + k + 1`, `t := q - 1 - hR.sH`, `i := pre.length + q * nᵢ + t + 1` (`n₀ ≤ i`); by `saw2C_block`, `c i = (saw2Block (b, b)).reverse.getD t S = (saw2Block (b,b)).getD hR.sH S = apps (saw2F b b y) (hR.g …)` (`List.getD` on `reverse`: index `t` of the reverse is index `q-1-t = hR.sH` of the list) and `c (i + q * p) = c (pre.length + q * (nᵢ + p) + t + 1)` (`Nat.mul_add`, `omega`) `= apps (saw2F (b-p) b y) (hR.g …)` (`saw2St_countdown`); peel (`joinable_apps_of_noHnf`, `hR.g_length`) and `saw2_same_cycle`. `saw2_nonperiodic`: `intro hall` (the assumed period `p`); iterate to `∀ i ≥ n₀, ∀ m, Joinable (c i) (c (i + m * p))` by induction on `m` with `Joinable.trans` (and `⟨_, Steps.refl _, Steps.refl _⟩` for `m = 0`); instantiate `m := q` to contradict `saw2_nonperiodic_mul` (no classical logic; axioms stay `[propext, Quot.sound]`).
- [ ] **Step 3: Build, pin `saw2_no_recurrence`, `saw2_blocks_nonperiodic`, `saw2T_items_canonical`, `saw2_nonperiodic`, commit** `"Stage 433: Theorem S′ generic in y — the 2-leaf-layer engine never recurs, its block and item streams are non-periodic from every start and for every period; canonicity"`. Update `IMPLEMENTATION_PLAN.md`.

### Task 6: Instance 1 — the 16-leaf hold-out

**Files:** `Sawtooth2.lean` (append), `Audit.lean`, `IMPLEMENTATION_PLAN.md`.

**Interfaces:**
- Consumes: Tasks 2–5; `probes/stage433_engine2.out` (literals of `holdY`, `holdL`, `holdT`, the prefix item); `headStepsN_sound`; `not_joinable_of_noHnf_hnf1/hnf2`, `not_joinable_hnf1_hnf2`, `saw2W_succ`, `saw2W_noHnf`, `saw2F_noHnf`.
- Produces:

```lean
def holdY : Term := app (app S (app S (app S (app S S)))) S
def holdL (Z W : Term) : List Term :=
  [W, app (app Z (app S Z)) W, app (app (app Z (app S Z)) (app (app S Z) (app Z (app S Z)))) W]
def holdRound : Layer2Round holdY holdL 3 where
  sW := 0; sH := 1; g := fun Z W => [app S Z, W]; r := 2
  kfree := by decide   -- or repeated KFree.app/KFree.S
  q3 := by decide
  length := fun _ _ => rfl
  round := fun Z W => headStepsN_sound (n := 6) rfl
  sW_lt := by decide; wslot := fun _ _ => rfl; sH_lt := by decide; hslot := fun _ _ => rfl; g_length := fun _ _ => rfl
theorem holdSlots : Layer2Slots holdY holdL 3
def holdT : Term := app (app (app (app S (app S (app S (app S S)))) (app S (app S S))) (app S S)) holdY
def holdPrefix : List Term := [c₁]        -- the literal from stage433_engine2.out
theorem holdT_prefix : HeadSteps holdT (apps (saw2E holdY (1, 1)) holdPrefix)   -- 6 head steps, by decide
theorem holdout_no_recurrence (n p : Nat) (hp : 1 ≤ p) :
    ¬ Joinable (saw2E holdY (saw2St (1, 1) n)) (saw2E holdY (saw2St (1, 1) (n + p)))
theorem holdout_nonperiodic (n₀ p : Nat) (hp : 1 ≤ p) :
    ¬ (∀ i, n₀ ≤ i → Joinable (saw2C holdY holdL (1, 1) holdPrefix i) (saw2C holdY holdL (1, 1) holdPrefix (i + p)))
theorem holdout_nonperiodic_mul (n₀ p : Nat) (hp : 1 ≤ p) :
    ∃ i, n₀ ≤ i ∧ ¬ Joinable (saw2C holdY holdL (1, 1) holdPrefix i) (saw2C holdY holdL (1, 1) holdPrefix (i + 3 * p))
theorem holdout_items_canonical {F : Term} {ds₁ ds₂ : List Term} (n : Nat) (hF : NoHnf F)
    (hl : (saw2Items holdY holdL (1, 1) holdPrefix n).length = ds₂.length) (h2 : holdT ⟶* apps F (ds₁ ++ ds₂)) :
    Joinable (saw2E holdY (saw2St (1, 1) n)) (apps F ds₁) ∧ JoinList (saw2Items holdY holdL (1, 1) holdPrefix n) ds₂
```

- [ ] **Step 1: Statements with `sorry`; build.** Check `example : saw2St (1,1) 2 = (2, 2) := by decide` (Review Focus 4).
- [ ] **Step 2: Prove.** `round`: `rfl` must evaluate `headStepsN 6 (app (app holdY Z) W)` with free `Z`, `W` — every intermediate head is `S`, so the match reduces; if `rfl` fails try `by simp [headStepsN, headStep?, apps, holdL]`, else six explicit `HeadStep.root`/`arg` steps (the printout in `stage433_engine2.out`). `holdSlots.mismatch`: `d ∈ {1, 2}` (`omega` on `1 ≤ d ≤ 2`); `b ≥ 1` so `(holdL Z (saw2W b holdY Z)).getD 0 S = saw2W b holdY Z ⟶h* apps Z [saw2W (b-1) holdY Z, e₂, e₃]` (`saw2W_succ holdRound` after writing `b = b'' + 1`). `d = 1`: the other side is `apps Z' [app S Z', W']`; `joinable_apps_of_headSteps` with `T := apps Z' [app S Z', W']` (`HeadSteps.refl`), `U := saw2W b holdY Z`, `ds₁ := [saw2W b'' holdY Z]`, `ds₂ := [e₂, e₃]`: `JoinList [app S Z', W'] [e₂, e₃]` gives `Joinable (app S Z') (apps Z [app S Z, W₀])` — `not_joinable_of_noHnf_hnf1 (KFree.app KFree.S hZ') ((hZ.apps _)) (Steps.refl _)` (symmetry). `d = 2`: the other side is `apps Z' [app S Z', app (app S Z') (app Z' (app S Z')), W']`, equal lengths 3, `ds₁ := []`; `JoinList.getD … 0` gives `Joinable (saw2W b'' holdY Z) (app S Z')`; `not_joinable_of_noHnf_hnf1 _ (saw2W_noHnf holdRound b'' hZ hZk) (Steps.refl _)`. `holdT_prefix`: `headStepsN_sound (by decide : headStepsN 6 holdT = some _)` (the target unfolds `saw2E`, `saw2F`, `tower2`, `apps`; if `decide` times out use `rfl` after `show`). Theorems: `saw2_no_recurrence holdRound holdSlots (1,1) n p hp`, `saw2_nonperiodic holdRound holdSlots (s₀ := (1,1)) (pre := holdPrefix) n₀ p hp` and `saw2_nonperiodic_mul …` likewise (`s₀`, `pre` are implicit in the item theorems; pass them when the goal does not fix them), `saw2T_items_canonical holdRound holdT_prefix n hF hl h2`.
- [ ] **Step 3: Build, pin `holdout_no_recurrence`, `holdout_nonperiodic`, `holdout_nonperiodic_mul`, `holdout_items_canonical`, commit** `"Stage 433: Theorem S′ for the 16-leaf hold-out — its y has the round property with three items per round; the hold-out's engines never recur"`. Update `IMPLEMENTATION_PLAN.md`.

### Task 7: Instance 2 — the 14-leaf companion

**Files:** `Sawtooth2.lean` (append), `Audit.lean`, `IMPLEMENTATION_PLAN.md`.

**Interfaces:**
- Consumes: as Task 6; the companion literals from `stage433_engine2.out`.
- Produces:

```lean
def compY : Term := app (app (app S S) S) saw2c
/-- `l₀ Z = Z (S S Z) (S c₂ Z)`; the five items are `l₀, l₁, l₂, l₃, W` (apps order, from the probe; note `S c₂ Z`, an hnf with two arguments, NOT `c₂ Z`) -/
def compL (Z W : Term) : List Term := [l₀ Z, l₁ Z, l₂ Z, l₃ Z, W]   -- literals from stage433_engine2.out
def compRound : Layer2Round compY compL 5 where
  sW := 4; sH := 0; g := fun Z _ => [app (app S S) Z, app (app S saw2c) Z]; r := 2
  round := fun Z W => headStepsN_sound (n := 13) rfl; …
theorem compSlots : Layer2Slots compY compL 5
def compT : Term := app (app (app S saw2c) (app (app S S) S)) saw2c
theorem compT_prefix : HeadSteps compT (apps (saw2E compY (1, 1)) (saw2Block compY compL (0, 0)))
theorem companion_no_recurrence (n p : Nat) (hp : 1 ≤ p) :
    ¬ Joinable (saw2E compY (saw2St (1, 1) n)) (saw2E compY (saw2St (1, 1) (n + p)))
theorem companion_nonperiodic (n₀ p : Nat) (hp : 1 ≤ p) :
    ¬ (∀ i, n₀ ≤ i → Joinable (saw2C compY compL (1, 1) (saw2Block compY compL (0, 0)) i)
                              (saw2C compY compL (1, 1) (saw2Block compY compL (0, 0)) (i + p)))
theorem companion_nonperiodic_mul (n₀ p : Nat) (hp : 1 ≤ p) :
    ∃ i, n₀ ≤ i ∧ ¬ Joinable (saw2C compY compL (1, 1) (saw2Block compY compL (0, 0)) i)
                             (saw2C compY compL (1, 1) (saw2Block compY compL (0, 0)) (i + 5 * p))
theorem companion_items_canonical … (as Task 6 with compT, (1, 1), saw2Block compY compL (0, 0))
```

- [ ] **Step 1: Statements with `sorry`; build.**
- [ ] **Step 2: Prove.** `compT_prefix`: `(headStepsN_sound (by decide : headStepsN 2 compT = some (saw2E compY (0, 0)))).trans (saw2E_round compRound (0, 0))` (the stream starts at `(1, 1)` with the five items of state `(0, 0)` as prefix). `compSlots.mismatch` for `d ∈ {1, 2, 3, 4}`: slot `0` of the left is `l₀ Z = apps Z [app (app S S) Z, app (app S saw2c) Z]`; both `app (app S S) Z` and `app (app S saw2c) Z` are syntactically `app (app S a) b`, hnfs with two arguments (so every `not_joinable_of_noHnf_hnf2` below takes `Steps.refl`). `d = 1`: right slot is `apps Z' [S S Z', S c₂ Z', S S (l₀ Z'), Z' (l₀ Z')]`; peel with `ds₁ := [S S Z', S c₂ Z']`, `ds₂ := [S S (l₀ Z'), Z' (l₀ Z')]`: `Joinable (app (app S saw2c) Z) (app Z' (l₀ Z'))` — `not_joinable_of_noHnf_hnf2 … (hZ'.app _) (Steps.refl _)`. `d = 2`: `ds₂ := [Z' (l₀ Z'), l₁ Z']`: `Joinable (app (app S S) Z) (app Z' (l₀ Z'))` — `not_joinable_of_noHnf_hnf2` with `Steps.refl`. `d = 3`: right slot `apps Z' [S c₂ Z', l₀ Z']`, equal lengths; `JoinList.getD … 1`: `Joinable (app (app S saw2c) Z) (l₀ Z')` — `not_joinable_of_noHnf_hnf2 … (hZ'.apps _) (Steps.refl _)`. `d = 4`: right slot is `saw2W b' compY Z' ⟶h* apps Z' (compL Z' (saw2W b'' compY Z'))` (`b' = b'' + 1`, `saw2W_succ compRound`), peel with `ds₂ :=` the last two `[l₃ Z', saw2W b'' compY Z']`: `Joinable (app (app S S) Z) (l₃ Z')` — `not_joinable_of_noHnf_hnf2` (`l₃ Z' = apps Z' [c₂ Z', l₀ Z']` is `NoHnf`).
- [ ] **Step 3: Build, pin `companion_no_recurrence`, `companion_nonperiodic`, `companion_nonperiodic_mul`, `companion_items_canonical`, run the full test suite, commit** `"Stage 433: Theorem S′ for the 14-leaf period-5 companion — five items per round; both 2-leaf-layer instances machine-checked"`. Update `IMPLEMENTATION_PLAN.md`.

### Task 8: Write-up and close-out

**Files:**
- Modify: `docs/rta97-notes.md` (append §26), `CONJECTURES.md` (Stage 433 entry after the Stage 431/432 entries), `STATUS.md` (one sentence after the Stage 429 sentence on line 591), `LAB_NOTEBOOK.md` (entry "2026-12-0x — Stage 433: Theorem S′"), the design doc's title line (`DRAFT, awaiting the user's review` → `implemented by plan docs/superpowers/plans/2026-12-02-layer2-sawtooth-theorem.md; the reading was derived, not searched`), delete `IMPLEMENTATION_PLAN.md`. (The controller updates memory, not the implementer.)

- [ ] **Step 1: Notes §26 "Theorem S′: the 2-leaf-layer sawtooths never recur (Stage 433)"** — statement (generic and both instances), the engine in the uniform `F` form, the `Layer2Round`/`Layer2Slots` hypotheses and what they say about `y`, the reading mechanism (shift by `q − 2`, slot mismatch; the ×11 law explained: a BFS must descend `b` `W`-slots), the kind tables of both `y`, canonicity, what the classification says now (181 fixed-`y` instances need only their `Layer2Slots`; `q = 2` instances have shift 0 and are NOT covered — four terms with `y = S S (S S c)`; the 919 nested terms and the period-8 outlier remain), footprint line.
- [ ] **Step 2: Ledger entries** in the existing style (`CONJECTURES.md` "### Stage 431", `STATUS.md` line 591, `LAB_NOTEBOOK.md` "Stage 431").
- [ ] **Step 3: `lake build`, `python3 -m pytest probes/ -q` (32 passed), delete `IMPLEMENTATION_PLAN.md`, commit** `"Stage 433 write-up: Theorem S′ (notes §26), ledgers; plan complete"`.
