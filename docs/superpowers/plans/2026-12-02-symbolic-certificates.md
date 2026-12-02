# Stage 434: Symbolic Certificates Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Discharge the two hypotheses of Theorem S′ (`Layer2Round`, `Layer2Slots`) for every trailing argument `y` with `q ≥ 3` by computation on symbolic terms, and state the per-term theorems for every certified open sawtooth of rows 12–16.

**Architecture:** A probe computes, per `y`, the symbolic round list, the two slots and a mismatch certificate per `d`, and per term the start state and prefix; it emits them as Lean literals. In Lean, `Universality/Symbolic.lean` adds symbolic terms with holes and the substitution lemma (a symbolic head step is a head step of every instance); `Sawtooth2.lean` weakens `hslot` to a head reduction and lets `mismatch` choose a slot per `d`; `Universality/Certificates.lean` defines the six-rule certificate checker and proves it sound against the intended valuation of the atoms; generated files instantiate the 39 `y` and the certified terms with `decide`.

**Tech Stack:** Lean 4 (`leanprover/lean4:v4.28.0`, no Mathlib, `lake build`); Python 3 probes under `probes/` (`stage416_hc`, `stage417_decreasing.parse`, `stage433_engine2`'s symbolic reducer), `pytest`.

**Spec:** `docs/superpowers/specs/2026-12-02-symbolic-certificates-design.md`

> **As built:** 9 tests (not 10); the full-stream sample is 183 lines (`[::6]`); 794 distinct terms from 1,101 lines, 791 certified and emitted; 39 `y` certified; build times 1.39 s (`Sawtooth2Y`) / 19.5 s (incremental). The emitter has extras beyond the plan (cross-checks against the Stage 433 instances, `allTerms_terms`); `maxRecDepth 8000` on the two list `rfl`s; the probe's `slots()` picks the first slot that head-reduces to a Z-headed term. Pytest totals are now 41.

## Global Constraints

- Lean axioms `[propext, Quot.sound]` only (a pin may report fewer); no `sorry`, `native_decide`, new axioms, `Classical`; every theorem the per-term results depend on is pinned in `CombinatorCalculusPlayground/Audit.lean` (Stage 434 block); `lake build` clean at every commit; new files imported from `CombinatorCalculusPlayground.lean` and `Audit.lean` after the `Universality.Sawtooth2` import. `python3 -m pytest probes/ -q` green (32 now). Probes single-process.
- Build-time budget: generated instance files build in under ten minutes total; otherwise batch smaller or use the fallbacks named in the tasks.
- Symbolic terms: `STerm` with `S`, `var n`, `app`. Two valuations: the round valuation `σ₂ Z W : Nat → Term` (`0 ↦ Z`, `1 ↦ W`, else `S`) and the certificate valuation `σc y b b' Z Z'` (`0 ↦ Z`, `1 ↦ Z'`, `2 + 2k ↦ saw2W (b - k) y Z`, `3 + 2k ↦ saw2W (b' - k) y Z'`). A `W`-atom is `var v` with `v ≥ 2`; its engine atom is `var (v % 2)` and its successor atom `var (v + 2)`. The symbolic round list `lsym` of a `y` uses only `var 0` (`Z`) and `var 1` (`W`); `l Z W := lsym.map (subst (σ₂ Z W))` by definition for every instance made by computation. Python atoms are the strings `'v0'`, `'v1'`, `'v2'`, … (the Lean `var` index) throughout the probe, and `'S'`.
- Certificate rules (exactly these, design §3): `arity`, `hnfVsDiv`, `hnfArg i c`, `peel i c`, `unfoldL cs`, `unfoldR cs`. Symbolic head reduction stops at a var-headed term (`div`) or at `S` with at most two arguments (`hnf k`). `peel` aligns the shorter argument list with the tail of the longer (`drop (|long| − n)`). Unfolding `var v` (a `W`-atom with `k = (v − 2) / 2`): alternatives `[succ]` for `k = 0`, `[zero, succ]` for `k ≥ 1`, where `succ = lsym` renamed by `0 ↦ v % 2, 1 ↦ v + 2` and `zero = [A₁, A₂]` with `A₁ = app (app ysym (app (app S S) ysym)) (var (v % 2))`, `A₂ = app (app ysym (var (v % 2))) A₁`; the unfolded term is `sapps (var (v % 2)) (alt ++ args)`.
- The certified set: the 40 distinct `y` of `probes/stage432_classify.out` (29 `INSTANCE` keys + the most frequent key of each `MIXED` line); certification requires `q ≥ 3` and, for every `1 ≤ d ≤ q − 1`, a slot `s < q − d` and a certificate at depth ≤ 7. Expected: 39 of 40 (the `q = 2` `y = S S (S S c)` fails), 791 of 794 distinct terms before the prefix check. Terms whose prefix check fails are dropped and listed, never a stop.
- Commits small, each compiles, messages say why; never `--no-verify`. `IMPLEMENTATION_PLAN.md` (created in Task 1) tracks stage status and is deleted in the last task.

## Review Focus

1. Kernel `decide` on `checkCert` may be slow or hit recursion limits at depth 7 — test: Task 5 times the build of `Sawtooth2Y.lean` and records it; the fallback (per-`d` `decide` with `set_option maxRecDepth`, or splitting the depth-7 certificates' first unfold by hand) is applied if a single `decide` exceeds 60 s.
2. The two valuations must agree on how `lsym` is instantiated: `Layer2Round.ofSym` requires `lsym` to use only `var 0`/`var 1` — test: `STerm.maxVar` checked by `decide` in `ofSym` (Task 2 defines it, Task 5 uses it), and the unfold rule's soundness rewrites `l Z W_{k+1}` by `subst_srename` (Task 4).
3. The Python checker and the Lean checker must agree — test: Task 5's `decide` on every emitted certificate is the test; Task 1 additionally asserts the Python checker reproduces the hold-out's and the companion's hand-proved mismatches at the slots used in Stage 433 (`s = 0`).
4. The "nested" terms' `y` is a heuristic — test: Task 1 verifies every term's prefix against its concrete stream and reports the dropped list; Task 6 only generates certified, verified terms; §27 states the exceptions.
5. The generated term files may blow the build budget — test: Task 6 measures `lake build` after generating one row, extrapolates, and batches per row (or per 200 terms) accordingly.

---

### Task 1: Certificate probe — symbolic rounds, slots, certificates, term table, Lean emission

**Files:**
- Create: `probes/stage434_certs.py`, `IMPLEMENTATION_PLAN.md`
- Test: `probes/test_stage434_certs.py`

**Interfaces:**
- Consumes: `stage433_engine2` (`sym_parse`, `sym_head_step`, `sym_lean`, `instantiate`, `F`, `W`, `block`, `next`, `head_steps`), `stage416_hc` (`permanent_items`, `spine`, `unspine`, `app`, `S`, `LV`), `stage417_decreasing.parse`, `stage432_classify.out` (the 1,101 open terms with their keys).
- Produces (module functions):
  - `ys_table() -> list[tuple[str, int]]` — the 40 distinct `y` strings with their term counts, `INSTANCE` keys first, then `MIXED` dominant keys, most frequent first.
  - `sym_round(ystr) -> tuple[int, list]` — `(ry, lsym)` with atoms `'v0'` (Z), `'v1'` (W); raises if the head never becomes `v0` within 400 steps.
  - `slots(lsym) -> tuple[int, int, int, list]` — `(sW, sH, rH, gsym)`: `sW` the first slot equal to `'v1'`; `sH` the first slot that symbolically head-reduces (in `rH` steps) to head `'v0'`; `gsym` its argument list.
  - `skind(t, fuel=200) -> ('hnf', k, args) | ('div', head, args) | None` — symbolic head reduction to an hnf (`S` with ≤ 2 args) or a var-headed term.
  - `w_alts(ysym, lsym, v) -> tuple[int, list[list]] | None` — `(engine atom index, alternatives)` per Global Constraints.
  - `check_cert(ysym, lsym, fuel, x, xp, cert) -> bool` — the Python twin of Lean `checkCert` (certificates as nested tuples `('arity',)`, `('hnfVsDiv',)`, `('hnfArg', i, c)`, `('peel', i, c)`, `('unfoldL', [cs])`, `('unfoldR', [cs])`).
  - `find_cert(ysym, lsym, x, xp, maxdepth=7) -> cert | None` — depth-first search producing a certificate that `check_cert` accepts.
  - `certify(ystr) -> dict` — `{'q', 'ry', 'lsym', 'sW', 'sH', 'rH', 'gsym', 'certs': {d: (s, cert)}, 'ok': bool}`; for each `d` tries slots `s = 0, 1, …, q − d − 1` in order and the first certified `(s, cert)` wins; `ok` iff `q ≥ 3` and every `d` certified. The left slot term is `lsym[s]` renamed `'v1' ↦ 'v2'`, the right `lsym[s + d]` renamed `'v0' ↦ 'v1', 'v1' ↦ 'v3'`.
  - `term_table() -> list[dict]` — for each of the 1,101 terms: `{'term', 'y', 's0', 'pre', 'steps', 'ok'}` where `steps` is the least `n` such that `head_steps(T, n)` has the spine of `F(j+1, b, y)` followed by the prefix items, `s0 = (j, b)` with `b ≥ 1` (if the engine is first reached at `b = 0`, continue head-reducing through that cycle's rounds and the reset as `compT` did, taking those rounds' items into `pre`), and `ok` iff the term's `y` is certified AND `predicted_stream(pre, s0, n, y, ry)` equals the concrete `permanent_items` for the first 60 items (the full comparison for a sample of 200 terms, in the test).
  - `lean_sterm(t) -> str` (`STerm.S`, `.var n`, `.app` rendering, parenthesised), `lean_cert(c) -> str`, `emit_y_file(path)`, `emit_term_files(dir)` — see Tasks 5–6 for the exact Lean shapes; the emitters are written in this task but their output is only committed by Tasks 5–6.
  - `main`: prints a summary (`CERTIFIED y: 39/40`, the failing `y`, per-`y` `q`, depths; `TERMS: kept/dropped` with the dropped terms listed) to `probes/stage434_certs.out`.

- [ ] **Step 1: Write the failing tests**

```python
# probes/test_stage434_certs.py
import os, sys
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
import pytest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
from stage417_decreasing import parse
import stage434_certs as C
import stage433_engine2 as E

@pytest.fixture(autouse=True)
def unfrozen():
    H.BASE[0] = 0
    H.LZ_ITEMS, H.LZ_HORIZON = 12, 120

HOLD = 'S (S (S (S S))) S'
COMP = 'S S S (S (S S) (S S))'

def test_ys_table_has_40_distinct_y_summing_to_1101():
    t = C.ys_table()
    assert len(t) == 40 and sum(n for _, n in t) == 1101

def test_sym_round_matches_stage433():
    ry, l = C.sym_round(HOLD)
    assert ry == 6 and [C.sym_lean_v(x) for x in l] == [
        "W", "app (app Z (app S Z)) W", "app (app (app Z (app S Z)) (app (app S Z) (app Z (app S Z)))) W"]
    ry, l = C.sym_round(COMP)
    assert ry == 13 and len(l) == 5

def test_slots_of_the_two_instances():
    assert C.slots(C.sym_round(HOLD)[1])[:2] == (0, 1)
    assert C.slots(C.sym_round(COMP)[1])[:2] == (4, 0)

def test_certify_reproduces_stage433_at_slot_zero():
    for y in (HOLD, COMP):
        r = C.certify(y)
        assert r['ok'] and all(s == 0 for s, _ in r['certs'].values())

def test_check_cert_rejects_a_wrong_certificate():
    r = C.certify(HOLD); ry, l = C.sym_round(HOLD)
    s, cert = r['certs'][1]
    x, xp = C.left_slot(l, s), C.right_slot(l, s + 1)
    assert C.check_cert(C.sym_parse(HOLD), l, 7, x, xp, cert)
    assert not C.check_cert(C.sym_parse(HOLD), l, 7, x, xp, ('arity',))

def test_thirty_nine_of_forty_y_certified():
    rs = {y: C.certify(y) for y, _ in C.ys_table()}
    failing = [y for y, r in rs.items() if not r['ok']]
    assert failing == ['S S (S S (S (S S) (S S)))']
    assert all(r['q'] >= 3 for y, r in rs.items() if r['ok'])

def test_per_d_slot_choice_is_needed_for_the_q5_y():
    r = C.certify('S (S (S S S)) S (S S)')
    assert r['ok'] and r['certs'][3][0] == 1

def test_term_table_prefixes_verify():
    t = C.term_table()
    assert len(t) == 1101
    kept = [r for r in t if r['ok']]
    assert len(kept) >= 1050
    for r in kept[::6][:200]:   # a 200-term sample, full stream comparison
        items = H.permanent_items(parse(r['term']), 3000)
        y = parse(r['y']); ry = C.sym_round(r['y'])[0]
        assert E.predicted_stream(r['pre'], r['s0'], len(items), y, ry) == items
    assert all(r['s0'][1] >= 1 for r in kept)

def test_lean_renderers():
    assert C.lean_sterm(C.sym_parse('S v0')) == "(.app .S (.var 0))"
    assert C.lean_cert(('peel', 1, ('arity',))) == "(.peel 1 .arity)"
    assert C.lean_cert(('unfoldL', [('hnfVsDiv',)])) == "(.unfoldL [.hnfVsDiv])"
```
(`sym_lean_v` renders `'v0'` as `Z` and `'v1'` as `W` for comparison with Stage 433's literals; `left_slot`/`right_slot` are the renamings described under `certify`.)

- [ ] **Step 2: Run the tests to verify they fail** — `python3 -m pytest probes/test_stage434_certs.py -q` → ImportError.
- [ ] **Step 3: Implement `probes/stage434_certs.py`.** Port the scratch checker `/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/certs2.py` (read it; it is the validated algorithm) onto the `'vN'` atoms and the Global Constraints' unfolding convention; `check_cert` must be a faithful twin of the Lean `checkCert` of Task 4 (same rule order, same alignment, same alternative order `[zero, succ]`). `term_table` reuses `E.F`, `E.head_steps`, `E.predicted_stream`.
- [ ] **Step 4: Run the tests** → 9 passed (the term-table test takes a few minutes; if over five, lower the sample to 100).
- [ ] **Step 5: Run the probe, create `IMPLEMENTATION_PLAN.md` (stages = Tasks 1–7), commit** `"Stage 434: certificate probe — symbolic rounds, slots and six-rule mismatch certificates for 39 of 40 trailing arguments; term table with verified prefixes"`.

### Task 2: Symbolic terms and the substitution lemma — `Universality/Symbolic.lean`

**Files:**
- Create: `CombinatorCalculusPlayground/Universality/Symbolic.lean` (imports `Universality.Sawtooth2`)
- Modify: `CombinatorCalculusPlayground.lean`, `Audit.lean` (import + pins).

**Interfaces:**
- Consumes: `Term`, `HeadStep`, `HeadSteps`, `apps`, `KFree`, `headStep?` (as the model).
- Produces:

```lean
inductive STerm | S | var (n : Nat) | app (f x : STerm)
  deriving DecidableEq, Repr
def subst (σ : Nat → Term) : STerm → Term
def sapps : STerm → List STerm → STerm
def srename (f : Nat → Nat) : STerm → STerm
def STerm.maxVar : STerm → Nat                                  -- 0 for a closed term, else 1 + max var index
def sHeadStep? : STerm → Option STerm                          -- `.app (.app (.app .S f) g) x ↦ some (.app (.app f x) (.app g x))`; `.app t a ↦ (sHeadStep? t).map (.app · a)`; else none
def sHeadStepsN : Nat → STerm → Option STerm
def sspine : STerm → STerm × List STerm                        -- head (S or var) and arguments, outermost last
theorem subst_sapps (σ) (t) (l) : subst σ (sapps t l) = apps (subst σ t) (l.map (subst σ))
theorem subst_srename (σ) (f) (t) : subst σ (srename f t) = subst (σ ∘ f) t
theorem subst_closed {t : STerm} (h : t.maxVar = 0) (σ τ) : subst σ t = subst τ t
theorem subst_eq_of_agree {t : STerm} {σ τ} (h : ∀ n, n < t.maxVar → σ n = τ n) : subst σ t = subst τ t
theorem subst_kfree {σ} (hσ : ∀ n, KFree (σ n)) (t) : KFree (subst σ t)
theorem sHeadStep?_sound {σ} {t u : STerm} (h : sHeadStep? t = some u) : HeadStep (subst σ t) (subst σ u)
theorem sHeadStepsN_sound {σ} {n} {t u : STerm} (h : sHeadStepsN n t = some u) : HeadSteps (subst σ t) (subst σ u)
theorem sspine_sapps (t) : sapps (sspine t).1 (sspine t).2 = t
theorem subst_sspine (σ) (t) : subst σ t = apps (subst σ (sspine t).1) ((sspine t).2.map (subst σ))
def σ₂ (Z W : Term) : Nat → Term | 0 => Z | 1 => W | _ => S
```

- [ ] **Step 1: Statements with `sorry`; imports; build.**
- [ ] **Step 2: Prove.** `sHeadStep?_sound` by the same induction as `headStep?_sound` (`Sawtooth.lean:87`), noting `subst` maps the pattern `app (app (app S f) g) x` to the same pattern; `sHeadStepsN_sound` as `headStepsN_sound`; `subst_sapps` by induction on `l` generalising `t`; `sspine` by recursion on `app` accumulating arguments; the `maxVar` lemmas by induction. Doc-strings everywhere.
- [ ] **Step 3: Build, pin `sHeadStepsN_sound`, `subst_sapps`, `subst_srename`, commit** `"Stage 434: symbolic terms with holes — a symbolic head step is a head step of every instance (substitution lemma)"`.

### Task 3: Weaken `hslot`, generalise `mismatch`, adapt the generic proofs and the hand instances — `Sawtooth2.lean`

**Files:** `CombinatorCalculusPlayground/Universality/Sawtooth2.lean` (edit), `Audit.lean` (pins unchanged unless a name changes).

**Interfaces:**
- Produces (changed statements; everything else unchanged):

```lean
structure Layer2Round … where … hslot : ∀ Z W, HeadSteps ((l Z W).getD sH S) (apps Z (g Z W)) …
structure Layer2Slots (y : Term) (l : Term → Term → List Term) (q : Nat) : Prop where
  mismatch : ∀ d, 1 ≤ d → d ≤ q - 1 → ∃ s, s + d < q ∧ ∀ (b b' : Nat) (Z Z' : Term), 1 ≤ b → 1 ≤ b' →
    NoHnf Z → KFree Z → NoHnf Z' → KFree Z' →
    ¬ Joinable ((l Z (saw2W b y Z)).getD s S) ((l Z' (saw2W b' y Z')).getD (s + d) S)
```
`saw2_shift`: after the peel, `JoinList.getD … s` (`s < q − d ≤ q = l₁.length`) and the `getD` of `drop d l₁' ++ ds₁` at `s` is `l₁'.getD (s + d)` (generalise the helper `saw2_getD_drop_append_zero` to an index `s`: `(L.drop d ++ ds).getD s S = L.getD (d + s) S` for `d + s < L.length`). `saw2_blocks_nonperiodic`, `saw2_nonperiodic_mul`: where `hR.hslot` was rewritten, use `Joinable.of_steps (hR.hslot _ _).steps` composed with the joinability (as `joinable_apps_of_headSteps` does) before `joinable_apps_of_noHnf`. `holdRound.hslot`/`compRound.hslot` become `fun _ _ => HeadSteps.refl _`; `holdSlots`/`compSlots` wrap each case as `⟨0, by omega, fun b b' Z Z' … => …⟩`.

- [ ] **Step 1: Change the statements; build (the four affected proofs break).** - [ ] **Step 2: Repair the proofs as described; build clean.** - [ ] **Step 3: Pins unchanged — rebuild `Audit.lean`; commit** `"Stage 434: Layer2Round.hslot is a head reduction and Layer2Slots.mismatch chooses its slot per d (generic proofs and the two hand instances adapted)"`.

### Task 4: The certificate checker and its soundness — `Universality/Certificates.lean`

**Files:**
- Create: `CombinatorCalculusPlayground/Universality/Certificates.lean` (imports `Symbolic`)
- Modify: `CombinatorCalculusPlayground.lean`, `Audit.lean`.

**Interfaces:**
- Consumes: Task 2; from `Sawtooth2.lean`: `saw2W`, `saw2W_succ`, `saw2W_zero`, `saw2W_noHnf`, `saw2W_kfree`, `Layer2Round` (fields `round`, `kfree`), `joinable_apps_of_noHnf`, `JoinList.getD`, `apps_append`; from `HeadNorm.lean`: `not_joinable_of_noHnf_hnf1/2`, `hnf2_of_joinable`, `Steps.app_S_shape`, `Steps.S_shape` (make public), `Steps.hnf2_shape`, `NoHnf.of_joinable`; `Joinable.of_steps/symm/trans`, `NoHnf.apps`.
- Produces:

```lean
inductive SKind | hnf (k : Nat) (args : List STerm) | div (h : Nat) (args : List STerm)
def sKind : Nat → STerm → Option SKind      -- fuel; `sspine`: head `.S` with ≤ 2 args ↦ hnf; head `.var h` ↦ div; else one `sHeadStep?` and recurse
inductive Cert
  | arity | hnfVsDiv | hnfArg (i : Nat) (c : Cert) | peel (i : Nat) (c : Cert) | unfoldL (cs : List Cert) | unfoldR (cs : List Cert)
def wAlts (ysym : STerm) (lsym : List STerm) (v : Nat) : Option (Nat × List (List STerm))   -- Global Constraints
def checkCert (ysym : STerm) (lsym : List STerm) : Nat → STerm → STerm → Cert → Bool     -- fuel 0 forbids peel/unfold; sKind fuel 200
def σc (y : Term) (b b' : Nat) (Z Z' : Term) : Nat → Term
  | 0 => Z | 1 => Z' | n + 2 => if n % 2 = 0 then saw2W (b - n / 2) y Z else saw2W (b' - n / 2) y Z'
theorem sKind_hnf_sound {σ fuel t k args} (h : sKind fuel t = some (.hnf k args)) :
    k ≤ 2 ∧ args.length = k ∧ HeadSteps (subst σ t) (apps S (args.map (subst σ)))
theorem sKind_div_sound {σ fuel t h args} (hk : sKind fuel t = some (.div h args)) :
    HeadSteps (subst σ t) (apps (σ h) (args.map (subst σ)))
theorem not_joinable_hnf_arity {as bs : List Term} (ha : as.length ≤ 2) (hb : bs.length ≤ 2) (hne : as.length ≠ bs.length) :
    ¬ Joinable (apps S as) (apps S bs)
theorem joinable_hnf_args {as bs : List Term} (ha : as.length ≤ 2) (hl : as.length = bs.length) (h : Joinable (apps S as) (apps S bs)) :
    JoinList as bs
theorem not_joinable_of_noHnf_hnf {t : Term} {as : List Term} (hK : KFree (apps S as)) (ht : NoHnf t) (ha : as.length ≤ 2) : ¬ Joinable t (apps S as)
theorem σc_noHnf (hR : Layer2Round y l q) (hZ : NoHnf Z) (hZ' : NoHnf Z') (hZk : KFree Z) (hZk' : KFree Z') (n) : NoHnf (σc y b b' Z Z' n)
theorem σc_kfree (hR …) (hZk) (hZk') (n) : KFree (σc y b b' Z Z' n)
theorem checkCert_sound (hR : Layer2Round y l q) {ysym : STerm} (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    {lsym : List STerm} (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (hl : ∀ Z W, l Z W = lsym.map (subst (σ₂ Z W)))
    (fuel : Nat) (c : Cert) (x x' : STerm) (hc : checkCert ysym lsym fuel x x' c = true)
    (b b' : Nat) (Z Z' : Term) (hb : 1 ≤ b) (hb' : 1 ≤ b') (hZ : NoHnf Z) (hZk : KFree Z) (hZ' : NoHnf Z') (hZk' : KFree Z') :
    ¬ Joinable (subst (σc y b b' Z Z') x) (subst (σc y b b' Z Z') x')
```

- [ ] **Step 1: Statements with `sorry`; build.**
- [ ] **Step 2: Prove.** `sKind_*_sound` by induction on the fuel using `sHeadStep?_sound`, `subst_sspine`. `not_joinable_hnf_arity`/`joinable_hnf_args`: cases on the two lengths (0, 1, 2) with `Steps.S_shape`, `Steps.app_S_shape`, `Steps.hnf2_shape` and `hnf2_of_joinable` (arity 1: a reduct of `app S a` is `app S a'`; from a common reduct of `app S a` and `app S b` get `Joinable a b`). `checkCert_sound` by induction on `c` generalising `fuel x x'`: unfold `checkCert`, case on the two `sKind`s; `Joinable (subst σ x) (subst σ x')` transfers to the kinds' reducts by `Joinable.of_steps`/`.symm`/`.trans` with `sKind_*_sound`; `arity` → `not_joinable_hnf_arity` (with `subst_kfree`, `σc_kfree`); `hnfVsDiv` → `not_joinable_of_noHnf_hnf` with `NoHnf.apps (σc_noHnf …)`; `hnfArg i` → `joinable_hnf_args` then `JoinList.getD` at `i` and the IH (`List.getD_map`); `peel i` → write the longer list as `take ++ drop` (`List.take_append_drop`), `apps_append`, `joinable_apps_of_noHnf` (both heads `σc` atoms, `NoHnf.apps`), `JoinList.getD` at `i`, `List.getD_map`/`List.getD_drop`, IH at `fuel − 1`; `unfoldL cs` → `wAlts` gives `v`'s engine atom `e = v % 2` and alternatives; for `v = 2 + 2k`: `σc v = saw2W (b - k) y Z`; `k = 0`: `b = m + 1` (`hb`), `saw2W_succ hR m Z` rewrites `l Z (saw2W m y Z) = lsym.map (subst (σ₂ Z (saw2W m y Z)))` (`hl`) and `subst_srename` + `subst_eq_of_agree` (`hlv`) turn it into `(succ alt).map (subst σc)` since `σc (v + 2) = saw2W (b - (k+1)) y Z = saw2W m y Z`; the term `apps (σc v) args` head-reduces to `apps Z (alt' ++ args)` (`HeadSteps.congApps`, `apps_append`), so `Joinable` transfers and the IH on `cs[0]` applies; `k ≥ 1`: `cases b - k` — `0`: `saw2W_zero` with `subst σc A₁ = app (app y (app (app S S) y)) Z` by `hy'`/`subst_closed`, IH on `cs[0]`; `m + 1`: as `k = 0` with `cs[1]` (`omega` for `b - (k+1) = m`). `unfoldR` symmetric with `Z'`, `b'`, `v = 3 + 2k`. Keep each rule's argument as its own lemma (`cert_arity_sound`, …) so the final induction is short.
- [ ] **Step 3: Build, pin `checkCert_sound`, `not_joinable_hnf_arity`, `joinable_hnf_args`, commit** `"Stage 434: the six-rule mismatch certificate checker is sound — a checked certificate refutes convertibility for every admissible valuation of the atoms"`.

### Task 5: Instances by computation — `Universality/Sawtooth2Y.lean` (generated)

**Files:**
- Create: `CombinatorCalculusPlayground/Universality/Sawtooth2Y.lean` (generated by `python3 probes/stage434_certs.py emit-y CombinatorCalculusPlayground/Universality/Sawtooth2Y.lean`), the generic constructors appended to `Certificates.lean`.
- Modify: `CombinatorCalculusPlayground.lean`, `Audit.lean`; `probes/stage434_certs.py` (emitter fixes if any).

**Interfaces:**
- Produces (generic, in `Certificates.lean`):

```lean
def lOf (lsym : List STerm) : Term → Term → List Term := fun Z W => lsym.map (subst (σ₂ Z W))
def Layer2Round.ofSym (y : Term) (ysym : STerm) (lsym gsym : List STerm) (ry rH q sW sH : Nat)
    (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y) (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2)
    (hk : KFree y) (hq : 3 ≤ q) (hlen : lsym.length = q)
    (hround : sHeadStepsN ry (.app (.app ysym (.var 0)) (.var 1)) = some (sapps (.var 0) lsym))
    (hsW : sW < q) (hw : lsym.getD sW .S = .var 1)
    (hsH : sH < q) (hh : sHeadStepsN rH (lsym.getD sH .S) = some (sapps (.var 0) gsym)) :
    Layer2Round y (lOf lsym) q                          -- sW, sH, g := lOf gsym, r := gsym.length
def checkSlots (ysym : STerm) (lsym : List STerm) (q : Nat) (certs : List (Nat × Cert)) : Bool
    -- certs.length = q - 1 and for each d = 1 … q-1 with (s, c) := certs[d-1]: s + d < q ∧ checkCert ysym lsym 7 (leftSlot lsym s) (rightSlot lsym (s + d)) c
    -- leftSlot lsym s := srename (fun n => if n = 1 then 2 else n) (lsym.getD s .S); rightSlot lsym t := srename (fun n => if n = 0 then 1 else if n = 1 then 3 else n) (lsym.getD t .S)
theorem Layer2Slots.ofCerts (hR : Layer2Round y (lOf lsym) q) (ysym) (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y)
    (hlv : ∀ t ∈ lsym, t.maxVar ≤ 2) (certs : List (Nat × Cert)) (hc : checkSlots ysym lsym q certs = true) : Layer2Slots y (lOf lsym) q
```
and, generated per `y` (index `i` in `ys_table` order, 39 entries; the `q = 2` entry is skipped):
```lean
def y17 : Term := …            -- literal
def y17sym : STerm := …
def y17l : List STerm := …
def y17g : List STerm := …
def y17certs : List (Nat × Cert) := …
def y17R : Layer2Round y17 (lOf y17l) 4 := Layer2Round.ofSym y17 y17sym y17l y17g 8 4 4 3 0 (by decide) rfl (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl (by decide) (by decide)
theorem y17S : Layer2Slots y17 (lOf y17l) 4 := Layer2Slots.ofCerts y17R y17sym (by decide) rfl (by decide) y17certs (by decide)
```
plus `example : y17 = holdY := rfl`-style cross-checks for the two Stage 433 `y` (whatever their indices are).

- [ ] **Step 1: Write `ofSym`, `checkSlots`, `ofCerts` with `sorry`; generate the file with the emitter for TWO `y` first (the Stage 433 pair); build.**
- [ ] **Step 2: Prove `ofSym` (fields from the hypotheses via `sHeadStepsN_sound`, `subst_sapps`, `subst_srename`, `List.length_map`, `List.getD_map`) and `ofCerts` (`mismatch d hd hd' := ⟨certs[d-1].1, …, fun … => checkCert_sound hR hy hy' hlv (hl := fun _ _ => rfl) 7 _ _ _ (by … from hc) …⟩`, with the slot terms' `subst` under `σc` equal to the `getD`s of `lOf lsym Z (saw2W b y Z)` by `subst_srename`/`subst_eq_of_agree`); build; time the two `decide`s.**
- [ ] **Step 3: Generate all 39; build; record the build time in the report (Review Focus 1); if a `decide` exceeds 60 s apply the fallback.**
- [ ] **Step 4: Pin `Layer2Slots.ofCerts`, `Layer2Round.ofSym` and the two cross-checked instances' `S`; commit** `"Stage 434: Layer2Round and Layer2Slots for 39 trailing arguments by computation (symbolic round, slots and certificates checked by decide)"`.

### Task 6: Per-term theorems — `Universality/Sawtooth2Terms/Row12.lean` … `Row16.lean` (generated)

**Files:**
- Create: `CombinatorCalculusPlayground/Universality/Sawtooth2Terms/RowNN.lean` for `NN ∈ {12, …, 16}` (generated by `python3 probes/stage434_certs.py emit-terms CombinatorCalculusPlayground/Universality/Sawtooth2Terms`), `Universality/Sawtooth2Terms.lean` (imports the rows, states the summary theorems); the generic wrapper appended to `Certificates.lean`.
- Modify: `CombinatorCalculusPlayground.lean`, `Audit.lean`.

**Interfaces:**
- Produces (generic):

```lean
structure Saw2Term where
  T : Term
  y : Term
  l : Term → Term → List Term
  q : Nat
  hR : Layer2Round y l q
  hS : Layer2Slots y l q
  s₀ : Nat × Nat
  pre : List Term
  hT : HeadSteps T (apps (saw2E y s₀) pre)
theorem Saw2Term.no_recurrence (t : Saw2Term) (n p : Nat) (hp : 1 ≤ p) : ¬ Joinable (saw2E t.y (saw2St t.s₀ n)) (saw2E t.y (saw2St t.s₀ (n + p)))
theorem Saw2Term.nonperiodic (t : Saw2Term) (n₀ p : Nat) (hp : 1 ≤ p) : ¬ (∀ i, n₀ ≤ i → Joinable (saw2C t.y t.l t.s₀ t.pre i) (saw2C t.y t.l t.s₀ t.pre (i + p)))
theorem Saw2Term.nonperiodic_mul …, theorem Saw2Term.items_canonical …   -- as the Stage 433 instance statements
```
Generated per term (index `k` over the kept terms, grouped by leaf count): `def t0421 : Saw2Term := ⟨⌜T⌝, y17, lOf y17l, 4, y17R, y17S, (j, b), [pre…], headStepsN_sound (n := 14) (by decide)⟩`. `Sawtooth2Terms.lean`: `def row12 : List Saw2Term := [t0001, …]`, …, `def allTerms : List Saw2Term := row12 ++ … ++ row16`; `theorem allTerms_length : allTerms.length = <kept count> := rfl`; `theorem rows12_16_no_recurrence : ∀ t ∈ allTerms, ∀ n p, 1 ≤ p → ¬ Joinable (saw2E t.y (saw2St t.s₀ n)) (saw2E t.y (saw2St t.s₀ (n + p))) := fun t _ => t.no_recurrence`; `theorem allTerms_terms : allTerms.map (·.T) = <the literal list of kept terms> := rfl` (optional if slow); the dropped terms listed in a comment.

- [ ] **Step 1: Generic wrapper with its four theorems (one-line applications), build.** - [ ] **Step 2: Generate Row12 only; build; measure; extrapolate (Review Focus 5); choose the batch size.** - [ ] **Step 3: Generate all rows; build; pin `Saw2Term.no_recurrence`, `Saw2Term.nonperiodic`, `rows12_16_no_recurrence`; run the Python suite; commit** `"Stage 434: every certified open sawtooth of rows 12–16 never recurs — <N> per-term instances by computation"`.

### Task 7: Write-up and close-out

**Files:** `docs/rta97-notes.md` (§27), `CONJECTURES.md`, `STATUS.md` (line ~591 paragraph), `LAB_NOTEBOOK.md`, the design doc's status line, delete `IMPLEMENTATION_PLAN.md`.

- [ ] **Step 1: Notes §27 "Symbolic certificates: Theorem S′ for every 2-leaf-layer sawtooth (Stage 434)"** — the symbolic-term layer and the substitution lemma; the weakened/generalised hypotheses; the six rules and the soundness theorem (statement, atom valuation); the counts (39/40 `y`; kept/dropped terms; depths); the correction of Stage 432 (the "nested" class is fixed-`y` with a non-head-normal `y`; the classifier's dominant-key rule); what remains (`q = 2`, dropped terms, C30/C31); the footprint line.
- [ ] **Step 2: Ledgers in the existing style; the design doc's status line → implemented by this plan.**
- [ ] **Step 3: `lake build`, pytest, delete `IMPLEMENTATION_PLAN.md`, commit** `"Stage 434 write-up: symbolic certificates (notes §27), ledgers; plan complete"`.
