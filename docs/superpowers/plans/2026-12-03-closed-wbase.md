# Stage 439: the closed W-base route — Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Certify 41 more round-property `y` (≤ 12 leaves) by stating the direct W-base pair without W-atoms — `(wbaseLeft ysym, wbaseRight1 ysym)` — with the checker unchanged; kernel-check representative instances; re-measure.

**Architecture:** One new route (`closed`) in the twin's certificate chain, placed after `direct`; one new symbolic term and substitution lemma in Lean with a route theorem copied from `ofWCert`; an emitted instance file; census and write-up.

**Tech Stack:** Lean 4 v4.28.0 (no Mathlib), Python 3 probes (`probes/`, pytest).

**Spec:** `docs/superpowers/specs/2026-12-03-closed-wbase-design.md`

## Global Constraints

- Lean: axioms `[propext, Quot.sound]` only (pins in `CombinatorCalculusPlayground/Audit.lean`); no `sorry`, `native_decide`, `Classical`; instances by `decide`; `checkCert`, `Cert`, `wAlts`, `sKind` and every `checkCert_sound*` theorem untouched.
- Probes: single-process; chunked runs (≤ 50 `y` per process, `timeout 600`); one heavy Python job at a time; new test files profiled alone with `/usr/bin/time -l`, peak RSS < 1.5 GB.
- Committed Stage 437/438 artefacts unchanged (list in the spec's Constraints).
- The `closed` route runs only after `shift` and `direct` fail, so every previously certified `y` keeps its route and certificate.
- The twin pair is exactly Lean's `(wbaseLeft ysym, wbaseRight1 ysym)`.
- Commit incrementally; never `--no-verify`; never disable a test.

## Review Focus

1. Twin–Lean pair identity: the twin's `wbase_right1` must render to the same `STerm` as Lean's `wbaseRight1` — Task 1 test `test_wbase_right1_lean` compares `C.lean_sterm(W.wbase_right1(ysym))` with the literal Lean form.
2. Route ordering: a `y` certified by `direct` must still report `direct` — Task 1 test `test_three_template_y_routes_unchanged` (the three `Y_TEMPLATES` keep `via == 'direct'`).
3. A certificate accepted on the closed pair must be rejected when its leaf rule is mutated — Task 2 mutant example by `decide`.
4. The substitution lemma must hold for all `b b'` (the W-atom heights are irrelevant to the closed pair) — Task 2 states it with universally quantified `b b'`.
5. `rerun567` on the new list must not touch any earlier jsonl — Task 1 test `test_rerun224_output_path`.

---

### Task 1: The twin — `wbase_right1`, route `closed`, tests, the 224 re-run

**Files:**
- Modify: `probes/stage435_wbase.py` (add `wbase_right1`), `probes/stage437_templates.py` (`certify_templates`, `check_route`, `example_decls`, header usage block)
- Create: `probes/test_stage439_closed.py`, `probes/stage439_list224.txt`, `probes/stage439_rerun224.jsonl`, `probes/stage439_closed.out`

**Interfaces:**
- Consumes: `C.sym_app`, `C.sym_parse`, `C.lean_sterm`, `W.wbase_left`, `T.find_cert`, `T.check_cert`, `T.certify3`, `T.check_route`, `T.rerun567(start, listpath, out)`, `T.example_decls(i, ystr, r, prefix)`.
- Produces: `W.wbase_right1(ysym)` returning the symbolic term `S S c ysym v1` with `c = S (S S) (S S)` (i.e. `C.sym_app(C.sym_app('S','S'), c, ysym, 'v1')`); `certify_templates` result `via == 'closed'` with `cert` a `Cert` (same shape as `direct`); `check_route` accepts `via == 'closed'`; `example_decls` renders `closed` through `Layer2Slots.ofWCertClosed`.

- [ ] **Step 1: Write the failing tests**

```python
# probes/test_stage439_closed.py
import os, sys
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
import pytest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
import stage434_certs as C
import stage435_wbase as W
import stage436_shiftat as S6
import stage437_templates as T

Y202 = 'S S (S S (S S (S (S (S S)) (S S))))'     # q = 2, closes with Stage 434 rules only (no witness)
Y204 = 'S S (S S (S (S S S) S (S S S)))'         # q = 2, one template witness
Y35  = 'S S (S S (S S)) (S S) (S (S S) S)'       # q = 5

@pytest.fixture(autouse=True)
def unfrozen():
    H.BASE[0] = 0; H.LZ_ITEMS, H.LZ_HORIZON = 12, 120
    T.reset_caches(); yield; T.reset_caches()

def test_wbase_right1_lean():
    ysym = C.sym_parse(Y204)
    assert C.lean_sterm(W.wbase_right1(ysym)) == \
        f"(.app (.app (.app (.app .S .S) (.app (.app .S (.app .S .S)) (.app .S .S))) {C.lean_sterm(ysym)}) (.var 1))"

def test_closed_route_three_y():
    for y, nwit in ((Y202, 0), (Y204, 1), (Y35, 3)):
        T.reset_caches()
        assert not S6.certify2(y)['ok']
        r = T.certify3(y)
        assert r['ok'] and r['route'] == 'templates' and r['via'] == 'closed', y
        assert len(r['witnesses']) == nwit and T.check_route(y, r), y

def test_three_template_y_routes_unchanged():
    for y in T.Y_TEMPLATES:
        T.reset_caches()
        assert T.certify3(y)['via'] == 'direct'
```

(Adjust `nwit` for `Y35` to what the re-measurement gives if it differs from the reconnaissance's 3; the assertion must be a fixed number, not `>= 0`.)

- [ ] **Step 2: Run them to verify they fail**

Run: `python3 -m pytest probes/test_stage439_closed.py -q`
Expected: `test_wbase_right1_lean` FAILS (`AttributeError: wbase_right1`); `test_closed_route_three_y` FAILS (`via` is None); `test_three_template_y_routes_unchanged` PASSES.

- [ ] **Step 3: Implement**

`W.wbase_right1(ysym)` in `probes/stage435_wbase.py` with a docstring ("`W(1, y, Z')` as a closed term: `S S c y Z'`, `Z' = v1`; Stage 439"). In `certify_templates`: after the `direct` attempt fails and before the layered loop, `c = find_cert([], q, ysym, lsym, W.wbase_left(ysym), W.wbase_right1(ysym))`; on success `out.update(via='closed', cert=c)` and return. `check_route`: `via == 'closed'` → `q >= 2 and check_cert([], q, ysym, lsym, CERT_FUEL, W.wbase_left(ysym), W.wbase_right1(ysym), r['cert'])`. `certify3`: the `closed` certificate is minimised and its witnesses collected exactly as `direct`'s. `example_decls`: `elif via == 'closed'` → `def {n}cert : Cert := …` and `theorem {n}S : Layer2Slots {n} (lOf {n}l) {r['q']} := Layer2Slots.ofWCertClosed {n}R {n}sym (by decide) rfl (by decide) {n}cert (by decide)`. Update the probe header (routes list, Stage 439 note).

- [ ] **Step 4: Run the tests to verify they pass; Stage 437/438 tests still pass**

Run: `/usr/bin/time -l python3 -m pytest probes/test_stage439_closed.py -q 2>&1 | grep -E "passed|failed|maximum resident"` → all PASS, peak < 1.5 GB.
Run: `python3 -m pytest probes/test_stage437_templates.py probes/test_stage438_share.py -q` → all pass (the three `Y_TEMPLATES` and the 26 rejects unaffected).

- [ ] **Step 5: Commit**

```bash
git add probes/stage435_wbase.py probes/stage437_templates.py probes/test_stage439_closed.py
git commit -m "Stage 439: closed W-base route (wbaseLeft vs wbaseRight1, no W-atoms) in the twin's chain after direct; emitter renders ofWCertClosed"
```

- [ ] **Step 6: The 224 list, the re-run, the output-path test**

`probes/stage439_list224.txt`: the `status == 'fail'` rows of `probes/stage438_rerun235.jsonl` in file order, one `y` per line. Test:

```python
def test_rerun224_output_path(tmp_path):
    out = tmp_path / 'r.jsonl'; lst = tmp_path / 'l.txt'
    lines = open(os.path.join(HERE, 'stage439_list224.txt')).readlines()
    assert len(lines) == 224
    lst.write_text(lines[0])
    before = [open(p, 'rb').read() for p in (T.RERUN, os.path.join(HERE, 'stage438_rerun235.jsonl'))]
    T.rerun567(0, str(lst), str(out))
    assert out.exists() and [open(p, 'rb').read() for p in (T.RERUN, os.path.join(HERE, 'stage438_rerun235.jsonl'))] == before
```

Run the re-run, one process at a time:
```bash
for s in 0 50 100 150 200; do timeout 600 python3 probes/stage437_templates.py rerun567 $s probes/stage439_list224.txt probes/stage439_rerun224.jsonl; done
```
Expected: 224 rows; 41 ok with the `i437` set of the spec's Goal 3; 183 fail. Write `probes/stage439_closed.out`: `summarise_rerun` over the new path (heading naming the list), the per-`y` route/depth/witness table for the 41, the witness statistics (`|Ts|`, `N`, `n₀` ranges, the heaviest by `|Ts| × N`), and a line stating how many of the 41 need no witness.

- [ ] **Step 7: Commit**

```bash
git add probes/test_stage439_closed.py probes/stage439_list224.txt probes/stage439_rerun224.jsonl probes/stage439_closed.out
git commit -m "Stage 439: the 224 re-run under the closed route — 41 certified, 183 fail"
```

---

### Task 2: Lean — `wbaseRight1`, the substitution lemma, `ofWCertClosed`/`ofWCertClosedD`, the instance file, Audit pins

**Files:**
- Modify: `CombinatorCalculusPlayground/Universality/Certificates.lean` (after `wbaseLeft_subst`/`ofWCert`, and after `ofWCertD`), `CombinatorCalculusPlayground.lean` (import), `CombinatorCalculusPlayground/Audit.lean` (Stage 439 block)
- Create: `CombinatorCalculusPlayground/Universality/Sawtooth2Closed.lean` (emitted)

**Interfaces:**
- Consumes: `σc`, `saw2W`, `tower2`, `saw2c`, `wbaseLeft`, `wbaseLeft_subst`, `checkCert_sound`, `checkCert_sound_eng_gen`, `saw2F_noHnf`, `saw2F_kfree`, `saw2W_zero`, `subst_closed`; Task 1's emitter (`emit-examples PATH --prefix yC Y…`) and `probes/stage439_closed.out` (the heaviest witness).
- Produces: `saw2cS : STerm`; `wbaseRight1 : STerm → STerm`; `wbaseRight1_subst`; `Layer2Slots.ofWCertClosed`; `Layer2Slots.ofWCertClosedD`; theorems `yC00S`… ; the mutant example.

- [ ] **Step 1: The definitions and the substitution lemma**

```lean
/-- The symbolic `c = S (S S) (S S)`. -/
def saw2cS : STerm := .app (.app .S (.app .S .S)) (.app .S .S)

/-- The W-base right term as a closed term: `W(1, y, Z') = S S c y Z'` at `Z' = var 1` (Stage 439). No W-atom
occurs, so `sKind` unfolds it and no height alternative arises. -/
def wbaseRight1 (ysym : STerm) : STerm := .app (.app (.app (.app .S .S) saw2cS) ysym) (.var 1)

theorem wbaseRight1_subst {y : Term} {ysym : STerm} (hy : ysym.maxVar = 0)
    (hy' : subst (fun _ => S) ysym = y) (b b' : Nat) (Z Z' : Term) :
    subst (σc y b b' Z Z') (wbaseRight1 ysym) = saw2W 1 y Z' := by
  have hc : subst (σc y b b' Z Z') ysym = y := (subst_closed hy _ _).trans hy'
  simp only [wbaseRight1, saw2cS, subst, hc, σc, saw2W, tower2, saw2c]
```

Build: `lake build CombinatorCalculusPlayground.Universality.Certificates 2>&1 | tail -3` → clean (adjust the simp set until it closes; no `sorry`).

- [ ] **Step 2: The route theorems**

`Layer2Slots.ofWCertClosed` with the statement of the spec's Goal 1 and the proof of `ofWCert` plus `rw [wbaseLeft_subst hy hy', wbaseRight1_subst hy hy'] at hn`; `Layer2Slots.ofWCertClosedD` likewise from `ofWCertD` (`checkCert_sound_eng_gen`). Doc comments explain the closed pair and cite notes §32. Build → clean.

- [ ] **Step 3: Commit**

```bash
git add CombinatorCalculusPlayground/Universality/Certificates.lean
git commit -m "Stage 439: wbaseRight1 (the W-base right term without W-atoms), its substitution lemma, Layer2Slots.ofWCertClosed / ofWCertClosedD"
```

- [ ] **Step 4: Emit the instance file**

```bash
python3 probes/stage437_templates.py emit-examples CombinatorCalculusPlayground/Universality/Sawtooth2Closed.lean --prefix yC \
 'S S (S S (S S (S (S (S S)) (S S))))' 'S S (S S (S (S S S) S (S S S)))' 'S S (S S (S S)) (S S) (S (S S) S)' [HEAVIEST]
```
where `[HEAVIEST]` is the heaviest-witness `y` from `probes/stage439_closed.out` if not among the three. Hand-edit the header comment (Stage 439 / closed route; say it is hand-edited in the probe header). Append the mutant example: `yC00`'s certificate with its leaf `hnfVsDiv` replaced by `.arity` must fail: `example : checkCert [] 2 yC00sym yC00l 7 (wbaseLeft yC00sym) (wbaseRight1 yC00sym) <mutant> = false := by decide` (with a one-line comment on what is mutated).

- [ ] **Step 5: Build with timing; pins**

`/usr/bin/time -l lake build CombinatorCalculusPlayground.Universality.Sawtooth2Closed 2>&1 | tail -5` after adding the import to `CombinatorCalculusPlayground.lean`; ≤ 20 min, else the spec's drop rule. Audit: Stage 439 block in the Stage 438 block's style, one pin per theorem, `[propext, Quot.sound]`; also pin `Layer2Slots.ofWCertClosed` and `wbaseRight1_subst`. Full `lake build` → clean, 0 warnings in the new/changed files.

- [ ] **Step 6: Commit**

```bash
git add CombinatorCalculusPlayground.lean CombinatorCalculusPlayground/Audit.lean CombinatorCalculusPlayground/Universality/Sawtooth2Closed.lean probes/stage437_templates.py
git commit -m "Stage 439: Sawtooth2Closed.lean — closed-route y kernel-checked by decide (incl. a no-witness y and a q = 5 y); mutant rejected; Audit pins"
```

---

### Task 3: Census and write-up

**Files:**
- Modify: `docs/rta97-notes.md` (§32; §31 "next" marker), `CONJECTURES.md`, `STATUS.md`, `LAB_NOTEBOOK.md`, the spec's Status line, `probes/stage439_closed.out` (census block appended)

- [ ] **Step 1: Census 12**

`timeout 3000 /usr/bin/time -l python3 probes/stage437_templates.py census 12 2>&1 | tail -20` (Stage 438: 1,214 s, 262 MB). Expected 32,918 / 33,101 (99.45 %), 183 uncovered, other classes unchanged. Append to `probes/stage439_closed.out`. Report as measured.

- [ ] **Step 2: Notes §32** (≤ 120 lines): the misdiagnosis and its correction (why no shift fact and no atom rule can be sound; the height-generic W-atom; the closed pair); the mathematics paragraph of the spec; the figures, each labelled twin-only or kernel-checked (`yCxx`); the 41 by class (W+N 23, M 14, X 4) and by `q`; what remains (183: the context-tower frontier, rank 3, with the (A3) §5 semantics and the "prototype closure first" gate); pointer to `docs/rta97-b2-recon-2026-12-03.md`. Update §31's "next" marker.

- [ ] **Step 3: Ledgers**: CONJECTURES (census line → 99.45 %, 183 uncovered), STATUS (Stage 439 line), LAB_NOTEBOOK (entry: commits, figures, build time), the spec's Status line.

- [ ] **Step 4: Verify and commit**: `lake build 2>&1 | tail -2` clean; `python3 -m pytest probes/test_stage437_templates.py probes/test_stage438_share.py probes/test_stage439_closed.py -q` all pass.

```bash
git add docs/rta97-notes.md CONJECTURES.md STATUS.md LAB_NOTEBOOK.md docs/superpowers/specs/2026-12-03-closed-wbase-design.md probes/stage439_closed.out
git commit -m "Stage 439 write-up: notes §32 (the closed W-base route, the misdiagnosis corrected), ledgers, census 12"
```
