# Stage 438: offset-shared tower holes — Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Certify the 11 class-E `y` (tower-regular sub-engines with linked tower heights) with the Stage 437 template language unchanged, by an extractor mode that shares one tower hole among towers whose heights differ by constants, fix the twin's minimiser, kernel-check the new witnesses, and re-measure.

**Architecture:** One new candidate mode (`share`) in the Stage 437 probe's extractor, tried last; a one-line semantic fix in `minimise`; a new emitted Lean instance file checked by `decide` through the existing `eKind`/`checkTemplates`; re-runs over committed lists; write-up. No Lean theory changes.

**Tech Stack:** Lean 4 v4.28.0 (no Mathlib), Python 3 probes (`probes/`, pytest).

**Spec:** `docs/superpowers/specs/2026-12-03-shared-towers-design.md`

## Global Constraints

- Lean: axioms `[propext, Quot.sound]` only (pins in `CombinatorCalculusPlayground/Audit.lean`); no `sorry`, `native_decide`, `Classical`; instances by `decide`.
- Probes: single-process; one `Store` per trace; chunked runs (≤ 50 `y` per process, `timeout 600`); one heavy Python job at a time; every new test file profiled alone with `/usr/bin/time -l`, peak RSS < 1.5 GB; test files run with `python3 -m pytest probes/test_<file>.py -q`.
- Committed Stage 437 artefacts unchanged: `Universality/Sawtooth2Templates.lean`, `probes/stage437_rerun567.jsonl`, `probes/stage437_templates.out`, `probes/stage437_list567.txt`.
- `extract_templates` returns the same template set as before for every term the old modes accept (share candidates come last).
- Commit incrementally; never `--no-verify`; never disable a test.

## Review Focus

1. A term where an old mode already closes must get the identical template set (ordering) — Task 1 test `test_old_modes_first`.
2. A share template must use a repeated hole somewhere, else the mode is a no-op — Task 1 test `test_share_rejects` asserts it.
3. `minimise` must return an `N` the checker accepts even when the last match follows a split — Task 1 test `test_minimise_regression` (y 266 raised before the fix).
4. `rerun567` over a different list must not touch `stage437_rerun567.jsonl` — Task 1 test `test_rerun_output_path`.
5. Lean must reject a mutated shared witness (`N − 1`) — Task 2 example `example : eKind … = none := by decide` on one `yS` witness.

---

### Task 1: The probe — `share` mode, `minimise` fix, rejects test, the 235 re-run

**Files:**
- Modify: `probes/stage437_templates.py` (`candidate_sets`, `extract_templates`, `minimise`, `rerun567`, `main`, header comment)
- Create: `probes/test_stage438_share.py`, `probes/stage438_list235.txt`, `probes/stage438_rerun235.jsonl`, `probes/stage438_share.out`
- Existing: `probes/stage438_rejects.txt` (26 lines `tag<TAB>term`, committed by the controller)

**Interfaces:**
- Consumes: `candidate_sets`, `_to_pat_h`, `_concretise`, `name_towers`, `check_templates`, `minimise`, `witness`, `e_kind`, `validate_concrete`, `certify3`, `check_route`, `rerun567(start, listpath)`, `RERUN` (all in `probes/stage437_templates.py`).
- Produces: `share_templates(sk, rows_hs, nxt) -> (templates | None)` helper (name free); `candidate_sets` returns the extra `('share', win)` entries last, one per parametrisation (`pos`, then each of `MODES`); `minimise(Ts, N, start)` returns `(Tm, N')` with `check_templates(Tm, N')` true; `rerun567(start, listpath=None, out=None)` appends to `out` (default `RERUN`); CLI `rerun567 START [LIST [OUT]]`; `STATS['share-witness']` counted when a share candidate is the accepted one.

- [ ] **Step 1: Write the failing test for the share mode**

```python
# probes/test_stage438_share.py
import os, sys, random
os.environ.setdefault("HC_LZ_ITEMS", "12"); os.environ.setdefault("HC_LZ_HORIZON", "120")
import pytest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage416_hc as H
import stage434_certs as C
import stage437_templates as T

HERE = os.path.dirname(os.path.abspath(__file__))
REJECTS = [l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, 'stage438_rejects.txt'))]

@pytest.fixture(autouse=True)
def unfrozen():
    H.BASE[0] = 0; H.LZ_ITEMS, H.LZ_HORIZON = 12, 120
    T.reset_caches(); yield; T.reset_caches()

def hole_counts(T_):
    core, tows = T_
    return {h: C.sym_count(core, h) for h in tows}   # use the probe's own atom counter if one exists

def test_share_rejects():
    for tag, term in REJECTS:
        T.reset_caches()
        t = C.sym_parse(term)
        w = T.witness(t)
        assert w is not None, tag
        assert T.check_templates(w['Ts'], w['N']) and T.e_kind(t, w) is not None, tag
        assert any(n >= 2 for Tm in w['Ts'] for n in hole_counts(Tm).values()), tag   # a shared hole is used
        assert T.validate_concrete(w['Ts'], w['N'], 6, random.Random(7)) == 0, tag
```

(Replace `hole_counts` by a count of tower-hole occurrences in the core using the probe's `atoms_of`/`subst_atom` helpers; the assertion is that at least one template of the witness mentions one of its tower holes at least twice.)

- [ ] **Step 2: Run it to verify it fails**

Run: `python3 -m pytest probes/test_stage438_share.py::test_share_rejects -q`
Expected: FAIL (`w is None` for the first reject: Stage 437's modes are not closed on these).

- [ ] **Step 3: Implement the share mode in `candidate_sets`**

In `candidate_sets`, after the existing modes are appended, for the `pos` parametrisation and then each `MODES` parametrisation (same `params` sets, same `memo`/`th`/`hs`/`sk` construction as the `pos` block), append `('share', win)` where `win` is built by a new helper from the skeleton's `rows` (distinct `hs[n]` tuples per `repr(sk[n])`) exactly as the spec's Goal 1 says: constant positions concretised; varying positions grouped into offset classes (greedy, DFS order, `h_i − h_r` constant over `rows`); one hole per `(representative, resolved f, resolved b)`; explicit `f^(o_i − o_min)` layers; height-< 2 ⇒ no candidate for this parametrisation. The helper returns `(core, tows)` templates directly (hole names `t<n>` above the shape indices, as `name_towers`); `extract_templates` must accept such pre-named candidates (branch on mode `'share'`: skip `name_towers`). Count `STATS['share-witness']` in `raw_witness` when the accepted candidate's mode is `share` (have `extract_templates` return the mode alongside, or set a module flag).

- [ ] **Step 4: Run the test to verify it passes**

Run: `python3 -m pytest probes/test_stage438_share.py::test_share_rejects -q`
Expected: PASS for all 26. If some reject fails under every parametrisation, report it (DONE_WITH_CONCERNS) with the reject tag and the closure failure reason; do not weaken the assertion.

- [ ] **Step 5: Write the ordering test and the minimiser regression test**

```python
def test_old_modes_first():
    # the countdown engine is closed by an old mode: the share candidates come last and are never the accepted one
    t = C.sym_parse('S S S (S S) (S S) S v1 v5')
    modes = [m for m, _ in T.candidate_sets(t)]
    k = modes.index('share')
    assert k >= 1 and all(m != 'share' for m in modes[:k]) and all(m == 'share' for m in modes[k:])
    T.STATS.clear()
    assert T.witness(t) is not None and T.STATS['share-witness'] == 0

def test_minimise_regression():
    # (A3) §3: on y 266 the minimised witness had N one too small (last match right after a split) and the twin
    # rejected its own route
    r = T.certify3('S S (S (S S (S S S)) S (S (S S)))')
    assert r['ok'] and r['route'] == 'templates' and T.check_route('S S (S (S S (S S S)) S (S (S S)))', r)
    for w in r['witnesses']:
        assert T.check_templates(w['Ts'], w['N'])
```

(`probes/test_stage437_templates.py::test_twin_lean_alignment` already pins the countdown witness's exact content.)

- [ ] **Step 6: Run them to verify the regression fails**

Run: `python3 -m pytest probes/test_stage438_share.py -q`
Expected: `test_minimise_regression` FAILS with `AssertionError: template route rejected by the twin` (or the minimised-witness re-check assertion); `test_old_modes_first` PASSES.

- [ ] **Step 7: Fix `minimise`**

After computing `Nm = max(res[j][1][0] for j in K)`, return the least `N' ∈ [Nm, N]` with `_check_all(Ts, K, N') is not None` (raise `ValueError` if none, which cannot happen since `N` closes). Document the cause in the docstring (fuel test precedes the split; a final match right after a split needs one more step).

- [ ] **Step 8: Run the file to verify it passes, and the Stage 437 tests**

Run: `/usr/bin/time -l python3 -m pytest probes/test_stage438_share.py -q 2>&1 | grep -E "passed|failed|maximum resident"`
Expected: all PASS, peak RSS < 1.5 GB.
Run: `python3 -m pytest probes/test_stage437_templates.py -q`
Expected: 10 passed.

- [ ] **Step 9: Commit**

```bash
git add probes/stage437_templates.py probes/test_stage438_share.py
git commit -m "Stage 438: share extractor mode (offset-linked tower heights as one hole + explicit layers); minimise returns a checker-accepted N"
```

- [ ] **Step 10: The 235 list and the re-run output path**

Add `out=None` to `rerun567(start, listpath=None, out=None)` (append to `out or RERUN`); CLI `rerun567 START [LIST [OUT]]`. Write `probes/stage438_list235.txt`: the `status == 'fail'` rows of `probes/stage437_rerun567.jsonl` in file order, in the Stage 437 list format (`kind n q y`, read by `read_list`). Test:

```python
def test_rerun_output_path(tmp_path):
    out = tmp_path / 'r.jsonl'
    before = open(T.RERUN, 'rb').read()
    lst = tmp_path / 'l.txt'; lst.write_text(open(os.path.join(HERE, 'stage438_list235.txt')).readlines()[0])
    T.rerun567(0, str(lst), str(out))
    assert out.exists() and open(T.RERUN, 'rb').read() == before
    assert sum(1 for _ in open(os.path.join(HERE, 'stage438_list235.txt'))) == 235
```

Run: `python3 -m pytest probes/test_stage438_share.py::test_rerun_output_path -q` → PASS.

- [ ] **Step 11: Run the 235 re-run, chunked, one process at a time**

```bash
for s in 0 50 100 150 200; do timeout 600 python3 probes/stage437_templates.py rerun567 $s probes/stage438_list235.txt probes/stage438_rerun235.jsonl; done
python3 - <<'EOF'
import json; rs=[json.loads(l) for l in open('probes/stage438_rerun235.jsonl')]
print(len(rs), sum(r['status']=='ok' for r in rs), sorted(r['i'] for r in rs if r['status']=='ok'))
EOF
```

Expected: 235 rows; 11 ok with `i` = [20, 22, 86, 92, 109, 203, 235, 237, 266, 267, 268]; 224 fail. Write the summary (`summarise_rerun` over the new path, plus the witness statistics: `|Ts|`, `N`, `n₀` ranges) to `probes/stage438_share.out`. If a chunk times out, rerun it alone and report.

- [ ] **Step 12: Commit**

```bash
git add probes/stage437_templates.py probes/test_stage438_share.py probes/stage438_list235.txt probes/stage438_rerun235.jsonl probes/stage438_share.out
git commit -m "Stage 438: the 235 re-run under the share mode — 11 certified (class E), 224 fail; rerun567 takes an output path"
```

---

### Task 2: The kernel check — `Sawtooth2Shared.lean`, Audit pins

**Files:**
- Modify: `probes/stage437_templates.py` (`emit_examples(path, ys, prefix='yT')`, `example_decls(i, ystr, r, prefix)`, CLI `emit-examples PATH [--prefix P] [YS...]`, header comment)
- Create: `CombinatorCalculusPlayground/Universality/Sawtooth2Shared.lean`
- Modify: `CombinatorCalculusPlayground.lean` (import), `CombinatorCalculusPlayground/Audit.lean` (Stage 438 block)
- Test: `probes/test_stage438_share.py` (`test_emit_prefix`)

**Interfaces:**
- Consumes: Task 1's share mode; `certify3`, `example_decls`, `emit_examples`, `lean_witness`, `TemplateWitness`, `eKind`, `Layer2Slots.ofWCert/ofShiftCert`.
- Produces: theorems `yS00S`–`yS10S : Layer2Slots …` (fewer if dropped under the budget), and the mutant example.

- [ ] **Step 1: Write the failing test**

```python
def test_emit_prefix(tmp_path):
    p = tmp_path / 'x.lean'
    T.emit_examples(str(p), ['S S (S (S S S) S (S (S S)))'], prefix='yS')
    s = p.read_text()
    assert 'def yS00 : Term' in s and 'theorem yS00S' in s and 'yT00' not in s
```

Run: `python3 -m pytest probes/test_stage438_share.py::test_emit_prefix -q` → FAIL (`unexpected keyword 'prefix'`).

- [ ] **Step 2: Implement the prefix**

`example_name(i, prefix='yT')`; thread `prefix` through `example_decls` and `emit_examples`; CLI `emit-examples PATH [--prefix P] [YS...]`. Update the probe header's emit-examples lines (Stage 438: `Sawtooth2Shared.lean` emitted with `--prefix yS` and the 11 class-E y, listed).

- [ ] **Step 3: Run the test** → PASS. Commit: `git commit -am "Stage 438: emit-examples takes a declaration prefix"`.

- [ ] **Step 4: Emit the instance file**

```bash
python3 probes/stage437_templates.py emit-examples CombinatorCalculusPlayground/Universality/Sawtooth2Shared.lean --prefix yS \
 'S S (S (S S S) S) (S (S S) S S)' 'S S (S (S S S)) S (S (S S) S S)' 'S S (S (S S S)) (S S (S (S S))) S' 'S (S S (S (S S S))) (S (S S) S) S' \
 'S S (S (S S S) S (S (S S)))' 'S S (S S (S (S S S) S (S (S S))))' 'S S (S (S S) S (S S S (S (S S))))' 'S S (S S S (S (S S)) (S (S (S S))))' \
 'S S (S (S S (S S S)) S (S (S S)))' 'S S (S (S S (S S) S) S (S (S S)))' 'S S (S (S S S S S) S (S (S S)))'
```

(the 11 class-E `y`, jsonl `i` order 20, 22, 86, 92, 109, 203, 235, 237, 266, 267, 268). Edit the generated header comment to say Stage 438 / share mode, and append, after the last theorem, the mutant example on the heaviest witness (the `yS02` witness with `N` 78: `example : eKind <its eng term> ⟨…, N − 1, …⟩ = none := by decide` — build the mutated literal by hand from the emitted `def`, or emit it from the probe with `lean_witness(dict(w, N=w['N'] - 1))`).

- [ ] **Step 5: Build with timing**

Run: `/usr/bin/time -l lake build CombinatorCalculusPlayground.Universality.Sawtooth2Shared 2>&1 | tail -5` (add the import to `CombinatorCalculusPlayground.lean` first). Expected: success within 20 minutes. If `maxRecDepth` is hit, raise the file's `set_option maxRecDepth` (up to 32000). If a `y` cannot be checked within the budget or the kernel rejects it for depth, remove its declarations, keep `i` 86 and the seven `q = 2` direct `y` in any case, and record the drop with the reason in the report. Record wall time and the slowest theorem.

- [ ] **Step 6: Audit pins**

Append a Stage 438 block to `Audit.lean` in the Stage 437 block's style: one comment line, then `#print axioms ySxxS` with the expected-output pin for each kept theorem. Run `lake build` (full) → clean, 0 warnings in the new file.

- [ ] **Step 7: Commit**

```bash
git add CombinatorCalculusPlayground.lean CombinatorCalculusPlayground/Audit.lean CombinatorCalculusPlayground/Universality/Sawtooth2Shared.lean probes/stage437_templates.py
git commit -m "Stage 438: Sawtooth2Shared.lean — the class-E y kernel-checked by decide (shared-hole witnesses up to N 78); Audit pins"
```

---

### Task 3: Census and write-up

**Files:**
- Modify: `docs/rta97-notes.md` (§31), `CONJECTURES.md`, `STATUS.md`, `LAB_NOTEBOOK.md`, `docs/superpowers/specs/2026-12-03-shared-towers-design.md` (Status line), `probes/stage438_share.out` (census block)

**Interfaces:**
- Consumes: Task 1's `stage438_share.out`, `stage438_rerun235.jsonl`; Task 2's build timing and kept-theorem list; `census 12` output.

- [ ] **Step 1: Census through 12 leaves**

Run: `timeout 3000 /usr/bin/time -l python3 probes/stage437_templates.py census 12 2>&1 | tail -20` (Stage 437: 1,048 s, 242 MB). Expected: 32,877 / 33,101 covered (99.32 %), 224 uncovered; invariant classes 12 / 13,449 / 28,353 / 7,582 / 3 unchanged. Append the output to `probes/stage438_share.out`. Any other figure: report it as measured, do not adjust.

- [ ] **Step 2: Notes §31**

Add §31 "Stage 438: offset-shared tower holes" to `docs/rta97-notes.md` (≤ 120 lines): the mechanism (two offset classes; `f^c t`; why `Coherent` already covers it, the paragraph of the spec's mathematics); the minimiser bug; the measured figures with every figure labelled *twin only* or *kernel-checked (`ySxx`)*; the (A3) obstruction-class table (E / W+N / X+M) with the next-stage queue: rank 2 (shift theory for Z-vs-Z′ pairs on the q = 2 direct route, ≤ 23 `y`) and rank 3 (duplicating-context towers with parameter-shared heights and an order link, ≤ 201 `y`, 0 closed in the prototypes, the report's §5 semantics, "do not start before a prototype closes one non-regular sub-engine"); pointer to `docs/rta97-a3-recon-2026-12-03.md`. Update the §30 "next" marker.

- [ ] **Step 3: Ledgers**

`CONJECTURES.md` (the census line 99.29 % → 99.32 %, 224 uncovered; C30/C31 unchanged), `STATUS.md` (Stage 438 line), `LAB_NOTEBOOK.md` (Stage 438 entry: commits, figures, build time, drops if any), the spec's Status line (implemented, commits, figures).

- [ ] **Step 4: Verify and commit**

Run: `lake build 2>&1 | tail -2` → clean. Run: `python3 -m pytest probes/test_stage437_templates.py probes/test_stage438_share.py -q` → all pass.

```bash
git add docs/rta97-notes.md CONJECTURES.md STATUS.md LAB_NOTEBOOK.md docs/superpowers/specs/2026-12-03-shared-towers-design.md probes/stage438_share.out
git commit -m "Stage 438 write-up: notes §31 (shared tower holes, the A3 obstruction classes, the queue), ledgers, census 12"
```
