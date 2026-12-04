# Stage 440: context towers — Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Put the plain context-tower template language into Lean (`TemplatesCtx.lean`, sound by `NoHnf.of_headCycle`), carry its witnesses into the certificate rules through a witness kind, build the aligned Python twin with the rotation extractor, kernel-check instances within a measured `decide` budget, and re-measure the 183 open `y` and the census.

**Architecture:** A parallel Lean module generalising Stage 437's `Templates.lean` (layer `app f □` → context `C` with a reserved hole `box`); a sum type `EWitness` in `Certificates.lean` with a coercion so the committed instance files compile unchanged; a new probe `stage440_ctx.py` that plugs into Stage 437's witness pipeline as the fallback for non-tower-regular sides; an emitted instance file gated by a kernel-time spot-check.

**Tech Stack:** Lean 4 v4.28.0 (no Mathlib), Python 3 probes.

**Spec:** `docs/superpowers/specs/2026-12-04-context-towers-design.md`

## Global Constraints

- Lean: axioms `[propext, Quot.sound]` only (pins in `CombinatorCalculusPlayground/Audit.lean`); no `sorry`, `native_decide`, `Classical`; no induction on a tower parameter (`cases` only); instances by `decide`; `box := 1000`.
- `Templates.lean`'s definitions and theorems unchanged (imported, not edited). `Sawtooth2Templates.lean`, `Sawtooth2Shared.lean`, `Sawtooth2Closed.lean` compile unchanged (fallback only per the spec's ruled exception, reported).
- Probes single-process; chunked runs (≤ 50 `y` per process, `timeout 600`); one heavy Python job at a time; per-item `Store`s; head runs ≤ 3,000 steps; skip terms > 200,000 live nodes; rendering capped; every new test file profiled alone with `/usr/bin/time -l`, peak < 1.5 GB.
- Committed `stage437_*`, `stage438_*`, `stage439_*` data files unchanged. `raw_witness` falls back to the context extractor only on `not-tower-regular` sides, so every earlier witness is unchanged.
- Commit incrementally; never `--no-verify`; never disable a test.

## Review Focus

1. A binding that would capture `□` must be refused by both matchers — Task 1 `decide` example (a template whose context has a shape hole beside `□` against a source context where that hole would bind `□ x`: no match) and Task 2 test `test_box_never_bound`.
2. The old language embeds: the countdown set under `toCtx` is accepted at the same `N` and rejected at `N − 1` in Lean (Task 1) and in the twin (Task 2).
3. Twin–Lean alignment on the spike's #8 set: Lean's `decide` on the twin's minimised witness — Task 3 example.
4. The committed instance files still elaborate through the coercion — Task 3 full `lake build`.
5. Nothing in the docs is called kernel-checked beyond the `yX` theorems — Task 4 review.

---

### Task 1: `Universality/TemplatesCtx.lean` — the language, the matcher, the checker, the soundness theorem

**Files:**
- Create: `CombinatorCalculusPlayground/Universality/TemplatesCtx.lean`
- Modify: `CombinatorCalculusPlayground.lean` (import)

**Interfaces:**
- Consumes (from `Templates.lean`): `Nat.iterate`/`^[n]`, `Nat.iterate_succ'`, `ssub`, `blook`, `Binding`, `sspine`, `sapps`, `shead`, `sHeadStep?`, `KFree`, `subst`, `subst_kfree`, `NoHnf.of_headCycle`, `freshIdx`, `maxVar`.
- Produces: `box : Nat := 1000`; `upd`; `plugC (C u : STerm) : STerm`; `structure TemplateC` (`core`, `tows : List (Nat × STerm × STerm)`, deriving `DecidableEq, Repr`); `CoherentC`; `IsInstanceC`; `toCtx : Template → TemplateC`; `matchTC (T : TemplateC) (tab : TabC) (t : STerm) : List (Binding × List STerm)`; `wfTemplateC`; `checkTemplatesC (Ts : List TemplateC) (N : Nat) : Bool`; `theorem checkTemplatesC_sound {Ts N} (h : checkTemplatesC Ts N = true) {T} (hT : T ∈ Ts) {t} (ht : IsInstanceC T t) (hk : KFree t) : NoHnf t`; the named lemmas `subst_plug`, `inst_splitC`, `match_soundC`, `runTC_sound`.

- [ ] **Step 1: Write the failing `decide` examples (the file's own smoke tests)**

At the end of the new file (compiled with the definitions above them; they fail to elaborate until the definitions exist — that is the RED state, recorded by the build error):

```lean
-- The Stage 437 countdown set (Templates.lean's `cdTs`, accepted at N = 17, rejected at 16) under `toCtx`.
example : checkTemplatesC (cdTs.map toCtx) 17 = true := by decide
example : checkTemplatesC (cdTs.map toCtx) 16 = false := by decide
-- A context template whose context has a shape hole beside □ never binds that hole to a subterm containing □
-- (Review Focus 1): the source table's entry is `S □ (□ x)`, the template's is `S □ p`: no match.
example : matchTC ⟨…, [(1, .app (.app .S (.var box)) (.var 2), .S)]⟩ [(3, .app (.app .S (.var box)) (.app (.var box) (.var 5)), .S)] (… the core with the hole 1 at a source hole 3 …) = [] := by decide
```

(The builder fills the literal terms; `cdTs` is whatever Stage 437's file names its countdown set — read `Templates.lean`'s examples; if it is `private`, copy the literal.)

- [ ] **Step 2: Run to verify they fail**

Run: `lake build CombinatorCalculusPlayground.Universality.TemplatesCtx 2>&1 | tail -5` → errors (unknown identifiers).

- [ ] **Step 3: Implement the language and the checker**

In the order of the spec's Goal 1: `box`, `upd`, `plugC`, `TemplateC`, `CoherentC`, `IsInstanceC`, `toCtx`; `TabC := List (Nat × STerm × STerm)`, `towLookC`, `tabSubC`, `freshIdxC t tab := max 1 (freshIdx t tab)`; `occursBox : STerm → Bool`; `bindShape`/`bindTowC` refusing `occursBox`; `mTC`/`mTowC` (mutual, fuel) with the three cases of the spec; `mArgsC`, `matchTC`, `anyMatchC`; `runTC` (match → fuel test → split at a tower-hole head with the fresh-index `< box` guard → symbolic head step), `wfTemplateC`, `checkTemplatesC`. Doc comments in the style of `Templates.lean`.

- [ ] **Step 4: Build; the `decide` examples pass**

Run: `lake build CombinatorCalculusPlayground.Universality.TemplatesCtx 2>&1 | tail -3` → clean. Commit:

```bash
git add CombinatorCalculusPlayground/Universality/TemplatesCtx.lean CombinatorCalculusPlayground.lean
git commit -m "Stage 440: TemplatesCtx — context-tower templates (reserved hole box, per-layer □ binding, plug split), checkTemplatesC; countdown embeds by toCtx"
```

- [ ] **Step 5: The soundness theorem**

`subst_plug` (`subst σ (plugC C u) = subst (upd σ box (subst σ u)) C`, by induction on `C`), the coherence of a table (`TabCohC`), `inst_splitC` (cases on `κ`: `κ = 2` and `κ = κ' + 1` with `Nat.iterate_succ'`), `mT_sound`/`mTow_sound` (mutual or by a joint statement; the per-layer `□` case uses `subst_plug` with the inner term; the source-hole case uses congruence of iterates; the `□`-freedom of bindings keeps `upd` from disturbing them), `match_soundC` (a match of a well-formed template is a coherent instance), `runTC_sound` (fuel induction following the applicable branch), `IsInstanceC_of_run`, and `checkTemplatesC_sound` via `NoHnf.of_headCycle`. Follow `Templates.lean`'s proof structure lemma by lemma; the statements are its with `app f` replaced by the plug. No `sorry` at any commit.

- [ ] **Step 6: Build and pin**

Run: `lake build 2>&1 | tail -2` → clean. Add to `Audit.lean` (Stage 440 block, first part): `checkTemplatesC_sound`, `match_soundC`, `inst_splitC`, `subst_plug` pins, `[propext, Quot.sound]`. Commit:

```bash
git add CombinatorCalculusPlayground/Universality/TemplatesCtx.lean CombinatorCalculusPlayground/Audit.lean
git commit -m "Stage 440: checkTemplatesC_sound — context-tower template sets are head cycles (NoHnf.of_headCycle; subst_plug, inst_splitC, match_soundC); Audit pins"
```

---

### Task 2: The twin — `probes/stage440_ctx.py`: aligned checker, rotation extractor, witness pipeline, tests

**Files:**
- Create: `probes/stage440_ctx.py`, `probes/test_stage440_ctx.py`
- Modify: `probes/stage437_templates.py` (`raw_witness` fallback hook, `e_kind` dispatch on `kind`, `lean_witness` for `EWitness` literals, `lean_cert` unchanged, header)
- Reference (read-only): `probes/prototypes/stage440/*.py`

**Interfaces:**
- Consumes: `stage437_templates` (`Store`, `_trace`, `st_head_step`, `match_template`, `closure`, `check_templates`, `minimise`, `_entry`, `e_kind`, `raw_witness`, `STATS`, `validate_concrete`, `lean_template`, `lean_witness`, `TMPL_N`, `MAX_TEMPLATES`, `TEMPLATE_CAP`), `stage434_certs` (`sym_*`, `lean_sterm`).
- Produces: `BOX = 'x1000'`; `TemplateC = (core, tows)` with `tows[h] = (C, b)`; `match_template_c(T, state)`, `closure_c(Ts, i, N)`, `check_templates_c(Ts, N)`; `to_ctx(T)`; `rotate(C, b)` (canonicalisation); `extract_templates_c(t)`; `witness_c(t)` → `{'kind':'ctx', 'Ts', 'N', 'n0', 'i', 'm'}`; `e_kind_c(t, w)`; `lean_template_c(T)`, `lean_witness_c(w)`; in `stage437_templates`: `raw_witness` returns a ctx witness when the plain extractor fails on a `not-tower-regular` side (`STATS['ctx-witness']`), `e_kind` dispatches on `w.get('kind')`, `lean_witness(w)` renders `(.plain ⟨…⟩)` for plain and `(.ctx ⟨…⟩)` for ctx when a module flag `EWITNESS = True` is set (default `False`, so `emit-examples` with the old prefixes is byte-identical); `emit-examples … --ewitness` sets it.

- [ ] **Step 1: Write the failing tests**

```python
# probes/test_stage440_ctx.py  (fixtures as test_stage438_share.py)
import stage437_templates as T
import stage440_ctx as X
COUNTDOWN = 'S S S (S S) (S S) S v1 v5'
E8 = 'S (S (S (S S) S)) (S (S (S (S S) S))) (S (S (S (S (S S) S))) (S (S (S (S S) S)) (S (S (S (S (S S) S)))))) v0'

def test_countdown_embeds():
    w = T.witness(C.sym_parse(COUNTDOWN))
    Ts = [X.to_ctx(Tm) for Tm in w['Ts']]
    assert X.check_templates_c(Ts, w['N']) and not X.check_templates_c(Ts, w['N'] - 1)

def test_e8_needs_context_towers():
    t = C.sym_parse(E8)
    T.reset_caches(); assert T.extract_templates(t) is None       # the plain extractor fails
    w = X.witness_c(t)
    assert w and w['kind'] == 'ctx' and X.check_templates_c(w['Ts'], w['N']) and X.e_kind_c(t, w) is not None
    assert any(X.count_box(Cx) >= 2 for Tm in w['Ts'] for (Cx, _) in Tm[1].values())   # a duplicating context is used
    assert T.validate_concrete_c(w['Ts'], w['N'], 4, random.Random(7)) == 0

def test_rotation_canonicalises():
    # C = F[G] with F = app S □ and b = F[b']: rewritten to F[h'] over (G∘F, b') — assert the exact result on a hand-made pair
    ...

def test_box_never_bound():
    # the Review Focus 1 pair from Task 1's example: match_template_c returns []
    ...

def test_lean_alignment_examples():
    # the twin's verdicts on Task 1's three decide examples (accept at 17, reject at 16, the no-match pair)
    ...
```

Run: `python3 -m pytest probes/test_stage440_ctx.py -q` → FAIL (`ModuleNotFoundError: stage440_ctx`).

- [ ] **Step 2: Implement the aligned checker** (`match_template_c`, `closure_c`, `check_templates_c`, `to_ctx`, `count_box`, `validate_concrete_c`) mirroring `matchTC`/`runTC` case by case (read Task 1's file); run `test_countdown_embeds`, `test_box_never_bound`, `test_lean_alignment_examples` → PASS. Commit: `git commit -m "Stage 440: twin of checkTemplatesC (context towers, per-layer box binding, plug split)"`.

- [ ] **Step 3: Implement the extractor** (`rotate`, the D1 context chains over the trace window, offset classes, one hole per (class, C, b), `extract_templates_c`, `witness_c`, `e_kind_c`), following `probes/prototypes/stage440/{a3_dt,c3_rot,c3_dtconv}.py` but on the probe's own `Store`/trace; `test_e8_needs_context_towers`, `test_rotation_canonicalises` → PASS. Commit: `git commit -m "Stage 440: context-tower extractor with rotation canonicalisation; witness_c / e_kind_c"`.

- [ ] **Step 4: Hook into the pipeline**: `raw_witness` fallback, `e_kind` dispatch, `EWITNESS` rendering, header. Tests: `test_fallback_only_on_non_regular` (the three `Y_TEMPLATES` certify with `STATS['ctx-witness'] == 0`), `test_ewitness_rendering` (a plain and a ctx witness render to `(.plain ⟨…⟩)` / `(.ctx ⟨…⟩)` with the flag, and the old literal without). Run the file with `/usr/bin/time -l` (peak < 1.5 GB) and `python3 -m pytest probes/test_stage437_templates.py probes/test_stage438_share.py probes/test_stage439_closed.py -q`. Commit: `git commit -m "Stage 440: context witnesses as the oracle fallback for non-tower-regular sides; EWitness rendering"`.

---

### Task 3: Integration — `EWitness` in `Certificates.lean`, the kernel budget, `Sawtooth2Ctx.lean`, pins

**Files:**
- Modify: `CombinatorCalculusPlayground/Universality/Certificates.lean` (`TemplateWitnessC`, `EWitness`, `Coe`, `SKind.ediv`, `eKind`, `dSide`, `Cert.ehnfVsDiv`/`epeel`, `checkCert` cases, `eKind_sound`, the two rule soundness proofs), `CombinatorCalculusPlayground/Audit.lean`, `CombinatorCalculusPlayground.lean`
- Create: `CombinatorCalculusPlayground/Universality/Sawtooth2Ctx.lean`
- Scratch: a timing file (not committed) for the three standalone witnesses

**Interfaces:**
- Consumes: Task 1's `TemplateC`, `matchTC`, `checkTemplatesC`, `checkTemplatesC_sound`; Task 2's `lean_witness_c`, `emit-examples --prefix yX --ewitness`, `witness_c` outputs for the 183 (Task 4 runs the full list; for this task the implementer runs `witness_c` on the three sub-engines of the spec's Goal 4 only).
- Produces: `EWitness`, `eKind : STerm → EWitness → Option SKind`, `Cert` with `EWitness` slots; theorems `yX00S`… ; the mutant example; the recorded `decide` times.

- [ ] **Step 1: `EWitness` and the dispatch**; build. The committed `Sawtooth2Templates/Shared/Closed.lean` must compile unchanged (`lake build 2>&1 | tail -3`). If they do not, stop and report (BLOCKED, with the error) — the controller rules on the fallback.
- [ ] **Step 2: Soundness**: `eKind_sound` by cases; `cert_ehnfVsDiv_sound`/`cert_epeel_sound` statements unchanged (their proofs case-split on the witness kind where they use `eKind_sound`). Build clean. Commit: `git commit -m "Stage 440: EWitness (plain | ctx) in SKind.ediv, eKind and the ehnfVsDiv/epeel rules; coercion keeps the Stage 437–439 instance files unchanged; eKind_sound by cases"`.
- [ ] **Step 3: The kernel budget**: obtain from Task 2 three context witnesses (smallest, median ≈ 35 templates, largest for the 183 — ask the twin's `witness_c` on sub-engines chosen from `probes/prototypes/stage440` data or the spike report's sizes), write `example : checkTemplatesC <Ts> <N> = true := by decide` for each in a scratch file under `/private/tmp/claude-502/…/scratchpad/`, time with `/usr/bin/time -l lake env lean <file>`; record (seconds, peak RSS, templates, tree nodes). Apply the spec's Goal 4 rule.
- [ ] **Step 4: Emit `Sawtooth2Ctx.lean`** with `emit-examples … --prefix yX --ewitness Y…` for the `y` the budget admits (order: y[13], smallest, one Ds-heavy, largest feasible); hand-edit the header (Stage 440; say which witnesses are ctx; hand edit noted in the probe header); append a mutant: the first ctx witness with one template dropped → `eKind … = none` by `decide`. Timed build ≤ 30 min. Audit pins (every `yXnnS`, `eKind_sound`, `cert_ehnfVsDiv_sound`, `cert_epeel_sound` re-pinned in the Stage 440 block with a comment that their statements are unchanged). Full `lake build` clean. Commit: `git commit -m "Stage 440: Sawtooth2Ctx.lean — context-witnessed y kernel-checked by decide (<n> y, decide times recorded); mutant rejected; Audit pins"`.

---

### Task 4: The 183 re-run, census, write-up

**Files:**
- Create: `probes/stage440_list183.txt`, `probes/stage440_rerun183.jsonl`, `probes/stage440_ctx.out`
- Modify: `docs/rta97-notes.md` (§33; §32 "next" marker), `CONJECTURES.md`, `STATUS.md`, `LAB_NOTEBOOK.md`, the spec Status line

- [ ] **Step 1**: the list (the `fail` rows of `probes/stage439_rerun224.jsonl`, 183 lines) and the re-run (`rerun567 START probes/stage440_list183.txt probes/stage440_rerun183.jsonl`, 4 chunks, `timeout 600`, one at a time; a `y` may take up to ~40 s). Expected 168 ok / 15 fail (the spec's Goal 5 breakdown); `.out` with the summary, by-route and by-leaves/q tables, witness statistics (plain vs ctx uses, `|Ts|`, tree nodes, `N`, `n₀`), the 15 failures by cause.
- [ ] **Step 2**: `timeout 3600 /usr/bin/time -l python3 probes/stage437_templates.py census 12` (Stage 439: 1,753 s, 428 MB; this one may be slower — if it exceeds 3,600 s or 2 GB, kill and report; the census can be split by `n` if the CLI allows). Expected 33,086 / 33,101 (99.95 %), 15 uncovered; report as measured.
- [ ] **Step 3**: notes §33 (≤ 140 lines: the obstruction as finally understood — rotation, not order links; the language; why the old one embeds; the soundness argument's new pieces; the figures labelled twin-only vs kernel-checked with the recorded `decide` times; the 15 left and why they are a wall for tree-shaped `STerm`; the next-stage queue: DAG-shaped symbolic terms or a bound on tree size); §32's "next" marker; the four ledgers; the spec Status line.
- [ ] **Step 4**: `lake build` clean; `python3 -m pytest probes/test_stage437_templates.py probes/test_stage438_share.py probes/test_stage439_closed.py probes/test_stage440_ctx.py -q` → pass. Commit: `git commit -m "Stage 440 write-up: notes §33 (context towers), ledgers, the 183 re-run, census 12"`.
