# Template certificates Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** A generic, decidable head-cycle certificate for `NoHnf` (templates with tower parameters), its soundness
theorem, two certificate rules that use it, a probe that extracts and checks such certificates, and the re-measured
gain on the 12-leaf `y`-census.

**Architecture:** probe first (the Python twin under the Lean semantics, the extractor, the re-measurement), then the
Lean template language and checker in a new file `Universality/Templates.lean`, then the integration into
`Certificates.lean` (`SKind.ediv`, `eKind`, `Cert.ehnfVsDiv`/`epeel`, relaxed unfold guard) with emitted `decide`
instances, then the write-up.

**Tech Stack:** Lean 4 `v4.28.0` (no Mathlib, `lake build`), Python 3 probes (`python3 -m pytest probes/ -q`, 61 before).

**Spec:** `docs/superpowers/specs/2026-12-03-template-certificates-design.md`

## Global Constraints

- Axioms of every pinned theorem `[propext, Quot.sound]` or `[propext]`; no `sorry`, `native_decide`, `Classical`;
  pins in `CombinatorCalculusPlayground/Audit.lean` (Stage 437 block).
- `lake build` clean at every commit; pytest green at every commit; the generated `Sawtooth2Y.lean`, `Sawtooth2Terms*`,
  `Sawtooth2Layers.lean` untouched and still compiling; every statement of Stages 433–436's theorems unchanged.
- Template semantics (binding): `IsInstance T t := ∃ ρ as, Coherent T ρ ∧ t = apps (subst ρ T.core) as` with
  `Coherent T ρ := ∀ (h, f, b) ∈ T.tows, ∃ k, 2 ≤ k ∧ ρ h = (fun u => app (subst ρ f) u)^[k] (subst ρ b)`; every hole
  (shape or tower) is bound once per match; no induction on a tower parameter anywhere (only `cases`).
- The Python twin copies Stage 436's `check_cert`/`_search` (no edits to `stage434_certs.py`, `stage435_wbase.py`,
  `stage436_shiftat.py`); the Lean checker is the authority where they differ.
- No `saw2F`/`sawA`/`sawR`/atom shortcuts: every `NoHnf` witness is a template certificate.
- Probes single-process; freeze/reset per item; every new test file profiled with `/usr/bin/time -l` (peak < 1.5 GB);
  the 12-leaf census and the 567-`y` re-measurement run chunked (≤ 50 `y` per process, `timeout 600`), once, never in
  tests; one heavy job at a time (the machine is memory-constrained).
- Branch `layer2-templates`, worktree `~/.config/superpowers/worktrees/CombinatorCalculusPlayground/layer2-templates`.

## Review Focus

- A template set whose closure needs more than `N` steps on one branch must be rejected, and `N − 1` on an accepted
  certificate must fail. (Task 1 test `test_checker_rejects_mutants`; Task 2 smoke `example … = false := by decide`.)
- A nested-tower certificate accepted by the spike's loose matcher but inconsistent under "bound once per match" must
  be rejected by both twins. (Task 1 test `test_strict_tower_binding`; Task 2 keeps the same example.)
- `eKind` with a wrong `n₀` or `m` (the prefix after `n₀` steps is not an instance, or the split point is off) must
  fail. (Task 1 test `test_witness_mutants`; Task 3 smoke example.)
- The relaxed unfold guard must not change any existing certificate's verdict. (Task 3 step 3: the generated files
  compile unchanged; Task 1 test `test_forty_census_y_unchanged`.)
- Memory: the extractor's traces (≤ 3,000 steps) must not be interned across items. (Task 1 step 6 profile.)

---

### Task 1: The probe — twin, extractor, witnessed search, re-measurement

**Files:**
- Create: `probes/stage437_templates.py`, `probes/test_stage437_templates.py`, `probes/stage437_templates.out`

**Interfaces:**
- Consumes: `stage434_certs` (`sym_parse`, `sym_app`, `sym_spine`, `sym_head_step`, `skind`, `aligned`, `w_alts`,
  `unfolded`, `left_slot`, `right_slot`, `sym_round`, `slots`, `cert_depth`, `lean_sterm`, `lean_cert`, `lean_list`,
  `ys_table`, `y_name`), `stage435_wbase` (`certify1`, `terms`, `wbase_left`, `classify`), `stage436_shiftat`
  (`certify2`, `check_cert`, `_search`, `close_d`, `check_layers`, `check_layers_w`), and the spike's algorithm in
  `/private/tmp/claude-502/-Users-nathan-Projects-CombinatorCalculusPlayground/275420a7-9609-450d-887c-4841de8d7503/scratchpad/tmpl_lib.py`
  (extractor, checker, matcher — port it, do not import it) and `tmpl2_run.py` (the witnessed search; `tmpl2_567.txt`
  is not needed: recompute the 567 from `stage436_shiftat.certify2` over `stage435_wbase.terms(n)`, n ≤ 12, or read
  `/private/tmp/…/scratchpad/tmpl_567.txt` and say which).
- Produces:
  - Template representation: symbolic terms (nested tuples) with atoms `'S'`, shape holes `'x<n>'`, tower holes
    `'t<n>'`; `Template = (core, tows)` with `tows : dict['t<n>' -> (f, b)]`.
  - `check_templates(Ts: list[Template], N: int) -> bool` — the checker of spec Goal 2 with the strict matcher
    (every hole bound once; a repeated tower hole must match the same source subterm).
  - `match_template(T, state, theta) -> theta' | None` (prefix form; returns the bindings and the trailing `as`).
  - `extract_templates(trace_term, steps=1200) -> list[Template] | None` and `minimise(Ts, N)` (measured setting; amended at write-up).
  - `witness(t) -> dict | None` with keys `Ts, N, n0, i, m` (`eKind`'s data): `t` head-reduces in `n0` steps to a
    spine whose prefix of `m` args is an instance of `Ts[i]`; the witness is re-checked (`check_templates` and the
    prefix match) before it is returned.
  - `check_cert(D, q, ysym, lsym, fuel, x, xp, cert)` — Stage 436's twin extended: per-rule kind guard (the unfold
    rules need only the W-atom side's kind), `('ehnfVsDiv', w)`, `('epeel', i, c, wl, wr)` where a side's kind is
    `('ediv', eng, items, w)` when `skind` is `None` and a witness `w` exists.
  - `search(D, q, ysym, lsym, x, xp, depth)`, `certify3(ystr) -> dict` (`route ∈ {'shift','direct','layers',
    'wlayers','templates', None}`, `ok`, `cert`, `witnesses`), `classify3`, `census(N)` (class `ok:templates`).
  - CLI: summary (`.out`), `census N`, `rerun567 START` (one chunk of ≤ 50 `y` starting at index START of the 567,
    appending JSON lines to `probes/stage437_rerun567.jsonl`), `emit-examples PATH YS...` (Task 3 fills the Lean
    shape; this task emits a placeholder header only if Task 3 has not defined the shape — leave a TODO-free stub
    that raises `NotImplementedError` until Task 3).

- [ ] **Step 1: Write the failing tests** (9 tests):

```python
def test_checker_accepts_countdown_family():       # the survey's c-countdown engine (§3 of survey_report.md): Ts from extract_templates of its trace; check_templates(Ts, N) True for the minimised N
def test_checker_rejects_mutants():                # N-1 fails; dropping a template fails; an offset changed by +1 fails
def test_strict_tower_binding():                   # a hand-built template with a nested tower whose two occurrences carry different heights is rejected
def test_witness_mutants():                        # witness(t) ok; same witness with n0+1 or m+1 rejected by the witness re-check
def test_forty_census_y_unchanged():               # certify3 route in ('shift','direct') for all 40 ys_table y
def test_three_template_y():                       # three named y (found in Step 4) with certify1/certify2 not ok and certify3 route 'templates'
def test_concrete_validation_sample():             # for 2 of those y: 20 random instances of each template reach a template within N steps (port of the spike's validation)
def test_census_classes_small():                   # census(7) pinned; the five non-certificate classes as Stage 436's
def test_lean_renderers():                         # a template, a witness and an epeel certificate render to the Lean literal shapes Task 3 fixes (strings pinned here; Task 3 must match them or amend both)
```

- [ ] **Step 2: Run to verify they fail.** `python3 -m pytest probes/test_stage437_templates.py -q` → ImportError.

- [ ] **Step 3: Implement the probe** (port `tmpl_lib.py`'s extractor and checker with the strict matcher; copy Stage
436's twin and search; add the witnessed `ediv` branch per spec Goal 4 and `tmpl2_run.py`'s `search`).

- [ ] **Step 4: Find the three `y`.** A bounded scan (scratch, not committed) over `stage435_wbase.terms(n)`, n ≤ 10:
the first three `y` with `certify2` not ok and `certify3` ok (route `templates`); pin them in the tests. 60 s per `y`.

- [ ] **Step 5: Run to verify they pass** → 9 passed. Full suite → 70 passed.

- [ ] **Step 6: Profile.** `/usr/bin/time -l python3 -m pytest probes/test_stage437_templates.py -q` → peak < 1.5 GB
(record it in the report); if higher, add `H.freeze()`/`H.reset()` or shrink samples.

- [ ] **Step 7: Re-measure the 567** with `rerun567` in chunks of 50 (12 sequential processes, `timeout 600` each,
one at a time): record in the `.out` the counts certified by q, the per-`y` witness counts, template-set sizes and
`N` distribution, and the implied census headline (32,534 + gain). This is the number the stage reports; the spike's
332 is superseded.

- [ ] **Step 8: Commit.**

```bash
git add probes/stage437_templates.py probes/test_stage437_templates.py probes/stage437_templates.out probes/stage437_rerun567.jsonl
git commit -m "Stage 437: template-certificate twin (strict tower binding), extractor, witnessed search; the 567 re-measured under the Lean rules"
```

### Task 2: `Universality/Templates.lean` — the language, the checker, the soundness theorem

**Files:**
- Create: `CombinatorCalculusPlayground/Universality/Templates.lean` (imports `Symbolic`, `HeadNorm`)
- Modify: `CombinatorCalculusPlayground.lean` (import), `CombinatorCalculusPlayground/Audit.lean` (Stage 437 block)

**Interfaces:**
- Consumes: `STerm`, `subst`, `sapps`, `sHeadStep?`, `sHeadStepsN`, `sHeadStepsN_sound`, `subst_kfree`,
  `subst_eq_of_agree`, `NoHnf.of_headCycle` (read its exact statement), `HeadSteps.congApps`, `Function.iterate`
  lemmas available without Mathlib (`Function.iterate_succ'`, `Function.iterate_add` — check; prove tiny local
  versions if absent).
- Produces:
  - `structure Template where core : STerm; tows : List (Nat × STerm × STerm)`
  - `def Coherent (T : Template) (ρ : Nat → Term) : Prop` (as Global Constraints)
  - `def IsInstance (T : Template) (t : Term) : Prop := ∃ ρ as, Coherent T ρ ∧ t = apps (subst ρ T.core) as`
  - `def checkTemplates (Ts : List Template) (N : Nat) : Bool` (spec Goal 2; a work-list with a branch cap of 256;
    the matcher `matchT` with every hole bound once; the one-layer split on a tower hole at the head).
  - `theorem checkTemplates_sound {Ts N} (h : checkTemplates Ts N = true) {T} (hT : T ∈ Ts) {t} (ht : IsInstance T t)
    (hk : KFree t) : NoHnf t`.
  - Supporting lemmas (names binding for Task 3): `inst_split`, `match_sound`, `IsInstance.apps` (an instance applied
    to more arguments is an instance), `IsInstance_of_run` (the per-branch run lemma).

- [ ] **Step 1: Definitions and the matcher** (`Template`, `Coherent`, `IsInstance`, `matchT`, the state type, the
split, `checkTemplates`). Smoke examples: the c-countdown family's templates (take the literal from Task 1's `.out`
or test) accepted by `decide`; `N − 1` rejected; the strict-binding mutant rejected. `lake build` → clean.
- [ ] **Step 2: Soundness** (`inst_split`, `match_sound`, the run lemma, `checkTemplates_sound`). `lake build` → clean.
- [ ] **Step 3: Audit** pins `checkTemplates_sound`, `match_sound`, `inst_split` → `[propext, Quot.sound]`/`[propext]`.
- [ ] **Step 4: Commit.** `"Stage 437: Templates.lean — template language, strict matcher, checkTemplates and its soundness via NoHnf.of_headCycle"`

### Task 3: Integration — `SKind.ediv`, `eKind`, the two rules, relaxed unfold guard, emitted instances

**Files:**
- Modify: `CombinatorCalculusPlayground/Universality/Certificates.lean`, `probes/stage437_templates.py` (emitter +
  any twin alignment), `probes/test_stage437_templates.py` (renderer strings if amended), `CombinatorCalculusPlayground.lean`,
  `CombinatorCalculusPlayground/Audit.lean`
- Create: `CombinatorCalculusPlayground/Universality/Sawtooth2Templates.lean` (emitted; three `y` with
  `Layer2Slots` by `decide` through the route the search used — `ofShiftCert`/`ofWCert`/`ofLayers`/`ofWLayers` with
  certificates containing `ehnfVsDiv`/`epeel` witnesses)

**Interfaces:**
- Consumes: Task 2's names; Task 1's twin and emitter stub.
- Produces: `structure TemplateWitness where Ts : List Template; N : Nat; n₀ : Nat; i : Nat; m : Nat`;
  `SKind` gains `| ediv (eng : STerm) (as : List STerm) (w : TemplateWitness)`; `eKind (t : STerm) (w) : Option SKind`;
  `Cert` gains `| ehnfVsDiv (w : TemplateWitness) | epeel (i : Nat) (c : Cert) (wl wr : Option TemplateWitness)`;
  `checkCert` with the per-rule kind guard (unfold rules need only the W-atom side); soundness lemmas
  `cert_ehnfVsDiv_sound`, `cert_epeel_sound`, `eKind_sound : eKind t w = some (.ediv eng as w) → KFree (subst σ t) →
  HeadSteps (subst σ t) (apps (subst σ eng) (as.map (subst σ))) ∧ NoHnf (subst σ eng)`; `checkCert_sound_gen` with the
  two new cases; `checkCert_sound`/`_eng`/`_eng_gen` unchanged in statement.

- [ ] **Step 1: Lean** (the kind, `eKind`, the rules, the guard, the soundness cases). `lake build` → clean; the
generated files compile unchanged. Smoke examples: an `ehnfVsDiv` and an `epeel` certificate accepted; `eKind` with
a wrong `n₀`/`m` rejected.
- [ ] **Step 2: Emitter and instances.** Fix the Lean literal shapes (`TemplateWitness`, `Template`, the new `Cert`
constructors) in the probe's renderers (amend the pinned strings in Task 1's `test_lean_renderers` to the final
shapes); emit `Sawtooth2Templates.lean` for the three `y`; import it; `lake build` → clean (record the `decide`
times; raise `maxRecDepth` as Stage 434 did if needed, never `N`); by-hand mutant (one witness's `N − 1`) rejected,
reverted by re-emitting.
- [ ] **Step 3: Audit** pins `eKind_sound`, `cert_epeel_sound`, `checkCert_sound` (new statement), the three `y`.
- [ ] **Step 4: Tests** → 70 passed. **Step 5: Commit.** `"Stage 437: ediv kind, eKind, ehnfVsDiv/epeel rules, per-rule kind guard; three template-certified y checked by decide"`

### Task 4: Write-up

**Files:** `docs/rta97-notes.md` (§30 after §29; marker in §29 "What remains"), `CONJECTURES.md`, `STATUS.md`,
`LAB_NOTEBOOK.md`, the spec's Status line, `probes/stage437_templates.out` (append `census 12`).

- [ ] **Step 1: `census 12`** once (chunked if the single run exceeds 20 min or 1.5 GB; the five non-certificate
classes must equal 12 / 13,449 / 28,353 / 7,582 / 3; report covered / uncovered and the gain by route).
- [ ] **Step 2: Notes §30** "Head-cycle template certificates (Stage 437)": the language, the strict matcher and why
(the spike's loose matcher was unsound for nested towers), the checker and `checkTemplates_sound`, the two rules, the
three examples, the re-measured gain vs the spike's 332, the census table, footprint; what remains: the non-settling
third, the linked-height rejects, C30/C31. Markers; ledgers; the queue → (A3) "towers of towers" as the research
frontier. **Step 3: Verify and commit.** `"Stage 437 write-up: template certificates (notes §30), ledgers, census through 12 leaves"`
