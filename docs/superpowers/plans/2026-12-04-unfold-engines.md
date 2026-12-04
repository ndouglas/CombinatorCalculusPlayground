# Stage 441: engine unfolding — Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Add engine unfolding to the certificate language — a checker variant over an extensible admissible valuation, sound for every admissible valuation — so that the W-base pair is refuted without template witnesses for ≈ 99.4 % of the round-property `y` (twin) and for all 15 `y` that nothing else covers; kernel-check the 15; re-measure.

**Architecture:** In `Certificates.lean`, atom kinds and `Adm`, the table-indexed alternatives, `checkCertE` with two new `Cert` constructors, `checkCertE_sound` (strong induction on the certificate with the table and valuation quantified inside), `Layer2Slots.ofCertE`. A new probe `stage441_unfold.py` with the aligned checker and search, hooked as route `closedE` after `closed`; a `census-e` mode. An instance file for the 15.

**Tech Stack:** Lean 4 v4.28.0 (no Mathlib), Python 3 probes.

**Spec:** `docs/superpowers/specs/2026-12-04-unfold-engines-design.md`

## Global Constraints

- Lean: axioms `[propext, Quot.sound]` only (pins in `Audit.lean`); no `sorry`, `native_decide`, `Classical`; no induction on a tower parameter; instances by `decide`; `checkCert`, `σc`, `wAlts`, every `checkCert_sound*`, `Templates*.lean` unchanged; the committed instance files compile unchanged (the new `Cert` constructors are additive; `checkCert` returns `false` on them).
- Probes: single-process; chunked (≤ 50 `y` per process, `timeout 600`); one heavy job at a time; new test files profiled alone (< 1.5 GB); committed `stage437_*`–`stage440_*` data files unchanged.
- Route `closedE` runs only after `shift`, `direct` and `closed` fail (before the layered loop), so every earlier certificate is unchanged.
- The twin's `check_cert_e` mirrors `checkCertE` case by case (fresh index = table length; alternatives in the same order; fuel semantics).
- Commit incrementally; never `--no-verify`; never disable a test.

## Review Focus

1. Soundness of the fresh-atom extension: extending `σ` at indices ≥ `tab.length` must not change either side's value — Task 1 lemma `subst_agree_below` used in `unfoldEL`/`unfoldER` and in the W-succ alternative.
2. Exhaustiveness of the W-alternatives under `Adm`: `pos = true` ⇒ succ only; `pos = false` ⇒ zero or succ — Task 1 `decide` examples (a certificate that omits the zero alternative for a `pos = false` atom is rejected).
3. The committed instance files still elaborate (the new constructors are additive) — Task 1 full `lake build`.
4. Twin–Lean alignment on the 15: Lean `decide` accepts every emitted certificate and rejects a leaf mutant — Task 3.
5. "Kernel-checked" claims limited to the `yU` theorems — Task 4 review.

---

### Task 1: Lean — `AKind`, `Adm`, `wAltsE`, `engAlt`, `checkCertE`, `checkCertE_sound`, `Layer2Slots.ofCertE`

**Files:**
- Modify: `CombinatorCalculusPlayground/Universality/Certificates.lean` (new section after `checkCert_sound_eng` / `ofWCertClosedD`; `Cert` gains `unfoldEL`/`unfoldER`; `checkCert` gains two `false` cases), `CombinatorCalculusPlayground/Audit.lean` (Stage 441 block part 1)

**Interfaces:**
- Consumes: `saw2F_round_any`, `saw2W_succ`, `saw2W_zero`, `saw2F_noHnf`, `saw2W_noHnf`, `saw2F_kfree`, `saw2W_kfree`, `not_joinable_engines`, `lOf`, `σ₂`, `sKind_div_sound`, `sKind_hnf_sound`, `cert_*_sound` lemmas (reused where their statements are valuation-generic), `wbaseLeft`, `wbaseRight1`, `wbaseLeft_subst`, `wbaseRight1_subst`, `Joinable.of_headSteps`, `HeadSteps.congApps`, `apps_append`, `subst_sapps`.
- Produces: `AKind`, `ATab`, `Adm y tab σ`, `wAltsE ysym lsym tab v : Option (Nat × List (List STerm) × ATab)`, `engAlt lsym tab e : Option (List STerm × ATab)`, `Cert.unfoldEL`, `Cert.unfoldER`, `checkCertE D q ysym lsym tab fuel x x' c : Bool`, `checkCertE_sound` (statement per the spec's Goal 4), `Layer2Slots.ofCertE`, `Layer2Slots.ofCertED`, `fuelE : Nat := 12`.

- [ ] **Step 1: Write the failing `decide` examples** (end of the new section; RED = build errors until the definitions exist). Use the hold-out smoke test's `holdSym`/`holdLsym` (already in the file) or a small round-property `y` from the Stage 437 examples; write: (a) a `checkCertE … [.eng, .eng] fuelE (wbaseLeft s) (wbaseRight1 s) c = true` for a certificate the builder constructs by hand from the (E5) derivation of `y` = `S S (S S S (S (S (S (S S)))) S)` (depth 1, position 0: `unfoldER` then `peel 0` … ending in `hnfVsDiv`; the twin of Task 2 will confirm — if the hand construction is hard, use instead a `W`-atom example: `unfoldER` on a `.w e false` atom whose certificate omits the zero alternative must be `false` (Review Focus 2), and a `.w e true` atom with succ only `= true` for a trivially refutable pair); (b) the Review-Focus-2 rejection; (c) `checkCert … (.unfoldEL c) = false` for any inputs (the old checker refuses the new constructors).
- [ ] **Step 2: Build → errors** (`lake build CombinatorCalculusPlayground.Universality.Certificates 2>&1 | tail -5`).
- [ ] **Step 3: Implement** the definitions of the spec's Goals 1–3 (`AKind` deriving `DecidableEq, Repr`; `Adm`; `wAltsE`; `engAlt`; `checkCertE` mutual with `checkAltsE` as `checkCert`/`checkAlts`; `Cert` constructors; `checkCert`'s two new `false` cases). Build clean; the decide examples pass. Commit: `git commit -m "Stage 441: checkCertE — the certificate checker over an extensible admissible valuation (atom kinds, W and engine unfolding by the round); unfoldEL/unfoldER"`.
- [ ] **Step 4: Soundness**: `subst_agree_below` (`x.maxVar ≤ n → (∀ i < n, σ i = σ' i) → subst σ x = subst σ' x`), `Adm_extend_eng` / `Adm_extend_w` (extending table and valuation preserves `Adm`), the per-rule lemmas for the table version (reuse `cert_arity_sound`, `cert_hnfVsDiv_sound`, `cert_hnfArg_sound`, `cert_peel_sound`, `cert_ehnfVsDiv_sound`, `cert_epeel_sound` if their statements are generic in `σ` — they are stated for `checkCert`; the builder either generalises them over the checker function or re-proves them for `checkCertE` by the same proofs — ruled: whichever is shorter, no duplication beyond ≈ 10 lines per rule), `cert_unfoldEL_sound`/`cert_unfoldER_sound`, `cert_unfoldLE_sound`/`cert_unfoldRE_sound`, `cert_engShiftE_sound`, and `checkCertE_sound` by strong induction on `sizeOf c` with `tab σ fuel x x'` universally quantified in the induction statement. Then `Layer2Slots.ofCertE` and `ofCertED`. Build clean. Commit: `git commit -m "Stage 441: checkCertE_sound — sound for every admissible valuation (fresh atoms by extension); Layer2Slots.ofCertE / ofCertED"`.
- [ ] **Step 5: Pins and full build**: Audit Stage 441 block part 1: `checkCertE_sound`, `Layer2Slots.ofCertE`, `Layer2Slots.ofCertED` (`[propext, Quot.sound]`). Full `lake build` clean (the committed instance files must compile unchanged — Review Focus 3). Commit: `git commit -m "Stage 441: Audit pins for checkCertE_sound and ofCertE"`.

---

### Task 2: The twin — `stage441_unfold.py`, route `closedE`, tests, the 15 and the residual

**Files:**
- Create: `probes/stage441_unfold.py`, `probes/test_stage441_unfold.py`, `probes/stage441_list15.txt`, `probes/stage441_rerun15.jsonl`, `probes/stage441_unfold.out`
- Modify: `probes/stage437_templates.py` (route `closedE` in `certify_templates` after `closed`; `check_route`; `example_decls`; `lean_cert` for `unfoldEL`/`unfoldER`; `census-e` CLI; header)

**Interfaces:**
- Consumes: Task 1's definitions (read `Certificates.lean`'s new section); `stage437_templates` (`search`, `_unfolds`, `check_cert`, `find_cert`, `certify_templates`, `check_route`, `lean_cert`, `example_decls`, `rerun567`, `census`), `stage434_certs` (`skind`, `w_alts`, `sym_*`), `stage435_wbase` (`wbase_left`, `wbase_right1`).
- Produces: `ENG, W = 'eng', 'w'` kinds; `TAB0 = [('eng',), ('eng',)]`; `w_alts_e(ysym, lsym, tab, v)`, `eng_alt(lsym, tab, e)`, `check_cert_e(D, q, ysym, lsym, tab, fuel, x, xp, cert)`, `search_e(...)`, `find_cert_e(...)`, `FUEL_E = 12`; in `stage437_templates`: `via == 'closedE'`, `check_route` branch, `example_decls` rendering `Layer2Slots.ofCertE {n}R {n}sym (by decide) rfl (by decide) {n}cert (by decide)`, `lean_cert` cases `(.unfoldEL c)`/`(.unfoldER c)`, CLI `census-e N`.

- [ ] **Step 1: Failing tests** (`probes/test_stage441_unfold.py`, fixtures as Stage 438–440's):
```python
Y15 = [...]  # the 15 y strings from probes/stage440_rerun183.jsonl non-ok rows, i437 order
def test_check_cert_e_matches_lean_examples(): ...   # the twin's verdicts on Task 1's decide examples (true/false)
def test_old_checker_refuses_unfold_e(): assert T.check_cert([], 2, ysym, lsym, 7, x, xp, ('unfoldEL', ('hnfVsDiv',))) is False
def test_fifteen_close():   # a sample of 5 of the 15 (one per conversion class + one more), fixed list
    for y in SAMPLE: r = T.certify3(y); assert r['ok'] and r['route'] == 'templates' and r['via'] == 'closedE' and T.check_route(y, r)
def test_earlier_routes_kept():  # Y_TEMPLATES stay 'direct'; Stage 439's Y202/Y204/Y35 stay 'closed'
def test_mutant_rejected():  # a closedE certificate with its leaf replaced by 'arity' fails check_route
```
Run → FAIL (`ModuleNotFoundError`).
- [ ] **Step 2: Implement the aligned checker** (`check_cert_e` mirroring `checkCertE` case by case; `w_alts_e`, `eng_alt`); `test_check_cert_e_matches_lean_examples`, `test_old_checker_refuses_unfold_e` → PASS. Commit: `git commit -m "Stage 441: twin of checkCertE (atom-kind table, engine and W unfolding)"`.
- [ ] **Step 3: The search and the route**: `search_e` = `search` + engine-unfold moves when a side's head is an `.eng` atom (after the existing moves; both sides; the sub-certificate searched under the extended table), bounded by `FUEL_E`; `find_cert_e`; route `closedE`; `check_route`; renderers; header. `test_fifteen_close`, `test_earlier_routes_kept`, `test_mutant_rejected` → PASS. Profile the test file (`/usr/bin/time -l`, < 1.5 GB). `python3 -m pytest probes/test_stage437_templates.py probes/test_stage438_share.py probes/test_stage439_closed.py probes/test_stage440_ctx.py probes/test_stage441_unfold.py -q` → pass. Commit: `git commit -m "Stage 441: route closedE (closed W-base pair with engine unfolding) after closed; renderers"`.
- [ ] **Step 4: Measure**: `probes/stage441_list15.txt` (the 15, one per line, i437 order); `timeout 600 python3 probes/stage437_templates.py rerun567 0 probes/stage441_list15.txt probes/stage441_rerun15.jsonl` (one chunk) → expected 15 ok via `closedE`; record each certificate's depth, unfold count and rule tags in `probes/stage441_unfold.out` (hand-written heading marked). If any of the 15 fails at `FUEL_E` 12, raise `FUEL_E` (and Lean's `fuelE` in Task 1's file — report it as a deviation for the controller) up to 20; if still failing, report. Commit: `git commit -m "Stage 441: the 15 re-run — all certified via closedE (depths recorded)"`.

---

### Task 3: Instances and the two censuses

**Files:**
- Create: `CombinatorCalculusPlayground/Universality/Sawtooth2Unfold.lean`
- Modify: `CombinatorCalculusPlayground.lean`, `CombinatorCalculusPlayground/Audit.lean` (Stage 441 block part 2), `probes/stage441_unfold.out` (census blocks appended), `probes/stage437_templates.py` (header note on the emission)

- [ ] **Step 1**: emit `python3 probes/stage437_templates.py emit-examples CombinatorCalculusPlayground/Universality/Sawtooth2Unfold.lean --prefix yU --ewitness <the 15 y>` (the `--ewitness` flag is harmless when no template witness occurs; if the emitter's `EWitness` typing is needed for none, omit it); hand-edit the header (Stage 441; `closedE`; hand edit noted in the probe header); append a leaf mutant (`yU00`'s certificate with its leaf `hnfVsDiv` → `arity`: `checkCertE … = false` by `decide`) and a positive control (`… = true`, i.e. the theorem's own check as an `example` is redundant — instead `example : checkCertE … yU00cert = true := by decide` is the theorem; the control is the mutant's dual: unnecessary; keep only the mutant). Timed build `/usr/bin/time -l lake build CombinatorCalculusPlayground.Universality.Sawtooth2Unfold` (budget 20 min / 6 GB; drop a `y` only if it alone exceeds 60 s, recording it). Root import; pins for every kept `yUnnS`. Full `lake build` clean. Commit: `git commit -m "Stage 441: Sawtooth2Unfold.lean — the 15 y that no other route reaches, kernel-checked by decide via ofCertE; mutant rejected; pins"`.
- [ ] **Step 2**: the ordinary census `timeout 3600 /usr/bin/time -l python3 probes/stage437_templates.py census 12` (expected 33,101 / 33,101, 0 uncovered; Stage 440: 2,046 s, 478 MB) and `census-e 12` (certificate routes with `closedE`, no template witnesses; expected ≈ 32,900 / 33,101; record the exact count and the residual's classes). Append both to `probes/stage441_unfold.out`. Commit: `git commit -m "Stage 441: census 12 (100 % at the twin level) and the certificate-only census (the uniform criterion's coverage)"`.

---

### Task 4: Write-up

**Files:**
- Modify: `docs/rta97-notes.md` (§34; §33 "next" marker), `CONJECTURES.md`, `STATUS.md`, `LAB_NOTEBOOK.md`, the spec Status line

- [ ] **Step 1**: notes §34 (≤ 140 lines) per the spec's Goal 7, every figure labelled twin-only or kernel-checked (`yU` only); the exact statement of what is now proved vs certified at the twin level; the residual reachable only by templates; the queue.
- [ ] **Step 2**: ledgers and the spec Status line.
- [ ] **Step 3**: verify (`lake build` clean; the five test files pass) and commit: `git commit -m "Stage 441 write-up: notes §34 (engine unfolding, the uniform criterion), ledgers"`.
