# Theorem S″ (single base case, `q ≥ 2`) Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Replace Theorem S′'s per-distance slot-mismatch hypothesis by the one base case the proof uses, give it a shift
route (`q ≥ 3`) and a direct certificate route (`q ≥ 2`), and cover all 794 open sawtooths of rows 12–16.

**Architecture:** `Layer2Slots` becomes a one-field structure `wbase`; the old structure survives as `Layer2Mismatch`
with constructors `ofMismatch`/`ofShift` into the new one; `Certificates.lean` gains `wbaseLeft` and two certified
constructors `ofShiftCert`/`ofWCert`; a new probe `stage435_wbase.py` (reusing `stage434_certs.py`) finds one
certificate per `y`, runs a `y`-census, and emits the regenerated instance files.

**Tech Stack:** Lean 4 `v4.28.0` (no Mathlib, `lake build`), Python 3 probes (`python3 -m pytest probes/ -q`).

**Spec:** `docs/superpowers/specs/2026-12-03-theorem-s2-single-base-design.md`

## Global Constraints

- Axioms of every pinned theorem: `[propext, Quot.sound]` or `[propext]`; no `sorry`, `native_decide`, `Classical`;
  pins in `CombinatorCalculusPlayground/Audit.lean` (Stage 434 block → extend as the Stage 435 block).
- `lake build` clean at every commit; pytest green at every commit (suite is 41 before this plan).
- Probes single-process; the 12-leaf census is run once by hand for the write-up (≈ 3 min), never in tests.
- Every theorem statement of Theorem S′ (`saw2_no_recurrence`, `saw2_nonperiodic`, `saw2_nonperiodic_mul`,
  `saw2_blocks_nonperiodic`, `saw2T_items_canonical`, the four `Saw2Term.*`) keeps its statement.
- Certificate checker fuel stays `7`; `sKind` fuel stays `200`; Python/Lean twin conventions of Stage 434 unchanged.
- The hand instances `holdSlots`, `compSlots` keep their existing proofs (renamed to `Layer2Mismatch`).
- Branch `layer2-q2` (worktree `~/.config/superpowers/worktrees/CombinatorCalculusPlayground/layer2-sawtooth`).

## Review Focus

- A `q = 2` `y` without a direct certificate (51 of 714 at ≤ 10 leaves): the probe reports it uncertified and the
  emitters skip it; nothing crashes. (Task 1 test `test_q2_without_direct_certificate_is_uncertified`.)
- An altered certificate (shift or direct) is rejected by the Python checker and would fail `decide` in Lean.
  (Task 1 test `test_altered_certificates_rejected`; Task 3 step 6 checks the Lean side once by hand.)
- `wbaseLeft ysym` must instantiate to the `saw2W_zero` reduct for every closed `ysym`; a `ysym` with a free var would
  break soundness — `ofWCert` requires `hy : ysym.maxVar = 0`. (Task 2 lemma `wbaseLeft_subst` under `hy`.)
- Term renumbering: the three new terms shift later `tNNNN` names; the cross-checks for the hold-out and the companion
  are emitted from the computed table, never hard-coded. (Task 3 step 4 reads the names from the generated file.)
- Census: a `y` whose round exceeds `ROUND_LIMIT` is classified `round:limit`, not an exception. (Task 1 test
  `test_census_classes_small`.)

---

### Task 1: The probe — one certificate per `y`, the census, the emitters

**Files:**
- Create: `probes/stage435_wbase.py`, `probes/test_stage435_wbase.py`, `probes/stage435_wbase.out`
- Modify: `probes/stage434_certs.py` (the `__main__` block only: `emit-y`/`emit-terms` exit with a pointer)

**Interfaces:**
- Consumes (from `stage434_certs`): `sym_parse`, `sym_app`, `sym_round`, `slots`, `skind`, `find_cert`, `check_cert`,
  `cert_depth`, `left_slot`, `right_slot`, `ys_table`, `term_table`, `kept_and_dropped`, `term_cross_checks`,
  `lean_sterm`, `lean_cert`, `lean_list`, `y_name`, `lean_literal`, `CERT_FUEL`, `ROUND_LIMIT`.
- Produces:
  - `wbase_left(ysym) -> sym`: `('app', ('app', 'v0', a), ('app', ('app', ysym, 'v0'), a))` with
    `a = ('app', ('app', ysym, ('app', ('app', 'S', 'S'), ysym)), 'v0')`, i.e. `Z a (y Z a)`, `a = y (S S y) Z`.
  - `certify1(ystr) -> dict` with keys `q, ry, lsym, sW, sH, rH, gsym, route, cert, ok`: `route ∈ {'shift', 'direct',
    None}`; for `q ≥ 3` try `find_cert(ysym, lsym, left_slot(lsym, s), right_slot(lsym, s + q - 2))` for `s = 0, 1`
    (first success, `cert = (s, c)`); if none, or if `q == 2`, try `find_cert(ysym, lsym, wbase_left(ysym), 'v3')`
    (`cert = c`); `ok = q >= 2 and route is not None`. Raises `ValueError` like `certify` when there is no round/slot.
  - `classify(ystr) -> str`: one of `round:hnf`, `round:Whead`, `round:limit`, `slots:noH`, `slots:noW`, `q<2`,
    `ok:shift`, `ok:direct`, `uncertified` (the `ValueError` messages of `sym_round`/`slots` mapped as in the scratch
    census; `uncertified` = round property, both slots, `q ≥ 2`, no certificate by either route).
  - `terms(n) -> list[str]`: all S-terms with `n` leaves as strings (`'S'`, `'S S'`, `'S (S S)'`, `'S S S'`, …).
  - `census(N) -> dict[(n, class), int]`.
  - `emit_y_file(path)`: like Stage 434's, for every `y` of `ys_table()` with `ok`; per `y`: `yNN`, `yNNsym`, `yNNl`,
    `yNNg`, `yNNR := Layer2Round.ofSym … (by decide) …` (same call shape as Stage 434), and either
    `def yNNcert : Nat × Cert := (s, c)` + `theorem yNNS : Layer2Slots yNN (lOf yNNl) q := Layer2Slots.ofShiftCert yNNR
    yNNsym (by decide) rfl (by decide) (by decide) yNNcert.1 yNNcert.2 (by decide)` or `def yNNcert : Cert := c` +
    `theorem yNNS : … := Layer2Slots.ofWCert yNNR yNNsym (by decide) rfl (by decide) yNNcert (by decide)`; header
    comment names this probe; the `q = 2` `y` is no longer skipped; the cross-check examples `y19 = holdY` / `y04 = compY`
    as before (index of the hold-out / companion read from `ys_table`).
  - `emit_term_files(dirpath)`: as Stage 434's, over the kept terms of `term_table()` recomputed with `certify1`
    (794 distinct); `allTerms_length = 794`; the dropped-list comment is empty or omitted; cross-check examples from
    `term_cross_checks` with the names the table assigns.
  - CLI: `python3 probes/stage435_wbase.py` (summary → `.out`), `… census N`, `… emit-y PATH`, `… emit-terms DIR`.

- [ ] **Step 1: Write the failing tests** in `probes/test_stage435_wbase.py`:

```python
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import stage434_certs as C
import stage435_wbase as W

Q2 = "S S (S S (S (S S) (S S)))"; HOLD = "S (S (S (S S))) S"; COMP = "S S S (S (S S) (S S))"

def test_wbase_left_is_the_saw2W_zero_reduct():
    ysym = C.sym_parse(HOLD)
    a = C.sym_app(ysym, C.sym_app('S', 'S', ysym), 'v0')
    assert W.wbase_left(ysym) == C.sym_app('v0', a, C.sym_app(ysym, 'v0', a))

def test_q2_y_has_a_direct_certificate_of_depth_5():
    r = W.certify1(Q2)
    assert r['q'] == 2 and r['route'] == 'direct' and C.cert_depth(r['cert']) == 5 and r['ok']

def test_hold_out_and_companion_use_the_shift_route():
    h, c = W.certify1(HOLD), W.certify1(COMP)
    assert h['route'] == 'shift' and h['cert'][0] == 0 and h['q'] - 2 == 1
    assert c['route'] == 'shift' and c['cert'][0] == 0 and c['q'] - 2 == 3

def test_all_forty_y_certified():
    rs = [W.certify1(y) for y, _ in C.ys_table()]
    assert len(rs) == 40 and all(r['ok'] for r in rs)
    assert sum(r['route'] == 'direct' for r in rs) == 1

def test_altered_certificates_rejected():
    r = W.certify1(HOLD); ysym = C.sym_parse(HOLD); s, c = r['cert']
    bad = ('peel', 0, c)
    assert not C.check_cert(ysym, r['lsym'], C.CERT_FUEL, C.left_slot(r['lsym'], s), C.right_slot(r['lsym'], s + r['q'] - 2), bad)
    r2 = W.certify1(Q2); ysym2 = C.sym_parse(Q2)
    assert not C.check_cert(ysym2, r2['lsym'], C.CERT_FUEL, W.wbase_left(ysym2), 'v3', ('hnfVsDiv',))

def test_q2_without_direct_certificate_is_uncertified():
    # the first q = 2 y of the 9-leaf row without a direct certificate (from the scratch census wbase10.out)
    assert W.classify("S S (S S (S S S S S))") in ('uncertified', 'ok:direct')  # see Step 3 note

def test_census_classes_small():
    t = W.census(7)
    assert sum(t.values()) == 1 + 1 + 2 + 5 + 14 + 42 + 132
    assert t[(1, 'round:hnf')] == 1 and t[(4, 'round:Whead')] == 1 and t[(5, 'q<2')] == 0
    assert sum(v for (n, k), v in t.items() if k.startswith('ok')) >= 69   # 69 certified by Stage 434's criterion ≤ 7

def test_term_table_has_794_rows_all_prefixes_verified():
    kept, dropped = W.kept_and_dropped()
    assert len(kept) == 794 and dropped == []

def test_lean_renderers_roundtrip_direct_cert():
    r = W.certify1(Q2)
    assert C.lean_cert(r['cert']).startswith('(.unfoldR [')
```

Note for Step 3: before writing `test_q2_without_direct_certificate_is_uncertified`, run
`python3 -c "…"` to find the first `q = 2` `y` (≤ 9 leaves, from `terms(n)`) whose `classify` is `uncertified` and
put that literal in the test with the single expected value `'uncertified'`; delete the `or` alternative.

- [ ] **Step 2: Run the tests to verify they fail**

Run: `python3 -m pytest probes/test_stage435_wbase.py -q`
Expected: FAIL (`ModuleNotFoundError: stage435_wbase`).

- [ ] **Step 3: Implement `probes/stage435_wbase.py`** with the interfaces above. `certify1` restricts the Stage 434
search to distance `q − 2` (slots `s = 0, 1`); `classify` maps `ValueError` messages exactly as the scratch census
(`'head normal form with head S'` → `round:hnf`, `'head normal form with head v1'` → `round:Whead`, `'not v0 within'`
→ `round:limit`, `'no slot head-reduces'` → `slots:noH`, `"'v1' is not in list"` → `slots:noW`). The term table is
Stage 434's `term_table()` with `certify` replaced by `certify1` (copy the loop; do not monkey-patch). `main()` prints:
the 40-row table (`yNN  n terms q ry sW sH rH route depth y`), `CERTIFIED y: 40/40`, the kept/dropped term counts,
start-state and prefix-length histograms. Fix the `q = 2` test literal (note above).

- [ ] **Step 4: Run the tests to verify they pass**

Run: `python3 -m pytest probes/test_stage435_wbase.py -q`
Expected: 9 passed.

- [ ] **Step 5: Retire the Stage 434 emit CLI modes.** In `stage434_certs.py`'s `__main__`, `emit-y`/`emit-terms` print
`"retired by Stage 435: use probes/stage435_wbase.py emit-y / emit-terms"` and `sys.exit(2)`; functions untouched.
Run `python3 probes/stage434_certs.py emit-y /dev/null; echo $?` → the message and `2`. Run the full suite:
`python3 -m pytest probes/ -q` → 50 passed.

- [ ] **Step 6: Record the output.** `python3 probes/stage435_wbase.py > probes/stage435_wbase.out`; check it reads
`CERTIFIED y: 40/40` and `kept 794`.

- [ ] **Step 7: Commit**

```bash
git add probes/stage435_wbase.py probes/test_stage435_wbase.py probes/stage435_wbase.out probes/stage434_certs.py
git commit -m "Stage 435: one certificate per y (shift at d = q−2 or direct W-base), y-census, emitters; Stage 434 emit modes retired"
```

### Task 2: Lean — the single base case and its two certified routes (build stays green)

**Files:**
- Modify: `CombinatorCalculusPlayground/Universality/Sawtooth2.lean` (structures at lines 33–48 and 334–340; the
  `hR.q3` uses at ≈148, 388, 409, 559, 576; `holdRound`/`compRound` `q3` fields; `holdSlots`/`compSlots`)
- Modify: `CombinatorCalculusPlayground/Universality/Certificates.lean` (`Layer2Round.ofSym` ≈579–589; `checkSlots`,
  `checkSlots_spec`, `Layer2Slots.ofCerts` ≈625–690)
- Modify: `CombinatorCalculusPlayground/Audit.lean` (Stage 435 block)

**Interfaces:**
- Produces (Sawtooth2.lean):
  - `Layer2Round` field `q2 : 2 ≤ q` (replaces `q3`).
  - `structure Layer2Slots (y) (l) (q) : Prop where wbase : ∀ j b j' b', 1 ≤ b → 1 ≤ b' →
    ¬ Joinable (saw2W 0 y (saw2F j b y)) (saw2W 1 y (saw2F j' b' y))`.
  - `structure Layer2Mismatch (y) (l) (q) : Prop where mismatch : …` (the old `Layer2Slots` field verbatim).
  - `theorem saw2_shift (hR) (hq : 3 ≤ q) (s) (hs : s + (q - 2) < q) (hmis : ∀ b b' Z Z', 1 ≤ b → 1 ≤ b' → NoHnf Z →
    KFree Z → NoHnf Z' → KFree Z' → ¬ Joinable ((l Z (saw2W b y Z)).getD s S) ((l Z' (saw2W b' y Z')).getD
    (s + (q - 2)) S)) (j b j' b') (hb) (hb') (ds₁) (hd : ds₁.length = q - 2) : ¬ Joinable (saw2F j b y)
    (apps (saw2F j' b' y) ds₁)` (the old proof with the one-distance hypothesis).
  - `theorem Layer2Slots.ofShift (hR) (hq : 3 ≤ q) (s) (hs) (hmis) : Layer2Slots y l q` (the old `saw2_wreading`
    base case, ending in `saw2_shift`).
  - `theorem Layer2Slots.ofMismatch (hR) (hq : 3 ≤ q) (hM : Layer2Mismatch y l q) : Layer2Slots y l q`
    (`ofShift` with `hM.mismatch (q - 2)`).
  - `saw2_wreading` base case `:= hS.wbase …`; all later theorems unchanged in statement.
  - `holdMismatch : Layer2Mismatch holdY holdL 3`, `compMismatch : Layer2Mismatch compY compL 5` (the old proofs),
    `holdSlots := Layer2Slots.ofMismatch holdRound (by decide) holdMismatch`, likewise `compSlots`.
- Produces (Certificates.lean):
  - `Layer2Round.ofSym … (hq : 2 ≤ q) …` (same argument order).
  - `def wbaseLeft (ysym : STerm) : STerm := sapps (.var 0) [.app (.app ysym (.app (.app .S .S) ysym)) (.var 0),
    .app (.app ysym (.var 0)) (.app (.app ysym (.app (.app .S .S) ysym)) (.var 0))]`.
  - `theorem wbaseLeft_subst (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y) (b b' Z Z') :
    subst (σc y b b' Z Z') (wbaseLeft ysym) = apps Z [app (app y (app (app S S) y)) Z, app (app y Z)
    (app (app y (app (app S S) y)) Z)]`.
  - `theorem Layer2Slots.ofShiftCert (hR : Layer2Round y (lOf lsym) q) (ysym) (hy) (hy') (hlv) (hq : 3 ≤ q) (s : Nat)
    (c : Cert) (hc : (decide (s + (q - 2) < q) && checkCert ysym lsym 7 (leftSlot lsym s) (rightSlot lsym (s + (q - 2)))
    c) = true) : Layer2Slots y (lOf lsym) q`.
  - `theorem Layer2Slots.ofWCert (hR) (ysym) (hy) (hy') (hlv) (c : Cert) (hc : checkCert ysym lsym 7 (wbaseLeft ysym)
    (.var 3) c = true) : Layer2Slots y (lOf lsym) q` — via `checkCert_sound hR hy hy' hlv (fun _ _ => rfl) 7 _ _ c hc
    1 1 (saw2F j b y) (saw2F j' b' y) …`, `wbaseLeft_subst`, `σc` at `var 3` = `saw2W 1 y Z'`, and
    `Joinable.of_steps (saw2W_zero y _).steps`.
  - Transitional (removed in Task 3): `checkSlots ysym lsym q certs := decide (3 ≤ q) && (old body)`;
    `checkSlots_spec` additionally yields `3 ≤ q`; `Layer2Slots.ofCerts … := Layer2Slots.ofMismatch hR hq ⟨old proof⟩`
    — so the 39 generated `yNNS` keep compiling unchanged in this task.

- [ ] **Step 1: Sawtooth2.lean.** Make the changes above; adapt the five `hR.q3` sites (`have hq := hR.q2`; the
`saw2_wreading` base case becomes `exact hS.wbase j b j' b' hb hb'`). `lake build CombinatorCalculusPlayground.Universality.Sawtooth2`
→ clean (Certificates may still fail — proceed to Step 2 before the full build).

- [ ] **Step 2: Certificates.lean.** `ofSym` with `hq : 2 ≤ q` (`q2 := hq`); add `wbaseLeft`, `wbaseLeft_subst`,
`ofShiftCert`, `ofWCert`; the transitional `checkSlots`/`checkSlots_spec`/`ofCerts`. `lake build` → clean (114 jobs,
generated files untouched).

- [ ] **Step 3: Audit.** Add a Stage 435 block to `CombinatorCalculusPlayground/Audit.lean` pinning `Layer2Slots.ofShift`,
`Layer2Slots.ofMismatch`, `wbaseLeft_subst`, `Layer2Slots.ofShiftCert`, `Layer2Slots.ofWCert`, `saw2_shift` (new
statement) with `#guard_msgs` / `#print axioms` in the file's existing style; expected axioms `[propext, Quot.sound]`
(or `[propext]` where the Stage 434 block pinned `[propext]`). `lake build` → clean.

- [ ] **Step 4: Tests still green.** `python3 -m pytest probes/ -q` → 50 passed (no Python changed; sanity).

- [ ] **Step 5: Commit**

```bash
git add CombinatorCalculusPlayground/Universality/Sawtooth2.lean CombinatorCalculusPlayground/Universality/Certificates.lean CombinatorCalculusPlayground/Audit.lean
git commit -m "Stage 435: Layer2Slots is the W-reading base case (wbase); q ≥ 2; ofShift/ofMismatch; wbaseLeft and the two certified routes ofShiftCert/ofWCert"
```

### Task 3: Regenerate the instances — 40 `y`, 794 terms; remove the transitional constructor

**Files:**
- Regenerate: `CombinatorCalculusPlayground/Universality/Sawtooth2Y.lean`,
  `CombinatorCalculusPlayground/Universality/Sawtooth2Terms/Row12.lean … Row16.lean`,
  `CombinatorCalculusPlayground/Universality/Sawtooth2Terms.lean`
- Modify: `CombinatorCalculusPlayground/Universality/Certificates.lean` (delete `checkSlots`, `checkSlots_spec`,
  `Layer2Slots.ofCerts`), `CombinatorCalculusPlayground/Audit.lean` (drop the `ofCerts` pin; comments naming the
  hold-out/companion term names), `probes/stage435_wbase.py` only if the emitted shape needs a fix (then re-run Task 1
  tests).

**Interfaces:**
- Consumes: Task 1 emitters; Task 2 constructors `Layer2Slots.ofShiftCert`, `Layer2Slots.ofWCert`, `ofSym (hq : 2 ≤ q)`.
- Produces: `y09S : Layer2Slots y09 (lOf y09l) 2` (the `q = 2` `y`, index per `ys_table`); `allTerms_length : allTerms.length = 794`;
  `rows12_16_no_recurrence` over all 794.

- [ ] **Step 1: Emit.** `python3 probes/stage435_wbase.py emit-y CombinatorCalculusPlayground/Universality/Sawtooth2Y.lean`
and `python3 probes/stage435_wbase.py emit-terms CombinatorCalculusPlayground/Universality/Sawtooth2Terms`.
`grep -c "ofWCert" …/Sawtooth2Y.lean` → 1; `grep -c "ofShiftCert" …/Sawtooth2Y.lean` → 39.

- [ ] **Step 2: Build.** `lake build` → clean; note the wall time of `Sawtooth2Y` and `Row16` (expected ≈ 1.4 s / ≈ 15 s,
budget as Stage 434). If a `decide` times out, raise `maxRecDepth` as Stage 434 did, never the fuel.

- [ ] **Step 3: Delete the transitional constructor.** Remove `checkSlots`, `checkSlots_spec`, `Layer2Slots.ofCerts` from
`Certificates.lean`; `grep -rn "ofCerts\|checkSlots" CombinatorCalculusPlayground/` → no hits. `lake build` → clean.

- [ ] **Step 4: Cross-checks and Audit.** In the generated `Sawtooth2Terms.lean`, find the `example` lines tying the
hold-out and the companion (names assigned by the table); confirm `allTerms_length : allTerms.length = 794`. Update the
`Audit.lean` comments that name `t0018`/`t0258` to the new names; drop the `Layer2Slots.ofCerts` pin; add pins for
`y09S` (`[propext, Quot.sound]`) and `allTerms_length`. `lake build` → clean.

- [ ] **Step 5: One Lean-side rejection check (by hand, not committed).** Temporarily change `y09cert` to `.hnfVsDiv`,
run `lake build CombinatorCalculusPlayground.Universality.Sawtooth2Y` → the `decide` in `y09S` fails; revert.

- [ ] **Step 6: Tests.** `python3 -m pytest probes/ -q` → 50 passed.

- [ ] **Step 7: Commit**

```bash
git add CombinatorCalculusPlayground/Universality/Sawtooth2Y.lean CombinatorCalculusPlayground/Universality/Sawtooth2Terms.lean CombinatorCalculusPlayground/Universality/Sawtooth2Terms/ CombinatorCalculusPlayground/Universality/Certificates.lean CombinatorCalculusPlayground/Audit.lean probes/stage435_wbase.py
git commit -m "Stage 435: every open sawtooth of rows 12–16 (794) never recurs — 40 y incl. the q = 2 y; transitional ofCerts removed"
```

### Task 4: Write-up

**Files:**
- Modify: `docs/rta97-notes.md` (new §28 after §27; one-line markers in §26/§27), `CONJECTURES.md` (Stage 435 entry
  after the Stage 434 block and its reconnaissance bullets), `STATUS.md` (the long paragraph ≈ line 591: append the
  Stage 435 sentence), `LAB_NOTEBOOK.md` (entry `## 2026-12-03 — Stage 435 …`), `docs/superpowers/specs/2026-12-03-theorem-s2-single-base-design.md`
  (status line → implemented), `probes/stage435_wbase.out` (append the `census 12` summary lines).

**Interfaces:** Consumes the numbers of Tasks 1–3 and one run of `python3 probes/stage435_wbase.py census 12` (≈ 3 min;
record the per-class totals and the `ok:shift` / `ok:direct` / `uncertified` counts).

- [ ] **Step 1: Run the census once.** `python3 probes/stage435_wbase.py census 12 | tee -a probes/stage435_wbase.out`
(the mode prints one line per `n` and a `TOTAL` line). Sanity: the classes `round:hnf` (12), `round:Whead` (13,449),
`round:limit` (28,353), `slots:noH` (7,582), `slots:noW` (3) must equal the 2026-12-03 scratch census (LAB_NOTEBOOK);
report any difference as a finding rather than adjusting.

- [ ] **Step 2: Notes §28** "Theorem S″: the single base case (Stage 435)": where `q ≥ 3` was used (one place), the
new hypothesis and its two routes, the `q = 2` family's reading (the direct certificate, depth 5, printed), the
reconciliation of the "300,000 nodes" scratch note (breadth-first budget, not a recurrence signal), the coverage table
(40/40 `y`; 794/794 terms; census through 12 leaves: certified by shift / by direct / uncertified, and the uncovered `y`
as the input of rules (i)/(ii)), the footprint (pins, files, axioms, build times). Markers: §26 "NOT covered: the
`q = 2` class" → add "(covered by Stage 435, §28)"; §27 "What remains" → add "(the `q = 2` family: §28; only the
`d = q − 2` certificate was ever used — §28)".

- [ ] **Step 3: Ledgers.** CONJECTURES (Stage 435 entry: statement, hypotheses, numbers, what remains), STATUS (one
sentence), LAB_NOTEBOOK (entry with commits, numbers, the census sanity result), spec status line.

- [ ] **Step 4: Verify and commit.** `lake build` → clean; `python3 -m pytest probes/ -q` → 50 passed.

```bash
git add docs/rta97-notes.md CONJECTURES.md STATUS.md LAB_NOTEBOOK.md docs/superpowers/specs/2026-12-03-theorem-s2-single-base-design.md probes/stage435_wbase.out
git commit -m "Stage 435 write-up: Theorem S″ (notes §28), ledgers, census through 12 leaves"
```
