# Stage 439: the closed W-base route — stating the direct pair without W-atoms (design)

Status: implemented (`361ddbe`..`981f929` plus the write-up commit, branch `closed-wbase` on `main` 48fc928;
notes §32). Kernel-checked by `decide`: exactly `yC00S`–`yC03S` (`i437` 202, 204, 35, 103; `Sawtooth2Closed.lean`, none
dropped; heaviest witness `|Ts|` 3, `N` 31, `n₀` 96; the file builds in 2.4 s, 852 MB; leaf mutant rejected). Measured
by the Python twin only: the 224 re-run gives 41 certified / 183 fail, exactly the reconnaissance's set (Goal 3) (`q` 2 / 4 / 5:
27 / 3 / 11; 6 without template witness); `census 12`: 32,918 of 33,101 (99.45 %), 183 uncovered, the other classes
unchanged (1,753 s, 428 MB). Written by the controller under the Stage 433 autonomy
ruling and the user's standing instructions ("always merge when done"). Source: the rank-2 reconnaissance of
2026-12-03 (committed verbatim as `docs/rta97-b2-recon-2026-12-03.md`; Python-only, re-measured by this stage).
Builds on the direct W-base route of Stage 435 (`Layer2Slots.ofWCert`, notes §28), the layered route of Stage 436
(`ofWCertD`, §29) and the template witnesses of Stages 437–438 (§30–§31).

## Intent and the why

After Stage 438, 224 round-property trailing arguments `y` (≤ 12 leaves) stay uncovered. The (A3) reconnaissance
had filed 23 of them (22 "all sides witnessed" + 1 "no oracle call"; all 12 leaves, `q = 2`) as a shift-theory gap.
The rank-2 reconnaissance measured that reading and found it wrong. The failing search nodes are pairs of
engine-headed spines with argument-count residue 0 mod `q`, which no sound shift fact can refute (`ShiftAt y 0`
fails by reflexivity and `ShiftAt y q` is refuted by `saw2F_round`), and no "different engine atoms" rule can be
sound either (`wbase` quantifies over all `j b j' b'`, including `Z = Z'`). The real obstruction is in how the
direct route *states* its pair: `Layer2Slots.ofWCert` refutes `(wbaseLeft ysym, var 3)` where `var 3` is the
height-generic W-atom `W(B', y, Z')`. Unfolding it exposes `var 5 = W(B' − 1, y, Z')`, and `wAlts` lists both the
base alternative (`B' = 1`) and the succ alternative (`B' ≥ 2`); a certificate must refute both, although the
theorem then uses `checkCert_sound` only at `B = B' = 1`. The succ alternative is a statement the route never
needs, and the search dies there.

**The fix is to state the pair as closed symbolic terms**: `W(1, y, Z')` is `(S S c) y Z'` with `c = S (S S) (S S)`,
so the right side becomes `wbaseRight1 ysym := S S c ysym (var 1)` — no W-atom, no unfold rule, no height
alternative; `sKind` unfolds it symbolically. With the **unchanged checker** the twin certifies all 23 of the class
and **41 of the 224** open `y` (q = 2: 27; q = 4: 3; q = 5: 11); the extrapolated census is 32,918 / 33,101
(99.45 %). Soundness is `checkCert_sound` as it stands plus one substitution equation; the route theorem is a copy
of `ofWCert` with one more rewrite.

## Goals

1. **Lean** (`Universality/Certificates.lean`, next to `wbaseLeft`/`ofWCert`):
   - `def saw2cS : STerm := .app (.app .S (.app .S .S)) (.app .S .S)` (the symbolic `c`; `subst σ saw2cS = saw2c` by
     `rfl`/`simp`).
   - `def wbaseRight1 (ysym : STerm) : STerm := .app (.app (.app (.app .S .S) saw2cS) ysym) (.var 1)` — `W(1, y, Z')`
     at `Z' = var 1`.
   - `theorem wbaseRight1_subst {y} {ysym} (hy : ysym.maxVar = 0) (hy' : subst (fun _ => S) ysym = y) (b b' : Nat)
     (Z Z' : Term) : subst (σc y b b' Z Z') (wbaseRight1 ysym) = saw2W 1 y Z'` (proof: `subst_closed`, then
     `simp only [wbaseRight1, subst, σc, saw2W, tower2, saw2c, saw2cS, …]`).
   - `theorem Layer2Slots.ofWCertClosed (hR : Layer2Round y (lOf lsym) q) (ysym) (hy) (hy') (hlv : ∀ t ∈ lsym,
     t.maxVar ≤ 2) (c : Cert) (hc : checkCert [] q ysym lsym 7 (wbaseLeft ysym) (wbaseRight1 ysym) c = true) :
     Layer2Slots y (lOf lsym) q` — the proof of `ofWCert` verbatim, with `rw [wbaseLeft_subst hy hy',
     wbaseRight1_subst hy hy'] at hn` and the same `saw2W_zero` finish.
   - `theorem Layer2Slots.ofWCertClosedD` — the same under proved distances `D` via `checkCert_sound_eng_gen`
     (as `ofWCertD`). It is cheap (≈ 8 lines) and keeps the route family symmetric; it is not measured by this stage.
   - No change to `checkCert`, `Cert`, `wAlts`, `sKind`; `checkCert_sound`/`_gen`/`_eng_gen` untouched.
2. **Twin** (`probes/stage435_wbase.py` gets `wbase_right1(ysym)` = `S S c ysym v1`; `probes/stage437_templates.py`):
   route `closed` in `certify_templates`'s chain **after `direct` and before the layered loop** (so every `y` the
   existing routes certify keeps its route and certificate): `find_cert([], q, ysym, lsym, W.wbase_left(ysym),
   W.wbase_right1(ysym))`, `via = 'closed'`; `check_route` re-checks it with `check_cert([], …)`; `witnesses_of`
   and `minimise_cert` as for `direct`; `example_decls` renders `via == 'closed'` as
   `Layer2Slots.ofWCertClosed {n}R {n}sym (by decide) rfl (by decide) {n}cert (by decide)`. The twin pair must be
   exactly Lean's `(wbaseLeft, wbaseRight1)` (the reconnaissance measured `c ysym v0` on the left; re-measure).
3. **Re-measurement (twin only).**
   - The 224 open `y` (`probes/stage439_list224.txt`: the `fail` rows of `probes/stage438_rerun235.jsonl` in order,
     one `y` per line) re-run by `rerun567` into `probes/stage439_rerun224.jsonl` (rows carry `i437`). Expected:
     41 ok (`i437` 35–39, 48–50, 63–65, 101–103, 120, 121, 202, 204, 205, 212, 213, 216, 225, 229, 230, 288, 324,
     325, 328, 337, 388, 403, 415, 416, 419, 428, 479, 494, 528, 543, 554), 183 fail; the 11 of Stage 438 and the
     332 of Stage 437 keep their routes by construction (the new route runs only after `direct` fails).
   - `census 12` → expected 32,918 / 33,101 (99.45 %), 183 uncovered, the five other classes unchanged.
4. **Kernel check.** `Universality/Sawtooth2Closed.lean` emitted with `--prefix yC` for: `y202`
   `S S (S S (S S (S (S (S S)) (S S))))` (no template witness: Stage 434 rules only), `y204`
   `S S (S S (S (S S S) S (S S S)))`, `y35` `S S (S S (S S)) (S S) (S (S S) S)` (q = 5), and the heaviest-witness `y`
   among the 41 (largest `|Ts| × N`, `n₀` tiebreak; from the re-run) if it is not one of these three; every
   `Layer2Slots` theorem by `decide`, pinned in `Audit.lean` (Stage 439 block), imported from the root module; plus a
   mutant example: `yC00`'s certificate with its leaf rule replaced (`hnfVsDiv` → `arity`) rejected by `checkCert`
   (`= false` by `decide`). Budget 20 min per file; drop rule as in Stage 438 (keep `yC00`, `yC01`).
5. **Write-up.** Notes §32 (the misdiagnosis corrected, the mechanism, the figures labelled twin-only vs
   kernel-checked, the queue: rank 3 context towers ≤ 183 remaining, with the (A3) report's §5 semantics),
   `CONJECTURES.md`, `STATUS.md`, `LAB_NOTEBOOK.md`, the memory file; §31's "next" marker.

## Non-goals / anti-goals

- No checker change (`checkCert`, `wAlts`, `sKind`, the rules); no "pinned heights" variant (rank 2 of the
  reconnaissance, dominated).
- No Z-vs-Z′ atom rule and no residue-0 shift fact (unsound; §2 of the reconnaissance).
- No layered-closed checker (`checkLayersW` with the closed pair): unmeasured; `ofWCertClosedD` is provided but no
  route uses it yet.
- No figure presented as kernel-checked unless it is a `yCxx` theorem.

## Constraints

- Axioms `[propext, Quot.sound]` only; no `sorry`, `native_decide`, `Classical`; no induction on a tower parameter.
- Probes single-process, chunked (≤ 50 `y` per process, `timeout 600`), one heavy job at a time; new test files
  profiled alone (< 1.5 GB).
- Committed Stage 437/438 artefacts unchanged (`Sawtooth2Templates.lean`, `Sawtooth2Shared.lean`,
  `stage437_rerun567.jsonl`, `stage437_templates.out`, `stage437_list567.txt`, `stage438_rerun235.jsonl`,
  `stage438_share.out`, `stage438_list235.txt`, `stage438_rejects.txt`).

## The mathematics as decided

`Layer2Slots.wbase` asks, for all `j b j' b'` with `1 ≤ b, b'`, that `W(0, y, Z)` and `W(1, y, Z')` are not joinable
for `Z = saw2F j b y`, `Z' = saw2F j' b' y`. `ofWCert` obtains it from `checkCert_sound` at W-atom heights `B = B' = 1`,
under which `σc y 1 1 Z Z'` sends `var 3` to `saw2W 1 y Z'`; the left term is `wbaseLeft`, the reduct of `W(0, y, Z)`
by `saw2W_zero`. Stating the right term as `wbaseRight1 ysym` changes nothing in that argument: under the same
valuation `subst (σc y b b' Z Z') (wbaseRight1 ysym) = saw2W 1 y Z'` syntactically (`wbaseRight1_subst`), so
`checkCert_sound … hc 1 1 …` yields `¬ Joinable (wbaseLeft-instance) (saw2W 1 y Z')` and the `saw2W_zero` step
closes `wbase` exactly as before. The gain is purely on the search side: the closed right term has no W-atom, so
`sKind` performs the `ry + 2` symbolic head steps that expose `var 1` (fuel 200 in both Lean and twin; the largest
`ry` among the 41 is 20) and the certificate never needs an unfold rule.

## Expected gain (scratch, to be re-measured)

+41 `y` (23 of class W+N, 14 of class M, 4 of class X), census 99.32 % → 99.45 %; certificates of depth 4–7 with
0–4 witnesses, largest witness in the samples `|Ts|` 3, `N` 31, `n₀` 84 (inside the Stage 437/438 `decide` range).

## What is left to the builder

Exact simp sets for the substitution lemma; where `saw2cS` lives (Certificates.lean or Sawtooth2.lean); the test
sample for the 41 (the three named `y` are mandatory in the tests; the re-run measures all); `maxRecDepth`; the §32
prose.
