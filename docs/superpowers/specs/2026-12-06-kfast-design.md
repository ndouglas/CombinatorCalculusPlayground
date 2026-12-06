# Stage 452: engine-state pairs as C36-GF's test set, a (0, K) fast lane for DESC-GF, and the K law (design)

Status: implemented (branch `kfast` on `main` 8a8d463; sets + fast lane b45bbc3, 1e5548e; K census f3ea1c7, febeefd, 2811dfe; lift_arg GF function part 8735971, f20ad8b, 15c14b5, 1590a51; Lean 602e12a; the stress case at round 1, 1,687 of 2,772 engine rows separated, no K law registered; write-up notes §45). Written by the controller under the Stage 433 autonomy ruling and the
user's standing instructions ("always merge when done"). Source: the Q19 reconnaissance
(`docs/rta97-q19-recon-2026-12-06.md`; scripts and records under `probes/prototypes/stage452/`).

## Intent and the why

Stage 451 left C36-GF ("DESC-GF separates every non-convertible pair") without a live test case. Q19 built 1,367 H2
pairs (both sides without hnf) whose non-convertibility is kernel-checked (or composed on paper from kernel lemmas) and
found: the 1,262 argument-difference pairs all separate at round ≤ 2; the 105 **engine-state pairs** (two states of
one sawtooth stream, `saw2F (j+1) b y`, non-convertible by Theorem S′ `saw2_no_recurrence`) resist DESC-GF at practical
rounds (0/12 at round 1; y29 (2,2) vs (1,2) undecided at round 2), yet every finished row separates by a pure-truncation
GF-root rung `(0, K)`, K = 4–6, in seconds-to-minutes. The obstruction is DESC-GF's **schedule** (rung `(0, 6)` is reached
only at round ≥ 11), not its abstraction. This stage makes the engine family the committed test set, fixes the
schedule with a `(0, K)` fast lane, measures the first separating K across the family (looking for a law, the
head-divergent analogue of the `F(k, b)` law), and repairs the H1 hole in `lift_arg`.

## Goals

1. **Test set** (`probes/stage452_sets.py`): committed generators for (a) the engine-state family (Q19 `gen4.py`, y
   parsed from Lean `def` lines; each row labelled with the Lean theorem certifying non-convertibility), and (b) the
   1,262-row argument-difference regression set (Q19 `gen*.py`). Sets written as committed (compressed if > 1 MB) files.
   Every row's label names its certificate class: `[kernel]` or `[kernel+comp]`.
2. **Fast lane** (`probes/stage452_fast.py`): `desc_gf_fast_dovetail(t, u, max_round=None)` and
   `desc_gf_join_fast_dovetail` = the Stage 450/451 dovetails with, in each round B, a cheap GF-root pass over rungs
   `(0, K)` for K ≤ K(B) (K(B) strictly increasing, caps strictly increasing) BEFORE the existing phases. The old
   functions are unchanged. Every `separated` verdict carries a certificate checked by `stage447_sep.check`; every
   `convertible` a witness replayed by `stage447_sep.replay`. Tests: y29 (2,2) vs (1,2) separates by the fast lane at a
   stated round; a regression sample of the 1,262 still separates; convertible controls (Stage 451 join_controls
   sample) never separate; determinism.
3. **K census** (lefford): for the engine family to n ≤ 10 (b ≤ 4) and every kernel y available, the first separating
   `(0, K)` and its state count; the fast-lane round at which each row is decided; a K-law fit (e.g. K vs j, b, tower
   height) reported as a conjecture only if it fits every row; rows not decided within the budget listed explicitly.
4. **lift_arg with a GF function part** (`stage452_fast.py` or a new option on `stage449_desc.lift_arg` without changing
   its default): take the function-part automaton from the GF ladder (or a head-cycle template) instead of level-0
   G0; target: the 29 Q19 round-2 rows decided at round 1 by the descent. Report the count either way.
5. **Lean corollary**: `F 0 0 S S ≁ F 0 0 S (S S)` (16 leaves) from `joinable_app_iff_of_noHnf`, `noHnf_F_apps`
   and distinct normal forms, in an appropriate Universality file; axioms `[propext, Quot.sound]` only; Audit pin.
6. **Write-up**: notes §45; CONJECTURES (C36-GF evidence updated; a K-law conjecture registered only if Goal 3 supports
   it; Q19 report committed); STATUS; LAB_NOTEBOOK; prototypes README.

## Non-goals / anti-goals

- No claim that C36-GF is proved, and no change to C30's status (refuted modulo the paper INF link). RTA #97 stays open.
- "Non-convertible" only with a kernel theorem or checked certificate; `[kernel+comp]` rows labelled as such.
- No silent rewriting of committed outputs.

## Constraints

- Local single-process, memguarded; tests < 1.5 GB, < 60 s. Lefford ≤ 32 workers, `poolguard.Pool`, `setsid nohup`,
  kill by PID, nothing left running. Commit explicit paths only (never `git add -A`, never `__pycache__`). Lean: no
  sorry / native_decide / Classical; axioms `[propext, Quot.sound]`.

## What is left to the builder

K(B) and its caps; the lift_arg function-part construction; the K-law form; the §45 prose.
