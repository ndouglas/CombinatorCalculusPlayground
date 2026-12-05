# Stage 447 prototypes (L14 / M15 scratch, untested, not run by the suite)

Verbatim copies of the L14 and M15 agents' scratch scripts of 2026-12-04 / 05 (`docs/rta97-l14-recon-2026-12-04.md`,
`docs/rta97-m15-adversary-2026-12-05.md`), kept as the record of what was measured and how, plus the committed census
inputs and outputs of the Stage 447 probe. Every number here is **Python-only scratch**; nothing is kernel-checked.
**The committed probe `probes/stage447_sep.py` (tested by `probes/test_stage447_sep.py`) supersedes these scripts**:
it merges `l14/gsep.py`, `l14/sep.py`, `l14/drive.py`, `l14/faildeep.py` and `m15/hsep.py` into one module with an
independent checker and a census CLI. Write-up: `docs/rta97-notes.md` §40, CONJECTURES Stage 447.

**Hard-coded paths.** The scripts were run from the agents' session scratchpad and are not runnable as committed:
`m15/lib.py` inserts the scratchpad `l14/` folder
(`/private/tmp/claude-502/…/scratchpad/l14`) into `sys.path`; `l14/gen_ctrl.py` and `l14/regen1.py` insert
`/Users/nathan/Projects/CombinatorCalculusPlayground/probes`; the others import each other by bare module name
(`from sep import *`, `from lib import *`) and read their inputs from the current folder. To re-run one, copy the
folder to a scratch directory and fix those lines. `l14/l14_refuted_dump.py` and `l14/l14_joined_dump.py` ran on
lefford against the Stage 413 probes.

## Committed inputs and outputs (used by the probe)

- `l14/cand.txt`, `refuted.txt` (the 318 Stage 413 refuted pairs, ≤ 11 leaves), `saw.txt`, `sawbig.txt`, `twins.txt`,
  `ctrl.txt`, `joinedctrl.txt` — the census input lists (`t | u | label`; the probe's `SETS`). `l14/fails.txt` (L14's
  45 direct failures) is L14's input only.
- `fjb.txt` — the 80 `F(j, b)` pairs, written by `python3 probes/stage447_sep.py gen-fjb`.
- `census/*.jsonl` — the raw census records summarised in `probes/stage447_sep.out`.

## L14 (`l14/`)

- `sep.py` — the value-abstraction separator (V12 `compl.py` generalised: states = (exact tag, depth-K truncation,
  watched-normal-form flags); levels K1 … K3Wall), worklist completion, its own `check()`. `patch_sep.py`, `patch2.py`
  are the edits applied to it during the session.
- `gsep.py` — the Genet-style position-naming completion G0 … G4 (the main finding: G0 separates candidate 1 at 32
  states).
- `drive.py` — the ladder driver (G levels, then value levels; bounded BFS join search; JSONL); `runall.sh` its
  chunked runner; `summ.py` the summary.
- `faildeep.py` — the 45 direct failures with bigger budgets and on leftmost-outermost reducts.
- `gen_ctrl.py`, `gen_saw.py`, `gen_twins.py` — input generators; `regen1.py`, `l14_refuted_dump.py`,
  `l14_joined_dump.py` — the Stage 413 regeneration.
- `dbg.py`, `grid.py`, `prof.py`, `run_cand.py` — debugging, an exact-small-terms variant (no help), profiling, the
  candidate-1 run.

## M15 (`m15/`)

- `lib.py` (shared helpers, imports L14's `sep.py`), `hsep.py` (hnf lifting, the C33′ amplifier now in the probe's
  `ladder`), `bfsep.py` (BFS hnf-shape separator).
- `e1_saw.py` (sawtooth pairs to (128, 128)), `e2_grid.py` (comparator census, aborted: measured the wrong thing),
  `e3_gen.py` / `e3_run.py` (72 adversarial variants of candidate 1), `e4_sawgrid.py`, `e4b.py`, `e5_curve.py`,
  `e5b.py` (the numeral reader `F(j, b, y)`), `e7*.py` (the `F(j, b)` descent identities, hnf lifting, the direct
  frontier), `dbg.py`.
