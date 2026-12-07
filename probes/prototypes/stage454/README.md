# Stage 454: R21 scratch, the two-lane census records

Two groups. The first is what is committed: the census records behind `probes/stage454_census.out`. The second is the
R21 reconnaissance scratch (`docs/rta97-r21-recon-2026-12-06.md`), which stays **scratch, not committed**. The
procedures are `probes/stage447_sep.py` (the speed fixes, tested by `probes/test_stage454_fast.py`),
`probes/stage453_period.py` and `probes/stage454_census.py`. Every figure is **Python-only**: separations are
certificates re-checked by `stage447_sep.check` on the exact pair; nothing here is checked by Lean. Non-convertibility of
every row comes from Theorem S′ (Lean). Write-up: `docs/rta97-notes.md` §47, CONJECTURES Stage 454.

Run commands from `probes/`. The `.gz` file is read directly by `stage454_census.py`.

## Committed

| file | what |
|---|---|
| `census.jsonl.gz` | the 1,436 census records (lanes A and B, the m = 3 fix-round passes), each tagged with its run; `python3 stage454_census.py table prototypes/stage454/census.jsonl.gz` regenerates `probes/stage454_census.out` |
| `README.md` | this file |

The row set is `prototypes/stage452/engine.txt` + `engine_ext.txt` (2,772 rows, 84 y labels = 82 distinct y); the open
set before the stage is derived from the committed Stage 452 and 453 records (812 rows).

## R21 scratch (scratch, not committed; untracked in the working tree of the stage)

Heavy runs were on lefford (`~/ccp/s454r/`). Kept for provenance only; the committed code supersedes `fastc.py`
(indexed completion, here in set order, unlike the committed version).

| file | what |
|---|---|
| `fastc.py` | `FastC` (indexed completion), `bit_common_pairs`, `fast_common_pairs` |
| `prof.py` | instrumented completion (snapshots every 2 s), per-pair separate, CLI |
| `survey.py`, `survey42.jsonl` | per-y (4,2) statistics: states, density, completion seconds |
| `levers.py`, `lev.jsonl`, `lev2.jsonl` | the lefford lever driver and its records (266 jobs; the `lev2` addendum: value-only automaton and the Stage 452 fast lane) |
| `wit2.py` | merge witnesses (y00, y14, y17 at K = 3) and the bounded-reduct test |
| `y00_42.log`, `y00_42_fast.log` | y00 (4,2) profiles, original and indexed completion |
