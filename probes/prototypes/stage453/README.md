# Stage 453: R20 scratch, the period-rung census records

Two groups. The first is what is committed: the census records behind `probes/stage453_census.out`. The second is the
R20 reconnaissance scratch (`docs/rta97-r20-recon-2026-12-06.md`), which stays **scratch, not committed**. The
procedures are `probes/stage453_period.py` (tested by `probes/test_stage453_period.py`) and `probes/stage453_census.py`
(`probes/test_stage453_census.py`). Every figure is **Python-only**: separations are certificates re-checked by
`stage447_sep.check` on the exact pair; nothing is checked by Lean except `TreeAut.finite_index`
(`CombinatorCalculusPlayground/Universality/FiniteIndex.lean`, in the build, Audit-pinned). Non-convertibility of every
row comes from Theorem S′ (Lean). Write-up: `docs/rta97-notes.md` §46, CONJECTURES Stage 453.

Run commands from `probes/`. The `.gz` file is read directly by `stage453_census.py`.

## Committed

| file | what |
|---|---|
| `census.jsonl.gz` | all 6,172 census records (main 5,927, hard 245), each tagged with the run that produced it (pilot, main, k5, k6, hard); `python3 stage453_census.py table prototypes/stage453/census.jsonl.gz` regenerates `probes/stage453_census.out` |
| `README.md` | this file |

The row set is `prototypes/stage452/engine.txt` + `engine_ext.txt` (2,772 rows, 84 y labels = 82 distinct y).

## R20 scratch (scratch, not committed; untracked in the working tree of the stage)

Heavy runs were on lefford (`~/ccp/s453/`). They add `probes/` to `sys.path`; kept for provenance only, superseded by
`stage453_period.py` / `stage453_census.py`.

| file | what |
|---|---|
| `FiniteIndex.lean` | R20's scratch Lean file (uses `Classical`); superseded by the build file `Universality/FiniteIndex.lean` (no `Classical`) |
| `lib.py` | shared library: engine-state pairs, `(0, K)` GF runs, reach-witness extraction |
| `tabs.py` | `TAbs(K, θ, m)` and the per-pair completion `tcomplete` (promoted into `stage453_period.py`) |
| `uni.py`, `uni2.py` | the value-only uniform automaton (`vcomplete`), seeded from a few stream states and reused for every pair |
| `classify.py` | which residue coordinates the value-only automaton tracks (three predicates compared) |
| `ladder.py` | per y: value-only automaton at `K = 4, 5, 6` (m = 2, then m = 3), stop at the first `K` matching the residue law (lefford, 84 y) |
| `ucensus.py` | lefford driver: `uni2.run` per (y, spec) over a `poolguard.Pool` |
| `kscan1.py`, `tscan.py`, `wit.py`, `summ.py` | least separating `(0, K)` over stream pairs for one y; per-pair tower scan; merge witnesses; ladder tallies |
| `ys.json` | the 84 kernel y |
| `lad.jsonl`, `u1_partial.out`, `hard_y00.log` | ladder records (26 of 84 y returned), the stopped uniform run, the y00 hard log |
