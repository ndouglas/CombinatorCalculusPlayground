# Stage 449 census inputs and results (DESC-G0, C36)

Inputs, frontier certificates and the open residue of the Stage 449 census (`probes/stage449_desc.out`). The procedure
is `probes/stage449_desc.py` (tested by `probes/test_stage449_desc.py`); the driver is `probes/stage449_census.py`.
Every figure is **Python-only scratch**: certificates are re-checked by the independent `stage447_sep.check`, not by
Lean. Write-up: `docs/rta97-notes.md` §42, CONJECTURES Stage 449 (C36).

Run every command from `probes/`: set files are recorded by the path given (`prototypes/stage449/...`), and
`stage449_desc.py recheck` binds each certificate to its input row by that path.

## Files

| file | rows / size | what | generator |
|---|---|---|---|
| `fkb.txt` | 352 | `F(k, b)` vs `F(0, b)`, `b = 0..10`, `k = 1..32` | `python3 stage449_census.py gen-fkb prototypes/stage449/fkb.txt` |
| `refuted12.txt` | 14,043, 1.35 MB | Stage 413 INF₄-collision pairs of divergent terms ≤ 12 leaves, non-convertible by Stage 413's sound tests ('refuted' 12,625, 'inf-differs@n' 1,418), modulo its caps (no hnf within 300 head steps = treated as head-divergent) | `python3 stage449_census.py gen-refuted12 OUT W` (deterministic; 4,160 s with 28 workers on lefford) |
| `fkb_frontier_certs.jsonl` | 96, 1.4 MB | the separated records for `b ≥ 8` (dovetail run; `sec` dropped), each with its JSON certificate | `run prototypes/stage449/fkb.txt OUT W --dovetail 8`, rows `b ≥ 8` |
| `undecided_open.txt` | 772 | every pair left undecided that is not known convertible (a `t \| u \| label` set file; label = source set and row, verdict after the dovetail, failing node kind) | assembled from the dovetailed second passes (`undec` sets, G7 classes, last-pass failure kinds) by a scratch step not in the driver |

Re-check the committed certificates (96 / 96 accepted, ≈ 5 s, 38 MB):

    python3 stage449_desc.py recheck prototypes/stage449/fkb_frontier_certs.jsonl

## Not committed

- **`ctx7.txt`** (19,937 rows, 4.6 MB): G7's P1 twin contexts — every context over `{S, hole}` with ≤ 7 leaves and at
  least one hole, every hole filled with the P1 twin (same enumeration as `prototypes/stage447/l14/gen_twins.py`).
  Regenerate with `python3 stage449_census.py gen-ctx prototypes/stage449/ctx7.txt` (< 1 s); sha256
  `9e3d38f465e7918add4a1fde527f7b6e7c17e4a53aac1a4b715637b179ccc606` (re-verified at the write-up).
- **The raw run outputs** (`*.jsonl` with every certificate, `*.log`) are on lefford in `~/ccp/s449/out/` (workspace
  `~/ccp/s449/`, `probes/` synced from branch `descg0`), e.g. `~/ccp/s449/out/fkb_dt.jsonl` for all 352 `F(k, b)`
  certificates. The G7 class labels used to split `ctx7` came from G7's scratch `g7_ctx_P1.jsonl` (session scratchpad,
  not committed); `undecided_open.txt` carries them in its labels.

## The residue in one line

`undecided_open.txt`: 368 `refuted12` (327 L2 hnf-vs-explode, 41 explode-vs-explode), 32 `ctx7` G7-exposed (INFs
differ: genuinely non-convertible), 59 G7-budget and 313 G7 hnf-or-nf (unknown status), all explode-vs-explode; dovetail
rounds 3–4 decide none. These are the candidates against C36 at the bounds tried, not counterexamples.

`g7_exposed32.jsonl`: the G7 records (class, exposure) of the 32 INF-different twin contexts in `undecided_open.txt`, extracted from G7's scratch `g7_ctx_P1.jsonl` by context string.
