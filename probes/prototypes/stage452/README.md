# Stage 452: Q19 scripts, sets and records; the committed test sets; fast-lane, K-census and lift records

Four groups of files. The first is the Q19 reconnaissance scratch (`docs/rta97-q19-recon-2026-12-06.md`), committed
as-is. The second is the committed test sets (Task 1, Task 2). The third is the records of the fast lane
(`probes/stage452_fast.out`) and the K census (`probes/stage452_kcensus.out`). The fourth is the records of `lift_arg`
with a GF function part (`probes/stage452_lift.out`). The procedures are `probes/stage452_sets.py`,
`probes/stage452_fast.py` (tested by `probes/test_stage452_fast.py`), `probes/stage452_kcensus.py`
(`probes/test_stage452_kcensus.py`) and `probes/stage452_lift.py` (`probes/test_stage452_lift.py`). Every figure is
**Python-only scratch**: separations are certificates re-checked by `stage447_sep.check` on the original pair (through
`stage449_desc.recheck`, `stage450_gf.gf_separate` or `stage452_fast.recheck`), convertible verdicts are common reducts
replayed by `stage447_sep.replay`; nothing is checked by Lean. Non-convertibility of every row comes from Lean: **[kernel]**
= one kernel theorem applied to the exact pair, **[kernel+comp]** = kernel lemmas composed on paper. Write-up:
`docs/rta97-notes.md` §45, CONJECTURES Stage 452.

Run every command from `probes/`. The `.gz` files are `gzip -9 -n`; the Stage 452 drivers read them directly, the Q19
`summ.py` needs them gunzipped first.

## Q19 scripts (scratch, not tested, not maintained)

Kept for provenance; `probes/stage452_sets.py` supersedes the generators and `probes/stage452_fast.py` /
`probes/stage452_kcensus.py` supersede `kscan.py`. They add `probes/` to `sys.path` (via `$PROBES` or a relative path);
`anat.py`, `gfroot.py`, `smoke.py` assume they are run from this directory.

| file | what |
|---|---|
| `gen.py` | census 1: H2 pairs non-convertible by Lean theorems (families A expose, B applied expose, C `saw2F j b twinᵢ`, D candidate 1, E F-head peels, F mid-spine, G nested peels); the Python definitions of `c`, `T`, `F`, `saw2F`, `twinᵢ`, `C₀` → `q19.txt` |
| `gen2.py` | census 2, "native-NF peel": 29 NoHnf heads × all 28 pairs of distinct NFs ≤ 4 leaves → `q19n.txt` |
| `gen3.py` | census 3, "deep difference": `E x_n` vs `E y_n`, NFs differing at depth `n ≤ 6` → `q19d.txt` |
| `gen4.py` | census 4, "engine recurrence" (Theorem S′): `saw2E y (saw2St s₀ n)` vs `saw2E y (saw2St s₀ (n+p))` for 7 y (y read from Sawtooth2Y.lean doc comments, re-checked against the `def`) → `q19k.txt` |
| `gen5.py` | census 5, "hard inner": 6 NoHnf heads × {16 bump pairs, cand1, expose} → `q19i.txt` |
| `run.py` | census driver: `stage451_join.desc_gf_join_dovetail(t, u, R)` per row, JSONL, certificates re-checked (`run.py SET OUT R [W]`) |
| `kscan.py` | GF on the original pair at single rungs `(0, K)`, `K = 0..KMAX`, `stage450_gf.bounds_for(B)` caps; first separating `K` (`kscan.py SET OUT KMAX B W`) |
| `gfroot.py` | GF-root alone with a longer ladder, verdict and seconds per rung (diagnostics) |
| `anat.py` | anatomy of undecided rows: top split, G0 function-part automaton, `lift_rejected` |
| `smoke.py` | joiner smoke test on chosen `q19.txt` rows |
| `summ.py` | tallies of JSONL records by family / verdict / round |

| set file | rows | what |
|---|---|---|
| `q19.txt` | 282 | `gen.py`: families A–G |
| `q19n.txt` | 812 | `gen2.py`: N native-NF peels |
| `q19d.txt` | 60 | `gen3.py`: deep differences |
| `q19i.txt` | 108 | `gen5.py`: hard inner pairs |
| `q19k.txt` | 105 | `gen4.py`: engine recurrence, 7 y, `n ≤ 4`, `p ≤ 3` |
| `q19k_y29.txt` | 15 | the y29 block of `q19k.txt` (round-1 run and K scan) |
| `q19k1.txt` | 35 | the `p = 1` subset of `q19k.txt` (lefford round-2 run) |
| `k1.txt` | 1 | y29 `n = 0`, `p = 1` (single-row check) |
| `und6.txt`, `und23.txt` | 6, 23 | the 29 rows of `q19.txt` / `q19n.txt` undecided at round 1 (re-run with `max_round = 3`) |

| record | rows | what |
|---|---|---|
| `q19_r1.jsonl.gz`, `q19_r1.log` | 282 | `q19.txt` at round 1 (`run.py`); the log is the per-row summary |
| `q19n_r1.jsonl.gz` | 812 | `q19n.txt` at round 1 |
| `q19d_r3.jsonl` | 60 | `q19d.txt`, `max_round = 3` |
| `q19i_r1.jsonl` | 108 | `q19i.txt` at round 1 |
| `und6_r3.jsonl`, `und23_r3.jsonl` | 6, 23 | the 29 round-2 rows, `max_round = 3` (all separate at round 2) |
| `k1_r1.jsonl` | 1 | `k1.txt` at round 1 (undecided) |
| `q19k_y29_r1.log` | 12 | the y29 round-1 run (hit its 1,500 s guard on row 12, so no JSONL) |
| `q19k1_r2.log` | 3 | lefford round 2 on `q19k1.txt`, stopped after three rows (2 separated, `(2,2)` vs `(1,2)` undecided) |
| `q19k_kscan.log` | — | lefford `kscan.py` on the engine rows (first `K`, states), stopped at cut-off |

## The committed test sets (Tasks 1–2)

Format: `stage447_sep.read_set` (`t | u | label`, one `#` header line). Label: `family:params:lemma1+lemma2… [class]`;
a test checks that every named lemma exists in the Lean sources.

| file | rows | what | regenerate |
|---|---|---|---|
| `engine.txt` | 1,260 | engine-state pairs, 84 kernel y × `n = 0..4` × `p = 1..3`, `s₀ = (1,1)`; `saw2_no_recurrence(yR,yS) [kernel]`; contains `q19k_y29.txt` verbatim | `python3 stage452_sets.py write engine OUT` |
| `engine_ext.txt` | 1,512 | the same for `n = 5..10` (Task 2); with `engine.txt`, 2,772 rows, every `b ≤ 4` | `python3 stage452_sets.py write engine-ext OUT` |
| `regress.txt` | 1,262 | Q19's `q19` + `q19n` + `q19d` + `q19i`, same pairs and order; 85 [kernel], 1,177 [kernel+comp] | `python3 stage452_sets.py write regress OUT` |
| `ctrl_sample.txt` | 35 | Stage 451 convertible controls (joinedctrl `i % 10 == 0`, 15; ctrl `i % 20 == 0`, 20) | (sampled once; Task 1) |
| `lift_sample.txt` | 33 | Task 3 default-path sample: `E x` vs `E y`, `E` head-divergent, `x ≠ y` distinct `F(j, b)` | `python3 stage452_lift.py sample OUT_TXT OUT_REF` |

All regenerate byte-identically (tested).

## Fast-lane and K-census records (Tasks 1–2)

| file | rows | what | source |
|---|---|---|---|
| `fast_y29_r2.jsonl` | 15 | `desc_gf_join_fast_dovetail(t, u, 2)` on `engine.txt` rows 465–479 (y29): 15 separated at round 1 | `stage452_fast.py run … --join`; `stage452_fast.out` (2) |
| `fast_regress_r2.jsonl.gz` | 1,262 | the same on `regress.txt`: 1,262 separated at round 1 | `stage452_fast.out` (3) |
| `fast_ctrl_r1.jsonl` | 35 | `desc_gf_fast_dovetail(t, u, 1)` (no joiner) on `ctrl_sample.txt`: 0 separated, 23 convertible, 12 undecided | `stage452_fast.out` (4) |
| `kcensus_fast.jsonl.gz` | 3,894 | every lefford K-census record (2,772 final + 1,122 superseded budget stops), tagged by run (pilot, A, 1–5); fields `y n p a b verdict fast_round fast_K states min_open rounds checked run …` | `stage452_kcensus.py collect`; `table` gives `stage452_kcensus.out` exactly (tested) |
| `kcensus_desc.jsonl.gz` | 194 | local `desc` mode: `desc_gf` at rounds `1..fast_round − 1` (60 s guard per row); separated first on 0 rows | `stage452_kcensus.py run … desc …` |

    python3 stage452_kcensus.py table prototypes/stage452/kcensus_fast.jsonl.gz prototypes/stage452/kcensus_desc.jsonl.gz

## `lift_arg` with a GF function part: records (Task 3)

| file | rows | what |
|---|---|---|
| `lift_ref.jsonl.gz` | 33 | default-path reference on `lift_sample.txt` (`desc_g0`, `desc_gf` round 1, `desc_gf_fast_dovetail(R = 1)`), written by the pre-Task-3 code (8735971); the tests compare the default path to it byte for byte |
| `lift_q19_r1.jsonl` | 29 | `desc_gf_lift` at `bounds_for(1)` on the 29 Q19 round-2 rows: 29 separated, phase `G0L`, `LiftCert`s re-checked (`stage452_lift.py q19 OUT`) |
| `lift_q19_certs.jsonl.gz` | 29 | the 29 `LiftCert`s themselves (`stage452-desc-lift/1` JSON, with the row's `t`, `u`), regenerated by `stage452_lift.py certs OUT` (deterministic, byte-identical; gzip mtime 0); `python3 stage452_lift.py recheck-certs prototypes/stage452/lift_q19_certs.jsonl.gz` → accepted 29 / 29 (`stage452_fast.recheck`; tested) |
| `lift_census_r1.jsonl` | 25 | the same on 25 of the 28 census rows `undecided(fast_K, fast_caps)`: 0 newly decided (3 guard-stopped, no record) |
| `lift_anat_r1.jsonl` | 28 | the round-1 top split of all 28 rows (`stage452_lift.py anatomy OUT`): `E c` vs `F d`, `E ≠ F` and `c ≠ d` on 28 / 28 |

The `.out` text: `python3 stage452_lift.py report OUT Q19.jsonl CENSUS.jsonl... [NOTES.notes]`. The (N) notes come from a
hand-written `.notes` file that is not committed; the dated correction line in (N) (Stage 452 final review: "K ≥ 3",
not "K ≥ 4") was added to the `.out` directly.

## What the records do and do not contain (added at the Stage 452 final review, 2026-12-06)

Only `lift_q19_certs.jsonl.gz` (29 `LiftCert`s) and `lift_ref.jsonl.gz` (the 33-row default-path reference) store
certificates. Every other record here — the Q19 `*_r*.jsonl(.gz)` records, `fast_y29_r2.jsonl`,
`fast_regress_r2.jsonl.gz`, `fast_ctrl_r1.jsonl`, `kcensus_fast.jsonl.gz`, `kcensus_desc.jsonl.gz`,
`lift_q19_r1.jsonl`, `lift_census_r1.jsonl` — holds the verdict and a `checked` flag (the certificate passed
`stage447_sep.check` / `stage449_desc.recheck` / `stage452_fast.recheck` when the record was written), **not the
certificate or witness itself**. To re-audit those verdicts, re-run the row (the procedures are deterministic; the
commands are in the `.out` files and above).
