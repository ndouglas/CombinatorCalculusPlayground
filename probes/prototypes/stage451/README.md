# Stage 451: P18 scripts and witnesses, joiner records, and the lazy-comparison audit records

Three groups of files. The first is the P18 reconnaissance scratch (`docs/rta97-p18-recon-2026-12-05.md`), committed
as-is. The second is the records of the Stage 451 joiner census (`probes/stage451_join.out`). The third, `audit/`, is
the compacted records of the lazy-comparison audit (`probes/stage451_audit.out`). The procedures are
`probes/stage451_join.py` (tested by `probes/test_stage451_join.py`) and `probes/stage451_audit.py` (tested by
`probes/test_stage451_audit.py`); the corrected comparison is `stage413_lazy.lazy_compare_shared`. Every figure is
**Python-only scratch**: joins are common reducts replayed by `stage447_sep.replay` on the original pair, separations
are certificates re-checked by `stage449_desc.recheck` / `stage447_sep.check`, not by Lean. Write-up:
`docs/rta97-notes.md` §44, CONJECTURES Stage 451.

Run every command from `probes/`.

## P18 scripts (scratch, not tested, not maintained)

Kept for provenance; `probes/stage451_join.py` supersedes the joiner and witness scripts, and
`stage413_lazy.lazy_compare_shared` supersedes `lazyfix.py`. Most add
`/Users/nathan/Projects/CombinatorCalculusPlayground/probes` to `sys.path`, and several open `pairs17.txt` or the
witness files by a relative path, so run them from this directory.

| file | what |
|---|---|
| `base.py` | hash-consed S-terms (ints; `app`, `fun`, `arg`, `size`, `head_step`, `spine`), `parse` / `show` via `stage447_sep` |
| `look.py` | the 8 terms of the 17 pairs: each `S (S Z)`, spine lengths of `Z`'s head run |
| `bt.py`, `cmp.py` | Böhm-like trees to a depth; lockstep comparison of two trees down to the frontier node pairs |
| `subst.py` | rewrites `W1 = S S (S S) S` and `W2 = S S S S S` to `W3 = S S (S S S)` and re-compares (17 × 6 / 6 frontier pairs equal) |
| `diag.py` | walks a pair after the twin rewrite and lists where nf / hnf differ (diagnosis of the 10 twin rows) |
| `witness.py` | hand-built common-reduct witnesses for the 17 in `stage447_sep`'s representation (head steps, hnf recursion, the `W` rewriting) |
| `join.py` | P18's lockstep joiner: LO nf of small subterms, hnf recursion, head-offset alignment on no-hnf nodes |
| `twinlib.py`, `twinjoin.py` | the twin rule `τᵢ a ⟶* twinN(a)` (`twin₁_app` / `twin₂_app`) along variable-generic LO paths; library and a driver on chosen rows |
| `genlib.py` | the generic applied-normal-form rule: a small NF `f` with `f V` normalising to `n(V)` is rewritten `f a ⟶* n(a)` |
| `witness_all.py`, `witness_gen.py` | turn `join.py`'s True verdicts into explicit step lists, replayed on the original pair (with the twin rule / with the generic rule) |
| `verify.py` | independent replay of the 386 residue witnesses (`witness_resid.json` + `witness_twin.json`; gunzip the first) against `prototypes/stage450/undecided_open.txt` (386 / 386) |
| `lazy413.py` | Stage 413's comparison traced on the 17: the first difference and the permanent-item counts there at horizons 120 / 160 / 240 / 400 (P18's table); a parser for Stage 412 term strings |
| `lazyfix.py` | the corrected comparison (L-nodes compared on their common item prefix only); `agree` to 600 on the 17 |
| `lazyaudit.py` | the corrected comparison on all `inf-differs` rows of `prototypes/stage449/refuted12.txt` (1,401 differ, 17 agree) |

| data file | what |
|---|---|
| `pairs17.txt` | the 17 refuted12 pairs (`t | u`) |
| `witness17.json` | `witness.py`'s witnesses for the 17 (`t`, `u`, `steps_t`, `steps_u`, `common`, `joined`); all 8 terms reach one 1,675-leaf term |
| `witness_resid.json.gz` | `witness_all.py` (plain joiner) witnesses, 376 residue rows |
| `witness_twin.json` | twin-rule witnesses for the other 10 residue rows (rows 103, 168, 174, 180, 192, 229, 279, 285, 304, 366) |
| `witness_gen.json` | generic-rule witnesses, 384 residue rows (the generic rule alone) |
| `resid_join.out`, `witness_resid.out`, `witness_gen.out` | per-row logs of the joiner and the two witness runs (`REPLAYED-COMMON-REDUCT steps_t steps_u leaves`), with memguard peaks |

## Joiner census records (Stage 451, Task 1)

| file | rows / size | what | generator |
|---|---|---|---|
| `join_resid.jsonl.gz` | 386, 1.0 MB | the `stage451_join` witnesses for all 386 Stage 450 residue rows (plain 376, generic 10), bound to their rows | `python3 stage451_join.py census prototypes/stage450/undecided_open.txt OUT` |
| `join_controls.jsonl.gz` | 34,665 | compact joiner records `{set, i, label, joined, rule, why}` (no witnesses): ctrl 388, joinedctrl 150, twins 147, ctx7 19,937, refuted12 14,043 | `python3 stage451_join.py compact ...` (commands in `stage451_join.out` (5)) |
| `v450_verdicts.tsv.gz` | 34,726 | Stage 450's verdicts for the same rows (set, i, verdict, lefford source, source row, label) plus 61 `separated-r2` refuted12 rows | extracted read-only from lefford `~/ccp/s450/out/` (sha256s in `stage451_join.out` (5)) |

Re-check the residue witnesses (386 / 386 accepted, ≈ 1.3 s), and re-derive the control cross-tabulation (0 joined
separated pairs, 0 undecided controls not joined, 30,966 separated):

    python3 stage451_join.py recheck prototypes/stage451/join_resid.jsonl.gz
    python3 stage451_join.py crosstab prototypes/stage451/join_controls.jsonl.gz prototypes/stage451/v450_verdicts.tsv.gz

## `audit/`: lazy-comparison audit records (Stage 451, Task 2)

Compacted by `stage451_audit.py compact`, which **drops the item strings**: the `cert` runs cannot be replayed from
these files alone (rerun the `screen` / `cand416` command first; commands in `stage451_audit.out` C). The `.out`
section D is regenerated from these files by `python3 stage451_audit.py table`.

| file | rows | what |
|---|---|---|
| `buckets413.jsonl.gz` | 14,043 | old vs corrected comparison on every row of `prototypes/stage449/refuted12.txt` (`unaffected` / `artefact-still-differs` / `artefact-agrees`) |
| `screen_deep.jsonl.gz` | 7,501 | screen of the `stage422_deep_16.out` SEPARATED pairs (rows ≤ 16) |
| `screen_period1.jsonl.gz` | 7,994 | screen of the `stage423_period1_16.out` pairs |
| `screen_budget.jsonl.gz` | 6,174 | screen of the `stage425_budget_16.out` terms (13,915 pairs) |
| `cand416_12.jsonl.gz` | 720 | the Stage 416 lazy-periodic check recomputed ≤ 12 (`cand416 12 24`): terms, candidates `(s, p)`, screen per pair |
| `cert_cand416_11.jsonl.gz`, `cert_cand416_11_r2.jsonl.gz` | 207, 126 | joiner + DESC-GF on the candidate separating pairs ≤ 11, round 1 and round 2 |
| `cert_deep12.jsonl.gz`, `cert_deep12_r2.jsonl.gz` | 25, 24 | the same on the Stage 422 deep pairs of rows ≤ 12, rounds 1 and 2 |
| `cert_deep_sample.jsonl.gz` | 21 | the same on a 1-in-375 sample of the deep pairs (round 1) |
| `cert_period1.jsonl.gz` | 7,994 | certificates on the period-1 pairs (all separated) |
| `cert_budget.jsonl.gz` | 13,915 | certificates on the budget-closer pairs (13,911 separated, 3 undecided, 1 timeout) |
| `descent414.log` | — | Stage 414 scheme 2 re-run with `lazy_compare_shared` as the membership test: 0 / 501 |
| `engine2.log` | — | the 16 Stage 433 reading-sanity pairs under both comparisons: all unaffected |

The `cert` runs used a wall-clock guard (`AUDIT_CERT_SEC`): a `timeout` is never a verdict, and the guard can only
lower the separated counts. Every `separated` is a re-checked certificate.

## Not committed

- Raw lefford outputs of the audit (with item strings) are in `~/ccp/s451/` on lefford; Stage 450's per-row records
  in `~/ccp/s450/out/`.
- `ctx7.txt`: regenerated by `python3 stage449_census.py gen-ctx CTX7` (sha256 as in `stage451_join.out` (5)).
- The 13-leaf Stage 413 census pair list was never committed; the audit marks the claims resting on it UNVERIFIED.
