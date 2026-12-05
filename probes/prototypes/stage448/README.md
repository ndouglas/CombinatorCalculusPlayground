# Stage 448 prototypes (N16 scratch, untested, not run by the suite)

Verbatim copies of the N16 agent's scratch scripts of 2026-12-05 (`docs/rta97-n16-recon-2026-12-05.md`), kept as the
record of what was measured and how. Every number they produce is **Python-only scratch**; nothing here is
kernel-checked. The kernel-checked result of the stage is `SClass.c34_refuted` (`Universality/SClass.lean`), which
supersedes `c34.py`'s identity checks. Write-up: `docs/rta97-notes.md` §41, CONJECTURES Stage 448.

**Hard-coded paths.** `c34.py`, `mn.py`, `sep3.py` and `sep3n.py` insert
`/Users/nathan/Projects/CombinatorCalculusPlayground/probes` into `sys.path` (to import `stage447_sep`, i.e. the main
checkout, not this worktree); `classes.py`, `mn.py` and `peek.py` import `lock` by bare module name (`from lock import
gen` / `*`), so they must run from this folder; `classes.py` writes `classes_N<N>.json` into the current folder and
`mn.py` takes that file as its third argument; `sep3.py` / `sep3n.py` append JSONL to the path given as their second
argument and read either a `stage447_sep` set name (`refuted`, `cand`, `twins`, `ctrl`, `joinedctrl`, `fjb`, …) or a
`t | u | label` file path. N16 ran everything from its session scratchpad (`…/scratchpad/n16/`) under
`memguard.sh 3000 timeout 900` (peak 104 MB).

**Outputs.** The lockstep and class outputs (`lock_le9/10/11.jsonl`, `lock_12.jsonl`, `classes_N9.json`,
`classes_N10.json`, `sep3_*.jsonl` other than the two below) remain uncommitted (session scratchpad). The separator
results `sep3b_*.jsonl`, `sep3_fjbbig.jsonl`, `sep3_fjbb8.jsonl` and the two extra pair lists
(`fjb_big.txt`: `F(k, b)` vs `F(0, b)` for `k ∈ {9, 12, 16, 24}`, `b ∈ {0, 2, 4, 8}`; `fjb_b8.txt`: `k ∈ {9, 24}`,
`b = 8`) were first left in the
scratchpad and are now committed here (see the last section). The separator records keep verdicts and state counts,
not the certificates.

## The scripts

- `c34.py` — N16 §1.1, the ingredients of Theorem R checked on concrete terms: U1 (`j ≤ 8`, `b < 8`), U2 (`b < 8`), P
  (`n ≤ 8`, four `X`), W (four `X`), 3,000-step head runs of `c S F(j, b)` (spine never below 3 arguments), and the
  members: 14 left-path hnf layers of `F(0,0)` and their indices (`1, 1, 2, 2, 2, 3, …`). `python3 c34.py sep` also runs
  the Stage 447 ladder on bump pairs (crux pairs `T_a c S X` vs `T_{a+p} c S X`, and full members vs their bumps) and
  re-checks each certificate with `stage447_sep.check`.
- `lock.py` — N16 §2, the lockstep two-counter engine search. `python3 lock.py NLO NHI H CAP [PART NPARTS]`: every term
  with `NLO … NHI` leaves, head runs ≤ `H` steps with states ≤ `CAP` nodes, hnf components to depth 2; states
  abstracted to skeleton + heights (right towers, runs of equal spine arguments); recurrences with heights in
  arithmetic progression, full-state (`kp = 0`) and spine-prefix (`KPS`, env, default `0,3,4,5,6`). JSONL on stdout,
  per-size statistics on stderr. Also provides `gen(n)` (all S-terms with `n` leaves) to the other scripts.
- `classes.py` — N16 §1.2, the joinability partition. `python3 classes.py N SMAX M`: every term ≤ `N` leaves gets a
  bounded reduct BFS (reducts ≤ `SMAX` leaves, ≤ `M` per term); union-find on shared reducts (an under-approximation of
  convertibility); writes `classes_N<N>.json`.
- `mn.py` — N16 §1.2, Myhill–Nerode residual counts. `python3 mn.py N m [classes.json]`: distinct context-behaviour
  vectors over terms ≤ `m` leaves with one-hole contexts of `k = 0 … N − m` extra leaves, for WN (control), HN (head
  normalisation capped at 1,500 steps) and the largest non-WN class approximants from the JSON.
- `peek.py` — a debugging viewer for `lock.py`: `python3 peek.py NL WHICH H` prints the first `H` head steps (spine
  argument sizes and terms) of the `WHICH`-th head-divergent term with `NL` leaves.
- `sep3.py` — N16 §3, the sharper separator: iterative-deepening descent (head-normalise both sides; hnf arity clash →
  `stage447_sep.shape_cert`; else recurse into differing components, lifting with `stage447_sep.lift`; two
  head-divergent sides are split at a head-divergent function part and lifted through the application; depth schedule
  1, 2, 3, 4, 6, 8, 12, ≤ 40 nodes), first without, then with G0 (`stage447_sep.separate` at level 0, 5 s) at the nodes; caps 3,000
  head steps, terms ≤ 5,000 nodes. `python3 sep3.py SET[,SET…] OUT.jsonl [LIMIT]`; every certificate goes through
  `stage447_sep.check` (a failure prints `CHECK FAILURE` on stderr).
- `sep3n.py` — `sep3.py` with larger caps (terms ≤ 20,000 nodes, ≤ 400 descent nodes); used for the `b = 8` frontier
  (`fjb_b8.txt`), which still fails.

## Inputs and outputs committed by the controller (Stage 448)

`fjb_big.txt` and `fjb_b8.txt` (the `F(k, b)` vs `F(0, b)` inputs for k ≤ 24 and b = 8) and N16's result files under `out/` (`sep3b_*.jsonl`, `sep3_fjbbig.jsonl`, `sep3_fjbb8.jsonl`) are committed here so the measured figures can be re-tallied from the repo.
