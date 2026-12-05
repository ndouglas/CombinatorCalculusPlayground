# Stage 446 prototypes (W13 scratch, untested, not run by the suite)

Verbatim copies of the W13 agent's scratch scripts of 2026-12-04 (`docs/rta97-w13-design-2026-12-04.md`), kept as the
record of what was measured and how. Every number they print is **Python-only scratch**; nothing here is
kernel-checked. The Lean content they informed is `Universality/InfAgree.lean` and `Universality/TwinInf.lean`
(`good_infAgree`, `twin_ctx_infAgree`, `c30_counterexample`); write-up: `docs/rta97-notes.md` §39, CONJECTURES Stage
446. The automaton generator for `Universality/TreeAut.lean` is NOT here: it is `probes/stage446_autgen.py`.

**How to run.** The scripts import each other by bare module name (`from tk import *`, `from grammar import *`), so run
them from this folder: `cd probes/prototypes/stage446 && python3 -B <script> <args>`. No hard-coded paths. Single
process; W13 ran each under `memguard.sh 3000 timeout ≤900` and peaked at 476 MB. The terms are hash-consed tuples
(`tk.A`); long runs grow the table, so keep budgets modest.

Marked world: `'Y'` is the twin hole, δ is `Y a → twinN a`; blocks `T = S (S S)`, `B = S (S (S Y))`, `Q₀ = S B T`,
`Q_{j+1} = T Q_j`; the root `C[Y] = S S S B T`.

## Library modules

- `tk.py` — toolkit: hash-consed marked terms over `S`, `Y` (`A`, `parse`, `spine`, `head_step` with δ, `size`,
  `subst`, `Abbr` for the blocks and their abbreviated printing); the twin strings `TW1s`, `TW2s` and the root `CYs`.
- `grammar.py` — the `Good` grammar (`QH`, `GQ`, `TF`, `YA`, `YF`, `Good`) with blocks as atoms, and the 10-case peel
  (`peel(D)` returns case, chain length, reduct, kind `hnf` / `split` / `J`, children), written to mirror the Lean
  design; `Pform` (the W13 §b P-form of a split head, marked). The filled-world `P_f` is defined locally in
  `check_rand.py` and `check_reach_cyc.py`.
- `peel.py` — an earlier syntactic peel (blocks recognised as atoms); `python3 -B peel.py DEPTH BUDGET` runs it.
  Superseded by `grammar.py`.

## Checks (what each verifies)

- `check_reach.py BUDGET` — (A) BFS over the peel tree from the root (the root reaches `Y (Q₀ Q₁) (Q₁ (Q₀ Q₁))` in 5
  head steps, asserted): every node is `Good`; each case's chain equals the real δ-head steps; each hnf / split result
  matches the literal term; every split head is in P-form; every child is `Good`. Prints node count, max depth, `bad`
  and the case counts. W13: `BUDGET = 100000`, 0 failures. Quick check: `python3 -B check_reach.py 3000` (bad 0).
- `check_reach_cyc.py N CYC` — the fill-world head cycle (both twins) on the split heads of the first `N` reachable
  peel nodes: the spine stays ≥ 3 and the P-states recur `CYC` times; prints the max gap between P-hits per twin.
  W13: 1,368 split heads × 25 P-hits, 0 failures (gaps ≤ 11 for twin₁, ≤ 9 for twin₂). Quick: `… 300 5`.
- `check_rand.py N CYC SEED QR CEVERY` — (B) `N` random `Good` terms (Q indices up to `QR`, random arities, random J
  leaves including applied `Y`s): generator output is `Good`, chains real, split heads in P-form, children `Good`;
  (C) every `CEVERY`-th split head also gets the fill-world cycle check with `CYC` P-hits. W13: 6,000 + 4,000
  samples, Q ≤ 500, 0 failures, all ten cases exercised (the restriction "GQ c" in `TF` was added after this check
  found 20 failures without it). Quick: `python3 -B check_rand.py 300 5 1 60 10` (bad 0).
- `jleaf.py` — the J (no-peel) leaves reached in the first 100,000 peel nodes: only `S S` (no hole), so this proof would also go
  through with a literal-equality base in place of `InfAgree`'s `Joinable` base (W13 §d). Slow at the full budget.
- `peel_dbg.py` — prints a few nodes of selected peel kinds from the old `peel.py` (debugging aid).

## Explorers (empirical INF trees; no pass/fail)

- `explore.py H DEPTH BUDGET`, `explore2.py H DEPTH BUDGET` — the empirical INF tree of `C[Y]` in the δ world (head
  runs of ≤ `H` steps per item node, to tree depth `DEPTH`, ≤ `BUDGET` nodes); `explore2.py` derives spine nodes from
  one run per item. W13 used them to see that the node shapes keep multiplying (about 45 shapes at 199 nodes, depth 12,
  after normalising Q indices), so no finite template set exists — the reason for the grammar.
