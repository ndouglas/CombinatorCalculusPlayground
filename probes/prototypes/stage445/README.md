# Stage 445 prototypes (scratch references, untested, not run by the suite)

Verbatim copies of the scratch scripts and inputs of three agents of 2026-12-04, kept as the record of what was
measured and how. Every number they print is **Python-only scratch** unless noted; nothing here is kernel-checked.
The Stage 445 Lean content is `Universality/Latent.lean`; the tested probe is `probes/stage445_latent.py`
(`test_stage445_latent.py`). Write-up: `docs/rta97-notes.md` §38, CONJECTURES Stage 445.

**Paths.** The J10 and K11 scripts were written against the session scratchpad and the main checkout: they hard-code
`sys.path.insert(0, '/Users/nathan/Projects/CombinatorCalculusPlayground/probes')` (for `stage444_deep`), a scratchpad
`SP = '/private/tmp/claude-502/…/scratchpad'` (`j10_lib.py`, `j10_list.py`) and `…/scratchpad/j10` or `…/k11`
(K11 scripts, the two `.sh` drivers). To rerun, edit those lines to point at `probes/`, this folder and `k11/`.
`j10_lib.terms_all()` reads the three Stage 444 data files (`h8_nohnf11.tsv`, `i9_rnd14.tsv`, `a3_terms.txt`), which
are NOT committed; regenerate as described in the header of `probes/stage444_deep.py` (`gen 11`, `i9_gen.py` seed 9),
or use `j10_terms.tsv` (below). Run one process at a time under `memguard` (J10/K11 peaked < 320 MB, one mistaken run
2.1 GB; see the reports).

## J10 — C32-deep reconnaissance (`docs/rta97-j10-recon-2026-12-04.md`)

Inputs (committed here):
- `j10_cap.tsv` — the 7,605 level-cap runs of the Stage 444 census (`set  tid  path`), made by `j10_list.py`.
- `j10_und.tsv` — the 1,815 runs still undecided at 40 levels (672 terms); the input of `stage445_latent.py`.
- `j10_terms.tsv` — `tid  term` for those 672 terms (normalised a3 names); `stage445_latent.py` reads it by default.
- `j10_hard.tsv` — the 66-term hard residue (one representative run per term).
- `h8_s4.tsv`, `rnd_s4.tsv` — the every-4th-term samples of the per-copy test (§C).

Scripts:
- `j10_lib.py` — the canonical peel path with level nodes and items recorded (`trace_nodes(term, path, levels)`;
  same semantics as `stage444_deep.deep_trace`); `terms_all()` loads the three Stage 444 sets.
- `j10_list.py` — writes `j10_cap.tsv` from the Stage 444 census outputs (`s444_*.jsonl`, scratch).
- `j10_run.py LIST START COUNT OUT LEVELS` — the 40-level re-run with per-run template analysis (§A); driver
  `j10_batch.sh FROM TO` (chunks of 200 under memguard). `j10_sum.py OUT.jsonl` summarises.
- `j10_tmpl.py` — anti-unification (lgg) of hash-consed nodes; fixed-period template tests. `j10_an2.py` — the
  grown-repeat test (variable period, towers `F^r` as hole contents). `j10_try.py TERM PATH L` — both on one run.
- `j10_live.py` — live vs latent unapplied copies (latent = 1st/2nd argument of an S-spine with ≥ 3 arguments).
- `j10_absorb.py LIST START COUNT OUT` — targeted absorption (leftmost-outermost latent contraction, ≤ 400).
- `j10_bfs.py LIST START COUNT OUT` — breadth-first search over the whole peel tree with the latent prune (§B;
  budget `NODES_MAX` = 120 at the top of the file).
- `j10_percopy.py KIND FILE START COUNT OUT` — per-copy operator counts at checkpoints of the level-1 run (§C);
  driver `j10_pcbatch.sh`; `j10_pcsum.py OUT.jsonl` summarises.
- `j10_1472.py`, `j10_1472sym.py` — Family 1 (h8 #1472, `LLRRR`): the exact template and its symbolic transition.
- `j10_6321.py NODES`, `j10_6321sym.py` — Family 2 (h8 #6321, `LR`): the template, a larger BFS, the symbolic epoch.
- `j10_show.py TERM PATH L` — print the canonical path of one run.

## `k11/` — #6321 and the twin census (`docs/rta97-k11-recon-2026-12-04.md`)

`k11_lib.py` (imports `j10_lib`, `j10_live`; the `G` / `M_k` decompiler `Abbr`) is shared by all.
- #6321 (general form of C32-deep): `k11_verify.py L` (the Family 2 template, hash-consed identity, to L levels),
  `k11_path.py L` (the canonical path, abbreviated), `k11_sig.py TERM PATH DEPTH NODES`, `k11_sig3.py WALKS DEPTH` (Invariant I check),
  `k11_walk.py TERM PATH WALKS DEPTH SEED [PLANT]` (random peel walks; outputs `walk6321.out`, `walkC1.out`,
  `walkT2.out`), `k11_walkshape.py WALKS DEPTH SEED`, `k11_tree.py TERM PATH DEPTH NODES [PLANT]` (whole-peel-tree BFS with the latent
  prune), `k11_cert.py` (bounded Y-certification with the latent rule), `k11_cert6321.py` (it + J10 absorption on
  the first 30 canonical nodes).
- Twin census: `k11_twcensus.py N START COUNT OUT` (every S-context with N leaves and an unapplied hole, filled with
  twin₁, canonical recursion), `k11_twcert.py IN OUT DEPTH`, `k11_twbfs.py IN START COUNT OUT DEPTH NODES`,
  `k11_twrest.py START COUNT OUT` (the three follow-up filters); `tw_unc.jsonl` = the 110 contexts left after
  certification depth 4. `k11_tw0.py` (twin planted at #6321 `LR`: E1 at level 1).
- Candidate 1: `k11_c1path.py CTX PATH L [BASE]` (the `Q_k` template), `k11_sig2.py CTX PATH WALKS DEPTH [BASE]`
  (Invariant J), `k11_twpath.py`, `k11_twabs.py CTX PATH L DEPTH`, `k11_yapp.py TERM PATH WALKS DEPTH`,
  `k11_join.py CTX PATH MODE …` (GK / beam joinability; its `main` runs on import — the 2.1 GB run),
  `k11_mono.py CTX PATH DEPTH CAP NSEQ L` (U never decreases).
- `k11_hard.py LEVELS START COUNT OUT` — two-tower classification of `j10_hard.tsv`.

## `v12/` — independent verification of candidate 1 (`docs/rta97-v12-verify-2026-12-04.md`)

Self-contained (no repo imports): `sk.py` (minimal S-term toolkit; defines `TW1`, `TW2`, `C[Y]`, `T1 = C[twin₁]`,
`T2 = C[twin₂]`), `sk2.py` (+ `twinN`, the derived rule δ).
- **The certificate.** `aut_K4.pkl` (loaded by the checker) and `aut_K4.txt` (the same automaton, human-readable):
  83 states, 372 transitions, one leaf rule `S → q0`, `t₁ ↦ q1`, `t₂ ↦ q2`.
- **`check.py AUT.pkl`** — the independent checker (states opaque): acceptance, compatibility of every
  `@(@(@(q0,qx),qy),qz)` configuration (closure of each L(q) under S-steps at any position), and disjointness of
  L(q1), L(q2) by product reachability. **Rerun** from this folder:

      cd probes/prototypes/stage445/v12 && python3 -B check.py aut_K4.pkl

  Expected output (0.04 s, 16 MB): `states 83 transitions 372` / `t1 -> q1, t2 -> q2: ok` /
  `S-configurations 613 incompatible 0` / `common-term pairs 99 L(q1) ∩ L(q2) nonempty: False`.
  Note: `python3 -I check.py …` does NOT work — `-I` drops the script's directory from `sys.path`, so
  `from sk import …` fails. `-B` only avoids writing `__pycache__`. The pickle is trusted repo content (`pickle.load`
  executes code from a crafted file; load only this committed one).
- `compl.py K [MAXST]` — the generator (tree-automata completion, depth-K truncation; `PAIR='a|b'` env for other
  pairs, `OUT` env for the file name). `complY.py K` — the {S, Y} completion with δ (every δ-reduct of `C[Y]` has an
  unapplied Y; checker not independent). `sanity.py` — random reducts and transition-deletion controls.
- Refutation attempts: `headrun.py` (head runs), `joinsearch.py` (common-reduct searches), `bf.py MODE SIZECAP NODES`
  (best-first minimum unapplied-Y count), `small.py` (all reducts to a depth).
- INF: `inf.py D` (binary-depth INF prefixes, empirical permanence criterion), `inf2.py D W LEVEL` (item-level /
  width prefixes; `D` is read by the imported `inf`), `sink.py` (where the copies go), `items.py` (item abbreviations).
