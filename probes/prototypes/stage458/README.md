# Stage 458: R25 scratch, the antichain closure recon

Only this README is committed in this directory; the R25 scratch scripts and logs here are untracked. The R25 recon
report itself is committed as `docs/rta97-r25-recon-2026-12-07.md`. The committed code is `probes/stage447_sep.py`
(`antichain_closure`), `probes/stage453_period.py` (`closure='antichain'`) and `probes/test_stage458_antichain.py`.
Figures are Python-only; separations are certificates re-checked by `stage447_sep.check`; non-convertibility of every
row is Theorem S' (Lean). Write-up: `docs/rta97-notes.md` section 51.

| file | what |
|---|---|
| `dump.py` | build a zabs completion (hs lever from stage457) and pickle D, sv, q1, q2, V, t, u (no closure) |
| `anti.py` | the prototype antichain closure (the committed method supersedes it); `target` = early exit |
| `verify.py` | antichain reach vs `common_pairs_ref`; rebuild the hit term and recompute runs with `_ck_runs` |
| `rtest.py` | 400 random automata: antichain reach == `common_pairs_ref` |
| `cert.py` | full antichain closure -> `stage447_sep.Cert` -> `check` |
| `split.py`, `peek.py` | paired run of a merge witness (off-diagonal skeleton, split points); print states / subterms |
| `split2.txt`, `split3.txt`, `y00_anti.log`, `y00_hs3.log`, `r.jsonl` | analyses (am = 2 / 3), closure logs, records |
| `*.pkl` | pickled automata and witnesses (never committed) |
