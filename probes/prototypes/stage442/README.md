# Stage 442 prototypes (scratch references, untested, not run by the suite)

Verbatim copies of the (F6) strategic reconnaissance and (G7) C30 twin-search spike scratch scripts of 2026-12-04
that produced the results in `docs/rta97-f6-recon-2026-12-04.md` and `docs/rta97-g7-spike-2026-12-04.md`. They were
written against scratch paths and may need their `sys.path` lines adjusted to run.

- `f6_twins.py`, `f6_twinctx.py`, `f6_twinfollow.py` — the first twin census (≤ 12 leaves: exactly one pair, P1) and
  the first context sweep (≤ 6 leaves); `f6_nonround.py` — the non-round-property `y` classes.
- `g7_lib.py`, `g7_twins.py`, `g7_twinverify.py` — the twin census to 14 leaves with the derived rule `Y x → N[x]`
  (9 classes, all pairs, all `v`-headed common normal forms) and the non-normalising candidates.
- `g7_engines.py`, `g7_engines2.py`, `g7_engines2_long.py`, `g7_ctx.py`, `g7_held.py`, `g7_held2.py` — twins inside the
  known engines and in contexts ≤ 7 leaves: the directed exposure search, the Y-certificate, real-term verification.
- `g7_lawF.py`, `g7_lawF2.py`, `g7_lawF3.py` — the 2-leaf sawtooth exposure-depth law `b + 3 + [j = 0]`.
- `g7_tax.py`, `g7_summ.py`, `g7_hc.py`, `g7_dbgcert.py` — the exposure taxonomy (E0 / E1 / E2) and summaries.

Stage 442 formalises the twin pair P1 in `Universality/Twins.lean` and mirrors the facts in `probes/stage442_twins.py`;
these files are kept only as the record of what was measured and how. The rigidity lemma they support is recorded as
conjecture C32, not as a theorem.
