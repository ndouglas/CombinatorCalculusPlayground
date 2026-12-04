# Stage 440 prototypes (scratch references, untested, not run by the suite)

Verbatim copies of the (A3) reconnaissance and (C3) spike scratch scripts of 2026-12-03/04 that produced the
context-tower results in `docs/rta97-a3-recon-2026-12-03.md` and `docs/rta97-c3-spike-2026-12-04.md`. They import
each other by file name (`sys.path` of their own directory) and the committed probes (`stage437_templates`,
`stage434_certs`); they were written against scratch paths and may need their `sys.path` lines adjusted to run.

- `a3_lib.py` — stack machine over a per-item hash-consed `Store`; tower-compressed rendering.
- `a3_abs2.py`, `a3_dup.py`, `a3_links.py` — the R / D (duplicating-context) abstractions and the window helpers.
- `a3_dt.py` — the context-tower extractor and the prototype closure checker (`a3_dt` semantics: plain context
  towers, independent heights, single-hole split; match before fuel as Lean's `runT`).
- `c3_lib.py`, `c3_fast.py`, `c3_rot.py` — the spike's helpers and the **rotation canonicalisation** that made the
  language close (`C^j[F[b']] = F[(G∘F)^j[b']]` when `C = F[G]`).
- `c3_dtconv.py` — parameter classes → one hole per (class, C, b) with explicit offset layers; the 690 / 735 run.
- `c3_audit.py` — the strict "no □ leak" matcher audit and the witness size statistics.
- `c3_yrun.py` — the y-level search with the prototype as the oracle fallback (168 / 183).

Stage 440 re-implements the extractor, the twin checker and the witness pipeline in `probes/stage440_ctx.py`,
aligned with the Lean checker `Universality/TemplatesCtx.lean`; these files are kept only as the record of what was
measured and how.
