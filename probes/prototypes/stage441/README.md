# Stage 441 prototypes (scratch references, untested, not run by the suite)

Verbatim copies of the (D4) reconnaissance and (E5) spike scratch scripts of 2026-12-04 that produced the
engine-stream-type results in `docs/rta97-d4-recon-2026-12-04.md` and `docs/rta97-e5-spike-2026-12-04.md`. They were
written against scratch paths and may need their `sys.path` lines adjusted to run.

- `d4_lib.py`, `d4_inv.py` — the depth-k engine-stream type invariant (`typeSep`): type streams of `W(0, y, Z)`
  against `W(1, y, Z')` with the engine atoms unfolded by the round and the W-atoms by `saw2W_succ`/`saw2W_zero`,
  positions compared as sets of alternatives. `d4_ctrl.py`, `d4_ctrl2.py` — its controls.
- `e5_enum.py`, `e5_census.py`, `e5_census_summary.txt` — the census of the invariant over all 33,101 round-property
  `y` (≤ 12 leaves): 32,903 separated at depth ≤ 4; 100 % combined with the existing routes.
- `e5_exact.py` — an independent model of the Lean unfolding lemmas with concrete engine indices; `e5_attack.py`,
  `e5_mutant.py` — the adversarial search over joinable pairs (0 wrong separations in 95,000+ checks; three broken
  variants caught).
- `e5_deriv.py`, `e5_deriv.out` — the separating derivations for the 15 `y` that no other route reaches.

Stage 441 implements the spike's recommended form — the separating path as a certificate checked by
`checkCertE` (engine unfolding as a rule of the certificate language over an extensible admissible valuation) in
`probes/stage441_unfold.py` and `Universality/Certificates.lean`; these files are kept only as the record of what
was measured and how.
