# Stage 454: fast completion + two-lane engine census — design (2026-12-06)

Source: `docs/rta97-r21-recon-2026-12-06.md` (R21). Autonomous goal stage; rulings are the controller's.

## Intent

R21 showed the 33 y with no Stage 453 separation are stopped by cost, not structure: `_Completion.run` scans whole
predecessor sets (y00 (4,2): 102 s → 2.2 s indexed), then `common_pairs` (reach) and `check`'s reachClosed
(O(|reach|·outdeg²)) dominate. 23 of the 33 already have rows separated by Stage 452's (0,K) lane. Stage 454
makes the machinery fast without changing any verdict's meaning, then re-runs the open engine rows with both lanes.

## Goals

1. **Speed fixes in `probes/stage447_sep.py`, semantics-preserving.**
   - Indexed predecessor map in `_Completion.run` (same automaton: identical states/transitions/reach on ≥ 50 rows).
   - Faster `common_pairs` (bitset or worklist-indexed), optional early exit when only "is (q1,q2) in reach" is asked.
   - Indexed reachClosed in `check`.
   - The pre-454 implementations are kept as `*_ref` functions; differential tests assert equality (automaton,
     reach, and `check` verdict) on ≥ 50 accepted certificates from Stages 447–453 records and on tampered certs.
     All existing tests stay green unchanged.
2. **Two-lane census (lefford).** On every engine row not separated by Stage 452 or 453 (the 812 "neither" rows +
   anything else open): first the Stage 452 (0,K) lane (`stage452_fast`) on the rows of y it already reaches, then the
   period rung with the fixes — (4,2) then (5,2) at a 900 s guard on sparse/medium y; one (5,2) pass at 600 s on
   dense/explosion y (R21 §1 classes). Every separation `check`ed. Report the union with 452 and 453: rows and y
   decided by each lane, still-open rows listed, y separated by neither lane.
3. **Write-up.** notes §47, CONJECTURES (no new conjecture unless supported), STATUS, LAB_NOTEBOOK,
   `probes/prototypes/stage454/README.md`.

## Non-goals

- The y-aware abstraction for the 11 neither-lane y (R21 §4.5) — next recon.
- Any change to DESC-GF, C36-GF, or certificate format.

## Constraints

- Every `separated` carries a certificate accepted by `stage447_sep.check` (the fast one, proven equal to `check_ref`
  by the differential tests) on the exact pair.
- Local single heavy job, memguard; tests < 1.5 GB, < 60 s each. Lefford `~/ccp/s454/`, ≤ 32 workers via
  `poolguard.Pool`, `setsid nohup sh run.sh`, kill by PID, nothing left running; waiter loops must not match
  themselves.
- Commit explicit paths only; no `__pycache__`.
