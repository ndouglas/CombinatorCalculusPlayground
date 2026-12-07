# Stage 458: exact antichain reach closure — design (2026-12-07)

Source: `docs/rta97-r25-recon-2026-12-07.md` (R25). Autonomous goal stage; rulings are the controller's.

## Intent

The reach closure (`_Completion.common_pairs`) is the bottleneck on dense engine automata. R25 observed that reach is the
union of runs(t) × runs(t) over all terms t, and run-sets are closed under a monotone product; so it suffices to explore
the maximal reachable run-sets (an antichain). On y00 (4,2) under the hub-splitting tag this decided in 61 s what the
bitset closure could not in 1,200 s, matching `common_pairs_ref` exactly on 4 real and 400 random automata.

## Goals

1. Add an exact antichain-based closure to `probes/stage447_sep.py` (`common_pairs_antichain(sv)` and an early-exit
   variant returning a witness term on hit), selectable; defaults unchanged. Differential tests against
   `common_pairs_ref` / `common_pairs` on ≥ 50 real automata (period, GF, value completions) and ≥ 400 random ones; the
   early-exit hit iff target ∈ reach; on hit the witness term's runs (`_ck_runs`) contain both target states.
   Certificates built from the antichain closure must pass `check` (equal sets ⇒ equal certs; test it).
2. Wire it as an option in `stage453_period.period_separate` (e.g. `closure='antichain'`), default unchanged; test.
3. Write-up: notes §51 (R25 result: y00 merged under the hub tag, mod 2 and mod 3; the [paper] reading that bottom-up
   value levers cannot carry j below the slot; the antichain closure), LAB_NOTEBOOK, STATUS, README.

## Non-goals

No census; no new abstraction (the redex-class naming lever is the next recon).

## Constraints

Every `separated` carries a cert accepted by `stage447_sep.check` on the exact pair; defaults and existing outputs
unchanged; local single heavy job under memguard; each test < 1.5 GB, < 60 s; commit explicit paths only, no
`__pycache__`, no `.pkl`.
