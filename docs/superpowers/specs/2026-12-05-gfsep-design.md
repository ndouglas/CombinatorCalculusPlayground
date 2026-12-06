# Stage 450: GF, the exposure-tracking separator — DESC-GF and a refined C36 (design)

Status: implemented (branch `gfsep` on `main` f2fb47a; probe 3f8c073, e428b73; census 7083983, 934bba0; C36-GF registered as a conjecture, C36 superseded (not refuted), C37 registered; residue 772 → 386, all H2; write-up notes §43). Written by the controller under the Stage 433 autonomy ruling and the
user's standing instructions ("always merge when done"). Source: the O17 reconnaissance
(`docs/rta97-o17-recon-2026-12-05.md`, "The abstraction, stated precisely (GF)"; scripts under
`probes/prototypes/stage450/`). Figures are Python-only scratch.

## Intent and the why

Stage 449 registered C36 (DESC-G0 separates every non-convertible pair) with 772 undecided pairs against it, the
sharpest being 32 twin contexts known to be non-convertible: their head normalisation blows up, and G0 needs concrete
reducts. O17 found GF: the Stage 447 origin naming `G_h` extended with a bottom-up record of which *watched* normal
forms occur unapplied, plus exact tags on their subterms. Run on the ORIGINAL pair (no head normalisation), GF separates
all 32 (35–107 states), all 10,891 G7-exposed contexts, 316 of the 368 Stage 413 residue pairs, and no convertible
control (0 / 2,802). With empty watch sets GF is exactly `G_h`, so using GF at DESC's nodes can only add separations
(paper). GF is weak on counter families, where DESC-G0 is strong; the two are complementary. The remaining open piece is
O17's H1 case: one side reaches an hnf, the other's head normalisation blows up.

## Goals

1. **GF and DESC-GF** (`probes/stage450_gf.py` + tests): GF as O17 defines it (watch rule stated in the module header),
   with DETERMINISTIC caps only (states, transitions, configurations — no wall clock; O17 used a 10 s clock); a
   combined procedure `desc_gf` = Stage 449's DESC (`probes/stage449_desc.py`) with GF tried at the root on the original
   pair and at every node alongside G0, and its dovetailed form `desc_gf_dovetail` with monotone bounds. Every
   `separated` verdict re-checked by `stage447_sep.check` on the original pair; certificates as JSON (reuse
   Stage 449's format). Tests: the 32 INF-different twin contexts separate (`probes/prototypes/stage449/undecided_open.txt`
   rows tagged `g7=exposed`); candidate 1 separates; convertible controls never separate; determinism; GF with empty
   watch set equals `G_h` on a few pairs.
2. **The census** (lefford, `poolguard.Pool`, ≤ 32 workers): re-run the Stage 449 residue (all 772) and the full
   Stage 449 sets with `desc_gf_dovetail`; report what remains undecided, by kind (H1: hnf vs blow-up; H2: both
   blow up), and confirm 0 false separations on all controls. Commit small inputs/outputs; recheck every certificate.
3. **Write-up**: register **C36-GF** (refines C36: `desc_gf_dovetail` halts with `separated` on every non-convertible
   pair; ⇒ C33′, paper) and **C37** (on twin contexts, GF separates iff the INFs differ — O17: 0 counterexamples in
   12,705 decided contexts; conjectural); record C36 (DESC-G0) as superseded by C36-GF (the 32 are no longer
   counter-evidence to the refined form); notes §43; STATUS; LAB_NOTEBOOK; the O17 report committed; prototypes README.

## Non-goals / anti-goals

- No Lean in this stage (the smaller Lean certificate for candidate 1 is a separate queue item). No claim that C36-GF,
  C33′ or RTA #97 is proved.

## Constraints

- Verdicts never depend on wall-clock time; bounds explicit; undecided(bound) only.
- Local: single process, memguarded; tests < 1.5 GB, < 60 s. Lefford: ≤ 32 workers, `setsid nohup sh run.sh`, kill by
  PID, nothing left running. Commit explicit paths only (never `git add -A probes` — it sweeps `__pycache__`).

## What is left to the builder

The GF data structures; how GF and G0 are interleaved at a node; the bound schedule; the §43 prose.
