# Stage 447: regular separability — C33 registered, the generic separator as a tested probe (design)

Status: implemented (branch `separate` on `main` 1ff3175; probe + census c8170ca; C33/C33′ registered as conjectures; write-up notes §40). Written by the controller under the Stage 433 autonomy ruling and
the user's standing instructions ("always merge when done"). Sources: the L14 reconnaissance
(`docs/rta97-l14-recon-2026-12-04.md`, scripts under `probes/prototypes/stage447/l14/`) and the M15 adversarial pass
(`docs/rta97-m15-adversary-2026-12-05.md`, scripts under `probes/prototypes/stage447/m15/`). Every figure is Python-only
scratch; there is no new Lean in this stage.

## Intent and the why

Stage 446 refuted C30 (modulo a paper link), killing the route "RTA #97 = C30 + W3". Its non-convertibility half was a
tree-automaton certificate (`TreeAut.lean`, `not_joinable_of_cert`). L14 asked whether such certificates always exist:

- **C33**: every non-convertible pair of S-terms is *regularly separable* (some automaton in the `TreeAut` format
  separates them). **C33′** (weaker, enough): some reducts of the two terms are regularly separable.
- If C33′ holds, convertibility in CL(S) is decidable: search for a common reduct in parallel with a search over
  reducts and certificates. (Paper, L14 §A: a certificate exists iff the two terms lie in disjoint reduction-closed
  regular languages.)

L14 measured a generic completion separator ("G0") that separates every known non-convertible test pair (directly or
after a few reduction steps) and no convertible control. M15 tried to refute C33 and found no counterexample, showed on
paper why pure S resists the {S,C}-style equality tester (pure-S reduction never shrinks a term, so a normal form's
class is finite and any pair with a normalising member is separable), and found one family `F(j, b)` that resists the
direct separators but falls to C33′ for gaps ≤ 5.

This stage records all of this durably: the conjectures registered, the separator as a committed, tested probe with an
independent checker, and the census re-run from committed inputs.

## Goals

1. **The separator probe** (`probes/stage447_sep.py` + `probes/test_stage447_sep.py`): G0 completion (from
   `probes/prototypes/stage447/l14/gsep.py` / `sep.py`) with a bounded state budget; an INDEPENDENT checker
   (closure of every state language under S-steps at any position, disjointness via the closed pair set — the same
   conditions as `TreeAut.lean`'s `closedS`/`reachClosed`, implemented separately from the completion code); the
   C33′ ladder (try the pair, then leftmost-outermost reducts up to k steps on each side, then the head-normal-form
   lifting of M15 §F); a CLI census over committed input lists. Tests: candidate 1 separates (state count reported);
   a convertible pair is never separated (several controls); the checker rejects a corrupted certificate (mutation
   test); a Stage 413 refuted pair separates after the ladder.
2. **The census** (`probes/stage447_sep.out`), chunked and memguarded: the 318 Stage 413 refuted pairs, the sawtooth
   twin-separation pairs, the 110 twin contexts, and the convertible controls (inputs committed under
   `probes/prototypes/stage447/l14/` or regenerated deterministically by a committed script). Reproduce L14's figures
   or explain each difference. Include the resistant family `F(j, b)` (gaps 1–8, b ≤ 4) with the ladder's outcome.
3. **Write-up.** CONJECTURES: register **C33** and **C33′** (statements; the decidability consequence and its paper
   argument; evidence labelled scratch; M15's paper facts: separability ⇔ a finite-index congruence separating the
   reduction closures; normalising members are always separable; what a counterexample must be — a divergent engine
   comparing two growing numerals; the open `F(j, b)` gaps ≥ 6). Notes §40; STATUS; LAB_NOTEBOOK; the two reports
   committed; a prototypes README.

## Non-goals / anti-goals

- No Lean in this stage; no claim that C33 is proved; RTA #97 stays open.
- No change to existing modules.

## Constraints

- Probes single-process, memguarded (`memguard.sh 3000 timeout 900`), chunked; new test file < 1.5 GB alone and fast
  (< 60 s); caps on automaton states and configurations.
- Committed earlier artefacts unchanged except forward pointers.

## What is left to the builder

The probe's module structure; the ladder's bounds; the census chunking; the §40 prose.
