# Stage 449: DESC-G0, the canonical separator — a deterministic procedure, a census at scale, C36 (design)

Status: implemented (branch `descg0` on `main` f88fe82; probe 000924e, f2681f3; census 6a223fd, a609b7a; C36 registered as a conjecture with its counter-evidence — 772 undecided pairs not known convertible, 32 of them non-convertible G7 twin contexts; write-up notes §42). Written by the controller under the Stage 433 autonomy ruling and
the user's standing instructions ("always merge when done"). Source: N16 §3–§4 (`docs/rta97-n16-recon-2026-12-05.md`;
prototype `probes/prototypes/stage448/sep3.py`, `sep3n.py`). Figures are Python-only scratch.

## Intent and the why

C33′ (Stage 447) says every non-convertible pair of S-terms has reducts separated by some tree-automaton certificate;
it would make convertibility in CL(S) decidable. C34 is refuted (Stage 448), so certificates must over-approximate
classes. N16 found a *canonical* separator: descend through head normal forms by iterative deepening (shallowest INF
difference first) and run the total G0 completion at every node. On every census set it separated all non-convertible
pairs except one that reduces to a separated pair, and never a convertible control. N16 proposed **C36 (DESC-G0)**:
for every non-convertible pair there are `n` and a depth-`n` INF-prefix descent at whose nodes G0 separates. C36 ⇒ C33′
⇒ RTA #97 decidable, and C36 is about one fixed abstraction (subterms × origin), which is a more provable-looking
target than "some automaton exists". This stage makes the procedure exact and reproducible, runs it at scale on the
lefford server, and registers C36 with that evidence (or records the first failure).

## Goals

1. **The procedure** (`probes/stage449_desc.py` + `probes/test_stage449_desc.py`):
   - Deterministic DESC-G0: iterative deepening over INF-prefix depth `n = 1, 2, …`; at each depth, head-normalise
     both sides (head steps only), compare hnf arity (leaf L1), split at hnf layers into components, and at every node
     (hnf or head-divergent pair) run G0 (the Stage 447 completion, `stage447_sep`); nodes ordered canonically. The
     ALGORITHM has no wall-clock caps; the CLI takes explicit resource bounds (max depth, max head steps per node, max
     term size, max G0 states) and reports `undecided(bound)` when one is hit, never a timing-dependent verdict.
   - Certificates persisted as JSON (descent steps + leaf automaton), re-checkable by `stage447_sep.check` (the
     independent checker) via a `recheck` CLI.
   - Tests: candidate 1 separates; `F(1,4)` vs `F(0,4)` separates; ≥ 3 convertible controls never separate; a
     persisted certificate round-trips through `recheck`; a corrupted certificate is rejected; determinism (two runs
     give byte-identical certificates).
2. **The census** (on lefford via `poolguard.Pool`, ≤ 32 workers / 80 GB; nothing left running): the Stage 447 sets
   (re-run, deterministic now), `F(k, b)` vs `F(0, b)` for `b ≤ 10`, `k ≤ 32` (push the b = 8 frontier), the Stage 413
   12-leaf refuted pairs if they can be regenerated deterministically (else a documented sample), and a sample of G7's
   twin contexts. Output `probes/stage449_desc.out` (per set: separated / by which leaf kind / undecided at which
   bound; state counts; the frontier table) plus the certificates of every pair at the frontier, committed if small.
3. **Write-up**: register **C36 (DESC-G0)** with a precise statement (the procedure as defined in Goal 1, unbounded)
   if the census supports it, or record the counter-evidence; C36 ⇒ C33′ (paper: the procedure only emits checked
   certificates); the two lemma targets N16 isolated (H1 for hnf-vs-divergent leaves, H2 for divergent leaves: origin
   tracking modulo a finite quotient). Notes §42; STATUS; LAB_NOTEBOOK; prototypes README.

## Non-goals / anti-goals

- No Lean; no claim that C36 or C33′ is proved; RTA #97 stays open.
- Do not report a pair as unseparable on the basis of resource bounds — only `undecided(bound)`.

## Constraints

- Local runs single-process, memguarded; lefford runs via `poolguard.Pool` (`from poolguard import Pool`), ≤ 32
  workers, chunked, nothing left running; test file < 1.5 GB and < 60 s.

## What is left to the builder

The exact node ordering; the CLI; the census chunking and which 12-leaf data exist on lefford; the §42 prose.
