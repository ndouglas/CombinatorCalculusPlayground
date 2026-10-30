# CombinatorCalculusPlayground

Attempting to kill five or six birds with one stone:
- learn and practice Lean
- deepen intuitions about computability
- determine whether S combinator is universal
- dispel a little ennui
- appear intelligent

## Where to look

**[STATUS.md](STATUS.md) — what is actually settled**, organised by the four
goals of the design spec. Start there; the two files below are chronological and
long.

- [CONJECTURES.md](CONJECTURES.md) — the ledger. Every claim with a status
  (`open` / `probed` / `weakened` / `external` / `proved` / `refuted`), plus a
  materiality and a prior-art line.
- [LAB_NOTEBOOK.md](LAB_NOTEBOOK.md) — the working notebook, one entry per
  session: what was attempted, what Lean resisted, what the estimates got wrong.
  A first-class deliverable per the spec, not a diary.
- [docs/superpowers/specs/](docs/superpowers/specs/) — the design spec, which is
  the authority on what this program is for.
- **[The Clockmaker's Shop](https://ndouglas.github.io/CombinatorCalculusPlayground/)**
  — a visual essay on what `{S,C}` reduction looks like, with both figures computed
  live in the browser by an engine the test suite checks against the Lean.

Zero dependencies (no Mathlib, no Batteries). No `sorry`, no `native_decide`, no
`Classical.choice`. `lake build` checks everything, including ~175 `#guard`s.

## The short version

Three of the spec's four goals are done, closed, or ongoing-by-design.
Reachability between pure S-terms is decidable. No one-combinator, single-rule
first-order system of any arity can host SK. And the prize question, in the
program's pinned sense, is answered negatively (Stage 411,
[docs/pure-s-verdict.md](docs/pure-s-verdict.md)): **pure S hosts no computable
simulation of any system with undecidable halting** — any `Simulation` into pure
S is an executable decider for its source's reachability (Goal 3 composed with
Stage 116), and for tag systems that decides halting. Normalization-based
encodings fall too (Waldmann 2000). The one reading not settled is the bare
equational one, and it is exactly RTA open problem #97 — is the word problem for
S decidable? — open since 1975. Stage 413 reframes it
([docs/rta97-notes.md](docs/rta97-notes.md)): convertibility is conjectured to
coincide with equality of Waldmann's infinitary normal forms, which for
head-divergent terms are infinite left spines of permanent arguments; the
conjecture holds exhaustively through 11 leaves and is unproved.
