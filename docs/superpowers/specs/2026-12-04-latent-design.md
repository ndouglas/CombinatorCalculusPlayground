# Stage 445: latent residuals are certified — `latent_certified` and the C32-deep restatement (design)

Status: implemented (Stage 445, branch `latent` on `main` 08fb5dd; Tasks 1–3 done). Goals 1–2 delivered as
`latent_certified`, `twin_certified_joinable` (no oracle, no `TopTerm`); Goal 3 as `probes/stage445_latent.py`; Goal 4
extended by K11/V12: the general form of C32-deep is refuted (paper, hand invariants; scratch-checked) by #6321, and C30
has a counterexample candidate (non-convertibility Python-checked, Lean port pending; INF equality unproved) — notes §38.
Written at design time by the controller under the Stage 433 autonomy ruling and the
user's standing instructions ("always merge when done"). Source: the (J10) reconnaissance
(`docs/rta97-j10-recon-2026-12-04.md`; scripts and inputs under `probes/prototypes/stage445/`). Every figure quoted is
Python-only scratch unless it is a theorem below.

## Intent and the why

Stage 444 proved C32-L1 and left C32-deep open: "along some peel path the residual is absorbed or reaches a normal-form
node". J10 found two things.

1. **C32-deep is mis-stated.** "Absorbed along some path" is vacuous for the twin form: one absorbed branch says nothing
   about the others. The twin form of C32 needs either (a) **certification**, meaning the context can be reduced (anywhere,
   holes never inspected) to a context in which every hole is applied, so `twin_fill_joinable` applies, or (b) exposure
   on **some** peel branch. The canonical peel recursion can be infinite and still certified (h8 #1472, `LLRRR`).
2. **Many long paths are latent.** In 764 of the 1,815 runs still undecided at 40 levels, every unapplied residual copy
   is *latent*: it is the 1st or 2nd argument of an S-spine with at least 3 arguments. Contracting that redex puts the
   copy in function position. Targeted reduction absorbed 634 of 634 checked.

This stage proves (1)'s certificate rule in general and (2) as a theorem, restates C32-deep, and pins the probe's
latent prune.

## Goals

1. **Certification** (`Universality/Latent.lean`, new; imports `Twins`, `Exposure`):
   - `CStep : Ctx → Ctx → Prop`: an S-contraction anywhere in a marked term, `app (app (app S a) b) c ⟶ app (app a c)
     (app b c)` plus both congruences. Holes are never at the head of a contracted redex, so no unmarking is needed.
     `CSteps` is its reflexive-transitive closure.
   - `CStep.fill : CStep C C' → fill C t ⟶ fill C' t` for EVERY `t` (no K-freeness needed); `CSteps.fill` likewise.
   - `Certified C := ∃ C', CSteps C C' ∧ AppliedHoles C'`.
   - `twin_certified_joinable : Certified C → Joinable (fill C twin₁) (fill C twin₂)`: by `CSteps.fill` on both sides
     and `twin_fill_joinable`.
2. **Latent contexts are certified:**
   - `Latent : Ctx → Prop` (and a Boolean `latent` with `latent_iff`): every hole occurrence is either the function of an
     application (applied) or the 1st or 2nd argument of an S-spine `S a₁ a₂ a₃ ⋯ aₙ` with `n ≥ 3`. A bare hole and a
     hole as the 3rd or later argument of an S-spine, or as any argument of a hole-headed spine, are not latent.
   - `latent_certified : Latent C → Certified C`.
   - Proof as decided (no finite-developments theorem): induction on the spine, innermost first. Certify each argument
     `aᵢ` recursively to `aᵢ'` with `AppliedHoles aᵢ'` (or `aᵢ' = aᵢ = hole` at a latent position). Then, if the head
     redex `S a₁' a₂' a₃'` has a hole at position 1 or 2, contract it once. The result `a₁' a₃' (a₂' a₃') a₄' ⋯ aₙ'` has
     every hole applied, because `a₃'` is already fully applied when it is copied. Latent positions only improve when
     a spine gains arguments, since the threshold is `n ≥ 3` at fixed positions 1 and 2. The builder states the
     induction with an explicit count of pending arguments, or on a spine view, whichever closes.
   - Corollary `twin_latent_joinable : Latent C → Joinable (fill C twin₁) (fill C twin₂)`.
   - Pins: `twin_certified_joinable`, `latent_certified`, `twin_latent_joinable`, `CSteps.fill`.
3. **The probe** (`probes/stage445_latent.py` + tests; Python only): the Boolean `latent` and a `certify` search
   (targeted absorption: innermost-first latent development, then a bounded any-position search) on marked terms,
   mirroring the Lean definitions. Reclassify the 1,815 runs still undecided at 40 levels (`probes/prototypes/stage445/
   j10_und.tsv`) into latent / certified by search / exposed on a non-canonical peel branch / hard residue, reproducing
   J10's figures (764 latent; the 66-term hard residue, `j10_hard.tsv`) or reporting the difference. Report in
   `probes/stage445_latent.out`.
4. **Write-up.** CONJECTURES: restate C32-deep as the deep-level dichotomy: *(a) the context is certified, or (b) some
   peel branch exposes the residual at a normal form*. Record that the canonical recursion can be infinite (#1472) and
   that the general (non-twin) form has a candidate counterexample, h8 #6321 `S (S S S) (S S) (S (S S)) S` with `y =
   S (S S)` at `LR` (J10, scratch, not a proof). The Stage 445 entry; notes §38; STATUS; LAB_NOTEBOOK; the J10 report
   committed at design time.

## Non-goals / anti-goals

- No proof of C32-deep, C32 or C30. `Latent` is a sufficient condition for certification, not a characterisation.
- No change to existing modules beyond the root import and Audit.
- No claim that #6321 is a counterexample. A separate scratch pass (deeper peel-tree search, twin planting) decides it. (Superseded by K11: the general form is refuted on paper, hand invariants, not machine-checked.)

## Constraints

- Axioms `[propext, Quot.sound]` only, pins in `Audit.lean`; no `sorry`, `native_decide`, `Classical`.
- Probes single-process, `H.freeze()`/`H.reset()` per item if hash-consed, caps as in Stage 444 (3,000 head steps per
  level, skip terms over 200,000 nodes); runs chunked and memguarded; new test files under 1.5 GB alone.
- Committed Stage 437–444 artefacts unchanged.

## What is left to the builder

The exact Lean form of `Latent` (inductive predicate with a pending-argument count, or Boolean); the induction scheme;
the probe's search bound for non-latent certification; the §38 prose.
