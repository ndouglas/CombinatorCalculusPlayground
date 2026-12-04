# Stage 442: Twins — the first machine-checked content about pairs of distinct terms on the C30 side (twins) (design)

Status: implemented (Stage 442, branch `twins` on `main` 5e42fd8; Tasks 1–3 done; write-up notes §35, C32 registered
as a conjecture; P1 pinned, P2–P4 proved but unpinned; branch (a) of C32 proved for syntactic applied-hole contexts
only). Written by the controller under the Stage 433 autonomy ruling
and the user's standing instructions ("always merge when done"). Sources: the (F6) strategic reconnaissance
(`docs/rta97-f6-recon-2026-12-04.md`) and the (G7) C30 twin-search spike (`docs/rta97-g7-spike-2026-12-04.md`;
scripts under `probes/prototypes/stage442/`). Every figure quoted is Python-only scratch unless it is a theorem below.

## Intent and the why

RTA #97 asks whether convertibility of S-terms is decidable. The project's picture (F6 §A): it is decidable if C30
holds — *equal infinitary normal forms imply convertibility* — together with Waldmann's result on regular head
normal forms; the sawtooth campaign (Stages 431–441) closed only the recurrence route to a C30 counterexample for one
engine family and added no proof content to C30 itself. The F6 reconnaissance found the only known *source* of
C30-relevant pairs: **twins**, distinct S normal forms `y₁ ≠ y₂` that behave identically under application —
`y₁ v ⟶* N ⟵* y₂ v` for an inert `v`, so `y₁ z ~ y₂ z` for every closed `z`. Through 12 leaves there is exactly one pair among the `S a b` normal forms whose `y v` normalises (F6/G7, scratch); the non-normalising candidates were all separated at ≤ 9 lazy nodes, with 255 terms undetermined at the node cap (11 of them at 12 leaves),

    y₁ = S (S (S S) S) (S S S)          (8 leaves)
    y₂ = S (S S (S S S)) (S (S S S) S)  (11 leaves)

(P1; the G7 census to 14 leaves found 9 classes, all pairs, three more primitive ones). A C30 counterexample built
from twins would be a term `C[·]` with `C[y₁]` and `C[y₂]` of equal INF yet not convertible: a head-divergent engine
holding a twin *unapplied* forever while every copy it emits is applied. The G7 sweep (1,580 engine contexts, 21,518
small contexts, four primitive pairs) found **no such pair**: every context either is *Y-certified* — some head reduct
splits as `P a₁ … aₙ` with no unapplied twin in `P` and every `aᵢ` certified, whence `C[y₁] ~ C[y₂]` by congruence and
the twin property — or exposes the unapplied twin at a finite INF depth in one of three shapes (E0 the bare twin, E1
`S y …`, E2 `S a y`), whence `¬ C[y₁] ~ C[y₂]`. For the 2-leaf-layer sawtooth engines the exposure depth follows a law
(`b + 3 + [j = 0]` for P1), unbounded across the family. This dichotomy is the conjectural **rigidity lemma**; its
general form — an unapplied inert residual cannot stay in the operator part of a head-divergent term forever — is
what would kill the twin route to a counterexample. It has no proof; the G7 report says what it needs (residual
tracking, a "held forever" exclusion idea).

This stage puts the twin facts themselves into Lean (the first repo content that touches C30's substance), makes the
Y-certified branch of the dichotomy a theorem, and records the rigidity lemma as conjecture **C32** with its evidence.
It is deliberately small.

## Goals

1. **`Universality/Twins.lean`** (new):
   - `def twin₁ : Term := …` (P1's `y₁`), `def twin₂ : Term := …` (P1's `y₂`); `theorem twin₁_nf : NormalForm twin₁`,
     `twin₂_nf`, `twin_ne_term : twin₁ ≠ twin₂` (by `decide` or the repo's normal-form decision — the builder finds it;
     `NormalForm` is defined in the reachability/step files).
   - `def twinN (a : Term) : Term := …` — the common normal form of `twin₁ a` and `twin₂ a` as a function of the
     argument (the G7 census: `y v ⟶* v A B` with `A`, `B` containing `v`; the builder computes the literal with the
     Python twin, see Goal 2, and states it in Lean).
   - `theorem twin₁_app (a : Term) : app twin₁ a ⟶* twinN a` and `twin₂_app`: explicit `Steps` derivations, generic in
     `a` (a fixed sequence of `S` contractions whose shape does not depend on `a`; inner steps through `Steps.congApp`),
     in the style of `saw2F_round_eng`.
   - `theorem twin_app_joinable (a : Term) : Joinable (app twin₁ a) (app twin₂ a)` (both reduce to `twinN a`).
   - `theorem twin_ne : ¬ Joinable twin₁ twin₂` via `Joinable.steps_nf` (`ItemGrowth.lean`), `twin₁_nf`, `twin₂_nf`,
     `twin_ne_term`: a joinable pair of distinct normal forms is impossible.
   - **The certificate theorem.** `inductive Ctx | hole | S | app (f x : Ctx)` with `fill : Ctx → Term → Term`; the
     predicate `AppliedHoles : Ctx → Prop` — every `hole` occurs as the function of an application (`app hole x`),
     i.e. `AppliedHoles hole = False`, `AppliedHoles S = True`, `AppliedHoles (app hole x) = AppliedHoles x`,
     `AppliedHoles (app f x) = AppliedHoles f ∧ AppliedHoles x` for `f ≠ hole` (define by recursion with that case
     split); `theorem twin_fill_joinable (C : Ctx) (h : AppliedHoles C) : Joinable (fill C twin₁) (fill C twin₂)` by
     induction on `C`, using `twin_app_joinable`, joinability congruence under `app` (`Steps.congApp`) and transitivity
     of `Joinable` (confluence: `Joinable.trans` if present, else proved from `confluence`). This is branch (a) of the
     rigidity dichotomy as a theorem for *syntactic* applied-hole contexts (the G7 "Y-certified" notion is wider — it
     allows a head reduct to split; that generalisation is left to the conjecture).
   - Optional (each ≤ 30 min, if the P1 proofs are mechanical): the same four facts for P2 `S (S (S S) S) (S (S S) S)` ≈
     `S (S S (S (S S) S)) (S (S S (S S)) S)`, P3, P4 (literals in the G7 report §A), as `twin₁'`… with their own
     `twinN'`. Not required.
   - Audit pins (Stage 442 block): `twin_app_joinable`, `twin_ne`, `twin_fill_joinable` (`[propext, Quot.sound]`);
     root import.
2. **The probe** `probes/stage442_twins.py` + `probes/test_stage442_twins.py`: (i) `twin_nf(y, v)` = the
   leftmost-outermost normal form of `y v` (reuse `probes/prototypes/stage442/g7_lib.py`'s method, re-implemented on
   the committed probes' term representation — `stage417_decreasing.parse`, `stage431_engine.lean_literal`, the
   reducer of `stage416_hc` or a plain tree reducer, capped at 3,000 steps / 20,000 leaves); a test that
   `twin_nf(y₁, v) == twin_nf(y₂, v)` and that its Lean rendering (with `v` as a named atom) equals the `twinN`
   literal in `Twins.lean` (read from the file); (ii) the twin census over S normal forms `S a b` with ≤ 11 leaves
   (fast; the G7 census over ≤ 14 took longer) asserting the result is exactly `{P1}` (and ≤ 10 leaves: none); (iii) a
   `Ctx`-level check: `applied_holes(C)` on a few hand-made contexts and, for those, that `C[y₁]` and `C[y₂]` join
   within 3,000 steps (concrete evidence for `twin_fill_joinable`), plus one unapplied context where they do not join
   and the INF differs (the E0 exposure), labelled twin-only. Memory discipline as always.
3. **Write-up:** `CONJECTURES.md` gains **C32 (twin rigidity / exposure lemma)** with the precise statement from G7
   §C (the two-branch dichotomy; the general form; what it implies and what it does not — it kills the twin route,
   it is not C30), its evidence (the sweep counts, the exposure taxonomy E0/E1/E2 with counts, the sawtooth depth law,
   the undetermined cases), and the Stage 442 entry; notes §35 (the F6 restatement of the open content in one page —
   what is proved toward RTA #97, what C30/C31 say and why open, what a counterexample must look like; the twin
   finding; this stage's theorems; the queue: the deep reduct-spiral search for C31 (F6 rank 2), the optional
   Stage 443 `saw2F_twin_sep` (a separation of a family whose INF-agreement depth grows without bound, G7 scratch law),
   the general exposure lemma's needs (residual tracking), and the engineering items now explicitly deprioritised);
   `STATUS.md`, `LAB_NOTEBOOK.md`, the memory file; both reports committed (done at design time).

## Non-goals / anti-goals

- No proof attempt of the rigidity lemma (C32) or of C30; no residual-tracking infrastructure.
- No Stage 443 separation theorem (queued; its proof plan is in G7 §C).
- No change to any existing module beyond the root import and Audit.
- No claim that twins are the only route to a C30 counterexample (they are the only *known* source; say so).

## Constraints

- Axioms `[propext, Quot.sound]` only; no `sorry`, `native_decide`, `Classical`; `decide` where the repo already
  decides such things (normal forms, inequality); explicit `Steps` derivations for the application lemmas.
- Probes single-process, memory-disciplined; the new test file < 1.5 GB alone; no data file of earlier stages touched.

## The mathematics as decided

Twins are a pair of distinct normal forms with a common reduct once applied: `twin₁ a ⟶* twinN a ⟵* twin₂ a` for
every `a`, because the contraction sequence of `twin₁ v` touches only the fixed prefix and copies `v` (the common
normal form is `v`-headed: the twin hands the head to its argument at once), so it is uniform in `a`. Hence any
context in which every twin occurrence is applied yields convertible instances (congruence + the twin property +
transitivity by confluence), while the bare pair is not convertible (distinct normal forms cannot join, by confluence).
Nothing more is proved here; the content of C32 is precisely the claim that *no* head-divergent context can hide an
unapplied twin forever, which the evidence supports and no present lemma bounds.

## What is left to the builder

The `twinN` literal and the exact `Steps` derivation; the `AppliedHoles` recursion and the `Joinable.trans`
provenance; whether P2–P4 are included; the probe's reducer; the §35 prose within ≤ 140 lines.
