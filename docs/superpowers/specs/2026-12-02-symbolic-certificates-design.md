# Stage 434: symbolic certificates — Theorem S′ for every 2-leaf-layer sawtooth (design)

Status: implemented by plan docs/superpowers/plans/2026-12-02-symbolic-certificates.md. Written by the controller under the Stage 433 autonomy ruling (the user has not reviewed it; the branch it is
built on, `layer2-sawtooth`, is itself unmerged). Builds on Theorem S′ (`Universality/Sawtooth2.lean`, notes §26).

## Intent and the why

Theorem S′ is generic in the trailing argument `y`: it needs `Layer2Round y l q` (the round property and two slot facts)
and `Layer2Slots y l q` (a slot mismatch). Stage 433 instantiated it for two `y` by hand. Reconnaissance after Stage 433
showed that the 920 "nested" terms of the Stage 432 classification are ordinary fixed-`y` instances whose `y` is not
head-normal, and that all 40 distinct trailing arguments of the 1,101 open sawtooths of rows 12–16 have the
b-independent round property. A scratch checker (`scratchpad/certs2.py`, six rules, depth ≤ 7) found a *mismatch
certificate* for 39 of the 40 (all with `q ≥ 3`; 1,097 of 1,101 terms). Doing 39 instances by hand is wasteful and
error-prone; the certificates are mechanical. So: make the certificate language and its soundness a Lean theorem once,
and discharge every instance by computation. This is also the first "level up": instead of proving facts about one
term, Lean checks a *certificate* about a *symbolic* term with holes, valid for every instantiation.

## Goals

1. **Symbolic head reduction with holes.** `STerm` (symbolic terms: `S`, `var n`, `app`), `subst`, `sHeadStep?`,
   `sHeadStepsN`, and the substitution lemma: a symbolic head step is a head step of every instance.
2. **Weaken `Layer2Round.hslot`** from an equality to a head reduction (`HeadSteps ((l Z W).getD sH S) (apps Z (g Z W))`)
   and **generalise `Layer2Slots.mismatch`** to a per-`d` choice of slot `s` (pairs `(s, s+d)`); adapt the generic proofs.
3. **A certificate checker in Lean** (`Cert`, `checkCert`) with a soundness theorem: `checkCert x y c = true` for symbolic
   `x`, `y` implies `¬ Joinable (subst σ x) (subst σ y)` for every valuation σ of the atoms that respects their meaning
   (engines, `W`-atoms). Rules: hnf-arity mismatch; hnf vs head-divergent; same-arity hnf argument recursion; peel (align
   the shorter argument list with the tail of the longer, `joinable_apps_of_noHnf`); unfold a `W`-atom (`W_0` by one
   round, `W_k` for `k ≥ 1` by the case split tower `0` / tower `≥ 1`, both branches certified).
4. **A probe** that, for each of the 40 `y`, computes `l` symbolically, `sW`, `sH`, `g`, the per-`d` slot choices and
   certificates, and for each of the 1,101 terms its `y`, start state and prefix; emits Lean literals and a Python
   test that re-checks every certificate.
5. **Instances by computation:** for each certified `y`, `Layer2Round` and `Layer2Slots` proved by `decide`/`rfl` on the
   symbolic data plus the soundness theorem; per-term theorems (`no_recurrence`, `nonperiodic`, `nonperiodic_mul`,
   `items_canonical`) for every certified term, batched in generated files, each prefix by `decide`.
6. Notes §27, ledgers, memory; the Stage 432 classification corrected (the "nested" class does not exist).

## Non-goals / anti-goals

- The `q = 2` family (`y = S S (S S c)`, 4 terms): shift `q − 2 = 0`; needs a different reading. Stated as open.
- Any term outside rows 12–16's open sawtooths; the 3-leaf-layer engine (Theorem S); C30/C31 in general.
- Anti-goal: an unsound shortcut (`native_decide`, axioms, a soundness theorem with a hypothesis that is not discharged).

## Constraints

As Stage 433: Lean `v4.28.0`, no Mathlib, axioms `[propext, Quot.sound]`, pins in `Audit.lean`, `lake build` clean at
every commit, probes single-process (the per-term prefix computation over 1,101 terms is seconds), pytest green.
Build-time budget: the generated instance files must build in under ten minutes total on the laptop; if a per-term
`decide` is slow, batch smaller or fall back to `rfl` through `headStepsN`.

## The mathematics as decided

### 1. Symbolic terms and the substitution lemma

```
inductive STerm | S | var (n : Nat) | app (f x : STerm)
def subst (σ : Nat → Term) : STerm → Term          -- homomorphism, var n ↦ σ n
def sapps : STerm → List STerm → STerm
def sHeadStep? : STerm → Option STerm              -- root rule S f g x ↦ f x (g x); var-headed ↦ none
def sHeadStepsN : Nat → STerm → Option STerm
theorem sHeadStep?_sound  : sHeadStep? t = some u → HeadStep (subst σ t) (subst σ u)
theorem sHeadStepsN_sound : sHeadStepsN n t = some u → HeadSteps (subst σ t) (subst σ u)
theorem subst_sapps : subst σ (sapps t l) = apps (subst σ t) (l.map (subst σ))
theorem subst_kfree : (∀ n, KFree (σ n)) → KFree (subst σ t)
```
Round property of `y` from a symbolic computation: with `σ Z W := fun | 0 => Z | 1 => W | _ => S`,
`sHeadStepsN n (app (app ⌜y⌝ (var 0)) (var 1)) = some (sapps (var 0) lsym)` (by `decide`) gives
`HeadSteps (app (app y Z) W) (apps Z (lsym.map (subst (σ Z W))))`; define `l Z W := lsym.map (subst (σ Z W))`.
Then `length` is `List.length_map`, `wslot` is `subst σ (var 1) = W`, `hslot` is a second symbolic computation on
`lsym[sH]` reaching head `var 0` with argument list `gsym` (`g Z W := gsym.map (subst (σ Z W))`).

### 2. The weakened / generalised structures

```
structure Layer2Round … (as Stage 433) but
  hslot : ∀ Z W, HeadSteps ((l Z W).getD sH S) (apps Z (g Z W))
structure Layer2Slots (y) (l) (q) : Prop where
  mismatch : ∀ d, 1 ≤ d → d ≤ q - 1 → ∃ s, s + d < q ∧ ∀ (b b' : Nat) (Z Z' : Term), 1 ≤ b → 1 ≤ b' →
    NoHnf Z → KFree Z → NoHnf Z' → KFree Z' →
    ¬ Joinable ((l Z (saw2W b y Z)).getD s S) ((l Z' (saw2W b' y Z')).getD (s + d) S)
```
`saw2_shift` uses `JoinList.getD … s` (index `s < q − d` of `l₁` pairs with index `s + d` of `l₁'`); the proofs of
`saw2_blocks_nonperiodic` and `saw2_nonperiodic_mul` replace the `hslot` rewrite by `joinable_apps_of_headSteps`
(Joinable is preserved along the head reduction of the slot). The existing hand instances (`holdRound`, `compRound`,
`holdSlots`, `compSlots`) are adapted (`hslot` by `HeadSteps.refl`; `mismatch` with `s := 0`).

### 3. Atom semantics and the certificate checker

Atoms (variables) in a mismatch certificate: `var 0 = Z`, `var 1 = Z'`, `var (2 + 2k) = saw2W (b − k) y Z` (`W_k`),
`var (3 + 2k) = saw2W (b' − k) y Z'` (`W_k'`), with `b, b' ≥ 1`. A valuation `σ` is *admissible* when every atom is
head-divergent and K-free, and `W_k` unfolds as the engine lemmas say: `W_0 ⟶h* apps Z (l Z W_1)` (`saw2W_succ`,
since `b ≥ 1`), and for `k ≥ 1` either `b − k = 0` and `W_k ⟶h* apps Z [y (S S y) Z, y Z (y (S S y) Z)]`
(`saw2W_zero`) or `b − k ≥ 1` and `W_k ⟶h* apps Z (l Z W_{k+1})` (`saw2W_succ`). Rather than quantify over σ, state
the soundness theorem directly for the intended valuation `σ b b' Z Z'` (a definition) with hypotheses `1 ≤ b`,
`1 ≤ b'`, `NoHnf Z`, `KFree Z`, `NoHnf Z'`, `KFree Z'`.

```
inductive SKind | hnf (k : Nat) (args : List STerm) | div (head : Nat) (args : List STerm)   -- after symbolic head reduction
def sKind (fuel : Nat) : STerm → Option SKind
inductive Cert
  | arity                                   -- hnf k vs hnf k', k ≠ k'
  | hnfVsDiv                                -- hnf vs var-headed
  | hnfArg (i : Nat) (c : Cert)             -- same arity ≥ 1: argument i
  | peel (i : Nat) (c : Cert)               -- both var-headed: aligned argument pair i
  | unfoldL (cs : List Cert) | unfoldR (cs : List Cert)   -- unfold the W-atom at the head (every alternative certified)
def checkCert (y : STerm) (lsym : List STerm) : Nat → STerm → STerm → Cert → Bool   -- fuel = depth
theorem checkCert_sound (hR : Layer2Round y l q) (hl : l = fun Z W => lsym.map (subst (σ₂ Z W))) … :
  checkCert ⌜y⌝ lsym fuel x x' c = true → ∀ b b' Z Z', 1 ≤ b → 1 ≤ b' → NoHnf Z → KFree Z → NoHnf Z' → KFree Z' →
    ¬ Joinable (subst (σ b b' Z Z') x) (subst (σ b b' Z Z') x')
```
Soundness is by induction on `c`, each constructor justified by: `not_joinable_hnf1_hnf2`/shape lemmas (arity),
`not_joinable_of_noHnf_hnf1/2` (hnfVsDiv), `hnf2_of_joinable` and an hnf1 analogue (hnfArg), `joinable_apps_of_noHnf`
with the alignment lemma (peel), and `saw2W_succ`/`saw2W_zero` + `Joinable.trans` (unfold). The symbolic reduction
inside `sKind` is justified by `sHeadStepsN_sound`. Head-divergence of atom-headed terms: `NoHnf.apps` of the atom's
`NoHnf` (`saw2F`-engines by hypothesis, `W`-atoms by `saw2W_noHnf`).

`Layer2Slots` for a certified `y`: `mismatch d … := ⟨s_d, by decide, fun b b' Z Z' … => checkCert_sound … (by decide)⟩`
where the certificate data (`s_d`, `c_d`) come from the probe. The `getD` on `l Z (saw2W b y Z)` is `subst` of `lsym[s]`
under the valuation (`σ` sends `var 1` to `W_0`), by `List.getD_map`.

### 4. Per-term theorems

The probe emits, for each of the 1,101 terms, its `y`-index, start state `s₀`, prefix list (Lean literal) and the head-step
count `n` with `headStepsN n T = some (apps (saw2E y s₀) pre)` (by `decide`), exactly as `holdT_prefix`. Generated
files `Universality/Sawtooth2Instances/RowNN.lean` (one per row 12–16) hold the term literals, prefix lemmas and the four
theorems per term (one-line applications), plus a `#guard_msgs` pin for one theorem per file (a transitive `#print
axioms` on a theorem that imports all four is enough; pin one summary theorem per row that conjoins the per-term
`no_recurrence` statements over the row's list, or pin every term's `no_recurrence` if build time allows).

### 5. The probe

`probes/stage434_certs.py` (+ tests): symbolic reducer (reuse `stage433_engine2`'s), `sym_round`, `slots(y)` (`sW`,
`sH`, `gsym`), `certify(y)` (ported from `scratchpad/certs2.py`, with the per-`d` slot choice), `term_table()` (every
open sawtooth from `stage432_classify.out`: `y`, `s₀`, prefix, `n`, checked against `permanent_items`), Lean emitters.
Tests: every `y` with `q ≥ 3` certified; both Stage 433 instances reproduce their hand data; the 1,101 prefixes verified
against the concrete streams (sample ≥ 200 terms fully, all terms' first 60 items).

## Staging (for the plan)

1. Probe + tests + literal emission (the certificates as Lean constructor terms).
2. Lean: `STerm`, `subst`, symbolic reduction, the substitution lemmas (`Universality/Symbolic.lean`).
3. Lean: weaken `hslot`, generalise `mismatch`, adapt the generic proofs and the two hand instances (`Sawtooth2.lean`).
4. Lean: `SKind`, `Cert`, `checkCert`, `checkCert_sound` (`Universality/Certificates.lean`).
5. Lean: the 39 `y`-instances by computation (`Universality/Sawtooth2Y.lean`, generated), build-time check.
6. Lean: per-term theorems (generated row files), pins; `CombinatorCalculusPlayground.lean`/`Audit.lean` imports.
7. Notes §27, ledgers, the Stage 432 correction, memory.

## Left to the builder

File names inside `Universality/`; whether `checkCert` takes the fuel as depth or as a step budget; how the generated
Lean is formatted; the exact alignment lemma for `peel` (`drop`/`take` as in `saw2_shift`).

## Calls I made (the user has not confirmed these)

- Reflection (a checker + soundness theorem) over generated tactic scripts.
- Per-term theorems for all 1,097 certified terms, batched per row, with a build-time fallback.
- The `q = 2` family stays open; the two depth-7 certificates are accepted as is.
- Builder check (2026-12-02): the probe's certificate test must run at depth 7 with the per-`d` slot choice (a straight
  port of `certs2.py` at depth 6 / slot 0 reports 37, not 39). Terms whose prefix check fails (the "nested" terms' `y` is
  the classifier's most frequent key, a heuristic) are DROPPED and listed, the coverage count lowered accordingly, and
  §27 states the exceptions — not a stop. The Stage 432 classification is corrected in notes §27 and the ledgers only;
  `probes/stage432_classify.py`/`.out` stay as committed evidence.

## Risks

- The soundness theorem is the one hard proof (induction over `Cert` with the peel alignment and the `W`-atom case
  split). Fallback: generated per-instance tactic scripts for the rules that resist.
- Kernel `decide` on `checkCert` with depth 7 and symbolic terms of a few hundred nodes may be slow; fallback: `rfl` on
  `Bool` after `simp`/`native`-free unfolding, or a smaller depth with more `unfold` steps precomputed.
- Build time of 1,097 per-term `decide`s; fallback: per-row summary theorems over lists.
