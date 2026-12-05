import CombinatorCalculusPlayground.Universality.InfSpine

/-!
# Stage 446: `InfAgree` — finite-depth agreement of infinitary normal forms

`InfAgree n t u` is a finite observation of "INF(t) = INF(u)" (the infinitary normal form, the limit of
head-normalising and recursing into the components). By recursion on the depth `n`:

* `InfAgree 0 t u` holds always (nothing observed);
* `InfAgree (n+1) t u` holds if one of five disjuncts does:
  1. `Joinable t u` (the base disjunct);
  2. `t ⟶* S` and `u ⟶* S`;
  3. `t ⟶* S a`, `u ⟶* S b` with `InfAgree n a b`;
  4. `t ⟶* S a b`, `u ⟶* S c d` with `InfAgree n a c` and `InfAgree n b d`;
  5. the no-hnf split: `t ⟶* E c`, `u ⟶* F d` with `NoHnf E`, `NoHnf F` (both sides), `InfAgree n E F` and
     `InfAgree n c d`.

**Why the `Joinable` base.** A pair that is convertible has the same INF, so it must agree at every depth. Without
the disjunct one would have to unfold such a pair forever (e.g. when it normalises, or when its components are
convertible but reach no common hnf shape in the allotted depth). With it, `InfAgree.of_joinable` gives agreement at
every depth by a one-line argument, with no case analysis and no `Classical`.

**Soundness (paper only, NOT formalised).** For K-free terms (closed under reduction), i.e. CL(S) — CL(S, K) is
collapsing and not top-terminating — the claim is: if `∀ n, InfAgree n t u` then `INF(t) = INF(u)`. Argument:
the five disjuncts are exactly the head-normalisation steps of the infinitary rewriting system (hnf `S`, `S a`,
`S a b`, and the root-stable case: `E` never reaches an hnf, so no reduct of `E c` is a root redex
(`Steps.app_of_noHnf`) and `INF (E c) = @(INF E, INF c)`; CL(S) has no root-active terms, by Waldmann), each of which preserves the INF; by Waldmann's top-termination of
`S`-reduction the limit is reached along a fair strategy, and by the uniqueness of infinitary normal forms (KKSV)
agreeing observations at all finite depths force equal limits. The project has no INF in Lean, so this link is
not formalised; this file proves only the finite-depth, purely first-order facts below (closure under reduction,
monotonicity in depth, introduction lemmas).
-/

open Term

/-- Finite-depth INF agreement; see the module docstring. -/
def InfAgree : Nat → Term → Term → Prop
  | 0, _, _ => True
  | n + 1, t, u =>
      Joinable t u ∨
      ((t ⟶* S) ∧ (u ⟶* S)) ∨
      (∃ a b, (t ⟶* app S a) ∧ (u ⟶* app S b) ∧ InfAgree n a b) ∨
      (∃ a b c d, (t ⟶* app (app S a) b) ∧ (u ⟶* app (app S c) d) ∧ InfAgree n a c ∧ InfAgree n b d) ∨
      (∃ E c F d, (t ⟶* app E c) ∧ (u ⟶* app F d) ∧ NoHnf E ∧ NoHnf F ∧ InfAgree n E F ∧ InfAgree n c d)

namespace InfAgree

theorem zero (t u : Term) : InfAgree 0 t u := trivial

theorem of_joinable {t u : Term} (h : Joinable t u) : ∀ n, InfAgree n t u
  | 0 => trivial
  | _ + 1 => Or.inl h

/-- Closure under reduction on both sides. -/
theorem back {t t' u u' : Term} (ht : t ⟶* t') (hu : u ⟶* u') :
    ∀ n, InfAgree n t' u' → InfAgree n t u
  | 0, _ => trivial
  | n + 1, h => by
    rcases h with ⟨w, h1, h2⟩ | ⟨h1, h2⟩ | ⟨a, b, h1, h2, h3⟩ | ⟨a, b, c, d, h1, h2, h3, h4⟩ |
      ⟨E, c, F, d, h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl ⟨w, Steps.trans ht h1, Steps.trans hu h2⟩
    · exact Or.inr (Or.inl ⟨Steps.trans ht h1, Steps.trans hu h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, Steps.trans ht h1, Steps.trans hu h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a, b, c, d, Steps.trans ht h1, Steps.trans hu h2, h3, h4⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨E, c, F, d, Steps.trans ht h1, Steps.trans hu h2, h3, h4, h5, h6⟩)))

/-- Monotone in depth: agreement at `m` gives agreement at any `n ≤ m`. -/
theorem mono {n m : Nat} (hnm : n ≤ m) {t u : Term} (h : InfAgree m t u) : InfAgree n t u := by
  induction n generalizing m t u with
  | zero => trivial
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hnm' : n ≤ m := by omega
    rcases h with h | h | ⟨a, b, h1, h2, h3⟩ | ⟨a, b, c, d, h1, h2, h3, h4⟩ |
      ⟨E, c, F, d, h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, h1, h2, ih hnm' h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, d, h1, h2, ih hnm' h3, ih hnm' h4⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨E, c, F, d, h1, h2, h3, h4, ih hnm' h5, ih hnm' h6⟩)))

/-- Introduction: both sides reduce to `S`. -/
theorem hnf0 {t u : Term} (n : Nat) (ht : t ⟶* S) (hu : u ⟶* S) : InfAgree (n + 1) t u :=
  Or.inr (Or.inl ⟨ht, hu⟩)

/-- Introduction: `S a` against `S b`. -/
theorem hnf1 {t u a b : Term} {n : Nat} (ht : t ⟶* app S a) (hu : u ⟶* app S b)
    (h : InfAgree n a b) : InfAgree (n + 1) t u :=
  Or.inr (Or.inr (Or.inl ⟨a, b, ht, hu, h⟩))

/-- Introduction: `S a b` against `S c d`. -/
theorem hnf2 {t u a b c d : Term} {n : Nat} (ht : t ⟶* app (app S a) b) (hu : u ⟶* app (app S c) d)
    (h1 : InfAgree n a c) (h2 : InfAgree n b d) : InfAgree (n + 1) t u :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, d, ht, hu, h1, h2⟩)))

/-- Introduction: the no-hnf split `E c` against `F d`, with `NoHnf` on both heads. -/
theorem split {t u E c F d : Term} {n : Nat} (ht : t ⟶* app E c) (hu : u ⟶* app F d)
    (hE : NoHnf E) (hF : NoHnf F) (h1 : InfAgree n E F) (h2 : InfAgree n c d) :
    InfAgree (n + 1) t u :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨E, c, F, d, ht, hu, hE, hF, h1, h2⟩)))

end InfAgree

-- Examples (TDD): nothing observed at depth 0; reflexivity at every depth via the Joinable base.
example (t u : Term) : InfAgree 0 t u := InfAgree.zero t u
example (n : Nat) (t : Term) : InfAgree n t t := InfAgree.of_joinable ⟨t, Steps.refl t, Steps.refl t⟩ n
example : InfAgree 3 S S := InfAgree.of_joinable ⟨S, Steps.refl S, Steps.refl S⟩ 3
example : InfAgree 1 S S := InfAgree.hnf0 0 (Steps.refl S) (Steps.refl S)
example : InfAgree 2 (app S S) (app S S) :=
  InfAgree.hnf1 (Steps.refl _) (Steps.refl _) (InfAgree.hnf0 0 (Steps.refl S) (Steps.refl S))
