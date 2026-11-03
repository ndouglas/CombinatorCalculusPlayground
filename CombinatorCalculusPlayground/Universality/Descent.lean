--! # Stage 426: the descent, relative to an hnf oracle
-- RTA #97, the C30 line (`docs/rta97-notes.md` §5). Theorems B and C (Stages 417–424) are stated
-- for a permanent stream `IsStream G b c` given as data. The descent of notes §5 says every
-- K-free head-divergent term has one: from the engine `G b` make root steps — whenever the
-- operator head-reduces to a two-argument hnf `S p q`, pass to `(p b, q b)` — until the operator
-- is head-divergent (top termination, Waldmann 1998), then peel off the bottom as a permanent
-- item and continue inside the operator.
--
-- Choosing at each step whether the operator has an hnf is the only classical content. Here it is
-- a parameter: an `HnfOracle` decides head normalisation and carries its specification. Nothing
-- below chooses; sequences are built by structural recursion and the least stopping index by a
-- `WellFounded.fix` search (`findLeast`), so every theorem depends on at most
-- `[propext, Quot.sound]`.
--
--   * `findLeast` — the least witness of a decidable predicate, as data (Mathlib's `Nat.findX`).
--   * `RootChainN n` — `RootChain` with its number of root steps; `bottom_lt` after one step.
--   * `TopTerm` — Waldmann's top termination, as a hypothesis.
--   * `Good`, `Good.hnf_shape` — K-free and head-divergent; the oracle's hnf of a good engine's
--     operator is `S p q`, and the root step keeps the engine good.
--   * `rootIter`, `rootIter_good` — the oracle's root-step iteration is a genuine chain of good
--     engines for as long as the oracle has not stopped.
import CombinatorCalculusPlayground.Universality.ItemGrowth

open Term

private def lbp (p : Nat → Prop) (m n : Nat) : Prop := m = n + 1 ∧ ∀ k, k ≤ n → ¬ p k

private theorem wf_lbp {p : Nat → Prop} (h : ∃ n, p n) : WellFounded (lbp p) := by
  obtain ⟨n, pn⟩ := h
  refine ⟨fun k => ?_⟩
  have key : ∀ m k, n ≤ k + m → Acc (lbp p) k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      refine Acc.intro k (fun y ⟨_, hy⟩ => absurd pn (hy n (by omega)))
    | succ m ih =>
      intro k hk
      refine Acc.intro k (fun y ⟨hyk, _⟩ => ih y (by omega))
  exact key n k (by omega)

/-- Constructive least witness: from `∃ n, p n` with `p` decidable, the least such `n`, as data.
Standard `WellFounded.fix` construction (Mathlib's `Nat.findX`, ported); no choice. -/
def findLeast {p : Nat → Prop} [DecidablePred p] (h : ∃ n, p n) :
    {n // p n ∧ ∀ m, m < n → ¬ p m} :=
  (wf_lbp h).fix
    (C := fun k => (∀ n, n < k → ¬ p n) → {n // p n ∧ ∀ m, m < n → ¬ p m})
    (fun m IH al =>
      if pm : p m then ⟨m, pm, al⟩
      else
        have : ∀ n, n ≤ m → ¬ p n := fun n hn =>
          (Nat.lt_or_eq_of_le hn).elim (al n) fun e => e ▸ pm
        IH (m + 1) ⟨rfl, this⟩ fun n hn => this n (Nat.le_of_lt_succ hn))
    0 (fun _ h => absurd h (Nat.not_lt_zero _))

theorem findLeast_spec {p : Nat → Prop} [DecidablePred p] (h : ∃ n, p n) :
    p (findLeast h).1 ∧ ∀ m, m < (findLeast h).1 → ¬ p m :=
  (findLeast h).2

/-- An hnf oracle: decides head normalisation and comes with its specification. Classically one exists;
nothing below chooses. -/
structure HnfOracle where
  hnf : Term → Option Term
  some_spec : ∀ {t h : Term}, hnf t = some h → HeadSteps t h ∧ spineLength h ≤ 2
  none_spec : ∀ {t : Term}, hnf t = none → NoHnf t

/-- `n` root steps from the engine `G b`, each after the operator head-reduces to a two-argument hnf. -/
inductive RootChainN : Nat → Term → Term → Term → Term → Prop
  | refl (G b : Term) : RootChainN 0 G b G b
  | step {n : Nat} {G b p q G' b' : Term} : HeadSteps G (app (app S p) q) →
      RootChainN n (app p b) (app q b) G' b' → RootChainN (n + 1) G b G' b'

theorem RootChainN.rootChain {n : Nat} {G b G' b' : Term} (h : RootChainN n G b G' b') :
    RootChain G b G' b' := by
  induction h with
  | refl G b => exact RootChain.refl G b
  | step hs _ ih => exact RootChain.step hs ih

/-- After at least one root step the bottom has strictly grown. -/
theorem RootChainN.bottom_lt {n : Nat} {G b G' b' : Term} (h : RootChainN (n + 1) G b G' b') :
    leafCount b < leafCount b' := by
  cases h with
  | @step _ _ _ p q _ _ _ hc =>
    have := hc.rootChain.subterm.leafCount_le
    have := leafCount_pos q
    simp only [leafCount] at *
    omega

/-- Top termination (Waldmann 1998, paper-level; a hypothesis here): from a K-free head-divergent engine the
root steps stop — after some `n` of them every operator reached is head-divergent. -/
def TopTerm : Prop := ∀ G b : Term, KFree (app G b) → NoHnf (app G b) →
  ∃ n, ∀ G' b', RootChainN n G b G' b' → NoHnf G'

/-- A good engine: K-free and head-divergent. -/
def Good (G b : Term) : Prop := KFree (app G b) ∧ NoHnf (app G b)

/-- The hnf the oracle returns for the operator of a good engine is a two-argument `S`-hnf, and the root step
through it keeps the engine good. -/
theorem Good.hnf_shape (O : HnfOracle) {G b h : Term} (hg : Good G b) (hh : O.hnf G = some h) :
    ∃ p q, h = app (app S p) q ∧ HeadSteps G (app (app S p) q) ∧ Good (app p b) (app q b) := by
  obtain ⟨hs, hsp⟩ := O.some_spec hh
  have hsb : app G b ⟶* app h b := (hs.congArg b).steps
  have h3 := hg.2 _ hsb
  have hkG : KFree G := by cases hg.1 with | app hl _ => exact hl
  have hkh : KFree h := hkG.of_steps hs.steps
  simp only [spineLength] at h3
  have h2 : spineLength h = 2 := by omega
  match h, h2, hkh, hs, hsb with
  | app (app x p) q, h2, hkh, hs, hsb =>
    simp only [spineLength] at h2
    have hx : spineLength x = 0 := by omega
    match x, hx, hkh with
    | Term.K, _, hkh =>
      cases hkh with | app hl _ => cases hl with | app hK _ => cases hK
    | Term.S, _, _ =>
      refine ⟨p, q, rfl, hs, ?_⟩
      have hst : app G b ⟶* app (app p b) (app q b) :=
        Steps.trans hsb (Steps.tail (Step.S_red p q b) (Steps.refl _))
      exact ⟨hg.1.of_steps hst, hg.2.of_steps hst⟩

/-- The oracle's root-step iteration from `G b`: stays put once the oracle says the operator is head-divergent
(or returns anything but an `S p q`). -/
def rootIter (O : HnfOracle) (G b : Term) : Nat → Term × Term
  | 0 => (G, b)
  | n + 1 =>
    match rootIter O G b n with
    | (G', b') =>
      match O.hnf G' with
      | some (app (app S p) q) => (app p b', app q b')
      | _ => (G', b')

/-- Extend a root chain by one root step at its end. -/
theorem RootChainN.snoc {n : Nat} {G b G' b' p q : Term} (h : RootChainN n G b G' b')
    (hs : HeadSteps G' (app (app S p) q)) : RootChainN (n + 1) G b (app p b') (app q b') := by
  induction h with
  | refl G b => exact RootChainN.step hs (RootChainN.refl _ _)
  | step hs' _ ih => exact RootChainN.step hs' (ih hs)

/-- One unfolding of `rootIter` when the oracle returns `S p q`. -/
theorem rootIter_succ_of (O : HnfOracle) {G b p q : Term} {n : Nat}
    (h : O.hnf (rootIter O G b n).1 = some (app (app S p) q)) :
    rootIter O G b (n + 1) = (app p (rootIter O G b n).2, app q (rootIter O G b n).2) := by
  simp only [rootIter]
  revert h
  cases rootIter O G b n with
  | mk G' b' => intro h; simp only at h ⊢; rw [h]

/-- As long as the oracle has not stopped, the iteration is a genuine root chain between good engines. -/
theorem rootIter_good (O : HnfOracle) {G b : Term} (hg : Good G b) :
    ∀ n, (∀ i, i < n → O.hnf (rootIter O G b i).1 ≠ none) →
      Good (rootIter O G b n).1 (rootIter O G b n).2 ∧
      RootChainN n G b (rootIter O G b n).1 (rootIter O G b n).2 := by
  intro n
  induction n with
  | zero => intro _; exact ⟨hg, RootChainN.refl G b⟩
  | succ n ih =>
    intro hne
    obtain ⟨hgn, hcn⟩ := ih (fun i hi => hne i (Nat.lt_succ_of_lt hi))
    have hn := hne n (Nat.lt_succ_self n)
    cases ho : O.hnf (rootIter O G b n).1 with
    | none => exact absurd ho hn
    | some h =>
      obtain ⟨p, q, rfl, hs, hgood⟩ := Good.hnf_shape O hgn ho
      rw [rootIter_succ_of O ho]
      exact ⟨hgood, hcn.snoc hs⟩
