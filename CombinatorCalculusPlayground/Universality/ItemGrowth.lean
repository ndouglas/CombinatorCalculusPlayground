--! # Stage 417: the operator bound of one descent round (Theorem B's kernel)
-- RTA #97, the C30 line (`docs/rta97-notes.md` §11). Between two permanent items the engine
-- `E = G b` (operator `G`, bottom item `b`) makes `r ≥ 0` root steps: at each one the operator
-- head-reduces to a two-argument hnf `S p q` and `(G, b)` becomes `(p b, q b)`; the round ends
-- when the operator is head-divergent, and the bottom then in place is the next permanent item.
-- Theorem B (notes §11, paper-level modulo Waldmann's no-spiral theorem) says the permanent
-- items of a no-hnf S-term are UNBOUNDED in size. Its kernel is the size bookkeeping of one
-- round, machine-checked here:
--
--   * `RootChain G b G' b'` — the round as a relation between the engine before and after.
--   * `RootChain.subterm` — the starting bottom survives inside the final bottom.
--   * `RootChain.shape` — the invariant: after at least one root step the new engine is `p β`
--     with `β` a proper subterm of the item `b'` just made, and either `|p| + 2 ≤ |b'|` or the
--     operators were literal hnfs all the way down (`G = S p₀ q₀`, `|p| ≤ |p₀|`).
--   * `RootChain.operator_bound` — hence `|p| + 2 ≤ max |b'| |G|`: the new operator is bounded by
--     the item just made or is smaller than the old operator. With zero root steps the new engine
--     is `G` itself, a proper subterm of `G b`.
--
-- So bounded items force bounded engines; a bounded engine sequence repeats, `E_k = E_j`, and
-- `E_k ⟶⁺ E_k c_j ⋯ c_{k+1}` is a literal spiral, impossible by BEKW Theorem 14 (notes §11).
-- Nothing here needs K-freeness, top termination or confluence; the lemmas hold for all `Term`s.
import CombinatorCalculusPlayground.Universality.SelfPrefix

open Term

/-- One descent round: `RootChain G b G' b'` holds when the engine `G b` becomes `G' b'` through
`r ≥ 0` root steps, each preceded by the operator's head reduction to a two-argument hnf. -/
inductive RootChain : Term → Term → Term → Term → Prop
  | refl (G b : Term) : RootChain G b G b
  | step {G b p q G' b' : Term} : HeadSteps G (app (app S p) q) →
      RootChain (app p b) (app q b) G' b' → RootChain G b G' b'

/-- Nothing is erased: the bottom at the start of a round is a subterm of the bottom at its end. -/
theorem RootChain.subterm {G b G' b' : Term} (h : RootChain G b G' b') : Subterm b b' := by
  induction h with
  | refl G b => exact Subterm.refl b
  | step _ _ ih => exact Subterm.trans (Subterm.appR _ _) ih

/-- The invariant of a round (notes §11, the chain `p₀, …, p_{r-1}`): either no root step was
made, or the new engine is `p β` with `β` a proper subterm of the new bottom `b'` and `p` bounded
by `b'` — unless every operator in the chain was literally its own hnf, in which case the chain
`p₀ = S p₁, p₁ = S p₂, …` shrinks from the first argument `p₀` of `G = S p₀ q₀`. -/
theorem RootChain.shape {G b G' b' : Term} (h : RootChain G b G' b') :
    (G' = G ∧ b' = b) ∨
    ∃ p β, G' = app p β ∧ Subterm β b' ∧ leafCount β < leafCount b' ∧
      (leafCount p + 2 ≤ leafCount b' ∨
        ∃ p₀ q₀, G = app (app S p₀) q₀ ∧ leafCount p ≤ leafCount p₀) := by
  induction h with
  | refl G b => exact Or.inl ⟨rfl, rfl⟩
  | @step G b p q G' b' hs hc ih =>
    have hbb' : Subterm (app q b) b' := hc.subterm
    have hqb : leafCount q + leafCount b ≤ leafCount b' := by
      have := hbb'.leafCount_le; simp only [leafCount] at this; omega
    have hb := leafCount_pos b
    have hq := leafCount_pos q
    rcases HeadSteps.hnf_shape hs rfl with hG | ⟨y, hy⟩
    · -- the operator was literally the hnf `S p q`
      rcases ih with ⟨h1, h2⟩ | ⟨p', β', h1, h2, h3, h4⟩
      · subst h1 h2
        refine Or.inr ⟨p, b, rfl, Subterm.appR q b, ?_, Or.inr ⟨p, q, hG, Nat.le_refl _⟩⟩
        simp only [leafCount]; omega
      · refine Or.inr ⟨p', β', h1, h2, h3, ?_⟩
        rcases h4 with h4 | ⟨p₀, q₀, h5, h6⟩
        · exact Or.inl h4
        · have hp : p = app S p₀ := (Term.app.inj h5).1
          refine Or.inr ⟨p, q, hG, ?_⟩
          subst hp; simp only [leafCount] at h6 ⊢; omega
    · -- the hnf was reached by a head step, so `q = y p` and `|p| < |q|`
      have hpq : leafCount p < leafCount q := by
        subst hy; simp only [leafCount]; have := leafCount_pos y; omega
      rcases ih with ⟨h1, h2⟩ | ⟨p', β', h1, h2, h3, h4⟩
      · subst h1 h2
        refine Or.inr ⟨p, b, rfl, Subterm.appR q b, ?_, Or.inl ?_⟩
        · simp only [leafCount]; omega
        · simp only [leafCount]; omega
      · refine Or.inr ⟨p', β', h1, h2, h3, Or.inl ?_⟩
        rcases h4 with h4 | ⟨p₀, q₀, h5, h6⟩
        · exact h4
        · have hp : p = app S p₀ := (Term.app.inj h5).1
          subst hp; simp only [leafCount] at h6 hpq; omega

/-- **Operator bound** (Theorem B's kernel). After at least one root step the new engine is
`p β` with `β` inside the item `b'` just made and `|p| + 2 ≤ max |b'| |G|`. -/
theorem RootChain.operator_bound {G b G' b' : Term} (h : RootChain G b G' b')
    (hne : ¬ (G' = G ∧ b' = b)) :
    ∃ p β, G' = app p β ∧ Subterm β b' ∧ leafCount p + 2 ≤ max (leafCount b') (leafCount G) := by
  rcases h.shape with h0 | ⟨p, β, h1, h2, _, h4⟩
  · exact absurd h0 hne
  · refine ⟨p, β, h1, h2, ?_⟩
    rcases h4 with h4 | ⟨p₀, q₀, h5, h6⟩
    · exact Nat.le_trans h4 (Nat.le_max_left _ _)
    · subst h5
      have := leafCount_pos q₀
      exact Nat.le_trans (by simp only [leafCount]; omega) (Nat.le_max_right _ _)

/-- With zero root steps the engine `G b` becomes `G`: the new operator-plus-bottom is the old
operator, strictly smaller than the old engine. -/
theorem RootChain.refl_shrinks (G b : Term) : leafCount G < leafCount (app G b) := by
  simp only [leafCount]; have := leafCount_pos b; omega
