import CombinatorCalculusPlayground.Universality.TwinKappa
import CombinatorCalculusPlayground.Universality.ARBase

/-!
# Stage 564 (promoted from R90's Stage 562 prototype): Theorem 2 (b-tail exclusion)

Over `C45.GT Nat` (S-terms with inert constants; no K). Atoms `b = c 1`, `c = c 2` (the free atoms of `appN`).

**Theorem 2** (`thm2`): if `y` does not contain `c 2` and `y b c` has no 2-argument S-hnf (¬C(y)), then for every
`τ` not containing `c 2`: `TwinAt 2 (S (S S) y) τ → TwinAt 1 (S (S S) y) τ` — the side `S (S S) y` is in no pair strict
at arity 2, whatever the partner's shape. (R89's E3 needed both sides of the form `S (S S) yᵢ`.)

Ingredients: Lemma η (`ARBase.eta`), Lemma RT (`rt`, the rigid-tail lemma of R89 §1.5, now in Lean,
via `rt_claim`), the one-argument atom-head lemma (`to_bhead`: `F G ⟶* b Z` forces `F = b`), and the first-S-hnf
lemma (`first_hnf`: the step into the first 2-argument S-hnf of a reduction is a root contraction `S S B P → S P (B P)`).
No standardisation theorem is needed.
-/

namespace R90T2
open ARBase
open C45 (GT)
open C45.GT (S c)
open TwinKappa.Free (Join TwinAt appN Normal)

local infixl:100 " ⬝ " => C45.GT.app

/-! ## Shapes of reducts -/

/-- step targets are applications. -/
theorem Step.app_tgt {t u : GT Nat} (h : GT.Step t u) : ∃ f x, u = f ⬝ x := by
  cases h with
  | S_red a b z => exact ⟨_, _, rfl⟩
  | appL _ => exact ⟨_, _, rfl⟩
  | appR _ => exact ⟨_, _, rfl⟩

theorem Steps.app_tgt {t u : GT Nat} (h : GT.Steps t u) (ht : ∃ f x, t = f ⬝ x) : ∃ f x, u = f ⬝ x := by
  induction h with
  | refl => exact ht
  | tail s _ ih => exact ih (Step.app_tgt s)

/-- a normal term only reduces to itself. -/
theorem Steps.of_normal {t u : GT Nat} (h : GT.Steps t u) (ht : Normal t) : u = t := by
  cases h with
  | refl => rfl
  | tail s _ => exact absurd s (ht _)

theorem nf_SS : Normal (S ⬝ S : GT Nat) := by
  intro u h
  cases h with
  | appL h => cases h
  | appR h => cases h

/-- reducts of an atom-headed `c a ⬝ Z`. -/
theorem steps_atom1 {a : Nat} {Z N : GT Nat} (h : GT.Steps (c a ⬝ Z) N) : ∃ Z', GT.Steps Z Z' ∧ N = c a ⬝ Z' := by
  generalize hT : c a ⬝ Z = T at h
  induction h generalizing Z with
  | refl => exact ⟨Z, .refl _, hT.symm⟩
  | tail s _ ih =>
    subst hT
    cases s with
    | appL s' => cases s'
    | appR s' =>
      obtain ⟨Z', h1, e⟩ := ih rfl
      exact ⟨Z', .tail s' h1, e⟩

/-- reducts of `c a ⬝ Z ⬝ c k`. -/
theorem steps_atom2 {a k : Nat} {Z N : GT Nat} (h : GT.Steps (c a ⬝ Z ⬝ c k) N) :
    ∃ Z', GT.Steps Z Z' ∧ N = c a ⬝ Z' ⬝ c k := by
  rcases steps_split h with ⟨F', X', h1, h2, e⟩ | ⟨u, v, X', h1, _, _⟩
  · obtain ⟨Z', hZ, rfl⟩ := steps_atom1 h1
    have := Steps.of_normal h2 (TwinKappa.Free.nf_c k)
    subst this
    exact ⟨Z', hZ, e⟩
  · obtain ⟨Z', _, e⟩ := steps_atom1 h1
    cases e

/-- **(L1) one-argument atom head**: `F ⬝ G ⟶* c b ⬝ Z` forces `F = c b` and `G ⟶* Z`. -/
theorem to_bhead {b : Nat} {T N : GT Nat} (h : GT.Steps T N) :
    ∀ {F G Z : GT Nat}, T = F ⬝ G → N = c b ⬝ Z → F = c b ∧ GT.Steps G Z := by
  induction h with
  | refl t =>
    intro F G Z e1 e2
    subst e1
    injection e2 with e3 e4
    subst e4
    exact ⟨e3, .refl _⟩
  | tail s r ih =>
    intro F G Z e1 e2
    subst e1
    cases s with
    | S_red x y z =>
      obtain ⟨h1, _⟩ := ih rfl e2
      cases h1
    | appL s' =>
      obtain ⟨h1, _⟩ := ih rfl e2
      subst h1
      cases s'
    | appR s' =>
      obtain ⟨h1, h2⟩ := ih rfl e2
      exact ⟨h1, .tail s' h2⟩

/-- **(RT claim)** `F ⬝ (v ⬝ X)` with `X` an application never reduces to `A ⬝ (B ⬝ c k)`. -/
theorem rt_claim {k : Nat} {T N : GT Nat} (h : GT.Steps T N) :
    ∀ {F v X : GT Nat}, T = F ⬝ (v ⬝ X) → (∃ f x, X = f ⬝ x) → ∀ {A B : GT Nat}, N ≠ A ⬝ (B ⬝ c k) := by
  induction h with
  | refl t =>
    intro F v X e hX A B e2
    subst e
    injection e2 with _ e3
    injection e3 with _ e4
    obtain ⟨f, x, rfl⟩ := hX
    cases e4
  | tail s r ih =>
    intro F v X e hX A B
    subst e
    cases s with
    | S_red a b' z => exact ih rfl ⟨_, _, rfl⟩
    | appL s' => exact ih rfl hX
    | appR s' =>
      cases s' with
      | S_red a b' z => exact ih rfl ⟨_, _, rfl⟩
      | appL s'' => exact ih rfl hX
      | appR s'' => exact ih rfl (Step.app_tgt s'')

/-- **Lemma RT (rigid tail)** [kernel; R89 §1.5]: if `p c (q c) ⟶* A (B c)` with `B` free of `c`, then
`q ⟶* B` and `p c ⟶* A`. -/
theorem rt {k : Nat} {p q A B : GT Nat} (hB : cnt k B = 0)
    (h : GT.Steps (p ⬝ c k ⬝ (q ⬝ c k)) (A ⬝ (B ⬝ c k))) : GT.Steps q B ∧ GT.Steps (p ⬝ c k) A := by
  rcases steps_split h with ⟨F', X', h1, h2, e⟩ | ⟨u, v, X', _, h2, h3⟩
  · injection e with e1 e2
    subst e1 e2
    refine ⟨?_, h1⟩
    rcases steps_app_cases h2 with ⟨q', hq', e⟩ | ⟨α, β, _, r⟩
    · injection e with e1 _
      exact e1 ▸ hq'
    · exfalso
      have := two_le r
      simp only [cnt, ↓reduceIte] at this
      omega
  · exact (rt_claim h3 rfl (Steps.app_tgt h2 ⟨q, c k, rfl⟩) rfl).elim

/-- **First S-hnf**: a reduction to a 2-argument S-hnf either starts at one, or passes through a root contraction
`S S B P → S P (B P)` whose components reduce to the final ones. -/
theorem first_hnf {T N : GT Nat} (h : GT.Steps T N) : ∀ {p q : GT Nat}, N = S ⬝ p ⬝ q →
    (∃ p₀ q₀, T = S ⬝ p₀ ⬝ q₀ ∧ GT.Steps p₀ p ∧ GT.Steps q₀ q) ∨
    (∃ B P, GT.Steps T (S ⬝ S ⬝ B ⬝ P) ∧ GT.Steps P p ∧ GT.Steps (B ⬝ P) q) := by
  induction h with
  | refl t => intro p q e; subst e; exact Or.inl ⟨p, q, rfl, .refl _, .refl _⟩
  | tail s r ih =>
    intro p q e
    rcases ih e with ⟨p₀, q₀, e', hp, hq⟩ | ⟨B, P, h1, h2, h3⟩
    · subst e'
      cases s with
      | S_red a b' z => exact Or.inr ⟨_, _, .refl _, hp, hq⟩
      | appL s' =>
        cases s' with
        | appL s'' => cases s''
        | appR s'' => exact Or.inl ⟨_, _, rfl, .tail s'' hp, hq⟩
      | appR s' => exact Or.inl ⟨_, _, rfl, hp, .tail s' hq⟩
    · exact Or.inr ⟨B, P, .tail s h1, h2, h3⟩

/-! ## The side `S (S S) y` -/

/-- every 2-argument S-hnf of `S (S S) y b` is `S Y (b Y')` with `y b ⟶* Y, Y'`. -/
theorem side1_hnf {y p q : GT Nat} (h : GT.Steps (S ⬝ (S ⬝ S) ⬝ y ⬝ c 1) (S ⬝ p ⬝ q)) :
    GT.Steps (y ⬝ c 1) p ∧ ∃ Y', GT.Steps (y ⬝ c 1) Y' ∧ q = c 1 ⬝ Y' := by
  rcases steps_app_cases h with ⟨M', a, e⟩ | ⟨p₀, q₀, a, r⟩
  · obtain ⟨u', v', _, _, rfl⟩ := steps_S2' a
    injection e with e1 _
    injection e1 with e2 _
    cases e2
  · obtain ⟨u', v', hu, hv, e⟩ := steps_S2' a
    injection e with e1 e2
    injection e1 with _ e3
    subst e2 e3
    have hSS := Steps.of_normal hu nf_SS
    subst hSS
    -- r : S S b (q₀ b) ⟶* S p q
    rcases steps_split r with ⟨F', X', h1, h2, e⟩ | ⟨u, v, X', h1, h2, h3⟩
    · obtain ⟨u'', v'', _, _, rfl⟩ := steps_S2' h1
      injection e with e1 _
      injection e1 with e2 _
      cases e2
    · obtain ⟨u'', v'', hu', hv', e⟩ := steps_S2' h1
      injection e with e1 e2
      injection e1 with _ e3
      subst e2 e3
      have h4 := Steps.of_normal hu' TwinKappa.Free.nf_S
      have h5 := Steps.of_normal hv' (TwinKappa.Free.nf_c 1)
      subst h4 h5
      obtain ⟨p', q', hp', hq', e⟩ := steps_S2' h3
      injection e with e1 e2
      injection e1 with _ e3
      subst e2 e3
      obtain ⟨Y', hY', rfl⟩ := steps_atom1 hq'
      have hy : GT.Steps (y ⬝ c 1) X' := (GT.Steps.congL hv).trans h2
      exact ⟨hy.trans hp', Y', hy.trans hY', rfl⟩

/-- `S (S S) y b ⟶* S Y (b Y)` for every reduct `Y` of `y b`. -/
theorem side1_to {y Y : GT Nat} (h : GT.Steps (y ⬝ c 1) Y) :
    GT.Steps (S ⬝ (S ⬝ S) ⬝ y ⬝ c 1) (S ⬝ Y ⬝ (c 1 ⬝ Y)) :=
  (GT.Steps.single (GT.Step.S_red _ _ _)).trans
    ((GT.Steps.single (GT.Step.S_red _ _ _)).trans (GT.Steps.congApp (GT.Steps.congR h) (GT.Steps.congR h)))

/-- **Theorem 2 (b-tail exclusion)** [kernel]: for `y` free of `c 2` with ¬C(y) (no 2-argument S-hnf of
`y b c`), and any `τ` free of `c 2`: if `S (S S) y` and `τ` are twins at arity 2 they are twins at arity 1. -/
theorem thm2 {y τ : GT Nat} (hy : cnt 2 y = 0) (hτ : cnt 2 τ = 0)
    (hC : ∀ u v, ¬ GT.Steps (y ⬝ c 1 ⬝ c 2) (S ⬝ u ⬝ v))
    (h2 : TwinAt 2 (S ⬝ (S ⬝ S) ⬝ y) τ) : TwinAt 1 (S ⬝ (S ⬝ S) ⬝ y) τ := by
  rcases eta (b := 2) (M₁ := S ⬝ (S ⬝ S) ⬝ y ⬝ c 1) (M₂ := τ ⬝ c 1)
    (by simp [cnt] at hy ⊢; omega) (by simp [cnt, hτ]) h2 with
    h | ⟨p₁, q₁, p₂, q₂, a₁, a₂, w, r₁, r₂⟩
  · exact h
  · obtain ⟨hp₁, Y', hY', rfl⟩ := side1_hnf a₁
    -- side 1: the top of `p₁ c (b Y' c)` is never contracted (¬C), so `w = F' (b Y'' c)`
    rcases steps_split r₁ with ⟨F', X', _, h2', e⟩ | ⟨u, v, _, h1', _, _⟩
    · obtain ⟨Y'', hY'', rfl⟩ := steps_atom2 h2'
      subst e
      have hY0 : cnt 2 Y'' = 0 := Steps.cnt_zero (hY'.trans hY'') (by simp [cnt, hy])
      -- side 2: Lemma RT
      obtain ⟨hq₂, _⟩ := rt (k := 2) (B := c 1 ⬝ Y'') (by simp [cnt, hY0]) r₂
      rcases first_hnf a₂ rfl with ⟨p₀, q₀, e0, _, hq0⟩ | ⟨B, P, hBP, hP, hB⟩
      · -- τ b is itself an S-hnf: then q₀ = b, which does not reduce to `b Y''`
        injection e0 with _ e1
        subst e1
        have := Steps.of_normal (hq0.trans hq₂) (TwinKappa.Free.nf_c 1)
        cases this
      · obtain ⟨hB1, hPZ⟩ := to_bhead (hB.trans hq₂) rfl rfl
        subst hB1
        refine ⟨S ⬝ Y'' ⬝ (c 1 ⬝ Y''), side1_to (hY'.trans hY''), ?_⟩
        exact hBP.trans ((GT.Steps.single (GT.Step.S_red _ _ _)).trans
          (GT.Steps.congApp (GT.Steps.congR hPZ) (GT.Steps.congR hPZ)))
    · exact absurd ((GT.Steps.congL hp₁).trans h1') (hC u v)

theorem thm2_symm {y τ : GT Nat} (hy : cnt 2 y = 0) (hτ : cnt 2 τ = 0)
    (hC : ∀ u v, ¬ GT.Steps (y ⬝ c 1 ⬝ c 2) (S ⬝ u ⬝ v))
    (h2 : TwinAt 2 τ (S ⬝ (S ⬝ S) ⬝ y)) : TwinAt 1 τ (S ⬝ (S ⬝ S) ⬝ y) := by
  obtain ⟨w, a, b⟩ := thm2 hy hτ hC (let ⟨w, a, b⟩ := h2; ⟨w, b, a⟩)
  exact ⟨w, b, a⟩

/-! ## Instances and controls -/

def hdq90 : GT Nat → GT Nat
  | .app f _ => hdq90 f
  | t => t

theorem Step.hdq90 {t u : GT Nat} (h : GT.Step t u) {a : Nat} (ht : hdq90 t = c a) : hdq90 u = c a := by
  induction h with
  | S_red x y z =>
    have e : R90T2.hdq90 (S ⬝ x ⬝ y ⬝ z) = S := rfl
    rw [e] at ht; cases ht
  | appL _ ih => exact ih ht
  | appR _ => exact ht

theorem Steps.hdq90 {t u : GT Nat} (h : GT.Steps t u) {a : Nat} (ht : hdq90 t = c a) : hdq90 u = c a := by
  induction h with
  | refl => exact ht
  | tail s _ ih => exact ih (Step.hdq90 s ht)

/-- ¬C(y) holds whenever `y b c` reaches an atom-headed term (confluence). -/
theorem notC_of_atom_head {y T : GT Nat} {a : Nat} (hT : GT.Steps (y ⬝ c 1 ⬝ c 2) T) (ha : hdq90 T = c a) :
    ∀ u v, ¬ GT.Steps (y ⬝ c 1 ⬝ c 2) (S ⬝ u ⬝ v) := by
  intro u v h
  obtain ⟨w, h1, h2⟩ := GT.Steps.confluence hT h
  have := Steps.hdq90 h1 ha
  obtain ⟨u', v', _, _, rfl⟩ := steps_S2' h2
  simp [hdq90] at this

/-- **instance** (closed `y = S S S`): the hypotheses of `thm2` hold — `y b c ⟶ S b (S b) c ⟶ b c (S b c)`. -/
theorem thm2_inst : cnt 2 (S ⬝ S ⬝ S : GT Nat) = 0 ∧
    ∀ u v, ¬ GT.Steps ((S ⬝ S ⬝ S : GT Nat) ⬝ c 1 ⬝ c 2) (S ⬝ u ⬝ v) := by
  refine ⟨by decide, notC_of_atom_head (T := c 1 ⬝ c 2 ⬝ (S ⬝ c 1 ⬝ c 2)) (a := 1) ?_ rfl⟩
  exact (GT.Steps.single (GT.Step.appL (GT.Step.S_red _ _ _))).trans (GT.Steps.single (GT.Step.S_red _ _ _))

/-- **instance of the conclusion** with a concrete partner: `thm2` applied to `y = S S S`, `τ = S (S S) (S S S)`. -/
theorem thm2_app (h2 : TwinAt 2 (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S) : GT Nat)) :
    TwinAt 1 (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S)) (S ⬝ (S ⬝ S) ⬝ (S ⬝ S ⬝ S) : GT Nat) :=
  thm2 thm2_inst.1 (by decide) thm2_inst.2 h2

/-- **control**: ¬C is a real restriction — for the tower `y = S S`, `y b c ⟶ S c (b c)` (C(y) holds). -/
theorem control_tower : GT.Steps ((S ⬝ S : GT Nat) ⬝ c 1 ⬝ c 2) (S ⬝ c 2 ⬝ (c 1 ⬝ c 2)) :=
  GT.Steps.single (GT.Step.S_red _ _ _)

/-- **instance** of `rt` (hypotheses inhabited, with a step inside `q`): `p = c₁`, `q = S S S c₁ ⟶ S c₁ (S c₁) = B`,
`A = c₁ c₂`; `rt` returns `q ⟶* B`. -/
theorem rt_inst : GT.Steps (c 1 ⬝ c 2 ⬝ ((S ⬝ S ⬝ S ⬝ c 1) ⬝ c 2) : GT Nat) (c 1 ⬝ c 2 ⬝ ((S ⬝ c 1 ⬝ (S ⬝ c 1)) ⬝ c 2)) ∧
    GT.Steps (S ⬝ S ⬝ S ⬝ c 1 : GT Nat) (S ⬝ c 1 ⬝ (S ⬝ c 1)) :=
  have h : GT.Steps (c 1 ⬝ c 2 ⬝ ((S ⬝ S ⬝ S ⬝ c 1) ⬝ c 2) : GT Nat) (c 1 ⬝ c 2 ⬝ ((S ⬝ c 1 ⬝ (S ⬝ c 1)) ⬝ c 2)) :=
    GT.Steps.congR (GT.Steps.congL (GT.Steps.single (GT.Step.S_red S S (c 1))))
  ⟨h, (rt (k := 2) (A := c 1 ⬝ c 2) (B := S ⬝ c 1 ⬝ (S ⬝ c 1)) (by decide) h).1⟩

end R90T2
