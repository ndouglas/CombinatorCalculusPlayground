import CombinatorCalculusPlayground.Universality.C91
import CombinatorCalculusPlayground.Universality.TwinEQ

/-!
# Stage 564 (promoted from R88's Stage 560 prototype): C91 says nothing about twin pairs

`c91` (hnf-bisimilar K-free terms have the same BEKW state) cannot be applied to a twin pair itself: two
hnf-bisimilar K-free *normal* terms (`C91.Lit`) are equal (`lit_eq_of_bisim`), so no hnf bisimulation relates the
two (distinct, normal) sides of a twin pair (`not_bisim_of_ne`). No hypothesis beyond `HnfBisim R`; every quantified
term is K-free (`Lit` terms are K-free, `C91.Lit.kfree`). Instances at the parameter where the hypotheses are used:
`inst_eq` (R = `C91.NFRel`, the tracked witness `C91.HnfBisim.witness`).
-/

namespace R88AR
open Term C91

/-- a K-free literal hnf tree is in normal form. -/
theorem lit_normal {t : Term} (ht : Lit t) : NormalForm t := by
  induction ht with
  | S => rintro ⟨u, h⟩; cases h
  | S1 _ iha =>
    rintro ⟨u, h⟩
    cases h with
    | appL h' => cases h'
    | appR h' => exact iha ⟨_, h'⟩
  | S2 _ _ iha ihb =>
    rintro ⟨u, h⟩
    cases h with
    | appL h' =>
      cases h' with
      | appL h'' => cases h''
      | appR h'' => exact iha ⟨_, h''⟩
    | appR h' => exact ihb ⟨_, h'⟩

/-- hnf-bisimilar literal hnf trees are equal. -/
theorem lit_eq_of_bisim {R : Term → Term → Prop} (hR : HnfBisim R) {t : Term} (ht : Lit t) :
    ∀ {u : Term}, Lit u → R t u → t = u := by
  induction ht with
  | S =>
    intro u hu h
    rcases hR.step _ _ h with ⟨n₁, _⟩ | ⟨_, h₂⟩ | ⟨a, c, h₁, _, _⟩ | ⟨a, b, c, e, h₁, _, _, _⟩
    · exact absurd (n₁ _ (Steps.refl _)) (by decide)
    · exact (lit_normal hu).steps_eq h₂
    · cases (lit_normal Lit.S).steps_eq h₁
    · cases (lit_normal Lit.S).steps_eq h₁
  | @S1 a₀ ha ih =>
    intro u hu h
    rcases hR.step _ _ h with ⟨n₁, _⟩ | ⟨h₁, _⟩ | ⟨a, c, h₁, h₂, hac⟩ | ⟨a, b, c, e, h₁, _, _, _⟩
    · exact absurd (n₁ _ (Steps.refl _)) (by simp [spineLength])
    · cases (lit_normal (Lit.S1 ha)).steps_eq h₁
    · have e1 := (lit_normal (Lit.S1 ha)).steps_eq h₁
      have e2 := (lit_normal hu).steps_eq h₂
      injection e1 with _ e1
      subst e1; subst e2
      cases hu with
      | S1 hc => rw [ih hc hac]
    · cases (lit_normal (Lit.S1 ha)).steps_eq h₁
  | @S2 a₀ b₀ ha hb iha ihb =>
    intro u hu h
    rcases hR.step _ _ h with ⟨n₁, _⟩ | ⟨h₁, _⟩ | ⟨a, c, h₁, _, _⟩ | ⟨a, b, c, e, h₁, h₂, hac, hbe⟩
    · exact absurd (n₁ _ (Steps.refl _)) (by simp [spineLength])
    · cases (lit_normal (Lit.S2 ha hb)).steps_eq h₁
    · cases (lit_normal (Lit.S2 ha hb)).steps_eq h₁
    · have e1 := (lit_normal (Lit.S2 ha hb)).steps_eq h₁
      have e2 := (lit_normal hu).steps_eq h₂
      injection e1 with e1a e1b
      injection e1a with _ e1a
      subst e1a; subst e1b; subst e2
      cases hu with
      | S2 hc he => rw [iha hc hac, ihb he hbe]

/-- no hnf bisimulation relates two distinct literal hnf trees (e.g. the two sides of a twin pair). -/
theorem not_bisim_of_ne {R : Term → Term → Prop} (hR : HnfBisim R) {t u : Term} (ht : Lit t) (hu : Lit u)
    (hne : t ≠ u) : ¬ R t u := fun h => hne (lit_eq_of_bisim hR ht hu h)

/-- instance at the parameter where the hypotheses are used: R = NFRel (tracked witness), t = u = S S. -/
theorem inst_eq : app S S = app S S :=
  lit_eq_of_bisim HnfBisim.witness (Lit.S1 Lit.S) (Lit.S1 Lit.S) (NFRel.refl (Lit.S1 Lit.S))

/-- instance of `not_bisim_of_ne`: NFRel does not relate the distinct literal trees `S` and `S S`. -/
theorem inst_ne : ¬ NFRel S (app S S) :=
  not_bisim_of_ne HnfBisim.witness Lit.S (Lit.S1 Lit.S) (by decide)

end R88AR
