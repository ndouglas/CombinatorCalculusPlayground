import CombinatorCalculusPlayground.Universality.TwinKappa
import CombinatorCalculusPlayground.Universality.ARBase

/-!
# Stage 564 (promoted from R88's Stage 560 prototype): Lemma A at arity 2 (S-peel) by rigid backward lifting

Over `C45.GT Nat` (S-terms with inert constants; no K). Substituting the rigid normal block `c 1 ⬝ c 2` for the
constant `3` (`bsub`) commutes with reduction forwards (`Steps.bsub_steps`) and lifts backwards (`Steps.lift_sub`): the block
is never part of a redex pattern. It is injective on terms without the constant `1` (`sub_inj`). Hence
`S x₁ c₁ c₂ ↓ S x₂ c₁ c₂ ⟺ x₁ c₂ c₃ ↓ x₂ c₂ c₃` for x₁, x₂ without the constants 1, 3 (`lemmaA2`).
Non-vacuous instance `lemmaA2_inst` (xᵢ = S κᵢ).
-/

namespace R88PeelA
open ARBase
open C45 (GT)
open C45.GT (S c)
open TwinKappa.Free (Join)

local infixl:100 " ⬝ " => C45.GT.app

/-- replace the constant 3 by the block c 1 ⬝ c 2. -/
def bsub : GT Nat → GT Nat
  | .S => .S
  | .c i => if i = 3 then c 1 ⬝ c 2 else c i
  | .app f x => bsub f ⬝ bsub x

/-- the constant 1 does not occur. -/
def noOne : GT Nat → Bool
  | .S => true
  | .c i => i != 1
  | .app f x => noOne f && noOne x

theorem Step.bsub_step {t u : GT Nat} (h : GT.Step t u) : GT.Step (bsub t) (bsub u) := by
  induction h with
  | S_red x y z => exact GT.Step.S_red _ _ _
  | appL _ ih => exact GT.Step.appL ih
  | appR _ ih => exact GT.Step.appR ih

theorem Steps.bsub_steps {t u : GT Nat} (h : GT.Steps t u) : GT.Steps (bsub t) (bsub u) := by
  induction h with
  | refl => exact GT.Steps.refl _
  | tail s _ ih => exact GT.Steps.tail (Step.bsub_step s) ih

theorem sub_eq_S : ∀ {t : GT Nat}, bsub t = S → t = S
  | .S, _ => rfl
  | .c i, h => by
    unfold bsub at h
    split at h <;> cases h
  | .app _ _, h => by cases h

theorem sub_eq_SP {P : GT Nat} : ∀ {t : GT Nat}, bsub t = S ⬝ P → ∃ t₁, t = S ⬝ t₁ ∧ bsub t₁ = P
  | .S, h => by cases h
  | .c i, h => by
    unfold bsub at h
    split at h <;> cases h
  | .app f x, h => by
    simp only [bsub] at h
    injection h with h1 h2
    exact ⟨x, by rw [sub_eq_S h1], h2⟩

theorem sub_eq_SPQ {P Q : GT Nat} : ∀ {t : GT Nat}, bsub t = S ⬝ P ⬝ Q →
    ∃ t₁ t₂, t = S ⬝ t₁ ⬝ t₂ ∧ bsub t₁ = P ∧ bsub t₂ = Q
  | .S, h => by cases h
  | .c i, h => by
    unfold bsub at h
    split at h
    · injection h with h1 _
      cases h1
    · cases h
  | .app f x, h => by
    simp only [bsub] at h
    injection h with h1 h2
    obtain ⟨t₁, e, e1⟩ := sub_eq_SP h1
    exact ⟨t₁, x, by rw [e], e1, h2⟩

/-- **backward lifting** of one step through `bsub`. -/
theorem Step.lift_sub : ∀ {t : GT Nat} {v : GT Nat}, GT.Step (bsub t) v → ∃ u, GT.Step t u ∧ bsub u = v
  | .S, _, h => by cases h
  | .c i, v, h => by
    unfold bsub at h
    split at h
    · cases h with
      | appL h' => cases h'
      | appR h' => cases h'
    · cases h
  | .app f x, v, h => by
    simp only [bsub] at h
    generalize hf : bsub f = F at h
    generalize hx : bsub x = X at h
    cases h with
    | S_red P Q R =>
      obtain ⟨t₁, t₂, rfl, e1, e2⟩ := sub_eq_SPQ hf
      exact ⟨t₁ ⬝ x ⬝ (t₂ ⬝ x), GT.Step.S_red _ _ _, by simp only [bsub]; rw [e1, e2, hx]⟩
    | appL h' =>
      subst hf
      obtain ⟨u, hu, e⟩ := Step.lift_sub h'
      exact ⟨u ⬝ x, GT.Step.appL hu, by simp only [bsub]; rw [e, hx]⟩
    | appR h' =>
      subst hx
      obtain ⟨u, hu, e⟩ := Step.lift_sub h'
      exact ⟨f ⬝ u, GT.Step.appR hu, by simp only [bsub]; rw [e, hf]⟩

theorem Steps.lift_sub {t : GT Nat} {v : GT Nat} (h : GT.Steps (bsub t) v) : ∃ u, GT.Steps t u ∧ bsub u = v := by
  generalize hT : bsub t = T at h
  induction h generalizing t with
  | refl => subst hT; exact ⟨t, GT.Steps.refl _, rfl⟩
  | tail s _ ih =>
    subst hT
    obtain ⟨u, hu, e⟩ := Step.lift_sub s
    obtain ⟨u', hu', e'⟩ := ih e
    exact ⟨u', GT.Steps.tail hu hu', e'⟩

theorem Step.no1 {t u : GT Nat} (h : GT.Step t u) : noOne t = true → noOne u = true := by
  induction h with
  | S_red x y z =>
    intro h1
    simp only [noOne, Bool.and_eq_true] at h1 ⊢
    exact ⟨⟨h1.1.1.2, h1.2⟩, ⟨h1.1.2, h1.2⟩⟩
  | appL _ ih =>
    intro h1
    simp only [noOne, Bool.and_eq_true] at h1 ⊢
    exact ⟨ih h1.1, h1.2⟩
  | appR _ ih =>
    intro h1
    simp only [noOne, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

theorem Steps.no1 {t u : GT Nat} (h : GT.Steps t u) (h1 : noOne t = true) : noOne u = true := by
  induction h with
  | refl => exact h1
  | tail s _ ih => exact ih (Step.no1 s h1)

/-- `bsub` is injective on terms without the constant 1. -/
theorem sub_inj : ∀ {t u : GT Nat}, noOne t = true → noOne u = true → bsub t = bsub u → t = u
  | .S, u, _, _, h => (sub_eq_S h.symm).symm
  | .c i, .S, _, _, h => by unfold bsub at h; split at h <;> cases h
  | .c i, .c j, hi, hj, h => by
    simp only [noOne, bne_iff_ne, ne_eq] at hi hj
    unfold bsub at h
    split at h <;> split at h
    · next h1 h2 => rw [h1, h2]
    · cases h
    · cases h
    · injection h with h; rw [h]
  | .c i, .app f x, hi, hu, h => by
    simp only [noOne, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi hu
    unfold bsub at h
    split at h
    · injection h with h1 h2
      -- bsub f = c 1 forces f to contain 1
      cases f with
      | S => cases h1
      | c k =>
        unfold bsub at h1
        split at h1
        · cases h1
        · injection h1 with e; subst e; exact absurd hu.1 (by decide)
      | app _ _ => cases h1
    · cases h
  | .app f x, .S, _, _, h => by cases h
  | .app f x, .c j, ht, hj, h => by
    simp only [noOne, Bool.and_eq_true, bne_iff_ne, ne_eq] at ht hj
    unfold bsub at h
    split at h
    · injection h with h1 h2
      cases f with
      | S => cases h1
      | c k =>
        unfold bsub at h1
        split at h1
        · cases h1
        · injection h1 with e; subst e; exact absurd ht.1 (by decide)
      | app _ _ => cases h1
    · cases h
  | .app f x, .app g y, ht, hu, h => by
    simp only [noOne, Bool.and_eq_true] at ht hu
    simp only [bsub] at h
    injection h with h1 h2
    rw [sub_inj ht.1 hu.1 h1, sub_inj ht.2 hu.2 h2]

/-- `bsub` fixes terms without the constant 3. -/
def noThree : GT Nat → Bool
  | .S => true
  | .c i => i != 3
  | .app f x => noThree f && noThree x

theorem sub_id : ∀ {t : GT Nat}, noThree t = true → bsub t = t
  | .S, _ => rfl
  | .c i, h => by simp only [noThree, bne_iff_ne, ne_eq] at h; simp [bsub, h]
  | .app f x, h => by
    simp only [noThree, Bool.and_eq_true] at h
    simp only [bsub]; rw [sub_id h.1, sub_id h.2]

theorem join_iff_sub {T₁ T₂ : GT Nat} (h₁ : noOne T₁ = true) (h₂ : noOne T₂ = true) :
    Join (bsub T₁) (bsub T₂) ↔ Join T₁ T₂ := by
  constructor
  · rintro ⟨w, s₁, s₂⟩
    obtain ⟨U₁, a₁, e₁⟩ := Steps.lift_sub s₁
    obtain ⟨U₂, a₂, e₂⟩ := Steps.lift_sub s₂
    have := sub_inj (Steps.no1 a₁ h₁) (Steps.no1 a₂ h₂) (e₁.trans e₂.symm)
    exact ⟨U₁, a₁, this ▸ a₂⟩
  · rintro ⟨w, s₁, s₂⟩
    exact ⟨bsub w, Steps.bsub_steps s₁, Steps.bsub_steps s₂⟩

/-- **Lemma A, arity 2** [kernel]: (S x₁, S x₂) twin at arity 2 ⟺ (x₁, x₂) twin at arity 2. -/
theorem lemmaA2 {x₁ x₂ : GT Nat} (h1 : noOne x₁ = true) (h1' : noOne x₂ = true) (h3 : noThree x₁ = true)
    (h3' : noThree x₂ = true) :
    Join (S ⬝ x₁ ⬝ c 1 ⬝ c 2) (S ⬝ x₂ ⬝ c 1 ⬝ c 2) ↔ Join (x₁ ⬝ c 2 ⬝ c 3) (x₂ ⬝ c 2 ⬝ c 3) := by
  have e₁ : bsub (x₁ ⬝ c 2 ⬝ c 3) = x₁ ⬝ c 2 ⬝ (c 1 ⬝ c 2) := by simp [bsub, sub_id h3]
  have e₂ : bsub (x₂ ⬝ c 2 ⬝ c 3) = x₂ ⬝ c 2 ⬝ (c 1 ⬝ c 2) := by simp [bsub, sub_id h3']
  have n₁ : noOne (x₁ ⬝ c 2 ⬝ c 3) = true := by simp [noOne, h1]
  have n₂ : noOne (x₂ ⬝ c 2 ⬝ c 3) = true := by simp [noOne, h1']
  rw [← join_iff_sub n₁ n₂, e₁, e₂,
    join_of_steps_left (GT.Steps.single (GT.Step.S_red x₁ (c 1) (c 2))), join_comm,
    join_of_steps_left (GT.Steps.single (GT.Step.S_red x₂ (c 1) (c 2))), join_comm]

open TwinKappa.Free in
/-- non-vacuous instance: xᵢ = S κᵢ (κ the kernel twin pair; no constants), the right side holds. -/
theorem lemmaA2_inst : Join (S ⬝ (S ⬝ (κ₁ : GT Nat)) ⬝ c 1 ⬝ c 2) (S ⬝ (S ⬝ κ₂) ⬝ c 1 ⬝ c 2) := by
  rw [lemmaA2 (by decide) (by decide) (by decide) (by decide)]
  exact ⟨κN (c 3) ⬝ (c 2 ⬝ c 3),
    GT.Steps.tail (GT.Step.S_red _ _ _) (GT.Steps.congL (κ₁_app _)),
    GT.Steps.tail (GT.Step.S_red _ _ _) (GT.Steps.congL (κ₂_app _))⟩

end R88PeelA
