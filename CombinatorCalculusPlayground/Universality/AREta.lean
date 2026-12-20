import CombinatorCalculusPlayground.Universality.TwinKappa
import CombinatorCalculusPlayground.Universality.ARBase

/-!
# Stage 564 (promoted from R88's Stage 560 prototype): Lemma η (η-differences live between 2-argument S-hnfs)

Over `C45.GT α` (S-terms with inert constants; no K, so every term here is K-free): for a constant `b` that does not
occur in `M₁`, `M₂`, if `M₁ b` and `M₂ b` join then either `M₁`, `M₂` join, or both reduce to 2-argument S-hnfs
`S pᵢ qᵢ` with `p₁ b (q₁ b)` and `p₂ b (q₂ b)` joining (`ARBase.eta`, shared by the whole chain). Ingredients: non-erasure (`cnt` never decreases,
`Steps.cnt_le`; a count of 0 stays 0, `Steps.cnt_zero`) and the root split of a reduction of `M b`
(`steps_app_cases`). Non-vacuous instance where the second clause is the only one (`eta_inst`): Mᵢ = S κᵢ c₂ (the
kernel κ twin pair, `TwinKappa.Free.kappa_nfTwin1`), b = c₁ — the two sides are distinct normal forms, so they do not
join, while `Mᵢ c₁` do. Also here: Lemma B at arity 2 (`lemmaB2`, SS-peel) and Lemma 0 at arities 1–3
(`lemma0_Sxy`, `lemma0_Sx`).
-/

namespace R88Eta
open ARBase
open C45 (GT)
open C45.GT (S c)
open TwinKappa.Free (Join)

local infixl:100 " ⬝ " => C45.GT.app

variable {α : Type}

open TwinKappa.Free in
/-- non-vacuous instance: Mᵢ = S κᵢ c₂, b = 1 — distinct normal forms (not joinable), η-twins at b. -/
theorem eta_inst : ¬ Join (S ⬝ (κ₁ : GT Nat) ⬝ c 2) (S ⬝ κ₂ ⬝ c 2) ∧
    ∃ p₁ q₁ p₂ q₂ : GT Nat, GT.Steps (S ⬝ κ₁ ⬝ c 2) (S ⬝ p₁ ⬝ q₁) ∧ GT.Steps (S ⬝ κ₂ ⬝ c 2) (S ⬝ p₂ ⬝ q₂) ∧
      Join (p₁ ⬝ c 1 ⬝ (q₁ ⬝ c 1)) (p₂ ⬝ c 1 ⬝ (q₂ ⬝ c 1)) := by
  have hne : ¬ Join (S ⬝ (κ₁ : GT Nat) ⬝ c 2) (S ⬝ κ₂ ⬝ c 2) := fun hj => by
    have e := hj.eq_of_normal (nf_SAB (K₁_nf nf_S) (nf_c 2)) (nf_SAB (K₂_nf nf_S) (nf_c 2))
    injection e with e1 _
    injection e1 with _ e2
    exact K_ne_term S e2
  have hj : Join (S ⬝ (κ₁ : GT Nat) ⬝ c 2 ⬝ c 1) (S ⬝ κ₂ ⬝ c 2 ⬝ c 1) :=
    ⟨κN (c 1) ⬝ (c 2 ⬝ c 1),
     GT.Steps.tail (GT.Step.S_red _ _ _) (GT.Steps.congL (κ₁_app _)),
     GT.Steps.tail (GT.Step.S_red _ _ _) (GT.Steps.congL (κ₂_app _))⟩
  have z₁ : cnt 1 (S ⬝ (κ₁ : GT Nat) ⬝ c 2) = 0 := by decide
  have z₂ : cnt 1 (S ⬝ (κ₂ : GT Nat) ⬝ c 2) = 0 := by decide
  rcases eta z₁ z₂ hj with h | h
  · exact absurd h hne
  · exact ⟨hne, h⟩

end R88Eta


/-! ## Lemma B at arity 2 (SS-peel): `S S X₁ c₁ c₂ ↓ S S X₂ c₁ c₂ ⟺ X₁ c₁ c₂ ↓ X₂ c₁ c₂` -/

namespace R88Eta
open ARBase
open C45 (GT)
open C45.GT (S c)
open TwinKappa.Free (Join)

local infixl:100 " ⬝ " => C45.GT.app

variable {α : Type}

/-- reducts of a rigid head `c a ⬝ c b ⬝ M` only reduce `M`. -/
theorem steps_rigid {a b : α} {N : GT α} : ∀ {M : GT α}, GT.Steps (c a ⬝ c b ⬝ M) N →
    ∃ M', GT.Steps M M' ∧ N = c a ⬝ c b ⬝ M' := by
  intro M h
  generalize hT : c a ⬝ c b ⬝ M = T at h
  induction h generalizing M with
  | refl => subst hT; exact ⟨M, GT.Steps.refl _, rfl⟩
  | tail s rest ih =>
    subst hT
    cases s with
    | appL s' =>
      cases s' with
      | appL s'' => cases s''
      | appR s'' => cases s''
    | appR s' =>
      obtain ⟨M', h1, h2⟩ := ih rfl
      exact ⟨M', GT.Steps.tail s' h1, h2⟩

theorem join_rigid {a b : α} {M₁ M₂ : GT α} : Join (c a ⬝ c b ⬝ M₁) (c a ⬝ c b ⬝ M₂) ↔ Join M₁ M₂ := by
  constructor
  · rintro ⟨w, h₁, h₂⟩
    obtain ⟨M₁', a₁, e₁⟩ := steps_rigid h₁
    obtain ⟨M₂', a₂, e₂⟩ := steps_rigid h₂
    rw [e₁] at e₂
    injection e₂ with _ e
    exact ⟨M₁', a₁, e ▸ a₂⟩
  · rintro ⟨w, h₁, h₂⟩
    exact ⟨c a ⬝ c b ⬝ w, GT.Steps.congR h₁, GT.Steps.congR h₂⟩

theorem ss_steps (X : GT α) (a b : α) : GT.Steps (S ⬝ S ⬝ X ⬝ c a ⬝ c b) (c a ⬝ c b ⬝ (X ⬝ c a ⬝ c b)) :=
  GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) (GT.Steps.single (GT.Step.S_red _ _ _))

/-- **Lemma B, arity 2** [kernel]. -/
theorem lemmaB2 (X₁ X₂ : GT α) (a b : α) :
    Join (S ⬝ S ⬝ X₁ ⬝ c a ⬝ c b) (S ⬝ S ⬝ X₂ ⬝ c a ⬝ c b) ↔ Join (X₁ ⬝ c a ⬝ c b) (X₂ ⬝ c a ⬝ c b) := by
  rw [join_of_steps_left (ss_steps X₁ a b)]
  have sym : ∀ t u : GT α, Join t u ↔ Join u t := fun t u =>
    ⟨fun ⟨w, h₁, h₂⟩ => ⟨w, h₂, h₁⟩, fun ⟨w, h₁, h₂⟩ => ⟨w, h₂, h₁⟩⟩
  rw [sym, join_of_steps_left (ss_steps X₂ a b), sym, join_rigid]

open TwinKappa.Free in
/-- non-vacuous instance: Xᵢ = S κᵢ (κ the kernel twin pair); the right side of `lemmaB2` holds, so the left does. -/
theorem lemmaB2_inst : Join (S ⬝ S ⬝ (S ⬝ (κ₁ : GT Nat)) ⬝ c 1 ⬝ c 2) (S ⬝ S ⬝ (S ⬝ κ₂) ⬝ c 1 ⬝ c 2) := by
  rw [lemmaB2]
  exact ⟨κN (c 2) ⬝ (c 1 ⬝ c 2),
    GT.Steps.tail (GT.Step.S_red _ _ _) (GT.Steps.congL (κ₁_app _)),
    GT.Steps.tail (GT.Step.S_red _ _ _) (GT.Steps.congL (κ₂_app _))⟩

end R88Eta


/-! ## Lemma 0 at arities 1–3 (S has no twin partner), by counting constants -/

namespace R88Eta
open ARBase
open C45 (GT)
open C45.GT (S c)
open TwinKappa.Free (Join Normal nf_S nf_c nf_SA nf_SAB nf_cA nf_app_of_hd)

local infixl:100 " ⬝ " => C45.GT.app

/-- constant-free terms. -/
def cfree : GT Nat → Bool
  | .S => true
  | .c _ => false
  | .app f x => cfree f && cfree x

theorem cnt_cfree {b : Nat} : ∀ {t : GT Nat}, cfree t = true → cnt b t = 0
  | .S, _ => rfl
  | .c _, h => by cases h
  | .app f x, h => by
    simp only [cfree, Bool.and_eq_true] at h
    simp only [cnt, cnt_cfree h.1, cnt_cfree h.2]

/-- a term joinable with a normal term reduces to it. -/
theorem steps_of_join_normal {t n : GT Nat} (h : Join t n) (hn : Normal n) : GT.Steps t n := by
  obtain ⟨w, h₁, h₂⟩ := h
  rw [hn.steps_eq h₂]
  exact h₁

theorem nf_c1c3_c2c3 : Normal (c 1 ⬝ c 3 ⬝ (c 2 ⬝ c 3) : GT Nat) :=
  nf_app_of_hd (nf_cA (nf_c 3)) (nf_cA (nf_c 3)) rfl

/-- after a step, a normal common reduct is still reached (confluence). -/
theorem steps_after {t t' n : GT Nat} (s : GT.Step t t') (h : Join t n) (hn : Normal n) : GT.Steps t' n := by
  have h1 := steps_of_join_normal h hn
  obtain ⟨z, hz₁, hz₂⟩ := GT.Steps.confluence (GT.Steps.single s) h1
  rw [← hn.steps_eq hz₂] at hz₁
  exact hz₁

/-- the count argument: a step to a term with `k` occurrences of `b` cannot be joined with a normal term with fewer. -/
theorem no_join_count {t t' n : GT Nat} {b : Nat} (s : GT.Step t t') (hn : Normal n) (hc : cnt b n < cnt b t') :
    ¬ Join t n := fun h => by
  have := Steps.cnt_le (b := b) (steps_after s h hn)
  omega

theorem nf_Sc1 : Normal (S ⬝ c 1 : GT Nat) := nf_SA (nf_c 1)
theorem nf_Sc1c2 : Normal (S ⬝ c 1 ⬝ c 2 : GT Nat) := nf_SAB (nf_c 1) (nf_c 2)

/-- **Lemma 0, arities 1–3** [kernel]: a constant-free side `S x y` never joins `S` at arity 1, 2, 3
(`S c₁ c₂ c₃` is represented by its normal form `c₁ c₃ (c₂ c₃)`). Count of `c 1`: 2 against 1. -/
theorem lemma0_Sxy (x y : GT Nat) (hx : cfree x = true) (hy : cfree y = true) :
    ¬ Join (S ⬝ x ⬝ y ⬝ c 1) (S ⬝ c 1) ∧ ¬ Join (S ⬝ x ⬝ y ⬝ c 1 ⬝ c 2) (S ⬝ c 1 ⬝ c 2) ∧
    ¬ Join (S ⬝ x ⬝ y ⬝ c 1 ⬝ c 2 ⬝ c 3) (c 1 ⬝ c 3 ⬝ (c 2 ⬝ c 3)) := by
  have zx := cnt_cfree (b := 1) hx
  have zy := cnt_cfree (b := 1) hy
  refine ⟨no_join_count (b := 1) (GT.Step.S_red _ _ _) nf_Sc1 ?_,
    no_join_count (b := 1) (GT.Step.appL (GT.Step.S_red _ _ _)) nf_Sc1c2 ?_,
    no_join_count (b := 1) (GT.Step.appL (GT.Step.appL (GT.Step.S_red _ _ _))) nf_c1c3_c2c3 ?_⟩ <;>
    simp [cnt, zx, zy]

/-- **Lemma 0, the side `S x`** [kernel]: at arity 1 two distinct normal terms; at arities 2, 3 the count of
`c 2` is 2 against 1. -/
theorem lemma0_Sx (x : GT Nat) (hx : cfree x = true) (hn : Normal x) :
    ¬ Join (S ⬝ x ⬝ c 1) (S ⬝ c 1) ∧ ¬ Join (S ⬝ x ⬝ c 1 ⬝ c 2) (S ⬝ c 1 ⬝ c 2) ∧
    ¬ Join (S ⬝ x ⬝ c 1 ⬝ c 2 ⬝ c 3) (c 1 ⬝ c 3 ⬝ (c 2 ⬝ c 3)) := by
  have zx := cnt_cfree (b := 2) hx
  refine ⟨fun h => ?_, no_join_count (b := 2) (GT.Step.S_red _ _ _) nf_Sc1c2 ?_,
    no_join_count (b := 2) (GT.Step.appL (GT.Step.S_red _ _ _)) nf_c1c3_c2c3 ?_⟩
  · have e := h.eq_of_normal (nf_SAB hn (nf_c 1)) nf_Sc1
    cases e
  all_goals simp [cnt, zx]

/-- `S c₁ c₂ c₃` reduces to the normal form used above (so joining with either is the same). -/
theorem S3_steps : GT.Steps (S ⬝ c 1 ⬝ c 2 ⬝ c 3 : GT Nat) (c 1 ⬝ c 3 ⬝ (c 2 ⬝ c 3)) :=
  GT.Steps.single (GT.Step.S_red _ _ _)

/-- instance: the hypotheses are met by `x = y = S` (and `x = S` normal). -/
theorem lemma0_inst : ¬ Join (S ⬝ S ⬝ S ⬝ c 1 ⬝ c 2) (S ⬝ c 1 ⬝ c 2 : GT Nat) ∧
    ¬ Join (S ⬝ S ⬝ c 1 ⬝ c 2) (S ⬝ c 1 ⬝ c 2 : GT Nat) :=
  ⟨(lemma0_Sxy S S rfl rfl).2.1, (lemma0_Sx S rfl nf_S).2.1⟩

end R88Eta
