import CombinatorCalculusPlayground.Universality.TwinKappa
import CombinatorCalculusPlayground.Universality.ARBase

/-!
# Stage 564 (promoted from R89's Stage 561 prototype): Lemma η₂ (count refinement of Lemma η) and the SS-spine exclusion

Over `C45.GT Nat` (S-terms with inert constants; no K).

* **Lemma η₂** (`er`): if `M₁`, `M₂` do not contain the constant `b` and `M₁ b`, `M₂ b` have a common reduct with at
  most two occurrences of `b`, then `M₁`, `M₂` join. (Ingredients: the root split of a reduction of `F ⬝ X`
  (`steps_split`), the root split of `M ⬝ c b` (`steps_app_cases`), non-erasure (`cnt` never decreases).)
* **Corollary** (`strict2_cnt3`): for a pair strict at arity 2 (twins at 2, not at 1), every common reduct of
  `τᵢ c₁ c₂` has at least three occurrences of `c₂`.
* **SS-spine exclusion** (`no_strict_lss`): if the first-argument spine of `x` ends in `S S v` (`LSS x`), then
  `(S x y) c₁` head-reduces to a `c₁`-headed term, so it has no 2-argument S-hnf and (by Lemma η) `S x y` is in no
  pair strict at arity 2.
* Controls: `er_inst` (hypotheses inhabited), `control_kappa` (the kernel κ η-twins `S κᵢ c₂` at atom `c₁` are not
  joinable, their applications join, and the common reduct has ≥ 3 occurrences of `c₁`: Lemma η₂'s bound is not vacuous).
-/

namespace R89E2
open ARBase
open C45 (GT)
open C45.GT (S c)
open TwinKappa.Free (Join TwinAt appN Normal κ₁ κ₂ κN κ₁_app κ₂_app nf_SAB K₁_nf K₂_nf nf_S nf_c K_ne_term)

local infixl:100 " ⬝ " => C45.GT.app

/-- `M b ⟶* N` with at most one occurrence of `b` in `N`: no root contraction. -/
theorem one_shape {b : Nat} {M N : GT Nat} (h : GT.Steps (M ⬝ c b) N) (hN : cnt b N ≤ 1) :
    ∃ M', GT.Steps M M' ∧ N = M' ⬝ c b := by
  rcases steps_app_cases h with h1 | ⟨p, q, _, r⟩
  · exact h1
  · exfalso; have := two_le r; omega

/-- **the shape of `M b ⟶* N` when `N` has at most two occurrences of `b`.** -/
theorem two_shape {b : Nat} {M N : GT Nat} (h : GT.Steps (M ⬝ c b) N) (hN : cnt b N ≤ 2) :
    (∃ M', GT.Steps M M' ∧ N = M' ⬝ c b) ∨
    (∃ p q, GT.Steps M (S ⬝ p ⬝ q) ∧ N = p ⬝ c b ⬝ (q ⬝ c b)) := by
  rcases steps_app_cases h with h1 | ⟨p, q, a, r⟩
  · exact Or.inl h1
  · right
    rcases steps_split r with ⟨F', X', h1, h2, e⟩ | ⟨u, v, X', h1, h2, h3⟩
    · subst e
      have cF := Steps.cnt_le (b := b) h1
      have cX := Steps.cnt_le (b := b) h2
      simp only [cnt, ↓reduceIte] at cF cX hN
      obtain ⟨p', hp, rfl⟩ := one_shape h1 (by omega)
      obtain ⟨q', hq, rfl⟩ := one_shape h2 (by omega)
      exact ⟨p', q', a.trans (GT.Steps.congApp (GT.Steps.congR hp) hq), rfl⟩
    · exfalso
      have c1 := Steps.cnt_le (b := b) h1
      have c2 := Steps.cnt_le (b := b) h2
      have c3 := Steps.cnt_le (b := b) h3
      simp only [cnt, ↓reduceIte] at c1 c2 c3
      omega

/-- **Lemma η₂ (count refinement)** [kernel]. -/
theorem er {b : Nat} {M₁ M₂ N : GT Nat} (h₁ : cnt b M₁ = 0) (h₂ : cnt b M₂ = 0)
    (s₁ : GT.Steps (M₁ ⬝ c b) N) (s₂ : GT.Steps (M₂ ⬝ c b) N) (hN : cnt b N ≤ 2) : Join M₁ M₂ := by
  rcases two_shape s₁ hN with ⟨M₁', a₁, e₁⟩ | ⟨p₁, q₁, a₁, e₁⟩ <;>
    rcases two_shape s₂ hN with ⟨M₂', a₂, e₂⟩ | ⟨p₂, q₂, a₂, e₂⟩
  · rw [e₁] at e₂
    injection e₂ with e _
    exact ⟨M₁', a₁, e ▸ a₂⟩
  · exfalso
    rw [e₁] at e₂
    injection e₂ with e _
    have z := Steps.cnt_zero a₁ h₁
    rw [e] at z
    simp only [cnt, ↓reduceIte] at z
    omega
  · exfalso
    rw [e₁] at e₂
    injection e₂ with e _
    have z := Steps.cnt_zero a₂ h₂
    rw [← e] at z
    simp only [cnt, ↓reduceIte] at z
    omega
  · rw [e₁] at e₂
    injection e₂ with e e'
    injection e with e _
    injection e' with e' _
    subst e e'
    exact ⟨S ⬝ p₁ ⬝ q₁, a₁, a₂⟩

/-- **Corollary**: a pair strict at arity 2 has ≥ 3 occurrences of `c 2` in every common reduct at arity 2. -/
theorem strict2_cnt3 {τ₁ τ₂ w : GT Nat} (z₁ : cnt 2 τ₁ = 0) (z₂ : cnt 2 τ₂ = 0) (hs : ¬ TwinAt 1 τ₁ τ₂)
    (w₁ : GT.Steps (appN τ₁ 2) w) (w₂ : GT.Steps (appN τ₂ 2) w) : 3 ≤ cnt 2 w := by
  rcases Nat.lt_or_ge (cnt 2 w) 3 with h | h
  · exfalso
    apply hs
    exact er (b := 2) (M₁ := τ₁ ⬝ c 1) (M₂ := τ₂ ⬝ c 1) (by simp [cnt, z₁]) (by simp [cnt, z₂]) w₁ w₂ (by omega)
  · exact h

/-! ## SS-spine exclusion -/

/-- the first-argument spine of `x` ends in `S S v`. -/
inductive LSS : GT Nat → Prop
  | base (v : GT Nat) : LSS (S ⬝ S ⬝ v)
  | step {u : GT Nat} (v : GT Nat) : LSS u → LSS (S ⬝ u ⬝ v)

/-- the leftmost leaf. -/
def hd : GT Nat → GT Nat
  | .app f _ => hd f
  | t => t

theorem Step.hd {t u : GT Nat} (h : GT.Step t u) {a : Nat} (ht : hd t = c a) : hd u = c a := by
  induction h with
  | S_red x y z =>
    have e : R89E2.hd (S ⬝ x ⬝ y ⬝ z) = S := rfl
    rw [e] at ht; cases ht
  | appL _ ih => exact ih ht
  | appR _ => exact ht

theorem Steps.hd {t u : GT Nat} (h : GT.Steps t u) {a : Nat} (ht : hd t = c a) : hd u = c a := by
  induction h with
  | refl => exact ht
  | tail s _ ih => exact ih (Step.hd s ht)

theorem hd_apps : ∀ (t : GT Nat) (L : List (GT Nat)), hd (apps t L) = hd t
  | _, [] => rfl
  | t, r :: rs => by show hd (apps (t ⬝ r) rs) = hd t; rw [hd_apps _ rs]; rfl

theorem head_atom : ∀ {z : GT Nat}, LSS z → ∀ (W : GT Nat) (Ws : List (GT Nat)),
    ∃ T, GT.Steps (apps (z ⬝ c 1 ⬝ W) Ws) T ∧ hd T = c 1 := by
  intro z hz
  induction hz with
  | base v =>
    intro W Ws
    refine ⟨apps (c 1 ⬝ W ⬝ (v ⬝ c 1 ⬝ W)) Ws, Steps.apps ?_ Ws, by rw [hd_apps]; rfl⟩
    exact (GT.Steps.single (GT.Step.S_red S v (c 1))).congL.trans (GT.Steps.single (GT.Step.S_red _ _ _))
  | @step u v _ ih =>
    intro W Ws
    obtain ⟨T, hT, hh⟩ := ih (v ⬝ c 1) (W :: Ws)
    exact ⟨T, (Steps.apps (GT.Steps.single (GT.Step.S_red u v (c 1))).congL Ws).trans hT, hh⟩

/-- `S x y c₁` (with `LSS x`) has no 2-argument S-hnf. -/
theorem no_hnf2 {x y : GT Nat} (hl : LSS x) {p q : GT Nat} : ¬ GT.Steps (S ⬝ x ⬝ y ⬝ c 1) (S ⬝ p ⬝ q) := by
  intro h
  obtain ⟨T, hT, hh⟩ := head_atom hl (y ⬝ c 1) []
  have hT' : GT.Steps (S ⬝ x ⬝ y ⬝ c 1) T := (GT.Steps.single (GT.Step.S_red x y (c 1))).trans hT
  obtain ⟨w, a, b⟩ := GT.Steps.confluence hT' h
  have h1 := Steps.hd a hh
  obtain ⟨u', v', rfl⟩ := steps_S2 b
  simp [hd] at h1

/-- **SS-spine exclusion** [kernel]: `S x y` with `LSS x` is in no pair strict at arity 2 (either side). -/
theorem no_strict_lss {x y τ : GT Nat} (hl : LSS x) (z₁ : cnt 2 (S ⬝ x ⬝ y) = 0) (z₂ : cnt 2 τ = 0)
    (h2 : TwinAt 2 (S ⬝ x ⬝ y) τ) : TwinAt 1 (S ⬝ x ⬝ y) τ := by
  rcases eta (b := 2) (M₁ := S ⬝ x ⬝ y ⬝ c 1) (M₂ := τ ⬝ c 1) (by simp [cnt] at z₁ ⊢; omega)
    (by simp [cnt, z₂]) h2 with h | ⟨p₁, q₁, _, _, a₁, _, _⟩
  · exact h
  · exact absurd a₁ (no_hnf2 hl)

/-! ## Controls and instances -/

/-- hypotheses of `er` inhabited with a root contraction: `M = S c₁ c₁`, `N = c₁ c₂ (c₁ c₂)`. -/
theorem er_inst : Join (S ⬝ c 1 ⬝ c 1 : GT Nat) (S ⬝ c 1 ⬝ c 1) ∧
    GT.Steps (S ⬝ c 1 ⬝ c 1 ⬝ c 2 : GT Nat) (c 1 ⬝ c 2 ⬝ (c 1 ⬝ c 2)) ∧ cnt 2 (c 1 ⬝ c 2 ⬝ (c 1 ⬝ c 2)) ≤ 2 :=
  ⟨⟨_, .refl _, .refl _⟩, .single (GT.Step.S_red _ _ _), by decide⟩

/-- control: the κ η-twins (`S κᵢ c₂` at atom `c₁`) do not join, their applications join, and the common reduct
has ≥ 3 occurrences of `c₁` — as Lemma η₂ requires. -/
theorem control_kappa : ¬ Join (S ⬝ (κ₁ : GT Nat) ⬝ c 2) (S ⬝ κ₂ ⬝ c 2) ∧
    GT.Steps (S ⬝ (κ₁ : GT Nat) ⬝ c 2 ⬝ c 1) (κN (c 1) ⬝ (c 2 ⬝ c 1)) ∧
    GT.Steps (S ⬝ (κ₂ : GT Nat) ⬝ c 2 ⬝ c 1) (κN (c 1) ⬝ (c 2 ⬝ c 1)) ∧
    3 ≤ cnt 1 (κN (c 1) ⬝ (c 2 ⬝ c 1) : GT Nat) := by
  refine ⟨fun hj => ?_, ?_, ?_, by decide⟩
  · have e := hj.eq_of_normal (nf_SAB (K₁_nf nf_S) (nf_c 2)) (nf_SAB (K₂_nf nf_S) (nf_c 2))
    injection e with e1 _
    injection e1 with _ e2
    exact K_ne_term S e2
  · exact GT.Steps.tail (GT.Step.S_red _ _ _) (GT.Steps.congL (κ₁_app _))
  · exact GT.Steps.tail (GT.Step.S_red _ _ _) (GT.Steps.congL (κ₂_app _))

/-- instance of `no_strict_lss`'s hypothesis `LSS`: x = S S S (R88's hand case). -/
theorem lss_inst : LSS (S ⬝ S ⬝ S) ∧ ¬ ∃ p q, GT.Steps (S ⬝ (S ⬝ S ⬝ S) ⬝ S ⬝ c 1) (S ⬝ p ⬝ q) :=
  ⟨.base S, fun ⟨_, _, h⟩ => no_hnf2 (.base S) h⟩

end R89E2
