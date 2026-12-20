import CombinatorCalculusPlayground.Universality.AREta2
import CombinatorCalculusPlayground.Universality.ARThm2
import CombinatorCalculusPlayground.Universality.ARPropT
import CombinatorCalculusPlayground.Universality.ARC101

/-!
# Stage 564 (promoted from the Stage 563 reviewer's `CellSxy.lean`): the (Sxy, Sxy) cell of arity collapse

For closed `x₁, y₁, x₂, y₂` (`ARBase.Cl`), `xᵢ ≠ S`, distinct sides, twins at arity 2 and both sides in the η-case
at arity 2 (`S xᵢ yᵢ c₁ ⟶* S p q`), the pair is `¬¬`-twin at arity 1 (`cellSxy`). Pieces: Lemma η₂ (`R89E2.er`) when
the common reduct has ≤ 2 copies of `c₂` (the count is decidable); otherwise Theorem 2 both orders
(`R90T2.thm2`, `thm2_symm`) give condition (iii) of C101 on each side, C101 (`R91C.c101`) makes both sides tower
sides `S tᵢ tⱼ`, and Proposition T (`R90PT.propT`) says distinct tower sides are not twins at arity 2. The conclusion
is the double negation (the case split "twin at 1 or not" is the only classical step; with conservation it is
decidable, `ARCollapse`). Non-vacuity, piecewise (`cellSxy_hyps`): at the equal sides x = S S, y = S every hypothesis
but distinctness holds, and the distinct tower sides S (S S) S, S (S (S S)) S meet every hypothesis but the twin law
(which Proposition T refutes). Jointly: `ARCollapse.cellSxy_joint` (x₁ = x₂ = S S, yᵢ = κᵢ meets every hypothesis at
once; stated downstream, where κ's closedness and arity-1 law are at hand).
-/

namespace ARCell
open ARBase
open C45 (GT)
open C45.GT (S c)
open TwinKappa.Free (Join TwinAt appN)

local infixl:100 " ⬝ " => C45.GT.app

theorem twr_eq : ∀ n, R91C.twr91 n = R90PT.twr90 n
  | 0 => rfl
  | n + 1 => by simp only [R91C.twr91, R90PT.twr90, twr_eq n]

theorem side_eq {i j : Nat} (hi : i = 1 ∨ i = 2 ∨ i = 3) :
    S ⬝ R91C.twr91 i ⬝ R91C.twr91 j = R90PT.sideT (i - 1) j := by
  rcases hi with rfl | rfl | rfl <;> simp [R90PT.sideT, R90PT.famA, R90PT.famB, R90PT.famC, twr_eq]

/-- **the (Sxy, Sxy) cell** [kernel]: all pieces over `GT Nat`. -/
theorem cellSxy {x₁ y₁ x₂ y₂ : GT Nat} (ax₁ : Cl x₁) (ay₁ : Cl y₁) (ax₂ : Cl x₂) (ay₂ : Cl y₂)
    (n₁ : x₁ ≠ S) (n₂ : x₂ ≠ S) (hne : S ⬝ x₁ ⬝ y₁ ≠ S ⬝ x₂ ⬝ y₂)
    (h2 : TwinAt 2 (S ⬝ x₁ ⬝ y₁) (S ⬝ x₂ ⬝ y₂))
    (e₁ : ∃ p q, GT.Steps (S ⬝ x₁ ⬝ y₁ ⬝ c 1) (S ⬝ p ⬝ q))
    (e₂ : ∃ p q, GT.Steps (S ⬝ x₂ ⬝ y₂ ⬝ c 1) (S ⬝ p ⬝ q)) :
    ¬¬ TwinAt 1 (S ⬝ x₁ ⬝ y₁) (S ⬝ x₂ ⬝ y₂) := by
  intro hn1
  obtain ⟨w, s₁, s₂⟩ := h2
  have s₁' : GT.Steps (S ⬝ x₁ ⬝ y₁ ⬝ c 1 ⬝ c 2) w := s₁
  have s₂' : GT.Steps (S ⬝ x₂ ⬝ y₂ ⬝ c 1 ⬝ c 2) w := s₂
  by_cases hw : cnt 2 w ≤ 2
  · apply hn1
    exact R89E2.er (b := 2) (M₁ := S ⬝ x₁ ⬝ y₁ ⬝ c 1) (M₂ := S ⬝ x₂ ⬝ y₂ ⬝ c 1)
      (by simp [cnt, cnt_Cl ax₁, cnt_Cl ay₁]) (by simp [cnt, cnt_Cl ax₂, cnt_Cl ay₂]) s₁' s₂' hw
  · have hw3 : 3 ≤ cnt 2 w := by omega
    have iii₁ : x₁ = S ⬝ S → ¬¬ ∃ u v, GT.Steps (y₁ ⬝ c 1 ⬝ c 2) (S ⬝ u ⬝ v) := by
      intro hx hC
      subst hx
      exact hn1 (R90T2.thm2 (cnt_Cl ay₁) (by simp [cnt, cnt_Cl ax₂, cnt_Cl ay₂])
        (fun u v h => hC ⟨u, v, h⟩) ⟨w, s₁, s₂⟩)
    have iii₂ : x₂ = S ⬝ S → ¬¬ ∃ u v, GT.Steps (y₂ ⬝ c 1 ⬝ c 2) (S ⬝ u ⬝ v) := by
      intro hx hC
      subst hx
      exact hn1 (R90T2.thm2_symm (cnt_Cl ay₂) (by simp [cnt, cnt_Cl ax₁, cnt_Cl ay₁])
        (fun u v h => hC ⟨u, v, h⟩) ⟨w, s₁, s₂⟩)
    obtain ⟨i, j, hi, rfl, rfl⟩ := R91C.c101 ax₁ ay₁ n₁ e₁ ⟨w, s₁', hw3⟩ iii₁
    obtain ⟨i', j', hi', rfl, rfl⟩ := R91C.c101 ax₂ ay₂ n₂ e₂ ⟨w, s₂', hw3⟩ iii₂
    have hT : TwinAt 2 (R90PT.sideT (i - 1) j) (R90PT.sideT (i' - 1) j') := by
      rw [← side_eq hi, ← side_eq hi']; exact ⟨w, s₁, s₂⟩
    obtain ⟨e1, e2⟩ := R90PT.propT (by omega) (by omega) hT
    apply hne
    have : i = i' := by omega
    subst this e2; rfl

/-- non-vacuity of `cellSxy`'s hypotheses (see the module docstring). -/
theorem cellSxy_hyps :
    (Cl (S ⬝ S : GT Nat) ∧ Cl (S : GT Nat) ∧ (S ⬝ S : GT Nat) ≠ S ∧
      TwinAt 2 (S ⬝ (S ⬝ S) ⬝ S) (S ⬝ (S ⬝ S) ⬝ S) ∧ ∃ p q, GT.Steps (S ⬝ (S ⬝ S) ⬝ S ⬝ c 1 : GT Nat) (S ⬝ p ⬝ q)) ∧
    (Cl (S ⬝ (S ⬝ S) : GT Nat) ∧ (S ⬝ (S ⬝ S) : GT Nat) ≠ S ∧
      (S ⬝ (S ⬝ S) ⬝ S : GT Nat) ≠ S ⬝ (S ⬝ (S ⬝ S)) ⬝ S ∧
      ∃ p q, GT.Steps (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S ⬝ c 1 : GT Nat) (S ⬝ p ⬝ q)) :=
  ⟨⟨⟨trivial, trivial⟩, trivial, by decide, ⟨_, .refl _, .refl _⟩,
      ⟨_, _, .tail (.S_red _ _ _) (.tail (.S_red _ _ _) (.refl _))⟩⟩,
    ⟨⟨trivial, trivial, trivial⟩, by decide, by decide,
      ⟨_, _, .tail (.S_red _ _ _) (.tail (.S_red _ _ _) (.tail (.S_red _ _ _) (.refl _)))⟩⟩⟩

end ARCell
