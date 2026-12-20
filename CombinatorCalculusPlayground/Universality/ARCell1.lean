import CombinatorCalculusPlayground.Universality.TwinKappa
import CombinatorCalculusPlayground.Universality.ARBase

/-!
# Stage 564 (promoted from R89's Stage 561 prototype): the cell (Sx, Sxy) of Corollary 5 is empty — at every arity

Over `C45.GT Nat` (S-terms with inert constants; no K). Atoms: `b = c 1`, `c = c 2` (the free atoms of `appN`).

* **Guardedness** (`Gd`): every occurrence of `c 1` has at least one argument and its first argument is exactly `c 2`.
  It is preserved by every step (`Step.gd`, `Steps.gd`).
* **Bad occurrence** (`Bd`): some subterm `c 1 ⬝ w` has `c 1` inside `w`. Preserved by every step (`Steps.bd`,
  non-erasure `cnt_le`), and incompatible with guardedness (`not_bd_of_gd`).
* **Head analysis** (`head_bad`): for `z` of left-spine shape (`LSp`: `S`, `S u`, `S u v` with `LSp u`),
  `z b W W⃗ R⃗` reaches a bad term whenever `W, W⃗` contain `b` and (`z ≠ S` or `W⃗ ≠ []`).
* **Theorem `cell1`**: for pure `x` (no constants), any `y'`, and `x'` with `LSp x'` and `x' ≠ S`, the pair `(S x, S x' y')` is a
  twin at **no** arity: `¬ TwinAt n (S ⬝ x) (S ⬝ x' ⬝ y')` for every `n`. Every closed normal term is `LSp`
  (`lsp_of_normal`), so `cell1_normal` covers the shape cell (Sx, Sxy) of R88 Corollary 5 in every state.
-/

namespace R89C1
open ARBase
open C45 (GT)
open C45.GT (S c)
open TwinKappa.Free (Join TwinAt appN Normal)

local infixl:100 " ⬝ " => C45.GT.app

/-! ## Closed terms and the left-spine shape -/
theorem cnt_pure {b : Nat} : ∀ {t : GT Nat}, Cl t → cnt b t = 0
  | .S, _ => rfl
  | .c _, h => h.elim
  | .app _ _, h => by simp only [cnt, cnt_pure h.1, cnt_pure h.2]

/-- left-spine shape: `S`, `S u`, or `S u v` with `u` again of this shape. -/
inductive LSp : GT Nat → Prop
  | s : LSp S
  | one (u : GT Nat) : LSp (S ⬝ u)
  | two {u : GT Nat} (v : GT Nat) : LSp u → LSp (S ⬝ u ⬝ v)

/-- every pure normal term has the left-spine shape. -/
theorem lsp_of_normal : ∀ {t : GT Nat}, Cl t → Normal t → LSp t
  | .S, _, _ => .s
  | .c _, hp, _ => hp.elim
  | .app .S x, _, _ => .one x
  | .app (.c _) _, hp, _ => hp.1.elim
  | .app (.app .S u) x, hp, hn =>
    .two x (lsp_of_normal hp.1.2 (fun w s => hn _ (GT.Step.appL (GT.Step.appR s))))
  | .app (.app (.c _) _) _, hp, _ => hp.1.1.elim
  | .app (.app (.app f y) z) w, hp, hn => by
    have hf : Normal (f ⬝ y ⬝ z) := fun u s => hn _ (GT.Step.appL s)
    have lf := lsp_of_normal hp.1 hf
    cases lf with
    | two v l => exact absurd (GT.Step.S_red _ _ _) (hn _)

/-! ## Guardedness -/

/-- every `c 1` is applied, with first argument exactly `c 2`. -/
def Gd : GT Nat → Prop
  | .S => True
  | .c a => a ≠ 1
  | .app f x => (if f = c 1 then x = c 2 else Gd f) ∧ Gd x

theorem gd_ne {t : GT Nat} (h : Gd t) : t ≠ c 1 := by
  rintro rfl; exact h rfl

theorem step_ne_c {t u : GT Nat} (h : GT.Step t u) (a : Nat) : u ≠ c a := by
  cases h <;> intro e <;> cases e

theorem gd_app {f x : GT Nat} (hf : Gd f) (hx : Gd x) : Gd (f ⬝ x) := by
  refine ⟨?_, hx⟩
  rw [if_neg (gd_ne hf)]; exact hf

theorem gd_app_inv {f x : GT Nat} (h : Gd (f ⬝ x)) (hf : f ≠ c 1) : Gd f ∧ Gd x := by
  obtain ⟨h1, h2⟩ := h
  rw [if_neg hf] at h1
  exact ⟨h1, h2⟩

theorem gd_of_pure : ∀ {t : GT Nat}, Cl t → Gd t
  | .S, _ => trivial
  | .c _, h => h.elim
  | .app _ _, h => gd_app (gd_of_pure h.1) (gd_of_pure h.2)

theorem Step.gd {t u : GT Nat} (h : GT.Step t u) (ht : Gd t) : Gd u := by
  induction h with
  | S_red x y z =>
    have h1 := gd_app_inv ht (by intro e; cases e)
    have h2 := gd_app_inv h1.1 (by intro e; cases e)
    have h3 := gd_app_inv h2.1 (by intro e; cases e)
    exact gd_app (gd_app h3.2 h1.2) (gd_app h2.2 h1.2)
  | @appL f f' x s ih =>
    by_cases hf : f = c 1
    · subst hf; cases s
    · have h1 := gd_app_inv ht hf
      exact gd_app (ih h1.1) h1.2
  | @appR f x x' s ih =>
    by_cases hf : f = c 1
    · subst hf
      have e : x = c 2 := by have := ht.1; rwa [if_pos rfl] at this
      subst e; cases s
    · have h1 := gd_app_inv ht hf
      exact ⟨by rw [if_neg hf]; exact h1.1, ih h1.2⟩

theorem Steps.gd {t u : GT Nat} (h : GT.Steps t u) (ht : Gd t) : Gd u := by
  induction h with
  | refl => exact ht
  | tail s _ ih => exact ih (Step.gd s ht)

/-! ## Bad occurrences -/

/-- some subterm `c 1 ⬝ w` with `c 1` occurring in `w`. -/
def Bd : GT Nat → Prop
  | .S => False
  | .c _ => False
  | .app f x => (f = c 1 ∧ 1 ≤ cnt 1 x) ∨ Bd f ∨ Bd x

theorem Step.bd {t u : GT Nat} (h : GT.Step t u) (ht : Bd t) : Bd u := by
  induction h with
  | S_red x y z =>
    have h3 : Bd x ∨ Bd y ∨ Bd z := by
      rcases ht with ⟨e, _⟩ | h | h
      · cases e
      · rcases h with ⟨e, _⟩ | h | h
        · cases e
        · rcases h with ⟨e, _⟩ | h | h
          · cases e
          · exact h.elim
          · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    rcases h3 with h | h | h
    · exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr h)))
  | @appL f f' x s ih =>
    rcases ht with ⟨e, _⟩ | h | h
    · subst e; cases s
    · exact Or.inr (Or.inl (ih h))
    · exact Or.inr (Or.inr h)
  | @appR f x x' s ih =>
    rcases ht with ⟨e, hc⟩ | h | h
    · exact Or.inl ⟨e, Nat.le_trans hc (Step.cnt_le s)⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (ih h))

theorem Steps.bd {t u : GT Nat} (h : GT.Steps t u) (ht : Bd t) : Bd u := by
  induction h with
  | refl => exact ht
  | tail s _ ih => exact ih (Step.bd s ht)

theorem not_bd_of_gd : ∀ {t : GT Nat}, Gd t → ¬ Bd t
  | .S, _, h => h
  | .c _, _, h => h
  | .app f x, hg, hb => by
    by_cases hf : f = c 1
    · subst hf
      have e : x = c 2 := by have := hg.1; rwa [if_pos rfl] at this
      subst e
      rcases hb with ⟨_, hc⟩ | h | h
      · simp [cnt] at hc
      · exact h
      · exact h
    · have h1 := gd_app_inv hg hf
      rcases hb with ⟨e, _⟩ | h | h
      · exact hf e
      · exact not_bd_of_gd h1.1 h
      · exact not_bd_of_gd h1.2 h

/-! ## Head analysis -/

theorem bd_apps : ∀ {t : GT Nat} (L : List (GT Nat)), Bd t → Bd (apps t L)
  | _, [], h => h
  | _, _ :: rs, h => bd_apps rs (Or.inr (Or.inl h))

theorem apps_append (t : GT Nat) (L M : List (GT Nat)) : apps t (L ++ M) = apps (apps t L) M := by
  induction L generalizing t with
  | nil => rfl
  | cons r rs ih => exact ih (t ⬝ r)

/-- **head analysis**: `z b W W⃗ R⃗` reaches a bad term. -/
theorem head_bad : ∀ {z : GT Nat}, LSp z → ∀ (W : GT Nat) (Ws R : List (GT Nat)), 1 ≤ cnt 1 W →
    (∀ w ∈ Ws, 1 ≤ cnt 1 w) → (z ≠ S ∨ Ws ≠ []) →
    ∃ T, GT.Steps (apps (z ⬝ c 1 ⬝ W) (Ws ++ R)) T ∧ Bd T := by
  intro z hz
  induction hz with
  | s =>
    intro W Ws R _ hWs hne
    match Ws, hne with
    | [], .inl h => exact absurd rfl h
    | [], .inr h => exact absurd rfl h
    | W₂ :: Ws', _ =>
      have h2 : 1 ≤ cnt 1 W₂ := hWs W₂ (List.mem_cons_self ..)
      refine ⟨apps (c 1 ⬝ W₂ ⬝ (W ⬝ W₂)) (Ws' ++ R), ?_, ?_⟩
      · show GT.Steps (apps (S ⬝ c 1 ⬝ W ⬝ W₂) (Ws' ++ R)) _
        exact Steps.apps (GT.Steps.single (GT.Step.S_red _ _ _)) _
      · exact bd_apps _ (Or.inr (Or.inl (Or.inl ⟨rfl, h2⟩)))
  | one u =>
    intro W Ws R hW _ _
    refine ⟨apps (u ⬝ W ⬝ (c 1 ⬝ W)) (Ws ++ R), ?_, ?_⟩
    · exact Steps.apps (GT.Steps.single (GT.Step.S_red _ _ _)) _
    · exact bd_apps _ (Or.inr (Or.inr (Or.inl ⟨rfl, hW⟩)))
  | @two u v _ ih =>
    intro W Ws R hW hWs _
    have hv : 1 ≤ cnt 1 (v ⬝ c 1) := by simp [cnt]
    obtain ⟨T, hT, hb⟩ := ih (v ⬝ c 1) (W :: Ws) R hv
      (by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hW
        · exact hWs w hw)
      (Or.inr (List.cons_ne_nil _ _))
    refine ⟨T, ?_, hb⟩
    have e : apps (S ⬝ u ⬝ v ⬝ c 1 ⬝ W) (Ws ++ R) = apps (S ⬝ u ⬝ v ⬝ c 1) ((W :: Ws) ++ R) := rfl
    rw [e]
    exact (Steps.apps (GT.Steps.single (GT.Step.S_red _ _ _)) _).trans hT

/-! ## Arity extension -/

/-- `ext t n = t ⬝ c 3 ⬝ ⋯ ⬝ c (n + 2)`. -/
def ext (t : GT Nat) : Nat → GT Nat
  | 0 => t
  | n + 1 => ext t n ⬝ c (n + 3)

theorem appN_ext (t : GT Nat) : ∀ n, appN t (n + 2) = ext (appN t 2) n
  | 0 => rfl
  | n + 1 => by
    show appN t (n + 2) ⬝ c (n + 3) = ext (appN t 2) n ⬝ c (n + 3)
    rw [appN_ext t n]

theorem Steps.ext {t u : GT Nat} (h : GT.Steps t u) : ∀ n, GT.Steps (ext t n) (ext u n)
  | 0 => h
  | n + 1 => (Steps.ext h n).congL

theorem gd_ext {t : GT Nat} (h : Gd t) : ∀ n, Gd (ext t n)
  | 0 => h
  | n + 1 => gd_app (gd_ext h n) (by show n + 3 ≠ 1; omega)

theorem bd_ext {t : GT Nat} (h : Bd t) : ∀ n, Bd (ext t n)
  | 0 => h
  | n + 1 => Or.inr (Or.inl (bd_ext h n))

/-! ## Reducts of `S ⬝ u` and `S ⬝ u ⬝ v` -/

theorem steps_S1 {u N : GT Nat} (h : GT.Steps (S ⬝ u) N) : ∃ u', N = S ⬝ u' := by
  generalize hT : S ⬝ u = T at h
  induction h generalizing u with
  | refl => exact ⟨u, hT.symm⟩
  | tail s _ ih =>
    subst hT
    cases s with
    | appL s' => cases s'
    | appR _ => exact ih rfl

/-! ## The cell (Sx, Sxy) -/

/-- two terms with reducts `L₁` (guarded) and `T` (bad) do not join. -/
theorem not_join_gd_bd {t u L₁ T : GT Nat} (hL : GT.Steps t L₁) (hg : Gd L₁) (hT : GT.Steps u T) (hb : Bd T) :
    ¬ Join t u := by
  rintro ⟨w, hw₁, hw₂⟩
  obtain ⟨w₁, a₁, b₁⟩ := GT.Steps.confluence hL hw₁
  obtain ⟨w₂, a₂, b₂⟩ := GT.Steps.confluence hT hw₂
  obtain ⟨w₃, a₃, b₃⟩ := GT.Steps.confluence b₁ b₂
  exact not_bd_of_gd (Steps.gd (a₁.trans a₃) hg) (Steps.bd (a₂.trans b₃) hb)

/-- arity ≥ 2. -/
theorem cell1_ge2 {x x' y' : GT Nat} (hx : Cl x) (hx' : LSp x') (hne : x' ≠ S) (n : Nat) :
    ¬ TwinAt (n + 2) (S ⬝ x) (S ⬝ x' ⬝ y') := by
  unfold TwinAt
  rw [appN_ext (S ⬝ x) n, appN_ext (S ⬝ x' ⬝ y') n]
  obtain ⟨T, hT, hb⟩ := head_bad hx' (y' ⬝ c 1) [] [c 2] (by simp [cnt]) (by simp) (.inl hne)
  refine not_join_gd_bd (L₁ := ext (x ⬝ c 2 ⬝ (c 1 ⬝ c 2)) n) (T := ext T n) ?_ ?_ ?_ (bd_ext hb n)
  · exact Steps.ext (GT.Steps.single (GT.Step.S_red _ _ _)) n
  · refine gd_ext (gd_app (gd_app (gd_of_pure hx) (by show (2 : Nat) ≠ 1; omega)) ?_) n
    exact ⟨by rw [if_pos rfl], by show (2 : Nat) ≠ 1; omega⟩
  · have hT' : GT.Steps (x' ⬝ c 1 ⬝ (y' ⬝ c 1) ⬝ c 2) T := hT
    exact Steps.ext ((GT.Steps.single (GT.Step.S_red x' y' (c 1))).congL.trans hT') n

/-- arity 0 and 1. -/
theorem cell1_le1 {x x' y' : GT Nat} (hx : Cl x) :
    ¬ TwinAt 0 (S ⬝ x) (S ⬝ x' ⬝ y') ∧ ¬ TwinAt 1 (S ⬝ x) (S ⬝ x' ⬝ y') := by
  constructor
  · rintro ⟨w, h₁, h₂⟩
    obtain ⟨u, rfl⟩ := steps_S1 h₁
    obtain ⟨p, q, e⟩ := steps_S2 h₂
    cases e
  · rintro ⟨w, h₁, h₂⟩
    rcases steps_app_cases h₁ with ⟨M₁, a₁, e₁⟩ | ⟨p, q, a₁, _⟩
    · obtain ⟨u, rfl⟩ := steps_S1 a₁
      rcases steps_app_cases h₂ with ⟨M₂, a₂, e₂⟩ | ⟨p, q, _, r₂⟩
      · obtain ⟨p, q, rfl⟩ := steps_S2 a₂
        rw [e₁] at e₂
        injection e₂ with e _
        cases e
      · -- the root-contracting branch has ≥ 2 occurrences of `c 1`; the other exactly one
        have c1 := Steps.cnt_le (b := 1) r₂
        have z : cnt 1 (S ⬝ u) = 0 := Steps.cnt_zero a₁ (by show cnt 1 (S ⬝ x) = 0; simp [cnt, cnt_pure hx])
        rw [e₁] at c1
        simp only [cnt, ↓reduceIte] at c1 z
        omega
    · obtain ⟨u, e⟩ := steps_S1 a₁
      injection e with e _
      cases e

/-- **Theorem (cell (Sx, Sxy) is empty, at every arity)** [kernel]. -/
theorem cell1 {x x' y' : GT Nat} (hx : Cl x) (hl : LSp x') (hne : x' ≠ S) :
    ∀ n, ¬ TwinAt n (S ⬝ x) (S ⬝ x' ⬝ y')
  | 0 => (cell1_le1 hx).1
  | 1 => (cell1_le1 hx).2
  | n + 2 => cell1_ge2 hx hl hne n

/-- the same for closed normal `x'` (every such term is `LSp`). -/
theorem cell1_normal {x x' y' : GT Nat} (hx : Cl x) (hx' : Cl x') (hn : Normal x')
    (hne : x' ≠ S) : ∀ n, ¬ TwinAt n (S ⬝ x) (S ⬝ x' ⬝ y') :=
  cell1 hx (lsp_of_normal hx' hn) hne

/-- non-vacuous instance: x = S, x' = S S, y' = S (hypotheses inhabited). -/
theorem cell1_inst : ∀ n, ¬ TwinAt n (S ⬝ S) (S ⬝ (S ⬝ S) ⬝ S) :=
  cell1 trivial (.one S) (by intro e; cases e)

/-- control: guardedness is not trivial — the start term `S x b c` is not guarded, its contractum is. -/
theorem gd_control : ¬ Gd (S ⬝ S ⬝ c 1 ⬝ c 2) ∧ Gd (S ⬝ c 2 ⬝ (c 1 ⬝ c 2)) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := gd_app_inv h (by intro e; cases e)
    have h2 := gd_app_inv h1.1 (by intro e; cases e)
    exact h2.2 rfl
  · exact gd_app (gd_app trivial (by show (2 : Nat) ≠ 1; omega)) ⟨by rw [if_pos rfl], by show (2 : Nat) ≠ 1; omega⟩

/-- control: the bad predicate is reached on the right side of the instance (S S, S (S S) S) at arity 2. -/
theorem bd_control : ∃ T, GT.Steps (S ⬝ (S ⬝ S) ⬝ S ⬝ c 1 ⬝ c 2) T ∧ Bd T := by
  obtain ⟨T, hT, hb⟩ := head_bad (.one S) (S ⬝ c 1) [] [c 2] (by simp [cnt]) (by simp) (.inl (by intro e; cases e))
  have hT' : GT.Steps (S ⬝ S ⬝ c 1 ⬝ (S ⬝ c 1) ⬝ c 2) T := hT
  exact ⟨T, (GT.Steps.single (GT.Step.S_red (S ⬝ S) S (c 1))).congL.trans hT', hb⟩

end R89C1
