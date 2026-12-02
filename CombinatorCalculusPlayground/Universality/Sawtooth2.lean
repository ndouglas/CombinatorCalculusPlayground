--! # Stage 433: the 2-leaf-layer sawtooth engine in Lean, generic in the trailing argument
-- The 2-leaf-layer sawtooth engine is `F(j, b, y) = T'_j c (T'_{b+1} c) y` (`saw2F`), built
-- from the tower `T'_n x = S S (⋯ (S S x))` (`tower2`) over `c = S (S S) (S S)` (`saw2c`; the
-- name `c2` is taken by the 7-leaf candidate of `Reachability.lean`). Its round
-- `F(j+1, b, y) ⟶h⁴ y F(j, b, y) W(b, y, F(j, b, y))` (`saw2F_round_eng`) hands the head to the
-- trailing argument `y`, with `W(b, y, Z) = T'_b c y Z` (`saw2W`); the reset is one head step
-- `F(0, b, y) ⟶h F(b+2, b+1, y)` (`saw2F_reset`).
--
-- The engine lemmas are generic in `y`; the rest only needs the ROUND PROPERTY of `y`
-- (`Layer2Round`): `y Z W ⟶h* Z l₁ ⋯ l_q` with an item list `l Z W` of constant length `q ≥ 3`.
-- Then the engine round continues as `F(j+1, b, y) ⟶h* F(j, b, y) l(F(j, b, y), W(b, y, F(j, b, y)))`
-- (`saw2F_round`), and every engine is head-divergent (`saw2F_noHnf`) by a head cycle
-- (`NoHnf.of_headCycle`): each engine state reaches another engine state under more items.
-- The Python twin is `probes/stage433_engine2.py`.
import CombinatorCalculusPlayground.Universality.Sawtooth

open Term

/-- `c = S (S S) (S S)`, the base of every 2-leaf-layer tower. -/
def saw2c : Term := app (app S (app S S)) (app S S)

/-- `tower2 n x = S S (S S (⋯ (S S x)))` with `n` copies of `S S`. -/
def tower2 : Nat → Term → Term
  | 0, x => x
  | n + 1, x => app (app S S) (tower2 n x)

/-- The engine `F(j, b, y) = T'_j c (T'_{b+1} c) y`. -/
def saw2F (j b : Nat) (y : Term) : Term := app (app (tower2 j saw2c) (tower2 (b+1) saw2c)) y

/-- The second item source `W(b, y, Z) = T'_b c y Z`. -/
def saw2W (b : Nat) (y Z : Term) : Term := app (app (tower2 b saw2c) y) Z

/-- `y` has the round property with item list `l` of constant length `q ≥ 3`; slot `sW` of the list is `W`
itself and slot `sH` is `Z` applied to a fixed list `g Z W` of length `r`. -/
structure Layer2Round (y : Term) (l : Term → Term → List Term) (q : Nat) where
  sW : Nat
  sH : Nat
  g : Term → Term → List Term
  r : Nat
  kfree : KFree y
  q3 : 3 ≤ q
  length : ∀ Z W, (l Z W).length = q
  round : ∀ Z W, HeadSteps (app (app y Z) W) (apps Z (l Z W))
  sW_lt : sW < q
  wslot : ∀ Z W, (l Z W).getD sW S = W
  sH_lt : sH < q
  hslot : ∀ Z W, (l Z W).getD sH S = apps Z (g Z W)
  g_length : ∀ Z W, (g Z W).length = r

/-- One more storey of the tower is one more `S S` on top. -/
theorem tower2_succ (n : Nat) (x : Term) : tower2 (n+1) x = app (app S S) (tower2 n x) := rfl

/-- The first step of the round: `F(j+1, b, y) ⟶h S T'_{b+1} (T'_j T'_{b+1}) y`. -/
theorem saw2F_step (j b : Nat) (y : Term) :
    HeadStep (saw2F (j+1) b y)
      (app (app (app S (tower2 (b+1) saw2c)) (app (tower2 j saw2c) (tower2 (b+1) saw2c))) y) :=
  HeadStep.arg y (HeadStep.root S (tower2 j saw2c) (tower2 (b+1) saw2c))

/-- **The engine round** (4 head steps): `F(j+1, b, y) ⟶h⁴ y F(j, b, y) W(b, y, F(j, b, y))`.
After `saw2F_step`, with `T = T'_{b+1} c = S S (T'_b c)`: `S T (T'_j T) y ⟶h T y F(j, b, y)
⟶h S y (T'_b c y) F(j, b, y) ⟶h y F(j, b, y) (T'_b c y F(j, b, y))`. -/
theorem saw2F_round_eng (j b : Nat) (y : Term) :
    HeadSteps (saw2F (j+1) b y) (app (app y (saw2F j b y)) (saw2W b y (saw2F j b y))) :=
  HeadSteps.tail (saw2F_step j b y)
    (HeadSteps.tail
      (HeadStep.root (tower2 (b+1) saw2c) (app (tower2 j saw2c) (tower2 (b+1) saw2c)) y)
      (HeadSteps.tail (HeadStep.arg (saw2F j b y) (HeadStep.root S (tower2 b saw2c) y))
        (HeadSteps.tail (HeadStep.root y (app (tower2 b saw2c) y) (saw2F j b y))
          (HeadSteps.refl _))))

/-- **The reset** (1 head step): with `T = T'_{b+1} c`,
`F(0, b, y) = S (S S) (S S) T y ⟶h S S T (S S T) y = F(b+2, b+1, y)`. -/
theorem saw2F_reset (b : Nat) (y : Term) : HeadStep (saw2F 0 b y) (saw2F (b+2) (b+1) y) :=
  HeadStep.arg y (HeadStep.root (app S S) (app S S) (tower2 (b+1) saw2c))

/-- `c` is K-free. -/
theorem saw2c_kfree : KFree saw2c := by
  repeat constructor

/-- A 2-leaf-layer tower over a K-free base is K-free. -/
theorem tower2_kfree {x : Term} (hx : KFree x) (n : Nat) : KFree (tower2 n x) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact KFree.app (KFree.app KFree.S KFree.S) ih

/-- The engine is K-free when its trailing argument is. -/
theorem saw2F_kfree (j b : Nat) {y : Term} (hy : KFree y) : KFree (saw2F j b y) :=
  KFree.app (KFree.app (tower2_kfree saw2c_kfree j) (tower2_kfree saw2c_kfree (b+1))) hy

/-- `W(b, y, Z)` is K-free when `y` and `Z` are. -/
theorem saw2W_kfree (b : Nat) {y Z : Term} (hy : KFree y) (hZ : KFree Z) : KFree (saw2W b y Z) :=
  KFree.app (KFree.app (tower2_kfree saw2c_kfree b) hy) hZ

/-- `W(m+1, y, Z) = S S (T'_m c) y Z ⟶h S y (T'_m c y) Z ⟶h y Z W(m, y, Z)`. -/
theorem saw2W_succ_eng (m : Nat) (y Z : Term) :
    HeadSteps (saw2W (m+1) y Z) (app (app y Z) (saw2W m y Z)) :=
  HeadSteps.tail (HeadStep.arg Z (HeadStep.root S (tower2 m saw2c) y))
    (HeadSteps.tail (HeadStep.root y (app (tower2 m saw2c) y) Z) (HeadSteps.refl _))

/-- `W(0, y, Z) = c y Z ⟶h⁵ Z (y (S S y) Z) (y Z (y (S S y) Z))`. -/
theorem saw2W_zero (y Z : Term) :
    HeadSteps (saw2W 0 y Z)
      (apps Z [app (app y (app (app S S) y)) Z, app (app y Z) (app (app y (app (app S S) y)) Z)]) :=
  HeadSteps.tail (HeadStep.arg Z (HeadStep.root (app S S) (app S S) y))
    (HeadSteps.tail (HeadStep.arg Z (HeadStep.root S y (app (app S S) y)))
      (HeadSteps.tail (HeadStep.root (app (app S S) y) (app y (app (app S S) y)) Z)
        (HeadSteps.tail (HeadStep.arg (app (app y (app (app S S) y)) Z) (HeadStep.root S y Z))
          (HeadSteps.tail (HeadStep.root Z (app y Z) (app (app y (app (app S S) y)) Z))
            (HeadSteps.refl _)))))

section
variable {y : Term} {l : Term → Term → List Term} {q : Nat} (hR : Layer2Round y l q)
include hR

/-- **The round**: `F(j+1, b, y) ⟶h* F(j, b, y) l(F(j, b, y), W(b, y, F(j, b, y)))`. -/
theorem saw2F_round (j b : Nat) :
    HeadSteps (saw2F (j+1) b y) (apps (saw2F j b y) (l (saw2F j b y) (saw2W b y (saw2F j b y)))) :=
  (saw2F_round_eng j b y).trans (hR.round _ _)

/-- `W(m+1, y, Z) ⟶h* Z l(Z, W(m, y, Z))`. -/
theorem saw2W_succ (m : Nat) (Z : Term) : HeadSteps (saw2W (m+1) y Z) (apps Z (l Z (saw2W m y Z))) :=
  (saw2W_succ_eng m y Z).trans (hR.round _ _)

/-- **Every engine is head-divergent**, for every `y` with the round property: the engine states
`F(j, b, y) a₁ ⋯ aₙ` form a head cycle — the round (`j+1`) or the reset (`0`) takes at least one
head step to another engine state. -/
theorem saw2F_noHnf (j b : Nat) : NoHnf (saw2F j b y) := by
  -- A head path that is not empty continues from the (unique) first head step.
  have rest : ∀ {s s₁ t : Term}, HeadStep s s₁ → HeadSteps s t → s ≠ t → HeadSteps s₁ t := by
    intro s s₁ t h1 h2 hne
    cases h2 with
    | refl => exact absurd rfl hne
    | tail h rest => rwa [HeadStep.det h1 h]
  have spine : ∀ j b, spineLength (saw2F j b y) = 4 := by
    intro j b; cases j <;> rfl
  refine NoHnf.of_headCycle (saw2F_kfree j b hR.kfree)
    (fun t => ∃ j b as, t = apps (saw2F j b y) as) ?_ ⟨j, b, [], rfl⟩
  rintro _ ⟨j, b, as, rfl⟩
  cases j with
  | succ j =>
    -- The round is not empty (it adds `q ≥ 3` items), so it continues from `saw2F_step`.
    refine ⟨_, apps (saw2F j b y) (l (saw2F j b y) (saw2W b y (saw2F j b y)) ++ as),
      (saw2F_step j b y).apps as, rest ((saw2F_step j b y).apps as) ?_ ?_, j, b, _, rfl⟩
    · rw [apps_append]; exact (saw2F_round hR j b).congApps as
    · intro heq
      have := congrArg spineLength heq
      simp only [spineLength_apps, spine, List.length_append, hR.length] at this
      have := hR.q3
      omega
  | zero => exact ⟨_, _, (saw2F_reset b y).apps as, HeadSteps.refl _, b+2, b+1, as, rfl⟩

/-- `W(m, y, Z)` is head-divergent when `Z` is (and is K-free): its head sequence reaches
`Z` under arguments. -/
theorem saw2W_noHnf (m : Nat) {Z : Term} (hZ : NoHnf Z) (hZk : KFree Z) : NoHnf (saw2W m y Z) := by
  cases m with
  | succ m =>
    exact NoHnf.of_headSteps_to (saw2W_kfree _ hR.kfree hZk) (saw2W_succ hR m Z) (hZ.apps _)
  | zero => exact NoHnf.of_headSteps_to (saw2W_kfree _ hR.kfree hZk) (saw2W_zero y Z) (hZ.apps _)

end
