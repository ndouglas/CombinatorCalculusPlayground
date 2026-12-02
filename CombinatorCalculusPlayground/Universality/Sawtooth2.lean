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

/-! ## The explicit stream

The states are pairs `(j, b)` with engine `F(j+1, b, y)` (`saw2E`), so every state has a round.
A round lowers the countdown `j`; from `(0, b)` the round reaches `F(0, b, y)` and the reset
continues to `F(b+2, b+1, y)`, the engine of state `(b+1, b+1)`. Cycle `b` has `b + 1` rounds. -/

/-- The next state: `(j+1, b) ↦ (j, b)`; the reset `(0, b) ↦ (b+1, b+1)`. -/
def saw2Next : Nat × Nat → Nat × Nat
  | (j+1, b) => (j, b)
  | (0, b) => (b+1, b+1)

/-- The engine of state `(j, b)`: `F(j+1, b, y)`. -/
def saw2E (y : Term) : Nat × Nat → Term | (j, b) => saw2F (j+1) b y

/-- The block the round of state `(j, b)` pushes: `l(F(j, b, y), W(b, y, F(j, b, y)))`, built
from the engine after the round. -/
def saw2Block (y : Term) (l : Term → Term → List Term) : Nat × Nat → List Term
  | (j, b) => l (saw2F j b y) (saw2W b y (saw2F j b y))

/-- The state of round `n` from the start state `s₀`: `saw2Next` iterated `n` times. -/
def saw2St (s₀ : Nat × Nat) : Nat → Nat × Nat
  | 0 => s₀
  | n + 1 => saw2Next (saw2St s₀ n)

/-- The items of rounds `n+m-1, …, n`, latest first -/
def saw2Flat (y : Term) (l : Term → Term → List Term) (s₀ : Nat × Nat) (n : Nat) : Nat → List Term
  | 0 => []
  | m + 1 => saw2Block y l (saw2St s₀ (n + m)) ++ saw2Flat y l s₀ n m

/-- Index of the first state `(b₀+k+1, b₀+k+1)` of cycle `b₀+k+1`, from start `(j₀, b₀)` -/
def saw2CycleStart (s₀ : Nat × Nat) : Nat → Nat
  | 0 => s₀.1 + 1
  | k + 1 => saw2CycleStart s₀ k + (s₀.2 + k + 2)

section
variable {y : Term} {l : Term → Term → List Term}

/-- Flattened blocks split at any round: the later rounds come first. -/
theorem saw2Flat_split (s₀ : Nat × Nat) (n m k : Nat) :
    saw2Flat y l s₀ n (m + k) = saw2Flat y l s₀ (n + m) k ++ saw2Flat y l s₀ n m := by
  induction k with
  | zero => simp [saw2Flat]
  | succ k ih =>
    show saw2Flat y l s₀ n ((m + k) + 1) = saw2Flat y l s₀ (n + m) (k + 1) ++ saw2Flat y l s₀ n m
    simp only [saw2Flat, ih, Nat.add_assoc, List.append_assoc]

end

/-- The cycle number never decreases along the stream. -/
theorem saw2St_snd_mono (s₀ : Nat × Nat) (n : Nat) : s₀.2 ≤ (saw2St s₀ n).2 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    show s₀.2 ≤ (saw2Next (saw2St s₀ n)).2
    revert ih
    rcases saw2St s₀ n with ⟨_ | j, b⟩ <;> intro ih <;> dsimp only [saw2Next] at ih ⊢ <;> omega

/-- Inside a countdown, `m` rounds lower the counter by `m`. -/
theorem saw2St_countdown (s₀ : Nat × Nat) (n j b m : Nat) (h : saw2St s₀ n = (j, b)) (hm : m ≤ j) :
    saw2St s₀ (n + m) = (j - m, b) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    show saw2Next (saw2St s₀ (n + m)) = _
    rw [ih (by omega)]
    obtain ⟨i, hi⟩ : ∃ i, j - m = i + 1 := ⟨j - m - 1, by omega⟩
    rw [hi, show j - (m + 1) = i by omega]
    rfl

/-- Cycle `b₀+k+1` starts with the state `(b₀+k+1, b₀+k+1)` at index `saw2CycleStart s₀ k`. -/
theorem saw2St_cycleStart (s₀ : Nat × Nat) (k : Nat) :
    saw2St s₀ (saw2CycleStart s₀ k) = (s₀.2 + k + 1, s₀.2 + k + 1) := by
  induction k with
  | zero =>
    have h := saw2St_countdown s₀ 0 s₀.1 s₀.2 s₀.1 rfl (Nat.le_refl _)
    rw [Nat.zero_add, Nat.sub_self] at h
    show saw2Next (saw2St s₀ s₀.1) = _
    rw [h]
    rfl
  | succ k ih =>
    have h := saw2St_countdown s₀ _ _ _ (s₀.2 + k + 1) ih (Nat.le_refl _)
    rw [Nat.sub_self] at h
    rw [show saw2CycleStart s₀ (k + 1) = saw2CycleStart s₀ k + (s₀.2 + k + 1) + 1 by
      simp only [saw2CycleStart]; omega]
    show saw2Next (saw2St s₀ (saw2CycleStart s₀ k + (s₀.2 + k + 1))) = _
    rw [h]
    rfl

/-- The cycle index dominates the cycle count. -/
theorem saw2CycleStart_ge (s₀ : Nat × Nat) (k : Nat) : k ≤ saw2CycleStart s₀ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => simp only [saw2CycleStart]; omega

section
variable {y : Term} {l : Term → Term → List Term} {q : Nat} (hR : Layer2Round y l q)
include hR

/-- **The round of a state**: `E(s) ⟶h* E(next s) · block(s)`; for `(0, b)` the round is
followed by the reset. -/
theorem saw2E_round (s : Nat × Nat) :
    HeadSteps (saw2E y s) (apps (saw2E y (saw2Next s)) (saw2Block y l s)) := by
  rcases s with ⟨_ | j, b⟩
  · exact (saw2F_round hR 0 b).trans (HeadSteps.tail ((saw2F_reset b y).apps _) (HeadSteps.refl _))
  · exact saw2F_round hR (j+1) b

/-- Every state's engine is head-divergent. -/
theorem saw2E_noHnf (s : Nat × Nat) : NoHnf (saw2E y s) := by
  rcases s with ⟨j, b⟩
  exact saw2F_noHnf hR (j+1) b

/-- Every block has `q` items. -/
theorem saw2Block_length (s : Nat × Nat) : (saw2Block y l s).length = q := by
  rcases s with ⟨j, b⟩
  exact hR.length _ _

/-- `m` rounds push `q * m` items. -/
theorem saw2Flat_length (s₀ : Nat × Nat) (n m : Nat) : (saw2Flat y l s₀ n m).length = q * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [saw2Flat, List.length_append, saw2Block_length hR, ih, Nat.mul_succ, Nat.add_comm]

/-- **The chain**: `E(s_n) ⟶h* E(s_{n+m}) · block(s_n) ⋯ block(s_{n+m-1})`. -/
theorem saw2Chain (s₀ : Nat × Nat) (n m : Nat) :
    HeadSteps (saw2E y (saw2St s₀ n)) (apps (saw2E y (saw2St s₀ (n+m))) (saw2Flat y l s₀ n m)) := by
  induction m with
  | zero => exact HeadSteps.refl _
  | succ m ih =>
    have hr := (saw2E_round hR (saw2St s₀ (n + m))).congApps (saw2Flat y l s₀ n m)
    rw [← apps_append] at hr
    exact ih.trans hr

/-- One round of a recurrence: joinable engines have joinable next engines and item-wise
joinable blocks. -/
theorem saw2_block_shift {s s' : Nat × Nat} (h : Joinable (saw2E y s) (saw2E y s')) :
    Joinable (saw2E y (saw2Next s)) (saw2E y (saw2Next s')) ∧
      JoinList (saw2Block y l s) (saw2Block y l s') := by
  have hAB : Joinable (apps (saw2E y (saw2Next s)) (saw2Block y l s))
      (apps (saw2E y (saw2Next s')) (saw2Block y l s')) :=
    (Joinable.of_steps (saw2E_round hR s).steps).symm.trans
      (h.trans (Joinable.of_steps (saw2E_round hR s').steps))
  exact joinable_apps_of_noHnf (saw2E_noHnf hR _) (saw2E_noHnf hR _)
    (by rw [saw2Block_length hR, saw2Block_length hR]) hAB

/-- An engine recurrence `E(s_n) ~ E(s_{n+p})` makes the engine and block streams periodic up to
convertibility from round `n` on (Theorem C for the explicit stream). -/
theorem saw2_recurrence_periodic {s₀ : Nat × Nat} {n p : Nat}
    (h : Joinable (saw2E y (saw2St s₀ n)) (saw2E y (saw2St s₀ (n + p)))) :
    ∀ i, n ≤ i → Joinable (saw2E y (saw2St s₀ i)) (saw2E y (saw2St s₀ (i + p))) ∧
      JoinList (saw2Block y l (saw2St s₀ i)) (saw2Block y l (saw2St s₀ (i + p))) := by
  intro i hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  induction d with
  | zero => exact ⟨h, (saw2_block_shift hR h).2⟩
  | succ d ih =>
    have r := (saw2_block_shift hR ih.1).1
    rw [show n + (d + 1) + p = n + d + p + 1 by omega]
    exact ⟨r, (saw2_block_shift hR r).2⟩

end
