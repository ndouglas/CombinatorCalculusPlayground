--! # Stage 433: the 2-leaf-layer sawtooth engine in Lean, generic in the trailing argument
-- The 2-leaf-layer sawtooth engine is `F(j, b, y) = T'_j c (T'_{b+1} c) y` (`saw2F`), built
-- from the tower `T'_n x = S S (⋯ (S S x))` (`tower2`) over `c = S (S S) (S S)` (`saw2c`; the
-- name `c2` is taken by the 7-leaf candidate of `Reachability.lean`). Its round
-- `F(j+1, b, y) ⟶h⁴ y F(j, b, y) W(b, y, F(j, b, y))` (`saw2F_round_eng`) hands the head to the
-- trailing argument `y`, with `W(b, y, Z) = T'_b c y Z` (`saw2W`); the reset is one head step
-- `F(0, b, y) ⟶h F(b+2, b+1, y)` (`saw2F_reset`).
--
-- The engine lemmas are generic in `y`; the rest only needs the ROUND PROPERTY of `y`
-- (`Layer2Round`): `y Z W ⟶h* Z l₁ ⋯ l_q` with an item list `l Z W` of constant length `q ≥ 2`.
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

/-- `y` has the round property with item list `l` of constant length `q ≥ 2`; slot `sW` of the list is `W`
itself and slot `sH` head-reduces to `Z` applied to a fixed list `g Z W` of length `r`. -/
structure Layer2Round (y : Term) (l : Term → Term → List Term) (q : Nat) where
  sW : Nat
  sH : Nat
  g : Term → Term → List Term
  r : Nat
  kfree : KFree y
  q2 : 2 ≤ q
  length : ∀ Z W, (l Z W).length = q
  round : ∀ Z W, HeadSteps (app (app y Z) W) (apps Z (l Z W))
  sW_lt : sW < q
  wslot : ∀ Z W, (l Z W).getD sW S = W
  sH_lt : sH < q
  hslot : ∀ Z W, HeadSteps ((l Z W).getD sH S) (apps Z (g Z W))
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
    -- The round is not empty (it adds `q ≥ 2` items), so it continues from `saw2F_step`.
    refine ⟨_, apps (saw2F j b y) (l (saw2F j b y) (saw2W b y (saw2F j b y)) ++ as),
      (saw2F_step j b y).apps as, rest ((saw2F_step j b y).apps as) ?_ ?_, j, b, _, rfl⟩
    · rw [apps_append]; exact (saw2F_round hR j b).congApps as
    · intro heq
      have := congrArg spineLength heq
      simp only [spineLength_apps, spine, List.length_append, hR.length] at this
      have := hR.q2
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

/-! ## The reading

Compare the engine `Z` with `Z' · ds₁`, where `|ds₁| = q − 2`: one round each gives `Z₁ l₁` versus
`Z₁' (l₁' ++ ds₁)`, and peeling `q` items pairs slot `s` of `l₁` with slot `s + (q − 2)` of `l₁'` for
every `s < 2` — one such pair kept apart refutes the comparison (`saw2_shift`; for any distance `d`,
`shiftAt_of_mismatch` gives `ShiftAt y d`, a theory closed under `d + q` and `q − d`). Towers `m` and
`m+1` descend `m` times through the `W`-slot; at the bottom `W(0, y, Z)` exposes two items where
`W(1, y, Z')` exposes `q`, a shift by `q − 2` — the base case `Layer2Slots.wbase` of `saw2_wreading`.
For `q ≥ 3` it is proved by the shift (`Layer2Slots.ofShiftAt` from `ShiftAt y (q − 2)`, or
`Layer2Slots.ofShift` from one slot pair), the one distance `q − 2` that remains; for
`q = 2` the shift is empty and `wbase` is a hypothesis, proved directly (`Layer2Slots.ofWCert`). Two states of one cycle with
different counters reach the W-reading at the cycle index (`saw2_same_cycle`). -/

/-- The reading hypothesis, the base case of the W-reading: the bottom tower `W(0, y, Z)` over an
engine never joins `W(1, y, Z')` over another engine, for engines of cycle index at least `1`. It is proved by
the shift theory (`Layer2Slots.ofShiftAt` from `ShiftAt y (q − 2)`, `q ≥ 3`; one slot pair:
`Layer2Slots.ofShift`; layered certificates: `Layer2Slots.ofLayers` in `Certificates.lean`), by the old
all-distance mismatch (`Layer2Slots.ofMismatch`), or by a direct certificate (`Layer2Slots.ofWCert` in
`Certificates.lean`, any `q`). -/
structure Layer2Slots (y : Term) (l : Term → Term → List Term) (q : Nat) : Prop where
  wbase : ∀ (j b j' b' : Nat), 1 ≤ b → 1 ≤ b' →
    ¬ Joinable (saw2W 0 y (saw2F j b y)) (saw2W 1 y (saw2F j' b' y))

/-- The all-distance mismatch (the Stage 433 reading hypothesis): for each shift `d`
(`1 ≤ d ≤ q − 1`) some slot `s` (`s + d < q`) of a block never joins slot `s + d` of another block,
for head-divergent K-free engines and tower heights at least `1`. -/
structure Layer2Mismatch (y : Term) (l : Term → Term → List Term) (q : Nat) : Prop where
  mismatch : ∀ d, 1 ≤ d → d ≤ q - 1 → ∃ s, s + d < q ∧ ∀ (b b' : Nat) (Z Z' : Term), 1 ≤ b → 1 ≤ b' →
    NoHnf Z → KFree Z → NoHnf Z' → KFree Z' →
    ¬ Joinable ((l Z (saw2W b y Z)).getD s S) ((l Z' (saw2W b' y Z')).getD (s + d) S)

/-- Item-wise joinable lists are joinable at every index in range. -/
theorem JoinList.getD {as bs : List Term} (h : JoinList as bs) (i : Nat) (hi : i < as.length) :
    Joinable (as.getD i S) (bs.getD i S) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hab _ ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i (by simpa using hi)

/-- Index `s` of `L.drop d ++ ds` is index `d + s` of `L`, for `d + s < |L|`. -/
theorem saw2_getD_drop_append {L ds : List Term} {d s : Nat} (h : d + s < L.length) :
    (L.drop d ++ ds).getD s S = L.getD (d + s) S := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega : s < (L.drop d).length)]

/-- The peel with a remainder: if `T ⟶h* E l₁` and `U ⟶h* F (ds₁ ++ ds₂)` with `|l₁| = |ds₂|` and
head-divergent `E`, `F`, then `T ~ U` gives `E ~ F ds₁` and item-wise `l₁ ~ ds₂`. -/
theorem joinable_apps_of_headSteps {T U E F : Term} {l₁ ds₁ ds₂ : List Term} (hE : NoHnf E) (hF : NoHnf F)
    (hl : l₁.length = ds₂.length) (hT : HeadSteps T (apps E l₁)) (hU : HeadSteps U (apps F (ds₁ ++ ds₂)))
    (h : Joinable T U) : Joinable E (apps F ds₁) ∧ JoinList l₁ ds₂ := by
  have h' := ((Joinable.of_steps hT.steps).symm.trans h).trans (Joinable.of_steps hU.steps)
  rw [apps_append] at h'
  exact joinable_apps_of_noHnf hE (hF.apps ds₁) hl h'

/-- **The shift at distance `d`**: no engine of cycle index `≥ 1` is convertible with another engine
of cycle index `≥ 1` under exactly `d` extra items. The base case of the W-reading is `ShiftAt y (q − 2)`
(`Layer2Slots.ofShiftAt`); the set of such `d` is closed under `d + q` (`shiftAt_add_q`) and, for
`0 < d < q`, under `q − d` (`shiftAt_symm`). -/
def ShiftAt (y : Term) (d : Nat) : Prop :=
  ∀ j b j' b' (ds : List Term), 1 ≤ b → 1 ≤ b' → ds.length = d →
    ¬ Joinable (saw2F j b y) (apps (saw2F j' b' y) ds)

section
variable {y : Term} {l : Term → Term → List Term} {q : Nat} {d : Nat} (hR : Layer2Round y l q)
include hR

/-- **A round from any engine** of cycle index `b ≥ 1`: `F(j+1, b, y)` rounds directly, `F(0, b, y)`
resets to `F(b+2, b+1, y)` first; either way the engine after the round has cycle index `≥ 1`. -/
theorem saw2F_round_any (j b : Nat) (hb : 1 ≤ b) :
    ∃ j₁ b₁, 1 ≤ b₁ ∧ HeadSteps (saw2F j b y) (apps (saw2F j₁ b₁ y) (l (saw2F j₁ b₁ y) (saw2W b₁ y (saw2F j₁ b₁ y)))) := by
  cases j with
  | succ j => exact ⟨j, b, hb, saw2F_round hR j b⟩
  | zero => exact ⟨b+1, b+1, by omega, HeadSteps.tail (saw2F_reset b y) (saw2F_round hR (b+1) (b+1))⟩

/-- **The shift from one slot pair** (at any distance `d`): an engine is never convertible with
another engine under `d` extra items when slot `s` of a block never joins slot `s + d` of another
block (both over engines of cycle index `≥ 1`) — after one round each, the peel pairs exactly those
two slots. -/
theorem shiftAt_of_mismatch (s d : Nat) (hs : s + d < q) (hmis : ∀ j b j' b', 1 ≤ b → 1 ≤ b' →
    ¬ Joinable ((l (saw2F j b y) (saw2W b y (saw2F j b y))).getD s S)
    ((l (saw2F j' b' y) (saw2W b' y (saw2F j' b' y))).getD (s + d) S)) : ShiftAt y d := by
  intro j b j' b' ds₁ hb hb' hd h
  obtain ⟨j₁, b₁, hb₁, hT⟩ := saw2F_round_any hR j b hb
  obtain ⟨j₁', b₁', hb₁', hU⟩ := saw2F_round_any hR j' b' hb'
  have hL := hR.length (saw2F j₁' b₁' y) (saw2W b₁' y (saw2F j₁' b₁' y))
  -- `l₁' ++ ds₁ = take d l₁' ++ (drop d l₁' ++ ds₁)`
  have hU' := hU.congApps ds₁
  rw [← apps_append, ← List.take_append_drop ds₁.length (l (saw2F j₁' b₁' y) _),
    List.append_assoc] at hU'
  have hJ := joinable_apps_of_headSteps (saw2F_noHnf hR j₁ b₁) (saw2F_noHnf hR j₁' b₁')
    (by simp only [List.length_append, List.length_drop, hL, hR.length]; omega) hT hU' h
  have h0 := hJ.2.getD s (by rw [hR.length]; omega)
  rw [saw2_getD_drop_append (by omega), Nat.add_comm ds₁.length s, hd] at h0
  exact hmis j₁ b₁ j₁' b₁' hb₁ hb₁' h0

/-- **Closure under `+ q`**: one round of the bare engine `Z ⟶h* Z₁ l₁` against `Z' · ds` with
`|ds| = d + q` peels the `q` items of `l₁` against the last `q` of `ds`, leaving `Z₁ ~ Z' · take d ds`. -/
theorem shiftAt_add_q (hd : ShiftAt y d) : ShiftAt y (d + q) := by
  intro j b j' b' ds hb hb' hl h
  obtain ⟨j₁, b₁, hb₁, hT⟩ := saw2F_round_any hR j b hb
  have hU : HeadSteps (apps (saw2F j' b' y) ds) (apps (saw2F j' b' y) (ds.take d ++ ds.drop d)) := by
    rw [List.take_append_drop]; exact HeadSteps.refl _
  have hJ := joinable_apps_of_headSteps (saw2F_noHnf hR j₁ b₁) (saw2F_noHnf hR j' b')
    (by rw [List.length_drop, hR.length, hl]; omega) hT hU h
  exact hd j₁ b₁ j' b' _ hb₁ hb' (by simp only [List.length_take, hl]; omega) hJ.1

/-- **Closure under `q − ·`** (`0 < d < q`): from `Z ~ Z' · ds` with `|ds| = q − d`, one round of
`Z ⟶h* Z₁ l₁` peels the last `q − d` items of `l₁` against `ds`, leaving `Z' ~ Z₁ · take d l₁` —
a shift by `d`. (The hypothesis `0 < d` is not needed by the proof — `d = 0` gives `ShiftAt y q`,
also `shiftAt_add_q` — and is kept for the stated interface.) -/
theorem shiftAt_symm (hd : ShiftAt y d) (_h0 : 0 < d) (hdq : d < q) : ShiftAt y (q - d) := by
  intro j b j' b' ds hb hb' hl h
  obtain ⟨j₁, b₁, hb₁, hU⟩ := saw2F_round_any hR j b hb
  have hL := hR.length (saw2F j₁ b₁ y) (saw2W b₁ y (saw2F j₁ b₁ y))
  rw [← List.take_append_drop d (l (saw2F j₁ b₁ y) _)] at hU
  have hJ := joinable_apps_of_headSteps (saw2F_noHnf hR j' b') (saw2F_noHnf hR j₁ b₁)
    (by rw [List.length_drop, hL, hl]) (HeadSteps.refl _) hU h.symm
  exact hd j' b' j₁ b₁ _ hb' hb₁ (by simp only [List.length_take, hL]; omega) hJ.1

/-- **The shift** (at distance `q − 2`; the Stage 435 statement, now `shiftAt_of_mismatch` at
`d = q − 2` with the mismatch over arbitrary head-divergent K-free `Z`, `Z'`). -/
theorem saw2_shift (s : Nat) (hs : s + (q - 2) < q)
    (hmis : ∀ (b b' : Nat) (Z Z' : Term), 1 ≤ b → 1 ≤ b' → NoHnf Z → KFree Z → NoHnf Z' → KFree Z' →
      ¬ Joinable ((l Z (saw2W b y Z)).getD s S) ((l Z' (saw2W b' y Z')).getD (s + (q - 2)) S))
    (j b j' b' : Nat) (hb : 1 ≤ b) (hb' : 1 ≤ b') (ds₁ : List Term) (hd : ds₁.length = q - 2) :
    ¬ Joinable (saw2F j b y) (apps (saw2F j' b' y) ds₁) :=
  shiftAt_of_mismatch hR s (q - 2) hs (fun _ _ _ _ hb hb' => hmis _ _ _ _ hb hb' (saw2F_noHnf hR _ _)
    (saw2F_kfree _ _ hR.kfree) (saw2F_noHnf hR _ _) (saw2F_kfree _ _ hR.kfree)) j b j' b' ds₁ hb hb' hd

/-- **The base case from the shift theory** (`q ≥ 3`): `W(0, y, Z) ⟶h⁵ Z [a, b]` against
`W(1, y, Z') ⟶h* Z' l(Z', W(0, y, Z'))` peels the last two items and leaves `Z ~ Z' · take (q − 2) l'`,
which `ShiftAt y (q − 2)` refutes. -/
theorem Layer2Slots.ofShiftAt (hq : 3 ≤ q) (h : ShiftAt y (q - 2)) : Layer2Slots y l q where
  wbase := by
    intro j b j' b' hb hb' hj
    have hL := hR.length (saw2F j' b' y) (saw2W 0 y (saw2F j' b' y))
    have hU := saw2W_succ hR 0 (saw2F j' b' y)
    rw [← List.take_append_drop (q - 2) (l (saw2F j' b' y) _)] at hU
    have hJ := joinable_apps_of_headSteps (saw2F_noHnf hR j b) (saw2F_noHnf hR j' b')
      (by simp only [List.length_cons, List.length_nil, List.length_drop, hL]; omega)
      (saw2W_zero y _) hU hj
    exact h j b j' b' _ hb hb' (by simp only [List.length_take, hL]; omega) hJ.1

/-- **The base case by the shift** (`q ≥ 3`): one slot pair at distance `q − 2`, for head-divergent
K-free blocks (`Layer2Slots.ofShiftAt` through `saw2_shift`). -/
theorem Layer2Slots.ofShift (hq : 3 ≤ q) (s : Nat) (hs : s + (q - 2) < q)
    (hmis : ∀ (b b' : Nat) (Z Z' : Term), 1 ≤ b → 1 ≤ b' → NoHnf Z → KFree Z → NoHnf Z' → KFree Z' →
      ¬ Joinable ((l Z (saw2W b y Z)).getD s S) ((l Z' (saw2W b' y Z')).getD (s + (q - 2)) S)) :
    Layer2Slots y l q :=
  Layer2Slots.ofShiftAt hR hq fun j b j' b' ds hb hb' hd => saw2_shift hR s hs hmis j b j' b' hb hb' ds hd

/-- **The base case by the all-distance mismatch** (`q ≥ 3`): the mismatch at `d = q − 2`. -/
theorem Layer2Slots.ofMismatch (hq : 3 ≤ q) (hM : Layer2Mismatch y l q) : Layer2Slots y l q := by
  obtain ⟨s, hs, hmis⟩ := hM.mismatch (q - 2) (by omega) (by omega)
  exact Layer2Slots.ofShift hR hq s hs hmis

variable (hS : Layer2Slots y l q)
include hS

/-- **The W-reading**: towers of heights `m` and `m+1` over engines are never convertible — the
comparison descends through the `W`-slot to `W(0, y, Z)` versus `W(1, y, Z')`, the base case
`Layer2Slots.wbase`. -/
theorem saw2_wreading (m j b j' b' : Nat) (hb : 1 ≤ b) (hb' : 1 ≤ b') :
    ¬ Joinable (saw2W m y (saw2F j b y)) (saw2W (m+1) y (saw2F j' b' y)) := by
  induction m with
  | zero => exact hS.wbase j b j' b' hb hb'
  | succ m ih =>
    intro h
    have hJ := joinable_apps_of_headSteps (ds₁ := []) (saw2F_noHnf hR j b) (saw2F_noHnf hR j' b')
      (by simp only [hR.length]) (saw2W_succ hR m _) (saw2W_succ hR (m+1) _) h
    have hw := hJ.2.getD hR.sW (by rw [hR.length]; exact hR.sW_lt)
    rw [hR.wslot, hR.wslot] at hw
    exact ih hw

/-- **One cycle, different counters**: `F(k, b, y)` and `F(k', b, y)` with `k' < k` are not
convertible — after `k'` rounds the second has reset to cycle `b+1`, and one more round each hands
the W-slot `W(b, y, Z₁)` versus `W(b+1, y, Z₂)`. -/
theorem saw2_same_cycle (b k k' : Nat) (hb : 1 ≤ b) (hk : k' < k) : ¬ Joinable (saw2F k b y) (saw2F k' b y) := by
  intro h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
  -- After `k'` rounds (and the reset of the second): `F(d+1, b, y) ~ F(b+2, b+1, y)`.
  have hmid : Joinable (saw2F (d+1) b y) (saw2F (b+2) (b+1) y) := by
    cases k' with
    | zero =>
      rw [Nat.zero_add] at h
      exact h.trans (Joinable.of_steps (HeadSteps.tail (saw2F_reset b y) (HeadSteps.refl _)).steps)
    | succ k'' =>
      have c₁ := saw2Chain hR (k'' + 1 + d, b) 0 (k'' + 1)
      have c₂ := saw2Chain hR (k'', b) 0 (k'' + 1)
      have e₁ := saw2St_countdown (k'' + 1 + d, b) 0 _ _ (k'' + 1) rfl (by omega)
      have e₂ := saw2St_countdown (k'', b) 0 _ _ k'' rfl (Nat.le_refl _)
      rw [show k'' + 1 + d - (k'' + 1) = d by omega] at e₁
      rw [Nat.sub_self] at e₂
      have e₂' : saw2St (k'', b) (0 + (k'' + 1)) = (b+1, b+1) := by
        show saw2Next (saw2St (k'', b) (0 + k'')) = _
        rw [e₂]; rfl
      rw [e₁] at c₁
      rw [e₂'] at c₂
      exact (joinable_apps_of_noHnf (saw2E_noHnf hR _) (saw2E_noHnf hR _)
        (by rw [saw2Flat_length hR, saw2Flat_length hR])
        (((Joinable.of_steps c₁.steps).symm.trans h).trans (Joinable.of_steps c₂.steps))).1
  have hJ := joinable_apps_of_headSteps (ds₁ := []) (saw2F_noHnf hR d b) (saw2F_noHnf hR (b+1) (b+1))
    (by simp only [hR.length]) (saw2F_round hR d b) (saw2F_round hR (b+1) (b+1)) hmid
  have hw := hJ.2.getD hR.sW (by rw [hR.length]; exact hR.sW_lt)
  rw [hR.wslot, hR.wslot] at hw
  exact saw2_wreading hR hS b d b (b+1) (b+1) hb (by omega) hw

end

/-! ## Theorem S′, generic in `y`

For every `y` with the round property and the reading hypothesis, the explicit stream never
recurs: in cycle `b` the state `(b, b)` and the state `(b - p, b)` `p` rounds later have different
counters (`saw2_engines_nonperiodic`), so no engine recurrence holds (`saw2_no_recurrence`, via
Theorem C `saw2_recurrence_periodic`), and the block and item streams are non-periodic. -/

/-- Index `|xs| + t` of `xs ++ (ys ++ zs)` is index `t` of `ys`, for `t < |ys|`. -/
theorem saw2_getD_append_middle (xs ys zs : List Term) {t : Nat} (ht : t < ys.length) :
    (xs ++ (ys ++ zs)).getD (xs.length + t) S = ys.getD t S := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left ht, ← List.getD_eq_getElem?_getD]

/-- Index `|L| - 1 - i` of the reverse of `L` is index `i` of `L`, for `i < |L|`. -/
theorem saw2_getD_reverse (L : List Term) {i : Nat} (hi : i < L.length) :
    L.reverse.getD (L.length - 1 - i) S = L.getD i S := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega), ← List.getD_eq_getElem?_getD]
  congr 1
  omega

/-- The items of rounds `0, …, n-1` from start `s₀`, latest first, above a prefix `pre`. -/
def saw2Items (y : Term) (l : Term → Term → List Term) (s₀ : Nat × Nat) (pre : List Term) (n : Nat) :
    List Term :=
  saw2Flat y l s₀ 0 n ++ pre

/-- Item `i` (1-based, earliest first): `saw2Items i` holds at least `i` items since `q ≥ 1`. -/
def saw2C (y : Term) (l : Term → Term → List Term) (s₀ : Nat × Nat) (pre : List Term) (i : Nat) :
    Term :=
  (saw2Items y l s₀ pre i).reverse.getD (i - 1) S

section
variable {y : Term} {l : Term → Term → List Term} {q : Nat} (hR : Layer2Round y l q)
include hR
variable (hS : Layer2Slots y l q)

include hS in
/-- **The engine stream is non-periodic**: past any round `n₀` and for every period `p ≥ 1`, some
engine is not convertible with the engine `p` rounds later — at the start `(b, b)` of a late cycle
`b > p`, the state `p` rounds later is `(b - p, b)`, a different counter in the same cycle. -/
theorem saw2_engines_nonperiodic (s₀ : Nat × Nat) (n₀ p : Nat) (hp : 1 ≤ p) :
    ∃ i, n₀ ≤ i ∧ ¬ Joinable (saw2E y (saw2St s₀ i)) (saw2E y (saw2St s₀ (i + p))) := by
  have h1 := saw2St_cycleStart s₀ (n₀ + p)
  generalize hb : s₀.2 + (n₀ + p) + 1 = b at h1
  have h2 := saw2St_countdown s₀ _ _ _ p h1 (by omega)
  refine ⟨saw2CycleStart s₀ (n₀ + p), Nat.le_trans (Nat.le_add_right n₀ p) (saw2CycleStart_ge s₀ _), ?_⟩
  rw [h1, h2]
  exact saw2_same_cycle hR hS b (b + 1) (b - p + 1) (by omega) (by omega)

include hS in
/-- **Theorem S′ (generic in `y`)**: the 2-leaf-layer engine never recurs — no engine of the
stream is convertible with a later one. -/
theorem saw2_no_recurrence (s₀ : Nat × Nat) (n p : Nat) (hp : 1 ≤ p) :
    ¬ Joinable (saw2E y (saw2St s₀ n)) (saw2E y (saw2St s₀ (n + p))) := by
  intro h
  obtain ⟨i, hi, hn⟩ := saw2_engines_nonperiodic hR hS s₀ n p hp
  exact hn (saw2_recurrence_periodic hR h i hi).1

include hS in
/-- **The block stream is non-periodic**: past any round `n₀` and for every period `p ≥ 1`, some
block is not item-wise convertible with the block `p` rounds later — slot `sH` carries the engine. -/
theorem saw2_blocks_nonperiodic (s₀) (n₀ p) (hp : 1 ≤ p) :
    ∃ i, n₀ ≤ i ∧ ¬ JoinList (saw2Block y l (saw2St s₀ i)) (saw2Block y l (saw2St s₀ (i + p))) := by
  have h1 := saw2St_cycleStart s₀ (n₀ + p)
  generalize hb : s₀.2 + (n₀ + p) + 1 = b at h1
  have h2 := saw2St_countdown s₀ _ _ _ p h1 (by omega)
  refine ⟨saw2CycleStart s₀ (n₀ + p), Nat.le_trans (Nat.le_add_right n₀ p) (saw2CycleStart_ge s₀ _), ?_⟩
  rw [h1, h2]
  intro hJ
  have h := hJ.getD hR.sH (by rw [saw2Block_length hR]; exact hR.sH_lt)
  dsimp only [saw2Block] at h
  have h' := ((Joinable.of_steps (hR.hslot _ _).steps).symm.trans h).trans
    (Joinable.of_steps (hR.hslot _ _).steps)
  exact saw2_same_cycle hR hS b b (b - p) (by omega) (by omega)
    (joinable_apps_of_noHnf (saw2F_noHnf hR _ _) (saw2F_noHnf hR _ _)
      (by rw [hR.g_length, hR.g_length]) h').1

-- the stream of a term T that head-reduces to the engine of s₀ above a prefix (latest first)
variable {T : Term} {s₀ : Nat × Nat} {pre : List Term} (hT : HeadSteps T (apps (saw2E y s₀) pre))

include hT in
/-- A term that head-reduces to the engine of `s₀` above `pre` head-reduces, for every `n`, to the
engine of round `n` above the items of rounds `0, …, n-1` and `pre`. -/
theorem saw2T_chain (n : Nat) : HeadSteps T (apps (saw2E y (saw2St s₀ n)) (saw2Items y l s₀ pre n)) := by
  have h := (saw2Chain hR s₀ 0 n).congApps pre
  rw [← apps_append, Nat.zero_add] at h
  exact hT.trans h

include hT in
/-- **Canonicity**: every reduct `F ds₁ ds₂` of `T` with head-divergent `F` and `|ds₂|` the number
of items after `n` rounds has `E(s_n) ~ F ds₁` and item-wise `saw2Items n ~ ds₂`. -/
theorem saw2T_items_canonical {F : Term} {ds₁ ds₂ : List Term} (n : Nat) (hF : NoHnf F)
    (hl : (saw2Items y l s₀ pre n).length = ds₂.length) (h2 : T ⟶* apps F (ds₁ ++ ds₂)) :
    Joinable (saw2E y (saw2St s₀ n)) (apps F ds₁) ∧ JoinList (saw2Items y l s₀ pre n) ds₂ := by
  exact items_canonical (saw2E_noHnf hR _) hF hl (saw2T_chain hR hT n).steps h2

/-- Item `|pre| + q n + t + 1` of the stream is item `t` (earliest first) of the block of round `n`. -/
theorem saw2C_block (n t : Nat) (ht : t < q) :
    saw2C y l s₀ pre (pre.length + q * n + t + 1) = (saw2Block y l (saw2St s₀ n)).reverse.getD t S := by
  have hq := hR.q2
  have hle : n ≤ q * n := Nat.le_mul_of_pos_left n (by omega)
  unfold saw2C saw2Items
  rw [Nat.add_sub_cancel]
  obtain ⟨k, hk⟩ : ∃ k, pre.length + q * n + t + 1 = n + 1 + k := ⟨pre.length + q * n + t - n, by omega⟩
  rw [hk, saw2Flat_split s₀ 0 (n + 1) k]
  simp only [saw2Flat, Nat.zero_add, List.reverse_append, List.append_assoc]
  rw [← List.append_assoc pre.reverse,
    show pre.length + q * n + t = (pre.reverse ++ (saw2Flat y l s₀ 0 n).reverse).length + t by
      simp [saw2Flat_length hR]]
  exact saw2_getD_append_middle _ _ _ (by simp [saw2Block_length hR, ht])

include hS in
/-- the same-slot witness at distance `q * p` (constructive): the `hR.sH` slot of the first round of a late
cycle `b` and of the round `p` later in the same cycle -/
theorem saw2_nonperiodic_mul (n₀ p : Nat) (hp : 1 ≤ p) :
    ∃ i, n₀ ≤ i ∧ ¬ Joinable (saw2C y l s₀ pre i) (saw2C y l s₀ pre (i + q * p)) := by
  have hq := hR.q2
  have hsH := hR.sH_lt
  -- A late cycle `b > p`: its start `(b, b)` at round `N`, and `(b - p, b)` at round `N + p`.
  have h1 := saw2St_cycleStart s₀ (n₀ + p + pre.length + 1)
  have hge := saw2CycleStart_ge s₀ (n₀ + p + pre.length + 1)
  generalize saw2CycleStart s₀ (n₀ + p + pre.length + 1) = N at h1 hge
  generalize hb : s₀.2 + (n₀ + p + pre.length + 1) + 1 = b at h1
  have h2 := saw2St_countdown s₀ N b b p h1 (by omega)
  have hle : N ≤ q * N := Nat.le_mul_of_pos_left N (by omega)
  -- Item `q - 1 - sH` of a block (earliest first) is slot `sH`; `q * p` items later is the same
  -- slot of the block `p` rounds later.
  refine ⟨pre.length + q * N + (q - 1 - hR.sH) + 1, by omega, ?_⟩
  intro hJ
  rw [show pre.length + q * N + (q - 1 - hR.sH) + 1 + q * p
      = pre.length + q * (N + p) + (q - 1 - hR.sH) + 1 by rw [Nat.mul_add]; omega,
    saw2C_block hR _ _ (by omega), saw2C_block hR _ _ (by omega), h1, h2] at hJ
  dsimp only [saw2Block] at hJ
  have r1 := saw2_getD_reverse (l (saw2F b b y) (saw2W b y (saw2F b b y))) (i := hR.sH)
    (by rw [hR.length]; exact hsH)
  have r2 := saw2_getD_reverse (l (saw2F (b - p) b y) (saw2W b y (saw2F (b - p) b y))) (i := hR.sH)
    (by rw [hR.length]; exact hsH)
  rw [hR.length] at r1 r2
  rw [r1, r2] at hJ
  have h' := ((Joinable.of_steps (hR.hslot _ _).steps).symm.trans hJ).trans
    (Joinable.of_steps (hR.hslot _ _).steps)
  exact saw2_same_cycle hR hS b b (b - p) (by omega) (by omega)
    (joinable_apps_of_noHnf (saw2F_noHnf hR _ _) (saw2F_noHnf hR _ _)
      (by rw [hR.g_length, hR.g_length]) h').1

include hS in
/-- **The item stream is not eventually periodic for any period `p`**: an eventual period `p`
would iterate to an eventual period `q * p`, which `saw2_nonperiodic_mul` refutes. -/
theorem saw2_nonperiodic (n₀ p : Nat) (hp : 1 ≤ p) :
    ¬ (∀ i, n₀ ≤ i → Joinable (saw2C y l s₀ pre i) (saw2C y l s₀ pre (i + p))) := by
  intro hall
  -- Joinability is transitive, so the period `p` gives every multiple `m * p`.
  have hmul : ∀ i, n₀ ≤ i → ∀ m, Joinable (saw2C y l s₀ pre i) (saw2C y l s₀ pre (i + m * p)) := by
    intro i hi m
    induction m with
    | zero => rw [Nat.zero_mul, Nat.add_zero]; exact ⟨_, Steps.refl _, Steps.refl _⟩
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc]; exact ih.trans (hall _ (by omega))
  obtain ⟨i, hi, hni⟩ := saw2_nonperiodic_mul hR hS n₀ p hp
  exact hni (hmul i hi q)
end

/-! ## Instance 1: the 16-leaf hold-out

The hold-out `S (S (S (S S))) (S (S S)) (S S) (S (S (S (S S))) S)` runs the 2-leaf-layer engine
with `y = S (S (S (S S))) S`, whose round `y Z W ⟶h⁶ Z W e₂ e₃` has three items: `W` itself (slot
`0`), `e₂ = Z (S Z) W` (slot `1`, `Z` under two items) and `e₃ = Z (S Z) (S Z (Z (S Z))) W`.
The literals are those of `probes/stage433_engine2.out`. -/

/-- The trailing argument of the hold-out, `y = S (S (S (S S))) S`. -/
def holdY : Term := app (app S (app S (app S (app S S)))) S

/-- The round items of `holdY` in `apps` order: `[W, Z (S Z) W, Z (S Z) (S Z (Z (S Z))) W]`. -/
def holdL (Z W : Term) : List Term :=
  [W, app (app Z (app S Z)) W, app (app (app Z (app S Z)) (app (app S Z) (app Z (app S Z)))) W]

/-- `holdY` has the round property with three items: `y Z W ⟶h⁶ Z W e₂ e₃`; slot `0` is `W`, slot `1`
is `Z [S Z, W]`. -/
def holdRound : Layer2Round holdY holdL 3 where
  sW := 0
  sH := 1
  g := fun Z W => [app S Z, W]
  r := 2
  kfree := by repeat constructor
  q2 := by decide
  length := fun _ _ => rfl
  round := fun _ _ => headStepsN_sound (n := 6) rfl
  sW_lt := by decide
  wslot := fun _ _ => rfl
  sH_lt := by decide
  hslot := fun _ _ => HeadSteps.refl _
  g_length := fun _ _ => rfl

/-- The all-distance mismatch for `holdY`: slot `0` (a tower `W` over the engine, three items under
`Z`) never joins slot `1` (`Z'` under two items) or slot `2` (`Z'` under three items whose first is
`S Z'`) of another block. -/
theorem holdMismatch : Layer2Mismatch holdY holdL 3 where
  mismatch := by
    intro d hd1 hd2
    refine ⟨0, by omega, ?_⟩
    rw [Nat.zero_add]
    intro b b' Z Z' hb _ hZ hZk hZ' hZk'
    obtain ⟨b'', rfl⟩ : ∃ b'', b = b'' + 1 := ⟨b - 1, by omega⟩
    -- Slot `0` is `W(b''+1, y, Z) ⟶h* Z [W₀, e₂, e₃]` with `W₀ = W(b'', y, Z)`.
    have hU := saw2W_succ holdRound b'' Z
    obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
    · -- Slot `1` is `Z' [S Z', W']`: peeling two items pairs `S Z'` with `e₂ = Z [S Z, W₀]`.
      intro h
      have h' : Joinable (apps Z' [app S Z', saw2W b' holdY Z']) (saw2W (b'' + 1) holdY Z) := h.symm
      have hJ := (joinable_apps_of_headSteps (l₁ := [app S Z', saw2W b' holdY Z'])
        (ds₁ := [saw2W b'' holdY Z]) (ds₂ := (holdL Z (saw2W b'' holdY Z)).drop 1) hZ' hZ rfl
        (HeadSteps.refl _) hU h').2
      have h0 : Joinable (apps Z [app S Z, saw2W b'' holdY Z]) (app S Z') :=
        (hJ.getD 0 (Nat.zero_lt_succ _)).symm
      exact not_joinable_of_noHnf_hnf1 (KFree.app KFree.S hZk') (hZ.apps _) (Steps.refl _) h0
    · -- Slot `2` is `Z' [S Z', S Z' (Z' (S Z')), W']`: peeling three items pairs `W₀` with `S Z'`.
      intro h
      have h' : Joinable (saw2W (b'' + 1) holdY Z)
          (apps Z' [app S Z', app (app S Z') (app Z' (app S Z')), saw2W b' holdY Z']) := h
      have hJ := (joinable_apps_of_headSteps (l₁ := holdL Z (saw2W b'' holdY Z)) (ds₁ := [])
        (ds₂ := [app S Z', app (app S Z') (app Z' (app S Z')), saw2W b' holdY Z']) hZ hZ' rfl hU
        (HeadSteps.refl _) h').2
      have h0 : Joinable (saw2W b'' holdY Z) (app S Z') := hJ.getD 0 (Nat.zero_lt_succ _)
      exact not_joinable_of_noHnf_hnf1 (KFree.app KFree.S hZk') (saw2W_noHnf holdRound b'' hZ hZk)
        (Steps.refl _) h0

/-- The reading hypothesis for `holdY`, by the mismatch at distance `1`. -/
theorem holdSlots : Layer2Slots holdY holdL 3 := Layer2Slots.ofMismatch holdRound (by decide) holdMismatch

/-- The 16-leaf hold-out `S (S (S (S S))) (S (S S)) (S S) (S (S (S (S S))) S)`. -/
def holdT : Term := app (app (app (app S (app S (app S (app S S)))) (app S (app S S))) (app S S)) holdY

/-- The one prefix item the hold-out leaves below the engine of state `(1, 1)`. -/
def holdPrefix : List Term :=
  [app (app (app (app S S) (app (app S (app S S)) (app S S))) (app (app (app S (app S S)) (app S S))
    (app (app S S) (app (app S (app S S)) (app S S))))) (app (app S (app S (app S (app S S)))) S)]

/-- The hold-out reaches the engine `F(2, 1, holdY)` of state `(1, 1)` above one item in 6 head steps. -/
theorem holdT_prefix : HeadSteps holdT (apps (saw2E holdY (1, 1)) holdPrefix) :=
  headStepsN_sound (n := 6) (by decide)

example : saw2St (1, 1) 2 = (2, 2) := by decide

/-- **Theorem S′ for the hold-out**: no engine of the hold-out's stream is convertible with a later one. -/
theorem holdout_no_recurrence (n p : Nat) (hp : 1 ≤ p) :
    ¬ Joinable (saw2E holdY (saw2St (1, 1) n)) (saw2E holdY (saw2St (1, 1) (n + p))) :=
  saw2_no_recurrence holdRound holdSlots (1, 1) n p hp

/-- The hold-out's item stream is not eventually periodic for any period `p ≥ 1`. -/
theorem holdout_nonperiodic (n₀ p : Nat) (hp : 1 ≤ p) :
    ¬ (∀ i, n₀ ≤ i → Joinable (saw2C holdY holdL (1, 1) holdPrefix i)
      (saw2C holdY holdL (1, 1) holdPrefix (i + p))) :=
  saw2_nonperiodic holdRound holdSlots (s₀ := (1, 1)) (pre := holdPrefix) n₀ p hp

/-- Past any item `n₀` and for every `p ≥ 1`, some item of the hold-out's stream is not convertible
with the item `3 p` later (the same slot of the block `p` rounds later). -/
theorem holdout_nonperiodic_mul (n₀ p : Nat) (hp : 1 ≤ p) :
    ∃ i, n₀ ≤ i ∧ ¬ Joinable (saw2C holdY holdL (1, 1) holdPrefix i)
      (saw2C holdY holdL (1, 1) holdPrefix (i + 3 * p)) :=
  saw2_nonperiodic_mul holdRound holdSlots (s₀ := (1, 1)) (pre := holdPrefix) n₀ p hp

/-- **Canonicity for the hold-out**: every reduct `F ds₁ ds₂` of the hold-out with head-divergent `F`
and `|ds₂|` the number of items after `n` rounds has `E(s_n) ~ F ds₁` and item-wise
`saw2Items n ~ ds₂`. -/
theorem holdout_items_canonical {F : Term} {ds₁ ds₂ : List Term} (n : Nat) (hF : NoHnf F)
    (hl : (saw2Items holdY holdL (1, 1) holdPrefix n).length = ds₂.length)
    (h2 : holdT ⟶* apps F (ds₁ ++ ds₂)) :
    Joinable (saw2E holdY (saw2St (1, 1) n)) (apps F ds₁) ∧
      JoinList (saw2Items holdY holdL (1, 1) holdPrefix n) ds₂ :=
  saw2T_items_canonical holdRound holdT_prefix n hF hl h2

/-! ## Instance 2: the 14-leaf companion

The companion `S (S (S S) (S S)) (S S S) (S (S S) (S S))` runs the 2-leaf-layer engine with
`y = S S S c` (`c = saw2c`), whose round `y Z W ⟶h¹³ Z l₀ l₁ l₂ l₃ W` has five items: `l₀ = Z (S S Z)
(S c Z)` (slot `0`, `Z` under two items), `l₁ = l₀ (S S l₀) (Z l₀)`, `l₂ = l₀ (Z l₀) l₁`,
`l₃ = Z (S c Z) l₀` and `W` itself (slot `4`). Every argument `S S Z`, `S c Z` is an hnf with two
arguments. The literals are those of `probes/stage433_engine2.out`. -/

/-- The trailing argument of the companion, `y = S S S c`. -/
def compY : Term := app (app (app S S) S) saw2c

/-- Item `l₀ Z = Z (S S Z) (S c Z)` of the companion's round. -/
def compL0 (Z : Term) : Term := app (app Z (app (app S S) Z)) (app (app S saw2c) Z)

/-- Item `l₁ Z = l₀ Z (S S (l₀ Z)) (Z (l₀ Z))` of the companion's round. -/
def compL1 (Z : Term) : Term := app (app (compL0 Z) (app (app S S) (compL0 Z))) (app Z (compL0 Z))

/-- Item `l₂ Z = l₀ Z (Z (l₀ Z)) (l₁ Z)` of the companion's round. -/
def compL2 (Z : Term) : Term := app (app (compL0 Z) (app Z (compL0 Z))) (compL1 Z)

/-- Item `l₃ Z = Z (S c Z) (l₀ Z)` of the companion's round. -/
def compL3 (Z : Term) : Term := app (app Z (app (app S saw2c) Z)) (compL0 Z)

/-- The round items of `compY` in `apps` order: `[l₀, l₁, l₂, l₃, W]` (from the probe; note the
second argument of `l₀` is `S c Z`, an hnf with two arguments, not `c Z`). -/
def compL (Z W : Term) : List Term := [compL0 Z, compL1 Z, compL2 Z, compL3 Z, W]

/-- `compL` is literally the probe's item list (`probes/stage433_engine2.out`, `comp l`). -/
example (Z W : Term) : compL Z W =
    [app (app Z (app (app S S) Z)) (app (app S (app (app S (app S S)) (app S S))) Z),
     app (app (app (app Z (app (app S S) Z)) (app (app S (app (app S (app S S)) (app S S))) Z)) (app (app S S) (app (app Z (app (app S S) Z)) (app (app S (app (app S (app S S)) (app S S))) Z)))) (app Z (app (app Z (app (app S S) Z)) (app (app S (app (app S (app S S)) (app S S))) Z))),
     app (app (app (app Z (app (app S S) Z)) (app (app S (app (app S (app S S)) (app S S))) Z)) (app Z (app (app Z (app (app S S) Z)) (app (app S (app (app S (app S S)) (app S S))) Z)))) (app (app (app (app Z (app (app S S) Z)) (app (app S (app (app S (app S S)) (app S S))) Z)) (app (app S S) (app (app Z (app (app S S) Z)) (app (app S (app (app S (app S S)) (app S S))) Z)))) (app Z (app (app Z (app (app S S) Z)) (app (app S (app (app S (app S S)) (app S S))) Z)))),
     app (app Z (app (app S (app (app S (app S S)) (app S S))) Z)) (app (app Z (app (app S S) Z)) (app (app S (app (app S (app S S)) (app S S))) Z)),
     W] := rfl

/-- `compY` has the round property with five items: `y Z W ⟶h¹³ Z l₀ l₁ l₂ l₃ W`; slot `4` is `W`,
slot `0` is `Z [S S Z, S c Z]`. -/
def compRound : Layer2Round compY compL 5 where
  sW := 4
  sH := 0
  g := fun Z _ => [app (app S S) Z, app (app S saw2c) Z]
  r := 2
  kfree := by repeat constructor
  q2 := by decide
  length := fun _ _ => rfl
  round := fun _ _ => headStepsN_sound (n := 13) rfl
  sW_lt := by decide
  wslot := fun _ _ => rfl
  sH_lt := by decide
  hslot := fun _ _ => HeadSteps.refl _
  g_length := fun _ _ => rfl

/-- The all-distance mismatch for `compY`: slot `0` (`Z` under the two hnfs `S S Z`, `S c Z`) never
joins slot `1`, `2`, `3` (`Z'` under four, four, two items) or slot `4` (a tower `W` over the
engine, `Z'` under five items) of another block — each peel pairs an hnf `S a b` with a
head-divergent term. -/
theorem compMismatch : Layer2Mismatch compY compL 5 where
  mismatch := by
    intro d hd1 hd2
    refine ⟨0, by omega, ?_⟩
    rw [Nat.zero_add]
    intro b b' Z Z' _ hb' hZ hZk hZ' hZk'
    -- Slot `0` is `l₀ Z = Z [S S Z, S c Z]`; both items are hnfs `S a b`.
    let g₀ := [app (app S S) Z, app (app S saw2c) Z]
    have hT : HeadSteps (compL0 Z) (apps Z g₀) := HeadSteps.refl _
    have hSS : KFree (app (app S S) Z) := KFree.app (KFree.app KFree.S KFree.S) hZk
    have hSc : KFree (app (app S saw2c) Z) := KFree.app (KFree.app KFree.S saw2c_kfree) hZk
    obtain rfl | rfl | rfl | rfl : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    · -- Slot `1` is `Z' [S S Z', S c Z', S S l₀', Z' l₀']`: peeling pairs `S c Z` with `Z' l₀'`.
      intro h
      have h' : Joinable (compL0 Z) (compL1 Z') := h
      have hJ := (joinable_apps_of_headSteps (l₁ := g₀) (ds₁ := [app (app S S) Z', app (app S saw2c) Z'])
        (ds₂ := [app (app S S) (compL0 Z'), app Z' (compL0 Z')]) hZ hZ' rfl hT
        (HeadSteps.refl _) h').2
      have h1 : Joinable (app Z' (compL0 Z')) (app (app S saw2c) Z) := (hJ.getD 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).symm
      exact not_joinable_of_noHnf_hnf2 hSc (hZ'.app _) (Steps.refl _) h1
    · -- Slot `2` is `Z' [S S Z', S c Z', Z' l₀', l₁']`: peeling pairs `S S Z` with `Z' l₀'`.
      intro h
      have h' : Joinable (compL0 Z) (compL2 Z') := h
      have hJ := (joinable_apps_of_headSteps (l₁ := g₀) (ds₁ := [app (app S S) Z', app (app S saw2c) Z'])
        (ds₂ := [app Z' (compL0 Z'), compL1 Z']) hZ hZ' rfl hT (HeadSteps.refl _) h').2
      have h0 : Joinable (app Z' (compL0 Z')) (app (app S S) Z) := (hJ.getD 0 (Nat.zero_lt_succ _)).symm
      exact not_joinable_of_noHnf_hnf2 hSS (hZ'.app _) (Steps.refl _) h0
    · -- Slot `3` is `Z' [S c Z', l₀']`: equal lengths pair `S c Z` with `l₀'`.
      intro h
      have h' : Joinable (compL0 Z) (compL3 Z') := h
      have hJ := (joinable_apps_of_headSteps (l₁ := g₀) (ds₁ := [])
        (ds₂ := [app (app S saw2c) Z', compL0 Z']) hZ hZ' rfl hT (HeadSteps.refl _) h').2
      have h1 : Joinable (compL0 Z') (app (app S saw2c) Z) := (hJ.getD 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))).symm
      exact not_joinable_of_noHnf_hnf2 hSc (hZ'.apps [app (app S S) Z', app (app S saw2c) Z']) (Steps.refl _) h1
    · -- Slot `4` is `W(b''+1, y, Z') ⟶h* Z' [l₀', l₁', l₂', l₃', W₀']`: peeling pairs `S S Z` with `l₃'`.
      obtain ⟨b'', rfl⟩ : ∃ b'', b' = b'' + 1 := ⟨b' - 1, by omega⟩
      intro h
      have h' : Joinable (compL0 Z) (saw2W (b'' + 1) compY Z') := h
      have hJ := (joinable_apps_of_headSteps (l₁ := g₀) (ds₁ := [compL0 Z', compL1 Z', compL2 Z'])
        (ds₂ := [compL3 Z', saw2W b'' compY Z']) hZ hZ' rfl hT (saw2W_succ compRound b'' Z') h').2
      have h0 : Joinable (compL3 Z') (app (app S S) Z) := (hJ.getD 0 (Nat.zero_lt_succ _)).symm
      exact not_joinable_of_noHnf_hnf2 hSS (hZ'.apps [app (app S saw2c) Z', compL0 Z']) (Steps.refl _) h0

/-- The reading hypothesis for `compY`, by the mismatch at distance `3`. -/
theorem compSlots : Layer2Slots compY compL 5 := Layer2Slots.ofMismatch compRound (by decide) compMismatch

/-- The 14-leaf companion `S (S (S S) (S S)) (S S S) (S (S S) (S S))`. -/
def compT : Term := app (app (app S saw2c) (app (app S S) S)) saw2c

/-- The companion reaches the engine `F(1, 0, compY)` of state `(0, 0)` in 2 head steps, and after
one round the engine of state `(1, 1)` above the five items of state `(0, 0)`. -/
theorem compT_prefix : HeadSteps compT (apps (saw2E compY (1, 1)) (saw2Block compY compL (0, 0))) :=
  (headStepsN_sound (n := 2) (by decide : headStepsN 2 compT = some (saw2E compY (0, 0)))).trans
    (saw2E_round compRound (0, 0))

/-- **Theorem S′ for the companion**: no engine of the companion's stream is convertible with a
later one. -/
theorem companion_no_recurrence (n p : Nat) (hp : 1 ≤ p) :
    ¬ Joinable (saw2E compY (saw2St (1, 1) n)) (saw2E compY (saw2St (1, 1) (n + p))) :=
  saw2_no_recurrence compRound compSlots (1, 1) n p hp

/-- The companion's item stream is not eventually periodic for any period `p ≥ 1`. -/
theorem companion_nonperiodic (n₀ p : Nat) (hp : 1 ≤ p) :
    ¬ (∀ i, n₀ ≤ i → Joinable (saw2C compY compL (1, 1) (saw2Block compY compL (0, 0)) i)
                              (saw2C compY compL (1, 1) (saw2Block compY compL (0, 0)) (i + p))) :=
  saw2_nonperiodic compRound compSlots (s₀ := (1, 1)) (pre := saw2Block compY compL (0, 0)) n₀ p hp

/-- Past any item `n₀` and for every `p ≥ 1`, some item of the companion's stream is not
convertible with the item `5 p` later (the same slot of the block `p` rounds later). -/
theorem companion_nonperiodic_mul (n₀ p : Nat) (hp : 1 ≤ p) :
    ∃ i, n₀ ≤ i ∧ ¬ Joinable (saw2C compY compL (1, 1) (saw2Block compY compL (0, 0)) i)
                             (saw2C compY compL (1, 1) (saw2Block compY compL (0, 0)) (i + 5 * p)) :=
  saw2_nonperiodic_mul compRound compSlots (s₀ := (1, 1)) (pre := saw2Block compY compL (0, 0)) n₀ p hp

/-- **Canonicity for the companion**: every reduct `F ds₁ ds₂` of the companion with head-divergent
`F` and `|ds₂|` the number of items after `n` rounds has `E(s_n) ~ F ds₁` and item-wise
`saw2Items n ~ ds₂`. -/
theorem companion_items_canonical {F : Term} {ds₁ ds₂ : List Term} (n : Nat) (hF : NoHnf F)
    (hl : (saw2Items compY compL (1, 1) (saw2Block compY compL (0, 0)) n).length = ds₂.length)
    (h2 : compT ⟶* apps F (ds₁ ++ ds₂)) :
    Joinable (saw2E compY (saw2St (1, 1) n)) (apps F ds₁) ∧
      JoinList (saw2Items compY compL (1, 1) (saw2Block compY compL (0, 0)) n) ds₂ :=
  saw2T_items_canonical compRound compT_prefix n hF hl h2
