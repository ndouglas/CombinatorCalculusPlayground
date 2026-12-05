--! # Stage 448: SClass — the F(j, b) family, its head-step identities, and NoHnf of `c S F`
-- N16's Theorem R (`docs/rta97-n16-recon-2026-12-05.md` §1.1) refutes C34: the convertibility class of
-- `F(0,0)` is not a regular tree language. This file holds its reduction ingredients.
--
-- **The family.** `c = S (S S) (S S)`, `T_n x = (S S)ⁿ x` (`T 0 x = x`, `T (n+1) x = S S (T n x)`),
-- `F j b = T_j c (T_{b+1} c) S`, `Φ_a X = S X (T_a c S X)`.
--
-- **The identities** (all head steps, generic in the indices and the arguments):
--   * P  : `T_{n+1} c S X ⟶ₕ² S X (T_n c S X)` (`P_head`);
--   * U1 : `F (j+1) b ⟶ₕ⁴ Φ_b (F j b)` (`U1_head`);
--   * U2 : `F 0 b ⟶ₕ⁵ Φ_{b+1} (F (b+1) (b+1))` (`U2_head`);
--   * W  : `c S X ⟶ₕ⁵ X W' (S X W')`, `W' = S (S S S) X` (`W_head`).
-- `⟶*` versions: `P`, `U1`, `U2`, `W`.
--
-- **NoHnf** (`noHnf_cSF`). Invariant `Inv s :≡ s = F j b r r⃗` (an F-term under at least one argument; N16
-- says ≥ 2, but one suffices). U1/U2 are head steps of `F j b` alone, so under the arguments they take
-- `F j b r r⃗` to `S G Y r r⃗` (`G` an F-term), and one more head step gives `G r (Y r) r⃗` — again in `Inv`
-- (`inv_next`). `NoHnf.of_headCycle` concludes (`noHnf_of_inv`); `c S X` reaches `X W' (S X W')` by W.
import CombinatorCalculusPlayground.Universality.Sawtooth

open Term

namespace SClass

/-! ## The family -/

/-- `c = S (S S) (S S)`. -/
def c : Term := app (app S (app S S)) (app S S)

/-- `T n x = (S S)ⁿ x`. -/
def T : Nat → Term → Term
  | 0, x => x
  | n + 1, x => app (app S S) (T n x)

/-- `F j b = T_j c (T_{b+1} c) S`. -/
def F (j b : Nat) : Term := app (app (T j c) (T (b + 1) c)) S

/-- `Φ_a X = S X (T_a c S X)`. -/
def Phi (a : Nat) (X : Term) : Term := app (app S X) (app (app (T a c) S) X)

/-- `W' = S (S S S) X`, the argument produced by W. -/
def Wt (X : Term) : Term := app (app S (app (app S S) S)) X

@[simp] theorem T_zero (x : Term) : T 0 x = x := rfl
theorem T_succ (n : Nat) (x : Term) : T (n + 1) x = app (app S S) (T n x) := rfl

/-! ## Concrete checks (TDD) -/

example : headStepsN 4 (F 1 0) = some (Phi 0 (F 0 0)) := by decide
example : headStepsN 4 (F 3 2) = some (Phi 2 (F 2 2)) := by decide
example : headStepsN 5 (F 0 0) = some (Phi 1 (F 1 1)) := by decide
example : headStepsN 5 (F 0 2) = some (Phi 3 (F 3 3)) := by decide
example : headStepsN 2 (app (app (T 3 c) S) (F 1 1)) =
    some (app (app S (F 1 1)) (app (app (T 2 c) S) (F 1 1))) := by decide
example : headStepsN 5 (app (app c S) (F 0 0)) =
    some (app (app (F 0 0) (Wt (F 0 0))) (app (app S (F 0 0)) (Wt (F 0 0)))) := by decide

/-! ## The identities as head steps -/

/-- **P**: `T_{n+1} c S X ⟶ₕ² S X (T_n c S X)`. -/
theorem P_head (n : Nat) (X : Term) :
    HeadSteps (app (app (T (n + 1) c) S) X) (app (app S X) (app (app (T n c) S) X)) :=
  .tail (.arg X (.root S (T n c) S)) (.tail (.root S (app (T n c) S) X) (.refl _))

/-- **U1**: `F (j+1) b ⟶ₕ⁴ Φ_b (F j b)`; the first step is split off for `NoHnf.of_headCycle`. -/
theorem U1_head (j b : Nat) :
    HeadStep (F (j + 1) b) (app (app (app S (T (b + 1) c)) (app (T j c) (T (b + 1) c))) S) ∧
    HeadSteps (app (app (app S (T (b + 1) c)) (app (T j c) (T (b + 1) c))) S) (Phi b (F j b)) :=
  ⟨.arg S (.root S (T j c) (T (b + 1) c)),
    .tail (.root (T (b + 1) c) (app (T j c) (T (b + 1) c)) S) (P_head b (F j b))⟩

/-- **U2**: `F 0 b ⟶ₕ⁵ Φ_{b+1} (F (b+1) (b+1))`; the first step is split off. -/
theorem U2_head (b : Nat) :
    HeadStep (F 0 b) (app (app (app (app S S) (T (b + 1) c)) (app (app S S) (T (b + 1) c))) S) ∧
    HeadSteps (app (app (app (app S S) (T (b + 1) c)) (app (app S S) (T (b + 1) c))) S)
      (Phi (b + 1) (F (b + 1) (b + 1))) :=
  ⟨.arg S (.root (app S S) (app S S) (T (b + 1) c)),
    .tail (.arg S (.root S (T (b + 1) c) (app (app S S) (T (b + 1) c))))
      (.tail (.root (app (app S S) (T (b + 1) c)) (app (T (b + 1) c) (app (app S S) (T (b + 1) c))) S)
        (P_head (b + 1) (F (b + 1) (b + 1))))⟩

/-- **W**: `c S X ⟶ₕ⁵ X W' (S X W')`, `W' = S (S S S) X`; the first step is split off. -/
theorem W_head (X : Term) :
    HeadStep (app (app c S) X) (app (app (app (app S S) S) (app (app S S) S)) X) ∧
    HeadSteps (app (app (app (app S S) S) (app (app S S) S)) X)
      (app (app X (Wt X)) (app (app S X) (Wt X))) :=
  ⟨.arg X (.root (app S S) (app S S) S),
    .tail (.arg X (.root S S (app (app S S) S)))
      (.tail (.root (app (app S S) S) (app S (app (app S S) S)) X)
        (.tail (.arg (Wt X) (.root S S X)) (.tail (.root X (app S X) (Wt X)) (.refl _))))⟩

/-! ## The identities as reductions -/

/-- **P**: `T_{n+1} c S X ⟶* S X (T_n c S X)`. -/
theorem P (n : Nat) (X : Term) :
    app (app (T (n + 1) c) S) X ⟶* app (app S X) (app (app (T n c) S) X) :=
  (P_head n X).steps

/-- **U1**: `F (j+1) b ⟶* Φ_b (F j b)`. -/
theorem U1 (j b : Nat) : F (j + 1) b ⟶* Phi b (F j b) :=
  (HeadSteps.tail (U1_head j b).1 (U1_head j b).2).steps

/-- **U2**: `F 0 b ⟶* Φ_{b+1} (F (b+1) (b+1))`. -/
theorem U2 (b : Nat) : F 0 b ⟶* Phi (b + 1) (F (b + 1) (b + 1)) :=
  (HeadSteps.tail (U2_head b).1 (U2_head b).2).steps

/-- **W**: `c S X ⟶* X W' (S X W')`. -/
theorem W (X : Term) : app (app c S) X ⟶* app (app X (Wt X)) (app (app S X) (Wt X)) :=
  (HeadSteps.tail (W_head X).1 (W_head X).2).steps

/-! ## K-freeness -/

theorem kFree_c : KFree c := kFree_iff.mp rfl

theorem kFree_T {x : Term} (hx : KFree x) : ∀ n, KFree (T n x)
  | 0 => hx
  | n + 1 => .app (.app .S .S) (kFree_T hx n)

theorem kFree_F (j b : Nat) : KFree (F j b) :=
  .app (.app (kFree_T kFree_c j) (kFree_T kFree_c (b + 1))) .S

/-! ## NoHnf by a head cycle -/

/-- **The head-cycle invariant**: an F-term under at least one argument. -/
def Inv (s : Term) : Prop := ∃ j b r rs, s = apps (F j b) (r :: rs)

/-- Every F-term takes at least one head step to some `Φ_a G` with `G` an F-term (U1 or U2). -/
theorem F_unfold (j b : Nat) :
    ∃ a j' b' s₁, HeadStep (F j b) s₁ ∧ HeadSteps s₁ (Phi a (F j' b')) := by
  cases j with
  | zero => exact ⟨_, _, _, _, (U2_head b).1, (U2_head b).2⟩
  | succ j => exact ⟨_, _, _, _, (U1_head j b).1, (U1_head j b).2⟩

/-- **The head cycle**: every invariant state re-enters the invariant after at least one head step. -/
theorem inv_next {s : Term} (hs : Inv s) :
    ∃ s₁ s', HeadStep s s₁ ∧ HeadSteps s₁ s' ∧ Inv s' := by
  obtain ⟨j, b, r, rs, rfl⟩ := hs
  obtain ⟨a, j', b', s₁, h1, h2⟩ := F_unfold j b
  refine ⟨apps s₁ (r :: rs), apps (F j' b') (r :: app (app (app (T a c) S) (F j' b')) r :: rs),
    h1.apps (r :: rs), ?_, ⟨j', b', r, _, rfl⟩⟩
  exact (h2.congApps (r :: rs)).trans (.tail ((HeadStep.root (F j' b') _ r).apps rs) (.refl _))

/-- **NoHnf of every invariant state** (`NoHnf.of_headCycle`). -/
theorem noHnf_of_inv {s : Term} (hK : KFree s) (hs : Inv s) : NoHnf s :=
  NoHnf.of_headCycle hK Inv (fun _ h => inv_next h) hs

/-- An F-term under at least one K-free argument is head-divergent. -/
theorem noHnf_F_apps {j b : Nat} {r : Term} {rs : List Term} (hK : KFree (apps (F j b) (r :: rs))) :
    NoHnf (apps (F j b) (r :: rs)) :=
  noHnf_of_inv hK ⟨j, b, r, rs, rfl⟩

/-- **N**: `c S (F j b)` is head-divergent (W, then the head cycle). -/
theorem noHnf_cSF (j b : Nat) : NoHnf (app (app c S) (F j b)) := by
  have hK : KFree (app (app c S) (F j b)) := .app (.app kFree_c .S) (kFree_F j b)
  have hW := HeadSteps.tail (W_head (F j b)).1 (W_head (F j b)).2
  exact NoHnf.of_headSteps_to hK hW
    (noHnf_of_inv (hK.of_steps hW.steps) ⟨j, b, Wt (F j b), [app (app S (F j b)) (Wt (F j b))], rfl⟩)

end SClass
