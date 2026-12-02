--! # Stage 431: the sawtooth engine in Lean, generic in the trailing argument
-- The 11-leaf term `T₀ = S S S (S (S S)) (S (S S)) S` (`sawT0`) has a head-divergent engine
-- that, after 27 head steps, is a two-parameter family built from the tower
-- `T_n x = S (S S) (⋯ (S (S S) x))` over `w = S (S (S S)) (S (S S))` (`sawW`). This file
-- defines the family and proves its transitions as explicit head reductions: the generic round
-- of `S (S S) x y' y` (`sawG_round`), the countdown `A(k+1, b) ⟶h* A(k, b) · item`
-- (`sawA_succ_round`), the refill `A(0, b) ⟶h* R(b) · item' ` and `R(b) ⟶h* A(b+1, b+1)`
-- (`sawA_zero_round`, `sawR_step`), and the 27-step prefix of `T₀` by computation with an
-- executable head-step function (`headStep?`, `headStepsN`, `sawT0_prefix`).
--
-- Every lemma is stated for an ARBITRARY trailing argument `y`, because `y` always sits below
-- the head redex: the stream of an item `sawItem j b S` replays the engine with `S` replaced by
-- `tower 1 (sawZ j b)` (`sawZ_app_tower1`), and the stream of `T₀` itself is the case `y = S`.
-- The Python twin is `probes/stage431_engine.py`; the prefix literals are copied from
-- `probes/stage431_engine.out`.
import CombinatorCalculusPlayground.Universality.HeadNorm

open Term

/-- `w = S (S (S S)) (S (S S))`, the base of every tower. -/
def sawW : Term := app (app S (app S (app S S))) (app S (app S S))

/-- `tower n x = S (S S) (S (S S) (⋯ (S (S S) x)))` with `n` copies of `S (S S)`. -/
def tower : Nat → Term → Term
  | 0, x => x
  | n + 1, x => app (app S (app S S)) (tower n x)

/-- the generic round engine `S (S S) x y' y` -/
def sawG (x y' y : Term) : Term := app (app (app (app S (app S S)) x) y') y

/-- `B_y(k, z) = S (S S) (T_k w) z y` -/
def sawB (k : Nat) (z y : Term) : Term := sawG (tower k sawW) z y

/-- `Z(j, b) = S (S S) (T_j w) (T_{b+1} w)`, the replayed head inside an item. -/
def sawZ (j b : Nat) : Term := app (app (app S (app S S)) (tower j sawW)) (tower (b+1) sawW)

/-- The countdown engine `A_y(k, b) = B_y(k, T_{b+1} w)`. -/
def sawA (k b : Nat) (y : Term) : Term := sawB k (tower (b+1) sawW) y

/-- The refill engine `R_y(b) = w (T_{b+1} w) y`. -/
def sawR (b : Nat) (y : Term) : Term := app (app sawW (tower (b+1) sawW)) y

/-- The item emitted by the countdown round `A(j+1, b) → A(j, b)`. -/
def sawItem (j b : Nat) (y : Term) : Term := sawB b (sawZ j b) y

/-- The item emitted by the refill round `A(0, b) → R(b)`. -/
def sawItem' (b : Nat) (y : Term) : Term := sawB b (app sawW (tower (b+1) sawW)) y

/-- `T₀ = S S S (S (S S)) (S (S S)) S`. -/
def sawT0 : Term := app (app (app (app (app S S) S) (app S (app S S))) (app S (app S S))) S

/-- The six items `T₀` emits in its first 27 head steps, bottom (earliest, outermost) first;
copied from `PREFIX_ITEMS` in `probes/stage431_engine.out`. -/
def sawPrefix : List Term :=
  [ app (app S (app (app (app S (app S (app S S))) (app S (app S S))) S)) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S),
    app (app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app (app S (app S S)) S) (app S (app (app S (app S S)) S))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S))) (app (app (app (app (app (app S (app S S)) S) (app S (app (app S (app S S)) S))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)) (app S (app (app (app (app S (app S S)) S) (app S (app (app S (app S S)) S))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)))) (app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app (app S (app S S)) S) (app S (app (app S (app S S)) S))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)))),
    app (app (app (app (app (app S (app S S)) S) (app S (app (app S (app S S)) S))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)) (app S (app (app (app (app S (app S S)) S) (app S (app (app S (app S S)) S))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)))) (app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app (app S (app S S)) S) (app S (app (app S (app S S)) S))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S))),
    app (app (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)) (app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)))) (app (app (app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S))) (app S (app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S))))) (app (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)) (app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S))))),
    app (app (app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S))) (app S (app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S))))) (app (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)) (app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)))),
    app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) ]

/-- The unique head step, if any: fire the head redex `S f g x` at the bottom of the spine. -/
def headStep? : Term → Option Term
  | app (app (app S f) g) x => some (app (app f x) (app g x))
  | app t a => (headStep? t).map (fun u => app u a)
  | S => none
  | K => none

/-- `n` head steps (`none` if the head sequence stops earlier). -/
def headStepsN : Nat → Term → Option Term
  | 0, t => some t
  | n + 1, t => (headStep? t).bind (headStepsN n)

theorem headStep?_sound {t u : Term} (h : headStep? t = some u) : HeadStep t u := by
  fun_induction headStep? t generalizing u with
  | case1 f g x =>
    simp only [Option.some.injEq] at h
    subst h
    exact HeadStep.root f g x
  | case2 t a _ ih =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact HeadStep.arg a (ih hv)
  | case3 => simp at h
  | case4 => simp at h

theorem headStepsN_sound {n : Nat} {t u : Term} (h : headStepsN n t = some u) : HeadSteps t u := by
  induction n generalizing t with
  | zero =>
    simp only [headStepsN, Option.some.injEq] at h
    subst h
    exact HeadSteps.refl t
  | succ n ih =>
    simp only [headStepsN, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, hn⟩ := h
    exact HeadSteps.tail (headStep?_sound hv) (ih hn)

/-- The generic round: `S (S S) x y' y ⟶h³ x y' y (y' (x y') y)`. -/
theorem sawG_round (x y' y : Term) :
    HeadSteps (sawG x y' y) (app (app (app x y') y) (app (app y' (app x y')) y)) := by
  show HeadSteps (app (app (app (app S (app S S)) x) y') y) _
  exact HeadSteps.tail (HeadStep.arg y (HeadStep.root (app S S) x y'))
    (HeadSteps.tail (HeadStep.arg y (HeadStep.root S y' (app x y')))
      (HeadSteps.tail (HeadStep.root (app x y') (app y' (app x y')) y) (HeadSteps.refl _)))

/-- Countdown of `B`: the round leaves `B(k, z)` on top of a new item. -/
theorem sawB_succ (k : Nat) (z y : Term) :
    HeadSteps (sawB (k+1) z y) (app (sawB k z y) (app (app z (app (tower (k+1) sawW) z)) y)) := by
  exact sawG_round (tower (k+1) sawW) z y

/-- The bottom round of `B`: the head becomes `w z y`. -/
theorem sawB_zero (z y : Term) :
    HeadSteps (sawB 0 z y) (app (app (app sawW z) y) (app (app z (app sawW z)) y)) := by
  exact sawG_round sawW z y

/-- `w z y ⟶h S (S S) z (T_1 z) y`. -/
theorem sawW_step (z y : Term) : HeadStep (app (app sawW z) y) (sawG z (tower 1 z) y) := by
  exact HeadStep.arg y (HeadStep.root (app S (app S S)) (app S (app S S)) z)

/-- The refill: `R(b) ⟶h* A(b+1, b+1)`. -/
theorem sawR_step (b : Nat) (y : Term) : HeadSteps (sawR b y) (sawA (b+1) (b+1) y) := by
  exact HeadSteps.tail (sawW_step (tower (b+1) sawW) y) (HeadSteps.refl _)

/-- The countdown round: `A(k+1, b) ⟶h* A(k, b) · item(k, b)`. -/
theorem sawA_succ_round (k b : Nat) (y : Term) :
    HeadSteps (sawA (k+1) b y) (app (sawA k b y) (sawItem k b y)) := by
  exact sawB_succ k (tower (b+1) sawW) y

/-- The refill round: `A(0, b) ⟶h* R(b) · item'(b)`. -/
theorem sawA_zero_round (b : Nat) (y : Term) :
    HeadSteps (sawA 0 b y) (app (sawR b y) (sawItem' b y)) := by
  exact sawB_zero (tower (b+1) sawW) y

/-- An item's head `Z(j, b)` applied to `T_1 Z(j, b)` IS the countdown engine with that trailing
argument: the item's stream replays the engine. -/
theorem sawZ_app_tower1 (j b : Nat) :
    app (sawZ j b) (tower 1 (sawZ j b)) = sawA j b (tower 1 (sawZ j b)) := by
  rfl

/-- **The 27-step prefix**: `T₀ ⟶h²⁷ A(1, 1) c₆ ⋯ c₁` (by computation). -/
theorem sawT0_prefix : HeadSteps sawT0 (apps (sawA 1 1 S) sawPrefix.reverse) := by
  exact headStepsN_sound (by decide : headStepsN 27 sawT0 = some (apps (sawA 1 1 S) sawPrefix.reverse))

/-! ## Head divergence of the engines, for every trailing argument

The head sequence of `A_y(k, b)` cycles through six parametric shapes (`SawShape`): the engine
`A_y(k, b)`, the two intermediate terms of its round (countdown for `k + 1`, bottom for `0`),
and the refill engine `R_y(b)`. In each the trailing `y` sits below the head redex, and the
items already pushed are applied outside (`SawState`). That set is closed under one head step
and has spine length ≥ 3 everywhere, so `NoHnf.of_headInvariant` applies. -/

/-- `apps` over a concatenation: `t (as ++ bs) = (t as) bs`. -/
theorem apps_append (t : Term) (as bs : List Term) : apps t (as ++ bs) = apps (apps t as) bs := by
  induction as generalizing t with
  | nil => rfl
  | cons a as ih => exact ih (app t a)

/-- A head step of the operator is a head step of the operator applied to any arguments. -/
theorem HeadStep.apps {e e' : Term} (h : HeadStep e e') :
    ∀ as : List Term, HeadStep (apps e as) (apps e' as) := by
  intro as
  induction as generalizing e e' with
  | nil => exact h
  | cons a as ih => exact ih (HeadStep.arg a h)

/-- Each argument adds one to the spine. -/
theorem spineLength_apps (e : Term) (as : List Term) :
    spineLength (apps e as) = spineLength e + as.length := by
  induction as generalizing e with
  | nil => rfl
  | cons a as ih => simp only [apps_cons, ih, spineLength, List.length_cons]; omega

/-- The six bare engine shapes, each with an arbitrary trailing argument `y`: `A_y(k, b)`; the two
intermediate terms of its countdown round `S S T (X T) y` and `S (X T) (T (X T)) y` with
`T = T_{b+1} w`, `X = T_{k+1} w`; the refill engine `R_y(b)`; and the two intermediate terms of
the bottom round, with `w` in place of `X`. -/
def SawShape (t : Term) : Prop :=
  (∃ k b y, t = sawA k b y) ∨
  (∃ k b y, t = app (app (app (app S S) (tower (b+1) sawW))
    (app (tower (k+1) sawW) (tower (b+1) sawW))) y) ∨
  (∃ k b y, t = app (app (app S (app (tower (k+1) sawW) (tower (b+1) sawW)))
    (app (tower (b+1) sawW) (app (tower (k+1) sawW) (tower (b+1) sawW)))) y) ∨
  (∃ b y, t = sawR b y) ∨
  (∃ b y, t = app (app (app (app S S) (tower (b+1) sawW)) (app sawW (tower (b+1) sawW))) y) ∨
  (∃ b y, t = app (app (app S (app sawW (tower (b+1) sawW)))
    (app (tower (b+1) sawW) (app sawW (tower (b+1) sawW)))) y)

/-- An engine shape with the items it has pushed applied outside. -/
def SawState (t : Term) : Prop := ∃ e as, SawShape e ∧ t = apps e as

/-- Every engine shape has its head `S` under at least three arguments. -/
theorem sawShape_spine {e : Term} (h : SawShape e) : 3 ≤ spineLength e := by
  rcases h with ⟨k, b, y, rfl⟩ | ⟨k, b, y, rfl⟩ | ⟨k, b, y, rfl⟩ | ⟨b, y, rfl⟩ | ⟨b, y, rfl⟩ |
      ⟨b, y, rfl⟩ <;>
    simp [spineLength, sawA, sawB, sawG, sawR, sawW]

/-- Every engine shape makes one head step to an engine shape under (possibly) a new item. -/
theorem sawShape_next {e : Term} (h : SawShape e) :
    ∃ e' as, SawShape e' ∧ HeadStep e (apps e' as) := by
  rcases h with ⟨k, b, y, rfl⟩ | ⟨k, b, y, rfl⟩ | ⟨k, b, y, rfl⟩ | ⟨b, y, rfl⟩ | ⟨b, y, rfl⟩ |
      ⟨b, y, rfl⟩
  · cases k with
    | succ k =>
      exact ⟨_, [], Or.inr (Or.inl ⟨k, b, y, rfl⟩),
        HeadStep.arg y (HeadStep.root (app S S) (tower (k+1) sawW) (tower (b+1) sawW))⟩
    | zero =>
      exact ⟨_, [], Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, y, rfl⟩)))),
        HeadStep.arg y (HeadStep.root (app S S) sawW (tower (b+1) sawW))⟩
  · exact ⟨_, [], Or.inr (Or.inr (Or.inl ⟨k, b, y, rfl⟩)),
      HeadStep.arg y
        (HeadStep.root S (tower (b+1) sawW) (app (tower (k+1) sawW) (tower (b+1) sawW)))⟩
  · exact ⟨sawA k b y, [sawItem k b y], Or.inl ⟨k, b, y, rfl⟩,
      HeadStep.root (app (tower (k+1) sawW) (tower (b+1) sawW))
        (app (tower (b+1) sawW) (app (tower (k+1) sawW) (tower (b+1) sawW))) y⟩
  · exact ⟨sawA (b+1) (b+1) y, [], Or.inl ⟨b+1, b+1, y, rfl⟩, sawW_step (tower (b+1) sawW) y⟩
  · exact ⟨_, [], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, y, rfl⟩)))),
      HeadStep.arg y (HeadStep.root S (tower (b+1) sawW) (app sawW (tower (b+1) sawW)))⟩
  · exact ⟨sawR b y, [sawItem' b y], Or.inr (Or.inr (Or.inr (Or.inl ⟨b, y, rfl⟩))),
      HeadStep.root (app sawW (tower (b+1) sawW))
        (app (tower (b+1) sawW) (app sawW (tower (b+1) sawW))) y⟩

/-- Engine states are closed under the head step. -/
theorem sawState_next {t : Term} (h : SawState t) : ∃ t', HeadStep t t' ∧ SawState t' := by
  obtain ⟨e, as, he, rfl⟩ := h
  obtain ⟨e', as', he', hs⟩ := sawShape_next he
  exact ⟨apps e' (as' ++ as), (apps_append e' as' as) ▸ hs.apps as, e', as' ++ as, he', rfl⟩

/-- Every engine state has its head `S` under at least three arguments. -/
theorem sawState_spine {t : Term} (h : SawState t) : 3 ≤ spineLength t := by
  obtain ⟨e, as, he, rfl⟩ := h
  have := sawShape_spine he
  rw [spineLength_apps]; omega

/-- `w` is K-free. -/
theorem sawW_kfree : KFree sawW := by
  repeat constructor

/-- A tower over a K-free base is K-free. -/
theorem tower_kfree {x : Term} (hx : KFree x) (n : Nat) : KFree (tower n x) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact KFree.app (KFree.app KFree.S (KFree.app KFree.S KFree.S)) ih

/-- The countdown engine is K-free when its trailing argument is. -/
theorem sawA_kfree (k b : Nat) {y : Term} (hy : KFree y) : KFree (sawA k b y) :=
  KFree.app (KFree.app (KFree.app (KFree.app KFree.S (KFree.app KFree.S KFree.S))
    (tower_kfree sawW_kfree k)) (tower_kfree sawW_kfree (b+1))) hy

/-- The refill engine is K-free when its trailing argument is. -/
theorem sawR_kfree (b : Nat) {y : Term} (hy : KFree y) : KFree (sawR b y) :=
  KFree.app (KFree.app sawW_kfree (tower_kfree sawW_kfree (b+1))) hy

/-- **Every countdown engine is head-divergent**, whatever its (K-free) trailing argument. -/
theorem sawA_noHnf (k b : Nat) {y : Term} (hy : KFree y) : NoHnf (sawA k b y) :=
  NoHnf.of_headInvariant (sawA_kfree k b hy) SawState (fun _ => sawState_spine)
    (fun _ => sawState_next) ⟨sawA k b y, [], Or.inl ⟨k, b, y, rfl⟩, rfl⟩

/-- **Every refill engine is head-divergent**, whatever its (K-free) trailing argument. -/
theorem sawR_noHnf (b : Nat) {y : Term} (hy : KFree y) : NoHnf (sawR b y) :=
  NoHnf.of_headInvariant (sawR_kfree b hy) SawState (fun _ => sawState_spine)
    (fun _ => sawState_next) ⟨sawR b y, [], Or.inr (Or.inr (Or.inr (Or.inl ⟨b, y, rfl⟩))), rfl⟩
