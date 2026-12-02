--! # Stage 431: the sawtooth engine in Lean, generic in the trailing argument
-- The 11-leaf term `T₀ = S S S (S (S S)) (S (S S)) S` (`sawT0`) has a head-divergent engine
-- that, after 27 head steps, is a two-parameter family built from the tower
-- `T_n x = S (S S) (⋯ (S (S S) x))` over `w = S (S (S S)) (S (S S))` (`sawW`). This file
-- defines the family and proves its transitions as explicit head reductions: the generic round
-- of `S (S S) x y' y` (`sawG_round`), the countdown `A(k+1, b) ⟶h* A(k, b) · item`
-- (`sawA_succ_round`), the refill `A(0, b) ⟶h* R(b) · item' ` and `R(b) ⟶h* A(b+1, b+1)`
-- (`sawA_zero_round`, `sawR_step`), and the 27-step prefix of `T₀` by computation with an
-- executable head-step function (`headStep?`, `headStepsN`, `sawT0_prefix`).
-- The explicit permanent stream of `T₀` (`sawEng`, `sawC`) is driven by a state machine (`SawSt`):
-- its head chains (`sawChain`), head-divergent engines (`sawEng_noHnf`), and cycle indices
-- (`cycleStart`, `sawSt_countdown_shift`).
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

/-! ## The explicit permanent stream of `T₀`

The head sequence of `T₀` is driven by a state machine (`SawSt`): six prefix states, then the
countdown states `countdown k b` of cycle `b = 1, 2, …` (`k = b, …, 0`). Each state has an engine
(`sawEngOf`) and pushes one item (`sawItemOf`) in a round of head steps (`sawRoundOf`). The
refill `R(b) ⟶h A(b+1, b+1)` is folded into the `countdown 0 b` round, and the prefix's last
step `R(0) · c₆ ⟶h A(1, 1) · c₆` into the `prefix 5` round. -/

/-- The engine above item `m` of the prefix, `m = 0 … 5` (`sawPrefixEng[0] = T₀`): the reduct of
`T₀` after `s_m = 0, 8, 17, 17, 26, 26` head steps with its bottom `m` spine arguments (the items
`c₁ … c_m`) removed. Copied from `PREFIX_ENGINES` in `probes/stage431_engine.out`. -/
def sawPrefixEng : List Term :=
  [ app (app (app (app (app S S) S) (app S (app S S))) (app S (app S S))) S,
    app (app (app (app S (app S (app S S))) (app S (app S S))) S) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S),
    app (app (app (app (app S (app S S)) S) (app S (app (app S (app S S)) S))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)) (app (app (app (app (app (app S (app S S)) S) (app S (app (app S (app S S)) S))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)) (app S (app (app (app (app S (app S S)) S) (app S (app (app S (app S S)) S))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)))) (app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app (app S (app S S)) S) (app S (app (app S (app S S)) S))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)))),
    app (app (app (app S (app S S)) S) (app S (app (app S (app S S)) S))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S),
    app (app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S))) (app (app (app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S))) (app S (app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S))))) (app (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)) (app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S))))),
    app (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S) (app (app (app S (app (app S (app S S)) S)) (app S (app S (app (app S (app S S)) S)))) (app (app (app (app S (app S (app S S))) (app S (app S S))) (app (app S (app S S)) (app (app S (app S (app S S))) (app S (app S S))))) S)) ]

/-- The states of the head sequence of `T₀`: the six prefix rounds, then the countdowns. -/
inductive SawSt
  | prefix (n : Fin 6)
  | countdown (k b : Nat)
  deriving DecidableEq

/-- The next state: `prefix 0 … prefix 5`, then `countdown 1 1`; `countdown (k+1) b ↦ countdown k b`;
the refill `countdown 0 b ↦ countdown (b+1) (b+1)`. -/
def sawNext : SawSt → SawSt
  | .prefix n => if h : n.val < 5 then .prefix ⟨n.val + 1, by omega⟩ else .countdown 1 1
  | .countdown (k + 1) b => .countdown k b
  | .countdown 0 b => .countdown (b + 1) (b + 1)

/-- The state of round `n`: `sawNext` iterated `n` times from `prefix 0`. -/
def sawSt : Nat → SawSt
  | 0 => .prefix 0
  | n + 1 => sawNext (sawSt n)

/-- The engine of a state: the concrete prefix engine, or the countdown engine `A(k, b)`. -/
def sawEngOf : SawSt → Term
  | .prefix m => sawPrefixEng.getD m.val S
  | .countdown k b => sawA k b S

/-- The item a state's round pushes: the prefix item, `item(k, b)` for a countdown `k+1`, and
`item'(b)` for the refill round. -/
def sawItemOf : SawSt → Term
  | .prefix m => sawPrefix.getD m.val S
  | .countdown (k + 1) b => sawItem k b S
  | .countdown 0 b => sawItem' b S

/-- The engine above item `n` (above the items `c₁ … c_n`). -/
def sawEng (n : Nat) : Term := sawEngOf (sawSt n)

/-- Item `n` of the permanent stream (`n ≥ 1`; `sawC 0 = S` is unused). -/
def sawC : Nat → Term
  | 0 => S
  | n + 1 => sawItemOf (sawSt n)

theorem sawEng_zero : sawEng 0 = sawT0 := rfl

/-- The round of each state: `E ⟶h* E' · c` with `E'` the next state's engine. Prefix rounds by
computation (`s_{m+1} - s_m = 8, 9, 0, 9, 0` head steps, then `27 - s_5 = 1`). -/
theorem sawRoundOf : ∀ s : SawSt,
    HeadSteps (sawEngOf s) (app (sawEngOf (sawNext s)) (sawItemOf s))
  | .prefix ⟨0, _⟩ => headStepsN_sound (by decide : headStepsN 8 (sawEngOf (.prefix 0)) =
      some (app (sawEngOf (.prefix 1)) (sawItemOf (.prefix 0))))
  | .prefix ⟨1, _⟩ => headStepsN_sound (by decide : headStepsN 9 (sawEngOf (.prefix 1)) =
      some (app (sawEngOf (.prefix 2)) (sawItemOf (.prefix 1))))
  | .prefix ⟨2, _⟩ => headStepsN_sound (by decide : headStepsN 0 (sawEngOf (.prefix 2)) =
      some (app (sawEngOf (.prefix 3)) (sawItemOf (.prefix 2))))
  | .prefix ⟨3, _⟩ => headStepsN_sound (by decide : headStepsN 9 (sawEngOf (.prefix 3)) =
      some (app (sawEngOf (.prefix 4)) (sawItemOf (.prefix 3))))
  | .prefix ⟨4, _⟩ => headStepsN_sound (by decide : headStepsN 0 (sawEngOf (.prefix 4)) =
      some (app (sawEngOf (.prefix 5)) (sawItemOf (.prefix 4))))
  | .prefix ⟨5, _⟩ => headStepsN_sound (by decide : headStepsN 1 (sawEngOf (.prefix 5)) =
      some (app (sawA 1 1 S) (sawItemOf (.prefix 5))))
  | .prefix ⟨n + 6, h⟩ => absurd h (by omega)
  | .countdown (k + 1) b => sawA_succ_round k b S
  | .countdown 0 b => (sawA_zero_round b S).trans (HeadSteps.congArg _ (sawR_step b S))

/-- **The round**: the engine above item `n` head-reduces to the engine above item `n+1`
applied to item `n+1`. -/
theorem sawRound (n : Nat) : HeadSteps (sawEng n) (app (sawEng (n+1)) (sawC (n+1))) :=
  sawRoundOf (sawSt n)

/-- **The chain**: `E_j ⟶h* E_{j+n} c_{j+n} ⋯ c_{j+1}`. -/
theorem sawChain (j n : Nat) : HeadSteps (sawEng j) (apps (sawEng (j+n)) (blk sawC j n)) := by
  induction n with
  | zero => exact HeadSteps.refl _
  | succ n ih => exact HeadSteps.trans ih ((sawRound (j + n)).congApps (blk sawC j n))

/-- Every state's engine is K-free. -/
theorem sawEngOf_kfree : ∀ s : SawSt, KFree (sawEngOf s)
  | .prefix ⟨0, _⟩ => kFree_iff.mp (by decide : kFree (sawEngOf (.prefix 0)) = true)
  | .prefix ⟨1, _⟩ => kFree_iff.mp (by decide : kFree (sawEngOf (.prefix 1)) = true)
  | .prefix ⟨2, _⟩ => kFree_iff.mp (by decide : kFree (sawEngOf (.prefix 2)) = true)
  | .prefix ⟨3, _⟩ => kFree_iff.mp (by decide : kFree (sawEngOf (.prefix 3)) = true)
  | .prefix ⟨4, _⟩ => kFree_iff.mp (by decide : kFree (sawEngOf (.prefix 4)) = true)
  | .prefix ⟨5, _⟩ => kFree_iff.mp (by decide : kFree (sawEngOf (.prefix 5)) = true)
  | .prefix ⟨n + 6, h⟩ => absurd h (by omega)
  | .countdown k b => sawA_kfree k b KFree.S

/-- A state whose successor's engine is head-divergent has a head-divergent engine. -/
theorem sawEngOf_noHnf_of_next (s : SawSt) (h : NoHnf (sawEngOf (sawNext s))) :
    NoHnf (sawEngOf s) :=
  NoHnf.of_headSteps_to (sawEngOf_kfree s) (sawRoundOf s) (h.app _)

/-- Every state's engine is head-divergent: countdowns by `sawA_noHnf`, the prefix engines
backwards from `A(1, 1)`. -/
theorem sawEngOf_noHnf : ∀ s : SawSt, NoHnf (sawEngOf s)
  | .countdown k b => sawA_noHnf k b KFree.S
  | .prefix m => by
    have h5 : NoHnf (sawEngOf (.prefix 5)) :=
      sawEngOf_noHnf_of_next _ (sawA_noHnf 1 1 KFree.S)
    have h4 : NoHnf (sawEngOf (.prefix 4)) := sawEngOf_noHnf_of_next _ h5
    have h3 : NoHnf (sawEngOf (.prefix 3)) := sawEngOf_noHnf_of_next _ h4
    have h2 : NoHnf (sawEngOf (.prefix 2)) := sawEngOf_noHnf_of_next _ h3
    have h1 : NoHnf (sawEngOf (.prefix 1)) := sawEngOf_noHnf_of_next _ h2
    have h0 : NoHnf (sawEngOf (.prefix 0)) := sawEngOf_noHnf_of_next _ h1
    match m with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3
    | ⟨4, _⟩ => exact h4
    | ⟨5, _⟩ => exact h5
    | ⟨n + 6, h⟩ => exact absurd h (by omega)

/-- **Every engine of the stream of `T₀` is head-divergent.** -/
theorem sawEng_noHnf (n : Nat) : NoHnf (sawEng n) := sawEngOf_noHnf (sawSt n)

/-! ## Cycle indices -/

/-- The index of the first countdown state `countdown b b` of cycle `b ≥ 1` (`cycleStart 0 = 6`
is a dummy). Cycle `b` has `b + 1` items. -/
def cycleStart : Nat → Nat
  | 0 => 6
  | 1 => 6
  | b + 2 => cycleStart (b + 1) + (b + 1) + 1

/-- Inside a countdown, `m` rounds lower the counter by `m`. -/
theorem sawSt_add_countdown {n k b : Nat} (h : sawSt n = .countdown k b) :
    ∀ m, m ≤ k → sawSt (n + m) = .countdown (k - m) b := by
  intro m
  induction m with
  | zero => intro _; simpa using h
  | succ m ih =>
    intro hm
    show sawNext (sawSt (n + m)) = _
    rw [ih (by omega)]
    obtain ⟨j, hj⟩ : ∃ j, k - m = j + 1 := ⟨k - m - 1, by omega⟩
    rw [hj]
    show SawSt.countdown j b = _
    congr 1; omega

/-- Cycle `b ≥ 1` starts with the state `countdown b b`. (False for `b = 0`: `cycleStart 0 = 6`
and `sawSt 6 = countdown 1 1`.) -/
theorem sawSt_cycleStart (b : Nat) (hb : 1 ≤ b) : sawSt (cycleStart b) = .countdown b b := by
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => rfl
    | succ b =>
      have h := sawSt_add_countdown (ih (by omega)) (b + 1) (Nat.le_refl _)
      show sawNext (sawSt (cycleStart (b + 1) + (b + 1))) = _
      rw [h, Nat.sub_self]
      rfl

/-- `m ≤ b` rounds into cycle `b ≥ 1`: the state is `countdown (b - m) b`. -/
theorem sawSt_countdown_shift (b m : Nat) (hb : 1 ≤ b) (hm : m ≤ b) :
    sawSt (cycleStart b + m) = .countdown (b - m) b :=
  sawSt_add_countdown (sawSt_cycleStart b hb) m hm

/-- The round from a countdown state `k + 1` pushes `item(k, b)`. -/
theorem sawC_of_countdown {n k b : Nat} (h : sawSt n = .countdown (k+1) b) :
    sawC (n+1) = sawItem k b S := by
  show sawItemOf (sawSt n) = _
  rw [h]; rfl

/-- The cycle index dominates the cycle number. -/
theorem cycleStart_ge (b : Nat) : b ≤ cycleStart b := by
  induction b with
  | zero => simp [cycleStart]
  | succ b ih =>
    cases b with
    | zero => simp [cycleStart]
    | succ b => simp only [cycleStart] at ih ⊢; omega

/-- Canonicity of items: if `T` reduces both to a head-divergent operator `E` applied to
`cs` and to a head-divergent `F` applied to `ds₁ ++ ds₂` (with `|cs| = |ds₂|`), then `E`
is joinable with `F ds₁` and the trailing arguments are joinable item by item.  By
confluence the two reducts have a common reduct, and head-divergence rules out any
interaction between operator and arguments. -/
theorem items_canonical {T E F : Term} {cs ds₁ ds₂ : List Term} (hE : NoHnf E) (hF : NoHnf F)
    (hl : cs.length = ds₂.length) (h1 : T ⟶* apps E cs) (h2 : T ⟶* apps F (ds₁ ++ ds₂)) :
    Joinable E (apps F ds₁) ∧ JoinList cs ds₂ := by
  obtain ⟨w, hw1, hw2⟩ := confluence h1 h2
  rw [apps_append] at hw2
  exact joinable_apps_of_noHnf hE (hF.apps ds₁) hl ⟨w, hw1, hw2⟩

/-- The explicit stream is THE stream of `sawT0`: any decomposition of a reduct of `sawT0`
into a head-divergent operator `F` and arguments `ds₁ ++ ds₂` agrees with our engine
`sawEng n` and its items `blk sawC 0 n` up to convertibility, item by item. -/
theorem saw_items_canonical {F : Term} {ds₁ ds₂ : List Term} (n : Nat) (hF : NoHnf F)
    (hl : (blk sawC 0 n).length = ds₂.length) (h2 : sawT0 ⟶* apps F (ds₁ ++ ds₂)) :
    Joinable (sawEng n) (apps F ds₁) ∧ JoinList (blk sawC 0 n) ds₂ := by
  have h1 : sawT0 ⟶* apps (sawEng n) (blk sawC 0 n) := by
    have := (sawChain 0 n).steps
    rwa [sawEng_zero, Nat.zero_add] at this
  exact items_canonical (sawEng_noHnf n) hF hl h1 h2
