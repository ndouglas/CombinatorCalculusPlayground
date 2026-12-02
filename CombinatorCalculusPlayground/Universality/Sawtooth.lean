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
