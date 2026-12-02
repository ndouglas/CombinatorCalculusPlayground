--! # Stage 431: the sawtooth engine in Lean, generic in the trailing argument
-- The 11-leaf term `T₀ = S S S (S (S S)) (S (S S)) S` (`sawT0`) has a head-divergent engine
-- that, after 27 head steps, is a two-parameter family built from the tower
-- `T_n x = S (S S) (⋯ (S (S S) x))` over `w = S (S (S S)) (S (S S))` (`sawW`). This file
-- defines the family and proves its transitions as explicit head reductions: the generic round
-- of `S (S S) x y' y` (`sawG_round`), the countdown `A(k+1, b) ⟶h* A(k, b) · item`
-- (`sawA_succ_round`), the refill `A(0, b) ⟶h* R(b) · item'` and `R(b) ⟶h* A(b+1, b+1)`
-- (`sawA_zero_round`, `sawR_step`), and the 27-step prefix of `T₀` by computation with an
-- executable head-step function (`headStep?`, `headStepsN`, `sawT0_prefix`).
-- The explicit permanent stream of `T₀` (`sawEng`, `sawC`) is driven by a state machine (`SawSt`):
-- its head chains (`sawChain`), head-divergent engines (`sawEng_noHnf`), and cycle indices
-- (`cycleStart`, `sawSt_countdown_shift`).
--
-- The ENGINE lemmas are stated for an ARBITRARY trailing argument `y`, because `y` always sits
-- below the head redex: the stream of an item `sawItem j b S` replays the engine with `S`
-- replaced by `tower 1 (sawZ j b)` (`sawZ_app_tower1`), and the stream of `T₀` itself is the
-- case `y = S`. The stream, reading and theorem sections below fix `y = S`.
--
-- Later sections prove canonicity (`items_canonical`, `saw_items_canonical`): any head-divergent
-- decomposition of a reduct of `sawT0` agrees with the explicit stream item by item up to
-- convertibility. The counter reading (`sawItem_not_joinable`) shows that items of one cycle
-- with different counters are never convertible: an item's own permanent stream replays the
-- engine from `sawA j b` with trailing argument `tower 1 (sawZ j b)`, and two peels at indices
-- `b+4+j'` then `b+2` expose that trailing argument, an hnf with two arguments, against a
-- head-divergent term. Theorem S (`sawtooth_nonperiodic`, `saw_recurrence_periodic`,
-- `sawtooth_no_recurrence`) assembles these.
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

/-! ## The counter reading: items of one cycle are pairwise non-convertible

The stream of an item `sawItem j b S` replays the engine with trailing argument
`y₁ = T_1 (sawZ j b)`. For `j' < j`, the item at index `b + 4 + j'` (counted from the outermost
argument) is a replay item of cycle `b` in the `j`-tree, but the first item `sawItem b (b+1) y₁'`
of the NEXT cycle in the `j'`-tree. A second peel exposes, at the next level, `y₁` (an hnf
`S a c`) on one side and a head-divergent term (`tail_noHnf`) on the other. -/

/-- Items pushed by `sawB k z y` on its way to `w z y`, latest first:
`[z (w z) y, z (T_1 w z) y, …, z (T_k w z) y]`. -/
def itemsB : Nat → Term → Term → List Term
  | 0, z, y => [app (app z (app sawW z)) y]
  | k + 1, z, y => itemsB k z y ++ [app (app z (app (tower (k+1) sawW) z)) y]

theorem itemsB_length (k : Nat) (z y : Term) : (itemsB k z y).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [itemsB, ih]

/-- The countdown of `B`: `sawB k z y ⟶h* w z y` under the `k + 1` pushed items. -/
theorem sawB_chain (k : Nat) (z y : Term) :
    HeadSteps (sawB k z y) (apps (app (app sawW z) y) (itemsB k z y)) := by
  induction k with
  | zero => exact sawB_zero z y
  | succ k ih =>
    rw [itemsB, apps_append]
    exact (sawB_succ k z y).trans (ih.congArg _)

/-- After `w z y`: one refill step and one generic round. -/
theorem sawW_chain (z y : Term) :
    HeadSteps (app (app sawW z) y)
      (app (app (app z (tower 1 z)) y) (app (app (tower 1 z) (app z (tower 1 z))) y)) :=
  HeadSteps.tail (sawW_step z y) (sawG_round z (tower 1 z) y)

/-- The items `sawA (m + k) b y` pushes on its way down to `sawA m b y`, latest first:
`[sawItem m b y, …, sawItem (m+k-1) b y]`. -/
def replayItemsFrom (m : Nat) : Nat → Nat → Term → List Term
  | 0, _, _ => []
  | k + 1, b, y => replayItemsFrom m k b y ++ [sawItem (m + k) b y]

/-- The full replay `[sawItem 0 b y, …, sawItem (k-1) b y]`. -/
def replayItems (k b : Nat) (y : Term) : List Term := replayItemsFrom 0 k b y

theorem replayItemsFrom_length (m k b : Nat) (y : Term) :
    (replayItemsFrom m k b y).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [replayItemsFrom, ih]

theorem replayItems_length (k b : Nat) (y : Term) : (replayItems k b y).length = k :=
  replayItemsFrom_length 0 k b y

/-- A partial replay: `sawA (m + k) b y ⟶h* sawA m b y` under `k` items. -/
theorem sawA_chain_from (m k b : Nat) (y : Term) :
    HeadSteps (sawA (m + k) b y) (apps (sawA m b y) (replayItemsFrom m k b y)) := by
  induction k with
  | zero => exact HeadSteps.refl _
  | succ k ih =>
    rw [replayItemsFrom, apps_append]
    exact (sawA_succ_round (m + k) b y).trans (ih.congArg _)

/-- The replay: `sawA k b y` pushes `sawItem (k-1) b y, …, sawItem 0 b y` and reaches `sawA 0 b y`. -/
theorem sawA_chain (k b : Nat) (y : Term) :
    HeadSteps (sawA k b y) (apps (sawA 0 b y) (replayItems k b y)) := by
  have h := sawA_chain_from 0 k b y
  rwa [Nat.zero_add] at h

/-- The common start of every item's stream: `sawItem j b y ⟶h* sawA j b y₁` under
`b + 3` items, `y₁ = T_1 (sawZ j b)`. -/
theorem sawItem_chain_start (j b : Nat) (y : Term) :
    HeadSteps (sawItem j b y) (apps (sawA j b (tower 1 (sawZ j b)))
      ([y, app (app (tower 1 (sawZ j b)) (app (sawZ j b) (tower 1 (sawZ j b)))) y] ++
        itemsB b (sawZ j b) y)) := by
  rw [apps_append]
  exact (sawB_chain b (sawZ j b) y).trans ((sawW_chain (sawZ j b) y).congApps _)

/-- A head reduction of the operator to `E'` under `l`, inside further arguments `m`. -/
theorem HeadSteps.apps_mid {E E' : Term} {l : List Term} (h : HeadSteps E (apps E' l))
    (m : List Term) : HeadSteps (apps E m) (apps E' (l ++ m)) := by
  rw [apps_append]; exact h.congApps m

/-- The `j`-tree for `j = j' + 1`: the index-`(b+4+j')` item is `sawItem' b y₁`. -/
theorem sawItem_chain_zero (j' b : Nat) :
    HeadSteps (sawItem (j'+1) b S) (apps (sawR b (tower 1 (sawZ (j'+1) b)))
      (sawItem' b (tower 1 (sawZ (j'+1) b)) :: replayItems (j'+1) b (tower 1 (sawZ (j'+1) b)) ++
        [S, app (app (tower 1 (sawZ (j'+1) b)) (app (sawZ (j'+1) b) (tower 1 (sawZ (j'+1) b)))) S] ++
        itemsB b (sawZ (j'+1) b) S)) := by
  have h := ((sawItem_chain_start (j'+1) b S).trans ((sawA_chain (j'+1) b _).apps_mid _)).trans
    ((sawA_zero_round b _).apps_mid (l := [_]) _)
  simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using h

theorem sawItem_chain_zero_length (j' b : Nat) :
    (sawItem' b (tower 1 (sawZ (j'+1) b)) :: replayItems (j'+1) b (tower 1 (sawZ (j'+1) b)) ++
        [S, app (app (tower 1 (sawZ (j'+1) b)) (app (sawZ (j'+1) b) (tower 1 (sawZ (j'+1) b)))) S] ++
        itemsB b (sawZ (j'+1) b) S).length = b + 5 + j' := by
  simp [itemsB_length, replayItems_length]; omega

/-- The `j`-tree for `j = j' + 2 + d`: the index-`(b+4+j')` item is `sawItem d b y₁`. -/
theorem sawItem_chain_succ (j' d b : Nat) :
    HeadSteps (sawItem (j'+2+d) b S) (apps (sawA d b (tower 1 (sawZ (j'+2+d) b)))
      (sawItem d b (tower 1 (sawZ (j'+2+d) b)) ::
        replayItemsFrom (d+1) (j'+1) b (tower 1 (sawZ (j'+2+d) b)) ++
        [S, app (app (tower 1 (sawZ (j'+2+d) b)) (app (sawZ (j'+2+d) b) (tower 1 (sawZ (j'+2+d) b)))) S] ++
        itemsB b (sawZ (j'+2+d) b) S)) := by
  have h1 := sawA_chain_from (d+1) (j'+1) b (tower 1 (sawZ (j'+2+d) b))
  rw [show d + 1 + (j' + 1) = j' + 2 + d by omega] at h1
  have h := ((sawItem_chain_start (j'+2+d) b S).trans (h1.apps_mid _)).trans
    ((sawA_succ_round d b _).apps_mid (l := [_]) _)
  simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using h

theorem sawItem_chain_succ_length (j' d b : Nat) :
    (sawItem d b (tower 1 (sawZ (j'+2+d) b)) ::
        replayItemsFrom (d+1) (j'+1) b (tower 1 (sawZ (j'+2+d) b)) ++
        [S, app (app (tower 1 (sawZ (j'+2+d) b)) (app (sawZ (j'+2+d) b) (tower 1 (sawZ (j'+2+d) b)))) S] ++
        itemsB b (sawZ (j'+2+d) b) S).length = b + 5 + j' := by
  simp [itemsB_length, replayItemsFrom_length]; omega

/-- The `j'`-tree: the index-`(b+4+j')` item is `sawItem b (b+1) y₁'`, the first item of the
next cycle. -/
theorem sawItem_chain_lo (j' b : Nat) :
    HeadSteps (sawItem j' b S) (apps (sawA b (b+1) (tower 1 (sawZ j' b)))
      (sawItem b (b+1) (tower 1 (sawZ j' b)) :: sawItem' b (tower 1 (sawZ j' b)) ::
        replayItems j' b (tower 1 (sawZ j' b)) ++
        [S, app (app (tower 1 (sawZ j' b)) (app (sawZ j' b) (tower 1 (sawZ j' b)))) S] ++
        itemsB b (sawZ j' b) S)) := by
  have h := ((((sawItem_chain_start j' b S).trans ((sawA_chain j' b _).apps_mid _)).trans
    ((sawA_zero_round b _).apps_mid (l := [_]) _)).trans
    (((sawR_step b _).congArg _).apps_mid (l := [_]) _)).trans
    ((sawA_succ_round b (b+1) _).apps_mid (l := [_]) _)
  simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using h

theorem sawItem_chain_lo_length (j' b : Nat) :
    (sawItem b (b+1) (tower 1 (sawZ j' b)) :: sawItem' b (tower 1 (sawZ j' b)) ::
        replayItems j' b (tower 1 (sawZ j' b)) ++
        [S, app (app (tower 1 (sawZ j' b)) (app (sawZ j' b) (tower 1 (sawZ j' b)))) S] ++
        itemsB b (sawZ j' b) S).length = b + 5 + j' := by
  simp [itemsB_length, replayItems_length]; omega

/-- Second peel: a replay item `sawItem k b' y` exposes its trailing argument `y` at its own
index `b' + 2`: the engine is `app (sawA …) y` above `b' + 2` items. -/
theorem sawItem_exposes (k b' : Nat) (y : Term) :
    HeadSteps (sawItem k b' y) (apps (app (sawA k b' (tower 1 (sawZ k b'))) y)
      (app (app (tower 1 (sawZ k b')) (app (sawZ k b') (tower 1 (sawZ k b')))) y ::
        itemsB b' (sawZ k b') y)) :=
  sawItem_chain_start k b' y

/-- Second peel for the refill item `sawItem' b' y`, with `Z' = w (T_{b'+1} w)`. -/
theorem sawItem'_exposes (b' : Nat) (y : Term) :
    HeadSteps (sawItem' b' y)
      (apps (app (sawA (b'+1) (b'+1) (tower 1 (app sawW (tower (b'+1) sawW)))) y)
        (app (app (tower 1 (app sawW (tower (b'+1) sawW)))
          (app (app sawW (tower (b'+1) sawW)) (tower 1 (app sawW (tower (b'+1) sawW))))) y ::
          itemsB b' (app sawW (tower (b'+1) sawW)) y)) := by
  refine (sawB_chain b' _ y).trans ?_
  refine ((sawW_chain _ y).congApps _).trans ?_
  exact HeadSteps.tail
    ((HeadStep.arg _ (HeadStep.arg y (sawW_step (tower (b'+1) sawW) _))).apps _)
    (HeadSteps.refl _)

theorem sawZ_kfree (j b : Nat) : KFree (sawZ j b) :=
  KFree.app (KFree.app (KFree.app KFree.S (KFree.app KFree.S KFree.S))
    (tower_kfree sawW_kfree j)) (tower_kfree sawW_kfree (b+1))

/-- The index-`(b+2)` item of `sawItem b (b+1) y` is head-divergent: with
`Z'' = sawZ b (b+1) = S (S S) X Y` (`X = T_b w`, `Y = T_{b+2} w`) and `P = Z'' (T_1 Z'')`, it
head-reduces to `X Y P` under three arguments, and `X Y P` is `sawA (b-1) (b+1) P`
(or `sawR 1 P` for `b = 0`). -/
theorem tail_noHnf (b : Nat) {y : Term} (hy : KFree y) :
    NoHnf (app (app (tower 1 (sawZ b (b+1))) (app (sawZ b (b+1)) (tower 1 (sawZ b (b+1))))) y) := by
  have hZ := sawZ_kfree b (b+1)
  have hT : KFree (tower 1 (sawZ b (b+1))) := tower_kfree hZ 1
  have hP : KFree (app (sawZ b (b+1)) (tower 1 (sawZ b (b+1)))) := KFree.app hZ hT
  have hK : KFree (app (app (tower 1 (sawZ b (b+1)))
      (app (sawZ b (b+1)) (tower 1 (sawZ b (b+1))))) y) := KFree.app (KFree.app hT hP) hy
  refine NoHnf.of_headSteps_to hK ?_ (?_ : NoHnf (apps
    (app (app (tower b sawW) (tower (b+2) sawW)) (app (sawZ b (b+1)) (tower 1 (sawZ b (b+1)))))
    [app (app (tower (b+2) sawW) (app (tower b sawW) (tower (b+2) sawW)))
      (app (sawZ b (b+1)) (tower 1 (sawZ b (b+1)))), y,
     app (app (app (sawZ b (b+1)) (tower 1 (sawZ b (b+1))))
      (app (sawZ b (b+1)) (app (sawZ b (b+1)) (tower 1 (sawZ b (b+1)))))) y]))
  · refine (sawG_round (sawZ b (b+1)) _ y).trans ?_
    exact ((sawG_round (tower b sawW) (tower (b+2) sawW) _).congArg _).congArg _
  · refine NoHnf.apps ?_ _
    cases b with
    | zero => exact sawR_noHnf 1 hP
    | succ c => exact sawA_noHnf c (c+2) hP

/-- One peel: two joinable terms head-reducing to head-divergent operators above equally long
argument lists have joinable arguments, pairwise. -/
theorem joinList_of_headSteps {T U E F : Term} {l₁ l₂ : List Term} (hE : NoHnf E) (hF : NoHnf F)
    (hl : l₁.length = l₂.length) (hT : HeadSteps T (apps E l₁)) (hU : HeadSteps U (apps F l₂))
    (h : Joinable T U) : JoinList l₁ l₂ :=
  (joinable_apps_of_noHnf hE hF hl
    (((Joinable.of_steps hT.steps).symm.trans h).trans (Joinable.of_steps hU.steps))).2

theorem JoinList.head {a b : Term} {as bs : List Term} (h : JoinList (a :: as) (b :: bs)) :
    Joinable a b := by
  cases h with
  | cons hab _ => exact hab

/-- The second peel against the first item of the next cycle: an item exposing an hnf `y₁` at
index `b + 2` is not convertible with `sawItem b (b+1) y₁'`, whose index-`(b+2)` item is
head-divergent (`tail_noHnf`). -/
theorem not_joinable_next_cycle {I E y₁ a c : Term} {L : List Term} (b j' : Nat) (hE : NoHnf E)
    (hy₁ : KFree y₁) (hhnf : y₁ ⟶* app (app S a) c) (hI : HeadSteps I (apps (app E y₁) L))
    (hL : L.length = b + 2) :
    ¬ Joinable I (sawItem b (b+1) (tower 1 (sawZ j' b))) := by
  intro h
  have hy₁' : KFree (tower 1 (sawZ j' b)) := tower_kfree (sawZ_kfree j' b) 1
  have hF : NoHnf (app (sawA b (b+1) (tower 1 (sawZ b (b+1)))) (tower 1 (sawZ j' b))) :=
    (sawA_noHnf b (b+1) (tower_kfree (sawZ_kfree b (b+1)) 1)).app _
  have hJ := joinList_of_headSteps (l₁ := y₁ :: L) hE hF (by simp [hL, itemsB_length]) hI
    (sawItem_exposes b (b+1) (tower 1 (sawZ j' b))) h
  exact not_joinable_of_noHnf_hnf2 hy₁ (tail_noHnf b hy₁') hhnf hJ.head.symm

/-- **The counter reading**: two items of one sawtooth cycle with different counters are not
convertible. (The bounds `j, j' < b` that make both of them items of cycle `b` are not needed: the
reading works for any two distinct counters.) -/
theorem sawItem_not_joinable (b j j' : Nat) (_hj : j < b) (_hj' : j' < b) (hne : j ≠ j') :
    ¬ Joinable (sawItem j b S) (sawItem j' b S) := by
  suffices key : ∀ j j', j' < j → ¬ Joinable (sawItem j b S) (sawItem j' b S) by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact fun h => key j' j hlt h.symm
    · exact key j j' hgt
  intro j j' hlt h
  have hlo := sawItem_chain_lo j' b
  have hF : NoHnf (sawA b (b+1) (tower 1 (sawZ j' b))) :=
    sawA_noHnf b (b+1) (tower_kfree (sawZ_kfree j' b) 1)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
  cases d with
  | zero =>
    obtain rfl : j = j' + 1 := by omega
    have hy₁ : KFree (tower 1 (sawZ (j'+1) b)) := tower_kfree (sawZ_kfree (j'+1) b) 1
    have hJ := joinList_of_headSteps (sawR_noHnf b hy₁) hF
      ((sawItem_chain_zero_length j' b).trans (sawItem_chain_lo_length j' b).symm)
      (sawItem_chain_zero j' b) hlo h
    exact not_joinable_next_cycle b j'
      (sawA_noHnf (b+1) (b+1) (tower_kfree (KFree.app sawW_kfree (tower_kfree sawW_kfree (b+1))) 1))
      hy₁ (Steps.refl _) (sawItem'_exposes b (tower 1 (sawZ (j'+1) b)))
      (by rw [List.length_cons, itemsB_length]) hJ.head
  | succ d =>
    obtain rfl : j = j' + 2 + d := by omega
    have hy₁ : KFree (tower 1 (sawZ (j'+2+d) b)) := tower_kfree (sawZ_kfree (j'+2+d) b) 1
    have hJ := joinList_of_headSteps (sawA_noHnf d b hy₁) hF
      ((sawItem_chain_succ_length j' d b).trans (sawItem_chain_lo_length j' b).symm)
      (sawItem_chain_succ j' d b) hlo h
    exact not_joinable_next_cycle b j'
      (sawA_noHnf d b (tower_kfree (sawZ_kfree d b) 1))
      hy₁ (Steps.refl _) (sawItem_exposes d b (tower 1 (sawZ (j'+2+d) b)))
      (by rw [List.length_cons, itemsB_length]) hJ.head

/-! ## Theorem S: the sawtooth stream is non-periodic; its engines never recur -/

/-- **Theorem S.** The permanent stream of `sawT0` is non-periodic up to convertibility: from
every start `j₀` and for every period `p ≥ 1` some item `sawC i` (`i ≥ j₀`) is not convertible
with the item `p` places later. Since the items of any head-divergent decomposition of a reduct
of `sawT0` agree with `sawC` up to convertibility (`saw_items_canonical`), this is a statement
about `sawT0` itself, not about our choice of stream. -/
theorem sawtooth_nonperiodic (j₀ p : Nat) (hp : 1 ≤ p) :
    ∃ i, j₀ ≤ i ∧ ¬ Joinable (sawC i) (sawC (i + p)) := by
  have hb : 1 ≤ max j₀ (p + 1) := by omega
  have hpb : p ≤ max j₀ (p + 1) := by omega
  refine ⟨cycleStart (max j₀ (p + 1)) + 1, ?_, ?_⟩
  · have := cycleStart_ge (max j₀ (p + 1)); omega
  · have h1 : sawSt (cycleStart (max j₀ (p + 1))) = .countdown ((max j₀ (p + 1) - 1) + 1) (max j₀ (p + 1)) := by
      rw [sawSt_cycleStart _ hb]; congr 1; omega
    have h2 : sawSt (cycleStart (max j₀ (p + 1)) + p) =
        .countdown ((max j₀ (p + 1) - p - 1) + 1) (max j₀ (p + 1)) := by
      rw [sawSt_countdown_shift _ p hb hpb]; congr 1; omega
    have e : cycleStart (max j₀ (p + 1)) + 1 + p = cycleStart (max j₀ (p + 1)) + p + 1 := by omega
    rw [e, sawC_of_countdown h1, sawC_of_countdown h2]
    exact sawItem_not_joinable _ _ _ (by omega) (by omega) (by omega)

/-- One block of a sawtooth engine recurrence: `E_j ~ E_{j+m}` gives `E_{j+m} ~ E_{j+2m}` and
item-wise joinability of the two blocks. -/
theorem saw_block_shift {j m : Nat} (hrec : Joinable (sawEng j) (sawEng (j + m))) :
    Joinable (sawEng (j + m)) (sawEng (j + m + m)) ∧
      ∀ i, i < m → Joinable (sawC (j + i + 1)) (sawC (j + m + i + 1)) := by
  have hA := (sawChain j m).steps
  have hB := (sawChain (j + m) m).steps
  have hAB : Joinable (apps (sawEng (j + m)) (blk sawC j m))
      (apps (sawEng (j + m + m)) (blk sawC (j + m) m)) :=
    (Joinable.of_steps hA).symm.trans (hrec.trans (Joinable.of_steps hB))
  have hl : (blk sawC j m).length = (blk sawC (j + m) m).length := by rw [blk_length, blk_length]
  obtain ⟨hE, hitems⟩ := joinable_apps_of_noHnf (sawEng_noHnf _) (sawEng_noHnf _) hl hAB
  exact ⟨hE, JoinList.blk hitems⟩

/-- An engine recurrence `E_j ~ E_{j+p}` would make the sawtooth stream periodic up to
convertibility after `j` (Theorem C for the explicit stream). -/
theorem saw_recurrence_periodic {j p : Nat} (hp : 1 ≤ p) (hrec : Joinable (sawEng j) (sawEng (j + p))) :
    ∀ i, j < i → Joinable (sawC i) (sawC (i + p)) := by
  have blocks : ∀ n, Joinable (sawEng (j + n * p)) (sawEng (j + n * p + p)) ∧
      ∀ r, r < p → Joinable (sawC (j + n * p + r + 1)) (sawC (j + n * p + p + r + 1)) := by
    intro n
    induction n with
    | zero =>
      have h0 : Joinable (sawEng (j + 0 * p)) (sawEng (j + 0 * p + p)) := by
        simpa using hrec
      exact ⟨h0, (saw_block_shift h0).2⟩
    | succ n ih =>
      have e : j + (n + 1) * p = j + n * p + p := by rw [Nat.succ_mul]; omega
      rw [e]
      have r := saw_block_shift ih.1
      exact ⟨r.1, (saw_block_shift r.1).2⟩
  intro i hi
  have hdm := Nat.div_add_mod (i - j - 1) p
  have hr : (i - j - 1) % p < p := Nat.mod_lt _ (by omega)
  have h := (blocks ((i - j - 1) / p)).2 _ hr
  rw [Nat.mul_comm] at h
  have e1 : j + p * ((i - j - 1) / p) + (i - j - 1) % p + 1 = i := by omega
  have e2 : j + p * ((i - j - 1) / p) + p + (i - j - 1) % p + 1 = i + p := by omega
  rwa [e1, e2] at h

/-- **Corollary**: no sawtooth engine recurs up to convertibility. -/
theorem sawtooth_no_recurrence (j p : Nat) (hp : 1 ≤ p) : ¬ Joinable (sawEng j) (sawEng (j + p)) := by
  intro hrec
  obtain ⟨i, hi, hne⟩ := sawtooth_nonperiodic (j + 1) p hp
  exact hne (saw_recurrence_periodic hp hrec i (by omega))
