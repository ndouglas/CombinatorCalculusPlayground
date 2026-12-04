--! # Stage 444: marked terms, the marked head step with unmarking, the lift, `UA`
-- The inert subterm is a K-free `Term` `y`; a marked term is a `Ctx` (`Twins.lean`: `hole | S | app`)
-- whose holes stand for the residuals of `y`, and `fill C y` is the real term. This module mirrors the
-- head step on marked terms and proves the mirror exact, the infrastructure of the level-1 exposure
-- lemma (`docs/rta97-i9-recon-2026-12-04.md` §A, §D).
--
-- **The unmarking convention.** `mHeadStep? y C = cHeadStep? (unmarkHead y C)`: first, if the spine
-- head of `C` is a hole (the real head is `y`'s head), that ONE hole is replaced by `ofS y`, the
-- hole-free embedding of `y` (`unmarkHead`); then the head redex is fired on the resulting marked term
-- exactly as `sHeadStep?` does on symbolic terms (`cHeadStep?`: a hole never fires). The unmarked
-- residual is consumed — it is no longer tracked — and every other hole keeps its mark. When the
-- unmarked term has no head step the result is `none` (no step, so nothing is changed); `unmarkHead`
-- is the identity when the spine head is `S`. Unmarking needs `y` K-free (`fill (ofS y) y = y`,
-- `fill_ofS`; `ofS` sends `K` to `S`), so soundness, completeness and the lift take `KFree y`.
--
-- **`UA`** ("has an unapplied residual"): some hole occurrence is the ARGUMENT `x` of some `app f x`
-- (`UA_iff`); a hole in function position is applied, and a bare top-level hole is not counted. It is
-- the complement of `AppliedHoles` away from the bare hole (`UA_eq_false_iff`), and it is absorbing:
-- no marked head step creates an unapplied residual from none (`UA_absorbing`).
import CombinatorCalculusPlayground.Universality.Twins
import CombinatorCalculusPlayground.Universality.HeadNorm

namespace Ctx

/-- The hole-free embedding of a term; `K` (absent from K-free terms) goes to `S`. -/
def ofS : Term → Ctx
  | .S => .S
  | .K => .S
  | .app t u => .app (ofS t) (ofS u)

/-- Leaves of a marked term; a hole counts one. -/
def leafCount : Ctx → Nat
  | .hole => 1
  | .S => 1
  | .app f x => leafCount f + leafCount x

/-- `true` iff `C` is the bare hole. -/
def isHole : Ctx → Bool
  | .hole => true
  | _ => false

/-- `true` iff the spine head of `C` is a hole. -/
def headHole : Ctx → Bool
  | .hole => true
  | .S => false
  | .app f _ => headHole f

/-- Replace the spine head by `ofS y` if it is a hole (unmark the residual at the head). -/
def unmarkHead (y : Term) : Ctx → Ctx
  | .hole => ofS y
  | .S => .S
  | .app f x => .app (unmarkHead y f) x

end Ctx

open Ctx

/-- **Has an unapplied residual**: some hole is the argument `x` of some `app f x`. -/
def UA : Ctx → Bool
  | .hole => false
  | .S => false
  | .app f x => UA f || x.isHole || UA x

/-- The head step on marked terms with a blocking hole (the `sHeadStep?` pattern): fire `S f g x` at
the bottom of the spine; a hole at the head gives `none`. -/
def cHeadStep? : Ctx → Option Ctx
  | .app (.app (.app .S f) g) x => some (.app (.app f x) (.app g x))
  | .app t a => (cHeadStep? t).map (fun u => .app u a)
  | .S => none
  | .hole => none

/-- **The marked head step**: unmark a head hole (`unmarkHead`), then fire the head redex. -/
def mHeadStep? (y : Term) (C : Ctx) : Option Ctx := cHeadStep? (unmarkHead y C)

-- ## Smoke tests

example : UA (.app .S .hole) = true := by decide
example : UA (.app .hole .S) = false := by decide
example : UA .hole = false := by decide
example : UA (.app (.app .S .hole) .S) = true := by decide
example : UA (.app (.app .hole .S) .S) = false := by decide

/-- A marked S-step with the hole as `f`: `S □ S S ⟶ □ S (S S)` (the hole stays marked). -/
example : mHeadStep? Term.S (.app (.app (.app .S .hole) .S) .S) =
    some (.app (.app .hole .S) (.app .S .S)) := by decide

/-- Unmarking: with `y = S (S S) (S S)`, `□ S` fills to `y S ⟶ S S S (S S S)`, and the marked step
unmarks the head hole and returns the (hole-free) embedding of that reduct. -/
example :
    let y : Term := .app (.app .S (.app .S .S)) (.app .S .S)
    mHeadStep? y (.app .hole .S) =
      some (ofS (.app (.app (.app .S .S) .S) (.app (.app .S .S) .S))) := by decide

/-- Unmarking with nothing to fire: `y = S S` and `□ S` fills to the head normal `S S S`. -/
example : mHeadStep? (.app .S .S) (.app .hole .S) = none := by decide

/-- A hole at the head that is not `y`'s turn yet: `□` in `S □ S S` is applied after the step. -/
example : UA (.app (.app .hole .S) (.app .S .S)) = false := by decide

-- ## Filling, unmarking, leaf counts

/-- The embedding of a K-free term fills back to it, whatever the hole's content. -/
theorem fill_ofS {t : Term} (ht : KFree t) (y : Term) : fill (ofS t) y = t := by
  induction ht with
  | S => rfl
  | app _ _ ih₁ ih₂ => simp only [ofS, fill, ih₁, ih₂]

/-- The embedding keeps the leaf count. -/
theorem Ctx.leafCount_ofS (t : Term) : (ofS t).leafCount = _root_.leafCount t := by
  induction t with
  | S => rfl
  | K => rfl
  | app t u ih₁ ih₂ => simp only [ofS, Ctx.leafCount, _root_.leafCount, ih₁, ih₂]

/-- Unmarking the head replaces one hole (one leaf) by `ofS y` (`leafCount y` leaves). -/
theorem Ctx.leafCount_unmarkHead (y : Term) (C : Ctx) :
    (unmarkHead y C).leafCount + (if C.headHole then 1 else 0) =
      C.leafCount + (if C.headHole then _root_.leafCount y else 0) := by
  induction C with
  | hole => simp [unmarkHead, headHole, Ctx.leafCount, leafCount_ofS, Nat.add_comm]
  | S => rfl
  | app f x ih _ =>
    simp only [unmarkHead, headHole, Ctx.leafCount] at *
    omega

theorem Ctx.headHole_ofS (t : Term) : (ofS t).headHole = false := by
  induction t with
  | S => rfl
  | K => rfl
  | app t u ih _ => simpa [ofS, headHole] using ih

/-- After unmarking, the spine head is never a hole. -/
theorem Ctx.headHole_unmarkHead (y : Term) (C : Ctx) : (unmarkHead y C).headHole = false := by
  induction C with
  | hole => exact headHole_ofS y
  | S => rfl
  | app f x ih _ => simpa [unmarkHead, headHole] using ih

/-- Unmarking does not change the real term. -/
theorem Ctx.fill_unmarkHead {y : Term} (hy : KFree y) (C : Ctx) :
    fill (unmarkHead y C) y = fill C y := by
  induction C with
  | hole => exact fill_ofS hy y
  | S => rfl
  | app f x ih _ => simp only [unmarkHead, fill, ih]

/-- Without a head hole, unmarking is the identity. -/
theorem Ctx.unmarkHead_of_headHole_false (y : Term) {C : Ctx} (h : C.headHole = false) :
    unmarkHead y C = C := by
  induction C with
  | hole => simp [headHole] at h
  | S => rfl
  | app f x ih _ => simp only [headHole] at h; simp only [unmarkHead, ih h]

/-- Without a head hole, the marked step is the blocking-hole step (no unmarking happens). -/
theorem mHeadStep?_of_headHole_false (y : Term) {C : Ctx} (h : C.headHole = false) :
    mHeadStep? y C = cHeadStep? C := by
  simp only [mHeadStep?, unmarkHead_of_headHole_false y h]

-- ## Soundness

/-- A blocking-hole step is a head step of every filling (as `sHeadStep?_sound`). -/
theorem cHeadStep?_sound {y : Term} {C C' : Ctx} (h : cHeadStep? C = some C') :
    HeadStep (fill C y) (fill C' y) := by
  fun_induction cHeadStep? C generalizing C' with
  | case1 f g x =>
    simp only [Option.some.injEq] at h
    subst h
    exact HeadStep.root (fill f y) (fill g y) (fill x y)
  | case2 t a _ ih =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact HeadStep.arg (fill a y) (ih hv)
  | case3 => simp at h
  | case4 => simp at h

/-- **Soundness of the marked head step.** -/
theorem mHeadStep?_sound {y : Term} (hy : KFree y) {C C' : Ctx} (h : mHeadStep? y C = some C') :
    HeadStep (fill C y) (fill C' y) := by
  rw [← fill_unmarkHead hy C]
  exact cHeadStep?_sound h

-- ## Completeness

/-- Inversion of a head step out of an application: the root redex, or a step in the function. -/
theorem HeadStep.app_inv {t a u : Term} (h : HeadStep (Term.app t a) u) :
    (∃ f g, t = Term.app (Term.app Term.S f) g) ∨ ∃ u', HeadStep t u' := by
  cases h with
  | root f g x => exact Or.inl ⟨f, g, rfl⟩
  | arg _ h => exact Or.inr ⟨_, h⟩

/-- A marked term without a head hole whose filling is `S a b` is literally `S f g`. -/
theorem Ctx.eq_SS_of_fill {y a b : Term} {f : Ctx} (hf : f.headHole = false)
    (h : fill f y = Term.app (Term.app Term.S a) b) : ∃ f₁ g₁, f = .app (.app .S f₁) g₁ := by
  rcases f with _ | _ | ⟨f', g₁⟩
  · simp [headHole] at hf
  · simp [fill] at h
  · rcases f' with _ | _ | ⟨f'', f₁⟩
    · simp [headHole] at hf
    · simp [fill] at h
    · rcases f'' with _ | _ | ⟨_, _⟩
      · simp [headHole] at hf
      · exact ⟨f₁, g₁, rfl⟩
      · simp [fill] at h

/-- A blocking-hole step out of `f` gives one out of `f x`. -/
theorem cHeadStep?_app_of_some {f D : Ctx} (x : Ctx) (h : cHeadStep? f = some D) :
    ∃ E, cHeadStep? (.app f x) = some E := by
  rcases f with _ | _ | ⟨f', g⟩
  · simp [cHeadStep?] at h
  · simp [cHeadStep?] at h
  · rcases f' with _ | _ | ⟨f'', g'⟩
    · simp [cHeadStep?] at h
    · simp [cHeadStep?] at h
    · rcases f'' with _ | _ | ⟨_, _⟩
      · simp [cHeadStep?] at h
      · exact ⟨_, rfl⟩
      · refine ⟨.app D x, ?_⟩
        simp only [cHeadStep?] at h ⊢
        simp [h]

/-- Without a head hole, a real head step of the filling is matched by a blocking-hole step: the
spine head of the filling is the (literal) spine head `S` of the marked term. -/
theorem cHeadStep?_exists {y : Term} :
    ∀ {C : Ctx} {u : Term}, C.headHole = false → HeadStep (fill C y) u →
      ∃ C', cHeadStep? C = some C'
  | .hole, _, h, _ => by simp [headHole] at h
  | .S, _, _, hs => by cases hs
  | .app f x, _, h, hs => by
    simp only [headHole] at h
    rcases HeadStep.app_inv hs with ⟨a, b, hab⟩ | ⟨u', hu'⟩
    · obtain ⟨f₁, g₁, rfl⟩ := eq_SS_of_fill h hab
      exact ⟨_, rfl⟩
    · obtain ⟨D, hD⟩ := cHeadStep?_exists h hu'
      exact cHeadStep?_app_of_some x hD

/-- **Completeness of the marked head step**: every real head step of `fill C y` is the filling of
the marked step (by `HeadStep.det` from soundness). -/
theorem mHeadStep?_complete {y : Term} (hy : KFree y) {C : Ctx} {u : Term}
    (h : HeadStep (fill C y) u) : ∃ C', mHeadStep? y C = some C' ∧ fill C' y = u := by
  rw [← fill_unmarkHead hy C] at h
  obtain ⟨C', hC'⟩ := cHeadStep?_exists (headHole_unmarkHead y C) h
  exact ⟨C', hC', HeadStep.det (cHeadStep?_sound hC') h⟩

/-- The marked step is `none` exactly when the filling has no head step. -/
theorem mHeadStep?_eq_none_iff {y : Term} (hy : KFree y) {C : Ctx} :
    mHeadStep? y C = none ↔ ∀ u, ¬ HeadStep (fill C y) u := by
  constructor
  · intro h u hu
    obtain ⟨C', hC', _⟩ := mHeadStep?_complete hy hu
    rw [h] at hC'
    cases hC'
  · intro h
    cases hC : mHeadStep? y C with
    | none => rfl
    | some C' => exact (h _ (mHeadStep?_sound hy hC)).elim

-- ## Marked head reductions and the lift

/-- Marked head reduction: the reflexive-transitive closure of `mHeadStep?`. -/
inductive MHeadSteps (y : Term) : Ctx → Ctx → Prop
  | refl (C : Ctx) : MHeadSteps y C C
  | tail {C D E : Ctx} : mHeadStep? y C = some D → MHeadSteps y D E → MHeadSteps y C E

/-- A marked head reduction fills to a real one. -/
theorem MHeadSteps.sound {y : Term} (hy : KFree y) {C C' : Ctx} (h : MHeadSteps y C C') :
    HeadSteps (fill C y) (fill C' y) := by
  induction h with
  | refl => exact HeadSteps.refl _
  | tail hs _ ih => exact HeadSteps.tail (mHeadStep?_sound hy hs) ih

/-- **The lift**: every real head reduction out of `fill C y` is the filling of a marked one. -/
theorem MHeadSteps.lift {y : Term} (hy : KFree y) {C : Ctx} {u : Term}
    (h : HeadSteps (fill C y) u) : ∃ C', MHeadSteps y C C' ∧ fill C' y = u := by
  generalize ht : fill C y = t at h
  induction h generalizing C with
  | refl => exact ⟨C, MHeadSteps.refl C, ht⟩
  | tail hs _ ih =>
    subst ht
    obtain ⟨D, hD, rfl⟩ := mHeadStep?_complete hy hs
    obtain ⟨C', hC', hfill⟩ := ih rfl
    exact ⟨C', MHeadSteps.tail hD hC', hfill⟩

-- ## `UA`: unapplied residuals

/-- A hole occurs as the argument of an application. -/
inductive ArgHole : Ctx → Prop
  | here (f : Ctx) : ArgHole (.app f .hole)
  | left {f : Ctx} (x : Ctx) : ArgHole f → ArgHole (.app f x)
  | right (f : Ctx) {x : Ctx} : ArgHole x → ArgHole (.app f x)

/-- **`UA` characterised**: `UA C` iff some hole of `C` is the argument of an application. -/
theorem UA_iff (C : Ctx) : UA C = true ↔ ArgHole C := by
  induction C with
  | hole => simp only [UA, Bool.false_eq_true, false_iff]; intro h; cases h
  | S => simp only [UA, Bool.false_eq_true, false_iff]; intro h; cases h
  | app f x ihf ihx =>
    simp only [UA, Bool.or_eq_true, ihf, ihx]
    constructor
    · rintro ((h | h) | h)
      · exact ArgHole.left x h
      · cases x <;> simp [isHole] at h
        exact ArgHole.here f
      · exact ArgHole.right f h
    · intro h
      cases h with
      | here => exact Or.inl (Or.inr rfl)
      | left _ h => exact Or.inl (Or.inl h)
      | right _ h => exact Or.inr h

theorem Ctx.isHole_eq_false_iff {C : Ctx} : C.isHole = false ↔ C ≠ .hole := by
  cases C <;> simp [isHole]

/-- `AppliedHoles` of an application, without the overlapping match. -/
theorem AppliedHoles_app {f x : Ctx} :
    AppliedHoles (.app f x) ↔ (f = .hole ∨ AppliedHoles f) ∧ AppliedHoles x := by
  cases f <;> simp [AppliedHoles]

/-- `AppliedHoles` is "not the bare hole, and no unapplied residual". -/
theorem AppliedHoles_iff (C : Ctx) : AppliedHoles C ↔ C ≠ .hole ∧ UA C = false := by
  induction C with
  | hole => simp [AppliedHoles]
  | S => simp [AppliedHoles, UA]
  | app f x ihf ihx =>
    rw [AppliedHoles_app, ihf, ihx]
    cases f <;> simp [UA, isHole_eq_false_iff, and_assoc]

/-- Away from the bare hole, "no unapplied residual" is `AppliedHoles` (`Twins.lean`). The bare hole
has no unapplied residual (`UA hole = false`) but is not `AppliedHoles`. -/
theorem UA_eq_false_iff {C : Ctx} (hC : C ≠ .hole) : UA C = false ↔ AppliedHoles C := by
  rw [AppliedHoles_iff]
  exact ⟨fun h => ⟨hC, h⟩, And.right⟩

/-- `ofS` has no holes, so no unapplied one. -/
theorem UA_ofS (t : Term) : UA (ofS t) = false := by
  induction t with
  | S => rfl
  | K => rfl
  | app t u ih₁ ih₂ =>
    cases u <;> simp_all [ofS, UA, isHole]

/-- Unmarking the head creates no unapplied residual. -/
theorem UA_unmarkHead (y : Term) {C : Ctx} (h : UA C = false) : UA (unmarkHead y C) = false := by
  induction C with
  | hole => exact UA_ofS y
  | S => rfl
  | app f x ih _ =>
    simp only [UA, Bool.or_eq_false_iff] at h
    simp only [unmarkHead, UA, ih h.1.1, h.1.2, h.2, Bool.or_self]

/-- A blocking-hole step creates no unapplied residual: in `S f g x ⟶ f x (g x)` the copies of `x`
are arguments, but `x` is not a hole (else `UA` was already true), and `f`, `g`, `x` keep their
inner holes' status. -/
theorem UA_cHeadStep? {C C' : Ctx} (h : UA C = false) (hs : cHeadStep? C = some C') :
    UA C' = false := by
  fun_induction cHeadStep? C generalizing C' with
  | case1 f g x =>
    simp only [Option.some.injEq] at hs
    subst hs
    simp only [UA, Bool.or_eq_false_iff] at h ⊢
    simp_all [isHole]
  | case2 t a _ ih =>
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨v, hv, rfl⟩ := hs
    simp only [UA, Bool.or_eq_false_iff] at h ⊢
    exact ⟨⟨ih h.1.1 hv, h.1.2⟩, h.2⟩
  | case3 => simp at hs
  | case4 => simp at hs

/-- **`UA` is absorbing**: no marked head step creates an unapplied residual from none. -/
theorem UA_absorbing {y : Term} {C C' : Ctx} (h : UA C = false) (hs : mHeadStep? y C = some C') :
    UA C' = false :=
  UA_cHeadStep? (UA_unmarkHead y h) hs

/-- Absorption along a marked head reduction. -/
theorem MHeadSteps.UA_absorbing {y : Term} {C C' : Ctx} (hs : MHeadSteps y C C')
    (h : UA C = false) : UA C' = false := by
  induction hs with
  | refl => exact h
  | tail hD _ ih => exact ih (_root_.UA_absorbing h hD)

-- ## Stage 444 Task 2, fact (a): the marked `hnf_shape`
--
-- `HeadSteps.hnf_shape` (`SelfPrefix.lean`) on marked terms. A blocking-hole step always produces a
-- term with at least two arguments on its spine (`cHeadStep?_out`), so a two-argument form
-- `h p q` with an atomic head (`S`, or a hole when `y = S`) is produced only by the root case
-- `S f g x ⟶ f x (g x)`: then `q = g p`. Unmarking only replaces the head, so the same holds for
-- `mHeadStep?`. Along a marked head reduction ending in `h p q` the start is that form literally,
-- or `q = g p`; in the second case an unapplied residual in `p` is one in `q` (`UA_of_hnf_shape`).

/-- `true` iff `C` is an application. -/
def Ctx.isApp : Ctx → Bool
  | .app _ _ => true
  | _ => false

/-- **Carries** an unapplied residual when placed as an argument: `C` is the bare hole, or `UA C`. -/
def Carries (C : Ctx) : Bool := C.isHole || UA C

theorem UA_app (f x : Ctx) : UA (.app f x) = (UA f || Carries x) := by
  simp only [UA, Carries, Bool.or_assoc]

/-- A blocking-hole step produces at least two spine arguments. -/
theorem cHeadStep?_out {C D : Ctx} (h : cHeadStep? C = some D) : ∃ a b c, D = .app (.app a b) c := by
  fun_induction cHeadStep? C generalizing D with
  | case1 f g x =>
    simp only [Option.some.injEq] at h
    exact ⟨f, x, .app g x, h.symm⟩
  | case2 t a _ ih =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    obtain ⟨a', b', c', rfl⟩ := ih hv
    exact ⟨_, _, a, rfl⟩
  | case3 => simp at h
  | case4 => simp at h

/-- A blocking-hole step producing a two-argument form with an atomic head fired the root:
`S f g p ⟶ f p (g p)`, so the second argument is `g p`. -/
theorem cHeadStep?_hnf_shape {C h p q : Ctx} (hh : h.isApp = false)
    (hs : cHeadStep? C = some (.app (.app h p) q)) : ∃ g, q = .app g p := by
  fun_induction cHeadStep? C with
  | case1 f g x =>
    simp only [Option.some.injEq, Ctx.app.injEq] at hs
    obtain ⟨⟨_, rfl⟩, rfl⟩ := hs
    exact ⟨g, rfl⟩
  | case2 t a _ _ =>
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨v, hv, hva⟩ := hs
    obtain ⟨a', b', c', rfl⟩ := cHeadStep?_out hv
    simp only [Ctx.app.injEq] at hva
    obtain ⟨⟨rfl, _⟩, _⟩ := hva
    simp [isApp] at hh
  | case3 => simp at hs
  | case4 => simp at hs

/-- **Fact (a) on marked terms** (the marked `HeadSteps.hnf_shape`): along a marked head reduction
to a two-argument form `h p q` with an atomic head, either the start already is that form, or
`q = g p` for some marked `g`. -/
theorem MHeadSteps.hnf_shape {y : Term} {C M : Ctx} (hs : MHeadSteps y C M) :
    ∀ {h p q : Ctx}, h.isApp = false → M = .app (.app h p) q → C = M ∨ ∃ g, q = .app g p := by
  induction hs with
  | refl => intro _ _ _ _ _; exact Or.inl rfl
  | tail hD _ ih =>
    intro h p q hh hM
    rcases ih hh hM with rfl | hg
    · rw [hM] at hD
      exact Or.inr (cHeadStep?_hnf_shape hh hD)
    · exact Or.inr hg

/-- In the non-literal case an unapplied residual in `p` (or `p` the bare hole) is one in `q = g p`. -/
theorem UA_of_hnf_shape {p q g : Ctx} (hp : Carries p = true) (hq : q = .app g p) : UA q = true := by
  subst hq
  simp [UA_app, hp]

theorem UA_of_hnf_shape' {p q g : Ctx} (hp : UA p = true) (hq : q = .app g p) : UA q = true :=
  UA_of_hnf_shape (by simp [Carries, hp]) hq

-- ## Stage 444 Task 2: congruence of marked reductions, unmarking keeps `UA`

/-- Unmarking the head never changes `UA`: a head hole is never an argument. -/
theorem UA_unmarkHead_eq (y : Term) (C : Ctx) : UA (unmarkHead y C) = UA C := by
  induction C with
  | hole => exact UA_ofS y
  | S => rfl
  | app f x ih _ => simp only [unmarkHead, UA_app, ih]

/-- A blocking-hole step of `U` is one of `U x` (no new root redex appears: `U` has three spine
arguments already). -/
theorem cHeadStep?_app {U D : Ctx} (x : Ctx) (h : cHeadStep? U = some D) :
    cHeadStep? (.app U x) = some (.app D x) := by
  rcases U with _ | _ | ⟨U', g⟩
  · simp [cHeadStep?] at h
  · simp [cHeadStep?] at h
  · rcases U' with _ | _ | ⟨U'', g'⟩
    · simp [cHeadStep?] at h
    · simp [cHeadStep?] at h
    · rcases U'' with _ | _ | ⟨a, b⟩
      · simp [cHeadStep?] at h
      · simp [cHeadStep?] at h
      · have e : cHeadStep? (.app (.app (.app (.app a b) g') g) x) =
            (cHeadStep? (.app (.app (.app a b) g') g)).map (fun u => .app u x) := rfl
        rw [e, h]
        rfl

theorem mHeadStep?_app {y : Term} {C D : Ctx} (x : Ctx) (h : mHeadStep? y C = some D) :
    mHeadStep? y (.app C x) = some (.app D x) := by
  simp only [mHeadStep?, unmarkHead] at h ⊢
  exact cHeadStep?_app x h

theorem MHeadSteps.single {y : Term} {C D : Ctx} (h : mHeadStep? y C = some D) : MHeadSteps y C D :=
  MHeadSteps.tail h (MHeadSteps.refl D)

theorem MHeadSteps.trans {y : Term} {C D : Ctx} (h1 : MHeadSteps y C D) :
    ∀ {E : Ctx}, MHeadSteps y D E → MHeadSteps y C E := by
  induction h1 with
  | refl => intro _ h2; exact h2
  | tail s _ ih => intro _ h2; exact MHeadSteps.tail s (ih h2)

theorem MHeadSteps.congArg {y : Term} {C D : Ctx} (x : Ctx) (h : MHeadSteps y C D) :
    MHeadSteps y (.app C x) (.app D x) := by
  induction h with
  | refl => exact MHeadSteps.refl _
  | tail s _ ih => exact MHeadSteps.tail (mHeadStep?_app x s) ih

/-- `Ctx.apps C [a₁, …, aₙ] = C a₁ ⋯ aₙ` (marked `apps`). -/
def Ctx.apps : Ctx → List Ctx → Ctx
  | C, [] => C
  | C, a :: as => Ctx.apps (.app C a) as

theorem MHeadSteps.congApps {y : Term} {C D : Ctx} (h : MHeadSteps y C D) :
    ∀ as : List Ctx, MHeadSteps y (Ctx.apps C as) (Ctx.apps D as) := by
  intro as
  induction as generalizing C D with
  | nil => exact h
  | cons a as ih => exact ih (h.congArg a)

theorem fill_apps (y : Term) : ∀ (C : Ctx) (as : List Ctx),
    fill (Ctx.apps C as) y = apps (fill C y) (as.map (fill · y))
  | _, [] => rfl
  | C, a :: as => by simp only [Ctx.apps, fill_apps y _ as, List.map_cons, apps_cons, fill]

/-- `UA` of an application spine: the head's, or a carrying argument. -/
theorem UA_apps : ∀ (C : Ctx) (as : List Ctx), UA (Ctx.apps C as) = (UA C || as.any Carries)
  | C, [] => by simp [Ctx.apps]
  | C, a :: as => by simp only [Ctx.apps, UA_apps _ as, UA_app, List.any_cons, Bool.or_assoc]

-- ## Lemma R: the bottom of a round is a right-spine subterm of the round's last bottom

/-- Right-spine subterm: `b'` is `b` with arguments `q` wrapped around it on the right. -/
inductive RSub : Ctx → Ctx → Prop
  | refl (b : Ctx) : RSub b b
  | app {b b' : Ctx} (q : Ctx) : RSub b b' → RSub b (.app q b')

/-- **The marked round**: `MRootChain y G b G' b'` — the marked engine `G b` becomes `G' b'` through
root steps, each after the operator marked-head-reduces to `M` whose unmarked form is `S p q`;
the root step is then `(G, b) ↦ (p b, q b)`. -/
inductive MRootChain (y : Term) : Ctx → Ctx → Ctx → Ctx → Prop
  | refl (G b : Ctx) : MRootChain y G b G b
  | step {G b M p q G' b' : Ctx} : MHeadSteps y G M → unmarkHead y M = .app (.app .S p) q →
      MRootChain y (.app p b) (.app q b) G' b' → MRootChain y G b G' b'

theorem RSub.trans {a b c : Ctx} (h1 : RSub a b) (h2 : RSub b c) : RSub a c := by
  induction h2 with
  | refl => exact h1
  | app q _ ih => exact RSub.app q ih

/-- **Lemma R (bottom carry)**: each root step replaces the bottom `b` by `q b`, so the round's first
bottom is a right-spine subterm of its last (sharpening `RootChain.subterm`). -/
theorem MRootChain.rsub {y : Term} {G b G' b' : Ctx} (h : MRootChain y G b G' b') : RSub b b' := by
  induction h with
  | refl => exact RSub.refl _
  | @step G b M p q G' b' _ _ _ ih => exact RSub.trans (RSub.app q (RSub.refl b)) ih

/-- A carrying bottom carries to the end of the round: an unapplied residual in `b` (or `b` the bare
hole) is one inside every `q (⋯ b)`. -/
theorem Carries_rsub {b b' : Ctx} (h : RSub b b') (hb : Carries b = true) : Carries b' = true := by
  induction h with
  | refl => exact hb
  | app q _ ih =>
    rw [Carries, UA_app, ih]
    simp

/-- **`UA_rsub`**: an unapplied residual in the bottom is one in the round's last bottom. -/
theorem UA_rsub {b b' : Ctx} (h : RSub b b') (hb : UA b = true) : UA b' = true := by
  cases h with
  | refl => exact hb
  | app q h' => simp [UA_app, Carries_rsub h' (by simp [Carries, hb])]

/-- The marked root step: after unmarking the head the root redex fires. -/
theorem mHeadStep?_root {y : Term} {M p q : Ctx} (b : Ctx) (hM : unmarkHead y M = .app (.app .S p) q) :
    mHeadStep? y (.app M b) = some (.app (.app p b) (.app q b)) := by
  simp only [mHeadStep?, unmarkHead, hM, cHeadStep?]

/-- A marked round is a marked head reduction of the engine. -/
theorem MRootChain.mheadSteps {y : Term} {G b G' b' : Ctx} (h : MRootChain y G b G' b') :
    MHeadSteps y (.app G b) (.app G' b') := by
  induction h with
  | refl => exact MHeadSteps.refl _
  | step hs hM _ ih =>
    exact (hs.congArg _).trans (MHeadSteps.tail (mHeadStep?_root _ hM) ih)

/-- **The lift of a round**: every real `RootChain` from `fill G y`, `fill b y` is the filling of a
marked one. -/
theorem RootChain.mlift {y : Term} (hy : KFree y) {G b G' b' : Term} (h : RootChain G b G' b') :
    ∀ {Gm bm : Ctx}, fill Gm y = G → fill bm y = b →
      ∃ Gm' bm', MRootChain y Gm bm Gm' bm' ∧ fill Gm' y = G' ∧ fill bm' y = b' := by
  induction h with
  | refl => intro Gm bm hG hb; exact ⟨Gm, bm, MRootChain.refl _ _, hG, hb⟩
  | @step G b p q G' b' hs _ ih =>
    intro Gm bm hG hb
    subst hG hb
    obtain ⟨M, hM, hfM⟩ := MHeadSteps.lift hy hs
    have hu := headHole_unmarkHead y M
    have hfu : fill (unmarkHead y M) y = Term.app (Term.app Term.S p) q := by rw [fill_unmarkHead hy, hfM]
    obtain ⟨pm, qm, hpq⟩ := eq_SS_of_fill hu hfu
    rw [hpq] at hfu
    simp only [fill, Term.app.injEq] at hfu
    obtain ⟨⟨_, hp⟩, hq⟩ := hfu
    obtain ⟨Gm', bm', hc, h1, h2⟩ :=
      ih (Gm := .app pm bm) (bm := .app qm bm) (by simp [fill, hp]) (by simp [fill, hq])
    exact ⟨Gm', bm', MRootChain.step hM hpq hc, h1, h2⟩

-- ## Fact (b): the measure

/-- The measure: leaves of the function part of an application (`0` for an atom). -/
def Ctx.fnSize : Ctx → Nat
  | .app f _ => f.leafCount
  | _ => 0

theorem Ctx.leafCount_pos (C : Ctx) : 0 < C.leafCount := by
  induction C with
  | hole => decide
  | S => decide
  | app f x ihf _ => simp only [leafCount]; omega

theorem Ctx.fnSize_lt (C : Ctx) : C.fnSize < C.leafCount := by
  cases C with
  | hole => decide
  | S => decide
  | app f x => simp only [fnSize, Ctx.leafCount]; have := Ctx.leafCount_pos x; omega

/-- **Fact (b)** (`root_measure_dec`): consecutive literal root steps — the operator `p b` of the
new engine is literally a two-argument form `h p' q'` — make `p = h p'`, so `|p'| < |p|`. -/
theorem root_measure_dec {p b h p' q' : Ctx} (he : Ctx.app p b = .app (.app h p') q') :
    p'.leafCount < p.leafCount := by
  simp only [Ctx.app.injEq] at he
  obtain ⟨rfl, _⟩ := he
  simp only [Ctx.leafCount]; have := Ctx.leafCount_pos h; omega

/-- **The root case**: if the operator `G` marked-head-reduces to `M` with unmarked form `S p q` and
`p` has an unapplied residual, then either the approach was non-literal and `q` has one too
(fact (a)), or `G` is literally `h p q` and `|p| < fnSize G` (fact (b)). -/
theorem root_case {y : Term} {G M p q : Ctx} (hs : MHeadSteps y G M)
    (hM : unmarkHead y M = .app (.app .S p) q) (hp : UA p = true) :
    UA q = true ∨ p.leafCount < G.fnSize := by
  have hpo : ∀ {t : Term}, ofS t = .app .S p → False := by
    intro t ht
    have h0 := UA_ofS t
    rw [ht] at h0
    simp [hp, UA] at h0
  rcases M with _ | _ | ⟨M1, qm⟩
  · simp only [unmarkHead] at hM
    have h0 := UA_ofS y
    rw [hM] at h0
    simp [hp, UA] at h0
  · simp [unmarkHead] at hM
  · simp only [unmarkHead, Ctx.app.injEq] at hM
    obtain ⟨hM1, rfl⟩ := hM
    rcases M1 with _ | _ | ⟨h, pm⟩
    · exact (hpo hM1).elim
    · simp [unmarkHead] at hM1
    · simp only [unmarkHead, Ctx.app.injEq] at hM1
      obtain ⟨hh, rfl⟩ := hM1
      have hha : h.isApp = false := by
        cases h with
        | app _ _ => simp [unmarkHead] at hh
        | _ => rfl
      rcases hs.hnf_shape hha rfl with rfl | ⟨g, hg⟩
      · right
        simp only [fnSize, Ctx.leafCount]; have := Ctx.leafCount_pos h; omega
      · exact Or.inl (UA_of_hnf_shape' hp hg)

/-- **The round's three outcomes** (marked): starting with a non-carrying bottom, at the end of a
marked round either no unapplied residual is left in the engine (absorbed), or the last bottom
carries (Lemma R carried a useful root step's `q b` to the end), or the measure did not grow. -/
theorem MRootChain.outcome {y : Term} {G b G' b' : Ctx} (h : MRootChain y G b G' b') :
    Carries b = false →
      UA (.app G' b') = false ∨ Carries b' = true ∨ G'.fnSize ≤ G.fnSize := by
  induction h with
  | refl => intro _; exact Or.inr (Or.inr (Nat.le_refl _))
  | @step G b M p q G' b' hs hM hc ih =>
    intro hb
    cases hE : UA (.app (.app p b) (.app q b)) with
    | false => exact Or.inl (MHeadSteps.UA_absorbing hc.mheadSteps hE)
    | true =>
      cases hqb : Carries (.app q b) with
      | true => exact Or.inr (Or.inl (Carries_rsub hc.rsub hqb))
      | false =>
        have hpU : UA p = true := by
          simp only [UA_app, hb, hqb, Bool.or_false] at hE; exact hE
        have hq : UA q = false := by
          rw [Carries, UA_app, hb] at hqb; simpa [isHole] using hqb
        rcases root_case hs hM hpU with hq' | hlt
        · rw [hq] at hq'; cases hq'
        · rcases ih hqb with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · right; right
            have e : (Ctx.app p b).fnSize = p.leafCount := rfl
            omega
