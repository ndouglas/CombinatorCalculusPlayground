--! # Stage 442: Twins — the twin pair P1 in Lean
-- Twins are distinct S normal forms `y₁ ≠ y₂` that behave identically once applied:
-- `y₁ a ⟶* N a ⟵* y₂ a` for every `a`. Among the `S a b` normal forms whose `y v` normalises with ≤ 12 leaves
-- there is exactly one pair (F6/G7, scratch; the non-normalising candidates were all separated at ≤ 9 lazy nodes, with
-- 255 terms undetermined at the node cap, 11 of them at 12 leaves) — P1 (`docs/rta97-g7-spike-2026-12-04.md` §A):
--
--     twin₁ = S (S (S S) S) (S S S)          (8 leaves)
--     twin₂ = S (S S (S S S)) (S (S S S) S)  (11 leaves)
--
-- Their common normal form once applied is `a`-headed (the twin hands the head to its argument):
--
--     twinN a = a W (a W (S a W))   with   W = a (S a) (S a (S a))    (`twinW`)
--
-- and the contraction sequences touch only the fixed prefix and never contract inside `a` (they only copy it; that is the genericity
-- argument), so they are generic in `a`
-- (`twin₁_app`, `twin₂_app`: 10 and 14 S contractions). Hence the twins are joinable under any
-- application (`twin_app_joinable`), while the bare twins are not convertible (`twin_ne`: distinct
-- normal forms cannot join, by confluence). The certificate theorem (`twin_fill_joinable`): in a
-- context where every hole is applied, the two fillings are convertible — branch (a) of the C32
-- rigidity dichotomy, for syntactic applied-hole contexts. C32 itself (the dichotomy, and in particular
-- its branch (b): an unapplied twin is exposed at a finite INF depth) is NOT proved here; it is a
-- conjecture (`CONJECTURES.md`, Stage 442). The Python twin is `probes/stage442_twins.py`.
import CombinatorCalculusPlayground.Universality.ItemGrowth
import CombinatorCalculusPlayground.Census.Eval

open Term

/-- `y₁ = S (S (S S) S) (S S S)` (8 leaves), the smaller twin of P1. -/
def twin₁ : Term := app (app S (app (app S (app S S)) S)) (app (app S S) S)

/-- `y₂ = S (S S (S S S)) (S (S S S) S)` (11 leaves), the larger twin of P1. -/
def twin₂ : Term :=
  app (app S (app (app S S) (app (app S S) S))) (app (app S (app (app S S) S)) S)

/-- `W a = a (S a) (S a (S a))`, the shared subterm of the common normal form. -/
def twinW (a : Term) : Term := app (app a (app S a)) (app (app S a) (app S a))

/-- **The common normal form** `twinN a = a W (a W (S a W))`, `W = twinW a`. -/
def twinN (a : Term) : Term :=
  app (app a (twinW a)) (app (app a (twinW a)) (app (app S a) (twinW a)))

/-- `S S S a ⟶ S a (S a)`. -/
theorem twin_SSS (a : Term) : app (app (app S S) S) a ⟶* app (app S a) (app S a) :=
  Steps.single (Step.S_red S S a)

/-- `S a (S a) Z ⟶* a W (S a W)` whenever `Z ⟶* W`. -/
theorem twin_tail {a Z W : Term} (hZ : Z ⟶* W) :
    app (app (app S a) (app S a)) Z ⟶* app (app a W) (app (app S a) W) :=
  Steps.tail (Step.S_red a (app S a) Z) (Steps.congApp (Steps.congR hZ) (Steps.congR hZ))

/-- `a (S a) (S S S a) ⟶ W`, the inner argument of `twin₁`'s reduct. -/
theorem twin₁_W (a : Term) :
    app (app a (app S a)) (app (app (app S S) S) a) ⟶* twinW a :=
  Steps.congR (twin_SSS a)

/-- **`twin₁ a ⟶* twinN a`** (10 S contractions, generic in `a`). With `X = S S S a` and
`Z = a (S a) X`: `twin₁ a ⟶ S (S S) S a X ⟶ S S a (S a) X ⟶ S (S a) (a (S a)) X ⟶ S a X Z ⟶ a Z (X Z)`,
then `Z ⟶ W` and `X Z ⟶ S a (S a) Z ⟶ a Z (S a Z) ⟶² a W (S a W)`. -/
theorem twin₁_app (a : Term) : app twin₁ a ⟶* twinN a := by
  let X := app (app (app S S) S) a
  let Z := app (app a (app S a)) X
  have hXZ : app X Z ⟶* app (app a (twinW a)) (app (app S a) (twinW a)) :=
    Steps.trans (Steps.congL (twin_SSS a)) (twin_tail (twin₁_W a))
  exact Steps.tail (Step.S_red _ _ a)
    (Steps.tail (Step.appL (Step.S_red (app S S) S a))
      (Steps.tail (Step.appL (Step.S_red S a (app S a)))
        (Steps.tail (Step.S_red (app S a) (app a (app S a)) X)
          (Steps.tail (Step.S_red a X Z)
            (Steps.congApp (Steps.congR (twin₁_W a)) hXZ)))))

/-- `S (S S S) S a ⟶* W`, the inner argument of `twin₂`'s reduct:
`S (S S S) S a ⟶ S S S a (S a) ⟶ S a (S a) (S a) ⟶ a (S a) (S a (S a))`. -/
theorem twin₂_W (a : Term) : app (app (app S (app (app S S) S)) S) a ⟶* twinW a :=
  Steps.tail (Step.S_red (app (app S S) S) S a)
    (Steps.tail (Step.appL (Step.S_red S S a))
      (Steps.single (Step.S_red a (app S a) (app S a))))

/-- **`twin₂ a ⟶* twinN a`** (14 S contractions, generic in `a`). With `Y = S (S S S) S a`:
`twin₂ a ⟶ S S (S S S) a Y ⟶ S a (S S S a) Y ⟶ a Y (S S S a Y)`, then `Y ⟶³ W` and
`S S S a Y ⟶ S a (S a) Y ⟶ a Y (S a Y) ⟶⁶ a W (S a W)` (3 + 3 + 1 + 1 + 6). -/
theorem twin₂_app (a : Term) : app twin₂ a ⟶* twinN a := by
  let Y := app (app (app S (app (app S S) S)) S) a
  have hSY : app (app (app (app S S) S) a) Y ⟶* app (app a (twinW a)) (app (app S a) (twinW a)) :=
    Steps.trans (Steps.congL (twin_SSS a)) (twin_tail (twin₂_W a))
  exact Steps.tail (Step.S_red _ _ a)
    (Steps.tail (Step.appL (Step.S_red S (app (app S S) S) a))
      (Steps.tail (Step.S_red a (app (app (app S S) S) a) Y)
        (Steps.congApp (Steps.congR (twin₂_W a)) hSY)))

/-- **The twin property**: `twin₁ a` and `twin₂ a` join (at `twinN a`) for every `a`. -/
theorem twin_app_joinable (a : Term) : Joinable (app twin₁ a) (app twin₂ a) :=
  ⟨twinN a, twin₁_app a, twin₂_app a⟩

-- ## The bare twins are not convertible

/-- `twin₁` is normal (the repo's checker: `stepOnce` finds no redex, `stepOnce_none_normal`). -/
theorem twin₁_nf : NormalForm twin₁ := stepOnce_none_normal rfl

/-- `twin₂` is normal. -/
theorem twin₂_nf : NormalForm twin₂ := stepOnce_none_normal rfl

/-- The twins are distinct terms. -/
theorem twin_ne_term : twin₁ ≠ twin₂ := by decide

/-- **The bare twins are not convertible**: a joinable pair of normal forms is equal (confluence). -/
theorem twin_ne : ¬ Joinable twin₁ twin₂ := fun h =>
  twin_ne_term (twin₂_nf.steps_eq (h.steps_nf (Steps.refl _) twin₁_nf))

-- ## The certificate theorem: applied-hole contexts

/-- One-hole-type contexts over `{S, □}` (every hole is filled with the same term). -/
inductive Ctx : Type
  | hole : Ctx
  | S : Ctx
  | app (f x : Ctx) : Ctx
deriving Repr, DecidableEq

/-- `fill C t` replaces every hole of `C` by `t`. -/
def fill : Ctx → Term → Term
  | .hole, t => t
  | .S, _ => Term.S
  | .app f x, t => app (fill f t) (fill x t)

/-- Every hole of `C` occurs as the function of an application (`app hole x`): a bare hole is not
applied, `S` has no hole, `app hole x` needs only `x`, and `app f x` with `f ≠ hole` needs both. -/
def AppliedHoles : Ctx → Prop
  | .hole => False
  | .S => True
  | .app .hole x => AppliedHoles x
  | .app f x => AppliedHoles f ∧ AppliedHoles x

/-- Joinability passes through both sides of an application. -/
theorem Joinable.congApp {t t' u u' : Term} (ht : Joinable t t') (hu : Joinable u u') :
    Joinable (app t u) (app t' u') :=
  let ⟨w, h1, h2⟩ := ht
  let ⟨z, h3, h4⟩ := hu
  ⟨app w z, Steps.congApp h1 h3, Steps.congApp h2 h4⟩

/-- **The certificate theorem.** If every hole of `C` is applied, the two fillings of `C` with the
twins are convertible: congruence, the twin property at each applied hole, and transitivity
(`Joinable.trans`, by confluence). Branch (a) of the C32 dichotomy for syntactic contexts. -/
theorem twin_fill_joinable (C : Ctx) (h : AppliedHoles C) :
    Joinable (fill C twin₁) (fill C twin₂) := by
  induction C with
  | hole => exact h.elim
  | S => exact Joinable.of_steps (Steps.refl _)
  | app f x ihf ihx =>
    cases f with
    | hole =>
      exact Joinable.trans (Joinable.congApp (Joinable.of_steps (Steps.refl twin₁)) (ihx h))
        (twin_app_joinable (fill x twin₂))
    | S => exact Joinable.congApp (Joinable.of_steps (Steps.refl _)) (ihx h.2)
    | app f₁ f₂ => exact Joinable.congApp (ihf h.1) (ihx h.2)

-- ## The other primitive twin pairs to 14 leaves (P2, P3, P4; G7 report §A)
-- Same facts, same method; the application lemmas follow the leftmost-outermost contraction sequence
-- (each line one S contraction at a fixed position), generic in `a`. The chains were generated by a script that
-- emitted one `refine` line per leftmost-outermost contraction of the Python reducer (`probes/stage442_twins.py`), not
-- written by hand; the kernel checks each one.

/-- P2's smaller twin `S (S (S S) S) (S (S S) S)`. -/
def twinP2₁ : Term := app (app S (app (app S (app S S)) S)) (app (app S (app S S)) S)

/-- P2's larger twin `S (S S (S (S S) S)) (S (S S (S S)) S)`. -/
def twinP2₂ : Term := app (app S (app (app S S) (app (app S (app S S)) S))) (app (app S (app (app S S) (app S S))) S)

/-- P2's common normal form `a (a (S a) (S (S a) (a (S a)))) (a (a (S a) (a (S a) (S (S a) (a (S a))))) (a (S a) (S (S a) (a (S a))) (a (S a) (a (S a) (S (S a) (a (S a)))))))`. -/
def twinP2N (a : Term) : Term :=
  app (app a (app (app a (app S a)) (app (app S (app S a)) (app a (app S a))))) (app (app a (app (app a (app S a)) (app (app a (app S a)) (app (app S (app S a)) (app a (app S a)))))) (app (app (app a (app S a)) (app (app S (app S a)) (app a (app S a)))) (app (app a (app S a)) (app (app a (app S a)) (app (app S (app S a)) (app a (app S a)))))))

/-- `twinP2₁ a ⟶* twinP2N a` (17 leftmost-outermost S contractions, generic in `a`). -/
theorem twinP2₁_app (a : Term) : app twinP2₁ a ⟶* twinP2N a := by
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _)))))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _)))))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appL (Step.appR (Step.S_red _ _ _))))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appL (Step.appR (Step.S_red _ _ _))))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _)))))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _)))))) ?_
  exact Steps.refl _

/-- `twinP2₂ a ⟶* twinP2N a` (23 leftmost-outermost S contractions, generic in `a`). -/
theorem twinP2₂_app (a : Term) : app twinP2₂ a ⟶* twinP2N a := by
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appL (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.appR (Step.appR (Step.S_red _ _ _))))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.appR (Step.appR (Step.appL (Step.S_red _ _ _)))))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.appR (Step.appR (Step.S_red _ _ _))))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _)))))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appL (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appL (Step.appL (Step.S_red _ _ _))))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appL (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appL (Step.appR (Step.S_red _ _ _))))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _))))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appR (Step.appR (Step.appL (Step.S_red _ _ _)))))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _))))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _)))))) ?_
  exact Steps.refl _

/-- P2: the twins join under every application. -/
theorem twinP2_app_joinable (a : Term) : Joinable (app twinP2₁ a) (app twinP2₂ a) :=
  ⟨twinP2N a, twinP2₁_app a, twinP2₂_app a⟩

/-- P2: the bare twins are distinct normal forms, hence not convertible. -/
theorem twinP2_ne : ¬ Joinable twinP2₁ twinP2₂ := fun h =>
  (by decide : twinP2₁ ≠ twinP2₂)
    ((stepOnce_none_normal (t := twinP2₂) rfl).steps_eq
      (h.steps_nf (Steps.refl _) (stepOnce_none_normal rfl)))

/-- P3's smaller twin `S (S (S S) (S S)) (S S (S S))`. -/
def twinP3₁ : Term := app (app S (app (app S (app S S)) (app S S))) (app (app S S) (app S S))

/-- P3's larger twin `S (S (S S) (S S (S S))) (S (S S S) (S S))`. -/
def twinP3₂ : Term := app (app S (app (app S (app S S)) (app (app S S) (app S S)))) (app (app S (app (app S S) S)) (app S S))

/-- P3's common normal form `a (a (S S a) (S a (S S a))) (S (a (S S a) (S a (S S a))) (a (a (S S a) (S a (S S a))))) (a (S a (S S a)) (a (S S a) (S a (S S a))))`. -/
def twinP3N (a : Term) : Term :=
  app (app (app a (app (app a (app (app S S) a)) (app (app S a) (app (app S S) a)))) (app (app S (app (app a (app (app S S) a)) (app (app S a) (app (app S S) a)))) (app a (app (app a (app (app S S) a)) (app (app S a) (app (app S S) a)))))) (app (app a (app (app S a) (app (app S S) a))) (app (app a (app (app S S) a)) (app (app S a) (app (app S S) a))))

/-- `twinP3₁ a ⟶* twinP3N a` (14 leftmost-outermost S contractions, generic in `a`). -/
theorem twinP3₁_app (a : Term) : app twinP3₁ a ⟶* twinP3N a := by
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.appL (Step.appR (Step.appR (Step.S_red _ _ _))))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appL (Step.appR (Step.appR (Step.S_red _ _ _)))))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _)))))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _)))) ?_
  exact Steps.refl _

/-- `twinP3₂ a ⟶* twinP3N a` (20 leftmost-outermost S contractions, generic in `a`). -/
theorem twinP3₂_app (a : Term) : app twinP3₂ a ⟶* twinP3N a := by
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.appL (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appL (Step.appL (Step.appR (Step.appL (Step.S_red _ _ _))))) ?_
  refine Steps.tail (Step.appL (Step.appL (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appL (Step.appR (Step.S_red _ _ _))))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appL (Step.appR (Step.appL (Step.S_red _ _ _)))))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appL (Step.appR (Step.S_red _ _ _))))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _))))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appR (Step.appR (Step.appL (Step.S_red _ _ _)))))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _))))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appL (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.S_red _ _ _))) ?_
  exact Steps.refl _

/-- P3: the twins join under every application. -/
theorem twinP3_app_joinable (a : Term) : Joinable (app twinP3₁ a) (app twinP3₂ a) :=
  ⟨twinP3N a, twinP3₁_app a, twinP3₂_app a⟩

/-- P3: the bare twins are distinct normal forms, hence not convertible. -/
theorem twinP3_ne : ¬ Joinable twinP3₁ twinP3₂ := fun h =>
  (by decide : twinP3₁ ≠ twinP3₂)
    ((stepOnce_none_normal (t := twinP3₂) rfl).steps_eq
      (h.steps_nf (Steps.refl _) (stepOnce_none_normal rfl)))

/-- P4's smaller twin `S (S (S (S S)) S) (S (S S) S)`. -/
def twinP4₁ : Term := app (app S (app (app S (app S (app S S))) S)) (app (app S (app S S)) S)

/-- P4's larger twin `S (S (S S (S S)) S) (S (S (S S S)) S)`. -/
def twinP4₂ : Term := app (app S (app (app S (app (app S S) (app S S))) S)) (app (app S (app S (app (app S S) S))) S)

/-- P4's common normal form `a (S a) (S (S a) (a (S a))) (a (S (S a) (a (S a))) (a (S a) (S (S a) (a (S a)))))`. -/
def twinP4N (a : Term) : Term :=
  app (app (app a (app S a)) (app (app S (app S a)) (app a (app S a)))) (app (app a (app (app S (app S a)) (app a (app S a)))) (app (app a (app S a)) (app (app S (app S a)) (app a (app S a)))))

/-- `twinP4₁ a ⟶* twinP4N a` (12 leftmost-outermost S contractions, generic in `a`). -/
theorem twinP4₁_app (a : Term) : app twinP4₁ a ⟶* twinP4N a := by
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _)))) ?_
  exact Steps.refl _

/-- `twinP4₂ a ⟶* twinP4N a` (10 leftmost-outermost S contractions, generic in `a`). -/
theorem twinP4₂_app (a : Term) : app twinP4₂ a ⟶* twinP4N a := by
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  exact Steps.refl _

/-- P4: the twins join under every application. -/
theorem twinP4_app_joinable (a : Term) : Joinable (app twinP4₁ a) (app twinP4₂ a) :=
  ⟨twinP4N a, twinP4₁_app a, twinP4₂_app a⟩

/-- P4: the bare twins are distinct normal forms, hence not convertible. -/
theorem twinP4_ne : ¬ Joinable twinP4₁ twinP4₂ := fun h =>
  (by decide : twinP4₁ ≠ twinP4₂)
    ((stepOnce_none_normal (t := twinP4₂) rfl).steps_eq
      (h.steps_nf (Steps.refl _) (stepOnce_none_normal rfl)))

-- ## Smoke tests
example : twin₁ ≠ twin₂ := by decide
example : AppliedHoles (.app .hole .S) = True := by simp [AppliedHoles]
example : AppliedHoles (.app .S .hole) = False := by simp [AppliedHoles]
example : AppliedHoles .hole = False := by simp [AppliedHoles]
example : fill (.app .hole .S) twin₁ = app twin₁ S := rfl
example : Joinable (app twin₁ (app twin₁ S)) (app twin₂ (app twin₂ S)) :=
  twin_fill_joinable (.app .hole (.app .hole .S)) (by simp [AppliedHoles])
