--! # Stage 442: Twins — the twin pair P1 in Lean
-- Twins are distinct S normal forms `y₁ ≠ y₂` that behave identically once applied:
-- `y₁ a ⟶* N a ⟵* y₂ a` for every `a`. Among all S normal forms with ≤ 12 leaves there is exactly one
-- twin pair (P1, the (F6)/(G7) census, `docs/rta97-g7-spike-2026-12-04.md` §A):
--
--     twin₁ = S (S (S S) S) (S S S)          (8 leaves)
--     twin₂ = S (S S (S S S)) (S (S S S) S)  (11 leaves)
--
-- Their common normal form once applied is `a`-headed (the twin hands the head to its argument):
--
--     twinN a = a W (a W (S a W))   with   W = a (S a) (S a (S a))    (`twinW`)
--
-- and the contraction sequences touch only the fixed prefix and copy `a`, so they are generic in `a`
-- (`twin₁_app`, `twin₂_app`: 10 and 14 S contractions). Hence the twins are joinable under any
-- application (`twin_app_joinable`), while the bare twins are not convertible (`twin_ne`: distinct
-- normal forms cannot join, by confluence). The certificate theorem (`twin_fill_joinable`): in a
-- context where every hole is applied, the two fillings are convertible — branch (a) of the C32
-- rigidity dichotomy, for syntactic applied-hole contexts. The Python twin is `probes/stage442_twins.py`.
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

-- ## Smoke tests
example : twin₁ ≠ twin₂ := by decide
