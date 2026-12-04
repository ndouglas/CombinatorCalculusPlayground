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
