import Lean
import CombinatorCalculusPlayground

/-!
# Stage 566 (review n1, n2): kernel-level guards for the `h14`-free corollaries

Elaborated in the environment of the whole library (`import CombinatorCalculusPlayground`; this module is imported by
`Main.lean`, so the default `lake build` elaborates it, and the root does not import it). Each check throws (failing the
build) on a mismatch, and its output is pinned with `#guard_msgs`.

1. **Exactness (review n1).** For each of the nine consumers `X`, instantiating `X`'s binder named `h14` with
   `R93Spiral.h14` (after checking its type is defeq to `R93Spiral.h14`'s) gives *exactly* the type of `X_nh`
   (`Expr.equal`: binder names, binder infos and binder order included).
2. **Completeness (review n2).** (a) The constants whose type mentions `ArgSpiral` are exactly the nine consumers, the
   producer `IsStream.argSpiral_of_eq`, `R93Spiral.h14` and the control `R93Spiral.spiralK`. (b) The constants
   mentioning `KFree` with a binder of their leading telescope definitionally equal (default transparency) to
   `∀ t, KFree t → ¬ ArgSpiral t` are exactly the nine consumers. (a) is syntactic over the whole environment; (b)
   also catches renamed bound variables, other binder kinds and unfolded `ArgSpiral`, but only for monomorphic
   constants whose type mentions `KFree`, and only at the leading telescope (hypotheses hidden inside a structure or
   a wrapper `def` are caught by (a) only if `ArgSpiral` occurs in the type).
Adapted from the Stage 566 reviewer's `Check.lean`.
-/

open Lean Meta Elab

namespace NoArgSpiralGuard

/-- The nine library theorems that take `h14`, each paired with its `_nh` corollary. -/
def pairs : List (Name × Name) :=
  [(``IsStream.items_unbounded, ``IsStream.items_unbounded_nh),
   (``IsStream.recurrence_needs_divergent_item, ``IsStream.recurrence_needs_divergent_item_nh),
   (``IsStream.not_literally_periodic, ``IsStream.not_literally_periodic_nh),
   (``items_unbounded_of_noHnf, ``items_unbounded_of_noHnf_nh),
   (``Q10.st_eng_eq_34, ``Q10.st_eng_eq_34_nh),
   (``Q10.q10_terms, ``Q10.q10_terms_nh),
   (``Q10.q10_head, ``Q10.q10_head_nh),
   (``Q10.q10_iff, ``Q10.q10_iff_nh),
   (``C91.c91, ``C91.c91_nh)]

/-- Instantiate the leading-telescope binder named `h14` with `R93Spiral.h14`; `none` if there is none. -/
partial def strip (orig : Name) (t : Expr) : MetaM (Option Expr) := do
  match t with
  | .forallE n ty b bi =>
    if n == `h14 then
      unless ← isDefEq ty (← inferType (mkConst ``R93Spiral.h14)) do
        throwError "{orig}: binder h14 has type {ty}, not R93Spiral.h14's"
      return some (b.instantiate1 (mkConst ``R93Spiral.h14))
    else
      return (← strip orig b).map fun b' => .forallE n ty b' bi
  | _ => return none

def sortNames (xs : Array Name) : List Name := (xs.qsort (·.toString < ·.toString)).toList

/-- Review n1: every `_nh` type is exactly the original's with `h14` instantiated. -/
def checkExact : MetaM Unit := do
  for (orig, nh) in pairs do
    let some t ← strip orig (← inferType (mkConst orig)) | throwError "{orig}: no h14 binder"
    let tn ← inferType (mkConst nh)
    unless t.equal tn do throwError "{nh} is not {orig} with h14 instantiated:\n  {t}\n  {tn}"
  logInfo m!"exact: {pairs.length} _nh corollaries"

/-- Review n2 (a): constants whose type mentions `ArgSpiral`. -/
def argSpiralMentions : MetaM (List Name) := do
  let mut out := #[]
  for (n, ci) in (← getEnv).constants.toList do
    if ci.type.getUsedConstants.contains ``ArgSpiral then out := out.push n
  return sortNames out

/-- Review n2 (b): monomorphic constants mentioning `KFree` with a leading-telescope binder defeq to `h14`'s type. -/
def h14Binders : MetaM (List Name) := do
  let target ← inferType (mkConst ``R93Spiral.h14)
  let mut out := #[]
  for (n, ci) in (← getEnv).constants.toList do
    unless ci.type.getUsedConstants.contains ``KFree && ci.levelParams.isEmpty do continue
    let hit ← forallTelescope ci.type fun xs _ => do
      for x in xs do
        let ty ← inferType x
        if ty.isForall then
          if ← withNewMCtxDepth (withTransparency .default (isDefEq ty target)) then return true
      return false
    if hit then out := out.push n
  return sortNames out

def checkComplete : MetaM Unit := do
  let consumers := sortNames (pairs.map (·.1)).toArray
  let a ← argSpiralMentions
  let aExp := sortNames (consumers ++ [``IsStream.argSpiral_of_eq, ``R93Spiral.h14, ``R93Spiral.spiralK]).toArray
  unless a == aExp do throwError "ArgSpiral-mentioning constants changed: {a}"
  let b ← h14Binders
  unless b == consumers do throwError "constants with an h14-shaped binder changed: {b}"
  logInfo m!"complete: {a.length} ArgSpiral-mentioning constants, {b.length} h14 consumers"

end NoArgSpiralGuard

/-- info: exact: 9 _nh corollaries -/
#guard_msgs in #eval NoArgSpiralGuard.checkExact

/-- info: complete: 12 ArgSpiral-mentioning constants, 9 h14 consumers -/
#guard_msgs in #eval NoArgSpiralGuard.checkComplete
