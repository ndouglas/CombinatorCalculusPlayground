--! # Stage 440: context-tower templates — towers of a duplicating context `C`, the same head-cycle rule
-- Stage 437's template language (`Templates.lean`) has towers `(app f)^[κ] b` of ONE layer `f`.
-- Here the layer is a CONTEXT `C`, a symbolic term in which the reserved hole `□ = .var box` may
-- occur any number of times (a duplicating context, e.g. `C[v] = (c₂ v) (c₁ (c₂ v))`): a tower hole
-- `(h, C, b)` of height `κ ≥ 2` under `ρ` is `(fun u => subst (upd ρ box u) C)^[κ] (subst ρ b)`
-- (`CoherentC`, `IsInstanceC`). With `C = app f □` this is Stage 437's tower (`toCtx`). The checker
-- `checkTemplatesC Ts N` is `checkTemplates` with the layer generalised: the matcher (`mTC`/`mTowC`)
-- peels a layer by matching `C` with `□` bound FRESH per layer (every `□` of `C` must meet the same
-- source subterm — the inner term of the next layer), stops at a source tower hole `(C', b')` when
-- `C` matches `C'` with `□ ↦ □` and `b` matches `b'`, or (after ≥ 2 layers) stops at the base; NO
-- binding may contain `□` (`occursBox`: a leaked `□` would denote "the next inner term", not a
-- term). The split (`runTC`) is `h := plugC C (plugC C b)` (`κ = 2`) or `h := plugC C (.var h')`
-- with `h'` fresh over `(C, b)` (`κ = κ' + 1`), refused when the fresh index would reach `box`.
-- Soundness (`checkTemplatesC_sound`) is `checkTemplates_sound`'s argument lemma by lemma, the
-- application `app f u` replaced by the plug (`subst_plug`); the split is `cases κ` (`inst_splitC`),
-- never an induction on a tower parameter. The Python twin is `probes/stage440_ctx.py`.
import CombinatorCalculusPlayground.Universality.Templates

open Term

/-! ## The template language -/

/-- The reserved context hole `□` (a hole index no template may use otherwise). -/
def box : Nat := 1000

/-- Plug `u` into every `□` of the context `C`. -/
def plugC (C u : STerm) : STerm := ssub box u C

/-- A hole table of context towers: entries `(h, C, b)` — the tower hole `h`, context `C`, base `b`
(the same type as `Tab`, so `towLook`, `tabSub`, `tabSize` apply unchanged). -/
abbrev TabC := List (Nat × STerm × STerm)

/-- A context template: a symbolic core (`S`-headed) and its tower table `(h, C, b)`. Every hole
not listed in `tows` is a shape hole. -/
structure TemplateC where
  core : STerm
  tows : List (Nat × STerm × STerm)
  deriving DecidableEq, Repr

/-- `ρ` is coherent with `T` when every tower hole is a context tower of height `≥ 2`. -/
def CoherentC (T : TemplateC) (ρ : Nat → Term) : Prop :=
  ∀ h C b, (h, C, b) ∈ T.tows → ∃ k, 2 ≤ k ∧ ρ h = (fun u => subst (upd ρ box u) C)^[k] (subst ρ b)

/-- The instances of a context template: a coherent filling of the core, applied to any trailing
arguments. -/
def IsInstanceC (T : TemplateC) (t : Term) : Prop :=
  ∃ ρ as, CoherentC T ρ ∧ t = apps (subst ρ T.core) as

/-- The Stage 437 language embeds: the layer `f` is the context `f □`. -/
def toCtx (T : Template) : TemplateC :=
  ⟨T.core, T.tows.map (fun e => (e.1, .app e.2.1 (.var box), e.2.2))⟩

/-! ## The reserved hole, fresh indices -/

/-- Does `□` occur in the term? -/
def occursBox : STerm → Bool
  | .S => false
  | .var n => n == box
  | .app f x => occursBox f || occursBox x

/-- `STerm.maxVar` ignoring `□`: `0` without other holes, else `1 +` the largest other index. -/
def STerm.maxVarNB : STerm → Nat
  | .S => 0
  | .var n => if n = box then 0 else n + 1
  | .app f x => max f.maxVarNB x.maxVarNB

/-- `freshIdx` with `□` ignored (every context contains `□`, so `freshIdx` itself would always be
`> box`). -/
def freshIdxNB (t : STerm) (tab : TabC) : Nat :=
  tab.foldr (fun e acc => max (max (e.1 + 1) (max e.2.1.maxVarNB e.2.2.maxVarNB)) acc) t.maxVarNB

/-- The fresh tower hole of a split: above every hole of the state but `□`, and `≥ 1`. -/
def freshIdxC (t : STerm) (tab : TabC) : Nat := max 1 (freshIdxNB t tab)

/-- The source subterm at the first `□` of the context `C` (if `C`'s spine down to it matches). -/
def boxAt : STerm → STerm → Option STerm
  | .var p, s => if p = box then some s else none
  | .app c d, .app s u =>
    match boxAt c s with
    | some i => some i
    | none => boxAt d u
  | _, _ => none

/-! ## The matcher (prefix form; every hole bound once per match; no binding contains `□`) -/

/-- `bindTow`, refusing a source subterm that contains `□`. -/
def bindTowC (p : Nat) (s : STerm) (θ : Binding) : Option Binding :=
  if occursBox s then none else bindTow p s θ

mutual
/-- All extensions of `θ` under which the pattern `p` matches the source `s` (source table `tab`),
`□` standing for `bx` (`none`: `□` matches nothing): `S` matches `S`; `□` needs `s = bx`; a bound
hole needs its binding; an unbound shape hole binds (unless `s` contains `□`); an unbound tower
hole matches as a context tower (`mTowC`) and then binds (`bindTowC`); `app` structurally. -/
def mTC (tows tab : TabC) : Nat → Option STerm → STerm → STerm → Binding → List Binding
  | 0, _, _, _, _ => []
  | _ + 1, _, .S, s, θ => if s = .S then [θ] else []
  | fu + 1, bx, .var p, s, θ =>
    if p = box then
      match bx with
      | some i => if s = i then [θ] else []
      | none => []
    else
      match blook θ p with
      | some s' => if s' = s then [θ] else []
      | none =>
        match towLook tows p with
        | none => if occursBox s then [] else [(p, s) :: θ]
        | some (C, b) => (mTowC tows tab fu C b s θ 0).filterMap (bindTowC p s)
  | fu + 1, bx, .app p q, .app s u, θ => (mTC tows tab fu bx p s θ).flatMap (fun θ₁ => mTC tows tab fu bx q u θ₁)
  | _ + 1, _, .app _ _, _, _ => []

/-- The context tower `C^[κ] b` against the source `s`, `n` layers already peeled: peel one more
layer (`C` against `s`, `□` bound to the source subterm `i` at `C`'s first `□`, the tower going on
at `i`); or stop at a source tower hole `(C', b')` (`C` against `C'` with `□ ↦ □`, `b` against
`b'`; height `κ' + n`); or, for `n ≥ 2`, stop at a rest matching `b` (height `n`). -/
def mTowC (tows tab : TabC) : Nat → STerm → STerm → STerm → Binding → Nat → List Binding
  | 0, _, _, _, _, _ => []
  | fu + 1, C, b, s, θ, n =>
    (match boxAt C s with
      | some i => (mTC tows tab fu (some i) C s θ).flatMap (fun θ₁ => mTowC tows tab fu C b i θ₁ (n + 1))
      | none => []) ++
    (match s with
      | .var h =>
        match towLook tab h with
        | some (C', b') =>
          (mTC tows tab fu (some (.var box)) C C' θ).flatMap (fun θ₁ => mTC tows tab fu none b b' θ₁)
        | none => []
      | _ => []) ++
    (if 2 ≤ n then mTC tows tab fu none b s θ else [])
end

/-- The patterns `ps` against the first arguments `ss`, left to right (`□` matches nothing). -/
def mArgsC (tows tab : TabC) (fu : Nat) : List STerm → List STerm → Binding → List Binding
  | [], _, θ => [θ]
  | p :: ps, s :: ss, θ => (mTC tows tab fu none p s θ).flatMap (mArgsC tows tab fu ps ss)
  | _ :: _, [], _ => []

/-- Every match of the state `(t, tab)` against the context template `T` in prefix form (as
`matchT`): the binding and the trailing arguments. -/
def matchTC (T : TemplateC) (tab : TabC) (t : STerm) : List (Binding × List STerm) :=
  match sspine T.core, sspine t with
  | (.S, ps), (.S, ss) =>
    let fu := 2 * (T.core.size + tabSize T.tows + t.size + tabSize tab) + 4
    ((mArgsC T.tows tab fu ps ss []).filter (fun θ => T.tows.all (fun e => (blook θ e.1).isSome))).map
      (fun θ => (θ, ss.drop ps.length))
  | _, _ => []

/-- Does the state match some context template? -/
def anyMatchC (Ts : List TemplateC) (tab : TabC) (t : STerm) : Bool :=
  Ts.any (fun T => !(matchTC T tab t).isEmpty)

/-! ## The checker -/

/-- The run of one state `(t, tab)` after `n` steps (as `runT`): close on a match (`n ≥ 1`); fail at
`n ≥ N`; split a tower hole `(h, C, b)` at the head (one budget unit; refused when the fresh index
`freshIdxC t tab` reaches `box`; the `κ = 2` branch `h := C[C[b]]` first, then `h := C[h']`);
otherwise one symbolic head step. -/
def runTC (Ts : List TemplateC) (N : Nat) : Nat → Nat → STerm → TabC → Nat → Option Nat
  | 0, _, _, _, _ => none
  | fu + 1, bud, t, tab, n =>
    if 1 ≤ n ∧ anyMatchC Ts tab t = true then some bud
    else if N ≤ n then none
    else match shead t with
      | .var h =>
        match towLook tab h, bud with
        | some (C, b), bud' + 1 =>
          if freshIdxC t tab < box then
            match runTC Ts N fu bud' (ssub h (plugC C (plugC C b)) t)
                (tabSub h (plugC C (plugC C b)) tab) n with
            | some bud'' =>
              runTC Ts N fu bud'' (ssub h (plugC C (.var (freshIdxC t tab))) t)
                ((freshIdxC t tab, C, b) :: tabSub h (plugC C (.var (freshIdxC t tab))) tab) n
            | none => none
          else none
        | _, _ => none
      | _ =>
        match sHeadStep? t with
        | some u => runTC Ts N fu bud u tab (n + 1)
        | none => none

/-- A well-formed context template: an `S`-headed core; every entry the first for its hole; the
core's holes, every base's holes and every key `< box`; `□` neither in the core nor in a base. -/
def wfTemplateC (T : TemplateC) : Bool :=
  decide (shead T.core = .S) && decide (T.core.maxVar ≤ box) && !occursBox T.core &&
    T.tows.all (fun e => decide (towLook T.tows e.1 = some e.2) && decide (e.1 < box) &&
      decide (e.2.2.maxVar ≤ box) && !occursBox e.2.2)

/-- **The context-template checker**: as `checkTemplates` (255 splits, fuel `N + 257`). -/
def checkTemplatesC (Ts : List TemplateC) (N : Nat) : Bool :=
  !Ts.isEmpty && decide (1 ≤ N) &&
    Ts.all (fun T => wfTemplateC T && (runTC Ts N (N + 257) 255 T.core T.tows 0).isSome)

/-! ## Smoke examples -/

/-- The Stage 437 countdown set (`countdownTs`, `N = 17`) under `toCtx` is accepted at the same
`N`. -/
example : checkTemplatesC (countdownTs.map toCtx) 17 = true := by decide

/-- … and rejected at `N − 1`. -/
example : checkTemplatesC (countdownTs.map toCtx) 16 = false := by decide

/-- A tower hole `1` over the context `S □ p` (`p = .var 2` a shape hole beside `□`). -/
def rfT : TemplateC := ⟨.app .S (.var 1), [(1, .app (.app .S (.var box)) (.var 2), .S)]⟩

/-- Review Focus 1: at a source tower hole over `S □ (□ x₅)`, the shape hole `p` would have to bind
`□ x₅`, which contains `□`: no match. -/
example : matchTC rfT [(3, .app (.app .S (.var box)) (.app (.var box) (.var 5)), .S)]
    (.app .S (.var 3)) = [] := by decide

/-- The control: over `S □ x₅` the source hole matches (`p ↦ x₅`). -/
example : (matchTC rfT [(3, .app (.app .S (.var box)) (.var 5), .S)] (.app .S (.var 3))).map (·.1) =
    [[(1, .var 3), (2, .var 5)]] := by decide

/-- A duplicating context `S □ □`: a tower hole over it. -/
def dupT : TemplateC := ⟨.app .S (.var 1), [(1, .app (.app .S (.var box)) (.var box), .S)]⟩

/-- `C[C[S]]` matches (both `□` of each layer meet the same inner term) … -/
example : (matchTC dupT [] (.app .S (plugC (.app (.app .S (.var box)) (.var box))
    (plugC (.app (.app .S (.var box)) (.var box)) .S)))).isEmpty = false := by decide

/-- … a layer whose two `□` positions differ does not. -/
example : matchTC dupT [] (.app .S (.app (.app .S (plugC (.app (.app .S (.var box)) (.var box)) .S))
    (.app .S .S))) = [] := by decide
