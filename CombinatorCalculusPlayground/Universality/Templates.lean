--! # Stage 437: head-cycle template certificates — a generic, decidable `NoHnf` rule
-- A template is a symbolic core `S p₁ … pₘ` over holes, with a side table `tows` of tower holes
-- `(h, f, b)`. Its instances are the terms `apps (subst ρ core) as` for COHERENT valuations `ρ`:
-- every tower hole is a tower `(app (subst ρ f))^[κ] (subst ρ b)` of height `κ ≥ 2`
-- (`Coherent`, `IsInstance`). The checker `checkTemplates Ts N` runs, for each template, a tree of
-- symbolic states (term, hole table): a head `S` with ≥ 3 arguments takes one symbolic head step;
-- a tower hole at the head is split once (`κ = 2`: `h := f (f b)`; `κ = κ' + 1`, `κ' ≥ 2`:
-- `h := f h'` with a fresh tower hole `h'` over the same `(f, b)`), the substitution applied
-- everywhere, including the other entries of the table; after ≥ 1 step a state that matches some
-- template (prefix form, `matchT`: every hole bound once per match) closes its branch. Every branch
-- must close within `N` steps, and at most 255 splits are allowed per template (the twin's
-- 256-branch cap). Soundness (`checkTemplates_sound`) is one application of `NoHnf.of_headCycle`
-- with `P` the instances of `Ts`: a fuel induction over the run (`runT_sound`) that, for a given
-- coherent valuation, follows the applicable branch of each split (`inst_split`: `cases κ`, never an
-- induction on a tower parameter) and ends in a match (`match_sound`). The Python twin is
-- `check_templates` / `match_template` of `probes/stage437_templates.py`.
import CombinatorCalculusPlayground.Universality.Symbolic
import CombinatorCalculusPlayground.Universality.HeadNorm

open Term

/-! ## Iteration (core Lean has no `Nat.iterate`; Mathlib's definition and notation) -/

/-- `op` iterated `n` times: `op^[n + 1] a = op^[n] (op a)` (Mathlib's `Nat.iterate`). -/
def Nat.iterate {α : Sort u} (op : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => Nat.iterate op n (op a)

@[inherit_doc] notation:max f "^[" n "]" => Nat.iterate f n

/-- The outermost layer of an iterate (Mathlib's `Function.iterate_succ_apply'`). -/
theorem Nat.iterate_succ' {α : Sort u} (op : α → α) (n : Nat) (a : α) :
    op^[n + 1] a = op (op^[n] a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (op a)

/-! ## The template language -/

/-- A hole table: entries `(h, f, b)` — the tower hole `h` with layer `f` and base `b`. -/
abbrev Tab := List (Nat × STerm × STerm)

/-- A template: a symbolic core (`S`-headed) and its tower table. Every hole not listed in `tows`
is a shape hole. -/
structure Template where
  core : STerm
  tows : List (Nat × STerm × STerm)
  deriving DecidableEq, Repr

/-- `ρ` is coherent with `T` when every tower hole is a tower of height `≥ 2` over its layer and base. -/
def Coherent (T : Template) (ρ : Nat → Term) : Prop :=
  ∀ h f b, (h, f, b) ∈ T.tows → ∃ k, 2 ≤ k ∧ ρ h = (fun u => app (subst ρ f) u)^[k] (subst ρ b)

/-- The instances of a template: a coherent filling of the core, applied to any trailing arguments. -/
def IsInstance (T : Template) (t : Term) : Prop :=
  ∃ ρ as, Coherent T ρ ∧ t = apps (subst ρ T.core) as

/-! ## Lookups, sizes, substitution of one hole -/

/-- The first entry of the table for the hole `h`. -/
def towLook : Tab → Nat → Option (STerm × STerm)
  | [], _ => none
  | (k, f, b) :: tab, h => if k = h then some (f, b) else towLook tab h

/-- A binding of template holes to source subterms (first entry wins; holes are bound once). -/
abbrev Binding := List (Nat × STerm)

/-- The binding of the template hole `p`, if any. -/
def blook : Binding → Nat → Option STerm
  | [], _ => none
  | (k, s) :: θ, p => if k = p then some s else blook θ p

/-- The number of nodes of a symbolic term. -/
def STerm.size : STerm → Nat
  | .S => 1
  | .var _ => 1
  | .app f x => f.size + x.size + 1

/-- The size of a table (one node per entry plus its layer and base). -/
def tabSize (tab : Tab) : Nat := tab.foldr (fun e acc => e.2.1.size + e.2.2.size + 1 + acc) 0

/-- The head of the spine. -/
def shead : STerm → STerm
  | .app f _ => shead f
  | t => t

/-- Replace the hole `h` by `r` everywhere. -/
def ssub (h : Nat) (r : STerm) : STerm → STerm
  | .S => .S
  | .var m => if m = h then r else .var m
  | .app f x => .app (ssub h r f) (ssub h r x)

/-- The table without the entries of `h`, with `h := r` substituted in the other layers and bases. -/
def tabSub (h : Nat) (r : STerm) (tab : Tab) : Tab :=
  (tab.filter (fun e => e.1 != h)).map (fun e => (e.1, ssub h r e.2.1, ssub h r e.2.2))

/-- A hole index above every hole of the term and of the table (keys, layers, bases). -/
def freshIdx (t : STerm) (tab : Tab) : Nat :=
  tab.foldr (fun e acc => max (max (e.1 + 1) (max e.2.1.maxVar e.2.2.maxVar)) acc) t.maxVar

/-! ## The matcher (prefix form; every hole bound once per match; all matches enumerated) -/

/-- Bind the tower hole `p` to the source subterm `s` after its tower matched (if the tower's own
layers bound `p` already — a cyclic table — the binding must agree). -/
def bindTow (p : Nat) (s : STerm) (θ : Binding) : Option Binding :=
  match blook θ p with
  | some s' => if s' = s then some θ else none
  | none => some ((p, s) :: θ)

mutual
/-- All extensions of `θ` under which the template pattern `p` matches the source `s` (with the
source hole table `tab`): `S` matches `S`; a bound hole needs its binding (syntactic equality); an
unbound shape hole binds; an unbound tower hole matches as a tower (`mTow`) and then binds to the
whole source subterm; `app` structurally. The fuel bounds the recursion depth. -/
def mT (tows tab : Tab) : Nat → STerm → STerm → Binding → List Binding
  | 0, _, _, _ => []
  | _ + 1, .S, s, θ => if s = .S then [θ] else []
  | fu + 1, .var p, s, θ =>
    match blook θ p with
    | some s' => if s' = s then [θ] else []
    | none =>
      match towLook tows p with
      | none => [(p, s) :: θ]
      | some (f, b) => (mTow tows tab fu f b s θ 0).filterMap (bindTow p s)
  | fu + 1, .app p q, .app s u, θ => (mT tows tab fu p s θ).flatMap (fun θ₁ => mT tows tab fu q u θ₁)
  | _ + 1, .app _ _, _, _ => []

/-- The tower `f^[κ] b` against the source `s`, `n` layers already peeled: peel one more layer
matching `f`; or stop at a source tower hole over the same `(f, b)` (height `κ' + n`); or, for
`n ≥ 2`, stop at a rest matching `b` (height `n`). -/
def mTow (tows tab : Tab) : Nat → STerm → STerm → STerm → Binding → Nat → List Binding
  | 0, _, _, _, _, _ => []
  | fu + 1, f, b, s, θ, n =>
    (match s with
      | .app s₁ s₂ => (mT tows tab fu f s₁ θ).flatMap (fun θ₁ => mTow tows tab fu f b s₂ θ₁ (n + 1))
      | .var h =>
        match towLook tab h with
        | some (fh, bh) => (mT tows tab fu f fh θ).flatMap (fun θ₁ => mT tows tab fu b bh θ₁)
        | none => []
      | .S => []) ++
    (if 2 ≤ n then mT tows tab fu b s θ else [])
end

/-- The patterns `ps` against the first arguments `ss`, left to right. -/
def mArgs (tows tab : Tab) (fu : Nat) : List STerm → List STerm → Binding → List Binding
  | [], _, θ => [θ]
  | p :: ps, s :: ss, θ => (mT tows tab fu p s θ).flatMap (mArgs tows tab fu ps ss)
  | _ :: _, [], _ => []

/-- Every match of the state `(t, tab)` against the template `T` in prefix form: the spine
`S s₁ … s_M` against the core `S p₁ … pₘ` (`M ≥ m`), each `pᵢ` against `sᵢ`, every tower hole of
`T` bound; the result is the binding and the trailing arguments `s_{m+1} … s_M`. -/
def matchT (T : Template) (tab : Tab) (t : STerm) : List (Binding × List STerm) :=
  match sspine T.core, sspine t with
  | (.S, ps), (.S, ss) =>
    let fu := 2 * (T.core.size + tabSize T.tows + t.size + tabSize tab) + 4
    ((mArgs T.tows tab fu ps ss []).filter (fun θ => T.tows.all (fun e => (blook θ e.1).isSome))).map
      (fun θ => (θ, ss.drop ps.length))
  | _, _ => []

/-- Does the state match some template? -/
def anyMatch (Ts : List Template) (tab : Tab) (t : STerm) : Bool :=
  Ts.any (fun T => !(matchT T tab t).isEmpty)

/-! ## The checker -/

/-- The run of one state `(t, tab)` that has taken `n` steps, with fuel `fu` and split budget
`bud`; `some bud'` (the budget left) when every branch closes. A state closes when `n ≥ 1` and it
matches a template; otherwise it fails at `n ≥ N`; a tower hole at the head is split (one budget
unit; the `κ = 2` branch first, then `κ = κ' + 1` with the fresh hole `freshIdx t tab`); otherwise
one symbolic head step (none: a shape hole at the head, or `S` with < 3 arguments, fails). -/
def runT (Ts : List Template) (N : Nat) : Nat → Nat → STerm → Tab → Nat → Option Nat
  | 0, _, _, _, _ => none
  | fu + 1, bud, t, tab, n =>
    if 1 ≤ n ∧ anyMatch Ts tab t = true then some bud
    else if N ≤ n then none
    else match shead t with
      | .var h =>
        match towLook tab h, bud with
        | some (f, b), bud' + 1 =>
          match runT Ts N fu bud' (ssub h (.app f (.app f b)) t) (tabSub h (.app f (.app f b)) tab) n with
          | some bud'' =>
            runT Ts N fu bud'' (ssub h (.app f (.var (freshIdx t tab))) t)
              ((freshIdx t tab, f, b) :: tabSub h (.app f (.var (freshIdx t tab))) tab) n
          | none => none
        | _, _ => none
      | _ =>
        match sHeadStep? t with
        | some u => runT Ts N fu bud u tab (n + 1)
        | none => none

/-- A well-formed template: an `S`-headed core and a table whose every entry is the first entry
of its hole (no hole listed twice with different towers). -/
def wfTemplate (T : Template) : Bool :=
  decide (shead T.core = .S) && T.tows.all (fun e => decide (towLook T.tows e.1 = some e.2))

/-- **The template checker**: a non-empty set of well-formed templates each of whose runs closes
within `N ≥ 1` steps per branch and 255 splits (fuel `N + 257` bounds the run's depth). -/
def checkTemplates (Ts : List Template) (N : Nat) : Bool :=
  !Ts.isEmpty && decide (1 ≤ N) &&
    Ts.all (fun T => wfTemplate T && (runT Ts N (N + 257) 255 T.core T.tows 0).isSome)

/-! ## Smoke examples (the twin's committed literals, `probes/test_stage437_templates.py`) -/

/-- The layer `S S (S (S S) (S S)) S` of the c-countdown family (survey §3, `COUNTDOWN`). -/
def cdF : STerm := .app (.app (.app .S .S) (.app (.app .S (.app .S .S)) (.app .S .S))) .S

/-- The base of the c-countdown family's towers. -/
def cdB : STerm :=
  .app (.app .S (.app (.app (.app .S .S) (.app (.app .S (.app .S .S)) (.app .S .S))) .S))
    (.app (.app .S (.app (.app .S .S) .S)) (.app (.app (.app .S .S) (.app (.app .S (.app .S .S)) (.app .S .S))) .S))

/-- The minimised witness templates of `S S S (S S) (S S) S v1 v5` (`T.witness`, `N = 17`). -/
def countdownTs : List Template :=
  [⟨.app (.app cdF cdB) (.var 0), [(0, cdF, cdB)]⟩,
   ⟨.app (.app (.app .S (.var 0)) (.app (.app (.app (.app .S (.app .S .S)) (.app .S .S)) .S) (.var 1))) (.var 2),
      [(0, cdF, cdB), (1, cdF, cdB), (2, cdF, cdB)]⟩,
   ⟨.app (.app (.app .S (.var 0)) (.app (.app (.app (.app .S (.app .S .S)) (.app .S .S)) .S) (.var 1)))
      (.app (.app (.app .S (.app (.app .S .S) .S)) cdF) (.var 2)),
      [(0, cdF, cdB), (1, cdF, cdB), (2, cdF, cdB)]⟩]

/-- The c-countdown family is accepted with its minimised bound `N = 17`. -/
example : checkTemplates countdownTs 17 = true := by decide

/-- `N − 1` is rejected (`N` is the minimised bound). -/
example : checkTemplates countdownTs 16 = false := by decide

/-- A template dropped is rejected. -/
example : checkTemplates countdownTs.dropLast 17 = false := by decide

/-- `S x₀ t₂` with `t₂ = (S t₃)^[κ] S`, `t₃ = S^[κ'] S`: every layer of `t₂` carries the SAME `t₃`. -/
def strictT : Template := ⟨.app (.app .S (.var 0)) (.var 2), [(2, .app .S (.var 3), .S), (3, .S, .S)]⟩

/-- The concrete tower `f^[k] b`. -/
def stower (f b : STerm) : Nat → STerm
  | 0 => b
  | k + 1 => .app f (stower f b k)

/-- Layers carrying one inner tower match (with trailing argument `v₉`). -/
example : (matchT strictT [] (.app (.app (.app .S (.var 10))
    (stower (.app .S (stower .S .S 2)) .S 3)) (.var 19))).map (·.2) = [[.var 19]] := by decide

/-- The strict-binding mutant: layers carrying inner towers of heights 2 and 3 do not match. -/
example : matchT strictT [] (.app (.app (.app .S (.var 10))
    (.app (.app .S (stower .S .S 2)) (stower (.app .S (stower .S .S 3)) .S 2))) (.var 19)) = [] := by decide

/-- A repeated tower hole must match the same source subterm. -/
def repT : Template := ⟨.app (.app .S (.var 1)) (.var 1), [(1, .S, .S)]⟩

example : (matchT repT [] (.app (.app .S (stower .S .S 2)) (stower .S .S 2))).isEmpty = false := by decide
example : matchT repT [] (.app (.app .S (stower .S .S 2)) (stower .S .S 3)) = [] := by decide

/-- A source tower hole counts as its own subterm: equal source holes match, different ones do not. -/
example : (matchT repT [(7, .S, .S), (8, .S, .S)] (.app (.app .S (.var 7)) (.var 7))).isEmpty = false := by
  decide
example : matchT repT [(7, .S, .S), (8, .S, .S)] (.app (.app .S (.var 7)) (.var 8)) = [] := by decide
