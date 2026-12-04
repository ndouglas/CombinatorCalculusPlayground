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
core's holes, every base's holes and every key `< box`; `□` neither in the core nor in a base.
A context's own hole indices are NOT bounded: a context naming a hole above `box` is accepted here,
but `freshIdxC` (which reads every context) is then `> box`, so every split of the run is refused by
the `freshIdxC t tab < box` guard (sound, incomplete). -/
def wfTemplateC (T : TemplateC) : Bool :=
  decide (shead T.core = .S) && decide (T.core.maxVar ≤ box) && !occursBox T.core &&
    T.tows.all (fun e => decide (towLook T.tows e.1 = some e.2) && decide (e.1 < box) &&
      decide (e.2.2.maxVar ≤ box) && !occursBox e.2.2)

/-- **The context-template checker**: as `checkTemplates` (255 splits, fuel `N + 257`). -/
def checkTemplatesC (Ts : List TemplateC) (N : Nat) : Bool :=
  !Ts.isEmpty && decide (1 ≤ N) &&
    Ts.all (fun T => wfTemplateC T && (runTC Ts N (N + 257) 255 T.core T.tows 0).isSome)

/-! ## Soundness -/

/-! ### Valuation updates, the plug, `□`-freedom, fresh indices -/

theorem upd_self (σ : Nat → Term) (x : Nat) (v : Term) : upd σ x v x = v := if_pos rfl

theorem upd_ne {σ : Nat → Term} {x m : Nat} (v : Term) (h : m ≠ x) : upd σ x v m = σ m := if_neg h

theorem upd_upd_self (σ : Nat → Term) (x : Nat) (u v : Term) : upd (upd σ x u) x v = upd σ x v := by
  funext m
  simp only [upd]
  split <;> rfl

/-- **The plug lemma**: the instance of a plugged context is the instance of the context with `□`
valued at the instance of the plug (unconditional). -/
theorem subst_plug (σ : Nat → Term) (C u : STerm) :
    subst σ (plugC C u) = subst (upd σ box (subst σ u)) C := by
  induction C with
  | S => rfl
  | var m =>
    by_cases hm : m = box
    · subst hm; simp only [plugC, ssub, if_true, subst, upd_self]
    · simp only [plugC, ssub, hm, if_false, subst]; exact (upd_ne _ hm).symm
  | app f x ihf ihx =>
    simp only [plugC] at ihf ihx
    simp only [plugC, ssub, subst, ihf, ihx]

theorem occursBox_var {x : Nat} (hx : x ≠ box) : occursBox (.var x) = false := by
  simp [occursBox, hx]

theorem ne_box_of_occursBox {x : Nat} (h : occursBox (.var x) = false) : x ≠ box := by
  intro hx; subst hx; exact absurd h (by decide)

/-- A `□`-free term does not see the value of `□`. -/
theorem subst_noBox {σ : Nat → Term} {u : Term} {t : STerm} (ht : occursBox t = false) :
    subst (upd σ box u) t = subst σ t := by
  induction t with
  | S => rfl
  | var n => exact upd_ne u (ne_box_of_occursBox ht)
  | app f x ihf ihx =>
    simp only [occursBox, Bool.or_eq_false_iff] at ht
    simp only [subst, ihf ht.1, ihx ht.2]

/-- Plugging a `□`-free term leaves no `□`. -/
theorem occursBox_plug {C r : STerm} (hr : occursBox r = false) : occursBox (plugC C r) = false := by
  induction C with
  | S => rfl
  | var m =>
    by_cases hm : m = box
    · simp only [plugC, ssub, hm, if_true]; exact hr
    · simp only [plugC, ssub, hm, if_false]; exact occursBox_var hm
  | app f x ihf ihx =>
    simp only [plugC] at ihf ihx
    simp only [plugC, ssub, occursBox, ihf, ihx, Bool.or_false]

theorem occursBox_ssub {h : Nat} {r t : STerm} (hr : occursBox r = false) (ht : occursBox t = false) :
    occursBox (ssub h r t) = false := by
  induction t with
  | S => rfl
  | var m => simp only [ssub]; split <;> assumption
  | app f x ihf ihx =>
    simp only [occursBox, Bool.or_eq_false_iff] at ht
    simp only [ssub, occursBox, ihf ht.1, ihx ht.2, Bool.or_false]

/-- Two valuations agreeing at `□` and below `t.maxVarNB` give the same instance. -/
theorem subst_eq_of_agreeNB {t : STerm} {σ τ : Nat → Term} (hb : σ box = τ box)
    (h : ∀ n, n ≠ box → n < t.maxVarNB → σ n = τ n) : subst σ t = subst τ t := by
  induction t with
  | S => rfl
  | var n =>
    by_cases hn : n = box
    · subst hn; exact hb
    · exact h n hn (by simp [STerm.maxVarNB, hn])
  | app f x ihf ihx =>
    simp only [subst]
    rw [ihf (fun n hn h' => h n hn (by
        simp only [STerm.maxVarNB]; have := Nat.le_max_left f.maxVarNB x.maxVarNB; omega)),
      ihx (fun n hn h' => h n hn (by
        simp only [STerm.maxVarNB]; have := Nat.le_max_right f.maxVarNB x.maxVarNB; omega))]

theorem subst_upd_NB {σ : Nat → Term} {x : Nat} {v : Term} {y : STerm} (hx : x ≠ box)
    (hy : y.maxVarNB ≤ x) : subst (upd σ x v) y = subst σ y :=
  subst_eq_of_agreeNB (upd_ne v (fun h => hx h.symm)) fun n _ hn => upd_ne v (by omega)

theorem subst_upd_upd_NB {σ : Nat → Term} {x : Nat} {v u : Term} {C : STerm}
    (hC : C.maxVarNB ≤ x) : subst (upd (upd σ x v) box u) C = subst (upd σ box u) C :=
  subst_eq_of_agreeNB (by rw [upd_self, upd_self]) fun n hnb hn => by
    rw [upd_ne u hnb, upd_ne u hnb, upd_ne v (by omega)]

/-- `freshIdxNB t tab` lies above every hole but `□` of `t` and of the table (as `freshIdx_spec`). -/
theorem freshIdxNB_spec (t : STerm) (tab : TabC) :
    t.maxVarNB ≤ freshIdxNB t tab ∧ ∀ e ∈ tab,
      e.1 < freshIdxNB t tab ∧ e.2.1.maxVarNB ≤ freshIdxNB t tab ∧ e.2.2.maxVarNB ≤ freshIdxNB t tab := by
  induction tab with
  | nil => exact ⟨Nat.le_refl _, fun e he => by simp at he⟩
  | cons e tab ih =>
    have hc : freshIdxNB t (e :: tab) =
        max (max (e.1 + 1) (max e.2.1.maxVarNB e.2.2.maxVarNB)) (freshIdxNB t tab) := rfl
    obtain ⟨ih₁, ih₂⟩ := ih
    have hR := Nat.le_max_right (max (e.1 + 1) (max e.2.1.maxVarNB e.2.2.maxVarNB)) (freshIdxNB t tab)
    have hL := Nat.le_max_left (max (e.1 + 1) (max e.2.1.maxVarNB e.2.2.maxVarNB)) (freshIdxNB t tab)
    refine ⟨hc ▸ Nat.le_trans ih₁ hR, fun e' he' => ?_⟩
    rw [hc]
    rcases List.mem_cons.mp he' with rfl | he'
    · have h₁ := Nat.le_max_left (e'.1 + 1) (max e'.2.1.maxVarNB e'.2.2.maxVarNB)
      have h₂ := Nat.le_max_right (e'.1 + 1) (max e'.2.1.maxVarNB e'.2.2.maxVarNB)
      exact ⟨Nat.le_trans h₁ hL, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans h₂ hL),
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans h₂ hL)⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ih₂ e' he'
      exact ⟨Nat.lt_of_lt_of_le h₁ hR, Nat.le_trans h₂ hR, Nat.le_trans h₃ hR⟩

theorem freshIdxC_spec (t : STerm) (tab : TabC) :
    t.maxVarNB ≤ freshIdxC t tab ∧ ∀ e ∈ tab,
      e.1 < freshIdxC t tab ∧ e.2.1.maxVarNB ≤ freshIdxC t tab ∧ e.2.2.maxVarNB ≤ freshIdxC t tab := by
  obtain ⟨h₁, h₂⟩ := freshIdxNB_spec t tab
  have hm : freshIdxNB t tab ≤ freshIdxC t tab := Nat.le_max_right 1 _
  refine ⟨Nat.le_trans h₁ hm, fun e he => ?_⟩
  obtain ⟨a, b, c⟩ := h₂ e he
  exact ⟨Nat.lt_of_lt_of_le a hm, Nat.le_trans b hm, Nat.le_trans c hm⟩

/-! ### Coherent tables and the matcher -/

/-- A state's hole table is coherent with `σ`: every entry is a context tower of height `≥ 2`
under `σ`, its key is not `□` and its base is `□`-free. -/
def TabCohC (tab : TabC) (σ : Nat → Term) : Prop :=
  ∀ h C b, (h, C, b) ∈ tab → h ≠ box ∧ occursBox b = false ∧
    ∃ k, 2 ≤ k ∧ σ h = (fun u => subst (upd σ box u) C)^[k] (subst σ b)

/-- Coherence does not depend on the value of `□`. -/
theorem TabCohC.updBox {tab : TabC} {σ : Nat → Term} (hσ : TabCohC tab σ) (u : Term) :
    TabCohC tab (upd σ box u) := by
  intro h C b hm
  obtain ⟨hh, hb, k, hk, hkv⟩ := hσ h C b hm
  refine ⟨hh, hb, k, hk, ?_⟩
  rw [upd_ne u hh, subst_noBox hb, hkv]
  simp only [upd_upd_self]

/-- Every binding is `□`-free. -/
def BFree (θ : Binding) : Prop := ∀ p s, blook θ p = some s → occursBox s = false

theorem BFree.nil : BFree [] := fun _ _ h => by simp [blook] at h

theorem BFree.cons {θ : Binding} {p : Nat} {s : STerm} (hθ : BFree θ) (hs : occursBox s = false) :
    BFree ((p, s) :: θ) := by
  intro q s' hq
  by_cases hpq : p = q
  · subst hpq
    simp only [blook, if_true, Option.some.injEq] at hq
    subst hq; exact hs
  · simp only [blook, hpq, if_false] at hq
    exact hθ q s' hq

/-- A `□`-free binding reads the same values whatever `□` is worth. -/
theorem bval_updBox {σ : Nat → Term} {Θ : Binding} (hΘ : BFree Θ) (u : Term) :
    bval (upd σ box u) Θ = bval σ Θ := by
  funext p
  cases hs : blook Θ p with
  | none => simp only [bval, hs]
  | some s => simp only [bval, hs]; exact subst_noBox (hΘ p s hs)

/-- The valuation of a pattern matched with `□` standing for `bx`. -/
def vb (σ : Nat → Term) (Θ : Binding) : Option STerm → Nat → Term
  | some i => upd (bval σ Θ) box (subst σ i)
  | none => bval σ Θ

theorem vb_ne {σ : Nat → Term} {Θ : Binding} {bx : Option STerm} {p : Nat} (hp : p ≠ box) :
    vb σ Θ bx p = bval σ Θ p := by
  cases bx with
  | none => rfl
  | some i => exact upd_ne _ hp

/-- A context tower `C^[k] b` (`2 ≤ k`) under the binding `Θ` with the source subterm `s` as its
value. -/
def TowPC (σ : Nat → Term) (Θ : Binding) (s C b : STerm) : Prop :=
  ∃ k, 2 ≤ k ∧ subst σ s = (fun u => subst (upd (bval σ Θ) box u) C)^[k] (subst (bval σ Θ) b)

/-- Every tower hole bound in `θ` is a genuine context tower under the final binding `Θ`. -/
def BSoundC (tows : TabC) (σ : Nat → Term) (Θ θ : Binding) : Prop :=
  ∀ p s C b, blook θ p = some s → towLook tows p = some (C, b) → TowPC σ Θ s C b

theorem BSoundC.nil (tows : TabC) (σ : Nat → Term) (Θ : Binding) : BSoundC tows σ Θ [] := by
  intro p s C b h; simp [blook] at h

theorem BSoundC.cons {tows : TabC} {σ : Nat → Term} {Θ θ : Binding} {p : Nat} {s : STerm}
    (hθ : BSoundC tows σ Θ θ) (hp : ∀ C b, towLook tows p = some (C, b) → TowPC σ Θ s C b) :
    BSoundC tows σ Θ ((p, s) :: θ) := by
  intro q s' C b hq ht
  by_cases hpq : p = q
  · subst hpq
    simp only [blook, if_true, Option.some.injEq] at hq
    subst hq; exact hp C b ht
  · simp only [blook, hpq, if_false] at hq
    exact hθ q s' C b hq ht

/-- **The context matcher is sound** (both mutual halves, by induction on the fuel): a match
extends the binding and keeps it `□`-free, and for every coherent `σ` and every `□`-free final
binding `Θ` extending it, the pattern's instance (`□` valued at `bx`) is the source's instance
and every tower hole bound on the way is a genuine context tower; a tower match with `n` layers
peeled gives a tower of height `k` with `2 ≤ n + k`. The source-hole case uses the statement at
every `upd σ box u` (coherence and `□`-free bindings do not see `□`). -/
theorem m_soundC {tows tab : TabC} : ∀ fu : Nat,
    (∀ bx p s θ θ', θ' ∈ mTC tows tab fu bx p s θ → BExt θ θ' ∧ (BFree θ → BFree θ') ∧
      ∀ σ, TabCohC tab σ → ∀ Θ, BExt θ' Θ → BFree Θ →
        subst (vb σ Θ bx) p = subst σ s ∧ (BSoundC tows σ Θ θ → BSoundC tows σ Θ θ')) ∧
    (∀ C b s θ n θ', θ' ∈ mTowC tows tab fu C b s θ n → BExt θ θ' ∧ (BFree θ → BFree θ') ∧
      ∀ σ, TabCohC tab σ → ∀ Θ, BExt θ' Θ → BFree Θ →
        (∃ k, 2 ≤ n + k ∧
          subst σ s = (fun u => subst (upd (bval σ Θ) box u) C)^[k] (subst (bval σ Θ) b)) ∧
        (BSoundC tows σ Θ θ → BSoundC tows σ Θ θ')) := by
  intro fu
  induction fu with
  | zero =>
    refine ⟨fun bx p s θ θ' hm => ?_, fun C b s θ n θ' hm => ?_⟩
    · simp [mTC] at hm
    · simp [mTowC] at hm
  | succ fu ih =>
    obtain ⟨ihA, ihB⟩ := ih
    refine ⟨fun bx p s θ θ' hm => ?_, fun C b s θ n θ' hm => ?_⟩
    · cases p with
      | S =>
        simp only [mTC] at hm
        split at hm
        · rename_i hs
          simp only [List.mem_singleton] at hm
          subst hm hs
          exact ⟨BExt.refl _, id, fun σ _ Θ _ _ => ⟨rfl, id⟩⟩
        · simp at hm
      | var p =>
        simp only [mTC] at hm
        split at hm
        · -- `□`: the source must be `bx`
          rename_i hp
          subst hp
          cases bx with
          | none => simp at hm
          | some i =>
            simp only at hm
            split at hm
            · rename_i hs
              simp only [List.mem_singleton] at hm
              subst hm hs
              exact ⟨BExt.refl _, id, fun σ _ Θ _ _ => ⟨by simp only [subst, vb, upd_self], id⟩⟩
            · simp at hm
        · rename_i hpb
          split at hm
          · rename_i s' hb
            split at hm
            · rename_i hs
              simp only [List.mem_singleton] at hm
              subst hm hs
              exact ⟨BExt.refl _, id, fun σ _ Θ hΘ _ =>
                ⟨by simp only [subst]; rw [vb_ne hpb]; exact bval_of_blook (hΘ p _ hb), id⟩⟩
            · simp at hm
          · rename_i hb
            split at hm
            · rename_i ht
              split at hm
              · simp at hm
              · rename_i hsb
                simp only [List.mem_singleton] at hm
                subst hm
                refine ⟨BExt.cons s hb, fun hθ => BFree.cons hθ (by simpa using hsb), fun σ _ Θ hΘ _ =>
                  ⟨by simp only [subst]; rw [vb_ne hpb]; exact bval_of_blook (hΘ p s (blook_cons_self p s θ)),
                    ?_⟩⟩
                intro hθ
                exact BSoundC.cons hθ (fun C b h => by rw [ht] at h; cases h)
            · rename_i C b ht
              simp only [List.mem_filterMap] at hm
              obtain ⟨θ₁, hm₁, hbind⟩ := hm
              obtain ⟨hext₁, hfree₁, hΘ₁⟩ := ihB C b s θ 0 θ₁ hm₁
              simp only [bindTowC] at hbind
              split at hbind
              · cases hbind
              · rename_i hsb
                simp only [bindTow] at hbind
                split at hbind
                · rename_i s' hb₁
                  split at hbind
                  · rename_i hs
                    simp only [Option.some.injEq] at hbind
                    subst hbind hs
                    refine ⟨hext₁, hfree₁, fun σ hσ Θ hΘ hΘf =>
                      ⟨by simp only [subst]; rw [vb_ne hpb]; exact bval_of_blook (hΘ p _ hb₁),
                        (hΘ₁ σ hσ Θ hΘ hΘf).2⟩⟩
                  · cases hbind
                · rename_i hb₁
                  simp only [Option.some.injEq] at hbind
                  subst hbind
                  have hext' : BExt θ₁ ((p, s) :: θ₁) := BExt.cons s hb₁
                  refine ⟨hext₁.trans hext', fun hθ => BFree.cons (hfree₁ hθ) (by simpa using hsb),
                    fun σ hσ Θ hΘ hΘf => ⟨by
                      simp only [subst]; rw [vb_ne hpb]
                      exact bval_of_blook (hΘ p s (blook_cons_self p s θ₁)), ?_⟩⟩
                  intro hθ
                  obtain ⟨⟨k, hk, hkv⟩, hs₁⟩ := hΘ₁ σ hσ Θ (hext'.trans hΘ) hΘf
                  refine BSoundC.cons (hs₁ hθ) (fun C' b' h => ?_)
                  rw [ht] at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨k, by omega, hkv⟩
      | app p q =>
        cases s with
        | app s u =>
          simp only [mTC, List.mem_flatMap] at hm
          obtain ⟨θ₁, hm₁, hm₂⟩ := hm
          obtain ⟨hext₁, hf₁, hΘ₁⟩ := ihA bx p s θ θ₁ hm₁
          obtain ⟨hext₂, hf₂, hΘ₂⟩ := ihA bx q u θ₁ θ' hm₂
          refine ⟨hext₁.trans hext₂, fun h => hf₂ (hf₁ h), fun σ hσ Θ hΘ hΘf => ?_⟩
          obtain ⟨hp, hsp⟩ := hΘ₁ σ hσ Θ (hext₂.trans hΘ) hΘf
          obtain ⟨hq, hsq⟩ := hΘ₂ σ hσ Θ hΘ hΘf
          exact ⟨by simp only [subst, hp, hq], fun h => hsq (hsp h)⟩
        | S => simp [mTC] at hm
        | var _ => simp [mTC] at hm
    · simp only [mTowC, List.mem_append] at hm
      rcases hm with (hm | hm) | hm
      · -- peel one layer: `C` against `s` with `□ ↦ i`, the tower going on at `i`
        split at hm
        · rename_i i hi
          simp only [List.mem_flatMap] at hm
          obtain ⟨θ₁, hm₁, hm₂⟩ := hm
          obtain ⟨hext₁, hf₁, hΘ₁⟩ := ihA (some i) C s θ θ₁ hm₁
          obtain ⟨hext₂, hf₂, hΘ₂⟩ := ihB C b i θ₁ (n + 1) θ' hm₂
          refine ⟨hext₁.trans hext₂, fun h => hf₂ (hf₁ h), fun σ hσ Θ hΘ hΘf => ?_⟩
          obtain ⟨hC, hsC⟩ := hΘ₁ σ hσ Θ (hext₂.trans hΘ) hΘf
          obtain ⟨⟨k, hk, hkv⟩, hsk⟩ := hΘ₂ σ hσ Θ hΘ hΘf
          refine ⟨⟨k + 1, by omega, ?_⟩, fun h => hsk (hsC h)⟩
          rw [Nat.iterate_succ', ← hkv]
          exact hC.symm
        · simp at hm
      · -- a source tower hole `(C', b')`: `C` against `C'` with `□ ↦ □`, `b` against `b'`
        cases s with
        | var h =>
          simp only at hm
          split at hm
          · rename_i C' b' hl
            simp only [List.mem_flatMap] at hm
            obtain ⟨θ₁, hm₁, hm₂⟩ := hm
            obtain ⟨hext₁, hf₁, hΘ₁⟩ := ihA (some (.var box)) C C' θ θ₁ hm₁
            obtain ⟨hext₂, hf₂, hΘ₂⟩ := ihA none b b' θ₁ θ' hm₂
            refine ⟨hext₁.trans hext₂, fun h => hf₂ (hf₁ h), fun σ hσ Θ hΘ hΘf => ?_⟩
            obtain ⟨-, hsC⟩ := hΘ₁ σ hσ Θ (hext₂.trans hΘ) hΘf
            obtain ⟨hb, hsb⟩ := hΘ₂ σ hσ Θ hΘ hΘf
            simp only [vb] at hb
            obtain ⟨-, -, κ, hκ, hκv⟩ := hσ h C' b' (towLook_mem hl)
            have hF : (fun u => subst (upd σ box u) C') =
                (fun u => subst (upd (bval σ Θ) box u) C) := by
              funext u
              have := (hΘ₁ (upd σ box u) (hσ.updBox u) Θ (hext₂.trans hΘ) hΘf).1
              simp only [vb, subst, upd_self, bval_updBox hΘf] at this
              exact this.symm
            refine ⟨⟨κ, by omega, ?_⟩, fun h => hsb (hsC h)⟩
            simp only [subst]
            rw [hκv, hF, hb]
          · simp at hm
        | app _ _ => simp at hm
        | S => simp at hm
      · -- the base, after `n ≥ 2` layers
        split at hm
        · rename_i hn
          obtain ⟨hext, hf, hΘ'⟩ := ihA none b s θ θ' hm
          refine ⟨hext, hf, fun σ hσ Θ hΘ hΘf => ?_⟩
          obtain ⟨hb, hsb⟩ := hΘ' σ hσ Θ hΘ hΘf
          exact ⟨⟨0, by omega, hb.symm⟩, hsb⟩
        · simp at hm

/-- The argument matcher is sound: the patterns are instantiated to the first arguments. -/
theorem mArgs_soundC {tows tab : TabC} (fu : Nat) :
    ∀ (ps ss : List STerm) (θ θ' : Binding), θ' ∈ mArgsC tows tab fu ps ss θ →
      ps.length ≤ ss.length ∧ BExt θ θ' ∧ (BFree θ → BFree θ') ∧
      ∀ σ, TabCohC tab σ → ∀ Θ, BExt θ' Θ → BFree Θ →
        ps.map (subst (bval σ Θ)) = (ss.take ps.length).map (subst σ) ∧
        (BSoundC tows σ Θ θ → BSoundC tows σ Θ θ') := by
  intro ps
  induction ps with
  | nil =>
    intro ss θ θ' hm
    simp only [mArgsC, List.mem_singleton] at hm
    subst hm
    exact ⟨Nat.zero_le _, BExt.refl _, id, fun σ _ Θ _ _ => ⟨by simp, id⟩⟩
  | cons p ps ih =>
    intro ss θ θ' hm
    cases ss with
    | nil => simp [mArgsC] at hm
    | cons s ss =>
      simp only [mArgsC, List.mem_flatMap] at hm
      obtain ⟨θ₁, hm₁, hm₂⟩ := hm
      obtain ⟨hext₁, hf₁, hΘ₁⟩ := ((m_soundC fu).1) none p s θ θ₁ hm₁
      obtain ⟨hlen, hext₂, hf₂, hΘ₂⟩ := ih ss θ₁ θ' hm₂
      refine ⟨by simp only [List.length_cons]; omega, hext₁.trans hext₂, fun h => hf₂ (hf₁ h),
        fun σ hσ Θ hΘ hΘf => ?_⟩
      obtain ⟨hp, hsp⟩ := hΘ₁ σ hσ Θ (hext₂.trans hΘ) hΘf
      obtain ⟨hps, hsps⟩ := hΘ₂ σ hσ Θ hΘ hΘf
      simp only [vb] at hp
      refine ⟨?_, fun h => hsps (hsp h)⟩
      simp only [List.map_cons, List.length_cons, List.take_succ_cons, hp, hps]

/-- What `wfTemplateC` says of a table entry. -/
theorem wfTemplateC_tows {T : TemplateC} (hwf : wfTemplateC T = true) {h : Nat} {C b : STerm}
    (hmem : (h, C, b) ∈ T.tows) : towLook T.tows h = some (C, b) ∧ h < box ∧ occursBox b = false := by
  simp only [wfTemplateC, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hwf
  obtain ⟨⟨⟨h₁, h₂⟩, -⟩, h₄⟩ := hwf.2 (h, C, b) hmem
  exact ⟨h₁, h₂, h₄⟩

/-- A coherent valuation of a well-formed template makes its own table coherent. -/
theorem TabCohC.of_coherent {T : TemplateC} {ρ : Nat → Term} (hwf : wfTemplateC T = true)
    (hc : CoherentC T ρ) : TabCohC T.tows ρ := fun h C b hmem =>
  have ⟨_, hb, hz⟩ := wfTemplateC_tows hwf hmem
  ⟨Nat.ne_of_lt hb, hz, hc h C b hmem⟩

/-- **A match is an instance**: the matched state's instance is a coherent instance of the context
template (valuation read off the `□`-free binding) applied to the trailing arguments. -/
theorem match_soundC {T : TemplateC} {tab : TabC} {t : STerm} {θ : Binding} {as : List STerm}
    {σ : Nat → Term} (hm : (θ, as) ∈ matchTC T tab t) (hσ : TabCohC tab σ)
    (hwf : wfTemplateC T = true) :
    CoherentC T (bval σ θ) ∧ subst σ t = apps (subst (bval σ θ) T.core) (as.map (subst σ)) := by
  simp only [matchTC] at hm
  split at hm
  · rename_i ps ss hc ht
    simp only [List.mem_map, List.mem_filter, Prod.mk.injEq] at hm
    obtain ⟨θ₀, ⟨hm₀, hall⟩, rfl, rfl⟩ := hm
    obtain ⟨hlen, -, hfree, hΘ⟩ := mArgs_soundC _ ps ss [] θ₀ hm₀
    obtain ⟨hps, hsnd⟩ := hΘ σ hσ θ₀ (BExt.refl _) (hfree BFree.nil)
    have hsnd := hsnd (BSoundC.nil _ _ _)
    refine ⟨?_, ?_⟩
    · intro h C b hmem
      obtain ⟨hl, -, -⟩ := wfTemplateC_tows hwf hmem
      simp only [List.all_eq_true, Option.isSome_iff_exists] at hall
      obtain ⟨s, hs⟩ := hall (h, C, b) hmem
      obtain ⟨k, hk, hkv⟩ := hsnd h s C b hs hl
      exact ⟨k, hk, by rw [bval_of_blook hs]; exact hkv⟩
    · rw [sspine_eq ht, sspine_eq hc, subst_sapps, subst_sapps, hps, ← apps_append,
        ← List.map_append, List.take_append_drop]
      rfl
  · simp at hm

/-! ### The split -/

/-- Substituting `h := r` in a coherent table keeps it coherent under `σ'`, when `r` is `□`-free
with the value `σ' h` and `σ'` agrees with `σ` on the other entries. -/
theorem TabCohC.tabSub {tab : TabC} {σ σ' : Nat → Term} {h : Nat} {r : STerm} (hσ : TabCohC tab σ)
    (hh : h ≠ box) (hr : subst σ' r = σ' h) (hrb : occursBox r = false)
    (hag : ∀ k C₀ b₀, (k, C₀, b₀) ∈ tab → σ' k = σ k ∧ subst σ' b₀ = subst σ b₀ ∧
      ∀ u, subst (upd σ' box u) C₀ = subst (upd σ box u) C₀) :
    TabCohC (tabSub h r tab) σ' := by
  intro k C b hk
  obtain ⟨C₀, b₀, hk₀, -, rfl, rfl⟩ := mem_tabSub hk
  obtain ⟨hkb, hb₀, κ, hκ, hκv⟩ := hσ k C₀ b₀ hk₀
  obtain ⟨hk', hb', hC'⟩ := hag k C₀ b₀ hk₀
  have hF : (fun u => subst (upd σ' box u) (ssub h r C₀)) = (fun u => subst (upd σ box u) C₀) := by
    funext u
    rw [subst_ssub (by rw [subst_noBox hrb, upd_ne u hh]; exact hr), hC' u]
  refine ⟨hkb, occursBox_ssub hrb hb₀, κ, hκ, ?_⟩
  rw [hF, subst_ssub hr, hb', hk', hκv]

/-- **The one-layer split covers every height** (`cases κ`, no induction): for a coherent
valuation, a tower hole `h` (context `C`, base `b`) of height `κ ≥ 2` either has `κ = 2` — the
state with `h := C[C[b]]` has the same instance under the same valuation — or `κ = κ' + 1` with
`κ' ≥ 2` — the state with `h := C[h']`, `h'` the fresh hole over `(C, b)` of height `κ'`, has the
same instance under the valuation updated at `h'`. Both new tables are coherent. -/
theorem inst_splitC {tab : TabC} {σ : Nat → Term} {h : Nat} {C b t : STerm} (hσ : TabCohC tab σ)
    (hl : towLook tab h = some (C, b)) (hx : freshIdxC t tab < box) :
    (TabCohC (tabSub h (plugC C (plugC C b)) tab) σ ∧
        subst σ (ssub h (plugC C (plugC C b)) t) = subst σ t) ∨
      ∃ σ', TabCohC ((freshIdxC t tab, C, b) :: tabSub h (plugC C (.var (freshIdxC t tab))) tab) σ' ∧
        subst σ' (ssub h (plugC C (.var (freshIdxC t tab))) t) = subst σ t := by
  have hmem := towLook_mem hl
  obtain ⟨hh, hb, κ, hκ, hκv⟩ := hσ h C b hmem
  obtain ⟨hft, hfe⟩ := freshIdxC_spec t tab
  rcases κ with _ | _ | _ | κ
  · exact absurd hκ (by decide)
  · exact absurd hκ (by decide)
  · -- κ = 2
    left
    have hr : subst σ (plugC C (plugC C b)) = σ h := by
      rw [hκv, subst_plug, subst_plug]; rfl
    exact ⟨TabCohC.tabSub hσ hh hr (occursBox_plug (occursBox_plug hb))
      (fun _ _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩), subst_ssub hr t⟩
  · -- κ = κ' + 1 with κ' = κ + 2
    right
    generalize freshIdxC t tab = x at hft hfe hx ⊢
    have hxb : x ≠ box := Nat.ne_of_lt hx
    have ⟨hhx, hCx, hbx⟩ := hfe (h, C, b) hmem
    obtain ⟨v, hv⟩ : ∃ v, v = (fun u => subst (upd σ box u) C)^[κ + 1 + 1] (subst σ b) := ⟨_, rfl⟩
    have hκv' : σ h = subst (upd σ box v) C := by
      rw [hκv, hv]; exact Nat.iterate_succ' _ _ _
    have hC' : ∀ u, subst (upd (upd σ x v) box u) C = subst (upd σ box u) C :=
      fun u => subst_upd_upd_NB hCx
    have hb' : subst (upd σ x v) b = subst σ b := subst_upd_NB hxb hbx
    have hxx : upd σ x v x = v := upd_self _ _ _
    have hσ'h : upd σ x v h = σ h := upd_ne v (Nat.ne_of_lt hhx)
    have hr : subst (upd σ x v) (plugC C (.var x)) = upd σ x v h := by
      rw [subst_plug, hσ'h, hκv']
      simp only [subst, hxx]
      exact hC' v
    refine ⟨upd σ x v, ?_, by rw [subst_ssub hr, subst_upd_NB hxb hft]⟩
    intro k C₁ b₁ hk
    rcases List.mem_cons.mp hk with hk | hk
    · simp only [Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl, rfl⟩ := hk
      have hF : (fun u => subst (upd (upd σ k v) box u) C₁) = (fun u => subst (upd σ box u) C₁) :=
        funext hC'
      refine ⟨hxb, hb, κ + 1 + 1, by omega, ?_⟩
      rw [hxx, hb', hF]
      exact hv
    · refine TabCohC.tabSub hσ hh hr (occursBox_plug (occursBox_var hxb)) (fun k C₀ b₀ hk₀ => ?_) k C₁ b₁ hk
      have ⟨hkx, hC₀x, hb₀x⟩ := hfe (k, C₀, b₀) hk₀
      exact ⟨upd_ne v (Nat.ne_of_lt hkx), subst_upd_NB hxb hb₀x, fun u => subst_upd_upd_NB hC₀x⟩

/-! ### The run -/

/-- An instance applied to more arguments is an instance. -/
theorem IsInstanceC.apps {T : TemplateC} {t : Term} (h : IsInstanceC T t) (bs : List Term) :
    IsInstanceC T (_root_.apps t bs) := by
  obtain ⟨ρ, as, hc, rfl⟩ := h
  exact ⟨ρ, as ++ bs, hc, (apps_append _ as bs).symm⟩

/-- **The run is sound** (induction on the fuel; as `runT_sound`): if the run of the state
`(t, tab)` after `n` steps closes, then for every valuation coherent with `tab` the state's
instance reaches an instance of some context template of `Ts` — after a first head step when
`n = 0`. -/
theorem runTC_sound {Ts : List TemplateC} {N : Nat} (hwf : ∀ T ∈ Ts, wfTemplateC T = true) :
    ∀ (fu bud : Nat) (t : STerm) (tab : TabC) (n r : Nat), runTC Ts N fu bud t tab n = some r →
      ∀ σ, TabCohC tab σ → Reach (fun u => ∃ T ∈ Ts, IsInstanceC T u) n (subst σ t) := by
  intro fu
  induction fu with
  | zero => intro bud t tab n r H; simp [runTC] at H
  | succ fu ih =>
    intro bud t tab n r H σ hσ
    simp only [runTC] at H
    split at H
    · rename_i hc
      obtain ⟨hn, hany⟩ := hc
      simp only [anyMatchC, List.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hany
      obtain ⟨T, hT, hne⟩ := hany
      obtain ⟨⟨θ, as⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hc, heq⟩ := match_soundC hm hσ (hwf T hT)
      cases n with
      | zero => exact absurd hn (by decide)
      | succ n => exact ⟨_, HeadSteps.refl _, T, hT, bval σ θ, as.map (subst σ), hc, heq⟩
    · split at H
      · cases H
      · split at H
        · rename_i h _
          split at H
          · rename_i C b bud' hl
            split at H
            · rename_i hx
              split at H
              · rename_i bud'' h₁
                rcases inst_splitC (t := t) hσ hl hx with ⟨hσ₁, heq⟩ | ⟨σ', hσ₂, heq⟩
                · rw [← heq]; exact ih _ _ _ _ _ h₁ σ hσ₁
                · rw [← heq]; exact ih _ _ _ _ _ H σ' hσ₂
              · cases H
            · cases H
          · cases H
        · split at H
          · rename_i u hu
            exact Reach.step (sHeadStep?_sound hu) (ih _ _ _ _ _ H σ hσ)
          · cases H

/-- **The per-template run lemma**: if the run of `T` closes, every instance of `T` takes a head
step and then head-reduces to an instance of some context template of `Ts`. -/
theorem IsInstanceC_of_run {Ts : List TemplateC} {N : Nat} (hwf : ∀ T ∈ Ts, wfTemplateC T = true)
    {T : TemplateC} (hwfT : wfTemplateC T = true) {fu bud r : Nat}
    (hrun : runTC Ts N fu bud T.core T.tows 0 = some r) {t : Term} (ht : IsInstanceC T t) :
    ∃ t₁ t', HeadStep t t₁ ∧ HeadSteps t₁ t' ∧ ∃ T' ∈ Ts, IsInstanceC T' t' := by
  obtain ⟨ρ, as, hc, rfl⟩ := ht
  obtain ⟨u₁, s', h₁, h₂, T', hT', hs'⟩ :=
    runTC_sound hwf fu bud T.core T.tows 0 r hrun ρ (TabCohC.of_coherent hwfT hc)
  exact ⟨_, _, h₁.apps as, h₂.congApps as, T', hT', hs'.apps as⟩

/-- **Soundness of the context-template checker**: every K-free instance of a checked set of
context templates is head-divergent (`NoHnf.of_headCycle` with `P` the instances of `Ts`). -/
theorem checkTemplatesC_sound {Ts : List TemplateC} {N : Nat} (h : checkTemplatesC Ts N = true)
    {T : TemplateC} (hT : T ∈ Ts) {t : Term} (ht : IsInstanceC T t) (hk : KFree t) : NoHnf t := by
  simp only [checkTemplatesC, Bool.and_eq_true, List.all_eq_true] at h
  have hwf : ∀ T ∈ Ts, wfTemplateC T = true := fun T hT => (h.2 T hT).1
  refine NoHnf.of_headCycle hk (fun u => ∃ T ∈ Ts, IsInstanceC T u) ?_ ⟨T, hT, ht⟩
  rintro s ⟨T', hT', hs⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (h.2 T' hT').2
  exact IsInstanceC_of_run hwf (hwf T' hT') hr hs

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
