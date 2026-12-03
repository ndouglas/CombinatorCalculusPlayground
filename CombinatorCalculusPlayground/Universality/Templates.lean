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

/-! ## Soundness -/

/-- A state's hole table is coherent with `σ`: every entry is a tower of height `≥ 2` under `σ`
(`Coherent T ρ` is `TabCoh T.tows ρ`). -/
def TabCoh (tab : Tab) (σ : Nat → Term) : Prop :=
  ∀ h f b, (h, f, b) ∈ tab → ∃ k, 2 ≤ k ∧ σ h = (fun u => app (subst σ f) u)^[k] (subst σ b)

theorem towLook_mem {tab : Tab} {h : Nat} {f b : STerm} (H : towLook tab h = some (f, b)) :
    (h, f, b) ∈ tab := by
  induction tab with
  | nil => simp [towLook] at H
  | cons e tab ih =>
    obtain ⟨k, f', b'⟩ := e
    by_cases hk : k = h
    · subst hk
      simp only [towLook, if_true, Option.some.injEq, Prod.mk.injEq] at H
      obtain ⟨rfl, rfl⟩ := H
      exact List.mem_cons_self
    · simp only [towLook, hk, if_false] at H
      exact List.mem_cons_of_mem _ (ih H)

/-- The valuation of the template holes read off a binding (unbound holes are `S`). -/
def bval (σ : Nat → Term) (θ : Binding) (p : Nat) : Term :=
  match blook θ p with
  | some s => subst σ s
  | none => Term.S

/-- `θ'` keeps every binding of `θ`. -/
def BExt (θ θ' : Binding) : Prop := ∀ p s, blook θ p = some s → blook θ' p = some s

theorem BExt.refl (θ : Binding) : BExt θ θ := fun _ _ h => h

theorem BExt.trans {θ₁ θ₂ θ₃ : Binding} (h₁ : BExt θ₁ θ₂) (h₂ : BExt θ₂ θ₃) : BExt θ₁ θ₃ :=
  fun p s h => h₂ p s (h₁ p s h)

theorem blook_cons_self (p : Nat) (s : STerm) (θ : Binding) : blook ((p, s) :: θ) p = some s := by
  simp [blook]

theorem BExt.cons {θ : Binding} {p : Nat} (s : STerm) (hp : blook θ p = none) : BExt θ ((p, s) :: θ) := by
  intro q s' hq
  by_cases hpq : p = q
  · subst hpq; rw [hp] at hq; cases hq
  · simp only [blook, hpq, if_false]; exact hq

theorem bval_of_blook {σ : Nat → Term} {Θ : Binding} {p : Nat} {s : STerm} (h : blook Θ p = some s) :
    bval σ Θ p = subst σ s := by
  simp only [bval, h]

/-- A tower `f^[k] b` (`2 ≤ k`) under the binding `Θ` with the source subterm `s` as its value. -/
def TowP (σ : Nat → Term) (Θ : Binding) (s f b : STerm) : Prop :=
  ∃ k, 2 ≤ k ∧ subst σ s = (fun u => app (subst (bval σ Θ) f) u)^[k] (subst (bval σ Θ) b)

/-- Every tower hole bound in `θ` is a genuine tower under the final binding `Θ`. -/
def BSound (tows : Tab) (σ : Nat → Term) (Θ θ : Binding) : Prop :=
  ∀ p s f b, blook θ p = some s → towLook tows p = some (f, b) → TowP σ Θ s f b

theorem BSound.nil (tows : Tab) (σ : Nat → Term) (Θ : Binding) : BSound tows σ Θ [] := by
  intro p s f b h; simp [blook] at h

theorem BSound.cons {tows : Tab} {σ : Nat → Term} {Θ θ : Binding} {p : Nat} {s : STerm}
    (hθ : BSound tows σ Θ θ) (hp : ∀ f b, towLook tows p = some (f, b) → TowP σ Θ s f b) :
    BSound tows σ Θ ((p, s) :: θ) := by
  intro q s' f b hq ht
  by_cases hpq : p = q
  · subst hpq
    simp only [blook, if_true, Option.some.injEq] at hq
    subst hq; exact hp f b ht
  · simp only [blook, hpq, if_false] at hq
    exact hθ q s' f b hq ht

/-- **The matcher is sound** (both mutual halves, by induction on the fuel): a match of `p`
against `s` extends the binding, and under every final binding `Θ` extending it the pattern's
instance is the source's instance and every tower hole bound on the way is a genuine tower; a
tower match with `n` layers already peeled gives a tower of height `k` with `2 ≤ n + k`. -/
theorem m_sound {tows tab : Tab} {σ : Nat → Term} (hσ : TabCoh tab σ) : ∀ fu : Nat,
    (∀ p s θ θ', θ' ∈ mT tows tab fu p s θ → BExt θ θ' ∧ ∀ Θ, BExt θ' Θ →
      subst (bval σ Θ) p = subst σ s ∧ (BSound tows σ Θ θ → BSound tows σ Θ θ')) ∧
    (∀ f b s θ n θ', θ' ∈ mTow tows tab fu f b s θ n → BExt θ θ' ∧ ∀ Θ, BExt θ' Θ →
      (∃ k, 2 ≤ n + k ∧ subst σ s = (fun u => app (subst (bval σ Θ) f) u)^[k] (subst (bval σ Θ) b)) ∧
      (BSound tows σ Θ θ → BSound tows σ Θ θ')) := by
  intro fu
  induction fu with
  | zero =>
    refine ⟨fun p s θ θ' hm => ?_, fun f b s θ n θ' hm => ?_⟩
    · simp [mT] at hm
    · simp [mTow] at hm
  | succ fu ih =>
    obtain ⟨ihA, ihB⟩ := ih
    refine ⟨fun p s θ θ' hm => ?_, fun f b s θ n θ' hm => ?_⟩
    · cases p with
      | S =>
        simp only [mT] at hm
        split at hm
        · rename_i hs
          simp only [List.mem_singleton] at hm
          subst hm hs
          exact ⟨BExt.refl _, fun Θ _ => ⟨rfl, id⟩⟩
        · simp at hm
      | var p =>
        simp only [mT] at hm
        split at hm
        · rename_i s' hb
          split at hm
          · rename_i hs
            simp only [List.mem_singleton] at hm
            subst hm hs
            exact ⟨BExt.refl _, fun Θ hΘ => ⟨bval_of_blook (hΘ p _ hb), id⟩⟩
          · simp at hm
        · rename_i hb
          split at hm
          · rename_i ht
            simp only [List.mem_singleton] at hm
            subst hm
            refine ⟨BExt.cons s hb, fun Θ hΘ => ⟨bval_of_blook (hΘ p s (blook_cons_self p s θ)), ?_⟩⟩
            intro hθ
            exact BSound.cons hθ (fun f b h => by rw [ht] at h; cases h)
          · rename_i f b ht
            simp only [List.mem_filterMap] at hm
            obtain ⟨θ₁, hm₁, hbind⟩ := hm
            obtain ⟨hext₁, hΘ₁⟩ := ihB f b s θ 0 θ₁ hm₁
            simp only [bindTow] at hbind
            split at hbind
            · rename_i s' hb₁
              split at hbind
              · rename_i hs
                simp only [Option.some.injEq] at hbind
                subst hbind hs
                refine ⟨hext₁, fun Θ hΘ => ⟨bval_of_blook (hΘ p _ hb₁), (hΘ₁ Θ hΘ).2⟩⟩
              · cases hbind
            · rename_i hb₁
              simp only [Option.some.injEq] at hbind
              subst hbind
              have hext' : BExt θ₁ ((p, s) :: θ₁) := BExt.cons s hb₁
              refine ⟨hext₁.trans hext', fun Θ hΘ => ⟨bval_of_blook (hΘ p s (blook_cons_self p s θ₁)), ?_⟩⟩
              intro hθ
              obtain ⟨⟨k, hk, hkv⟩, hs₁⟩ := hΘ₁ Θ (hext'.trans hΘ)
              refine BSound.cons (hs₁ hθ) (fun f' b' h => ?_)
              rw [ht] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨k, by omega, hkv⟩
      | app p q =>
        cases s with
        | app s u =>
          simp only [mT, List.mem_flatMap] at hm
          obtain ⟨θ₁, hm₁, hm₂⟩ := hm
          obtain ⟨hext₁, hΘ₁⟩ := ihA p s θ θ₁ hm₁
          obtain ⟨hext₂, hΘ₂⟩ := ihA q u θ₁ θ' hm₂
          refine ⟨hext₁.trans hext₂, fun Θ hΘ => ?_⟩
          obtain ⟨hp, hsp⟩ := hΘ₁ Θ (hext₂.trans hΘ)
          obtain ⟨hq, hsq⟩ := hΘ₂ Θ hΘ
          exact ⟨by simp only [subst, hp, hq], fun h => hsq (hsp h)⟩
        | S => simp [mT] at hm
        | var _ => simp [mT] at hm
    · simp only [mTow, List.mem_append] at hm
      rcases hm with hm | hm
      · cases s with
        | app s₁ s₂ =>
          simp only [List.mem_flatMap] at hm
          obtain ⟨θ₁, hm₁, hm₂⟩ := hm
          obtain ⟨hext₁, hΘ₁⟩ := ihA f s₁ θ θ₁ hm₁
          obtain ⟨hext₂, hΘ₂⟩ := ihB f b s₂ θ₁ (n + 1) θ' hm₂
          refine ⟨hext₁.trans hext₂, fun Θ hΘ => ?_⟩
          obtain ⟨hf, hsf⟩ := hΘ₁ Θ (hext₂.trans hΘ)
          obtain ⟨⟨k, hk, hkv⟩, hsk⟩ := hΘ₂ Θ hΘ
          refine ⟨⟨k + 1, by omega, ?_⟩, fun h => hsk (hsf h)⟩
          rw [Nat.iterate_succ', ← hkv]
          simp only [subst, hf]
        | var h =>
          simp only at hm
          split at hm
          · rename_i fh bh hl
            simp only [List.mem_flatMap] at hm
            obtain ⟨θ₁, hm₁, hm₂⟩ := hm
            obtain ⟨hext₁, hΘ₁⟩ := ihA f fh θ θ₁ hm₁
            obtain ⟨hext₂, hΘ₂⟩ := ihA b bh θ₁ θ' hm₂
            refine ⟨hext₁.trans hext₂, fun Θ hΘ => ?_⟩
            obtain ⟨hf, hsf⟩ := hΘ₁ Θ (hext₂.trans hΘ)
            obtain ⟨hb, hsb⟩ := hΘ₂ Θ hΘ
            obtain ⟨κ, hκ, hκv⟩ := hσ h fh bh (towLook_mem hl)
            refine ⟨⟨κ, by omega, ?_⟩, fun h => hsb (hsf h)⟩
            simp only [subst]
            rw [hκv, hf, hb]
          · simp at hm
        | S => simp at hm
      · split at hm
        · rename_i hn
          obtain ⟨hext, hΘ⟩ := ihA b s θ θ' hm
          refine ⟨hext, fun Θ hΘ' => ?_⟩
          obtain ⟨hb, hsb⟩ := hΘ Θ hΘ'
          exact ⟨⟨0, by omega, hb.symm⟩, hsb⟩
        · simp at hm

/-- The argument matcher is sound: the patterns are instantiated to the first arguments. -/
theorem mArgs_sound {tows tab : Tab} {σ : Nat → Term} (hσ : TabCoh tab σ) (fu : Nat) :
    ∀ (ps ss : List STerm) (θ θ' : Binding), θ' ∈ mArgs tows tab fu ps ss θ →
      ps.length ≤ ss.length ∧ BExt θ θ' ∧ ∀ Θ, BExt θ' Θ →
        ps.map (subst (bval σ Θ)) = (ss.take ps.length).map (subst σ) ∧
        (BSound tows σ Θ θ → BSound tows σ Θ θ') := by
  intro ps
  induction ps with
  | nil =>
    intro ss θ θ' hm
    simp only [mArgs, List.mem_singleton] at hm
    subst hm
    exact ⟨Nat.zero_le _, BExt.refl _, fun Θ _ => ⟨by simp, id⟩⟩
  | cons p ps ih =>
    intro ss θ θ' hm
    cases ss with
    | nil => simp [mArgs] at hm
    | cons s ss =>
      simp only [mArgs, List.mem_flatMap] at hm
      obtain ⟨θ₁, hm₁, hm₂⟩ := hm
      obtain ⟨hext₁, hΘ₁⟩ := ((m_sound hσ fu).1) p s θ θ₁ hm₁
      obtain ⟨hlen, hext₂, hΘ₂⟩ := ih ss θ₁ θ' hm₂
      refine ⟨by simp only [List.length_cons]; omega, hext₁.trans hext₂, fun Θ hΘ => ?_⟩
      obtain ⟨hp, hsp⟩ := hΘ₁ Θ (hext₂.trans hΘ)
      obtain ⟨hps, hsps⟩ := hΘ₂ Θ hΘ
      refine ⟨?_, fun h => hsps (hsp h)⟩
      simp only [List.map_cons, List.length_cons, List.take_succ_cons, hp, hps]

theorem sspine_eq {t h : STerm} {args : List STerm} (H : sspine t = (h, args)) : t = sapps h args := by
  have := sspine_sapps t
  rw [H] at this
  exact this.symm

/-- **A match is an instance**: the matched state's instance is a coherent instance of the
template (valuation read off the binding) applied to the trailing arguments. -/
theorem match_sound {T : Template} {tab : Tab} {t : STerm} {θ : Binding} {as : List STerm}
    {σ : Nat → Term} (hm : (θ, as) ∈ matchT T tab t) (hσ : TabCoh tab σ) (hwf : wfTemplate T = true) :
    Coherent T (bval σ θ) ∧ subst σ t = apps (subst (bval σ θ) T.core) (as.map (subst σ)) := by
  simp only [matchT] at hm
  split at hm
  · rename_i ps ss hc ht
    simp only [List.mem_map, List.mem_filter, Prod.mk.injEq] at hm
    obtain ⟨θ₀, ⟨hm₀, hall⟩, rfl, rfl⟩ := hm
    obtain ⟨hlen, -, hΘ⟩ := mArgs_sound hσ _ ps ss [] θ₀ hm₀
    obtain ⟨hps, hsnd⟩ := hΘ θ₀ (BExt.refl _)
    have hsnd := hsnd (BSound.nil _ _ _)
    refine ⟨?_, ?_⟩
    · intro h f b hmem
      simp only [wfTemplate, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
      have hl := hwf.2 (h, f, b) hmem
      simp only [List.all_eq_true, Option.isSome_iff_exists] at hall
      obtain ⟨s, hs⟩ := hall (h, f, b) hmem
      obtain ⟨k, hk, hkv⟩ := hsnd h s f b hs hl
      exact ⟨k, hk, by rw [bval_of_blook hs]; exact hkv⟩
    · rw [sspine_eq ht, sspine_eq hc, subst_sapps, subst_sapps, hps, ← apps_append,
        ← List.map_append, List.take_append_drop]
      rfl
  · simp at hm

/-! ### The split -/

/-- Replacing a hole by a term of the same value does not change the instance. -/
theorem subst_ssub {σ : Nat → Term} {h : Nat} {r : STerm} (hr : subst σ r = σ h) (x : STerm) :
    subst σ (ssub h r x) = subst σ x := by
  induction x with
  | S => rfl
  | var m =>
    simp only [ssub]
    split
    · rename_i hm; subst hm; exact hr
    · rfl
  | app f x ihf ihx => simp only [ssub, subst, ihf, ihx]

/-- `freshIdx t tab` lies above every hole of `t` and of the table. -/
theorem freshIdx_spec (t : STerm) (tab : Tab) :
    t.maxVar ≤ freshIdx t tab ∧ ∀ e ∈ tab,
      e.1 < freshIdx t tab ∧ e.2.1.maxVar ≤ freshIdx t tab ∧ e.2.2.maxVar ≤ freshIdx t tab := by
  induction tab with
  | nil => exact ⟨Nat.le_refl _, fun e he => by simp at he⟩
  | cons e tab ih =>
    have hc : freshIdx t (e :: tab) =
        max (max (e.1 + 1) (max e.2.1.maxVar e.2.2.maxVar)) (freshIdx t tab) := rfl
    obtain ⟨ih₁, ih₂⟩ := ih
    have hR := Nat.le_max_right (max (e.1 + 1) (max e.2.1.maxVar e.2.2.maxVar)) (freshIdx t tab)
    have hL := Nat.le_max_left (max (e.1 + 1) (max e.2.1.maxVar e.2.2.maxVar)) (freshIdx t tab)
    refine ⟨hc ▸ Nat.le_trans ih₁ hR, fun e' he' => ?_⟩
    rw [hc]
    rcases List.mem_cons.mp he' with rfl | he'
    · have h₁ := Nat.le_max_left (e'.1 + 1) (max e'.2.1.maxVar e'.2.2.maxVar)
      have h₂ := Nat.le_max_right (e'.1 + 1) (max e'.2.1.maxVar e'.2.2.maxVar)
      exact ⟨Nat.le_trans h₁ hL, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans h₂ hL),
        Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans h₂ hL)⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ih₂ e' he'
      exact ⟨Nat.lt_of_lt_of_le h₁ hR, Nat.le_trans h₂ hR, Nat.le_trans h₃ hR⟩

/-- Update one hole of a valuation. -/
def upd (σ : Nat → Term) (x : Nat) (v : Term) : Nat → Term := fun m => if m = x then v else σ m

theorem subst_upd {σ : Nat → Term} {x : Nat} {v : Term} {y : STerm} (hy : y.maxVar ≤ x) :
    subst (upd σ x v) y = subst σ y :=
  subst_eq_of_agree fun n hn => by
    have : n ≠ x := by omega
    simp only [upd, this, if_false]

theorem mem_tabSub {h : Nat} {r : STerm} {tab : Tab} {k : Nat} {f b : STerm}
    (hm : (k, f, b) ∈ tabSub h r tab) :
    ∃ f₀ b₀, (k, f₀, b₀) ∈ tab ∧ k ≠ h ∧ f = ssub h r f₀ ∧ b = ssub h r b₀ := by
  simp only [tabSub, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq, Prod.mk.injEq] at hm
  obtain ⟨⟨k₀, f₀, b₀⟩, ⟨hmem, hne⟩, rfl, rfl, rfl⟩ := hm
  exact ⟨f₀, b₀, hmem, hne, rfl, rfl⟩

/-- **The one-layer split covers every height** (`cases κ`, no induction): for a coherent
valuation, a tower hole `h` (layer `f`, base `b`) of height `κ ≥ 2` either has `κ = 2` — the state
with `h := f (f b)` has the same instance under the same valuation — or `κ = κ' + 1` with
`κ' ≥ 2` — the state with `h := f h'`, `h'` the fresh hole over `(f, b)` of height `κ'`, has the
same instance under the valuation updated at `h'`. Both new tables are coherent. -/
theorem inst_split {tab : Tab} {σ : Nat → Term} {h : Nat} {f b t : STerm} (hσ : TabCoh tab σ)
    (hl : towLook tab h = some (f, b)) :
    (TabCoh (tabSub h (.app f (.app f b)) tab) σ ∧
        subst σ (ssub h (.app f (.app f b)) t) = subst σ t) ∨
      ∃ σ', TabCoh ((freshIdx t tab, f, b) :: tabSub h (.app f (.var (freshIdx t tab))) tab) σ' ∧
        subst σ' (ssub h (.app f (.var (freshIdx t tab))) t) = subst σ t := by
  have hmem := towLook_mem hl
  obtain ⟨κ, hκ, hκv⟩ := hσ h f b hmem
  obtain ⟨hft, hfe⟩ := freshIdx_spec t tab
  rcases κ with _ | _ | _ | κ
  · exact absurd hκ (by decide)
  · exact absurd hκ (by decide)
  · -- κ = 2
    left
    have hr : subst σ (.app f (.app f b)) = σ h := by rw [hκv]; rfl
    refine ⟨fun k f' b' hk => ?_, subst_ssub hr t⟩
    obtain ⟨f₀, b₀, hk₀, -, rfl, rfl⟩ := mem_tabSub hk
    rw [subst_ssub hr, subst_ssub hr]
    exact hσ k f₀ b₀ hk₀
  · -- κ = κ' + 1 with κ' = κ + 2
    right
    generalize freshIdx t tab = x at hft hfe ⊢
    have ⟨hhx, hfx, hbx⟩ := hfe (h, f, b) hmem
    have hf' : subst (upd σ x ((fun u => app (subst σ f) u)^[κ + 2] (subst σ b))) f = subst σ f :=
      subst_upd hfx
    have hb' : subst (upd σ x ((fun u => app (subst σ f) u)^[κ + 2] (subst σ b))) b = subst σ b :=
      subst_upd hbx
    have hxx : upd σ x ((fun u => app (subst σ f) u)^[κ + 2] (subst σ b)) x =
        (fun u => app (subst σ f) u)^[κ + 2] (subst σ b) := if_pos rfl
    have hσ'h : upd σ x ((fun u => app (subst σ f) u)^[κ + 2] (subst σ b)) h = σ h :=
      if_neg (Nat.ne_of_lt hhx)
    have hr : subst (upd σ x ((fun u => app (subst σ f) u)^[κ + 2] (subst σ b))) (.app f (.var x)) =
        upd σ x ((fun u => app (subst σ f) u)^[κ + 2] (subst σ b)) h := by
      rw [hσ'h, hκv]
      simp only [subst, hf', hxx]
      exact (Nat.iterate_succ' _ _ _).symm
    refine ⟨upd σ x ((fun u => app (subst σ f) u)^[κ + 2] (subst σ b)), fun k f' b' hk => ?_,
      by rw [subst_ssub hr, subst_upd hft]⟩
    rcases List.mem_cons.mp hk with hk | hk
    · simp only [Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl, rfl⟩ := hk
      exact ⟨κ + 2, Nat.le_add_left 2 κ, by rw [hf', hb', hxx]⟩
    · obtain ⟨f₀, b₀, hk₀, -, rfl, rfl⟩ := mem_tabSub hk
      have ⟨hkx, hf₀x, hb₀x⟩ := hfe (k, f₀, b₀) hk₀
      rw [subst_ssub hr, subst_ssub hr, subst_upd hf₀x, subst_upd hb₀x]
      rw [show upd σ x ((fun u => app (subst σ f) u)^[κ + 2] (subst σ b)) k = σ k from
        if_neg (Nat.ne_of_lt hkx)]
      exact hσ k f₀ b₀ hk₀

/-! ### The run -/

/-- The goal of a state after `n` steps: a first head step and then a head path to `P` (`n = 0`),
or just a head path to `P` (`n ≥ 1`). -/
def Reach (P : Term → Prop) : Nat → Term → Prop
  | 0, u => ∃ u₁ s', HeadStep u u₁ ∧ HeadSteps u₁ s' ∧ P s'
  | _ + 1, u => ∃ s', HeadSteps u s' ∧ P s'

theorem Reach.step {P : Term → Prop} {n : Nat} {u v : Term} (h : HeadStep u v) (hv : Reach P (n + 1) v) :
    Reach P n u := by
  obtain ⟨s', hs, hp⟩ := hv
  cases n with
  | zero => exact ⟨v, s', h, hs, hp⟩
  | succ n => exact ⟨s', HeadSteps.tail h hs, hp⟩

/-- An instance applied to more arguments is an instance. -/
theorem IsInstance.apps {T : Template} {t : Term} (h : IsInstance T t) (bs : List Term) :
    IsInstance T (_root_.apps t bs) := by
  obtain ⟨ρ, as, hc, rfl⟩ := h
  exact ⟨ρ, as ++ bs, hc, (apps_append _ as bs).symm⟩

/-- **The run is sound** (induction on the fuel): if the run of the state `(t, tab)` after `n`
steps closes, then for every valuation coherent with `tab` the state's instance reaches an
instance of some template of `Ts` — after a first head step when `n = 0`. -/
theorem runT_sound {Ts : List Template} {N : Nat} (hwf : ∀ T ∈ Ts, wfTemplate T = true) :
    ∀ (fu bud : Nat) (t : STerm) (tab : Tab) (n r : Nat), runT Ts N fu bud t tab n = some r →
      ∀ σ, TabCoh tab σ → Reach (fun u => ∃ T ∈ Ts, IsInstance T u) n (subst σ t) := by
  intro fu
  induction fu with
  | zero => intro bud t tab n r H; simp [runT] at H
  | succ fu ih =>
    intro bud t tab n r H σ hσ
    simp only [runT] at H
    split at H
    · rename_i hc
      obtain ⟨hn, hany⟩ := hc
      simp only [anyMatch, List.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hany
      obtain ⟨T, hT, hne⟩ := hany
      obtain ⟨⟨θ, as⟩, hm⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hc, heq⟩ := match_sound hm hσ (hwf T hT)
      cases n with
      | zero => exact absurd hn (by decide)
      | succ n => exact ⟨_, HeadSteps.refl _, T, hT, bval σ θ, as.map (subst σ), hc, heq⟩
    · split at H
      · cases H
      · split at H
        · rename_i h _
          split at H
          · rename_i f b bud' hl
            split at H
            · rename_i bud'' h₁
              rcases inst_split (t := t) hσ hl with ⟨hσ₁, heq⟩ | ⟨σ', hσ₂, heq⟩
              · rw [← heq]; exact ih _ _ _ _ _ h₁ σ hσ₁
              · rw [← heq]; exact ih _ _ _ _ _ H σ' hσ₂
            · cases H
          · cases H
        · split at H
          · rename_i u hu
            exact Reach.step (sHeadStep?_sound hu) (ih _ _ _ _ _ H σ hσ)
          · cases H

/-- **The per-template run lemma**: if the run of `T` closes, every instance of `T` takes a head
step and then head-reduces to an instance of some template of `Ts` (the trailing arguments
carried along by `HeadStep.apps` / `HeadSteps.congApps`). -/
theorem IsInstance_of_run {Ts : List Template} {N : Nat} (hwf : ∀ T ∈ Ts, wfTemplate T = true)
    {T : Template} {fu bud r : Nat} (hrun : runT Ts N fu bud T.core T.tows 0 = some r)
    {t : Term} (ht : IsInstance T t) :
    ∃ t₁ t', HeadStep t t₁ ∧ HeadSteps t₁ t' ∧ ∃ T' ∈ Ts, IsInstance T' t' := by
  obtain ⟨ρ, as, hc, rfl⟩ := ht
  obtain ⟨u₁, s', h₁, h₂, T', hT', hs'⟩ := runT_sound hwf fu bud T.core T.tows 0 r hrun ρ hc
  exact ⟨_, _, h₁.apps as, h₂.congApps as, T', hT', hs'.apps as⟩

/-- **Soundness of the template checker**: every K-free instance of a checked template set is
head-divergent (`NoHnf.of_headCycle` with `P` the instances of `Ts`). -/
theorem checkTemplates_sound {Ts : List Template} {N : Nat} (h : checkTemplates Ts N = true)
    {T : Template} (hT : T ∈ Ts) {t : Term} (ht : IsInstance T t) (hk : KFree t) : NoHnf t := by
  simp only [checkTemplates, Bool.and_eq_true, List.all_eq_true] at h
  have hwf : ∀ T ∈ Ts, wfTemplate T = true := fun T hT => (h.2 T hT).1
  refine NoHnf.of_headCycle hk (fun u => ∃ T ∈ Ts, IsInstance T u) ?_ ⟨T, hT, ht⟩
  rintro s ⟨T', hT', hs⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (h.2 T' hT').2
  exact IsInstance_of_run hwf hr hs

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
