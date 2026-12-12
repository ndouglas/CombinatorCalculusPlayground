--! # Stage 498 (part 2): R50's Lemma L certifier — structural exposure, the rules, and a kernel-checked checker
-- R50 §3 (`docs/rta97-r50-recon-2026-12-12.md`): every one-`Y` term whose H state is *live* (sort 1, not 4, not 11)
-- S-reduces (Y inert) to a term with the `Y` at a persistent address. The proof is a structural induction whose only
-- non-trivial case (a pure head `a` of state `r` applied to `t'`) reduces to 378 symbolic obligations. This module
-- gives the semantics and a sound checker; `C43PData.lean` holds the generated proofs, `C43P.lean` the theorems.
--
-- * **Structural exposure** `sx p t` over terms with inert constants `GT α` (`p` picks the exposed constants): `t`
--   is such a constant, or `S c` / `S u c` with `c` (or `u`) exposed, or `P c` with `P` constant-free in BEKW state
--   34 (no hnf) and `c` exposed. `sx_addr`: an exposed term carries a SpineBottom address (`sc`, `s2`, `s1`, `na`)
--   at which every filling `fillG τ t` has exactly `τ` — the input of `SpineBottom.not_joinable_of_extract`.
--   `sx_map` / `sx_mono`: exposure is stable under renaming constants (for the Z-split and labelled holes).
-- * **The profile** `E t`: for every pure word `xs` with `H(t xs)` live, `t xs` reduces to an exposed term.
-- * **Symbolic terms** (C45Check's `Sym`): `InstE` reads `T q s` as any term with `E`, H state `q`, ω-state `s`,
--   and `X r k` as any pure term of state `r` (no kinds: Lemma L needs no induction on metavariables).
-- * **Rules** (`ETok`, R50 §3.2) and their soundness: `lemE` (the IH `E(t')` on `T` applied to pure arguments
--   keeping H live), `step` (one S-step), `hnfU` / `hnfC` (into an hnf argument), `unfold` (Q_r, C45's
--   `unfold_sound`), `split i` (the Z-split: keep copy `i`, the others become placeholders of their ω-state; lifted
--   back by labels, C45Check's `labI`). **`runChkE_sound`** [kernel].
-- * **Obligations** (`checkE`, `coversE`): every listed `(q, s, r, w)` root is checked; the list covers every
--   reachable pair, pure state `r` and live word of length ≤ 1; `t2Check` (every word of length 2 ends in 4 or 11,
--   both absorbing) makes longer words impossible.
import CombinatorCalculusPlayground.Universality.C43PTwin
import CombinatorCalculusPlayground.Universality.SpineBottom

namespace C43P

open C45 (Tm Y Z Pure hasY countY h srun SS pure_app h_mem_S0 S0 run PAIRS Sym lit track zap ph ucases
  labI keepAt labT zY Lab)
open CertAut (hd)

-- ## Live states

/-- live H states: sort 1, neither accepting (4) nor dead (11). -/
def live (q : Nat) : Bool := CertAut.hsort q == 1 && q != 4 && q != 11

-- ## Constant-free parts, fillings, structural exposure

variable {α β : Type}

/-- no inert constant occurs. -/
def noC : C45.GT α → Bool
  | .S => true
  | .c _ => false
  | .app f x => noC f && noC x

/-- the S-term of a constant-free term (constants read as `S`; only used on constant-free terms). -/
def toTerm : C45.GT α → Term
  | .S => .S
  | .c _ => .S
  | .app f x => .app (toTerm f) (toTerm x)

/-- every constant filled with `τ`. -/
def fillG (τ : Term) : C45.GT α → Term
  | .S => .S
  | .c _ => τ
  | .app f x => .app (fillG τ f) (fillG τ x)

/-- **structural exposure** of a constant picked by `p`: the constant itself, or an argument `c` of `S c`, `S u c`
(also `u`), or of a constant-free head in BEKW state 34. -/
def sx (p : α → Bool) : C45.GT α → Bool
  | .S => false
  | .c a => p a
  | .app .S c => sx p c
  | .app (.c _) _ => false
  | .app (.app .S u) c => sx p u || sx p c
  | .app (.app (.c _) _) _ => false
  | .app (.app (.app f g) u) c => noC (.app (.app f g) u) && HnfAut.st (toTerm (.app (.app f g) u)) == 34 && sx p c

theorem fillG_noC {τ : Term} : ∀ {t : C45.GT α}, noC t = true → fillG τ t = toTerm t
  | .S, _ => rfl
  | .c _, h => by simp [noC] at h
  | .app f x, h => by
    simp only [noC, Bool.and_eq_true] at h
    simp only [fillG, toTerm, fillG_noC h.1, fillG_noC h.2]

theorem noC_map (φ : α → β) : ∀ t : C45.GT α, noC (t.map φ) = noC t
  | .S => rfl
  | .c _ => rfl
  | .app f x => by simp only [C45.GT.map, noC, noC_map φ f, noC_map φ x]

theorem toTerm_map (φ : α → β) : ∀ t : C45.GT α, toTerm (t.map φ) = toTerm t
  | .S => rfl
  | .c _ => rfl
  | .app f x => by simp only [C45.GT.map, toTerm, toTerm_map φ f, toTerm_map φ x]

theorem fillG_map (φ : α → β) (τ : Term) : ∀ t : C45.GT α, fillG τ (t.map φ) = fillG τ t
  | .S => rfl
  | .c _ => rfl
  | .app f x => by simp only [C45.GT.map, fillG, fillG_map φ τ f, fillG_map φ τ x]

/-- an exposed term has an address carrying the filler in every filling. -/
theorem sx_addr {p : α → Bool} : ∀ {t : C45.GT α}, sx p t = true →
    ∃ A : List SpineBottom.Tok, ∀ τ, SpineBottom.extract A (fillG τ t) = some τ
  | .S, h => by simp [sx] at h
  | .c _, _ => ⟨[], fun _ => rfl⟩
  | .app .S c, h => by
    simp only [sx] at h
    obtain ⟨A, hA⟩ := sx_addr h
    exact ⟨.sc :: A, fun τ => by simp only [SpineBottom.extract, fillG, SpineBottom.tok, SpineBottom.tokSc]; exact hA τ⟩
  | .app (.app .S u) c, h => by
    simp only [sx, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨A, hA⟩ := sx_addr h
      exact ⟨.s1 :: A, fun τ => by
        simp only [SpineBottom.extract, fillG, SpineBottom.tok, SpineBottom.tokS1]; exact hA τ⟩
    · obtain ⟨A, hA⟩ := sx_addr h
      exact ⟨.s2 :: A, fun τ => by
        simp only [SpineBottom.extract, fillG, SpineBottom.tok, SpineBottom.tokS2]; exact hA τ⟩
  | .app (.c _) _, h => by simp [sx] at h
  | .app (.app (.c _) _) _, h => by simp [sx] at h
  | .app (.app (.app f g) u) c, h => by
    simp only [sx, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hn, hs⟩, hc⟩ := h
    obtain ⟨A, hA⟩ := sx_addr hc
    refine ⟨.na :: A, fun τ => ?_⟩
    have e : fillG τ (C45.GT.app (.app f g) u : C45.GT α) = toTerm (C45.GT.app (.app f g) u : C45.GT α) :=
      fillG_noC hn
    simp only [SpineBottom.extract, SpineBottom.tok, SpineBottom.tokNa, fillG] at e ⊢
    rw [e, if_pos hs]
    exact hA τ

theorem sx_map {p : β → Bool} (φ : α → β) : ∀ t : C45.GT α, sx p (t.map φ) = sx (p ∘ φ) t
  | .S => rfl
  | .c _ => rfl
  | .app .S c => by simp only [C45.GT.map, sx, sx_map φ c]
  | .app (.app .S u) c => by simp only [C45.GT.map, sx, sx_map φ u, sx_map φ c]
  | .app (.c _) _ => by simp only [C45.GT.map, sx]
  | .app (.app (.c _) _) _ => by simp only [C45.GT.map, sx]
  | .app (.app (.app f g) u) c => by
    have h1 := noC_map φ (C45.GT.app (.app f g) u)
    have h2 := toTerm_map φ (C45.GT.app (.app f g) u)
    simp only [C45.GT.map] at h1 h2
    simp only [C45.GT.map, sx, h1, h2, sx_map φ c]

theorem sx_mono {p q : α → Bool} (hpq : ∀ a, p a = true → q a = true) : ∀ {t : C45.GT α}, sx p t = true → sx q t = true
  | .S, h => h
  | .c a, h => hpq a h
  | .app .S c, h => by simp only [sx] at h ⊢; exact sx_mono hpq h
  | .app (.app .S u) c, h => by
    simp only [sx, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl (sx_mono hpq h)
    · exact Or.inr (sx_mono hpq h)
  | .app (.c _) _, h => by simp [sx] at h
  | .app (.app (.c _) _) _, h => by simp [sx] at h
  | .app (.app (.app f g) u) c, h => by
    simp only [sx, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, sx_mono hpq h.2⟩

/-- an exposed argument stays exposed under an inert head (`S`, `S u`, or constant-free in BEKW state 34). -/
theorem sx_app_of_head {p : α → Bool} {f c : C45.GT α}
    (hf : f = .S ∨ (∃ u, f = .app .S u) ∨ (noC f = true ∧ HnfAut.st (toTerm f) = 34)) (hc : sx p c = true) :
    sx p (.app f c) = true := by
  rcases hf with rfl | ⟨u, rfl⟩ | ⟨hn, hs⟩
  · simp only [sx]; exact hc
  · simp only [sx, hc, Bool.or_true]
  · match f, hn, hs with
    | .S, _, _ => simp only [sx]; exact hc
    | .app .S u, _, _ => simp only [sx, hc, Bool.or_true]
    | .c _, hn, _ => simp only [noC, Bool.false_eq_true] at hn
    | .app (.c _) _, hn, _ => simp only [noC, Bool.false_and, Bool.false_eq_true] at hn
    | .app (.app f g) u, hn, hs =>
      simp only [sx]; rw [hn, hs, hc]; rfl

theorem fillG_step {τ : Term} {t u : C45.GT α} (hs : C45.GT.Step t u) : fillG τ t ⟶ fillG τ u := by
  induction hs with
  | S_red a b c => exact Step.S_red _ _ _
  | appL _ ih => exact Step.appL ih
  | appR _ ih => exact Step.appR ih

theorem fillG_steps {τ : Term} {t u : C45.GT α} (hs : C45.GT.Steps t u) : fillG τ t ⟶* fillG τ u := by
  induction hs with
  | refl => exact Steps.refl _
  | tail s _ ih => exact Steps.tail (fillG_step s) ih

theorem fillG_emb (τ : Term) : ∀ C : Ctx, fillG τ (C45.emb C) = fill C τ
  | .hole => rfl
  | .S => rfl
  | .app f x => by simp only [C45.emb, fillG, fill, fillG_emb τ f, fillG_emb τ x]

-- ## The profile E

/-- exposure of the tracked `Y`: some reduct is structurally exposed. -/
def Exp (t : Tm) : Prop := ∃ D, C45.GT.Steps t D ∧ sx id D = true

theorem Exp.of_steps {t u : Tm} (hs : C45.GT.Steps t u) (hu : Exp u) : Exp t :=
  let ⟨D, h1, h2⟩ := hu; ⟨D, hs.trans h1, h2⟩

/-- **R50's profile E(t)**: every application of `t` to pure arguments keeping H live is exposed. -/
def E (t : Tm) : Prop :=
  ∀ xs : List Tm, (∀ x ∈ xs, Pure x) → live (run (h t) (xs.map h)) = true → Exp (C45.apps t xs)

-- ## Symbolic instances

/-- **The instances of a symbolic term** for Lemma L. -/
def InstE : Sym → Tm → Prop
  | .S, x => x = .S
  | .X r _, x => Pure x ∧ h x = r
  | .T q s, x => E x ∧ h x = q ∧ srun x = s
  | .app f y, x => ∃ x₁ x₂, x = .app x₁ x₂ ∧ InstE f x₁ ∧ InstE y x₂

def EArgs : List Sym → List Tm → Prop
  | [], [] => True
  | a :: as, x :: xs => InstE a x ∧ EArgs as xs
  | _, _ => False

/-- a symbolic term is valid if every instance is exposed. -/
def ValidE (e : Sym) : Prop := ∀ x, InstE e x → Exp x

theorem instE_apps : ∀ {e : Sym} {args : List Sym} {x : Tm}, InstE (Sym.apps e args) x →
    ∃ xe xs, x = C45.apps xe xs ∧ InstE e xe ∧ EArgs args xs
  | _, [], x, hx => ⟨x, [], rfl, hx, trivial⟩
  | e, a :: as, _, hx => by
    obtain ⟨xe', xs, rfl, he', has⟩ := instE_apps (e := .app e a) (args := as) hx
    obtain ⟨xe, xa, rfl, he, ha⟩ := he'
    exact ⟨xe, xa :: xs, rfl, he, ha, has⟩

theorem instE_apps_mk : ∀ {e : Sym} {args : List Sym} {xe : Tm} {xs : List Tm}, InstE e xe → EArgs args xs →
    InstE (Sym.apps e args) (C45.apps xe xs)
  | _, [], _, [], he, _ => he
  | e, a :: _, xe, x :: _, he, ⟨ha, has⟩ =>
    instE_apps_mk (e := .app e a) (xe := .app xe x) ⟨xe, x, rfl, he, ha⟩ has
  | _, [], _, _ :: _, _, h => h.elim
  | _, _ :: _, _, [], _, h => h.elim

theorem instE_pure : ∀ {e : Sym} {x : Tm}, e.nT = 0 → InstE e x → Pure x ∧ h x = e.st
  | .S, x, _, hx => by subst hx; exact ⟨rfl, rfl⟩
  | .X _ _, _, _, hx => hx
  | .T _ _, _, hn, _ => by simp [Sym.nT] at hn
  | .app f y, _, hn, hx => by
    obtain ⟨x₁, x₂, rfl, h₁, h₂⟩ := hx
    simp only [Sym.nT, Nat.add_eq_zero_iff] at hn
    have ⟨p₁, e₁⟩ := instE_pure hn.1 h₁
    have ⟨p₂, e₂⟩ := instE_pure hn.2 h₂
    exact ⟨pure_app.mpr ⟨p₁, p₂⟩, by simp only [h, Sym.st, e₁, e₂]⟩

theorem eargs_pure : ∀ {as : List Sym} {xs : List Tm}, as.all (fun a => a.nT == 0) = true → EArgs as xs →
    (∀ x ∈ xs, Pure x) ∧ xs.map h = as.map Sym.st
  | [], [], _, _ => ⟨by simp, rfl⟩
  | a :: as, x :: xs, hall, ⟨ha, has⟩ => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
    have ⟨px, ex⟩ := instE_pure hall.1 ha
    have ⟨pxs, exs⟩ := eargs_pure hall.2 has
    refine ⟨?_, by simp only [List.map_cons, ex, exs]⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact px
    · exact pxs y hy
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

/-- C45's instances of a `T`-free symbolic term are instances here. -/
theorem instE_of_inst {B : Nat} : ∀ {e : Sym} {x : Tm}, e.nT = 0 → C45.Inst B e x → InstE e x
  | .S, _, _, hx => hx
  | .X _ _, _, _, hx => ⟨hx.1, hx.2.1⟩
  | .T _ _, _, hn, _ => by simp [Sym.nT] at hn
  | .app f y, _, hn, hx => by
    obtain ⟨x₁, x₂, rfl, h₁, h₂⟩ := hx
    simp only [Sym.nT, Nat.add_eq_zero_iff] at hn
    exact ⟨x₁, x₂, rfl, instE_of_inst hn.1 h₁, instE_of_inst hn.2 h₂⟩

theorem nT_lit (r k : Nat) : (lit r k).nT = 0 := by
  unfold lit
  split
  · rfl
  split
  · rfl
  split
  · rfl
  rfl

theorem instE_lit {r k : Nat} {x : Tm} (hp : Pure x) (hr : h x = r) : InstE (lit r k) x := by
  have := C45.inst_lit (B := 0) (k := 0) hp hr (by intro e; cases e) (by intro e; cases e)
  have h0 := instE_of_inst (nT_lit r 0) this
  unfold lit at h0 ⊢
  split
  · rename_i h1; rw [if_pos h1] at h0; exact h0
  rename_i h1; rw [if_neg h1] at h0
  split
  · rename_i h2; rw [if_pos h2] at h0; exact h0
  rename_i h2; rw [if_neg h2] at h0
  split
  · rename_i h3; rw [if_pos h3] at h0; exact h0
  rename_i h3; rw [if_neg h3] at h0
  exact h0

theorem ucases_nT {r k : Nat} : ∀ c ∈ ucases r k, c.nT = 0 := by
  intro c h
  unfold ucases at h
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [Sym.nT, nT_lit]
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> simp [Sym.nT, nT_lit]
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; simp [Sym.nT, nT_lit]
  split at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Sym.nT, nT_lit]
  · simp at h

-- ## The rules

/-- Lemma L's proof tokens. -/
inductive ETok where
  | lemE | step | hnfU | hnfC | unfold
  | split (i : Nat)
deriving DecidableEq, Repr

/-- the rules that read the spine (head, arguments). -/
def eapplySp : ETok → Sym → List Sym → Option (List Sym)
  | .lemE, .T q _, args =>
    if args.all (fun a => a.nT == 0) && live (run q (args.map Sym.st)) then some [] else none
  | .step, .S, a :: b :: d :: rest => some [Sym.apps (.app (.app a d) (.app b d)) rest]
  | .hnfU, .S, [a, _] => some [a]
  | .hnfC, .S, [a] => some [a]
  | .hnfC, .S, [_, b] => some [b]
  | .unfold, .X r _, args =>
    if (r == 6 || r == 7 || r == 8 || r == 9) = true then some ((ucases r 0).map (fun e => Sym.apps e args)) else none
  | _, _, _ => none

/-- one rule: the premises replacing the goal `e`, if the rule applies. -/
def eapply (t : ETok) (e : Sym) : Option (List Sym) :=
  match t with
  | .split i => if 2 ≤ e.nT ∧ i < e.nT then some [track e i] else none
  | t => eapplySp t e.spine.1 e.spine.2

/-- **the checker**: tokens in prefix order against a goal stack. -/
def runChkE : List ETok → List Sym → Bool
  | [], gs => gs.isEmpty
  | _ :: _, [] => false
  | t :: ts, g :: gs =>
    match eapply t g with
    | some cs => runChkE ts (cs ++ gs)
    | none => false

-- ## Soundness of split (labels, as in C45Check)

theorem labI_zapE : ∀ {e : Sym} {x : Tm} {o j : Nat}, InstE e x → (j < o ∨ o + e.nT ≤ j) →
    InstE (zap e) ((labI e x o).map (keepAt j))
  | .T q s, x, o, j, hx, hj => by
    simp only [labI, zap, C45.keep_T]
    have : j ≠ o := by simp only [Sym.nT] at hj; omega
    simp only [this, if_false]
    exact instE_of_inst (B := 0) (nT_lit s 0) (C45.inst_ph hx.2.2)
  | .app f y, x, o, j, hx, hj => by
    obtain ⟨x₁, x₂, rfl, h₁, h₂⟩ := hx
    simp only [Sym.nT] at hj
    exact ⟨_, _, rfl, labI_zapE h₁ (by omega), labI_zapE h₂ (by omega)⟩
  | .S, x, o, j, hx, _ => by
    simp only [labI, zap]; rw [C45.keep_pure (instE_pure rfl hx).1]; exact hx
  | .X _ _, x, o, j, hx, _ => by
    simp only [labI, zap]; rw [C45.keep_pure (instE_pure rfl hx).1]; exact hx

theorem labI_trackE : ∀ {e : Sym} {x : Tm} {o i : Nat}, InstE e x → i < e.nT →
    InstE (track e i) ((labI e x o).map (keepAt (o + i)))
  | .T q s, x, o, i, hx, hi => by
    simp only [Sym.nT] at hi
    obtain rfl : i = 0 := by omega
    simp only [labI, track, C45.keep_T, Nat.add_zero, if_true]
    exact hx
  | .app f y, x, o, i, hx, hi => by
    obtain ⟨x₁, x₂, rfl, h₁, h₂⟩ := hx
    simp only [Sym.nT] at hi
    simp only [track, labI, C45.GT.map]
    split
    · exact ⟨_, _, rfl, labI_trackE h₁ ‹_›, labI_zapE h₂ (by omega)⟩
    · refine ⟨_, _, rfl, labI_zapE h₁ (by omega), ?_⟩
      have e : o + i = o + f.nT + (i - f.nT) := by omega
      rw [e]; exact labI_trackE h₂ (by omega)
  | .S, _, _, _, _, hi => by simp [Sym.nT] at hi
  | .X _ _, _, _, _, _, hi => by simp [Sym.nT] at hi

/-- **split is sound** (the Z-split): if copy `i` of `T`, kept alone with the other copies replaced by
placeholders, is exposed, then so is the term (rename the placeholders' constants back to `Y`). -/
theorem split_soundE {e : Sym} {x : Tm} {i : Nat} (hx : InstE e x) (hi : i < e.nT) (hv : ValidE (track e i)) :
    Exp x := by
  have hti : InstE (track e i) ((labI e x 0).map (keepAt i)) := by simpa using labI_trackE (o := 0) hx hi
  obtain ⟨D, hD, hsx⟩ := hv _ hti
  obtain ⟨L', hL', hmap⟩ := C45.GT.Steps.lift hD
  have hs := C45.GT.Steps.map Option.isSome hL'
  rw [C45.labI_erase] at hs
  refine ⟨_, hs, ?_⟩
  rw [sx_map]
  rw [← hmap, sx_map] at hsx
  exact sx_mono (fun a ha => by cases a <;> simp_all [keepAt]) hsx

-- ## Soundness of the checker

theorem eapplySp_sound {t : ETok} {e : Sym} {args cs : List Sym}
    (ha : eapplySp t e args = some cs) (hc : ∀ c ∈ cs, ValidE c) : ValidE (Sym.apps e args) := by
  intro x hx
  obtain ⟨xh, xs, rfl, hh, hargs⟩ := instE_apps hx
  unfold eapplySp at ha
  split at ha
  · -- lemE
    rename_i q s args
    split at ha
    · rename_i hw
      simp only [Bool.and_eq_true] at hw
      have ⟨pxs, exs⟩ := eargs_pure hw.1 hargs
      exact hh.1 xs pxs (by rw [exs, hh.2.1]; exact hw.2)
    · cases ha
  · -- step
    rename_i a b d rest
    simp only [Option.some.injEq] at ha
    subst ha
    obtain rfl : xh = .S := hh
    obtain ⟨xa, xs₁, rfl, ha', hb'⟩ : ∃ xa xs₁, xs = xa :: xs₁ ∧ InstE a xa ∧ EArgs (b :: d :: rest) xs₁ := by
      cases xs with
      | nil => exact hargs.elim
      | cons xa xs₁ => exact ⟨xa, xs₁, rfl, hargs.1, hargs.2⟩
    obtain ⟨xb, xs₂, rfl, hb₁, hd'⟩ : ∃ xb xs₂, xs₁ = xb :: xs₂ ∧ InstE b xb ∧ EArgs (d :: rest) xs₂ := by
      cases xs₁ with
      | nil => exact hb'.elim
      | cons xb xs₂ => exact ⟨xb, xs₂, rfl, hb'.1, hb'.2⟩
    obtain ⟨xd, xr, rfl, hd₁, hr⟩ : ∃ xd xr, xs₂ = xd :: xr ∧ InstE d xd ∧ EArgs rest xr := by
      cases xs₂ with
      | nil => exact hd'.elim
      | cons xd xr => exact ⟨xd, xr, rfl, hd'.1, hd'.2⟩
    have hv := hc _ (List.mem_singleton_self _) _
      (instE_apps_mk (xe := .app (.app xa xd) (.app xb xd)) ⟨_, _, rfl, ⟨_, _, rfl, ha', hd₁⟩, ⟨_, _, rfl, hb₁, hd₁⟩⟩ hr)
    exact Exp.of_steps (C45.steps_apps (.single (.S_red xa xb xd)) xr) hv
  · -- hnfU
    rename_i a b
    simp only [Option.some.injEq] at ha
    subst ha
    obtain rfl : xh = .S := hh
    match xs, hargs with
    | [xa, xb], ⟨h1, _, _⟩ =>
      obtain ⟨D, hD, hsx⟩ := hc _ (List.mem_singleton_self _) _ h1
      exact ⟨.app (.app .S D) xb, (hD.congR (f := .S)).congL, by simp [sx, hsx]⟩
  · -- hnfC, one argument
    rename_i a
    simp only [Option.some.injEq] at ha
    subst ha
    obtain rfl : xh = .S := hh
    match xs, hargs with
    | [xa], ⟨h1, _⟩ =>
      obtain ⟨D, hD, hsx⟩ := hc _ (List.mem_singleton_self _) _ h1
      exact ⟨.app .S D, hD.congR, by simpa [sx] using hsx⟩
  · -- hnfC, two arguments
    rename_i a b
    simp only [Option.some.injEq] at ha
    subst ha
    obtain rfl : xh = .S := hh
    match xs, hargs with
    | [xa, xb], ⟨_, h2, _⟩ =>
      obtain ⟨D, hD, hsx⟩ := hc _ (List.mem_singleton_self _) _ h2
      exact ⟨.app (.app .S xa) D, hD.congR, by simp [sx, hsx]⟩
  · -- unfold
    rename_i r k
    split at ha
    · rename_i hr
      simp only [Option.some.injEq] at ha
      subst ha
      have hx0 : C45.Inst 0 (.X r 0) xh := by
        simp only [C45.Inst]
        exact ⟨hh.1, hh.2, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩
      obtain ⟨c, hcmem, y, hs, hy⟩ := C45.unfold_sound hx0 hr
      have hnc : c.nT = 0 := ucases_nT c hcmem
      have hv := hc _ (List.mem_map.mpr ⟨c, hcmem, rfl⟩) _ (instE_apps_mk (instE_of_inst hnc hy) hargs)
      exact Exp.of_steps (C45.steps_apps hs xs) hv
    · cases ha
  · cases ha

theorem eapply_sound {t : ETok} {e : Sym} {cs : List Sym} (ha : eapply t e = some cs)
    (hc : ∀ c ∈ cs, ValidE c) : ValidE e := by
  unfold eapply at ha
  split at ha
  · split at ha
    · rename_i i hcond
      simp only [Option.some.injEq] at ha
      subst ha
      intro x hx
      exact split_soundE hx hcond.2 (hc _ (List.mem_singleton_self _))
    · cases ha
  · have := eapplySp_sound ha hc
    rwa [Sym.spine_spec] at this

/-- **The Lemma L checker is sound** [kernel]: if it accepts, every goal on the stack is valid. -/
theorem runChkE_sound : ∀ {ts : List ETok} {gs : List Sym}, runChkE ts gs = true → ∀ g ∈ gs, ValidE g
  | [], gs, hr => by
    simp only [runChkE, List.isEmpty_iff] at hr
    subst hr; intro g hg; cases hg
  | _ :: _, [], hr => by simp [runChkE] at hr
  | t :: ts, g :: gs, hr => by
    simp only [runChkE] at hr
    split at hr
    · rename_i cs hcs
      have ih := runChkE_sound hr
      intro g' hg'
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact eapply_sound hcs (fun c hc => ih c (List.mem_append_left _ hc))
      · exact ih g' (List.mem_append_right _ hg')
    · cases hr

-- ## Obligations

/-- decode a proof token (0 lemE, 1 step, 2 hnfU, 3 hnfC, 4 unfold, 5 + i split i). -/
def ETok.ofNat (n : Nat) : ETok :=
  if n = 0 then .lemE else if n = 1 then .step else if n = 2 then .hnfU else if n = 3 then .hnfC
  else if n = 4 then .unfold else .split (n - 5)

/-- R50's obligation `(q, s, r, w)`: `X_r T w̄`. -/
def eroot (q s r : Nat) (w : List Nat) : Sym := Sym.apps (lit r 0) (.T q s :: w.map (fun x => lit x 0))

/-- every listed obligation `(q, s, r, w, tokens)` is accepted by the checker. -/
def checkE (obl : List (Nat × Nat × Nat × List Nat × List Nat)) : Bool :=
  obl.all fun o => runChkE (o.2.2.2.2.map ETok.ofNat) [eroot o.1 o.2.1 o.2.2.1 o.2.2.2.1]

theorem checkE_append {a b : List (Nat × Nat × Nat × List Nat × List Nat)} :
    checkE (a ++ b) = (checkE a && checkE b) := by
  simp only [checkE, List.all_append]

def hasE (obl : List (Nat × Nat × Nat × List Nat × List Nat)) (q s r : Nat) (w : List Nat) : Bool :=
  obl.any fun o => o.1 == q && o.2.1 == s && o.2.2.1 == r && o.2.2.2.1 == w

/-- **coverage**: for every reachable pair `(q, s)` and pure state `r`, the live words of length ≤ 1 from
`d(r, q)` have a listed obligation. -/
def coversE (obl : List (Nat × Nat × Nat × List Nat × List Nat)) : Bool :=
  PAIRS.all fun p => S0.all fun r =>
    (!live (hd r p.1) || hasE obl p.1 p.2 r []) &&
    S0.all fun x => !live (hd (hd r p.1) x) || hasE obl p.1 p.2 r [x]

/-- (T2): every word of length 2 from `d(r, q)` ends in 4 or 11, and both absorb pure letters; `Y` applied to a
pure letter is in 4 or 11. -/
def t2Check : Bool :=
  (PAIRS.all fun p => S0.all fun r => S0.all fun x => S0.all fun y =>
    hd (hd (hd r p.1) x) y == 4 || hd (hd (hd r p.1) x) y == 11) &&
  (S0.all fun r => hd 4 r == 4 && hd 11 r == 11 && (hd 1 r == 4 || hd 1 r == 11))

theorem t2Check_eq : t2Check = true := by decide +kernel

theorem absorb {q : Nat} (hq : q = 4 ∨ q = 11) : ∀ {xs : List Tm}, (∀ x ∈ xs, Pure x) → run q (xs.map h) = q
  | [], _ => rfl
  | x :: xs, hx => by
    have ht := t2Check_eq
    simp only [t2Check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
    have e := ht.2 _ (h_mem_S0 (hx x (.head _)))
    have : hd q (h x) = q := by
      rcases hq with rfl | rfl
      · exact e.1.1
      · exact e.1.2
    simp only [List.map_cons, run, this]
    exact absorb hq (fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem live_4 : live 4 = false := by decide
theorem live_11 : live 11 = false := by decide

end C43P
