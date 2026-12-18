import CombinatorCalculusPlayground.Universality.TwinClaimP

/-!
# Stage 554: C82 and C77 are false at the TT side Θ(S (S (S S) S), S), side 1, and on the family Θ(S (S (S S) Y), Y)

Pinned from the Stage 547 (R78) prototype `probes/prototypes/stage547/lean/NotC82.lean` (R78 report §6).
τ = `S A_s B_s`, A_s = `S (S S) S`, B_s = `S (S A_s) S`; filler τ′ = `S A B`, A = `S S B_s`, B = `S (S S (S A_s)) S`
(the 12 / 19-leaf census pair, TT, irreducible). The argument p = B_s is normal, so it never shows τ; yet
`τ′ p ⟶ A p (B p) ⟶ A p (S S (S A_s) p (S p)) ⟶ A p (S p (S A_s p) (S p))` and `S A_s p = τ` is an argument.

* `not_c82`, `not_c77` — the single pair;
* `not_c82_family`, `not_c77_family` — side 1 of Θ(S (S (S S) Y), Y) for every Y with `S X Y` normal and pure;
* `theta_family` — for every normal K-free `Y`, with `X = S (S (S S) Y)`, the pair `(Θ₁ X Y, Θ₂ X Y)` satisfies TT
  (`TwinTT.tt_theta`) and both C82 and C77 fail at its side 1, so `TwinClaimP.c77At_of_TT` holds there only
  vacuously.

All [kernel]; no new hypothesis structures (C82 / C77 are the tracked `TwinClaimP` definitions, refuted here).
-/

set_option autoImplicit false

namespace NotC82
open C45 (GT Tm)
open TwinClaimP
open TwinLemmaB (UOcc sab StepY StepsY)
open TwinPStar (TArgIn)
open Term (S app)

local notation "𝕊" => (GT.S : Tm)
local infixl:90 " ⬝ " => GT.app

def As : Tm := 𝕊 ⬝ (𝕊 ⬝ 𝕊) ⬝ 𝕊
def Bs : Tm := 𝕊 ⬝ (𝕊 ⬝ As) ⬝ 𝕊
def τ : Tm := 𝕊 ⬝ As ⬝ Bs
def A : Tm := 𝕊 ⬝ 𝕊 ⬝ Bs
def B : Tm := 𝕊 ⬝ (𝕊 ⬝ 𝕊 ⬝ (𝕊 ⬝ As)) ⬝ 𝕊

/-- the side and filler are the census pair's two sides (read back as strings in the Python checks). -/
theorem shapes : τ = 𝕊 ⬝ (𝕊 ⬝ (𝕊 ⬝ 𝕊) ⬝ 𝕊) ⬝ (𝕊 ⬝ (𝕊 ⬝ (𝕊 ⬝ (𝕊 ⬝ 𝕊) ⬝ 𝕊)) ⬝ 𝕊) := rfl

theorem normal_Bs : TwinKappa.Free.Normal Bs :=
  TwinKappa.Free.nf_SAB (TwinKappa.Free.nf_SA (TwinKappa.Free.nf_SAB (TwinKappa.Free.nf_SA TwinKappa.Free.nf_S)
    TwinKappa.Free.nf_S)) TwinKappa.Free.nf_S

/-- a disjoint parallel step from a normal pure term changes nothing. -/
theorem dpar_normal {A' B' : Tm} {t t' : Tm} (h : DPar A' B' t t') :
    TwinKappa.Free.Normal t → pureS t = true → t' = t := by
  induction h with
  | refl => intro _ _; rfl
  | S_red a b c => intro hn _; exact absurd (GT.Step.S_red a b c) (hn _)
  | y_red a => intro _ hp; simp [pureS] at hp
  | @app f f' x x' _ _ ihf ihx =>
    intro hn hp
    simp only [pureS, Bool.and_eq_true] at hp
    have hf : TwinKappa.Free.Normal f := fun u s => hn _ (GT.Step.appL s)
    have hx : TwinKappa.Free.Normal x := fun u s => hn _ (GT.Step.appR s)
    rw [ihf hf hp.1, ihx hx hp.2]

theorem dparN_normal {A' B' : Tm} {n : Nat} {t w : Tm} (h : DParN A' B' n t w) (hn : TwinKappa.Free.Normal t)
    (hp : pureS t = true) : w = t := by
  induction h with
  | zero => rfl
  | snoc _ s ih => have e := ih hn hp; subst e; exact dpar_normal s hn hp

theorem not_uocc_Bs : ¬ UOcc τ Bs := by
  rintro (h | h)
  · exact absurd h (by decide)
  · have := (TwinLemmaB.targB_iff (X := τ) (w := Bs)).mpr h
    revert this; decide

/-- the three-step complete reduction of `τ′ B_s` (head redex, then two S-steps inside `B p`). -/
theorem cred3 : CRedS A B 3 (.app (sab A B) Bs)
    (A ⬝ Bs ⬝ (𝕊 ⬝ Bs ⬝ (𝕊 ⬝ As ⬝ Bs) ⬝ (𝕊 ⬝ Bs))) :=
  .snoc (.snoc (.base (.zero _)) (.app (.refl _) (.S_red _ _ _)))
    (.app (.refl _) (.app (.S_red _ _ _) (.refl _)))

theorem targ3 : TArgIn τ (A ⬝ Bs ⬝ (𝕊 ⬝ Bs ⬝ (𝕊 ⬝ As ⬝ Bs) ⬝ (𝕊 ⬝ Bs))) :=
  .right (.left (.here _))

/-- **C82 is false at this TT side** [kernel]. -/
theorem not_c82 : ¬ C82 A B τ := by
  intro h
  have hp : ∀ p, HArg (sab A B) p (.app (sab A B) Bs) → pureS p = true := by
    intro p hq
    cases hq with
    | base => rfl
    | here _ hf => exact absurd (hsp_lt hf) (Nat.lt_irrefl _)
    | left hf => exact absurd (harg_lt hf) (Nat.lt_irrefl _)
  obtain ⟨p, hq, w, hw, ho⟩ := h (.base _) hp cred3 targ3
  have hpB : p = Bs := by
    cases hq with
    | base => rfl
    | here _ hf => exact absurd (hsp_lt hf) (Nat.lt_irrefl _)
    | left hf => exact absurd (harg_lt hf) (Nat.lt_irrefl _)
  subst hpB
  rw [dparN_normal hw normal_Bs rfl] at ho
  exact not_uocc_Bs ho

/-- **C77 is false at this TT side** [kernel]: `t = y B_s` is free of `c false`, has TF (it is normal under
S-steps, y inert, and does not show τ), and reaches a term showing τ in three `R_y` steps. -/
theorem not_c77 : ¬ C77 A B τ := by
  intro h
  have hn : TwinKappa.Free.Normal ((GT.c true : Tm) ⬝ Bs) := TwinKappa.Free.nf_cA normal_Bs
  refine h ((GT.c true : Tm) ⬝ Bs) rfl ?_ ⟨A ⬝ Bs ⬝ (𝕊 ⬝ Bs ⬝ (𝕊 ⬝ As ⬝ Bs) ⬝ (𝕊 ⬝ Bs)), ?_, .inr targ3⟩
  · rintro ⟨w, hs, ho⟩
    rw [← TwinKappa.Free.Normal.steps_eq hn hs] at ho
    rcases ho with h' | h'
    · exact absurd h' (by decide)
    · have := (TwinLemmaB.targB_iff (X := τ) (w := (GT.c true : Tm) ⬝ Bs)).mpr h'
      revert this; decide
  · exact .tail (.y_red _) (.tail (.appR (.S_red _ _ _)) (.tail (.appR (.appL (.S_red _ _ _))) (.refl _)))


-- ## The family Θ(S (S (S S) Y), Y), side 1, every normal K-free Y

section Family
variable (y : Tm)
def fAs : Tm := 𝕊 ⬝ (𝕊 ⬝ 𝕊) ⬝ y
def fX : Tm := 𝕊 ⬝ fAs y
def fBs : Tm := 𝕊 ⬝ fX y ⬝ y
def fτ : Tm := 𝕊 ⬝ fAs y ⬝ fBs y
def fA : Tm := 𝕊 ⬝ y ⬝ fBs y
def fB : Tm := 𝕊 ⬝ (𝕊 ⬝ 𝕊 ⬝ fX y) ⬝ y
end Family

theorem cFree_of_pureS' : ∀ {t : Tm}, pureS t = true → cFree t = true
  | .S, _ => rfl
  | .c _, h => by cases h
  | .app f x, h => by
    simp only [pureS, Bool.and_eq_true] at h
    simp only [cFree, Bool.and_eq_true]; exact ⟨cFree_of_pureS' h.1, cFree_of_pureS' h.2⟩

theorem targ_lc {X : Tm} : ∀ {w : Tm}, TArgIn X w → TwinLemmaB.lc X < TwinLemmaB.lc w := by
  intro w h
  induction h with
  | here f => have := TwinLemmaB.lc_pos f; show _ < _ + _; omega
  | left _ ih => show _ < _ + _; omega
  | right _ ih => show _ < _ + _; omega

theorem f_not_uocc (y : Tm) : ¬ UOcc (fτ y) (fBs y) := by
  have hl : TwinLemmaB.lc (fBs y) < TwinLemmaB.lc (fτ y) := by
    have := TwinLemmaB.lc_pos (fAs y); show _ < _ + _ + _; omega
  rintro (h | h)
  · rw [h] at hl; exact Nat.lt_irrefl _ hl
  · have := targ_lc h; omega

theorem f_cred3 (y : Tm) : CRedS (fA y) (fB y) 3 (.app (sab (fA y) (fB y)) (fBs y))
    (fA y ⬝ fBs y ⬝ (𝕊 ⬝ fBs y ⬝ (fX y ⬝ fBs y) ⬝ (y ⬝ fBs y))) :=
  .snoc (.snoc (.base (.zero _)) (.app (.refl _) (.S_red _ _ _)))
    (.app (.refl _) (.app (.S_red _ _ _) (.refl _)))

/-- `X B_s = S A_s B_s = τ` is an argument (it is literally the right child of `S B_s (X B_s)`). -/
theorem f_targ3 (y : Tm) : TArgIn (fτ y) (fA y ⬝ fBs y ⬝ (𝕊 ⬝ fBs y ⬝ (fX y ⬝ fBs y) ⬝ (y ⬝ fBs y))) :=
  .right (.left (.here _))

/-- **C82 fails at side 1 of Θ(S (S (S S) Y), Y) for every Y with `S X Y` normal and pure** [kernel]. -/
theorem not_c82_family (y : Tm) (hn : TwinKappa.Free.Normal (fBs y)) (hp : pureS (fBs y) = true) :
    ¬ C82 (fA y) (fB y) (fτ y) := by
  intro h
  have hq0 : ∀ p, HArg (sab (fA y) (fB y)) p (.app (sab (fA y) (fB y)) (fBs y)) → p = fBs y := by
    intro p hq
    cases hq with
    | base => rfl
    | here _ hf => exact absurd (hsp_lt hf) (Nat.lt_irrefl _)
    | left hf => exact absurd (harg_lt hf) (Nat.lt_irrefl _)
  obtain ⟨p, hq, w, hw, ho⟩ := h (.base _) (fun p hq => (hq0 p hq) ▸ hp) (f_cred3 y) (f_targ3 y)
  have e := hq0 p hq; subst e
  rw [dparN_normal hw hn hp] at ho
  exact f_not_uocc y ho

/-- **C77 fails there too** [kernel]: `t = y B_s`. -/
theorem not_c77_family (y : Tm) (hn : TwinKappa.Free.Normal (fBs y)) (hc : cFree (fBs y) = true) :
    ¬ C77 (fA y) (fB y) (fτ y) := by
  intro h
  have hn' : TwinKappa.Free.Normal ((GT.c true : Tm) ⬝ fBs y) := TwinKappa.Free.nf_cA hn
  refine h ((GT.c true : Tm) ⬝ fBs y) (by simp [cFree, hc]) ?_
    ⟨fA y ⬝ fBs y ⬝ (𝕊 ⬝ fBs y ⬝ (fX y ⬝ fBs y) ⬝ (y ⬝ fBs y)), ?_, .inr (f_targ3 y)⟩
  · rintro ⟨w, hs, ho⟩
    rw [← TwinKappa.Free.Normal.steps_eq hn' hs] at ho
    rcases ho with h' | h'
    · cases h'
    · cases h' with
      | left h'' => cases h''
      | right h'' => exact f_not_uocc y (.inr h'')
  · exact .tail (.y_red _) (.tail (.appR (.S_red _ _ _)) (.tail (.appR (.appL (.S_red _ _ _))) (.refl _)))

/-- **At the pair level** [kernel]: for every normal K-free `Y`, with `X = S (S (S S) Y)`, the pair
`(Θ₁ X Y, Θ₂ X Y)` satisfies TT ([kernel] `TwinTT.tt_theta`) and both C82 and C77 fail at its side 1 — so
`TwinClaimP.c77At_of_TT` holds there only vacuously. -/
theorem theta_family (Y : Term) (kY : KFree Y) (nY : NormalForm Y) :
    let X := Term.app Term.S (Term.app (Term.app Term.S (Term.app Term.S Term.S)) Y)
    TwinTT.TT (TwinSchemas.Θ₁ X Y) (TwinSchemas.Θ₂ X Y) ∧
    ¬ C82At (TwinSchemas.Θ₁ X Y) (TwinSchemas.Θ₂ X Y) ∧ ¬ C77At (TwinSchemas.Θ₁ X Y) (TwinSchemas.Θ₂ X Y) := by
  intro X
  have kX : KFree X := .app .S (.app (.app .S (.app .S .S)) kY)
  have nX : NormalForm X := TwinFamilies.nf_SA (TwinFamilies.nf_SAB (TwinFamilies.nf_SA TwinFamilies.nf_S) nY)
  have hTT := TwinTT.tt_theta kX nX kY nY
  have hn₁ := TwinPP.normal_ofT (TwinSchemas.Θ₁_nf nX nY)
  have hk₁ := pureS_ofT hTT.s₁.kfree
  have e₁ : TwinPP.ofT (TwinSchemas.Θ₁ X Y) = fτ (TwinPP.ofT Y) := rfl
  have e₂ : fil (TwinSchemas.Θ₂ X Y) = (fA (TwinPP.ofT Y), fB (TwinPP.ofT Y)) := rfl
  rw [e₁] at hn₁ hk₁
  have hnB : TwinKappa.Free.Normal (fBs (TwinPP.ofT Y)) := fun u s => hn₁ _ (GT.Step.appR s)
  have hpB : pureS (fBs (TwinPP.ofT Y)) = true := by
    simp only [fτ, pureS, Bool.and_eq_true] at hk₁; exact hk₁.2
  have hcB : cFree (fBs (TwinPP.ofT Y)) = true := cFree_of_pureS' hpB
  refine ⟨hTT, ?_, ?_⟩
  · unfold C82At; rw [e₂, e₁]; exact not_c82_family _ hnB hpB
  · unfold C77At; rw [e₂, e₁]; exact not_c77_family _ hnB hcB

end NotC82
