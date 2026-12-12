--! # Stage 490: certifiability ⇒ joinability, and the normal-form case of C42 / C43 (R46 Lemmas 1, 2, 9)
-- A marked term is a `Ctx` (`Twins.lean`: `hole | S | app`; every hole stands for the same filler). Stage 445
-- (`Latent.lean`) has the marked S steps `CStep` (the rule R₀: the hole is an inert constant) and `Certified`
-- (some R₀ reduct has every hole applied). This module adds, generically (no automata):
--
-- * **The twin rule** (R_Y). A twin class is given by a *template* `N : Ctx` whose holes stand for the argument:
--   `□ x ⟶ N[x]` (`subst N x` puts `x` at every hole of `N`). `YStep N` = marked S steps + the twin rule, in any
--   context; `YCertified N C` = some R_Y reduct has every hole applied. `Certified C → YCertified N C`.
-- * **Lemma 1** (`YStep.appliedHoles`, `CStep.appliedHoles`, `YSteps.appliedHoles`): `AppliedHoles` is closed under
--   marked S steps and under the twin rule, for every template `N`.
-- * **Lemma 2** (`certified_joinable`, `ycertified_joinable`): for any fillers with `∀ v, τ₁ v ~ τ₂ v`, an R₀-certified
--   context joins the two fillings; with the twin rule, any `τ₁, τ₂` with `τᵢ a ⟶* N[a]` for all `a` (then `N` is the
--   class's rule) join on every R_Y-certified context. Instances for P1–P4 (`P1.ycertified_joinable`, …).
-- * **Lemma 9** (`nf_not_joinable₀`, `nf_not_joinable`, `nf_joinable_iff`, `nf_joinable_iff₀`): if the marked term
--   reaches a term `D` that is R_Y-normal (`ynormal D`: no S redex and no applied hole) and still has a hole, the two
--   fillings are NOT joinable, for any two distinct normal fillers of the shape `S a b` (no twin property is needed
--   in the R₀ form). So on contexts with an R_Y-normal form: joinable ⟺ certified ⟺ the normal form has no hole —
--   C42 (and C43, when the normal form is reached by R₀ steps) on the normalising stratum.
--   Since R₀ steps never erase a hole (`csteps_hasHole`), in `nf_joinable_iff₀` 'D has no hole' just means 'C has
--   no hole': on holed contexts it says that an R₀ path to an R_Y-normal form proves non-joinability (and
--   non-certification). In `nf_joinable_iff` a hole-free D can arise only when the twin rule consumes every hole.
--   R₀-normal forms that still have an APPLIED hole are not covered (they are not R_Y-normal: the twin rule fires).
-- * **Checkers** (`certCheck`, `nfCheck`, `nfCheck₀`): Gross–Knuth rounds (`gk`, `gkY`: complete development of all
--   redexes, R₀ / R_Y) with soundness theorems; kernel instances for census contexts follow.
import CombinatorCalculusPlayground.Universality.Latent

namespace Certify

open Term (K)

-- ## Templates and the twin rule

/-- `subst T x`: put `x` at every hole of the template `T`. -/
def subst : Ctx → Ctx → Ctx
  | .hole, x => x
  | .S, _ => .S
  | .app f g, x => .app (subst f x) (subst g x)

/-- Filling commutes with template substitution. -/
theorem fill_subst (T x : Ctx) (t : Term) : fill (subst T x) t = fill T (fill x t) := by
  induction T with
  | hole => rfl
  | S => rfl
  | app f g ihf ihg => simp only [subst, fill, ihf, ihg]

/-- **Marked steps with the twin rule** (R_Y): an S step, or `□ x ⟶ N[x]`, anywhere in a marked term. -/
inductive YStep (N : Ctx) : Ctx → Ctx → Prop
  | S_red (a b c : Ctx) : YStep N (.app (.app (.app .S a) b) c) (.app (.app a c) (.app b c))
  | twin (x : Ctx) : YStep N (.app .hole x) (subst N x)
  | appL {f f' x : Ctx} : YStep N f f' → YStep N (.app f x) (.app f' x)
  | appR {f x x' : Ctx} : YStep N x x' → YStep N (.app f x) (.app f x')

/-- Zero or more R_Y steps. -/
inductive YSteps (N : Ctx) : Ctx → Ctx → Prop
  | refl (C : Ctx) : YSteps N C C
  | tail {C D E : Ctx} : YStep N C D → YSteps N D E → YSteps N C E

theorem YSteps.single {N C D : Ctx} (h : YStep N C D) : YSteps N C D := .tail h (.refl D)

theorem YSteps.trans {N C D E : Ctx} (h₁ : YSteps N C D) (h₂ : YSteps N D E) : YSteps N C E := by
  induction h₁ with
  | refl => exact h₂
  | tail s _ ih => exact .tail s (ih h₂)

theorem YSteps.congL {N f f' x : Ctx} (h : YSteps N f f') : YSteps N (.app f x) (.app f' x) := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (.appL s) ih

theorem YSteps.congR {N f x x' : Ctx} (h : YSteps N x x') : YSteps N (.app f x) (.app f x') := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (.appR s) ih

theorem YSteps.congApp {N f f' x x' : Ctx} (h₁ : YSteps N f f') (h₂ : YSteps N x x') :
    YSteps N (.app f x) (.app f' x') :=
  (YSteps.congL h₁).trans (YSteps.congR h₂)

/-- Every R₀ step is an R_Y step. -/
theorem YStep.of_cstep {N C D : Ctx} (h : CStep C D) : YStep N C D := by
  induction h with
  | S_red a b c => exact .S_red a b c
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

theorem YSteps.of_csteps {N C D : Ctx} (h : CSteps C D) : YSteps N C D := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (YStep.of_cstep s) ih

/-- **Y-certified** (R_Y, G7's Y-certification): some R_Y reduct has every hole applied. -/
def YCertified (N : Ctx) (C : Ctx) : Prop := ∃ D, YSteps N C D ∧ AppliedHoles D

/-- `Cert_{R₀} ⊆ Cert_{R_Y}`. -/
theorem Certified.ycertified {N C : Ctx} (h : Certified C) : YCertified N C :=
  let ⟨D, hs, ha⟩ := h; ⟨D, YSteps.of_csteps hs, ha⟩

-- ## Lemma 1: applied holes are closed under reduction

/-- Inversion of `AppliedHoles` on an application. -/
theorem ah_inv {f x : Ctx} (h : AppliedHoles (.app f x)) : (f = .hole ∨ AppliedHoles f) ∧ AppliedHoles x := by
  cases f with
  | hole => exact ⟨Or.inl rfl, h⟩
  | S => exact ⟨Or.inr trivial, h.2⟩
  | app _ _ => exact ⟨Or.inr h.1, h.2⟩

/-- A bare hole is not applied-hole. -/
theorem ah_ne_hole {x : Ctx} (h : AppliedHoles x) : x ≠ .hole := by
  rintro rfl; exact h

/-- If `x` is applied-hole, so is every template instance `T[x]` (each hole of `T[x]` is inside a copy of `x`). -/
theorem ah_subst {x : Ctx} (hx : AppliedHoles x) : ∀ T, AppliedHoles (subst T x)
  | .hole => hx
  | .S => trivial
  | .app f g => Latent.ah_app (Or.inr (ah_subst hx f)) (ah_subst hx g)

/-- No step starts at a bare hole. -/
theorem YStep.not_hole {N D : Ctx} : ¬ YStep N .hole D := fun h => by cases h

/-- **Lemma 1** (R46): applied holes are closed under R_Y steps (marked S steps and the twin rule), for every
template `N`. An applied hole `□ a` is never inside a redex pattern's spine except as the twin redex itself, whose
contractum `N[a]` is applied-hole when `a` is. -/
theorem YStep.appliedHoles {N C D : Ctx} (h : YStep N C D) (hC : AppliedHoles C) : AppliedHoles D := by
  induction h with
  | S_red a b c =>
    obtain ⟨hab, hc⟩ := ah_inv hC
    rcases hab with hab | hab
    · cases hab
    obtain ⟨ha', hb⟩ := ah_inv hab
    rcases ha' with ha' | ha'
    · cases ha'
    obtain ⟨-, ha⟩ := ah_inv ha'
    exact Latent.ah_app (Or.inr (Latent.ah_app (Or.inr ha) hc)) (Latent.ah_app (Or.inr hb) hc)
  | twin x => exact ah_subst (show AppliedHoles x from hC) N
  | appL s ih =>
    obtain ⟨hf, hx⟩ := ah_inv hC
    rcases hf with rfl | hf
    · exact absurd s YStep.not_hole
    · exact Latent.ah_app (Or.inr (ih hf)) hx
  | appR _ ih =>
    obtain ⟨hf, hx⟩ := ah_inv hC
    exact Latent.ah_app hf (ih hx)

/-- Lemma 1 for many R_Y steps. -/
theorem YSteps.appliedHoles {N C D : Ctx} (h : YSteps N C D) (hC : AppliedHoles C) : AppliedHoles D := by
  induction h with
  | refl => exact hC
  | tail s _ ih => exact ih (s.appliedHoles hC)

/-- Lemma 1 for marked S steps (R₀). -/
theorem CStep.appliedHoles {C D : Ctx} (h : CStep C D) (hC : AppliedHoles C) : AppliedHoles D :=
  (YStep.of_cstep (N := .S) h).appliedHoles hC

/-- Lemma 1 for many marked S steps (R₀). -/
theorem CSteps.appliedHoles {C D : Ctx} (h : CSteps C D) (hC : AppliedHoles C) : AppliedHoles D :=
  (YSteps.of_csteps (N := .S) h).appliedHoles hC

-- ## Lemma 2: certifiable ⇒ joinable

/-- **Applied-hole fillings join** for any fillers that join under every application (`twin_fill_joinable`,
generic in the filler pair). -/
theorem fill_joinable_of_app {τ₁ τ₂ : Term} (hτ : ∀ v, Joinable (Term.app τ₁ v) (Term.app τ₂ v)) :
    ∀ C : Ctx, AppliedHoles C → Joinable (fill C τ₁) (fill C τ₂)
  | .hole, h => h.elim
  | .S, _ => Joinable.of_steps (Steps.refl _)
  | .app .hole x, h =>
    Joinable.trans (Joinable.congApp (Joinable.of_steps (Steps.refl τ₁)) (fill_joinable_of_app hτ x h))
      (hτ (fill x τ₂))
  | .app .S x, h => Joinable.congApp (Joinable.of_steps (Steps.refl _)) (fill_joinable_of_app hτ x h.2)
  | .app (.app f₁ f₂) x, h =>
    Joinable.congApp (fill_joinable_of_app hτ (.app f₁ f₂) h.1) (fill_joinable_of_app hτ x h.2)

/-- An R_Y step survives filling with any `τ` whose application reduces to the template: `τ a ⟶* N[a]`. -/
theorem YStep.fill {N C D : Ctx} {τ : Term} (hτ : ∀ a, Term.app τ a ⟶* fill N a) (h : YStep N C D) :
    fill C τ ⟶* fill D τ := by
  induction h with
  | S_red a b c => exact Steps.single (Step.S_red _ _ _)
  | twin x => rw [fill_subst]; exact hτ _
  | appL _ ih => exact Steps.congL ih
  | appR _ ih => exact Steps.congR ih

/-- Many R_Y steps survive filling. -/
theorem YSteps.fill {N C D : Ctx} {τ : Term} (hτ : ∀ a, Term.app τ a ⟶* fill N a) (h : YSteps N C D) :
    fill C τ ⟶* fill D τ := by
  induction h with
  | refl => exact Steps.refl _
  | tail s _ ih => exact (s.fill hτ).trans ih

/-- **Lemma 2, R₀ form (C43's easy direction), generic**: a certified context joins any two fillers that join under
every application (`twin_certified_joinable` for an arbitrary filler pair). -/
theorem certified_joinable {τ₁ τ₂ : Term} (hτ : ∀ v, Joinable (Term.app τ₁ v) (Term.app τ₂ v)) {C : Ctx}
    (h : Certified C) : Joinable (fill C τ₁) (fill C τ₂) := by
  obtain ⟨D, hs, ha⟩ := h
  obtain ⟨w, h₁, h₂⟩ := fill_joinable_of_app hτ D ha
  exact ⟨w, (hs.fill τ₁).trans h₁, (hs.fill τ₂).trans h₂⟩

/-- **Lemma 2, R_Y form (C42's easy direction), generic**: if `τ₁ a ⟶* N[a] ⟵* τ₂ a` for every `a`, every
Y-certified context (certified with the twin rule `□ x ⟶ N[x]`) joins the two fillings. -/
theorem ycertified_joinable {N : Ctx} {τ₁ τ₂ : Term} (h₁ : ∀ a, Term.app τ₁ a ⟶* fill N a)
    (h₂ : ∀ a, Term.app τ₂ a ⟶* fill N a) {C : Ctx} (h : YCertified N C) :
    Joinable (fill C τ₁) (fill C τ₂) := by
  obtain ⟨D, hs, ha⟩ := h
  obtain ⟨w, hw₁, hw₂⟩ := fill_joinable_of_app (fun v => ⟨fill N v, h₁ v, h₂ v⟩) D ha
  exact ⟨w, (hs.fill h₁).trans hw₁, (hs.fill h₂).trans hw₂⟩

-- ## Lemma 9: the normal-form case

/-- Is `C` a bare hole? -/
def isHole : Ctx → Bool
  | .hole => true
  | _ => false

/-- Is `C` a two-argument S spine `S a b` (so `C c` is an S redex)? -/
def isS2 : Ctx → Bool
  | .app (.app .S _) _ => true
  | _ => false

/-- **R_Y-normal**: no S redex and no applied hole anywhere (so every hole is unapplied; for every twin template
the twin rule cannot fire either). -/
def ynormal : Ctx → Bool
  | .hole => true
  | .S => true
  | .app f x => !isHole f && !isS2 f && ynormal f && ynormal x

/-- Does `C` contain a hole? -/
def hasHole : Ctx → Bool
  | .hole => true
  | .S => false
  | .app f x => hasHole f || hasHole x

/-- A hole-free context is (vacuously) applied-hole. -/
theorem ah_of_hasHole_false : ∀ {C : Ctx}, hasHole C = false → AppliedHoles C
  | .hole, h => by simp [hasHole] at h
  | .S, _ => trivial
  | .app f x, h => by
    simp only [hasHole, Bool.or_eq_false_iff] at h
    exact Latent.ah_app (Or.inr (ah_of_hasHole_false h.1)) (ah_of_hasHole_false h.2)

/-- An R_Y-normal marked term has no marked S step. -/
theorem ynormal_no_cstep : ∀ {C D : Ctx}, ynormal C = true → ¬ CStep C D := by
  intro C D hC h
  induction h with
  | S_red a b c => simp [ynormal, isS2] at hC
  | appL _ ih =>
    simp only [ynormal, Bool.and_eq_true] at hC
    exact ih hC.1.2
  | appR _ ih =>
    simp only [ynormal, Bool.and_eq_true] at hC
    exact ih hC.2

/-- **Redex bijection** (R46 Lemma 9): filling an R_Y-normal marked term with a normal filler of the shape `S a b`
gives a normal term. A redex whose head `S` is inside a copy of the filler would be inside the (normal) filler or be
`(S a b) c`, the image of an applied hole; a redex whose head `S` is the term's own would be a marked S redex. -/
theorem fill_normal {a b : Term} (hτ : NormalForm (Term.app (Term.app Term.S a) b)) :
    ∀ D : Ctx, ynormal D = true → NormalForm (fill D (Term.app (Term.app Term.S a) b))
  | .hole, _ => hτ
  | .S, _ => by rintro ⟨u, h⟩; cases h
  | .app f x, hD => by
    simp only [ynormal, Bool.and_eq_true, Bool.not_eq_true'] at hD
    obtain ⟨⟨⟨hfh, hfs⟩, hf⟩, hx⟩ := hD
    have ihf := fill_normal hτ f hf
    have ihx := fill_normal hτ x hx
    rintro ⟨u, h⟩
    simp only [fill] at h
    generalize hF : fill f (Term.app (Term.app Term.S a) b) = F at h ihf
    generalize hX : fill x (Term.app (Term.app Term.S a) b) = X at h ihx
    cases h with
    | K_red p q =>
      match f, hF with
      | .app (.app .hole _) _, hF => simp [fill] at hF
      | .app (.app .S _) _, hF => simp [fill] at hF
      | .app (.app (.app _ _) _) _, hF => simp [fill] at hF
      | .app .hole _, hF => simp [fill] at hF
      | .app .S _, hF => simp [fill] at hF
      | .S, hF => simp [fill] at hF
      | .hole, hF => simp [isHole] at hfh
    | S_red p q r =>
      match f, hF with
      | .app (.app .hole _) _, hF => simp [fill] at hF
      | .app (.app .S _) _, hF => simp [isS2] at hfs
      | .app (.app (.app _ _) _) _, hF => simp [fill] at hF
      | .app .hole _, hF => simp [fill] at hF
      | .app .S _, hF => simp [fill] at hF
      | .S, hF => simp [fill] at hF
      | .hole, hF => simp [isHole] at hfh
    | appL s => exact ihf ⟨_, s⟩
    | appR s => exact ihx ⟨_, s⟩

/-- Distinct fillers give distinct fillings of a context that has a hole. -/
theorem fill_ne {τ₁ τ₂ : Term} (hne : τ₁ ≠ τ₂) : ∀ D : Ctx, hasHole D = true → fill D τ₁ ≠ fill D τ₂
  | .hole, _ => hne
  | .S, h => by simp [hasHole] at h
  | .app f x, h => by
    simp only [hasHole, Bool.or_eq_true] at h
    intro he
    simp only [fill, Term.app.injEq] at he
    rcases h with h | h
    · exact fill_ne hne f h he.1
    · exact fill_ne hne x h he.2

/-- Two normal forms reachable from joinable terms are equal (confluence). -/
theorem nf_eq_of_joinable {t₁ t₂ n₁ n₂ : Term} (h : Joinable t₁ t₂) (h₁ : t₁ ⟶* n₁) (h₂ : t₂ ⟶* n₂)
    (hn₁ : NormalForm n₁) (hn₂ : NormalForm n₂) : n₁ = n₂ :=
  have j : Joinable n₁ n₂ := ((Joinable.of_steps h₁).symm.trans h).trans (Joinable.of_steps h₂)
  hn₂.steps_eq (j.steps_nf (Steps.refl _) hn₁)

/-- The shape of a twin: a two-argument S spine `S a b` (R46 review M1: twins are necessarily of this form). -/
def IsS2 (τ : Term) : Prop := ∃ a b, τ = Term.app (Term.app Term.S a) b

/-- `fill_normal` for any normal filler of the shape `S a b`. -/
theorem fill_normal' {τ : Term} (hS : IsS2 τ) (hτ : NormalForm τ) (D : Ctx) (hD : ynormal D = true) :
    NormalForm (fill D τ) := by
  obtain ⟨a, b, rfl⟩ := hS
  exact fill_normal hτ D hD

/-- **Lemma 9, separation (R₀ reduction, generic)**: if the marked term reduces by marked S steps to an R_Y-normal
`D` that still has a hole, then the fillings with any two DISTINCT normal fillers of the shape `S a b` are not
joinable. (No twin property is used: the two fillings of `D` are distinct normal forms.) -/
theorem nf_not_joinable₀ {τ₁ τ₂ : Term} (hS₁ : IsS2 τ₁) (hS₂ : IsS2 τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hne : τ₁ ≠ τ₂)
    {C D : Ctx} (hs : CSteps C D) (hD : ynormal D = true) (hh : hasHole D = true) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) :=
  fun hj => fill_ne hne D hh
    (nf_eq_of_joinable hj (hs.fill _) (hs.fill _) (fill_normal' hS₁ hn₁ D hD) (fill_normal' hS₂ hn₂ D hD))

/-- **Lemma 9, separation (R_Y reduction, generic)**: the same with the twin rule allowed on the way to `D`, for
fillers whose applications reduce to the template (`τᵢ a ⟶* N[a]`). -/
theorem nf_not_joinable {N : Ctx} {τ₁ τ₂ : Term} (h₁ : ∀ a, Term.app τ₁ a ⟶* fill N a)
    (h₂ : ∀ a, Term.app τ₂ a ⟶* fill N a) (hS₁ : IsS2 τ₁) (hS₂ : IsS2 τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hne : τ₁ ≠ τ₂)
    {C D : Ctx} (hs : YSteps N C D) (hD : ynormal D = true) (hh : hasHole D = true) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) :=
  fun hj => fill_ne hne D hh
    (nf_eq_of_joinable hj (hs.fill h₁) (hs.fill h₂) (fill_normal' hS₁ hn₁ D hD) (fill_normal' hS₂ hn₂ D hD))

/-- **Lemma 9 (C42 on R_Y-normalising contexts)**: if the marked term has an R_Y-normal form `D` (reached with
the twin rule), then the twin fillings join iff the context is Y-certified iff `D` has no hole. -/
theorem nf_joinable_iff {N : Ctx} {τ₁ τ₂ : Term} (h₁ : ∀ a, Term.app τ₁ a ⟶* fill N a)
    (h₂ : ∀ a, Term.app τ₂ a ⟶* fill N a) (hS₁ : IsS2 τ₁) (hS₂ : IsS2 τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hne : τ₁ ≠ τ₂)
    {C D : Ctx} (hs : YSteps N C D) (hD : ynormal D = true) :
    (Joinable (fill C τ₁) (fill C τ₂) ↔ YCertified N C) ∧ (YCertified N C ↔ hasHole D = false) := by
  have hc : hasHole D = false → YCertified N C := fun h => ⟨D, hs, ah_of_hasHole_false h⟩
  have hj : Joinable (fill C τ₁) (fill C τ₂) → hasHole D = false := fun hj => by
    cases hh : hasHole D
    · rfl
    · exact absurd hj (nf_not_joinable h₁ h₂ hS₁ hS₂ hn₁ hn₂ hne hs hD hh)
  exact ⟨⟨fun h => hc (hj h), ycertified_joinable h₁ h₂⟩,
    ⟨fun h => hj (ycertified_joinable h₁ h₂ h), hc⟩⟩

/-- **Lemma 9 (C43 on R₀-normalising contexts)**: if the marked term reaches an R_Y-normal `D` by marked S steps
alone, then for any two distinct normal fillers `S a b` that join under every application, the fillings join iff
the context is certified (R₀, Stage 445's `Certified`) iff `D` has no hole. -/
theorem nf_joinable_iff₀ {τ₁ τ₂ : Term} (hτ : ∀ v, Joinable (Term.app τ₁ v) (Term.app τ₂ v))
    (hS₁ : IsS2 τ₁) (hS₂ : IsS2 τ₂) (hn₁ : NormalForm τ₁) (hn₂ : NormalForm τ₂) (hne : τ₁ ≠ τ₂)
    {C D : Ctx} (hs : CSteps C D) (hD : ynormal D = true) :
    (Joinable (fill C τ₁) (fill C τ₂) ↔ Certified C) ∧ (Certified C ↔ hasHole D = false) := by
  have hc : hasHole D = false → Certified C := fun h => ⟨D, hs, ah_of_hasHole_false h⟩
  have hj : Joinable (fill C τ₁) (fill C τ₂) → hasHole D = false := fun hj => by
    cases hh : hasHole D
    · rfl
    · exact absurd hj (nf_not_joinable₀ hS₁ hS₂ hn₁ hn₂ hne hs hD hh)
  exact ⟨⟨fun h => hc (hj h), certified_joinable hτ⟩, ⟨fun h => hj (certified_joinable hτ h), hc⟩⟩

/-- One marked S step never erases a hole (S duplicates and never drops an argument). -/
theorem cstep_hasHole {C D : Ctx} (h : CStep C D) (hC : hasHole C = true) : hasHole D = true := by
  induction h with
  | S_red a b c => simp_all [hasHole]; rcases hC with (h | h) | h <;> simp [h]
  | appL _ ih =>
    simp only [hasHole, Bool.or_eq_true] at hC ⊢
    rcases hC with h | h
    · exact .inl (ih h)
    · exact .inr h
  | appR _ ih =>
    simp only [hasHole, Bool.or_eq_true] at hC ⊢
    rcases hC with h | h
    · exact .inl h
    · exact .inr (ih h)

/-- **R₀ never erases a hole.** Hence in `nf_joinable_iff₀` "`D` has no hole" just means "`C` has no hole". -/
theorem csteps_hasHole {C D : Ctx} (h : CSteps C D) (hC : hasHole C = true) : hasHole D = true := by
  induction h with
  | refl => exact hC
  | tail s _ ih => exact ih (cstep_hasHole s hC)

-- ## Checkers: Gross–Knuth rounds (complete developments), sound for `Certified` and Lemma 9

/-- The Boolean `AppliedHoles`. -/
def appliedHoles : Ctx → Bool
  | .hole => false
  | .S => true
  | .app .hole x => appliedHoles x
  | .app f x => appliedHoles f && appliedHoles x

theorem appliedHoles_iff : ∀ C : Ctx, appliedHoles C = true ↔ AppliedHoles C
  | .hole => by simp [appliedHoles, AppliedHoles]
  | .S => by simp [appliedHoles, AppliedHoles]
  | .app .hole x => by simp only [appliedHoles, AppliedHoles]; exact appliedHoles_iff x
  | .app .S x => by
    simp only [appliedHoles, AppliedHoles, Bool.and_eq_true, appliedHoles_iff x]
  | .app (.app f g) x => by
    simp only [appliedHoles, Bool.and_eq_true, appliedHoles_iff (.app f g), appliedHoles_iff x]; rfl

/-- **One Gross–Knuth round for R₀**: contract every S redex of `C` (complete development; holes inert). -/
def gk : Ctx → Ctx
  | .app (.app (.app .S a) b) c => .app (.app (gk a) (gk c)) (.app (gk b) (gk c))
  | .app f x => .app (gk f) (gk x)
  | C => C

/-- A Gross–Knuth round is a marked reduction. -/
theorem csteps_gk : ∀ C : Ctx, CSteps C (gk C)
  | .hole => by simp only [gk]; exact .refl _
  | .S => by simp only [gk]; exact .refl _
  | .app (.app (.app .S a) b) c => by
    simp only [gk]
    exact (CSteps.congApp (CSteps.congApp (CSteps.congR (csteps_gk a)) (csteps_gk b)) (csteps_gk c)).trans
      (CSteps.single (CStep.S_red _ _ _))
  | .app .hole x => by simp only [gk]; exact CSteps.congR (csteps_gk x)
  | .app .S x => by simp only [gk]; exact CSteps.congR (csteps_gk x)
  | .app (.app .hole g) x => by
    simp only [gk]; exact CSteps.congApp (csteps_gk (.app .hole g)) (csteps_gk x)
  | .app (.app .S g) x => by
    simp only [gk]; exact CSteps.congApp (csteps_gk (.app .S g)) (csteps_gk x)
  | .app (.app (.app .hole g₁) g₂) x => by
    simp only [gk]; exact CSteps.congApp (csteps_gk (.app (.app .hole g₁) g₂)) (csteps_gk x)
  | .app (.app (.app (.app h₁ h₂) g₁) g₂) x => by
    simp only [gk]; exact CSteps.congApp (csteps_gk (.app (.app (.app h₁ h₂) g₁) g₂)) (csteps_gk x)

/-- **One Gross–Knuth round for R_Y**: contract every S redex and every twin redex `□ x` (to `N[x]`). -/
def gkY (N : Ctx) : Ctx → Ctx
  | .app (.app (.app .S a) b) c => .app (.app (gkY N a) (gkY N c)) (.app (gkY N b) (gkY N c))
  | .app .hole x => subst N (gkY N x)
  | .app f x => .app (gkY N f) (gkY N x)
  | C => C

/-- A Gross–Knuth R_Y round is an R_Y reduction. -/
theorem ysteps_gkY (N : Ctx) : ∀ C : Ctx, YSteps N C (gkY N C)
  | .hole => by simp only [gkY]; exact .refl _
  | .S => by simp only [gkY]; exact .refl _
  | .app (.app (.app .S a) b) c => by
    simp only [gkY]
    exact (YSteps.congApp (YSteps.congApp (YSteps.congR (ysteps_gkY N a)) (ysteps_gkY N b))
      (ysteps_gkY N c)).trans (YSteps.single (YStep.S_red _ _ _))
  | .app .hole x => by
    simp only [gkY]; exact (YSteps.congR (ysteps_gkY N x)).trans (YSteps.single (YStep.twin _))
  | .app .S x => by simp only [gkY]; exact YSteps.congR (ysteps_gkY N x)
  | .app (.app .hole g) x => by
    simp only [gkY]; exact YSteps.congApp (ysteps_gkY N (.app .hole g)) (ysteps_gkY N x)
  | .app (.app .S g) x => by
    simp only [gkY]; exact YSteps.congApp (ysteps_gkY N (.app .S g)) (ysteps_gkY N x)
  | .app (.app (.app .hole g₁) g₂) x => by
    simp only [gkY]; exact YSteps.congApp (ysteps_gkY N (.app (.app .hole g₁) g₂)) (ysteps_gkY N x)
  | .app (.app (.app (.app h₁ h₂) g₁) g₂) x => by
    simp only [gkY]; exact YSteps.congApp (ysteps_gkY N (.app (.app (.app h₁ h₂) g₁) g₂)) (ysteps_gkY N x)

/-- `certCheck n C`: some of the first `n` Gross–Knuth rounds of `C` (R₀) has every hole applied. -/
def certCheck : Nat → Ctx → Bool
  | 0, C => appliedHoles C
  | n + 1, C => appliedHoles C || certCheck n (gk C)

/-- **`certCheck` is sound**: it certifies (Stage 445's `Certified`). -/
theorem certCheck_sound : ∀ (n : Nat) (C : Ctx), certCheck n C = true → Certified C
  | 0, C, h => ⟨C, .refl _, (appliedHoles_iff C).1 h⟩
  | n + 1, C, h => by
    simp only [certCheck, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨C, .refl _, (appliedHoles_iff C).1 h⟩
    · obtain ⟨D, hs, ha⟩ := certCheck_sound n _ h
      exact ⟨D, (csteps_gk C).trans hs, ha⟩

/-- `ycertCheck N n C`: the same with R_Y rounds. -/
def ycertCheck (N : Ctx) : Nat → Ctx → Bool
  | 0, C => appliedHoles C
  | n + 1, C => appliedHoles C || ycertCheck N n (gkY N C)

theorem ycertCheck_sound (N : Ctx) : ∀ (n : Nat) (C : Ctx), ycertCheck N n C = true → YCertified N C
  | 0, C, h => ⟨C, .refl _, (appliedHoles_iff C).1 h⟩
  | n + 1, C, h => by
    simp only [ycertCheck, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨C, .refl _, (appliedHoles_iff C).1 h⟩
    · obtain ⟨D, hs, ha⟩ := ycertCheck_sound N n _ h
      exact ⟨D, (ysteps_gkY N C).trans hs, ha⟩

/-- `NfSep N C`: `C` reaches (R_Y) an R_Y-normal marked term that still has a hole — Lemma 9's hypothesis. -/
def NfSep (N : Ctx) (C : Ctx) : Prop := ∃ D, YSteps N C D ∧ ynormal D = true ∧ hasHole D = true

/-- `NfSep₀ C`: the same with R₀ steps only. -/
def NfSep₀ (C : Ctx) : Prop := ∃ D, CSteps C D ∧ ynormal D = true ∧ hasHole D = true

/-- `nfCheck N n C`: some of the first `n` R_Y Gross–Knuth rounds of `C` is R_Y-normal with a hole. -/
def nfCheck (N : Ctx) : Nat → Ctx → Bool
  | 0, C => ynormal C && hasHole C
  | n + 1, C => (ynormal C && hasHole C) || nfCheck N n (gkY N C)

theorem nfCheck_sound (N : Ctx) : ∀ (n : Nat) (C : Ctx), nfCheck N n C = true → NfSep N C
  | 0, C, h => by
    simp only [nfCheck, Bool.and_eq_true] at h
    exact ⟨C, .refl _, h.1, h.2⟩
  | n + 1, C, h => by
    simp only [nfCheck, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact ⟨C, .refl _, h.1, h.2⟩
    · obtain ⟨D, hs, hD⟩ := nfCheck_sound N n _ h
      exact ⟨D, (ysteps_gkY N C).trans hs, hD⟩

/-- `nfCheck₀ n C`: the same with R₀ rounds. -/
def nfCheck₀ : Nat → Ctx → Bool
  | 0, C => ynormal C && hasHole C
  | n + 1, C => (ynormal C && hasHole C) || nfCheck₀ n (gk C)

theorem nfCheck₀_sound : ∀ (n : Nat) (C : Ctx), nfCheck₀ n C = true → NfSep₀ C
  | 0, C, h => by
    simp only [nfCheck₀, Bool.and_eq_true] at h
    exact ⟨C, .refl _, h.1, h.2⟩
  | n + 1, C, h => by
    simp only [nfCheck₀, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · exact ⟨C, .refl _, h.1, h.2⟩
    · obtain ⟨D, hs, hD⟩ := nfCheck₀_sound n _ h
      exact ⟨D, (csteps_gk C).trans hs, hD⟩

-- ## The four twin classes (P1–P4, `Twins.lean`)
-- Each class's rule `□ x ⟶ N[x]` is given by a template whose holes are the argument (`fill T a = twinN a`, by
-- `rfl`); the twin application lemmas are exactly the hypotheses of the generic theorems. All four twins have the
-- shape `S a b` and are normal.

namespace P1

/-- P1's twin rule as a template: `fill T a = twinN a`. -/
def T : Ctx :=
  (.app (.app .hole (.app (.app .hole (.app .S .hole)) (.app (.app .S .hole) (.app .S .hole)))) (.app (.app .hole (.app (.app .hole (.app .S .hole)) (.app (.app .S .hole) (.app .S .hole)))) (.app (.app .S .hole) (.app (.app .hole (.app .S .hole)) (.app (.app .S .hole) (.app .S .hole))))))

theorem fill_T (a : Term) : fill T a = twinN a := rfl

/-- **Lemma 2 for P1**: Y-certified (twin rule allowed) ⇒ the P1 fillings join. -/
theorem ycertified_joinable {C : Ctx} (h : YCertified T C) : Joinable (fill C twin₁) (fill C twin₂) :=
  Certify.ycertified_joinable twin₁_app twin₂_app h

/-- **Lemma 2 for P1, R₀ form**: certified ⇒ the P1 fillings join. -/
theorem certified_joinable {C : Ctx} (h : Certified C) : Joinable (fill C twin₁) (fill C twin₂) :=
  ycertified_joinable (Certified.ycertified h)

/-- **Lemma 9 for P1**: an R_Y-normal reduct with a hole separates the P1 fillings. -/
theorem nf_not_joinable {C D : Ctx} (hs : YSteps T C D) (hD : ynormal D = true) (hh : hasHole D = true) :
    ¬ Joinable (fill C twin₁) (fill C twin₂) :=
  Certify.nf_not_joinable twin₁_app twin₂_app ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ twin₁_nf twin₂_nf (by decide) hs hD hh

/-- **Lemma 9 for P1, iff form** (C42 on R_Y-normalising contexts). -/
theorem nf_joinable_iff {C D : Ctx} (hs : YSteps T C D) (hD : ynormal D = true) :
    (Joinable (fill C twin₁) (fill C twin₂) ↔ YCertified T C) ∧ (YCertified T C ↔ hasHole D = false) :=
  Certify.nf_joinable_iff twin₁_app twin₂_app ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ twin₁_nf twin₂_nf (by decide) hs hD

/-- `NfSep` separates the P1 fillings. -/
theorem nfSep_not_joinable {C : Ctx} (h : NfSep T C) : ¬ Joinable (fill C twin₁) (fill C twin₂) :=
  let ⟨_, hs, hD, hh⟩ := h; nf_not_joinable hs hD hh

/-- `NfSep₀` (R₀ steps only) separates the P1 fillings. -/
theorem nfSep₀_not_joinable {C : Ctx} (h : NfSep₀ C) : ¬ Joinable (fill C twin₁) (fill C twin₂) :=
  let ⟨_, hs, hD, hh⟩ := h; nf_not_joinable (YSteps.of_csteps hs) hD hh

/-- On `NfSep` contexts the context is not Y-certified (Lemma 2's contrapositive). -/
theorem nfSep_not_ycertified {C : Ctx} (h : NfSep T C) : ¬ YCertified T C :=
  fun hc => nfSep_not_joinable h (ycertified_joinable hc)

/-- On `NfSep₀` contexts the context is not certified (R₀; Lemma 2's contrapositive). -/
theorem nfSep₀_not_certified {C : Ctx} (h : NfSep₀ C) : ¬ Certified C :=
  fun hc => nfSep₀_not_joinable h (certified_joinable hc)

end P1

namespace P2

/-- P2's twin rule as a template: `fill T a = twinP2N a`. -/
def T : Ctx :=
  (.app (.app .hole (.app (.app .hole (.app .S .hole)) (.app (.app .S (.app .S .hole)) (.app .hole (.app .S .hole))))) (.app (.app .hole (.app (.app .hole (.app .S .hole)) (.app (.app .hole (.app .S .hole)) (.app (.app .S (.app .S .hole)) (.app .hole (.app .S .hole)))))) (.app (.app (.app .hole (.app .S .hole)) (.app (.app .S (.app .S .hole)) (.app .hole (.app .S .hole)))) (.app (.app .hole (.app .S .hole)) (.app (.app .hole (.app .S .hole)) (.app (.app .S (.app .S .hole)) (.app .hole (.app .S .hole))))))))

theorem fill_T (a : Term) : fill T a = twinP2N a := rfl

/-- **Lemma 2 for P2**: Y-certified (twin rule allowed) ⇒ the P2 fillings join. -/
theorem ycertified_joinable {C : Ctx} (h : YCertified T C) : Joinable (fill C twinP2₁) (fill C twinP2₂) :=
  Certify.ycertified_joinable twinP2₁_app twinP2₂_app h

/-- **Lemma 2 for P2, R₀ form**: certified ⇒ the P2 fillings join. -/
theorem certified_joinable {C : Ctx} (h : Certified C) : Joinable (fill C twinP2₁) (fill C twinP2₂) :=
  ycertified_joinable (Certified.ycertified h)

/-- **Lemma 9 for P2**: an R_Y-normal reduct with a hole separates the P2 fillings. -/
theorem nf_not_joinable {C D : Ctx} (hs : YSteps T C D) (hD : ynormal D = true) (hh : hasHole D = true) :
    ¬ Joinable (fill C twinP2₁) (fill C twinP2₂) :=
  Certify.nf_not_joinable twinP2₁_app twinP2₂_app ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (stepOnce_none_normal rfl) (stepOnce_none_normal rfl) (by decide) hs hD hh

/-- **Lemma 9 for P2, iff form** (C42 on R_Y-normalising contexts). -/
theorem nf_joinable_iff {C D : Ctx} (hs : YSteps T C D) (hD : ynormal D = true) :
    (Joinable (fill C twinP2₁) (fill C twinP2₂) ↔ YCertified T C) ∧ (YCertified T C ↔ hasHole D = false) :=
  Certify.nf_joinable_iff twinP2₁_app twinP2₂_app ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (stepOnce_none_normal rfl) (stepOnce_none_normal rfl) (by decide) hs hD

/-- `NfSep` separates the P2 fillings. -/
theorem nfSep_not_joinable {C : Ctx} (h : NfSep T C) : ¬ Joinable (fill C twinP2₁) (fill C twinP2₂) :=
  let ⟨_, hs, hD, hh⟩ := h; nf_not_joinable hs hD hh

/-- `NfSep₀` (R₀ steps only) separates the P2 fillings. -/
theorem nfSep₀_not_joinable {C : Ctx} (h : NfSep₀ C) : ¬ Joinable (fill C twinP2₁) (fill C twinP2₂) :=
  let ⟨_, hs, hD, hh⟩ := h; nf_not_joinable (YSteps.of_csteps hs) hD hh

/-- On `NfSep` contexts the context is not Y-certified (Lemma 2's contrapositive). -/
theorem nfSep_not_ycertified {C : Ctx} (h : NfSep T C) : ¬ YCertified T C :=
  fun hc => nfSep_not_joinable h (ycertified_joinable hc)

/-- On `NfSep₀` contexts the context is not certified (R₀; Lemma 2's contrapositive). -/
theorem nfSep₀_not_certified {C : Ctx} (h : NfSep₀ C) : ¬ Certified C :=
  fun hc => nfSep₀_not_joinable h (certified_joinable hc)

end P2

namespace P3

/-- P3's twin rule as a template: `fill T a = twinP3N a`. -/
def T : Ctx :=
  (.app (.app (.app .hole (.app (.app .hole (.app (.app .S .S) .hole)) (.app (.app .S .hole) (.app (.app .S .S) .hole)))) (.app (.app .S (.app (.app .hole (.app (.app .S .S) .hole)) (.app (.app .S .hole) (.app (.app .S .S) .hole)))) (.app .hole (.app (.app .hole (.app (.app .S .S) .hole)) (.app (.app .S .hole) (.app (.app .S .S) .hole)))))) (.app (.app .hole (.app (.app .S .hole) (.app (.app .S .S) .hole))) (.app (.app .hole (.app (.app .S .S) .hole)) (.app (.app .S .hole) (.app (.app .S .S) .hole)))))

theorem fill_T (a : Term) : fill T a = twinP3N a := rfl

/-- **Lemma 2 for P3**: Y-certified (twin rule allowed) ⇒ the P3 fillings join. -/
theorem ycertified_joinable {C : Ctx} (h : YCertified T C) : Joinable (fill C twinP3₁) (fill C twinP3₂) :=
  Certify.ycertified_joinable twinP3₁_app twinP3₂_app h

/-- **Lemma 2 for P3, R₀ form**: certified ⇒ the P3 fillings join. -/
theorem certified_joinable {C : Ctx} (h : Certified C) : Joinable (fill C twinP3₁) (fill C twinP3₂) :=
  ycertified_joinable (Certified.ycertified h)

/-- **Lemma 9 for P3**: an R_Y-normal reduct with a hole separates the P3 fillings. -/
theorem nf_not_joinable {C D : Ctx} (hs : YSteps T C D) (hD : ynormal D = true) (hh : hasHole D = true) :
    ¬ Joinable (fill C twinP3₁) (fill C twinP3₂) :=
  Certify.nf_not_joinable twinP3₁_app twinP3₂_app ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (stepOnce_none_normal rfl) (stepOnce_none_normal rfl) (by decide) hs hD hh

/-- **Lemma 9 for P3, iff form** (C42 on R_Y-normalising contexts). -/
theorem nf_joinable_iff {C D : Ctx} (hs : YSteps T C D) (hD : ynormal D = true) :
    (Joinable (fill C twinP3₁) (fill C twinP3₂) ↔ YCertified T C) ∧ (YCertified T C ↔ hasHole D = false) :=
  Certify.nf_joinable_iff twinP3₁_app twinP3₂_app ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (stepOnce_none_normal rfl) (stepOnce_none_normal rfl) (by decide) hs hD

/-- `NfSep` separates the P3 fillings. -/
theorem nfSep_not_joinable {C : Ctx} (h : NfSep T C) : ¬ Joinable (fill C twinP3₁) (fill C twinP3₂) :=
  let ⟨_, hs, hD, hh⟩ := h; nf_not_joinable hs hD hh

/-- `NfSep₀` (R₀ steps only) separates the P3 fillings. -/
theorem nfSep₀_not_joinable {C : Ctx} (h : NfSep₀ C) : ¬ Joinable (fill C twinP3₁) (fill C twinP3₂) :=
  let ⟨_, hs, hD, hh⟩ := h; nf_not_joinable (YSteps.of_csteps hs) hD hh

/-- On `NfSep` contexts the context is not Y-certified (Lemma 2's contrapositive). -/
theorem nfSep_not_ycertified {C : Ctx} (h : NfSep T C) : ¬ YCertified T C :=
  fun hc => nfSep_not_joinable h (ycertified_joinable hc)

/-- On `NfSep₀` contexts the context is not certified (R₀; Lemma 2's contrapositive). -/
theorem nfSep₀_not_certified {C : Ctx} (h : NfSep₀ C) : ¬ Certified C :=
  fun hc => nfSep₀_not_joinable h (certified_joinable hc)

end P3

namespace P4

/-- P4's twin rule as a template: `fill T a = twinP4N a`. -/
def T : Ctx :=
  (.app (.app (.app .hole (.app .S .hole)) (.app (.app .S (.app .S .hole)) (.app .hole (.app .S .hole)))) (.app (.app .hole (.app (.app .S (.app .S .hole)) (.app .hole (.app .S .hole)))) (.app (.app .hole (.app .S .hole)) (.app (.app .S (.app .S .hole)) (.app .hole (.app .S .hole))))))

theorem fill_T (a : Term) : fill T a = twinP4N a := rfl

/-- **Lemma 2 for P4**: Y-certified (twin rule allowed) ⇒ the P4 fillings join. -/
theorem ycertified_joinable {C : Ctx} (h : YCertified T C) : Joinable (fill C twinP4₁) (fill C twinP4₂) :=
  Certify.ycertified_joinable twinP4₁_app twinP4₂_app h

/-- **Lemma 2 for P4, R₀ form**: certified ⇒ the P4 fillings join. -/
theorem certified_joinable {C : Ctx} (h : Certified C) : Joinable (fill C twinP4₁) (fill C twinP4₂) :=
  ycertified_joinable (Certified.ycertified h)

/-- **Lemma 9 for P4**: an R_Y-normal reduct with a hole separates the P4 fillings. -/
theorem nf_not_joinable {C D : Ctx} (hs : YSteps T C D) (hD : ynormal D = true) (hh : hasHole D = true) :
    ¬ Joinable (fill C twinP4₁) (fill C twinP4₂) :=
  Certify.nf_not_joinable twinP4₁_app twinP4₂_app ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (stepOnce_none_normal rfl) (stepOnce_none_normal rfl) (by decide) hs hD hh

/-- **Lemma 9 for P4, iff form** (C42 on R_Y-normalising contexts). -/
theorem nf_joinable_iff {C D : Ctx} (hs : YSteps T C D) (hD : ynormal D = true) :
    (Joinable (fill C twinP4₁) (fill C twinP4₂) ↔ YCertified T C) ∧ (YCertified T C ↔ hasHole D = false) :=
  Certify.nf_joinable_iff twinP4₁_app twinP4₂_app ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (stepOnce_none_normal rfl) (stepOnce_none_normal rfl) (by decide) hs hD

/-- `NfSep` separates the P4 fillings. -/
theorem nfSep_not_joinable {C : Ctx} (h : NfSep T C) : ¬ Joinable (fill C twinP4₁) (fill C twinP4₂) :=
  let ⟨_, hs, hD, hh⟩ := h; nf_not_joinable hs hD hh

/-- `NfSep₀` (R₀ steps only) separates the P4 fillings. -/
theorem nfSep₀_not_joinable {C : Ctx} (h : NfSep₀ C) : ¬ Joinable (fill C twinP4₁) (fill C twinP4₂) :=
  let ⟨_, hs, hD, hh⟩ := h; nf_not_joinable (YSteps.of_csteps hs) hD hh

/-- On `NfSep` contexts the context is not Y-certified (Lemma 2's contrapositive). -/
theorem nfSep_not_ycertified {C : Ctx} (h : NfSep T C) : ¬ YCertified T C :=
  fun hc => nfSep_not_joinable h (ycertified_joinable hc)

/-- On `NfSep₀` contexts the context is not certified (R₀; Lemma 2's contrapositive). -/
theorem nfSep₀_not_certified {C : Ctx} (h : NfSep₀ C) : ¬ Certified C :=
  fun hc => nfSep₀_not_joinable h (certified_joinable hc)

end P4

-- ## Census instances (R46 §2.2: the 12-leaf P1 census and R42's slot census for P2–P4)
-- 114 rows chosen from R46's (untracked) `probes/prototypes/stage489/ct_out.jsonl` (P1) and `ct_o2_out.jsonl`
-- (P2–P4) by the untracked scripts `probes/prototypes/stage490/pick.py`, `pick2.py`, `emit.py` (seed 490; per class,
-- verdict and round count, the rows with the smallest intermediate terms among 40 drawn). The P2–P4 `nf` lists are
-- not samples: they are all 3 R_Y-normal-form rows of each class's slot census (the same three contexts). Each row
-- is `(k, C)` with `k` the R_Y round at which R46 reached its verdict (`cert`: every hole applied; `nf`: an
-- R_Y-normal form with a hole), and each is re-verified by the kernel: every check is re-run with R₀ rounds
-- (`certCheck`, `nfCheck₀`: the twin rule is never needed) and, for the `nf` rows, also with R_Y rounds (`nfCheck`).

/-- P1 census rows (R46 `cert`): `S (S (S (S (S (S (S S) (S Y S S))))))` (1); `S (S (S (S (S (S S S S) S))) Y S)` (1); `S (S (S (S S S) (S (S Y S S))) S)` (1); `S S (S (S (S S S) (S (S Y)))) S S` (10); `S (S S (S S) S S S) (S Y) S S` (10); `S S (S S) S S S S (S Y S) S` (10); `S (S S S S S S S) (S Y) S S` (11); `S S S S S S S S (S Y S) S` (11); `S S S S S S S S (S S Y) S` (11); `S S (S S) S S S S S S Y S` (12); `S S S S S S S S S S Y S` (13); `S (S (S (S (S S) Y) (S (S S)) S S))` (2); `S (S (S (S Y S) (S (S (S (S S)))) S))` (2); `S (S (S S (S (S Y (S S)) (S S) S)))` (2); `S (S (S (S (S (S S) S)) Y) S) S S` (3); `S S (S (S (S (S (S S)) Y) S) S S)` (3); `S (S (S (S (S (S Y) S) (S S) S))) S` (3); `S (S (S S (S S (S Y)) S S) S) S` (4); `S S (S (S Y (S S (S S)))) S S S` (4); `S (S (S S (S (S Y)) S S S S) S)` (4); `S (S S (S (S (S Y S) S)) S S S)` (5); `S S (S (S (S S Y) S)) S S S S` (5); `S (S S (S S (S (S (S Y) S)) S S))` (5); `S S (S (S (S (S S Y) S) S)) S S` (6); `S S (S (S (S (S Y) S) (S S))) S S` (6); `S (S S (S (S (S S Y) (S S)))) S S` (6); `S (S S (S (S (S (S Y) S) S))) S S` (7); `S S (S (S (S (S (S Y S)) S))) S S` (7); `S (S S (S (S (S (S (S Y))) S)) S S)` (7); `S S (S (S S (S (S (S Y) S)))) S S` (8); `S S (S (S (S (S (S (S Y)))) S)) S S` (8); `S (S S (S S (S (S (S (S Y)))))) S S` (8); `S S (S (S S (S (S (S (S Y)))))) S S` (9); `S (S (S (S S S) (S (S Y))) S) S S` (9); `S S (S (S (S S S) (S (S Y))) S) S` (9). -/
def p1_cert : List (Nat × Ctx) := [
  (1, (.app .S (.app .S (.app .S (.app .S (.app .S (.app (.app .S (.app .S .S)) (.app (.app (.app .S .hole) .S) .S)))))))),
  (1, (.app .S (.app (.app (.app .S (.app .S (.app .S (.app (.app .S (.app (.app (.app .S .S) .S) .S)) .S)))) .hole) .S))),
  (1, (.app .S (.app (.app .S (.app (.app .S (.app (.app .S .S) .S)) (.app .S (.app (.app (.app .S .hole) .S) .S)))) .S))),
  (10, (.app (.app (.app (.app .S .S) (.app .S (.app (.app .S (.app (.app .S .S) .S)) (.app .S (.app .S .hole))))) .S) .S)),
  (10, (.app (.app (.app (.app .S (.app (.app (.app (.app (.app .S .S) (.app .S .S)) .S) .S) .S)) (.app .S .hole)) .S) .S)),
  (10, (.app (.app (.app (.app (.app (.app (.app (.app .S .S) (.app .S .S)) .S) .S) .S) .S) (.app (.app .S .hole) .S)) .S)),
  (11, (.app (.app (.app (.app .S (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S)) (.app .S .hole)) .S) .S)),
  (11, (.app (.app (.app (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S) .S) (.app (.app .S .hole) .S)) .S)),
  (11, (.app (.app (.app (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S) .S) (.app (.app .S .S) .hole)) .S)),
  (12, (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .S .S) (.app .S .S)) .S) .S) .S) .S) .S) .S) .hole) .S)),
  (13, (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S) .S) .S) .S) .hole) .S)),
  (2, (.app .S (.app .S (.app (.app (.app (.app .S (.app (.app .S (.app .S .S)) .hole)) (.app .S (.app .S .S))) .S) .S)))),
  (2, (.app .S (.app .S (.app (.app (.app .S (.app (.app .S .hole) .S)) (.app .S (.app .S (.app .S (.app .S .S))))) .S)))),
  (2, (.app .S (.app .S (.app (.app .S .S) (.app (.app (.app .S (.app (.app .S .hole) (.app .S .S))) (.app .S .S)) .S))))),
  (3, (.app (.app (.app .S (.app (.app .S (.app (.app .S (.app .S (.app (.app .S (.app .S .S)) .S))) .hole)) .S)) .S) .S)),
  (3, (.app (.app .S .S) (.app (.app (.app .S (.app (.app .S (.app (.app .S (.app .S (.app .S .S))) .hole)) .S)) .S) .S))),
  (3, (.app (.app .S (.app .S (.app .S (.app (.app (.app .S (.app (.app .S (.app .S .hole)) .S)) (.app .S .S)) .S)))) .S)),
  (4, (.app (.app .S (.app (.app .S (.app (.app (.app (.app .S .S) (.app (.app .S .S) (.app .S .hole))) .S) .S)) .S)) .S)),
  (4, (.app (.app (.app (.app (.app .S .S) (.app .S (.app (.app .S .hole) (.app (.app .S .S) (.app .S .S))))) .S) .S) .S)),
  (4, (.app .S (.app (.app .S (.app (.app (.app (.app (.app (.app .S .S) (.app .S (.app .S .hole))) .S) .S) .S) .S)) .S))),
  (5, (.app .S (.app (.app (.app (.app (.app .S .S) (.app .S (.app (.app .S (.app (.app .S .hole) .S)) .S))) .S) .S) .S))),
  (5, (.app (.app (.app (.app (.app (.app .S .S) (.app .S (.app (.app .S (.app (.app .S .S) .hole)) .S))) .S) .S) .S) .S)),
  (5, (.app .S (.app (.app .S .S) (.app (.app (.app (.app .S .S) (.app .S (.app (.app .S (.app .S .hole)) .S))) .S) .S)))),
  (6, (.app (.app (.app (.app .S .S) (.app .S (.app (.app .S (.app (.app .S (.app (.app .S .S) .hole)) .S)) .S))) .S) .S)),
  (6, (.app (.app (.app (.app .S .S) (.app .S (.app (.app .S (.app (.app .S (.app .S .hole)) .S)) (.app .S .S)))) .S) .S)),
  (6, (.app (.app (.app .S (.app (.app .S .S) (.app .S (.app (.app .S (.app (.app .S .S) .hole)) (.app .S .S))))) .S) .S)),
  (7, (.app (.app (.app .S (.app (.app .S .S) (.app .S (.app (.app .S (.app (.app .S (.app .S .hole)) .S)) .S)))) .S) .S)),
  (7, (.app (.app (.app (.app .S .S) (.app .S (.app .S (.app (.app .S (.app .S (.app (.app .S .hole) .S))) .S)))) .S) .S)),
  (7, (.app .S (.app (.app (.app (.app .S .S) (.app .S (.app (.app .S (.app .S (.app .S (.app .S .hole)))) .S))) .S) .S))),
  (8, (.app (.app (.app (.app .S .S) (.app .S (.app (.app .S .S) (.app .S (.app (.app .S (.app .S .hole)) .S))))) .S) .S)),
  (8, (.app (.app (.app (.app .S .S) (.app .S (.app (.app .S (.app .S (.app .S (.app .S (.app .S .hole))))) .S))) .S) .S)),
  (8, (.app (.app (.app .S (.app (.app .S .S) (.app (.app .S .S) (.app .S (.app .S (.app .S (.app .S .hole))))))) .S) .S)),
  (9, (.app (.app (.app (.app .S .S) (.app .S (.app (.app .S .S) (.app .S (.app .S (.app .S (.app .S .hole))))))) .S) .S)),
  (9, (.app (.app (.app .S (.app (.app .S (.app (.app .S (.app (.app .S .S) .S)) (.app .S (.app .S .hole)))) .S)) .S) .S)),
  (9, (.app (.app (.app .S .S) (.app (.app .S (.app (.app .S (.app (.app .S .S) .S)) (.app .S (.app .S .hole)))) .S)) .S))]

/-- P1 census rows (R46 `nf`): `S (S (S (S (S (S (S S) S)) (S S Y))))` (0); `S (S (S (S (S (S (S S)) S))) S) (S Y)` (0); `S (S (S (S (S (S S (S S S))) S) Y))` (0); `S (S (S (S (S S S S))) (S (S S Y)))` (1); `S (S (S (S (S S S Y)) (S S)) (S S))` (1); `S (S (S (S S (S (S S (S S) Y))))) S` (1); `S (S S (S S) S S S S S S Y)` (10); `S (S S S S S S S S S S) Y` (10); `S (S S S S S S S S S Y) S` (10); `S (S S S S S S S S S S Y)` (11); `S S (S S S) S S S S S S Y` (11); `S S S S S S S S S S (S Y)` (11); `S S (S S) S S S S S S S Y` (12); `S (S (S S S) (S S S) S S S) Y` (12); `S Y (S (S S S) (S S S) S S S)` (12); `S S S S S S S S S S S Y` (13); `S (S S (S S) (S S S) S S S) Y` (15); `S Y (S S (S S) (S S S) S S S)` (15); `S (S S S S (S S S) S S S) Y` (16); `S Y (S S S S (S S S) S S S)` (16); `S (S (S S S) (S S) S S S S) Y` (17); `S Y (S (S S S) (S S) S S S S)` (17); `S (S (S (S S (S S S S S)) (S Y)))` (2); `S (S (S Y (S (S S) (S S S S S))))` (2); `S (S S (S S (S (S (S Y S) S))) S)` (2); `S (S (S S (S S S) S Y)) (S S S)` (3); `S (S (S S Y)) (S S (S S S) S S)` (3); `S (S (S S) (S S (S S (S S) S) Y))` (3); `S (S (S (S S) (S S S S S S)) Y)` (4); `S (S (S (S Y) S)) (S S S S S S)` (4); `S (S (S S (S S S S) S S) S) Y` (4); `S (S (S S S S S S S) (S (S Y)))` (5); `S (S Y) (S (S (S S S S S S S)))` (5); `S Y (S (S S (S S S S S S S)))` (5); `S (S (S S (S S (S S) S S S Y)))` (6); `S (S S (S S (S S) S S S) Y) S` (6); `S (S Y (S S (S S S) S S S S))` (6); `S (S (S S (S S S S S S) S Y))` (7); `S (S (S Y) (S S S S S S S S))` (7); `S (S Y S) (S S S S S S S S)` (7); `S (S (S S S S S S S S Y) S)` (8); `S (S S) (S S S S S S S S Y)` (8); `S (S S S S S S S S (S Y)) S` (8); `S (S S (S S) S S S S S Y) S` (9); `S S (S S (S S) S S S S S Y)` (9); `S S (S S (S S) S S S) S S Y` (9). -/
def p1_nf : List (Nat × Ctx) := [
  (0, (.app .S (.app .S (.app .S (.app (.app .S (.app .S (.app (.app .S (.app .S .S)) .S))) (.app (.app .S .S) .hole)))))),
  (0, (.app (.app .S (.app (.app .S (.app .S (.app .S (.app (.app .S (.app .S (.app .S .S))) .S)))) .S)) (.app .S .hole))),
  (0, (.app .S (.app .S (.app (.app .S (.app (.app .S (.app .S (.app (.app .S .S) (.app (.app .S .S) .S)))) .S)) .hole)))),
  (1, (.app .S (.app (.app .S (.app .S (.app .S (.app (.app (.app .S .S) .S) .S)))) (.app .S (.app (.app .S .S) .hole))))),
  (1, (.app .S (.app (.app .S (.app (.app .S (.app .S (.app (.app (.app .S .S) .S) .hole))) (.app .S .S))) (.app .S .S)))),
  (1, (.app (.app .S (.app .S (.app .S (.app (.app .S .S) (.app .S (.app (.app (.app .S .S) (.app .S .S)) .hole)))))) .S)),
  (10, (.app .S (.app (.app (.app (.app (.app (.app (.app (.app (.app .S .S) (.app .S .S)) .S) .S) .S) .S) .S) .S) .hole))),
  (10, (.app (.app .S (.app (.app (.app (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S) .S) .S) .S)) .hole)),
  (10, (.app (.app .S (.app (.app (.app (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S) .S) .S) .hole)) .S)),
  (11, (.app .S (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S) .S) .S) .S) .hole))),
  (11, (.app (.app (.app (.app (.app (.app (.app (.app (.app .S .S) (.app (.app .S .S) .S)) .S) .S) .S) .S) .S) .S) .hole)),
  (11, (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S) .S) .S) .S) (.app .S .hole))),
  (12, (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .S .S) (.app .S .S)) .S) .S) .S) .S) .S) .S) .S) .hole)),
  (12, (.app (.app .S (.app (.app (.app (.app (.app .S (.app (.app .S .S) .S)) (.app (.app .S .S) .S)) .S) .S) .S)) .hole)),
  (12, (.app (.app .S .hole) (.app (.app (.app (.app (.app .S (.app (.app .S .S) .S)) (.app (.app .S .S) .S)) .S) .S) .S))),
  (13, (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S) .S) .S) .S) .S) .hole)),
  (15, (.app (.app .S (.app (.app (.app (.app (.app (.app .S .S) (.app .S .S)) (.app (.app .S .S) .S)) .S) .S) .S)) .hole)),
  (15, (.app (.app .S .hole) (.app (.app (.app (.app (.app (.app .S .S) (.app .S .S)) (.app (.app .S .S) .S)) .S) .S) .S))),
  (16, (.app (.app .S (.app (.app (.app (.app (.app (.app (.app .S .S) .S) .S) (.app (.app .S .S) .S)) .S) .S) .S)) .hole)),
  (16, (.app (.app .S .hole) (.app (.app (.app (.app (.app (.app (.app .S .S) .S) .S) (.app (.app .S .S) .S)) .S) .S) .S))),
  (17, (.app (.app .S (.app (.app (.app (.app (.app (.app .S (.app (.app .S .S) .S)) (.app .S .S)) .S) .S) .S) .S)) .hole)),
  (17, (.app (.app .S .hole) (.app (.app (.app (.app (.app (.app .S (.app (.app .S .S) .S)) (.app .S .S)) .S) .S) .S) .S))),
  (2, (.app .S (.app .S (.app (.app .S (.app (.app .S .S) (.app (.app (.app (.app .S .S) .S) .S) .S))) (.app .S .hole))))),
  (2, (.app .S (.app .S (.app (.app .S .hole) (.app (.app .S (.app .S .S)) (.app (.app (.app (.app .S .S) .S) .S) .S)))))),
  (2, (.app .S (.app (.app (.app .S .S) (.app (.app .S .S) (.app .S (.app (.app .S (.app (.app .S .hole) .S)) .S)))) .S))),
  (3, (.app (.app .S (.app .S (.app (.app (.app (.app .S .S) (.app (.app .S .S) .S)) .S) .hole))) (.app (.app .S .S) .S))),
  (3, (.app (.app .S (.app .S (.app (.app .S .S) .hole))) (.app (.app (.app (.app .S .S) (.app (.app .S .S) .S)) .S) .S))),
  (3, (.app .S (.app (.app .S (.app .S .S)) (.app (.app (.app .S .S) (.app (.app (.app .S .S) (.app .S .S)) .S)) .hole)))),
  (4, (.app .S (.app (.app .S (.app (.app .S (.app .S .S)) (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S))) .hole))),
  (4, (.app (.app .S (.app .S (.app (.app .S (.app .S .hole)) .S))) (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S))),
  (4, (.app (.app .S (.app (.app .S (.app (.app (.app (.app .S .S) (.app (.app (.app .S .S) .S) .S)) .S) .S)) .S)) .hole)),
  (5, (.app .S (.app (.app .S (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S)) (.app .S (.app .S .hole))))),
  (5, (.app (.app .S (.app .S .hole)) (.app .S (.app .S (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S))))),
  (5, (.app (.app .S .hole) (.app .S (.app (.app .S .S) (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S))))),
  (6, (.app .S (.app .S (.app (.app .S .S) (.app (.app (.app (.app (.app (.app .S .S) (.app .S .S)) .S) .S) .S) .hole))))),
  (6, (.app (.app .S (.app (.app (.app .S .S) (.app (.app (.app (.app (.app .S .S) (.app .S .S)) .S) .S) .S)) .hole)) .S)),
  (6, (.app .S (.app (.app .S .hole) (.app (.app (.app (.app (.app (.app .S .S) (.app (.app .S .S) .S)) .S) .S) .S) .S)))),
  (7, (.app .S (.app .S (.app (.app (.app (.app .S .S) (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S)) .S) .hole)))),
  (7, (.app .S (.app (.app .S (.app .S .hole)) (.app (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S) .S)))),
  (7, (.app (.app .S (.app (.app .S .hole) .S)) (.app (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S) .S))),
  (8, (.app .S (.app (.app .S (.app (.app (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S) .S) .hole)) .S))),
  (8, (.app (.app .S (.app .S .S)) (.app (.app (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S) .S) .hole))),
  (8, (.app (.app .S (.app (.app (.app (.app (.app (.app (.app (.app .S .S) .S) .S) .S) .S) .S) .S) (.app .S .hole))) .S)),
  (9, (.app (.app .S (.app (.app (.app (.app (.app (.app (.app (.app .S .S) (.app .S .S)) .S) .S) .S) .S) .S) .hole)) .S)),
  (9, (.app (.app .S .S) (.app (.app (.app (.app (.app (.app (.app (.app .S .S) (.app .S .S)) .S) .S) .S) .S) .S) .hole))),
  (9, (.app (.app (.app (.app (.app .S .S) (.app (.app (.app (.app (.app .S .S) (.app .S .S)) .S) .S) .S)) .S) .S) .hole))]

/-- P2 census rows (R46 `cert`): `S S S (S Y S S) (S (S S))` (1); `S S S (S Y (S S) S) (S (S S))` (1); `S S S (S (S S Y) S S) (S (S S))` (2); `S S S (S (S Y S) S S) (S (S S))` (2); `S S S (S S (S Y) S S S) (S (S S))` (3); `S S S (S S (S Y) S S) (S (S S))` (3); `S S S (S (S S (S Y)) S S) (S (S S))` (4); `S S S (S (S (S (S Y))) S S) (S (S S))` (4). -/
def p2_cert : List (Nat × Ctx) := [
  (1, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S .hole) .S) .S)) (.app .S (.app .S .S)))),
  (1, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S .hole) (.app .S .S)) .S)) (.app .S (.app .S .S)))),
  (2, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S (.app (.app .S .S) .hole)) .S) .S)) (.app .S (.app .S .S)))),
  (2, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S (.app (.app .S .hole) .S)) .S) .S)) (.app .S (.app .S .S)))),
  (3, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app (.app (.app .S .S) (.app .S .hole)) .S) .S) .S)) (.app .S (.app .S .S)))),
  (3, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app (.app .S .S) (.app .S .hole)) .S) .S)) (.app .S (.app .S .S)))),
  (4, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S (.app (.app .S .S) (.app .S .hole))) .S) .S)) (.app .S (.app .S .S)))),
  (4, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S (.app .S (.app .S (.app .S .hole)))) .S) .S)) (.app .S (.app .S .S))))]

/-- P2 census rows (R46 `nf`): `S (S (S (S Y))) (S (S S))` (0); `S S (S (S (S Y))) (S (S S))` (1); `S (S S) (S (S (S Y))) (S (S S))` (2). -/
def p2_nf : List (Nat × Ctx) := [
  (0, (.app (.app .S (.app .S (.app .S (.app .S .hole)))) (.app .S (.app .S .S)))),
  (1, (.app (.app (.app .S .S) (.app .S (.app .S (.app .S .hole)))) (.app .S (.app .S .S)))),
  (2, (.app (.app (.app .S (.app .S .S)) (.app .S (.app .S (.app .S .hole)))) (.app .S (.app .S .S))))]

/-- P3 census rows (R46 `cert`): `S S S (S S Y S) (S (S S))` (1); `S S S (S Y S S) (S (S S))` (1); `S S S (S (S S Y) S S) (S (S S))` (2); `S S S (S (S Y S) S S) (S (S S))` (2); `S S S (S S (S Y) S S S) (S (S S))` (3); `S S S (S S (S Y) S S) (S (S S))` (3); `S S S (S (S S (S Y)) S S) (S (S S))` (4); `S S S (S (S (S (S Y))) S S) (S (S S))` (4). -/
def p3_cert : List (Nat × Ctx) := [
  (1, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S .S) .hole) .S)) (.app .S (.app .S .S)))),
  (1, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S .hole) .S) .S)) (.app .S (.app .S .S)))),
  (2, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S (.app (.app .S .S) .hole)) .S) .S)) (.app .S (.app .S .S)))),
  (2, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S (.app (.app .S .hole) .S)) .S) .S)) (.app .S (.app .S .S)))),
  (3, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app (.app (.app .S .S) (.app .S .hole)) .S) .S) .S)) (.app .S (.app .S .S)))),
  (3, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app (.app .S .S) (.app .S .hole)) .S) .S)) (.app .S (.app .S .S)))),
  (4, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S (.app (.app .S .S) (.app .S .hole))) .S) .S)) (.app .S (.app .S .S)))),
  (4, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S (.app .S (.app .S (.app .S .hole)))) .S) .S)) (.app .S (.app .S .S))))]

/-- P3 census rows (R46 `nf`): `S (S (S (S Y))) (S (S S))` (0); `S S (S (S (S Y))) (S (S S))` (1); `S (S S) (S (S (S Y))) (S (S S))` (2). -/
def p3_nf : List (Nat × Ctx) := [
  (0, (.app (.app .S (.app .S (.app .S (.app .S .hole)))) (.app .S (.app .S .S)))),
  (1, (.app (.app (.app .S .S) (.app .S (.app .S (.app .S .hole)))) (.app .S (.app .S .S)))),
  (2, (.app (.app (.app .S (.app .S .S)) (.app .S (.app .S (.app .S .hole)))) (.app .S (.app .S .S))))]

/-- P4 census rows (R46 `cert`): `S S S (S S Y S) (S (S S))` (1); `S S S (S (S Y S S)) (S (S S))` (1); `S S S (S (S S Y) S S) (S (S S))` (2); `S S S (S (S Y S) S S) (S (S S))` (2); `S S S (S S (S Y) S S S) (S (S S))` (3); `S S S (S S (S Y) S S) (S (S S))` (3); `S S S (S (S S (S Y)) S S) (S (S S))` (4); `S S S (S (S (S (S Y))) S S) (S (S S))` (4). -/
def p4_cert : List (Nat × Ctx) := [
  (1, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S .S) .hole) .S)) (.app .S (.app .S .S)))),
  (1, (.app (.app (.app (.app .S .S) .S) (.app .S (.app (.app (.app .S .hole) .S) .S))) (.app .S (.app .S .S)))),
  (2, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S (.app (.app .S .S) .hole)) .S) .S)) (.app .S (.app .S .S)))),
  (2, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S (.app (.app .S .hole) .S)) .S) .S)) (.app .S (.app .S .S)))),
  (3, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app (.app (.app .S .S) (.app .S .hole)) .S) .S) .S)) (.app .S (.app .S .S)))),
  (3, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app (.app .S .S) (.app .S .hole)) .S) .S)) (.app .S (.app .S .S)))),
  (4, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S (.app (.app .S .S) (.app .S .hole))) .S) .S)) (.app .S (.app .S .S)))),
  (4, (.app (.app (.app (.app .S .S) .S) (.app (.app (.app .S (.app .S (.app .S (.app .S .hole)))) .S) .S)) (.app .S (.app .S .S))))]

/-- P4 census rows (R46 `nf`): `S (S (S (S Y))) (S (S S))` (0); `S S (S (S (S Y))) (S (S S))` (1); `S (S S) (S (S (S Y))) (S (S S))` (2). -/
def p4_nf : List (Nat × Ctx) := [
  (0, (.app (.app .S (.app .S (.app .S (.app .S .hole)))) (.app .S (.app .S .S)))),
  (1, (.app (.app (.app .S .S) (.app .S (.app .S (.app .S .hole)))) (.app .S (.app .S .S)))),
  (2, (.app (.app (.app .S (.app .S .S)) (.app .S (.app .S (.app .S .hole)))) (.app .S (.app .S .S))))]


theorem p1_cert_check : (p1_cert.all fun r => certCheck r.1 r.2) = true := by decide +kernel
theorem p2_cert_check : (p2_cert.all fun r => certCheck r.1 r.2) = true := by decide +kernel
theorem p3_cert_check : (p3_cert.all fun r => certCheck r.1 r.2) = true := by decide +kernel
theorem p4_cert_check : (p4_cert.all fun r => certCheck r.1 r.2) = true := by decide +kernel
theorem p1_nf_check₀ : (p1_nf.all fun r => nfCheck₀ r.1 r.2) = true := by decide +kernel
theorem p2_nf_check₀ : (p2_nf.all fun r => nfCheck₀ r.1 r.2) = true := by decide +kernel
theorem p3_nf_check₀ : (p3_nf.all fun r => nfCheck₀ r.1 r.2) = true := by decide +kernel
theorem p4_nf_check₀ : (p4_nf.all fun r => nfCheck₀ r.1 r.2) = true := by decide +kernel
theorem p1_nf_check : (p1_nf.all fun r => nfCheck P1.T r.1 r.2) = true := by decide +kernel
theorem p2_nf_check : (p2_nf.all fun r => nfCheck P2.T r.1 r.2) = true := by decide +kernel
theorem p3_nf_check : (p3_nf.all fun r => nfCheck P3.T r.1 r.2) = true := by decide +kernel
theorem p4_nf_check : (p4_nf.all fun r => nfCheck P4.T r.1 r.2) = true := by decide +kernel

theorem p1_cert_length : p1_cert.length = 35 := rfl
theorem p1_nf_length : p1_nf.length = 46 := rfl

/-- **Census, certified stratum, P1**: every sampled certified row is certified (R₀) and its twin fillings join. -/
theorem p1_cert_joinable : ∀ r ∈ p1_cert, Certified r.2 ∧ Joinable (fill r.2 twin₁) (fill r.2 twin₂) :=
  fun r hr => have h := certCheck_sound r.1 r.2 (List.all_eq_true.1 p1_cert_check r hr)
    ⟨h, P1.certified_joinable h⟩

/-- **Census, normal-form stratum, P1** (Lemma 9): every sampled `nf` row is neither certified nor Y-certified,
and its twin fillings are not joinable. -/
theorem p1_nf_not_joinable : ∀ r ∈ p1_nf,
    ¬ Certified r.2 ∧ ¬ YCertified P1.T r.2 ∧ ¬ Joinable (fill r.2 twin₁) (fill r.2 twin₂) :=
  fun r hr =>
    have h₀ := nfCheck₀_sound r.1 r.2 (List.all_eq_true.1 p1_nf_check₀ r hr)
    have h := nfCheck_sound P1.T r.1 r.2 (List.all_eq_true.1 p1_nf_check r hr)
    ⟨P1.nfSep₀_not_certified h₀, P1.nfSep_not_ycertified h, P1.nfSep_not_joinable h⟩

/-- Census, certified stratum, P2. -/
theorem p2_cert_joinable : ∀ r ∈ p2_cert, Certified r.2 ∧ Joinable (fill r.2 twinP2₁) (fill r.2 twinP2₂) :=
  fun r hr => have h := certCheck_sound r.1 r.2 (List.all_eq_true.1 p2_cert_check r hr)
    ⟨h, P2.certified_joinable h⟩

/-- Census, normal-form stratum, P2 (Lemma 9). -/
theorem p2_nf_not_joinable : ∀ r ∈ p2_nf,
    ¬ Certified r.2 ∧ ¬ YCertified P2.T r.2 ∧ ¬ Joinable (fill r.2 twinP2₁) (fill r.2 twinP2₂) :=
  fun r hr =>
    have h₀ := nfCheck₀_sound r.1 r.2 (List.all_eq_true.1 p2_nf_check₀ r hr)
    have h := nfCheck_sound P2.T r.1 r.2 (List.all_eq_true.1 p2_nf_check r hr)
    ⟨P2.nfSep₀_not_certified h₀, P2.nfSep_not_ycertified h, P2.nfSep_not_joinable h⟩

/-- Census, certified stratum, P3. -/
theorem p3_cert_joinable : ∀ r ∈ p3_cert, Certified r.2 ∧ Joinable (fill r.2 twinP3₁) (fill r.2 twinP3₂) :=
  fun r hr => have h := certCheck_sound r.1 r.2 (List.all_eq_true.1 p3_cert_check r hr)
    ⟨h, P3.certified_joinable h⟩

/-- Census, normal-form stratum, P3 (Lemma 9). -/
theorem p3_nf_not_joinable : ∀ r ∈ p3_nf,
    ¬ Certified r.2 ∧ ¬ YCertified P3.T r.2 ∧ ¬ Joinable (fill r.2 twinP3₁) (fill r.2 twinP3₂) :=
  fun r hr =>
    have h₀ := nfCheck₀_sound r.1 r.2 (List.all_eq_true.1 p3_nf_check₀ r hr)
    have h := nfCheck_sound P3.T r.1 r.2 (List.all_eq_true.1 p3_nf_check r hr)
    ⟨P3.nfSep₀_not_certified h₀, P3.nfSep_not_ycertified h, P3.nfSep_not_joinable h⟩

/-- Census, certified stratum, P4. -/
theorem p4_cert_joinable : ∀ r ∈ p4_cert, Certified r.2 ∧ Joinable (fill r.2 twinP4₁) (fill r.2 twinP4₂) :=
  fun r hr => have h := certCheck_sound r.1 r.2 (List.all_eq_true.1 p4_cert_check r hr)
    ⟨h, P4.certified_joinable h⟩

/-- Census, normal-form stratum, P4 (Lemma 9). -/
theorem p4_nf_not_joinable : ∀ r ∈ p4_nf,
    ¬ Certified r.2 ∧ ¬ YCertified P4.T r.2 ∧ ¬ Joinable (fill r.2 twinP4₁) (fill r.2 twinP4₂) :=
  fun r hr =>
    have h₀ := nfCheck₀_sound r.1 r.2 (List.all_eq_true.1 p4_nf_check₀ r hr)
    have h := nfCheck_sound P4.T r.1 r.2 (List.all_eq_true.1 p4_nf_check r hr)
    ⟨P4.nfSep₀_not_certified h₀, P4.nfSep_not_ycertified h, P4.nfSep_not_joinable h⟩

end Certify
