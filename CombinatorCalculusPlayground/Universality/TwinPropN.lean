--! # Stage 541: Proposition N, Corollaries N1 / N2, Lemma T and Proposition L in the kernel
-- R74 §1 (`docs/rta97-r74-recon-2026-12-16.md`, [paper, R74, reviewed once]) in the kernel, on `Tm = GT Bool` with
-- the two-rule system `R_y` of Stage 539 (`TwinLemmaB.StepY`: the S-rule and `y a → A a (B a)`, `τ' = S A B`).
--
-- * **Condition (N)** (`NB`): no application node `f c` has `y` in `f` and `c` y-free. **Preserved** by every `R_y`
--   step, and `R_y` steps keep the y-content (`stepY_nb`, `stepsY_nb`) — the three-case induction of R74 §1.2½.
-- * **Proposition N** (`propN`): if `t` satisfies (N), every y-free `w` unapplied in an `R_y`-reduct of `t` is a
--   subterm of `A` or `B`, or unapplied in an S-reduct of `t` (y inert). Hence (`tf_iff_hy`) for a y-free `τ` that
--   is not a subterm of `A`, `B`: no S-reduct shows `τ` unapplied ⇔ no `R_y`-reduct does. Needs `S A B` normal and
--   `A`, `B` y-free only.
-- * **Corollary N1** (`corN1`, `corN1_P1`–`corN1_P4`): for every context `C₀` with (N) (any number of holes) and
--   non-nesting sides, `TF ⇔ H` (via `TwinLemmaB.corB1_nest`). Right-spine one-hole contexts
--   `F₁ (F₂ (⋯ (F_k y)))` (`rsB`) satisfy (N) (`nb_rs`).
-- * **Corollary N2** (`rs_rejected`, `notJoin_rs`, `corN2_P1`–`corN2_P4`): every right-spine context is H-rejected —
--   its M value lies in the finite set `rsM`, closed under `w ↦ M(v, w)` for accepting `v` and disjoint from `macc`
--   (`rsM_ok`, one `decide +kernel`) —, so with Theorem A* (`theoremAStar`, `…₂`): at a P1–P4 pair, a right-spine
--   context with `TF₁ ∨ TF₂` has non-joinable fillings. C75 there in its literal form: `c75_rs_P1`–`c75_rs_P4`
--   (H-rejected, and twin-free ⇒ `H₁ ∧ H₂`).
-- * **Lemma T** (`lemmaT`): every `R_y`-reduct `v` of `t` projects onto an S-reduct `v°` of `t`: they agree outside
--   holes, and each hole of `v°` is a y-headed term `y u₁ … u_k` (`k ≥ 1`, `YH`) that `R_y`-reduces to the
--   corresponding part of `v` (`Proj`).
-- * **Proposition L** (`propL`, `propL_sides`): if every proper subterm of `τ` has at most `|S A B|` leaves (i) and
--   every element of `P(τ)` is `S X Y` (ii), then an `R_y`-reduct of `t` shows `τ` unapplied ⇔ an S-reduct does, or
--   some S-reduct contains a y-headed subterm `U` with an `R_y`-reduct having `τ` as a right child. (i) and (ii) hold
--   at the eight P1–P4 sides (`condsOK_pairs`, `TwinLemmaB.preStar_shape`).
--   Proposition F* is the case with no y-headed subterm (`propFStar_L`).
-- * **Non-vacuity witnesses** (`red1`, `follow`, `nvB`, `nv_of_nvB`, `not_gsub_of`): a Boolean check that a list of
--   reduct-index paths leads from a term to pairwise distinct proper reducts containing `τ`, never unapplied there;
--   used by `TwinPropNCerts*` to make the non-vacuity of R74's Task 2 certificates [kernel].
-- * Control (`ctl_propN`): without (N) the inclusion of Proposition N fails — `y S` (at P1, `τ' = twin₂`) is
--   S-normal, but one y-step shows `B S` unapplied.
import CombinatorCalculusPlayground.Universality.TwinLemmaB

set_option autoImplicit false

open Term

namespace TwinPropN

open C45 (GT Tm)
open TwinObstr (toY)
open TwinPP (ofT sub hasY GSub)
open TwinPStar (TArgIn ArgOcc H₁ PSide)
open TwinLemmaB (UOcc Reach StepY StepsY sab TF lc)

-- ## 0. Small facts on subterms, `hasY` and `R_y`

theorem hasY_app (f a : Tm) : hasY (.app f a) = (hasY f || hasY a) := rfl

theorem gsub_trans {a b : Tm} (h₁ : GSub a b) : ∀ {c : Tm}, GSub b c → GSub a c := by
  intro c h₂
  induction h₂ with
  | refl => exact h₁
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem hasY_of_gsub {m : Tm} : ∀ {t : Tm}, GSub m t → hasY t = false → hasY m = false := by
  intro t h ht
  induction h with
  | refl => exact ht
  | left _ ih =>
    rw [hasY_app, Bool.or_eq_false_iff] at ht
    exact ih ht.1
  | right _ ih =>
    rw [hasY_app, Bool.or_eq_false_iff] at ht
    exact ih ht.2

theorem lc_gsub {m : Tm} : ∀ {t : Tm}, GSub m t → lc m ≤ lc t := by
  intro t h
  induction h with
  | refl => exact Nat.le_refl _
  | left _ ih => show _ ≤ _ + _; omega
  | right _ ih => show _ ≤ _ + _; omega

/-- an argument occurrence sits under an application node. -/
theorem targ_node {w : Tm} : ∀ {v : Tm}, TArgIn w v → ∃ f, GSub (.app f w) v := by
  intro v h
  induction h with
  | here f => exact ⟨f, .refl _⟩
  | left _ ih => obtain ⟨f, g⟩ := ih; exact ⟨f, .left g⟩
  | right _ ih => obtain ⟨f, g⟩ := ih; exact ⟨f, .right g⟩

theorem targ_of_gsub_app {f w : Tm} : ∀ {t : Tm}, GSub (.app f w) t → TArgIn w t := by
  intro t h
  induction h with
  | refl => exact .here f
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- reducing a subterm in place. -/
theorem gsub_step {m m' : Tm} (hs : GT.Step m m') : ∀ {w : Tm}, GSub m w → ∃ w', GT.Step w w' ∧ GSub m' w' := by
  intro w h
  induction h with
  | refl => exact ⟨m', hs, .refl _⟩
  | left _ ih => obtain ⟨w', s, g⟩ := ih; exact ⟨_, .appL s, .left g⟩
  | right _ ih => obtain ⟨w', s, g⟩ := ih; exact ⟨_, .appR s, .right g⟩

theorem stepsY_trans {A B : Tm} {t u v : Tm} (h₁ : StepsY A B t u) (h₂ : StepsY A B u v) : StepsY A B t v := by
  induction h₁ with
  | refl => exact h₂
  | tail s _ ih => exact .tail s (ih h₂)

theorem stepsY_single {A B : Tm} {t u : Tm} (h : StepY A B t u) : StepsY A B t u := .tail h (.refl _)

theorem stepsY_snoc {A B : Tm} {t u v : Tm} (h₁ : StepsY A B t u) (h₂ : StepY A B u v) : StepsY A B t v :=
  stepsY_trans h₁ (stepsY_single h₂)

theorem stepsY_congL {A B : Tm} {f f' x : Tm} (h : StepsY A B f f') : StepsY A B (.app f x) (.app f' x) := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (.appL s) ih

theorem stepsY_congR {A B : Tm} {f x x' : Tm} (h : StepsY A B x x') : StepsY A B (.app f x) (.app f x') := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (.appR s) ih

theorem stepY_of_step {A B : Tm} {u v : Tm} (h : GT.Step u v) : StepY A B u v := by
  induction h with
  | S_red a b c => exact .S_red a b c
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

/-- an S-reduct is an `R_y`-reduct. -/
theorem stepsY_of_steps {A B : Tm} {u v : Tm} (h : GT.Steps u v) : StepsY A B u v := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (stepY_of_step s) ih

/-- on a y-free term an `R_y` step is an S-step. -/
theorem step_of_stepY_free {A B : Tm} {u v : Tm} (h : StepY A B u v) (hu : hasY u = false) : GT.Step u v := by
  induction h with
  | S_red a b c => exact .S_red a b c
  | y_red a => cases hu
  | appL _ ih =>
    rw [hasY_app, Bool.or_eq_false_iff] at hu
    exact .appL (ih hu.1)
  | appR _ ih =>
    rw [hasY_app, Bool.or_eq_false_iff] at hu
    exact .appR (ih hu.2)

-- ## 1. Condition (N) and its preservation

/-- **condition (N)**: no application node `f c` with `y` in `f` and `c` y-free. -/
def NB : Tm → Bool
  | .app f c => (!hasY f || hasY c) && NB f && NB c
  | _ => true

theorem nb_app (f c : Tm) : NB (.app f c) = ((!hasY f || hasY c) && NB f && NB c) := rfl

/-- a y-free term satisfies (N). -/
theorem nb_of_noY : ∀ {t : Tm}, hasY t = false → NB t = true
  | .S, _ => rfl
  | .c _, _ => rfl
  | .app f c, h => by
    rw [hasY_app, Bool.or_eq_false_iff] at h
    rw [nb_app, h.1, nb_of_noY h.1, nb_of_noY h.2]
    rfl

/-- (N) passes to subterms. -/
theorem nb_of_gsub {m : Tm} : ∀ {t : Tm}, GSub m t → NB t = true → NB m = true := by
  intro t h ht
  induction h with
  | refl => exact ht
  | left _ ih =>
    rw [nb_app, Bool.and_eq_true, Bool.and_eq_true] at ht
    exact ih ht.1.2
  | right _ ih =>
    rw [nb_app, Bool.and_eq_true] at ht
    exact ih ht.2

/-- under (N), a node with `y` in its function part has `y` in its argument. -/
theorem nb_node {f c : Tm} (h : NB (.app f c) = true) (hf : hasY f = true) : hasY c = true := by
  rw [nb_app, hf] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.1.1

/-- **(N) is preserved by an `R_y` step, and the step keeps the y-content** [kernel] (R74 §1.2½ (1), (2)). -/
theorem stepY_nb {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) :
    ∀ {u v : Tm}, StepY A B u v → NB u = true → NB v = true ∧ hasY v = hasY u := by
  intro u v h
  induction h with
  | S_red a b c =>
    intro hu
    simp only [NB, hasY] at hu ⊢
    revert hu
    cases hasY a <;> cases hasY b <;> cases hasY c <;> cases NB a <;> cases NB b <;> cases NB c <;> decide
  | y_red a =>
    intro hu
    have ha : hasY a = true := nb_node hu rfl
    have hn : NB a = true := nb_of_gsub (.right (.refl a)) hu
    simp only [nb_app, hasY_app, ha, hA, hB, hn, nb_of_noY hA, nb_of_noY hB]
    decide
  | @appL f f' x _ ih =>
    intro hu
    rw [nb_app, Bool.and_eq_true, Bool.and_eq_true] at hu
    obtain ⟨hn, he⟩ := ih hu.1.2
    rw [nb_app, hasY_app, hasY_app, he, hn, hu.2]
    exact ⟨by simpa using hu.1.1, rfl⟩
  | @appR f x x' _ ih =>
    intro hu
    rw [nb_app, Bool.and_eq_true, Bool.and_eq_true] at hu
    obtain ⟨hn, he⟩ := ih hu.2
    rw [nb_app, hasY_app, hasY_app, he, hn, hu.1.2]
    exact ⟨by simpa using hu.1.1, rfl⟩

/-- **(N) holds in every `R_y`-reduct** [kernel] (R74 §1.2½, Proposition N, first half). -/
theorem stepsY_nb {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) {u v : Tm} (h : StepsY A B u v)
    (hu : NB u = true) : NB v = true ∧ hasY v = hasY u := by
  induction h with
  | refl => exact ⟨hu, rfl⟩
  | tail s _ ih =>
    obtain ⟨h₁, e₁⟩ := stepY_nb hA hB s hu
    obtain ⟨h₂, e₂⟩ := ih h₁
    exact ⟨h₂, e₂.trans e₁⟩

/-- from a y-free term, an `R_y` reduction is an S-reduction. -/
theorem steps_of_stepsY_free {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) {u v : Tm}
    (h : StepsY A B u v) (hu : hasY u = false) : GT.Steps u v := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih =>
    have e := (stepY_nb hA hB s (nb_of_noY hu)).2
    exact .tail (step_of_stepY_free s hu) (ih (e.trans hu))

-- ## 2. Proposition N

/-- **where y-free subterms come from** (R74 §1.2½ (3)): a subterm of `A` or `B`, or a subterm of an S-reduct of `t`. -/
def Src (A B t m : Tm) : Prop := GSub m A ∨ GSub m B ∨ Reach (GSub m) t

theorem src_gsub {A B t m m' : Tm} (h : Src A B t m) (g : GSub m' m) : Src A B t m' := by
  rcases h with h | h | ⟨w, hs, hw⟩
  · exact .inl (gsub_trans g h)
  · exact .inr (.inl (gsub_trans g h))
  · exact .inr (.inr ⟨w, hs, gsub_trans g hw⟩)

/-- the class is closed under S-steps (`A`, `B` are normal: a subterm of a normal term does not step). -/
theorem src_step {A B t m m' : Tm} (hn : TwinKappa.Free.Normal (sab A B)) (h : Src A B t m) (s : GT.Step m m') :
    Src A B t m' := by
  rcases h with h | h | ⟨w, hs, hw⟩
  · obtain ⟨w', s', -⟩ := gsub_step s h
    exact absurd (GT.Step.appL (GT.Step.appR s' : GT.Step (.app .S A) (.app .S w'))) (hn _)
  · obtain ⟨w', s', -⟩ := gsub_step s h
    exact absurd (GT.Step.appR s' : GT.Step (sab A B) (.app (.app .S A) w')) (hn _)
  · obtain ⟨w', s', g⟩ := gsub_step s hw
    exact .inr (.inr ⟨w', hs.trans (.single s'), g⟩)

/-- the invariant: every y-free subterm is in the class. -/
def FreeSrc (A B t u : Tm) : Prop := ∀ m, GSub m u → hasY m = false → Src A B t m

/-- **one `R_y` step keeps the invariant under (N)** [kernel] (R74 §1.2½ (3): a new y-free node either comes from a
wholly y-free redex, or would need `y` applied to y-free material at the old node). -/
theorem stepY_freeSrc {A B t : Tm} (hA : hasY A = false) (hB : hasY B = false) (hn : TwinKappa.Free.Normal (sab A B)) :
    ∀ {u v : Tm}, StepY A B u v → NB u = true → FreeSrc A B t u → FreeSrc A B t v := by
  intro u v h
  induction h with
  | S_red a b c =>
    intro hu H m hm hy
    have hS : ∀ {m'}, GSub m' (.app (.app (.app .S a) b) c) → hasY m' = false → Src A B t m' := H _
    -- if one of the two new nodes `a c`, `b c` is y-free, the whole redex is y-free (by (N))
    have whole : hasY (.app (.app (.app .S a) b) c) = false → Src A B t (.app (.app a c) (.app b c)) :=
      fun h0 => src_step hn (hS (.refl _) h0) (.S_red a b c)
    have key : (hasY a = false ∧ hasY c = false) ∨ (hasY b = false ∧ hasY c = false) →
        hasY (.app (.app (.app .S a) b) c) = false := by
      intro hab
      simp only [NB, hasY] at hu
      simp only [hasY]
      revert hu hab
      cases hasY a <;> cases hasY b <;> cases hasY c <;> cases NB a <;> cases NB b <;> cases NB c <;> decide
    rcases TwinPP.GSub.app_inv hm with rfl | g | g
    · rw [hasY_app, hasY_app, hasY_app, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hy
      exact whole (key (.inl ⟨hy.1.1, hy.1.2⟩))
    · rcases TwinPP.GSub.app_inv g with rfl | g | g
      · rw [hasY_app, Bool.or_eq_false_iff] at hy
        exact src_gsub (whole (key (.inl hy))) (.left (.refl _))
      · exact hS (.left (.left (.right g))) hy
      · exact hS (.right g) hy
    · rcases TwinPP.GSub.app_inv g with rfl | g | g
      · rw [hasY_app, Bool.or_eq_false_iff] at hy
        exact src_gsub (whole (key (.inr hy))) (.right (.refl _))
      · exact hS (.left (.right g)) hy
      · exact hS (.right g) hy
  | y_red a =>
    intro hu H m hm hy
    have ha : hasY a = true := nb_node hu rfl
    rcases TwinPP.GSub.app_inv hm with rfl | g | g
    · simp [hasY_app, ha] at hy
    · rcases TwinPP.GSub.app_inv g with rfl | g | g
      · simp [hasY_app, ha] at hy
      · exact .inl g
      · exact H m (.right g) hy
    · rcases TwinPP.GSub.app_inv g with rfl | g | g
      · simp [hasY_app, ha] at hy
      · exact .inr (.inl g)
      · exact H m (.right g) hy
  | @appL f f' x s ih =>
    intro hu H m hm hy
    have hf : NB f = true := nb_of_gsub (.left (.refl f)) hu
    rcases TwinPP.GSub.app_inv hm with rfl | g | g
    · rw [hasY_app, Bool.or_eq_false_iff] at hy
      have e := (stepY_nb hA hB s hf).2
      have h0 : hasY (.app f x) = false := by rw [hasY_app, ← e, hy.1, hy.2]; rfl
      exact src_step hn (H _ (.refl _) h0) (step_of_stepY_free (.appL s) h0)
    · exact ih hf (fun m' g' hy' => H m' (.left g') hy') m g hy
    · exact H m (.right g) hy
  | @appR f x x' s ih =>
    intro hu H m hm hy
    have hx : NB x = true := nb_of_gsub (.right (.refl x)) hu
    rcases TwinPP.GSub.app_inv hm with rfl | g | g
    · rw [hasY_app, Bool.or_eq_false_iff] at hy
      have e := (stepY_nb hA hB s hx).2
      have h0 : hasY (.app f x) = false := by rw [hasY_app, ← e, hy.1, hy.2]; rfl
      exact src_step hn (H _ (.refl _) h0) (step_of_stepY_free (.appR s) h0)
    · exact H m (.left g) hy
    · exact ih hx (fun m' g' hy' => H m' (.right g') hy') m g hy

theorem stepsY_freeSrc {A B t : Tm} (hA : hasY A = false) (hB : hasY B = false)
    (hn : TwinKappa.Free.Normal (sab A B)) {u v : Tm} (h : StepsY A B u v) (hu : NB u = true)
    (H : FreeSrc A B t u) : FreeSrc A B t v := by
  induction h with
  | refl => exact H
  | tail s _ ih => exact ih (stepY_nb hA hB s hu).1 (stepY_freeSrc hA hB hn s hu H)

/-- **Proposition N** [kernel] (R74 §1.2½): `τ' = S A B` normal with `A`, `B` y-free, `t` with (N). Every y-free
`w` unapplied in an `R_y`-reduct of `t` is a subterm of `A` or of `B`, or unapplied in an S-reduct of `t`. -/
theorem propN {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) (hn : TwinKappa.Free.Normal (sab A B))
    {t v w : Tm} (ht : NB t = true) (hv : StepsY A B t v) (hw : hasY w = false) (ho : UOcc w v) :
    GSub w A ∨ GSub w B ∨ Reach (UOcc w) t := by
  cases hty : hasY t
  · exact .inr (.inr ⟨v, steps_of_stepsY_free hA hB hv hty, ho⟩)
  obtain ⟨hnv, ev⟩ := stepsY_nb hA hB hv ht
  rcases ho with rfl | ha
  · rw [ev, hty] at hw; cases hw
  obtain ⟨f, g⟩ := targ_node ha
  have hf : hasY f = false := by
    cases e : hasY f
    · rfl
    · rw [nb_node (nb_of_gsub g hnv) e] at hw; cases hw
  have h0 : hasY (.app f w) = false := by rw [hasY_app, hf, hw]; rfl
  have H := stepsY_freeSrc hA hB hn hv ht (t := t) (fun m g' _ => .inr (.inr ⟨t, .refl _, g'⟩))
  rcases H _ g h0 with h | h | ⟨w', hs, g'⟩
  · exact .inl (gsub_trans (.right (.refl w)) h)
  · exact .inr (.inl (gsub_trans (.right (.refl w)) h))
  · exact .inr (.inr ⟨w', hs, .inr (targ_of_gsub_app g')⟩)

/-- **TF ⇔ H^y under (N)** [kernel] (R74 §1.2½): for a y-free `τ` that is not a subterm of `A` or `B`, no S-reduct
of `t` shows `τ` unapplied ⇔ no `R_y`-reduct of `t` does. -/
theorem tf_iff_hy {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) (hn : TwinKappa.Free.Normal (sab A B))
    {τ t : Tm} (hτ : hasY τ = false) (hτA : ¬ GSub τ A) (hτB : ¬ GSub τ B) (ht : NB t = true) :
    ¬ Reach (UOcc τ) t ↔ ¬ ∃ v, StepsY A B t v ∧ UOcc τ v := by
  constructor
  · rintro h ⟨v, hv, ho⟩
    rcases propN hA hB hn ht hv hτ ho with g | g | r
    · exact hτA g
    · exact hτB g
    · exact h r
  · rintro h ⟨v, hv, ho⟩
    exact h ⟨v, stepsY_of_steps hv, ho⟩

-- ## 3. Corollary N1

/-- **Corollary N1** [kernel] (R74 §1.2½): for a context `C₀` (any number of holes) whose `C[y]` satisfies (N), with
`τ²` K-free, normal, `ofT τ² = S A B`, and neither side a subterm of the other: `TF₁ ⇔ H₁`. No H-rejection. -/
theorem corN1 {C₀ : GT Nat} {τ₁ τ₂ : Term} {A B : Tm} (k₂ : KFree τ₂) (n₂ : NormalForm τ₂) (e : ofT τ₂ = sab A B)
    (h₁ : ¬ GSub (ofT τ₁) (ofT τ₂)) (h₂ : ¬ GSub (ofT τ₂) (ofT τ₁)) (hN : NB (toY C₀) = true) :
    TF C₀ τ₁ ↔ H₁ C₀ τ₁ τ₂ := by
  obtain ⟨hA, hB, hn⟩ := TwinLemmaB.side_data n₂ e
  rw [TwinLemmaB.corB1_nest k₂ n₂ e h₁ h₂]
  rw [e] at h₁
  exact tf_iff_hy hA hB hn (TwinPP.hasY_ofT τ₁) (fun g => h₁ (gsub_trans g (.left (.right (.refl A)))))
    (fun g => h₁ (gsub_trans g (.right (.refl B)))) hN

/-- a context without holes. -/
def pureB : GT Nat → Bool
  | .S => true
  | .c _ => false
  | .app f x => pureB f && pureB x

/-- **a right-spine one-hole context** `F₁ (F₂ (⋯ (F_k y) ⋯))` (`F_i` without holes, `k ≥ 0`). -/
def rsB : GT Nat → Bool
  | .S => false
  | .c _ => true
  | .app f x => pureB f && rsB x

theorem toY_app (f x : GT Nat) : toY (.app f x) = .app (toY f) (toY x) := rfl

theorem hasY_pure : ∀ {f : GT Nat}, pureB f = true → hasY (toY f) = false
  | .S, _ => rfl
  | .c _, h => by cases h
  | .app f x, h => by
    simp only [pureB, Bool.and_eq_true] at h
    rw [toY_app, hasY_app, hasY_pure h.1, hasY_pure h.2]
    rfl

/-- **right-spine contexts satisfy (N)** [kernel] (R74 §1.2½: the hole is reached through argument edges only). -/
theorem nb_rs : ∀ {C₀ : GT Nat}, rsB C₀ = true → NB (toY C₀) = true
  | .S, h => by cases h
  | .c _, _ => rfl
  | .app f x, h => by
    simp only [rsB, Bool.and_eq_true] at h
    rw [toY_app, nb_app, hasY_pure h.1, nb_of_noY (hasY_pure h.1), nb_rs h.2]
    rfl

-- ## 4. Corollary N2: right-spine contexts are H-rejected

/-- the M values of right-spine contexts (R74 §1.2½, `rspine_m.py`): the closure of `{1}` under `w ↦ M(v, w)` for
accepting `v`. -/
def rsM : List Nat := [1, 3, 5, 8, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 34, 35]

/-- `rsM` contains `1`, is closed under `w ↦ M(v, w)` for every accepting `v < 40`, and meets no accepting value. -/
def rsMOK : Bool :=
  rsM.contains 1 && (List.range 40).all (fun v => !CertAut.macc v || rsM.all fun w => rsM.contains (CertAut.M.d v w))
    && rsM.all fun w => !CertAut.macc w

/-- **the finite M fact of Corollary N2** [kernel]. -/
theorem rsM_ok : rsMOK = true := by decide +kernel

/-- a context without holes has an accepting M value. -/
theorem macc_pure : ∀ {f : GT Nat}, pureB f = true → CertAut.macc (TwinPPA.mv (toY f)) = true := by
  have hc := TwinPPA.pureClosed
  simp only [TwinPPA.pureClosedB, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hc
  intro f h
  induction f with
  | S => exact hc.1
  | c _ => cases h
  | app f x ihf ihx =>
    simp only [pureB, Bool.and_eq_true] at h
    have ha := ihf h.1
    have hb := ihx h.2
    rcases hc.2 _ (TwinPStar.mv_lt _) _ (TwinPStar.mv_lt _) with (h' | h') | h'
    · rw [ha] at h'; cases h'
    · rw [hb] at h'; cases h'
    · exact h'

theorem mv_rs : ∀ {C₀ : GT Nat}, rsB C₀ = true → TwinPPA.mv (toY C₀) ∈ rsM := by
  have hc := rsM_ok
  simp only [rsMOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_iff_mem] at hc
  intro C₀ h
  induction C₀ with
  | S => cases h
  | c _ => exact hc.1.1
  | app f x _ ihx =>
    simp only [rsB, Bool.and_eq_true] at h
    have hv := macc_pure h.1
    rcases hc.1.2 _ (TwinPStar.mv_lt (toY f)) with h' | h'
    · rw [hv] at h'; cases h'
    · exact h' _ (ihx h.2)

/-- **every right-spine context is H-rejected** [kernel] (Corollary N2, R74 §1.2½). -/
theorem rs_rejected {C₀ : GT Nat} (h : rsB C₀ = true) : CertAut.Hacc (TwinEQ.toCtx C₀) = false := by
  have hc := rsM_ok
  simp only [rsMOK, Bool.and_eq_true, List.all_eq_true] at hc
  unfold CertAut.Hacc
  rw [← TwinPPA.mv_toY]
  have := hc.2 _ (mv_rs h)
  simpa using this

/-- **non-joinability from TF under (N)** [kernel]: an H-rejected context with (N) (any number of holes),
non-nesting sides satisfying Lemma P*'s hypotheses, and `TF₁ ∨ TF₂` has non-joinable fillings. -/
theorem notJoin_of_N {C₀ : GT Nat} {τ₁ τ₂ : Term} {A₁ B₁ A₂ B₂ : Tm} (p₁ : PSide τ₁) (p₂ : PSide τ₂)
    (e₁ : ofT τ₁ = sab A₁ B₁) (e₂ : ofT τ₂ = sab A₂ B₂) (h₁ : ¬ GSub (ofT τ₁) (ofT τ₂))
    (h₂ : ¬ GSub (ofT τ₂) (ofT τ₁)) (hN : NB (toY C₀) = true) (hH : CertAut.Hacc (TwinEQ.toCtx C₀) = false)
    (h : TF C₀ τ₁ ∨ TF C₀ τ₂) : ¬ Joinable (fill (TwinEQ.toCtx C₀) τ₁) (fill (TwinEQ.toCtx C₀) τ₂) := by
  rcases h with h | h
  · exact TwinPStar.theoremAStar p₁.1 p₁.2.1 p₁.2.2 hH ((corN1 p₂.1 p₂.2.1 e₂ h₁ h₂ hN).mp h)
  · exact TwinPStar.theoremAStar₂ p₂.1 p₂.2.1 p₂.2.2 hH ((corN1 p₁.1 p₁.2.1 e₁ h₂ h₁ hN).mp h)

/-- **Corollary N2** [kernel] (R74 §1.2½): a right-spine context with `TF₁ ∨ TF₂` (non-nesting sides satisfying
Lemma P*'s hypotheses) has non-joinable fillings — a statement about the inert S-reducts of `C[y]` alone. -/
theorem notJoin_rs {C₀ : GT Nat} {τ₁ τ₂ : Term} {A₁ B₁ A₂ B₂ : Tm} (p₁ : PSide τ₁) (p₂ : PSide τ₂)
    (e₁ : ofT τ₁ = sab A₁ B₁) (e₂ : ofT τ₂ = sab A₂ B₂) (h₁ : ¬ GSub (ofT τ₁) (ofT τ₂))
    (h₂ : ¬ GSub (ofT τ₂) (ofT τ₁)) (hC : rsB C₀ = true) (h : TF C₀ τ₁ ∨ TF C₀ τ₂) :
    ¬ Joinable (fill (TwinEQ.toCtx C₀) τ₁) (fill (TwinEQ.toCtx C₀) τ₂) :=
  notJoin_of_N p₁ p₂ e₁ e₂ h₁ h₂ (nb_rs hC) (rs_rejected hC) h

-- ## 5. N1 and N2 at the P1–P4 pairs

/-- **Corollary N1 at P1** [kernel]: for every context with (N), `TF_s ⇔ H_s` on both sides. -/
theorem corN1_P1 {C₀ : GT Nat} (hN : NB (toY C₀) = true) :
    (TF C₀ twin₁ ↔ H₁ C₀ twin₁ twin₂) ∧ (TF C₀ twin₂ ↔ H₁ C₀ twin₂ twin₁) :=
  ⟨corN1 TwinPStar.pside_all.2.1.1 TwinPStar.pside_all.2.1.2.1 rfl TwinLemmaB.nn_P1.1 TwinLemmaB.nn_P1.2 hN,
    corN1 TwinPStar.pside_all.1.1 TwinPStar.pside_all.1.2.1 rfl TwinLemmaB.nn_P1.2 TwinLemmaB.nn_P1.1 hN⟩

/-- **Corollary N1 at P2** [kernel]. -/
theorem corN1_P2 {C₀ : GT Nat} (hN : NB (toY C₀) = true) :
    (TF C₀ twinP2₁ ↔ H₁ C₀ twinP2₁ twinP2₂) ∧ (TF C₀ twinP2₂ ↔ H₁ C₀ twinP2₂ twinP2₁) :=
  ⟨corN1 TwinPStar.pside_all.2.2.2.1.1 TwinPStar.pside_all.2.2.2.1.2.1 rfl TwinLemmaB.nn_P2.1 TwinLemmaB.nn_P2.2 hN,
    corN1 TwinPStar.pside_all.2.2.1.1 TwinPStar.pside_all.2.2.1.2.1 rfl TwinLemmaB.nn_P2.2 TwinLemmaB.nn_P2.1 hN⟩

/-- **Corollary N1 at P3** [kernel]. -/
theorem corN1_P3 {C₀ : GT Nat} (hN : NB (toY C₀) = true) :
    (TF C₀ twinP3₁ ↔ H₁ C₀ twinP3₁ twinP3₂) ∧ (TF C₀ twinP3₂ ↔ H₁ C₀ twinP3₂ twinP3₁) :=
  ⟨corN1 TwinPStar.pside_all.2.2.2.2.2.1.1 TwinPStar.pside_all.2.2.2.2.2.1.2.1 rfl TwinLemmaB.nn_P3.1
      TwinLemmaB.nn_P3.2 hN,
    corN1 TwinPStar.pside_all.2.2.2.2.1.1 TwinPStar.pside_all.2.2.2.2.1.2.1 rfl TwinLemmaB.nn_P3.2
      TwinLemmaB.nn_P3.1 hN⟩

/-- **Corollary N1 at P4** [kernel]. -/
theorem corN1_P4 {C₀ : GT Nat} (hN : NB (toY C₀) = true) :
    (TF C₀ twinP4₁ ↔ H₁ C₀ twinP4₁ twinP4₂) ∧ (TF C₀ twinP4₂ ↔ H₁ C₀ twinP4₂ twinP4₁) :=
  ⟨corN1 TwinPStar.pside_all.2.2.2.2.2.2.2.1 TwinPStar.pside_all.2.2.2.2.2.2.2.2.1 rfl TwinLemmaB.nn_P4.1
      TwinLemmaB.nn_P4.2 hN,
    corN1 TwinPStar.pside_all.2.2.2.2.2.2.1.1 TwinPStar.pside_all.2.2.2.2.2.2.1.2.1 rfl TwinLemmaB.nn_P4.2
      TwinLemmaB.nn_P4.1 hN⟩

/-- **Corollary N2 at P1** [kernel]: a right-spine context with `TF₁ ∨ TF₂` has non-joinable fillings. -/
theorem corN2_P1 {C₀ : GT Nat} (hC : rsB C₀ = true) (h : TF C₀ twin₁ ∨ TF C₀ twin₂) :
    ¬ Joinable (fill (TwinEQ.toCtx C₀) twin₁) (fill (TwinEQ.toCtx C₀) twin₂) :=
  notJoin_rs TwinPStar.pside_all.1 TwinPStar.pside_all.2.1 rfl rfl TwinLemmaB.nn_P1.1 TwinLemmaB.nn_P1.2 hC h

/-- **Corollary N2 at P2** [kernel]. -/
theorem corN2_P2 {C₀ : GT Nat} (hC : rsB C₀ = true) (h : TF C₀ twinP2₁ ∨ TF C₀ twinP2₂) :
    ¬ Joinable (fill (TwinEQ.toCtx C₀) twinP2₁) (fill (TwinEQ.toCtx C₀) twinP2₂) :=
  notJoin_rs TwinPStar.pside_all.2.2.1 TwinPStar.pside_all.2.2.2.1 rfl rfl TwinLemmaB.nn_P2.1 TwinLemmaB.nn_P2.2
    hC h

/-- **Corollary N2 at P3** [kernel]. -/
theorem corN2_P3 {C₀ : GT Nat} (hC : rsB C₀ = true) (h : TF C₀ twinP3₁ ∨ TF C₀ twinP3₂) :
    ¬ Joinable (fill (TwinEQ.toCtx C₀) twinP3₁) (fill (TwinEQ.toCtx C₀) twinP3₂) :=
  notJoin_rs TwinPStar.pside_all.2.2.2.2.1 TwinPStar.pside_all.2.2.2.2.2.1 rfl rfl TwinLemmaB.nn_P3.1
    TwinLemmaB.nn_P3.2 hC h

/-- **Corollary N2 at P4** [kernel]. -/
theorem corN2_P4 {C₀ : GT Nat} (hC : rsB C₀ = true) (h : TF C₀ twinP4₁ ∨ TF C₀ twinP4₂) :
    ¬ Joinable (fill (TwinEQ.toCtx C₀) twinP4₁) (fill (TwinEQ.toCtx C₀) twinP4₂) :=
  notJoin_rs TwinPStar.pside_all.2.2.2.2.2.2.1 TwinPStar.pside_all.2.2.2.2.2.2.2 rfl rfl TwinLemmaB.nn_P4.1
    TwinLemmaB.nn_P4.2 hC h

/-- **C75 on right-spine contexts at P1** [kernel] (R72's C75 in its literal form, here with both halves): a
right-spine context is H-rejected, and if it is twin-free (`TF₁ ∧ TF₂`) then `H₁` and `H₂` hold. -/
theorem c75_rs_P1 {C₀ : GT Nat} (hC : rsB C₀ = true) (h : TF C₀ twin₁ ∧ TF C₀ twin₂) :
    CertAut.Hacc (TwinEQ.toCtx C₀) = false ∧ H₁ C₀ twin₁ twin₂ ∧ H₁ C₀ twin₂ twin₁ :=
  ⟨rs_rejected hC, (corN1_P1 (nb_rs hC)).1.mp h.1, (corN1_P1 (nb_rs hC)).2.mp h.2⟩

/-- **C75 on right-spine contexts at P2** [kernel] (R72's C75 in its literal form, here with both halves): a
right-spine context is H-rejected, and if it is twin-free (`TF₁ ∧ TF₂`) then `H₁` and `H₂` hold. -/
theorem c75_rs_P2 {C₀ : GT Nat} (hC : rsB C₀ = true) (h : TF C₀ twinP2₁ ∧ TF C₀ twinP2₂) :
    CertAut.Hacc (TwinEQ.toCtx C₀) = false ∧ H₁ C₀ twinP2₁ twinP2₂ ∧ H₁ C₀ twinP2₂ twinP2₁ :=
  ⟨rs_rejected hC, (corN1_P2 (nb_rs hC)).1.mp h.1, (corN1_P2 (nb_rs hC)).2.mp h.2⟩

/-- **C75 on right-spine contexts at P3** [kernel] (R72's C75 in its literal form, here with both halves): a
right-spine context is H-rejected, and if it is twin-free (`TF₁ ∧ TF₂`) then `H₁` and `H₂` hold. -/
theorem c75_rs_P3 {C₀ : GT Nat} (hC : rsB C₀ = true) (h : TF C₀ twinP3₁ ∧ TF C₀ twinP3₂) :
    CertAut.Hacc (TwinEQ.toCtx C₀) = false ∧ H₁ C₀ twinP3₁ twinP3₂ ∧ H₁ C₀ twinP3₂ twinP3₁ :=
  ⟨rs_rejected hC, (corN1_P3 (nb_rs hC)).1.mp h.1, (corN1_P3 (nb_rs hC)).2.mp h.2⟩

/-- **C75 on right-spine contexts at P4** [kernel] (R72's C75 in its literal form, here with both halves): a
right-spine context is H-rejected, and if it is twin-free (`TF₁ ∧ TF₂`) then `H₁` and `H₂` hold. -/
theorem c75_rs_P4 {C₀ : GT Nat} (hC : rsB C₀ = true) (h : TF C₀ twinP4₁ ∧ TF C₀ twinP4₂) :
    CertAut.Hacc (TwinEQ.toCtx C₀) = false ∧ H₁ C₀ twinP4₁ twinP4₂ ∧ H₁ C₀ twinP4₂ twinP4₁ :=
  ⟨rs_rejected hC, (corN1_P4 (nb_rs hC)).1.mp h.1, (corN1_P4 (nb_rs hC)).2.mp h.2⟩

-- ## 6. Control: Proposition N needs (N)

/-- the two halves of `S A B`. -/
def aOf : Tm → Tm
  | .app (.app _ a) _ => a
  | t => t

def bOf : Tm → Tm
  | .app _ b => b
  | t => t

/-- `y S`: `y` applied to y-free material, so (N) fails. -/
def ctlY : Tm := .app (.c true) .S

theorem ctlY_normal : TwinKappa.Free.Normal ctlY := by
  intro w h
  cases h with
  | appL h => cases h
  | appR h => cases h

/-- **control: Proposition N fails without (N)** [kernel]: at P1 (`τ' = twin₂ = S A B`), `y S` violates (N), one
y-step shows the y-free `B S` unapplied, `B S` is a subterm of neither `A` nor `B`, and no S-reduct of `y S` (it is
S-normal) shows it unapplied. -/
theorem ctl_propN :
    NB ctlY = false ∧
    (∃ v, StepsY (aOf (ofT twin₂)) (bOf (ofT twin₂)) ctlY v ∧ UOcc (.app (bOf (ofT twin₂)) .S) v) ∧
    ¬ GSub (.app (bOf (ofT twin₂)) .S) (aOf (ofT twin₂)) ∧ ¬ GSub (.app (bOf (ofT twin₂)) .S) (bOf (ofT twin₂)) ∧
    ¬ Reach (UOcc (.app (bOf (ofT twin₂)) .S)) ctlY := by
  refine ⟨rfl, ⟨_, stepsY_single (.y_red _), .inr (.here _)⟩, fun g => ?_, fun g => ?_, ?_⟩
  · have := TwinLemmaB.gsubB_iff.mpr g
    revert this
    decide +kernel
  · have := TwinLemmaB.gsubB_iff.mpr g
    revert this
    decide +kernel
  · rintro ⟨w, hs, ho⟩
    cases hs with
    | refl =>
      rcases ho with e | h
      · cases e
      · have := TwinLemmaB.targB_iff.mpr h
        revert this
        decide +kernel
    | tail s _ => exact ctlY_normal _ s

-- ## 7. Lemma T: the taint projection

/-- **a y-headed term with at least one argument**: `y u₁ … u_k`, `k ≥ 1`. -/
inductive YH : Tm → Prop
  | base (a : Tm) : YH (.app (.c true) a)
  | app {f : Tm} (a : Tm) : YH f → YH (.app f a)

/-- **the projection** `Proj v v°` (R74 §1.1): `v` and `v°` agree node for node outside the holes; at a hole, `v°`
has a y-headed `U` (with an argument) and `v` an `R_y`-reduct `T` of it. -/
inductive Proj (A B : Tm) : Tm → Tm → Prop
  | S : Proj A B .S .S
  | c (b : Bool) : Proj A B (.c b) (.c b)
  | app {f x f' x' : Tm} : Proj A B f f' → Proj A B x x' → Proj A B (.app f x) (.app f' x')
  | hole {T U : Tm} : YH U → StepsY A B U T → Proj A B T U

theorem proj_refl {A B : Tm} : ∀ t : Tm, Proj A B t t
  | .S => .S
  | .c b => .c b
  | .app f x => .app (proj_refl f) (proj_refl x)

/-- the projected term `R_y`-reduces to the term (each hole `U ⟶* T`). -/
theorem proj_stepsY {A B : Tm} {T U : Tm} (h : Proj A B T U) : StepsY A B U T := by
  induction h with
  | S => exact .refl _
  | c => exact .refl _
  | app _ _ ihf ihx => exact stepsY_trans (stepsY_congL ihf) (stepsY_congR ihx)
  | hole _ hs => exact hs

/-- a y-headed projection absorbs any further step. -/
theorem proj_absorb {A B : Tm} {v v' u : Tm} (h : Proj A B v u) (hu : YH u) (s : StepY A B v v') :
    Proj A B v' u :=
  .hole hu (stepsY_snoc (proj_stepsY h) s)

/-- **one `R_y` step of `v` is matched by at most one S-step of `v°`** [kernel] (R74 §1.1, the four cases). -/
theorem proj_step {A B : Tm} : ∀ {v v' : Tm}, StepY A B v v' → ∀ {u : Tm}, Proj A B v u →
    ∃ u', GT.Steps u u' ∧ Proj A B v' u' := by
  intro v v' s
  induction s with
  | S_red a b c =>
    intro u h
    cases h with
    | hole hU hs => exact ⟨_, .refl _, .hole hU (stepsY_snoc hs (.S_red a b c))⟩
    | app hg hc =>
      cases hg with
      | hole hU hs => exact ⟨_, .refl _, proj_absorb (.app (.hole hU hs) hc) (.app _ hU) (.S_red a b c)⟩
      | app hg1 hb =>
        cases hg1 with
        | hole hU hs =>
          exact ⟨_, .refl _, proj_absorb (.app (.app (.hole hU hs) hb) hc) (.app _ (.app _ hU)) (.S_red a b c)⟩
        | app hg0 ha =>
          cases hg0 with
          | S => exact ⟨_, .single (.S_red _ _ _), .app (.app ha hc) (.app hb hc)⟩
          | hole hU hs =>
            exact ⟨_, .refl _, proj_absorb (.app (.app (.app (.hole hU hs) ha) hb) hc) (.app _ (.app _ (.app _ hU)))
              (.S_red a b c)⟩
  | y_red a =>
    intro u h
    cases h with
    | hole hU hs => exact ⟨_, .refl _, .hole hU (stepsY_snoc hs (.y_red a))⟩
    | app hg ha =>
      cases hg with
      | c => exact ⟨_, .refl _, proj_absorb (.app (.c true) ha) (.base _) (.y_red a)⟩
      | hole hU hs => exact ⟨_, .refl _, proj_absorb (.app (.hole hU hs) ha) (.app _ hU) (.y_red a)⟩
  | appL s ih =>
    intro u h
    cases h with
    | hole hU hs => exact ⟨_, .refl _, .hole hU (stepsY_snoc hs (.appL s))⟩
    | app hf hx =>
      obtain ⟨g', hs, hp⟩ := ih hf
      exact ⟨_, hs.congL, .app hp hx⟩
  | appR s ih =>
    intro u h
    cases h with
    | hole hU hs => exact ⟨_, .refl _, .hole hU (stepsY_snoc hs (.appR s))⟩
    | app hf hx =>
      obtain ⟨x', hs, hp⟩ := ih hx
      exact ⟨_, hs.congR, .app hf hp⟩

theorem proj_steps {A B : Tm} {w v : Tm} (h : StepsY A B w v) :
    ∀ {u : Tm}, Proj A B w u → ∃ u', GT.Steps u u' ∧ Proj A B v u' := by
  induction h with
  | refl => intro u hp; exact ⟨u, .refl _, hp⟩
  | tail s _ ih =>
    intro u hp
    obtain ⟨u₁, h₁, hp₁⟩ := proj_step s hp
    obtain ⟨u', h', hp'⟩ := ih hp₁
    exact ⟨u', h₁.trans h', hp'⟩

/-- **Lemma T (taint projection)** [kernel] (R74 §1.1): for every `R_y`-reduction `t ⟶* v` there is an S-reduction
(y inert) `t ⟶* v°` with `Proj v v°`: `v` and `v°` agree outside the holes, every hole of `v°` is a y-headed term
`y u₁ … u_k` (`k ≥ 1`) that `R_y`-reduces to the corresponding part of `v`. -/
theorem lemmaT {A B t v : Tm} (h : StepsY A B t v) : ∃ v₀, GT.Steps t v₀ ∧ Proj A B v v₀ :=
  proj_steps h (proj_refl t)

-- ## 8. Proposition L

/-- spine length. -/
def spl : Tm → Nat
  | .app f _ => spl f + 1
  | _ => 0

theorem spl_of_isSAB : ∀ {w : Tm}, TwinLemmaB.isSAB w = true → spl w = 2
  | .app (.app .S _) _, _ => rfl
  | .S, h => by cases h
  | .c _, h => by cases h
  | .app .S _, h => by cases h
  | .app (.c _) _, h => by cases h
  | .app (.app (.c _) _) _, h => by cases h
  | .app (.app (.app _ _) _) _, h => by cases h

/-- `τ' u₁ … u_k` has spine length `≥ 3`. -/
theorem spl_sub_yh {X : Tm} (hX : spl X = 2) : ∀ {U : Tm}, YH U → 3 ≤ spl (sub X U) := by
  intro U h
  induction h with
  | base a => show 3 ≤ spl (sub X (.c true)) + 1; show 3 ≤ spl X + 1; omega
  | app a _ ih => show 3 ≤ spl (sub X _) + 1; omega

/-- `τ' u₁ … u_k` has at least `|τ'| + 1` leaves. -/
theorem lc_sub_yh (X : Tm) : ∀ {U : Tm}, YH U → lc X + 1 ≤ lc (sub X U) := by
  intro U h
  induction h with
  | base a =>
    have := TwinLemmaB.lc_pos (sub X a)
    show lc X + 1 ≤ lc X + lc (sub X a)
    omega
  | app a _ ih =>
    have := TwinLemmaB.lc_pos (sub X a)
    show lc X + 1 ≤ lc (sub X _) + lc (sub X a)
    omega

theorem steps_sub_of_stepsY {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) {U T : Tm}
    (h : StepsY A B U T) : GT.Steps (sub (sab A B) U) (sub (sab A B) T) := by
  induction h with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (TwinLemmaB.step_of_stepY hA hB s) ih

/-- **no hole inside `τ`** (R74 §1.2, cases (c), (d)): under (i), (ii), a projection of a subterm of `τ` is the
subterm itself. -/
theorem proj_noHole {A B τ : Tm} (hA : hasY A = false) (hB : hasY B = false) (hτ : hasY τ = false)
    (hi : ∀ T, GSub T τ → T ≠ τ → lc T ≤ lc (sab A B)) (hii : ∀ u, GT.Steps u τ → TwinLemmaB.isSAB u = true) :
    ∀ {w u : Tm}, Proj A B w u → GSub w τ → u = w := by
  intro w u h
  induction h with
  | S => intro; rfl
  | c => intro; rfl
  | app _ _ ihf ihx =>
    intro g
    rw [ihf (gsub_trans (.left (.refl _)) g), ihx (gsub_trans (.right (.refl _)) g)]
  | @hole T U hU hs =>
    intro g
    exfalso
    have hT : hasY T = false := hasY_of_gsub g hτ
    have hst := steps_sub_of_stepsY hA hB hs
    rw [TwinPP.sub_of_hasY hT] at hst
    by_cases e : T = τ
    · subst e
      have h2 := spl_of_isSAB (hii _ hst)
      have h3 := spl_sub_yh (X := sab A B) rfl hU
      omega
    · have h1 := hi T g e
      have h2 := TwinLemmaB.lc_steps hst
      have h3 := lc_sub_yh (sab A B) hU
      omega

/-- an argument occurrence of `τ` in `v` is one in `v°`, or lies strictly inside a hole. -/
theorem proj_occ {A B τ : Tm} (hA : hasY A = false) (hB : hasY B = false) (hτ : hasY τ = false)
    (hi : ∀ T, GSub T τ → T ≠ τ → lc T ≤ lc (sab A B)) (hii : ∀ u, GT.Steps u τ → TwinLemmaB.isSAB u = true) :
    ∀ {v u : Tm}, Proj A B v u → TArgIn τ v →
      TArgIn τ u ∨ ∃ U, GSub U u ∧ YH U ∧ ∃ T, StepsY A B U T ∧ TArgIn τ T := by
  intro v u h
  induction h with
  | S => intro h; cases h
  | c => intro h; cases h
  | @app f x f' x' _ hx ihf ihx =>
    intro h
    cases h with
    | here =>
      rw [proj_noHole hA hB hτ hi hii hx (.refl _)]
      exact .inl (.here _)
    | left h =>
      rcases ihf h with h' | ⟨U, g, hU, T, hs, hT⟩
      · exact .inl (.left h')
      · exact .inr ⟨U, .left g, hU, T, hs, hT⟩
    | right h =>
      rcases ihx h with h' | ⟨U, g, hU, T, hs, hT⟩
      · exact .inl (.right h')
      · exact .inr ⟨U, .right g, hU, T, hs, hT⟩
  | @hole T U hU hs => intro h; exact .inr ⟨U, .refl _, hU, T, hs, h⟩

/-- reducing a subterm in place by `R_y` keeps an argument occurrence created inside it. -/
theorem targ_in_place {A B τ U T : Tm} (hs : StepsY A B U T) (hT : TArgIn τ T) :
    ∀ {w : Tm}, GSub U w → ∃ w', StepsY A B w w' ∧ TArgIn τ w' := by
  intro w g
  induction g with
  | refl => exact ⟨T, hs, hT⟩
  | left _ ih => obtain ⟨w', s, h⟩ := ih; exact ⟨_, stepsY_congL s, .left h⟩
  | right _ ih => obtain ⟨w', s, h⟩ := ih; exact ⟨_, stepsY_congR s, .right h⟩

/-- **Proposition L (localisation)** [kernel] (R74 §1.2): `A`, `B`, `τ` y-free, (i) every proper subterm of `τ` has
at most `|S A B|` leaves, (ii) every element of `P(τ)` has the form `S X Y`. Then for **every** `{S, y}`-term `t`:
some `R_y`-reduct of `t` shows `τ` unapplied ⇔ some S-reduct does, or some S-reduct of `t` contains a y-headed
subterm `U = y u₁ … u_k` (`k ≥ 1`) one of whose `R_y`-reducts has `τ` as a right child. -/
theorem propL {A B τ : Tm} (hA : hasY A = false) (hB : hasY B = false) (hτ : hasY τ = false)
    (hi : ∀ T, GSub T τ → T ≠ τ → lc T ≤ lc (sab A B)) (hii : ∀ u, GT.Steps u τ → TwinLemmaB.isSAB u = true)
    (t : Tm) : (∃ v, StepsY A B t v ∧ UOcc τ v) ↔
      Reach (UOcc τ) t ∨ ∃ w, GT.Steps t w ∧ ∃ U, GSub U w ∧ YH U ∧ ∃ T, StepsY A B U T ∧ TArgIn τ T := by
  constructor
  · rintro ⟨v, hv, ho⟩
    obtain ⟨v₀, hs, hp⟩ := lemmaT hv
    rcases ho with rfl | ha
    · exact .inl ⟨v₀, hs, .inl (proj_noHole hA hB hτ hi hii hp (.refl _))⟩
    · rcases proj_occ hA hB hτ hi hii hp ha with h | h
      · exact .inl ⟨v₀, hs, .inr h⟩
      · exact .inr ⟨v₀, hs, h⟩
  · rintro (⟨w, hs, ho⟩ | ⟨w, hs, U, g, -, T, hU, hT⟩)
    · exact ⟨w, stepsY_of_steps hs, ho⟩
    · obtain ⟨w', s', h'⟩ := targ_in_place hU hT g
      exact ⟨w', stepsY_trans (stepsY_of_steps hs) s', .inr h'⟩

/-- a y-headed term contains a node `y a`. -/
theorem yh_node : ∀ {U : Tm}, YH U → ∃ a, GSub (.app (.c true) a) U := by
  intro U h
  induction h with
  | base a => exact ⟨a, .refl _⟩
  | app _ _ ih => obtain ⟨a, g⟩ := ih; exact ⟨a, .left g⟩

/-- **Proposition F\* from Proposition L** [kernel] (R74 §1.2, consequence 1): if `y` is never applied in an S-reduct
of `t` (frozen), the y-rule adds nothing: an `R_y`-reduct shows `τ` unapplied ⇔ an S-reduct does. -/
theorem propFStar_L {A B τ : Tm} (hA : hasY A = false) (hB : hasY B = false) (hτ : hasY τ = false)
    (hi : ∀ T, GSub T τ → T ≠ τ → lc T ≤ lc (sab A B)) (hii : ∀ u, GT.Steps u τ → TwinLemmaB.isSAB u = true)
    {t : Tm} (hf : ∀ v, GT.Steps t v → ∀ a, ¬ GSub (.app (.c true) a) v) :
    (∃ v, StepsY A B t v ∧ UOcc τ v) ↔ Reach (UOcc τ) t := by
  rw [propL hA hB hτ hi hii t]
  refine ⟨fun h => h.elim id fun ⟨w, hs, U, g, hU, _⟩ => ?_, .inl⟩
  obtain ⟨a, ga⟩ := yh_node hU
  exact absurd (gsub_trans ga g) (hf w hs a)

/-- condition (i) as a Boolean: `τ = f x` with `|f|, |x| ≤ |τ'|`. -/
def condI (τ τ' : Tm) : Bool :=
  match τ with
  | .app f x => decide (lc f ≤ lc τ') && decide (lc x ≤ lc τ')
  | _ => false

theorem condI_sound {τ τ' : Tm} (h : condI τ τ' = true) : ∀ T, GSub T τ → T ≠ τ → lc T ≤ lc τ' := by
  intro T g e
  match τ, h, g with
  | .app f x, h, g =>
    simp only [condI, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases TwinPP.GSub.app_inv g with rfl | g | g
    · exact absurd rfl e
    · exact Nat.le_trans (lc_gsub g) h.1
    · exact Nat.le_trans (lc_gsub g) h.2

/-- **side condition (i) of Proposition L at the eight P1–P4 sides** [kernel] (R74 §1.2: the largest proper subterm
has 5–8 leaves against `|τ'| + 1 = 9`–`15`), for both orders of each pair; and every side is `S A B` with
`A`, `B` = `aOf`, `bOf`. -/
theorem condsOK_pairs : TwinLemmaB.pairs.all (fun p => condI p.1 p.2 && condI p.2 p.1 &&
    (sab (aOf p.1) (bOf p.1) == p.1) && (sab (aOf p.2) (bOf p.2) == p.2)) = true := by decide +kernel

/-- **Proposition L at the P1–P4 pairs** [kernel]: for each ordered pair `(τ, τ')` of a P1–P4 pair
(`τ' = S A B` the filler), the equivalence of `propL` for every `{S, y}`-term `t`. -/
theorem propL_sides {τ τ' : Tm} (hp : (τ, τ') ∈ TwinLemmaB.pairs ∨ (τ', τ) ∈ TwinLemmaB.pairs) (t : Tm) :
    (∃ v, StepsY (aOf τ') (bOf τ') t v ∧ UOcc τ v) ↔
      Reach (UOcc τ) t ∨ ∃ w, GT.Steps t w ∧ ∃ U, GSub U w ∧ YH U ∧
        ∃ T, StepsY (aOf τ') (bOf τ') U T ∧ TArgIn τ T := by
  have hc := condsOK_pairs
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  have hs : τ ∈ TwinLemmaB.sides ∧ τ' ∈ TwinLemmaB.sides ∧ condI τ τ' = true ∧ sab (aOf τ') (bOf τ') = τ' := by
    rcases hp with hp | hp
    · obtain ⟨⟨⟨h1, _⟩, _⟩, h4⟩ := hc _ hp
      refine ⟨?_, ?_, h1, h4⟩ <;>
      · simp only [TwinLemmaB.pairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [TwinLemmaB.sides]
    · obtain ⟨⟨⟨_, h2⟩, h3⟩, _⟩ := hc _ hp
      refine ⟨?_, ?_, h2, h3⟩ <;>
      · simp only [TwinLemmaB.pairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [TwinLemmaB.sides]
  obtain ⟨hτ, hτ', hI, he⟩ := hs
  have hy' : hasY (sab (aOf τ') (bOf τ')) = false := by
    rw [he]
    simp only [TwinLemmaB.sides, List.mem_cons, List.not_mem_nil, or_false] at hτ'
    rcases hτ' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact TwinPP.hasY_ofT _
  have hyτ : hasY τ = false := by
    simp only [TwinLemmaB.sides, List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact TwinPP.hasY_ofT _
  have hy'' : ((false || hasY (aOf τ')) || hasY (bOf τ')) = false := hy'
  simp only [Bool.false_or, Bool.or_eq_false_iff] at hy''
  refine propL hy''.1 hy''.2 hyτ (fun T g e => he ▸ condI_sound hI T g e) (fun u hu => ?_) t
  have hm := (TwinLemmaB.pre_iff_sides hτ u).mp hu
  have hshape := TwinLemmaB.preStar_shape
  simp only [List.all_eq_true] at hshape
  exact hshape τ hτ u hm

-- ## 9. Non-vacuity witnesses for one-sided certificates

/-- the root contractum, if the root is a redex. -/
def rootRed : Tm → List Tm
  | .app (.app (.app .S a) b) c => [.app (.app a c) (.app b c)]
  | _ => []

/-- **all one-step S-reducts** (root first, then the function part, then the argument). -/
def red1 : Tm → List Tm
  | .app f x => rootRed (.app f x) ++ (red1 f).map (fun f' => .app f' x) ++ (red1 x).map (fun x' => .app f x')
  | _ => []

theorem step_of_rootRed {v w : Tm} (h : w ∈ rootRed v) : GT.Step v w := by
  match v, h with
  | .app (.app (.app .S a) b) c, h =>
    simp only [rootRed, List.mem_singleton] at h
    subst h
    exact .S_red a b c

theorem step_of_red1 : ∀ {v w : Tm}, w ∈ red1 v → GT.Step v w
  | .S, _, h => by cases h
  | .c _, _, h => by cases h
  | .app f x, w, h => by
    simp only [red1, List.mem_append, List.mem_map] at h
    rcases h with (h | ⟨f', hf, rfl⟩) | ⟨x', hx, rfl⟩
    · exact step_of_rootRed h
    · exact .appL (step_of_red1 hf)
    · exact .appR (step_of_red1 hx)

/-- follow a path of reduct indices. -/
def follow : Tm → List Nat → Option Tm
  | t, [] => some t
  | t, i :: is =>
    match (red1 t)[i]? with
    | some u => follow u is
    | none => none

theorem steps_of_follow : ∀ {t w : Tm} {p : List Nat}, follow t p = some w → GT.Steps t w
  | t, w, [], h => by
    simp only [follow, Option.some.injEq] at h
    subst h
    exact .refl _
  | t, w, i :: is, h => by
    simp only [follow] at h
    split at h
    · rename_i u hu
      exact .tail (step_of_red1 (List.mem_of_getElem? hu)) (steps_of_follow h)
    · cases h

/-- no repetitions (Boolean). -/
def nodupB : List Tm → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

theorem nodup_of_nodupB : ∀ {L : List Tm}, nodupB L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hx => ?_, nodup_of_nodupB h.2⟩
    rw [List.contains_iff_mem.mpr hx] at h
    cases h.1

/-- the endpoints of the paths. -/
def ends (t : Tm) (ps : List (List Nat)) : List Tm := ps.map fun p => (follow t p).getD t

/-- **the non-vacuity check**: every path leads to a proper reduct of `t` containing `τ`, never unapplied there;
the endpoints are pairwise distinct. -/
def nvB (t τ : Tm) (ps : List (List Nat)) : Bool :=
  ps.all (fun p => match follow t p with
    | some w => (w != t) && TwinLemmaB.gsubB τ w && !TwinLemmaB.upreB [τ] w
    | none => false) && nodupB (ends t ps)

theorem uocc_of_upreB {τ w : Tm} (h : UOcc τ w) : TwinLemmaB.upreB [τ] w = true := by
  simp only [TwinLemmaB.upreB, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_iff_eq,
    TwinLemmaB.targB_iff]
  exact h

/-- **non-vacuity from the check** [kernel]: `|ps|` pairwise distinct proper reducts of `t`, each containing `τ` as a
subterm and none showing it unapplied. -/
theorem nv_of_nvB {t τ : Tm} {ps : List (List Nat)} (h : nvB t τ ps = true) :
    ∃ ws : List Tm, ws.length = ps.length ∧ ws.Nodup ∧
      ∀ w ∈ ws, w ≠ t ∧ GT.Steps t w ∧ GSub τ w ∧ ¬ UOcc τ w := by
  simp only [nvB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨ends t ps, by simp [ends], nodup_of_nodupB h.2, ?_⟩
  intro w hw
  simp only [ends, List.mem_map] at hw
  obtain ⟨p, hp, rfl⟩ := hw
  have hc := h.1 p hp
  split at hc
  · rename_i w e
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hc
    rw [e]
    refine ⟨hc.1.1, steps_of_follow e, TwinLemmaB.gsubB_iff.mp hc.1.2, fun ho => ?_⟩
    rw [uocc_of_upreB (w := w) ho] at hc
    cases hc.2
  · cases hc

/-- `τ` is not a subterm of `t` (Boolean form). -/
theorem not_gsub_of {τ t : Tm} (h : TwinLemmaB.gsubB τ t = false) : ¬ GSub τ t := fun g => by
  rw [TwinLemmaB.gsubB_iff.mpr g] at h
  cases h

end TwinPropN
