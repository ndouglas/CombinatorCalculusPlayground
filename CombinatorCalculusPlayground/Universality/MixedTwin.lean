import CombinatorCalculusPlayground.Universality.RightPath
import CombinatorCalculusPlayground.Universality.TwinMHThetaCerts0

/-!
# Stage 592 (R117 / R118): the mixed-pair part of C120 — two labels, then any number of labels

Promoted from three reviewed Lean prototypes: R117 (Stage 590, `R117Mixed.lean`, reviewed once, 1 B / 2 m applied),
the R117 reviewer's side lemma (`RevMT.lean`, `mT4_side`), and R118 (Stage 591, `R118KLabel.lean`, reviewed once,
0 B / 2 m applied) with the R118 reviewer's non-vacuity witness (`CB_hyps`) and forward specialisation. Imports only
`Universality.RightPath` (hence `JoinRhSuf`) and `Universality.TwinMHThetaCerts0`; no existing module is edited.
Axioms ⊆ [propext, Quot.sound].

Deduplication: one copy of `mT4_side` (R118 had copied the reviewer's lemma); R117's two-valued M (`mv2`, `mv2_lt`,
`mv2_step(s)`, `mv2_applied`, `mval_ctxOf`, `mval_dctx` and its own `mval_toCtx`) is dropped: `dctx_eq` identifies the
two-label derived context with the k-label one (`dctx q C = toCtx (lsub 1 (gOf q) C)`), so `hacc_dctx` is a corollary
of `hacc_sub`. One copy of the Q1 sides (`q1a`, `q1b`; R118's local notations `Q1a` / `Q1b` replaced by them) and of
the witness notations. Renames (library clashes): R118's `sub` → `lsub`, `E1` / `E2` → `C3E1` / `C3E2`; reviewer's
`triv_fwd` → `c129K_of_c120mixedK`.

Contexts are `C45.GT Nat`; labels are the constants `c i` occurring in `C`; fillings `fillH τ C`; H is label-blind
(`CertAut.Hacc (TwinEQ.toCtx C)`).

* **`mT4_side`** [kernel; reviewer R117]: a FreeTwin pair not both `S S _` has a side of M-value 4.
* **Two labels** (R117; head label `c 0`, applied label `c 1`; any other constant is read as the head label, so these
  results are about two-label fillings, R117 review B1). `fm p q`, derived one-label context `dctx q C`.
  **`mixed_iff_same`**: with `c 1` only applied in an S-reduct and `TwinLaw 1 q q′`, `C[p,q] ⋈ C[p′,q′] ⟺ D[p] ⋈ D[p′]`;
  `hacc_dctx` (mT q = 4 ⇒ `Hacc D = Hacc C`); `mixed_joinable_iff_Hacc`, `mixed_freeTwin_iff_Hacc`
  (`_C122`: every FreeTwin head pair, conditional on `RightPath.C122`); **`c120mixed_applied`**; `c120mixed_of_c43`;
  `mixed_E7_applied`; certificate families `mh_sep_freeTwin`, `th_sep_freeTwin`.
* **Any number of labels** (R118). `lsub j u C` replaces `c j` by `u`; `elim_step` eliminates an only-applied label at
  its M-value-4 side (same joinability, same H verdict, `Labs` kept, fewer constants); `reduce_aux` inducts on `nc`.
  **`c120mixedK_iff : C120mixedK ↔ C120same ∧ C129K`**, content `c120mixedK_of`. `C120mixedK`, `C120same`, `C129K`
  are `Prop` definitions (open statements) used only as explicit hypotheses or as sides of the iff; all three carry
  the per-label restriction "not both sides `S S _`". `C129K` is C129 restricted to non-SS pairs (R118 review m1: not
  a strengthening; its content lies in non-normal class-B contexts).
* Witnesses (non-vacuity): Q1 / P1 mixtures on two labels (W1 strata route, W2 MH certificate `TwinMH.Ex.e1`, W3 Θ
  certificate `theta_0[43]` with Q1 at the applied hole) and control `ctl_q1_p1`; the 3-label instance `w3lab`
  (`S (S y₀) (y₁ (y₂ S))`, Q1 / P1 / swapped Q1) and control `ctl3`; `CB_hyps`: C129K's hypotheses are inhabited.

K-free throughout (fillers via `FreeTwin` / `KFree`); no classical case split.
-/

set_option autoImplicit false

open Term

namespace MixedTwin

open C45 (GT)
open TwinElim (TwinLaw appliedGE appAux occursC)
open TwinRouteH (fillH)
open TwinEQ (FreeTwin IsSS mT)
open TwinFinalHit (RhSuf ClsFH0)

-- ## 0. One side of M-value 4 (the R117 reviewer's lemma)

/-- **one side of M-value 4** [reviewer R117 `mT4_side`]: for a FreeTwin pair not both `S S _`, at least one side has
M-value 4. -/
theorem mT4_side {q q' : Term} (ft : FreeTwin q q') (hSS : ¬ (IsSS q ∧ IsSS q')) : mT q = 4 ∨ mT q' = 4 := by
  obtain ⟨x₁, x₂, h₁, h₂, w, s₁, s₂⟩ := ft.tw
  have k₁ := ft.twinPair.k₁
  have k₂ := ft.twinPair.k₂
  rcases TwinEQ.side_cases k₁ ft.n₁ with sm₁ | ss₁ | m₁
  · rcases TwinEQ.side_cases k₂ ft.n₂ with sm₂ | ss₂ | m₂
    · have e₁ := (TwinEQ.small_normal sm₁ h₁ ft.n₁).steps_eq s₁
      have e₂ := (TwinEQ.small_normal sm₂ h₂ ft.n₂).steps_eq s₂
      have hx := (C45.GT.app.inj (e₁.trans e₂.symm)).1
      subst hx
      exact absurd (TwinEQ.emb_inj h₁ h₂) ft.ne
    · exact (TwinEQ.not_small_ss sm₁ ss₂ ft.n₁ ft.n₂ h₁ h₂ s₁ s₂).elim
    · exact Or.inr m₂
  · rcases TwinEQ.side_cases k₂ ft.n₂ with sm₂ | ss₂ | m₂
    · exact (TwinEQ.not_small_ss sm₂ ss₁ ft.n₂ ft.n₁ h₂ h₁ s₂ s₁).elim
    · exact absurd ⟨ss₁, ss₂⟩ hSS
    · exact Or.inr m₂
  · exact Or.inl m₁

-- ## 1. Substitution of a closed term for a label

/-- the `GT` copy of a closed term (`K ↦ S`; only K-free terms are used). -/
def gOf : Term → GT Nat
  | .S => .S
  | .K => .S
  | .app f x => .app (gOf f) (gOf x)

/-- replace the constant `c j` by `u`. -/
def lsub (j : Nat) (u : GT Nat) : GT Nat → GT Nat
  | .S => .S
  | .c i => if i = j then u else .c i
  | .app f x => .app (lsub j u f) (lsub j u x)

/-- the number of constant occurrences. -/
def nc : GT Nat → Nat
  | .S => 0
  | .c _ => 1
  | .app f x => nc f + nc x

theorem fillH_gOf (ρ : Nat → Term) : ∀ {q : Term}, KFree q → fillH ρ (gOf q) = q
  | .S, _ => rfl
  | .app _ _, .app hf hx => by
    show app (fillH ρ (gOf _)) (fillH ρ (gOf _)) = _
    rw [fillH_gOf ρ hf, fillH_gOf ρ hx]

theorem fillH_sub (ρ : Nat → Term) (j : Nat) (u : GT Nat) :
    ∀ C : GT Nat, fillH ρ (lsub j u C) = fillH (TwinElim.upd ρ j (fillH ρ u)) C
  | .S => rfl
  | .c i => by
    show fillH ρ (if i = j then u else .c i) = (if i = j then fillH ρ u else ρ i)
    by_cases h : i = j
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; rfl
  | .app f x => by
    show app (fillH ρ (lsub j u f)) (fillH ρ (lsub j u x)) = app (fillH _ f) (fillH _ x)
    rw [fillH_sub ρ j u f, fillH_sub ρ j u x]

/-- **the derived context is a plain context**: filling `C[c j := q]` is filling `C` with `q` at `j`. -/
theorem fillH_sub_gOf (ρ : Nat → Term) (j : Nat) {q : Term} (hk : KFree q) (C : GT Nat) :
    fillH ρ (lsub j (gOf q) C) = fillH (TwinElim.upd ρ j q) C := by
  rw [fillH_sub, fillH_gOf ρ hk]

theorem upd_same (ρ : Nat → Term) (j : Nat) : TwinElim.upd ρ j (ρ j) = ρ := by
  funext i
  show (if i = j then ρ j else ρ i) = ρ i
  by_cases h : i = j
  · rw [if_pos h, h]
  · rw [if_neg h]

theorem occursC_gOf (i : Nat) : ∀ q : Term, occursC i (gOf q) = false
  | .S => rfl
  | .K => rfl
  | .app f x => by
    show (occursC i (gOf f) || occursC i (gOf x)) = false
    rw [occursC_gOf i f, occursC_gOf i x]; rfl

/-- after the substitution, the occurring labels are among the old ones, and `j` no longer occurs. -/
theorem occursC_sub (i j : Nat) (q : Term) :
    ∀ C : GT Nat, occursC i (lsub j (gOf q) C) = true → occursC i C = true ∧ i ≠ j
  | .S, h => by cases h
  | .c k, h => by
    by_cases hk : k = j
    · subst hk
      have : occursC i (lsub k (gOf q) (.c k)) = occursC i (gOf q) := by
        show occursC i (if k = k then gOf q else .c k) = _
        rw [if_pos rfl]
      rw [this, occursC_gOf] at h; cases h
    · have : lsub j (gOf q) (.c k) = .c k := by
        show (if k = j then gOf q else .c k) = .c k
        rw [if_neg hk]
      rw [this] at h
      have hki : k = i := of_decide_eq_true h
      subst hki
      exact ⟨h, hk⟩
  | .app f x, h => by
    simp only [lsub, occursC, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact ⟨Or.inl (occursC_sub i j q f h).1, (occursC_sub i j q f h).2⟩
    · exact ⟨Or.inr (occursC_sub i j q x h).1, (occursC_sub i j q x h).2⟩

theorem nc_gOf : ∀ q : Term, nc (gOf q) = 0
  | .S => rfl
  | .K => rfl
  | .app f x => by show nc (gOf f) + nc (gOf x) = 0; rw [nc_gOf f, nc_gOf x]

theorem nc_sub_le (j : Nat) (q : Term) : ∀ C : GT Nat, nc (lsub j (gOf q) C) ≤ nc C
  | .S => Nat.le_refl _
  | .c k => by
    show nc (if k = j then gOf q else .c k) ≤ 1
    by_cases h : k = j
    · rw [if_pos h, nc_gOf]; exact Nat.zero_le _
    · rw [if_neg h]; exact Nat.le_refl _
  | .app f x => Nat.add_le_add (nc_sub_le j q f) (nc_sub_le j q x)

/-- **the measure drops** when the eliminated label occurs. -/
theorem nc_sub_lt (j : Nat) (q : Term) : ∀ C : GT Nat, occursC j C = true → nc (lsub j (gOf q) C) < nc C
  | .S, h => by cases h
  | .c k, h => by
    have hk : k = j := of_decide_eq_true h
    show nc (if k = j then gOf q else .c k) < 1
    rw [if_pos hk, nc_gOf]; exact Nat.zero_lt_one
  | .app f x, h => by
    simp only [occursC, Bool.or_eq_true] at h
    show nc (lsub j (gOf q) f) + nc (lsub j (gOf q) x) < nc f + nc x
    rcases h with h | h
    · exact Nat.add_lt_add_of_lt_of_le (nc_sub_lt j q f h) (nc_sub_le j q x)
    · exact Nat.add_lt_add_of_le_of_lt (nc_sub_le j q f) (nc_sub_lt j q x h)

-- ## 2. M with a valuation of the labels; H is blind to an only-applied label filled by an M-value-4 term

/-- M's value with `c i` read as `v i`. -/
def mvf (v : Nat → Nat) : GT Nat → Nat
  | .S => 0
  | .c i => v i
  | .app f x => CertAut.M.d (mvf v f) (mvf v x)

theorem mval_toCtx : ∀ C : GT Nat, CertAut.mval (TwinEQ.toCtx C) = mvf (fun _ => 1) C
  | .S => rfl
  | .c _ => rfl
  | .app f x => by
    show CertAut.M.d (CertAut.mval (TwinEQ.toCtx f)) (CertAut.mval (TwinEQ.toCtx x)) = CertAut.M.d (mvf _ f) (mvf _ x)
    rw [mval_toCtx f, mval_toCtx x]

theorem mvf_gOf (v : Nat → Nat) : ∀ q : Term, mvf v (gOf q) = mT q
  | .S => rfl
  | .K => rfl
  | .app f x => by
    show CertAut.M.d (mvf v (gOf f)) (mvf v (gOf x)) = CertAut.M.d (mT f) (mT x)
    rw [mvf_gOf v f, mvf_gOf v x]

theorem mvf_sub (v : Nat → Nat) (j : Nat) (u : GT Nat) :
    ∀ C : GT Nat, mvf v (lsub j u C) = mvf (fun i => if i = j then mvf v u else v i) C
  | .S => rfl
  | .c i => by
    show mvf v (if i = j then u else .c i) = (if i = j then mvf v u else v i)
    by_cases h : i = j
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; rfl
  | .app f x => by
    show CertAut.M.d (mvf v (lsub j u f)) (mvf v (lsub j u x)) = CertAut.M.d (mvf _ f) (mvf _ x)
    rw [mvf_sub v j u f, mvf_sub v j u x]

theorem mvf_lt {v : Nat → Nat} (hv : ∀ i, v i < 40) : ∀ C : GT Nat, mvf v C < 40
  | .S => by show 0 < 40; decide
  | .c i => hv i
  | .app f x => SAlg.d_lt CertAut.M_check (mvf_lt hv f) (mvf_lt hv x)

theorem mvf_step {v : Nat → Nat} (hv : ∀ i, v i < 40) {C D : GT Nat} (h : C45.GT.Step C D) : mvf v D = mvf v C := by
  induction h with
  | S_red x y z => exact (SAlg.model CertAut.M_check (mvf_lt hv x) (mvf_lt hv y) (mvf_lt hv z)).symm
  | appL _ ih => simp only [mvf, ih]
  | appR _ ih => simp only [mvf, ih]

theorem mvf_steps {v : Nat → Nat} (hv : ∀ i, v i < 40) {C D : GT Nat} (h : C45.GT.Steps C D) :
    mvf v D = mvf v C := by
  induction h with
  | refl => rfl
  | tail s _ ih => rw [ih, mvf_step hv s]

/-- **applied occurrences do not see 1 vs 4** (rows 1 and 4 of M are equal), any valuation of the other labels. -/
theorem mvf_applied {v w : Nat → Nat} {j : Nat} (hv : v j = 4) (hw : w j = 1) (ho : ∀ i, i ≠ j → v i = w i) :
    ∀ (C : GT Nat) (n : Nat), appAux j 1 n C = true →
      (∀ m, CertAut.M.d (mvf v C) m = CertAut.M.d (mvf w C) m) ∧ (n = 0 → mvf v C = mvf w C)
  | .S, _, _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .c k, n, h => by
    by_cases hk : k = j
    · subst hk
      simp only [appAux, if_true, decide_eq_true_eq] at h
      refine ⟨fun m => ?_, fun hn => by omega⟩
      show CertAut.M.d (v k) m = CertAut.M.d (w k) m
      rw [hv, hw]
      exact (C43P.d1_eq_d4 m).symm
    · have e : mvf v (.c k) = mvf w (.c k) := ho k hk
      exact ⟨fun m => by rw [e], fun _ => e⟩
  | .app f x, n, h => by
    simp only [appAux, Bool.and_eq_true] at h
    have hf := (mvf_applied hv hw ho f (n + 1) h.1).1
    have hx := (mvf_applied hv hw ho x 0 h.2).2 rfl
    have e : mvf v (.app f x) = mvf w (.app f x) := by
      show CertAut.M.d (mvf v f) (mvf v x) = CertAut.M.d (mvf w f) (mvf w x)
      rw [hx, hf]
    exact ⟨fun m => by rw [e], fun _ => e⟩

/-- **H-acceptance survives the elimination**: `c j` only applied in an S-reduct `C′` of `C`, `mT q = 4` ⇒
`Hacc (C[c j := q]) = Hacc C` (label-blind). -/
theorem hacc_sub {j : Nat} {q : Term} (h4 : mT q = 4) {C C' : GT Nat} (hs : C45.GT.Steps C C')
    (happ : appliedGE j 1 C' = true) :
    CertAut.Hacc (TwinEQ.toCtx (lsub j (gOf q) C)) = CertAut.Hacc (TwinEQ.toCtx C) := by
  unfold CertAut.Hacc
  rw [mval_toCtx, mval_toCtx, mvf_sub, mvf_gOf, h4]
  have b4 : ∀ i, (fun i => if i = j then 4 else 1 : Nat → Nat) i < 40 := fun i => by
    show (if i = j then 4 else 1) < 40
    split <;> decide
  have b1 : ∀ _ : Nat, (1 : Nat) < 40 := fun _ => by decide
  have e1 := mvf_steps b4 hs
  have e2 := mvf_steps (v := fun _ => 1) b1 hs
  have e3 := (mvf_applied (v := fun i => if i = j then 4 else 1) (w := fun _ => 1) (j := j) (if_pos rfl) rfl
    (fun i hi => if_neg hi) C' 0 happ).2 rfl
  rw [← e1, e3, e2]

/-- a context with no labels is H-accepted (every closed M-value accepts). -/
theorem hacc_closed {C : GT Nat} (h : ∀ i, occursC i C = false) : CertAut.Hacc (TwinEQ.toCtx C) = true := by
  have hcv : ∀ (v : Nat → Nat) (C : GT Nat), (∀ i, occursC i C = false) → mvf v C ∈ TwinEQ.cv := by
    intro v C
    induction C with
    | S => intro _; show 0 ∈ TwinEQ.cv; decide
    | c k => intro h; have := h k; simp [occursC] at this
    | app f x ihf ihx =>
      intro h
      have hf : ∀ i, occursC i f = false := fun i => by
        have := h i; simp only [occursC, Bool.or_eq_false_iff] at this; exact this.1
      have hx : ∀ i, occursC i x = false := fun i => by
        have := h i; simp only [occursC, Bool.or_eq_false_iff] at this; exact this.2
      exact (TwinEQ.cv_app (ihf hf) (ihx hx)).1
  have hacc : TwinEQ.cv.all CertAut.macc = true := by decide
  unfold CertAut.Hacc
  rw [mval_toCtx]
  exact List.all_eq_true.mp hacc _ (hcv _ C h)

-- ## 3. Two labels (R117): head label `c 0`, applied label `c 1`

/-- a closed term as a hole-free context (`K ↦ S`; only K-free terms are used). -/
def ctxOf : Term → Ctx
  | .S => .S
  | .K => .S
  | .app f x => .app (ctxOf f) (ctxOf x)

theorem fill_ctxOf (v : Term) : ∀ {q : Term}, KFree q → fill (ctxOf q) v = q
  | .S, _ => rfl
  | .app _ _, .app hf hx => by
    show app (fill (ctxOf _) v) (fill (ctxOf _) v) = _
    rw [fill_ctxOf v hf, fill_ctxOf v hx]

/-- the two-label filler map: `c 1 ↦ q`, every other constant `↦ p`. -/
def fm (p q : Term) : Nat → Term := fun k => if k = 1 then q else p

/-- **the derived context** `D = C[c 1 := q]`, every other constant a hole. -/
def dctx (q : Term) : GT Nat → Ctx
  | .S => .S
  | .c k => if k = 1 then ctxOf q else .hole
  | .app f x => .app (dctx q f) (dctx q x)

theorem fill_dctx {q : Term} (hk : KFree q) (p : Term) : ∀ C : GT Nat, fill (dctx q C) p = fillH (fm p q) C
  | .S => rfl
  | .c k => by
    show fill (if k = 1 then ctxOf q else .hole) p = (if k = 1 then q else p)
    by_cases h : k = 1
    · rw [if_pos h, if_pos h]; exact fill_ctxOf p hk
    · rw [if_neg h, if_neg h]; rfl
  | .app f x => by
    show app (fill (dctx q f) p) (fill (dctx q x) p) = app (fillH _ f) (fillH _ x)
    rw [fill_dctx hk p f, fill_dctx hk p x]

theorem toCtx_gOf : ∀ q : Term, TwinEQ.toCtx (gOf q) = ctxOf q
  | .S => rfl
  | .K => rfl
  | .app f x => by
    show Ctx.app (TwinEQ.toCtx (gOf f)) (TwinEQ.toCtx (gOf x)) = Ctx.app (ctxOf f) (ctxOf x)
    rw [toCtx_gOf f, toCtx_gOf x]

/-- **the two-label derived context is the k-label one**: `dctx q C = toCtx (C[c 1 := q])`. -/
theorem dctx_eq (q : Term) : ∀ C : GT Nat, dctx q C = TwinEQ.toCtx (lsub 1 (gOf q) C)
  | .S => rfl
  | .c k => by
    show (if k = 1 then ctxOf q else .hole) = TwinEQ.toCtx (if k = 1 then gOf q else .c k)
    by_cases h : k = 1
    · rw [if_pos h, if_pos h, toCtx_gOf]
    · rw [if_neg h, if_neg h]; rfl
  | .app f x => by
    show Ctx.app (dctx q f) (dctx q x) = Ctx.app (TwinEQ.toCtx (lsub 1 (gOf q) f)) (TwinEQ.toCtx (lsub 1 (gOf q) x))
    rw [dctx_eq q f, dctx_eq q x]

/-- **H is blind to an applied label filled by an M-value-4 term**: if `c 1` occurs only applied in an S-reduct `C′`
of `C` and `mT q = 4`, then `Hacc (dctx q C) = Hacc C` (label-blind; `hacc_sub` at `j = 1`). -/
theorem hacc_dctx {q : Term} (h4 : mT q = 4) {C C' : GT Nat} (hs : C45.GT.Steps C C')
    (happ : appliedGE 1 1 C' = true) : CertAut.Hacc (dctx q C) = CertAut.Hacc (TwinEQ.toCtx C) := by
  rw [dctx_eq]
  exact hacc_sub h4 hs happ

/-- **Lemma E reduction**: changing the applied label between twins keeps joinability. -/
theorem mixed_reduce {C C' : GT Nat} (hs : C45.GT.Steps C C') (happ : appliedGE 1 1 C' = true)
    {p p' q q' : Term} (hq : TwinLaw 1 q q') :
    Joinable (fillH (fm p q) C) (fillH (fm p' q') C) ↔ Joinable (fillH (fm p q) C) (fillH (fm p' q) C) := by
  have hm : Joinable (fillH (fm p' q) C) (fillH (fm p' q') C) := by
    refine TwinElim.lemmaE_occ (j := 1) hs happ ?_ ?_
    · show TwinLaw 1 (if (1 : Nat) = 1 then q else p') (if (1 : Nat) = 1 then q' else p')
      rw [if_pos rfl, if_pos rfl]; exact hq
    · intro i hi _
      show (if i = 1 then q else p') = (if i = 1 then q' else p')
      rw [if_neg hi, if_neg hi]
  exact ⟨fun h => h.trans hm.symm, fun h => h.trans hm⟩

/-- **mixed = same-pair on the derived context**. -/
theorem mixed_iff_same {C C' : GT Nat} (hs : C45.GT.Steps C C') (happ : appliedGE 1 1 C' = true)
    {p p' q q' : Term} (hq : TwinLaw 1 q q') (hkq : KFree q) :
    Joinable (fillH (fm p q) C) (fillH (fm p' q') C) ↔ Joinable (fill (dctx q C) p) (fill (dctx q C) p') := by
  rw [mixed_reduce hs happ hq, fill_dctx hkq, fill_dctx hkq]

/-- **C120's mixed part on applied-label contexts, strata form**: `(p, p′)` a twin pair with rh-SUF at the head
label, `(q, q′)` any arity-1 twins at the applied label with `q` K-free of M-value 4, the derived context in
L(H) ∪ P ∪ P*A(st p): the mixed fillings are joinable iff `C` is H-accepted (label-blind). -/
theorem mixed_joinable_iff_Hacc {C C' : GT Nat} (hs : C45.GT.Steps C C') (happ : appliedGE 1 1 C' = true)
    {p p' q q' : Term} (tp : C43P.TwinPair p p') (hsuf : RhSuf p p') (hq : TwinLaw 1 q q') (hkq : KFree q)
    (h4 : mT q = 4)
    (hC : CertAut.Hacc (TwinEQ.toCtx C) = true ∨ C43P.inPM (dctx q C) = true ∨
      SpineHole.inPStarA (HnfAut.st p) (dctx q C) = true) :
    Joinable (fillH (fm p q) C) (fillH (fm p' q') C) ↔ CertAut.Hacc (TwinEQ.toCtx C) = true := by
  rw [mixed_iff_same hs happ hq hkq, ← hacc_dctx h4 hs happ]
  rw [← hacc_dctx h4 hs happ] at hC
  exact TwinFinalHit.joinable_iff_Hacc_on_FH tp hsuf hC

/-- the FreeTwin form: head pair not an `S A B`-chain extension (JoinRhSuf), applied pair FreeTwin. -/
theorem mixed_freeTwin_iff_Hacc {C C' : GT Nat} (hs : C45.GT.Steps C C') (happ : appliedGE 1 1 C' = true)
    {p p' q q' : Term} (fp : FreeTwin p p') (h : ¬ JoinRhSuf.SabExt p p') (h' : ¬ JoinRhSuf.SabExt p' p)
    (fq : FreeTwin q q') (h4 : mT q = 4)
    (hC : CertAut.Hacc (TwinEQ.toCtx C) = true ∨ C43P.inPM (dctx q C) = true ∨
      SpineHole.inPStarA (HnfAut.st p) (dctx q C) = true) :
    Joinable (fillH (fm p q) C) (fillH (fm p' q') C) ↔ CertAut.Hacc (TwinEQ.toCtx C) = true :=
  mixed_joinable_iff_Hacc hs happ fp.twinPair (JoinRhSuf.rhSuf_of_freeTwin fp h h')
    (TwinElim.TwinLaw.one fq.twinPair.app) fq.twinPair.k₁ h4 hC

/-- the same for every FreeTwin head pair, conditional on C122 (`RightPath.rhSuf_of_C122`; C122 open). -/
theorem mixed_freeTwin_iff_Hacc_C122 (hc : RightPath.C122) {C C' : GT Nat} (hs : C45.GT.Steps C C')
    (happ : appliedGE 1 1 C' = true) {p p' q q' : Term} (fp : FreeTwin p p') (fq : FreeTwin q q')
    (h4 : mT q = 4)
    (hC : CertAut.Hacc (TwinEQ.toCtx C) = true ∨ C43P.inPM (dctx q C) = true ∨
      SpineHole.inPStarA (HnfAut.st p) (dctx q C) = true) :
    Joinable (fillH (fm p q) C) (fillH (fm p' q') C) ↔ CertAut.Hacc (TwinEQ.toCtx C) = true :=
  mixed_joinable_iff_Hacc hs happ fp.twinPair (RightPath.rhSuf_of_C122 hc fp)
    (TwinElim.TwinLaw.one fq.twinPair.app) fq.twinPair.k₁ h4 hC

/-- **C120 mixed, rejected side**: H-rejected `C`, derived context in P ∪ P*A ⇒ not joinable. -/
theorem c120mixed_applied {C C' : GT Nat} (hs : C45.GT.Steps C C') (happ : appliedGE 1 1 C' = true)
    {p p' q q' : Term} (fp : FreeTwin p p') (h : ¬ JoinRhSuf.SabExt p p') (h' : ¬ JoinRhSuf.SabExt p' p)
    (fq : FreeTwin q q') (h4 : mT q = 4) (hH : CertAut.Hacc (TwinEQ.toCtx C) = false)
    (hP : C43P.inPM (dctx q C) = true ∨ SpineHole.inPStarA (HnfAut.st p) (dctx q C) = true) :
    ¬ Joinable (fillH (fm p q) C) (fillH (fm p' q') C) := fun hj => by
  have := (mixed_freeTwin_iff_Hacc hs happ fp h h' fq h4 (Or.inr hP)).1 hj
  rw [hH] at this; cases this

/-- **C120's mixed part on applied-label contexts reduces to the same-pair part**: whatever the stratum, the
same-pair soundness of `(p, p′)` on the derived context gives mixed soundness on `C`. -/
theorem c120mixed_of_c43 {C C' : GT Nat} (hs : C45.GT.Steps C C') (happ : appliedGE 1 1 C' = true)
    {p p' q q' : Term} (hq : TwinLaw 1 q q') (hkq : KFree q) (h4 : mT q = 4)
    (hsame : CertAut.Hacc (dctx q C) = false → ¬ Joinable (fill (dctx q C) p) (fill (dctx q C) p'))
    (hH : CertAut.Hacc (TwinEQ.toCtx C) = false) : ¬ Joinable (fillH (fm p q) C) (fillH (fm p' q') C) := by
  rw [mixed_iff_same hs happ hq hkq]
  exact hsame (by rw [hacc_dctx h4 hs happ]; exact hH)

/-- **heterogeneous E7 on applied-label contexts**: H-accepted ⇒ the mixed fillings join (any twin pair at the head
label; no rh-SUF, no stratum). -/
theorem mixed_E7_applied {C C' : GT Nat} (hs : C45.GT.Steps C C') (happ : appliedGE 1 1 C' = true)
    {p p' q q' : Term} (tp : C43P.TwinPair p p') (hq : TwinLaw 1 q q') (hkq : KFree q) (h4 : mT q = 4)
    (hH : CertAut.Hacc (TwinEQ.toCtx C) = true) : Joinable (fillH (fm p q) C) (fillH (fm p' q') C) := by
  rw [mixed_iff_same hs happ hq hkq]
  exact C45.joinable_of_Hacc tp.app (by rw [hacc_dctx h4 hs happ]; exact hH)

-- ### the kernel certificate families with rh-SUF discharged (FreeTwin head pairs)

/-- normal FreeTwin sides are in their state's filler class. -/
theorem cls_freeTwin {p p' : Term} (fp : FreeTwin p p') :
    ClsFH0 (HnfAut.st p) p ∧ ClsFH0 (HnfAut.st p) p' := by
  refine ⟨TwinMH.cls_of_normal fp.twinPair.k₁ fp.n₁, ?_⟩
  rw [TwinEQ.FreeTwin.st_eq fp]
  exact TwinMH.cls_of_normal fp.twinPair.k₂ fp.n₂

/-- **`TwinMH.MHCert.separates` for FreeTwin head pairs**: a passing MH certificate at state `st p` separates the
mixed fillings `(p, τ)` / `(p′, τ′)` for every FreeTwin head pair `(p, p′)` that is not a chain extension and all
applied-hole fillers twin with the certificate's inserted side `τd`. -/
theorem mh_sep_freeTwin {e : TwinMH.MHCert} (he : e.ok = true) {p p' τ τ' τd : Term} (fp : FreeTwin p p')
    (h : ¬ JoinRhSuf.SabExt p p') (h' : ¬ JoinRhSuf.SabExt p' p) (hst : HnfAut.st p = e.σ)
    (hw : TwinKappa.emb τd = some e.w) (hl : TwinLaw 1 τ τd) (hl' : TwinLaw 1 τ' τd) :
    ¬ Joinable (fillH (TwinMH.hmap e.i p τ) e.C) (fillH (TwinMH.hmap e.i p' τ') e.C) := by
  obtain ⟨c, c'⟩ := cls_freeTwin fp
  rw [hst] at c c'
  exact TwinMH.MHCert.separates he hw hl hl' c c' fp.n₁ fp.n₂ (JoinRhSuf.rhSuf_of_freeTwin fp h h')

/-- **`TwinMH.ThCert.separates` for FreeTwin head pairs**: a passing Θ-family certificate separates `(p, τ)` /
`(p′, τ′)` for every FreeTwin head pair at state `e.σ` (not a chain extension) and all applied fillers twin with
`Θ₁(X, S)`, `X = x̂[c₁ := V]`, `V` any normal K-free term of state `e.s`. -/
theorem th_sep_freeTwin {e : TwinMH.ThCert} (he : e.ok = true) {V : Term} (hkV : KFree V) (hnV : NormalForm V)
    (hsV : HnfAut.st V = e.s) {p p' τ τ' : Term} (fp : FreeTwin p p') (h : ¬ JoinRhSuf.SabExt p p')
    (h' : ¬ JoinRhSuf.SabExt p' p) (hst : HnfAut.st p = e.σ)
    (hl : TwinLaw 1 τ (TwinSchemas.Θ₁ (TwinMH.Xof e.xg V) S)) (hl' : TwinLaw 1 τ' (TwinSchemas.Θ₁ (TwinMH.Xof e.xg V) S)) :
    ¬ Joinable (fillH (TwinMH.hmap e.i p τ) e.C) (fillH (TwinMH.hmap e.i p' τ') e.C) := by
  obtain ⟨c, c'⟩ := cls_freeTwin fp
  rw [hst] at c c'
  have cV : ClsFH0 e.s V := hsV ▸ TwinMH.cls_of_normal hkV hnV
  exact TwinMH.ThCert.separates he cV c c' fp.n₁ fp.n₂ (JoinRhSuf.rhSuf_of_freeTwin fp h h') hl hl'

-- ## 4. Any number of labels (R118): one elimination step and the induction

/-- every occurring label carries a FreeTwin pair, not both sides `S S _`. -/
def Labs (τ τ' : Nat → Term) (C : GT Nat) : Prop :=
  ∀ i, occursC i C = true → FreeTwin (τ i) (τ' i) ∧ ¬ (IsSS (τ i) ∧ IsSS (τ' i))

theorem Labs.sub {τ τ' : Nat → Term} {C : GT Nat} (h : Labs τ τ' C) (j : Nat) (q : Term) :
    Labs τ τ' (lsub j (gOf q) C) := fun i hi => h i (occursC_sub i j q C hi).1

theorem twinLaw_symm {a b : Term} (h : TwinLaw 1 a b) : TwinLaw 1 b a := fun as hl => (h as hl).symm

/-- elimination with the RIGHT side `τ′ j` frozen. -/
theorem elim_right {j : Nat} {C C' : GT Nat} (hs : C45.GT.Steps C C') (happ : appliedGE j 1 C' = true)
    {τ τ' : Nat → Term} (hl : TwinLaw 1 (τ j) (τ' j)) (hk : KFree (τ' j)) :
    Joinable (fillH τ C) (fillH τ' C) ↔
      Joinable (fillH τ (lsub j (gOf (τ' j)) C)) (fillH τ' (lsub j (gOf (τ' j)) C)) := by
  rw [fillH_sub_gOf τ j hk, fillH_sub_gOf τ' j hk, upd_same]
  exact TwinElim.elim_iff hs happ hl

/-- elimination with the LEFT side `τ j` frozen. -/
theorem elim_left {j : Nat} {C C' : GT Nat} (hs : C45.GT.Steps C C') (happ : appliedGE j 1 C' = true)
    {τ τ' : Nat → Term} (hl : TwinLaw 1 (τ j) (τ' j)) (hk : KFree (τ j)) :
    Joinable (fillH τ C) (fillH τ' C) ↔
      Joinable (fillH τ (lsub j (gOf (τ j)) C)) (fillH τ' (lsub j (gOf (τ j)) C)) := by
  rw [fillH_sub_gOf τ j hk, fillH_sub_gOf τ' j hk, upd_same]
  have e := TwinElim.elim_iff (τ := τ') (τ' := τ) hs happ (twinLaw_symm hl)
  exact ⟨fun h => (e.1 h.symm).symm, fun h => (e.2 h.symm).symm⟩

/-- **one elimination step**: label `j` occurs, is only applied in an S-reduct `C′`, and carries a FreeTwin pair not
both `S S _`. Then there is a derived context `E = C[c j := q]` (`q` the M-value-4 side) with the same joinability of
the two fillings, the same label-blind H verdict, the label hypotheses, and fewer constants. -/
theorem elim_step {j : Nat} {C C' : GT Nat} (hs : C45.GT.Steps C C') (happ : appliedGE j 1 C' = true)
    (hocc : occursC j C = true) {τ τ' : Nat → Term} (hL : Labs τ τ' C) :
    ∃ q : Term, (q = τ j ∨ q = τ' j) ∧ mT q = 4 ∧
      (Joinable (fillH τ C) (fillH τ' C) ↔
        Joinable (fillH τ (lsub j (gOf q) C)) (fillH τ' (lsub j (gOf q) C))) ∧
      CertAut.Hacc (TwinEQ.toCtx (lsub j (gOf q) C)) = CertAut.Hacc (TwinEQ.toCtx C) ∧
      Labs τ τ' (lsub j (gOf q) C) ∧ occursC j (lsub j (gOf q) C) = false ∧ nc (lsub j (gOf q) C) < nc C := by
  obtain ⟨ft, hSS⟩ := hL j hocc
  have hl : TwinLaw 1 (τ j) (τ' j) := TwinElim.TwinLaw.one ft.twinPair.app
  have hnot : ∀ q, occursC j (lsub j (gOf q) C) = false := fun q => by
    cases h : occursC j (lsub j (gOf q) C)
    · rfl
    · exact absurd rfl (occursC_sub j j q C h).2
  rcases mT4_side ft hSS with h4 | h4
  · exact ⟨τ j, Or.inl rfl, h4, elim_left hs happ hl ft.twinPair.k₁, hacc_sub h4 hs happ, hL.sub j _, hnot _,
      nc_sub_lt j _ C hocc⟩
  · exact ⟨τ' j, Or.inr rfl, h4, elim_right hs happ hl ft.twinPair.k₂, hacc_sub h4 hs happ, hL.sub j _, hnot _,
      nc_sub_lt j _ C hocc⟩

/-- one-label contexts: the filling is the same-pair filling of the hole reading `toCtx C`. -/
theorem fillH_one {τ : Nat → Term} {i₀ : Nat} : ∀ C : GT Nat, (∀ i, occursC i C = true → i = i₀) →
    fillH τ C = fill (TwinEQ.toCtx C) (τ i₀)
  | .S, _ => rfl
  | .c k, h => by
    show τ k = τ i₀
    rw [h k (decide_eq_true rfl)]
  | .app f x, h => by
    show app (fillH τ f) (fillH τ x) = app (fill (TwinEQ.toCtx f) (τ i₀)) (fill (TwinEQ.toCtx x) (τ i₀))
    rw [fillH_one f (fun i hi => h i (by simp only [occursC, hi, Bool.true_or])),
      fillH_one x (fun i hi => h i (by simp only [occursC, hi, Bool.or_true]))]

/-- **C120, mixed part, any number of labels** [the statement; open]: an H-rejected (label-blind) context whose every
occurring label carries a FreeTwin pair not both `S S _` has non-joinable fillings. -/
def C120mixedK : Prop :=
  ∀ (C : GT Nat) (τ τ' : Nat → Term), Labs τ τ' C → CertAut.Hacc (TwinEQ.toCtx C) = false →
    ¬ Joinable (fillH τ C) (fillH τ' C)

/-- **C120, same-pair part** [the statement; open in general]: same FreeTwin pair (not both `S S _`) in every hole of
an H-rejected context ⇒ non-joinable. -/
def C120same : Prop :=
  ∀ (D : Ctx) (p p' : Term), FreeTwin p p' → ¬ (IsSS p ∧ IsSS p') → CertAut.Hacc D = false →
    ¬ Joinable (fill D p) (fill D p')

/-- **C129K** [conjecture; open]: C129 (any number of labels) restricted to non-SS pairs — an H-rejected context with
at least two distinct occurring labels, NO occurring label only applied in any S-reduct (class B), every label a
FreeTwin pair not both `S S _` ⇒ non-joinable. Not a strengthening of C129 (derived contexts are ordinary contexts);
on normal class-B contexts it is easy, its content lies in non-normal ones. -/
def C129K : Prop :=
  ∀ (C : GT Nat) (τ τ' : Nat → Term), Labs τ τ' C → CertAut.Hacc (TwinEQ.toCtx C) = false →
    (∃ a b, a ≠ b ∧ occursC a C = true ∧ occursC b C = true) →
    (∀ i, occursC i C = true → ∀ C', C45.GT.Steps C C' → appliedGE i 1 C' = false) →
    ¬ Joinable (fillH τ C) (fillH τ' C)

/-- the induction, by the number of constant occurrences. -/
theorem reduce_aux (hsame : C120same) (h129 : C129K) :
    ∀ (n : Nat) (C : GT Nat), nc C < n → ∀ τ τ' : Nat → Term, Labs τ τ' C →
      CertAut.Hacc (TwinEQ.toCtx C) = false → ¬ Joinable (fillH τ C) (fillH τ' C) := by
  intro n
  induction n with
  | zero => intro C hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro C hn τ τ' hL hrej hj
    -- case A: some occurring label is only applied in some reduct ⇒ eliminate it and recurse
    have caseA : (∃ j, occursC j C = true ∧ ∃ C', C45.GT.Steps C C' ∧ appliedGE j 1 C' = true) → False := by
      rintro ⟨j, hocc, C', hs, happ⟩
      obtain ⟨q, -, -, hJ, hH, hL', -, hlt⟩ := elim_step hs happ hocc hL
      exact ih _ (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hn)) τ τ' hL' (hH.trans hrej) (hJ.1 hj)
    -- otherwise: every occurring label stays unapplied somewhere in every reduct (class B)
    have hB : ∀ i, occursC i C = true → ∀ C', C45.GT.Steps C C' → appliedGE i 1 C' = false := by
      intro i hi C' hs
      cases h : appliedGE i 1 C'
      · rfl
      · exact (caseA ⟨i, hi, C', hs, h⟩).elim
    -- case B, ≥ 2 labels: C129K
    have caseB2 : (∃ a b, a ≠ b ∧ occursC a C = true ∧ occursC b C = true) → False := fun h2 =>
      h129 C τ τ' hL hrej h2 hB hj
    -- case B, exactly one label: the same-pair part on `toCtx C`
    have caseB1 : (∃ i₀, occursC i₀ C = true) → False := by
      rintro ⟨i₀, h₀⟩
      have hone : ∀ i, occursC i C = true → i = i₀ := fun i hi =>
        if hii : i = i₀ then hii else (caseB2 ⟨i, i₀, hii, hi, h₀⟩).elim
      obtain ⟨ft, hSS⟩ := hL i₀ h₀
      rw [fillH_one C hone, fillH_one C hone] at hj
      exact hsame _ _ _ ft hSS hrej hj
    -- case B, no label: closed contexts are accepted
    have h0 : ∀ i, occursC i C = false := fun i => by
      cases h : occursC i C
      · rfl
      · exact (caseB1 ⟨i, h⟩).elim
    rw [hacc_closed h0] at hrej
    cases hrej

/-- **C120(mixed, any number of labels) ⟸ C120(same-pair) ∧ C129K**. -/
theorem c120mixedK_of (hsame : C120same) (h129 : C129K) : C120mixedK :=
  fun C τ τ' hL hrej => reduce_aux hsame h129 _ C (Nat.lt_succ_self _) τ τ' hL hrej

-- ### the converse: both hypotheses are special cases

/-- a marked term as a one-label context (`□ ↦ c 0`). -/
def ofCtx : Ctx → GT Nat
  | .S => .S
  | .hole => .c 0
  | .app f x => .app (ofCtx f) (ofCtx x)

theorem toCtx_ofCtx : ∀ D : Ctx, TwinEQ.toCtx (ofCtx D) = D
  | .S => rfl
  | .hole => rfl
  | .app f x => by
    show Ctx.app (TwinEQ.toCtx (ofCtx f)) (TwinEQ.toCtx (ofCtx x)) = _
    rw [toCtx_ofCtx f, toCtx_ofCtx x]

theorem occursC_ofCtx (i : Nat) : ∀ D : Ctx, occursC i (ofCtx D) = true → i = 0
  | .S, h => by cases h
  | .hole, h => (of_decide_eq_true h).symm
  | .app f x, h => by
    simp only [ofCtx, occursC, Bool.or_eq_true] at h
    rcases h with h | h
    · exact occursC_ofCtx i f h
    · exact occursC_ofCtx i x h

/-- **the three-way equivalence**: `C120mixedK ⟺ C120same ∧ C129K`. -/
theorem c120mixedK_iff : C120mixedK ↔ C120same ∧ C129K := by
  refine ⟨fun h => ⟨fun D p p' ft hSS hrej hj => ?_, fun C τ τ' hL hrej _ _ => h C τ τ' hL hrej⟩,
    fun h => c120mixedK_of h.1 h.2⟩
  have hL : Labs (fun _ => p) (fun _ => p') (ofCtx D) := fun _ _ => ⟨ft, hSS⟩
  have hone : ∀ i, occursC i (ofCtx D) = true → i = 0 := fun i hi => occursC_ofCtx i D hi
  refine h (ofCtx D) (fun _ => p) (fun _ => p') hL (by rw [toCtx_ofCtx]; exact hrej) ?_
  rw [fillH_one _ hone, fillH_one _ hone, toCtx_ofCtx]
  exact hj

/-- the forward half for C129K is a pure specialisation (reviewer R118 `triv_fwd`). -/
theorem c129K_of_c120mixedK : C120mixedK → C129K := fun h C τ τ' hL hrej _ _ => h C τ τ' hL hrej

/-- **the accepted side on a one-label (derived) context**: H-accepted ⇒ the fillings join (any twin pair;
`C45.joinable_of_Hacc`). Composed with explicit eliminations it gives heterogeneous E7 at any number of labels when
the eliminations reach one label (control `ctl3`). -/
theorem joinable_one_label {C : GT Nat} {i₀ : Nat} (hone : ∀ i, occursC i C = true → i = i₀) {τ τ' : Nat → Term}
    (tp : C43P.TwinPair (τ i₀) (τ' i₀)) (hH : CertAut.Hacc (TwinEQ.toCtx C) = true) :
    Joinable (fillH τ C) (fillH τ' C) := by
  rw [fillH_one C hone, fillH_one C hone]
  exact C45.joinable_of_Hacc tp.app hH

-- ## 5. Witnesses (non-vacuity): Q1 / P1 mixtures

/-- Q1 = Θ(X₀, S) sides (the joinable, non-normalising pair). -/
def q1a : Term := TwinSchemas.Θ₁ JoinRhSuf.r109X₀ S
def q1b : Term := TwinSchemas.Θ₂ JoinRhSuf.r109X₀ S

theorem q1_ft : FreeTwin q1a q1b := JoinRhSuf.q1_freeTwin
theorem q1_ft' : FreeTwin q1b q1a := JoinRhSuf.FreeTwin.symm' JoinRhSuf.q1_freeTwin
theorem p1_ft : FreeTwin twin₁ twin₂ := JoinRhSuf.p1_freeTwin
theorem q1_mT : mT q1a = 4 ∧ mT q1b = 4 := by decide
theorem p1_mT : mT twin₁ = 4 := by decide
theorem st_q1 : HnfAut.st q1a = 24 ∧ HnfAut.st q1b = 24 ∧ HnfAut.st twin₁ = 24 ∧ HnfAut.st JoinRhSuf.r109X₀ = 21 := by
  decide

local notation "y0" => (GT.c 0 : GT Nat)
local notation "y1" => (GT.c 1 : GT Nat)
local notation "y2" => (GT.c 2 : GT Nat)
local notation "s" => (GT.S : GT Nat)
local infixl:100 " ⬝ " => GT.app

-- ### two labels (R117)

/-- `S (S y₀) (y₁ S)`: head label y₀, applied label y₁; H-rejected; the derived contexts lie in P (and P*A). -/
def Cw : GT Nat := s ⬝ (s ⬝ y0) ⬝ (y1 ⬝ s)

theorem Cw_rej : CertAut.Hacc (TwinEQ.toCtx Cw) = false := by decide +kernel
theorem Cw_app : appliedGE 1 1 Cw = true := by decide
theorem Cw_P : C43P.inPM (dctx twin₁ Cw) = true ∧ C43P.inPM (dctx q1a Cw) = true ∧
    C43P.inPM (dctx q1b Cw) = true := by decide +kernel

/-- **W1a** (strata route): Q1 at the head label, P1 at the applied label — not joinable. -/
theorem w1_q1_p1 : ¬ Joinable (fillH (fm q1a twin₁) Cw) (fillH (fm q1b twin₂) Cw) :=
  c120mixed_applied (.refl _) Cw_app q1_ft JoinRhSuf.q1_not_sabExt.1 JoinRhSuf.q1_not_sabExt.2 p1_ft p1_mT Cw_rej
    (Or.inl Cw_P.1)

/-- **W1b** (strata route): P1 at the head label, Q1 (non-normalising) at the applied label — not joinable. -/
theorem w1_p1_q1 : ¬ Joinable (fillH (fm twin₁ q1a) Cw) (fillH (fm twin₂ q1b) Cw) :=
  c120mixed_applied (.refl _) Cw_app p1_ft JoinRhSuf.p1_not_sabExt.1 JoinRhSuf.p1_not_sabExt.2 q1_ft q1_mT.1 Cw_rej
    (Or.inl Cw_P.2.1)

/-- **W1c** (strata route): Q1 swapped with itself, `{(Q1₁, Q1₂), (Q1₂, Q1₁)}` — not joinable. -/
theorem w1_q1_swap : ¬ Joinable (fillH (fm q1a q1b) Cw) (fillH (fm q1b q1a) Cw) :=
  c120mixed_applied (.refl _) Cw_app q1_ft JoinRhSuf.q1_not_sabExt.1 JoinRhSuf.q1_not_sabExt.2 q1_ft' q1_mT.2 Cw_rej
    (Or.inl Cw_P.2.2)

/-- **W2** (kernel MH certificate `TwinMH.Ex.e1`, a context NOT in the strata route): Q1 at the head hole y₁ of
`S S S (S y₁) (y₀ (S S))`, P1 at the applied hole — not joinable. -/
theorem w2_q1_p1 : ¬ Joinable (fillH (TwinMH.hmap 1 q1a twin₁) TwinMH.Ex.C1)
    (fillH (TwinMH.hmap 1 q1b twin₂) TwinMH.Ex.C1) :=
  mh_sep_freeTwin TwinMH.Ex.e1_ok q1_ft JoinRhSuf.q1_not_sabExt.1 JoinRhSuf.q1_not_sabExt.2 st_q1.1
    TwinMH.Ex.emb_twin₁ (TwinMH.TwinLaw.refl 1 _) TwinMH.Ex.P1_law

theorem C1_rej : CertAut.Hacc (TwinEQ.toCtx TwinMH.Ex.C1) = false := by decide +kernel

/-- the Θ-family certificate `TwinMHCerts.theta_0[43]`: context `S S S (S y₀) (y₁ S)` (not in the strata route),
head hole y₀ at σ = 24, x̂ = c₁ (X symbolic) at s = 21 = st X₀. -/
def eQ : TwinMH.ThCert := TwinMHCerts.theta_0[43]'(by decide)

theorem eQ_ok : eQ.ok = true :=
  List.all_eq_true.mp (show TwinMHCerts.theta_0.all TwinMH.ThCert.ok = true from TwinMHCerts.theta_0_ok) _
    (List.getElem_mem _)

theorem eQ_fields : eQ.xg = y1 ∧ eQ.σ = 24 ∧ eQ.s = 21 ∧ eQ.i = 0 ∧
    eQ.C = s ⬝ s ⬝ s ⬝ (s ⬝ y0) ⬝ (y1 ⬝ s) := by decide +kernel

theorem eQ_rej : CertAut.Hacc (TwinEQ.toCtx eQ.C) = false := by decide +kernel

theorem eQ_law₁ : TwinLaw 1 q1a (TwinSchemas.Θ₁ (TwinMH.Xof eQ.xg JoinRhSuf.r109X₀) S) := by
  rw [eQ_fields.1]; exact TwinMH.Θ₁_law _

theorem eQ_law₂ : TwinLaw 1 q1b (TwinSchemas.Θ₁ (TwinMH.Xof eQ.xg JoinRhSuf.r109X₀) S) := by
  rw [eQ_fields.1]; exact TwinMH.Θ₂_law _

/-- **W3a** (kernel Θ-family certificate): P1 at the head hole, **Q1 at the applied hole** — not joinable. -/
theorem w3_p1_q1 : ¬ Joinable (fillH (TwinMH.hmap eQ.i twin₁ q1a) eQ.C) (fillH (TwinMH.hmap eQ.i twin₂ q1b) eQ.C) :=
  th_sep_freeTwin eQ_ok JoinRhSuf.r109X₀_kfree JoinRhSuf.r109X₀_nf (by rw [eQ_fields.2.2.1]; exact st_q1.2.2.2)
    p1_ft JoinRhSuf.p1_not_sabExt.1 JoinRhSuf.p1_not_sabExt.2 (by rw [eQ_fields.2.1]; exact st_q1.2.2.1) eQ_law₁ eQ_law₂

/-- **W3b** (kernel Θ-family certificate): Q1 at the head hole and Q1 swapped at the applied hole — not joinable. -/
theorem w3_q1_swap : ¬ Joinable (fillH (TwinMH.hmap eQ.i q1a q1b) eQ.C) (fillH (TwinMH.hmap eQ.i q1b q1a) eQ.C) :=
  th_sep_freeTwin eQ_ok JoinRhSuf.r109X₀_kfree JoinRhSuf.r109X₀_nf (by rw [eQ_fields.2.2.1]; exact st_q1.2.2.2)
    q1_ft JoinRhSuf.q1_not_sabExt.1 JoinRhSuf.q1_not_sabExt.2 (by rw [eQ_fields.2.1]; exact st_q1.1) eQ_law₂ eQ_law₁

/-- the headline's stratum hypothesis is NOT met on eQ's context (so W3 is beyond the strata route). -/
theorem eQ_not_strata : C43P.inPM (dctx q1a (s ⬝ s ⬝ s ⬝ (s ⬝ y0) ⬝ (y1 ⬝ s))) = false ∧
    SpineHole.inPStarA 24 (dctx q1a (s ⬝ s ⬝ s ⬝ (s ⬝ y0) ⬝ (y1 ⬝ s))) = false := by decide +kernel

/-- positive control: `y₁ (y₀ S) S` is H-accepted, `y₁` applied. -/
def Cacc : GT Nat := y1 ⬝ (y0 ⬝ s) ⬝ s

theorem Cacc_acc : CertAut.Hacc (TwinEQ.toCtx Cacc) = true := by decide +kernel

/-- **control** (the accepted direction is not vacuous): Q1 / P1 mixed fillings of the H-accepted `y₁ (y₀ S) S` join. -/
theorem ctl_q1_p1 : Joinable (fillH (fm q1a twin₁) Cacc) (fillH (fm q1b twin₂) Cacc) :=
  (mixed_freeTwin_iff_Hacc (.refl _) (by decide) q1_ft JoinRhSuf.q1_not_sabExt.1 JoinRhSuf.q1_not_sabExt.2 p1_ft
    p1_mT (Or.inl Cacc_acc)).2 Cacc_acc

-- ### three labels (R118)

/-- `S (S y₀) (y₁ (y₂ S))`: three labels; y₁ and y₂ only applied, y₀ the head label. -/
def C3 : GT Nat := s ⬝ (s ⬝ y0) ⬝ (y1 ⬝ (y2 ⬝ s))

/-- left fillers: Q1₁ at y₀, P1₁ at y₁, Q1₂ at y₂. -/
def τL : Nat → Term := fun i => if i = 0 then q1a else if i = 1 then twin₁ else q1b
/-- right fillers: Q1₂ at y₀, P1₂ at y₁, Q1₁ at y₂ (Q1 swapped at y₂). -/
def τR : Nat → Term := fun i => if i = 0 then q1b else if i = 1 then twin₂ else q1a

theorem C3_rej : CertAut.Hacc (TwinEQ.toCtx C3) = false := by decide +kernel
theorem C3_app1 : appliedGE 1 1 C3 = true := by decide
theorem C3_app2 : appliedGE 2 1 C3 = true := by decide
theorem C3_not_app0 : appliedGE 0 1 C3 = false := by decide

theorem notSS_Θ₁ (X Y : Term) : ¬ IsSS (TwinSchemas.Θ₁ X Y) := by
  rintro ⟨b, h⟩
  unfold TwinSchemas.Θ₁ at h
  injection h with h1 _
  injection h1 with _ h4
  cases h4

theorem occ_C3 {i : Nat} (hi : occursC i C3 = true) : i = 0 ∨ i = 1 ∨ i = 2 := by
  simp only [C3, occursC, Bool.or_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hi
  omega

theorem lab0 : FreeTwin (τL 0) (τR 0) ∧ ¬ (IsSS (τL 0) ∧ IsSS (τR 0)) :=
  ⟨q1_ft, fun h => notSS_Θ₁ JoinRhSuf.r109X₀ S h.1⟩
theorem lab1 : FreeTwin (τL 1) (τR 1) ∧ ¬ (IsSS (τL 1) ∧ IsSS (τR 1)) :=
  ⟨p1_ft, fun h => notSS_Θ₁ _ _ h.1⟩
theorem lab2 : FreeTwin (τL 2) (τR 2) ∧ ¬ (IsSS (τL 2) ∧ IsSS (τR 2)) :=
  ⟨q1_ft', fun h => notSS_Θ₁ JoinRhSuf.r109X₀ S h.2⟩

/-- the label hypotheses hold on the 3-label instance (three distinct FreeTwin pairs, none `S S _`). -/
theorem C3_labs : Labs τL τR C3 := by
  intro i hi
  rcases occ_C3 hi with rfl | rfl | rfl
  · exact lab0
  · exact lab1
  · exact lab2

theorem mT_sides : mT (τL 1) = 4 ∧ mT (τL 2) = 4 := by decide

/-- the derived contexts: first y₁ := P1₁ (M-value 4), then y₂ := Q1₂ (M-value 4). -/
def C3E1 : GT Nat := lsub 1 (gOf (τL 1)) C3
def C3E2 : GT Nat := lsub 2 (gOf (τL 2)) C3E1

theorem C3E1_app2 : appliedGE 2 1 C3E1 = true := by decide +kernel

/-- the H verdict is carried along by `hacc_sub` (no recomputation). -/
theorem C3E2_rej : CertAut.Hacc (TwinEQ.toCtx C3E2) = false := by
  rw [C3E2, hacc_sub mT_sides.2 (.refl _) C3E1_app2, C3E1, hacc_sub mT_sides.1 (.refl _) C3_app1]
  exact C3_rej

/-- the terminal derived context lies in the kernel stratum P. -/
theorem C3E2_P : C43P.inPM (TwinEQ.toCtx C3E2) = true := by decide +kernel

theorem C3E2_one : ∀ i, occursC i C3E2 = true → i = 0 := by
  intro i hi
  obtain ⟨h1, n2⟩ := occursC_sub i 2 _ C3E1 hi
  obtain ⟨h0, n1⟩ := occursC_sub i 1 _ C3 h1
  rcases occ_C3 h0 with h | h | h
  · exact h
  · exact absurd h n1
  · exact absurd h n2

/-- **3-label witness**: Q1 at the head label y₀, P1 at y₁, Q1 SWAPPED at y₂, in the H-rejected
`S (S y₀) (y₁ (y₂ S))` — not joinable: two eliminations (y₁ then y₂, frozen at the M-value-4 left sides) reach the
one-label derived context `S (S □) (P1₁ (Q1₂ S))` ∈ P, where the kernel strata theorem decides. -/
theorem w3lab : ¬ Joinable (fillH τL C3) (fillH τR C3) := by
  intro hj
  have hl1 : TwinLaw 1 (τL 1) (τR 1) := TwinElim.TwinLaw.one lab1.1.twinPair.app
  have hl2 : TwinLaw 1 (τL 2) (τR 2) := TwinElim.TwinLaw.one lab2.1.twinPair.app
  have j1 := (elim_left (j := 1) (.refl _) C3_app1 hl1 lab1.1.twinPair.k₁).1 hj
  have j2 := (elim_left (j := 2) (.refl _) C3E1_app2 hl2 lab2.1.twinPair.k₁).1 j1
  change Joinable (fillH τL C3E2) (fillH τR C3E2) at j2
  rw [fillH_one C3E2 C3E2_one, fillH_one C3E2 C3E2_one] at j2
  have hiff := JoinRhSuf.joinable_iff_Hacc_on_FH_freeTwin (C := TwinEQ.toCtx C3E2) JoinRhSuf.q1_freeTwin
    JoinRhSuf.q1_not_sabExt.1 JoinRhSuf.q1_not_sabExt.2 (Or.inr (Or.inl C3E2_P))
  have := hiff.1 j2
  rw [C3E2_rej] at this
  cases this

/-- the general step `elim_step` applies on the instance (its hypotheses are met at label 1). -/
theorem C3_step : ∃ q : Term, (q = τL 1 ∨ q = τR 1) ∧ mT q = 4 ∧
    (Joinable (fillH τL C3) (fillH τR C3) ↔
      Joinable (fillH τL (lsub 1 (gOf q) C3)) (fillH τR (lsub 1 (gOf q) C3))) ∧
    CertAut.Hacc (TwinEQ.toCtx (lsub 1 (gOf q) C3)) = CertAut.Hacc (TwinEQ.toCtx C3) ∧
    Labs τL τR (lsub 1 (gOf q) C3) ∧ occursC 1 (lsub 1 (gOf q) C3) = false ∧ nc (lsub 1 (gOf q) C3) < nc C3 :=
  elim_step (.refl _) C3_app1 (by decide) C3_labs

/-- positive control: `y₁ (y₀ S) (y₂ S)`, H-accepted, y₁ and y₂ applied. -/
def Ca3 : GT Nat := y1 ⬝ (y0 ⬝ s) ⬝ (y2 ⬝ s)

theorem Ca3_acc : CertAut.Hacc (TwinEQ.toCtx Ca3) = true := by decide +kernel

theorem occ_Ca3 {i : Nat} (hi : occursC i Ca3 = true) : i = 0 ∨ i = 1 ∨ i = 2 := by
  simp only [Ca3, occursC, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at hi
  omega

/-- **control**: the same 3-label Q1 / P1 / swapped-Q1 fillings of the H-accepted `y₁ (y₀ S) (y₂ S)` join
(eliminations + `joinable_one_label`), so the separations above are not vacuous. -/
theorem ctl3 : Joinable (fillH τL Ca3) (fillH τR Ca3) := by
  have hl1 : TwinLaw 1 (τL 1) (τR 1) := TwinElim.TwinLaw.one lab1.1.twinPair.app
  have hl2 : TwinLaw 1 (τL 2) (τR 2) := TwinElim.TwinLaw.one lab2.1.twinPair.app
  have a1 : appliedGE 1 1 Ca3 = true := by decide
  have a2 : appliedGE 2 1 (lsub 1 (gOf (τL 1)) Ca3) = true := by decide +kernel
  refine (elim_left (j := 1) (.refl _) a1 hl1 lab1.1.twinPair.k₁).2
    ((elim_left (j := 2) (.refl _) a2 hl2 lab2.1.twinPair.k₁).2 ?_)
  have hone : ∀ i, occursC i (lsub 2 (gOf (τL 2)) (lsub 1 (gOf (τL 1)) Ca3)) = true → i = 0 := by
    intro i hi
    obtain ⟨h1, n2⟩ := occursC_sub i 2 _ _ hi
    obtain ⟨h0, n1⟩ := occursC_sub i 1 _ Ca3 h1
    rcases occ_Ca3 h0 with h | h | h
    · exact h
    · exact absurd h n1
    · exact absurd h n2
  refine joinable_one_label hone lab0.1.twinPair ?_
  rw [hacc_sub mT_sides.2 (.refl _) a2, hacc_sub mT_sides.1 (.refl _) a1]
  exact Ca3_acc

-- ### C129K is not vacuous (reviewer R118 `CB_hyps`)

/-- class-B, H-rejected, two-label normal context `S y₀ y₁`. -/
def CB : GT Nat := s ⬝ y0 ⬝ y1

theorem CB_noStep (D : GT Nat) (h : C45.GT.Step CB D) : False := by
  unfold CB at h
  cases h with
  | appL h =>
    cases h with
    | appL h => cases h
    | appR h => cases h
  | appR h => cases h

theorem CB_steps {D : GT Nat} (h : C45.GT.Steps CB D) : D = CB := by
  cases h with
  | refl => rfl
  | tail st _ => exact (CB_noStep _ st).elim

theorem occ_CB {i : Nat} (hi : occursC i CB = true) : i = 0 ∨ i = 1 := by
  simp only [CB, occursC, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hi
  omega

/-- **C129K's hypotheses are inhabited** (non-vacuity), with Q1 at y₀ and P1 at y₁. -/
theorem CB_hyps : Labs τL τR CB ∧ CertAut.Hacc (TwinEQ.toCtx CB) = false ∧
    (∃ a b, a ≠ b ∧ occursC a CB = true ∧ occursC b CB = true) ∧
    (∀ i, occursC i CB = true → ∀ C', C45.GT.Steps CB C' → appliedGE i 1 C' = false) := by
  refine ⟨fun i hi => ?_, by decide, ⟨0, 1, by decide, by decide, by decide⟩, fun i hi C' hs => ?_⟩
  · rcases occ_CB hi with rfl | rfl
    · exact lab0
    · exact lab1
  · rw [CB_steps hs]
    rcases occ_CB hi with rfl | rfl <;> decide

end MixedTwin
