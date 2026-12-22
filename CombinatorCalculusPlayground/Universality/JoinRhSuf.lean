import CombinatorCalculusPlayground.Universality.TwinOmega

/-!
# Stage 583 (R109): C60 / rh-SUF for JOINABLE (free-atom) twin pairs, up to one residual shape

Promoted from the R109 prototype (Stage 582, reviewed once: 0 B / 2 m, applied; port nit: `side` renamed `rsub_side`).
Imports only `Universality.TwinOmega`; no existing module is edited. Axioms ⊆ [propext, Quot.sound].

Main results [kernel]:

* `rhSuf_or_sabExt` (headline): every `TwinEQ.FreeTwin` pair (normal, distinct, K-free, a common REDUCT after one free
  atom) satisfies `TwinFinalHit.RhSuf`, OR one side is an `S A B`-chain extension of the other
  (`SabExt`: `τ₂ = S a₁ (… (S a_k τ₁))`, `k ≥ 1`) AND neither side's application at the free atom has a normal form.
* `rhSuf_of_freeTwin` (no `SabExt` either way ⇒ rh-SUF), `rhSuf_of_freeTwin_nf` (one side normalising ⇒ rh-SUF),
  `joinable_iff_Hacc_on_FH_freeTwin` (C43 on L(H) ∪ P ∪ P*A for such pairs).
* Conditional on the residual conjecture `C121` (an explicit `Prop` hypothesis, open): `rhSuf_of_C121`,
  `joinable_iff_Hacc_on_C121`.

Proof idea. `chain_of_rsub_join`: if `x₁` is a right-spine node of `x₂` then every strict spine ancestor has shape
`S A B`, because `TwinOmega.Free.chain_bf` holds for EVERY reduct (no normal form needed; replaces ω-EQ / Lemma Ω).
`not_chain_of_nf`: the remaining chain shape is impossible once one side's application normalises (`chain_grow` + CR
+ leaf monotonicity).

K-freeness: every term in a statement about pairs ranges over K-free terms through `TwinKappa.emb` (`emb K = none`),
directly or via `FreeTwin`; `SabExt.rh_lt` and `not_sabExt_of_rh_eq` are pure shape lemmas.

Witnesses (non-vacuity): Q1 = Θ(X₀, S) (joinable, not NfTwin1) and P1 = Θ(S, S) satisfy `FreeTwin` and both
`¬ SabExt` hypotheses (`q1_rhSuf`, `p1_rhSuf`); κ = K(S) meets the hypotheses of `rhSuf_of_freeTwin_nf`
(`kappa_rhSuf_nf`); `C = □ S` meets the stratum hypothesis (`hC_witness`, `q1_joinable_hole_S`); `SabExt` is inhabited
(`sabExt_inhabited`); C121's instances at Q1 and P1 hold (`c121_at_q1_p1`). C121 itself is open.
-/

set_option autoImplicit false

open Term

namespace JoinRhSuf

open C45 (GT)
open TwinKappa.Free (Normal TwinAt)
open TwinOmega.Free (Chain RSub isSab leaves)
open SpineBottom (rh nodeAt)

local infixl:100 " ⬝ " => C45.GT.app

section Free

variable {α : Type}

theorem chain_rsub {t ν : GT α} (h : Chain t ν) : RSub ν t := by
  induction h with
  | refl t => exact .refl t
  | sab a b _ ih => exact .right _ ih

/-- a non-`S A B` chain node lies below (or at) every chain node. -/
theorem chain_above_nonSab {t μ ν : GT α} (hμ : Chain t μ) : Chain t ν → isSab ν = false → RSub ν μ := by
  induction hμ with
  | refl t => intro hν _; exact chain_rsub hν
  | sab a b _ ih =>
    intro hν hb
    cases hν with
    | refl => simp [TwinOmega.Free.isSab] at hb
    | sab _ _ h => exact ih h hb

/-- **C60, joinable form, part 1** [kernel]: for a free-atom twin pair (common REDUCT only), a right-spine
node of the other side is reached through `S A B` nodes only. -/
theorem chain_of_rsub_join {x₁ x₂ : GT Nat} (n₁ : Normal x₁) (n₂ : Normal x₂) (hj : TwinAt 1 x₁ x₂)
    (hr : RSub x₁ x₂) : Chain x₂ x₁ := by
  rcases TwinOmega.Free.rsub_split hr with hc | ⟨ν, hc, hb, hl⟩
  · exact hc
  · exfalso
    obtain ⟨w, s₁, s₂⟩ := hj
    have c₁ := TwinOmega.Free.chain_bf (τ := x₁) (a := 1) n₁ s₁
    have c₂ := TwinOmega.Free.chain_bf (τ := x₂) (a := 1) n₂ s₂
    have h1 := (chain_rsub c₁).leaves_le
    have h2 := (chain_above_nonSab c₂ hc hb).leaves_le
    omega

/-- **C60, joinable form, part 2** [kernel]: the `S A B`-chain shape is impossible when the lower side's
application has a normal form. -/
theorem not_chain_of_nf {x₁ x₂ : GT Nat} (ne : x₁ ≠ x₂) (hj : TwinAt 1 x₁ x₂) (hc : Chain x₂ x₁)
    {n : GT Nat} (hn : Normal n) (hs : GT.Steps (x₁ ⬝ GT.c 1) n) : False := by
  obtain ⟨w, s₁, s₂⟩ := hj
  obtain ⟨u, su, _, hor⟩ := TwinOmega.Free.chain_grow hc hs
  rcases hor with e | hlt
  · exact ne e.symm
  · have wn : GT.Steps w n := TwinBad.Free.steps_to_nf hn hs s₁
    have x2n : GT.Steps (x₂ ⬝ GT.c 1) n := s₂.trans wn
    have := TwinOmega.Free.steps_leaves (TwinBad.Free.steps_to_nf hn x2n su)
    omega

/-- the same with the normal form on the upper side. -/
theorem not_chain_of_nf' {x₁ x₂ : GT Nat} (ne : x₁ ≠ x₂) (hj : TwinAt 1 x₁ x₂) (hc : Chain x₂ x₁)
    {n : GT Nat} (hn : Normal n) (hs : GT.Steps (x₂ ⬝ GT.c 1) n) : False := by
  obtain ⟨w, s₁, s₂⟩ := hj
  have wn : GT.Steps w n := TwinBad.Free.steps_to_nf hn hs s₂
  exact not_chain_of_nf ne ⟨w, s₁, s₂⟩ hc hn (s₁.trans wn)

end Free

-- ## Term level

/-- `SabExt σ τ`: `τ = S a₁ (S a₂ (… (S a_k σ)))` with `k ≥ 1`. -/
inductive SabExt : Term → Term → Prop
  | base (a t : Term) : SabExt t (app (app S a) t)
  | step (a : Term) {t u : Term} : SabExt t u → SabExt t (app (app S a) u)

theorem SabExt.rh_lt {σ τ : Term} (h : SabExt σ τ) : rh σ < rh τ := by
  induction h with
  | base a t => simp only [rh]; omega
  | step a _ ih => simp only [rh]; omega

/-- equal right-spine heights exclude `SabExt` (both ways). -/
theorem not_sabExt_of_rh_eq {τ₁ τ₂ : Term} (h : rh τ₁ = rh τ₂) : ¬ SabExt τ₁ τ₂ ∧ ¬ SabExt τ₂ τ₁ :=
  ⟨fun e => by have := e.rh_lt; omega, fun e => by have := e.rh_lt; omega⟩

theorem sabExt_of_chain {t ν : GT Nat} (h : Chain t ν) : ∀ {τ σ : Term}, TwinKappa.emb τ = some t →
    TwinKappa.emb σ = some ν → τ = σ ∨ SabExt σ τ := by
  induction h with
  | refl t => intro τ σ h₁ h₂; exact Or.inl (TwinEQ.emb_inj h₁ h₂)
  | sab a b _ ih =>
    intro τ σ h₁ h₂
    cases τ with
    | S => simp [TwinKappa.emb] at h₁
    | K => simp [TwinKappa.emb] at h₁
    | app f y =>
      obtain ⟨f', y', hf, hy, e⟩ := TwinEQ.emb_app h₁
      obtain ⟨rfl, rfl⟩ := GT.app.inj e
      cases f with
      | S => simp [TwinKappa.emb] at hf
      | K => simp [TwinKappa.emb] at hf
      | app g a₀ =>
        obtain ⟨g', a', hg, _, e'⟩ := TwinEQ.emb_app hf
        obtain ⟨rfl, rfl⟩ := GT.app.inj e'
        have hgS : g = S := TwinEQ.emb_inj hg rfl
        subst hgS
        rcases ih hy h₂ with e₀ | hx
        · subst e₀; exact Or.inr (.base a₀ y)
        · exact Or.inr (.step a₀ hx)

/-- no normal form of the application at the free atom. -/
def NoNf (τ : Term) : Prop := ∀ x, TwinKappa.emb τ = some x → ∀ n, Normal n → ¬ GT.Steps (x ⬝ GT.c 1) n

/-- one orientation of the headline. -/
theorem rsub_side {τ₁ τ₂ : Term} {x₁ x₂ : GT Nat} (n₁ : NormalForm τ₁) (n₂ : NormalForm τ₂) (ne : τ₁ ≠ τ₂)
    (h₁ : TwinKappa.emb τ₁ = some x₁) (h₂ : TwinKappa.emb τ₂ = some x₂) (hj : TwinAt 1 x₁ x₂)
    (hn : nodeAt (rh τ₁) τ₂ = some τ₁) : SabExt τ₁ τ₂ ∧ NoNf τ₁ ∧ NoNf τ₂ := by
  have m₁ := TwinEQ.emb_normal h₁ n₁
  have m₂ := TwinEQ.emb_normal h₂ n₂
  have hne : x₁ ≠ x₂ := by intro e; subst e; exact ne (TwinEQ.emb_inj h₁ h₂)
  obtain ⟨y, hy, hr⟩ := TwinOmega.nodeAt_emb hn h₂
  rw [h₁, Option.some.injEq] at hy
  subst hy
  have hc := chain_of_rsub_join m₁ m₂ hj hr
  refine ⟨?_, ?_, ?_⟩
  · rcases sabExt_of_chain hc h₂ h₁ with e | h
    · exact absurd e.symm ne
    · exact h
  · intro x hx n hn hs
    rw [h₁, Option.some.injEq] at hx; subst hx
    exact not_chain_of_nf hne hj hc hn hs
  · intro x hx n hn hs
    rw [h₂, Option.some.injEq] at hx; subst hx
    exact not_chain_of_nf' hne hj hc hn hs

/-- **C60 / rh-SUF for free-atom twin pairs, up to one residual shape** [kernel]: every `FreeTwin` pair
(normal, distinct, K-free, a common REDUCT after one free atom) satisfies rh-SUF, or one side is an `S A B`-chain
extension of the other and neither side's application has a normal form. -/
theorem rhSuf_or_sabExt {τ₁ τ₂ : Term} (ft : TwinEQ.FreeTwin τ₁ τ₂) :
    TwinFinalHit.RhSuf τ₁ τ₂ ∨ ((SabExt τ₁ τ₂ ∨ SabExt τ₂ τ₁) ∧ NoNf τ₁ ∧ NoNf τ₂) := by
  obtain ⟨x₁, x₂, h₁, h₂, hj⟩ := ft.tw
  by_cases a : nodeAt (rh τ₁) τ₂ = some τ₁
  · obtain ⟨e, u, v⟩ := rsub_side ft.n₁ ft.n₂ ft.ne h₁ h₂ hj a
    exact Or.inr ⟨Or.inl e, u, v⟩
  · by_cases b : nodeAt (rh τ₂) τ₁ = some τ₂
    · obtain ⟨w, s₁, s₂⟩ := hj
      obtain ⟨e, u, v⟩ := rsub_side ft.n₂ ft.n₁ (Ne.symm ft.ne) h₂ h₁ ⟨w, s₂, s₁⟩ b
      exact Or.inr ⟨Or.inr e, v, u⟩
    · exact Or.inl ⟨a, b⟩

/-- **rh-SUF for every free-atom twin pair that is not an `S A B`-chain extension** [kernel]. -/
theorem rhSuf_of_freeTwin {τ₁ τ₂ : Term} (ft : TwinEQ.FreeTwin τ₁ τ₂) (h : ¬ SabExt τ₁ τ₂)
    (h' : ¬ SabExt τ₂ τ₁) : TwinFinalHit.RhSuf τ₁ τ₂ := by
  rcases rhSuf_or_sabExt ft with r | ⟨e | e, _⟩
  · exact r
  · exact absurd e h
  · exact absurd e h'

/-- **rh-SUF for every free-atom twin pair one of whose applications has a normal form** [kernel]
(re-derives the kernel's NfTwin1 case from a common reduct only). -/
theorem rhSuf_of_freeTwin_nf {τ₁ τ₂ : Term} (ft : TwinEQ.FreeTwin τ₁ τ₂) {x n : GT Nat}
    (hx : TwinKappa.emb τ₁ = some x) (hn : Normal n) (hs : GT.Steps (x ⬝ GT.c 1) n) :
    TwinFinalHit.RhSuf τ₁ τ₂ := by
  rcases rhSuf_or_sabExt ft with r | ⟨_, u, _⟩
  · exact r
  · exact absurd hs (u x hx n hn)

/-- **C43 on L(H) ∪ P ∪ P*A for every free-atom twin pair that is not an `S A B`-chain extension**
[kernel]. -/
theorem joinable_iff_Hacc_on_FH_freeTwin {τ₁ τ₂ : Term} (ft : TwinEQ.FreeTwin τ₁ τ₂) (h : ¬ SabExt τ₁ τ₂)
    (h' : ¬ SabExt τ₂ τ₁) {C : Ctx}
    (hC : CertAut.Hacc C = true ∨ C43P.inPM C = true ∨ SpineHole.inPStarA (HnfAut.st τ₁) C = true) :
    Joinable (fill C τ₁) (fill C τ₂) ↔ CertAut.Hacc C = true :=
  TwinFinalHit.joinable_iff_Hacc_on_FH ft.twinPair (rhSuf_of_freeTwin ft h h') hC

/-- **C121** [conjecture, R109; open]: no free-atom twin pair has one side an `S A B`-chain extension of the other. -/
def C121 : Prop := ∀ τ₁ τ₂ : Term, TwinEQ.FreeTwin τ₁ τ₂ → ¬ SabExt τ₁ τ₂

theorem FreeTwin.symm' {τ₁ τ₂ : Term} (ft : TwinEQ.FreeTwin τ₁ τ₂) : TwinEQ.FreeTwin τ₂ τ₁ := by
  obtain ⟨x₁, x₂, h₁, h₂, w, s₁, s₂⟩ := ft.tw
  exact ⟨ft.n₂, ft.n₁, Ne.symm ft.ne, x₂, x₁, h₂, h₁, w, s₂, s₁⟩

/-- **Under C121, rh-SUF for every free-atom twin pair** [kernel, conditional on C121]. -/
theorem rhSuf_of_C121 (hc : C121) {τ₁ τ₂ : Term} (ft : TwinEQ.FreeTwin τ₁ τ₂) : TwinFinalHit.RhSuf τ₁ τ₂ :=
  rhSuf_of_freeTwin ft (hc _ _ ft) (hc _ _ (FreeTwin.symm' ft))

/-- **Under C121, C120's same-pair part on L(H) ∪ P ∪ P*A for every free-atom twin pair** [kernel,
conditional on C121]. -/
theorem joinable_iff_Hacc_on_C121 (hc : C121) {τ₁ τ₂ : Term} (ft : TwinEQ.FreeTwin τ₁ τ₂) {C : Ctx}
    (hC : CertAut.Hacc C = true ∨ C43P.inPM C = true ∨ SpineHole.inPStarA (HnfAut.st τ₁) C = true) :
    Joinable (fill C τ₁) (fill C τ₂) ↔ CertAut.Hacc C = true :=
  TwinFinalHit.joinable_iff_Hacc_on_FH ft.twinPair (rhSuf_of_C121 hc ft) hC

-- ## Witnesses (non-vacuity): Q1 = Θ(X₀, S) and P1 = Θ(S, S)

/-- `X₀ = S (S (S (S S)) (S (S S)))`. -/
def r109X₀ : Term := app S (app (app S (app S (app S S))) (app S (app S S)))

theorem r109X₀_kfree : KFree r109X₀ := (kFree_iff).1 rfl
theorem r109X₀_nf : NormalForm r109X₀ := stepOnce_none_normal rfl
theorem r109S_kfree : KFree S := (kFree_iff).1 rfl

theorem q1_freeTwin : TwinEQ.FreeTwin (TwinSchemas.Θ₁ r109X₀ S) (TwinSchemas.Θ₂ r109X₀ S) :=
  TwinEQ.Θ_freeTwin r109X₀_kfree r109S_kfree r109X₀_nf TwinFamilies.nf_S

theorem p1_freeTwin : TwinEQ.FreeTwin (TwinSchemas.Θ₁ S S) (TwinSchemas.Θ₂ S S) :=
  TwinEQ.Θ_freeTwin r109S_kfree r109S_kfree TwinFamilies.nf_S TwinFamilies.nf_S

theorem q1_not_sabExt : ¬ SabExt (TwinSchemas.Θ₁ r109X₀ S) (TwinSchemas.Θ₂ r109X₀ S) ∧
    ¬ SabExt (TwinSchemas.Θ₂ r109X₀ S) (TwinSchemas.Θ₁ r109X₀ S) :=
  not_sabExt_of_rh_eq (by decide)

theorem p1_not_sabExt : ¬ SabExt (TwinSchemas.Θ₁ S S) (TwinSchemas.Θ₂ S S) ∧
    ¬ SabExt (TwinSchemas.Θ₂ S S) (TwinSchemas.Θ₁ S S) :=
  not_sabExt_of_rh_eq (by decide)

/-- the headline's hypotheses are met by Q1 (the joinable, non-normalising pair). -/
theorem q1_rhSuf : TwinFinalHit.RhSuf (TwinSchemas.Θ₁ r109X₀ S) (TwinSchemas.Θ₂ r109X₀ S) :=
  rhSuf_of_freeTwin q1_freeTwin q1_not_sabExt.1 q1_not_sabExt.2

theorem p1_rhSuf : TwinFinalHit.RhSuf (TwinSchemas.Θ₁ S S) (TwinSchemas.Θ₂ S S) :=
  rhSuf_of_freeTwin p1_freeTwin p1_not_sabExt.1 p1_not_sabExt.2

/-- the corollary's hypotheses are met by Q1 for every context of the three strata. -/
theorem q1_joinable_iff {C : Ctx}
    (hC : CertAut.Hacc C = true ∨ C43P.inPM C = true ∨
      SpineHole.inPStarA (HnfAut.st (TwinSchemas.Θ₁ r109X₀ S)) C = true) :
    Joinable (fill C (TwinSchemas.Θ₁ r109X₀ S)) (fill C (TwinSchemas.Θ₂ r109X₀ S)) ↔ CertAut.Hacc C = true :=
  joinable_iff_Hacc_on_FH_freeTwin q1_freeTwin q1_not_sabExt.1 q1_not_sabExt.2 hC

/-- `SabExt` is inhabited (the residual hypothesis is not vacuous as a shape). -/
theorem sabExt_inhabited : SabExt S (app (app S S) S) := .base S S

-- ## Witnesses for `rhSuf_of_freeTwin_nf` (κ = K(S), a normalising free-atom twin pair) and for the stratum hypothesis

/-- κ = K(S) is a `FreeTwin` pair (from the kernel's `kappa_nfTwin1`). -/
theorem kappa_freeTwin : TwinEQ.FreeTwin TwinKappa.κ₁ TwinKappa.κ₂ :=
  TwinEQ.FreeTwin.of_nfTwin1 TwinOmega.kappa_normal.1 TwinOmega.kappa_normal.2 (by decide) TwinKappa.emb_kappa.1
    TwinKappa.emb_kappa.2 TwinKappa.Free.kappa_nfTwin1

/-- the hypotheses of `rhSuf_of_freeTwin_nf` are met by κ. -/
theorem kappa_rhSuf_nf : TwinFinalHit.RhSuf TwinKappa.κ₁ TwinKappa.κ₂ :=
  let ⟨_, hn, hs, _⟩ := TwinKappa.Free.kappa_nfTwin1
  rhSuf_of_freeTwin_nf kappa_freeTwin TwinKappa.emb_kappa.1 hn hs

/-- the stratum hypothesis `hC` is met at `C = □ S` (an L(H) context). -/
theorem hC_witness : CertAut.Hacc (.app .hole .S) = true ∨ C43P.inPM (.app .hole .S) = true ∨
    SpineHole.inPStarA (HnfAut.st (TwinSchemas.Θ₁ r109X₀ S)) (.app .hole .S) = true :=
  Or.inl (by decide)

/-- `q1_joinable_iff` at `C = □ S`. -/
theorem q1_joinable_hole_S :
    Joinable (fill (.app .hole .S) (TwinSchemas.Θ₁ r109X₀ S)) (fill (.app .hole .S) (TwinSchemas.Θ₂ r109X₀ S)) :=
  (q1_joinable_iff hC_witness).2 (by decide)

/-- C121 holds at Q1 and P1 (the only known joinable non-normalising pair and the shortest P-pair). -/
theorem c121_at_q1_p1 : ¬ SabExt (TwinSchemas.Θ₁ r109X₀ S) (TwinSchemas.Θ₂ r109X₀ S) ∧
    ¬ SabExt (TwinSchemas.Θ₁ S S) (TwinSchemas.Θ₂ S S) :=
  ⟨q1_not_sabExt.1, p1_not_sabExt.1⟩

end JoinRhSuf
