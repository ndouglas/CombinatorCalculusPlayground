--! # Stage 544: TT in the kernel for every schema pair; the A*/B/N route lifted from P1–P4 to Θ / Ω_k / K
-- R76 (`docs/rta97-r76-recon-2026-12-16.md`, §1.2, §1.4, §1.6, [paper, R76, reviewed once]) in the kernel, on
-- `Tm = GT Bool` (S-steps; `y = c true` inert) with transfers from K-free `Term`s.
--
-- * **Proposition RS** (`propRS_a`, `propRS_b`, `ii_of_lc`): for `S A B` normal, if some `u ⟶* S A B` is not of the
--   form `S X Y` (side condition (ii) fails), then `A` is a proper right-spine node of `B` (`PRSp A B`); if
--   `B = f A`, (ii) fails. Route: Lemma PS (`lemmaPS`: the last non-`S X Y` step is a root step `S S b A′ → S A′ (b A′)`,
--   so `b A′ ⟶* B` and `A′ ⟶* A`), Lemma RS (`prsp_steps`: a proper right-spine node has a reduct on the proper right
--   spine of every reduct) and confluence (`C45.GT.Steps.confluence`) with the normality of `A` and of the spine node.
--   Hence (ii) holds whenever `B = f x` with `|x| < |A|` (`ii_of_lc`).
-- * **Theorem SH, M half** (`mv_ofT`, `thmSH`): a K-free `S A B` with `A ≠ S` has M value 4 (`TwinEQ.mT_Sab`: the
--   closed-value table facts `cvCheck_ok`, `sabCheck_ok` by `decide`, and induction). The twin ⇒ shape half of R76's
--   Theorem SH is **not** formalised here.
-- * **TT** (`Side`, `TT`): a sufficient bundle for the kernel route lemmas (stronger in the shape field: the union of
--   their per-pair hypotheses, with MV4 strengthened to C79's shape fact; `ctl_ss_mv` shows the gap) — per side K-free, normal, shape
--   `S A B` with `A ≠ S`, condition (i) (`TwinPropN.condI` against the other side), condition (ii) (every `u ⟶* τ` is
--   `S X Y`); and non-nesting both ways. Derived: `Side.mv4` (SH), `Side.pside` (Lemma P*'s hypotheses),
--   `Side.sabT` (the `sab` form), `TT.ne`, `TT.symm`.
-- * **TT from leaf counts** (`tt_of_lc`): two K-free normal sides `S Aᵢ (fᵢ xᵢ)` with `Aᵢ ≠ S`, `|xᵢ| < |Aᵢ|`,
--   `|τ¹| < |τ²|` and both children of `τ²` smaller than `τ¹` satisfy TT.
-- * **TT for the schemas, every parameter** (`tt_theta`, `tt_omega`, `tt_kappa`, `tt_T`, `tt_U`, `tt_V`): for all
--   K-free normal `X`, `Y`, `V` and every `k`; `tt_of_schema`: every pair in `InSchemas` (either orientation).
-- * **Route theorems over TT** (`notJoin_rs_TT`, `notJoin_of_N_TT`, `corN1_TT`, `theoremAStar_TT`, `c75_rs_TT`,
--   `propFStar_TT`, `propL_TT`, `propFStarL_TT`), and the P1–P4 corollaries re-derived from them (`corN2_P1_TT` …,
--   `c75_rs_P1_TT` …) as a consistency check.
-- * **Controls**: a reducible census pair failing (ii) (`ctl_ii_not_TT`, by Proposition RS (b)) and one failing (i)
--   (`ctl_i_not_TT`); an `S S b`-sided census pair failing SH's hypothesis though its M value is 4 (`ctl_ss_not_TT`,
--   `ctl_ss_mv`); the 20-leaf census pair Θ(S (S (S S)), S S) instantiating `tt_theta` and `notJoin_rs_TT` on the
--   right-spine context `S S y` (`tt_census20`, `notJoin_census20`).
import CombinatorCalculusPlayground.Universality.TwinPropN

set_option autoImplicit false

open Term

namespace TwinTT

open C45 (GT Tm)
open TwinObstr (toY)
open TwinPP (ofT hasY GSub)
open TwinPStar (H₁ PSide TArgIn)
open TwinLemmaB (TF lc sab isSAB UOcc Reach StepsY)
open TwinSchemas (Θ₁ Θ₂ Ω₁ Ω₂ sWrap)

local notation "Normal" => TwinKappa.Free.Normal

-- ## 1. Right-spine nodes, Lemma PS, Proposition RS

theorem lc_app (f x : Tm) : lc (.app f x) = lc f + lc x := rfl

theorem lc_S : lc .S = 1 := rfl

/-- `N` is a node of the right spine of `t`: `t`, its argument, the argument's argument, … -/
inductive RSp (N : Tm) : Tm → Prop
  | here : RSp N N
  | arg (f : Tm) {x : Tm} : RSp N x → RSp N (.app f x)

/-- `N` is a **proper** right-spine node of `t` (`N ∈ RS⁺(t)`). -/
def PRSp (N t : Tm) : Prop := ∃ f x, t = .app f x ∧ RSp N x

theorem lc_rsp {N : Tm} {t : Tm} (h : RSp N t) : lc N ≤ lc t := by
  induction h with
  | here => exact Nat.le_refl _
  | arg f _ ih => rw [lc_app]; omega

theorem normal_app_left {f x : Tm} (h : Normal (.app f x)) : Normal f := fun _ s => h _ (.appL s)

theorem normal_app_right {f x : Tm} (h : Normal (.app f x)) : Normal x := fun _ s => h _ (.appR s)

theorem normal_rsp {N : Tm} {t : Tm} (h : RSp N t) : Normal t → Normal N := by
  induction h with
  | here => exact id
  | arg f _ ih => exact fun hn => ih (normal_app_right hn)

/-- **Lemma RS, one step**: a right-spine node of `t` has a reduct on the right spine of any one-step reduct. -/
theorem rsp_step {t t' : Tm} (h : GT.Step t t') : ∀ {N : Tm}, RSp N t → ∃ N', GT.Steps N N' ∧ RSp N' t' := by
  induction h with
  | S_red a b c =>
    intro N hN
    cases hN with
    | here => exact ⟨_, .single (.S_red a b c), .here⟩
    | arg _ hc => exact ⟨N, .refl N, .arg _ (.arg b hc)⟩
  | appL s _ =>
    intro N hN
    cases hN with
    | here => exact ⟨_, .single (.appL s), .here⟩
    | arg _ hx => exact ⟨N, .refl N, .arg _ hx⟩
  | appR s ih =>
    intro N hN
    cases hN with
    | here => exact ⟨_, .single (.appR s), .here⟩
    | arg _ hx =>
      obtain ⟨N', s', h'⟩ := ih hx
      exact ⟨N', s', .arg _ h'⟩

/-- **Lemma RS, proper nodes, one step.** -/
theorem prsp_step {t t' : Tm} (h : GT.Step t t') {N : Tm} (hN : PRSp N t) : ∃ N', GT.Steps N N' ∧ PRSp N' t' := by
  obtain ⟨f, x, rfl, hx⟩ := hN
  cases h with
  | S_red a b c => exact ⟨N, .refl N, _, _, rfl, .arg b hx⟩
  | appL s => exact ⟨N, .refl N, _, _, rfl, hx⟩
  | appR s =>
    obtain ⟨N', s', h'⟩ := rsp_step s hx
    exact ⟨N', s', _, _, rfl, h'⟩

/-- **Lemma RS** [kernel] (R76 §1.2, for proper nodes and any node, normal or not): a proper right-spine node `N` of
`t` has a reduct `N'` that is a proper right-spine node of any reduct `t'`. -/
theorem prsp_steps {t t' : Tm} (h : GT.Steps t t') : ∀ {N : Tm}, PRSp N t → ∃ N', GT.Steps N N' ∧ PRSp N' t' := by
  induction h with
  | refl => intro N hN; exact ⟨N, .refl N, hN⟩
  | tail s _ ih =>
    intro N hN
    obtain ⟨N₁, s₁, h₁⟩ := prsp_step s hN
    obtain ⟨N₂, s₂, h₂⟩ := ih h₁
    exact ⟨N₂, s₁.trans s₂, h₂⟩

theorem not_step_S {t : Tm} : ¬ GT.Step t .S := by
  intro h
  cases h

theorem step_to_SA {f A' : Tm} (h : GT.Step f (.app .S A')) : ∃ h', f = .app .S h' := by
  cases h with
  | appL s => exact absurd s not_step_S
  | appR s => exact ⟨_, rfl⟩

/-- the one-step preimages of `S A′ B′`: of the form `S X Y`, or the root redex `S S b A′` with `B′ = b A′`. -/
theorem step_to_sab {u A' B' : Tm} (h : GT.Step u (.app (.app .S A') B')) :
    isSAB u = true ∨ ∃ b, u = .app (.app (.app .S .S) b) A' ∧ B' = .app b A' := by
  cases h with
  | S_red a b c => exact .inr ⟨b, rfl, rfl⟩
  | appL s =>
    obtain ⟨h', rfl⟩ := step_to_SA s
    exact .inl rfl
  | appR s => exact .inl rfl

theorem sab_step_inv {A B w : Tm} (h : GT.Step (.app (.app .S A) B) w) :
    ∃ A' B', w = .app (.app .S A') B' ∧ GT.Steps A A' ∧ GT.Steps B B' := by
  cases h with
  | appL s =>
    cases s with
    | appL s' => cases s'
    | appR s' => exact ⟨_, _, rfl, .single s', .refl _⟩
  | appR s => exact ⟨_, _, rfl, .refl _, .single s⟩

/-- the reducts of `S A B` are `S A′ B′` with `A ⟶* A′`, `B ⟶* B′`. -/
theorem sab_steps_inv {A B w : Tm} (h : GT.Steps (.app (.app .S A) B) w) :
    ∃ A' B', w = .app (.app .S A') B' ∧ GT.Steps A A' ∧ GT.Steps B B' := by
  generalize e : (GT.app (GT.app GT.S A) B : Tm) = t at h
  induction h generalizing A B with
  | refl => exact ⟨A, B, e.symm, .refl _, .refl _⟩
  | tail s _ ih =>
    subst e
    obtain ⟨A₁, B₁, rfl, a₁, b₁⟩ := sab_step_inv s
    obtain ⟨A₂, B₂, rfl, a₂, b₂⟩ := ih rfl
    exact ⟨A₂, B₂, rfl, a₁.trans a₂, b₁.trans b₂⟩

theorem eq_of_isSAB : ∀ {w : Tm}, isSAB w = true → ∃ A' B', w = .app (.app .S A') B'
  | .app (.app .S _) _, _ => ⟨_, _, rfl⟩
  | .S, h => by cases h
  | .c _, h => by cases h
  | .app .S _, h => by cases h
  | .app (.c _) _, h => by cases h
  | .app (.app (.c _) _) _, h => by cases h
  | .app (.app (.app _ _) _) _, h => by cases h

/-- **Lemma PS (⇒)** [kernel] (R76 §1.2): if `u ⟶* S A B` and `u` is not `S X Y`, then `b A′ ⟶* B` and `A′ ⟶* A`
for some `b`, `A′` (no normality needed). -/
theorem lemmaPS {A B : Tm} {u v : Tm} (h : GT.Steps u v) (e : v = .app (.app .S A) B) :
    isSAB u = true ∨ ∃ b A', GT.Steps (.app b A') B ∧ GT.Steps A' A := by
  induction h with
  | refl => subst e; exact .inl rfl
  | tail s rest ih =>
    rcases ih e with h | h
    · obtain ⟨A', B', rfl⟩ := eq_of_isSAB h
      subst e
      obtain ⟨A₂, B₂, e₂, a₂, b₂⟩ := sab_steps_inv rest
      injection e₂ with e₃ e₄
      injection e₃ with _ e₅
      subst e₄ e₅
      rcases step_to_sab s with h' | ⟨b, rfl, rfl⟩
      · exact .inl h'
      · exact .inr ⟨b, A', b₂, a₂⟩
    · exact .inr h

/-- **Lemma PS** [kernel] (R76 §1.2, both directions): some `u ⟶* S A B` is not `S X Y` ⇔ `b A′ ⟶* B` and
`A′ ⟶* A` for some `b`, `A′` (⇐: `S S b A′ ⟶ S A′ (b A′) ⟶* S A B`). -/
theorem lemmaPS_iff {A B : Tm} : (∃ u, GT.Steps u (.app (.app .S A) B) ∧ isSAB u = false) ↔
    ∃ b A', GT.Steps (.app b A') B ∧ GT.Steps A' A := by
  constructor
  · rintro ⟨u, hu, hs⟩
    rcases lemmaPS hu rfl with h | h
    · rw [hs] at h; cases h
    · exact h
  · rintro ⟨b, A', h₁, h₂⟩
    exact ⟨_, .tail (.S_red _ _ _) (GT.Steps.congApp (GT.Steps.congR h₂) h₁), rfl⟩

/-- **Proposition RS (a)** [kernel] (R76 §1.2): for `S A B` normal, if some `u ⟶* S A B` is not `S X Y` (side
condition (ii) fails), then `A` is a proper right-spine node of `B`. -/
theorem propRS_a {A B : Tm} (hn : Normal (.app (.app .S A) B)) {u : Tm} (hu : GT.Steps u (.app (.app .S A) B))
    (hs : isSAB u = false) : PRSp A B := by
  rcases lemmaPS hu rfl with h | ⟨b, A', h₁, h₂⟩
  · rw [hs] at h; cases h
  obtain ⟨N, sN, f, x, rfl, hx⟩ := prsp_steps h₁ ⟨b, A', rfl, .here⟩
  have nA : Normal A := normal_app_right (normal_app_left hn)
  have nN : Normal N := normal_rsp hx (normal_app_right (normal_app_right hn))
  obtain ⟨w, a, b'⟩ := GT.Steps.confluence h₂ sN
  have e₁ := nA.steps_eq a
  have e₂ := nN.steps_eq b'
  subst e₁
  subst e₂
  exact ⟨f, x, rfl, hx⟩

/-- **Proposition RS (b)** [kernel] (R76 §1.2): if `B = f A`, (ii) fails: `S S f A ⟶ S A (f A)`. -/
theorem propRS_b (A f : Tm) : GT.Steps (.app (.app (.app .S .S) f) A) (.app (.app .S A) (.app f A)) ∧
    isSAB (.app (.app (.app .S .S) f) A) = false :=
  ⟨.single (.S_red _ _ _), rfl⟩

/-- **(ii) from a leaf count** [kernel] (Proposition RS, leaf-count form): `S A (f x)` normal with `|x| < |A|`
satisfies (ii) — every element of `Pre*(S A (f x))` is `S X Y`. -/
theorem ii_of_lc {A f x : Tm} (hn : Normal (.app (.app .S A) (.app f x))) (hlt : lc x < lc A) :
    ∀ u, GT.Steps u (.app (.app .S A) (.app f x)) → isSAB u = true := by
  intro u hu
  cases hs : isSAB u
  · obtain ⟨f', x', e, hx⟩ := propRS_a hn hu hs
    injection e with _ e₂
    subst e₂
    have := lc_rsp hx
    omega
  · rfl

-- ## 2. Theorem SH (M half)

/-- the M value of `ofT t` is `TwinEQ.mT t`. -/
theorem mv_ofT : ∀ t : Term, TwinPPA.mv (ofT t) = TwinEQ.mT t
  | .S => rfl
  | .K => rfl
  | .app f x => by
    show CertAut.M.d (TwinPPA.mv (ofT f)) (TwinPPA.mv (ofT x)) = CertAut.M.d (TwinEQ.mT f) (TwinEQ.mT x)
    rw [mv_ofT f, mv_ofT x]

/-- **Theorem SH, M half** [kernel] (R76 §1.6): a K-free `S A B` with `A ≠ S` has M value 4 (the BEKW / M closed-value
table facts `TwinEQ.cvCheck_ok`, `sabCheck_ok` by `decide`, and induction over K-free terms). -/
theorem thmSH {τ A B : Term} (hk : KFree τ) (e : τ = app (app S A) B) (hA : A ≠ S) : TwinPPA.mv (ofT τ) = 4 := by
  rw [mv_ofT]
  exact TwinEQ.mT_of_eq e hk hA

-- ## 3. The predicate TT

/-- the per-side hypotheses of TT, for side `τ` with filler `τ'` (the other side). -/
structure Side (τ τ' : Term) : Prop where
  kfree : KFree τ
  normal : NormalForm τ
  shape : ∃ A B, τ = app (app S A) B ∧ A ≠ S
  /-- side condition (i): both children of `τ` have at most `|τ'|` leaves. -/
  ci : TwinPropN.condI (ofT τ) (ofT τ') = true
  /-- side condition (ii): every element of `Pre*(τ)` is `S X Y`. -/
  cii : ∀ u, GT.Steps u (ofT τ) → isSAB u = true

/-- **TT** (C79, R75 / R76): both sides satisfy `Side` against the other, and neither side is a subterm of the
other. A **sufficient bundle** (stronger in the shape field) for the per-pair hypotheses of
`TwinPStar.theoremAStar`, `TwinLemmaB.corB1_nest` / `propFStar`, `TwinPropN.corN1` / `notJoin_of_N` / `notJoin_rs`
and `TwinPropN.propL` / `propFStar_L`: their union, with M value 4 strengthened to the shape `S A B`, `A ≠ S`
(M value 4 is derived: `Side.mv4`; `ctl_ss_mv` is an M-value-4 pair failing the shape field, where the old lemmas
apply but the `*_TT` versions do not). -/
structure TT (τ₁ τ₂ : Term) : Prop where
  s₁ : Side τ₁ τ₂
  s₂ : Side τ₂ τ₁
  nn₁ : ¬ GSub (ofT τ₁) (ofT τ₂)
  nn₂ : ¬ GSub (ofT τ₂) (ofT τ₁)

theorem Side.mv4 {τ τ' : Term} (h : Side τ τ') : TwinPPA.mv (ofT τ) = 4 := by
  obtain ⟨A, B, e, hA⟩ := h.shape
  exact thmSH h.kfree e hA

theorem Side.pside {τ τ' : Term} (h : Side τ τ') : PSide τ := ⟨h.kfree, h.normal, h.mv4⟩

theorem Side.sabT {τ τ' : Term} (h : Side τ τ') : ∃ A B, ofT τ = sab A B := by
  obtain ⟨A, B, rfl, -⟩ := h.shape
  exact ⟨ofT A, ofT B, rfl⟩

theorem TT.symm {τ₁ τ₂ : Term} (h : TT τ₁ τ₂) : TT τ₂ τ₁ := ⟨h.s₂, h.s₁, h.nn₂, h.nn₁⟩

theorem TT.ne {τ₁ τ₂ : Term} (h : TT τ₁ τ₂) : τ₁ ≠ τ₂ := by
  rintro rfl
  exact h.nn₁ (.refl _)

-- ## 4. TT from leaf counts

theorem lc_ofT : ∀ t : Term, lc (ofT t) = leafCount t
  | .S => rfl
  | .K => rfl
  | .app f x => by rw [show ofT (app f x) = .app (ofT f) (ofT x) from rfl, lc_app, lc_ofT f, lc_ofT x]; rfl

theorem condI_app (f x τ' : Tm) :
    TwinPropN.condI (.app f x) τ' = (decide (lc f ≤ lc τ') && decide (lc x ≤ lc τ')) := rfl

theorem not_gsub_of_lt {s t : Tm} (h : lc t < lc s) : ¬ GSub s t := fun g => by
  have := TwinPropN.lc_gsub g
  omega

theorem not_gsub_app {s f x : Tm} (h₀ : lc s < lc f + lc x) (h₁ : lc f < lc s) (h₂ : lc x < lc s) :
    ¬ GSub s (.app f x) := by
  intro g
  rcases TwinPP.GSub.app_inv g with e | g | g
  · subst e; rw [lc_app] at h₀; omega
  · exact not_gsub_of_lt h₁ g
  · exact not_gsub_of_lt h₂ g

theorem side_of_lc {A f x τ' : Term} (hk : KFree (app (app S A) (app f x))) (hn : NormalForm (app (app S A) (app f x)))
    (hA : A ≠ S) (hr : leafCount x < leafCount A) (hc : 1 + leafCount A ≤ leafCount τ')
    (hd : leafCount f + leafCount x ≤ leafCount τ') : Side (app (app S A) (app f x)) τ' where
  kfree := hk
  normal := hn
  shape := ⟨A, app f x, rfl, hA⟩
  ci := by
    show TwinPropN.condI (.app (.app .S (ofT A)) (.app (ofT f) (ofT x))) (ofT τ') = true
    have h₁ : lc (.app .S (ofT A)) ≤ lc (ofT τ') := by rw [lc_app, lc_S, lc_ofT, lc_ofT]; exact hc
    have h₂ : lc (.app (ofT f) (ofT x)) ≤ lc (ofT τ') := by rw [lc_app, lc_ofT, lc_ofT, lc_ofT]; exact hd
    rw [condI_app, decide_eq_true h₁, decide_eq_true h₂]
    rfl
  cii := ii_of_lc (TwinPP.normal_ofT hn) (by rw [lc_ofT, lc_ofT]; exact hr)

/-- **TT from leaf counts** [kernel] (R76 §1.4's proof pattern): sides `τ¹ = S A₁ (f₁ x₁)`, `τ² = S A₂ (f₂ x₂)`,
K-free and normal, `Aᵢ ≠ S`, `|xᵢ| < |Aᵢ|` (so (ii) by Proposition RS), `|τ¹| < |τ²|`, and both children of `τ²`
smaller than `τ¹` ⇒ TT. -/
theorem tt_of_lc {A₁ f₁ x₁ A₂ f₂ x₂ : Term}
    (k₁ : KFree (app (app S A₁) (app f₁ x₁))) (k₂ : KFree (app (app S A₂) (app f₂ x₂)))
    (n₁ : NormalForm (app (app S A₁) (app f₁ x₁))) (n₂ : NormalForm (app (app S A₂) (app f₂ x₂)))
    (a₁ : A₁ ≠ S) (a₂ : A₂ ≠ S) (r₁ : leafCount x₁ < leafCount A₁) (r₂ : leafCount x₂ < leafCount A₂)
    (hlt : 1 + leafCount A₁ + (leafCount f₁ + leafCount x₁) < 1 + leafCount A₂ + (leafCount f₂ + leafCount x₂))
    (hc : 1 + leafCount A₂ < 1 + leafCount A₁ + (leafCount f₁ + leafCount x₁))
    (hd : leafCount f₂ + leafCount x₂ < 1 + leafCount A₁ + (leafCount f₁ + leafCount x₁)) :
    TT (app (app S A₁) (app f₁ x₁)) (app (app S A₂) (app f₂ x₂)) where
  s₁ := side_of_lc k₁ n₁ a₁ r₁ (by simp only [leafCount]; omega) (by simp only [leafCount]; omega)
  s₂ := side_of_lc k₂ n₂ a₂ r₂ (by simp only [leafCount]; omega) (by simp only [leafCount]; omega)
  nn₁ := by
    show ¬ GSub (ofT (app (app S A₁) (app f₁ x₁))) (.app (.app .S (ofT A₂)) (.app (ofT f₂) (ofT x₂)))
    apply not_gsub_app <;> simp only [lc_ofT, lc_app, lc_S, leafCount] <;> omega
  nn₂ := by
    apply not_gsub_of_lt
    simp only [lc_ofT, leafCount]
    omega

-- ## 5. TT for the schemas, every parameter

theorem kfree_sWrap (k : Nat) {A : Term} (hA : KFree A) : KFree (sWrap k A) := by
  induction k with
  | zero => exact hA
  | succ k ih => exact .app .S ih

theorem app_ne_S {f x : Term} : app f x ≠ S := fun h => by cases h

/-- **TT on Θ(X, Y)** [kernel] (Theorem TT-schema, R76 §1.4): for all K-free normal `X`, `Y`. -/
theorem tt_theta {X Y : Term} (kX : KFree X) (nX : NormalForm X) (kY : KFree Y) (nY : NormalForm Y) :
    TT (Θ₁ X Y) (Θ₂ X Y) := by
  have k₁ : KFree (Θ₁ X Y) := .app (.app .S (.app (.app .S (.app .S .S)) kY)) (.app (.app .S kX) kY)
  have k₂ : KFree (Θ₂ X Y) :=
    .app (.app .S (.app (.app .S kY) (.app (.app .S kX) kY))) (.app (.app .S (.app (.app .S .S) kX)) kY)
  exact tt_of_lc k₁ k₂ (TwinSchemas.Θ₁_nf nX nY) (TwinSchemas.Θ₂_nf nX nY) app_ne_S app_ne_S
    (by simp only [leafCount]; omega) (by simp only [leafCount]; omega) (by simp only [leafCount]; omega)
    (by simp only [leafCount]; omega) (by simp only [leafCount]; omega)

/-- **TT on Ω_k(X, Y)** [kernel] (Theorem TT-schema, R76 §1.4): for every `k` and all K-free normal `X`, `Y`. -/
theorem tt_omega (k : Nat) {X Y : Term} (kX : KFree X) (nX : NormalForm X) (kY : KFree Y) (nY : NormalForm Y) :
    TT (Ω₁ k X Y) (Ω₂ k X Y) := by
  have k₁ : KFree (Ω₁ k X Y) := .app (.app .S (.app (.app .S (kfree_sWrap k (.app .S (.app .S .S)))) kY))
    (.app (.app .S (kfree_sWrap k (.app .S kX))) kY)
  have k₂ : KFree (Ω₂ k X Y) := .app (.app .S (.app (.app .S (kfree_sWrap k (.app (.app .S .S) (.app .S kX)))) kY))
    (.app (.app .S (kfree_sWrap k (.app .S (.app (.app .S .S) kX)))) kY)
  exact tt_of_lc k₁ k₂ (TwinSchemas.Ω₁_nf k nX nY) (TwinSchemas.Ω₂_nf k nX nY) app_ne_S app_ne_S
    (by simp only [leafCount, TwinSchemas.leafCount_sWrap]; omega)
    (by simp only [leafCount, TwinSchemas.leafCount_sWrap]; omega)
    (by simp only [leafCount, TwinSchemas.leafCount_sWrap]; omega)
    (by simp only [leafCount, TwinSchemas.leafCount_sWrap]; omega)
    (by simp only [leafCount, TwinSchemas.leafCount_sWrap]; omega)

/-- **TT on K(V)** [kernel] (Theorem TT-schema, R76 §1.4): for every K-free normal `V`. -/
theorem tt_kappa {V : Term} (kV : KFree V) (nV : NormalForm V) : TT (TwinKappa.K₁ V) (TwinKappa.K₂ V) := by
  have k₁ : KFree (TwinKappa.K₁ V) :=
    .app (.app .S (.app (.app .S (.app .S .S)) (.app (.app .S (.app .S kV)) .S)))
      (.app (.app .S (.app (.app .S .S) (.app .S kV))) .S)
  have k₂ : KFree (TwinKappa.K₂ V) :=
    .app (.app .S (.app (.app .S (.app (.app .S (.app .S kV)) .S)) (.app (.app .S (.app (.app .S .S) (.app .S kV))) .S)))
      (.app (.app .S (.app .S (.app (.app .S .S) kV))) .S)
  exact tt_of_lc k₁ k₂ (TwinKappa.K₁_nf nV) (TwinKappa.K₂_nf nV) app_ne_S app_ne_S
    (by simp only [leafCount]; omega) (by simp only [leafCount]; omega) (by simp only [leafCount]; omega)
    (by simp only [leafCount]; omega) (by simp only [leafCount]; omega)

/-- **TT on T(X) = Θ(X, S)** [kernel], every K-free normal `X`. -/
theorem tt_T {X : Term} (kX : KFree X) (nX : NormalForm X) : TT (TwinFamilies.T₁ X) (TwinFamilies.T₂ X) :=
  tt_theta kX nX .S TwinFamilies.nf_S

/-- **TT on V(X) = Θ(X, S S)** [kernel], every K-free normal `X`. -/
theorem tt_V {X : Term} (kX : KFree X) (nX : NormalForm X) : TT (TwinFamilies.V₁ X) (TwinFamilies.V₂ X) :=
  tt_theta kX nX (.app .S .S) (TwinFamilies.nf_SA TwinFamilies.nf_S)

/-- **TT on U(X) = Ω₀(X, S)** [kernel], every K-free normal `X`. -/
theorem tt_U {X : Term} (kX : KFree X) (nX : NormalForm X) : TT (TwinFamilies.U₁ X) (TwinFamilies.U₂ X) :=
  tt_omega 0 kX nX .S TwinFamilies.nf_S

/-- membership in the known schemas Θ ∪ Ω_k ∪ K, in either orientation, with K-free normal parameters (C80's
right-hand side, R76 §1.7). -/
inductive InSchemas : Term → Term → Prop
  | theta {X Y : Term} : KFree X → NormalForm X → KFree Y → NormalForm Y → InSchemas (Θ₁ X Y) (Θ₂ X Y)
  | omega (k : Nat) {X Y : Term} : KFree X → NormalForm X → KFree Y → NormalForm Y → InSchemas (Ω₁ k X Y) (Ω₂ k X Y)
  | kappa {V : Term} : KFree V → NormalForm V → InSchemas (TwinKappa.K₁ V) (TwinKappa.K₂ V)
  | swap {τ₁ τ₂ : Term} : InSchemas τ₁ τ₂ → InSchemas τ₂ τ₁

/-- **schema membership ⇒ TT** [kernel] (so C80 ⇒ TT on the pairs C80 covers). -/
theorem tt_of_schema {τ₁ τ₂ : Term} (h : InSchemas τ₁ τ₂) : TT τ₁ τ₂ := by
  induction h with
  | theta kX nX kY nY => exact tt_theta kX nX kY nY
  | omega k kX nX kY nY => exact tt_omega k kX nX kY nY
  | kappa kV nV => exact tt_kappa kV nV
  | swap _ ih => exact ih.symm

-- ## 6. The route theorems over TT

/-- **Corollary N1 over TT** [kernel]: for every context with (N), `TF_s ⇔ H_s` on both sides. -/
theorem corN1_TT {C₀ : GT Nat} {τ₁ τ₂ : Term} (h : TT τ₁ τ₂) (hN : TwinPropN.NB (toY C₀) = true) :
    (TF C₀ τ₁ ↔ H₁ C₀ τ₁ τ₂) ∧ (TF C₀ τ₂ ↔ H₁ C₀ τ₂ τ₁) := by
  obtain ⟨A₁, B₁, e₁⟩ := h.s₁.sabT
  obtain ⟨A₂, B₂, e₂⟩ := h.s₂.sabT
  exact ⟨TwinPropN.corN1 h.s₂.kfree h.s₂.normal e₂ h.nn₁ h.nn₂ hN,
    TwinPropN.corN1 h.s₁.kfree h.s₁.normal e₁ h.nn₂ h.nn₁ hN⟩

/-- **non-joinability from TF under (N), over TT** [kernel]: an H-rejected context with (N) and `TF₁ ∨ TF₂`. -/
theorem notJoin_of_N_TT {C₀ : GT Nat} {τ₁ τ₂ : Term} (h : TT τ₁ τ₂) (hN : TwinPropN.NB (toY C₀) = true)
    (hH : CertAut.Hacc (TwinEQ.toCtx C₀) = false) (hf : TF C₀ τ₁ ∨ TF C₀ τ₂) :
    ¬ Joinable (fill (TwinEQ.toCtx C₀) τ₁) (fill (TwinEQ.toCtx C₀) τ₂) := by
  obtain ⟨A₁, B₁, e₁⟩ := h.s₁.sabT
  obtain ⟨A₂, B₂, e₂⟩ := h.s₂.sabT
  exact TwinPropN.notJoin_of_N h.s₁.pside h.s₂.pside e₁ e₂ h.nn₁ h.nn₂ hN hH hf

/-- **Corollary N2 over TT** [kernel]: at any TT pair, a right-spine context with `TF₁ ∨ TF₂` has non-joinable
fillings. -/
theorem notJoin_rs_TT {C₀ : GT Nat} {τ₁ τ₂ : Term} (h : TT τ₁ τ₂) (hC : TwinPropN.rsB C₀ = true)
    (hf : TF C₀ τ₁ ∨ TF C₀ τ₂) : ¬ Joinable (fill (TwinEQ.toCtx C₀) τ₁) (fill (TwinEQ.toCtx C₀) τ₂) := by
  obtain ⟨A₁, B₁, e₁⟩ := h.s₁.sabT
  obtain ⟨A₂, B₂, e₂⟩ := h.s₂.sabT
  exact TwinPropN.notJoin_rs h.s₁.pside h.s₂.pside e₁ e₂ h.nn₁ h.nn₂ hC hf

/-- **Theorem A\* over TT** [kernel]: an H-rejected context with `H₁ ∨ H₂` has non-joinable fillings. -/
theorem theoremAStar_TT {C₀ : GT Nat} {τ₁ τ₂ : Term} (h : TT τ₁ τ₂) (hH : CertAut.Hacc (TwinEQ.toCtx C₀) = false)
    (hh : H₁ C₀ τ₁ τ₂ ∨ H₁ C₀ τ₂ τ₁) : ¬ Joinable (fill (TwinEQ.toCtx C₀) τ₁) (fill (TwinEQ.toCtx C₀) τ₂) := by
  rcases hh with hh | hh
  · exact TwinPStar.theoremAStar h.s₁.kfree h.s₁.normal h.s₁.mv4 hH hh
  · exact TwinPStar.theoremAStar₂ h.s₂.kfree h.s₂.normal h.s₂.mv4 hH hh

/-- **C75 on right-spine contexts over TT** [kernel]: a right-spine context is H-rejected, and if it is twin-free
(`TF₁ ∧ TF₂`) then `H₁` and `H₂` hold. -/
theorem c75_rs_TT {C₀ : GT Nat} {τ₁ τ₂ : Term} (h : TT τ₁ τ₂) (hC : TwinPropN.rsB C₀ = true)
    (hf : TF C₀ τ₁ ∧ TF C₀ τ₂) :
    CertAut.Hacc (TwinEQ.toCtx C₀) = false ∧ H₁ C₀ τ₁ τ₂ ∧ H₁ C₀ τ₂ τ₁ :=
  ⟨TwinPropN.rs_rejected hC, (corN1_TT h (TwinPropN.nb_rs hC)).1.mp hf.1,
    (corN1_TT h (TwinPropN.nb_rs hC)).2.mp hf.2⟩

/-- **Proposition F\* over TT** [kernel] (`TwinLemmaB.propFStar`): in a frozen context `TF_s ⇒ H_s`, both sides. -/
theorem propFStar_TT {C₀ : GT Nat} {τ₁ τ₂ : Term} (h : TT τ₁ τ₂) (hf : TwinLemmaB.Frozen C₀) :
    (TF C₀ τ₁ → H₁ C₀ τ₁ τ₂) ∧ (TF C₀ τ₂ → H₁ C₀ τ₂ τ₁) := by
  obtain ⟨A₁, B₁, e₁⟩ := h.s₁.sabT
  obtain ⟨A₂, B₂, e₂⟩ := h.s₂.sabT
  exact ⟨TwinLemmaB.propFStar h.s₂.kfree h.s₂.normal e₂ h.nn₁ h.nn₂ hf,
    TwinLemmaB.propFStar h.s₁.kfree h.s₁.normal e₁ h.nn₂ h.nn₁ hf⟩

/-- **Proposition L over TT** [kernel] (`TwinPropN.propL`, side conditions (i), (ii) from TT): for side `τ₁` with
filler `τ₂ = S A B` and every `{S, y}`-term `t`. -/
theorem propL_TT {τ₁ τ₂ : Term} (h : TT τ₁ τ₂) {A B : Tm} (e : ofT τ₂ = sab A B) (t : Tm) :
    (∃ v, StepsY A B t v ∧ UOcc (ofT τ₁) v) ↔
      Reach (UOcc (ofT τ₁)) t ∨ ∃ w, GT.Steps t w ∧ ∃ U, GSub U w ∧ TwinPropN.YH U ∧
        ∃ T, StepsY A B U T ∧ TArgIn (ofT τ₁) T := by
  obtain ⟨hA, hB, -⟩ := TwinLemmaB.side_data h.s₂.normal e
  exact TwinPropN.propL hA hB (TwinPP.hasY_ofT τ₁)
    (fun T g ne => by rw [← e]; exact TwinPropN.condI_sound h.s₁.ci T g ne) h.s₁.cii t

/-- **Proposition F\* from Proposition L, over TT** [kernel] (`TwinPropN.propFStar_L`). -/
theorem propFStarL_TT {τ₁ τ₂ : Term} (h : TT τ₁ τ₂) {A B : Tm} (e : ofT τ₂ = sab A B) {t : Tm}
    (hf : ∀ v, GT.Steps t v → ∀ a, ¬ GSub (.app (.c true) a) v) :
    (∃ v, StepsY A B t v ∧ UOcc (ofT τ₁) v) ↔ Reach (UOcc (ofT τ₁)) t := by
  obtain ⟨hA, hB, -⟩ := TwinLemmaB.side_data h.s₂.normal e
  exact TwinPropN.propFStar_L hA hB (TwinPP.hasY_ofT τ₁)
    (fun T g ne => by rw [← e]; exact TwinPropN.condI_sound h.s₁.ci T g ne) h.s₁.cii hf

-- ### Consistency: the P1–P4 corollaries from the TT route

/-- TT at P1 = T(S) [kernel]. -/
theorem tt_P1 : TT twin₁ twin₂ := tt_T .S TwinFamilies.nf_S

/-- TT at P2 = T(S S) [kernel]. -/
theorem tt_P2 : TT twinP2₁ twinP2₂ := tt_T (.app .S .S) (TwinFamilies.nf_SA TwinFamilies.nf_S)

/-- TT at P3 = V(S) [kernel]. -/
theorem tt_P3 : TT twinP3₁ twinP3₂ := tt_V .S TwinFamilies.nf_S

/-- TT at P4 = U(S) [kernel]. -/
theorem tt_P4 : TT twinP4₁ twinP4₂ := tt_U .S TwinFamilies.nf_S

/-- `TwinPropN.corN2_P1` re-derived from `notJoin_rs_TT` [kernel]. -/
theorem corN2_P1_TT {C₀ : GT Nat} (hC : TwinPropN.rsB C₀ = true) (h : TF C₀ twin₁ ∨ TF C₀ twin₂) :
    ¬ Joinable (fill (TwinEQ.toCtx C₀) twin₁) (fill (TwinEQ.toCtx C₀) twin₂) := notJoin_rs_TT tt_P1 hC h

/-- `TwinPropN.corN2_P2` re-derived from `notJoin_rs_TT` [kernel]. -/
theorem corN2_P2_TT {C₀ : GT Nat} (hC : TwinPropN.rsB C₀ = true) (h : TF C₀ twinP2₁ ∨ TF C₀ twinP2₂) :
    ¬ Joinable (fill (TwinEQ.toCtx C₀) twinP2₁) (fill (TwinEQ.toCtx C₀) twinP2₂) := notJoin_rs_TT tt_P2 hC h

/-- `TwinPropN.corN2_P3` re-derived from `notJoin_rs_TT` [kernel]. -/
theorem corN2_P3_TT {C₀ : GT Nat} (hC : TwinPropN.rsB C₀ = true) (h : TF C₀ twinP3₁ ∨ TF C₀ twinP3₂) :
    ¬ Joinable (fill (TwinEQ.toCtx C₀) twinP3₁) (fill (TwinEQ.toCtx C₀) twinP3₂) := notJoin_rs_TT tt_P3 hC h

/-- `TwinPropN.corN2_P4` re-derived from `notJoin_rs_TT` [kernel]. -/
theorem corN2_P4_TT {C₀ : GT Nat} (hC : TwinPropN.rsB C₀ = true) (h : TF C₀ twinP4₁ ∨ TF C₀ twinP4₂) :
    ¬ Joinable (fill (TwinEQ.toCtx C₀) twinP4₁) (fill (TwinEQ.toCtx C₀) twinP4₂) := notJoin_rs_TT tt_P4 hC h

/-- `TwinPropN.c75_rs_P1` re-derived from `c75_rs_TT` [kernel]. -/
theorem c75_rs_P1_TT {C₀ : GT Nat} (hC : TwinPropN.rsB C₀ = true) (h : TF C₀ twin₁ ∧ TF C₀ twin₂) :
    CertAut.Hacc (TwinEQ.toCtx C₀) = false ∧ H₁ C₀ twin₁ twin₂ ∧ H₁ C₀ twin₂ twin₁ := c75_rs_TT tt_P1 hC h

/-- `TwinPropN.c75_rs_P2` re-derived from `c75_rs_TT` [kernel]. -/
theorem c75_rs_P2_TT {C₀ : GT Nat} (hC : TwinPropN.rsB C₀ = true) (h : TF C₀ twinP2₁ ∧ TF C₀ twinP2₂) :
    CertAut.Hacc (TwinEQ.toCtx C₀) = false ∧ H₁ C₀ twinP2₁ twinP2₂ ∧ H₁ C₀ twinP2₂ twinP2₁ := c75_rs_TT tt_P2 hC h

/-- `TwinPropN.c75_rs_P3` re-derived from `c75_rs_TT` [kernel]. -/
theorem c75_rs_P3_TT {C₀ : GT Nat} (hC : TwinPropN.rsB C₀ = true) (h : TF C₀ twinP3₁ ∧ TF C₀ twinP3₂) :
    CertAut.Hacc (TwinEQ.toCtx C₀) = false ∧ H₁ C₀ twinP3₁ twinP3₂ ∧ H₁ C₀ twinP3₂ twinP3₁ := c75_rs_TT tt_P3 hC h

/-- `TwinPropN.c75_rs_P4` re-derived from `c75_rs_TT` [kernel]. -/
theorem c75_rs_P4_TT {C₀ : GT Nat} (hC : TwinPropN.rsB C₀ = true) (h : TF C₀ twinP4₁ ∧ TF C₀ twinP4₂) :
    CertAut.Hacc (TwinEQ.toCtx C₀) = false ∧ H₁ C₀ twinP4₁ twinP4₂ ∧ H₁ C₀ twinP4₂ twinP4₁ := c75_rs_TT tt_P4 hC h

/-- the TT bundle at P1–P4 contains the old per-pair facts [kernel]: Lemma P*'s side hypotheses at all eight sides
(the statement of `TwinPStar.pside_all`) and non-nesting at all four pairs (`TwinLemmaB.nn_P1`–`nn_P4`), both of which
were by `decide`. -/
theorem tt_P1234_facts :
    (PSide twin₁ ∧ PSide twin₂ ∧ PSide twinP2₁ ∧ PSide twinP2₂ ∧ PSide twinP3₁ ∧ PSide twinP3₂ ∧
      PSide twinP4₁ ∧ PSide twinP4₂) ∧
    (¬ GSub (ofT twin₁) (ofT twin₂) ∧ ¬ GSub (ofT twin₂) (ofT twin₁)) ∧
    (¬ GSub (ofT twinP2₁) (ofT twinP2₂) ∧ ¬ GSub (ofT twinP2₂) (ofT twinP2₁)) ∧
    (¬ GSub (ofT twinP3₁) (ofT twinP3₂) ∧ ¬ GSub (ofT twinP3₂) (ofT twinP3₁)) ∧
    (¬ GSub (ofT twinP4₁) (ofT twinP4₂) ∧ ¬ GSub (ofT twinP4₂) (ofT twinP4₁)) :=
  ⟨⟨tt_P1.s₁.pside, tt_P1.s₂.pside, tt_P2.s₁.pside, tt_P2.s₂.pside, tt_P3.s₁.pside, tt_P3.s₂.pside,
      tt_P4.s₁.pside, tt_P4.s₂.pside⟩,
    ⟨tt_P1.nn₁, tt_P1.nn₂⟩, ⟨tt_P2.nn₁, tt_P2.nn₂⟩, ⟨tt_P3.nn₁, tt_P3.nn₂⟩, ⟨tt_P4.nn₁, tt_P4.nn₂⟩⟩

-- ## 7. Controls

/-- census pair (R76 `census_pairs.jsonl`, reducible, 12 / 15 leaves): `S (S S S) (S (S (S S) S) (S S S))`. -/
def ctlII₁ : Term := app (app S (app (app S S) S)) (app (app S (app (app S (app S S)) S)) (app (app S S) S))

/-- its twin `S (S S S) (S (S S (S S S)) (S (S S S) S))`. -/
def ctlII₂ : Term :=
  app (app S (app (app S S) S)) (app (app S (app (app S S) (app (app S S) S))) (app (app S (app (app S S) S)) S))

/-- **control: a reducible census pair fails TT at (ii)** [kernel]: side 1 is `S A (f A)` with `A = S S S`, so
`S S f A ⟶ S A (f A)` is an element of `Pre*` not of the form `S X Y` (Proposition RS (b)). -/
theorem ctl_ii_not_TT : ¬ TT ctlII₁ ctlII₂ := fun h => by
  obtain ⟨hs, hf⟩ := propRS_b (ofT (app (app S S) S)) (ofT (app S (app (app S (app S S)) S)))
  have := h.s₁.cii _ hs
  rw [hf] at this
  cases this

/-- census pair (reducible, 10 / 13 leaves): `S (S (S (S S) S) (S S S)) S`. -/
def ctlI₁ : Term := app (app S (app (app S (app (app S (app S S)) S)) (app (app S S) S))) S

/-- its twin `S (S (S S (S S S)) (S (S S S) S)) S`. -/
def ctlI₂ : Term := app (app S (app (app S (app (app S S) (app (app S S) S))) (app (app S (app (app S S) S)) S))) S

/-- **control: a reducible census pair fails TT at (i)** [kernel]: side 2's child `S A₂` has 12 leaves > 10. -/
theorem ctl_i_not_TT : ¬ TT ctlI₁ ctlI₂ := fun h => by
  have := h.s₂.ci
  revert this
  decide

/-- census pair with both sides `S S b` (reducible, 10 / 13 leaves): `S S (S (S (S S) S) (S S S))`. -/
def ctlSS₁ : Term := app (app S S) (app (app S (app (app S (app S S)) S)) (app (app S S) S))

/-- its twin `S S (S (S S (S S S)) (S (S S S) S))`. -/
def ctlSS₂ : Term := app (app S S) (app (app S (app (app S S) (app (app S S) S))) (app (app S (app (app S S) S)) S))

/-- **control: an `S S b`-sided census pair fails SH's hypothesis `A ≠ S`**, hence TT [kernel]. -/
theorem ctl_ss_not_TT : ¬ TT ctlSS₁ ctlSS₂ := fun h => by
  obtain ⟨A, B, e, hA⟩ := h.s₁.shape
  injection e with e₁ _
  injection e₁ with _ e₂
  exact hA e₂.symm

/-- … although both of its sides have M value 4 [kernel] (SH's hypothesis is sufficient, not necessary). -/
theorem ctl_ss_mv : TwinPPA.mv (ofT ctlSS₁) = 4 ∧ TwinPPA.mv (ofT ctlSS₂) = 4 := by decide +kernel

/-- the 20-leaf census pair Θ(S (S (S S)), S S), smaller side `S (S (S S) (S S)) (S (S (S (S S))) (S S))`. -/
def census20₁ : Term := app (app S (app (app S (app S S)) (app S S))) (app (app S (app S (app S (app S S)))) (app S S))

/-- larger side `S (S (S S) (S (S (S (S S))) (S S))) (S (S S (S (S (S S)))) (S S))` (20 leaves). -/
def census20₂ : Term :=
  app (app S (app (app S (app S S)) (app (app S (app S (app S (app S S)))) (app S S))))
    (app (app S (app (app S S) (app S (app S (app S S))))) (app S S))

theorem census20_eq : census20₁ = Θ₁ (app S (app S (app S S))) (app S S) ∧
    census20₂ = Θ₂ (app S (app S (app S S))) (app S S) ∧ leafCount census20₂ = 20 := ⟨rfl, rfl, rfl⟩

/-- **TT at the 20-leaf census pair, from `tt_theta`** [kernel]. -/
theorem tt_census20 : TT census20₁ census20₂ :=
  tt_theta (.app .S (.app .S (.app .S .S))) (TwinFamilies.nf_SA (TwinFamilies.nf_SA (TwinFamilies.nf_SA
    TwinFamilies.nf_S))) (.app .S .S) (TwinFamilies.nf_SA TwinFamilies.nf_S)

/-- the right-spine context `S S y`. -/
def ctx20 : GT Nat := .app (.app .S .S) (.c 0)

theorem ctx20_rs : TwinPropN.rsB ctx20 = true := rfl

theorem ctx20_normal : Normal (toY ctx20) := by
  intro u h
  change GT.Step (GT.app (GT.app GT.S GT.S) (GT.c true)) u at h
  cases h with
  | appL h =>
    cases h with
    | appL h => cases h
    | appR h => cases h
  | appR h => cases h

/-- TF at `S S y` (a normal term): `τ` is neither `S S y` nor an argument in it. -/
theorem tf_ctx20 {τ : Term} (hne : ofT τ ≠ toY ctx20) (ht : TwinLemmaB.targB (ofT τ) (toY ctx20) = false) :
    TF ctx20 τ := by
  rintro ⟨w, hs, ho⟩
  have e := ctx20_normal.steps_eq hs
  subst e
  rcases ho with e | e
  · exact hne e.symm
  · rw [TwinLemmaB.targB_iff.mpr e] at ht
    cases ht

/-- **`notJoin_rs_TT` at the 20-leaf census pair on the right-spine context `S S y`** [kernel]. -/
theorem notJoin_census20 :
    ¬ Joinable (fill (TwinEQ.toCtx ctx20) census20₁) (fill (TwinEQ.toCtx ctx20) census20₂) :=
  notJoin_rs_TT tt_census20 ctx20_rs (.inl (tf_ctx20 (by decide) (by decide)))

end TwinTT
