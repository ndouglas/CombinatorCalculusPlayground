--! # Stage 498 (part 4): R50's Lemma L and Theorem C in the kernel — C43 holds on the regular class L(H) ∪ P
-- R50 (`docs/rta97-r50-recon-2026-12-12.md` §3–4) on paper; here in the kernel:
--
-- * **Lemma L** (`lemmaL`): `E(t)` for every one-`Y` term `t` over `{S, Y, Z}` — every application of `t` to pure
--   arguments whose H state is live reduces (Y inert) to a structurally exposed term (`sx`). Structural induction:
--   `Y` (live only bare), `t' x` (definitional), `a t'` (`profileE`: the 378 checked obligations of `C43PData.lean`
--   with the coverage check and (T2)). `lemmaL_live`: live one-`Y` terms are exposed.
-- * **Transfer** (`transfer`): an exposed argument of a pure head `a` stays exposed when `H(a) ≠ 10` (Q_r: `a` is or
--   reduces to `S`, `S S`, `S (S S)`, `S u` or `S S u`) or when `a` is constant-free in BEKW state 34 (the `na`
--   token, SpineBottom's Lemma N).
-- * **Stratum P** (`inPT`, `inP`, `inPM`): descend the hole path from the root while the node is not live, through
--   left applications `a □` with `H(a) ≠ 10` or BEKW(`a`) = 34; P holds if a live node is reached. **Theorem C**
--   (`theoremC`): one-`Y` terms in P are exposed. Multi-hole (`inPM`, R50 §4.3): some hole `o`, with the other holes
--   as `Z`, is in P (BEKW-34 factors must be constant-free, i.e. `P_Z`); the exposure lifts by labels.
-- * **Separation**: an exposed context separates ANY two distinct normal K-free fillers (`not_joinable_of_exp`,
--   `not_joinable_of_inPM`, via `sx_addr` and SpineBottom's `not_joinable_of_extract`); in particular the twins of
--   P1–P4. With C45: **`joinable_iff_Hacc_on`** — on `Hacc C = true ∨ inPM C = true`, the twin fillings join iff H
--   accepts `C`, i.e. C43 holds on the regular class L(H) ∪ P; per class `P1.joinable_iff_Hacc_on` … `P4`.
-- * No hypothesis "H rejects C" is needed: P-contexts are rejected automatically (`inPM_rejected`), since exposure
--   separates and acceptance joins.
import CombinatorCalculusPlayground.Universality.C43PData

namespace C43P

open C45 (Tm Y Z Pure hasY countY h srun SS pure_app h_mem_S0 S0 run PAIRS Sym lit keepAt)
open CertAut (hd)

-- ## Lemma L

theorem eargs_lit : ∀ {ys : List Tm}, (∀ y ∈ ys, Pure y) → EArgs ((ys.map h).map (fun x => lit x 0)) ys
  | [], _ => trivial
  | y :: _, hy => ⟨instE_lit (hy y (.head _)) rfl, eargs_lit (fun z hz => hy z (List.mem_cons_of_mem _ hz))⟩

theorem root_validE {q s r : Nat} {w : List Nat} (ho : hasE eobl q s r w = true) : ValidE (eroot q s r w) := by
  simp only [hasE, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ho
  obtain ⟨o, hmem, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩ := ho
  have hc := eobl_chk
  simp only [checkE, List.all_eq_true] at hc
  exact runChkE_sound (hc o hmem) _ (List.mem_singleton_self _)

/-- **R50's Profile lemma for Lemma L** [kernel]: `E(t') ⇒ E(a t')` for a pure head `a`. -/
theorem profileE {a t : Tm} (pa : Pure a) (hE : E t) (hp : (h t, srun t) ∈ PAIRS) : E (.app a t) := by
  intro xs pxs hl
  have hr := h_mem_S0 pa
  have inst : ∀ ys : List Tm, (∀ y ∈ ys, Pure y) → hasE eobl (h t) (srun t) (h a) (ys.map h) = true →
      Exp (C45.apps (.app a t) ys) := by
    intro ys pys ho
    exact root_validE ho _ (instE_apps_mk (xe := a) (xs := t :: ys) (instE_lit pa rfl) ⟨⟨hE, rfl, rfl⟩, eargs_lit pys⟩)
  have hc := eobl_covers
  simp only [coversE, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  have hcov := hc _ hp _ hr
  have ht := t2Check_eq
  simp only [t2Check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
  match xs, pxs with
  | [], _ =>
    rcases hcov.1 with hn | ho
    · simp only [List.map_nil, run, h] at hl; rw [hn] at hl; cases hl
    · exact inst [] (by simp) ho
  | [x], px =>
    have hx := px x (.head _)
    rcases hcov.2 _ (h_mem_S0 hx) with hn | ho
    · simp only [List.map_cons, List.map_nil, run, h] at hl; rw [hn] at hl; cases hl
    · exact inst [x] px ho
  | x :: y :: rest, px =>
    have hx := px x (.head _)
    have hy := px y (List.mem_cons_of_mem _ (.head _))
    have prest : ∀ z ∈ rest, Pure z := fun z hz => px z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
    have h4 := ht.1 _ hp _ hr _ (h_mem_S0 hx) _ (h_mem_S0 hy)
    simp only [List.map_cons, run, h] at hl
    rw [absorb h4 prest] at hl
    rcases h4 with e | e <;> rw [e] at hl <;> cases hl

theorem countY_zero {t : Tm} (ht : Pure t) : countY t = 0 := by
  induction t with
  | S => rfl
  | c b => cases b <;> simp_all [C45.Pure, hasY, countY]
  | app f x ihf ihx =>
    have ⟨pf, px⟩ := pure_app.mp ht
    simp only [countY, ihf pf, ihx px]

/-- **Lemma L** [kernel] (R50 §3): `E(t)` for every one-`Y` term over `{S, Y, Z}`. -/
theorem lemmaL : ∀ t : Tm, countY t = 1 → E t
  | .S, h1 => by cases h1
  | .c b, h1 => by
    cases b with
    | false => cases h1
    | true =>
      intro xs pxs hl
      match xs, pxs with
      | [], _ => exact ⟨Y, .refl _, rfl⟩
      | x :: rest, px =>
        have ht := t2Check_eq
        simp only [t2Check, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
        have h4 := (ht.2 _ (h_mem_S0 (px x (.head _)))).2
        simp only [List.map_cons, run, h, if_true] at hl
        rw [absorb h4 (fun z hz => px z (List.mem_cons_of_mem _ hz))] at hl
        rcases h4 with e | e <;> rw [e] at hl <;> cases hl
  | .app f x, h1 => by
    simp only [countY] at h1
    by_cases hf : countY f = 1
    · have hx : countY x = 0 := by omega
      have px := C45.pure_of_countY hx
      have ef := lemmaL f hf
      intro xs pxs hl
      exact ef (x :: xs) (fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact px
        · exact pxs y hy) hl
    · have hf0 : countY f = 0 := by omega
      have hx : countY x = 1 := by omega
      exact profileE (C45.pure_of_countY hf0) (lemmaL x hx) (C45.P_of_one x hx).2

/-- **Live one-`Y` terms are exposed** [kernel]. -/
theorem lemmaL_live {t : Tm} (h1 : countY t = 1) (hl : live (h t) = true) : Exp t := by
  have := lemmaL t h1 [] (by simp) hl
  simpa using this

-- ## Transfer and Theorem C

/-- **The Transfer lemma** [kernel] (R50 §4.1). -/
theorem transfer {a A : Tm} (pa : Pure a) (hA : Exp A)
    (ha : h a ≠ 10 ∨ (noC a = true ∧ HnfAut.st (toTerm a) = 34)) : Exp (.app a A) := by
  obtain ⟨D, hs, hD⟩ := hA
  have base : ∀ a' : Tm, (a' = .S ∨ (∃ u, a' = .app .S u) ∨ (noC a' = true ∧ HnfAut.st (toTerm a') = 34)) →
      Exp (.app a' A) := fun a' ha' => ⟨.app a' D, hs.congR, sx_app_of_head ha' hD⟩
  have viaSS : ∀ u : Tm, Exp (.app (.app SS u) A) := fun u =>
    ⟨.app (.app .S D) (.app u A), .tail (.S_red _ _ _) (hs.congR.congL), by simp only [sx, hD, Bool.true_or]⟩
  rcases ha with ha | ha
  · have hm := h_mem_S0 pa
    simp only [S0, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e | e | e | e | e | e | e
    · exact base a (Or.inl (C45.q0 pa e))
    · exact base a (Or.inr (Or.inl ⟨.S, C45.q2 pa e⟩))
    · exact base a (Or.inr (Or.inl ⟨_, C45.q5 pa e⟩))
    · obtain ⟨u, hsu, _⟩ := (C45.q67 a pa).1 e
      exact Exp.of_steps hsu.congL (viaSS u)
    · obtain ⟨u, hsu, _⟩ := (C45.q67 a pa).2 e
      exact Exp.of_steps hsu.congL (viaSS u)
    · rcases C45.q8 pa e with ⟨u, rfl, _⟩ | ⟨u, rfl, _⟩
      · exact base _ (Or.inr (Or.inl ⟨u, rfl⟩))
      · exact viaSS u
    · obtain ⟨u, rfl, _⟩ := C45.q9 pa e
      exact base _ (Or.inr (Or.inl ⟨u, rfl⟩))
    · exact absurd e ha
  · exact base a (Or.inr (Or.inr ha))

/-- **Stratum P** on one-`Y` terms (R50 §4.2): from the root, while the node is not live, the hole sits in the
argument of a pure head `a` with `H(a) ≠ 10` or `a` constant-free in BEKW state 34; a live node is reached. -/
def inPT : Tm → Bool
  | .app a X => live (h (.app a X)) ||
      (!hasY a && (h a != 10 || (noC a && HnfAut.st (toTerm a) == 34)) && inPT X)
  | t => live (h t)

/-- **Theorem C** [kernel] (R50 §4.2): a one-`Y` term in P is exposed. -/
theorem theoremC : ∀ t : Tm, countY t = 1 → inPT t = true → Exp t
  | .S, h1, _ => by cases h1
  | .c b, h1, hP => lemmaL_live h1 (by simpa [inPT] using hP)
  | .app a X, h1, hP => by
    by_cases hl : live (h (.app a X)) = true
    · exact lemmaL_live h1 hl
    · simp only [inPT, hl, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne,
        ne_eq, beq_iff_eq] at hP
      obtain ⟨⟨ha, hc⟩, hX⟩ := hP
      have pa : Pure a := ha
      have hX1 : countY X = 1 := by simp only [countY, countY_zero pa] at h1; omega
      exact transfer pa (theoremC X hX1 hX) hc

-- ## Marked contexts

/-- **Stratum P for one-hole contexts** (decidable, regular: a product of H and BEKW along the hole path). -/
def inP (C : Ctx) : Bool := inPT (C45.emb C)

/-- **Stratum P for contexts with any number of holes** (R50 §4.3, `P_Z`): some hole `o`, the others read as the
inert constant `Z`, is in P. -/
def inPM (C : Ctx) : Bool :=
  (List.range (CertAut.holes C)).any fun o => inPT ((C45.labC C 0).map (keepAt o))

theorem zC_emb : ∀ {C : Ctx}, CertAut.holes C = 0 → C45.zC C = C45.emb C
  | .hole, h0 => by simp [CertAut.holes] at h0
  | .S, _ => rfl
  | .app f x, h0 => by
    simp only [CertAut.holes, Nat.add_eq_zero_iff] at h0
    simp only [C45.zC, C45.emb, zC_emb h0.1, zC_emb h0.2]

/-- for one hole, keeping hole 0 is the plain embedding. -/
theorem labC_keep0 : ∀ {C : Ctx} {o : Nat}, CertAut.holes C = 1 → (C45.labC C o).map (keepAt o) = C45.emb C
  | .hole, o, _ => by simp [C45.labC, C45.GT.map, keepAt, C45.emb]
  | .S, _, h1 => by simp [CertAut.holes] at h1
  | .app f x, o, h1 => by
    simp only [CertAut.holes] at h1
    simp only [C45.labC, C45.GT.map, C45.emb]
    by_cases hf : CertAut.holes f = 1
    · have hx : CertAut.holes x = 0 := by omega
      rw [labC_keep0 hf, C45.labC_lt x _ o (by omega), zC_emb hx]
    · have hf0 : CertAut.holes f = 0 := by omega
      have hx : CertAut.holes x = 1 := by omega
      rw [C45.labC_ge f o o (by omega), zC_emb hf0, hf0, Nat.add_zero, labC_keep0 hx]

/-- one-hole P is a case of multi-hole P. -/
theorem inPM_of_inP {C : Ctx} (h1 : CertAut.holes C = 1) (hP : inP C = true) : inPM C = true := by
  simp only [inPM, List.any_eq_true, List.mem_range]
  exact ⟨0, by omega, by rw [labC_keep0 h1]; exact hP⟩

/-- An exposed context separates any two distinct normal K-free fillers [kernel]. -/
theorem not_joinable_of_exp {τ₁ τ₂ : Term} (hk₁ : KFree τ₁) (hk₂ : KFree τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hne : τ₁ ≠ τ₂) {C : Ctx} (hE : Exp (C45.emb C)) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) := by
  obtain ⟨D, hs, hD⟩ := hE
  obtain ⟨A, hA⟩ := sx_addr hD
  have s₁ := fillG_steps (τ := τ₁) hs
  have s₂ := fillG_steps (τ := τ₂) hs
  rw [fillG_emb] at s₁ s₂
  exact SpineBottom.not_joinable_of_extract (SpineBottom.kfree_fill hk₁ C) (SpineBottom.kfree_fill hk₂ C) s₁ s₂
    (hA τ₁) (hA τ₂) hn₁ hn₂ hne

/-- **Theorem C, one hole** [kernel]: a one-hole context in P is exposed. -/
theorem exp_of_inP {C : Ctx} (h1 : CertAut.holes C = 1) (hP : inP C = true) : Exp (C45.emb C) :=
  theoremC _ (by rw [C45.countY_emb, h1]) hP

theorem not_joinable_of_inP {τ₁ τ₂ : Term} (hk₁ : KFree τ₁) (hk₂ : KFree τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hne : τ₁ ≠ τ₂) {C : Ctx} (h1 : CertAut.holes C = 1) (hP : inP C = true) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) :=
  not_joinable_of_exp hk₁ hk₂ hn₁ hn₂ hne (exp_of_inP h1 hP)

/-- **Theorem C, any number of holes** [kernel] (R50 §4.3): if some hole, the others as `Z`, is in P, the context
separates any two distinct normal K-free fillers (the Z-split exposure lifts by labels). -/
theorem not_joinable_of_inPM {τ₁ τ₂ : Term} (hk₁ : KFree τ₁) (hk₂ : KFree τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hne : τ₁ ≠ τ₂) {C : Ctx} (hP : inPM C = true) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) := by
  simp only [inPM, List.any_eq_true, List.mem_range] at hP
  obtain ⟨o, ho, hPo⟩ := hP
  have h1 := (C45.labC_in C 0 o (Nat.zero_le _) (by omega)).1
  obtain ⟨D, hs, hD⟩ := theoremC _ h1 hPo
  obtain ⟨L', hL', hmap⟩ := C45.GT.Steps.lift hs
  rw [← hmap, sx_map] at hD
  obtain ⟨A, hA⟩ := sx_addr hD
  have hfill : ∀ τ, fillG τ (C45.labC C 0) = fill C τ := by
    intro τ
    rw [← fillG_map Option.isSome, C45.labC_erase, fillG_emb]
  have s₁ := fillG_steps (τ := τ₁) hL'
  have s₂ := fillG_steps (τ := τ₂) hL'
  rw [hfill] at s₁ s₂
  exact SpineBottom.not_joinable_of_extract (SpineBottom.kfree_fill hk₁ C) (SpineBottom.kfree_fill hk₂ C) s₁ s₂
    (hA τ₁) (hA τ₂) hn₁ hn₂ hne

/-- the hypotheses on a twin pair used below. -/
structure TwinPair (τ₁ τ₂ : Term) : Prop where
  k₁ : KFree τ₁
  k₂ : KFree τ₂
  n₁ : NormalForm τ₁
  n₂ : NormalForm τ₂
  ne : τ₁ ≠ τ₂
  app : ∀ v, Joinable (Term.app τ₁ v) (Term.app τ₂ v)

/-- P-contexts are H-rejected [kernel] (exposure separates, acceptance joins). -/
theorem inPM_rejected {τ₁ τ₂ : Term} (tp : TwinPair τ₁ τ₂) {C : Ctx} (hP : inPM C = true) :
    CertAut.Hacc C = false := by
  cases hH : CertAut.Hacc C with
  | false => rfl
  | true => exact absurd (C45.joinable_of_Hacc tp.app hH) (not_joinable_of_inPM tp.k₁ tp.k₂ tp.n₁ tp.n₂ tp.ne hP)

theorem inP_rejected {τ₁ τ₂ : Term} (tp : TwinPair τ₁ τ₂) {C : Ctx} (h1 : CertAut.holes C = 1)
    (hP : inP C = true) : CertAut.Hacc C = false := by
  cases hH : CertAut.Hacc C with
  | false => rfl
  | true => exact absurd (C45.joinable_of_Hacc tp.app hH) (not_joinable_of_inP tp.k₁ tp.k₂ tp.n₁ tp.n₂ tp.ne h1 hP)

/-- **C43 on L(H) ∪ P** [kernel]: on contexts that H accepts or that are in P (any number of holes), the twin
fillings join iff H accepts. -/
theorem joinable_iff_Hacc_on {τ₁ τ₂ : Term} (tp : TwinPair τ₁ τ₂) {C : Ctx}
    (hC : CertAut.Hacc C = true ∨ inPM C = true) : Joinable (fill C τ₁) (fill C τ₂) ↔ CertAut.Hacc C = true := by
  rcases hC with hH | hP
  · exact ⟨fun _ => hH, fun _ => C45.joinable_of_Hacc tp.app hH⟩
  · have hn := not_joinable_of_inPM tp.k₁ tp.k₂ tp.n₁ tp.n₂ tp.ne hP
    exact ⟨fun hj => absurd hj hn, fun hH => absurd (C45.joinable_of_Hacc tp.app hH) hn⟩

/-- the one-hole form with `inP`. -/
theorem joinable_iff_Hacc_on₁ {τ₁ τ₂ : Term} (tp : TwinPair τ₁ τ₂) {C : Ctx} (h1 : CertAut.holes C = 1)
    (hC : CertAut.Hacc C = true ∨ inP C = true) : Joinable (fill C τ₁) (fill C τ₂) ↔ CertAut.Hacc C = true := by
  rcases hC with hH | hP
  · exact ⟨fun _ => hH, fun _ => C45.joinable_of_Hacc tp.app hH⟩
  · have hn := not_joinable_of_inP tp.k₁ tp.k₂ tp.n₁ tp.n₂ tp.ne h1 hP
    exact ⟨fun hj => absurd hj hn, fun hH => absurd (C45.joinable_of_Hacc tp.app hH) hn⟩

-- ## The four twin classes

theorem tp_P1 : TwinPair twin₁ twin₂ :=
  ⟨SpineBottom.kf_twin₁, SpineBottom.kf_twin₂, twin₁_nf, twin₂_nf, twin_ne_term, twin_app_joinable⟩
theorem tp_P2 : TwinPair twinP2₁ twinP2₂ :=
  ⟨SpineBottom.kf_twinP2₁, SpineBottom.kf_twinP2₂, stepOnce_none_normal rfl, stepOnce_none_normal rfl,
    SpineBottom.ne_P2, twinP2_app_joinable⟩
theorem tp_P3 : TwinPair twinP3₁ twinP3₂ :=
  ⟨SpineBottom.kf_twinP3₁, SpineBottom.kf_twinP3₂, stepOnce_none_normal rfl, stepOnce_none_normal rfl,
    SpineBottom.ne_P3, twinP3_app_joinable⟩
theorem tp_P4 : TwinPair twinP4₁ twinP4₂ :=
  ⟨SpineBottom.kf_twinP4₁, SpineBottom.kf_twinP4₂, stepOnce_none_normal rfl, stepOnce_none_normal rfl,
    SpineBottom.ne_P4, twinP4_app_joinable⟩

/-- **P-contexts are H-rejected**, unconditionally [kernel] (via the P1 twins). -/
theorem inPM_rejected' {C : Ctx} (hP : inPM C = true) : CertAut.Hacc C = false := inPM_rejected tp_P1 hP

/-- **C43 on P, P1** [kernel] (the brief's form; the rejection hypothesis is implied, `inP_rejected`). -/
theorem P1.c43_on_P {C : Ctx} (h1 : CertAut.holes C = 1) (hP : inP C = true) (_hrej : CertAut.Hacc C = false) :
    ¬ Joinable (fill C twin₁) (fill C twin₂) :=
  not_joinable_of_inP tp_P1.k₁ tp_P1.k₂ tp_P1.n₁ tp_P1.n₂ tp_P1.ne h1 hP
theorem P2.c43_on_P {C : Ctx} (h1 : CertAut.holes C = 1) (hP : inP C = true) (_hrej : CertAut.Hacc C = false) :
    ¬ Joinable (fill C twinP2₁) (fill C twinP2₂) :=
  not_joinable_of_inP tp_P2.k₁ tp_P2.k₂ tp_P2.n₁ tp_P2.n₂ tp_P2.ne h1 hP
theorem P3.c43_on_P {C : Ctx} (h1 : CertAut.holes C = 1) (hP : inP C = true) (_hrej : CertAut.Hacc C = false) :
    ¬ Joinable (fill C twinP3₁) (fill C twinP3₂) :=
  not_joinable_of_inP tp_P3.k₁ tp_P3.k₂ tp_P3.n₁ tp_P3.n₂ tp_P3.ne h1 hP
theorem P4.c43_on_P {C : Ctx} (h1 : CertAut.holes C = 1) (hP : inP C = true) (_hrej : CertAut.Hacc C = false) :
    ¬ Joinable (fill C twinP4₁) (fill C twinP4₂) :=
  not_joinable_of_inP tp_P4.k₁ tp_P4.k₂ tp_P4.n₁ tp_P4.n₂ tp_P4.ne h1 hP

/-- **C43 on L(H) ∪ P, P1–P4** [kernel], any number of holes. -/
theorem P1.joinable_iff_Hacc_on {C : Ctx} (hC : CertAut.Hacc C = true ∨ inPM C = true) :
    Joinable (fill C twin₁) (fill C twin₂) ↔ CertAut.Hacc C = true := C43P.joinable_iff_Hacc_on tp_P1 hC
theorem P2.joinable_iff_Hacc_on {C : Ctx} (hC : CertAut.Hacc C = true ∨ inPM C = true) :
    Joinable (fill C twinP2₁) (fill C twinP2₂) ↔ CertAut.Hacc C = true := C43P.joinable_iff_Hacc_on tp_P2 hC
theorem P3.joinable_iff_Hacc_on {C : Ctx} (hC : CertAut.Hacc C = true ∨ inPM C = true) :
    Joinable (fill C twinP3₁) (fill C twinP3₂) ↔ CertAut.Hacc C = true := C43P.joinable_iff_Hacc_on tp_P3 hC
theorem P4.joinable_iff_Hacc_on {C : Ctx} (hC : CertAut.Hacc C = true ∨ inPM C = true) :
    Joinable (fill C twinP4₁) (fill C twinP4₂) ↔ CertAut.Hacc C = true := C43P.joinable_iff_Hacc_on tp_P4 hC

end C43P
