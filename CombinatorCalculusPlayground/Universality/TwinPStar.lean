--! # Stage 537: Lemma P* and Theorem A* in the kernel; the C74 counterexample; one-sided certificates
-- R72 §1.2–§1.4 (`docs/rta97-r72-recon-2026-12-16.md`, [paper, R72, reviewed once]) in the kernel.
--
-- * **Unapplied occurrences** (`ArgIn`, `ArgOcc`): `τ` occurs **unapplied** in `u` if `u = τ` or `τ` is the argument
--   (right child) of an application node of `u` (R72 §1.1). `argOccB` is a Boolean form (`argOccB_iff`).
-- * **Lemma P\*** (`lemmaPStar`): for an H-rejected context (`CertAut.Hacc (toCtx C₀) = false`) and a K-free normal `τ`
--   with `mv τ = 4`, every reduct of `fill (toCtx C₀) τ` contains `τ` unapplied. Route per R72: `TwinPP.lemmaL` on the
--   40-state automaton `δM = toTrans 40 (fun a b => [M.d a b])` — `Closed` from `M_check` (`closed_δM`), `YRule` from
--   `M_row1_row4` and "a pure term runs into its `mv`" (`runs_mv`, `yRule_δM`) —, the induction "every `y` applied ⇒
--   same M value" (`mv_sub_applied`), and `TwinPPA.macc_of_pure`. Instances at the eight P1–P4 sides
--   (`lemmaPStar_sides`, via `TwinPPA.mv_sides`). Control: on the H-accepted context `y S S` the conclusion fails
--   (`ctl_Haccepted`).
-- * **Theorem A\*** (`theoremAStar`, `theoremAStar₂`): H₁ (no reduct of `fill C τ²` contains `τ¹` unapplied) + `C`
--   H-rejected + `τ¹` K-free, normal, `mv τ¹ = 4` ⇒ the two fillings are not joinable. Symmetrically with H₂. No pair
--   table, no Lemma J, no non-nesting, no distinctness, nothing about `τ²`.
-- * **C74 counterexample** (`c74`, `c74_not_argFree`, `c74_argFreeOK`, `c74_argFreeT`, `c74_rejected`): for
--   `C₀ = S (S (S τ¹) (S τ²)) y` and **any** automaton with (M), (A₁) and (A₂) both fail (semantically and as the
--   Boolean checks of `TwinPPA`); the context is H-rejected whenever both sides have M value 4 (all P1–P4 pairs).
-- * **One-sided certificate** (`oneOK`, `h1_of_oneOK`, `not_joinable_of_oneOK`, `…₂`): a table automaton (the
--   `TwinPPA` table format) closed under S-steps, accepting the **pure** term `fill C τ²` (read as `sub τ² (toY C₀)`)
--   at `root`, with no run state of `τ¹` in argument position and `root` not a run state of `τ¹` ⇒ H₁ ⇒ (Theorem A*)
--   not joinable. No y-rule, no pair table, no M-labelling. Control: on a C74 context every one-sided check for either
--   side fails (`c74_oneOK_false`).
import CombinatorCalculusPlayground.Universality.TwinPPA

open Term

namespace TwinPStar

open C45 (GT Tm)
open TwinInv (Trans Runs Closed)
open TwinObstr (YRule toY)
open TwinPP (ofT sub hasY)
open TwinPPA (mv toTrans mem_toTrans tlit runsT)

-- ## 1. Unapplied occurrences

/-- `X` occurs as the argument (right child) of an application node of `t`. -/
inductive ArgIn (X : Term) : Term → Prop
  | here (f : Term) : ArgIn X (.app f X)
  | left {f x : Term} : ArgIn X f → ArgIn X (.app f x)
  | right {f x : Term} : ArgIn X x → ArgIn X (.app f x)

/-- **`τ` occurs unapplied in `u`** (R72 §1.1): `u` is `τ`, or `τ` is the argument of an application node of `u`. -/
def ArgOcc (τ u : Term) : Prop := u = τ ∨ ArgIn τ u

/-- `ArgIn` on `Tm`. -/
inductive TArgIn (X : Tm) : Tm → Prop
  | here (f : Tm) : TArgIn X (.app f X)
  | left {f x : Tm} : TArgIn X f → TArgIn X (.app f x)
  | right {f x : Tm} : TArgIn X x → TArgIn X (.app f x)

/-- the Boolean form of `ArgIn`. -/
def argInB (X : Term) : Term → Bool
  | .S => false
  | .K => false
  | .app f x => (x == X) || argInB X f || argInB X x

def argOccB (τ u : Term) : Bool := (u == τ) || argInB τ u

theorem argInB_iff {X : Term} : ∀ {t : Term}, argInB X t = true ↔ ArgIn X t
  | .S => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .K => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | .app f x => by
    simp only [argInB, Bool.or_eq_true, beq_iff_eq, argInB_iff]
    constructor
    · rintro ((rfl | h) | h)
      · exact .here f
      · exact .left h
      · exact .right h
    · intro h
      cases h with
      | here => exact .inl (.inl rfl)
      | left h => exact .inl (.inr h)
      | right h => exact .inr h

theorem argOccB_iff {τ u : Term} : argOccB τ u = true ↔ ArgOcc τ u := by
  simp only [argOccB, Bool.or_eq_true, beq_iff_eq, argInB_iff, ArgOcc]

theorem argIn_of_ofT {X : Term} : ∀ {t : Term}, TArgIn (ofT X) (ofT t) → ArgIn X t
  | .S, h => by cases h
  | .K, h => by cases h
  | .app f x, h => by
    have h' : TArgIn (ofT X) (.app (ofT f) (ofT x)) := h
    generalize eF : ofT f = F at h'
    generalize eA : ofT x = A at h'
    cases h' with
    | here => exact TwinPP.ofT_inj eA ▸ .here f
    | left h => subst eF; exact .left (argIn_of_ofT h)
    | right h => subst eA; exact .right (argIn_of_ofT h)

/-- `v` has a `y` in argument position (Boolean). -/
def yArgB : Tm → Bool
  | .S => false
  | .c _ => false
  | .app f (.c true) => true || yArgB f
  | .app f x => yArgB f || yArgB x

theorem yArg_of_yArgB : ∀ {v : Tm}, yArgB v = true → TArgIn (.c true) v
  | .S, h => by cases h
  | .c _, h => by cases h
  | .app f (.c true), _ => .here f
  | .app f .S, h => by
    have h' : (yArgB f || yArgB .S) = true := h
    simp only [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact .left (yArg_of_yArgB h')
    · cases h'
  | .app f (.c false), h => by
    have h' : (yArgB f || yArgB (.c false)) = true := h
    simp only [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact .left (yArg_of_yArgB h')
    · cases h'
  | .app f (.app a b), h => by
    have h' : (yArgB f || yArgB (.app a b)) = true := h
    simp only [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact .left (yArg_of_yArgB h')
    · exact .right (yArg_of_yArgB h')

theorem yArgB_of_yArg : ∀ {v : Tm}, TArgIn (.c true) v → yArgB v = true
  | .S, h => by cases h
  | .c _, h => by cases h
  | .app f (.c true), _ => rfl
  | .app f .S, h => by
    cases h with
    | left h => show (yArgB f || yArgB .S) = true; rw [yArgB_of_yArg h]; rfl
    | right h => cases h
  | .app f (.c false), h => by
    cases h with
    | left h => show (yArgB f || yArgB (.c false)) = true; rw [yArgB_of_yArg h]; rfl
    | right h => cases h
  | .app f (.app a b), h => by
    cases h with
    | left h => show (yArgB f || yArgB (.app a b)) = true; rw [yArgB_of_yArg h]; rfl
    | right h => show (yArgB f || yArgB (.app a b)) = true; rw [yArgB_of_yArg h, Bool.or_true]

/-- an argument `y` of `v` becomes an argument `X` of `v[y := X]`. -/
theorem targIn_sub {X : Tm} : ∀ {v : Tm}, TArgIn (.c true) v → TArgIn X (sub X v)
  | .S, h => by cases h
  | .c _, h => by cases h
  | .app f a, h => by
    show TArgIn X (.app (sub X f) (sub X a))
    cases h with
    | here => exact .here _
    | left h => exact .left (targIn_sub h)
    | right h => exact .right (targIn_sub h)

/-- a run of `t` sees every argument occurrence of `X`: some run state of `X` is the argument of a transition. -/
theorem arg_state_of_runs {δ : Trans} {X : Tm} : ∀ {t : Tm} {q : Nat}, Runs δ t q → TArgIn X t →
    ∃ a p q', Runs δ X p ∧ (a, p, q') ∈ δ
  | .S, _, _, h => by cases h
  | .c _, _, _, h => by cases h
  | .app f x, q, hr, h => by
    cases hr with
    | app hf hx e =>
      cases h with
      | here => exact ⟨_, _, _, hx, e⟩
      | left h => exact arg_state_of_runs hf h
      | right h => exact arg_state_of_runs hx h

-- ## 2. The automaton δM and the M value

/-- the 40-state automaton of M: `app(a, b) ↦ M(a, b)`. -/
def δM : Trans := toTrans 40 (fun a b => [CertAut.M.d a b])

theorem mv_lt : ∀ t : Tm, mv t < 40
  | .S => by decide
  | .c b => by cases b <;> decide
  | .app f x => SAlg.d_lt CertAut.M_check (mv_lt f) (mv_lt x)

theorem mem_δM {a b q : Nat} : (a, b, q) ∈ δM ↔ a < 40 ∧ b < 40 ∧ q = CertAut.M.d a b := by
  simp only [δM, mem_toTrans, List.mem_singleton]

/-- `t` has no junk constant `c false` (every `ofT` of a K-free term, every `toY`). -/
def noJ : Tm → Bool
  | .S => true
  | .c b => b
  | .app f x => noJ f && noJ x

theorem noJ_ofT : ∀ {t : Term}, KFree t → noJ (ofT t) = true
  | .S, _ => rfl
  | .K, h => by cases h
  | .app f x, h => by
    cases h with
    | app hf hx =>
      show (noJ (ofT f) && noJ (ofT x)) = true
      rw [noJ_ofT hf, noJ_ofT hx]; rfl

theorem noJ_toY : ∀ C₀ : GT Nat, noJ (toY C₀) = true
  | .S => rfl
  | .c _ => rfl
  | .app f x => by
    show (noJ (toY f) && noJ (toY x)) = true
    rw [noJ_toY f, noJ_toY x]; rfl

/-- **a term without junk runs in δM into its M value** [kernel] (R72 review n-c, the routine lemma). -/
theorem runs_mv : ∀ {t : Tm}, noJ t = true → Runs δM t (mv t)
  | .S, _ => .S
  | .c true, _ => .y
  | .c false, h => by cases h
  | .app f x, h => by
    have h' : (noJ f && noJ x) = true := h
    simp only [Bool.and_eq_true] at h'
    exact .app (runs_mv h'.1) (runs_mv h'.2) (mem_δM.mpr ⟨mv_lt f, mv_lt x, rfl⟩)

/-- δM is M-labelled by the identity, so a run of `t` into `q` has `q = mv t`. -/
theorem mlabel_δM : TwinPPA.MLabel δM id :=
  ⟨rfl, rfl, fun e => (mem_δM.mp e).2.2⟩

/-- **δM is closed under S-steps** [kernel] (`M_check`: the S-algebra law). -/
theorem closed_δM : Closed δM := by
  intro qa qb qc r₁ r₂ q t₁ t₂ t₃
  obtain ⟨-, ha, rfl⟩ := mem_δM.mp t₁
  obtain ⟨-, hb, rfl⟩ := mem_δM.mp t₂
  obtain ⟨-, hc, rfl⟩ := mem_δM.mp t₃
  refine ⟨CertAut.M.d qa qc, CertAut.M.d qb qc, mem_δM.mpr ⟨ha, hc, rfl⟩, mem_δM.mpr ⟨hb, hc, rfl⟩,
    mem_δM.mpr ⟨SAlg.d_lt CertAut.M_check ha hc, SAlg.d_lt CertAut.M_check hb hc, ?_⟩⟩
  exact SAlg.model CertAut.M_check ha hb hc

theorem row14 {m : Nat} (hm : m < 40) : CertAut.M.d 1 m = CertAut.M.d 4 m := by
  have h := TwinPPA.M_row1_row4
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h m hm

/-- **the y-rule for a side of M value 4** [kernel]: row 1 of M equals row 4 (`M_row1_row4`). -/
theorem yRule_δM {X : Tm} (hj : noJ X = true) (h4 : mv X = 4) : YRule δM X := by
  intro qa q e
  obtain ⟨-, ha, rfl⟩ := mem_δM.mp e
  refine ⟨4, h4 ▸ runs_mv hj, mem_δM.mpr ⟨by decide, ha, row14 ha⟩⟩

/-- **every `y` applied ⇒ the same M value** [kernel] (R72 §1.2): if `v` is not `y` and has no `y` in argument
position, replacing every `y` by a side of M value 4 keeps the M value (each `y a` becomes `X a`, row 1 = row 4). -/
theorem mv_sub_applied {X : Tm} (h4 : mv X = 4) : ∀ {v : Tm}, v ≠ .c true → ¬ TArgIn (.c true) v →
    mv (sub X v) = mv v
  | .S, _, _ => rfl
  | .c true, hv, _ => absurd rfl hv
  | .c false, _, _ => rfl
  | .app f a, _, hn => by
    have ha : a ≠ .c true := fun e => hn (e ▸ .here f)
    have ea := mv_sub_applied h4 ha fun h => hn (.right h)
    show CertAut.M.d (mv (sub X f)) (mv (sub X a)) = CertAut.M.d (mv f) (mv a)
    rw [ea]
    by_cases hf : f = .c true
    · subst hf
      show CertAut.M.d (mv X) (mv a) = CertAut.M.d 1 (mv a)
      rw [h4, row14 (mv_lt a)]
    · rw [mv_sub_applied h4 hf fun h => hn (.left h)]

-- ## 3. Lemma P*

/-- **Lemma P\*** [kernel] (R72 §1.2, persistence): `C` H-rejected, `τ` K-free, normal, with M value 4. Then every
reduct of `C[τ]` contains `τ` unapplied — an H-rejected filling never consumes its twin side. -/
theorem lemmaPStar {C₀ : GT Nat} {τ : Term} (hk : KFree τ) (hn : NormalForm τ) (h4 : mv (ofT τ) = 4)
    (hH : CertAut.Hacc (TwinEQ.toCtx C₀) = false) {u : Term} (hs : fill (TwinEQ.toCtx C₀) τ ⟶* u) :
    ArgOcc τ u := by
  obtain ⟨v, hv, e⟩ := TwinPP.lemmaL hk hn closed_δM (runs_mv (noJ_toY C₀)) (yRule_δM (noJ_ofT hk) h4) hs
  have ev : mv v = mv (toY C₀) := TwinPPA.mv_of_runs mlabel_δM hv
  by_cases hy : v = .c true
  · subst hy
    exact .inl (TwinPP.ofT_inj e).symm
  cases hb : yArgB v
  rotate_left
  · exact .inr (argIn_of_ofT (e ▸ targIn_sub (yArg_of_yArgB hb)))
  have ha : ¬ TArgIn (.c true) v := fun h => by rw [yArgB_of_yArg h] at hb; cases hb
  exfalso
  have hku : KFree u := KFree.of_steps (TwinPP.kfree_fill hk _) hs
  have hacc := TwinPPA.macc_of_pure (runs_mv (noJ_ofT hku)) (TwinPP.hasY_ofT u)
  rw [← e, mv_sub_applied h4 hy ha, ev, TwinPPA.mv_toY] at hacc
  unfold CertAut.Hacc at hH
  rw [hacc] at hH
  cases hH

/-- the eight P1–P4 sides are K-free and normal (`sidesOK`) [kernel]. -/
theorem sides_ok : TwinPP.sidesOK twin₁ twin₂ = true ∧ TwinPP.sidesOK twinP2₁ twinP2₂ = true ∧
    TwinPP.sidesOK twinP3₁ twinP3₂ = true ∧ TwinPP.sidesOK twinP4₁ twinP4₂ = true := by decide +kernel

/-- the hypotheses of Lemma P* on a side: K-free, normal, M value 4. -/
def PSide (τ : Term) : Prop := KFree τ ∧ NormalForm τ ∧ mv (ofT τ) = 4

/-- **the eight P1–P4 sides satisfy Lemma P*'s side hypotheses** [kernel] (`sidesOK`, `TwinPPA.mv_sides`). -/
theorem pside_all : PSide twin₁ ∧ PSide twin₂ ∧ PSide twinP2₁ ∧ PSide twinP2₂ ∧ PSide twinP3₁ ∧ PSide twinP3₂ ∧
    PSide twinP4₁ ∧ PSide twinP4₂ := by
  obtain ⟨s₁, s₂, s₃, s₄⟩ := sides_ok
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩ := TwinPPA.mv_sides
  obtain ⟨k₁, k₂, n₁, n₂, -⟩ := TwinPP.sides_of_sidesOK s₁
  obtain ⟨k₃, k₄, n₃, n₄, -⟩ := TwinPP.sides_of_sidesOK s₂
  obtain ⟨k₅, k₆, n₅, n₆, -⟩ := TwinPP.sides_of_sidesOK s₃
  obtain ⟨k₇, k₈, n₇, n₈, -⟩ := TwinPP.sides_of_sidesOK s₄
  exact ⟨⟨k₁, n₁, m₁⟩, ⟨k₂, n₂, m₂⟩, ⟨k₃, n₃, m₃⟩, ⟨k₄, n₄, m₄⟩, ⟨k₅, n₅, m₅⟩, ⟨k₆, n₆, m₆⟩, ⟨k₇, n₇, m₇⟩,
    ⟨k₈, n₈, m₈⟩⟩

/-- **Lemma P\* at the P1–P4 sides** [kernel]: for every H-rejected context and each of the eight twin sides `τ`,
every reduct of `C[τ]` contains `τ` unapplied. -/
theorem lemmaPStar_sides {C₀ : GT Nat} (hH : CertAut.Hacc (TwinEQ.toCtx C₀) = false) :
    ∀ τ ∈ [twin₁, twin₂, twinP2₁, twinP2₂, twinP3₁, twinP3₂, twinP4₁, twinP4₂],
      ∀ u, fill (TwinEQ.toCtx C₀) τ ⟶* u → ArgOcc τ u := by
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := pside_all
  intro τ hτ u hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lemmaPStar p₁.1 p₁.2.1 p₁.2.2 hH hs
  · exact lemmaPStar p₂.1 p₂.2.1 p₂.2.2 hH hs
  · exact lemmaPStar p₃.1 p₃.2.1 p₃.2.2 hH hs
  · exact lemmaPStar p₄.1 p₄.2.1 p₄.2.2 hH hs
  · exact lemmaPStar p₅.1 p₅.2.1 p₅.2.2 hH hs
  · exact lemmaPStar p₆.1 p₆.2.1 p₆.2.2 hH hs
  · exact lemmaPStar p₇.1 p₇.2.1 p₇.2.2 hH hs
  · exact lemmaPStar p₈.1 p₈.2.1 p₈.2.2 hH hs

/-- the H-accepted context `y S S` (control). -/
def ctlAcc : GT Nat := .app (.app (.c 0) .S) .S

/-- **control: Lemma P* needs H-rejection** [kernel]: `y S S` is H-accepted (M value 4), and one S-step of
`twin₁ S S` consumes `twin₁` — the reduct `A S (B S) S` (`twin₁ = S A B`) has no unapplied `twin₁`. -/
theorem ctl_Haccepted : CertAut.Hacc (TwinEQ.toCtx ctlAcc) = true ∧
    ∃ u, fill (TwinEQ.toCtx ctlAcc) twin₁ ⟶* u ∧ ¬ ArgOcc twin₁ u := by
  refine ⟨by decide +kernel, _, .tail (.appL (.S_red _ _ _)) (.refl _), fun h => ?_⟩
  have h' := argOccB_iff.mpr h
  revert h'
  decide +kernel

-- ## 4. Theorem A*

/-- **H₁**: no reduct of `C[τ²]` contains `τ¹` unapplied. -/
def H₁ (C₀ : GT Nat) (τ₁ τ₂ : Term) : Prop := ∀ u, fill (TwinEQ.toCtx C₀) τ₂ ⟶* u → ¬ ArgOcc τ₁ u

/-- **Theorem A\*** [kernel] (R72 §1.3): `C` H-rejected, `τ¹` K-free, normal, M value 4, and H₁ ⇒ `C[τ¹]`, `C[τ²]` are
not joinable. Nothing is assumed of `τ²` (no normality, non-nesting or distinctness; no pair table, no Lemma J). -/
theorem theoremAStar {C₀ : GT Nat} {τ₁ τ₂ : Term} (hk : KFree τ₁) (hn : NormalForm τ₁) (h4 : mv (ofT τ₁) = 4)
    (hH : CertAut.Hacc (TwinEQ.toCtx C₀) = false) (h₁ : H₁ C₀ τ₁ τ₂) :
    ¬ Joinable (fill (TwinEQ.toCtx C₀) τ₁) (fill (TwinEQ.toCtx C₀) τ₂) := by
  rintro ⟨w, s₁, s₂⟩
  exact h₁ w s₂ (lemmaPStar hk hn h4 hH s₁)

/-- **Theorem A\*, symmetric form** [kernel]: H₂ (no reduct of `C[τ¹]` contains `τ²` unapplied) with `τ²` K-free,
normal, M value 4. -/
theorem theoremAStar₂ {C₀ : GT Nat} {τ₁ τ₂ : Term} (hk : KFree τ₂) (hn : NormalForm τ₂) (h4 : mv (ofT τ₂) = 4)
    (hH : CertAut.Hacc (TwinEQ.toCtx C₀) = false) (h₂ : H₁ C₀ τ₂ τ₁) :
    ¬ Joinable (fill (TwinEQ.toCtx C₀) τ₁) (fill (TwinEQ.toCtx C₀) τ₂) := by
  rintro ⟨w, s₁, s₂⟩
  exact h₂ w s₁ (lemmaPStar hk hn h4 hH s₂)

-- ## 5. The C74 counterexample

/-- a pure term as a context without holes (`K` ↦ `S`; only K-free terms are used). -/
def lit : Term → GT Nat
  | .S => .S
  | .K => .S
  | .app f x => .app (lit f) (lit x)

theorem toY_lit : ∀ {t : Term}, KFree t → toY (lit t) = ofT t
  | .S, _ => rfl
  | .K, h => by cases h
  | .app f x, h => by
    cases h with
    | app hf hx =>
      show GT.app (toY (lit f)) (toY (lit x)) = GT.app (ofT f) (ofT x)
      rw [toY_lit hf, toY_lit hx]

/-- **the C74 context** `S (S (S τ¹) (S τ²)) y` (R72 §1.4). -/
def c74 (τ₁ τ₂ : Term) : GT Nat := .app (.app .S (.app (.app .S (.app .S (lit τ₁))) (.app .S (lit τ₂)))) (.c 0)

/-- the shape of the C74 term: in any run of `S (S (S A) (S B)) X`, a run state of `A` and one of `B` are
arguments of transitions. -/
theorem shape_not_argFree {δ : Trans} {A B X : Tm} {r : Nat}
    (hm : Runs δ (.app (.app .S (.app (.app .S (.app .S A)) (.app .S B))) X) r) :
    ¬ TwinPPA.ArgFree δ A ∧ ¬ TwinPPA.ArgFree δ B := by
  cases hm with
  | app hf _ _ =>
    cases hf with
    | app _ hx _ =>
      cases hx with
      | app h₁ h₂ _ =>
        cases h₁ with
        | app _ hS₁ _ =>
          cases hS₁ with
          | app _ hA e₁ =>
            cases h₂ with
            | app _ hB e₂ =>
              exact ⟨fun h => h hA e₁, fun h => h hB e₂⟩

theorem sub_c74 {τ₁ τ₂ : Term} (k₁ : KFree τ₁) (k₂ : KFree τ₂) (X : Tm) :
    sub X (toY (c74 τ₁ τ₂)) = .app (.app .S (.app (.app .S (.app .S (ofT τ₁))) (.app .S (ofT τ₂)))) X := by
  show GT.app (GT.app .S (GT.app (GT.app .S (GT.app .S (sub X (toY (lit τ₁)))))
    (GT.app .S (sub X (toY (lit τ₂)))))) X = _
  rw [toY_lit k₁, toY_lit k₂, TwinPP.sub_of_hasY (TwinPP.hasY_ofT τ₁), TwinPP.sub_of_hasY (TwinPP.hasY_ofT τ₂)]

theorem sub_y : ∀ v : Tm, sub (.c true) v = v
  | .S => rfl
  | .c true => rfl
  | .c false => rfl
  | .app f x => by
    show GT.app (sub (.c true) f) (sub (.c true) x) = GT.app f x
    rw [sub_y f, sub_y x]

/-- **C74 fails on `S (S (S τ¹) (S τ²)) y`** [kernel] (R72 §1.4): for **every** automaton with (M) — `C[y]`
accepted at any state — some run state of `τ¹` and some run state of `τ²` is the argument of a transition: (A₁) and
(A₂) both fail. -/
theorem c74_not_argFree {δ : Trans} {root : Nat} {τ₁ τ₂ : Term} (k₁ : KFree τ₁) (k₂ : KFree τ₂)
    (hm : Runs δ (toY (c74 τ₁ τ₂)) root) : ¬ TwinPPA.ArgFree δ (ofT τ₁) ∧ ¬ TwinPPA.ArgFree δ (ofT τ₂) := by
  rw [← sub_y (toY _), sub_c74 k₁ k₂] at hm
  exact shape_not_argFree hm

/-- **C74 fails, Boolean form (grouped transitions)** [kernel]: with (M) as `memOK`, both `TwinPPA.argFreeOK` checks
are false. -/
theorem c74_argFreeOK {G : List (List (Nat × Nat))} {root : Nat} {τ₁ τ₂ : Term} (k₁ : KFree τ₁) (k₂ : KFree τ₂)
    (hm : TwinInv.memOK (TwinInv.flatFrom 0 G) root (toY (c74 τ₁ τ₂)) = true) :
    TwinPPA.argFreeOK G (ofT τ₁) = false ∧ TwinPPA.argFreeOK G (ofT τ₂) = false := by
  obtain ⟨h₁, h₂⟩ := c74_not_argFree k₁ k₂ (TwinInv.memOK_sound hm)
  exact ⟨Bool.eq_false_iff.mpr fun h => h₁ (TwinPPA.argFree_of_argFreeOK h),
    Bool.eq_false_iff.mpr fun h => h₂ (TwinPPA.argFree_of_argFreeOK h)⟩

/-- **C74 fails, Boolean form (table certificates)** [kernel]: with (M) as `runsT`, both `TwinPPA.argFreeT` checks
are false. -/
theorem c74_argFreeT {n : Nat} {T2 : List (List (List (List Nat)))} {O : Nat → List (Nat × Nat)} {root : Nat}
    {τ₁ τ₂ : Term} (k₁ : KFree τ₁) (k₂ : KFree τ₂) (hn : 2 ≤ n) (ho : TwinPPA.outOK n T2 O = true)
    (hm : (runsT (tlit T2) (toY (c74 τ₁ τ₂))).contains root = true) :
    TwinPPA.argFreeT n (tlit T2) (ofT τ₁) = false ∧ TwinPPA.argFreeT n (tlit T2) (ofT τ₂) = false := by
  have ho' : TwinPPA.AdjOK n (tlit T2) O := fun ha => TwinPPA.adj_of_outOK ho ha
  obtain ⟨h₁, h₂⟩ := c74_not_argFree k₁ k₂ (TwinPPA.runs_of_runsT hn ho' (List.contains_iff_mem.mp hm))
  exact ⟨Bool.eq_false_iff.mpr fun h => h₁ (TwinPPA.argFree_of_argFreeT h),
    Bool.eq_false_iff.mpr fun h => h₂ (TwinPPA.argFree_of_argFreeT h)⟩

/-- **the C74 context is H-rejected** [kernel] whenever both sides have M value 4 (`mval C[y] = 1`). -/
theorem c74_rejected {τ₁ τ₂ : Term} (k₁ : KFree τ₁) (k₂ : KFree τ₂) (h₁ : mv (ofT τ₁) = 4) (h₂ : mv (ofT τ₂) = 4) :
    CertAut.mval (TwinEQ.toCtx (c74 τ₁ τ₂)) = 1 ∧ CertAut.Hacc (TwinEQ.toCtx (c74 τ₁ τ₂)) = false := by
  have e : CertAut.mval (TwinEQ.toCtx (c74 τ₁ τ₂)) = 1 := by
    rw [← TwinPPA.mv_toY]
    show CertAut.M.d (CertAut.M.d 0 (CertAut.M.d (CertAut.M.d 0 (CertAut.M.d 0 (mv (toY (lit τ₁)))))
      (CertAut.M.d 0 (mv (toY (lit τ₂)))))) 1 = 1
    rw [toY_lit k₁, toY_lit k₂, h₁, h₂]
    decide
  refine ⟨e, ?_⟩
  unfold CertAut.Hacc
  rw [e]
  decide

/-- **C74 fails at P1–P4** [kernel]: the four C74 contexts are H-rejected and every automaton with (M) violates (A₁)
and (A₂). -/
theorem c74_P1234 :
    (CertAut.Hacc (TwinEQ.toCtx (c74 twin₁ twin₂)) = false ∧ ∀ {δ : Trans} {root : Nat},
      Runs δ (toY (c74 twin₁ twin₂)) root → ¬ TwinPPA.ArgFree δ (ofT twin₁) ∧ ¬ TwinPPA.ArgFree δ (ofT twin₂)) ∧
    (CertAut.Hacc (TwinEQ.toCtx (c74 twinP2₁ twinP2₂)) = false ∧ ∀ {δ : Trans} {root : Nat},
      Runs δ (toY (c74 twinP2₁ twinP2₂)) root → ¬ TwinPPA.ArgFree δ (ofT twinP2₁) ∧ ¬ TwinPPA.ArgFree δ (ofT twinP2₂)) ∧
    (CertAut.Hacc (TwinEQ.toCtx (c74 twinP3₁ twinP3₂)) = false ∧ ∀ {δ : Trans} {root : Nat},
      Runs δ (toY (c74 twinP3₁ twinP3₂)) root → ¬ TwinPPA.ArgFree δ (ofT twinP3₁) ∧ ¬ TwinPPA.ArgFree δ (ofT twinP3₂)) ∧
    (CertAut.Hacc (TwinEQ.toCtx (c74 twinP4₁ twinP4₂)) = false ∧ ∀ {δ : Trans} {root : Nat},
      Runs δ (toY (c74 twinP4₁ twinP4₂)) root → ¬ TwinPPA.ArgFree δ (ofT twinP4₁) ∧ ¬ TwinPPA.ArgFree δ (ofT twinP4₂)) := by
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈⟩ := pside_all
  exact ⟨⟨(c74_rejected p₁.1 p₂.1 p₁.2.2 p₂.2.2).2, c74_not_argFree p₁.1 p₂.1⟩,
    ⟨(c74_rejected p₃.1 p₄.1 p₃.2.2 p₄.2.2).2, c74_not_argFree p₃.1 p₄.1⟩,
    ⟨(c74_rejected p₅.1 p₆.1 p₅.2.2 p₆.2.2).2, c74_not_argFree p₅.1 p₆.1⟩,
    ⟨(c74_rejected p₇.1 p₈.1 p₇.2.2 p₈.2.2).2, c74_not_argFree p₇.1 p₈.1⟩⟩

-- ## 6. One-sided certificates

/-- **the one-sided check for H₁** (table format of `TwinPPA`): the adjacency lists are the table, (M) for the
**pure** term `C[τ²]` (= `sub τ² (toY C₀)`, `TwinPP.ofT_fill`), (C), no run state of `τ¹` in argument position, and
`root` not a run state of `τ¹`. No y-rule, no M-labelling, no pair table. -/
def oneOK (n : Nat) (T2 : List (List (List (List Nat)))) (O : Nat → List (Nat × Nat)) (root : Nat) (C₀ : GT Nat)
    (τ₁ τ₂ : Term) : Bool :=
  TwinPPA.outOK n T2 O && (runsT (tlit T2) (sub (ofT τ₂) (toY C₀))).contains root &&
    TwinPPA.closedT (tlit T2) O (List.range n) && TwinPPA.argFreeT n (tlit T2) (ofT τ₁) &&
    !(runsT (tlit T2) (ofT τ₁)).contains root

/-- the checks of `oneOK` separately (the instances prove them one `decide` each). -/
theorem oneOK_intro {n : Nat} {T2 : List (List (List (List Nat)))} {O : Nat → List (Nat × Nat)} {root : Nat}
    {C₀ : GT Nat} {τ₁ τ₂ : Term} (ho : TwinPPA.outOK n T2 O = true)
    (hm : (runsT (tlit T2) (sub (ofT τ₂) (toY C₀))).contains root = true)
    (hc : TwinPPA.closedT (tlit T2) O (List.range n) = true) (ha : TwinPPA.argFreeT n (tlit T2) (ofT τ₁) = true)
    (hr : (runsT (tlit T2) (ofT τ₁)).contains root = false) : oneOK n T2 O root C₀ τ₁ τ₂ = true := by
  simp only [oneOK, ho, hm, hc, ha, hr, Bool.and_self, Bool.not_false]

/-- **the one-sided certificate proves H₁** [kernel] (R72 §1.3, `hcert`): every reduct of the pure `C[τ²]` runs into
`root` (closure); an unapplied `τ¹` in it would put a run state of `τ¹` at the root or in argument position. -/
theorem h1_of_oneOK {n : Nat} {T2 : List (List (List (List Nat)))} {O : Nat → List (Nat × Nat)} {root : Nat}
    {C₀ : GT Nat} {τ₁ τ₂ : Term} (hn : 2 ≤ n) (k₂ : KFree τ₂) (h : oneOK n T2 O root C₀ τ₁ τ₂ = true) :
    H₁ C₀ τ₁ τ₂ := by
  simp only [oneOK, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨ho, hm⟩, hc⟩, ha⟩, hr⟩ := h
  have ho' : TwinPPA.AdjOK n (tlit T2) O := fun ha => TwinPPA.adj_of_outOK ho ha
  have hm' := TwinPPA.runs_of_runsT hn ho' (List.contains_iff_mem.mp hm)
  rw [← TwinPP.ofT_fill] at hm'
  intro u hs hocc
  have hu := TwinInv.runs_steps (TwinPPA.closed_of_closedT ho' hc)
    (TwinPP.ofT_steps hs (TwinPP.kfree_fill k₂ _)) hm'
  rcases hocc with rfl | hin
  · rw [List.contains_iff_mem.mpr (TwinPPA.runsT_of_runs hu)] at hr
    cases hr
  · have hin' : TArgIn (ofT τ₁) (ofT u) := by
      clear hu hs
      induction hin with
      | here f => exact .here _
      | left _ ih => exact .left ih
      | right _ ih => exact .right ih
    obtain ⟨a, p, q', hp, e⟩ := arg_state_of_runs hu hin'
    exact TwinPPA.argFree_of_argFreeT ha hp e

/-- **one-sided non-joinability** [kernel] (Theorem A* + the one-sided certificate for H₁): `C` H-rejected, `τ¹`
K-free, normal, M value 4, `τ²` K-free, and a one-sided certificate on the pure `C[τ²]`. -/
theorem not_joinable_of_oneOK {n : Nat} {T2 : List (List (List (List Nat)))} {O : Nat → List (Nat × Nat)}
    {root : Nat} {C₀ : GT Nat} {τ₁ τ₂ : Term} (hp : PSide τ₁) (k₂ : KFree τ₂)
    (hH : CertAut.Hacc (TwinEQ.toCtx C₀) = false) (hn : 2 ≤ n) (h : oneOK n T2 O root C₀ τ₁ τ₂ = true) :
    ¬ Joinable (fill (TwinEQ.toCtx C₀) τ₁) (fill (TwinEQ.toCtx C₀) τ₂) :=
  theoremAStar hp.1 hp.2.1 hp.2.2 hH (h1_of_oneOK hn k₂ h)

/-- **one-sided non-joinability, H₂** [kernel]: the certificate on the pure `C[τ¹]`, forbidding `τ²`. -/
theorem not_joinable_of_oneOK₂ {n : Nat} {T2 : List (List (List (List Nat)))} {O : Nat → List (Nat × Nat)}
    {root : Nat} {C₀ : GT Nat} {τ₁ τ₂ : Term} (hp : PSide τ₂) (k₁ : KFree τ₁)
    (hH : CertAut.Hacc (TwinEQ.toCtx C₀) = false) (hn : 2 ≤ n) (h : oneOK n T2 O root C₀ τ₂ τ₁ = true) :
    ¬ Joinable (fill (TwinEQ.toCtx C₀) τ₁) (fill (TwinEQ.toCtx C₀) τ₂) :=
  theoremAStar₂ hp.1 hp.2.1 hp.2.2 hH (h1_of_oneOK hn k₁ h)

/-- **control: no one-sided certificate exists on a C74 context** [kernel]: the pure `C[τ^s]` itself has the other
side `τ^{3-s}` in argument position, so the one-sided check fails for every table, for both sides. -/
theorem c74_oneOK_false {n : Nat} {T2 : List (List (List (List Nat)))} {O : Nat → List (Nat × Nat)} {root : Nat}
    {τ₁ τ₂ : Term} (k₁ : KFree τ₁) (k₂ : KFree τ₂) (hn : 2 ≤ n) :
    oneOK n T2 O root (c74 τ₁ τ₂) τ₁ τ₂ = false ∧ oneOK n T2 O root (c74 τ₁ τ₂) τ₂ τ₁ = false := by
  have ex : ∀ {X : Tm} {Z : Tm}, (∀ {δ : Trans} {r : Nat}, Runs δ (sub X (toY (c74 τ₁ τ₂))) r →
      ¬ TwinPPA.ArgFree δ Z) → (TwinPPA.outOK n T2 O && (runsT (tlit T2) (sub X (toY (c74 τ₁ τ₂)))).contains root &&
        TwinPPA.closedT (tlit T2) O (List.range n) && TwinPPA.argFreeT n (tlit T2) Z &&
        !(runsT (tlit T2) Z).contains root) = false := by
    intro X Z hA
    apply Bool.eq_false_iff.mpr
    intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨ho, hm⟩, -⟩, ha⟩, -⟩ := h
    have ho' : TwinPPA.AdjOK n (tlit T2) O := fun ha => TwinPPA.adj_of_outOK ho ha
    exact hA (TwinPPA.runs_of_runsT hn ho' (List.contains_iff_mem.mp hm)) (TwinPPA.argFree_of_argFreeT ha)
  exact ⟨ex fun hm => (shape_not_argFree (sub_c74 k₁ k₂ _ ▸ hm)).1,
    ex fun hm => (shape_not_argFree (sub_c74 k₁ k₂ _ ▸ hm)).2⟩

end TwinPStar
