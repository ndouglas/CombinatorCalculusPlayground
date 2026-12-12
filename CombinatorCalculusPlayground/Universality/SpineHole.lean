--! # Stage 500: R51's stratum P*A in the kernel — Spine lemma, generalized Transfer, Lemmas N and A; C43 on L(H) ∪ P*A
-- R51 (`docs/rta97-r51-recon-2026-12-12.md` §2–3, reviewed) on paper; here in the kernel, on top of Stage 498's
-- `C43P.lean` (structural exposure `sx`, Lemma L, Transfer, Theorem C) and Stage 496's `SpineBottom.lean`.
--
-- * **Exposure with SpineBottom addresses** (`XE ρ σ t`): some reduct `D` of the one-`Y` term `t` carries an address
--   `A` (any `SpineBottom.Tok` list, node tokens included) at which every filling `fillG τ D` holds exactly `τ`, for
--   every filler `τ` of the **class** `Cls ρ σ`: K-free, anchored, right-spine height `ρ`, BEKW state `σ`. The class
--   fixes what the `node` token (`ρ`) and the `nf` / `na` tokens (`σ`, BEKW being compositional: `st_fillG`) see.
--   Bridge: C43P's structural exposure is a case (`XE.of_exp`, via `sx_addr`). Separation: `not_joinable_of_XE`.
-- * **Spine lemma** (`spine_extract`, `spine_not_joinable`): if the hole of `C` is the rightmost leaf (`spineC`),
--   `extract [node (rh τ)] (fill C τ) = τ` for every normal K-free `τ` (normal K-free terms are anchored,
--   `anchored_of_normal`); two distinct such fillers of equal right-spine height never join. No H, no reduction.
-- * **Bottom addresses pass every left factor** (`extract_node_app`, `XB.app_left`).
-- * **Generalized Transfer** (`transferX`): any exposure (any address) passes a constant-free left factor `a` with
--   `H(a) ≠ 10` or BEKW(`a`) = 34 — the proof of C43P's `transfer` with `extract` in place of `sx`.
-- * **Lemma N, function side** (`XE.nf`): `t` exposed with BEKW_Y(`t`) = 34 ⇒ `t x` exposed at `nf :: α`; also the
--   argument side (`XE.na`) and the hnf tokens (`XE.sc`, `XE.s1`, `XE.s2`).
-- * **Lemma A** (`eaF`, `eaF_sound`): `t = a₁ R` with the hole on `t`'s right spine and `x` constant-free; `t x` is
--   exposed by the case table of R51 §3 (Lemma L; `a₁ = S`; BEKW(`a₁`) = 34; `S S`; `S (S S)`; `S u` by Transfer of
--   the pure `u x`; `S S u` by the node route [node (rh x + 1), s1 / nf na, node ρ], the `nf` route or the `na` route;
--   H(`a₁`) ∈ {6, 7} via Q67, the regular `nf` variant). The recursion on `u R` is bounded by fuel (`tsz`).
-- * **The stratum P*A** (`pA`, `inPStarA σ`, decidable): a node is in P*A if H is live there (Lemma L), its hole is on
--   its right spine (Spine), it is `a X` with `X ∈ P*A` and `H(a) ≠ 10` or BEKW(`a`) = 34 (Transfer), or `X x` with
--   `X ∈ P*A` and BEKW_Y(`X`) = 34 (Lemma N) or `X` spine-holed and EA(`X`, `x`) (Lemma A). **`exposed_of_inPStarA`**,
--   **`not_joinable_of_inPStarA`**, `inPStarA_rejected`, **`joinable_iff_Hacc_on'`** (C43 on L(H) ∪ P ∪ P*A).
import CombinatorCalculusPlayground.Universality.C43P

namespace SpineHole

open C45 (Tm Y Pure hasY countY h SS pure_app h_mem_S0 S0)
open C43P (noC toTerm fillG fillG_noC fillG_steps fillG_emb Exp live)
open SpineBottom (rh nodeAt anchored headOk Tok extract)
open HnfAut (st d)

-- ## Fillings: BEKW states and K-freeness

/-- the BEKW state of a term with every constant read as state `σ` (BEKW_Y with `Y ↦ σ`). -/
def stG (σ : Nat) : Tm → Nat
  | .S => 0
  | .c _ => σ
  | .app f x => d (stG σ f) (stG σ x)

/-- BEKW is compositional: the state of a filling is `stG` at the filler's state. -/
theorem st_fillG (τ : Term) : ∀ t : Tm, st (fillG τ t) = stG (st τ) t
  | .S => rfl
  | .c _ => rfl
  | .app f x => by simp only [fillG, stG, HnfAut.st, st_fillG τ f, st_fillG τ x]

theorem stG_noC (σ : Nat) : ∀ {t : Tm}, noC t = true → stG σ t = st (toTerm t)
  | .S, _ => rfl
  | .c _, hc => by simp [noC] at hc
  | .app f x, hc => by
    simp only [noC, Bool.and_eq_true] at hc
    simp only [stG, toTerm, HnfAut.st, stG_noC σ hc.1, stG_noC σ hc.2]

theorem stG_lt {σ : Nat} (hσ : σ < 35) : ∀ t : Tm, stG σ t < 35
  | .S => by show (0 : Nat) < 35; decide
  | .c _ => hσ
  | .app _ _ => HnfAut.d_lt _ _

/-- BEKW row 34 is absorbing. -/
theorem d34 : ∀ b, b < 35 → d 34 b = 34 := by decide

theorem kfree_fillG {τ : Term} (hk : KFree τ) : ∀ t : Tm, KFree (fillG τ t)
  | .S => KFree.S
  | .c _ => hk
  | .app f x => KFree.app (kfree_fillG hk f) (kfree_fillG hk x)

theorem pure_of_noC : ∀ {t : Tm}, noC t = true → Pure t
  | .S, _ => rfl
  | .c _, hc => by simp [noC] at hc
  | .app f x, hc => by
    simp only [noC, Bool.and_eq_true] at hc
    exact pure_app.mpr ⟨pure_of_noC hc.1, pure_of_noC hc.2⟩

theorem toTerm_kfree : ∀ t : Tm, KFree (toTerm t)
  | .S => KFree.S
  | .c _ => KFree.S
  | .app f x => KFree.app (toTerm_kfree f) (toTerm_kfree x)

-- ## Normal K-free terms are anchored

theorem normal_appL {f x : Term} (h : NormalForm (.app f x)) : NormalForm f :=
  fun ⟨_, s⟩ => h ⟨_, Step.appL s⟩

theorem normal_appR {f x : Term} (h : NormalForm (.app f x)) : NormalForm x :=
  fun ⟨_, s⟩ => h ⟨_, Step.appR s⟩

/-- a normal K-free term is `S`, `S u` or `S u v`. -/
theorem nf_shape : ∀ {t : Term}, KFree t → NormalForm t →
    t = .S ∨ (∃ u, t = .app .S u) ∨ (∃ u v, t = .app (.app .S u) v)
  | .S, _, _ => Or.inl rfl
  | .K, hk, _ => nomatch hk
  | .app f x, .app hf _, hn => by
    rcases nf_shape hf (normal_appL hn) with rfl | ⟨u, rfl⟩ | ⟨u, v, rfl⟩
    · exact Or.inr (Or.inl ⟨x, rfl⟩)
    · exact Or.inr (Or.inr ⟨u, x, rfl⟩)
    · exact absurd ⟨_, Step.S_red u v x⟩ hn

/-- **Normal K-free terms are anchored** [kernel]: every right-spine head is `S` or `S u`. -/
theorem anchored_of_normal : ∀ {t : Term}, KFree t → NormalForm t → anchored t = true
  | .S, _, _ => rfl
  | .K, hk, _ => nomatch hk
  | .app f x, .app hf hx, hn => by
    have ha := anchored_of_normal hx (normal_appR hn)
    rcases nf_shape hf (normal_appL hn) with rfl | ⟨u, rfl⟩ | ⟨u, v, rfl⟩
    · simp only [anchored, headOk, ha, Bool.and_self]
    · simp only [anchored, headOk, ha, Bool.and_self]
    · exact absurd ⟨_, Step.S_red u v x⟩ hn

/-- **No normal K-free term has BEKW state 34** [kernel] (it is its own head normal form: `S`, `S u` or `S u v`). -/
theorem st_ne_34_of_normal {t : Term} (hk : KFree t) (hn : NormalForm t) : st t ≠ 34 := by
  apply HnfAut.st_hnf_ne hk
  rcases nf_shape hk hn with rfl | ⟨u, rfl⟩ | ⟨u, v, rfl⟩
  · show 0 ≤ 2; exact Nat.zero_le _
  · show 0 + 1 ≤ 2; exact Nat.le_succ _
  · show 0 + 1 + 1 ≤ 2; exact Nat.le_refl _

-- ## Filler classes and exposure with SpineBottom addresses

/-- **The filler class** `(ρ, σ)`: K-free, anchored, right-spine height `ρ`, BEKW state `σ`. -/
structure Cls (ρ σ : Nat) (τ : Term) : Prop where
  kf : KFree τ
  an : anchored τ = true
  hrh : rh τ = ρ
  hst : st τ = σ

/-- **Exposure** of a one-`Y` term for the class `(ρ, σ)`: a reduct carries an address (any tokens, `node` included)
holding exactly `τ` in every filling by a class member `τ`. -/
def XE (ρ σ : Nat) (t : Tm) : Prop :=
  ∃ D : Tm, ∃ A : List Tok, C45.GT.Steps t D ∧ ∀ τ, Cls ρ σ τ → extract A (fillG τ D) = some τ

theorem XE.of_steps {ρ σ : Nat} {t u : Tm} (hs : C45.GT.Steps t u) (hu : XE ρ σ u) : XE ρ σ t :=
  let ⟨D, A, h1, h2⟩ := hu
  ⟨D, A, hs.trans h1, h2⟩

/-- an empty class (`σ ≥ 35`: no term has that BEKW state) makes exposure vacuous. -/
theorem XE.of_big {ρ σ : Nat} (hσ : 35 ≤ σ) (t : Tm) : XE ρ σ t :=
  ⟨t, [], .refl t, fun τ c => absurd (c.hst ▸ HnfAut.st_lt τ) (by omega)⟩

/-- the class of state 34 has no normal member, so P*A at `σ = 34` (e.g. `inPStarA 34 (□ S)`) separates nothing. -/
theorem cls34_not_normal {ρ : Nat} {τ : Term} (c : Cls ρ 34 τ) : ¬ NormalForm τ :=
  fun hn => st_ne_34_of_normal c.kf hn c.hst

/-- **The bridge** [kernel]: C43P's structural exposure (`sx`, tokens `s1`/`s2`/`sc`/`na`) is an exposure. -/
theorem XE.of_exp {ρ σ : Nat} {t : Tm} (h : Exp t) : XE ρ σ t := by
  obtain ⟨D, hs, hD⟩ := h
  obtain ⟨A, hA⟩ := C43P.sx_addr hD
  exact ⟨D, A, hs, fun τ _ => hA τ⟩

/-- **An exposed context separates** any two distinct normal fillers of the class [kernel]. -/
theorem not_joinable_of_XE {ρ σ : Nat} {τ₁ τ₂ : Term} (c₁ : Cls ρ σ τ₁) (c₂ : Cls ρ σ τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hne : τ₁ ≠ τ₂) {C : Ctx} (hE : XE ρ σ (C45.emb C)) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) := by
  obtain ⟨D, A, hs, hA⟩ := hE
  have s₁ := fillG_steps (τ := τ₁) hs
  have s₂ := fillG_steps (τ := τ₂) hs
  rw [fillG_emb] at s₁ s₂
  exact SpineBottom.not_joinable_of_extract (SpineBottom.kfree_fill c₁.kf C) (SpineBottom.kfree_fill c₂.kf C) s₁ s₂
    (hA τ₁ c₁) (hA τ₂ c₂) hn₁ hn₂ hne

/-- a normal K-free filler is in its own class. -/
theorem cls_of_normal {τ : Term} (hk : KFree τ) (hn : NormalForm τ) : Cls (rh τ) (st τ) τ :=
  ⟨hk, anchored_of_normal hk hn, rfl, rfl⟩

-- ## The Spine lemma

/-- the hole (`Y`) is the rightmost leaf, every left factor constant-free. -/
def spineY : Tm → Bool
  | .S => false
  | .c b => b
  | .app f x => noC f && spineY x

theorem spine_nodeAt {τ : Term} : ∀ {t : Tm}, spineY t = true →
    rh τ ≤ rh (fillG τ t) ∧ nodeAt (rh τ) (fillG τ t) = some τ
  | .S, hs => by simp [spineY] at hs
  | .c _, _ => ⟨Nat.le_refl _, SpineBottom.nodeAt_self τ⟩
  | .app f x, hs => by
    simp only [spineY, Bool.and_eq_true] at hs
    obtain ⟨h1, h2⟩ := spine_nodeAt (τ := τ) (t := x) hs.2
    refine ⟨?_, ?_⟩
    · simp only [fillG, rh]; omega
    · simp only [fillG]
      rw [SpineBottom.nodeAt_app_lt (by omega)]
      exact h2

theorem tokNode_spine {τ : Term} (ha : anchored τ = true) {t : Tm} (hs : spineY t = true) :
    extract [.node (rh τ)] (fillG τ t) = some τ := by
  simp only [extract, SpineBottom.tok, SpineBottom.tokNode, (spine_nodeAt hs).2, ha, if_true]

/-- spine-holed terms are exposed at `[node ρ]`, at round 0. -/
theorem XE.spine {ρ σ : Nat} {t : Tm} (hs : spineY t = true) : XE ρ σ t :=
  ⟨t, [.node ρ], .refl t, fun τ c => by rw [← c.hrh]; exact tokNode_spine c.an hs⟩

/-- the hole of `C` is its rightmost leaf (`C = a₁ (a₂ (… (a_k □)))`). -/
def spineC (C : Ctx) : Bool := spineY (C45.emb C)

theorem spine_extract {τ : Term} (ha : anchored τ = true) {C : Ctx} (hC : spineC C = true) :
    SpineBottom.extract [.node (rh τ)] (fill C τ) = some τ := by
  rw [← fillG_emb]
  exact tokNode_spine ha hC

/-- **The Spine lemma** [kernel] (R51 §2.1): if the hole of `C` is its rightmost leaf, two distinct normal K-free
fillers of equal right-spine height give non-joinable fillings (address `[node ρ]`, no reduction, no H). -/
theorem spine_not_joinable {τ₁ τ₂ : Term} (hk₁ : KFree τ₁) (hk₂ : KFree τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hne : τ₁ ≠ τ₂) (hrh : rh τ₁ = rh τ₂) {C : Ctx} (hC : spineC C = true) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) :=
  SpineBottom.exposed_not_joinable hk₁ hk₂ hn₁ hn₂ hne (CSteps.refl C) [.node (rh τ₁)]
    (spine_extract (anchored_of_normal hk₁ hn₁) hC)
    (by rw [hrh]; exact spine_extract (anchored_of_normal hk₂ hn₂) hC)

-- ## Bottom addresses pass every left factor

/-- a node-first address survives any left factor (`nodeAt_app_lt`; anchoring is intrinsic to the node). -/
theorem extract_node_app {j : Nat} {β : List Tok} {F X n : Term} (h : extract (.node j :: β) X = some n) :
    extract (.node j :: β) (.app F X) = some n := by
  simp only [extract, SpineBottom.tok, SpineBottom.tokNode] at h ⊢
  cases hX : nodeAt j X with
  | none => rw [hX] at h; cases h
  | some m =>
    have hle := SpineBottom.nodeAt_le hX
    rw [SpineBottom.nodeAt_app_lt (by omega), hX]
    rw [hX] at h
    exact h

/-- **bottom exposure**: exposure at a node-first address. -/
def XB (ρ σ : Nat) (t : Tm) : Prop :=
  ∃ D : Tm, ∃ j : Nat, ∃ β : List Tok, C45.GT.Steps t D ∧ ∀ τ, Cls ρ σ τ → extract (.node j :: β) (fillG τ D) = some τ

theorem XB.toXE {ρ σ : Nat} {t : Tm} (h : XB ρ σ t) : XE ρ σ t :=
  let ⟨D, j, β, hs, hD⟩ := h
  ⟨D, .node j :: β, hs, hD⟩

theorem XB.spine {ρ σ : Nat} {t : Tm} (hs : spineY t = true) : XB ρ σ t :=
  ⟨t, ρ, [], .refl t, fun τ c => by rw [← c.hrh]; exact tokNode_spine c.an hs⟩

/-- **Bottom addresses pass every left factor** [kernel] (R51 §2.2), pure or not. -/
theorem XB.app_left {ρ σ : Nat} {t : Tm} (f : Tm) (h : XB ρ σ t) : XB ρ σ (.app f t) :=
  let ⟨D, j, β, hs, hD⟩ := h
  ⟨.app f D, j, β, hs.congR, fun τ c => by simp only [fillG]; exact extract_node_app (hD τ c)⟩

-- ## Token rules

theorem XE.sc {ρ σ : Nat} {t : Tm} (h : XE ρ σ t) : XE ρ σ (.app .S t) := by
  obtain ⟨D, A, hs, hA⟩ := h
  exact ⟨.app .S D, .sc :: A, hs.congR, fun τ c => by
    simp only [extract, SpineBottom.tok, SpineBottom.tokSc, fillG]; exact hA τ c⟩

theorem XE.s2 {ρ σ : Nat} {t : Tm} (u : Tm) (h : XE ρ σ t) : XE ρ σ (.app (.app .S u) t) := by
  obtain ⟨D, A, hs, hA⟩ := h
  exact ⟨.app (.app .S u) D, .s2 :: A, hs.congR, fun τ c => by
    simp only [extract, SpineBottom.tok, SpineBottom.tokS2, fillG]; exact hA τ c⟩

theorem XE.s1 {ρ σ : Nat} {t : Tm} (c : Tm) (h : XE ρ σ t) : XE ρ σ (.app (.app .S t) c) := by
  obtain ⟨D, A, hs, hA⟩ := h
  exact ⟨.app (.app .S D) c, .s1 :: A, hs.congR.congL, fun τ hc => by
    simp only [extract, SpineBottom.tok, SpineBottom.tokS1, fillG]; exact hA τ hc⟩

/-- **the `na` token**: an exposed argument of a head in BEKW_Y state 34 stays exposed. -/
theorem XE.na {ρ σ : Nat} {P t : Tm} (hP : stG σ P = 34) (h : XE ρ σ t) : XE ρ σ (.app P t) := by
  obtain ⟨D, A, hs, hA⟩ := h
  refine ⟨.app P D, .na :: A, hs.congR, fun τ c => ?_⟩
  have e : st (fillG τ P) = 34 := by rw [st_fillG, c.hst, hP]
  simp only [extract, SpineBottom.tok, SpineBottom.tokNa, fillG, e, if_true]
  exact hA τ c

/-- **Lemma N, function side** [kernel] (R51 §2.3): `t` exposed at `α` with BEKW_Y(`t`) = 34 ⇒ `t x` exposed at
`nf :: α` (every reduct of the prefix keeps state 34, `st_steps`). -/
theorem XE.nf {ρ σ : Nat} {t : Tm} (x : Tm) (ht : stG σ t = 34) (h : XE ρ σ t) : XE ρ σ (.app t x) := by
  obtain ⟨D, A, hs, hA⟩ := h
  refine ⟨.app D x, .nf :: A, hs.congL, fun τ c => ?_⟩
  have e : st (fillG τ D) = 34 := by
    rw [HnfAut.st_steps (kfree_fillG c.kf t) (fillG_steps hs), st_fillG, c.hst, ht]
  simp only [extract, SpineBottom.tok, SpineBottom.tokNf, fillG, e, if_true]
  exact hA τ c

-- ## Generalized Transfer

/-- `S S u A ⟶ S A (u A)`: an exposed `A` is exposed at `s1`. -/
theorem XE.viaSS {ρ σ : Nat} {A : Tm} (u : Tm) (h : XE ρ σ A) : XE ρ σ (.app (.app SS u) A) :=
  XE.of_steps (.single (.S_red _ _ _)) (XE.s1 _ h)

/-- **Generalized Transfer** [kernel] (R51 §2.2): an exposed argument (any address) of a constant-free head `a` with
`H(a) ≠ 10` (Q_r: `a` is or reduces to `S`, `S u` or `S S u`) or BEKW(`a`) = 34 stays exposed. -/
theorem transferX {ρ σ : Nat} {a A : Tm} (ha0 : noC a = true) (hA : XE ρ σ A)
    (ha : h a ≠ 10 ∨ st (toTerm a) = 34) : XE ρ σ (.app a A) := by
  have pa := pure_of_noC ha0
  rcases ha with ha | ha
  · have hm := h_mem_S0 pa
    simp only [S0, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e | e | e | e | e | e | e
    · rw [C45.q0 pa e]; exact XE.sc hA
    · rw [C45.q2 pa e]; exact XE.s2 _ hA
    · rw [C45.q5 pa e]; exact XE.s2 _ hA
    · obtain ⟨u, hsu, _⟩ := (C45.q67 a pa).1 e
      exact XE.of_steps hsu.congL (XE.viaSS u hA)
    · obtain ⟨u, hsu, _⟩ := (C45.q67 a pa).2 e
      exact XE.of_steps hsu.congL (XE.viaSS u hA)
    · rcases C45.q8 pa e with ⟨u, rfl, _⟩ | ⟨u, rfl, _⟩
      · exact XE.s2 _ hA
      · exact XE.viaSS u hA
    · obtain ⟨u, rfl, _⟩ := C45.q9 pa e
      exact XE.s2 _ hA
    · exact absurd e ha
  · exact XE.na (by rw [stG_noC σ ha0]; exact ha) hA

-- ## Lemma A (spine-holed application)

/-- the size of a term (the fuel of EA). -/
def tsz : Tm → Nat
  | .app f x => tsz f + tsz x + 1
  | _ => 1

/-- `u` is `S` (the node route's syntactic inert head). -/
def isS : Tm → Bool
  | .S => true
  | _ => false

/-- the head cases of Lemma A for `a₁ R x` (`rec` = EA one level down). -/
def eaHead (σ : Nat) (rec : Tm → Tm → Bool) (a R x : Tm) : Bool :=
  match a with
  | .app .S .S => rec R x
  | .app .S (.app .S .S) => rec R x
  | .app .S u => rec R x && (h (.app u x) != 10 || st (toTerm (.app u x)) == 34)
  | .app (.app .S .S) u =>
    (anchored (toTerm x) && (isS u || st (toTerm u) == 34)) ||
      (stG σ (.app R x) == 34 && (rec R x || rec (.app u R) x))
  | _ => false

/-- one level of Lemma A on `t x` (`t` spine-holed). -/
def eaStep (σ : Nat) (rec : Tm → Tm → Bool) (t x : Tm) : Bool :=
  match t with
  | .app .S _ => true
  | .app a R =>
    st (toTerm a) == 34 || eaHead σ rec a R x ||
      ((h a == 6 || h a == 7) && stG σ (.app R x) == 34 && rec R x)
  | _ => false

/-- **EA(t, x)** with fuel (R51 §3): Lemma L at the node, or one of the head cases. -/
def eaF (σ : Nat) : Nat → Tm → Tm → Bool
  | 0, _, _ => false
  | n + 1, t, x => (countY (.app t x) == 1 && live (h (.app t x))) || eaStep σ (eaF σ n) t x

/-- EA with fuel the size of `t` (enough: every recursive call is on a smaller spine-holed term). -/
def ea (σ : Nat) (t x : Tm) : Bool := eaF σ (tsz t) t x

/-- the soundness hypothesis on the recursion. -/
def RecOK (ρ σ : Nat) (rec : Tm → Tm → Bool) : Prop :=
  ∀ t x, rec t x = true → spineY t = true → noC x = true → XE ρ σ (.app t x)

theorem countY_spine : ∀ {t : Tm}, spineY t = true → countY t = 1
  | .S, hs => by simp [spineY] at hs
  | .c b, hs => by cases b <;> simp_all [spineY, countY]
  | .app f x, hs => by
    simp only [spineY, Bool.and_eq_true] at hs
    simp only [countY, C43P.countY_zero (pure_of_noC hs.1), countY_spine hs.2]

/-- the node route of `S S u R x ⟶² R x (u R x)`: the node `(u R) x` at height `rh x + 1` is anchored. -/
theorem node_route {ρ σ : Nat} {u R x : Tm} (hu : noC u = true) (hR : spineY R = true) (hx : noC x = true)
    (hxa : anchored (toTerm x) = true) (hui : isS u = true ∨ st (toTerm u) = 34) :
    XE ρ σ (.app (.app (.app (.app .S .S) u) R) x) := by
  have hs : C45.GT.Steps (.app (.app (.app (.app .S .S) u) R) x) (.app (.app R x) (.app (.app u R) x)) :=
    .tail (.appL (.S_red _ _ _)) (.single (.S_red _ _ _))
  refine XE.of_steps hs ?_
  have top : ∀ P B X : Term, nodeAt (rh X + 1) (.app P (.app B X)) = some (.app B X) := by
    intro P B X
    rw [SpineBottom.nodeAt_app_lt (by simp only [rh]; omega)]
    exact SpineBottom.nodeAt_self (.app B X)
  rcases hui with hS | h34
  · have : u = .S := by
      cases u with
      | S => rfl
      | c _ => simp [isS] at hS
      | app _ _ => simp [isS] at hS
    subst this
    refine ⟨_, [.node (rh (toTerm x) + 1), .s1, .node ρ], .refl _, fun τ c => ?_⟩
    have hR' := tokNode_spine c.an hR
    rw [c.hrh] at hR'
    simp only [fillG, fillG_noC hx]
    simp only [extract, SpineBottom.tok, SpineBottom.tokNode, top, anchored, headOk, hxa, Bool.and_self,
      if_true, SpineBottom.tokS1]
    simpa only [extract, SpineBottom.tok] using hR'
  · refine ⟨_, [.node (rh (toTerm x) + 1), .nf, .na, .node ρ], .refl _, fun τ c => ?_⟩
    have hR' := tokNode_spine c.an hR
    rw [c.hrh] at hR'
    have hk : KFree (Term.app (toTerm u) (fillG τ R)) := KFree.app (toTerm_kfree u) (kfree_fillG c.kf R)
    have e34 : st (Term.app (toTerm u) (fillG τ R)) = 34 := by
      simp only [HnfAut.st, h34]; exact d34 _ (HnfAut.st_lt _)
    have hh : headOk (Term.app (toTerm u) (fillG τ R)) = true := SpineBottom.headOk_of_st hk e34
    simp only [fillG, fillG_noC hx, fillG_noC hu]
    simp only [extract, SpineBottom.tok, SpineBottom.tokNode, top, anchored, hh, hxa, Bool.and_self, if_true,
      SpineBottom.tokNf, e34, SpineBottom.tokNa, h34]
    simpa only [extract, SpineBottom.tok] using hR'

/-- `S S u R x ⟶² R x (u R x)`. -/
theorem steps_SSu (u R x : Tm) :
    C45.GT.Steps (.app (.app (.app SS u) R) x) (.app (.app R x) (.app (.app u R) x)) :=
  .tail (.appL (.S_red _ _ _)) (.single (.S_red _ _ _))

theorem eaHead_sound {ρ σ : Nat} {rec : Tm → Tm → Bool} (hrec : RecOK ρ σ rec) {a R x : Tm}
    (ha : noC a = true) (hR : spineY R = true) (hx : noC x = true) (he : eaHead σ rec a R x = true) :
    XE ρ σ (.app (.app a R) x) := by
  unfold eaHead at he
  split at he
  · -- S S R x ⟶ S x (R x)
    exact XE.of_steps (.single (.S_red _ _ _)) (XE.s2 _ (hrec R x he hR hx))
  · -- S (S S) R x ⟶² S (R x) (x (R x))
    exact XE.of_steps (.tail (.S_red _ _ _) (.single (.S_red _ _ _))) (XE.s1 _ (hrec R x he hR hx))
  · -- S u R x ⟶ u x (R x), Transfer by the pure `u x`
    rename_i u _ _
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at he
    have hu : noC u = true := by simpa [noC] using ha
    exact XE.of_steps (.single (.S_red _ _ _))
      (transferX (by simp [noC, hu, hx]) (hrec R x he.1 hR hx) he.2)
  · -- S S u R x ⟶² R x (u R x)
    rename_i u
    have hu : noC u = true := by simpa [noC] using ha
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    rcases he with ⟨hxa, hui⟩ | ⟨h34, hr | hr⟩
    · exact node_route hu hR hx hxa hui
    · exact XE.of_steps (steps_SSu u R x) (XE.nf _ h34 (hrec R x hr hR hx))
    · have hsp : spineY (.app u R) = true := by simp [spineY, hu, hR]
      exact XE.of_steps (steps_SSu u R x) (XE.na h34 (hrec _ x hr hsp hx))
  · cases he

theorem eaStep_sound {ρ σ : Nat} {rec : Tm → Tm → Bool} (hrec : RecOK ρ σ rec) {t x : Tm}
    (ht : spineY t = true) (hx : noC x = true) (he : eaStep σ rec t x = true) : XE ρ σ (.app t x) := by
  unfold eaStep at he
  split at he
  · -- S R x: R at s1, spine-holed
    rename_i R
    have hR : spineY R = true := by simpa [spineY, noC] using ht
    exact XE.s1 _ (XE.spine hR)
  · rename_i a R _
    simp only [spineY, Bool.and_eq_true] at ht
    obtain ⟨ha, hR⟩ := ht
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    rcases he with (h34 | hh) | ⟨⟨h67, h34⟩, hr⟩
    · -- BEKW(a₁) = 34: `a₁ R` has no hnf, Lemma N
      by_cases hσ : σ < 35
      · have e : stG σ (.app a R) = 34 := by
          simp only [stG, stG_noC σ ha, h34]; exact d34 _ (stG_lt hσ R)
        exact XE.nf _ e (XE.spine (by simp [spineY, ha, hR]))
      · exact XE.of_big (by omega) _
    · exact eaHead_sound hrec ha hR hx hh
    · -- H(a₁) ∈ {6, 7}: a₁ ⟶* S S u', the nf route
      have pa := pure_of_noC ha
      have hsu : ∃ u, C45.GT.Steps a (.app SS u) := by
        rcases h67 with e | e
        · obtain ⟨u, hs, _⟩ := (C45.q67 a pa).1 e; exact ⟨u, hs⟩
        · obtain ⟨u, hs, _⟩ := (C45.q67 a pa).2 e; exact ⟨u, hs⟩
      obtain ⟨u, hs⟩ := hsu
      exact XE.of_steps (hs.congL.congL.trans (steps_SSu u R x)) (XE.nf _ h34 (hrec R x hr hR hx))
  · cases he

/-- **Theorem EA** [kernel] (R51 §3): EA(`t`, `x`) ⇒ `t x` exposed, for spine-holed `t` and constant-free `x`. -/
theorem eaF_sound {ρ σ : Nat} : ∀ n : Nat, RecOK ρ σ (eaF σ n)
  | 0 => fun _ _ he _ _ => by simp [eaF] at he
  | n + 1 => fun t x he ht hx => by
    simp only [eaF, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    rcases he with ⟨h1, hl⟩ | he
    · exact XE.of_exp (C43P.lemmaL_live h1 hl)
    · exact eaStep_sound (eaF_sound n) ht hx he

theorem ea_sound {ρ σ : Nat} {t x : Tm} (he : ea σ t x = true) (ht : spineY t = true) (hx : noC x = true) :
    XE ρ σ (.app t x) :=
  eaF_sound _ t x he ht hx

-- ## The stratum P*A

/-- **P*A** (R51 §2.4 + §3) on one-`Y` terms, bottom-up along the hole path. -/
def pA (σ : Nat) : Tm → Bool
  | .S => false
  | .c b => b
  | .app f x =>
    (countY (.app f x) == 1 && live (h (.app f x))) ||
      (noC f && spineY x) ||
      (noC f && (h f != 10 || st (toTerm f) == 34) && pA σ x) ||
      (noC x && pA σ f && stG σ f == 34) ||
      (noC x && spineY f && ea σ f x)

/-- **Theorem P*A** [kernel]: a one-`Y` term in P*A is exposed, for every class with BEKW state `σ`. -/
theorem pA_sound {ρ σ : Nat} : ∀ t : Tm, pA σ t = true → XE ρ σ t
  | .S, hp => by simp [pA] at hp
  | .c b, hp => XE.spine (by simpa [pA, spineY] using hp)
  | .app f x, hp => by
    simp only [pA, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hp
    rcases hp with (((⟨h1, hl⟩ | ⟨hf, hs⟩) | ⟨⟨hf, hc⟩, hx⟩) | ⟨⟨hx, hf⟩, h34⟩) | ⟨⟨hx, hs⟩, he⟩
    · exact XE.of_exp (C43P.lemmaL_live h1 hl)
    · exact XE.spine (by simp [spineY, hf, hs])
    · exact transferX hf (pA_sound x hx) hc
    · exact XE.nf _ h34 (pA_sound f hf)
    · exact ea_sound he hs hx

/-- **P*A on one-hole contexts** (decidable; `σ` = BEKW state of the class: 24 for P1/P2, 23 for P3, 25 for P4). -/
def inPStarA (σ : Nat) (C : Ctx) : Bool := pA σ (C45.emb C)

theorem exposed_of_inPStarA {ρ σ : Nat} {C : Ctx} (hP : inPStarA σ C = true) : XE ρ σ (C45.emb C) :=
  pA_sound _ hP

/-- **C43 on P*A** [kernel]: a P*A context separates any two distinct normal K-free fillers of equal right-spine
height and BEKW state `σ`. -/
theorem not_joinable_of_inPStarA {σ : Nat} {τ₁ τ₂ : Term} (hk₁ : KFree τ₁) (hk₂ : KFree τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hne : τ₁ ≠ τ₂) (hs₁ : st τ₁ = σ) (hs₂ : st τ₂ = σ) (hrh : rh τ₁ = rh τ₂) {C : Ctx}
    (hP : inPStarA σ C = true) : ¬ Joinable (fill C τ₁) (fill C τ₂) := by
  have c₁ : Cls (rh τ₁) σ τ₁ := ⟨hk₁, anchored_of_normal hk₁ hn₁, rfl, hs₁⟩
  have c₂ : Cls (rh τ₁) σ τ₂ := ⟨hk₂, anchored_of_normal hk₂ hn₂, hrh.symm, hs₂⟩
  exact not_joinable_of_XE c₁ c₂ hn₁ hn₂ hne (exposed_of_inPStarA hP)

/-- P*A contexts are H-rejected [kernel] (exposure separates the twins, acceptance joins them). -/
theorem inPStarA_rejected {σ : Nat} {τ₁ τ₂ : Term} (tp : C43P.TwinPair τ₁ τ₂) (hs₁ : st τ₁ = σ) (hs₂ : st τ₂ = σ)
    (hrh : rh τ₁ = rh τ₂) {C : Ctx} (hP : inPStarA σ C = true) : CertAut.Hacc C = false := by
  cases hH : CertAut.Hacc C with
  | false => rfl
  | true =>
    exact absurd (C45.joinable_of_Hacc tp.app hH)
      (not_joinable_of_inPStarA tp.k₁ tp.k₂ tp.n₁ tp.n₂ tp.ne hs₁ hs₂ hrh hP)

/-- **C43 on L(H) ∪ P ∪ P*A** [kernel]: on contexts that H accepts, that are in P (any number of holes) or in P*A,
the twin fillings join iff H accepts. -/
theorem joinable_iff_Hacc_on' {σ : Nat} {τ₁ τ₂ : Term} (tp : C43P.TwinPair τ₁ τ₂) (hs₁ : st τ₁ = σ)
    (hs₂ : st τ₂ = σ) (hrh : rh τ₁ = rh τ₂) {C : Ctx}
    (hC : CertAut.Hacc C = true ∨ C43P.inPM C = true ∨ inPStarA σ C = true) :
    Joinable (fill C τ₁) (fill C τ₂) ↔ CertAut.Hacc C = true := by
  rcases hC with hH | hP | hP
  · exact ⟨fun _ => hH, fun _ => C45.joinable_of_Hacc tp.app hH⟩
  · exact C43P.joinable_iff_Hacc_on tp (Or.inr hP)
  · have hn := not_joinable_of_inPStarA tp.k₁ tp.k₂ tp.n₁ tp.n₂ tp.ne hs₁ hs₂ hrh hP
    exact ⟨fun hj => absurd hj hn, fun hH => absurd (C45.joinable_of_Hacc tp.app hH) hn⟩

end SpineHole
