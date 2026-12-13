--! # Stage 513: final-hit exposure (XE-FH) and Lemma S under rh-SUF — P*A without rh-EQ for every twin pair
-- R59 (`docs/rta97-r59-recon-2026-12-13.md` §3.2, Lemma S and the kernel caveat) on paper; here in the kernel.
--
-- SpineHole's exposure `XE ρ σ` fixes the filler class `Cls ρ σ` (one right-spine height `ρ`), so a pair with
-- `rh τ₁ ≠ rh τ₂` is in two classes and `TwinEQ.not_joinable_of_XE` needs rh-EQ. Here:
--
-- * **XE-FH** (`XEFH σ t`): a reduct `D` of the one-`Y` term `t`, a **filler-independent prefix** `β` and a fixed
--   `Y`-ended `E` (`ySpine E`: the right-spine leaf of `E` is a constant) with `extract β (fillG τ D) = fillG τ E` for
--   every filler `τ` of the class `ClsFH σ` (K-free, anchored, BEKW state `σ`, shape `S a b`; **any** right-spine
--   height). The final token `node ρ` is chosen per pair: the address is `β ++ [node ρ]`.
-- * **Lemma S** (`not_joinable_of_XEFH`, R59 §3.2): an XE-FH context separates two distinct normal class members
--   unless one is a proper right-spine node of the other, i.e. under **rh-SUF** (`RhSuf`). Take `ρ = min(rh τ₁, rh τ₂)`:
--   `node ρ` reads the lower filler itself on its side and the node of the other filler's right spine at height `ρ` on
--   the other (`nodeAt_fillG`); rh-SUF says they differ. rh-EQ implies rh-SUF (`rhSuf_of_rh_eq`).
-- * **P*A is shape-free XE-FH** (`pA_soundFH`): every exposure route of `SpineHole.pA_sound` has the final-hit shape (structural
--   exposure `sx` ends at the hole, `XE.spine` and the node route end at `node ρ` on a spine-holed `R`; every other
--   token is `s1` / `s2` / `sc` / `nf` / `na` or a `node` at a filler-independent height). The proofs replay
--   SpineHole's §§"Token rules"–"P*A" with `XEFH0` in place of `XE`.
-- * **Shape-free XE-FH** (`XEFH0`, class `ClsFH0`: no shape): P*A routes satisfy it (`pA_soundFH`), and it implies
--   `XEFH` (`XEFH0.toXEFH`). The shape `S a b` stays in `XEFH`'s class for the future C49-FH → XE-FH link (a `node`
--   token passing a head `Y` reads `headOk τ`, which depends on τ's shape); no proof here uses it.
-- * **Twin forms** (`TwinPair.not_joinable_of_XEFH0`, `not_joinable_of_inPStarA_FH`, `inPStarA_rejected_FH`,
--   `joinable_iff_Hacc_on_FH`): TwinEQ's st-free P*A lemmas with `rh τ₁ = rh τ₂` replaced by rh-SUF, for **every**
--   twin pair (no shape hypothesis); they subsume the rh-EQ forms (`not_joinable_of_inPStarA_of_rh_eq`).
--   `TwinPair.not_joinable_of_XEFH` (shape class) needs `S a b` sides. Non-vacuity at state 13 (`t13_separated`,
--   heights 2 ≠ 3) and a negative case (`t13_not_rhSuf`).
--
-- Not here: C49 in final-hit form (C49-FH, open, R59 §3.1) and rh-SUF itself (C60, open; R59 proves it on paper only
-- for all-`S a` suffix layers). Lemma S itself is unconditional (rh-SUF is its hypothesis); its use for C47 is
-- conditional on both.
import CombinatorCalculusPlayground.Universality.TwinEQ
import CombinatorCalculusPlayground.Census.Eval

open Term

namespace TwinFinalHit

open C45 (Tm Y Pure countY h SS pure_app h_mem_S0 S0)
open C43P (noC toTerm fillG fillG_noC fillG_steps fillG_emb Exp live)
open SpineBottom (rh nodeAt anchored headOk Tok extract)
open HnfAut (st d)
open SpineHole (stG st_fillG stG_noC stG_lt d34 kfree_fillG pure_of_noC toTerm_kfree spineY isS eaHead eaStep eaF ea
  pA inPStarA steps_SSu)

-- ## 1. The class, `Y`-ended terms, XE-FH

/-- **The shape-free final-hit class** at BEKW state `σ`: K-free, anchored, state `σ` (no right-spine height). -/
structure ClsFH0 (σ : Nat) (τ : Term) : Prop where
  kf : KFree τ
  an : anchored τ = true
  hst : st τ = σ

/-- the shape `S a b`. -/
def IsSab (τ : Term) : Prop := ∃ a b, τ = .app (.app .S a) b

/-- **The final-hit class** at BEKW state `σ`: `ClsFH0` plus the shape `S a b` (R59 §3.2; the class meant for the
C49-FH link, where a `node` token passing a head `Y` reads `headOk τ`, which depends on the shape of `τ`). -/
structure ClsFH (σ : Nat) (τ : Term) : Prop extends ClsFH0 σ τ where
  sab : IsSab τ

/-- the right-spine leaf is a constant (`Y`-ended). -/
def ySpine : Tm → Bool
  | .S => false
  | .c _ => true
  | .app _ x => ySpine x

theorem ySpine_of_spineY : ∀ {t : Tm}, spineY t = true → ySpine t = true
  | .S, h => by simp [spineY] at h
  | .c _, _ => rfl
  | .app _ x, h => by
    simp only [spineY, Bool.and_eq_true] at h
    exact ySpine_of_spineY (t := x) h.2

/-- **Final-hit exposure** (XE-FH, R59 §3.2): a reduct `D`, a filler-independent prefix `β` and a `Y`-ended `E` such
that `β` extracts `E`'s filling from `D`'s filling, for every member of the class `ClsFH σ` (shape `S a b`). -/
def XEFH (σ : Nat) (t : Tm) : Prop :=
  ∃ D E : Tm, ∃ β : List Tok, C45.GT.Steps t D ∧ ySpine E = true ∧
    ∀ τ, ClsFH σ τ → extract β (fillG τ D) = some (fillG τ E)

/-- **Shape-free XE-FH**: the same for every member of `ClsFH0 σ` (any shape). Stronger than `XEFH`; P*A routes
satisfy it (`pA_soundFH`). -/
def XEFH0 (σ : Nat) (t : Tm) : Prop :=
  ∃ D E : Tm, ∃ β : List Tok, C45.GT.Steps t D ∧ ySpine E = true ∧
    ∀ τ, ClsFH0 σ τ → extract β (fillG τ D) = some (fillG τ E)

/-- shape-free XE-FH implies XE-FH. -/
theorem XEFH0.toXEFH {σ : Nat} {t : Tm} (h : XEFH0 σ t) : XEFH σ t :=
  let ⟨D, E, β, hs, hE, hA⟩ := h
  ⟨D, E, β, hs, hE, fun τ c => hA τ c.toClsFH0⟩

theorem XEFH0.of_steps {σ : Nat} {t u : Tm} (hs : C45.GT.Steps t u) (hu : XEFH0 σ u) : XEFH0 σ t :=
  let ⟨D, E, β, h1, hE, h2⟩ := hu
  ⟨D, E, β, hs.trans h1, hE, h2⟩

/-- an empty class (`σ ≥ 35`) makes XE-FH vacuous. -/
theorem XEFH0.of_big {σ : Nat} (hσ : 35 ≤ σ) (t : Tm) : XEFH0 σ t :=
  ⟨t, Y, [], .refl t, rfl, fun τ c => absurd (c.hst ▸ HnfAut.st_lt τ) (by omega)⟩

/-- structural exposure (`sx`) is final-hit exposure (`E = Y`). -/
theorem XEFH0.of_exp {σ : Nat} {t : Tm} (h : Exp t) : XEFH0 σ t := by
  obtain ⟨D, hs, hD⟩ := h
  obtain ⟨A, hA⟩ := C43P.sx_addr hD
  exact ⟨D, Y, A, hs, rfl, fun τ _ => hA τ⟩

/-- a spine-holed term is final-hit exposed with the empty prefix. -/
theorem XEFH0.spine {σ : Nat} {t : Tm} (hs : spineY t = true) : XEFH0 σ t :=
  ⟨t, t, [], .refl t, ySpine_of_spineY hs, fun _ _ => rfl⟩

-- ## 2. Token rules

theorem XEFH0.sc {σ : Nat} {t : Tm} (h : XEFH0 σ t) : XEFH0 σ (.app .S t) := by
  obtain ⟨D, E, β, hs, hE, hA⟩ := h
  exact ⟨.app .S D, E, .sc :: β, hs.congR, hE, fun τ c => by
    simp only [extract, SpineBottom.tok, SpineBottom.tokSc, fillG]; exact hA τ c⟩

theorem XEFH0.s2 {σ : Nat} {t : Tm} (u : Tm) (h : XEFH0 σ t) : XEFH0 σ (.app (.app .S u) t) := by
  obtain ⟨D, E, β, hs, hE, hA⟩ := h
  exact ⟨.app (.app .S u) D, E, .s2 :: β, hs.congR, hE, fun τ c => by
    simp only [extract, SpineBottom.tok, SpineBottom.tokS2, fillG]; exact hA τ c⟩

theorem XEFH0.s1 {σ : Nat} {t : Tm} (c : Tm) (h : XEFH0 σ t) : XEFH0 σ (.app (.app .S t) c) := by
  obtain ⟨D, E, β, hs, hE, hA⟩ := h
  exact ⟨.app (.app .S D) c, E, .s1 :: β, hs.congR.congL, hE, fun τ hc => by
    simp only [extract, SpineBottom.tok, SpineBottom.tokS1, fillG]; exact hA τ hc⟩

theorem XEFH0.na {σ : Nat} {P t : Tm} (hP : stG σ P = 34) (h : XEFH0 σ t) : XEFH0 σ (.app P t) := by
  obtain ⟨D, E, β, hs, hE, hA⟩ := h
  refine ⟨.app P D, E, .na :: β, hs.congR, hE, fun τ c => ?_⟩
  have e : st (fillG τ P) = 34 := by rw [st_fillG, c.hst, hP]
  simp only [extract, SpineBottom.tok, SpineBottom.tokNa, fillG, e, if_true]
  exact hA τ c

theorem XEFH0.nf {σ : Nat} {t : Tm} (x : Tm) (ht : stG σ t = 34) (h : XEFH0 σ t) : XEFH0 σ (.app t x) := by
  obtain ⟨D, E, β, hs, hE, hA⟩ := h
  refine ⟨.app D x, E, .nf :: β, hs.congL, hE, fun τ c => ?_⟩
  have e : st (fillG τ D) = 34 := by
    rw [HnfAut.st_steps (kfree_fillG c.kf t) (fillG_steps hs), st_fillG, c.hst, ht]
  simp only [extract, SpineBottom.tok, SpineBottom.tokNf, fillG, e, if_true]
  exact hA τ c

theorem XEFH0.viaSS {σ : Nat} {A : Tm} (u : Tm) (h : XEFH0 σ A) : XEFH0 σ (.app (.app SS u) A) :=
  XEFH0.of_steps (.single (.S_red _ _ _)) (XEFH0.s1 _ h)

/-- **Generalized Transfer, final-hit form** (the proof of `SpineHole.transferX`). -/
theorem transferFH {σ : Nat} {a A : Tm} (ha0 : noC a = true) (hA : XEFH0 σ A)
    (ha : h a ≠ 10 ∨ st (toTerm a) = 34) : XEFH0 σ (.app a A) := by
  have pa := pure_of_noC ha0
  rcases ha with ha | ha
  · have hm := h_mem_S0 pa
    simp only [S0, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with e | e | e | e | e | e | e | e
    · rw [C45.q0 pa e]; exact XEFH0.sc hA
    · rw [C45.q2 pa e]; exact XEFH0.s2 _ hA
    · rw [C45.q5 pa e]; exact XEFH0.s2 _ hA
    · obtain ⟨u, hsu, _⟩ := (C45.q67 a pa).1 e
      exact XEFH0.of_steps hsu.congL (XEFH0.viaSS u hA)
    · obtain ⟨u, hsu, _⟩ := (C45.q67 a pa).2 e
      exact XEFH0.of_steps hsu.congL (XEFH0.viaSS u hA)
    · rcases C45.q8 pa e with ⟨u, rfl, _⟩ | ⟨u, rfl, _⟩
      · exact XEFH0.s2 _ hA
      · exact XEFH0.viaSS u hA
    · obtain ⟨u, rfl, _⟩ := C45.q9 pa e
      exact XEFH0.s2 _ hA
    · exact absurd e ha
  · exact XEFH0.na (by rw [stG_noC σ ha0]; exact ha) hA

-- ## 3. Lemma A and P*A, final-hit form

/-- the node route of `S S u R x ⟶² R x (u R x)`, final-hit form: prefix `[node (rh x + 1), s1]` (or
`[node (rh x + 1), nf, na]`) extracts the spine-holed `R`. -/
theorem node_routeFH {σ : Nat} {u R x : Tm} (hu : noC u = true) (hR : spineY R = true) (hx : noC x = true)
    (hxa : anchored (toTerm x) = true) (hui : isS u = true ∨ st (toTerm u) = 34) :
    XEFH0 σ (.app (.app (.app (.app .S .S) u) R) x) := by
  refine XEFH0.of_steps (steps_SSu u R x) ?_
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
    refine ⟨_, R, [.node (rh (toTerm x) + 1), .s1], .refl _, ySpine_of_spineY hR, fun τ c => ?_⟩
    simp only [fillG, fillG_noC hx]
    simp only [extract, SpineBottom.tok, SpineBottom.tokNode, top, anchored, headOk, hxa, Bool.and_self,
      if_true, SpineBottom.tokS1]
  · refine ⟨_, R, [.node (rh (toTerm x) + 1), .nf, .na], .refl _, ySpine_of_spineY hR, fun τ c => ?_⟩
    have hk : KFree (Term.app (toTerm u) (fillG τ R)) := KFree.app (toTerm_kfree u) (kfree_fillG c.kf R)
    have e34 : st (Term.app (toTerm u) (fillG τ R)) = 34 := by
      simp only [HnfAut.st, h34]; exact d34 _ (HnfAut.st_lt _)
    have hh : headOk (Term.app (toTerm u) (fillG τ R)) = true := SpineBottom.headOk_of_st hk e34
    simp only [fillG, fillG_noC hx, fillG_noC hu]
    simp only [extract, SpineBottom.tok, SpineBottom.tokNode, top, anchored, hh, hxa, Bool.and_self, if_true,
      SpineBottom.tokNf, e34, SpineBottom.tokNa, h34]

/-- the soundness hypothesis on the recursion, final-hit form. -/
def RecOKFH (σ : Nat) (rec : Tm → Tm → Bool) : Prop :=
  ∀ t x, rec t x = true → spineY t = true → noC x = true → XEFH0 σ (.app t x)

theorem eaHead_soundFH {σ : Nat} {rec : Tm → Tm → Bool} (hrec : RecOKFH σ rec) {a R x : Tm}
    (ha : noC a = true) (hR : spineY R = true) (hx : noC x = true) (he : eaHead σ rec a R x = true) :
    XEFH0 σ (.app (.app a R) x) := by
  unfold eaHead at he
  split at he
  · exact XEFH0.of_steps (.single (.S_red _ _ _)) (XEFH0.s2 _ (hrec R x he hR hx))
  · exact XEFH0.of_steps (.tail (.S_red _ _ _) (.single (.S_red _ _ _))) (XEFH0.s1 _ (hrec R x he hR hx))
  · rename_i u _ _
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at he
    have hu : noC u = true := by simpa [noC] using ha
    exact XEFH0.of_steps (.single (.S_red _ _ _))
      (transferFH (by simp [noC, hu, hx]) (hrec R x he.1 hR hx) he.2)
  · rename_i u
    have hu : noC u = true := by simpa [noC] using ha
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    rcases he with ⟨hxa, hui⟩ | ⟨h34, hr | hr⟩
    · exact node_routeFH hu hR hx hxa hui
    · exact XEFH0.of_steps (steps_SSu u R x) (XEFH0.nf _ h34 (hrec R x hr hR hx))
    · have hsp : spineY (.app u R) = true := by simp [spineY, hu, hR]
      exact XEFH0.of_steps (steps_SSu u R x) (XEFH0.na h34 (hrec _ x hr hsp hx))
  · cases he

theorem eaStep_soundFH {σ : Nat} {rec : Tm → Tm → Bool} (hrec : RecOKFH σ rec) {t x : Tm}
    (ht : spineY t = true) (hx : noC x = true) (he : eaStep σ rec t x = true) : XEFH0 σ (.app t x) := by
  unfold eaStep at he
  split at he
  · rename_i R
    have hR : spineY R = true := by simpa [spineY, noC] using ht
    exact XEFH0.s1 _ (XEFH0.spine hR)
  · rename_i a R _
    simp only [spineY, Bool.and_eq_true] at ht
    obtain ⟨ha, hR⟩ := ht
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    rcases he with (h34 | hh) | ⟨⟨h67, h34⟩, hr⟩
    · by_cases hσ : σ < 35
      · have e : stG σ (.app a R) = 34 := by
          simp only [stG, stG_noC σ ha, h34]; exact d34 _ (stG_lt hσ R)
        exact XEFH0.nf _ e (XEFH0.spine (by simp [spineY, ha, hR]))
      · exact XEFH0.of_big (by omega) _
    · exact eaHead_soundFH hrec ha hR hx hh
    · have pa := pure_of_noC ha
      have hsu : ∃ u, C45.GT.Steps a (.app SS u) := by
        rcases h67 with e | e
        · obtain ⟨u, hs, _⟩ := (C45.q67 a pa).1 e; exact ⟨u, hs⟩
        · obtain ⟨u, hs, _⟩ := (C45.q67 a pa).2 e; exact ⟨u, hs⟩
      obtain ⟨u, hs⟩ := hsu
      exact XEFH0.of_steps (hs.congL.congL.trans (steps_SSu u R x)) (XEFH0.nf _ h34 (hrec R x hr hR hx))
  · cases he

theorem eaF_soundFH {σ : Nat} : ∀ n : Nat, RecOKFH σ (eaF σ n)
  | 0 => fun _ _ he _ _ => by simp [eaF] at he
  | n + 1 => fun t x he ht hx => by
    simp only [eaF, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    rcases he with ⟨h1, hl⟩ | he
    · exact XEFH0.of_exp (C43P.lemmaL_live h1 hl)
    · exact eaStep_soundFH (eaF_soundFH n) ht hx he

/-- **Theorem P*A, final-hit form** [kernel]: a one-`Y` term in P*A is XE-FH exposed (every right-spine height). -/
theorem pA_soundFH {σ : Nat} : ∀ t : Tm, pA σ t = true → XEFH0 σ t
  | .S, hp => by simp [pA] at hp
  | .c b, hp => XEFH0.spine (by simpa [pA, spineY] using hp)
  | .app f x, hp => by
    simp only [pA, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hp
    rcases hp with (((⟨h1, hl⟩ | ⟨hf, hs⟩) | ⟨⟨hf, hc⟩, hx⟩) | ⟨⟨hx, hf⟩, h34⟩) | ⟨⟨hx, hs⟩, he⟩
    · exact XEFH0.of_exp (C43P.lemmaL_live h1 hl)
    · exact XEFH0.spine (by simp [spineY, hf, hs])
    · exact transferFH hf (pA_soundFH x hx) hc
    · exact XEFH0.nf _ h34 (pA_soundFH f hf)
    · exact eaF_soundFH _ f x he hs hx

theorem exposedFH_of_inPStarA {σ : Nat} {C : Ctx} (hP : inPStarA σ C = true) : XEFH0 σ (C45.emb C) :=
  pA_soundFH _ hP

-- ## 4. Lemma S: the final hit separates under rh-SUF

/-- **rh-SUF** for a pair (R59 §3.2, C60): neither side is a right-spine node of the other (for distinct sides: a
proper one). -/
def RhSuf (τ₁ τ₂ : Term) : Prop := nodeAt (rh τ₁) τ₂ ≠ some τ₁ ∧ nodeAt (rh τ₂) τ₁ ≠ some τ₂

/-- **rh-EQ ⇒ rh-SUF** for distinct sides. -/
theorem rhSuf_of_rh_eq {τ₁ τ₂ : Term} (hne : τ₁ ≠ τ₂) (hrh : rh τ₁ = rh τ₂) : RhSuf τ₁ τ₂ := by
  refine ⟨?_, ?_⟩
  · rw [hrh, SpineBottom.nodeAt_self]; exact fun e => hne (Option.some.inj e).symm
  · rw [← hrh, SpineBottom.nodeAt_self]; exact fun e => hne (Option.some.inj e)

theorem rh_le_fillG {τ : Term} : ∀ {E : Tm}, ySpine E = true → rh τ ≤ rh (fillG τ E)
  | .S, h => by simp [ySpine] at h
  | .c _, _ => Nat.le_refl _
  | .app _ x, h => by
    have := rh_le_fillG (τ := τ) (E := x) h
    simp only [fillG, rh]; omega

/-- below the filler's height, the right spine of a `Y`-ended filling is the filler's. -/
theorem nodeAt_fillG {τ : Term} {j : Nat} (hj : j ≤ rh τ) : ∀ {E : Tm}, ySpine E = true →
    nodeAt j (fillG τ E) = nodeAt j τ
  | .S, h => by simp [ySpine] at h
  | .c _, _ => rfl
  | .app _ x, h => by
    have hle := rh_le_fillG (τ := τ) (E := x) h
    simp only [fillG]
    rw [SpineBottom.nodeAt_app_lt (by omega)]
    exact nodeAt_fillG hj (E := x) h

theorem nodeAt_exists : ∀ {j : Nat} {t : Term}, j ≤ rh t → ∃ n, nodeAt j t = some n
  | j, .app f x, hj => by
    by_cases e : rh x + 1 = j
    · exact ⟨.app f x, by simp only [nodeAt, e, if_true]⟩
    · simp only [rh] at hj
      obtain ⟨n, hn⟩ := nodeAt_exists (j := j) (t := x) (by omega)
      exact ⟨n, by simp only [nodeAt, e, if_false, hn]⟩
  | j, .S, hj => ⟨.S, by simp only [rh] at hj; simp [nodeAt, Nat.le_zero.mp hj]⟩
  | j, .K, hj => ⟨.K, by simp only [rh] at hj; simp [nodeAt, Nat.le_zero.mp hj]⟩

theorem nodeAt_normal : ∀ {j : Nat} {t n : Term}, NormalForm t → nodeAt j t = some n → NormalForm n
  | j, .app f x, n, hn, h => by
    simp only [nodeAt] at h
    split at h
    · cases h; exact hn
    · exact nodeAt_normal (SpineHole.normal_appR hn) h
  | j, .S, n, hn, h => by
    simp only [nodeAt] at h; split at h
    · cases h; exact hn
    · cases h
  | j, .K, n, hn, h => by
    simp only [nodeAt] at h; split at h
    · cases h; exact hn
    · cases h

theorem extract_append : ∀ (β γ : List Tok) (t : Term),
    extract (β ++ γ) t = match extract β t with | some u => extract γ u | none => none
  | [], γ, t => by simp only [List.nil_append, extract]
  | k :: β, γ, t => by
    simp only [List.cons_append, extract]
    cases SpineBottom.tok k t with
    | none => rfl
    | some u => exact extract_append β γ u

/-- the final hit `node j`, `j ≤ rh τ`, on the filling of a `Y`-ended `E` reads the node of `τ` at height `j`. -/
theorem extract_final {τ n : Term} {β : List Tok} {D E : Tm} {j : Nat} (hj : j ≤ rh τ) (hE : ySpine E = true)
    (hA : extract β (fillG τ D) = some (fillG τ E)) (hn : nodeAt j τ = some n) (ha : anchored n = true) :
    extract (β ++ [.node j]) (fillG τ D) = some n := by
  rw [extract_append, hA]
  simp only [extract, SpineBottom.tok, SpineBottom.tokNode, nodeAt_fillG hj hE, hn, ha, if_true]

/-- **Lemma S, core** [kernel]: given one prefix `β` extracting a `Y`-ended `E`'s filling from both fillings of a reduct
`D` of `C`, `rh τ₁ ≤ rh τ₂` and `τ₁` not the node of `τ₂` at height `rh τ₁` ⇒ the fillings of `C` do not join. -/
theorem not_joinable_of_final_le {τ₁ τ₂ : Term} (k₁ : KFree τ₁) (k₂ : KFree τ₂) (a₁ : anchored τ₁ = true)
    (hn₁ : NormalForm τ₁) (hn₂ : NormalForm τ₂) (hle : rh τ₁ ≤ rh τ₂) (hsuf : nodeAt (rh τ₁) τ₂ ≠ some τ₁)
    {C : Ctx} {D E : Tm} {β : List Tok} (hs : C45.GT.Steps (C45.emb C) D) (hyE : ySpine E = true)
    (hA₁ : extract β (fillG τ₁ D) = some (fillG τ₁ E)) (hA₂ : extract β (fillG τ₂ D) = some (fillG τ₂ E)) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) := by
  have s₁ := fillG_steps (τ := τ₁) hs
  have s₂ := fillG_steps (τ := τ₂) hs
  rw [fillG_emb] at s₁ s₂
  obtain ⟨n, hn⟩ := nodeAt_exists (t := τ₂) hle
  have nn : NormalForm n := nodeAt_normal hn₂ hn
  have an : anchored n = true := SpineHole.anchored_of_normal (SpineBottom.nodeAt_kfree k₂ hn) nn
  have e₁ := extract_final (Nat.le_refl _) hyE hA₁ (SpineBottom.nodeAt_self τ₁) a₁
  have e₂ := extract_final hle hyE hA₂ hn an
  exact SpineBottom.not_joinable_of_extract (SpineBottom.kfree_fill k₁ C) (SpineBottom.kfree_fill k₂ C) s₁ s₂
    e₁ e₂ hn₁ nn (fun e => hsuf (e ▸ hn))

/-- **Lemma S, both orders**: the core under rh-SUF. -/
theorem not_joinable_of_final {τ₁ τ₂ : Term} (k₁ : KFree τ₁) (k₂ : KFree τ₂) (a₁ : anchored τ₁ = true)
    (a₂ : anchored τ₂ = true) (hn₁ : NormalForm τ₁) (hn₂ : NormalForm τ₂) (hsuf : RhSuf τ₁ τ₂)
    {C : Ctx} {D E : Tm} {β : List Tok} (hs : C45.GT.Steps (C45.emb C) D) (hyE : ySpine E = true)
    (hA₁ : extract β (fillG τ₁ D) = some (fillG τ₁ E)) (hA₂ : extract β (fillG τ₂ D) = some (fillG τ₂ E)) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) := by
  rcases Nat.le_total (rh τ₁) (rh τ₂) with hle | hle
  · exact not_joinable_of_final_le k₁ k₂ a₁ hn₁ hn₂ hle hsuf.1 hs hyE hA₁ hA₂
  · exact fun hj => not_joinable_of_final_le k₂ k₁ a₂ hn₂ hn₁ hle hsuf.2 hs hyE hA₂ hA₁ hj.symm

/-- **Lemma S** [kernel] (R59 §3.2): an XE-FH context separates two normal members of the final-hit class (shape
`S a b`) under rh-SUF (no right-spine height hypothesis). -/
theorem not_joinable_of_XEFH {σ : Nat} {τ₁ τ₂ : Term} (c₁ : ClsFH σ τ₁) (c₂ : ClsFH σ τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hsuf : RhSuf τ₁ τ₂) {C : Ctx} (hE : XEFH σ (C45.emb C)) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) := by
  obtain ⟨D, E, β, hs, hyE, hA⟩ := hE
  exact not_joinable_of_final c₁.kf c₂.kf c₁.an c₂.an hn₁ hn₂ hsuf hs hyE (hA τ₁ c₁) (hA τ₂ c₂)

/-- **Lemma S, shape-free** [kernel]: the same for shape-free XE-FH and any two normal members of `ClsFH0 σ`. -/
theorem not_joinable_of_XEFH0 {σ : Nat} {τ₁ τ₂ : Term} (c₁ : ClsFH0 σ τ₁) (c₂ : ClsFH0 σ τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hsuf : RhSuf τ₁ τ₂) {C : Ctx} (hE : XEFH0 σ (C45.emb C)) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) := by
  obtain ⟨D, E, β, hs, hyE, hA⟩ := hE
  exact not_joinable_of_final c₁.kf c₂.kf c₁.an c₂.an hn₁ hn₂ hsuf hs hyE (hA τ₁ c₁) (hA τ₂ c₂)

-- ## 5. Twin forms: TwinEQ's P*A lemmas under rh-SUF (no shape hypothesis)

/-- both sides of a twin pair are in the shape-free final-hit class of the pair's state. -/
theorem clsFH0_pair {τ₁ τ₂ : Term} (tp : C43P.TwinPair τ₁ τ₂) : ClsFH0 (st τ₁) τ₁ ∧ ClsFH0 (st τ₁) τ₂ :=
  ⟨⟨tp.k₁, SpineHole.anchored_of_normal tp.k₁ tp.n₁, rfl⟩,
    ⟨tp.k₂, SpineHole.anchored_of_normal tp.k₂ tp.n₂, tp.st_eq.symm⟩⟩

/-- **Lemma S for twin pairs, shape-free** [kernel]: shape-free XE-FH separates every twin pair under rh-SUF. -/
theorem _root_.C43P.TwinPair.not_joinable_of_XEFH0 {τ₁ τ₂ : Term} (tp : C43P.TwinPair τ₁ τ₂) (hsuf : RhSuf τ₁ τ₂)
    {C : Ctx} (hE : XEFH0 (st τ₁) (C45.emb C)) : ¬ Joinable (fill C τ₁) (fill C τ₂) :=
  TwinFinalHit.not_joinable_of_XEFH0 (clsFH0_pair tp).1 (clsFH0_pair tp).2 tp.n₁ tp.n₂ hsuf hE

/-- **Lemma S for twin pairs** [kernel]: XE-FH (class with the shape `S a b`) separates every twin pair whose sides
are both `S a b`, under rh-SUF. The shape hypotheses are needed only because `XEFH` quantifies over `S a b` fillers. -/
theorem _root_.C43P.TwinPair.not_joinable_of_XEFH {τ₁ τ₂ : Term} (tp : C43P.TwinPair τ₁ τ₂) (sh₁ : IsSab τ₁)
    (sh₂ : IsSab τ₂) (hsuf : RhSuf τ₁ τ₂) {C : Ctx} (hE : XEFH (st τ₁) (C45.emb C)) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) :=
  TwinFinalHit.not_joinable_of_XEFH ⟨(clsFH0_pair tp).1, sh₁⟩ ⟨(clsFH0_pair tp).2, sh₂⟩ tp.n₁ tp.n₂ hsuf hE

/-- **C43 on P*A under rh-SUF** [kernel] (`TwinEQ.not_joinable_of_inPStarA` with rh-EQ replaced by rh-SUF; every
twin pair, no shape hypothesis). -/
theorem not_joinable_of_inPStarA_FH {τ₁ τ₂ : Term} (tp : C43P.TwinPair τ₁ τ₂) (hsuf : RhSuf τ₁ τ₂) {C : Ctx}
    (hP : inPStarA (st τ₁) C = true) : ¬ Joinable (fill C τ₁) (fill C τ₂) :=
  tp.not_joinable_of_XEFH0 hsuf (exposedFH_of_inPStarA hP)

/-- **The rh-SUF form subsumes the rh-EQ form** [kernel]: `TwinEQ.not_joinable_of_inPStarA` re-derived through
`rhSuf_of_rh_eq`. -/
theorem not_joinable_of_inPStarA_of_rh_eq {τ₁ τ₂ : Term} (tp : C43P.TwinPair τ₁ τ₂) (hrh : rh τ₁ = rh τ₂) {C : Ctx}
    (hP : inPStarA (st τ₁) C = true) : ¬ Joinable (fill C τ₁) (fill C τ₂) :=
  not_joinable_of_inPStarA_FH tp (rhSuf_of_rh_eq tp.ne hrh) hP

/-- P*A contexts are H-rejected under rh-SUF [kernel]. -/
theorem inPStarA_rejected_FH {τ₁ τ₂ : Term} (tp : C43P.TwinPair τ₁ τ₂) (hsuf : RhSuf τ₁ τ₂) {C : Ctx}
    (hP : inPStarA (st τ₁) C = true) : CertAut.Hacc C = false := by
  cases hH : CertAut.Hacc C with
  | false => rfl
  | true => exact absurd (C45.joinable_of_Hacc tp.app hH) (not_joinable_of_inPStarA_FH tp hsuf hP)

/-- **C43 on L(H) ∪ P ∪ P*A under rh-SUF** [kernel] (`TwinEQ.joinable_iff_Hacc_on'` with rh-EQ replaced by rh-SUF;
every twin pair). -/
theorem joinable_iff_Hacc_on_FH {τ₁ τ₂ : Term} (tp : C43P.TwinPair τ₁ τ₂) (hsuf : RhSuf τ₁ τ₂) {C : Ctx}
    (hC : CertAut.Hacc C = true ∨ C43P.inPM C = true ∨ inPStarA (st τ₁) C = true) :
    Joinable (fill C τ₁) (fill C τ₂) ↔ CertAut.Hacc C = true := by
  rcases hC with hH | hP | hP
  · exact ⟨fun _ => hH, fun _ => C45.joinable_of_Hacc tp.app hH⟩
  · exact C43P.joinable_iff_Hacc_on tp (Or.inr hP)
  · have hn := not_joinable_of_inPStarA_FH tp hsuf hP
    exact ⟨fun hj => absurd hj hn, fun hH => absurd (C45.joinable_of_Hacc tp.app hH) hn⟩

-- ## 6. Non-vacuity: rh-SUF beyond rh-EQ at state 13 (review m1)

/-- `S S (S S S)`: state 13, right-spine height 2. -/
def t13a : Term := .app (.app .S .S) (.app (.app .S .S) .S)

/-- `S S (S (S S))`: state 13, right-spine height 3. -/
def t13b : Term := .app (.app .S .S) (.app .S (.app .S .S))

theorem t13_facts : st t13a = 13 ∧ st t13b = 13 ∧ rh t13a = 2 ∧ rh t13b = 3 ∧ RhSuf t13a t13b := by
  unfold RhSuf; decide

theorem t13a_normal : NormalForm t13a := stepOnce_none_normal rfl
theorem t13b_normal : NormalForm t13b := stepOnce_none_normal rfl

theorem t13_cls : ClsFH 13 t13a ∧ ClsFH 13 t13b :=
  ⟨⟨⟨(kFree_iff).1 rfl, by decide, by decide⟩, ⟨_, _, rfl⟩⟩, ⟨⟨(kFree_iff).1 rfl, by decide, by decide⟩, ⟨_, _, rfl⟩⟩⟩

/-- **Lemma S beyond rh-EQ** [kernel]: two normal `S a b` terms of state 13 with right-spine heights 2 ≠ 3 are
separated by the P*A contexts `S S S □` and `S S S S □` (rh-EQ fails, rh-SUF holds). -/
theorem t13_separated :
    ¬ Joinable (fill (.app (.app (.app .S .S) .S) .hole) t13a) (fill (.app (.app (.app .S .S) .S) .hole) t13b) ∧
    ¬ Joinable (fill (.app (.app (.app (.app .S .S) .S) .S) .hole) t13a)
      (fill (.app (.app (.app (.app .S .S) .S) .S) .hole) t13b) :=
  ⟨not_joinable_of_XEFH t13_cls.1 t13_cls.2 t13a_normal t13b_normal t13_facts.2.2.2.2
      (exposedFH_of_inPStarA (σ := 13) (by decide)).toXEFH,
    not_joinable_of_XEFH t13_cls.1 t13_cls.2 t13a_normal t13b_normal t13_facts.2.2.2.2
      (exposedFH_of_inPStarA (σ := 13) (by decide)).toXEFH⟩

/-- **rh-SUF fails where it should** [kernel]: `S S t13a` (state 13) has `t13a` as a proper right-spine node. -/
theorem t13_not_rhSuf : st (.app (.app .S .S) t13a) = 13 ∧ ¬ RhSuf t13a (.app (.app .S .S) t13a) := by
  unfold RhSuf; decide

end TwinFinalHit
