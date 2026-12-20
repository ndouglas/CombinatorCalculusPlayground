import CombinatorCalculusPlayground.Universality.OracleFree

/-!
# Stage 568 (R95): top termination for head reduction of S (Waldmann 1998, thesis ch. 7); Q10 and C91 with no hypotheses

Promoted from the reviewed R95 prototype (`probes/prototypes/stage568/TopTerm.lean`, review 0 B / 3 m, applied), plus
the reviewer's `rev_topTerm_of_oracle` and `rev_noInf` (here `topTerm_of_oracle`, `noInfRootChain`). Imports only
`Universality.OracleFree`; no existing module is edited.

Waldmann, *The Combinator S*, Dissertation Jena 1998, Part II ch. 7: Thm 7.3.6 (an infinite head reduction with
infinitely many root steps eventually has a root redex `S 𝒬 𝒬 𝒬`) and Thm 7.5.10 (from `𝒬 𝒬 𝒬` the root is rewritten
only finitely often). `𝒫` = the chains `S, S S, S (S S), …`; `𝒬` = all other S-terms. The only machine-checked fact in
the thesis proof is Def 7.5.2 (the complement of `ℛ` in `S * *`), a finite case split here (`classify`). The proof is
the thesis' hand argument, formalised.

Formulation. `TopAcc G b` — accessibility of the root-chain relation `(G, b) ↦ (p b, q b)` (whenever
`G ⟶h* S p q`) — is an inductive, constructive statement of top termination for head reduction (`noInfRootChain`).
Main results [kernel, axioms ⊆ [propext, Quot.sound]]:

* `topAcc : KFree (G b) → TopAcc G b` — head-reduction top termination; no hypotheses.
* `q10_iff : ∀ t, KFree t → (HnfAut.st t = 34 ↔ NoHnf t)` — BEKW Question 10 with no hypotheses (modulo only the R32
  transcription of BEKW's Fig. 14 table when read as a statement about BEKW's printed automaton); `q10_terms`,
  `q10_head_nn`; `c91`, `c91_witness` — R94's `q10_iff_top`, … with `TopTerm` discharged.
* `topTerm_of_oracle : HnfOracle → TopTerm`, `topTerm_of_markov : MarkovHead → TopTerm` — the library's `TopTerm`;
  every library `TopTerm` consumer also takes `HnfOracle`, so none remains conditional on `TopTerm`.
* `topTermNN` — `TopTerm` under `¬¬` per engine; an intermediate for the R94 chain only.
* Side result: `inQ_iff_qst` (a 4-state automaton recognises `𝒬`), unused by the above.

Proof structure (our arrangement of Waldmann's argument):
* `next_redex` (7.3.1/7.3.2): consecutive root redexes `S X Y Z`, `S X' Y' Z'` have `Z' = Y Z`, `Z ⊴ Y'` and
  (`X = S X'` or `Z ⊴ X'`).
* the 7.3 ladder `rx_any → rx_zApp → rx_yApp → rx_zQ → rx_good`: after ≤ 4 root steps the bottom is in `𝒬`; then
  `X` reaches `𝒬` or strips an `S` (finitely often), and `S X Y Z` with `X, Z ∈ 𝒬` goes to `𝒬 𝒬 𝒬`.
* `qqq_noHnf` (7.2.1, constructive: `𝒬𝒬𝒬` is closed under every step and has spine ≥ 3).
* `l3` … `l10` (7.5.3–7.5.10).
-/

set_option autoImplicit false

open Term

namespace R95

/-! ## Root-step accessibility -/

/-- `TopAcc G b`: every root chain from the engine `G b` is finite (accessibility of the root-step relation). -/
inductive TopAcc : Term → Term → Prop
  | intro (G b : Term) : (∀ p q, HeadSteps G (app (app S p) q) → TopAcc (app p b) (app q b)) → TopAcc G b

theorem TopAcc.inv {G b : Term} (h : TopAcc G b) {p q : Term} (hs : HeadSteps G (app (app S p) q)) :
    TopAcc (app p b) (app q b) := by
  cases h with | intro _ _ k => exact k p q hs

theorem no_headStep_S2 {p q u : Term} (h : HeadStep (app (app S p) q) u) : False := by
  cases h with | arg _ h => cases h with | arg _ h => cases h

/-- Head reduction to a head-normal term passes through every head reduct (determinism). -/
theorem headSteps_through {G G' w : Term} (h1 : HeadSteps G G') (hw : ∀ u, ¬ HeadStep w u) :
    HeadSteps G w → HeadSteps G' w := by
  induction h1 with
  | refl => exact id
  | tail s _ ih =>
    intro h2
    cases h2 with
    | refl => exact (hw _ s).elim
    | tail s' h2' => rw [HeadStep.det s s'] at ih; exact ih h2'

theorem hnf_unique {G p q p' q' : Term} (h1 : HeadSteps G (app (app S p) q))
    (h2 : HeadSteps G (app (app S p') q')) : p = p' ∧ q = q' := by
  have h := headSteps_through h1 (fun u hu => no_headStep_S2 hu) h2
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | tail s _ => exact (no_headStep_S2 s).elim

theorem TopAcc.of_headSteps {G G' b : Term} (hs : HeadSteps G G') (h : TopAcc G' b) : TopAcc G b :=
  TopAcc.intro G b fun _ _ h2 => h.inv (headSteps_through hs (fun _ hu => no_headStep_S2 hu) h2)

theorem TopAcc.of_headStep {G G' b : Term} (hs : HeadStep G G') (h : TopAcc G' b) : TopAcc G b :=
  TopAcc.of_headSteps (HeadSteps.tail hs (HeadSteps.refl _)) h

theorem TopAcc.of_root {p q b : Term} (h : TopAcc (app p b) (app q b)) : TopAcc (app (app S p) q) b :=
  TopAcc.intro _ _ fun p' q' h2 => by
    cases h2 with
    | refl => exact h
    | tail s _ => exact (no_headStep_S2 s).elim

theorem TopAcc.of_noHnf {G b : Term} (hn : NoHnf G) : TopAcc G b :=
  TopAcc.intro _ _ fun p q hs => by
    have := hn _ hs.steps
    simp [spineLength] at this

/-! ## The sets 𝒫 and 𝒬 -/

/-- `𝒫`: the chains `S`, `S S`, `S (S S)`, … -/
def isP : Term → Bool
  | .S => true
  | .app .S x => isP x
  | _ => false

/-- Waldmann's `𝒬`: K-free S-terms outside `𝒫`. -/
def InQ (t : Term) : Prop := KFree t ∧ isP t = false

theorem isP_app_app (a b c : Term) : isP (app (app a b) c) = false := rfl
theorem isP_S_app (x : Term) : isP (app S x) = isP x := rfl

theorem KFree.left {a b : Term} (h : KFree (app a b)) : KFree a := by cases h with | app h _ => exact h
theorem KFree.right {a b : Term} (h : KFree (app a b)) : KFree b := by cases h with | app _ h => exact h

theorem InQ.kfree {t : Term} (h : InQ t) : KFree t := h.1

theorem InQ.ne_S {t : Term} (h : InQ t) : t ≠ S := fun e => by
  have := h.2; rw [e] at this; exact absurd this (by decide)

theorem InQ.m2 {a b c : Term} (hk : KFree (app (app a b) c)) : InQ (app (app a b) c) := ⟨hk, rfl⟩

theorem InQ.sApp {x : Term} (h : InQ x) : InQ (app S x) := ⟨KFree.app KFree.S h.1, h.2⟩

theorem InQ.of_sApp {x : Term} (h : InQ (app S x)) : InQ x := ⟨(KFree.right h.1), h.2⟩

theorem InQ.up_left {a b : Term} (ha : InQ a) (hb : KFree b) : InQ (app a b) := by
  match a, ha with
  | .S, ha => exact absurd rfl ha.ne_S
  | .K, ha => exact absurd ha.1 (by intro h; cases h)
  | .app a1 a2, ha => exact InQ.m2 (KFree.app ha.1 hb)

theorem InQ.up_right {a b : Term} (hb : InQ b) (ha : KFree a) : InQ (app a b) := by
  match a, ha with
  | .S, _ => exact hb.sApp
  | .K, ha => exact absurd ha (by intro h; cases h)
  | .app a1 a2, ha => exact InQ.m2 (KFree.app ha hb.1)

theorem InQ.of_subterm {s t : Term} (h : Subterm s t) (hs : InQ s) (hk : KFree t) : InQ t := by
  induction h with
  | refl => exact hs
  | left _ ih => exact (ih (KFree.left hk)).up_left (KFree.right hk)
  | right _ ih => exact (ih (KFree.right hk)).up_right (KFree.left hk)

/-- A K-free reduct of an application is an application. -/
theorem step_app {a b w : Term} (hk : KFree (app a b)) (h : app a b ⟶ w) : ∃ c d, w = app c d := by
  cases h with
  | K_red x y => cases hk with | app hl _ => cases hl with | app hK _ => cases hK
  | S_red f g x => exact ⟨_, _, rfl⟩
  | appL _ => exact ⟨_, _, rfl⟩
  | appR _ => exact ⟨_, _, rfl⟩

/-- `𝒬` is closed under reduction (K-free). -/
theorem InQ.step {t u : Term} (s : t ⟶ u) : InQ t → InQ u := by
  induction s with
  | K_red x y => intro h; cases h.1 with | app hl _ => cases hl with | app hK _ => cases hK
  | S_red f g x => intro h; exact InQ.m2 (h.1.of_step (Step.S_red f g x))
  | @appL t t' v s _ =>
    intro h
    have hk' : KFree (app t' v) := h.1.of_step (Step.appL s)
    match t, s, h with
    | .S, s, _ => cases s
    | .K, _, h => exact absurd (KFree.left h.1) (by intro h; cases h)
    | .app a b, s, h =>
      obtain ⟨c, d, rfl⟩ := step_app (KFree.left h.1) s
      exact InQ.m2 hk'
  | @appR t v v' s ih =>
    intro h
    match t, h with
    | .S, h => exact (ih h.of_sApp).sApp
    | .K, h => exact absurd (KFree.left h.1) (by intro h; cases h)
    | .app a b, h => exact InQ.m2 (h.1.of_step (Step.appR s))

/-! ## 7.2.1: 𝒬 𝒬 𝒬 has no head normal form -/

/-- `(X Y) Z` with `X, Y, Z ∈ 𝒬`. -/
def QQQ (t : Term) : Prop := ∃ X Y Z, t = app (app X Y) Z ∧ InQ X ∧ InQ Y ∧ InQ Z

theorem QQQ.step {t u : Term} (s : t ⟶ u) (h : QQQ t) : QQQ u := by
  obtain ⟨X, Y, Z, rfl, hX, hY, hZ⟩ := h
  cases s with
  | K_red x y => exact absurd hX.1 (by intro h; cases h)
  | S_red f g x =>
    exact ⟨_, _, _, rfl, hX.of_sApp, hZ, hZ.up_right hY.1⟩
  | appL s' =>
    cases s' with
    | K_red x y => exact absurd hX.1 (by intro h; cases h with | app hl _ => cases hl)
    | S_red f g x =>
      have hk := hX.1
      exact ⟨_, _, _, rfl, hY.up_right (KFree.right (KFree.left hk)), hY.up_right (KFree.right hk), hZ⟩
    | appL s'' => exact ⟨_, Y, Z, rfl, InQ.step s'' hX, hY, hZ⟩
    | appR s'' => exact ⟨X, _, Z, rfl, hX, InQ.step s'' hY, hZ⟩
  | appR s' => exact ⟨X, Y, _, rfl, hX, hY, InQ.step s' hZ⟩

theorem QQQ.steps {t u : Term} (s : t ⟶* u) (h : QQQ t) : QQQ u := by
  induction s with
  | refl => exact h
  | tail s _ ih => exact ih (h.step s)

theorem QQQ.spine {t : Term} (h : QQQ t) : 3 ≤ spineLength t := by
  obtain ⟨X, Y, Z, rfl, hX, _, _⟩ := h
  match X, hX with
  | .S, hX => exact absurd rfl hX.ne_S
  | .K, hX => exact absurd hX.1 (by intro h; cases h)
  | .app a b, _ => simp only [spineLength]; omega

/-- **Waldmann 7.2.1** [kernel]: `𝒬 𝒬 𝒬` has no head normal form (constructive: closed under every step). -/
theorem qqq_noHnf {t : Term} (h : QQQ t) : NoHnf t := fun _ hs => (h.steps hs).spine

theorem top_qqq {X Y Z b : Term} (hX : InQ X) (hY : InQ Y) (hZ : InQ Z) : TopAcc (app (app X Y) Z) b :=
  TopAcc.of_noHnf (qqq_noHnf ⟨X, Y, Z, rfl, hX, hY, hZ⟩)

/-- `X Y` with `X, Y ∈ 𝒬`. -/
def QQ (t : Term) : Prop := ∃ a c, t = app a c ∧ InQ a ∧ InQ c

theorem QQ.inQ {t : Term} (h : QQ t) : InQ t := by
  obtain ⟨a, c, rfl, ha, hc⟩ := h; exact ha.up_left hc.1

theorem QQ.mk {a c : Term} (ha : InQ a) (hc : InQ c) : QQ (app a c) := ⟨a, c, rfl, ha, hc⟩

theorem top_qq {A W b : Term} (hA : QQ A) (hW : InQ W) : TopAcc (app A W) b := by
  obtain ⟨a, c, rfl, ha, hc⟩ := hA; exact top_qqq ha hc hW

/-! ## 7.3: consecutive root redexes -/

/-- Invariant of the head reduction from `X Z` (Waldmann 7.3.1/7.3.2). -/
def Inv (X Z t : Term) : Prop :=
  (∃ X1, t = app X1 Z ∧ (X1 = X ∨ ∃ X0, HeadStep X0 X1)) ∨
  (∃ W F G, t = app (app W F) G ∧ Subterm Z F ∧ Subterm Z G)

theorem Inv.step {X Z t u : Term} (s : HeadStep t u) (h : Inv X Z t) : Inv X Z u := by
  rcases h with ⟨X1, rfl, _⟩ | ⟨W, F, G, rfl, hF, hG⟩
  · cases s with
    | root f g x => exact Or.inr ⟨_, _, _, rfl, Subterm.refl _, Subterm.appR _ _⟩
    | arg _ s' => exact Or.inl ⟨_, rfl, Or.inr ⟨_, s'⟩⟩
  · cases s with
    | root f g x => exact Or.inr ⟨_, _, _, rfl, hG, Subterm.right hG⟩
    | arg _ s' =>
      cases s' with
      | root a c x => exact Or.inr ⟨_, _, _, rfl, Subterm.right hF, hG⟩
      | arg _ s'' => exact Or.inr ⟨_, _, _, rfl, hF, hG⟩

theorem Inv.steps {X Z t u : Term} (s : HeadSteps t u) (h : Inv X Z t) : Inv X Z u := by
  induction s with
  | refl => exact h
  | tail s _ ih => exact ih (h.step s)

/-- **Consecutive root redexes** (Waldmann 7.3.1–7.3.5) [kernel]: after the root step `S X Y Z ⟶ X Z (Y Z)`,
the next root redex `S X' Y' (Y Z)` has `Z ⊴ Y'` and (`X = S X'` or `Z ⊴ X'`). -/
theorem next_redex {X Z X' Y' : Term} (h : HeadSteps (app X Z) (app (app S X') Y')) :
    Subterm Z Y' ∧ (X = app S X' ∨ Subterm Z X') := by
  rcases (Inv.steps h (Or.inl ⟨X, rfl, Or.inl rfl⟩ : Inv X Z (app X Z))) with
    ⟨X1, he, hX1⟩ | ⟨W, F, G, he, hF, hG⟩
  · injection he with he1 he2
    subst he1; subst he2
    rcases hX1 with e | ⟨X0, s⟩
    · exact ⟨Subterm.refl _, Or.inl e.symm⟩
    · exact (HeadStep.not_app_S s).elim
  · injection he with he1 he2
    injection he1 with _ he3
    subst he3; subst he2
    exact ⟨hG, Or.inr hF⟩

/-- Head reduction of `X Y` to an `S`-hnf goes through an `S`-hnf of `X` when `X` has spine ≥ 2. -/
theorem op_hnf : ∀ {t w : Term}, HeadSteps t w → ∀ {X Y p q : Term}, t = app X Y → w = app (app S p) q →
    (∀ f, X ≠ app S f) → X ≠ S → ∃ u v, HeadSteps X (app (app S u) v) := by
  intro t w h
  induction h with
  | refl t =>
    intro X Y p q ht hw hX _
    rw [ht] at hw
    injection hw with h1 _
    exact (hX p h1).elim
  | tail s _ ih =>
    intro X Y p q ht hw hX hS
    subst ht
    cases s with
    | root f g x => exact ⟨f, g, HeadSteps.refl _⟩
    | arg _ s' =>
      obtain ⟨u, v, h⟩ := ih rfl hw (fun f e => HeadStep.not_app_S (e ▸ s')) (fun e => HeadStep.not_S (e ▸ s'))
      exact ⟨u, v, HeadSteps.tail s' h⟩

/-- For an operator `X` of spine ≥ 2 it suffices to treat its `S`-hnfs. -/
theorem TopAcc.of_m2 {X1 X2 X3 Y b : Term}
    (H : ∀ u v, HeadSteps (app (app X1 X2) X3) (app (app S u) v) → TopAcc (app (app (app S u) v) Y) b) :
    TopAcc (app (app (app X1 X2) X3) Y) b :=
  TopAcc.intro _ _ fun p q hs => by
    obtain ⟨u, v, hX⟩ := op_hnf hs rfl rfl (fun f e => by injection e with e1 e2; injection e1) (fun e => by injection e)
    exact (H u v hX).inv (headSteps_through (hX.congArg Y) (fun _ hu => no_headStep_S2 hu) hs)

/-! ## 7.5: from 𝒬 𝒬 𝒬 -/

/-- `𝒬₂ = 𝒬 ∪ {S_k : k ≥ 3}`. -/
def InQ2 (x : Term) : Prop := InQ x ∨ ∃ p, isP p = true ∧ KFree p ∧ x = app S (app S p)

/-- Every K-free term is in `𝒬₂`, or is `S`, or is `T = S S`. -/
theorem classify : ∀ (x : Term), KFree x → InQ2 x ∨ x = S ∨ x = app S S
  | .S, _ => Or.inr (Or.inl rfl)
  | .K, h => absurd h (by intro h; cases h)
  | .app (.app a b) c, h => Or.inl (Or.inl (InQ.m2 h))
  | .app .K c, h => absurd (KFree.left h) (by intro h; cases h)
  | .app .S c, h => by
    match hp : isP c with
    | false => exact Or.inl (Or.inl ⟨h, by rw [isP_S_app]; exact hp⟩)
    | true =>
      match c, hp, h with
      | .S, _, _ => exact Or.inr (Or.inr rfl)
      | .K, hp, _ => exact absurd hp (by decide)
      | .app (.app a b) d, hp, _ => exact absurd hp (by rw [isP_app_app]; decide)
      | .app .K d, hp, _ => exact absurd hp (by simp [isP])
      | .app .S d, hp, h => exact Or.inl (Or.inr ⟨d, hp, (KFree.right (KFree.right h)), rfl⟩)

/-- **7.5.3** [kernel]: `𝒫 B C c` with `B, C ∈ 𝒬𝒬`, `c ∈ 𝒬`. -/
theorem l3 (p : Term) (hp : isP p = true) {B C c : Term} (hB : QQ B) (hC : QQ C) (hc : InQ c) :
    TopAcc (app (app p B) C) c := by
  induction p generalizing B C with
  | S => exact TopAcc.of_root (top_qq hB hc)
  | K => exact absurd hp (by decide)
  | app a p' _ ih =>
    match a, hp with
    | .S, hp => exact TopAcc.of_headStep (HeadStep.root p' B C) (ih hp hC (QQ.mk hB.inQ hC.inQ))
    | .K, hp => exact absurd hp (by simp [isP])
    | .app a1 a2, hp => exact absurd hp (by rw [isP_app_app]; decide)

/-- **7.5.4** [kernel]: `𝒬₂ 𝒬 𝒬 𝒬`. -/
theorem l4 {x a b c : Term} (hx : InQ2 x) (ha : InQ a) (hb : InQ b) (hc : InQ c) :
    TopAcc (app (app x a) b) c := by
  rcases hx with hx | ⟨p, hp, _, rfl⟩
  · exact top_qqq hx ha hb
  · exact TopAcc.of_headStep (HeadStep.root (app S p) a b)
      (TopAcc.of_headStep (HeadStep.root p b (app a b))
        (l3 p hp (QQ.mk ha hb) (QQ.mk hb (ha.up_left hb.1)) hc))

theorem InQ2.kfree {x : Term} (h : InQ2 x) : KFree x := by
  rcases h with h | ⟨p, _, hp, rfl⟩
  · exact h.1
  · exact KFree.app KFree.S (KFree.app KFree.S hp)

/-- **7.5.5, first half of `ℛ`** [kernel]: `S 𝒬₂ * 𝒬 𝒬`. -/
theorem l5a {x w Y Z : Term} (hx : InQ2 x) (hw : KFree w) (hY : InQ Y) (hZ : InQ Z) :
    TopAcc (app (app (app S x) w) Y) Z :=
  TopAcc.of_headStep (HeadStep.root x w Y) (l4 hx hY (hY.up_right hw) hZ)

/-- **7.5.5, second half of `ℛ`** [kernel]: `S T 𝒬₂ 𝒬 𝒬`. -/
theorem l5b {y Y Z : Term} (hy : InQ2 y) (hY : InQ Y) (hZ : InQ Z) :
    TopAcc (app (app (app S (app S S)) y) Y) Z :=
  TopAcc.of_headStep (HeadStep.root (app S S) y Y)
    (TopAcc.of_headStep (HeadStep.root S Y (app y Y))
      (TopAcc.of_root (l4 hy hY hZ ((hY.up_left (KFree.app hy.kfree hY.1)).up_left hZ.1))))

/-- `ℛ̄ ∋ S T S` (7.5.6 case 1): two root steps, then the engine `(Y W, Z W)`. -/
theorem rbar_STS {Y Z : Term}
    (cont : TopAcc (app Y (app (app Y (app S Y)) Z)) (app Z (app (app Y (app S Y)) Z))) :
    TopAcc (app (app (app S (app S S)) S) Y) Z :=
  TopAcc.of_headStep (HeadStep.root (app S S) S Y)
    (TopAcc.of_headStep (HeadStep.root S Y (app S Y)) (TopAcc.of_root (TopAcc.of_root cont)))

/-- `ℛ̄ ∋ S T T` (7.5.6 case 2): two root steps, then the engine `(Z W, Y Z W)`. -/
theorem rbar_STT {Y Z : Term}
    (cont : TopAcc (app Z (app (app Y (app (app S S) Y)) Z))
      (app (app Y Z) (app (app Y (app (app S S) Y)) Z))) :
    TopAcc (app (app (app S (app S S)) (app S S)) Y) Z :=
  TopAcc.of_headStep (HeadStep.root (app S S) (app S S) Y)
    (TopAcc.of_headStep (HeadStep.root S Y (app (app S S) Y))
      (TopAcc.of_root (TopAcc.of_headStep (HeadStep.root S Y Z) (TopAcc.of_root cont))))

/-- `ℛ̄ ∋ T w` (7.5.6 case 3): one root step, then the engine `(Y Z, w Y Z)`. -/
theorem rbar_T {w Y Z : Term} (cont : TopAcc (app Y Z) (app (app w Y) Z)) :
    TopAcc (app (app (app S S) w) Y) Z :=
  TopAcc.of_headStep (HeadStep.root S w Y) (TopAcc.of_root cont)

theorem KFree.hnf_parts {u v : Term} (h : KFree (app (app S u) v)) : KFree u ∧ KFree v :=
  ⟨(KFree.right (KFree.left h)), (KFree.right h)⟩

/-- **7.5.7** [kernel]: `𝒬 (𝒬𝒬) (𝒬𝒬)`. -/
theorem l7 (X : Term) (hX : InQ X) {A B : Term} (hA : QQ A) (hB : QQ B) : TopAcc (app X A) B := by
  induction X generalizing A B with
  | S => exact absurd rfl hX.ne_S
  | K => exact absurd hX.1 (by intro h; cases h)
  | app a X' _ ih =>
    match a, hX with
    | .S, hX => exact TopAcc.of_root (ih hX.of_sApp hB (QQ.mk hA.inQ hB.inQ))
    | .K, hX => exact absurd (KFree.left hX.1) (by intro h; cases h)
    | .app X1 X2, hX =>
      refine TopAcc.of_m2 fun u v hs => ?_
      have hk : KFree (app (app S u) v) := hX.1.of_steps hs.steps
      obtain ⟨hu, hv⟩ := (KFree.hnf_parts hk)
      rcases classify _ hu with hu2 | rfl | rfl
      · exact l5a hu2 hv hA.inQ hB.inQ
      · exact rbar_T (top_qq hA hB.inQ)
      · rcases classify _ hv with hv2 | rfl | rfl
        · exact l5b hv2 hA.inQ hB.inQ
        · exact rbar_STS (top_qq hA ((hA.inQ.up_left (KFree.app KFree.S hA.inQ.1)).up_left hB.inQ.1))
        · exact rbar_STT (top_qq hB
            ((hA.inQ.up_left (KFree.app (KFree.app KFree.S KFree.S) hA.inQ.1)).up_left hB.inQ.1))

/-- **7.5.9, the `T *` case** [kernel]: `𝒬 𝒬 (𝒬𝒬)` (operator `Y Z`, bottom `W ∈ 𝒬𝒬`). -/
theorem l9b (Y : Term) (hY : InQ Y) {Z W : Term} (hZ : InQ Z) (hW : QQ W) : TopAcc (app Y Z) W := by
  match Y, hY with
  | .S, hY => exact absurd rfl hY.ne_S
  | .K, hY => exact absurd hY.1 (by intro h; cases h)
  | .app .K _, hY => exact absurd (KFree.left hY.1) (by intro h; cases h)
  | .app .S Y', hY => exact TopAcc.of_root (l7 Y' hY.of_sApp hW (QQ.mk hZ hW.inQ))
  | .app (.app Y1 Y2) Y3, hY =>
    refine TopAcc.of_m2 fun u v hs => ?_
    have hk : KFree (app (app S u) v) := hY.1.of_steps hs.steps
    obtain ⟨hu, hv⟩ := (KFree.hnf_parts hk)
    rcases classify _ hu with hu2 | rfl | rfl
    · exact l5a hu2 hv hZ hW.inQ
    · exact rbar_T (l7 Z hZ hW (QQ.mk (hZ.up_right hv) hW.inQ))
    · rcases classify _ hv with hv2 | rfl | rfl
      · exact l5b hv2 hZ hW.inQ
      · have hW2 : QQ (app (app Z (app S Z)) W) := QQ.mk (hZ.up_left (KFree.app KFree.S hZ.1)) hW.inQ
        exact rbar_STS (l7 Z hZ hW2 (QQ.mk hW.inQ hW2.inQ))
      · have hW3 : QQ (app (app Z (app (app S S) Z)) W) :=
          QQ.mk (hZ.up_left (KFree.app (KFree.app KFree.S KFree.S) hZ.1)) hW.inQ
        exact rbar_STT (l7 W hW.inQ hW3 (QQ.mk (hZ.up_left hW.inQ.1) hW3.inQ))

/-- **Waldmann 7.5.10** [kernel]: from `𝒬 𝒬 𝒬` the root is rewritten only finitely often. -/
theorem l10 (X : Term) (hX : InQ X) {Y Z : Term} (hY : InQ Y) (hZ : InQ Z) : TopAcc (app X Y) Z := by
  induction X generalizing Y Z with
  | S => exact absurd rfl hX.ne_S
  | K => exact absurd hX.1 (by intro h; cases h)
  | app a X' _ ih =>
    match a, hX with
    | .S, hX => exact TopAcc.of_root (ih hX.of_sApp hZ (hZ.up_right hY.1))
    | .K, hX => exact absurd (KFree.left hX.1) (by intro h; cases h)
    | .app X1 X2, hX =>
      refine TopAcc.of_m2 fun u v hs => ?_
      have hk : KFree (app (app S u) v) := hX.1.of_steps hs.steps
      obtain ⟨hu, hv⟩ := (KFree.hnf_parts hk)
      rcases classify _ hu with hu2 | rfl | rfl
      · exact l5a hu2 hv hY hZ
      · exact rbar_T (l9b Y hY hZ (QQ.mk (hY.up_right hv) hZ))
      · rcases classify _ hv with hv2 | rfl | rfl
        · exact l5b hv2 hY hZ
        · have hW : QQ (app (app Y (app S Y)) Z) := QQ.mk (hY.up_left (KFree.app KFree.S hY.1)) hZ
          exact rbar_STS (l7 Y hY hW (QQ.mk hZ hW.inQ))
        · have hW : QQ (app (app Y (app (app S S) Y)) Z) :=
            QQ.mk (hY.up_left (KFree.app (KFree.app KFree.S KFree.S) hY.1)) hZ
          exact rbar_STT (l7 Z hZ hW (QQ.mk (hY.up_left hZ.1) hW.inQ))

/-! ## 7.3: the ladder to `S 𝒬 * 𝒬` -/

theorem ladder_step {X Y Z : Term}
    (H : ∀ X' Y', HeadSteps (app X Z) (app (app S X') Y') → TopAcc (app (app S X') Y') (app Y Z)) :
    TopAcc (app (app S X) Y) Z :=
  TopAcc.of_root (TopAcc.intro _ _ fun p q hs => (H p q hs).inv (HeadSteps.refl _))

theorem kf_next {X Y Z X' Y' : Term} (hk : KFree (app (app (app S X) Y) Z))
    (hs : HeadSteps (app X Z) (app (app S X') Y')) : KFree (app (app (app S X') Y') (app Y Z)) :=
  KFree.app ((KFree.app (KFree.right (KFree.left (KFree.left hk))) (KFree.right hk)).of_steps hs.steps)
    (KFree.app (KFree.right (KFree.left hk)) (KFree.right hk))

theorem app_of_sub {Z Y' : Term} (h : Subterm Z Y') (hZ : ∃ a c, Z = app a c) : ∃ a c, Y' = app a c := by
  cases h with
  | refl => exact hZ
  | left _ => exact ⟨_, _, rfl⟩
  | right _ => exact ⟨_, _, rfl⟩

/-- A root redex `S X Y Z` with `X, Z ∈ 𝒬` goes to `𝒬 𝒬 𝒬` (Thm 7.3.6 meets 7.5.10). -/
theorem rx_good {X Y Z : Term} (hX : InQ X) (hY : KFree Y) (hZ : InQ Z) : TopAcc (app (app S X) Y) Z :=
  TopAcc.of_root (l10 X hX hZ (hZ.up_right hY))

/-- Bottom in `𝒬`: `X` either is in `𝒬` or strips an `S` per root step until the next block. -/
theorem rx_zQ : ∀ (n : Nat) (X : Term), leafCount X ≤ n → ∀ {Y Z : Term},
    KFree (app (app (app S X) Y) Z) → InQ Z → TopAcc (app (app S X) Y) Z := by
  intro n
  induction n with
  | zero => intro X h; exact absurd h (by have := leafCount_pos X; omega)
  | succ n ih =>
    intro X hX Y Z hk hZ
    match hp : isP X with
    | false => exact rx_good ⟨(KFree.right (KFree.left (KFree.left hk))), hp⟩ (KFree.right (KFree.left hk)) hZ
    | true =>
      refine ladder_step fun X' Y' hs => ?_
      have hk' := kf_next hk hs
      have hZ' : InQ (app Y Z) := hZ.up_right (KFree.right (KFree.left hk))
      rcases (next_redex hs).2 with e | hsub
      · subst e
        exact ih X' (by simp only [leafCount] at hX; omega) hk' hZ'
      · exact rx_good (hZ.of_subterm hsub (KFree.right (KFree.left (KFree.left hk')))) (KFree.right (KFree.left hk')) hZ'

theorem rx_yApp {X Y Z : Term} (hk : KFree (app (app (app S X) Y) Z)) (hY : ∃ a c, Y = app a c) :
    TopAcc (app (app S X) Y) Z :=
  ladder_step fun X' Y' hs => by
    obtain ⟨a, c, rfl⟩ := hY
    exact rx_zQ _ X' (Nat.le_refl _) (kf_next hk hs) (InQ.m2 (KFree.app (KFree.right (KFree.left hk)) (KFree.right hk)))

theorem rx_zApp {X Y Z : Term} (hk : KFree (app (app (app S X) Y) Z)) (hZ : ∃ a c, Z = app a c) :
    TopAcc (app (app S X) Y) Z :=
  ladder_step fun _ _ hs => rx_yApp (kf_next hk hs) (app_of_sub (next_redex hs).1 hZ)

theorem rx_any {X Y Z : Term} (hk : KFree (app (app (app S X) Y) Z)) : TopAcc (app (app S X) Y) Z :=
  ladder_step fun _ _ hs => rx_zApp (kf_next hk hs) ⟨Y, Z, rfl⟩

/-- **Top termination for head reduction of S** (the core of Waldmann 1998, Thm 7.3.6 + 7.5.10) [kernel, no
hypotheses]: every root chain of head reduction from a K-free engine is finite, as an accessibility predicate
(`noInfRootChain_kfree`). The standardization step to all reductions of CL(S) is not formalised here. -/
theorem topAcc {G b : Term} (hk : KFree (app G b)) : TopAcc G b :=
  TopAcc.intro _ _ fun _ _ hs =>
    (rx_any (KFree.app ((KFree.left hk).of_steps hs.steps) (KFree.right hk))).inv (HeadSteps.refl _)

/-! ## From `TopAcc` to the library's `TopTerm` -/

/-- `TopTerm` per engine under `¬¬`. Classically equivalent to `TopTerm`. It suffices only for the R94 chain
(`round_nn` refutes); `Descent.exists_stop` uses the `∃ n` of `TopTerm` positively, so this is an intermediate, not
the interface: `TopTerm` itself is discharged by `topTerm_of_oracle` / `topTerm_of_markov`. -/
def TopTermNN : Prop := ∀ G b : Term, KFree (app G b) → NoHnf (app G b) →
  ¬¬ ∃ n, ∀ G' b', RootChainN n G b G' b' → NoHnf G'

theorem topAcc_nn {G b : Term} (h : TopAcc G b) :
    Good G b → ¬¬ ∃ n, ∀ G' b', RootChainN n G b G' b' → NoHnf G' := by
  induction h with
  | intro G b _ ih =>
    intro hg hneg
    have hkG : KFree G := (KFree.left hg.1)
    refine R94.em_hnf hkG fun hor => ?_
    rcases hor with ⟨w, hs, hsp⟩ | hno
    · obtain ⟨p, q, hs', hg'⟩ := R94.hnf_shape hg hs hsp
      refine ih p q hs' hg' fun ⟨n, hn⟩ => hneg ⟨n + 1, fun G' b' hc => ?_⟩
      cases hc with
      | step hs1 hc' =>
        obtain ⟨rfl, rfl⟩ := hnf_unique hs' hs1
        exact hn G' b' hc'
    · exact hneg ⟨0, fun G' b' hc => by cases hc; exact hno⟩

/-- **`TopTerm` under `¬¬`, proved** [kernel; no hypotheses]. -/
theorem topTermNN : TopTermNN := fun _ _ hk hn => topAcc_nn (topAcc hk) ⟨hk, hn⟩

/-! ## R94's consumers with `TopTerm` discharged (R94's proofs, `round_nn` fed by `topTermNN`) -/

theorem round_nn {G b : Term} (hg : Good G b) (k : ∀ G' b' c, Round G b G' b' c → Good G' b' → False) : False :=
  topTermNN G b hg.1 hg.2 fun ⟨n, hn⟩ => R94.round_aux n G b hg hn k

theorem loop_chain {G b : Term} (hg : Good G b) (h13 : HnfAut.st (app G b) = 13)
    (IH : ∀ G' b', Good G' b' → Q10.r (HnfAut.st (app G' b')) < Q10.r 13 → HnfAut.st (app G' b') ≠ 34 → False) :
    ∀ L, (∀ e, R94.LoopChain e L → e 0 = (G, b) → False) → False := by
  intro L
  induction L with
  | zero =>
    intro k
    refine k (fun _ => (G, b)) ⟨fun j _ => ⟨hg, h13⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ rfl
  | succ L ih =>
    intro k
    refine ih fun e hc h0 => ?_
    obtain ⟨hgL, h13L⟩ := hc.1 L (Nat.le_refl _)
    refine round_nn hgL fun G' b' c hR hg' => ?_
    obtain ⟨hne, hlt | ⟨h13', hcS, _⟩⟩ := R94.round_step hgL hR (by rw [h13L]; decide)
    · rw [h13L] at hlt; exact IH G' b' hg' hlt hne
    · subst hcS
      refine k (R94.ext e L (G', b')) ⟨fun j hj => ?_, fun j hj => ?_⟩
        (by rw [R94.ext_le (Nat.zero_le _)]; exact h0)
      · rcases Nat.lt_or_ge j (L + 1) with hj' | hj'
        · rw [R94.ext_le (Nat.le_of_lt_succ hj')]; exact hc.1 j (Nat.le_of_lt_succ hj')
        · have : j = L + 1 := by omega
          subst this; rw [R94.ext_succ]; exact ⟨hg', h13'⟩
      · have hjL : j ≤ L := Nat.le_of_lt_succ hj
        rw [R94.ext_le hjL]
        rcases Nat.lt_or_ge j L with hj' | hj'
        · rw [R94.ext_le (Nat.succ_le_of_lt hj')]; exact hc.2 j hj'
        · have : j = L := by omega
          subst this; rw [R94.ext_succ]; exact hR

theorem loop_false {G b : Term} (hg : Good G b) (h13 : HnfAut.st (app G b) = 13)
    (IH : ∀ G' b', Good G' b' → Q10.r (HnfAut.st (app G' b')) < Q10.r 13 → HnfAut.st (app G' b') ≠ 34 → False) :
    False :=
  loop_chain hg h13 IH (leafCount G) fun e hc h0 => by
    have he : (e 0).1 = G := by rw [h0]
    rw [← he] at hc
    exact R94.loop_chain_false hc

theorem not34 : ∀ n (G b : Term), Good G b → Q10.r (HnfAut.st (app G b)) ≤ n →
    HnfAut.st (app G b) ≠ 34 → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G b hg hr h34
    have IH : ∀ G' b', Good G' b' → Q10.r (HnfAut.st (app G' b')) < Q10.r (HnfAut.st (app G b)) →
        HnfAut.st (app G' b') ≠ 34 → False :=
      fun G' b' hg' hlt h' => ih _ (by omega) G' b' hg' (Nat.le_refl _) h'
    match Nat.decEq (HnfAut.st (app G b)) 13 with
    | isTrue h13 =>
      rw [h13] at IH
      exact loop_false hg h13 IH
    | isFalse h13 =>
      refine round_nn hg fun G' b' c hR hg' => ?_
      obtain ⟨hne, hlt | ⟨_, _, h13'⟩⟩ := R94.round_step hg hR h34
      · exact IH G' b' hg' hlt hne
      · exact h13 h13'

/-- **BEKW Question 10, no-hnf half** [kernel; no hypotheses]. -/
theorem q10_terms {t : Term} (hk : KFree t) (hn : NoHnf t) : HnfAut.st t = 34 :=
  match Nat.decEq (HnfAut.st t) 34 with
  | isTrue h => h
  | isFalse h =>
    (not34 _ _ _ (GoodEng.ofTerm hk hn).good (Nat.le_refl _)
      (by rw [GoodEng.ofTerm_eng hk hn]; exact h)).elim

/-- **BEKW Question 10 as an iff** [kernel; no hypotheses; modulo only the Fig. 14 table transcription
for the reading "this is BEKW's automaton"]. -/
theorem q10_iff : ∀ t, KFree t → (HnfAut.st t = 34 ↔ NoHnf t) :=
  fun _ hk => ⟨HnfAut.noHnf_of_st hk, q10_terms hk⟩

/-- **Q10, hnf half, double-negated** [kernel; no hypotheses]. -/
theorem q10_head_nn {t : Term} (hk : KFree t) (hst : HnfAut.st t ≠ 34) : ¬¬ R94.HasHnf t :=
  fun hno => R94.em_hnf hk fun h => h.elim hno fun hn => hst (q10_terms hk hn)

/-- **C91** [kernel; no hypotheses]: hnf-bisimilar K-free terms have the same BEKW state. -/
theorem c91 {R : Term → Term → Prop} (hR : C91.HnfBisim R) {t u : Term} (h : R t u) :
    HnfAut.st t = HnfAut.st u :=
  C91.states_eq_of_bisim hR (fun _ hk hn => q10_terms hk hn) h

/-- Witness at the use site: `c91` on the library's `HnfBisim.witness`. -/
theorem c91_witness : HnfAut.st (app (app (app S S) S) S) = HnfAut.st (app (app S S) (app S S)) :=
  c91 C91.HnfBisim.witness C91.witness_ctl.1

/-! ## The library's `TopTerm` from Markov's principle for head normalisation -/

/-- Markov's principle for head normalisation of K-free terms (classically trivial). -/
def MarkovHead : Prop := ∀ t, KFree t → ¬¬ R94.HasHnf t → R94.HasHnf t

/-- **`TopTerm` from `MarkovHead`** [kernel]: constructive given Markov's principle; the case split
"operator in state 34 or not" is decided by the BEKW automaton (`q10_head_nn`, `noHnf_of_st`). -/
theorem topTerm_of_markov (hm : MarkovHead) : TopTerm := by
  intro G b hk hn
  have h := topAcc hk
  revert hk hn
  induction h with
  | intro G b _ ih =>
    intro hk hn
    have hkG : KFree G := (KFree.left hk)
    match Nat.decEq (HnfAut.st G) 34 with
    | isTrue h34 => exact ⟨0, fun G' b' hc => by cases hc; exact HnfAut.noHnf_of_st hkG h34⟩
    | isFalse h34 =>
      obtain ⟨w, hs, hsp⟩ := hm G hkG (q10_head_nn hkG h34)
      obtain ⟨p, q, hs', hg'⟩ := R94.hnf_shape ⟨hk, hn⟩ hs hsp
      obtain ⟨n, hn'⟩ := ih p q hs' hg'.1 hg'.2
      refine ⟨n + 1, fun G' b' hc => ?_⟩
      cases hc with
      | step hs1 hc' =>
        obtain ⟨rfl, rfl⟩ := hnf_unique hs' hs1
        exact hn' G' b' hc'

/-! ## The library's `TopTerm` from `HnfOracle` (review R95, m1), and the meaning of `TopAcc` -/

/-- An `HnfOracle` decides head normalisation, hence gives `MarkovHead` constructively (reviewer). -/
theorem markov_of_oracle (O : HnfOracle) : MarkovHead := fun t hk hnn => by
  cases h : O.hnf t with
  | some w => exact ⟨w, O.some_spec hk h⟩
  | none =>
    exact (hnn fun ⟨w, hs, hsp⟩ => by
      have := O.none_spec hk h w hs.steps
      omega).elim

/-- **`TopTerm` from `HnfOracle`** [kernel] (reviewer `rev_topTerm_of_oracle`): every library theorem with an
`htop : TopTerm` binder also takes `O : HnfOracle`, so after this module none is conditional on `TopTerm`. -/
theorem topTerm_of_oracle (O : HnfOracle) : TopTerm := topTerm_of_markov (markov_of_oracle O)

/-- **`TopAcc` excludes infinite root chains** [kernel] (reviewer `rev_noInf`): no sequence `e` with `e 0 = (G, b)`,
`(e i).1 ⟶h* S p q` and `e (i+1) = (p (e i).2, q (e i).2)`. -/
theorem noInfRootChain {G b : Term} (h : TopAcc G b) :
    ¬ ∃ e : Nat → Term × Term, e 0 = (G, b) ∧ ∀ i, ∃ p q, HeadSteps (e i).1 (app (app S p) q) ∧
      e (i+1) = (app p (e i).2, app q (e i).2) := by
  induction h with
  | intro G b _ ih =>
    rintro ⟨e, h0, hs⟩
    obtain ⟨p, q, hpq, he⟩ := hs 0
    rw [h0] at hpq he
    exact ih p q hpq ⟨fun i => e (i+1), he, fun i => hs (i+1)⟩

/-- **No K-free engine has an infinite root chain of head reduction** [kernel] (reviewer `rev_topNoInf`). -/
theorem noInfRootChain_kfree {G b : Term} (hk : KFree (app G b)) :
    ¬ ∃ e : Nat → Term × Term, e 0 = (G, b) ∧ ∀ i, ∃ p q, HeadSteps (e i).1 (app (app S p) q) ∧
      e (i+1) = (app p (e i).2, app q (e i).2) :=
  noInfRootChain (topAcc hk)

/-! ## Side result: `𝒫`/`𝒬` recognised by a 4-state automaton (checked by `decide`)

States: `0 = S`, `1 = T = S S`, `2 = S_k (k ≥ 3)`, `3 = 𝒬`. Shown for illustration only: no theorem above uses
this section (the proof works with `isP` directly, and closure under steps is `InQ.step`). -/

/-- The transition table. -/
def qd : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => 2
  | _, _ => 3

/-- The state of a K-free term (`K` is sent to `3`; only K-free terms are meant). -/
def qst : Term → Nat
  | .S => 0
  | .K => 3
  | .app a b => qd (qst a) (qst b)

/-- The closure facts of `cert.py` Part A as Boolean checks over the 4 states. -/
def chkM2 : Bool := HnfAut.allBelow 4 fun a => HnfAut.allBelow 4 fun b => HnfAut.allBelow 4 fun c => qd (qd a b) c == 3
def chkS0 : Bool := HnfAut.allBelow 4 fun x => (qd 0 x == 3) == (x == 3)
def chkUp : Bool := HnfAut.allBelow 4 fun x => qd 3 x == 3 && qd x 3 == 3
def chkModel : Bool := HnfAut.allBelow 4 fun x => HnfAut.allBelow 4 fun y => HnfAut.allBelow 4 fun z =>
  qd (qd (qd 0 x) y) z == 3 && qd (qd x z) (qd y z) == 3

/-- **The certificate's closure table** [kernel `decide`]: (A2) spine ≥ 2 is in `𝒬`; (A3) `S x ∈ 𝒬 ↔ x ∈ 𝒬`;
(A1) `𝒬` is upward closed; (A4) every S-redex over the 4 states, and its contractum, is in `𝒬`. -/
theorem chk_ok : chkM2 = true ∧ chkS0 = true ∧ chkUp = true ∧ chkModel = true := by decide

theorem qd_lt (a b : Nat) : qd a b < 4 := by
  unfold qd; split <;> decide

theorem qst_lt (t : Term) : qst t < 4 := by
  cases t with
  | S => decide
  | K => decide
  | app a b => exact qd_lt _ _

theorem qd_m2 {a b c : Nat} (ha : a < 4) (hb : b < 4) (hc : c < 4) : qd (qd a b) c = 3 := by
  have := HnfAut.allBelow_spec (HnfAut.allBelow_spec (HnfAut.allBelow_spec chk_ok.1 ha) hb) hc
  simpa using this

theorem qd_s0 : ∀ {x : Nat}, x < 4 → (qd 0 x = 3 ↔ x = 3)
  | 0, _ => by decide
  | 1, _ => by decide
  | 2, _ => by decide
  | 3, _ => by decide
  | _ + 4, h => absurd h (by omega)

/-- **The automaton recognises `𝒬`** [kernel]: for K-free `t`, `qst t = 3 ↔ isP t = false`. -/
theorem qst_iff : ∀ (t : Term), KFree t → (qst t = 3 ↔ isP t = false)
  | .S, _ => by decide
  | .K, h => absurd h (by intro h; cases h)
  | .app a b, h => by
    have ihb := qst_iff b (KFree.right h)
    match a, h with
    | .S, _ =>
      rw [isP_S_app, ← ihb]
      exact qd_s0 (qst_lt b)
    | .K, h => exact absurd (KFree.left h) (by intro h; cases h)
    | .app a1 a2, _ =>
      rw [isP_app_app]
      exact ⟨fun _ => rfl, fun _ => qd_m2 (qst_lt a1) (qst_lt a2) (qst_lt b)⟩

/-- `InQ` is the automaton's state `3` on K-free terms. -/
theorem inQ_iff_qst {t : Term} (hk : KFree t) : InQ t ↔ qst t = 3 :=
  ⟨fun h => (qst_iff t hk).2 h.2, fun h => ⟨hk, (qst_iff t hk).1 h⟩⟩

end R95
