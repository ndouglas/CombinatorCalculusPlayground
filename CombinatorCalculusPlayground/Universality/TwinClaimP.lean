--! # Stage 546: Claim P and "pure C82 ⇒ C77" in the kernel; C81 refuted; Lemmas RB / RT
-- R77 (`docs/rta97-r77-recon-2026-12-16.md`, §1, §2.2, as corrected by its review) in the kernel, on `Tm = GT Bool`
-- with the two-rule system `R_y` (`TwinLemmaB.StepY`: the S-rule and `y a → A a (B a)`, `τ′ = S A B`, `y = c true`).
-- Ported from the Stage 545 prototype `ClaimP.lean` (reviewed once as a prototype).
--
-- * **Disjoint parallel steps** (`DPar`, `DParN`) and **complete fired hole reductions** (`CRed`: the head y-step
--   fired, every argument consumed by the root contraction that absorbs it); lockstep (`dparN_app`).
-- * **Claim P** (`claimP`): Lemma T with lengths — if `t` reaches `v` in `L` disjoint parallel `R_y` steps, an
--   S-reduct `v°` of `t` agrees with `v` outside holes and every hole reaches its part of `v` by a `CRed` of `L`
--   parallel steps (`ProjN`, refining `TwinPropN.Proj`, `proj_of_projN`).
-- * **Parallel L₀** (`dpar_sub`, `dpar_of_sub`, `dparN_of_sub`) and the head-preserving substitution (`HS`, `cred_hs`).
-- * **C82y ∧ Claim P ⇒ C77** (`c77_of_c82`, `c77_of_c82_TT`): C82 in y-form over y-free arguments (which may contain
--   the second inert atom `c false`), conclusion for every `Tm`.
-- * **Pure C82 ⇒ C77 on `{S, y}`-terms** (R77 review m1): `C82` is stated over pure S-terms in τ′-form
--   (`HSp`, `HArg`, `CRedS`: a reduction of `τ′ p⃗` consuming every argument); `c82yP_of_c82` (L₀ on complete
--   reductions, `credS_of_cred`) and `c77_of_c82yP` (the `c77_of_c82` proof with the invariant "free of `c false`",
--   `cFree`) give `c77_of_pureC82`, `c77_of_pureC82_TT` (every TT side) and `c77At_of_TT`; instances at P1–P4 and at
--   the 20-leaf census pair Θ(S (S (S S)), S S) (`c77_P1` … `c77_P4`, `c77_census20`). `C82y ⇒ C82yP`
--   (`c82yP_of_c82y`). **Reverse L₀** (`credS_lift`, `rootC_of_sub`, `hsp_lift`, `c82_of_c82yP`): at TT sides
--   `C82 ⇔ C82yP` (`c82_iff_c82yP_TT`), so `C82y ⇒ C82` there (`c82_of_c82y_TT`). `c77_of_c82_TT` and
--   `c77_of_pureC82_TT` are incomparable (stronger hypothesis and conclusion on every `Tm` vs. the pure hypothesis and
--   conclusion on `{S, y}`-terms). `CRedS` is an inductive rendering of "consumes every argument": every `CRedS`
--   reduction consumes every argument (the inclusion the evidence needs); its adequacy is not proved.
-- * **Control: R76's C81 is false** in both forms (`not_c81`, τ′-form over `FRedS`, the witness one parallel
--   S-step `c81_counterexample_S`; `not_c81y`, y-form over `FRed`, `c81_counterexample`): with pending, unconsumed
--   arguments allowed, P1 side 2 fails; the witness is not a `CRed` (`c81_witness_not_cred`); C81 ⇒ C82
--   (`c82_of_c81`, `c82yP_of_c81y`). So the pending-argument relaxation of C82 is false.
-- * Clean-up: the prototype's dead `abs3` absorption form is dropped (`abs3_dead`: impossible, since a `CRed` target
--   is an application, `cred_app`); the dead y-step-at-a-hole case of `projN_step` is closed the same way.
-- * **Lemmas RB / RT** (R77 §2.2), over R56's arity-1 twin notion with a free atom (`TwinKappa.Free.NfTwin1`; C43P's
--   `TwinPair` quantifies over closed arguments and has no free atom): `lemmaRB` [new] — nf(B a), nf(B′ a) are
--   right-spine nodes (`TwinOmega.Free.RSub`) of the common normal form, hence nested (next to R60's C60,
--   `TwinOmega.Free.not_rsub`). **Lemma RT is R60's ω-EQ**, in the kernel since Stage 515 (`TwinOmega.Free.omega_eq`,
--   notes §108): `rt = TwinOmega.Free.omega` (`rt_eq_omega`), `rt_last` is `lemmaOmega`, `lemmaRT_gen` /
--   `lemmaRT` are corollaries of `omega_eq`. Kernel instances at κ only (reducible; no irreducible pair is proved
--   `NfTwin1` in the kernel).
import CombinatorCalculusPlayground.Universality.TwinTT
import CombinatorCalculusPlayground.Universality.TwinOmega

set_option autoImplicit false

namespace TwinClaimP

open C45 (GT Tm)
open TwinLemmaB (StepY StepsY sab)
open TwinPropN (YH Proj)

/-- **one disjoint parallel `R_y` step**: a (possibly empty) set of pairwise disjoint redexes contracted at once
(a contracted redex has nothing contracted inside it). -/
inductive DPar (A B : Tm) : Tm → Tm → Prop
  | refl (t : Tm) : DPar A B t t
  | S_red (a b c : Tm) : DPar A B (.app (.app (.app .S a) b) c) (.app (.app a c) (.app b c))
  | y_red (a : Tm) : DPar A B (.app (.c true) a) (.app (.app A a) (.app B a))
  | app {f f' x x' : Tm} : DPar A B f f' → DPar A B x x' → DPar A B (.app f x) (.app f' x')

/-- `n` disjoint parallel steps (snoc form). -/
inductive DParN (A B : Tm) : Nat → Tm → Tm → Prop
  | zero (t : Tm) : DParN A B 0 t t
  | snoc {n : Nat} {t u v : Tm} : DParN A B n t u → DPar A B u v → DParN A B (n + 1) t v

/-- a root contraction: an S-redex or a y-redex contracted at the root (nothing inside it moves). -/
inductive RootC (A B : Tm) : Tm → Tm → Prop
  | S_red (a b c : Tm) : RootC A B (.app (.app (.app .S a) b) c) (.app (.app a c) (.app b c))
  | y_red (a : Tm) : RootC A B (.app (.c true) a) (.app (.app A a) (.app B a))

/-- **a complete fired hole reduction of `n` parallel steps** (what Lemma T's holes carry): the hole `y a` is created
by its head y-step (`base`: `a` reduced in lockstep for `n` steps, then the root y-step, `a` untouched); an argument
is absorbed only by the parallel step that contracts the root redex containing it (`abs1`, `abs2`: the hole and the
absorbed arguments reduced in lockstep, then the root contraction, the absorbed arguments untouched); `snoc` adds a
parallel step anywhere. So every argument of the hole is **consumed** (lies inside a contracted redex) at some step.
(A third absorption form, `T₀ a′ b′ c′` contracted at the root, cannot occur: `T₀` is an application, never `S`,
`cred_app`; the prototype's `abs3` is dropped.) -/
inductive CRed (A B : Tm) : Nat → Tm → Tm → Prop
  | base {n : Nat} {a a' : Tm} : DParN A B n a a' → CRed A B (n + 1) (.app (.c true) a) (.app (.app A a') (.app B a'))
  | abs1 {n : Nat} {U T₀ c c' T₁ : Tm} : CRed A B n U T₀ → DParN A B n c c' → RootC A B (.app T₀ c') T₁ →
      CRed A B (n + 1) (.app U c) T₁
  | abs2 {n : Nat} {U T₀ b b' c c' T₁ : Tm} : CRed A B n U T₀ → DParN A B n b b' → DParN A B n c c' →
      RootC A B (.app (.app T₀ b') c') T₁ → CRed A B (n + 1) (.app (.app U b) c) T₁
  | snoc {n : Nat} {U T T' : Tm} : CRed A B n U T → DPar A B T T' → CRed A B (n + 1) U T'

-- ## 1. Basic facts

theorem rootC_dpar {A B : Tm} {t u : Tm} (h : RootC A B t u) : DPar A B t u := by
  cases h with
  | S_red a b c => exact .S_red a b c
  | y_red a => exact .y_red a

theorem dparN_one {A B t u : Tm} (h : DPar A B t u) : DParN A B 1 t u := .snoc (.zero t) h

theorem dparN_mono {A B : Tm} {n : Nat} {t u : Tm} (h : DParN A B n t u) : DParN A B (n + 1) t u :=
  .snoc h (.refl u)

theorem dparN_le {A B : Tm} {n m : Nat} {t u : Tm} (h : DParN A B n t u) (hm : n ≤ m) : DParN A B m t u := by
  induction m with
  | zero => have : n = 0 := by omega
            subst this; exact h
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with hl | hl
    · exact dparN_mono (ih (by omega))
    · have : n = m + 1 := by omega
      subst this; exact h

theorem dparN_trans {A B : Tm} {n m : Nat} {t u v : Tm} (h₁ : DParN A B n t u) (h₂ : DParN A B m u v) :
    DParN A B (n + m) t v := by
  induction h₂ with
  | zero => exact h₁
  | snoc _ s ih => exact .snoc (ih h₁) s

/-- split `a + b` parallel steps. -/
theorem dparN_split {A B : Tm} (a : Nat) : ∀ (b : Nat) {t v : Tm}, DParN A B (a + b) t v →
    ∃ m, DParN A B a t m ∧ DParN A B b m v
  | 0, t, v, h => ⟨v, h, .zero v⟩
  | b + 1, t, v, h => by
    cases h with
    | snoc h' s =>
      obtain ⟨m, h₁, h₂⟩ := dparN_split a b h'
      exact ⟨m, h₁, .snoc h₂ s⟩

theorem dparN_one_inv {A B t u : Tm} (h : DParN A B 1 t u) : DPar A B t u := by
  cases h with
  | snoc h' s => cases h'; exact s

/-- **lockstep**: parallel reductions of the two children of a node combine without adding steps. -/
theorem dparN_app {A B : Tm} : ∀ {n : Nat} {f f' x x' : Tm}, DParN A B n f f' → DParN A B n x x' →
    DParN A B n (.app f x) (.app f' x')
  | 0, f, f', x, x', hf, hx => by cases hf; cases hx; exact .zero _
  | n + 1, f, f', x, x', hf, hx => by
    cases hf with
    | snoc hf' sf =>
      cases hx with
      | snoc hx' sx => exact .snoc (dparN_app hf' hx') (.app sf sx)

theorem dparN_const {A B : Tm} (n : Nat) (t : Tm) : DParN A B n t t := dparN_le (.zero t) (Nat.zero_le n)

theorem cred_dparN {A B : Tm} {n : Nat} {U T : Tm} (h : CRed A B n U T) : DParN A B n U T := by
  induction h with
  | base ha => exact .snoc (dparN_app (dparN_const _ _) ha) (.y_red _)
  | abs1 _ hc hr ih => exact .snoc (dparN_app ih hc) (rootC_dpar hr)
  | abs2 _ hb hc hr ih => exact .snoc (dparN_app (dparN_app ih hb) hc) (rootC_dpar hr)
  | snoc _ s ih => exact .snoc ih s

theorem cred_mono {A B : Tm} {n : Nat} {U T : Tm} (h : CRed A B n U T) : CRed A B (n + 1) U T := .snoc h (.refl T)

theorem cred_pos {A B : Tm} {n : Nat} {U T : Tm} (h : CRed A B n U T) : 1 ≤ n := by
  cases h <;> omega

theorem cred_yh {A B : Tm} {n : Nat} {U T : Tm} (h : CRed A B n U T) : YH U := by
  induction h with
  | base _ => exact .base _
  | abs1 _ _ _ ih => exact .app _ ih
  | abs2 _ _ _ _ ih => exact .app _ (.app _ ih)
  | snoc _ _ ih => exact ih

theorem dpar_app_app {A B : Tm} {t t' : Tm} (h : DPar A B t t') (ht : ∃ f x, t = .app f x) : ∃ f x, t' = .app f x := by
  cases h with
  | refl => exact ht
  | S_red => exact ⟨_, _, rfl⟩
  | y_red => exact ⟨_, _, rfl⟩
  | app => exact ⟨_, _, rfl⟩

/-- the target of a complete fired reduction is an application. -/
theorem cred_app {A B : Tm} {n : Nat} {U T : Tm} (h : CRed A B n U T) : ∃ f x, T = .app f x := by
  induction h with
  | base _ => exact ⟨_, _, rfl⟩
  | abs1 _ _ hr _ => cases hr <;> exact ⟨_, _, rfl⟩
  | abs2 _ _ _ hr _ => cases hr <;> exact ⟨_, _, rfl⟩
  | snoc _ s ih => exact dpar_app_app s ih

-- ## 2. The length-indexed projection

/-- **`ProjN n v v°`**: as `TwinPropN.Proj`, but every hole `U` (y-headed) reaches its part `T` of `v` by a fired
hole reduction of `n` parallel steps. -/
inductive ProjN (A B : Tm) (n : Nat) : Tm → Tm → Prop
  | S : ProjN A B n .S .S
  | c (b : Bool) : ProjN A B n (.c b) (.c b)
  | app {f x f' x' : Tm} : ProjN A B n f f' → ProjN A B n x x' → ProjN A B n (.app f x) (.app f' x')
  | hole {T U : Tm} : YH U → CRed A B n U T → ProjN A B n T U

theorem projN_refl {A B : Tm} (n : Nat) : ∀ t : Tm, ProjN A B n t t
  | .S => .S
  | .c b => .c b
  | .app f x => .app (projN_refl n f) (projN_refl n x)

theorem projN_mono {A B : Tm} {n : Nat} {v u : Tm} (h : ProjN A B n v u) : ProjN A B (n + 1) v u := by
  induction h with
  | S => exact .S
  | c b => exact .c b
  | app _ _ ihf ihx => exact .app ihf ihx
  | hole hU hs => exact .hole hU (cred_mono hs)

/-- the projected term reaches the term in `n` parallel steps (all holes in lockstep). -/
theorem projN_dparN {A B : Tm} {n : Nat} {v u : Tm} (h : ProjN A B n v u) : DParN A B n u v := by
  induction h with
  | S => exact dparN_const _ _
  | c b => exact dparN_const _ _
  | app _ _ ihf ihx => exact dparN_app ihf ihx
  | hole _ hs => exact cred_dparN hs

/-- **one parallel step of `v` is matched by S-steps of `v°`, and every hole grows by at most one parallel step**
(Lemma T's four cases, with lengths). -/
theorem projN_step {A B : Tm} {n : Nat} : ∀ {v v' : Tm}, DPar A B v v' → ∀ {u : Tm}, ProjN A B n v u →
    ∃ u', GT.Steps u u' ∧ ProjN A B (n + 1) v' u' := by
  intro v v' s
  induction s with
  | refl t => intro u h; exact ⟨u, .refl _, projN_mono h⟩
  | S_red a b c =>
    intro u h
    cases h with
    | hole hU hs => exact ⟨_, .refl _, .hole hU (.snoc hs (.S_red a b c))⟩
    | app hg hc =>
      cases hg with
      | hole hU hs =>
        exact ⟨_, .refl _, .hole (.app _ hU) (.abs1 hs (projN_dparN hc) (.S_red a b c))⟩
      | app hg1 hb =>
        cases hg1 with
        | hole hU hs =>
          exact ⟨_, .refl _, .hole (.app _ (.app _ hU)) (.abs2 hs (projN_dparN hb) (projN_dparN hc) (.S_red a b c))⟩
        | app hg0 ha =>
          cases hg0 with
          | S =>
            exact ⟨_, .single (.S_red _ _ _),
              projN_mono (.app (.app ha hc) (.app hb hc))⟩
          | hole _ hs =>
            obtain ⟨_, _, e⟩ := cred_app hs
            cases e
  | y_red a =>
    intro u h
    cases h with
    | hole hU hs => exact ⟨_, .refl _, .hole hU (.snoc hs (.y_red a))⟩
    | app hg ha =>
      cases hg with
      | c => exact ⟨_, .refl _, .hole (.base _) (.base (projN_dparN ha))⟩
      | hole _ hs =>
        obtain ⟨_, _, e⟩ := cred_app hs
        cases e
  | app sf sx ihf ihx =>
    intro u h
    cases h with
    | hole hU hs => exact ⟨_, .refl _, .hole hU (.snoc hs (.app sf sx))⟩
    | app hf hx =>
      obtain ⟨f₁, hsf, hpf⟩ := ihf hf
      obtain ⟨x₁, hsx, hpx⟩ := ihx hx
      exact ⟨_, hsf.congApp hsx, .app hpf hpx⟩

/-- **Claim P (Lemma T with lengths)**: if `t` reaches `v` by `L` disjoint parallel `R_y` steps, there is an S-reduct
`v°` of `t` (y inert) with `ProjN L v v°`: outside the holes `v` and `v°` agree, and every hole `U` of `v°` (a
y-headed term `y u₁ … u_k`, `k ≥ 1`) reaches its part `T` of `v` by a complete fired reduction of `L` parallel
steps (`CRed`: the head y-step and every argument consumed). -/
theorem claimP {A B : Tm} {L : Nat} {t v : Tm} (h : DParN A B L t v) : ∃ v₀, GT.Steps t v₀ ∧ ProjN A B L v v₀ := by
  induction h with
  | zero t => exact ⟨t, .refl _, projN_refl 0 t⟩
  | snoc _ s ih =>
    obtain ⟨u, hu, hp⟩ := ih
    obtain ⟨u', hu', hp'⟩ := projN_step s hp
    exact ⟨u', hu.trans hu', hp'⟩

-- ## 3. Links to the kernel's sequential notions

theorem stepsY_of_dpar {A B : Tm} {t u : Tm} (h : DPar A B t u) : StepsY A B t u := by
  induction h with
  | refl => exact .refl _
  | S_red a b c => exact TwinPropN.stepsY_single (.S_red a b c)
  | y_red a => exact TwinPropN.stepsY_single (.y_red a)
  | app _ _ ihf ihx => exact TwinPropN.stepsY_trans (TwinPropN.stepsY_congL ihf) (TwinPropN.stepsY_congR ihx)

theorem stepsY_of_dparN {A B : Tm} {n : Nat} {t u : Tm} (h : DParN A B n t u) : StepsY A B t u := by
  induction h with
  | zero => exact .refl _
  | snoc _ s ih => exact TwinPropN.stepsY_trans ih (stepsY_of_dpar s)

theorem dpar_of_stepY {A B : Tm} {t u : Tm} (h : StepY A B t u) : DPar A B t u := by
  induction h with
  | S_red a b c => exact .S_red a b c
  | y_red a => exact .y_red a
  | appL _ ih => exact .app ih (.refl _)
  | appR _ ih => exact .app (.refl _) ih

/-- a sequential reduction of `m` steps is a parallel one of `m` steps (so `μ_par ≤ μ_seq`). -/
theorem dparN_of_stepsY {A B : Tm} {t u : Tm} (h : StepsY A B t u) : ∃ m, DParN A B m t u := by
  induction h with
  | refl t => exact ⟨0, .zero t⟩
  | tail s _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, by
      have := dparN_trans (dparN_one (dpar_of_stepY s)) hm
      rwa [Nat.add_comm] at this⟩

/-- `ProjN` refines the kernel's `Proj`. -/
theorem proj_of_projN {A B : Tm} {n : Nat} {v u : Tm} (h : ProjN A B n v u) : Proj A B v u := by
  induction h with
  | S => exact .S
  | c b => exact .c b
  | app _ _ ihf ihx => exact .app ihf ihx
  | hole hU hs => exact .hole hU (stepsY_of_dparN (cred_dparN hs))


-- ## 4. Parallel L₀: `y := S A B` maps parallel `R_y` steps to parallel S-steps and back

open TwinPP (sub hasY GSub)
open TwinLemmaB (UOcc Reach)
open TwinPStar (TArgIn)

theorem hasY_sub {X : Tm} (hX : hasY X = false) : ∀ v : Tm, hasY (sub X v) = false
  | .S => rfl
  | .c true => hX
  | .c false => rfl
  | .app f a => by
    show (hasY (sub X f) || hasY (sub X a)) = false
    rw [hasY_sub hX f, hasY_sub hX a]; rfl

theorem dpar_sub {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) {v v' : Tm} (h : DPar A B v v') :
    DPar A B (sub (sab A B) v) (sub (sab A B) v') := by
  induction h with
  | refl => exact .refl _
  | S_red a b c => exact .S_red _ _ _
  | y_red a =>
    simp only [TwinLemmaB.sub_app, TwinPP.sub_of_hasY hA, TwinPP.sub_of_hasY hB]
    exact .S_red _ _ _
  | app _ _ ihf ihx => exact .app ihf ihx

theorem dparN_sub {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) {n : Nat} {v v' : Tm}
    (h : DParN A B n v v') : DParN A B n (sub (sab A B) v) (sub (sab A B) v') := by
  induction h with
  | zero => exact .zero _
  | snoc _ s ih => exact .snoc ih (dpar_sub hA hB s)

/-- a parallel step from a normal y-free term is trivial. -/
theorem dpar_normal {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) {t w : Tm}
    (hn : TwinKappa.Free.Normal t) (ht : hasY t = false) (h : DPar A B t w) : w = t := by
  have hs := TwinPropN.steps_of_stepsY_free hA hB (stepsY_of_dpar h) ht
  cases hs with
  | refl => rfl
  | tail s _ => exact absurd s (hn _)

theorem sub_ne_y {A B : Tm} : ∀ (f : Tm), sub (sab A B) f ≠ .c true
  | .S => by intro h; cases h
  | .c true => by intro h; cases h
  | .c false => by intro h; cases h
  | .app _ _ => by intro h; cases h

/-- **every parallel step of `v[y := S A B]` is the image of a parallel `R_y` step of `v`** (L₀, parallel form). -/
theorem dpar_of_sub {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) (hn : TwinKappa.Free.Normal (sab A B)) :
    ∀ {v w : Tm}, DPar A B (sub (sab A B) v) w → ∃ v', DPar A B v v' ∧ sub (sab A B) v' = w
  | .S, w, h => ⟨.S, .refl _, by
      have h' : DPar A B (GT.S : Tm) w := h
      cases h'; rfl⟩
  | .c false, w, h => ⟨.c false, .refl _, by
      have h' : DPar A B (GT.c false : Tm) w := h
      cases h'; rfl⟩
  | .c true, w, h => by
      have h' : DPar A B (sab A B) w := h
      have hy : hasY (sab A B) = false := by
        show ((false || hasY A) || hasY B) = false
        rw [hA, hB]; rfl
      exact ⟨.c true, .refl _, (dpar_normal hA hB hn hy h').symm⟩
  | .app f a, w, h => by
    have h' : DPar A B (GT.app (sub (sab A B) f) (sub (sab A B) a)) w := h
    generalize eF : sub (sab A B) f = F at h'
    generalize eA : sub (sab A B) a = Aa at h'
    cases h' with
    | refl => exact ⟨.app f a, .refl _, by rw [TwinLemmaB.sub_app, eF, eA]⟩
    | S_red p q r =>
      subst eA
      by_cases hf : f = .c true
      · subst hf
        have e : sab A B = .app (.app .S p) q := eF
        injection e with e₁ e₂
        injection e₁ with _ e₃
        subst e₂ e₃
        refine ⟨_, .y_red a, ?_⟩
        simp only [TwinLemmaB.sub_app, TwinPP.sub_of_hasY hA, TwinPP.sub_of_hasY hB]
      · obtain ⟨g, b', rfl, eg, rfl⟩ := TwinPP.sub_eq_app hf eF
        by_cases hg : g = .c true
        · subst hg
          have e : sab A B = .app .S p := eg
          injection e with e₁ _
          cases e₁
        · obtain ⟨h₀, a', rfl, eh, rfl⟩ := TwinPP.sub_eq_app hg eg
          by_cases hh : h₀ = .c true
          · subst hh
            have e : sab A B = .S := eh
            cases e
          · obtain rfl := TwinPP.sub_eq_S hh eh
            exact ⟨_, .S_red a' b' a, rfl⟩
    | y_red x => exact absurd eF (sub_ne_y f)
    | app sf sx =>
      subst eF eA
      obtain ⟨f', hf', ef⟩ := dpar_of_sub hA hB hn sf
      obtain ⟨a', ha', ea⟩ := dpar_of_sub hA hB hn sx
      exact ⟨_, .app hf' ha', by rw [TwinLemmaB.sub_app, ef, ea]⟩

theorem dparN_of_sub {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) (hn : TwinKappa.Free.Normal (sab A B))
    {n : Nat} {v w : Tm} (h : DParN A B n (sub (sab A B) v) w) : ∃ v', DParN A B n v v' ∧ sub (sab A B) v' = w := by
  generalize e : sub (sab A B) v = t at h
  induction h with
  | zero => exact ⟨v, .zero _, e⟩
  | snoc _ s ih =>
    obtain ⟨v₁, h₁, rfl⟩ := ih e
    obtain ⟨v', h', e'⟩ := dpar_of_sub hA hB hn s
    exact ⟨v', .snoc h₁ h', e'⟩

-- ## 5. Arguments of y-headed terms; the head-preserving substitution

/-- `u` is one of the arguments of the y-headed `U = y u₁ … u_k`. -/
inductive YArg : Tm → Tm → Prop
  | base (a : Tm) : YArg a (.app (.c true) a)
  | here {f : Tm} (a : Tm) : YH f → YArg a (.app f a)
  | left {f a x : Tm} : YArg a f → YArg a (.app f x)

theorem yarg_node {u : Tm} : ∀ {U : Tm}, YArg u U → ∃ f, GSub (.app f u) U := by
  intro U h
  induction h with
  | base a => exact ⟨_, .refl _⟩
  | here a _ => exact ⟨_, .refl _⟩
  | left _ ih => obtain ⟨f, g⟩ := ih; exact ⟨f, .left g⟩

/-- `HS U U'`: `U' = y u₁[y := S A B] … u_k[y := S A B]` (the head y kept). -/
inductive HS (A B : Tm) : Tm → Tm → Prop
  | base (a : Tm) : HS A B (.app (.c true) a) (.app (.c true) (sub (sab A B) a))
  | app {f g : Tm} (a : Tm) : HS A B f g → HS A B (.app f a) (.app g (sub (sab A B) a))

theorem hs_exists {A B : Tm} : ∀ {U : Tm}, YH U → ∃ U', HS A B U U' ∧ YH U' := by
  intro U h
  induction h with
  | base a => exact ⟨_, .base a, .base _⟩
  | app a _ ih => obtain ⟨g, hg, hy⟩ := ih; exact ⟨_, .app a hg, .app _ hy⟩

theorem hs_arg {A B : Tm} {U U' : Tm} (h : HS A B U U') : ∀ {p : Tm}, YArg p U' → ∃ u, YArg u U ∧ p = sub (sab A B) u := by
  induction h with
  | base a => intro p hp; cases hp with
    | base => exact ⟨a, .base a, rfl⟩
    | here _ hf => cases hf
    | left hf => cases hf
  | app a hfg ih =>
    intro p hp
    cases hp with
    | base => cases hfg
    | here _ _ =>
      have : ∀ {f g : Tm}, HS A B f g → YH f := by
        intro f g h; induction h with
        | base a => exact .base a
        | app a _ ih => exact .app a ih
      exact ⟨a, .here a (this hfg), rfl⟩
    | left hp' => obtain ⟨u, hu, e⟩ := ih hp'; exact ⟨u, .left hu, e⟩

theorem hs_free {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) {U U' : Tm} (h : HS A B U U') {p : Tm}
    (hp : YArg p U') : hasY p = false := by
  obtain ⟨u, _, rfl⟩ := hs_arg h hp
  exact hasY_sub (by show ((false || hasY A) || hasY B) = false; rw [hA, hB]; rfl) u

theorem rootC_sub {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) {t t' : Tm} (h : RootC A B t t') :
    RootC A B (sub (sab A B) t) (sub (sab A B) t') := by
  cases h with
  | S_red a b c => exact .S_red _ _ _
  | y_red a =>
    simp only [TwinLemmaB.sub_app, TwinPP.sub_of_hasY hA, TwinPP.sub_of_hasY hB]
    exact .S_red _ _ _

theorem cred_hs {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) {n : Nat} {U T : Tm}
    (h : CRed A B n U T) : ∀ {U' : Tm}, HS A B U U' → CRed A B n U' (sub (sab A B) T) := by
  induction h with
  | base ha =>
    intro U' hs
    cases hs with
    | base =>
      have e : ∀ a' : Tm, sub (sab A B) (.app (.app A a') (.app B a')) =
          .app (.app A (sub (sab A B) a')) (.app B (sub (sab A B) a')) := by
        intro a'; simp only [TwinLemmaB.sub_app, TwinPP.sub_of_hasY hA, TwinPP.sub_of_hasY hB]
      rw [e]; exact .base (dparN_sub hA hB ha)
    | app _ hg => cases hg
  | abs1 hU hc hr ih =>
    intro U' hs
    cases hs with
    | base => cases (cred_yh hU)
    | app _ hg => exact .abs1 (ih hg) (dparN_sub hA hB hc) (rootC_sub hA hB hr)
  | abs2 hU hb hc hr ih =>
    intro U' hs
    cases hs with
    | app _ hg =>
      cases hg with
      | base => cases (cred_yh hU)
      | app _ hg' => exact .abs2 (ih hg') (dparN_sub hA hB hb) (dparN_sub hA hB hc) (rootC_sub hA hB hr)
  | snoc _ s ih =>
    intro U' hs
    exact .snoc (ih hs) (dpar_sub hA hB s)

-- ## 6. C82 (C81 repaired, y-form) and the converse of Proposition R

/-- **C82, y-form** (C81 with the reduction required to consume every argument; read through L₀ it is the τ′-form
`τ' p₁ … p_k`, each `p_j` inside some contracted redex, `p₁` by the head redex `S A B p₁` — for pure arguments the
two forms are equivalent at TT sides, `c82_iff_c82yP_TT`): for a y-headed
`U = y p₁ … p_k` with **y-free** arguments, if a complete fired reduction of `U` of `L` parallel steps ends in a term
with `τ` as an argument, then some `p_j` reaches a term showing `τ` unapplied within `L - 1` parallel steps.
A y-free `Tm` may contain the second inert atom `c false`, so `C82y` is **stronger** than the pure-S C82 of R77 §1.3
(`C82` in §8, τ′-form; `C82yP`, its y-form; `c82yP_of_c82y`; at TT sides `C82y ⇒ C82`, `c82_of_c82y_TT`). (R76's C81, without the consumption requirement, is
false: §7, §9.) -/
def C82y (A B τ : Tm) : Prop :=
  ∀ {U T : Tm} {L : Nat}, YH U → (∀ p, YArg p U → hasY p = false) → CRed A B L U T → TArgIn τ T →
    ∃ p, YArg p U ∧ ∃ w, DParN A B (L - 1) p w ∧ UOcc τ w

/-- **C82 lifts to y-containing arguments** (parallel L₀ both ways + non-nesting). -/
theorem c82y_lift {A B τ : Tm} (hA : hasY A = false) (hB : hasY B = false) (hn : TwinKappa.Free.Normal (sab A B))
    (hτ : hasY τ = false) (h₁ : ¬ GSub τ (sab A B)) (h₂ : ¬ GSub (sab A B) τ) (hC : C82y A B τ)
    {U T : Tm} {L : Nat} (hU : YH U) (hr : CRed A B L U T) (hT : TArgIn τ T) :
    ∃ u, YArg u U ∧ ∃ w, DParN A B (L - 1) u w ∧ UOcc τ w := by
  obtain ⟨U', hs, hU'⟩ := hs_exists (A := A) (B := B) hU
  obtain ⟨p, hp, w', hw', ho⟩ :=
    hC hU' (fun p hp => hs_free hA hB hs hp) (cred_hs hA hB hr hs) (TwinLemmaB.targ_sub_of hτ hT)
  obtain ⟨u, hu, rfl⟩ := hs_arg hs hp
  obtain ⟨w, hw, rfl⟩ := dparN_of_sub hA hB hn hw'
  exact ⟨u, hu, w, hw, (TwinLemmaB.uocc_sub_iff hτ h₁ h₂).mp ho⟩

theorem targ_gsub_lift {X s : Tm} (h : TArgIn X s) : ∀ {w : Tm}, GSub s w → TArgIn X w := by
  intro w g
  induction g with
  | refl => exact h
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem steps_in_place {m m' : Tm} (hs : GT.Steps m m') : ∀ {w : Tm}, GSub m w → ∃ w', GT.Steps w w' ∧ GSub m' w' := by
  induction hs with
  | refl => intro w g; exact ⟨w, .refl _, g⟩
  | tail s _ ih =>
    intro w g
    obtain ⟨w₁, s₁, g₁⟩ := TwinPropN.gsub_step s g
    obtain ⟨w', s', g'⟩ := ih g₁
    exact ⟨w', .tail s₁ s', g'⟩

/-- an argument occurrence in `v` is one in `v°` or lies inside a hole, with the hole's fired reduction. -/
theorem projN_occ {A B τ : Tm} (hA : hasY A = false) (hB : hasY B = false) (hτ : hasY τ = false)
    (hi : ∀ T, GSub T τ → T ≠ τ → TwinLemmaB.lc T ≤ TwinLemmaB.lc (sab A B))
    (hii : ∀ u, GT.Steps u τ → TwinLemmaB.isSAB u = true) {n : Nat} :
    ∀ {v u : Tm}, ProjN A B n v u → TArgIn τ v →
      TArgIn τ u ∨ ∃ U, GSub U u ∧ YH U ∧ ∃ T, CRed A B n U T ∧ TArgIn τ T := by
  intro v u h
  induction h with
  | S => intro h; cases h
  | c => intro h; cases h
  | @app f x f' x' _ hx ihf ihx =>
    intro h
    cases h with
    | here =>
      rw [TwinPropN.proj_noHole hA hB hτ hi hii (proj_of_projN hx) (.refl _)]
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

/-- **C82 ∧ Claim P ⇒ C77** at any side `τ` (filler `S A B`) satisfying TT's per-pair facts: y-free, `S A B`
normal, non-nesting both ways, Proposition L's (i) and (ii). For every term `t` with TF (no S-reduct, y inert,
shows `τ` unapplied), no `R_y`-reduct of `t` shows `τ` unapplied. -/
theorem c77_of_c82 {A B τ : Tm} (hA : hasY A = false) (hB : hasY B = false) (hn : TwinKappa.Free.Normal (sab A B))
    (hτ : hasY τ = false) (h₁ : ¬ GSub τ (sab A B)) (h₂ : ¬ GSub (sab A B) τ)
    (hi : ∀ T, GSub T τ → T ≠ τ → TwinLemmaB.lc T ≤ TwinLemmaB.lc (sab A B))
    (hii : ∀ u, GT.Steps u τ → TwinLemmaB.isSAB u = true) (hC : C82y A B τ) (t : Tm)
    (htf : ¬ Reach (UOcc τ) t) : ¬ ∃ v, StepsY A B t v ∧ UOcc τ v := by
  rintro ⟨v, hv, ho⟩
  obtain ⟨L, hL⟩ := dparN_of_stepsY hv
  -- strong induction on the parallel length
  have key : ∀ L : Nat, ∀ t : Tm, ¬ Reach (UOcc τ) t → ∀ v, DParN A B L t v → ¬ UOcc τ v := by
    intro L
    induction L using Nat.strongRecOn with
    | _ L ih =>
      intro t htf v hv ho
      obtain ⟨v₀, hs, hp⟩ := claimP hv
      rcases ho with rfl | ha
      · exact htf ⟨v₀, hs, .inl (TwinPropN.proj_noHole hA hB hτ hi hii (proj_of_projN hp) (.refl _))⟩
      · rcases projN_occ hA hB hτ hi hii hp ha with h' | ⟨U, g, hU, T, hr, hT⟩
        · exact htf ⟨v₀, hs, .inr h'⟩
        · obtain ⟨u, hu, w, hw, hwo⟩ := c82y_lift hA hB hn hτ h₁ h₂ hC hU hr hT
          have hL : 1 ≤ L := cred_pos hr
          -- TF transfers to the argument `u` (an argument of a y-spine inside the S-reduct `v₀`)
          have htu : ¬ Reach (UOcc τ) u := by
            rintro ⟨u', hu', hou⟩
            obtain ⟨f, gf⟩ := yarg_node hu
            obtain ⟨w₁, hs₁, g₁⟩ := steps_in_place (GT.Steps.congR (f := f) hu') (TwinPropN.gsub_trans gf g)
            have : TArgIn τ (.app f u') := by
              rcases hou with rfl | h''
              · exact .here _
              · exact .right h''
            exact htf ⟨w₁, hs.trans hs₁, .inr (targ_gsub_lift this g₁)⟩
          exact ih (L - 1) (by omega) u htu w hw hwo
  exact key L t htf v hL ho

/-- **C82 ⇒ C77 on every TT pair** (the TT form, as `TwinTT.propL_TT`): for a pair satisfying TT (in particular every
member of Θ / Ω_k / K, `TwinTT.tt_of_schema`), side `τ₁` with filler `τ₂ = S A B`: C82 at this side implies C77 at it —
a term with TF (no S-reduct shows `τ₁` unapplied) has no `R_y`-reduct showing `τ₁` unapplied. -/
theorem c77_of_c82_TT {τ₁ τ₂ : Term} (h : TwinTT.TT τ₁ τ₂) {A B : Tm} (e : TwinPP.ofT τ₂ = sab A B)
    (hC : C82y A B (TwinPP.ofT τ₁)) (t : Tm) (htf : ¬ Reach (UOcc (TwinPP.ofT τ₁)) t) :
    ¬ ∃ v, StepsY A B t v ∧ UOcc (TwinPP.ofT τ₁) v := by
  obtain ⟨hA, hB, hN⟩ := TwinLemmaB.side_data h.s₂.normal e
  have h₁ := h.nn₁; have h₂ := h.nn₂
  rw [e] at h₁ h₂
  exact c77_of_c82 hA hB hN (TwinPP.hasY_ofT τ₁) h₁ h₂
    (fun T g ne => by rw [← e]; exact TwinPropN.condI_sound h.s₁.ci T g ne) h.s₁.cii hC t htf

-- ## 7. The C81 counterexample instance (P1, side 2; filler twin₁ = S A B, A = S (S S) S, B = S S S)

section C81ctl
local notation "𝕊" => (GT.S : Tm)
local infixl:90 " ⬝ " => GT.app

/-- τ = twin₂ = `S (S S (S S S)) (S (S S S) S)`. -/
def τ₂c : Tm := 𝕊 ⬝ (𝕊 ⬝ 𝕊 ⬝ (𝕊 ⬝ 𝕊 ⬝ 𝕊)) ⬝ (𝕊 ⬝ (𝕊 ⬝ 𝕊 ⬝ 𝕊) ⬝ 𝕊)
def Ac : Tm := 𝕊 ⬝ (𝕊 ⬝ 𝕊) ⬝ 𝕊
def Bc : Tm := 𝕊 ⬝ 𝕊 ⬝ 𝕊
/-- p = `S (S S (S S) S) (S (S S S) S)`, one step from τ. -/
def pc : Tm := 𝕊 ⬝ (𝕊 ⬝ 𝕊 ⬝ (𝕊 ⬝ 𝕊) ⬝ 𝕊) ⬝ (𝕊 ⬝ (𝕊 ⬝ 𝕊 ⬝ 𝕊) ⬝ 𝕊)

theorem twin_ctl_sides : TwinPP.ofT twin₂ = τ₂c ∧ TwinPP.ofT twin₁ = sab Ac Bc := ⟨rfl, rfl⟩

/-- **the C81 counterexample** [kernel]: one parallel step of `y S p` contracts the head y-redex together
with the redex inside the second argument `p`, and ends with τ as an argument (strictly below the root); neither
argument shows τ after `1 - 1 = 0` steps. Through L₀: τ' S p, τ' = twin₁, one parallel step. -/
theorem c81_counterexample :
    DPar Ac Bc (.app (.app (.c true) 𝕊) pc) (.app (.app (.app Ac 𝕊) (.app Bc 𝕊)) τ₂c) ∧
    TArgIn τ₂c (.app (.app (.app Ac 𝕊) (.app Bc 𝕊)) τ₂c) ∧
    ¬ UOcc τ₂c 𝕊 ∧ ¬ UOcc τ₂c pc := by
  refine ⟨.app (.y_red _) (.app (.app (.refl _) (.S_red _ _ _)) (.refl _)), .here _, ?_, ?_⟩
  · rintro (h | h)
    · cases h
    · cases h
  · rintro (h | h)
    · exact absurd h (by decide)
    · have := (TwinLemmaB.targB_iff (X := τ₂c) (w := pc)).mpr h
      revert this; decide
end C81ctl


-- ## 8. The pure restriction (R77 review m1): pure C82 ⇒ C77 on {S, y}-terms

/-- `t` contains no `c false` (the second inert atom): the `{S, y}`-terms. -/
def cFree : Tm → Bool
  | .S => true
  | .c b => b
  | .app f x => cFree f && cFree x

/-- `t` is a pure S-term (no atom at all). -/
def pureS : Tm → Bool
  | .S => true
  | .c _ => false
  | .app f x => pureS f && pureS x

theorem hasY_of_pureS : ∀ {t : Tm}, pureS t = true → hasY t = false
  | .S, _ => rfl
  | .c _, h => by cases h
  | .app f x, h => by
    simp only [pureS, Bool.and_eq_true] at h
    show (hasY f || hasY x) = false
    rw [hasY_of_pureS h.1, hasY_of_pureS h.2]; rfl

theorem cFree_step {t t' : Tm} (h : GT.Step t t') : cFree t = true → cFree t' = true := by
  induction h with
  | S_red a b c => intro h; simp_all [cFree]
  | appL _ ih => intro h; simp only [cFree, Bool.and_eq_true] at h ⊢; exact ⟨ih h.1, h.2⟩
  | appR _ ih => intro h; simp only [cFree, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih h.2⟩

theorem cFree_steps {t t' : Tm} (h : GT.Steps t t') : cFree t = true → cFree t' = true := by
  induction h with
  | refl => exact id
  | tail s _ ih => exact fun h => ih (cFree_step s h)

theorem cFree_gsub {s t : Tm} (g : GSub s t) : cFree t = true → cFree s = true := by
  induction g with
  | refl => exact id
  | left _ ih => intro h; simp only [cFree, Bool.and_eq_true] at h; exact ih h.1
  | right _ ih => intro h; simp only [cFree, Bool.and_eq_true] at h; exact ih h.2

/-- substituting a pure filler into a `{S, y}`-term gives a pure term. -/
theorem pureS_sub {X : Tm} (hX : pureS X = true) : ∀ {u : Tm}, cFree u = true → pureS (sub X u) = true
  | .S, _ => rfl
  | .c true, _ => hX
  | .c false, h => by cases h
  | .app f a, h => by
    simp only [cFree, Bool.and_eq_true] at h
    show (pureS (sub X f) && pureS (sub X a)) = true
    rw [pureS_sub hX h.1, pureS_sub hX h.2]; rfl

theorem pureS_ofT : ∀ {t : Term}, KFree t → pureS (TwinPP.ofT t) = true
  | .S, _ => rfl
  | .app _ _, .app h₁ h₂ => by
    show (pureS (TwinPP.ofT _) && pureS (TwinPP.ofT _)) = true
    rw [pureS_ofT h₁, pureS_ofT h₂]; rfl

theorem yarg_gsub {u U : Tm} (h : YArg u U) : GSub u U := by
  obtain ⟨f, g⟩ := yarg_node h
  exact TwinPropN.gsub_trans (.right (.refl u)) g

/-- **C82 for pure arguments, y-form**: `C82y` with every argument of the y-headed `U` a pure S-term. -/
def C82yP (A B τ : Tm) : Prop :=
  ∀ {U T : Tm} {L : Nat}, YH U → (∀ p, YArg p U → pureS p = true) → CRed A B L U T → TArgIn τ T →
    ∃ p, YArg p U ∧ ∃ w, DParN A B (L - 1) p w ∧ UOcc τ w

/-- `C82y` (arguments any y-free terms) implies its pure restriction. -/
theorem c82yP_of_c82y {A B τ : Tm} (h : C82y A B τ) : C82yP A B τ :=
  fun hU hp hr hT => h hU (fun p hq => hasY_of_pureS (hp p hq)) hr hT

/-- **pure C82 lifts to `{S, y}`-arguments** (as `c82y_lift`, with every argument of `U` free of `c false`). -/
theorem c82yP_lift {A B τ : Tm} (hA : pureS A = true) (hB : pureS B = true) (hn : TwinKappa.Free.Normal (sab A B))
    (hτ : hasY τ = false) (h₁ : ¬ GSub τ (sab A B)) (h₂ : ¬ GSub (sab A B) τ) (hC : C82yP A B τ)
    {U T : Tm} {L : Nat} (hU : YH U) (hc : ∀ u, YArg u U → cFree u = true) (hr : CRed A B L U T)
    (hT : TArgIn τ T) : ∃ u, YArg u U ∧ ∃ w, DParN A B (L - 1) u w ∧ UOcc τ w := by
  have hA' := hasY_of_pureS hA
  have hB' := hasY_of_pureS hB
  have hX : pureS (sab A B) = true := by
    show ((true && pureS A) && pureS B) = true
    rw [hA, hB]; rfl
  obtain ⟨U', hs, hU'⟩ := hs_exists (A := A) (B := B) hU
  obtain ⟨p, hp, w', hw', ho⟩ := hC hU' (fun p hp => by
      obtain ⟨u, hu, rfl⟩ := hs_arg hs hp
      exact pureS_sub hX (hc u hu))
    (cred_hs hA' hB' hr hs) (TwinLemmaB.targ_sub_of hτ hT)
  obtain ⟨u, hu, rfl⟩ := hs_arg hs hp
  obtain ⟨w, hw, rfl⟩ := dparN_of_sub hA' hB' hn hw'
  exact ⟨u, hu, w, hw, (TwinLemmaB.uocc_sub_iff hτ h₁ h₂).mp ho⟩

/-- **C77 at a side** (on `{S, y}`-terms, as R75 / R76 state it): for every `t` free of `c false` with TF (no
S-reduct, y inert, shows `τ` unapplied), no `R_y`-reduct of `t` shows `τ` unapplied. -/
def C77 (A B τ : Tm) : Prop :=
  ∀ t : Tm, cFree t = true → ¬ Reach (UOcc τ) t → ¬ ∃ v, StepsY A B t v ∧ UOcc τ v

/-- **pure C82 (y-form) ∧ Claim P ⇒ C77 on `{S, y}`-terms**, at any side with TT's per-pair facts (as `c77_of_c82`;
every hole argument of an S-reduct of a `{S, y}`-term is free of `c false`, so pure C82 suffices). -/
theorem c77_of_c82yP {A B τ : Tm} (hA : pureS A = true) (hB : pureS B = true) (hn : TwinKappa.Free.Normal (sab A B))
    (hτ : hasY τ = false) (h₁ : ¬ GSub τ (sab A B)) (h₂ : ¬ GSub (sab A B) τ)
    (hi : ∀ T, GSub T τ → T ≠ τ → TwinLemmaB.lc T ≤ TwinLemmaB.lc (sab A B))
    (hii : ∀ u, GT.Steps u τ → TwinLemmaB.isSAB u = true) (hC : C82yP A B τ) : C77 A B τ := by
  have hA' := hasY_of_pureS hA
  have hB' := hasY_of_pureS hB
  intro t hct htf ⟨v, hv, ho⟩
  obtain ⟨L, hL⟩ := dparN_of_stepsY hv
  have key : ∀ L : Nat, ∀ t : Tm, cFree t = true → ¬ Reach (UOcc τ) t → ∀ v, DParN A B L t v → ¬ UOcc τ v := by
    intro L
    induction L using Nat.strongRecOn with
    | _ L ih =>
      intro t hct htf v hv ho
      obtain ⟨v₀, hs, hp⟩ := claimP hv
      rcases ho with rfl | ha
      · exact htf ⟨v₀, hs, .inl (TwinPropN.proj_noHole hA' hB' hτ hi hii (proj_of_projN hp) (.refl _))⟩
      · rcases projN_occ hA' hB' hτ hi hii hp ha with h' | ⟨U, g, hU, T, hr, hT⟩
        · exact htf ⟨v₀, hs, .inr h'⟩
        · have hcU : cFree U = true := cFree_gsub g (cFree_steps hs hct)
          obtain ⟨u, hu, w, hw, hwo⟩ :=
            c82yP_lift hA hB hn hτ h₁ h₂ hC hU (fun u hu => cFree_gsub (yarg_gsub hu) hcU) hr hT
          have hL : 1 ≤ L := cred_pos hr
          have htu : ¬ Reach (UOcc τ) u := by
            rintro ⟨u', hu', hou⟩
            obtain ⟨f, gf⟩ := yarg_node hu
            obtain ⟨w₁, hs₁, g₁⟩ := steps_in_place (GT.Steps.congR (f := f) hu') (TwinPropN.gsub_trans gf g)
            have : TArgIn τ (.app f u') := by
              rcases hou with rfl | h''
              · exact .here _
              · exact .right h''
            exact htf ⟨w₁, hs.trans hs₁, .inr (targ_gsub_lift this g₁)⟩
          exact ih (L - 1) (by omega) u (cFree_gsub (yarg_gsub hu) hcU) htu w hw hwo
  exact key L t hct htf v hL ho

-- ### C82 in τ′-form over pure terms (R77 §1.3, as corrected), and its link to the y-form

/-- `U = h p₁ … p_k`, `k ≥ 1` (a spine headed by `h`). -/
inductive HSp (h : Tm) : Tm → Prop
  | base (a : Tm) : HSp h (.app h a)
  | app {f : Tm} (a : Tm) : HSp h f → HSp h (.app f a)

/-- `p` is one of the arguments of the `h`-headed spine `U`. -/
inductive HArg (h : Tm) : Tm → Tm → Prop
  | base (a : Tm) : HArg h a (.app h a)
  | here {f : Tm} (a : Tm) : HSp h f → HArg h a (.app f a)
  | left {f a x : Tm} : HArg h a f → HArg h a (.app f x)

/-- **a complete reduction of `τ′ p₁ … p_k`** (`τ′ = S A B`) of `n` parallel steps: as `CRed`, with the head redex
`S A B p₁` in place of the y-redex (`base`: `p₁` reduced for `n` steps, then the head redex contracted, `p₁′`
untouched); every further argument is consumed by the root contraction that absorbs it (`abs1`, `abs2`); `snoc` adds
a parallel step anywhere. On pure arguments no y-step can occur, so these are S-reductions. -/
inductive CRedS (A B : Tm) : Nat → Tm → Tm → Prop
  | base {n : Nat} {a a' : Tm} : DParN A B n a a' → CRedS A B (n + 1) (.app (sab A B) a) (.app (.app A a') (.app B a'))
  | abs1 {n : Nat} {U T₀ c c' T₁ : Tm} : CRedS A B n U T₀ → DParN A B n c c' → RootC A B (.app T₀ c') T₁ →
      CRedS A B (n + 1) (.app U c) T₁
  | abs2 {n : Nat} {U T₀ b b' c c' T₁ : Tm} : CRedS A B n U T₀ → DParN A B n b b' → DParN A B n c c' →
      RootC A B (.app (.app T₀ b') c') T₁ → CRedS A B (n + 1) (.app (.app U b) c) T₁
  | snoc {n : Nat} {U T T' : Tm} : CRedS A B n U T → DPar A B T T' → CRedS A B (n + 1) U T'

/-- **C82** (the inductive form of R77 §1.3's C82, as corrected; pure S): at a side `τ` with filler `τ′ = S A B`, for pure `p₁, …, p_k`
(`k ≥ 1`), if a reduction of `τ′ p⃗` of `L` parallel steps consumes every argument (`CRedS`) and ends with `τ`
as an argument (unapplied, strictly below the root), then some `p_j` reaches a term showing `τ` unapplied (the root
counts) within `L - 1` parallel steps. -/
def C82 (A B τ : Tm) : Prop :=
  ∀ {U T : Tm} {L : Nat}, HSp (sab A B) U → (∀ p, HArg (sab A B) p U → pureS p = true) → CRedS A B L U T →
    TArgIn τ T → ∃ p, HArg (sab A B) p U ∧ ∃ w, DParN A B (L - 1) p w ∧ UOcc τ w

theorem hsp_lt {h : Tm} : ∀ {U : Tm}, HSp h U → TwinLemmaB.lc h < TwinLemmaB.lc U := by
  intro U hU
  induction hU with
  | base a => have := TwinLemmaB.lc_pos a; show _ < _ + _; omega
  | app a _ ih => have := TwinLemmaB.lc_pos a; show _ < _ + _; omega

theorem harg_lt {h : Tm} : ∀ {q V : Tm}, HArg h q V → TwinLemmaB.lc h < TwinLemmaB.lc V := by
  intro q V hq
  induction hq with
  | base a => have := TwinLemmaB.lc_pos a; show _ < _ + _; omega
  | here a hs => have := hsp_lt hs; show _ < _ + _; omega
  | left _ ih => show _ < _ + _; omega

theorem sub_hsp {A B : Tm} : ∀ {U : Tm}, YH U → HSp (sab A B) (sub (sab A B) U) := by
  intro U hU
  induction hU with
  | base a => exact .base _
  | app a _ ih => exact .app _ ih

theorem harg_sub {A B : Tm} : ∀ {U : Tm}, YH U → ∀ {q : Tm}, HArg (sab A B) q (sub (sab A B) U) →
    ∃ p, YArg p U ∧ q = sub (sab A B) p := by
  intro U hU
  induction hU with
  | base a =>
    intro q hq
    have hq' : HArg (sab A B) q (.app (sab A B) (sub (sab A B) a)) := hq
    generalize ea : sub (sab A B) a = a' at hq'
    cases hq' with
    | base => exact ⟨a, .base a, ea.symm⟩
    | here _ hf => exact absurd (hsp_lt hf) (Nat.lt_irrefl _)
    | left hf =>
      exfalso
      have : ∀ {q V : Tm}, HArg (sab A B) q V → TwinLemmaB.lc (sab A B) < TwinLemmaB.lc V := by
        intro q V h
        induction h with
        | base a => have := TwinLemmaB.lc_pos a; show _ < _ + _; omega
        | here a hs => have := hsp_lt hs; show _ < _ + _; omega
        | left _ ih => show _ < _ + _; omega
      exact absurd (this hf) (Nat.lt_irrefl _)
  | @app f a hf ih =>
    intro q hq
    have hq' : HArg (sab A B) q (.app (sub (sab A B) f) (sub (sab A B) a)) := hq
    generalize eF : sub (sab A B) f = F at hq'
    generalize ea : sub (sab A B) a = a' at hq'
    cases hq' with
    | base =>
      have := hsp_lt (sub_hsp (A := A) (B := B) hf)
      rw [eF] at this
      exact absurd this (Nat.lt_irrefl _)
    | here _ _ => exact ⟨a, .here a hf, ea.symm⟩
    | left hf' =>
      subst eF
      obtain ⟨p, hp, e⟩ := ih hf'
      exact ⟨p, .left hp, e⟩

/-- a complete fired reduction of `y p⃗` maps under `y := S A B` to a complete reduction of `τ′ p⃗[y := τ′]`. -/
theorem credS_of_cred {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) {n : Nat} {U T : Tm}
    (h : CRed A B n U T) : CRedS A B n (sub (sab A B) U) (sub (sab A B) T) := by
  induction h with
  | base ha =>
    have e : ∀ a' : Tm, sub (sab A B) (.app (.app A a') (.app B a')) =
        .app (.app A (sub (sab A B) a')) (.app B (sub (sab A B) a')) := by
      intro a'; simp only [TwinLemmaB.sub_app, TwinPP.sub_of_hasY hA, TwinPP.sub_of_hasY hB]
    rw [e]; exact .base (dparN_sub hA hB ha)
  | abs1 _ hc hr ih => exact .abs1 ih (dparN_sub hA hB hc) (rootC_sub hA hB hr)
  | abs2 _ hb hc hr ih => exact .abs2 ih (dparN_sub hA hB hb) (dparN_sub hA hB hc) (rootC_sub hA hB hr)
  | snoc _ s ih => exact .snoc ih (dpar_sub hA hB s)

/-- **C82 (τ′-form, pure) ⇒ C82 (y-form, pure)** (L₀, the direction needed). -/
theorem c82yP_of_c82 {A B τ : Tm} (hA : hasY A = false) (hB : hasY B = false) (hτ : hasY τ = false)
    (hC : C82 A B τ) : C82yP A B τ := by
  intro U T L hU hp hr hT
  have hfix : ∀ p, YArg p U → sub (sab A B) p = p := fun p hq => TwinPP.sub_of_hasY (hasY_of_pureS (hp p hq))
  obtain ⟨q, hq, w, hw, ho⟩ := hC (sub_hsp hU)
    (fun q hq => by
      obtain ⟨p, hp', rfl⟩ := harg_sub hU hq
      rw [hfix p hp']; exact hp p hp')
    (credS_of_cred hA hB hr) (TwinLemmaB.targ_sub_of hτ hT)
  obtain ⟨p, hp', rfl⟩ := harg_sub hU hq
  rw [hfix p hp'] at hw
  exact ⟨p, hp', w, hw, ho⟩

-- ### The converse: C82 (y-form, pure) ⇒ C82 (τ′-form) under normal `S A B` and non-nesting (reverse L₀)

theorem targ_lt {X : Tm} : ∀ {w : Tm}, TArgIn X w → TwinLemmaB.lc X < TwinLemmaB.lc w := by
  intro w h
  induction h with
  | here f => have := TwinLemmaB.lc_pos f; show _ < _ + _; omega
  | left _ ih => show _ < _ + _; omega
  | right _ ih => show _ < _ + _; omega

theorem credS_hsp {A B : Tm} {n : Nat} {U T : Tm} (h : CRedS A B n U T) : HSp (sab A B) U := by
  induction h with
  | base _ => exact .base _
  | abs1 _ _ _ ih => exact .app _ ih
  | abs2 _ _ _ _ ih => exact .app _ (.app _ ih)
  | snoc _ _ ih => exact ih

/-- every root contraction of `v[y := S A B]` is the image of a root contraction of `v`. -/
theorem rootC_of_sub {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) :
    ∀ {v w : Tm}, RootC A B (sub (sab A B) v) w → ∃ v', RootC A B v v' ∧ sub (sab A B) v' = w
  | .S, w, h => by
      have h' : RootC A B (GT.S : Tm) w := h
      cases h'
  | .c false, w, h => by
      have h' : RootC A B (GT.c false : Tm) w := h
      cases h'
  | .c true, w, h => by
      have h' : RootC A B (sab A B) w := h
      cases h'
  | .app f a, w, h => by
    have h' : RootC A B (GT.app (sub (sab A B) f) (sub (sab A B) a)) w := h
    generalize eF : sub (sab A B) f = F at h'
    generalize eA : sub (sab A B) a = Aa at h'
    cases h' with
    | S_red p q r =>
      subst eA
      by_cases hf : f = .c true
      · subst hf
        have e : sab A B = .app (.app .S p) q := eF
        injection e with e₁ e₂
        injection e₁ with _ e₃
        subst e₂ e₃
        refine ⟨_, .y_red a, ?_⟩
        simp only [TwinLemmaB.sub_app, TwinPP.sub_of_hasY hA, TwinPP.sub_of_hasY hB]
      · obtain ⟨g, b', rfl, eg, rfl⟩ := TwinPP.sub_eq_app hf eF
        by_cases hg : g = .c true
        · subst hg
          have e : sab A B = .app .S p := eg
          injection e with e₁ _
          cases e₁
        · obtain ⟨h₀, a', rfl, eh, rfl⟩ := TwinPP.sub_eq_app hg eg
          by_cases hh : h₀ = .c true
          · subst hh
            have e : sab A B = .S := eh
            cases e
          · obtain rfl := TwinPP.sub_eq_S hh eh
            exact ⟨_, .S_red a' b' a, rfl⟩
    | y_red x => exact absurd eF (sub_ne_y f)

/-- a y-headed `Uy` whose image is `U c` (with `U` a `τ′`-spine) splits as `f cy`. -/
theorem yh_sub_app {A B : Tm} {Uy U c : Tm} (hU : YH Uy) (e : sub (sab A B) Uy = .app U c) (hs : HSp (sab A B) U) :
    ∃ f cy, Uy = .app f cy ∧ YH f ∧ sub (sab A B) f = U ∧ sub (sab A B) cy = c := by
  cases hU with
  | base a =>
    have e' : GT.app (sab A B) (sub (sab A B) a) = .app U c := e
    injection e' with e₁ _
    subst e₁
    exact absurd (hsp_lt hs) (Nat.lt_irrefl _)
  | app a hf =>
    have e' : GT.app (sub (sab A B) _) (sub (sab A B) a) = .app U c := e
    injection e' with e₁ e₂
    exact ⟨_, a, rfl, hf, e₁, e₂⟩

/-- **reverse L₀ on complete reductions**: a complete reduction of `τ′ p⃗` is the image of a complete fired
reduction of any y-headed preimage. -/
theorem credS_lift {A B : Tm} (hA : hasY A = false) (hB : hasY B = false) (hn : TwinKappa.Free.Normal (sab A B))
    {n : Nat} {U T : Tm} (h : CRedS A B n U T) :
    ∀ {Uy : Tm}, YH Uy → sub (sab A B) Uy = U → ∃ Ty, CRed A B n Uy Ty ∧ sub (sab A B) Ty = T := by
  induction h with
  | @base n a a' ha =>
    intro Uy hU e
    cases hU with
    | base x =>
      have e' : GT.app (sab A B) (sub (sab A B) x) = .app (sab A B) a := e
      injection e' with _ e₂
      subst e₂
      obtain ⟨v, hv, rfl⟩ := dparN_of_sub hA hB hn ha
      refine ⟨_, .base hv, ?_⟩
      simp only [TwinLemmaB.sub_app, TwinPP.sub_of_hasY hA, TwinPP.sub_of_hasY hB]
    | app x hf =>
      have e' : GT.app (sub (sab A B) _) (sub (sab A B) x) = .app (sab A B) a := e
      injection e' with e₁ _
      have := hsp_lt (sub_hsp (A := A) (B := B) hf)
      rw [e₁] at this
      exact absurd this (Nat.lt_irrefl _)
  | abs1 hU₀ hc hr ih =>
    intro Uy hU e
    obtain ⟨f, cy, rfl, hf, ef, ec⟩ := yh_sub_app hU e (credS_hsp hU₀)
    obtain ⟨T₀y, h₀, rfl⟩ := ih hf ef
    subst ec
    obtain ⟨v, hv, rfl⟩ := dparN_of_sub hA hB hn hc
    obtain ⟨v', hr', e'⟩ := rootC_of_sub (v := .app T₀y v) hA hB hr
    exact ⟨v', .abs1 h₀ hv hr', e'⟩
  | abs2 hU₀ hb hc hr ih =>
    intro Uy hU e
    obtain ⟨g, cy, rfl, hg, eg, ec⟩ := yh_sub_app hU e (.app _ (credS_hsp hU₀))
    obtain ⟨f, by', rfl, hf, ef, eb⟩ := yh_sub_app hg eg (credS_hsp hU₀)
    obtain ⟨T₀y, h₀, rfl⟩ := ih hf ef
    subst ec eb
    obtain ⟨vb, hvb, rfl⟩ := dparN_of_sub hA hB hn hb
    obtain ⟨vc, hvc, rfl⟩ := dparN_of_sub hA hB hn hc
    obtain ⟨v', hr', e'⟩ := rootC_of_sub (v := .app (.app T₀y vb) vc) hA hB hr
    exact ⟨v', .abs2 h₀ hvb hvc hr', e'⟩
  | snoc _ s ih =>
    intro Uy hU e
    obtain ⟨Ty, h₀, rfl⟩ := ih hU e
    obtain ⟨v', hv', e'⟩ := dpar_of_sub hA hB hn s
    exact ⟨v', .snoc h₀ hv', e'⟩

/-- a `τ′`-spine with pure arguments has a y-headed preimage with the same arguments. -/
theorem hsp_lift {A B : Tm} : ∀ {U : Tm}, HSp (sab A B) U → (∀ p, HArg (sab A B) p U → pureS p = true) →
    ∃ Uy, YH Uy ∧ sub (sab A B) Uy = U ∧ ∀ p, YArg p Uy → HArg (sab A B) p U := by
  intro U hU
  induction hU with
  | base a =>
    intro hp
    refine ⟨.app (.c true) a, .base a, ?_, ?_⟩
    · show GT.app (sab A B) (sub (sab A B) a) = _
      rw [TwinPP.sub_of_hasY (hasY_of_pureS (hp a (.base a)))]
    · intro p hq
      cases hq with
      | base => exact .base _
      | here _ hf => cases hf
      | left hf => cases hf
  | @app f a hf ih =>
    intro hp
    obtain ⟨fy, hfy, ef, hmap⟩ := ih (fun p hq => hp p (.left hq))
    refine ⟨.app fy a, .app a hfy, ?_, ?_⟩
    · show GT.app (sub (sab A B) fy) (sub (sab A B) a) = _
      rw [ef, TwinPP.sub_of_hasY (hasY_of_pureS (hp a (.here a hf)))]
    · intro p hq
      cases hq with
      | base => cases hfy
      | here _ _ => exact .here _ hf
      | left hq' => exact .left (hmap p hq')

/-- **C82 (y-form, pure) ⇒ C82 (τ′-form)** for `S A B` normal, y-free `A`, `B`, `τ` and non-nesting (reverse L₀). -/
theorem c82_of_c82yP {A B τ : Tm} (hA : hasY A = false) (hB : hasY B = false) (hn : TwinKappa.Free.Normal (sab A B))
    (hτ : hasY τ = false) (h₁ : ¬ GSub τ (sab A B)) (h₂ : ¬ GSub (sab A B) τ) (hC : C82yP A B τ) : C82 A B τ := by
  intro U T L hU hp hr hT
  obtain ⟨Uy, hUy, e, hmap⟩ := hsp_lift hU hp
  obtain ⟨Ty, hry, rfl⟩ := credS_lift hA hB hn hr hUy e
  have hTy : TArgIn τ Ty := by
    rcases (TwinLemmaB.uocc_sub_iff hτ h₁ h₂).mp (Or.inr hT) with e' | h'
    · subst e'
      rw [TwinPP.sub_of_hasY hτ] at hT
      exact absurd (targ_lt hT) (Nat.lt_irrefl _)
    · exact h'
  obtain ⟨p, hq, w, hw, ho⟩ := hC hUy (fun p hq => hp p (hmap p hq)) hry hTy
  exact ⟨p, hmap p hq, w, hw, ho⟩

/-- **at every TT side, C82 (τ′-form, pure) ⇔ its y-form `C82yP`**, and so `C82y ⇒ C82` there [kernel]. -/
theorem c82_iff_c82yP_TT {τ₁ τ₂ : Term} (h : TwinTT.TT τ₁ τ₂) {A B : Tm} (e : TwinPP.ofT τ₂ = sab A B) :
    C82 A B (TwinPP.ofT τ₁) ↔ C82yP A B (TwinPP.ofT τ₁) := by
  obtain ⟨hA, hB, hN⟩ := TwinLemmaB.side_data h.s₂.normal e
  have h₁ := h.nn₁; have h₂ := h.nn₂
  rw [e] at h₁ h₂
  exact ⟨c82yP_of_c82 hA hB (TwinPP.hasY_ofT τ₁), c82_of_c82yP hA hB hN (TwinPP.hasY_ofT τ₁) h₁ h₂⟩

theorem c82_of_c82y_TT {τ₁ τ₂ : Term} (h : TwinTT.TT τ₁ τ₂) {A B : Tm} (e : TwinPP.ofT τ₂ = sab A B)
    (hC : C82y A B (TwinPP.ofT τ₁)) : C82 A B (TwinPP.ofT τ₁) :=
  (c82_iff_c82yP_TT h e).mpr (c82yP_of_c82y hC)

/-- **pure C82 ⇒ C77 on `{S, y}`-terms** at any side with TT's per-pair facts (review m1 closed in the kernel). -/
theorem c77_of_pureC82 {A B τ : Tm} (hA : pureS A = true) (hB : pureS B = true)
    (hn : TwinKappa.Free.Normal (sab A B)) (hτ : hasY τ = false) (h₁ : ¬ GSub τ (sab A B)) (h₂ : ¬ GSub (sab A B) τ)
    (hi : ∀ T, GSub T τ → T ≠ τ → TwinLemmaB.lc T ≤ TwinLemmaB.lc (sab A B))
    (hii : ∀ u, GT.Steps u τ → TwinLemmaB.isSAB u = true) (hC : C82 A B τ) : C77 A B τ :=
  c77_of_c82yP hA hB hn hτ h₁ h₂ hi hii (c82yP_of_c82 (hasY_of_pureS hA) (hasY_of_pureS hB) hτ hC)

/-- **pure C82 ⇒ C77 at every TT side** [kernel]: for a pair with `TwinTT.TT τ₁ τ₂` (every member of Θ / Ω_k / K,
`TwinTT.tt_of_schema`), side `τ₁` with filler `τ₂ = S A B`: C82 (pure S, τ′-form) at side `τ₁` implies C77 at side
`τ₁` on `{S, y}`-terms. (`c77_of_c82_TT` assumes the y-form `C82y`, which also quantifies over arguments with the
second inert atom `c false` and is not implied by pure C82 — at TT sides it implies it, `c82_of_c82y_TT`; in exchange
it concludes C77 for every `Tm`. The two results are incomparable.) -/
theorem c77_of_pureC82_TT {τ₁ τ₂ : Term} (h : TwinTT.TT τ₁ τ₂) {A B : Tm} (e : TwinPP.ofT τ₂ = sab A B)
    (hC : C82 A B (TwinPP.ofT τ₁)) : C77 A B (TwinPP.ofT τ₁) := by
  obtain ⟨-, -, hN⟩ := TwinLemmaB.side_data h.s₂.normal e
  have hp := pureS_ofT h.s₂.kfree
  rw [e] at hp
  simp only [pureS, Bool.and_eq_true] at hp
  have h₁ := h.nn₁; have h₂ := h.nn₂
  rw [e] at h₁ h₂
  exact c77_of_pureC82 hp.1.2 hp.2 hN (TwinPP.hasY_ofT τ₁) h₁ h₂
    (fun T g ne => by rw [← e]; exact TwinPropN.condI_sound h.s₁.ci T g ne) h.s₁.cii hC

-- ### At every TT side, named by the pair; consistency instances

/-- the filler parts `(A, B)` of `ofT τ = S A B` (`(S, S)` otherwise). -/
def fil (τ : Term) : Tm × Tm :=
  match TwinPP.ofT τ with
  | .app (.app .S A) B => (A, B)
  | _ => (.S, .S)

theorem fil_spec {τ : Term} {A B : Tm} (e : TwinPP.ofT τ = sab A B) : fil τ = (A, B) := by
  unfold fil; rw [e]

/-- pure C82 at side `τ₁` of the pair `(τ₁, τ₂)` (filler `τ₂`). -/
def C82At (τ₁ τ₂ : Term) : Prop := C82 (fil τ₂).1 (fil τ₂).2 (TwinPP.ofT τ₁)

/-- C77 at side `τ₁` of the pair `(τ₁, τ₂)` on `{S, y}`-terms. -/
def C77At (τ₁ τ₂ : Term) : Prop := C77 (fil τ₂).1 (fil τ₂).2 (TwinPP.ofT τ₁)

/-- **pure C82 ⇒ C77, side by side, on every TT pair** [kernel] (both orientations: apply to `h` and `h.symm`). -/
theorem c77At_of_TT {τ₁ τ₂ : Term} (h : TwinTT.TT τ₁ τ₂) : C82At τ₁ τ₂ → C77At τ₁ τ₂ := by
  obtain ⟨A, B, e⟩ := h.s₂.sabT
  unfold C82At C77At
  rw [fil_spec e]
  exact c77_of_pureC82_TT h e

/-- at P1 = T(S), both sides [kernel]. -/
theorem c77_P1 : (C82At twin₁ twin₂ → C77At twin₁ twin₂) ∧ (C82At twin₂ twin₁ → C77At twin₂ twin₁) :=
  ⟨c77At_of_TT TwinTT.tt_P1, c77At_of_TT TwinTT.tt_P1.symm⟩

/-- at P2 = T(S S), both sides [kernel]. -/
theorem c77_P2 : (C82At twinP2₁ twinP2₂ → C77At twinP2₁ twinP2₂) ∧ (C82At twinP2₂ twinP2₁ → C77At twinP2₂ twinP2₁) :=
  ⟨c77At_of_TT TwinTT.tt_P2, c77At_of_TT TwinTT.tt_P2.symm⟩

/-- at P3 = V(S), both sides [kernel]. -/
theorem c77_P3 : (C82At twinP3₁ twinP3₂ → C77At twinP3₁ twinP3₂) ∧ (C82At twinP3₂ twinP3₁ → C77At twinP3₂ twinP3₁) :=
  ⟨c77At_of_TT TwinTT.tt_P3, c77At_of_TT TwinTT.tt_P3.symm⟩

/-- at P4 = U(S), both sides [kernel]. -/
theorem c77_P4 : (C82At twinP4₁ twinP4₂ → C77At twinP4₁ twinP4₂) ∧ (C82At twinP4₂ twinP4₁ → C77At twinP4₂ twinP4₁) :=
  ⟨c77At_of_TT TwinTT.tt_P4, c77At_of_TT TwinTT.tt_P4.symm⟩

/-- at the 20-leaf census pair Θ(S (S (S S)), S S) beyond P1–P4, both sides [kernel]. -/
theorem c77_census20 : (C82At TwinTT.census20₁ TwinTT.census20₂ → C77At TwinTT.census20₁ TwinTT.census20₂) ∧
    (C82At TwinTT.census20₂ TwinTT.census20₁ → C77At TwinTT.census20₂ TwinTT.census20₁) :=
  ⟨c77At_of_TT TwinTT.tt_census20, c77At_of_TT TwinTT.tt_census20.symm⟩

/-- the filler at P1 side 2 is `S Ac Bc` (the C81 counterexample's side) [kernel]. -/
theorem fil_P1_side2 : fil twin₁ = (Ac, Bc) := rfl

-- ## 9. Kernel control: C81 (no consumption) is false, so C82's absorption hypothesis is needed

/-- **head-fired reductions** (a subclass of R76's C81 reductions): a complete fired reduction (`cred`), with
further arguments **pending** (reduced beside it in lockstep, never consumed, `pend`), and extra parallel steps. -/
inductive FRed (A B : Tm) : Nat → Tm → Tm → Prop
  | cred {n : Nat} {U T : Tm} : CRed A B n U T → FRed A B n U T
  | pend {n : Nat} {U T c c' : Tm} : FRed A B n U T → DParN A B n c c' → FRed A B n (.app U c) (.app T c')
  | snoc {n : Nat} {U T T' : Tm} : FRed A B n U T → DPar A B T T' → FRed A B (n + 1) U T'

/-- **C81 (R76), y-form, pure arguments, over `FRed`**: C82 without the consumption requirement. -/
def C81y (A B τ : Tm) : Prop :=
  ∀ {U T : Tm} {L : Nat}, YH U → (∀ p, YArg p U → pureS p = true) → FRed A B L U T → TArgIn τ T →
    ∃ p, YArg p U ∧ ∃ w, DParN A B (L - 1) p w ∧ UOcc τ w

/-- `C81y ⇒ C82yP` (the y-forms; τ′-form: `c82_of_c81`). -/
theorem c82yP_of_c81y {A B τ : Tm} (h : C81y A B τ) : C82yP A B τ :=
  fun hU hp hr hT => h hU hp (.cred hr) hT

section C81false
local notation "𝕊" => (GT.S : Tm)

/-- **C81 is false at P1 side 2** [kernel]: `y S p` reaches `A S (B S) τ` in one parallel step (the head y-step
and the redex inside `p`), leaving `p` pending; no argument shows `τ` in 0 steps. -/
theorem not_c81y : ¬ C81y Ac Bc τ₂c := by
  intro h
  have hr : FRed Ac Bc 1 (.app (.app (.c true) 𝕊) pc) (.app (.app (.app Ac 𝕊) (.app Bc 𝕊)) τ₂c) :=
    .pend (.cred (.base (.zero _))) (dparN_one (.app (.app (.refl _) (.S_red _ _ _)) (.refl _)))
  have hp : ∀ p, YArg p (.app (.app (.c true) 𝕊) pc) → pureS p = true := by
    intro p hq
    cases hq with
    | here _ _ => rfl
    | left hq' =>
      cases hq' with
      | base => rfl
      | here _ hf => cases hf
      | left hf => cases hf
  obtain ⟨p, hq, w, hw, ho⟩ := h (.app _ (.base _)) hp hr (.here _)
  cases hw
  have hns := (c81_counterexample).2.2
  cases hq with
  | here _ _ => exact hns.2 ho
  | left hq' =>
    cases hq' with
    | base => exact hns.1 ho
    | here _ hf => cases hf
    | left hf => cases hf

/-- the witness reduction is **not** a complete fired reduction (`p` is never consumed) [kernel]: the absorption
hypothesis is what excludes it. -/
theorem c81_witness_not_cred :
    ¬ CRed Ac Bc 1 (.app (.app (.c true) 𝕊) pc) (.app (.app (.app Ac 𝕊) (.app Bc 𝕊)) τ₂c) := by
  intro h
  cases h with
  | abs1 h₀ _ _ => exact absurd (cred_pos h₀) (by decide)
  | abs2 h₀ _ _ _ => exact absurd (cred_pos h₀) (by decide)
  | snoc h₀ _ => exact absurd (cred_pos h₀) (by decide)
/-- **C81 in τ′-form** (R76's statement): over `FRedS` — a complete reduction of `τ′ p₁ … p_i` (`CRedS`) with
further arguments pending — C82's conclusion. -/
inductive FRedS (A B : Tm) : Nat → Tm → Tm → Prop
  | cred {n : Nat} {U T : Tm} : CRedS A B n U T → FRedS A B n U T
  | pend {n : Nat} {U T c c' : Tm} : FRedS A B n U T → DParN A B n c c' → FRedS A B n (.app U c) (.app T c')
  | snoc {n : Nat} {U T T' : Tm} : FRedS A B n U T → DPar A B T T' → FRedS A B (n + 1) U T'

def C81 (A B τ : Tm) : Prop :=
  ∀ {U T : Tm} {L : Nat}, HSp (sab A B) U → (∀ p, HArg (sab A B) p U → pureS p = true) → FRedS A B L U T →
    TArgIn τ T → ∃ p, HArg (sab A B) p U ∧ ∃ w, DParN A B (L - 1) p w ∧ UOcc τ w

/-- **R76's C81 (τ′-form) is false at P1 side 2** [kernel]: `τ′ S p` reaches `A S (B S) τ` in one parallel S-step
(the head redex `S A B S` and the redex inside `p`). -/
theorem not_c81 : ¬ C81 Ac Bc τ₂c := by
  intro h
  have hr : FRedS Ac Bc 1 (.app (.app (sab Ac Bc) 𝕊) pc) (.app (.app (.app Ac 𝕊) (.app Bc 𝕊)) τ₂c) :=
    .pend (.cred (.base (.zero _))) (dparN_one (.app (.app (.refl _) (.S_red _ _ _)) (.refl _)))
  have hp : ∀ p, HArg (sab Ac Bc) p (.app (.app (sab Ac Bc) 𝕊) pc) → pureS p = true := by
    intro p hq
    cases hq with
    | here _ _ => rfl
    | left hq' =>
      cases hq' with
      | base => rfl
      | here _ hf => exact absurd (hsp_lt hf) (by decide)
      | left hf => exact absurd (harg_lt hf) (Nat.lt_irrefl _)
  obtain ⟨p, hq, w, hw, ho⟩ := h (.app _ (.base _)) hp hr (.here _)
  cases hw
  have hns := (c81_counterexample).2.2
  cases hq with
  | here _ _ => exact hns.2 ho
  | left hq' =>
    cases hq' with
    | base => exact hns.1 ho
    | here _ hf => exact absurd (hsp_lt hf) (by decide)
    | left hf => exact absurd (harg_lt hf) (Nat.lt_irrefl _)

/-- the τ′-form witness is one disjoint parallel step [kernel]. -/
theorem c81_counterexample_S :
    DPar Ac Bc (.app (.app (sab Ac Bc) 𝕊) pc) (.app (.app (.app Ac 𝕊) (.app Bc 𝕊)) τ₂c) :=
  .app (.S_red _ _ _) (.app (.app (.refl _) (.S_red _ _ _)) (.refl _))

/-- C81 (τ′-form) ⇒ C82 [kernel]. -/
theorem c82_of_c81 {A B τ : Tm} (h : C81 A B τ) : C82 A B τ := fun hU hp hr hT => h hU hp (.cred hr) hT
end C81false

/-- the prototype's third absorption form is impossible [kernel]: a `CRed` target `T₀` is an application, so
`T₀ a b c` is never a root redex. -/
theorem abs3_dead {A B : Tm} {n : Nat} {U T₀ a b c T₁ : Tm} (h : CRed A B n U T₀) :
    ¬ RootC A B (.app (.app (.app T₀ a) b) c) T₁ := by
  intro r
  obtain ⟨f, x, rfl⟩ := cred_app h
  cases r

-- ## 10. Lemmas RB / RT (R77 §2.2): right-spine laws of arity-1 twins

section RBRT
variable {α : Type}
open TwinKappa.Free (Normal NfTwin1)

open TwinOmega.Free (RSub)

theorem rsub_normal {N t : GT α} (h : RSub N t) : Normal t → Normal N := by
  induction h with
  | refl => exact id
  | right f _ ih => exact fun hn => ih (fun _ s => hn _ (.appR s))

/-- a right-spine node of `t` has a reduct on the right spine of any one-step reduct (Lemma RS, any atoms). -/
theorem rsub_step {t t' : GT α} (h : GT.Step t t') : ∀ {N : GT α}, RSub N t → ∃ N', GT.Steps N N' ∧ RSub N' t' := by
  induction h with
  | S_red a b c =>
    intro N hN
    cases hN with
    | refl => exact ⟨_, .single (.S_red a b c), .refl _⟩
    | right _ hc => exact ⟨N, .refl N, .right _ (.right b hc)⟩
  | appL s _ =>
    intro N hN
    cases hN with
    | refl => exact ⟨_, .single (.appL s), .refl _⟩
    | right _ hx => exact ⟨N, .refl N, .right _ hx⟩
  | appR s ih =>
    intro N hN
    cases hN with
    | refl => exact ⟨_, .single (.appR s), .refl _⟩
    | right _ hx =>
      obtain ⟨N', s', h'⟩ := ih hx
      exact ⟨N', s', .right _ h'⟩

theorem rsub_steps {t t' : GT α} (h : GT.Steps t t') : ∀ {N : GT α}, RSub N t → ∃ N', GT.Steps N N' ∧ RSub N' t' := by
  induction h with
  | refl => intro N hN; exact ⟨N, .refl N, hN⟩
  | tail s _ ih =>
    intro N hN
    obtain ⟨N₁, s₁, h₁⟩ := rsub_step s hN
    obtain ⟨N₂, s₂, h₂⟩ := ih h₁
    exact ⟨N₂, s₁.trans s₂, h₂⟩

/-- two nodes of one right spine are nested along it. -/
theorem rsub_nested {M M' N : GT α} (h : RSub M N) (h' : RSub M' N) : RSub M M' ∨ RSub M' M := by
  induction h with
  | refl => exact .inr h'
  | right f hx ih =>
    cases h' with
    | refl => exact .inl (.right f hx)
    | right _ hx' => exact ih hx'

/-- **Lemma RB, one term** [kernel]: for `S A B` normal and `a` normal, if `S A B a ⟶* N` with `N` normal, then
`B a` has a normal reduct that is a right-spine node of `N`. -/
theorem rb_one {A B a N : GT α} (hG : Normal (.app (.app .S A) B)) (ha : Normal a) (hN : Normal N)
    (hs : GT.Steps (.app (.app (.app .S A) B) a) N) : ∃ M, GT.Steps (.app B a) M ∧ Normal M ∧ RSub M N := by
  cases hs with
  | refl => exact absurd (.S_red A B a) (hN _)
  | tail s rest =>
    cases s with
    | S_red =>
      obtain ⟨M, hM, hr⟩ := rsub_steps rest (.right _ (.refl _))
      exact ⟨M, hM, rsub_normal hr hN, hr⟩
    | appL s' => exact absurd s' (hG _)
    | appR s' => exact absurd s' (ha _)

/-- **Lemma RB** [kernel] (R77 §2.2): for normal `S A B`, `S A′ B′` that are arity-1 twins with a common normal
form `N` (`NfTwin1`, free atom `c 1`), `B a` and `B′ a` have normal forms `M`, `M′` that are right-spine nodes of
`N`; hence one of them is a right-spine node of the other. New in the kernel; it sits next to R60's C60
(`TwinOmega.Free.not_rsub`: neither side of an `NfTwin1` pair is a right-spine node of the other). -/
theorem lemmaRB {A B A' B' : GT Nat} (hG : Normal (.app (.app .S A) B)) (hG' : Normal (.app (.app .S A') B'))
    (tw : NfTwin1 (.app (.app .S A) B) (.app (.app .S A') B')) :
    ∃ N M M', Normal N ∧ GT.Steps (.app B (.c 1)) M ∧ Normal M ∧ RSub M N ∧
      GT.Steps (.app B' (.c 1)) M' ∧ Normal M' ∧ RSub M' N ∧ (RSub M M' ∨ RSub M' M) := by
  obtain ⟨N, hN, h₁, h₂⟩ := tw
  obtain ⟨M, s, n, r⟩ := rb_one hG (TwinKappa.Free.nf_c 1) hN h₁
  obtain ⟨M', s', n', r'⟩ := rb_one hG' (TwinKappa.Free.nf_c 1) hN h₂
  exact ⟨N, M, M', hN, s, n, r, s', n', r', rsub_nested r r'⟩

/-- the **right-spine tail** of `g`: strip `S X ·` from the right (`rt (S X Y) = rt Y`). -/
def rt : GT α → GT α
  | .app (.app .S _) Y => rt Y
  | g => g

/-- **`rt` is R60's `ω`** (`TwinOmega.Free.omega`, Stage 515) [kernel]. -/
theorem rt_eq_omega : ∀ t : GT α, rt t = TwinOmega.Free.omega t
  | .S => rfl
  | .c _ => rfl
  | .app .S _ => rfl
  | .app (.c _) _ => rfl
  | .app (.app .S _) b => by
      show rt b = TwinOmega.Free.omega b
      exact rt_eq_omega b
  | .app (.app (.c _) _) _ => rfl
  | .app (.app (.app _ _) _) _ => rfl

/-- **the last right-spine node of nf(G a)** [kernel; = R60's Lemma Ω, `TwinOmega.Free.lemmaOmega`, Stage 515]:
for normal `G` and an atom `a`, if `G a ⟶* N` with `N` normal, the bottom function of `N` (the function part of
its last right-spine node, `TwinOmega.Free.bf`) is `rt G`. -/
theorem rt_last {G N : GT α} {a : α} (hG : Normal G) (hN : Normal N) (hs : GT.Steps (.app G (.c a)) N) :
    TwinOmega.Free.bf N = rt G := by
  rw [rt_eq_omega]; exact TwinOmega.Free.lemmaOmega hG hs hN

/-- **Lemma RT** (R77 §2.2) **is R60's ω-EQ** (`TwinOmega.Free.omega_eq`, [kernel] since Stage 515, notes §108; R77
and its review missed the link): normal arity-1 twins (`NfTwin1`) have the same right-spine tail; for `S A B`,
`S A′ B′`, `rt B = rt B′`. Here a corollary of `omega_eq`. -/
theorem lemmaRT_gen {x y : GT Nat} (hx : Normal x) (hy : Normal y) (tw : NfTwin1 x y) : rt x = rt y := by
  rw [rt_eq_omega, rt_eq_omega]; exact TwinOmega.Free.omega_eq hx hy tw

theorem lemmaRT {A B A' B' : GT Nat} (hG : Normal (.app (.app .S A) B)) (hG' : Normal (.app (.app .S A') B'))
    (tw : NfTwin1 (.app (.app .S A) B) (.app (.app .S A') B')) : rt B = rt B' := by
  have h := lemmaRT_gen hG hG' tw
  exact h

local infixl:90 " ⬝ " => GT.app

/-- κ's sides are normal (with free atoms). -/
theorem kappa_normal : Normal (TwinKappa.Free.κ₁ : GT Nat) ∧ Normal (TwinKappa.Free.κ₂ : GT Nat) := by
  unfold TwinKappa.Free.κ₁ TwinKappa.Free.κ₂ TwinKappa.Free.K₁ TwinKappa.Free.K₂
  constructor <;>
  repeat (first | exact TwinKappa.Free.nf_S | refine TwinKappa.Free.nf_SAB ?_ ?_ | refine TwinKappa.Free.nf_SA ?_)

/-- **Lemma RB at κ** [kernel] (consistency: κ is not in Θ / Ω_k and is reducible, R57). -/
theorem lemmaRB_kappa : ∃ N M M', Normal N ∧
    GT.Steps (.app (GT.S ⬝ (GT.S ⬝ GT.S ⬝ (GT.S ⬝ GT.S)) ⬝ GT.S : GT Nat) (.c 1)) M ∧ Normal M ∧ RSub M N ∧
    GT.Steps (.app (GT.S ⬝ (GT.S ⬝ (GT.S ⬝ GT.S ⬝ GT.S)) ⬝ GT.S : GT Nat) (.c 1)) M' ∧ Normal M' ∧ RSub M' N ∧
    (RSub M M' ∨ RSub M' M) :=
  lemmaRB kappa_normal.1 kappa_normal.2 TwinKappa.Free.kappa_nfTwin1

/-- **Lemma RT at κ** [kernel]: both right-spine tails are `S`. -/
theorem lemmaRT_kappa : rt (GT.S ⬝ (GT.S ⬝ GT.S ⬝ (GT.S ⬝ GT.S)) ⬝ GT.S : GT Nat) =
    rt (GT.S ⬝ (GT.S ⬝ (GT.S ⬝ GT.S ⬝ GT.S)) ⬝ GT.S) ∧ rt (GT.S ⬝ (GT.S ⬝ GT.S ⬝ (GT.S ⬝ GT.S)) ⬝ GT.S : GT Nat) = .S :=
  ⟨lemmaRT kappa_normal.1 kappa_normal.2 TwinKappa.Free.kappa_nfTwin1, rfl⟩

end RBRT

end TwinClaimP
