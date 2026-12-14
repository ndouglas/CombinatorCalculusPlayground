--! # Stage 515: Lemma Ω, ω-EQ and C60 in the kernel — rh-SUF for every R56 twin pair
-- R60 (`docs/rta97-r60-recon-2026-12-13.md` §2, [paper, R60, reviewed once]) ported to `C45.GT`.
--
-- * **ω** (`omega`): the first node of the right spine of `τ` (root downwards; the right child of `S A B` is `B`) that
--   is **not** of the shape `S A B` (`isSab`). **BF** (`bf`): the bottom function of a term whose right spine ends in a
--   leaf (`t = t₁ (t₂ (… (u x)))`, `bf t = u`).
-- * **Lemma Ω** (`lemmaOmega`): if `τ` is normal and `w` is a normal form of `τ x` (`x = c a` an atom), then
--   `bf w = ω τ`. The proof is R60's: every step changes `bf` by a step, not at all, or by `S A B ↦ B`
--   (`step_bf`, no hypothesis); since `τ` is normal, `bf` stays a node of `τ`'s `S A B`-chain (`Chain`, `chain_bf`); the
--   bottom application of a normal term is not a redex, so at the normal form `bf` is the first non-`S A B` node
--   (`Chain.omega`). R60's hypotheses "closed, K-free" are not needed (`GT` has no K; constants in `τ` are harmless).
-- * **ω-EQ** (`omega_eq`): `ω τ₁ = ω τ₂` for every `NfTwin1` pair of normal terms.
-- * **Theorem C60** (`not_rsub`): no `NfTwin1` pair of distinct normal terms has one side a right-spine node (`RSub`)
--   of the other. Either all spine nodes strictly above the lower side are `S A B` (`Chain`): then
--   `τ₂ x ⟶* a₁ x (… (a_k x (τ₁ x)))` (`chain_grow`), so the common normal form `w` would reduce from a term with more
--   leaves than `w` (`steps_leaves`, confluence) — this replaces R59's "N(τ₂ x) has ≥ … leaves", which needs the
--   normal form of a subterm; or the first non-`S A B` node `ν` is a proper ancestor (`rsub_split`): `ω τ₂ = ν` has
--   more leaves than `τ₁ ⊇ ω τ₁`, against ω-EQ.
-- * **The headline** (`rhSuf_of_nfTwin1`): `Free.NfTwin1` (with TwinEQ's side conditions: normal, distinct, `emb`)
--   ⇒ `TwinFinalHit.RhSuf`. Corollaries (`not_joinable_of_XEFH0_nfTwin1`, `not_joinable_of_inPStarA_nfTwin1`,
--   `inPStarA_rejected_nfTwin1`, `joinable_iff_Hacc_on_nfTwin1`): TwinFinalHit's shape-free P*A lemmas for R56 twin
--   pairs with **no** rh hypothesis.
-- * **Lemma U′** (`lemmaU'`, `FreeTwin.not_S_Sab`): `S u` and `S a b` (normal `u`, `a`, `b`) have no common reduct
--   after one free atom: every proper reduct of `S a b x` has an application as its root argument (`lastApp`), `S u x`
--   does not. Generalises `TwinBad.Free.lemmaU` (`a = U_m`).
-- Not here: C60 for `FreeTwin` / `TwinPair` (common reduct only; R60 §2.2 does not claim it).
import CombinatorCalculusPlayground.Universality.TwinFinalHit
import CombinatorCalculusPlayground.Universality.TwinBad

open Term

namespace TwinOmega

open C45 (GT)

namespace Free

open C45.GT (S c)
open TwinKappa.Free (Normal Join TwinAt NfTwin1 step_app nf_SAB nf_c)

local infixl:100 " ⬝ " => C45.GT.app

variable {α : Type}

-- ## 1. ω, the bottom function, leaf counts

/-- the shape `S A B`. -/
def isSab : GT α → Bool
  | .app (.app .S _) _ => true
  | _ => false

theorem isSab_true {t : GT α} (h : isSab t = true) : ∃ a b, t = S ⬝ a ⬝ b := by
  match t, h with
  | .app (.app .S a) b, _ => exact ⟨a, b, rfl⟩

/-- **ω**: the first right-spine node (root downwards) not of the shape `S A B`. -/
def omega : GT α → GT α
  | .app (.app .S _) b => omega b
  | t => t

theorem omega_Sab (a b : GT α) : omega (S ⬝ a ⬝ b) = omega b := rfl

theorem omega_of_not : ∀ (t : GT α), isSab t = false → omega t = t
  | .S, _ => rfl
  | .c _, _ => rfl
  | .app .S _, _ => rfl
  | .app (.c _) _, _ => rfl
  | .app (.app .S _) _, h => by simp [isSab] at h
  | .app (.app (.c _) _) _, _ => rfl
  | .app (.app (.app _ _) _) _, _ => rfl

/-- **The bottom function**: `bf (t₁ (t₂ (… (u x)))) = u` for a leaf `x`. -/
def bf : GT α → GT α
  | .app _ (.app g y) => bf (.app g y)
  | .app f _ => f
  | t => t

theorem bf_app_app (f g y : GT α) : bf (f ⬝ (g ⬝ y)) = bf (g ⬝ y) := rfl

theorem bf_app_S (f : GT α) : bf (f ⬝ S) = f := rfl

theorem bf_app_c (f : GT α) (a : α) : bf (f ⬝ c a) = f := rfl

/-- leaf count. -/
def leaves : GT α → Nat
  | .app f x => leaves f + leaves x
  | _ => 1

theorem leaves_pos : ∀ t : GT α, 1 ≤ leaves t
  | .S => Nat.le_refl _
  | .c _ => Nat.le_refl _
  | .app f _ => by have := leaves_pos f; simp only [leaves]; omega

/-- **F5**: an S-step never decreases the leaf count. -/
theorem step_leaves {t u : GT α} (h : GT.Step t u) : leaves t ≤ leaves u := by
  induction h with
  | S_red a b x => have := leaves_pos x; simp only [leaves]; omega
  | appL _ ih => simp only [leaves]; omega
  | appR _ ih => simp only [leaves]; omega

theorem steps_leaves {t u : GT α} (h : GT.Steps t u) : leaves t ≤ leaves u := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail s _ ih => exact Nat.le_trans (step_leaves s) ih

theorem omega_leaves : ∀ t : GT α, leaves (omega t) ≤ leaves t
  | .S => Nat.le_refl _
  | .c _ => Nat.le_refl _
  | .app f x => by
    cases hb : isSab (f ⬝ x) with
    | false => rw [omega_of_not _ hb]; exact Nat.le_refl _
    | true =>
      obtain ⟨a, b, e⟩ := isSab_true hb
      obtain ⟨e₁, rfl⟩ := GT.app.inj e
      subst e₁
      have := omega_leaves x
      rw [omega_Sab]; simp only [leaves]; omega

-- ## 2. Lemma Ω

/-- the source of a step is an application. -/
theorem step_src {t u : GT α} (h : GT.Step t u) : ∃ f x, t = f ⬝ x := by
  cases h <;> exact ⟨_, _, rfl⟩

theorem steps_app {t w : GT α} (h : GT.Steps t w) : (∃ f x, t = f ⬝ x) → ∃ f x, w = f ⬝ x := by
  induction h with
  | refl => exact id
  | tail s _ ih => exact fun _ => ih (step_app s)

/-- **How a step moves the bottom function** (R60 §2.1): by a step, not at all, or `S A B ↦ B` (the bottom node
`S A B x` itself contracted). No hypothesis. -/
theorem step_bf {t u : GT α} (h : GT.Step t u) :
    GT.Step (bf t) (bf u) ∨ bf t = bf u ∨ ∃ a b, bf t = S ⬝ a ⬝ b ∧ bf u = b := by
  induction h with
  | S_red a b x =>
    cases x with
    | app g y => exact Or.inr (Or.inl rfl)
    | S => exact Or.inr (Or.inr ⟨a, b, rfl, rfl⟩)
    | c _ => exact Or.inr (Or.inr ⟨a, b, rfl, rfl⟩)
  | @appL f f' x s _ =>
    cases x with
    | app g y => exact Or.inr (Or.inl rfl)
    | S => exact Or.inl s
    | c _ => exact Or.inl s
  | @appR f x x' s ih =>
    obtain ⟨g, y, rfl⟩ := step_src s
    obtain ⟨g', y', rfl⟩ := step_app s
    simpa only [bf_app_app] using ih

/-- `Chain t ν`: `ν` is a right-spine node of `t` all of whose strict ancestors on the spine have the shape `S A B`. -/
inductive Chain : GT α → GT α → Prop
  | refl (t : GT α) : Chain t t
  | sab (a b : GT α) {ν : GT α} : Chain b ν → Chain (S ⬝ a ⬝ b) ν

theorem Chain.tail : ∀ {t ν : GT α}, Chain t ν → ∀ {a b : GT α}, ν = S ⬝ a ⬝ b → Chain t b := by
  intro t ν h
  induction h with
  | refl => intro a b e; subst e; exact .sab a b (.refl b)
  | sab a' b' _ ih => intro a b e; exact .sab a' b' (ih e)

theorem Chain.normal {t ν : GT α} (h : Chain t ν) (hn : Normal t) : Normal ν := by
  induction h with
  | refl => exact hn
  | sab a b _ ih => exact ih fun u s => hn _ (GT.Step.appR s)

/-- the first non-`S A B` chain node is ω. -/
theorem Chain.omega {t ν : GT α} (h : Chain t ν) (hb : isSab ν = false) : omega t = ν := by
  induction h with
  | refl t => exact omega_of_not t hb
  | sab a b _ ih => rw [omega_Sab]; exact ih hb

/-- **The invariant of Lemma Ω**: for normal `τ`, the bottom function of every reduct of `τ x` is a chain node of `τ`. -/
theorem chain_bf {τ t : GT α} {a : α} (hn : Normal τ) (h : GT.Steps (τ ⬝ c a) t) : Chain τ (bf t) := by
  suffices ∀ {s t : GT α}, GT.Steps s t → Chain τ (bf s) → Chain τ (bf t) from this h (.refl τ)
  intro s t hs
  induction hs with
  | refl => exact id
  | @tail s u _ st _ ih =>
    intro hc
    apply ih
    rcases step_bf st with h₁ | h₁ | ⟨a, b, e₁, e₂⟩
    · exact absurd h₁ (hc.normal hn _)
    · rwa [← h₁]
    · rw [e₂]; exact hc.tail e₁

/-- the bottom application of a normal application is not a redex. -/
theorem bf_normal : ∀ {w : GT α}, Normal w → (∃ f x, w = f ⬝ x) → isSab (bf w) = false
  | .app f (.app g y), hn, _ => by
    rw [bf_app_app]; exact bf_normal (fun u s => hn _ (GT.Step.appR s)) ⟨g, y, rfl⟩
  | .app f .S, hn, _ => by
    rw [bf_app_S]
    cases hb : isSab f with
    | false => rfl
    | true =>
      obtain ⟨a, b, rfl⟩ := isSab_true hb
      exact absurd (GT.Step.S_red a b S) (hn _)
  | .app f (.c i), hn, _ => by
    rw [bf_app_c]
    cases hb : isSab f with
    | false => rfl
    | true =>
      obtain ⟨a, b, rfl⟩ := isSab_true hb
      exact absurd (GT.Step.S_red a b (c i)) (hn _)

/-- **Lemma Ω** [kernel] (R60 §2.1): for normal `τ` and a normal form `w` of `τ x` (`x` a free atom), the bottom
function of `w` is `ω τ`. -/
theorem lemmaOmega {τ w : GT α} {a : α} (hn : Normal τ) (hs : GT.Steps (τ ⬝ c a) w) (hw : Normal w) :
    bf w = omega τ :=
  ((chain_bf hn hs).omega (bf_normal hw (steps_app hs ⟨τ, c a, rfl⟩))).symm

/-- **ω-EQ** [kernel] (R60 §2.1, corollary): the two sides of an R56 twin pair have the same ω. -/
theorem omega_eq {x₁ x₂ : GT Nat} (n₁ : Normal x₁) (n₂ : Normal x₂) (h : NfTwin1 x₁ x₂) : omega x₁ = omega x₂ :=
  let ⟨_, hw, s₁, s₂⟩ := h
  (lemmaOmega n₁ s₁ hw).symm.trans (lemmaOmega n₂ s₂ hw)

-- ## 3. Theorem C60

/-- `RSub n t`: `n` is a node of the right spine of `t`. -/
inductive RSub : GT α → GT α → Prop
  | refl (t : GT α) : RSub t t
  | right (f : GT α) {n x : GT α} : RSub n x → RSub n (f ⬝ x)

theorem RSub.leaves_le {n t : GT α} (h : RSub n t) : leaves n ≤ leaves t := by
  induction h with
  | refl => exact Nat.le_refl _
  | right f _ ih => simp only [leaves]; omega

/-- a right-spine node is reached through `S A B` nodes only, or below a first non-`S A B` node. -/
theorem rsub_split {n t : GT α} (h : RSub n t) :
    Chain t n ∨ ∃ ν, Chain t ν ∧ isSab ν = false ∧ leaves n < leaves ν := by
  induction h with
  | refl t => exact Or.inl (.refl t)
  | @right f n x hr ih =>
    cases hb : isSab (f ⬝ x) with
    | false =>
      have := hr.leaves_le
      have := leaves_pos f
      exact Or.inr ⟨f ⬝ x, .refl _, hb, by simp only [leaves]; omega⟩
    | true =>
      obtain ⟨a, b, e⟩ := isSab_true hb
      obtain ⟨e₁, rfl⟩ := GT.app.inj e
      subst e₁
      rcases ih with hc | ⟨ν, hc, hν, hl⟩
      · exact Or.inl (.sab a _ hc)
      · exact Or.inr ⟨ν, .sab a _ hc, hν, hl⟩

/-- an `S A B`-chain: `τ x ⟶* a₁ x (… (a_k x (ν x)))`, so any reduct of `ν x` lifts to a reduct of `τ x` with more
leaves (if `ν ≠ τ`). -/
theorem chain_grow {τ ν w : GT α} {a : α} (h : Chain τ ν) (hs : GT.Steps (ν ⬝ c a) w) :
    ∃ u, GT.Steps (τ ⬝ c a) u ∧ leaves w ≤ leaves u ∧ (τ = ν ∨ leaves w < leaves u) := by
  induction h with
  | refl => exact ⟨w, hs, Nat.le_refl _, Or.inl rfl⟩
  | sab a' b _ ih =>
    obtain ⟨u, hu, hle, _⟩ := ih hs
    refine ⟨a' ⬝ c a ⬝ u, .tail (GT.Step.S_red _ _ _) hu.congR, ?_, Or.inr ?_⟩ <;>
      · have := leaves_pos (a' ⬝ c a); simp only [leaves] at this ⊢; omega

/-- **Theorem C60** [kernel] (R60 §2.2): no R56 twin pair (`NfTwin1`, distinct normal sides) has one side a
right-spine node of the other. -/
theorem not_rsub {x₁ x₂ : GT Nat} (n₁ : Normal x₁) (n₂ : Normal x₂) (ne : x₁ ≠ x₂) (h : NfTwin1 x₁ x₂) :
    ¬ RSub x₁ x₂ := by
  intro hr
  rcases rsub_split hr with hc | ⟨ν, hc, hb, hl⟩
  · obtain ⟨w, hw, s₁, s₂⟩ := h
    obtain ⟨u, su, _, hor⟩ := chain_grow hc s₁
    rcases hor with e | hlt
    · exact ne e.symm
    · have := steps_leaves (TwinBad.Free.steps_to_nf hw s₂ su)
      omega
  · have e := (omega_eq n₁ n₂ h).trans (hc.omega hb)
    have := omega_leaves x₁
    rw [e] at this
    omega

theorem NfTwin1.symm {x₁ x₂ : GT Nat} (h : NfTwin1 x₁ x₂) : NfTwin1 x₂ x₁ :=
  let ⟨w, hw, s₁, s₂⟩ := h
  ⟨w, hw, s₂, s₁⟩

-- ## 4. Lemma U′

/-- the root argument is an application. -/
def lastApp : GT α → Bool
  | .app _ (.app _ _) => true
  | _ => false

/-- every step yields a term whose root argument is an application, or keeps the root argument. -/
theorem step_lastApp {t u : GT α} (h : GT.Step t u) (ht : lastApp t = true) : lastApp u = true := by
  cases h with
  | S_red => rfl
  | @appL f f' x _ => cases x <;> exact ht
  | appR s => obtain ⟨_, _, rfl⟩ := step_app s; rfl

theorem steps_lastApp {t u : GT α} (h : GT.Steps t u) (ht : lastApp t = true) : lastApp u = true := by
  induction h with
  | refl => exact ht
  | tail s _ ih => exact ih (step_lastApp s ht)

/-- **Lemma U′** [kernel] (R60 §2.3, generalised Lemma U): for normal `u`, `a`, `b`, the terms `S u` and `S a b` have
no common reduct after one free atom (so they are never a twin pair). -/
theorem lemmaU' {u a b : GT Nat} (hu : Normal u) (ha : Normal a) (hb : Normal b) :
    ¬ TwinAt 1 (S ⬝ u) (S ⬝ a ⬝ b) := by
  rintro ⟨w, h₁, h₂⟩
  have e := (nf_SAB hu (nf_c 1)).steps_eq h₁
  subst e
  cases h₂ with
  | tail s rest =>
    have hl : lastApp (S ⬝ u ⬝ c 1) = true := by
      cases s with
      | S_red => exact steps_lastApp rest rfl
      | appL s' => exact absurd s' (nf_SAB ha hb _)
      | appR s' => cases s'
    simp [lastApp] at hl

/-- Lemma U′ for `NfTwin1`. -/
theorem lemmaU'_nfTwin1 {u a b : GT Nat} (hu : Normal u) (ha : Normal a) (hb : Normal b) :
    ¬ NfTwin1 (S ⬝ u) (S ⬝ a ⬝ b) ∧ ¬ NfTwin1 (S ⬝ a ⬝ b) (S ⬝ u) :=
  ⟨fun ⟨w, _, s₁, s₂⟩ => lemmaU' hu ha hb ⟨w, s₁, s₂⟩, fun ⟨w, _, s₁, s₂⟩ => lemmaU' hu ha hb ⟨w, s₂, s₁⟩⟩

end Free

-- ## 5. The headline: R56 twin pairs satisfy rh-SUF

open SpineBottom (rh nodeAt)
open HnfAut (st)
open SpineHole (inPStarA)

/-- a right-spine node of a K-free term is a right-spine node of its `C45.GT` copy. -/
theorem nodeAt_emb : ∀ {j : Nat} {t n : Term} {x : GT Nat}, nodeAt j t = some n → TwinKappa.emb t = some x →
    ∃ y, TwinKappa.emb n = some y ∧ Free.RSub y x
  | j, .app f t', n, x, h, he => by
    obtain ⟨f', y', _, hy, rfl⟩ := TwinEQ.emb_app he
    simp only [nodeAt] at h
    split at h
    · cases h; exact ⟨_, he, .refl _⟩
    · obtain ⟨y, hy₁, hr⟩ := nodeAt_emb h hy
      exact ⟨y, hy₁, .right _ hr⟩
  | j, .S, n, x, h, he => by
    simp only [nodeAt] at h
    split at h
    · cases h; exact ⟨x, he, .refl _⟩
    · cases h
  | _, .K, _, _, _, he => by simp [TwinKappa.emb] at he

/-- **C60 / rh-SUF for every R56 twin pair** [kernel]: an `NfTwin1` pair (normal, distinct, K-free sides; TwinEQ's
`FreeTwin.of_nfTwin1` hypotheses) satisfies `TwinFinalHit.RhSuf`. -/
theorem rhSuf_of_nfTwin1 {τ₁ τ₂ : Term} {x₁ x₂ : GT Nat} (n₁ : NormalForm τ₁) (n₂ : NormalForm τ₂) (ne : τ₁ ≠ τ₂)
    (h₁ : TwinKappa.emb τ₁ = some x₁) (h₂ : TwinKappa.emb τ₂ = some x₂) (h : TwinKappa.Free.NfTwin1 x₁ x₂) :
    TwinFinalHit.RhSuf τ₁ τ₂ := by
  have m₁ := TwinEQ.emb_normal h₁ n₁
  have m₂ := TwinEQ.emb_normal h₂ n₂
  have hne : x₁ ≠ x₂ := by
    intro e; subst e; exact ne (TwinEQ.emb_inj h₁ h₂)
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · obtain ⟨y, hy, hr⟩ := nodeAt_emb hn h₂
    rw [h₁, Option.some.injEq] at hy
    subst hy
    exact Free.not_rsub m₁ m₂ hne h hr
  · obtain ⟨y, hy, hr⟩ := nodeAt_emb hn h₁
    rw [h₂, Option.some.injEq] at hy
    subst hy
    exact Free.not_rsub m₂ m₁ (Ne.symm hne) (Free.NfTwin1.symm h) hr

/-- an R56 twin pair is a `TwinPair`. -/
theorem twinPair_of_nfTwin1 {τ₁ τ₂ : Term} {x₁ x₂ : GT Nat} (n₁ : NormalForm τ₁) (n₂ : NormalForm τ₂) (ne : τ₁ ≠ τ₂)
    (h₁ : TwinKappa.emb τ₁ = some x₁) (h₂ : TwinKappa.emb τ₂ = some x₂) (h : TwinKappa.Free.NfTwin1 x₁ x₂) :
    C43P.TwinPair τ₁ τ₂ :=
  (TwinEQ.FreeTwin.of_nfTwin1 n₁ n₂ ne h₁ h₂ h).twinPair

/-- **Lemma S for R56 twin pairs, no rh hypothesis** [kernel]: shape-free XE-FH separates every `NfTwin1` pair. -/
theorem not_joinable_of_XEFH0_nfTwin1 {τ₁ τ₂ : Term} {x₁ x₂ : GT Nat} (n₁ : NormalForm τ₁) (n₂ : NormalForm τ₂)
    (ne : τ₁ ≠ τ₂) (h₁ : TwinKappa.emb τ₁ = some x₁) (h₂ : TwinKappa.emb τ₂ = some x₂)
    (h : TwinKappa.Free.NfTwin1 x₁ x₂) {C : Ctx} (hE : TwinFinalHit.XEFH0 (st τ₁) (C45.emb C)) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) :=
  (twinPair_of_nfTwin1 n₁ n₂ ne h₁ h₂ h).not_joinable_of_XEFH0 (rhSuf_of_nfTwin1 n₁ n₂ ne h₁ h₂ h) hE

/-- **Shape-free P*A non-joinability for R56 twin pairs, no rh hypothesis** [kernel]. -/
theorem not_joinable_of_inPStarA_nfTwin1 {τ₁ τ₂ : Term} {x₁ x₂ : GT Nat} (n₁ : NormalForm τ₁)
    (n₂ : NormalForm τ₂) (ne : τ₁ ≠ τ₂) (h₁ : TwinKappa.emb τ₁ = some x₁) (h₂ : TwinKappa.emb τ₂ = some x₂)
    (h : TwinKappa.Free.NfTwin1 x₁ x₂) {C : Ctx} (hP : inPStarA (st τ₁) C = true) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) :=
  TwinFinalHit.not_joinable_of_inPStarA_FH (twinPair_of_nfTwin1 n₁ n₂ ne h₁ h₂ h)
    (rhSuf_of_nfTwin1 n₁ n₂ ne h₁ h₂ h) hP

/-- P*A contexts are H-rejected for R56 twin pairs [kernel]. -/
theorem inPStarA_rejected_nfTwin1 {τ₁ τ₂ : Term} {x₁ x₂ : GT Nat} (n₁ : NormalForm τ₁) (n₂ : NormalForm τ₂)
    (ne : τ₁ ≠ τ₂) (h₁ : TwinKappa.emb τ₁ = some x₁) (h₂ : TwinKappa.emb τ₂ = some x₂)
    (h : TwinKappa.Free.NfTwin1 x₁ x₂) {C : Ctx} (hP : inPStarA (st τ₁) C = true) : CertAut.Hacc C = false :=
  TwinFinalHit.inPStarA_rejected_FH (twinPair_of_nfTwin1 n₁ n₂ ne h₁ h₂ h) (rhSuf_of_nfTwin1 n₁ n₂ ne h₁ h₂ h) hP

/-- **C43 on L(H) ∪ P ∪ P*A for R56 twin pairs, no rh hypothesis** [kernel]. -/
theorem joinable_iff_Hacc_on_nfTwin1 {τ₁ τ₂ : Term} {x₁ x₂ : GT Nat} (n₁ : NormalForm τ₁) (n₂ : NormalForm τ₂)
    (ne : τ₁ ≠ τ₂) (h₁ : TwinKappa.emb τ₁ = some x₁) (h₂ : TwinKappa.emb τ₂ = some x₂)
    (h : TwinKappa.Free.NfTwin1 x₁ x₂) {C : Ctx}
    (hC : CertAut.Hacc C = true ∨ C43P.inPM C = true ∨ inPStarA (st τ₁) C = true) :
    Joinable (fill C τ₁) (fill C τ₂) ↔ CertAut.Hacc C = true :=
  TwinFinalHit.joinable_iff_Hacc_on_FH (twinPair_of_nfTwin1 n₁ n₂ ne h₁ h₂ h) (rhSuf_of_nfTwin1 n₁ n₂ ne h₁ h₂ h) hC

/-- **Lemma U′ for free-atom twin pairs** [kernel]: no `FreeTwin` has sides `S u` and `S a b` (any order). -/
theorem FreeTwin.not_S_Sab {u a b : Term} :
    ¬ TwinEQ.FreeTwin (app S u) (app (app S a) b) ∧ ¬ TwinEQ.FreeTwin (app (app S a) b) (app S u) := by
  have key : ∀ {x₁ x₂ : GT Nat}, NormalForm (app S u) → NormalForm (app (app S a) b) →
      TwinKappa.emb (app S u) = some x₁ → TwinKappa.emb (app (app S a) b) = some x₂ →
      TwinKappa.Free.TwinAt 1 x₁ x₂ → False := by
    intro x₁ x₂ n₁ n₂ h₁ h₂ tw
    obtain ⟨s', u', hs, hu, rfl⟩ := TwinEQ.emb_app h₁
    rw [TwinEQ.emb_S hs] at tw
    obtain ⟨sa', b', hsa, hb, rfl⟩ := TwinEQ.emb_app h₂
    obtain ⟨s'', a', hs', ha, rfl⟩ := TwinEQ.emb_app hsa
    rw [TwinEQ.emb_S hs'] at tw
    have nsa := SpineHole.normal_appL n₂
    exact Free.lemmaU' (TwinEQ.emb_normal hu (SpineHole.normal_appR n₁))
      (TwinEQ.emb_normal ha (SpineHole.normal_appR nsa)) (TwinEQ.emb_normal hb (SpineHole.normal_appR n₂)) tw
  refine ⟨fun ft => ?_, fun ft => ?_⟩
  · obtain ⟨x₁, x₂, h₁, h₂, tw⟩ := ft.tw
    exact key ft.n₁ ft.n₂ h₁ h₂ tw
  · obtain ⟨x₁, x₂, h₁, h₂, ⟨w, s₁, s₂⟩⟩ := ft.tw
    exact key ft.n₂ ft.n₁ h₂ h₁ ⟨w, s₂, s₁⟩

-- ## 6. Non-vacuity: κ (R57's 14 / 18-leaf irreducible R56 twin pair)

theorem kappa_normal : NormalForm TwinKappa.κ₁ ∧ NormalForm TwinKappa.κ₂ :=
  ⟨stepOnce_none_normal rfl, stepOnce_none_normal rfl⟩

/-- ω-EQ on κ: both sides have ω = `S`. -/
theorem kappa_omega : Free.omega (TwinKappa.Free.κ₁ : GT Nat) = .S ∧ Free.omega (TwinKappa.Free.κ₂ : GT Nat) = .S :=
  ⟨rfl, rfl⟩

/-- the headline applied to κ. -/
theorem kappa_rhSuf : TwinFinalHit.RhSuf TwinKappa.κ₁ TwinKappa.κ₂ :=
  rhSuf_of_nfTwin1 kappa_normal.1 kappa_normal.2 (by decide) TwinKappa.emb_kappa.1 TwinKappa.emb_kappa.2
    TwinKappa.Free.kappa_nfTwin1

end TwinOmega
