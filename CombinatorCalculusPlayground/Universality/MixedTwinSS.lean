import CombinatorCalculusPlayground.Universality.MixedTwin

/-!
# Stage 593 (R120): the per-label SS restriction of the mixed-pair C120 is removable

Promoted from the Stage 592 Task 2 Lean prototype `SSLink.lean` (reviewed once, 0 B / 2 m / 5 n / 3 nits, all applied)
together with the reviewer's own proofs (`RevSS`: `hacc_wrap`, the wrap lemmas, `findSS`, `c120mixedAll_iff`, `ss_lift`,
witnesses). Imports only `Universality.MixedTwin`; no existing module is edited. Axioms ⊆ [propext, Quot.sound].

`MixedTwin.c120mixedK_iff` (Stage 592) carries, on every occurring label, the restriction "not both sides `S S _`".
Here it is removed on the conclusion side:

* **`hacc_wrap`** [kernel; reviewer]: replacing the constant `c j` by `S S (c j)` leaves the label-blind H verdict
  unchanged (M-value of `S S □` is `M.d (M.d 0 0) 1 = 1`, the value of a hole; `MixedTwin.mvf_sub`).
* **`ss_split`**: `FreeTwin (S S b) (S S b′) ↔ FreeTwin b b′` (forward `ss_core` from the target, converse `ss_lift`).
* **`c120mixedAll_iff : C120mixedAll ↔ MixedTwin.C120mixedK`** and **`c120mixedAll_iff_same :
  C120mixedAll ↔ MixedTwin.C120same ∧ MixedTwin.C129K`**. `C120mixedAll` is `C120mixedK` with `Labs` replaced by
  `LabsAll` (every occurring label FreeTwin, SS pairs allowed). Proof (`all_aux`): induction on the filler weight `wt`;
  `findSS` (Boolean, no classical choice) finds an occurring label with both sides `S S _`; that label is wrapped
  (`c j ↦ S S (c j)`) and its fillers replaced by the cores, which are FreeTwin by `ss_core`: fillings are literally
  equal (`fillH_wrap`), H is equal (`hacc_wrap`), the labels are kept (`occursC_wrap`), the weight drops
  (`wt_wrap`); when `findSS` finds nothing, `Labs` holds and `C120mixedK` applies. No J-reducibility and no paper
  step is used. `C120mixedAll` is a `Prop` definition (an open statement) used only as an iff side.
* `peel`: every FreeTwin pair is `(S S)^k □` (`ssW`) around a FreeTwin pair not both `S S _`, the same `k` on both
  sides. A structural fact; it is not used by the discharge above (which wraps one label at a time).
* J-reducibility (R104 Corollary L1), kept as a non-load-bearing corollary: `LRel` (literal multi-hole context, each
  hole a FreeTwin pair or an identical subterm), `JRed` (`LRel` below a root application, `E ≠ □`), `jred_of_ss`
  (every FreeTwin pair with both sides `S S _` is `JRed`, `E = S S □`). FreeTwin holes (arity 1, normal, distinct) are
  the strongest hole reading — a twin at arity 1 is a twin at every arity (`TwinKappa.Free.TwinAt.add`) — so `JRed`
  implies R104's J-reducibility under every arity reading; as a definition it may be too strong (an arity-2-only hole
  decomposition is not `JRed`), which is not used. Caveats: `JRed` does not require a hole (`jred_refl`); `LRel.hole`
  may sit in function position; `LRel.same` allows K. Relation to the library: `jred_reducible` — `JRed` implies
  `TwinKappa.Free.Reducible` (any-arity `Twin` holes) on the `emb` copies. `Free.Reducible ⊆ JRed` is neither proved
  nor needed.
* Witnesses (non-vacuity): `w_ss1` (`S S P1`), `w_ss2` (`(S S)² Q1`, non-normalising applications), `w_peel2`,
  `w_jred1`; `CA_hyps`: `C120mixedAll`'s hypotheses hold on the H-rejected `S (S y₀) (y₁ S)` with `S S Q1` at y₀ and
  P1 at y₁ (an SS label, so `Labs` fails there).

K-free throughout; no classical case split.
-/

set_option autoImplicit false

open Term

namespace MixedTwinSS

open C45 (GT)
open TwinEQ (FreeTwin IsSS)
open TwinElim (occursC)
open TwinRouteH (fillH)
local infixl:100 " ⬝ " => C45.GT.app

-- ## 1. The hole pair of `S S □`

/-- **the hole pair of `S S □` is FreeTwin** (forward half of `ss_split`). -/
theorem ss_core {b b' : Term} (ft : FreeTwin (app (app S S) b) (app (app S S) b')) : FreeTwin b b' := by
  obtain ⟨x₁, x₂, h₁, h₂, w, s₁, s₂⟩ := ft.tw
  obtain ⟨f₁, y₁, hf₁, hy₁, rfl⟩ := TwinEQ.emb_app h₁
  obtain ⟨f₂, y₂, hf₂, hy₂, rfl⟩ := TwinEQ.emb_app h₂
  have ef₁ : f₁ = GT.app GT.S GT.S := by simp [TwinKappa.emb] at hf₁; exact hf₁.symm
  have ef₂ : f₂ = GT.app GT.S GT.S := by simp [TwinKappa.emb] at hf₂; exact hf₂.symm
  subst ef₁ ef₂
  obtain ⟨_, e₁, nb₁⟩ := TwinEQ.emb_SS ⟨b, rfl⟩ h₁ ft.n₁
  obtain ⟨_, e₂, nb₂⟩ := TwinEQ.emb_SS ⟨b', rfl⟩ h₂ ft.n₂
  have := (C45.GT.app.inj e₁).2; subst this
  have := (C45.GT.app.inj e₂).2; subst this
  have hne : b ≠ b' := fun e => ft.ne (by rw [e])
  refine ⟨SpineHole.normal_appR ft.n₁, SpineHole.normal_appR ft.n₂, hne, y₁, y₂, hy₁, hy₂, ?_⟩
  rcases TwinEQ.ss_reduct nb₁ s₁ with e₁ | ⟨q₁, hq₁, e₁⟩ <;> rcases TwinEQ.ss_reduct nb₂ s₂ with e₂ | ⟨q₂, hq₂, e₂⟩
  · have hb := (C45.GT.app.inj (C45.GT.app.inj (e₁.symm.trans e₂)).1).2
    subst hb
    exact absurd (TwinEQ.emb_inj hy₁ hy₂) hne
  · have := (C45.GT.app.inj (C45.GT.app.inj (e₁.symm.trans e₂)).1).1
    simp at this
  · have := (C45.GT.app.inj (C45.GT.app.inj (e₁.symm.trans e₂)).1).1
    simp at this
  · have hq := (C45.GT.app.inj (e₁.symm.trans e₂)).2
    subst hq
    exact ⟨q₁, hq₁, hq₂⟩

/-- the converse: an `S S` prefix keeps a FreeTwin pair FreeTwin (`S S x c₁ → S c₁ (x c₁) ⟶* S c₁ w`). -/
theorem ss_lift {b b' : Term} (ft : FreeTwin b b') : FreeTwin (app (app S S) b) (app (app S S) b') := by
  obtain ⟨x₁, x₂, h₁, h₂, w, s₁, s₂⟩ := ft.tw
  refine ⟨TwinFamilies.nf_SAB TwinFamilies.nf_S ft.n₁, TwinFamilies.nf_SAB TwinFamilies.nf_S ft.n₂,
    fun e => ft.ne (Term.app.inj e).2, GT.S ⬝ GT.S ⬝ x₁, GT.S ⬝ GT.S ⬝ x₂, ?_, ?_, GT.S ⬝ GT.c 1 ⬝ w, ?_, ?_⟩
  · simp [TwinKappa.emb, h₁]
  · simp [TwinKappa.emb, h₂]
  · exact .tail (.S_red _ _ _) (C45.GT.Steps.congR s₁)
  · exact .tail (.S_red _ _ _) (C45.GT.Steps.congR s₂)

/-- **`ss_split`**: `(S S b, S S b′)` is FreeTwin iff `(b, b′)` is. -/
theorem ss_split {b b' : Term} : FreeTwin (app (app S S) b) (app (app S S) b') ↔ FreeTwin b b' :=
  ⟨ss_core, ss_lift⟩

-- ## 2. Peeling (structural; not used by the discharge)

/-- `(S S)^k □`. -/
def ssW : Nat → Term → Term
  | 0, b => b
  | k + 1, b => app (app S S) (ssW k b)

theorem not_ss_of_ne {f x : Term} (h : f ≠ app S S) : ¬ IsSS (app f x) := fun ⟨_, e⟩ => h (Term.app.inj e).1

/-- **peeling**: every FreeTwin pair is `(S S)^k □` around a FreeTwin pair not both `S S _` (same `k`). -/
theorem peel (p : Term) : ∀ {p' : Term}, FreeTwin p p' →
    ∃ k b b', p = ssW k b ∧ p' = ssW k b' ∧ FreeTwin b b' ∧ ¬ (IsSS b ∧ IsSS b') := by
  induction p with
  | S => intro p' ft; exact ⟨0, _, _, rfl, rfl, ft, fun ⟨⟨_, h⟩, _⟩ => by cases h⟩
  | K => intro p' ft; exact ⟨0, _, _, rfl, rfl, ft, fun ⟨⟨_, h⟩, _⟩ => by cases h⟩
  | app f x _ ihx =>
    intro p' ft
    by_cases hf : f = app S S
    · subst hf
      cases p' with
      | S => exact ⟨0, _, _, rfl, rfl, ft, fun ⟨_, ⟨_, h⟩⟩ => by cases h⟩
      | K => exact ⟨0, _, _, rfl, rfl, ft, fun ⟨_, ⟨_, h⟩⟩ => by cases h⟩
      | app f' x' =>
        by_cases hf' : f' = app S S
        · subst hf'
          obtain ⟨k, b, b', e, e', fb, nss⟩ := ihx (ss_core ft)
          exact ⟨k + 1, b, b', by rw [e]; rfl, by rw [e']; rfl, fb, nss⟩
        · exact ⟨0, _, _, rfl, rfl, ft, fun h => not_ss_of_ne hf' h.2⟩
    · exact ⟨0, _, _, rfl, rfl, ft, fun h => not_ss_of_ne hf h.1⟩

-- ## 3. J-reducibility (R104 Corollary L1; non-load-bearing)

/-- literal multi-hole context with FreeTwin (or identical) hole pairs. -/
inductive LRel : Term → Term → Prop
  | same (t : Term) : LRel t t
  | hole {a b : Term} : FreeTwin a b → LRel a b
  | app {f f' x x' : Term} : LRel f f' → LRel x x' → LRel (app f x) (app f' x')

/-- **J-reducible** (R104 Corollary L1 with FreeTwin, i.e. arity-1, holes — the strongest hole reading): a literal
decomposition `E ≠ □`. No hole is required (`jred_refl`). -/
def JRed (p p' : Term) : Prop := ∃ f x f' x', p = app f x ∧ p' = app f' x' ∧ LRel f f' ∧ LRel x x'

/-- **SS pairs are J-reducible**: a FreeTwin pair with both sides `S S _` decomposes literally as `E = S S □` with a
FreeTwin hole pair. -/
theorem jred_of_ss {p p' : Term} (ft : FreeTwin p p') (ss : IsSS p ∧ IsSS p') : JRed p p' := by
  obtain ⟨⟨b, rfl⟩, ⟨b', rfl⟩⟩ := ss
  exact ⟨_, _, _, _, rfl, rfl, .same _, .hole (ss_core ft)⟩

/-- `JRed` does not require a hole: it holds for every equal application pair. -/
theorem jred_refl (f x : Term) : JRed (app f x) (app f x) := ⟨_, _, _, _, rfl, rfl, .same _, .same _⟩

/-- `LRel` on terms gives the library's `TwinKappa.Free.Rel` on the `emb` copies. -/
theorem lrel_rel {a b : Term} (h : LRel a b) : ∀ {x y : GT Nat}, TwinKappa.emb a = some x → TwinKappa.emb b = some y →
    TwinKappa.Free.Rel x y := by
  induction h with
  | same t =>
    intro x y hx hy
    rw [hx] at hy
    cases hy
    exact .hole ⟨0, x, .refl _, .refl _⟩
  | hole ft =>
    intro x y hx hy
    obtain ⟨x₁, x₂, h₁, h₂, tw⟩ := ft.tw
    rw [hx] at h₁
    rw [hy] at h₂
    cases h₁
    cases h₂
    exact .hole ⟨1, tw⟩
  | app _ _ ihf ihx =>
    intro x y hx hy
    obtain ⟨f₁, x₁, hf₁, hx₁, rfl⟩ := TwinEQ.emb_app hx
    obtain ⟨f₂, x₂, hf₂, hx₂, rfl⟩ := TwinEQ.emb_app hy
    exact .app (ihf hf₁ hf₂) (ihx hx₁ hx₂)

/-- **`JRed` ⇒ `TwinKappa.Free.Reducible`** on the `emb` copies (any-arity `Twin` holes). -/
theorem jred_reducible {p p' : Term} (h : JRed p p') {x y : GT Nat} (hx : TwinKappa.emb p = some x)
    (hy : TwinKappa.emb p' = some y) : TwinKappa.Free.Reducible x y := by
  obtain ⟨f, a, f', a', rfl, rfl, hf, ha⟩ := h
  obtain ⟨f₁, a₁, hf₁, ha₁, rfl⟩ := TwinEQ.emb_app hx
  obtain ⟨f₂, a₂, hf₂, ha₂, rfl⟩ := TwinEQ.emb_app hy
  exact ⟨f₁, a₁, f₂, a₂, rfl, rfl, lrel_rel hf hf₁ hf₂, lrel_rel ha ha₁ ha₂⟩

-- ## 4. The S S-wrap of a label preserves H

theorem d_SS1 : CertAut.M.d (CertAut.M.d 0 0) 1 = 1 := by decide

/-- **`hacc_wrap`**: `C[c j := S S (c j)]` has the same H verdict as `C`. -/
theorem hacc_wrap (j : Nat) (C : GT Nat) :
    CertAut.Hacc (TwinEQ.toCtx (MixedTwin.lsub j (GT.S ⬝ GT.S ⬝ GT.c j) C)) = CertAut.Hacc (TwinEQ.toCtx C) := by
  unfold CertAut.Hacc
  rw [MixedTwin.mval_toCtx, MixedTwin.mval_toCtx, MixedTwin.mvf_sub]
  have e : (fun i => if i = j then MixedTwin.mvf (fun _ => 1) (GT.S ⬝ GT.S ⬝ GT.c j) else 1 : Nat → Nat) =
      fun _ => 1 := by
    funext i
    by_cases h : i = j
    · rw [if_pos h]; exact d_SS1
    · rw [if_neg h]
  rw [e]

theorem fillH_wrap (τ : Nat → Term) (j : Nat) (b : Term) (hj : τ j = app (app S S) b) :
    ∀ C : GT Nat, fillH (TwinElim.upd τ j b) (MixedTwin.lsub j (GT.S ⬝ GT.S ⬝ GT.c j) C) = fillH τ C
  | .S => rfl
  | .c i => by
    by_cases h : i = j
    · subst h
      show fillH (TwinElim.upd τ i b) (if i = i then GT.S ⬝ GT.S ⬝ GT.c i else GT.c i) = τ i
      rw [if_pos rfl, hj]
      show app (app S S) (TwinElim.upd τ i b i) = _
      rw [TwinElim.upd_self]
    · show fillH (TwinElim.upd τ j b) (if i = j then GT.S ⬝ GT.S ⬝ GT.c j else GT.c i) = τ i
      rw [if_neg h]
      show (if i = j then b else τ i) = τ i
      rw [if_neg h]
  | .app f x => by
    show app (fillH _ (MixedTwin.lsub j _ f)) (fillH _ (MixedTwin.lsub j _ x)) = app (fillH τ f) (fillH τ x)
    rw [fillH_wrap τ j b hj f, fillH_wrap τ j b hj x]

theorem occursC_wrap (i j : Nat) : ∀ C : GT Nat,
    occursC i (MixedTwin.lsub j (GT.S ⬝ GT.S ⬝ GT.c j) C) = occursC i C
  | .S => rfl
  | .c k => by
    by_cases h : k = j
    · subst h
      show occursC i (if k = k then GT.S ⬝ GT.S ⬝ GT.c k else GT.c k) = occursC i (GT.c k)
      rw [if_pos rfl]
      show ((occursC i GT.S || occursC i GT.S) || occursC i (GT.c k)) = occursC i (GT.c k)
      simp [occursC]
    · show occursC i (if k = j then GT.S ⬝ GT.S ⬝ GT.c j else GT.c k) = occursC i (GT.c k)
      rw [if_neg h]
  | .app f x => by
    show (occursC i (MixedTwin.lsub j _ f) || occursC i (MixedTwin.lsub j _ x)) = (occursC i f || occursC i x)
    rw [occursC_wrap i j f, occursC_wrap i j x]

-- ## 5. The weight and the SS finder

/-- term size (leaves). -/
def tmsz : Term → Nat
  | .S => 1
  | .K => 1
  | .app f x => tmsz f + tmsz x

/-- filler weight: the sum of filler sizes over the constant occurrences of `C`. -/
def wt (τ : Nat → Term) : GT Nat → Nat
  | .S => 0
  | .c i => tmsz (τ i)
  | .app f x => wt τ f + wt τ x

theorem wt_wrap (τ : Nat → Term) (j : Nat) (b : Term) (hj : τ j = app (app S S) b) :
    ∀ C : GT Nat, wt (TwinElim.upd τ j b) (MixedTwin.lsub j (GT.S ⬝ GT.S ⬝ GT.c j) C) ≤ wt τ C ∧
      (occursC j C = true → wt (TwinElim.upd τ j b) (MixedTwin.lsub j (GT.S ⬝ GT.S ⬝ GT.c j) C) < wt τ C)
  | .S => ⟨Nat.le_refl _, fun h => by cases h⟩
  | .c i => by
    by_cases h : i = j
    · subst h
      have e : wt (TwinElim.upd τ i b) (MixedTwin.lsub i (GT.S ⬝ GT.S ⬝ GT.c i) (GT.c i)) = tmsz b := by
        show wt (TwinElim.upd τ i b) (if i = i then GT.S ⬝ GT.S ⬝ GT.c i else GT.c i) = tmsz b
        rw [if_pos rfl]
        show 0 + 0 + tmsz (TwinElim.upd τ i b i) = tmsz b
        rw [TwinElim.upd_self]; omega
      have e' : wt τ (GT.c i) = tmsz b + 2 := by
        show tmsz (τ i) = _
        rw [hj]; show 1 + 1 + tmsz b = _; omega
      rw [e, e']; exact ⟨by omega, fun _ => by omega⟩
    · have e : wt (TwinElim.upd τ j b) (MixedTwin.lsub j (GT.S ⬝ GT.S ⬝ GT.c j) (GT.c i)) = wt τ (GT.c i) := by
        show wt (TwinElim.upd τ j b) (if i = j then GT.S ⬝ GT.S ⬝ GT.c j else GT.c i) = _
        rw [if_neg h]
        show tmsz (if i = j then b else τ i) = tmsz (τ i)
        rw [if_neg h]
      rw [e]
      refine ⟨Nat.le_refl _, fun hc => ?_⟩
      exact absurd (of_decide_eq_true hc) h
  | .app f x => by
    obtain ⟨lf, sf⟩ := wt_wrap τ j b hj f
    obtain ⟨lx, sx⟩ := wt_wrap τ j b hj x
    refine ⟨Nat.add_le_add lf lx, fun hc => ?_⟩
    show wt _ (MixedTwin.lsub j _ f) + wt _ (MixedTwin.lsub j _ x) < wt τ f + wt τ x
    simp only [occursC, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · have := sf hc; omega
    · have := sx hc; omega

/-- a Boolean `S S _` test. -/
def ssb : Term → Bool
  | .app (.app .S .S) _ => true
  | _ => false

theorem isSS_of_ssb : ∀ {t : Term}, ssb t = true → IsSS t
  | .app (.app .S .S) _, _ => ⟨_, rfl⟩
  | .S, h => by cases h
  | .K, h => by cases h
  | .app .S _, h => by cases h
  | .app .K _, h => by cases h
  | .app (.app .K _) _, h => by cases h
  | .app (.app (.app _ _) _) _, h => by cases h
  | .app (.app .S .K) _, h => by cases h
  | .app (.app .S (.app _ _)) _, h => by cases h

theorem ssb_of_isSS {t : Term} (h : IsSS t) : ssb t = true := by obtain ⟨b, rfl⟩ := h; rfl

/-- the first occurring label with both sides `S S _`. -/
def findSS (τ τ' : Nat → Term) : GT Nat → Option Nat
  | .S => none
  | .c i => if ssb (τ i) && ssb (τ' i) then some i else none
  | .app f x => match findSS τ τ' f with
    | some j => some j
    | none => findSS τ τ' x

theorem findSS_some (τ τ' : Nat → Term) : ∀ (C : GT Nat) (j : Nat), findSS τ τ' C = some j →
    occursC j C = true ∧ IsSS (τ j) ∧ IsSS (τ' j)
  | .S, _, h => by cases h
  | .c i, j, h => by
    simp only [findSS] at h
    split at h
    · rename_i hb
      cases h
      simp only [Bool.and_eq_true] at hb
      exact ⟨decide_eq_true rfl, isSS_of_ssb hb.1, isSS_of_ssb hb.2⟩
    · cases h
  | .app f x, j, h => by
    simp only [findSS] at h
    split at h
    · rename_i j' hf
      cases h
      obtain ⟨o, a, b⟩ := findSS_some τ τ' f _ hf
      exact ⟨by simp [occursC, o], a, b⟩
    · obtain ⟨o, a, b⟩ := findSS_some τ τ' x j h
      exact ⟨by simp [occursC, o], a, b⟩

theorem findSS_none (τ τ' : Nat → Term) : ∀ C : GT Nat, findSS τ τ' C = none →
    ∀ i, occursC i C = true → ¬ (IsSS (τ i) ∧ IsSS (τ' i))
  | .S, _, _, h => by cases h
  | .c k, h, i, hi => by
    have hk : k = i := of_decide_eq_true hi
    subst hk
    simp only [findSS] at h
    split at h
    · cases h
    · rename_i hb
      intro ⟨a, b⟩
      exact hb (by rw [ssb_of_isSS a, ssb_of_isSS b]; rfl)
  | .app f x, h, i, hi => by
    simp only [findSS] at h
    split at h
    · cases h
    · rename_i hf
      simp only [occursC, Bool.or_eq_true] at hi
      rcases hi with hi | hi
      · exact findSS_none τ τ' f hf i hi
      · exact findSS_none τ τ' x h i hi

-- ## 6. C120's mixed part with no SS restriction

/-- every occurring label carries a FreeTwin pair (SS pairs allowed). -/
def LabsAll (τ τ' : Nat → Term) (C : GT Nat) : Prop := ∀ i, occursC i C = true → FreeTwin (τ i) (τ' i)

/-- **C120, mixed part, no SS restriction** [the statement; open]: `MixedTwin.C120mixedK` with `Labs` replaced by
`LabsAll`. -/
def C120mixedAll : Prop :=
  ∀ (C : GT Nat) (τ τ' : Nat → Term), LabsAll τ τ' C → CertAut.Hacc (TwinEQ.toCtx C) = false →
    ¬ Joinable (fillH τ C) (fillH τ' C)

theorem all_aux (h : MixedTwin.C120mixedK) : ∀ (n : Nat) (C : GT Nat) (τ τ' : Nat → Term), wt τ C < n →
    LabsAll τ τ' C → CertAut.Hacc (TwinEQ.toCtx C) = false → ¬ Joinable (fillH τ C) (fillH τ' C) := by
  intro n
  induction n with
  | zero => intro _ _ _ hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro C τ τ' hn hL hrej
    cases hf : findSS τ τ' C with
    | none => exact h C τ τ' (fun i hi => ⟨hL i hi, findSS_none τ τ' C hf i hi⟩) hrej
    | some j =>
      obtain ⟨hocc, ⟨b, hb⟩, ⟨b', hb'⟩⟩ := findSS_some τ τ' C j hf
      have ftj := hL j hocc
      rw [hb, hb'] at ftj
      have ftb := ss_core ftj
      have hlt := (wt_wrap τ j b hb C).2 hocc
      have hL' : LabsAll (TwinElim.upd τ j b) (TwinElim.upd τ' j b') (MixedTwin.lsub j (GT.S ⬝ GT.S ⬝ GT.c j) C) := by
        intro i hi
        rw [occursC_wrap] at hi
        by_cases hij : i = j
        · subst hij
          rw [TwinElim.upd_self, TwinElim.upd_self]; exact ftb
        · show FreeTwin (if i = j then b else τ i) (if i = j then b' else τ' i)
          rw [if_neg hij, if_neg hij]; exact hL i hi
      have := ih _ _ _ (by omega) hL' (by rw [hacc_wrap]; exact hrej)
      rwa [fillH_wrap τ j b hb, fillH_wrap τ' j b' hb'] at this

/-- **the SS restriction of `C120mixedK` costs nothing**: `C120mixedK ⇒ C120mixedAll`. -/
theorem c120mixedAll_of (h : MixedTwin.C120mixedK) : C120mixedAll :=
  fun C τ τ' hL hrej => all_aux h _ C τ τ' (Nat.lt_succ_self _) hL hrej

/-- **`c120mixedAll_iff`**: the mixed part with SS labels allowed is equivalent to the restricted one. -/
theorem c120mixedAll_iff : C120mixedAll ↔ MixedTwin.C120mixedK :=
  ⟨fun h C τ τ' hL hrej => h C τ τ' (fun i hi => (hL i hi).1) hrej, c120mixedAll_of⟩

/-- **headline**: `C120mixedAll ↔ C120same ∧ C129K` (with `MixedTwin.c120mixedK_iff`). -/
theorem c120mixedAll_iff_same : C120mixedAll ↔ MixedTwin.C120same ∧ MixedTwin.C129K :=
  c120mixedAll_iff.trans MixedTwin.c120mixedK_iff

-- ## 7. Witnesses (non-vacuity)

theorem w_ss1 : FreeTwin (app (app S S) twin₁) (app (app S S) twin₂) := ss_lift MixedTwin.p1_ft
theorem w_ss2 : FreeTwin (ssW 2 MixedTwin.q1a) (ssW 2 MixedTwin.q1b) := ss_lift (ss_lift MixedTwin.q1_ft)
theorem w_jred1 : JRed (app (app S S) twin₁) (app (app S S) twin₂) := jred_of_ss w_ss1 ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
theorem w_peel2 : ∃ k b b', ssW 2 MixedTwin.q1a = ssW k b ∧ ssW 2 MixedTwin.q1b = ssW k b' ∧
    FreeTwin b b' ∧ ¬ (IsSS b ∧ IsSS b') := peel _ w_ss2

theorem occ_Cw {i : Nat} (hi : occursC i MixedTwin.Cw = true) : i = 0 ∨ i = 1 := by
  simp only [MixedTwin.Cw, occursC, Bool.or_false, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at hi
  omega

/-- **`C120mixedAll`'s hypotheses are inhabited beyond `Labs`**: on the H-rejected `S (S y₀) (y₁ S)` with `S S Q1`
at y₀ and P1 at y₁, every label is FreeTwin, y₀ carries an SS pair, and `Labs` fails. -/
theorem CA_hyps :
    LabsAll (MixedTwin.fm (app (app S S) MixedTwin.q1a) twin₁) (MixedTwin.fm (app (app S S) MixedTwin.q1b) twin₂)
      MixedTwin.Cw ∧
    CertAut.Hacc (TwinEQ.toCtx MixedTwin.Cw) = false ∧
    ¬ MixedTwin.Labs (MixedTwin.fm (app (app S S) MixedTwin.q1a) twin₁)
      (MixedTwin.fm (app (app S S) MixedTwin.q1b) twin₂) MixedTwin.Cw := by
  refine ⟨fun i hi => ?_, MixedTwin.Cw_rej, fun h => (h 0 (by decide)).2 ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩
  rcases occ_Cw hi with rfl | rfl
  · exact ss_lift MixedTwin.q1_ft
  · exact MixedTwin.p1_ft

end MixedTwinSS
