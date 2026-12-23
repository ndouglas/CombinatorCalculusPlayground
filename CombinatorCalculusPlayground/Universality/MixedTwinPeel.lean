import CombinatorCalculusPlayground.Universality.MixedTwinBare

/-!
# Stage 596 (R123): the `S (S S) □` peel step

Promoted from the Stage 595 (R122) Lean prototype `Peel3.lean` (reviewed once, 0 B / 2 m / 5 n / 3 nits; verdict
PROMOTE) together with the reviewer's additions. Imports only `Universality.MixedTwinBare` (hence `MixedTwinSS`,
`MixedTwin`); no existing module is edited. Axioms ⊆ [propext, Quot.sound].

Analogue of `MixedTwinSS.hacc_wrap` / `ss_split` / `all_aux` for the wrap `W = S (S S) □`:

* **H** (`hacc_wrap3`): replacing `c j` by `S (S S) (c j)` leaves the H verdict unchanged
  (`d_SSS1 : M.d (M.d 0 (M.d 0 0)) 1 = 1`, the M-value of a hole).
* **The hole pair** (`sss_split : FreeTwin (S (S S) b) (S (S S) b′) ↔ FreeTwin b b′`): forward `sss_core` from the
  reduct analysis `sss_reduct` / `ssc_reduct` (every reduct of `S (S S) y c₁` is itself, `S S c₁ q` or `S q r` with
  `y c₁ ⟶* q`), converse `MixedTwinBare.sss_lift`.
* **Both wraps peel** (`c120mixedAll_iff3 : C120mixedAll ↔ C120mixed3`): `Labs3` asks every occurring label to be
  FreeTwin and neither both `S S _` nor both `S (S S) _`; proof `all3_aux` by induction on the filler weight
  (`findSS` first, then `findSSS`; wrap lemmas `fillH_wrap3` / `occursC_wrap3` / `wt_wrap3`). Corollaries
  `c120mixed3_iff_same : C120mixed3 ↔ C120same ∧ C129K` and `c120mixed3_iff_bare : C120mixed3 ↔ C120same ∧ C129Kbare`.
  `C120mixed3` is a `Prop` definition (an open statement), used only as an explicit hypothesis or an iff side. The
  peel is proved for C120mixedAll / C129K(bare) via these iffs only; it does not transfer to C129Kbare's class-B /
  all-bare hypotheses (wrapping changes the context).
* **Non-vacuity** (`labs3_hyps`, `sss_branch`): C120mixed3's hypotheses are inhabited (context `MixedTwin.Cw`, Q1 at
  `y₀`, P1 at `y₁`), and the `S (S S) _` branch of `all3_aux` is live (`S (S S) Q1` at `y₀`: `LabsAll` and
  `MixedTwin.Labs` hold, `Labs3` fails, `findSSS` fires). `nested_findSS`: on `S S (S (S S) Q1)` the SS peel fires
  first; `ss_sss_disj`: the two shapes are disjoint.
* **General lifts** (`lift_left`, `lift_right`): for normal embeddable `a`, `FreeTwin b b′` gives
  `FreeTwin (S a b) (S a b′)` and `FreeTwin (S b a) (S b′ a)`.
* **Tower M-values** (`tower_fix7`, `tower_m7`, `tower_wrapM`): the tower `S^k (S S)` has M-value 2, 6, then the
  fixed point 7 (`M.d 0 7 = 7`) for every k ≥ 2, and its wrap `S (S^k (S S)) □` has M-value 1 (H-neutral) for every k.
* **The state-10 pair peels** (`bad10_peel`, `bad10_peel_st`): `(S (S S) Q1₁, S (S S) Q1₂)` peels to (Q1₁, Q1₂),
  state 24 ∈ Σ_good.
* **A residual non-tower bad state** (`p31a`, `p31b`, `st31_ft`, `st31_st`, `st31_labs3`):
  `(S (S S Q1₁) S, S (S S Q1₂) S)` — the right wrap `S □ S` around the SS-lift of Q1 — is a FreeTwin, `Labs3`-admissible
  pair in BEKW state 31 ∉ Σ_good (31 ≠ 34). It is neither an `S S _` / `S (S S) _` shape nor a tower wrap: nested
  left / right wraps reach bad states beyond the tower wraps `S (S^k (S S)) □`, so a tower peel alone does not
  remove all bad states.
-/

set_option autoImplicit false

open Term

namespace MixedTwinPeel

open C45 (GT)
open TwinEQ (FreeTwin IsSS)
open TwinElim (occursC)
open TwinRouteH (fillH)
local infixl:100 " ⬝ " => C45.GT.app

/-- both-`S (S S) _` shape. -/
def IsSSS (τ : Term) : Prop := ∃ b, τ = app (app S (app S S)) b

-- ## H

theorem d_SSS1 : CertAut.M.d (CertAut.M.d 0 (CertAut.M.d 0 0)) 1 = 1 := by decide

theorem hacc_wrap3 (j : Nat) (C : GT Nat) :
    CertAut.Hacc (TwinEQ.toCtx (MixedTwin.lsub j (GT.S ⬝ (GT.S ⬝ GT.S) ⬝ GT.c j) C)) =
      CertAut.Hacc (TwinEQ.toCtx C) := by
  unfold CertAut.Hacc
  rw [MixedTwin.mval_toCtx, MixedTwin.mval_toCtx, MixedTwin.mvf_sub]
  have e : (fun i => if i = j then MixedTwin.mvf (fun _ => 1) (GT.S ⬝ (GT.S ⬝ GT.S) ⬝ GT.c j) else 1 : Nat → Nat) =
      fun _ => 1 := by
    funext i
    by_cases h : i = j
    · rw [if_pos h]; exact d_SSS1
    · rw [if_neg h]
  rw [e]

-- ## the hole pair of `S (S S) □`

theorem ssc_reduct : ∀ {q t : GT Nat}, C45.GT.Steps (GT.S ⬝ GT.S ⬝ GT.c 1 ⬝ q) t →
    (∃ q', C45.GT.Steps q q' ∧ t = GT.S ⬝ GT.S ⬝ GT.c 1 ⬝ q') ∨
      ∃ q₁ r, C45.GT.Steps q q₁ ∧ t = GT.S ⬝ q₁ ⬝ r := by
  intro q t h
  generalize e : GT.S ⬝ GT.S ⬝ GT.c 1 ⬝ q = u at h
  induction h generalizing q with
  | refl => subst e; exact Or.inl ⟨q, .refl _, rfl⟩
  | tail st rest ih =>
    subst e
    cases st with
    | S_red =>
      obtain ⟨p', q', hp, -, rfl⟩ := TwinEQ.steps_Spq rest rfl
      exact Or.inr ⟨p', q', hp, rfl⟩
    | appL st' => exact absurd st' (TwinKappa.Free.nf_SAB TwinKappa.Free.nf_S (TwinKappa.Free.nf_c 1) _)
    | appR st' =>
      rcases ih rfl with ⟨q', hq, rfl⟩ | ⟨q₁, r, hq, rfl⟩
      · exact Or.inl ⟨q', .tail st' hq, rfl⟩
      · exact Or.inr ⟨q₁, r, .tail st' hq, rfl⟩

theorem sss_reduct {b t : GT Nat} (hb : TwinKappa.Free.Normal b)
    (h : C45.GT.Steps (GT.S ⬝ (GT.S ⬝ GT.S) ⬝ b ⬝ GT.c 1) t) :
    t = GT.S ⬝ (GT.S ⬝ GT.S) ⬝ b ⬝ GT.c 1 ∨ (∃ q, C45.GT.Steps (b ⬝ GT.c 1) q ∧ t = GT.S ⬝ GT.S ⬝ GT.c 1 ⬝ q) ∨
      ∃ q₁ r, C45.GT.Steps (b ⬝ GT.c 1) q₁ ∧ t = GT.S ⬝ q₁ ⬝ r := by
  cases h with
  | refl => exact Or.inl rfl
  | tail st rest =>
    cases st with
    | S_red => exact Or.inr (ssc_reduct rest)
    | appL st' => exact absurd st' (TwinKappa.Free.nf_SAB (TwinKappa.Free.nf_SA TwinKappa.Free.nf_S) hb _)
    | appR st' => nomatch st'

/-- **the hole pair of `S (S S) □` is FreeTwin**. -/
theorem sss_core {b b' : Term} (ft : FreeTwin (app (app S (app S S)) b) (app (app S (app S S)) b')) :
    FreeTwin b b' := by
  obtain ⟨x₁, x₂, h₁, h₂, w, s₁, s₂⟩ := ft.tw
  obtain ⟨f₁, y₁, hf₁, hy₁, rfl⟩ := TwinEQ.emb_app h₁
  obtain ⟨f₂, y₂, hf₂, hy₂, rfl⟩ := TwinEQ.emb_app h₂
  have ef₁ : f₁ = GT.S ⬝ (GT.S ⬝ GT.S) := by simp [TwinKappa.emb] at hf₁; exact hf₁.symm
  have ef₂ : f₂ = GT.S ⬝ (GT.S ⬝ GT.S) := by simp [TwinKappa.emb] at hf₂; exact hf₂.symm
  subst ef₁ ef₂
  have nb₁ := TwinEQ.emb_normal hy₁ (SpineHole.normal_appR ft.n₁)
  have nb₂ := TwinEQ.emb_normal hy₂ (SpineHole.normal_appR ft.n₂)
  have hne : b ≠ b' := fun e => ft.ne (by rw [e])
  refine ⟨SpineHole.normal_appR ft.n₁, SpineHole.normal_appR ft.n₂, hne, y₁, y₂, hy₁, hy₂, ?_⟩
  rcases sss_reduct nb₁ s₁ with e₁ | ⟨q₁, hq₁, e₁⟩ | ⟨q₁, r₁, hq₁, e₁⟩ <;>
    rcases sss_reduct nb₂ s₂ with e₂ | ⟨q₂, hq₂, e₂⟩ | ⟨q₂, r₂, hq₂, e₂⟩
  · have e := e₁.symm.trans e₂
    simp only [C45.GT.app.injEq, true_and, and_true] at e
    subst e
    exact absurd (TwinEQ.emb_inj hy₁ hy₂) hne
  all_goals first
    | (have e := e₁.symm.trans e₂; simp at e; done)
    | (have e := e₁.symm.trans e₂
       simp only [C45.GT.app.injEq, true_and] at e
       first
         | (subst e; exact ⟨q₁, hq₁, hq₂⟩)
         | (obtain ⟨e, -⟩ := e; subst e; exact ⟨q₁, hq₁, hq₂⟩))

/-- **`sss_split`**: `(S (S S) b, S (S S) b′)` is FreeTwin iff `(b, b′)` is. -/
theorem sss_split {b b' : Term} :
    FreeTwin (app (app S (app S S)) b) (app (app S (app S S)) b') ↔ FreeTwin b b' :=
  ⟨sss_core, MixedTwinBare.sss_lift⟩

-- ## peeling both wraps in C120mixedAll

theorem fillH_wrap3 (τ : Nat → Term) (j : Nat) (b : Term) (hj : τ j = app (app S (app S S)) b) :
    ∀ C : GT Nat, fillH (TwinElim.upd τ j b) (MixedTwin.lsub j (GT.S ⬝ (GT.S ⬝ GT.S) ⬝ GT.c j) C) = fillH τ C
  | .S => rfl
  | .c i => by
    by_cases h : i = j
    · subst h
      show fillH (TwinElim.upd τ i b) (if i = i then GT.S ⬝ (GT.S ⬝ GT.S) ⬝ GT.c i else GT.c i) = τ i
      rw [if_pos rfl, hj]
      show app (app S (app S S)) (TwinElim.upd τ i b i) = _
      rw [TwinElim.upd_self]
    · show fillH (TwinElim.upd τ j b) (if i = j then GT.S ⬝ (GT.S ⬝ GT.S) ⬝ GT.c j else GT.c i) = τ i
      rw [if_neg h]
      show (if i = j then b else τ i) = τ i
      rw [if_neg h]
  | .app f x => by
    show app (fillH _ (MixedTwin.lsub j _ f)) (fillH _ (MixedTwin.lsub j _ x)) = app (fillH τ f) (fillH τ x)
    rw [fillH_wrap3 τ j b hj f, fillH_wrap3 τ j b hj x]

theorem occursC_wrap3 (i j : Nat) : ∀ C : GT Nat,
    occursC i (MixedTwin.lsub j (GT.S ⬝ (GT.S ⬝ GT.S) ⬝ GT.c j) C) = occursC i C
  | .S => rfl
  | .c k => by
    by_cases h : k = j
    · subst h
      show occursC i (if k = k then GT.S ⬝ (GT.S ⬝ GT.S) ⬝ GT.c k else GT.c k) = occursC i (GT.c k)
      rw [if_pos rfl]
      simp [occursC]
    · show occursC i (if k = j then GT.S ⬝ (GT.S ⬝ GT.S) ⬝ GT.c j else GT.c k) = occursC i (GT.c k)
      rw [if_neg h]
  | .app f x => by
    show (occursC i (MixedTwin.lsub j _ f) || occursC i (MixedTwin.lsub j _ x)) = (occursC i f || occursC i x)
    rw [occursC_wrap3 i j f, occursC_wrap3 i j x]

theorem wt_wrap3 (τ : Nat → Term) (j : Nat) (b : Term) (hj : τ j = app (app S (app S S)) b) :
    ∀ C : GT Nat, MixedTwinSS.wt (TwinElim.upd τ j b) (MixedTwin.lsub j (GT.S ⬝ (GT.S ⬝ GT.S) ⬝ GT.c j) C) ≤
        MixedTwinSS.wt τ C ∧
      (occursC j C = true →
        MixedTwinSS.wt (TwinElim.upd τ j b) (MixedTwin.lsub j (GT.S ⬝ (GT.S ⬝ GT.S) ⬝ GT.c j) C) <
          MixedTwinSS.wt τ C)
  | .S => ⟨Nat.le_refl _, fun h => by cases h⟩
  | .c i => by
    by_cases h : i = j
    · subst h
      have e : MixedTwinSS.wt (TwinElim.upd τ i b) (MixedTwin.lsub i (GT.S ⬝ (GT.S ⬝ GT.S) ⬝ GT.c i) (GT.c i)) =
          MixedTwinSS.tmsz b := by
        show MixedTwinSS.wt (TwinElim.upd τ i b) (if i = i then GT.S ⬝ (GT.S ⬝ GT.S) ⬝ GT.c i else GT.c i) = _
        rw [if_pos rfl]
        show 0 + (0 + 0) + MixedTwinSS.tmsz (TwinElim.upd τ i b i) = _
        rw [TwinElim.upd_self]; omega
      have e' : MixedTwinSS.wt τ (GT.c i) = MixedTwinSS.tmsz b + 3 := by
        show MixedTwinSS.tmsz (τ i) = _
        rw [hj]; show 1 + (1 + 1) + MixedTwinSS.tmsz b = _; omega
      rw [e, e']; exact ⟨by omega, fun _ => by omega⟩
    · have e : MixedTwinSS.wt (TwinElim.upd τ j b) (MixedTwin.lsub j (GT.S ⬝ (GT.S ⬝ GT.S) ⬝ GT.c j) (GT.c i)) =
          MixedTwinSS.wt τ (GT.c i) := by
        show MixedTwinSS.wt (TwinElim.upd τ j b) (if i = j then GT.S ⬝ (GT.S ⬝ GT.S) ⬝ GT.c j else GT.c i) = _
        rw [if_neg h]
        show MixedTwinSS.tmsz (if i = j then b else τ i) = MixedTwinSS.tmsz (τ i)
        rw [if_neg h]
      rw [e]
      refine ⟨Nat.le_refl _, fun hc => ?_⟩
      exact absurd (of_decide_eq_true hc) h
  | .app f x => by
    obtain ⟨lf, sf⟩ := wt_wrap3 τ j b hj f
    obtain ⟨lx, sx⟩ := wt_wrap3 τ j b hj x
    refine ⟨Nat.add_le_add lf lx, fun hc => ?_⟩
    show MixedTwinSS.wt _ (MixedTwin.lsub j _ f) + MixedTwinSS.wt _ (MixedTwin.lsub j _ x) <
      MixedTwinSS.wt τ f + MixedTwinSS.wt τ x
    simp only [occursC, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · have := sf hc; omega
    · have := sx hc; omega

/-- a Boolean `S (S S) _` test. -/
def sssb (t : Term) : Bool :=
  match t with
  | .app (.app .S (.app .S .S)) _ => true
  | _ => false

theorem isSSS_of_sssb {t : Term} (h : sssb t = true) : IsSSS t := by
  unfold sssb at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

theorem sssb_of_isSSS {t : Term} (h : IsSSS t) : sssb t = true := by obtain ⟨b, rfl⟩ := h; rfl

/-- the first occurring label with both sides `S (S S) _`. -/
def findSSS (τ τ' : Nat → Term) : GT Nat → Option Nat
  | .S => none
  | .c i => if sssb (τ i) && sssb (τ' i) then some i else none
  | .app f x => match findSSS τ τ' f with
    | some j => some j
    | none => findSSS τ τ' x

theorem findSSS_some (τ τ' : Nat → Term) : ∀ (C : GT Nat) (j : Nat), findSSS τ τ' C = some j →
    occursC j C = true ∧ IsSSS (τ j) ∧ IsSSS (τ' j)
  | .S, _, h => by cases h
  | .c i, j, h => by
    simp only [findSSS] at h
    split at h
    · rename_i hb
      cases h
      simp only [Bool.and_eq_true] at hb
      exact ⟨decide_eq_true rfl, isSSS_of_sssb hb.1, isSSS_of_sssb hb.2⟩
    · cases h
  | .app f x, j, h => by
    simp only [findSSS] at h
    split at h
    · rename_i j' hf
      cases h
      obtain ⟨o, a, b⟩ := findSSS_some τ τ' f _ hf
      exact ⟨by simp [occursC, o], a, b⟩
    · obtain ⟨o, a, b⟩ := findSSS_some τ τ' x j h
      exact ⟨by simp [occursC, o], a, b⟩

theorem findSSS_none (τ τ' : Nat → Term) : ∀ C : GT Nat, findSSS τ τ' C = none →
    ∀ i, occursC i C = true → ¬ (IsSSS (τ i) ∧ IsSSS (τ' i))
  | .S, _, _, h => by cases h
  | .c k, h, i, hi => by
    have hk : k = i := of_decide_eq_true hi
    subst hk
    simp only [findSSS] at h
    split at h
    · cases h
    · rename_i hb
      intro ⟨a, b⟩
      exact hb (by rw [sssb_of_isSSS a, sssb_of_isSSS b]; rfl)
  | .app f x, h, i, hi => by
    simp only [findSSS] at h
    split at h
    · cases h
    · rename_i hf
      simp only [occursC, Bool.or_eq_true] at hi
      rcases hi with hi | hi
      · exact findSSS_none τ τ' f hf i hi
      · exact findSSS_none τ τ' x h i hi

/-- every occurring label: FreeTwin, not both `S S _`, not both `S (S S) _`. -/
def Labs3 (τ τ' : Nat → Term) (C : GT Nat) : Prop :=
  ∀ i, occursC i C = true → FreeTwin (τ i) (τ' i) ∧ ¬ (IsSS (τ i) ∧ IsSS (τ' i)) ∧ ¬ (IsSSS (τ i) ∧ IsSSS (τ' i))

/-- **C120, mixed part, both wraps peeled** [the statement; open]. -/
def C120mixed3 : Prop :=
  ∀ (C : GT Nat) (τ τ' : Nat → Term), Labs3 τ τ' C → CertAut.Hacc (TwinEQ.toCtx C) = false →
    ¬ Joinable (fillH τ C) (fillH τ' C)

theorem all3_aux (h : C120mixed3) : ∀ (n : Nat) (C : GT Nat) (τ τ' : Nat → Term), MixedTwinSS.wt τ C < n →
    MixedTwinSS.LabsAll τ τ' C → CertAut.Hacc (TwinEQ.toCtx C) = false → ¬ Joinable (fillH τ C) (fillH τ' C) := by
  intro n
  induction n with
  | zero => intro _ _ _ hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro C τ τ' hn hL hrej
    cases hf : MixedTwinSS.findSS τ τ' C with
    | some j =>
      obtain ⟨hocc, ⟨b, hb⟩, ⟨b', hb'⟩⟩ := MixedTwinSS.findSS_some τ τ' C j hf
      have ftj := hL j hocc
      rw [hb, hb'] at ftj
      have ftb := MixedTwinSS.ss_core ftj
      have hlt := (MixedTwinSS.wt_wrap τ j b hb C).2 hocc
      have hL' : MixedTwinSS.LabsAll (TwinElim.upd τ j b) (TwinElim.upd τ' j b')
          (MixedTwin.lsub j (GT.S ⬝ GT.S ⬝ GT.c j) C) := by
        intro i hi
        rw [MixedTwinSS.occursC_wrap] at hi
        by_cases hij : i = j
        · subst hij
          rw [TwinElim.upd_self, TwinElim.upd_self]; exact ftb
        · show FreeTwin (if i = j then b else τ i) (if i = j then b' else τ' i)
          rw [if_neg hij, if_neg hij]; exact hL i hi
      have := ih _ _ _ (by omega) hL' (by rw [MixedTwinSS.hacc_wrap]; exact hrej)
      rwa [MixedTwinSS.fillH_wrap τ j b hb, MixedTwinSS.fillH_wrap τ' j b' hb'] at this
    | none =>
      cases hf3 : findSSS τ τ' C with
      | none =>
        exact h C τ τ' (fun i hi => ⟨hL i hi, MixedTwinSS.findSS_none τ τ' C hf i hi,
          findSSS_none τ τ' C hf3 i hi⟩) hrej
      | some j =>
        obtain ⟨hocc, ⟨b, hb⟩, ⟨b', hb'⟩⟩ := findSSS_some τ τ' C j hf3
        have ftj := hL j hocc
        rw [hb, hb'] at ftj
        have ftb := sss_core ftj
        have hlt := (wt_wrap3 τ j b hb C).2 hocc
        have hL' : MixedTwinSS.LabsAll (TwinElim.upd τ j b) (TwinElim.upd τ' j b')
            (MixedTwin.lsub j (GT.S ⬝ (GT.S ⬝ GT.S) ⬝ GT.c j) C) := by
          intro i hi
          rw [occursC_wrap3] at hi
          by_cases hij : i = j
          · subst hij
            rw [TwinElim.upd_self, TwinElim.upd_self]; exact ftb
          · show FreeTwin (if i = j then b else τ i) (if i = j then b' else τ' i)
            rw [if_neg hij, if_neg hij]; exact hL i hi
        have := ih _ _ _ (by omega) hL' (by rw [hacc_wrap3]; exact hrej)
        rwa [fillH_wrap3 τ j b hb, fillH_wrap3 τ' j b' hb'] at this

/-- **both wraps peel for free**: `C120mixedAll ↔ C120mixed3`. -/
theorem c120mixedAll_iff3 : MixedTwinSS.C120mixedAll ↔ C120mixed3 :=
  ⟨fun h C τ τ' hL hrej => h C τ τ' (fun i hi => (hL i hi).1) hrej,
   fun h C τ τ' hL hrej => all3_aux h _ C τ τ' (Nat.lt_succ_self _) hL hrej⟩

theorem c120mixed3_iff_same : C120mixed3 ↔ MixedTwin.C120same ∧ MixedTwin.C129K :=
  c120mixedAll_iff3.symm.trans MixedTwinSS.c120mixedAll_iff_same

theorem c120mixed3_iff_bare : C120mixed3 ↔ MixedTwin.C120same ∧ MixedTwinBare.C129Kbare :=
  c120mixedAll_iff3.symm.trans MixedTwinBare.c120mixedAll_iff_bare

-- ## non-vacuity of C120mixed3's hypotheses and of the `S (S S) _` branch

/-- C120mixed3's hypotheses are inhabited: `Labs3` and H-rejection on `MixedTwin.Cw` (Q1 at `y₀`, P1 at `y₁`). -/
theorem labs3_hyps :
    Labs3 (MixedTwin.fm MixedTwin.q1a twin₁) (MixedTwin.fm MixedTwin.q1b twin₂) MixedTwin.Cw ∧
    CertAut.Hacc (TwinEQ.toCtx MixedTwin.Cw) = false := by
  refine ⟨fun i hi => ?_, MixedTwin.Cw_rej⟩
  rcases MixedTwinSS.occ_Cw hi with rfl | rfl
  · refine ⟨MixedTwin.q1_ft, fun h => MixedTwin.notSS_Θ₁ JoinRhSuf.r109X₀ S h.1, fun ⟨⟨b, hb⟩, _⟩ => ?_⟩
    simp [MixedTwin.fm, MixedTwin.q1a, TwinSchemas.Θ₁] at hb
  · refine ⟨MixedTwin.p1_ft, fun ⟨⟨b, hb⟩, _⟩ => ?_, fun ⟨⟨b, hb⟩, _⟩ => ?_⟩
    · simp [MixedTwin.fm, twin₁] at hb
    · simp [MixedTwin.fm, twin₁] at hb

/-- the `S (S S) _` branch of `all3_aux` is live: with `S (S S) Q1` at `y₀` and P1 at `y₁` on `Cw`, `LabsAll` and
`MixedTwin.Labs` hold, `Labs3` fails, and `findSSS` fires at label 0. -/
theorem sss_branch :
    MixedTwinSS.LabsAll (MixedTwin.fm (app (app S (app S S)) MixedTwin.q1a) twin₁)
      (MixedTwin.fm (app (app S (app S S)) MixedTwin.q1b) twin₂) MixedTwin.Cw ∧
    MixedTwin.Labs (MixedTwin.fm (app (app S (app S S)) MixedTwin.q1a) twin₁)
      (MixedTwin.fm (app (app S (app S S)) MixedTwin.q1b) twin₂) MixedTwin.Cw ∧
    ¬ Labs3 (MixedTwin.fm (app (app S (app S S)) MixedTwin.q1a) twin₁)
      (MixedTwin.fm (app (app S (app S S)) MixedTwin.q1b) twin₂) MixedTwin.Cw ∧
    findSSS (MixedTwin.fm (app (app S (app S S)) MixedTwin.q1a) twin₁)
      (MixedTwin.fm (app (app S (app S S)) MixedTwin.q1b) twin₂) MixedTwin.Cw = some 0 := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun h => (h 0 (by decide)).2.2 ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, by decide⟩
  · rcases MixedTwinSS.occ_Cw hi with rfl | rfl
    · exact MixedTwinBare.sss_lift MixedTwin.q1_ft
    · exact MixedTwin.p1_ft
  · rcases MixedTwinSS.occ_Cw hi with rfl | rfl
    · exact ⟨MixedTwinBare.sss_lift MixedTwin.q1_ft, fun ⟨⟨b, hb⟩, _⟩ => by simp [MixedTwin.fm] at hb⟩
    · exact ⟨MixedTwin.p1_ft, fun ⟨⟨b, hb⟩, _⟩ => by simp [MixedTwin.fm, twin₁] at hb⟩

/-- mixed nesting `S S (S (S S) Q1)`: the SS peel fires first (the SSS peel then applies to the peeled label). -/
theorem nested_findSS : MixedTwinSS.findSS (fun _ => app (app S S) (app (app S (app S S)) MixedTwin.q1a))
    (fun _ => app (app S S) (app (app S (app S S)) MixedTwin.q1b)) (GT.c 0) = some 0 := by decide

/-- the `S S _` and `S (S S) _` shapes are disjoint, so `findSS` and `findSSS` never compete. -/
theorem ss_sss_disj (t : Term) : ¬ (IsSS t ∧ IsSSS t) := by
  rintro ⟨⟨b, rfl⟩, ⟨b', h⟩⟩; simp at h

-- ## general wrap lifts

/-- **left lift**: `FreeTwin b b′ → FreeTwin (S a b) (S a b′)` for normal embeddable `a`. -/
theorem lift_left {a b b' : Term} {y : GT Nat} (ha : TwinKappa.emb a = some y) (na : NormalForm a)
    (ft : FreeTwin b b') : FreeTwin (app (app S a) b) (app (app S a) b') := by
  obtain ⟨x₁, x₂, h₁, h₂, w, s₁, s₂⟩ := ft.tw
  refine ⟨TwinFamilies.nf_SAB na ft.n₁, TwinFamilies.nf_SAB na ft.n₂, fun e => ft.ne (Term.app.inj e).2,
    GT.S ⬝ y ⬝ x₁, GT.S ⬝ y ⬝ x₂, ?_, ?_, y ⬝ GT.c 1 ⬝ w, ?_, ?_⟩
  · simp [TwinKappa.emb, ha, h₁]
  · simp [TwinKappa.emb, ha, h₂]
  · exact .tail (.S_red _ _ _) (C45.GT.Steps.congR s₁)
  · exact .tail (.S_red _ _ _) (C45.GT.Steps.congR s₂)

/-- **right lift**: `FreeTwin b b′ → FreeTwin (S b a) (S b′ a)` for normal embeddable `a`. -/
theorem lift_right {a b b' : Term} {y : GT Nat} (ha : TwinKappa.emb a = some y) (na : NormalForm a)
    (ft : FreeTwin b b') : FreeTwin (app (app S b) a) (app (app S b') a) := by
  obtain ⟨x₁, x₂, h₁, h₂, w, s₁, s₂⟩ := ft.tw
  refine ⟨TwinFamilies.nf_SAB ft.n₁ na, TwinFamilies.nf_SAB ft.n₂ na,
    fun e => ft.ne (Term.app.inj (Term.app.inj e).1).2,
    GT.S ⬝ x₁ ⬝ y, GT.S ⬝ x₂ ⬝ y, ?_, ?_, w ⬝ (y ⬝ GT.c 1), ?_, ?_⟩
  · simp [TwinKappa.emb, ha, h₁]
  · simp [TwinKappa.emb, ha, h₂]
  · exact .tail (.S_red _ _ _) (C45.GT.Steps.congL s₁)
  · exact .tail (.S_red _ _ _) (C45.GT.Steps.congL s₂)

-- ## M-values of the towers `S^k (S S)` and of their wraps

/-- 7 is a fixed point of `M.d 0`. -/
theorem tower_fix7 : CertAut.M.d 0 7 = 7 := by decide

theorem tower_wrap7 : CertAut.M.d (CertAut.M.d 0 7) 1 = 1 := by decide

theorem tower_iter7 : ∀ n, Nat.iterate (CertAut.M.d 0) n 7 = 7
  | 0 => rfl
  | n + 1 => by
    show Nat.iterate (CertAut.M.d 0) n (CertAut.M.d 0 7) = 7
    rw [tower_fix7]; exact tower_iter7 n

/-- the tower `S^(n+2) (S S)` has M-value 7 for every `n`. -/
theorem tower_m7 (n : Nat) : Nat.iterate (CertAut.M.d 0) (n + 2) (CertAut.M.d 0 0) = 7 := by
  have e : CertAut.M.d 0 (CertAut.M.d 0 (CertAut.M.d 0 0)) = 7 := by decide
  show Nat.iterate (CertAut.M.d 0) n (CertAut.M.d 0 (CertAut.M.d 0 (CertAut.M.d 0 0))) = 7
  rw [e]; exact tower_iter7 n

/-- **the wrap `S (S^k (S S)) □` has M-value 1 (H-neutral, like a hole) for every `k`.** -/
theorem tower_wrapM : ∀ k, CertAut.M.d (CertAut.M.d 0 (Nat.iterate (CertAut.M.d 0) k (CertAut.M.d 0 0))) 1 = 1
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by rw [tower_m7]; exact tower_wrap7

-- ## the reviewer's state-10 pair is peeled

/-- the state-10 pair `(S (S S) Q1₁, S (S S) Q1₂)` has the `S (S S) _` shape on both sides and its hole pair
(Q1₁, Q1₂) is FreeTwin and `Labs3`-clean. The FreeTwin component is derived through `sss_core` from
`MixedTwinBare.bad10_ft` (a demonstration of the core direction; `MixedTwin.q1_ft` gives it directly). -/
theorem bad10_peel : IsSSS (app (app S (app S S)) MixedTwin.q1a) ∧ IsSSS (app (app S (app S S)) MixedTwin.q1b) ∧
    FreeTwin MixedTwin.q1a MixedTwin.q1b ∧ ¬ (IsSS MixedTwin.q1a ∧ IsSS MixedTwin.q1b) ∧
    ¬ (IsSSS MixedTwin.q1a ∧ IsSSS MixedTwin.q1b) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, sss_core MixedTwinBare.bad10_ft, fun h => MixedTwin.notSS_Θ₁ JoinRhSuf.r109X₀ S h.1,
   fun ⟨⟨b, hb⟩, _⟩ => by simp [MixedTwin.q1a, TwinSchemas.Θ₁] at hb⟩

/-- the peeled pair sits in state 24 ∈ Σ_good (via `MixedTwin.st_q1`). -/
theorem bad10_peel_st : HnfAut.st MixedTwin.q1a = 24 ∧ HnfAut.st MixedTwin.q1b = 24 ∧ 24 ∈ TwinElim.goodStates :=
  ⟨MixedTwin.st_q1.1, MixedTwin.st_q1.2.1, by decide⟩

-- ## a residual non-tower bad state: 31

/-- `S (S S Q1₁) S`: the right wrap `S □ S` around the SS-lift of Q1₁. -/
def p31a : Term :=
  app (app S (app (app S S) MixedTwin.q1a)) S

/-- `S (S S Q1₂) S`. -/
def p31b : Term :=
  app (app S (app (app S S) MixedTwin.q1b)) S

theorem st31_ft : FreeTwin p31a p31b :=
  lift_right (a := S) rfl TwinFamilies.nf_S (MixedTwinSS.ss_lift MixedTwin.q1_ft)

/-- both sides in BEKW state 31, which is not good and is not the state 34. -/
theorem st31_st : HnfAut.st p31a = 31 ∧ HnfAut.st p31b = 31 ∧ 31 ∉ TwinElim.goodStates ∧ 31 ≠ 34 := by decide

/-- the pair is `Labs3`-admissible (neither `S S _` nor `S (S S) _` on both sides), so neither peel removes it. -/
theorem st31_labs3 : Labs3 (fun _ => p31a) (fun _ => p31b) (GT.c 0) := by
  intro _ _
  refine ⟨st31_ft, fun ⟨⟨b, hb⟩, _⟩ => ?_, fun ⟨⟨b, hb⟩, _⟩ => ?_⟩
  · simp [p31a] at hb
  · simp [p31a] at hb

end MixedTwinPeel
