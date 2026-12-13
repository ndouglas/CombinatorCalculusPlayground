--! # Stage 513: the bad-state ports of R59 — the tower st-chain, Lemma U, Lemma H, and the mixed-tower height bound
-- R59 (`docs/rta97-r59-recon-2026-12-13.md` §1.1–§1.4) on paper; here in the kernel.
--
-- * **Tower table facts** (`st_tow`, `row5_const`, `st_S_tow_ge5`): `U₀ = S`, `U_{m+1} = S U_m`; `st U_m = min(m, 5)`
--   and row 5 of `HnfAut.tab` is constantly 10, so `st (S U_m b) = 10` for `m ≥ 5` and every `b`.
-- * **The st-chain** (`chain`, `chain_sep`): `(P, Q) ↦ (Q, d(P, Q))` from `(s, d(β, s))`; after 7 steps it is `(34, 34)`
--   for every `β, s` (`chain_plateau`), and two chains of different lengths `m ≠ n` that agree at all 35 start states
--   have `m, n ≥ 5` (`sepCheck_*`, by `decide +kernel`).
-- * **Lemma T** over `C45.GT` (`towerT_a`, `towerT_b`): `S U_m b x ⟶* S p_m q_m` by head steps, and every reduct of
--   `S U_m b x` (`U_m`, `b`, `x` normal) is itself or `U_{m−k} p′ q′` with `p_k ⟶* p′`, `q_k ⟶* q′`.
-- * **Lemma U** (`lemmaU`, `FreeTwin.not_S_tow`): `S u` and `S U_m b` (`u`, `b` normal, any `m`) have no common reduct
--   after one free atom.
-- * **Lemma H** (`lemmaH_tow`, `lemmaH_SSS`, `R56reducible_tow`, `R56reducible_SSS`): a pair `S a b₁`, `S a b₂` with a
--   common normal form after one free atom, `a = U_m` (`m ≥ 1`) or `a = S S S`, has `(b₁, b₂)` a twin at arity 1 with a
--   common normal form, and is R56-reducible (context `S a □`).
-- * **§1.4(a) in the kernel** (`tower_mixed_ge5`): a `TwinPair` `S U_m b₁`, `S U_n b₂` with `m ≠ n` has `m, n ≥ 5`
--   (at every σ, not only σ = 10).
import CombinatorCalculusPlayground.Universality.TwinEQ

open Term

namespace TwinBad

open HnfAut (st d)
open C45 (GT)

-- ## 1. Table facts: towers and the st-chain

/-- the unary tower `U₀ = S`, `U_{m+1} = S U_m`. -/
def tow : Nat → Term
  | 0 => S
  | m + 1 => app S (tow m)

theorem d0_small : d 0 0 = 1 ∧ d 0 1 = 2 ∧ d 0 2 = 3 ∧ d 0 3 = 4 ∧ d 0 4 = 5 ∧ d 0 5 = 5 := by decide

/-- **`st U_m = min(m, 5)`** [kernel]. -/
theorem st_tow : ∀ m, st (tow m) = min m 5
  | 0 => rfl
  | m + 1 => by
    show d 0 (st (tow m)) = min (m + 1) 5
    rw [st_tow m]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := d0_small
    match m with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | k + 5 =>
      have e₁ : min (k + 5) 5 = 5 := Nat.min_eq_right (by omega)
      have e₂ : min (k + 5 + 1) 5 = 5 := Nat.min_eq_right (by omega)
      rw [e₁, e₂]; exact h5

/-- row 5 of the BEKW table is constantly 10. -/
def row5Check : Bool := HnfAut.allBelow 35 fun s => d 5 s == 10

theorem row5Check_ok : row5Check = true := by decide

/-- **Row 5 is constantly 10** [kernel]. -/
theorem row5_const {s : Nat} (hs : s < 35) : d 5 s = 10 :=
  eq_of_beq (HnfAut.allBelow_spec row5Check_ok hs)

/-- **`st (S U_m b) = 10` for `m ≥ 5`**, every `b` [kernel]. -/
theorem st_S_tow_ge5 {m : Nat} (hm : 5 ≤ m) (b : Term) : st (app (app S (tow m)) b) = 10 := by
  show d (d 0 (st (tow m))) (st b) = 10
  rw [st_tow, Nat.min_eq_right hm, d0_small.2.2.2.2.2]
  exact row5_const (HnfAut.st_lt b)

/-- one step of the st-chain. -/
def cstep (pq : Nat × Nat) : Nat × Nat := (pq.2, d pq.1 pq.2)

/-- the st-chain of `S U_m b x` with `st b = β`, `st x = s` (R59 §1.4(a)): the states of `(p_m, q_m)`. -/
def chain (β s : Nat) : Nat → Nat × Nat
  | 0 => (s, d β s)
  | m + 1 => cstep (chain β s m)

/-- after 7 steps every chain is `(34, 34)`. -/
def plateauCheck : Bool := HnfAut.allBelow 35 fun b => HnfAut.allBelow 35 fun s => chain b s 7 == (34, 34)

theorem plateauCheck_ok : plateauCheck = true := by decide +kernel

/-- **The chain plateaus** at `(34, 34)` from length 7 on [kernel]. -/
theorem chain_plateau {b s : Nat} (hb : b < 35) (hs : s < 35) : ∀ n, 7 ≤ n → chain b s n = (34, 34) := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 7 with hk | hk
    · have e : k = 6 := by omega
      subst e
      exact eq_of_beq (HnfAut.allBelow_spec (HnfAut.allBelow_spec plateauCheck_ok hb) hs)
    · show cstep (chain b s k) = (34, 34)
      rw [ih hk]; rfl

/-- a chain of length `m ≤ 4` differs, at some start state, from every chain of another length `n ≤ 7`. -/
def sepCheck (m : Nat) : Bool :=
  HnfAut.allBelow 35 fun b₁ => HnfAut.allBelow 8 fun n => n == m || HnfAut.allBelow 35 fun b₂ =>
    (List.range 35).any fun s => chain b₁ s m != chain b₂ s n

theorem sepCheck_0 : sepCheck 0 = true := by decide +kernel
theorem sepCheck_1 : sepCheck 1 = true := by decide +kernel
theorem sepCheck_2 : sepCheck 2 = true := by decide +kernel
theorem sepCheck_3 : sepCheck 3 = true := by decide +kernel
theorem sepCheck_4 : sepCheck 4 = true := by decide +kernel

theorem sepCheck_le4 {m : Nat} (hm : m ≤ 4) : sepCheck m = true := by
  match m, hm with
  | 0, _ => exact sepCheck_0
  | 1, _ => exact sepCheck_1
  | 2, _ => exact sepCheck_2
  | 3, _ => exact sepCheck_3
  | 4, _ => exact sepCheck_4

theorem chain_sep_aux {m n b₁ b₂ : Nat} (hm : m ≤ 4) (hmn : m ≠ n) (hb₁ : b₁ < 35) (hb₂ : b₂ < 35)
    (h : ∀ s, s < 35 → chain b₁ s m = chain b₂ s n) : False := by
  -- replace `n` by `n' = min n 7` (same chain values)
  have key : ∀ n', n' < 8 → n' ≠ m → (∀ s, s < 35 → chain b₁ s m = chain b₂ s n') → False := by
    intro n' hn' hne h'
    have c := HnfAut.allBelow_spec (HnfAut.allBelow_spec (sepCheck_le4 hm) hb₁) hn'
    simp only [Bool.or_eq_true, beq_iff_eq] at c
    rcases c with c | c
    · exact hne c
    · have c' := HnfAut.allBelow_spec c hb₂
      rw [List.any_eq_true] at c'
      obtain ⟨s, hs, hne'⟩ := c'
      rw [h' s (List.mem_range.mp hs)] at hne'
      simp at hne'
  rcases Nat.lt_or_ge n 8 with hn | hn
  · exact key n hn (Ne.symm hmn) h
  · refine key 7 (by omega) (by omega) fun s hs => ?_
    rw [h s hs, chain_plateau hb₂ hs n (by omega), chain_plateau hb₂ hs 7 (by omega)]

/-- **The chain comparison** [kernel] (R59 §1.4(a)): chains of different lengths that agree at all 35 start states
both have length `≥ 5`. -/
theorem chain_sep {m n b₁ b₂ : Nat} (hmn : m ≠ n) (hb₁ : b₁ < 35) (hb₂ : b₂ < 35)
    (h : ∀ s, s < 35 → chain b₁ s m = chain b₂ s n) : 5 ≤ m ∧ 5 ≤ n := by
  refine ⟨Nat.le_of_not_lt fun hm => chain_sep_aux (by omega) hmn hb₁ hb₂ h,
    Nat.le_of_not_lt fun hn => chain_sep_aux (by omega) (Ne.symm hmn) hb₂ hb₁ fun s hs => (h s hs).symm⟩

-- ## 2. Lemma T over `C45.GT`

namespace Free

open C45.GT (S c)
open TwinKappa.Free (Normal Join TwinAt NfTwin1 R56Twin R56Rel R56Reducible hd arg1)

local infixl:100 " ⬝ " => C45.GT.app

variable {α : Type}

/-- the unary tower `U₀ = S`, `U_{m+1} = S U_m` over `C45.GT`. -/
def U : Nat → GT α
  | 0 => S
  | m + 1 => S ⬝ U m

theorem U_normal : ∀ m, Normal (U m : GT α)
  | 0 => TwinKappa.Free.nf_S
  | m + 1 => TwinKappa.Free.nf_SA (U_normal m)

/-- the pairs `(p_k, q_k)` of Lemma T: `(p₀, q₀) = (x, b x)`, `(p_{k+1}, q_{k+1}) = (q_k, p_k q_k)`. -/
def pq (x b : GT α) : Nat → GT α × GT α
  | 0 => (x, b ⬝ x)
  | k + 1 => ((pq x b k).2, (pq x b k).1 ⬝ (pq x b k).2)

/-- the head chain from `U_j p_k q_k`. -/
theorem tower_chain (x b : GT α) : ∀ j k, GT.Steps (U j ⬝ (pq x b k).1 ⬝ (pq x b k).2)
    (S ⬝ (pq x b (k + j)).1 ⬝ (pq x b (k + j)).2)
  | 0, k => .refl _
  | j + 1, k => by
    refine .tail (GT.Step.S_red _ _ _) ?_
    have h := tower_chain x b j (k + 1)
    rwa [Nat.add_right_comm k 1 j] at h

/-- **Lemma T(a)** [kernel]: `S U_m b x ⟶* S p_m q_m` (head steps; any `x`, `b`). -/
theorem towerT_a (x b : GT α) (m : Nat) : GT.Steps (S ⬝ U m ⬝ b ⬝ x) (S ⬝ (pq x b m).1 ⬝ (pq x b m).2) := by
  refine .tail (GT.Step.S_red _ _ _) ?_
  have h := tower_chain x b m 0
  rwa [Nat.zero_add] at h

/-- `q_k` is an application. -/
theorem pq_snd_app (x b : GT α) : ∀ k, ∃ f y, (pq x b k).2 = f ⬝ y
  | 0 => ⟨_, _, rfl⟩
  | _ + 1 => ⟨_, _, rfl⟩

/-- **Lemma T(c)**, the part used: `p_{2l}` is `x`-headed, with first argument `b x` when `l ≥ 1`. -/
theorem pq_even (a : α) (b : GT α) :
    ∀ l, hd (pq (c a) b (2 * l)).1 = c a ∧ (1 ≤ l → arg1 (pq (c a) b (2 * l)).1 = some (b ⬝ c a))
  | 0 => ⟨rfl, fun h => absurd h (by decide)⟩
  | l + 1 => by
    obtain ⟨ih₁, ih₂⟩ := pq_even a b l
    have e : (pq (c a) b (2 * (l + 1))).1 = (pq (c a) b (2 * l)).1 ⬝ (pq (c a) b (2 * l)).2 := rfl
    refine ⟨by rw [e]; exact ih₁, fun _ => ?_⟩
    rw [e]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rfl
    · have h₂ := ih₂ hl
      generalize (pq (c a) b (2 * l)).1 = P at h₂ ⊢
      cases P with
      | S => cases h₂
      | c _ => cases h₂
      | app f y => exact h₂

/-- an application only reduces to applications (F4). -/
theorem steps_app_app {t u : GT α} (h : GT.Steps t u) (ht : ∃ f y, t = f ⬝ y) : ∃ f y, u = f ⬝ y := by
  induction h with
  | refl => exact ht
  | tail s _ ih => exact ih (TwinKappa.Free.step_app s)

/-- the reduct shape of Lemma T(b). -/
def TowRed (m : Nat) (x b t : GT α) : Prop :=
  t = S ⬝ U m ⬝ b ⬝ x ∨
    ∃ j k p' q', j + k = m ∧ GT.Steps (pq x b k).1 p' ∧ GT.Steps (pq x b k).2 q' ∧ t = U j ⬝ p' ⬝ q'

theorem towRed_step {m : Nat} {x b : GT α} (hx : Normal x) (hb : Normal b) {t u : GT α} (ht : TowRed m x b t)
    (h : GT.Step t u) : TowRed m x b u := by
  rcases ht with rfl | ⟨j, k, p', q', hjk, hp, hq, rfl⟩
  · cases h with
    | S_red => exact Or.inr ⟨m, 0, _, _, Nat.add_zero m, .refl _, .refl _, rfl⟩
    | appL h =>
      cases h with
      | appL h =>
        cases h with
        | appL h => cases h
        | appR h => exact absurd h (U_normal m _)
      | appR h => exact absurd h (hb _)
    | appR h => exact absurd h (hx _)
  · cases j with
    | zero =>
      cases h with
      | appL h =>
        cases h with
        | appL h => cases h
        | appR h => exact Or.inr ⟨0, k, _, _, hjk, hp.trans (.single h), hq, rfl⟩
      | appR h => exact Or.inr ⟨0, k, _, _, hjk, hp, hq.trans (.single h), rfl⟩
    | succ j =>
      cases h with
      | S_red => exact Or.inr ⟨j, k + 1, _, _, by omega, hq, GT.Steps.congApp hp hq, rfl⟩
      | appL h =>
        cases h with
        | appL h =>
          cases h with
          | appL h => cases h
          | appR h => exact absurd h (U_normal j _)
        | appR h => exact Or.inr ⟨j + 1, k, _, _, hjk, hp.trans (.single h), hq, rfl⟩
      | appR h => exact Or.inr ⟨j + 1, k, _, _, hjk, hp, hq.trans (.single h), rfl⟩

/-- **Lemma T(b)** [kernel]: for `x`, `b` normal, every reduct of `S U_m b x` is itself or `U_{m−k} p′ q′` with
`p_k ⟶* p′`, `q_k ⟶* q′`. -/
theorem towerT_b {m : Nat} {x b t : GT α} (hx : Normal x) (hb : Normal b) (h : GT.Steps (S ⬝ U m ⬝ b ⬝ x) t) :
    TowRed m x b t := by
  generalize e : S ⬝ U m ⬝ b ⬝ x = s at h
  have h₀ : TowRed m x b s := Or.inl e.symm
  clear e
  induction h with
  | refl => exact h₀
  | tail st _ ih => exact ih (towRed_step hx hb h₀ st)

-- ## 3. Lemma U

/-- **Lemma U** [kernel] (R59 §1.2): for normal `u`, `b` and every `m`, `S u` and `S U_m b` have no common reduct after
one free atom (`S u v₁` is normal; the reducts of `S U_m b v₁` are `S` applied to three arguments, or `S p′ q′` with
`q′` a reduct of the application `q_m`). -/
theorem lemmaU {u b : GT Nat} (hu : Normal u) (hb : Normal b) (m : Nat) : ¬ TwinAt 1 (S ⬝ u) (S ⬝ U m ⬝ b) := by
  rintro ⟨w, h₁, h₂⟩
  have e := (TwinKappa.Free.nf_SAB hu (TwinKappa.Free.nf_c 1)).steps_eq h₁
  subst e
  rcases towerT_b (TwinKappa.Free.nf_c 1) hb h₂ with e | ⟨j, k, p', q', hjk, _, hq, e⟩
  · have := (GT.app.inj (GT.app.inj e).1).1
    cases this
  · obtain ⟨e₁, e₂⟩ := GT.app.inj e
    obtain ⟨e₃, -⟩ := GT.app.inj e₁
    cases j with
    | succ j => cases e₃
    | zero =>
      subst e₂
      obtain ⟨f, y, he⟩ := steps_app_app hq (pq_snd_app _ _ k)
      cases he

-- ## 4. Lemma H

/-- the argument of a normal application is normal. -/
theorem normal_argR {f y : GT α} (h : Normal (f ⬝ y)) : Normal y := fun _ s => h _ (.appR s)

/-- the function of a normal application is normal. -/
theorem normal_argL {f y : GT α} (h : Normal (f ⬝ y)) : Normal f := fun _ s => h _ (.appL s)

/-- the first argument of a normal atom-headed spine is normal. -/
theorem normal_arg1 : ∀ {t p : GT α}, Normal t → arg1 t = some p → Normal p
  | .S, _, _, h => by cases h
  | .c _, _, _, h => by cases h
  | .app (.c _) _, _, hn, h => by cases h; exact normal_argR hn
  | .app (.S) _, _, _, h => by simp [arg1] at h
  | .app (.app f y) z, _, hn, h => normal_arg1 (normal_argL hn) h

/-- if `t ⟶* w` with `w` normal and `t ⟶* t'`, then `t' ⟶* w` (F1). -/
theorem steps_to_nf {t t' w : GT α} (hw : Normal w) (h : GT.Steps t w) (h' : GT.Steps t t') : GT.Steps t' w := by
  obtain ⟨z, h₁, h₂⟩ := GT.Steps.confluence h h'
  rwa [← hw.steps_eq h₁] at h₂

/-- **The x-headed core of Lemma H**: two `v₁`-headed reducts `sᵢ` of the sides, with first arguments `bᵢ v₁`, of a
common normal form `w` ⇒ `(b₁, b₂)` have a common normal form after one free atom. -/
theorem nfTwin1_of_heads {s₁ s₂ W b₁ b₂ : GT Nat} (hW : Normal W) (h₁ : GT.Steps s₁ W) (h₂ : GT.Steps s₂ W)
    (hd₁ : hd s₁ = c 1) (hd₂ : hd s₂ = c 1) (a₁ : arg1 s₁ = some (b₁ ⬝ c 1)) (a₂ : arg1 s₂ = some (b₂ ⬝ c 1)) :
    NfTwin1 b₁ b₂ := by
  obtain ⟨N₁, e₁, s₁'⟩ := TwinKappa.Free.steps_arg1 h₁ hd₁ _ a₁
  obtain ⟨N₂, e₂, s₂'⟩ := TwinKappa.Free.steps_arg1 h₂ hd₂ _ a₂
  rw [e₁, Option.some.injEq] at e₂
  subst e₂
  exact ⟨N₁, normal_arg1 hW e₁, s₁', s₂'⟩

/-- `S a` with `a` a tower is an `S`-only context. -/
theorem R56Rel_U : ∀ m, R56Rel false (U m) (U m)
  | 0 => .leafS
  | m + 1 => .app .leafS (R56Rel_U m)

/-- reducibility through the context `S a □` for an `S`-only `a`. -/
theorem R56reducible_of_b {a b₁ b₂ : GT Nat} (ha : R56Rel false a a) (n₁ : Normal (S ⬝ a ⬝ b₁))
    (n₂ : Normal (S ⬝ a ⬝ b₂)) (hne : S ⬝ a ⬝ b₁ ≠ S ⬝ a ⬝ b₂) (tw : NfTwin1 b₁ b₂) :
    R56Twin b₁ b₂ ∧ R56Reducible (S ⬝ a ⬝ b₁) (S ⬝ a ⬝ b₂) := by
  have hb : b₁ ≠ b₂ := fun e => hne (e ▸ rfl)
  obtain ⟨w, hw, s₁, s₂⟩ := tw
  have tw' : R56Twin b₁ b₂ := ⟨normal_argR n₁, normal_argR n₂, hb, 1, w, hw, s₁, s₂⟩
  exact ⟨tw', false, true, _, _, _, _, rfl, rfl, .app .leafS ha, .hole tw', rfl⟩

/-- **Lemma H, towers** [kernel] (R59 §1.2): a pair `S U_m b₁ ≠ S U_m b₂` (`m ≥ 1`, normal) with a common normal form
after one free atom has `(b₁, b₂)` a twin at arity 1 with a common normal form. -/
theorem lemmaH_tow {m : Nat} (hm : 1 ≤ m) {b₁ b₂ : GT Nat} (tw : NfTwin1 (S ⬝ U m ⬝ b₁) (S ⬝ U m ⬝ b₂)) :
    NfTwin1 b₁ b₂ := by
  obtain ⟨w, hw, h₁, h₂⟩ := tw
  -- both sides reduce to `S p_m q_m`; the common normal form is `S P Q`
  have r₁ := steps_to_nf hw h₁ (towerT_a (c 1) b₁ m)
  have r₂ := steps_to_nf hw h₂ (towerT_a (c 1) b₂ m)
  obtain ⟨P, Q, hP₁, hQ₁, rfl⟩ := TwinEQ.steps_Spq r₁ rfl
  obtain ⟨P', Q', hP₂, hQ₂, e⟩ := TwinEQ.steps_Spq r₂ rfl
  obtain ⟨e₁, rfl⟩ := GT.app.inj e
  obtain ⟨-, rfl⟩ := GT.app.inj e₁
  obtain ⟨l, hl⟩ : ∃ l, m = 2 * l ∨ m = 2 * l + 1 := ⟨m / 2, by omega⟩
  rcases hl with rfl | rfl
  · -- `m = 2l`: the component `p_m` is `v₁`-headed with first argument `bᵢ v₁`
    have hl : 1 ≤ l := by omega
    exact nfTwin1_of_heads (normal_argR (normal_argL hw)) hP₁ hP₂ (pq_even 1 b₁ l).1 (pq_even 1 b₂ l).1
      ((pq_even 1 b₁ l).2 hl) ((pq_even 1 b₂ l).2 hl)
  · -- `m = 2l + 1`: the component `q_m = p_{m+1}` is
    have e₁ : (pq (c 1) b₁ (2 * l + 1)).2 = (pq (c 1) b₁ (2 * (l + 1))).1 := rfl
    have e₂ : (pq (c 1) b₂ (2 * l + 1)).2 = (pq (c 1) b₂ (2 * (l + 1))).1 := rfl
    rw [e₁] at hQ₁
    rw [e₂] at hQ₂
    exact nfTwin1_of_heads (normal_argR hw) hQ₁ hQ₂ (pq_even 1 b₁ (l + 1)).1 (pq_even 1 b₂ (l + 1)).1
      ((pq_even 1 b₁ (l + 1)).2 (by omega)) ((pq_even 1 b₂ (l + 1)).2 (by omega))

/-- `S S S b x ⟶* x (b x) (S x (b x))` (three head steps). -/
theorem SSS_steps (x b : GT α) : GT.Steps (S ⬝ (S ⬝ S ⬝ S) ⬝ b ⬝ x) (x ⬝ (b ⬝ x) ⬝ (S ⬝ x ⬝ (b ⬝ x))) :=
  .tail (GT.Step.S_red _ _ _) (.tail (GT.Step.appL (GT.Step.S_red _ _ _)) (.single (GT.Step.S_red _ _ _)))

/-- **Lemma H, `a = S S S`** [kernel] (R59 §1.2). -/
theorem lemmaH_SSS {b₁ b₂ : GT Nat} (tw : NfTwin1 (S ⬝ (S ⬝ S ⬝ S) ⬝ b₁) (S ⬝ (S ⬝ S ⬝ S) ⬝ b₂)) :
    NfTwin1 b₁ b₂ := by
  obtain ⟨w, hw, h₁, h₂⟩ := tw
  exact nfTwin1_of_heads hw (steps_to_nf hw h₁ (SSS_steps (c 1) b₁)) (steps_to_nf hw h₂ (SSS_steps (c 1) b₂))
    rfl rfl rfl rfl

/-- **Lemma H ⇒ R56-reducible, towers** [kernel]: a twin pair `S U_m b₁`, `S U_m b₂` (`m ≥ 1`; normal, distinct, a
common normal form after one free atom) is R56-reducible through `S U_m □`, with `(b₁, b₂)` an `R56Twin` at arity 1. -/
theorem R56reducible_tow {m : Nat} (hm : 1 ≤ m) {b₁ b₂ : GT Nat} (n₁ : Normal (S ⬝ U m ⬝ b₁))
    (n₂ : Normal (S ⬝ U m ⬝ b₂)) (hne : S ⬝ U m ⬝ b₁ ≠ S ⬝ U m ⬝ b₂) (tw : NfTwin1 (S ⬝ U m ⬝ b₁) (S ⬝ U m ⬝ b₂)) :
    R56Twin b₁ b₂ ∧ R56Reducible (S ⬝ U m ⬝ b₁) (S ⬝ U m ⬝ b₂) :=
  R56reducible_of_b (R56Rel_U m) n₁ n₂ hne (lemmaH_tow hm tw)

/-- **Lemma H ⇒ R56-reducible, `a = S S S`** [kernel]. -/
theorem R56reducible_SSS {b₁ b₂ : GT Nat} (n₁ : Normal (S ⬝ (S ⬝ S ⬝ S) ⬝ b₁)) (n₂ : Normal (S ⬝ (S ⬝ S ⬝ S) ⬝ b₂))
    (hne : S ⬝ (S ⬝ S ⬝ S) ⬝ b₁ ≠ S ⬝ (S ⬝ S ⬝ S) ⬝ b₂)
    (tw : NfTwin1 (S ⬝ (S ⬝ S ⬝ S) ⬝ b₁) (S ⬝ (S ⬝ S ⬝ S) ⬝ b₂)) :
    R56Twin b₁ b₂ ∧ R56Reducible (S ⬝ (S ⬝ S ⬝ S) ⬝ b₁) (S ⬝ (S ⬝ S ⬝ S) ⬝ b₂) :=
  R56reducible_of_b (.app (.app .leafS .leafS) .leafS) n₁ n₂ hne (lemmaH_SSS tw)

end Free

-- ## 5. Closed terms: Lemma U for `FreeTwin`, Lemma H for R56, and §1.4(a)

theorem emb_tow : ∀ m, TwinKappa.emb (tow m) = some (Free.U m)
  | 0 => rfl
  | m + 1 => by simp only [tow, TwinKappa.emb, emb_tow m]; rfl

/-- the copy of `S U_m b`. -/
theorem emb_S_tow {m : Nat} {b : Term} {x : GT Nat} (he : TwinKappa.emb (app (app S (tow m)) b) = some x) :
    ∃ b', TwinKappa.emb b = some b' ∧ x = GT.app (GT.app GT.S (Free.U m)) b' := by
  obtain ⟨f', b', hf, hb, rfl⟩ := TwinEQ.emb_app he
  obtain ⟨s', u', hs, hu, rfl⟩ := TwinEQ.emb_app hf
  rw [TwinEQ.emb_S hs]
  rw [emb_tow m, Option.some.injEq] at hu
  exact ⟨b', hb, by rw [hu]⟩

/-- the copy of `S u`. -/
theorem emb_S_u {u : Term} {x : GT Nat} (he : TwinKappa.emb (app S u) = some x) :
    ∃ u', TwinKappa.emb u = some u' ∧ x = GT.app GT.S u' := by
  obtain ⟨s', u', hs, hu, rfl⟩ := TwinEQ.emb_app he
  rw [TwinEQ.emb_S hs]
  exact ⟨u', hu, rfl⟩

/-- **Lemma U for free-atom twin pairs** [kernel]: no `FreeTwin` has sides `S u` and `S U_m b` (any `m`, any order of
the sides). -/
theorem FreeTwin.not_S_tow {u b : Term} {m : Nat} :
    ¬ TwinEQ.FreeTwin (app S u) (app (app S (tow m)) b) ∧ ¬ TwinEQ.FreeTwin (app (app S (tow m)) b) (app S u) := by
  have key : ∀ {x₁ x₂ : GT Nat}, NormalForm (app S u) → NormalForm (app (app S (tow m)) b) →
      TwinKappa.emb (app S u) = some x₁ → TwinKappa.emb (app (app S (tow m)) b) = some x₂ →
      TwinKappa.Free.TwinAt 1 x₁ x₂ → False := by
    intro x₁ x₂ n₁ n₂ h₁ h₂ tw
    obtain ⟨u', hu, rfl⟩ := emb_S_u h₁
    obtain ⟨b', hb, rfl⟩ := emb_S_tow h₂
    exact Free.lemmaU (TwinEQ.emb_normal hu (SpineHole.normal_appR n₁))
      (TwinEQ.emb_normal hb (SpineHole.normal_appR n₂)) m tw
  refine ⟨fun ft => ?_, fun ft => ?_⟩
  · obtain ⟨x₁, x₂, h₁, h₂, tw⟩ := ft.tw
    exact key ft.n₁ ft.n₂ h₁ h₂ tw
  · obtain ⟨x₁, x₂, h₁, h₂, ⟨w, s₁, s₂⟩⟩ := ft.tw
    exact key ft.n₂ ft.n₁ h₂ h₁ ⟨w, s₂, s₁⟩

/-- **Lemma H, closed form** [kernel]: an R56 twin pair (`Free.NfTwin1`) `S U_m b₁`, `S U_m b₂` with `m ≥ 1` (normal,
K-free, distinct) is `Free.R56Reducible`. -/
theorem tow_R56reducible {m : Nat} (hm : 1 ≤ m) {b₁ b₂ : Term} {x₁ x₂ : GT Nat}
    (n₁ : NormalForm (app (app S (tow m)) b₁)) (n₂ : NormalForm (app (app S (tow m)) b₂))
    (hne : app (app S (tow m)) b₁ ≠ app (app S (tow m)) b₂) (h₁ : TwinKappa.emb (app (app S (tow m)) b₁) = some x₁)
    (h₂ : TwinKappa.emb (app (app S (tow m)) b₂) = some x₂) (tw : TwinKappa.Free.NfTwin1 x₁ x₂) :
    TwinKappa.Free.R56Reducible x₁ x₂ := by
  have hne' : x₁ ≠ x₂ := fun e => hne (TwinEQ.emb_inj h₁ (e ▸ h₂))
  obtain ⟨b₁', -, rfl⟩ := emb_S_tow h₁
  obtain ⟨b₂', -, rfl⟩ := emb_S_tow h₂
  exact (Free.R56reducible_tow hm (TwinEQ.emb_normal h₁ n₁) (TwinEQ.emb_normal h₂ n₂) hne' tw).2

/-- the closed pairs `(p_k, q_k)` of Lemma T. -/
def tpq (x b : Term) : Nat → Term × Term
  | 0 => (x, app b x)
  | k + 1 => ((tpq x b k).2, app (tpq x b k).1 (tpq x b k).2)

theorem ttower_chain (x b : Term) : ∀ j k, app (app (tow j) (tpq x b k).1) (tpq x b k).2 ⟶*
    app (app S (tpq x b (k + j)).1) (tpq x b (k + j)).2
  | 0, k => .refl _
  | j + 1, k => by
    refine .tail (Step.S_red _ _ _) ?_
    have h := ttower_chain x b j (k + 1)
    rwa [Nat.add_right_comm k 1 j] at h

/-- **Lemma T(a), closed** [kernel]: `S U_m b x ⟶* S p_m q_m`. -/
theorem ttowerT_a (x b : Term) (m : Nat) :
    app (app (app S (tow m)) b) x ⟶* app (app S (tpq x b m).1) (tpq x b m).2 := by
  refine .tail (Step.S_red _ _ _) ?_
  have h := ttower_chain x b m 0
  rwa [Nat.zero_add] at h

theorem tpq_kfree {x b : Term} (hx : KFree x) (hb : KFree b) : ∀ k, KFree (tpq x b k).1 ∧ KFree (tpq x b k).2
  | 0 => ⟨hx, .app hb hx⟩
  | k + 1 => let ih := tpq_kfree hx hb k; ⟨ih.2, .app ih.1 ih.2⟩

/-- the states of `(p_k, q_k)` follow the st-chain. -/
theorem tpq_st (x b : Term) : ∀ k, (st (tpq x b k).1, st (tpq x b k).2) = chain (st b) (st x) k
  | 0 => rfl
  | k + 1 => by
    show (st (tpq x b k).2, d (st (tpq x b k).1) (st (tpq x b k).2)) = cstep (chain (st b) (st x) k)
    rw [← tpq_st x b k]; rfl

/-- joinable `S P₁ Q₁`, `S P₂ Q₂` have joinable components. -/
theorem join_S2 {P₁ Q₁ P₂ Q₂ : Term} (h : Joinable (app (app S P₁) Q₁) (app (app S P₂) Q₂)) :
    Joinable P₁ P₂ ∧ Joinable Q₁ Q₂ := by
  obtain ⟨z, h₁, h₂⟩ := h
  obtain ⟨u, c, rfl, hu, hc⟩ := SpineBottom.steps_S2 h₁
  obtain ⟨u', c', e, hu', hc'⟩ := SpineBottom.steps_S2 h₂
  obtain ⟨e₁, rfl⟩ := Term.app.inj e
  obtain ⟨-, rfl⟩ := Term.app.inj e₁
  exact ⟨⟨u, hu, hu'⟩, ⟨c, hc, hc'⟩⟩

/-- **R59 §1.4(a) in the kernel**: a `TwinPair` `S U_m b₁`, `S U_n b₂` with `m ≠ n` has `m ≥ 5` and `n ≥ 5`. (Stronger
than R59's statement: no σ hypothesis; the chain table separates short heights at every state.) -/
theorem tower_mixed_ge5 {m n : Nat} {b₁ b₂ : Term}
    (tp : C43P.TwinPair (app (app S (tow m)) b₁) (app (app S (tow n)) b₂)) (hmn : m ≠ n) : 5 ≤ m ∧ 5 ≤ n := by
  have kb₁ : KFree b₁ := by cases tp.k₁ with | app _ h => exact h
  have kb₂ : KFree b₂ := by cases tp.k₂ with | app _ h => exact h
  refine chain_sep hmn (HnfAut.st_lt b₁) (HnfAut.st_lt b₂) fun s hs => ?_
  obtain ⟨hk, hst⟩ := TwinEQ.rzv_spec hs
  obtain ⟨w, h₁, h₂⟩ := tp.app (TwinEQ.rzv s)
  obtain ⟨z₁, hw₁, hz₁⟩ := confluence h₁ (ttowerT_a (TwinEQ.rzv s) b₁ m)
  obtain ⟨z₂, hw₂, hz₂⟩ := confluence (h₂.trans hw₁) (ttowerT_a (TwinEQ.rzv s) b₂ n)
  obtain ⟨jP, jQ⟩ := join_S2 ⟨z₂, hz₁.trans hw₂, hz₂⟩
  obtain ⟨kP₁, kQ₁⟩ := tpq_kfree hk kb₁ m
  obtain ⟨kP₂, kQ₂⟩ := tpq_kfree hk kb₂ n
  rw [← hst, ← tpq_st, ← tpq_st, HnfAut.st_conv kP₁ kP₂ jP, HnfAut.st_conv kQ₁ kQ₂ jQ]

end TwinBad
