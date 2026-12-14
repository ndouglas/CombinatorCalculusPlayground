--! # Stage 515 (2): Lemma D and Theorem C58 in the kernel — no mixed-height tower twin
-- R60 (`docs/rta97-r60-recon-2026-12-13.md` §1, [paper, R60, reviewed once]) ported to `C45.GT`.
--
-- Setting (R60 §1.1). For `τ = S U_m b` and the free atom `x = c 1`, Lemma T (`TwinBad.Free.towerT_a`) gives
-- `τ x ⟶* S p_m p_{m+1}` with `p₀ = x`, `p₁ = b x`, `p_{k+2} = p_k p_{k+1}` (`p`, `p_add_two`); `p_{2l}` is `x`-headed.
-- A common normal form of `S U_m b_A x` and `S U_n b_B x` is `S P Q` with `P`, `Q` normal forms of `p^A_m`, `p^A_{m+1}`
-- and of `p^B_n`, `p^B_{n+1}` (`TW`, `tw_of_nfTwin1`). The kernel works with "`w` is a normal form of `t`" (`NF`)
-- instead of R60's function `c_k = N(p_k)`:
--
-- * **Existence without the conservation theorem** (`upto_even`, `upto_two`): R60 cites WN ⇒ SN for the normal forms
--   of the lower `p_k`; here they come for free, because `p_{2l} = p_{2l−2} p_{2l−1}` is `x`-headed and a step of an
--   atom-headed application happens inside the function or the argument (`steps_atom`, `NF.split`).
-- * **(M)** (`mono_step`, `mono_lt`): normal forms of the `p_k` strictly grow in leaf count (F5 = `steps_leaves`).
-- * **α = β is impossible** (`not_same_alpha`, R59 §1.4(c)): equal `α = N(b x)` makes the two sequences join termwise
--   (`join_p`), so `P` would be a normal form of `p_m` and of `p_n` on one side, against (M).
-- * **Rigid substitution** (`sub2`, `lift_step`, `lift_steps`): every step of `t[z := X]` (`z = c 2`, `X` normal and
--   atom-headed) is the image of a step of `t`. **Non-erasure** is `TwinKappa.Free.steps_sub` at `o = z`.
-- * **Lemma D** (`lemmaD`, `lemmaD_twin`): for `m = 2i + 2`, `n = 2j + 3`, a mixed twin at `(m, n)` is one at
--   `(m − 1, n − 1)`. R60's proof, steps 1–4 (`Q = X P` literally; `P = N(b_{n−2} X) = G[z := X]`; the head of `G` is
--   not `S`, and not `z` since `α ≠ β`; `z` occurs in an argument of `G`, so `X` is a subterm of some `a_{2l−1}`, and
--   leaf counts with (M) force `a_{m−1} = X`).
-- * **Theorem C58** (`C58`, `tower_mixed_not_nfTwin1`): no `NfTwin1` pair `S U_m b₁`, `S U_n b₂` with `m ≠ n`; equal
--   parity by the argument count of the `x`-headed `P` or `Q` (`nargs`), base cases `m = 0` (`P = x`) and `n = 1`
--   (`Q = x P` is too small), the rest by Lemma D and induction on `m + n` (`not_TW`). The base is table-free, so
--   `TwinBad.tower_mixed_ge5` is not used. `b₁`, `b₂` need not be normal; they must not contain the constant `c 2`
--   (`occ2`), which holds for every closed term (`occ2_of_noC`).
-- Not here: the converse direction (R60 §1.3 Remark (ii)) and the use of C58 in C57-bad (σ = 10), which is paper.
import CombinatorCalculusPlayground.Universality.TwinOmega

open Term

namespace TwinTowers

open C45 (GT)

namespace Free

open C45.GT (S c)
open TwinKappa.Free (Normal NfTwin1 hd arg1 step_hd steps_hd steps_arg1 Sub steps_sub nf_c nf_SAB)
open TwinBad.Free (U U_normal pq towerT_a pq_even pq_snd_app steps_to_nf normal_argR normal_argL normal_arg1
  steps_app_app)
open TwinOmega.Free (leaves leaves_pos steps_leaves)

local infixl:100 " ⬝ " => C45.GT.app

-- ## 1. Normal forms, atom-headed applications, leaf counts

/-- `w` is a normal form of `t`. -/
def NF (t w : GT Nat) : Prop := GT.Steps t w ∧ Normal w

theorem NF.unique {t u v : GT Nat} (hu : NF t u) (hv : NF t v) : u = v :=
  (hv.2.steps_eq (steps_to_nf hu.2 hu.1 hv.1)).symm

/-- an application with an atom-headed function is not a redex. -/
theorem step_atom {f y u : GT Nat} {a : Nat} (hf : hd f = c a) (h : GT.Step (f ⬝ y) u) :
    (∃ f', GT.Step f f' ∧ u = f' ⬝ y) ∨ (∃ y', GT.Step y y' ∧ u = f ⬝ y') := by
  cases h with
  | S_red => simp [hd] at hf
  | appL s => exact Or.inl ⟨_, s, rfl⟩
  | appR s => exact Or.inr ⟨_, s, rfl⟩

/-- reducts of an atom-headed application: function and argument reduce separately. -/
theorem steps_atom {f y w : GT Nat} {a : Nat} (hf : hd f = c a) (h : GT.Steps (f ⬝ y) w) :
    ∃ f' y', GT.Steps f f' ∧ GT.Steps y y' ∧ w = f' ⬝ y' := by
  generalize e : f ⬝ y = s at h
  induction h generalizing f y with
  | refl => exact ⟨f, y, .refl _, .refl _, e.symm⟩
  | tail st _ ih =>
    subst e
    rcases step_atom hf st with ⟨f', sf, rfl⟩ | ⟨y', sy, rfl⟩
    · obtain ⟨f'', y'', h₁, h₂, rfl⟩ := ih (step_hd sf hf) rfl
      exact ⟨f'', y'', .tail sf h₁, h₂, rfl⟩
    · obtain ⟨f'', y'', h₁, h₂, rfl⟩ := ih hf rfl
      exact ⟨f'', y'', h₁, .tail sy h₂, rfl⟩

theorem NF.atom {f y W : GT Nat} {a : Nat} (hf : hd f = c a) (h : NF (f ⬝ y) W) :
    ∃ W₁ W₂, W = W₁ ⬝ W₂ ∧ NF f W₁ ∧ NF y W₂ := by
  obtain ⟨f', y', h₁, h₂, rfl⟩ := steps_atom hf h.1
  exact ⟨f', y', rfl, ⟨h₁, normal_argL h.2⟩, ⟨h₂, normal_argR h.2⟩⟩

theorem sub_leaves_le {o t : GT Nat} (h : Sub o t) : leaves o ≤ leaves t := by
  induction h with
  | refl => exact Nat.le_refl _
  | left _ ih => simp only [leaves]; omega
  | right _ ih => simp only [leaves]; omega

/-- a subterm with as many leaves as the term is the term. -/
theorem sub_eq_of_leaves {o t : GT Nat} (h : Sub o t) (hl : leaves t ≤ leaves o) : o = t := by
  cases h with
  | refl => rfl
  | @left f x h' =>
    have := sub_leaves_le h'; have := leaves_pos x; simp only [leaves] at hl; exfalso; omega
  | @right f x h' =>
    have := sub_leaves_le h'; have := leaves_pos f; simp only [leaves] at hl; exfalso; omega

-- ## 2. The tower sequence `p_k` and (M)

/-- `p b k = p_k` of Lemma T at the free atom `x = c 1`. -/
def p (b : GT Nat) (k : Nat) : GT Nat := (pq (c 1) b k).1

theorem p_add_two (b : GT Nat) (k : Nat) : p b (k + 2) = p b k ⬝ p b (k + 1) := rfl

theorem p_succ_app (b : GT Nat) (k : Nat) : ∃ f y, p b (k + 1) = f ⬝ y := pq_snd_app (c 1) b k

theorem p_even_hd (b : GT Nat) (l : Nat) : hd (p b (2 * l)) = c 1 := (pq_even 1 b l).1

theorem p_even_arg1 (b : GT Nat) (l : Nat) : arg1 (p b (2 * l + 2)) = some (b ⬝ c 1) :=
  (pq_even 1 b (l + 1)).2 (Nat.succ_le_succ (Nat.zero_le l))

theorem NF.cast {b W : GT Nat} {k k' : Nat} (h : NF (p b k) W) (e : k = k') : NF (p b k') W := e ▸ h

/-- the normal form of an `x`-headed `p_{k+2} = p_k p_{k+1}` splits. -/
theorem NF.split {b W : GT Nat} {k : Nat} (hk : hd (p b k) = c 1) (h : NF (p b (k + 2)) W) :
    ∃ W₁ W₂, W = W₁ ⬝ W₂ ∧ NF (p b k) W₁ ∧ NF (p b (k + 1)) W₂ :=
  NF.atom hk h

theorem NF.even {b W : GT Nat} {l : Nat} (h : NF (p b (2 * l + 2)) W) :
    ∃ W₁ W₂, W = W₁ ⬝ W₂ ∧ NF (p b (2 * l)) W₁ ∧ NF (p b (2 * l + 1)) W₂ :=
  NF.split (p_even_hd b l) h

/-- the normal forms of `p_0, …, p_K` exist. -/
def Upto (b : GT Nat) (K : Nat) : Prop := ∀ j, j ≤ K → ∃ w, NF (p b j) w

/-- **Existence below an even index** (no conservation theorem needed). -/
theorem upto_even {b : GT Nat} : ∀ {l : Nat} {W : GT Nat}, NF (p b (2 * l)) W → Upto b (2 * l)
  | 0, _, _ => fun j hj => ⟨c 1, by rw [Nat.le_zero.mp hj]; exact ⟨.refl _, nf_c 1⟩⟩
  | l + 1, W, h => by
    have h' : NF (p b (2 * l + 2)) W := h.cast (by omega)
    obtain ⟨W₁, W₂, -, h₁, h₂⟩ := NF.even h'
    have ih := upto_even h₁
    intro j hj
    rcases (show j ≤ 2 * l ∨ j = 2 * l + 1 ∨ j = 2 * l + 2 by omega) with hj | rfl | rfl
    · exact ih j hj
    · exact ⟨W₂, h₂⟩
    · exact ⟨W, h'⟩

theorem upto_two {b u v : GT Nat} {k : Nat} (hu : NF (p b k) u) (hv : NF (p b (k + 1)) v) : Upto b (k + 1) := by
  obtain ⟨l, rfl | rfl⟩ : ∃ l, k = 2 * l ∨ k = 2 * l + 1 := ⟨k / 2, by omega⟩
  · intro j hj
    rcases (show j ≤ 2 * l ∨ j = 2 * l + 1 by omega) with hj | rfl
    · exact upto_even hu j hj
    · exact ⟨v, hv⟩
  · have := upto_even (l := l + 1) (hv.cast (by omega))
    intro j hj
    exact this j (by omega)

/-- **(M), one step**: `|N(p_k)| < |N(p_{k+1})|`. -/
theorem mono_step {b u v : GT Nat} {k : Nat} (hu : NF (p b k) u) (hv : NF (p b (k + 1)) v) :
    leaves u < leaves v := by
  obtain ⟨l, rfl | rfl⟩ : ∃ l, k = 2 * l ∨ k = 2 * l + 1 := ⟨k / 2, by omega⟩
  · cases l with
    | zero =>
      have e : u = c 1 := ((nf_c 1).steps_eq hu.1).symm
      obtain ⟨f, y, e'⟩ := steps_app_app hv.1 ⟨b, c 1, rfl⟩
      subst e; subst e'
      have := leaves_pos f; have := leaves_pos y
      simp only [leaves]; omega
    | succ l =>
      have hu' : NF (p b (2 * l + 2)) u := hu.cast (by omega)
      obtain ⟨u₁, u₂, -, -, h₂⟩ := NF.even hu'
      have hs : GT.Steps (p b (2 * l + 1 + 2)) (u₂ ⬝ u) := by
        rw [p_add_two]; exact GT.Steps.congApp h₂.1 hu'.1
      have hv' : NF (p b (2 * l + 1 + 2)) v := hv.cast (by omega)
      have l₁ := steps_leaves (steps_to_nf hv'.2 hv'.1 hs)
      have := leaves_pos u₂
      simp only [leaves] at l₁; omega
  · obtain ⟨v₁, v₂, rfl, -, h₂⟩ := NF.even (hv.cast (by omega : 2 * l + 1 + 1 = 2 * l + 2))
    have e := NF.unique hu h₂
    subst e
    have := leaves_pos v₁
    simp only [leaves]; omega

theorem mono {b u : GT Nat} {k : Nat} (hu : NF (p b k) u) :
    ∀ d {v : GT Nat}, Upto b (k + d + 1) → NF (p b (k + d + 1)) v → leaves u < leaves v
  | 0, _, _, hv => mono_step hu hv
  | d + 1, v, hU, hv => by
    obtain ⟨w, hw⟩ := hU (k + d + 1) (by omega)
    have ih := mono hu d (fun j hj => hU j (by omega)) hw
    have := mono_step hw (hv.cast (by omega))
    omega

/-- **(M)** [kernel] (R60 §1.1): below an index where all normal forms exist, they strictly grow. -/
theorem mono_lt {b u v : GT Nat} {k k' K : Nat} (hU : Upto b K) (hu : NF (p b k) u) (hv : NF (p b k') v)
    (hk : k < k') (hK : k' ≤ K) : leaves u < leaves v :=
  mono hu (k' - k - 1) (fun j hj => hU j (by omega)) (hv.cast (by omega))

theorem index_inj {b u : GT Nat} {k k' K : Nat} (hU : Upto b K) (hu : NF (p b k) u) (hu' : NF (p b k') u)
    (hk : k ≤ K) (hk' : k' ≤ K) : k = k' := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := mono_lt hU hu hu' h hk'; omega
  · exact h
  · have := mono_lt hU hu' hu h hk; omega

-- ## 3. α = β is impossible (R59 §1.4(c))

/-- equal `α` ⇒ the two sequences join termwise. -/
theorem join_p {b₁ b₂ α : GT Nat} (h₁ : GT.Steps (b₁ ⬝ c 1) α) (h₂ : GT.Steps (b₂ ⬝ c 1) α) :
    ∀ k, (∃ r, GT.Steps (p b₁ k) r ∧ GT.Steps (p b₂ k) r) ∧
      (∃ r, GT.Steps (p b₁ (k + 1)) r ∧ GT.Steps (p b₂ (k + 1)) r)
  | 0 => ⟨⟨c 1, .refl _, .refl _⟩, ⟨α, h₁, h₂⟩⟩
  | k + 1 => by
    obtain ⟨⟨r, s₁, s₂⟩, ⟨r', s₁', s₂'⟩⟩ := join_p h₁ h₂ k
    exact ⟨⟨r', s₁', s₂'⟩, ⟨r ⬝ r', GT.Steps.congApp s₁ s₁', GT.Steps.congApp s₂ s₂'⟩⟩

theorem transfer {b₁ b₂ α u : GT Nat} {k : Nat} (h₁ : GT.Steps (b₁ ⬝ c 1) α) (h₂ : GT.Steps (b₂ ⬝ c 1) α)
    (hu : NF (p b₁ k) u) : NF (p b₂ k) u :=
  let ⟨_, s₁, s₂⟩ := (join_p h₁ h₂ k).1
  ⟨s₂.trans (steps_to_nf hu.2 hu.1 s₁), hu.2⟩

/-- **A mixed twin has `α ≠ β`** [kernel]. -/
theorem not_same_alpha {bA bB α P Q : GT Nat} {m n : Nat} (hmn : m ≠ n) (hA : NF (p bA 1) α)
    (hB : NF (p bB 1) α) (h₁ : NF (p bA m) P) (h₂ : NF (p bA (m + 1)) Q) (h₃ : NF (p bB n) P)
    (h₄ : NF (p bB (n + 1)) Q) : False := by
  have h₁' := transfer hA.1 hB.1 h₁
  have h₂' := transfer hA.1 hB.1 h₂
  have U₁ := upto_two h₁' h₂'
  have U₂ := upto_two h₃ h₄
  rcases Nat.le_total m n with h | h
  · exact hmn (index_inj U₂ h₁' h₃ (by omega) (by omega))
  · exact hmn (index_inj U₁ h₁' h₃ (by omega) (by omega))

-- ## 4. Rigid substitution and non-erasure

/-- substitute `X` for the constant `z = c 2`. -/
def sub2 (X : GT Nat) : GT Nat → GT Nat
  | .S => .S
  | .c a => if a = 2 then X else .c a
  | .app f y => .app (sub2 X f) (sub2 X y)

/-- `z = c 2` occurs. -/
def occ2 : GT Nat → Bool
  | .S => false
  | .c a => a == 2
  | .app f y => occ2 f || occ2 y

theorem occ2_of_noC : ∀ {t : GT Nat}, C43P.noC t = true → occ2 t = false
  | .S, _ => rfl
  | .c _, h => by simp [C43P.noC] at h
  | .app f y, h => by
    simp only [C43P.noC, Bool.and_eq_true] at h
    simp only [occ2, occ2_of_noC h.1, occ2_of_noC h.2, Bool.or_self]

theorem sub2_of_not_occ {X : GT Nat} : ∀ t : GT Nat, occ2 t = false → sub2 X t = t
  | .S, _ => rfl
  | .c a, h => by
    simp only [occ2, beq_eq_false_iff_ne] at h
    simp [sub2, h]
  | .app f y, h => by
    simp only [occ2, Bool.or_eq_false_iff] at h
    simp only [sub2, sub2_of_not_occ f h.1, sub2_of_not_occ y h.2]

theorem step_occ {t u : GT Nat} (h : GT.Step t u) (ht : occ2 t = false) : occ2 u = false := by
  induction h with
  | S_red a b x =>
    simp only [occ2, Bool.false_or, Bool.or_eq_false_iff] at ht ⊢
    exact ⟨⟨ht.1.1, ht.2⟩, ht.1.2, ht.2⟩
  | appL _ ih =>
    simp only [occ2, Bool.or_eq_false_iff] at ht ⊢
    exact ⟨ih ht.1, ht.2⟩
  | appR _ ih =>
    simp only [occ2, Bool.or_eq_false_iff] at ht ⊢
    exact ⟨ht.1, ih ht.2⟩

theorem steps_occ {t u : GT Nat} (h : GT.Steps t u) (ht : occ2 t = false) : occ2 u = false := by
  induction h with
  | refl => exact ht
  | tail s _ ih => exact ih (step_occ s ht)

theorem occ_p {b : GT Nat} (hb : occ2 b = false) : ∀ k, occ2 (p b k) = false ∧ occ2 (p b (k + 1)) = false
  | 0 => ⟨rfl, by simp only [p, pq, occ2, hb]; rfl⟩
  | k + 1 => by
    obtain ⟨h₁, h₂⟩ := occ_p hb k
    refine ⟨h₂, ?_⟩
    show occ2 (p b k ⬝ p b (k + 1)) = false
    simp only [occ2, h₁, h₂, Bool.or_self]

theorem sub2_eq_Sab {X : GT Nat} {a₀ : Nat} (hX : hd X = c a₀) :
    ∀ {f a b : GT Nat}, sub2 X f = S ⬝ a ⬝ b → ∃ a' b', f = S ⬝ a' ⬝ b' ∧ sub2 X a' = a ∧ sub2 X b' = b
  | .S, _, _, h => by simp [sub2] at h
  | .c k, _, _, h => by
    simp only [sub2] at h
    split at h
    · subst h; simp [hd] at hX
    · cases h
  | .app .S _, _, _, h => by simp [sub2] at h
  | .app (.c k) _, _, _, h => by
    simp only [sub2, GT.app.injEq] at h
    obtain ⟨h, -⟩ := h
    split at h
    · subst h; simp [hd] at hX
    · cases h
  | .app (.app .S a') b', _, _, h => by
    simp only [sub2, GT.app.injEq] at h
    exact ⟨a', b', rfl, h.1.2, h.2⟩
  | .app (.app (.c k) _) _, _, _, h => by
    simp only [sub2, GT.app.injEq] at h
    obtain ⟨⟨h, -⟩, -⟩ := h
    split at h
    · subst h; simp [hd] at hX
    · cases h
  | .app (.app (.app _ _) _) _, _, _, h => by simp [sub2] at h

/-- **Rigid substitution, one step** [kernel] (R60 §1.1): for `X` normal and atom-headed, every step of
`t[z := X]` is the image of a step of `t`. -/
theorem lift_step {X : GT Nat} {a₀ : Nat} (hn : Normal X) (hX : hd X = c a₀) :
    ∀ {t u : GT Nat}, GT.Step (sub2 X t) u → ∃ t', GT.Step t t' ∧ u = sub2 X t'
  | .S, _, h => by simp only [sub2] at h; cases h
  | .c k, _, h => by
    simp only [sub2] at h
    split at h
    · exact absurd h (hn _)
    · cases h
  | .app f y, u, h => by
    simp only [sub2] at h
    generalize ef : sub2 X f = F at h
    generalize ey : sub2 X y = Y at h
    cases h with
    | S_red a b x' =>
      obtain ⟨a', b', rfl, rfl, rfl⟩ := sub2_eq_Sab hX ef
      subst ey
      exact ⟨a' ⬝ y ⬝ (b' ⬝ y), .S_red _ _ _, rfl⟩
    | appL s =>
      subst ef ey
      obtain ⟨f', s', rfl⟩ := lift_step hn hX s
      exact ⟨f' ⬝ y, .appL s', rfl⟩
    | appR s =>
      subst ef ey
      obtain ⟨y', s', rfl⟩ := lift_step hn hX s
      exact ⟨f ⬝ y', .appR s', rfl⟩

/-- **Rigid substitution** [kernel]: reductions of `t[z := X]` lift to reductions of `t`. -/
theorem lift_steps {X : GT Nat} {a₀ : Nat} (hn : Normal X) (hX : hd X = c a₀) {t w : GT Nat}
    (h : GT.Steps (sub2 X t) w) : ∃ G, GT.Steps t G ∧ w = sub2 X G := by
  generalize e : sub2 X t = s at h
  induction h generalizing t with
  | refl => exact ⟨t, .refl _, e.symm⟩
  | tail st _ ih =>
    subst e
    obtain ⟨t', s', rfl⟩ := lift_step hn hX st
    obtain ⟨G, hG, rfl⟩ := ih rfl
    exact ⟨G, .tail s' hG, rfl⟩

theorem hd_cases : ∀ t : GT Nat, hd t = GT.S ∨ ∃ a, hd t = c a
  | .S => Or.inl rfl
  | .c a => Or.inr ⟨a, rfl⟩
  | .app f _ => hd_cases f

theorem hd_sub2_S {X : GT Nat} : ∀ {t : GT Nat}, hd t = GT.S → hd (sub2 X t) = GT.S
  | .S, _ => rfl
  | .c _, h => by cases h
  | .app f _, h => hd_sub2_S (t := f) h

theorem hd_sub2_c {X : GT Nat} : ∀ {t : GT Nat} {a : Nat}, hd t = c a → a ≠ 2 → hd (sub2 X t) = c a
  | .S, _, h, _ => by cases h
  | .c k, a, h, ha => by
    cases h
    simp [sub2, ha, hd]
  | .app f _, _, h, ha => hd_sub2_c (t := f) h ha

/-- a `z`-headed `t`: the first argument of `t[z := X]` is that of `X`. -/
theorem arg1_sub2_z {X : GT Nat} (hXa : ∃ f y, X = f ⬝ y) : ∀ {t : GT Nat}, hd t = c 2 → arg1 (sub2 X t) = arg1 X
  | .S, h => by cases h
  | .c k, h => by
    cases h
    simp [sub2]
  | .app f y, h => by
    have ih := arg1_sub2_z hXa (t := f) h
    have hfa : ∃ g z, sub2 X f = g ⬝ z := by
      cases f with
      | S => cases h
      | c k =>
        cases h
        simpa [sub2] using hXa
      | app g z => exact ⟨_, _, rfl⟩
    obtain ⟨g, z, e⟩ := hfa
    show arg1 (sub2 X f ⬝ sub2 X y) = arg1 X
    rw [e] at ih ⊢
    exact ih

/-- `ArgOf y t`: `y` is an argument on the head spine of `t`. -/
inductive ArgOf : GT Nat → GT Nat → Prop
  | here (f y : GT Nat) : ArgOf y (f ⬝ y)
  | left {y f z : GT Nat} : ArgOf y f → ArgOf y (f ⬝ z)

theorem ArgOf.sub2 {X y t : GT Nat} (h : ArgOf y t) : ArgOf (sub2 X y) (sub2 X t) := by
  induction h with
  | here f y => exact .here _ _
  | left _ ih => exact .left ih

/-- an occurrence of `z` in a term headed by another atom lies in an argument. -/
theorem occ_arg : ∀ {t : GT Nat} {a : Nat}, occ2 t = true → hd t = c a → a ≠ 2 → ∃ y, ArgOf y t ∧ occ2 y = true
  | .S, _, h, _, _ => by simp [occ2] at h
  | .c k, a, h, hh, ha => by
    cases hh
    simp only [occ2, beq_iff_eq] at h
    exact absurd h ha
  | .app f y, a, h, hh, ha => by
    cases hy : occ2 y with
    | true => exact ⟨y, .here f y, hy⟩
    | false =>
      have hf : occ2 f = true := by simpa only [occ2, hy, Bool.or_false] using h
      obtain ⟨y', h₁, h₂⟩ := occ_arg hf hh ha
      exact ⟨y', .left h₁, h₂⟩

theorem occ_of_sub {t : GT Nat} (h : Sub (c 2) t) : occ2 t = true := by
  induction h with
  | refl => rfl
  | left _ ih => simp [occ2, ih]
  | right _ ih => simp [occ2, ih]

theorem sub_of_occ {X : GT Nat} : ∀ {y : GT Nat}, occ2 y = true → Sub X (sub2 X y)
  | .S, h => by simp [occ2] at h
  | .c k, h => by
    simp only [occ2, beq_iff_eq] at h
    subst h
    rw [show sub2 X (c 2) = X by simp [sub2]]
    exact .refl
  | .app f z, h => by
    cases hz : occ2 z with
    | true => exact .right (sub_of_occ hz)
    | false =>
      have hf : occ2 f = true := by simpa only [occ2, hz, Bool.or_false] using h
      exact .left (sub_of_occ hf)

/-- the arguments of `N(p_{2l})` are normal forms of `p_1, p_3, …, p_{2l−1}`. -/
theorem argOf_even {b : GT Nat} : ∀ {l : Nat} {W y : GT Nat}, NF (p b (2 * l)) W → ArgOf y W →
    ∃ k, k < l ∧ NF (p b (2 * k + 1)) y
  | 0, W, _, h, ha => by
    have e : W = c 1 := ((nf_c 1).steps_eq h.1).symm
    subst e
    cases ha
  | l + 1, W, _, h, ha => by
    obtain ⟨W₁, W₂, rfl, h₁, h₂⟩ := NF.even (h.cast (by omega : 2 * (l + 1) = 2 * l + 2))
    cases ha with
    | here => exact ⟨l, by omega, h₂⟩
    | left ha' =>
      obtain ⟨k, hk, hk'⟩ := argOf_even h₁ ha'
      exact ⟨k, by omega, hk'⟩

-- ## 5. Lemma D

/-- **Lemma D** [kernel] (R60 §1.2): for `m = 2i + 2`, `n = 2j + 3`, if `P`, `Q` are normal forms of `p^A_m`,
`p^A_{m+1}` and of `p^B_n`, `p^B_{n+1}`, and `α ≠ β`, then `p^A_{m−1}` and `p^B_{n−1}` have a common normal form. -/
theorem lemmaD {bA bB P Q : GT Nat} {i j : Nat} (cB : occ2 bB = false)
    (hαβ : ∀ α, NF (p bA 1) α → NF (p bB 1) α → False)
    (hA₀ : NF (p bA (2 * i + 2)) P) (hA₁ : NF (p bA (2 * i + 3)) Q)
    (hB₀ : NF (p bB (2 * j + 3)) P) (hB₁ : NF (p bB (2 * j + 4)) Q) :
    ∃ X, NF (p bA (2 * i + 1)) X ∧ NF (p bB (2 * j + 2)) X := by
  -- step 1: Q = X P literally, and |X| ≥ |a_{m−1}|
  obtain ⟨X, P', eQ, hX, hP'⟩ := NF.even (l := j + 1) (hB₁.cast (by omega))
  have eP : P' = P := NF.unique (hP'.cast (by omega)) hB₀
  subst eP eQ
  have hX : NF (p bB (2 * j + 2)) X := hX.cast (by omega)
  obtain ⟨P₁, A1, -, hP₁, hA1⟩ := NF.even hA₀
  have hs₁ : GT.Steps (p bA (2 * i + 1 + 2)) (A1 ⬝ P') := by
    rw [p_add_two]; exact GT.Steps.congApp hA1.1 hA₀.1
  have l₁ := steps_leaves (steps_to_nf hA₁.2 hA₁.1 (hs₁.trans (.refl _)))
  simp only [leaves] at l₁
  -- step 2: P = N(b_{n−2} X) = G[z := X]
  obtain ⟨X₁, B3, eX, -, hB3⟩ := NF.even hX
  have hs₂ : GT.Steps (p bB (2 * j + 1 + 2)) (B3 ⬝ X) := by
    rw [p_add_two]; exact GT.Steps.congApp hB3.1 hX.1
  have hBP : GT.Steps (B3 ⬝ X) P' := steps_to_nf hB₀.2 hB₀.1 hs₂
  have oB3 : occ2 B3 = false := steps_occ hB3.1 (occ_p cB (2 * j + 1)).1
  have hXhd : hd X = c 1 := steps_hd hX.1 (p_even_hd bB (j + 1))
  have e₃ : sub2 X (B3 ⬝ c 2) = B3 ⬝ X := by simp [sub2, sub2_of_not_occ B3 oB3]
  obtain ⟨G, hG, eG⟩ := lift_steps hX.2 hXhd (by rw [e₃]; exact hBP)
  -- non-erasure: z occurs in G
  have hoG : occ2 G = true := occ_of_sub (steps_sub (nf_c 2) rfl hG (.right .refl))
  have hPhd : hd P' = c 1 := steps_hd hA₀.1 (p_even_hd bA (i + 1))
  -- step 3: the head of G
  rcases hd_cases G with hS | ⟨a, ha⟩
  · rw [eG, hd_sub2_S hS] at hPhd; cases hPhd
  · cases Nat.decEq a 2 with
    | isTrue a2 =>
      subst a2
      exfalso
      have e₄ : arg1 P' = arg1 X := by rw [eG]; exact arg1_sub2_z ⟨X₁, B3, eX⟩ ha
      obtain ⟨α, hα, hsα⟩ := steps_arg1 hA₀.1 (p_even_hd bA (i + 1)) _ (p_even_arg1 bA i)
      obtain ⟨β, hβ, hsβ⟩ := steps_arg1 hX.1 (p_even_hd bB (j + 1)) _ (p_even_arg1 bB j)
      have nβ := normal_arg1 hX.2 hβ
      rw [e₄, hβ, Option.some.injEq] at hα
      subst hα
      exact hαβ _ ⟨hsα, nβ⟩ ⟨hsβ, nβ⟩
    | isFalse a2 =>
      -- step 4: z occurs in an argument of G, so X is a subterm of some a_{2k+1}
      obtain ⟨y, hy, hoy⟩ := occ_arg hoG ha a2
      have hyP : ArgOf (sub2 X y) P' := by rw [eG]; exact hy.sub2
      obtain ⟨k, hk, hky⟩ := argOf_even (l := i + 1) (hA₀.cast (by omega)) hyP
      have hsubX : Sub X (sub2 X y) := sub_of_occ hoy
      have lX := sub_leaves_le hsubX
      rcases Nat.lt_or_ge k i with hki | hki
      · have hU : Upto bA (2 * i + 2) := upto_even (l := i + 1) (hA₀.cast (by omega))
        have hlt := mono_lt hU hky hA1 (by omega) (by omega)
        -- (an `omega` here pulls in `Classical.choice`; the chain is explicit instead)
        exact absurd (Nat.lt_of_lt_of_le hlt (Nat.le_trans (Nat.le_of_add_le_add_right l₁) lX)) (Nat.lt_irrefl _)
      · obtain rfl : k = i := by omega
        have e₅ := NF.unique hky hA1
        rw [e₅] at hsubX lX
        have e₆ := sub_eq_of_leaves hsubX (by omega)
        subst e₆
        exact ⟨X, hA1, hX⟩

-- ## 6. Theorem C58

/-- the mixed-twin data: `P`, `Q` normal forms of `p^A_m`, `p^A_{m+1}` and of `p^B_n`, `p^B_{n+1}`. -/
def TW (bA bB : GT Nat) (m n : Nat) : Prop :=
  ∃ P Q, NF (p bA m) P ∧ NF (p bA (m + 1)) Q ∧ NF (p bB n) P ∧ NF (p bB (n + 1)) Q

theorem TW.symm {bA bB : GT Nat} {m n : Nat} (h : TW bA bB m n) : TW bB bA n m :=
  let ⟨P, Q, h₁, h₂, h₃, h₄⟩ := h
  ⟨P, Q, h₃, h₄, h₁, h₂⟩

/-- the number of arguments on the head spine. -/
def nargs : GT Nat → Nat
  | .app f _ => nargs f + 1
  | _ => 0

theorem nargs_steps : ∀ {t w : GT Nat} {a : Nat}, hd t = c a → GT.Steps t w → nargs w = nargs t
  | .S, _, _, h, _ => by cases h
  | .c k, _, _, _, hs => by rw [← (nf_c k).steps_eq hs]
  | .app f _, _, _, h, hs => by
    obtain ⟨f', y', h₁, -, rfl⟩ := steps_atom (f := f) h hs
    simp only [nargs]
    rw [nargs_steps (t := f) h h₁]

theorem nargs_even (b : GT Nat) : ∀ l, nargs (p b (2 * l)) = l
  | 0 => rfl
  | l + 1 => by
    rw [show 2 * (l + 1) = 2 * l + 2 by omega, p_add_two]
    simp only [nargs]
    rw [nargs_even b l]

theorem NF.nargs {b W : GT Nat} {l : Nat} (h : NF (p b (2 * l)) W) : nargs W = l := by
  rw [nargs_steps (p_even_hd b l) h.1, nargs_even]

/-- the even/odd case of C58, given C58 below the current size. -/
theorem not_TW_even_odd {bA bB : GT Nat} {i j : Nat} (cB : occ2 bB = false)
    (ih : ∀ {m n : Nat}, m + n < 2 * i + (2 * j + 1) → m ≠ n → ¬ TW bA bB m n)
    (htw : TW bA bB (2 * i) (2 * j + 1)) : False := by
  obtain ⟨P, Q, h₁, h₂, h₃, h₄⟩ := htw
  cases i with
  | zero =>
    -- m = 0: P = x, but P is a normal form of the application p^B_n
    have e : P = c 1 := ((nf_c 1).steps_eq h₁.1).symm
    obtain ⟨f, y, e'⟩ := p_succ_app bB (2 * j)
    obtain ⟨f', y', e''⟩ := steps_app_app h₃.1 ⟨f, y, e'⟩
    rw [e] at e''
    cases e''
  | succ i =>
    cases j with
    | zero =>
      -- n = 1: Q = x P has fewer leaves than N(a_{m−1} P)
      obtain ⟨Q₁, Q₂, eQ, hQ₁, hQ₂⟩ := NF.split (k := 0) rfl h₄
      have e₁ : Q₁ = c 1 := ((nf_c 1).steps_eq hQ₁.1).symm
      have e₂ : Q₂ = P := NF.unique hQ₂ h₃
      subst e₁ e₂ eQ
      obtain ⟨P₁, A1, -, -, hA1⟩ := NF.even (h₁.cast (by omega : 2 * (i + 1) = 2 * i + 2))
      have hs : GT.Steps (p bA (2 * i + 1 + 2)) (A1 ⬝ Q₂) := by
        rw [p_add_two]; exact GT.Steps.congApp hA1.1 (h₁.cast (by omega)).1
      have l₁ := steps_leaves (steps_to_nf h₂.2 (h₂.cast (by omega)).1 hs)
      obtain ⟨f, y, e'⟩ := p_succ_app bA (2 * i)
      obtain ⟨f', y', rfl⟩ := steps_app_app hA1.1 ⟨f, y, e'⟩
      have := leaves_pos f'; have := leaves_pos y'
      simp only [leaves] at l₁
      omega
    | succ j =>
      have hαβ : ∀ α, NF (p bA 1) α → NF (p bB 1) α → False := fun α hA hB =>
        not_same_alpha (by omega) hA hB h₁ h₂ h₃ h₄
      obtain ⟨X, hX₁, hX₂⟩ := lemmaD (i := i) (j := j) cB hαβ (h₁.cast (by omega)) (h₂.cast (by omega))
        (h₃.cast (by omega)) (h₄.cast (by omega))
      exact ih (m := 2 * i + 1) (n := 2 * j + 2) (by omega) (by omega)
        ⟨X, P, hX₁, h₁.cast (by omega), hX₂, h₃.cast (by omega)⟩

/-- **C58 for the tower data** [kernel], by induction on `m + n`. -/
theorem not_TW : ∀ (N : Nat) {bA bB : GT Nat} {m n : Nat}, m + n ≤ N → occ2 bA = false → occ2 bB = false →
    m ≠ n → ¬ TW bA bB m n := by
  intro N
  induction N with
  | zero => intro _ _ m n hN _ _ hmn _; exact hmn (by omega)
  | succ N ih =>
    intro bA bB m n hN cA cB hmn htw
    have ih' : ∀ {bA bB : GT Nat} {m n : Nat}, m + n < N + 1 → occ2 bA = false → occ2 bB = false → m ≠ n →
        ¬ TW bA bB m n := fun hlt cA cB hmn => ih (by omega) cA cB hmn
    obtain ⟨i, hi⟩ : ∃ i, m = 2 * i ∨ m = 2 * i + 1 := ⟨m / 2, by omega⟩
    obtain ⟨j, hj⟩ : ∃ j, n = 2 * j ∨ n = 2 * j + 1 := ⟨n / 2, by omega⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · -- both even: `P` is `x`-headed with `i` resp. `j` arguments
      obtain ⟨P, Q, h₁, -, h₃, -⟩ := htw
      exact hmn (by rw [← h₁.nargs, h₃.nargs])
    · exact not_TW_even_odd cB (fun hlt hmn' => ih' (by omega) cA cB hmn') htw
    · exact not_TW_even_odd cA (fun hlt hmn' h => ih' (by omega) cA cB (Ne.symm hmn') h.symm) htw.symm
    · -- both odd: `Q` is `x`-headed with `i + 1` resp. `j + 1` arguments
      obtain ⟨P, Q, -, h₂, -, h₄⟩ := htw
      have e₁ := (h₂.cast (by omega : 2 * i + 1 + 1 = 2 * (i + 1))).nargs
      have e₂ := (h₄.cast (by omega : 2 * j + 1 + 1 = 2 * (j + 1))).nargs
      exact hmn (by rw [e₁] at e₂; omega)


/-- a common normal form of the two tower sides is the tower data `TW`. -/
theorem tw_of_nfTwin1 {bA bB : GT Nat} {m n : Nat} (h : NfTwin1 (S ⬝ U m ⬝ bA) (S ⬝ U n ⬝ bB)) : TW bA bB m n := by
  obtain ⟨w, hw, s₁, s₂⟩ := h
  have r₁ := steps_to_nf hw s₁ (towerT_a (c 1) bA m)
  have r₂ := steps_to_nf hw s₂ (towerT_a (c 1) bB n)
  obtain ⟨P, Q, hP, hQ, rfl⟩ := TwinEQ.steps_Spq r₁ rfl
  obtain ⟨P', Q', hP', hQ', e⟩ := TwinEQ.steps_Spq r₂ rfl
  obtain ⟨e₁, rfl⟩ := GT.app.inj e
  obtain ⟨-, rfl⟩ := GT.app.inj e₁
  have nP : Normal P := normal_argR (normal_argL hw)
  have nQ : Normal Q := normal_argR hw
  exact ⟨P, Q, ⟨hP, nP⟩, ⟨hQ, nQ⟩, ⟨hP', nP⟩, ⟨hQ', nQ⟩⟩

/-- **Lemma D, twin form** [kernel] (R60 §1.2): a mixed twin `S U_{2i+2} b_A`, `S U_{2j+3} b_B` (R56's `NfTwin1`)
descends to the mixed twin `S U_{2i+1} b_A`, `S U_{2j+2} b_B` (the other orientation by `NfTwin1`'s symmetry, with
the swapped side condition `occ2 bA = false`). -/
theorem lemmaD_twin {bA bB : GT Nat} {i j : Nat} (cB : occ2 bB = false)
    (h : NfTwin1 (S ⬝ U (2 * i + 2) ⬝ bA) (S ⬝ U (2 * j + 3) ⬝ bB)) :
    NfTwin1 (S ⬝ U (2 * i + 1) ⬝ bA) (S ⬝ U (2 * j + 2) ⬝ bB) := by
  obtain ⟨P, Q, h₁, h₂, h₃, h₄⟩ := tw_of_nfTwin1 h
  have hαβ : ∀ α, NF (p bA 1) α → NF (p bB 1) α → False := fun α hA hB =>
    not_same_alpha (by omega) hA hB h₁ h₂ h₃ h₄
  obtain ⟨X, hX₁, hX₂⟩ := lemmaD cB hαβ h₁ h₂ h₃ h₄
  refine ⟨S ⬝ X ⬝ P, nf_SAB hX₁.2 h₁.2, ?_, ?_⟩
  · exact (towerT_a (c 1) bA (2 * i + 1)).trans (GT.Steps.congApp (GT.Steps.congR hX₁.1) h₁.1)
  · exact (towerT_a (c 1) bB (2 * j + 2)).trans (GT.Steps.congApp (GT.Steps.congR hX₂.1) h₃.1)

/-- **Theorem C58** [kernel] (R60 §1.3): no R56 twin pair (`NfTwin1`) `S U_m b₁`, `S U_n b₂` with `m ≠ n`, for any
`b₁`, `b₂` without the constant `c 2` (in particular any closed ones, `occ2_of_noC`), normal or not. -/
theorem C58 {b₁ b₂ : GT Nat} {m n : Nat} (c₁ : occ2 b₁ = false) (c₂ : occ2 b₂ = false) (hmn : m ≠ n) :
    ¬ NfTwin1 (S ⬝ U m ⬝ b₁) (S ⬝ U n ⬝ b₂) :=
  fun h => not_TW (m + n) (Nat.le_refl _) c₁ c₂ hmn (tw_of_nfTwin1 h)

end Free

/-- **Theorem C58 for closed terms** [kernel]: if the K-free terms `S U_m b₁`, `S U_n b₂` (`U_m = TwinBad.tow m`) have
`C45.GT` copies `x₁`, `x₂` with a common normal form after one free atom, then `m = n`. -/
theorem tower_mixed_not_nfTwin1 {m n : Nat} {b₁ b₂ : Term} {x₁ x₂ : GT Nat} (hmn : m ≠ n)
    (h₁ : TwinKappa.emb (app (app S (TwinBad.tow m)) b₁) = some x₁)
    (h₂ : TwinKappa.emb (app (app S (TwinBad.tow n)) b₂) = some x₂) : ¬ TwinKappa.Free.NfTwin1 x₁ x₂ := by
  obtain ⟨b₁', hb₁, rfl⟩ := TwinBad.emb_S_tow h₁
  obtain ⟨b₂', hb₂, rfl⟩ := TwinBad.emb_S_tow h₂
  exact Free.C58 (Free.occ2_of_noC (TwinEQ.emb_noC hb₁)) (Free.occ2_of_noC (TwinEQ.emb_noC hb₂)) hmn

end TwinTowers
