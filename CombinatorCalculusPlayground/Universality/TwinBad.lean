--! # Stage 513: the bad-state ports of R59 — the tower st-chain table facts
-- R59 (`docs/rta97-r59-recon-2026-12-13.md` §1.1, §1.4(a)) on paper; here in the kernel.
--
-- * **Tower table facts** (`st_tow`, `row5_const`, `st_S_tow_ge5`): `U₀ = S`, `U_{m+1} = S U_m`; `st U_m = min(m, 5)`
--   and row 5 of `HnfAut.tab` is constantly 10, so `st (S U_m b) = 10` for `m ≥ 5` and every `b`.
-- * **The st-chain** (`chain`, `chain_sep`): `(P, Q) ↦ (Q, d(P, Q))` from `(s, d(β, s))`; after 7 steps it is `(34, 34)`
--   for every `β, s` (`chain_plateau`), and two chains of different lengths `m ≠ n` that agree at all 35 start states
--   have `m, n ≥ 5` (`sepCheck_*`, by `decide +kernel`).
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

end TwinBad
