import CombinatorCalculusPlayground.Universality.HnfAut
import CombinatorCalculusPlayground.Universality.Descent

/-!
# Stage 550: BEKW Question 10 in the kernel — `q10_iff : st t = 34 ↔ NoHnf t` for K-free `t`

Barendregt, Endrullis, Klop and Waldmann, *Dance of the Starlings* (2017), Question 10: does every K-free term
whose state in their 35-state automaton (Fig. 14, `HnfAut.tab` as transcribed in R32) is not 34 ("∞") have a head
normal form? `HnfAut.noHnf_of_st` is the easy half (state 34 ⇒ no hnf). This file proves the other half, relative
to **exactly the external hypotheses of Theorem B** (`items_unbounded_of_noHnf`, `Descent.lean`), passed as
hypotheses, never as axioms:

* `O : HnfOracle` — an hnf oracle on K-free terms (decides head normalisation, with its specification); one exists
  classically (`probes/lean_checks/OracleNonempty.lean`, a meta-level check using choice, via
  `headSteps_of_hnf`), nothing here chooses. Before the Stage 550 fix the oracle's specification ranged over all
  terms and the type was empty (`HnfOracleAll.empty`), so this file's first version was vacuous (review B1);
* `htop : TopTerm` — top termination (Waldmann 1998): the root steps of a K-free head-divergent engine stop;
* `h14 : ∀ t, KFree t → ¬ ArgSpiral t` — BEKW Theorem 14 (Waldmann 2000): no K-free term reduces to itself
  applied to further arguments.

**Automaton half** [kernel, by `decide`]: a rank `r` on the 35 states strictly increases along every transition
`d p c ≠ 34`, except the single loop `d 13 0 = 13` (`rankCheck_ok`); no transition yields state 0
(`zeroCheck_ok`); row 34 is constantly 34 (`row34Check_ok`).

**Stream half** (`st_eng_eq_34`) [kernel, given `h14`]: along a permanent stream `E_k ⟶* E_{k+1} c_{k+1}`
(`IsStream`, `ItemGrowth.lean`) the states satisfy `st E_k = d (st E_{k+1}) (st c_{k+1})`. If `st E_0 ≠ 34` no
engine is in state 34 (row 34), so the ranks `r (st E_k)` never increase; they are eventually constant, hence
eventually every step is the loop `d 13 0 = 13`, i.e. every later item is in state 0, i.e. is `S`. The items are
then bounded, against `IsStream.items_unbounded` (Theorem B).

**Composition** (`q10_terms`, `q10_head`, `q10_iff`) [kernel, modulo `O`, `htop`, `h14`]: every K-free no-hnf term
is the engine `E_0` of such a stream (`exists_stream`, from `O` and `htop`), so it is in state 34.

What this answers: the transcribed 35-state table recognises exactly the K-free hnf terms, so (modulo the three
hypotheses) head normalisation of K-free terms is decidable in linear time. That it answers BEKW's *printed*
Fig. 14 needs the transcription (rows 22–33 and ∞ hand-copied, R32) to be exact (R80 review m2).

Not formalised: the "deep-equal ⇒ INF-equal" direction of R80 (paper; its converse is C91, a conjecture). The
controls at the end are `decide` facts on single terms.
-/

set_option autoImplicit false

open Term

namespace Q10

/-- the rank of each of the 35 states (index = state). -/
def rk : List Nat := [0, 1, 1, 1, 1, 1, 2, 1, 3, 2, 5, 3, 1, 4, 2, 1, 2, 4, 2, 1, 5, 1, 5, 7, 6, 6, 2, 1, 2, 5, 4,
  2, 2, 2, 0]

/-- the rank of a state. -/
def r (s : Nat) : Nat := rk.getD s 0

/-- the rank grows along every non-34 transition, except the loop `d 13 0 = 13`. -/
def rankCheck : Bool :=
  HnfAut.allBelow 35 fun p => HnfAut.allBelow 35 fun c =>
    (HnfAut.d p c == 34) || decide (r p < r (HnfAut.d p c)) || ((p == 13) && (c == 0))

/-- **the rank check** [kernel]. -/
theorem rankCheck_ok : rankCheck = true := by decide

/-- no transition yields state 0. -/
def zeroCheck : Bool := HnfAut.allBelow 35 fun p => HnfAut.allBelow 35 fun c => HnfAut.d p c != 0

/-- **no transition yields state 0** [kernel]. -/
theorem zeroCheck_ok : zeroCheck = true := by decide

/-- row 34 is constantly 34. -/
def row34Check : Bool := HnfAut.allBelow 35 fun c => HnfAut.d 34 c == 34

/-- **row 34 is constantly 34** [kernel]. -/
theorem row34Check_ok : row34Check = true := by decide

/-- **the loop** [kernel]: `d 13 0 = 13`. -/
theorem d_13_0 : HnfAut.d 13 0 = 13 := by decide

theorem d34 (c : Nat) (hc : c < 35) : HnfAut.d 34 c = 34 := by
  have := HnfAut.allBelow_spec row34Check_ok hc
  simpa using this

/-- **the rank step** [kernel]: a non-34 transition raises the rank, or it is the loop `d 13 0`. -/
theorem rank_step (p c : Nat) (hp : p < 35) (hc : c < 35) (h : HnfAut.d p c ≠ 34) :
    r p < r (HnfAut.d p c) ∨ (p = 13 ∧ c = 0) := by
  have h1 := HnfAut.allBelow_spec (HnfAut.allBelow_spec rankCheck_ok hp) hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  rcases h1 with (h1 | h1) | h1
  · exact absurd h1 h
  · exact Or.inl h1
  · exact Or.inr h1

theorem st_ne_zero_app (a b : Term) : HnfAut.st (app a b) ≠ 0 := by
  have h1 := HnfAut.allBelow_spec (HnfAut.allBelow_spec zeroCheck_ok (HnfAut.st_lt a)) (HnfAut.st_lt b)
  simp only [bne_iff_ne] at h1
  simpa [HnfAut.st] using h1

/-- **state 0 is `S` alone** [kernel]. -/
theorem eq_S_of_st_zero (t : Term) (h : HnfAut.st t = 0) : t = S := by
  cases t with
  | S => rfl
  | K => simp [HnfAut.st] at h
  | app a b => exact absurd h (st_ne_zero_app a b)

/-- partial sums of item sizes, plus one. -/
def pref (c : Nat → Term) : Nat → Nat
  | 0 => leafCount (c 0) + 1
  | n + 1 => pref c n + leafCount (c (n + 1))

theorem pref_bound (c : Nat → Term) : ∀ n j, j ≤ n → leafCount (c j) ≤ pref c n ∧ 1 ≤ pref c n := by
  intro n
  induction n with
  | zero =>
    intro j hj
    cases j with
    | zero => exact ⟨Nat.le_succ _, Nat.succ_le_succ (Nat.zero_le _)⟩
    | succ j => exact absurd hj (Nat.not_succ_le_zero _)
  | succ n ih =>
    intro j hj
    show _ ≤ pref c n + leafCount (c (n + 1)) ∧ 1 ≤ pref c n + leafCount (c (n + 1))
    rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
    · have h1 := (ih j (Nat.le_of_lt_succ hj')).1
      have h2 := (ih j (Nat.le_of_lt_succ hj')).2
      exact ⟨Nat.le_trans h1 (Nat.le_add_right _ _), Nat.le_trans h2 (Nat.le_add_right _ _)⟩
    · have : j = n + 1 := Nat.le_antisymm hj hj'
      subst this
      have h2 := (ih 0 (Nat.zero_le _)).2
      exact ⟨Nat.le_add_left _ _, Nat.le_trans h2 (Nat.le_add_right _ _)⟩

/-- **items that are eventually all `S` are bounded** [kernel]. -/
theorem bound_of_eventually_S (c : Nat → Term) (K : Nat) (hK : ∀ j, K ≤ j → c (j + 1) = S) :
    ∃ N, ∀ k, leafCount (c k) ≤ N := by
  refine ⟨pref c K, fun k => ?_⟩
  rcases Nat.lt_or_ge k (K + 1) with hk' | hk'
  · exact (pref_bound c K k (Nat.le_of_lt_succ hk')).1
  · cases k with
    | zero => exact absurd hk' (Nat.not_succ_le_zero _)
    | succ j =>
      rw [hK j (Nat.le_of_succ_le_succ hk')]
      exact (pref_bound c K 0 (Nat.zero_le _)).2

/-- **Q10 for stream engines** [kernel, given `h14` = BEKW Theorem 14, Waldmann 2000]: the engine of a K-free
permanent stream is in state 34. -/
theorem st_eng_eq_34 {G b c : Nat → Term} (h : IsStream G b c) (hk : KFree (eng G b 0))
    (h14 : ∀ t, KFree t → ¬ ArgSpiral t) : HnfAut.st (eng G b 0) = 34 := by
  have hkE : ∀ k, KFree (eng G b k) := by
    intro k
    have hs := (h.headSteps 0 k).steps
    rw [Nat.zero_add] at hs
    exact KFree.of_subterm (Subterm.apps _ _) (hk.of_steps hs)
  have hstep : ∀ k, (eng G b k) ⟶* app (eng G b (k + 1)) (c (k + 1)) := fun k => (h k).headSteps.steps
  -- the backward chain of states
  let s : Nat → Nat := fun k => HnfAut.st (eng G b k)
  have hchain : ∀ k, s k = HnfAut.d (s (k + 1)) (HnfAut.st (c (k + 1))) := by
    intro k
    have := HnfAut.st_steps (hkE k) (hstep k)
    simp only [HnfAut.st] at this
    exact this.symm
  rcases Nat.decEq (s 0) 34 with h0 | h0
  case isTrue => exact h0
  exfalso
  have hne : ∀ k, s k ≠ 34 := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro hk34
      apply ih
      rw [hchain k, hk34]
      exact d34 _ (HnfAut.st_lt _)
  have hmono : ∀ k, r (s (k + 1)) < r (s k) ∨ (s (k + 1) = 13 ∧ HnfAut.st (c (k + 1)) = 0) := by
    intro k
    have h2 := rank_step (s (k + 1)) (HnfAut.st (c (k + 1))) (HnfAut.st_lt _) (HnfAut.st_lt _)
      (by rw [← hchain k]; exact hne k)
    rw [← hchain k] at h2
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr h2
  -- the ranks never increase
  have hle : ∀ k, r (s (k + 1)) ≤ r (s k) := by
    intro k
    rcases hmono k with h2 | ⟨h2, _⟩
    · exact Nat.le_of_lt h2
    · rename_i h3
      have : s k = 13 := by rw [hchain k, h2, h3]; decide
      rw [h2, this]
      exact Nat.le_refl _
  have hbound := bound_of_eventually_S c
  -- strong induction on the rank: once it stops falling, every later item is `S`
  have key : ∀ n k, r (s k) ≤ n → False := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro k hkn
      have hall : ∀ j, r (s (k + j)) = r (s k) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ihj =>
          have h3 := hle (k + j)
          rw [← Nat.add_assoc] at *
          rcases Nat.lt_or_ge (r (s (k + j + 1))) (r (s k)) with h4 | h4
          · exact (ih (r (s (k + j + 1))) (by omega) (k + j + 1) (Nat.le_refl _)).elim
          · omega
      have hS : ∀ j, k ≤ j → c (j + 1) = S := by
        intro j hj
        obtain ⟨i, rfl⟩ : ∃ i, j = k + i := ⟨j - k, by omega⟩
        rcases hmono (k + i) with h5 | ⟨_, h5⟩
        · have e1 := hall (i + 1); have e2 := hall i
          rw [← Nat.add_assoc] at e1; omega
        · exact eq_S_of_st_zero _ h5
      exact IsStream.items_unbounded h hk h14 (hbound k hS)
  exact key (r (s 0)) 0 (Nat.le_refl _)

/-- **Q10, no-hnf half** [kernel, modulo Theorem B's external hypotheses: the hnf oracle `O`, top termination
`htop` (Waldmann 1998), BEKW Theorem 14 `h14` (Waldmann 2000)]: a K-free term without hnf is in state 34. The
link "no hnf ⇒ engine of a stream" is the tracked `exists_stream`. -/
theorem q10_terms (O : HnfOracle) (htop : TopTerm) (h14 : ∀ t, KFree t → ¬ ArgSpiral t)
    {t : Term} (hk : KFree t) (hn : NoHnf t) : HnfAut.st t = 34 := by
  obtain ⟨G, b, c, hs, h0, _, _⟩ := exists_stream O htop hk hn
  have := st_eng_eq_34 hs (h0 ▸ hk) h14
  rwa [h0] at this

/-- **BEKW Question 10** [kernel, modulo `O`, `htop` (Waldmann 1998), `h14` (Waldmann 2000)]: a K-free term not in
state 34 head-reduces to a head normal form. (The oracle supplies the hnf; no classical choice.) -/
theorem q10_head (O : HnfOracle) (htop : TopTerm) (h14 : ∀ t, KFree t → ¬ ArgSpiral t)
    {t : Term} (hk : KFree t) (hst : HnfAut.st t ≠ 34) :
    ∃ w, HeadSteps t w ∧ spineLength w ≤ 2 := by
  cases hO : O.hnf t with
  | some w => exact ⟨w, O.some_spec hk hO⟩
  | none => exact absurd (q10_terms O htop h14 hk (O.none_spec hk hO)) hst

/-- **Q10 as an iff** [kernel, modulo `O`, `htop` (top termination, Waldmann 1998), `h14` (BEKW Theorem 14,
Waldmann 2000) — exactly Theorem B's hypotheses]: a K-free term is in state 34 iff it has no head normal form. -/
theorem q10_iff (O : HnfOracle) (htop : TopTerm) (h14 : ∀ t, KFree t → ¬ ArgSpiral t)
    {t : Term} (hk : KFree t) : HnfAut.st t = 34 ↔ NoHnf t :=
  ⟨HnfAut.noHnf_of_st hk, q10_terms O htop h14 hk⟩

/-! ## Controls [kernel, `decide`] -/

/-- `S S S S` (head-reduces to the hnf `S S (S S)`) is in state 11, not 34. -/
theorem ctl_SSSS : HnfAut.st (app (app (app S S) S) S) = 11 := by decide

/-- `S S S (S S S)` (head-reduces to the hnf `S (S S S) (S (S S S))`) is in state 22, not 34. -/
theorem ctl_SSS_SSS : HnfAut.st (app (app (app S S) S) (app (app S S) S)) = 22 := by decide

/-- `S S S (S (S S)) (S S)` — the R80 review's term with an infinite hnf-only path in its INF (states 23 / 24 along
it) — is in state 24, not 34: it has an hnf (four head steps reach `S (y W) (W (y W))`, `y = S S`,
`W = S (S (S S)) y`). -/
theorem ctl_review : HnfAut.st (app (app (app (app S S) S) (app S (app S S))) (app S S)) = 24 := by decide

/-- `S (S S S) S (S S S)`, the first of the 4,092, is in state 34 — and has no hnf (`HnfAut.noHnf_of_st`). -/
theorem ctl_noHnf : HnfAut.st (app (app (app S (app (app S S) S)) S) (app (app S S) S)) = 34 := by decide

end Q10
