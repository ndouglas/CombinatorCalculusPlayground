import CombinatorCalculusPlayground.Universality.Certificates
import CombinatorCalculusPlayground.Universality.Twins
/-!
# Stage 463: the Phase Theorem for engine streams

On the 2-leaf-layer engine stream `E(s_n) = saw2E y (saw2St s₀ n)` (round length `q`), a spine
`E(s_n) · as` carries the integer *phase* `|as| − q · n`: each round trades one step of `n` for `q`
items. **The Phase Theorem** (`saw2_phase`): given the reading hypothesis `Layer2Slots` and the
shift at every distance `0 < d < q` (`ShiftAll`), convertible engine spines have equal phase,
`|as| + q n' = |as'| + q n`. Its proof recombines three facts: the shift theory refutes a nonzero
residue (`not_joinable_engines`); a zero residue lets the shorter side run `m` rounds
(`saw2Chain`) and peel (`joinable_apps_of_noHnf`) to `E(s_{n+m}) ~ E(s_{n'})`; Theorem S′
(`saw2_no_recurrence`) forces `n + m = n'`.

Consequences: the phase mod `M` (`saw2_phase_mod`) is the invariant the R27 tree automata compute
(notes §53–§55), and convertibility of engine spines is phase equality plus item-wise
convertibility after running the earlier engine forward (`saw2_conv_iff`). The hold-out
(`holdY`, `q = 3`) is the instance (`holdout_phase`).
-/
open Term

/-- The cycle index stays positive along the stream. -/
theorem saw2St_snd_pos {s₀ : Nat × Nat} (h : 1 ≤ s₀.2) (n : Nat) : 1 ≤ (saw2St s₀ n).2 :=
  Nat.le_trans h (saw2St_snd_mono s₀ n)

/-- The shift at every proper distance `0 < d < q`. -/
def ShiftAll (y : Term) (q : Nat) : Prop := ∀ d, 0 < d → d < q → ShiftAt y d

/-- Item-wise joinable argument lists give joinable spines over joinable heads. -/
theorem Joinable.congApps {t t' : Term} (ht : Joinable t t') :
    ∀ {as bs : List Term}, JoinList as bs → Joinable (apps t as) (apps t' bs) := by
  intro as bs h
  induction h generalizing t t' with
  | nil => exact ht
  | cons hab _ ih => exact ih (Joinable.congApp ht hab)

section
variable {y : Term} {l : Term → Term → List Term} {q : Nat} (hR : Layer2Round y l q)
include hR

/-- For `q = 3`, the shift at distance `1` gives the shift at every proper distance
(`2 = 3 − 1` by `shiftAt_symm`). -/
theorem shiftAll_of_q3 (hq : q = 3) (h1 : ShiftAt y 1) : ShiftAll y q := by
  intro d hd0 hdq
  subst hq
  obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
  · exact h1
  · exact shiftAt_symm hR h1 (by decide) (by decide)

/-- The all-distance mismatch gives the shift at every proper distance (`shiftAt_of_mismatch`). -/
theorem shiftAll_of_mismatch (hM : Layer2Mismatch y l q) : ShiftAll y q := by
  intro d hd0 hdq
  obtain ⟨s, hs, hmis⟩ := hM.mismatch d hd0 (by omega)
  exact shiftAt_of_mismatch hR s d hs fun j b j' b' hb hb' =>
    hmis b b' _ _ hb hb' (saw2F_noHnf hR j b) (saw2F_kfree j b hR.kfree)
      (saw2F_noHnf hR j' b') (saw2F_kfree j' b' hR.kfree)

variable (hS : Layer2Slots y l q) (hSh : ShiftAll y q)

include hS in
/-- Engines of the same stream that are convertible are the same engine (Theorem S′, either order). -/
theorem saw2_eq_of_joinable {s₀ : Nat × Nat} {n n' : Nat}
    (h : Joinable (saw2E y (saw2St s₀ n)) (saw2E y (saw2St s₀ n'))) : n = n' := by
  rcases Nat.lt_trichotomy n n' with hlt | heq | hgt
  · obtain ⟨p, rfl⟩ : ∃ p, n' = n + (p + 1) := ⟨n' - n - 1, by omega⟩
    exact absurd h (saw2_no_recurrence hR hS s₀ n (p + 1) (by omega))
  · exact heq
  · obtain ⟨p, rfl⟩ : ∃ p, n = n' + (p + 1) := ⟨n - n' - 1, by omega⟩
    exact absurd h.symm (saw2_no_recurrence hR hS s₀ n' (p + 1) (by omega))

include hS in
/-- The zero-residue case with the left spine the shorter: run the left engine `m` rounds and peel. -/
theorem saw2_phase_le {s₀ : Nat × Nat} {n n' m : Nat} {as as' : List Term}
    (hm : as'.length = as.length + q * m)
    (h : Joinable (apps (saw2E y (saw2St s₀ n)) as) (apps (saw2E y (saw2St s₀ n')) as')) :
    n + m = n' := by
  have hC := ((saw2Chain hR s₀ n m).congApps as).steps
  rw [← apps_append] at hC
  have hJ := (Joinable.of_steps hC).symm.trans h
  have hP := joinable_apps_of_noHnf (saw2E_noHnf hR _) (saw2E_noHnf hR _)
    (by rw [List.length_append, saw2Flat_length hR, hm, Nat.add_comm]) hJ
  exact saw2_eq_of_joinable hR hS hP.1

include hS hSh in
/-- **The Phase Theorem** (generic in `y`): convertible engine spines of one stream have equal
phase, `|as| − q n = |as'| − q n'` (stated without subtraction). -/
theorem saw2_phase {s₀ : Nat × Nat} (h₀ : 1 ≤ s₀.2) (n n' : Nat) (as as' : List Term)
    (h : Joinable (apps (saw2E y (saw2St s₀ n)) as) (apps (saw2E y (saw2St s₀ n')) as')) :
    as.length + q * n' = as'.length + q * n := by
  -- A nonzero residue of the length difference is refuted by the shift theory.
  have hres : (max as.length as'.length - min as.length as'.length) % q = 0 := by
    have hq : 0 < q := Nat.lt_of_lt_of_le (by decide) hR.q2
    generalize hd : (max as.length as'.length - min as.length as'.length) % q = d
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exact h0
    · exfalso
      revert h
      generalize e : saw2St s₀ n = s
      generalize e' : saw2St s₀ n' = s'
      have hb := saw2St_snd_pos h₀ n
      have hb' := saw2St_snd_pos h₀ n'
      rw [e] at hb; rw [e'] at hb'
      rcases s with ⟨j, b⟩; rcases s' with ⟨j', b'⟩
      exact not_joinable_engines hR (hSh d h0 (hd ▸ Nat.mod_lt _ hq)) hb hb' as as' hd
  rcases Nat.le_total as.length as'.length with hle | hle
  · obtain ⟨m, hm⟩ : ∃ m, as'.length = as.length + q * m :=
      ⟨(as'.length - as.length) / q, by
        have := Nat.div_add_mod (as'.length - as.length) q
        rw [show max as.length as'.length - min as.length as'.length = as'.length - as.length by omega]
          at hres
        omega⟩
    have := saw2_phase_le hR hS hm h
    subst this
    rw [hm, Nat.mul_add]; omega
  · obtain ⟨m, hm⟩ : ∃ m, as.length = as'.length + q * m :=
      ⟨(as.length - as'.length) / q, by
        have := Nat.div_add_mod (as.length - as'.length) q
        rw [show max as.length as'.length - min as.length as'.length = as.length - as'.length by omega]
          at hres
        omega⟩
    have := saw2_phase_le hR hS hm h.symm
    subst this
    rw [hm, Nat.mul_add]; omega

include hS hSh in
/-- **The phase mod `M`** (the regular shadow of `saw2_phase`): convertible engine spines agree on
`|as| − q n` modulo every `M`. This residue is what the R27 tree automata track. -/
theorem saw2_phase_mod {s₀ : Nat × Nat} (h₀ : 1 ≤ s₀.2) (n n' : Nat) (as as' : List Term) (M : Nat)
    (h : Joinable (apps (saw2E y (saw2St s₀ n)) as) (apps (saw2E y (saw2St s₀ n')) as')) :
    (as.length + q * n') % M = (as'.length + q * n) % M := by
  rw [saw2_phase hR hS hSh h₀ n n' as as' h]

include hS hSh in
/-- **Phase separation** for the census rows: the bare engines `E(s_n)`, `E(s_{n+p})` are not
convertible when the phase shift `q p` is nonzero modulo some `M`. This is weaker than Theorem S′
(`saw2_no_recurrence`, which needs only `1 ≤ p`); its point is that it is exactly the fact a
phase-tracking automaton mod `M` certifies. -/
theorem saw2_not_joinable_of_phase {s₀ : Nat × Nat} (h₀ : 1 ≤ s₀.2) (n p M : Nat)
    (hM : (q * p) % M ≠ 0) : ¬ Joinable (saw2E y (saw2St s₀ n)) (saw2E y (saw2St s₀ (n + p))) := by
  intro h
  have h' := saw2_phase_mod hR hS hSh h₀ n (n + p) [] [] M h
  simp only [List.length_nil, Nat.zero_add, Nat.mul_add] at h'
  apply hM
  have := Nat.sub_mod_eq_zero_of_mod_eq h'
  rwa [Nat.add_sub_cancel_left] at this

include hS hSh in
/-- **Conversion characterisation** on engine spines (`n ≤ n'`): `E(s_n) · as ~ E(s_{n'}) · as'`
iff the phases agree and, after running `E(s_n)` forward `n' − n` rounds, the arguments are
item-wise convertible. -/
theorem saw2_conv_iff {s₀ : Nat × Nat} (h₀ : 1 ≤ s₀.2) {n n' : Nat} (hnn : n ≤ n') (as as' : List Term) :
    Joinable (apps (saw2E y (saw2St s₀ n)) as) (apps (saw2E y (saw2St s₀ n')) as') ↔
      as'.length = as.length + q * (n' - n) ∧ JoinList (saw2Flat y l s₀ n (n' - n) ++ as) as' := by
  have hC := ((saw2Chain hR s₀ n (n' - n)).congApps as).steps
  rw [← apps_append, show n + (n' - n) = n' by omega] at hC
  constructor
  · intro h
    have hph := saw2_phase hR hS hSh h₀ n n' as as' h
    have hl : as'.length = as.length + q * (n' - n) := by
      have := Nat.mul_le_mul_left q hnn
      rw [Nat.mul_sub]; omega
    have hP := joinable_apps_of_noHnf (saw2E_noHnf hR _) (saw2E_noHnf hR _)
      (by rw [List.length_append, saw2Flat_length hR, hl, Nat.add_comm])
      ((Joinable.of_steps hC).symm.trans h)
    exact ⟨hl, hP.2⟩
  · rintro ⟨-, hJ⟩
    exact (Joinable.of_steps hC).trans (Joinable.congApps ⟨_, Steps.refl _, Steps.refl _⟩ hJ)

end

/-- The hold-out has the shift at every proper distance (its all-distance mismatch). -/
theorem holdShiftAll : ShiftAll holdY 3 := shiftAll_of_mismatch holdRound holdMismatch

/-- **The Phase Theorem for the hold-out** (`holdY`, `q = 3`, stream from `(1, 1)`). -/
theorem holdout_phase (n n' : Nat) (as as' : List Term)
    (h : Joinable (apps (saw2E holdY (saw2St (1, 1) n)) as) (apps (saw2E holdY (saw2St (1, 1) n')) as')) :
    as.length + 3 * n' = as'.length + 3 * n :=
  saw2_phase holdRound holdSlots holdShiftAll (by decide) n n' as as' h
