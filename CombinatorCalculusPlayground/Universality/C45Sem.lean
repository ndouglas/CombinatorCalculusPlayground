--! # Stage 494 (part 2): the semantics of R48's C45 proof — H on {S, Y, Z}-terms, unfolding lemmas Q_r, profiles P_q
-- Terms `Tm = GT Bool`: `Y = c true` is the tracked hole, `Z = c false` an inert constant in H state 10 (the review's
-- I2/M5 variant of the ω-split: other holes become `Z`, no no-hnf reasoning). `Cert t`: `t` reduces to a term in which
-- every `Y` is applied. `Pure t`: `t` has no `Y` (it may contain `Z`).
--
-- * `h`: H's run (`CertAut.hd`), `Y ↦ 1`, `Z ↦ 10`; `srun`: every constant ↦ 10 (R48's ω-state `s(t)`).
-- * **Unfolding lemmas Q_r** for pure terms [kernel], by structural induction from H's preimage table (`preCheck`,
--   `decide`): states 0, 2, 5 are the literals `S`, `S S`, `S (S S)`; 9 is `S u` (`h u = 6`); 8 is `S u` or `S S u`;
--   6 and 7 reduce to `S S u` (mutual induction) with the measure `m` (R48's normal-form index, defined
--   structurally) strictly decreasing.
-- * **Profiles** `P q t`: every application of `t` to pure arguments whose states drive H from `q` to 4 is certified
--   (R48's P_q, stated for all accepting words: the minimal-word reduction is done once, in `profileAt_of_check`).
--   `Profile r`: R48's Profile lemma for state `r` (for every reachable pair `(q, s)` in `PAIRS`).
import CombinatorCalculusPlayground.Universality.C45Core

namespace C45

open GT
open CertAut (hd)

abbrev Tm := GT Bool

/-- the tracked hole. -/
abbrev Y : Tm := .c true
/-- the inert constant standing for the other holes. -/
abbrev Z : Tm := .c false

/-- `t` reduces to a term in which every `Y` is applied. -/
abbrev Cert (t : Tm) : Prop := CertP id t

/-- `t` contains `Y`. -/
def hasY : Tm → Bool
  | .S => false
  | .c b => b
  | .app f x => hasY f || hasY x

/-- `t` has no `Y` (it may contain `Z`). -/
def Pure (t : Tm) : Prop := hasY t = false

/-- the number of `Y` occurrences. -/
def countY : Tm → Nat
  | .S => 0
  | .c b => if b then 1 else 0
  | .app f x => countY f + countY x

/-- H's run: `Y` in state 1, `Z` in state 10. -/
def h : Tm → Nat
  | .S => 0
  | .c b => if b then 1 else 10
  | .app f x => hd (h f) (h x)

/-- the ω-state: every constant in state 10. -/
def srun : Tm → Nat
  | .S => 0
  | .c _ => 10
  | .app f x => hd (srun f) (srun x)

/-- `t` applied to the list `xs`. -/
def apps {α : Type} (t : GT α) : List (GT α) → GT α
  | [] => t
  | x :: xs => apps (.app t x) xs

/-- `S S`. -/
abbrev SS : Tm := .app .S .S

theorem pure_app {f x : Tm} : Pure (.app f x) ↔ Pure f ∧ Pure x := by
  simp only [Pure, hasY, Bool.or_eq_false_iff]

theorem srun_pure : ∀ {t : Tm}, Pure t → srun t = h t
  | .S, _ => rfl
  | .c b, ht => by cases b <;> simp_all [Pure, hasY, srun, h]
  | .app f x, ht => by
    have ⟨hf, hx⟩ := pure_app.mp ht
    simp only [srun, h, srun_pure hf, srun_pure hx]

theorem appliedP_pure : ∀ {t : Tm}, Pure t → AppliedP id t
  | .S, _ => trivial
  | .c b, ht => by cases b <;> simp_all [Pure, hasY, AppliedP]
  | .app f x, ht => by
    have ⟨hf, hx⟩ := pure_app.mp ht
    exact ⟨Or.inr (appliedP_pure hf), appliedP_pure hx⟩

theorem cert_pure {t : Tm} (ht : Pure t) : Cert t := ⟨t, .refl t, appliedP_pure ht⟩

theorem apps_append {α : Type} (t : GT α) (xs ys : List (GT α)) : apps t (xs ++ ys) = apps (apps t xs) ys := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem steps_apps {α : Type} {t t' : GT α} (h : Steps t t') : ∀ xs, Steps (apps t xs) (apps t' xs)
  | [] => h
  | _ :: xs => steps_apps h.congL xs

theorem cert_apps : ∀ {t : Tm} {xs : List Tm}, Cert t → (∀ x ∈ xs, Cert x) → Cert (apps t xs)
  | _, [], ht, _ => ht
  | t, x :: xs, ht, hx => cert_apps (t := .app t x) (xs := xs) (CertP.app ht (hx x (.head _)))
      (fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem cert_apps_pure {t : Tm} {xs : List Tm} (ht : Cert t) (hx : ∀ x ∈ xs, Pure x) : Cert (apps t xs) :=
  cert_apps ht (fun x h => cert_pure (hx x h))

-- ## H's sort-0 table

/-- the sort-0 (pure) states. -/
def S0 : List Nat := [0, 2, 5, 6, 7, 8, 9, 10]

theorem s0Closed : (S0.all fun a => S0.all fun b => S0.contains (hd a b)) = true := by decide +kernel

theorem hd_mem_S0 {a b : Nat} (ha : a ∈ S0) (hb : b ∈ S0) : hd a b ∈ S0 := by
  have := s0Closed
  simp only [List.all_eq_true, List.contains_iff_mem] at this
  exact this a ha b hb

theorem h_mem_S0 : ∀ {t : Tm}, Pure t → h t ∈ S0
  | .S, _ => by decide
  | .c b, ht => by cases b <;> simp_all [Pure, hasY, h, S0]
  | .app f x, ht => by
    have ⟨hf, hx⟩ := pure_app.mp ht
    exact hd_mem_S0 (h_mem_S0 hf) (h_mem_S0 hx)

/-- the preimage table of H's sort-0 states (R48 (T3)). -/
def preOK (a b : Nat) : Bool :=
  let r := hd a b
  (r != 0) && (r != 2 || (a == 0 && b == 0)) && (r != 5 || (a == 0 && b == 2)) && (r != 9 || (a == 0 && b == 6)) &&
  (r != 6 || ((a == 2 && (b == 0 || b == 6)) || (a == 7 && b == 0))) &&
  (r != 7 || ((a == 2 && (b == 2 || b == 7)) || (a == 6 && b == 0))) &&
  (r != 8 || ((a == 0 && (b == 5 || b == 7 || b == 8 || b == 9 || b == 10)) || (a == 2 && (b == 5 || b == 8 || b == 9))))

theorem preCheck : (S0.all fun a => S0.all fun b => preOK a b) = true := by decide +kernel

theorem pre {f x : Tm} (hf : Pure f) (hx : Pure x) : preOK (h f) (h x) = true := by
  have := preCheck
  simp only [List.all_eq_true] at this
  exact this _ (h_mem_S0 hf) _ (h_mem_S0 hx)

theorem h_c {b : Bool} (hp : Pure (.c b)) : h (.c b) = 10 := by
  cases b <;> simp_all [Pure, hasY, h]

/-- **Q_0**: the only pure term in state 0 is `S`. -/
theorem q0 : ∀ {t : Tm}, Pure t → h t = 0 → t = .S
  | .S, _, _ => rfl
  | .c b, hp, h0 => by rw [h_c hp] at h0; cases h0
  | .app f x, hp, h0 => by
    have ⟨hf, hx⟩ := pure_app.mp hp
    have := pre hf hx
    simp only [h] at h0
    simp [preOK, h0] at this

/-- **Q_2**: the only pure term in state 2 is `S S`. -/
theorem q2 : ∀ {t : Tm}, Pure t → h t = 2 → t = SS
  | .S, _, h0 => by cases h0
  | .c b, hp, h0 => by rw [h_c hp] at h0; cases h0
  | .app f x, hp, h0 => by
    have ⟨hf, hx⟩ := pure_app.mp hp
    have := pre hf hx
    simp only [h] at h0
    simp only [preOK, h0] at this
    simp at this
    rw [q0 hf this.1, q0 hx this.2]

/-- **Q_5**: the only pure term in state 5 is `S (S S)`. -/
theorem q5 : ∀ {t : Tm}, Pure t → h t = 5 → t = .app .S SS
  | .S, _, h0 => by cases h0
  | .c b, hp, h0 => by rw [h_c hp] at h0; cases h0
  | .app f x, hp, h0 => by
    have ⟨hf, hx⟩ := pure_app.mp hp
    have := pre hf hx
    simp only [h] at h0
    simp only [preOK, h0] at this
    simp at this
    rw [q0 hf this.1, q2 hx this.2]

/-- **Q_9**: a pure term in state 9 is `S u` with `h u = 6`. -/
theorem q9 : ∀ {t : Tm}, Pure t → h t = 9 → ∃ u, t = .app .S u ∧ Pure u ∧ h u = 6
  | .S, _, h0 => by cases h0
  | .c b, hp, h0 => by rw [h_c hp] at h0; cases h0
  | .app f x, hp, h0 => by
    have ⟨hf, hx⟩ := pure_app.mp hp
    have := pre hf hx
    simp only [h] at h0
    simp only [preOK, h0] at this
    simp at this
    exact ⟨x, by rw [q0 hf this.1], hx, this.2⟩

/-- **Q_8**: a pure term in state 8 is `S u` (`h u ∈ {5,7,8,9,10}`) or `S S u` (`h u ∈ {5,8,9}`). -/
theorem q8 : ∀ {t : Tm}, Pure t → h t = 8 →
    (∃ u, t = .app .S u ∧ Pure u ∧ (h u = 5 ∨ h u = 7 ∨ h u = 8 ∨ h u = 9 ∨ h u = 10)) ∨
    (∃ u, t = .app SS u ∧ Pure u ∧ (h u = 5 ∨ h u = 8 ∨ h u = 9))
  | .S, _, h0 => by cases h0
  | .c b, hp, h0 => by rw [h_c hp] at h0; cases h0
  | .app f x, hp, h0 => by
    have ⟨hf, hx⟩ := pure_app.mp hp
    have := pre hf hx
    simp only [h] at h0
    simp only [preOK, h0] at this
    simp at this
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨x, by rw [q0 hf h1], hx, by rcases h2 with (((e|e)|e)|e)|e <;> simp only [e] <;> decide⟩
    · exact Or.inr ⟨x, by rw [q2 hf h1], hx, by rcases h2 with (e|e)|e <;> simp only [e] <;> decide⟩

/-- R48's normal-form index, structurally: `m (S S x) = m x + 1`, `m (f S) = m f + 1`. -/
def m : Tm → Nat
  | .app f x => if f = SS then m x + 1 else if x = .S then m f + 1 else 0
  | _ => 0

theorem m_SS (x : Tm) : m (.app SS x) = m x + 1 := by simp [m]

theorem m_appS_le (v : Tm) : m (.app v .S) ≤ m v + 1 := by
  by_cases hv : v = SS
  · subst hv; simp [m]
  · simp [m, hv]

theorem m_appS {f : Tm} (hf : f ≠ SS) : m (.app f .S) = m f + 1 := by simp [m, hf]

theorem hd_2_0 : hd 2 0 = 6 := by decide
theorem hd_7_0 : hd 7 0 = 6 := by decide
theorem hd_2_2 : hd 2 2 = 7 := by decide
theorem hd_6_0 : hd 6 0 = 7 := by decide
theorem hd_0_0 : hd 0 0 = 2 := by decide

/-- the S-step `S S u S ⟶ S S (u S)`. -/
theorem step_SSuS (u : Tm) : Step (.app (.app SS u) .S) (.app SS (.app u .S)) := .S_red _ _ _

/-- **Q_6 and Q_7** (mutual): a pure term in state 6 (7) reduces to `S S u` with `h u ∈ {0, 6}` (`{2, 7}`), and the
index `m` drops. -/
theorem q67 : ∀ (t : Tm), Pure t →
    (h t = 6 → ∃ u, Steps t (.app SS u) ∧ Pure u ∧ (h u = 0 ∨ h u = 6) ∧ m u < m t) ∧
    (h t = 7 → ∃ u, Steps t (.app SS u) ∧ Pure u ∧ (h u = 2 ∨ h u = 7) ∧ m u < m t)
  | .S, _ => ⟨fun h0 => (by cases h0), fun h0 => (by cases h0)⟩
  | .c b, hp => ⟨fun h0 => (by rw [h_c hp] at h0; cases h0), fun h0 => (by rw [h_c hp] at h0; cases h0)⟩
  | .app f x, hp => by
    have ⟨hf, hx⟩ := pure_app.mp hp
    have hpre := pre hf hx
    have ih := q67 f hf
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · simp only [h] at h0
      simp only [preOK, h0] at hpre
      simp at hpre
      rcases hpre with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl := q2 hf h1
        exact ⟨x, .refl _, hx, h2, by rw [m_SS]; omega⟩
      · obtain rfl := q0 hx h2
        obtain ⟨u, hs, hu, hu2, hm⟩ := ih.2 h1
        have hne : f ≠ SS := by intro e; subst e; revert h1; decide
        refine ⟨.app u .S, hs.congL.trans (.single (step_SSuS u)), pure_app.mpr ⟨hu, rfl⟩, ?_, ?_⟩
        · simp only [h]; rcases hu2 with e | e <;> rw [e] <;> decide
        · have := m_appS_le u; rw [m_appS hne]; omega
    · simp only [h] at h0
      simp only [preOK, h0] at hpre
      simp at hpre
      rcases hpre with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain rfl := q2 hf h1
        exact ⟨x, .refl _, hx, h2, by rw [m_SS]; omega⟩
      · obtain rfl := q0 hx h2
        obtain ⟨u, hs, hu, hu2, hm⟩ := ih.1 h1
        have hne : f ≠ SS := by intro e; subst e; revert h1; decide
        refine ⟨.app u .S, hs.congL.trans (.single (step_SSuS u)), pure_app.mpr ⟨hu, rfl⟩, ?_, ?_⟩
        · simp only [h]; rcases hu2 with e | e <;> rw [e] <;> decide
        · have := m_appS_le u; rw [m_appS hne]; omega

end C45
