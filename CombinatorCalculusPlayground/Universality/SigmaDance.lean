--! # The σ₁ dance pinned (Stage 401)
-- Stage 399c found the one irregular lead of the fate census — `w_k (S (C S C)) S` halts on an
-- irregular set of k — and Stage 400 decoded its run as integer arithmetic. This module pins that
-- decoding as {S,C} reduction theorems, uniform in every parameter.
import CombinatorCalculusPlayground.Universality.SCDecidability

-- ### Stage 401: THE σ₁ DANCE PINNED — numerals rotate, triples count down, F is simulated.
-- With `N_j = (C C)^j S` (`scNum j`, the all-σ₁ word `scWord S (replicate j false)`):
--  · THE ROTATOR LAW `N_{j+1} a b ⟶² a b N_j` (`sc_num_rotator`, under riders `sc_num_rotate`);
--  · THE TRIPLE COUNTDOWN `N_{p+m} N_{q+m} N_{s+m} R ⟶^{6m} N_p N_q N_s R` (`sc_triple_countdown`)
--    and its three stopping forms, assembled as `sc_triple_T`: `N_p N_q N_s R ⟶* S N_x N_y R`
--    with `(x, y) = scT p q s` (subtract the minimum, drop it);
--  · THE ENTRY `N_{k+3} (S (C S C)) S ⟶^13 S N_{k+2} N_{k+1} N_{k+1} N_k` (`sc_dance_entry`);
--  · THE MACRO MAP F's four cases (`sc_dance_AA`, `sc_dance_AZ`, `sc_dance_ZZ`, `sc_dance_ZA`),
--    with exact step counts, and the one-step simulation `sc_dance_F_stepN`;
--  · THE ORBIT: every F-orbit avoiding the degenerate `(a = 0, d = 0)` states is a reduction
--    (`sc_dance_orbit`), so the whole phase 1 run is `sc_dance_run`; the integer map reproduces
--    the Stage 400 halting prediction (`#guard`s below).

/-- The numeral `N_j = (C C)^j S`. -/
def scNum : Nat → SCTerm
  | 0 => .S
  | j + 1 => .app (.app .C .C) (scNum j)

/-- Numerals are the all-σ₁ words over `S`. -/
theorem scNum_eq_scWord : ∀ j, scNum j = scWord .S (List.replicate j false)
  | 0 => rfl
  | j + 1 => by
      show SCTerm.app (.app .C .C) (scNum j) =
        SCTerm.app (.app .C .C) (scWord .S (List.replicate j false))
      rw [scNum_eq_scWord j]

/-- One S-fire at the head of a spine. -/
theorem sc_S_fire (f g x : SCTerm) (R : List SCTerm) :
    RS.SC.StepsN 1 (scAppList .S (f :: g :: x :: R)) (scAppList f (x :: .app g x :: R)) := by
  show RS.SC.StepsN 1 (scAppList (.app (.app (.app .S f) g) x) R)
    (scAppList (.app (.app f x) (.app g x)) R)
  exact scStepsN_appList R (RS.StepsN.tail (SCStep.S_red f g x) (@RS.StepsN.refl RS.SC _))

/-- One C-fire at the head of a spine. -/
theorem sc_C_fire (f g x : SCTerm) (R : List SCTerm) :
    RS.SC.StepsN 1 (scAppList .C (f :: g :: x :: R)) (scAppList f (x :: g :: R)) := by
  show RS.SC.StepsN 1 (scAppList (.app (.app (.app .C f) g) x) R)
    (scAppList (.app (.app f x) g) R)
  exact scStepsN_appList R (RS.StepsN.tail (SCStep.C_red f g x) (@RS.StepsN.refl RS.SC _))

/-- **THE ROTATOR LAW**: a numeral with two arguments is a decrementing rotator,
`N_{j+1} a b → C a N_j b → a b N_j`. -/
theorem sc_num_rotator (j : Nat) (a b : SCTerm) :
    RS.SC.StepsN 2 (.app (.app (scNum (j + 1)) a) b) (.app (.app a b) (scNum j)) :=
  RS.StepsN.tail (SCStep.appL (SCStep.C_red .C (scNum j) a))
    (RS.StepsN.tail (SCStep.C_red a (scNum j) b) (@RS.StepsN.refl RS.SC _))

/-- The rotator law under any list of further arguments. -/
theorem sc_num_rotate (j : Nat) (a b : SCTerm) (R : List SCTerm) :
    RS.SC.StepsN 2 (scAppList (scNum (j + 1)) (a :: b :: R)) (scAppList a (b :: scNum j :: R)) :=
  scStepsN_appList R (sc_num_rotator j a b)

/-- Three rotations lower a numeral triple by one. -/
theorem sc_triple_step (p q s : Nat) (R : List SCTerm) :
    RS.SC.StepsN 6 (scAppList (scNum (p + 1)) (scNum (q + 1) :: scNum (s + 1) :: R))
      (scAppList (scNum p) (scNum q :: scNum s :: R)) :=
  (sc_num_rotate p _ _ R).trans ((sc_num_rotate q _ _ R).trans (sc_num_rotate s _ _ R))

/-- **THE TRIPLE COUNTDOWN**: `N_{p+m} N_{q+m} N_{s+m} R ⟶^{6m} N_p N_q N_s R`. -/
theorem sc_triple_countdown (p q s : Nat) (R : List SCTerm) : ∀ m : Nat,
    RS.SC.StepsN (6 * m) (scAppList (scNum (p + m)) (scNum (q + m) :: scNum (s + m) :: R))
      (scAppList (scNum p) (scNum q :: scNum s :: R))
  | 0 => @RS.StepsN.refl RS.SC _
  | m + 1 => by
      have h := (sc_triple_step (p + m) (q + m) (s + m) R).trans (sc_triple_countdown p q s R m)
      rw [show 6 * (m + 1) = 6 + 6 * m from by omega]
      exact h

/-- Stopping form, minimum first: `N_m N_{m+x} N_{m+y} R ⟶^{6m} S N_x N_y R`. -/
theorem sc_triple_first (m x y : Nat) (R : List SCTerm) :
    RS.SC.StepsN (6 * m) (scAppList (scNum m) (scNum (m + x) :: scNum (m + y) :: R))
      (scAppList .S (scNum x :: scNum y :: R)) := by
  have h := sc_triple_countdown 0 x y R m
  rw [Nat.zero_add, Nat.add_comm x m, Nat.add_comm y m] at h
  exact h

/-- Stopping form, minimum second: `N_{m+x+1} N_m N_{m+y} R ⟶^{6m+2} S N_y N_x R`. -/
theorem sc_triple_second (m x y : Nat) (R : List SCTerm) :
    RS.SC.StepsN (6 * m + 2) (scAppList (scNum (m + x + 1)) (scNum m :: scNum (m + y) :: R))
      (scAppList .S (scNum y :: scNum x :: R)) := by
  have h := (sc_triple_countdown (x + 1) 0 y R m).trans (sc_num_rotate x _ _ R)
  rw [Nat.zero_add, show x + 1 + m = m + x + 1 from by omega, Nat.add_comm y m] at h
  exact h

/-- Stopping form, minimum third: `N_{m+x+1} N_{m+y+1} N_m R ⟶^{6m+4} S N_x N_y R`. -/
theorem sc_triple_third (m x y : Nat) (R : List SCTerm) :
    RS.SC.StepsN (6 * m + 4) (scAppList (scNum (m + x + 1)) (scNum (m + y + 1) :: scNum m :: R))
      (scAppList .S (scNum x :: scNum y :: R)) := by
  have h := (sc_triple_countdown (x + 1) (y + 1) 0 R m).trans
    ((sc_num_rotate x _ _ R).trans (sc_num_rotate y _ _ R))
  rw [Nat.zero_add, show x + 1 + m = m + x + 1 from by omega,
    show y + 1 + m = m + y + 1 from by omega] at h
  exact h

/-- The triple countdown's result: subtract the minimum, drop it (the head-decremented order). -/
def scT (p q s : Nat) : Nat × Nat :=
  if p ≤ q then (if p ≤ s then (q - p, s - p) else (p - s - 1, q - s - 1))
  else (if q ≤ s then (s - q, p - q - 1) else (p - s - 1, q - s - 1))

/-- The triple countdown's exact length. -/
def scTSteps (p q s : Nat) : Nat :=
  if p ≤ q then (if p ≤ s then 6 * p else 6 * s + 4)
  else (if q ≤ s then 6 * q + 2 else 6 * s + 4)

/-- **THE TRIPLE COUNTDOWN, CLOSED**: `N_p N_q N_s R ⟶^{scTSteps} S N_x N_y R`, `(x, y) = scT p q s`. -/
theorem sc_triple_T (p q s : Nat) (R : List SCTerm) :
    RS.SC.StepsN (scTSteps p q s) (scAppList (scNum p) (scNum q :: scNum s :: R))
      (scAppList .S (scNum (scT p q s).1 :: scNum (scT p q s).2 :: R)) := by
  unfold scT scTSteps
  match Nat.decLe p q, Nat.decLe p s, Nat.decLe q s with
  | isTrue h1, isTrue h2, _ =>
      rw [if_pos h1, if_pos h1, if_pos h2, if_pos h2]
      obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h1
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h2
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
      exact sc_triple_first p x y R
  | isTrue h1, isFalse h2, _ =>
      rw [if_pos h1, if_pos h1, if_neg h2, if_neg h2]
      obtain ⟨x, rfl⟩ : ∃ x, p = s + x + 1 := ⟨p - s - 1, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, q = s + y + 1 := ⟨q - s - 1, by omega⟩
      rw [show s + x + 1 - s - 1 = x from by omega, show s + y + 1 - s - 1 = y from by omega]
      exact sc_triple_third s x y R
  | isFalse h1, _, isTrue h3 =>
      rw [if_neg h1, if_neg h1, if_pos h3, if_pos h3]
      obtain ⟨x, rfl⟩ : ∃ x, p = q + x + 1 := ⟨p - q - 1, by omega⟩
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h3
      rw [Nat.add_sub_cancel_left, show q + x + 1 - q - 1 = x from by omega]
      exact sc_triple_second q x y R
  | isFalse h1, _, isFalse h3 =>
      rw [if_neg h1, if_neg h1, if_neg h3, if_neg h3]
      obtain ⟨x, rfl⟩ : ∃ x, p = s + x + 1 := ⟨p - s - 1, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y, q = s + y + 1 := ⟨q - s - 1, by omega⟩
      rw [show s + x + 1 - s - 1 = x from by omega, show s + y + 1 - s - 1 = y from by omega]
      exact sc_triple_third s x y R

/-- **THE ENTRY**: `N_{k+3} (S (C S C)) S ⟶^13 S N_{k+2} N_{k+1} N_{k+1} N_k`. -/
theorem sc_dance_entry (k : Nat) :
    RS.SC.StepsN 13 (.app (.app (scNum (k + 3)) (.app .S (.app (.app .C .S) .C))) .S)
      (scAppList .S [scNum (k + 2), scNum (k + 1), scNum (k + 1), scNum k]) := by
  have e1 := sc_num_rotate (k + 2) (.app .S (.app (.app .C .S) .C)) .S []
  have e2 := sc_S_fire (.app (.app .C .S) .C) .S (scNum (k + 2)) []
  have e3 := sc_C_fire .S .C (scNum (k + 2)) [.app .S (scNum (k + 2))]
  have e4 := sc_S_fire (scNum (k + 2)) .C (.app .S (scNum (k + 2))) []
  have e5 := sc_num_rotate (k + 1) (.app .S (scNum (k + 2))) (.app .C (.app .S (scNum (k + 2)))) []
  have e6 := sc_S_fire (scNum (k + 2)) (.app .C (.app .S (scNum (k + 2)))) (scNum (k + 1)) []
  have e7 := sc_num_rotate (k + 1) (scNum (k + 1))
    (.app (.app .C (.app .S (scNum (k + 2)))) (scNum (k + 1))) []
  have e8 := sc_num_rotate k (.app (.app .C (.app .S (scNum (k + 2)))) (scNum (k + 1)))
    (scNum (k + 1)) []
  have e9 := sc_C_fire (.app .S (scNum (k + 2))) (scNum (k + 1)) (scNum (k + 1)) [scNum k]
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans e9)))))))

/-- A dance state `S N_a N_b N_c N_d R`. -/
def scDance (a b c d : Nat) (R : List SCTerm) : SCTerm :=
  scAppList .S (scNum a :: scNum b :: scNum c :: scNum d :: R)

/-- **F, case a, b ≥ 1**: `S N_{a+1} N_{b+1} N_{c+1} N_d ⟶ S N_x N_y N_c N_d`, `(x, y) = T(a, b, c)`. -/
theorem sc_dance_AA (a b c d : Nat) (R : List SCTerm) :
    RS.SC.StepsN (9 + scTSteps a b c) (scDance (a + 1) (b + 1) (c + 1) d R)
      (scDance (scT a b c).1 (scT a b c).2 c d R) := by
  have e1 := sc_S_fire (scNum (a + 1)) (scNum (b + 1)) (scNum (c + 1)) (scNum d :: R)
  have e2 := sc_num_rotate a (scNum (c + 1)) (.app (scNum (b + 1)) (scNum (c + 1))) (scNum d :: R)
  have e3 := sc_num_rotate c (.app (scNum (b + 1)) (scNum (c + 1))) (scNum a) (scNum d :: R)
  have e4 := sc_num_rotate b (scNum (c + 1)) (scNum a) (scNum c :: scNum d :: R)
  have e5 := sc_num_rotate c (scNum a) (scNum b) (scNum c :: scNum d :: R)
  have e6 := sc_triple_T a b c (scNum c :: scNum d :: R)
  have h := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))
  rw [show 1 + (2 + (2 + (2 + (2 + scTSteps a b c)))) = 9 + scTSteps a b c from by omega] at h
  exact h

/-- **F, case a ≥ 1, b = 0**: `S N_{a+1} S N_{c+1} N_d ⟶⁵ S N_{c+1} N_a N_c N_d`. -/
theorem sc_dance_AZ (a c d : Nat) (R : List SCTerm) :
    RS.SC.StepsN 5 (scDance (a + 1) 0 (c + 1) d R) (scDance (c + 1) a c d R) := by
  have e1 := sc_S_fire (scNum (a + 1)) (scNum 0) (scNum (c + 1)) (scNum d :: R)
  have e2 := sc_num_rotate a (scNum (c + 1)) (.app (scNum 0) (scNum (c + 1))) (scNum d :: R)
  have e3 := sc_num_rotate c (.app (scNum 0) (scNum (c + 1))) (scNum a) (scNum d :: R)
  exact e1.trans (e2.trans e3)

/-- The shared prefix of the `a = 0` cases: two S-fires and two rotations. -/
theorem sc_dance_zero_prefix (b c d : Nat) (R : List SCTerm) :
    RS.SC.StepsN 6 (scDance 0 b (c + 1) (d + 1) R)
      (scAppList (scNum b) (scNum (c + 1) :: scNum (d + 1) :: scNum c :: scNum d :: R)) := by
  have e1 := sc_S_fire (scNum 0) (scNum b) (scNum (c + 1)) (scNum (d + 1) :: R)
  have e2 := sc_S_fire (scNum (c + 1)) (.app (scNum b) (scNum (c + 1))) (scNum (d + 1)) R
  have e3 := sc_num_rotate c (scNum (d + 1))
    (.app (.app (scNum b) (scNum (c + 1))) (scNum (d + 1))) R
  have e4 := sc_num_rotate d (.app (.app (scNum b) (scNum (c + 1))) (scNum (d + 1)))
    (scNum c) R
  exact e1.trans (e2.trans (e3.trans e4))

/-- **F, case a = b = 0**: `S S S N_{c+1} N_{d+1} ⟶⁶ S N_{c+1} N_{d+1} N_c N_d`. -/
theorem sc_dance_ZZ (c d : Nat) (R : List SCTerm) :
    RS.SC.StepsN 6 (scDance 0 0 (c + 1) (d + 1) R) (scDance (c + 1) (d + 1) c d R) :=
  sc_dance_zero_prefix 0 c d R

/-- **F, case a = 0, b ≥ 1**: `S S N_{b+1} N_{c+1} N_{d+1} ⟶ S N_x N_y N_c N_d`,
`(x, y) = T(b, c, d)`. -/
theorem sc_dance_ZA (b c d : Nat) (R : List SCTerm) :
    RS.SC.StepsN (12 + scTSteps b c d) (scDance 0 (b + 1) (c + 1) (d + 1) R)
      (scDance (scT b c d).1 (scT b c d).2 c d R) := by
  have e1 := sc_dance_zero_prefix (b + 1) c d R
  have e2 := sc_num_rotate b (scNum (c + 1)) (scNum (d + 1)) (scNum c :: scNum d :: R)
  have e3 := sc_num_rotate c (scNum (d + 1)) (scNum b) (scNum c :: scNum d :: R)
  have e4 := sc_num_rotate d (scNum b) (scNum c) (scNum c :: scNum d :: R)
  have e5 := sc_triple_T b c d (scNum c :: scNum d :: R)
  have h := e1.trans (e2.trans (e3.trans (e4.trans e5)))
  rw [show 6 + (2 + (2 + (2 + scTSteps b c d))) = 12 + scTSteps b c d from by omega] at h
  exact h

/-- The Stage 400 macro map F on `(a, b, c, d)`. -/
def scF : Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | (a + 1, b + 1, c, d) => ((scT a b (c - 1)).1, (scT a b (c - 1)).2, c - 1, d)
  | (0, b + 1, c, d) => ((scT b (c - 1) (d - 1)).1, (scT b (c - 1) (d - 1)).2, c - 1, d - 1)
  | (0, 0, c, d) => (c, d, c - 1, d - 1)
  | (a + 1, 0, c, d) => (c, a, c - 1, d)

/-- The exact length of one F macro-step. -/
def scFSteps : Nat × Nat × Nat × Nat → Nat
  | (a + 1, b + 1, c, _) => 9 + scTSteps a b (c - 1)
  | (0, b + 1, c, d) => 12 + scTSteps b (c - 1) (d - 1)
  | (0, 0, _, _) => 6
  | (_ + 1, 0, _, _) => 5

/-- F's domain: the clock is running (`c ≥ 1`) and the state is not degenerate (`a = 0, d = 0`). -/
def scFok : Nat × Nat × Nat × Nat → Bool
  | (a, _, c, d) => match c with
    | 0 => false
    | _ + 1 => match a, d with
      | 0, 0 => false
      | _, _ => true

/-- A dance state from a tuple. -/
def scDanceS (s : Nat × Nat × Nat × Nat) (R : List SCTerm) : SCTerm :=
  scDance s.1 s.2.1 s.2.2.1 s.2.2.2 R

/-- **THE ONE-STEP SIMULATION**: on its domain, F is exactly `scFSteps` reduction steps. -/
theorem sc_dance_F_stepN : ∀ (s : Nat × Nat × Nat × Nat) (R : List SCTerm), scFok s = true →
    RS.SC.StepsN (scFSteps s) (scDanceS s R) (scDanceS (scF s) R)
  | (_, _, 0, _), _, h => nomatch h
  | (0, _, _ + 1, 0), _, h => nomatch h
  | (0, 0, c + 1, d + 1), R, _ => sc_dance_ZZ c d R
  | (0, b + 1, c + 1, d + 1), R, _ => sc_dance_ZA b c d R
  | (a + 1, 0, c + 1, d), R, _ => sc_dance_AZ a c d R
  | (a + 1, b + 1, c + 1, d), R, _ => sc_dance_AA a b c d R

/-- F's clock: the third coordinate drops by exactly one. -/
theorem scF_clock : ∀ s : Nat × Nat × Nat × Nat, (scF s).2.2.1 = s.2.2.1 - 1
  | (_ + 1, _ + 1, _, _) => rfl
  | (0, _ + 1, _, _) => rfl
  | (0, 0, _, _) => rfl
  | (_ + 1, 0, _, _) => rfl

/-- F iterated. -/
def scFIter : Nat → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | 0, s => s
  | n + 1, s => scFIter n (scF s)

/-- The first `n` states of the orbit lie in F's domain. -/
def scOrbitOk : Nat → Nat × Nat × Nat × Nat → Bool
  | 0, _ => true
  | n + 1, s => scFok s && scOrbitOk n (scF s)

theorem scFIter_clock : ∀ (n : Nat) (s : Nat × Nat × Nat × Nat),
    (scFIter n s).2.2.1 = s.2.2.1 - n
  | 0, _ => rfl
  | n + 1, s => by
      show (scFIter n (scF s)).2.2.1 = s.2.2.1 - (n + 1)
      rw [scFIter_clock n (scF s), scF_clock s, Nat.sub_sub, Nat.add_comm 1 n]

theorem sc_bool_and_left : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => nomatch h

theorem sc_bool_and_right : ∀ {a b : Bool}, (a && b) = true → b = true
  | _, true, _ => rfl
  | true, false, h => nomatch h
  | false, false, h => nomatch h

/-- **THE ORBIT IS A REDUCTION**: an F-orbit avoiding the degenerate states is simulated. -/
theorem sc_dance_orbit : ∀ (n : Nat) (s : Nat × Nat × Nat × Nat) (R : List SCTerm),
    scOrbitOk n s = true → RS.SC.Steps (scDanceS s R) (scDanceS (scFIter n s) R)
  | 0, _, _, _ => @RS.Steps.refl RS.SC _
  | n + 1, s, R, h =>
      RS.Steps.trans (sc_dance_F_stepN s R (sc_bool_and_left h)).toSteps
        (sc_dance_orbit n (scF s) R (sc_bool_and_right h))

/-- The Stage 400 start state of `w_{k+3} (S (C S C)) S`. -/
def scDanceStart (k : Nat) : Nat × Nat × Nat × Nat := (k + 2, k + 1, k + 1, k)

/-- **PHASE ONE, PINNED**: if the F-orbit of `(k+2, k+1, k+1, k)` avoids the degenerate states,
`N_{k+3} (S (C S C)) S` reduces to the orbit's end `S N_a N_b S N_d` (the clock has run out). -/
theorem sc_dance_run (k : Nat) (h : scOrbitOk (k + 1) (scDanceStart k) = true) :
    RS.SC.Steps (.app (.app (scNum (k + 3)) (.app .S (.app (.app .C .S) .C))) .S)
      (scDanceS (scFIter (k + 1) (scDanceStart k)) []) ∧
    (scFIter (k + 1) (scDanceStart k)).2.2.1 = 0 :=
  ⟨RS.Steps.trans (sc_dance_entry k).toSteps (sc_dance_orbit (k + 1) (scDanceStart k) [] h),
   by rw [scFIter_clock]; exact Nat.sub_self (k + 1)⟩

/-- Stage 400's halting prediction for `w_{k+3}`: the orbit ends with `a · b = 0`. -/
def scDancePred (k : Nat) : Bool :=
  (scFIter (k + 1) (scDanceStart k)).1 == 0 || (scFIter (k + 1) (scDanceStart k)).2.1 == 0

-- The integer F reproduces the Stage 400 predicted halting set (k_total = k + 3 ≤ 200) …
#guard ((List.range 198).filter scDancePred).map (· + 3) ==
  [3, 5, 7, 8, 9, 11, 12, 14, 20, 21, 25, 27, 28, 30, 32, 35, 37, 41, 46, 50, 51, 62, 64, 65, 72,
   75, 82, 83, 84, 86, 89, 94, 95, 97, 102, 105, 106, 111, 120, 127, 128, 129, 135, 143, 151,
   163, 166, 177, 183, 193]
-- … and every orbit up to k_total = 1000 avoids the degenerate states, so `sc_dance_run` applies.
#guard (List.range 998).all (fun k => scOrbitOk (k + 1) (scDanceStart k))

/-- A kernel-checked instance: `w_20 (S (C S C)) S ⟶* S S S S N_11` — the Stage 400 ending
`(0, 0, 0, 11)` for k = 20, which halts. -/
theorem sc_dance_run_20 :
    RS.SC.Steps (.app (.app (scNum 20) (.app .S (.app (.app .C .S) .C))) .S)
      (scDance 0 0 0 11 []) := by
  have h := (sc_dance_run 17 (by decide)).1
  have e : scFIter 18 (scDanceStart 17) = (0, 0, 0, 11) := by decide
  rw [e] at h
  exact h

