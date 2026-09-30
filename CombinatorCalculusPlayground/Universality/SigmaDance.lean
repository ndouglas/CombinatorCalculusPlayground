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


-- ### Stage 404: THE DIAGONAL AND CONDITIONAL NON-REGULARITY
-- (A) THE DIAGONAL HALTS, uniformly: for d = f + 2 (e = f + 1),
--   `S N_{d+1} N_1 S N_d ⟶^{12d+9} S Y (S Y)`, `Y = S (N_e N_e) N_e` — eight fires and rotations, the
--   triple countdown `N_d N_d N_e ⟶ S S S` (a tie: T = (0, 0)), two fires, the countdown
--   `N_e N_e N_e ⟶ S S S`, one fire — then `N_{f+1} N_{f+1} ⟶ C N_{f+1} N_f` inside both copies of Y
--   (2 steps), landing on the normal form `S Y' (S Y')`, `Y' = S (C N_e N_f) N_e` (12d + 11 steps in all;
--   leftmost-outermost simulation agrees for d = 2..11). No small-d exceptions for d ≥ 2.
-- (B) CONDITIONAL NON-REGULARITY: no deterministic finite bottom-up tree automaton over SCTerm
--   recognizes weak normalization, provided C27' (`C27Diagonal`) — pigeonhole on the state pairs
--   `(q N_d, q N_{d+1})`, proved constructively below.

/-- The two-parameter test term `S N_a N_1 S N_d` (NC `0 a 1 0 d`). -/
def scDiag (a d : Nat) : SCTerm := scAppList .S [scNum a, scNum 1, .S, scNum d]

/-- **THE DIAGONAL RUN**: `S N_{e+2} N_1 S N_{e+1} ⟶^{12e+21} S Y (S Y)`, `Y = S (N_e N_e) N_e`. -/
theorem sc_diag_run (e : Nat) :
    RS.SC.StepsN (12 * e + 21) (scDiag (e + 2) (e + 1))
      (scAppList .S [scAppList .S [.app (scNum e) (scNum e), scNum e],
        .app .S (scAppList .S [.app (scNum e) (scNum e), scNum e])]) := by
  have e1 := sc_S_fire (scNum (e + 2)) (scNum 1) .S [scNum (e + 1)]
  have e2 := sc_num_rotate (e + 1) .S (.app (scNum 1) .S) [scNum (e + 1)]
  have e3 := sc_S_fire (.app (scNum 1) .S) (scNum (e + 1)) (scNum (e + 1)) []
  have e4 := sc_num_rotate 0 .S (scNum (e + 1)) [.app (scNum (e + 1)) (scNum (e + 1))]
  have e5 := sc_S_fire (scNum (e + 1)) .S (.app (scNum (e + 1)) (scNum (e + 1))) []
  have e6 := sc_num_rotate e (.app (scNum (e + 1)) (scNum (e + 1)))
    (.app .S (.app (scNum (e + 1)) (scNum (e + 1)))) []
  have e7 := sc_num_rotate e (scNum (e + 1)) (.app .S (.app (scNum (e + 1)) (scNum (e + 1))))
    [scNum e]
  have e8 := sc_num_rotate e (.app .S (.app (scNum (e + 1)) (scNum (e + 1)))) (scNum e) [scNum e]
  have e9 := sc_S_fire (.app (scNum (e + 1)) (scNum (e + 1))) (scNum e) (scNum e) [scNum e]
  have e10 := sc_triple_third e 0 0 [.app (scNum e) (scNum e), scNum e]
  rw [Nat.add_zero] at e10
  have e11 := sc_S_fire (scNum 0) (scNum 0) (.app (scNum e) (scNum e)) [scNum e]
  have e12 := sc_S_fire (.app (scNum e) (scNum e)) (.app .S (.app (scNum e) (scNum e)))
    (scNum e) []
  have e13 := sc_triple_first e 0 0 [scAppList .S [.app (scNum e) (scNum e), scNum e]]
  rw [Nat.add_zero] at e13
  have e14 := sc_S_fire (scNum 0) (scNum 0) (scAppList .S [.app (scNum e) (scNum e), scNum e]) []
  have h := e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans
    (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans e14))))))))))))
  rw [show 1 + (2 + (1 + (2 + (1 + (2 + (2 + (2 + (1 + ((6 * e + 4) + (1 + (1 + (6 * e + 1))))))))))))
    = 12 * e + 21 from by omega] at h
  exact h

/-- A numeral applied to its own copy: `N_{f+1} N_{f+1} ⟶ C N_{f+1} N_f`. -/
theorem sc_num_self (f : Nat) :
    SCStep (.app (scNum (f + 1)) (scNum (f + 1))) (.app (.app .C (scNum (f + 1))) (scNum f)) :=
  SCStep.C_red .C (scNum f) (scNum (f + 1))

/-- The diagonal's normal form: `S Y' (S Y')`, `Y' = S (C N_{f+1} N_f) N_{f+1}`. -/
def scDiagNf (f : Nat) : SCTerm :=
  scAppList .S [scAppList .S [scAppList .C [scNum (f + 1), scNum f], scNum (f + 1)],
    .app .S (scAppList .S [scAppList .C [scNum (f + 1), scNum f], scNum (f + 1)])]

/-- One-spines over a normal argument are normal. -/
theorem scSucc_1spine_nil {A f : SCTerm} (hA : A = .S ∨ A = .C) (hf : scSucc f = []) :
    scSucc (.app A f) = [] := by
  show scSuccRoot (.app A f) ++ (scSucc A).map _ ++ (scSucc f).map _ = []
  rcases hA with rfl | rfl <;> (rw [hf]; rfl)

/-- Numerals are normal. -/
theorem scNum_normal : ∀ j, scSucc (scNum j) = []
  | 0 => rfl
  | j + 1 => scSucc_2spine_nil (.inr rfl) rfl (scNum_normal j)

/-- The diagonal's end term is normal. -/
theorem scDiagNf_normal (f : Nat) : scSucc (scDiagNf f) = [] := by
  have hY : scSucc (scAppList .S [scAppList .C [scNum (f + 1), scNum f], scNum (f + 1)]) = [] :=
    scSucc_2spine_nil (.inl rfl)
      (scSucc_2spine_nil (.inr rfl) (scNum_normal (f + 1)) (scNum_normal f))
      (scNum_normal (f + 1))
  exact scSucc_2spine_nil (.inl rfl) hY (scSucc_1spine_nil (.inl rfl) hY)

/-- **THE DIAGONAL, EXACTLY**: `S N_{f+3} N_1 S N_{f+2} ⟶^{12f+35} S Y' (S Y')`, a normal form. -/
theorem sc_diag_nf (f : Nat) :
    RS.SC.StepsN (12 * f + 35) (scDiag (f + 3) (f + 2)) (scDiagNf f) := by
  have h := sc_diag_run (f + 1)
  have hY : SCStep (scAppList .S [.app (scNum (f + 1)) (scNum (f + 1)), scNum (f + 1)])
      (scAppList .S [scAppList .C [scNum (f + 1), scNum f], scNum (f + 1)]) :=
    SCStep.appL (SCStep.appR (sc_num_self f))
  have s1 := SCStep.appL (u := .app .S
      (scAppList .S [.app (scNum (f + 1)) (scNum (f + 1)), scNum (f + 1)]))
    (SCStep.appR (t := .S) hY)
  have s2 := SCStep.appR (t := .app .S
      (scAppList .S [scAppList .C [scNum (f + 1), scNum f], scNum (f + 1)]))
    (SCStep.appR (t := .S) hY)
  have h2 := h.trans (RS.StepsN.tail s1 (RS.StepsN.tail s2 (@RS.StepsN.refl RS.SC _)))
  rw [show 12 * (f + 1) + 21 + (0 + 1 + 1) = 12 * f + 35 from by omega] at h2
  exact h2

/-- **THE DIAGONAL HALTS** (Stage 404a): for every `d ≥ 2`, `S N_{d+1} N_1 S N_d` is weakly
normalizing. -/
theorem sc_diagonal_halts (d : Nat) (hd : 2 ≤ d) : SCWN (scDiag (d + 1) d) := by
  obtain ⟨f, rfl⟩ : ∃ f, d = f + 2 := ⟨d - 2, by omega⟩
  exact ⟨scDiagNf f, (sc_diag_nf f).toSteps, scDiagNf_normal f⟩

-- (B) Tree automata and the pigeonhole.

/-- A deterministic finite bottom-up tree automaton over `SCTerm`. -/
structure SCAutomaton where
  n : Nat
  leafS : Fin n
  leafC : Fin n
  step : Fin n → Fin n → Fin n
  accept : Fin n → Bool

/-- The automaton's run: the state it assigns to a term, bottom-up. -/
def SCAutomaton.run (A : SCAutomaton) : SCTerm → Fin A.n
  | .S => A.leafS
  | .C => A.leafC
  | .app t u => A.step (A.run t) (A.run u)

/-- The automaton accepts exactly the weakly normalizing terms. -/
def SCAutomaton.RecognizesWN (A : SCAutomaton) : Prop :=
  ∀ t, A.accept (A.run t) = true ↔ SCWN t

/-- **C27' (THE DIAGONAL LEMMA)**, as a proposition: above the diagonal nothing normalizes. -/
def C27Diagonal : Prop :=
  ∀ d a, 2 ≤ d → d + 2 ≤ a → ¬ SCWN (scDiag a d)

/-- Bounded search: either some `i ≤ m` has `g i = v`, or none does. -/
theorem sc_find_le (g : Nat → Nat) (v : Nat) : ∀ m : Nat,
    (∃ i, i ≤ m ∧ g i = v) ∨ (∀ i, i ≤ m → g i ≠ v)
  | 0 =>
      match Nat.decEq (g 0) v with
      | isTrue h => .inl ⟨0, Nat.le_refl 0, h⟩
      | isFalse h => .inr (fun i hi => by
          have h0 : i = 0 := Nat.le_zero.mp hi
          rw [h0]
          exact h)
  | m + 1 =>
      match sc_find_le g v m with
      | .inl ⟨i, hi, h⟩ => .inl ⟨i, Nat.le_succ_of_le hi, h⟩
      | .inr hno =>
          match Nat.decEq (g (m + 1)) v with
          | isTrue h => .inl ⟨m + 1, Nat.le_refl _, h⟩
          | isFalse h => .inr (fun i hi => by
              cases Nat.lt_or_ge i (m + 1) with
              | inl hlt => exact hno i (Nat.le_of_lt_succ hlt)
              | inr hge =>
                  have he : i = m + 1 := Nat.le_antisymm hi hge
                  rw [he]
                  exact h)

/-- Redirect the value `m` of `g` to `v`. -/
def scRedirect (g : Nat → Nat) (m v : Nat) (i : Nat) : Nat := if g i = m then v else g i

/-- **THE PIGEONHOLE**: `m + 1` values below `m` collide. -/
theorem sc_pigeonhole : ∀ (m : Nat) (g : Nat → Nat), (∀ i, i ≤ m → g i < m) →
    ∃ i j, i < j ∧ j ≤ m ∧ g i = g j
  | 0, g, hg => absurd (hg 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | m + 1, g, hg =>
      match sc_find_le g (g (m + 1)) m with
      | .inl ⟨i, hi, h⟩ => ⟨i, m + 1, Nat.lt_succ_of_le hi, Nat.le_refl _, h⟩
      | .inr hno =>
          match Nat.decEq (g (m + 1)) m with
          | isTrue htop => by
              -- the top value is `m`, so nothing below reaches `m`
              obtain ⟨i, j, hij, hj, h⟩ := sc_pigeonhole m g (fun i hi => by
                have h1 := hg i (Nat.le_succ_of_le hi)
                have h2 := hno i hi
                rw [htop] at h2
                omega)
              exact ⟨i, j, hij, Nat.le_succ_of_le hj, h⟩
          | isFalse htop => by
              have hlt : g (m + 1) < m := by
                have h1 := hg (m + 1) (Nat.le_refl _)
                omega
              have hb : ∀ i, i ≤ m → scRedirect g m (g (m + 1)) i < m := by
                intro i hi
                unfold scRedirect
                match Nat.decEq (g i) m with
                | isTrue h => rw [if_pos h]; exact hlt
                | isFalse h =>
                    rw [if_neg h]
                    have h1 := hg i (Nat.le_succ_of_le hi)
                    omega
              obtain ⟨i, j, hij, hj, h⟩ := sc_pigeonhole m (scRedirect g m (g (m + 1))) hb
              have hi : i ≤ m := Nat.le_of_lt (Nat.lt_of_lt_of_le hij hj)
              refine ⟨i, j, hij, Nat.le_succ_of_le hj, ?_⟩
              unfold scRedirect at h
              match Nat.decEq (g i) m, Nat.decEq (g j) m with
              | isTrue h1, isTrue h2 => rw [h1, h2]
              | isTrue h1, isFalse h2 =>
                  rw [if_pos h1, if_neg h2] at h
                  exact absurd h.symm (hno j hj)
              | isFalse h1, isTrue h2 =>
                  rw [if_neg h1, if_pos h2] at h
                  exact absurd h (hno i hi)
              | isFalse h1, isFalse h2 =>
                  rw [if_neg h1, if_neg h2] at h
                  exact h

/-- Pairs of states, coded below `n * n`. -/
def scPairCode {n : Nat} (p q : Fin n) : Nat := q.val + p.val * n

theorem scPairCode_lt {n : Nat} (p q : Fin n) : scPairCode p q < n * n := by
  unfold scPairCode
  have h1 : q.val + p.val * n < n + p.val * n := Nat.add_lt_add_right q.isLt _
  have h2 : n + p.val * n = (p.val + 1) * n := by rw [Nat.succ_mul, Nat.add_comm]
  have h3 : (p.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n p.isLt
  omega

theorem scPairCode_inj {n : Nat} {p q p' q' : Fin n} (h : scPairCode p q = scPairCode p' q') :
    p = p' ∧ q = q' := by
  unfold scPairCode at h
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) q.isLt
  have hd : (q.val + p.val * n) / n = (q'.val + p'.val * n) / n := by rw [h]
  have hm : (q.val + p.val * n) % n = (q'.val + p'.val * n) % n := by rw [h]
  rw [Nat.add_mul_div_right _ _ hn, Nat.add_mul_div_right _ _ hn,
    Nat.div_eq_of_lt q.isLt, Nat.div_eq_of_lt q'.isLt, Nat.zero_add, Nat.zero_add] at hd
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt q.isLt, Nat.mod_eq_of_lt q'.isLt] at hm
  exact ⟨Fin.ext hd, Fin.ext hm⟩

/-- Two numerals `d₁ < d₂` (both ≥ 2) with the same state pair `(q N_d, q N_{d+1})`. -/
theorem sc_numeral_collision (A : SCAutomaton) :
    ∃ d₁ d₂, 2 ≤ d₁ ∧ d₁ < d₂ ∧ A.run (scNum d₁) = A.run (scNum d₂) ∧
      A.run (scNum (d₁ + 1)) = A.run (scNum (d₂ + 1)) := by
  obtain ⟨i, j, hij, _, h⟩ := sc_pigeonhole (A.n * A.n)
    (fun i => scPairCode (A.run (scNum (i + 2))) (A.run (scNum (i + 3))))
    (fun i _ => scPairCode_lt _ _)
  obtain ⟨h1, h2⟩ := scPairCode_inj h
  exact ⟨i + 2, j + 2, Nat.le_add_left 2 i, Nat.add_lt_add_right hij 2, h1, h2⟩

/-- **CONDITIONAL NON-REGULARITY** (Stage 404b): if above the diagonal nothing normalizes (C27'),
no finite tree automaton recognizes weak normalization in `{S,C}`. -/
theorem sc_wn_not_regular_of_diagonal
    (hdiv : ∀ d a, 2 ≤ d → d + 2 ≤ a → ¬ SCWN (scDiag a d)) :
    ¬ ∃ A : SCAutomaton, A.RecognizesWN := by
  intro ⟨A, hA⟩
  obtain ⟨d₁, d₂, h2, hlt, hq, hq1⟩ := sc_numeral_collision A
  have hrun : A.run (scDiag (d₂ + 1) d₁) = A.run (scDiag (d₁ + 1) d₁) := by
    show A.step (A.step (A.step (A.step A.leafS (A.run (scNum (d₂ + 1)))) (A.run (scNum 1)))
        A.leafS) (A.run (scNum d₁)) =
      A.step (A.step (A.step (A.step A.leafS (A.run (scNum (d₁ + 1)))) (A.run (scNum 1)))
        A.leafS) (A.run (scNum d₁))
    rw [hq1]
  have hacc : A.accept (A.run (scDiag (d₁ + 1) d₁)) = true :=
    (hA _).mpr (sc_diagonal_halts d₁ h2)
  rw [← hrun] at hacc
  exact hdiv d₁ (d₂ + 1) h2 (Nat.succ_le_succ hlt) ((hA _).mp hacc)

/-- The corollary, through the named hypothesis. -/
theorem sc_wn_not_regular_of_C27Diagonal (h : C27Diagonal) :
    ¬ ∃ A : SCAutomaton, A.RecognizesWN :=
  sc_wn_not_regular_of_diagonal h

-- ### Stage 406: THE EQUALITY TESTER AND NON-REGULARITY
-- With `P = S C C (C S C)` and `Q = C N_1`, the equality tester `E(a, d) = N_d N_a N_d P Q`:
--  · ON THE DIAGONAL (`sc_eq_tester_halts`): `E(d, d) ⟶^{6d} S S S P Q ⟶^{21}` a normal form
--    (19 head fires, then `P ⟶ C (C S C) (C (C S C))` inside both copies of `P`).
--  · ABOVE IT (`sc_eq_tester_diverges`): `E(d+x+1, d) ⟶^{6d} S N_{x+1} S P Q ⟶³ P (S P) N_x Q`, and
--    `P (S P) R ⟶^{13} L R` for EVERY argument list `R` (`sc_pq_entry`), where the loop state
--    `L R = C U (C (C U)) (C (C (C U))) (C U (C (C U))) R` (`U = C S C`) is a genuine 5-CYCLE,
--    `L R ⟶⁵ L R` (`sc_pq_cycle`; the tail `R` is never touched). A cycle refutes strong
--    normalization (`sc_cycle_not_sn`), and conservation (every reduct of a WN term is SN) turns
--    that into `¬ SCWN`.
--  · NON-REGULARITY, UNCONDITIONALLY (`sc_wn_not_regular`): two numerals `N_{d₁}`, `N_{d₂}`
--    (`d₁ < d₂`) share an automaton state, so `E(d₂, d₁)` and `E(d₁, d₁)` do too — but the first
--    diverges and the second normalizes.

/-- `U = C S C`. -/
def scEqU : SCTerm := .app (.app .C .S) .C

/-- The tester's first constant `P = S C C (C S C)`. -/
def scEqP : SCTerm := .app (.app (.app .S .C) .C) scEqU

/-- The tester's second constant `Q = C N_1 = C (C C S)`. -/
def scEqQ : SCTerm := .app .C (.app (.app .C .C) .S)

/-- **THE EQUALITY TESTER** `E(a, d) = N_d N_a N_d P Q`. -/
def scEq (a d : Nat) : SCTerm := scAppList (scNum d) [scNum a, scNum d, scEqP, scEqQ]

/-- The loop state `L R = C U (C (C U)) (C (C (C U))) (C U (C (C U))) R`. -/
def scPQLoop (R : List SCTerm) : SCTerm :=
  scAppList .C (scEqU :: .app .C (.app .C scEqU) :: .app .C (.app .C (.app .C scEqU)) ::
    .app (.app .C scEqU) (.app .C (.app .C scEqU)) :: R)

/-- **THE ENTRY**: `P (S P) R ⟶^{13} L R`, for every argument list `R`. -/
theorem sc_pq_entry (R : List SCTerm) :
    RS.SC.StepsN 13 (scAppList scEqP (.app .S scEqP :: R)) (scPQLoop R) := by
  unfold scPQLoop scEqP scEqU
  have e1 := sc_S_fire .C .C (.app (.app .C .S) .C) ((.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) :: R)
  have e2 := sc_C_fire (.app (.app .C .S) .C) (.app .C (.app (.app .C .S) .C)) (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (R)
  have e3 := sc_C_fire .S .C (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) ((.app .C (.app (.app .C .S) .C)) :: R)
  have e4 := sc_S_fire (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) .C (.app .C (.app (.app .C .S) .C)) (R)
  have e5 := sc_S_fire (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C)) (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C))) (R)
  have e6 := sc_S_fire .C .C (.app (.app .C .S) .C) ((.app .C (.app .C (.app (.app .C .S) .C))) :: (.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C)))) :: R)
  have e7 := sc_C_fire (.app (.app .C .S) .C) (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C))) ((.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C)))) :: R)
  have e8 := sc_C_fire .S .C (.app .C (.app .C (.app (.app .C .S) .C))) ((.app .C (.app (.app .C .S) .C)) :: (.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C)))) :: R)
  have e9 := sc_S_fire (.app .C (.app .C (.app (.app .C .S) .C))) .C (.app .C (.app (.app .C .S) .C)) ((.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C)))) :: R)
  have e10 := sc_C_fire (.app .C (.app (.app .C .S) .C)) (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C))) ((.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C)))) :: R)
  have e11 := sc_C_fire (.app (.app .C .S) .C) (.app .C (.app .C (.app (.app .C .S) .C))) (.app .C (.app (.app .C .S) .C)) ((.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C)))) :: R)
  have e12 := sc_C_fire .S .C (.app .C (.app (.app .C .S) .C)) ((.app .C (.app .C (.app (.app .C .S) .C))) :: (.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C)))) :: R)
  have e13 := sc_S_fire (.app .C (.app (.app .C .S) .C)) .C (.app .C (.app .C (.app (.app .C .S) .C))) ((.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C)))) :: R)
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans (e13))))))))))))

/-- **THE 5-CYCLE**: `L R ⟶⁵ L R`, for every argument list `R`. -/
theorem sc_pq_cycle (R : List SCTerm) : RS.SC.StepsN 5 (scPQLoop R) (scPQLoop R) := by
  unfold scPQLoop scEqU
  have c1 := sc_C_fire (.app (.app .C .S) .C) (.app .C (.app .C (.app (.app .C .S) .C))) (.app .C (.app .C (.app .C (.app (.app .C .S) .C)))) ((.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C)))) :: R)
  have c2 := sc_C_fire .S .C (.app .C (.app .C (.app .C (.app (.app .C .S) .C)))) ((.app .C (.app .C (.app (.app .C .S) .C))) :: (.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C)))) :: R)
  have c3 := sc_S_fire (.app .C (.app .C (.app .C (.app (.app .C .S) .C)))) .C (.app .C (.app .C (.app (.app .C .S) .C))) ((.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C)))) :: R)
  have c4 := sc_C_fire (.app .C (.app .C (.app (.app .C .S) .C))) (.app .C (.app .C (.app (.app .C .S) .C))) (.app .C (.app .C (.app .C (.app (.app .C .S) .C)))) ((.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C)))) :: R)
  have c5 := sc_C_fire (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app .C (.app (.app .C .S) .C)))) (.app .C (.app .C (.app (.app .C .S) .C))) ((.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C)))) :: R)
  exact c1.trans (c2.trans (c3.trans (c4.trans (c5))))

/-- Peel the first step off a nonempty path. -/
theorem sc_stepsN_succ_inv : ∀ {k : Nat} {a c : SCTerm}, RS.SC.StepsN (k + 1) a c →
    ∃ b, SCStep a b ∧ RS.SC.StepsN k b c
  | _, _, _, RS.StepsN.tail s r => ⟨_, s, r⟩

/-- A term on a cycle is not strongly normalizing. -/
theorem sc_cycle_not_sn {t : SCTerm} {n : Nat} (h : RS.SC.StepsN (n + 1) t t) : ¬ SCSN t := by
  have key : ∀ u, SCSN u → ∀ m, RS.SC.StepsN m u t → False := by
    intro u hu
    induction hu with
    | intro x _ ih =>
        intro m hm
        obtain ⟨b, s, rest⟩ := sc_stepsN_succ_inv (k := m + n) (hm.trans h)
        exact ih b s (m + n) rest
  exact fun hs => key t hs 0 (@RS.StepsN.refl RS.SC t)

/-- A term reaching a cycle is not weakly normalizing (by conservation). -/
theorem sc_not_wn_of_cycle {t u : SCTerm} {n : Nat} (h : RS.SC.Steps t u)
    (hc : RS.SC.StepsN (n + 1) u u) : ¬ SCWN t :=
  fun hwn => sc_cycle_not_sn hc (scSN_of_wn_reduct h hwn)

/-- **ABOVE THE DIAGONAL**: `E(d+x+1, d) ⟶^{6d+16} L [N_x, Q]`, which lies on a 5-cycle. -/
theorem sc_eq_tester_run (d x : Nat) :
    RS.SC.StepsN (6 * d + 16) (scEq (d + x + 1) d) (scPQLoop [scNum x, scEqQ]) := by
  have h1 := sc_triple_first d (x + 1) 0 [scEqP, scEqQ]
  rw [Nat.add_zero] at h1
  have h2 := sc_S_fire (scNum (x + 1)) .S scEqP [scEqQ]
  have h3 := sc_num_rotate x scEqP (.app .S scEqP) [scEqQ]
  have h4 := sc_pq_entry [scNum x, scEqQ]
  exact h1.trans (h2.trans (h3.trans h4))

/-- **THE TESTER DIVERGES ABOVE THE DIAGONAL**: `E(d+x+1, d)` has no normal form. -/
theorem sc_eq_tester_diverges (d x : Nat) : ¬ SCWN (scEq (d + x + 1) d) :=
  sc_not_wn_of_cycle (n := 4) (sc_eq_tester_run d x).toSteps (sc_pq_cycle _)

/-- The diagonal's normal form `S (S (S P' Q)) (S P' Q)`, `P' = C U (C U)`. -/
def scEqNf : SCTerm :=
  scAppList .S [.app .S (scAppList .S [.app (.app .C scEqU) (.app .C scEqU), scEqQ]),
    scAppList .S [.app (.app .C scEqU) (.app .C scEqU), scEqQ]]

theorem scEqNf_normal : scSucc scEqNf = [] := rfl

/-- `P ⟶ P' = C U (C U)`. -/
theorem sc_eqP_step : SCStep (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))
    (.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app (.app .C .S) .C))) :=
  SCStep.S_red .C .C (.app (.app .C .S) .C)

/-- The fixed tail: `S S S P Q ⟶^{21} S (S (S P' Q)) (S P' Q)`. -/
theorem sc_eq_tester_tail :
    RS.SC.StepsN 21 (scAppList .S [.S, .S, scEqP, scEqQ]) scEqNf := by
  unfold scEqNf scEqP scEqQ scEqU
  have s1 := sc_S_fire .S .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C)) ([(.app .C (.app (.app .C .C) .S))])
  have s2 := sc_S_fire (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C)) (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)) ([])
  have s3 := sc_S_fire .C .C (.app (.app .C .S) .C) ([(.app .C (.app (.app .C .C) .S)), (.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))])
  have s4 := sc_C_fire (.app (.app .C .S) .C) (.app .C (.app (.app .C .S) .C)) (.app .C (.app (.app .C .C) .S)) ([(.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))])
  have s5 := sc_C_fire .S .C (.app .C (.app (.app .C .C) .S)) ([(.app .C (.app (.app .C .S) .C)), (.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))])
  have s6 := sc_S_fire (.app .C (.app (.app .C .C) .S)) .C (.app .C (.app (.app .C .S) .C)) ([(.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))])
  have s7 := sc_C_fire (.app (.app .C .C) .S) (.app .C (.app (.app .C .S) .C)) (.app .C (.app .C (.app (.app .C .S) .C))) ([(.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))])
  have s8 := sc_C_fire .C .S (.app .C (.app .C (.app (.app .C .S) .C))) ([(.app .C (.app (.app .C .S) .C)), (.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))])
  have s9 := sc_C_fire (.app .C (.app .C (.app (.app .C .S) .C))) .S (.app .C (.app (.app .C .S) .C)) ([(.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))])
  have s10 := sc_C_fire (.app .C (.app (.app .C .S) .C)) (.app .C (.app (.app .C .S) .C)) .S ([(.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))])
  have s11 := sc_C_fire (.app (.app .C .S) .C) .S (.app .C (.app (.app .C .S) .C)) ([(.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))])
  have s12 := sc_C_fire .S .C (.app .C (.app (.app .C .S) .C)) ([.S, (.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))])
  have s13 := sc_S_fire (.app .C (.app (.app .C .S) .C)) .C .S ([(.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))])
  have s14 := sc_C_fire (.app (.app .C .S) .C) .S (.app .C .S) ([(.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))])
  have s15 := sc_C_fire .S .C (.app .C .S) ([.S, (.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))])
  have s16 := sc_S_fire (.app .C .S) .C .S ([(.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))])
  have s17 := sc_C_fire .S .S (.app .C .S) ([(.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))])
  have s18 := sc_S_fire (.app .C .S) .S (.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S))) ([])
  have s19 := sc_C_fire .S (.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S))) (.app .S (.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))) ([])
  have s20 : SCStep (.app (.app .S (.app .S (.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S))))) (.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S))))
      (.app (.app .S (.app .S (.app (.app .S (.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app (.app .C .S) .C)))) (.app .C (.app (.app .C .C) .S))))) (.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S)))) :=
    SCStep.appL (SCStep.appR (SCStep.appR (SCStep.appL (SCStep.appR sc_eqP_step))))
  have s21 : SCStep (.app (.app .S (.app .S (.app (.app .S (.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app (.app .C .S) .C)))) (.app .C (.app (.app .C .C) .S))))) (.app (.app .S (.app (.app (.app .S .C) .C) (.app (.app .C .S) .C))) (.app .C (.app (.app .C .C) .S))))
      (.app (.app .S (.app .S (.app (.app .S (.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app (.app .C .S) .C)))) (.app .C (.app (.app .C .C) .S))))) (.app (.app .S (.app (.app .C (.app (.app .C .S) .C)) (.app .C (.app (.app .C .S) .C)))) (.app .C (.app (.app .C .C) .S)))) :=
    SCStep.appR (SCStep.appL (SCStep.appR sc_eqP_step))
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans (s10.trans (s11.trans (s12.trans (s13.trans (s14.trans (s15.trans (s16.trans (s17.trans (s18.trans (s19.trans (RS.StepsN.tail s20 (RS.StepsN.tail s21 (@RS.StepsN.refl RS.SC _)))))))))))))))))))))

/-- **THE TESTER HALTS ON THE DIAGONAL**: `E(d, d) ⟶^{6d+21}` a normal form. -/
theorem sc_eq_tester_halts (d : Nat) : SCWN (scEq d d) := by
  have h1 := sc_triple_first d 0 0 [scEqP, scEqQ]
  rw [Nat.add_zero] at h1
  exact ⟨scEqNf, (h1.trans sc_eq_tester_tail).toSteps, scEqNf_normal⟩

/-- **THE EQUALITY TESTER** (Stage 406): for `d ≤ a`, `E(a, d)` normalizes exactly when `a = d`. -/
theorem sc_eq_tester (a d : Nat) (h : d ≤ a) : SCWN (scEq a d) ↔ a = d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  match k with
  | 0 => exact ⟨fun _ => Nat.add_zero d, fun _ => sc_eq_tester_halts d⟩
  | x + 1 =>
      refine ⟨fun hwn => absurd hwn (sc_eq_tester_diverges d x), fun he => absurd he ?_⟩
      omega

/-- **NON-REGULARITY** (Stage 406): no deterministic finite bottom-up tree automaton recognizes
weak normalization in `{S,C}` — unconditionally. -/
theorem sc_wn_not_regular : ¬ ∃ A : SCAutomaton, A.RecognizesWN := by
  intro ⟨A, hA⟩
  obtain ⟨d₁, d₂, _, hlt, hq, _⟩ := sc_numeral_collision A
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hrun : A.run (scEq (d₁ + x + 1) d₁) = A.run (scEq d₁ d₁) := by
    show A.step (A.step (A.step (A.step (A.run (scNum d₁)) (A.run (scNum (d₁ + x + 1))))
        (A.run (scNum d₁))) (A.run scEqP)) (A.run scEqQ) =
      A.step (A.step (A.step (A.step (A.run (scNum d₁)) (A.run (scNum d₁)))
        (A.run (scNum d₁))) (A.run scEqP)) (A.run scEqQ)
    rw [hq]
  have hacc : A.accept (A.run (scEq d₁ d₁)) = true := (hA _).mpr (sc_eq_tester_halts d₁)
  rw [← hrun] at hacc
  exact sc_eq_tester_diverges d₁ x ((hA _).mp hacc)

-- ### Stage 408: THE TRIANGULAR DESCENT
-- The census-found 10-leaf family `Q0(a, d) = N_d N_a N_d N_a (C C C) (S (C C))` (Stage 407b), pinned for
-- all parameters on and above its parabola. With `T(a) = a(a+1)/2` (`scTri`):
--  · THE ENTRY `N_{a+x+1} N_a N_{a+x+1} N_a R ⟶^{6a+2} S N_{x+1} N_x N_a R` (`sc_tri_entry`);
--  · THE ROUND `S N_{Q+x+3} N_{Q+x+2} N_{Q+1} R ⟶^{6Q+13} S N_{x+1} N_x N_Q R` (`sc_tri_round`): S copies
--    the counter `N_{Q+1}`, one copy is spent in a triple countdown, the other survives decremented —
--    the first numeral falls by `Q + 2` while the counter falls by 1;
--  · THE DESCENT (`sc_tri_descent`): `Q0(a, T(a) + 2a + x + 1) ⟶* S N_{x+1} N_x S (C C C) (S (C C))`,
--    i.e. with `r = d − T(a) − 2a ≥ 1` the run reaches `S N_r N_{r−1} S R₀`;
--  · THE ENDGAMES: `r = y + 3` halts (`sc_tri_end_big`: 24 head steps to `N_y N_y N_y C C (S (C C))`, the tie
--    countdown, 3 steps to the normal form `C (S (C C)) (S C C)`); `r = 2` halts (`sc_tri_end_two`, 23 steps
--    to `C (C (C C)) (S (C C))`); `r = 1` diverges (`sc_tri_end_one`): 9 steps to `H = W V C`
--    (`W = C C C (S (C C C)) (S (C C))`, `V = S (C C) W`) and `H ⟶^{13} H V C` — a HEAD-PREFIX REPETITION,
--    which refutes SN (`sc_rep_not_sn`) and, by conservation, WN;
--  · THE TRIANGULAR TESTER (`sc_tri_tester`): `SCWN (Q0(a, T(a) + 2a + r + 1)) ↔ r ≠ 0`, and the column
--    maximum (`sc_tri_column`): in every column a, `d = T(a) + 2a + 1` diverges and every larger d halts.

/-- `X₀ = C C C`. -/
def scTriX : SCTerm := .app (.app .C .C) .C

/-- `Y₀ = S (C C)`. -/
def scTriY : SCTerm := .app .S (.app .C .C)

/-- **THE TRIANGULAR FAMILY** `Q0(a, d) = N_d N_a N_d N_a (C C C) (S (C C))`. -/
def scQ0 (a d : Nat) : SCTerm := scAppList (scNum d) [scNum a, scNum d, scNum a, scTriX, scTriY]

/-- Triangular numbers `T(a) = a(a+1)/2`, by recursion. -/
def scTri : Nat → Nat
  | 0 => 0
  | k + 1 => scTri k + (k + 1)

/-- The descent's length: `k` rounds, the `j`-th costing `6j + 13` (j = k − 1, …, 0). -/
def scTriSteps : Nat → Nat
  | 0 => 0
  | k + 1 => 6 * k + 13 + scTriSteps k

/-- **THE ENTRY**: `N_{a+x+1} N_a N_{a+x+1} N_a R ⟶^{6a+2} S N_{x+1} N_x N_a R`. -/
theorem sc_tri_entry (a x : Nat) (R : List SCTerm) :
    RS.SC.StepsN (6 * a + 2)
      (scAppList (scNum (a + x + 1)) (scNum a :: scNum (a + x + 1) :: scNum a :: R))
      (scAppList .S (scNum (x + 1) :: scNum x :: scNum a :: R)) :=
  sc_triple_second a x (x + 1) (scNum a :: R)

/-- **THE ROUND**: `S N_{Q+x+3} N_{Q+x+2} N_{Q+1} R ⟶^{6Q+13} S N_{x+1} N_x N_Q R`. -/
theorem sc_tri_round (Q x : Nat) (R : List SCTerm) :
    RS.SC.StepsN (6 * Q + 13)
      (scAppList .S (scNum (Q + x + 3) :: scNum (Q + x + 2) :: scNum (Q + 1) :: R))
      (scAppList .S (scNum (x + 1) :: scNum x :: scNum Q :: R)) := by
  have e1 := sc_S_fire (scNum (Q + x + 3)) (scNum (Q + x + 2)) (scNum (Q + 1)) R
  have e2 := sc_num_rotate (Q + x + 2) (scNum (Q + 1)) (.app (scNum (Q + x + 2)) (scNum (Q + 1))) R
  have e3 := sc_num_rotate Q (.app (scNum (Q + x + 2)) (scNum (Q + 1))) (scNum (Q + x + 2)) R
  have e4 := sc_triple_second (Q + 1) x (x + 1) (scNum Q :: R)
  rw [show Q + 1 + x + 1 = Q + x + 2 from by omega, show Q + 1 + (x + 1) = Q + x + 2 from by omega]
    at e4
  have h := e1.trans (e2.trans (e3.trans e4))
  rw [show 1 + (2 + (2 + (6 * (Q + 1) + 2))) = 6 * Q + 13 from by omega] at h
  exact h

/-- **THE ITERATED DESCENT**: `k` rounds, `S N_{x+1+T(k)+k} N_{x+T(k)+k} N_k R ⟶* S N_{x+1} N_x S R`. -/
theorem sc_tri_rounds (x : Nat) (R : List SCTerm) : ∀ k : Nat,
    RS.SC.StepsN (scTriSteps k)
      (scAppList .S (scNum (x + 1 + (scTri k + k)) :: scNum (x + (scTri k + k)) :: scNum k :: R))
      (scAppList .S (scNum (x + 1) :: scNum x :: .S :: R))
  | 0 => @RS.StepsN.refl RS.SC _
  | k + 1 => by
      have e1 := sc_tri_round k (x + (scTri k + k)) R
      have e2 := sc_tri_rounds x R k
      rw [show x + (scTri k + k) + 1 = x + 1 + (scTri k + k) from by omega] at e1
      have h := e1.trans e2
      show RS.SC.StepsN (6 * k + 13 + scTriSteps k)
        (scAppList .S (scNum (x + 1 + (scTri k + (k + 1) + (k + 1))) ::
          scNum (x + (scTri k + (k + 1) + (k + 1))) :: scNum (k + 1) :: R)) _
      rw [show x + 1 + (scTri k + (k + 1) + (k + 1)) = k + (x + (scTri k + k)) + 3 from by omega,
        show x + (scTri k + (k + 1) + (k + 1)) = k + (x + (scTri k + k)) + 2 from by omega]
      exact h

/-- **THE TRIANGULAR DESCENT**: `Q0(a, T(a) + 2a + x + 1) ⟶^{6a+2+Σ} S N_{x+1} N_x S (C C C) (S (C C))` —
the run computes `r = d − T(a) − 2a = x + 1`. -/
theorem sc_tri_descent (a x : Nat) :
    RS.SC.StepsN (6 * a + 2 + scTriSteps a) (scQ0 a (scTri a + 2 * a + x + 1))
      (scAppList .S [scNum (x + 1), scNum x, .S, scTriX, scTriY]) := by
  have e1 := sc_tri_entry a (x + (scTri a + a)) [scTriX, scTriY]
  have e2 := sc_tri_rounds x [scTriX, scTriY] a
  rw [show x + (scTri a + a) + 1 = x + 1 + (scTri a + a) from by omega] at e1
  have h := e1.trans e2
  unfold scQ0
  rw [show scTri a + 2 * a + x + 1 = a + (x + (scTri a + a)) + 1 from by omega]
  exact h

/-- The big endgame's normal form `C (S (C C)) (S C C)`. -/
def scTriNfBig : SCTerm := .app (.app .C (.app .S (.app .C .C))) (.app (.app .S .C) .C)

theorem scTriNfBig_normal : scSucc scTriNfBig = [] := rfl

/-- The `r = 2` normal form `C (C (C C)) (S (C C))`. -/
def scTriNfTwo : SCTerm := .app (.app .C (.app .C (.app .C .C))) (.app .S (.app .C .C))

theorem scTriNfTwo_normal : scSucc scTriNfTwo = [] := rfl

/-- The big endgame's head: `S N_{y+3} N_{y+2} S X₀ Y₀ ⟶^{24} N_y N_y N_y C C Y₀`. -/
theorem sc_tri_end_head (y : Nat) :
    RS.SC.StepsN 24 (scAppList .S [scNum (y + 3), scNum (y + 2), .S, scTriX, scTriY])
      (scAppList (scNum y) [scNum y, scNum y, .C, .C, scTriY]) := by
  unfold scTriX scTriY
  have e1 := sc_S_fire (scNum (y + 3)) (scNum (y + 2)) .S [(.app (.app .C .C) .C), (.app .S (.app .C .C))]
  have e2 := sc_num_rotate (y + 2) .S (.app (scNum (y + 2)) .S) [(.app (.app .C .C) .C), (.app .S (.app .C .C))]
  have e3 := sc_S_fire (.app (scNum (y + 2)) .S) (scNum (y + 2)) (.app (.app .C .C) .C) [(.app .S (.app .C .C))]
  have e4 := sc_num_rotate (y + 1) .S (.app (.app .C .C) .C) [(.app (scNum (y + 2)) (.app (.app .C .C) .C)), (.app .S (.app .C .C))]
  have e5 := sc_S_fire (.app (.app .C .C) .C) (scNum (y + 1)) (.app (scNum (y + 2)) (.app (.app .C .C) .C)) [(.app .S (.app .C .C))]
  have e6 := sc_C_fire .C .C (.app (scNum (y + 2)) (.app (.app .C .C) .C)) [(.app (scNum (y + 1)) (.app (scNum (y + 2)) (.app (.app .C .C) .C))), (.app .S (.app .C .C))]
  have e7 := sc_C_fire (.app (scNum (y + 2)) (.app (.app .C .C) .C)) .C (.app (scNum (y + 1)) (.app (scNum (y + 2)) (.app (.app .C .C) .C))) [(.app .S (.app .C .C))]
  have e8 := sc_num_rotate (y + 1) (.app (.app .C .C) .C) (.app (scNum (y + 1)) (.app (scNum (y + 2)) (.app (.app .C .C) .C))) [.C, (.app .S (.app .C .C))]
  have e9 := sc_C_fire .C .C (.app (scNum (y + 1)) (.app (scNum (y + 2)) (.app (.app .C .C) .C))) [(scNum (y + 1)), .C, (.app .S (.app .C .C))]
  have e10 := sc_C_fire (.app (scNum (y + 1)) (.app (scNum (y + 2)) (.app (.app .C .C) .C))) .C (scNum (y + 1)) [.C, (.app .S (.app .C .C))]
  have e11 := sc_num_rotate y (.app (scNum (y + 2)) (.app (.app .C .C) .C)) (scNum (y + 1)) [.C, .C, (.app .S (.app .C .C))]
  have e12 := sc_num_rotate (y + 1) (.app (.app .C .C) .C) (scNum (y + 1)) [(scNum y), .C, .C, (.app .S (.app .C .C))]
  have e13 := sc_C_fire .C .C (scNum (y + 1)) [(scNum (y + 1)), (scNum y), .C, .C, (.app .S (.app .C .C))]
  have e14 := sc_C_fire (scNum (y + 1)) .C (scNum (y + 1)) [(scNum y), .C, .C, (.app .S (.app .C .C))]
  have e15 := sc_num_rotate y (scNum (y + 1)) .C [(scNum y), .C, .C, (.app .S (.app .C .C))]
  have e16 := sc_num_rotate y .C (scNum y) [(scNum y), .C, .C, (.app .S (.app .C .C))]
  have e17 := sc_C_fire (scNum y) (scNum y) (scNum y) [.C, .C, (.app .S (.app .C .C))]
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans (e14.trans (e15.trans (e16.trans (e17))))))))))))))))

/-- The big endgame's tail: `S S S C C Y₀ ⟶³ C Y₀ (S C C)`. -/
theorem sc_tri_end_tail :
    RS.SC.StepsN 3 (scAppList .S [.S, .S, .C, .C, scTriY]) scTriNfBig := by
  unfold scTriNfBig scTriY
  have t1 := sc_S_fire .S .S .C [.C, (.app .S (.app .C .C))]
  have t2 := sc_S_fire .C (.app .S .C) .C [(.app .S (.app .C .C))]
  have t3 := sc_C_fire .C (.app (.app .S .C) .C) (.app .S (.app .C .C)) []
  exact t1.trans (t2.trans (t3))

/-- **THE BIG ENDGAME** (`r = y + 3`): `S N_{y+3} N_{y+2} S X₀ Y₀ ⟶^{6y+27}` a normal form. -/
theorem sc_tri_end_big (y : Nat) :
    RS.SC.StepsN (6 * y + 27) (scAppList .S [scNum (y + 3), scNum (y + 2), .S, scTriX, scTriY])
      scTriNfBig := by
  have e2 := sc_triple_first y 0 0 [.C, .C, scTriY]
  rw [Nat.add_zero] at e2
  have h := (sc_tri_end_head y).trans (e2.trans sc_tri_end_tail)
  rw [show 24 + (6 * y + 3) = 6 * y + 27 from by omega] at h
  exact h

/-- **THE `r = 2` ENDGAME**: `S N_2 N_1 S X₀ Y₀ ⟶^{23} C (C (C C)) (S (C C))`, a normal form. -/
theorem sc_tri_end_two :
    RS.SC.StepsN 23 (scAppList .S [scNum 2, scNum 1, .S, scTriX, scTriY]) scTriNfTwo := by
  unfold scTriNfTwo scTriX scTriY
  have s1 := sc_S_fire (scNum 2) (scNum 1) .S [(.app (.app .C .C) .C), (.app .S (.app .C .C))]
  have s2 := sc_num_rotate 1 .S (.app (scNum 1) .S) [(.app (.app .C .C) .C), (.app .S (.app .C .C))]
  have s3 := sc_S_fire (.app (scNum 1) .S) (scNum 1) (.app (.app .C .C) .C) [(.app .S (.app .C .C))]
  have s4 := sc_num_rotate 0 .S (.app (.app .C .C) .C) [(.app (scNum 1) (.app (.app .C .C) .C)), (.app .S (.app .C .C))]
  have s5 := sc_S_fire (.app (.app .C .C) .C) .S (.app (scNum 1) (.app (.app .C .C) .C)) [(.app .S (.app .C .C))]
  have s6 := sc_C_fire .C .C (.app (scNum 1) (.app (.app .C .C) .C)) [(.app .S (.app (scNum 1) (.app (.app .C .C) .C))), (.app .S (.app .C .C))]
  have s7 := sc_C_fire (.app (scNum 1) (.app (.app .C .C) .C)) .C (.app .S (.app (scNum 1) (.app (.app .C .C) .C))) [(.app .S (.app .C .C))]
  have s8 := sc_num_rotate 0 (.app (.app .C .C) .C) (.app .S (.app (scNum 1) (.app (.app .C .C) .C))) [.C, (.app .S (.app .C .C))]
  have s9 := sc_C_fire .C .C (.app .S (.app (scNum 1) (.app (.app .C .C) .C))) [.S, .C, (.app .S (.app .C .C))]
  have s10 := sc_C_fire (.app .S (.app (scNum 1) (.app (.app .C .C) .C))) .C .S [.C, (.app .S (.app .C .C))]
  have s11 := sc_S_fire (.app (scNum 1) (.app (.app .C .C) .C)) .S .C [.C, (.app .S (.app .C .C))]
  have s12 := sc_num_rotate 0 (.app (.app .C .C) .C) .C [(.app .S .C), .C, (.app .S (.app .C .C))]
  have s13 := sc_C_fire .C .C .C [.S, (.app .S .C), .C, (.app .S (.app .C .C))]
  have s14 := sc_C_fire .C .C .S [(.app .S .C), .C, (.app .S (.app .C .C))]
  have s15 := sc_C_fire .S .C (.app .S .C) [.C, (.app .S (.app .C .C))]
  have s16 := sc_S_fire (.app .S .C) .C .C [(.app .S (.app .C .C))]
  have s17 := sc_S_fire .C .C (.app .C .C) [(.app .S (.app .C .C))]
  have s18 := sc_C_fire (.app .C .C) (.app .C (.app .C .C)) (.app .S (.app .C .C)) []
  have s19 := sc_C_fire .C (.app .S (.app .C .C)) (.app .C (.app .C .C)) []
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans (s10.trans (s11.trans (s12.trans (s13.trans (s14.trans (s15.trans (s16.trans (s17.trans (s18.trans (s19))))))))))))))))))

/-- `W = C C C (S (C C C)) (S (C C))`. -/
def scTriW : SCTerm := scAppList scTriX [.app .S scTriX, scTriY]

/-- `V = S (C C) W`. -/
def scTriV : SCTerm := .app (.app .S (.app .C .C)) scTriW

/-- The `r = 1` loop head `H = W V C`. -/
def scTriH : SCTerm := scAppList scTriW [scTriV, .C]

/-- `S N_1 S S X₀ Y₀ ⟶⁹ H`. -/
theorem sc_tri_one_entry :
    RS.SC.StepsN 9 (scAppList .S [scNum 1, .S, .S, scTriX, scTriY]) scTriH := by
  unfold scTriH scTriV scTriW scTriX scTriY
  have p1 := sc_S_fire (scNum 1) .S .S [(.app (.app .C .C) .C), (.app .S (.app .C .C))]
  have p2 := sc_num_rotate 0 .S (.app .S .S) [(.app (.app .C .C) .C), (.app .S (.app .C .C))]
  have p3 := sc_S_fire (.app .S .S) .S (.app (.app .C .C) .C) [(.app .S (.app .C .C))]
  have p4 := sc_S_fire .S (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C)) [(.app .S (.app .C .C))]
  have p5 := sc_S_fire (.app .S (.app (.app .C .C) .C)) (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)) []
  have p6 := sc_S_fire (.app (.app .C .C) .C) (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C))) []
  have p7 := sc_C_fire .C .C (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C))) [(.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C))))]
  have p8 := sc_C_fire (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C))) .C (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))) []
  exact p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans (p7.trans (p8)))))))

/-- **THE HEAD-PREFIX REPETITION**: `H ⟶^{13} H V C`. -/
theorem sc_tri_one_rep : RS.SC.StepsN 13 scTriH (scAppList scTriH [scTriV, .C]) := by
  unfold scTriH scTriV scTriW scTriX scTriY
  have c1 := sc_C_fire .C .C (.app .S (.app (.app .C .C) .C)) [(.app .S (.app .C .C)), (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))), .C]
  have c2 := sc_C_fire (.app .S (.app (.app .C .C) .C)) .C (.app .S (.app .C .C)) [(.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))), .C]
  have c3 := sc_S_fire (.app (.app .C .C) .C) (.app .S (.app .C .C)) .C [(.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))), .C]
  have c4 := sc_C_fire .C .C .C [(.app (.app .S (.app .C .C)) .C), (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))), .C]
  have c5 := sc_C_fire .C .C (.app (.app .S (.app .C .C)) .C) [(.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))), .C]
  have c6 := sc_C_fire (.app (.app .S (.app .C .C)) .C) .C (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))) [.C]
  have c7 := sc_S_fire (.app .C .C) .C (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))) [.C, .C]
  have c8 := sc_C_fire .C (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))) (.app .C (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C))))) [.C, .C]
  have c9 := sc_C_fire (.app .C (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))) .C [.C]
  have c10 := sc_C_fire (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))) .C (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))) [.C]
  have c11 := sc_S_fire (.app .C .C) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))) [.C, .C]
  have c12 := sc_C_fire .C (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))) (.app (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C))))) [.C, .C]
  have c13 := sc_C_fire (.app (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C))) (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C))))) (.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))) .C [.C]
  exact c1.trans (c2.trans (c3.trans (c4.trans (c5.trans (c6.trans (c7.trans (c8.trans (c9.trans (c10.trans (c11.trans (c12.trans (c13))))))))))))

/-- A head state that recurs with extra trailing arguments, `t ⟶⁺ t L`, is not strongly normalizing:
`t M ⟶⁺ t (L ++ M)` for every tail `M`, an infinite reduction. -/
theorem sc_rep_not_sn {t : SCTerm} {L : List SCTerm} {n : Nat}
    (h : RS.SC.StepsN (n + 1) t (scAppList t L)) : ¬ SCSN t := by
  have key : ∀ u, SCSN u → ∀ (m : Nat) (M : List SCTerm), RS.SC.StepsN m u (scAppList t M) → False := by
    intro u hu
    induction hu with
    | intro x _ ih =>
        intro m M hm
        have h' := scStepsN_appList M h
        rw [← scAppList_append] at h'
        obtain ⟨b, s, rest⟩ := sc_stepsN_succ_inv (k := m + n) (hm.trans h')
        exact ih b s (m + n) (L ++ M) rest
  exact fun hs => key t hs 0 [] (@RS.StepsN.refl RS.SC t)

/-- A term reaching a head-prefix repetition is not weakly normalizing (by conservation). -/
theorem sc_not_wn_of_rep {t u : SCTerm} {L : List SCTerm} {n : Nat} (h : RS.SC.Steps t u)
    (hr : RS.SC.StepsN (n + 1) u (scAppList u L)) : ¬ SCWN t :=
  fun hwn => sc_rep_not_sn hr (scSN_of_wn_reduct h hwn)

/-- **THE `r = 1` ENDGAME DIVERGES**: `S N_1 S S X₀ Y₀` has no normal form. -/
theorem sc_tri_end_one : ¬ SCWN (scAppList .S [scNum 1, .S, .S, scTriX, scTriY]) :=
  sc_not_wn_of_rep (n := 12) sc_tri_one_entry.toSteps sc_tri_one_rep

/-- **THE TRIANGULAR TESTER** (Stage 408): on and above the parabola, `Q0(a, T(a) + 2a + r + 1)`
normalizes exactly when `r ≠ 0` — for every `a`. -/
theorem sc_tri_tester (a r : Nat) : SCWN (scQ0 a (scTri a + 2 * a + r + 1)) ↔ r ≠ 0 := by
  match r with
  | 0 =>
      refine ⟨fun hwn => absurd hwn ?_, fun h => absurd rfl h⟩
      exact sc_not_wn_of_rep (n := 12) ((sc_tri_descent a 0).trans sc_tri_one_entry).toSteps
        sc_tri_one_rep
  | 1 =>
      refine ⟨fun _ => Nat.one_ne_zero, fun _ => ?_⟩
      exact ⟨scTriNfTwo, ((sc_tri_descent a 1).trans sc_tri_end_two).toSteps, scTriNfTwo_normal⟩
  | y + 2 =>
      refine ⟨fun _ => Nat.succ_ne_zero _, fun _ => ?_⟩
      exact ⟨scTriNfBig, ((sc_tri_descent a (y + 2)).trans (sc_tri_end_big y)).toSteps,
        scTriNfBig_normal⟩

/-- **THE COLUMN MAXIMUM**: in every column `a`, `Q0(a, T(a) + 2a + 1)` diverges and `Q0(a, d)` halts for
every larger `d` — the largest divergent `d` grows quadratically in `a`. -/
theorem sc_tri_column (a : Nat) :
    ¬ SCWN (scQ0 a (scTri a + 2 * a + 1)) ∧
      ∀ d, scTri a + 2 * a + 1 < d → SCWN (scQ0 a d) := by
  refine ⟨fun hwn => ?_, fun d hd => ?_⟩
  · have h := (sc_tri_tester a 0).mp
    rw [Nat.add_zero] at h
    exact h hwn rfl
  · obtain ⟨r, rfl⟩ : ∃ r, d = scTri a + 2 * a + (r + 1) + 1 := ⟨d - (scTri a + 2 * a + 2), by omega⟩
    exact (sc_tri_tester a (r + 1)).mpr (Nat.succ_ne_zero r)

-- #### Stage 408, part 2: BELOW THE PARABOLA — the full characterization.
-- Write `D(x, k) = S N_{x+1} N_x N_k R₀` (`scTriD`; the descent state, `R₀ = [C C C, S (C C)]`) and
-- `Z(B, C) = S S N_B N_C R₀` (`scTriZ`). A legal round is `D(k + 2 + z, k + 1) ⟶ D(z, k)`. When the round is
-- illegal (`x ≤ k`, counter `k`):
--  · for `k ≥ 4` the run leaves the descent through ≤ 4 generic macro steps
--    `S N_{A+1} N_B N_{C+1} R ⟶⁵ N_B N_{C+1} N_A N_C R` (`sc_tri_pre`) plus a triple countdown each, and lands
--    on some `Z(B, C)` with `B ≤ C` (`sc_tri_exit`), and every such `Z` HALTS (`sc_tri_z_halts`: five uniform
--    chains and three small cases);
--  · for `k ≤ 3` the nine exits are fixed terms, decided by a verified leftmost-outermost runner (`scLORun`,
--    `scLORun_sound`): four head-prefix repetitions (`k = 1, x = 0`; `k = 2, x ∈ {0, 1}`; `k = 3, x = 2`) and
--    five normal forms.
-- By induction on the counter (`sc_tri_fate`): `SCWN (D(x, k)) ↔ ¬ scTriDiv x k`, where `scTriDiv x k` says
-- `x + 1 − T(k) − k ∈ {1, −1, −3, −4, −6}`. Hence (`sc_tri_full`) for EVERY `a < d`:
-- `Q0(a, d)` diverges exactly when `d − T(a) − 2a ∈ {1, −1, −3, −4, −6}` (the probe's rule, with no small-a
-- exceptions on `a < d`).

/-- WN pushes forward along reachability (conservation: a reduct of a WN term is SN, hence WN). -/
theorem sc_wn_reduct {t u : SCTerm} (h : RS.SC.Steps t u) (ht : SCWN t) : SCWN u := by
  obtain ⟨n, hn, hnf⟩ := scSN_wn (scSN_of_wn_reduct h ht)
  exact ⟨n, hn, scSucc_nil_of_normal hnf⟩

/-- Reachability preserves weak normalization in both directions. -/
theorem sc_wn_iff_of_steps {t u : SCTerm} (h : RS.SC.Steps t u) : SCWN t ↔ SCWN u :=
  ⟨sc_wn_reduct h, scWN_of_steps h⟩

/-- A leftmost-outermost runner with fuel: the number of steps taken and the term reached. -/
def scLORun : Nat → SCTerm → Nat × SCTerm
  | 0, t => (0, t)
  | n + 1, t =>
      match scSucc t with
      | [] => (0, t)
      | u :: _ => ((scLORun n u).1 + 1, (scLORun n u).2)

/-- The runner is a reduction. -/
theorem scLORun_sound : ∀ (n : Nat) (t : SCTerm), RS.SC.StepsN (scLORun n t).1 t (scLORun n t).2
  | 0, t => @RS.StepsN.refl RS.SC t
  | n + 1, t => by
      unfold scLORun
      split
      · exact @RS.StepsN.refl RS.SC t
      · next u l h =>
          have hu : u ∈ scSucc t := by rw [h]; exact List.Mem.head l
          exact RS.StepsN.tail (scSucc_sound hu) (scLORun_sound n u)

/-- A run ending on a normal form certifies weak normalization. -/
theorem sc_wn_of_run {t : SCTerm} (n : Nat) (h : scSucc (scLORun n t).2 = []) : SCWN t :=
  ⟨_, (scLORun_sound n t).toSteps, h⟩

/-- A run reaching a head-prefix repetition certifies non-normalization. -/
theorem sc_not_wn_of_run_rep {t : SCTerm} (i m : Nat) (L : List SCTerm)
    (h : scLORun (m + 1) (scLORun i t).2 = (m + 1, scAppList (scLORun i t).2 L)) : ¬ SCWN t := by
  have hs := scLORun_sound (m + 1) (scLORun i t).2
  rw [h] at hs
  exact sc_not_wn_of_rep (scLORun_sound i t).toSteps hs

/-- The descent state `D(x, k) = S N_{x+1} N_x N_k (C C C) (S (C C))`. -/
def scTriD (x k : Nat) : SCTerm := scAppList .S [scNum (x + 1), scNum x, scNum k, scTriX, scTriY]

/-- The exit state `Z(B, C) = S S N_B N_C (C C C) (S (C C))`. -/
def scTriZ (B C : Nat) : SCTerm := scAppList .S [.S, scNum B, scNum C, scTriX, scTriY]

/-- The divergence rule for `D(x, k)`: `x + 1 − T(k) − k ∈ {1, −1, −3, −4, −6}`. -/
def scTriDiv (x k : Nat) : Prop :=
  x = scTri k + k ∨ x + 2 = scTri k + k ∨ x + 4 = scTri k + k ∨ x + 5 = scTri k + k ∨
    x + 7 = scTri k + k

/-- The generic macro prefix `S N_{A+1} N_B N_{C+1} R ⟶⁵ N_B N_{C+1} N_A N_C R`. -/
theorem sc_tri_pre (A B C : Nat) (R : List SCTerm) :
    RS.SC.StepsN 5 (scAppList .S (scNum (A + 1) :: scNum B :: scNum (C + 1) :: R))
      (scAppList (scNum B) (scNum (C + 1) :: scNum A :: scNum C :: R)) :=
  (sc_S_fire (scNum (A + 1)) (scNum B) (scNum (C + 1)) R).trans
    ((sc_num_rotate A (scNum (C + 1)) (.app (scNum B) (scNum (C + 1))) R).trans
      (sc_num_rotate C (.app (scNum B) (scNum (C + 1))) (scNum A) R))

/-- The tail `S S S C Y₀ ⟶² C Y₀ (S C Y₀)`, a normal form. -/
def scTriNfS : SCTerm := .app (.app .C scTriY) (.app (.app .S .C) scTriY)

theorem scTriNfS_normal : scSucc scTriNfS = [] := rfl

theorem sc_tri_sssc : RS.SC.StepsN 2 (scAppList .S [.S, .S, .C, scTriY]) scTriNfS := by
  unfold scTriNfS scTriY
  have e1 := sc_S_fire .S .S .C [(.app .S (.app .C .C))]
  have e2 := sc_S_fire .C (.app .S .C) (.app .S (.app .C .C)) []
  exact e1.trans (e2)

/-- `Z(0, c+2) ⟶^{18} N_c N_c N_c C Y₀`. -/
theorem sc_tri_z0_head (c : Nat) :
    RS.SC.StepsN 18 (scTriZ 0 (c + 2)) (scAppList (scNum c) [scNum c, scNum c, .C, scTriY]) := by
  unfold scTriZ scTriX scTriY
  have e1 := sc_S_fire .S .S (scNum (c + 2)) [(.app (.app .C .C) .C), (.app .S (.app .C .C))]
  have e2 := sc_S_fire (scNum (c + 2)) (.app .S (scNum (c + 2))) (.app (.app .C .C) .C) [(.app .S (.app .C .C))]
  have e3 := sc_num_rotate (c + 1) (.app (.app .C .C) .C) (.app (.app .S (scNum (c + 2))) (.app (.app .C .C) .C)) [(.app .S (.app .C .C))]
  have e4 := sc_C_fire .C .C (.app (.app .S (scNum (c + 2))) (.app (.app .C .C) .C)) [(scNum (c + 1)), (.app .S (.app .C .C))]
  have e5 := sc_C_fire (.app (.app .S (scNum (c + 2))) (.app (.app .C .C) .C)) .C (scNum (c + 1)) [(.app .S (.app .C .C))]
  have e6 := sc_S_fire (scNum (c + 2)) (.app (.app .C .C) .C) (scNum (c + 1)) [.C, (.app .S (.app .C .C))]
  have e7 := sc_num_rotate (c + 1) (scNum (c + 1)) (.app (.app (.app .C .C) .C) (scNum (c + 1))) [.C, (.app .S (.app .C .C))]
  have e8 := sc_num_rotate c (.app (.app (.app .C .C) .C) (scNum (c + 1))) (scNum (c + 1)) [.C, (.app .S (.app .C .C))]
  have e9 := sc_C_fire .C .C (scNum (c + 1)) [(scNum (c + 1)), (scNum c), .C, (.app .S (.app .C .C))]
  have e10 := sc_C_fire (scNum (c + 1)) .C (scNum (c + 1)) [(scNum c), .C, (.app .S (.app .C .C))]
  have e11 := sc_num_rotate c (scNum (c + 1)) .C [(scNum c), .C, (.app .S (.app .C .C))]
  have e12 := sc_num_rotate c .C (scNum c) [(scNum c), .C, (.app .S (.app .C .C))]
  have e13 := sc_C_fire (scNum c) (scNum c) (scNum c) [.C, (.app .S (.app .C .C))]
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans (e13))))))))))))

/-- `Z(1, c+2) ⟶^{20} N_c N_c N_c C Y₀`. -/
theorem sc_tri_z1_head (c : Nat) :
    RS.SC.StepsN 20 (scTriZ 1 (c + 2)) (scAppList (scNum c) [scNum c, scNum c, .C, scTriY]) := by
  unfold scTriZ scTriX scTriY
  have e1 := sc_S_fire .S (scNum 1) (scNum (c + 2)) [(.app (.app .C .C) .C), (.app .S (.app .C .C))]
  have e2 := sc_S_fire (scNum (c + 2)) (.app (scNum 1) (scNum (c + 2))) (.app (.app .C .C) .C) [(.app .S (.app .C .C))]
  have e3 := sc_num_rotate (c + 1) (.app (.app .C .C) .C) (.app (.app (scNum 1) (scNum (c + 2))) (.app (.app .C .C) .C)) [(.app .S (.app .C .C))]
  have e4 := sc_C_fire .C .C (.app (.app (scNum 1) (scNum (c + 2))) (.app (.app .C .C) .C)) [(scNum (c + 1)), (.app .S (.app .C .C))]
  have e5 := sc_C_fire (.app (.app (scNum 1) (scNum (c + 2))) (.app (.app .C .C) .C)) .C (scNum (c + 1)) [(.app .S (.app .C .C))]
  have e6 := sc_num_rotate 0 (scNum (c + 2)) (.app (.app .C .C) .C) [(scNum (c + 1)), .C, (.app .S (.app .C .C))]
  have e7 := sc_num_rotate (c + 1) (.app (.app .C .C) .C) .S [(scNum (c + 1)), .C, (.app .S (.app .C .C))]
  have e8 := sc_C_fire .C .C .S [(scNum (c + 1)), (scNum (c + 1)), .C, (.app .S (.app .C .C))]
  have e9 := sc_C_fire .S .C (scNum (c + 1)) [(scNum (c + 1)), .C, (.app .S (.app .C .C))]
  have e10 := sc_S_fire (scNum (c + 1)) .C (scNum (c + 1)) [.C, (.app .S (.app .C .C))]
  have e11 := sc_num_rotate c (scNum (c + 1)) (.app .C (scNum (c + 1))) [.C, (.app .S (.app .C .C))]
  have e12 := sc_num_rotate c (.app .C (scNum (c + 1))) (scNum c) [.C, (.app .S (.app .C .C))]
  have e13 := sc_C_fire (scNum (c + 1)) (scNum c) (scNum c) [.C, (.app .S (.app .C .C))]
  have e14 := sc_num_rotate c (scNum c) (scNum c) [.C, (.app .S (.app .C .C))]
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12.trans (e13.trans (e14)))))))))))))

/-- The tie tail: `N_c N_c N_c C Y₀ ⟶^{6c+2}` a normal form. -/
theorem sc_tri_tie_tail (c : Nat) :
    RS.SC.StepsN (6 * c + 2) (scAppList (scNum c) [scNum c, scNum c, .C, scTriY]) scTriNfS :=
  (sc_triple_first c 0 0 [.C, scTriY]).trans sc_tri_sssc

/-- `Z(b+2, b+u+3) ⟶^{17} N_b N_{b+u+2} N_{b+u+1} C Y₀`. -/
theorem sc_tri_zgen_head (b u : Nat) :
    RS.SC.StepsN 17 (scTriZ (b + 2) (b + u + 3))
      (scAppList (scNum b) [scNum (b + u + 2), scNum (b + u + 1), .C, scTriY]) := by
  unfold scTriZ scTriX scTriY
  have e1 := sc_S_fire .S (scNum (b + 2)) (scNum (b + u + 3)) [(.app (.app .C .C) .C), (.app .S (.app .C .C))]
  have e2 := sc_S_fire (scNum (b + u + 3)) (.app (scNum (b + 2)) (scNum (b + u + 3))) (.app (.app .C .C) .C) [(.app .S (.app .C .C))]
  have e3 := sc_num_rotate (b + u + 2) (.app (.app .C .C) .C) (.app (.app (scNum (b + 2)) (scNum (b + u + 3))) (.app (.app .C .C) .C)) [(.app .S (.app .C .C))]
  have e4 := sc_C_fire .C .C (.app (.app (scNum (b + 2)) (scNum (b + u + 3))) (.app (.app .C .C) .C)) [(scNum (b + u + 2)), (.app .S (.app .C .C))]
  have e5 := sc_C_fire (.app (.app (scNum (b + 2)) (scNum (b + u + 3))) (.app (.app .C .C) .C)) .C (scNum (b + u + 2)) [(.app .S (.app .C .C))]
  have e6 := sc_num_rotate (b + 1) (scNum (b + u + 3)) (.app (.app .C .C) .C) [(scNum (b + u + 2)), .C, (.app .S (.app .C .C))]
  have e7 := sc_num_rotate (b + u + 2) (.app (.app .C .C) .C) (scNum (b + 1)) [(scNum (b + u + 2)), .C, (.app .S (.app .C .C))]
  have e8 := sc_C_fire .C .C (scNum (b + 1)) [(scNum (b + u + 2)), (scNum (b + u + 2)), .C, (.app .S (.app .C .C))]
  have e9 := sc_C_fire (scNum (b + 1)) .C (scNum (b + u + 2)) [(scNum (b + u + 2)), .C, (.app .S (.app .C .C))]
  have e10 := sc_num_rotate b (scNum (b + u + 2)) .C [(scNum (b + u + 2)), .C, (.app .S (.app .C .C))]
  have e11 := sc_num_rotate (b + u + 1) .C (scNum b) [(scNum (b + u + 2)), .C, (.app .S (.app .C .C))]
  have e12 := sc_C_fire (scNum b) (scNum (b + u + 1)) (scNum (b + u + 2)) [.C, (.app .S (.app .C .C))]
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12)))))))))))

/-- The generic tail's normal form `C (C N_u N_u) N_u`. -/
def scTriNfG (u : Nat) : SCTerm := scAppList .C [scAppList .C [scNum u, scNum u], scNum u]

theorem scTriNfG_normal (u : Nat) : scSucc (scTriNfG u) = [] :=
  scSucc_2spine_nil (.inr rfl) (scSucc_2spine_nil (.inr rfl) (scNum_normal u) (scNum_normal u))
    (scNum_normal u)

/-- `S N_{u+2} N_{u+1} C Y₀ ⟶^{10} C (C N_u N_u) N_u`. -/
theorem sc_tri_zgen_tail (u : Nat) :
    RS.SC.StepsN 10 (scAppList .S [scNum (u + 2), scNum (u + 1), .C, scTriY]) (scTriNfG u) := by
  have h : RS.SC.StepsN 9 (scAppList .S [scNum (u + 2), scNum (u + 1), .C, scTriY])
      (scAppList .C [.app (scNum (u + 1)) (scNum u), scNum u]) := by
    unfold scTriY
    have e1 := sc_S_fire (scNum (u + 2)) (scNum (u + 1)) .C [(.app .S (.app .C .C))]
    have e2 := sc_num_rotate (u + 1) .C (.app (scNum (u + 1)) .C) [(.app .S (.app .C .C))]
    have e3 := sc_C_fire (.app (scNum (u + 1)) .C) (scNum (u + 1)) (.app .S (.app .C .C)) []
    have e4 := sc_num_rotate u .C (.app .S (.app .C .C)) [(scNum (u + 1))]
    have e5 := sc_C_fire (.app .S (.app .C .C)) (scNum u) (scNum (u + 1)) []
    have e6 := sc_S_fire (.app .C .C) (scNum (u + 1)) (scNum u) []
    have e7 := sc_C_fire .C (scNum u) (.app (scNum (u + 1)) (scNum u)) []
    exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7))))))
  have s : SCStep (scAppList .C [.app (scNum (u + 1)) (scNum u), scNum u]) (scTriNfG u) :=
    SCStep.appL (SCStep.appR (SCStep.C_red .C (scNum u) (scNum u)))
  exact h.trans (RS.StepsN.tail s (@RS.StepsN.refl RS.SC _))

/-- `Z(b+2, b+2) ⟶^{17} N_b N_{b+1} N_b C Y₀`. -/
theorem sc_tri_zeq_head (b : Nat) :
    RS.SC.StepsN 17 (scTriZ (b + 2) (b + 2))
      (scAppList (scNum b) [scNum (b + 1), scNum b, .C, scTriY]) := by
  unfold scTriZ scTriX scTriY
  have e1 := sc_S_fire .S (scNum (b + 2)) (scNum (b + 2)) [(.app (.app .C .C) .C), (.app .S (.app .C .C))]
  have e2 := sc_S_fire (scNum (b + 2)) (.app (scNum (b + 2)) (scNum (b + 2))) (.app (.app .C .C) .C) [(.app .S (.app .C .C))]
  have e3 := sc_num_rotate (b + 1) (.app (.app .C .C) .C) (.app (.app (scNum (b + 2)) (scNum (b + 2))) (.app (.app .C .C) .C)) [(.app .S (.app .C .C))]
  have e4 := sc_C_fire .C .C (.app (.app (scNum (b + 2)) (scNum (b + 2))) (.app (.app .C .C) .C)) [(scNum (b + 1)), (.app .S (.app .C .C))]
  have e5 := sc_C_fire (.app (.app (scNum (b + 2)) (scNum (b + 2))) (.app (.app .C .C) .C)) .C (scNum (b + 1)) [(.app .S (.app .C .C))]
  have e6 := sc_num_rotate (b + 1) (scNum (b + 2)) (.app (.app .C .C) .C) [(scNum (b + 1)), .C, (.app .S (.app .C .C))]
  have e7 := sc_num_rotate (b + 1) (.app (.app .C .C) .C) (scNum (b + 1)) [(scNum (b + 1)), .C, (.app .S (.app .C .C))]
  have e8 := sc_C_fire .C .C (scNum (b + 1)) [(scNum (b + 1)), (scNum (b + 1)), .C, (.app .S (.app .C .C))]
  have e9 := sc_C_fire (scNum (b + 1)) .C (scNum (b + 1)) [(scNum (b + 1)), .C, (.app .S (.app .C .C))]
  have e10 := sc_num_rotate b (scNum (b + 1)) .C [(scNum (b + 1)), .C, (.app .S (.app .C .C))]
  have e11 := sc_num_rotate b .C (scNum b) [(scNum (b + 1)), .C, (.app .S (.app .C .C))]
  have e12 := sc_C_fire (scNum b) (scNum b) (scNum (b + 1)) [.C, (.app .S (.app .C .C))]
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans (e7.trans (e8.trans (e9.trans (e10.trans (e11.trans (e12)))))))))))

/-- The equal tail's normal form `C S (S (C C) S)`. -/
def scTriNfE : SCTerm := .app (.app .C .S) (.app scTriY .S)

theorem scTriNfE_normal : scSucc scTriNfE = [] := rfl

/-- `S N_1 S C Y₀ ⟶⁵ C S (Y₀ S)`. -/
theorem sc_tri_zeq_tail : RS.SC.StepsN 5 (scAppList .S [scNum 1, .S, .C, scTriY]) scTriNfE := by
  unfold scTriNfE scTriY
  have e1 := sc_S_fire (scNum 1) .S .C [(.app .S (.app .C .C))]
  have e2 := sc_num_rotate 0 .C (.app .S .C) [(.app .S (.app .C .C))]
  have e3 := sc_C_fire (.app .S .C) .S (.app .S (.app .C .C)) []
  have e4 := sc_S_fire .C (.app .S (.app .C .C)) .S []
  exact e1.trans (e2.trans (e3.trans (e4)))

/-- **EVERY EXIT STATE HALTS**: `Z(B, C)` is weakly normalizing whenever `B ≤ C`. -/
theorem sc_tri_z_halts (B C : Nat) (h : B ≤ C) : SCWN (scTriZ B C) := by
  match B, C, h with
  | 0, 0, _ => exact sc_wn_of_run 40 rfl
  | 0, 1, _ => exact sc_wn_of_run 40 rfl
  | 0, c + 2, _ => exact ⟨_, ((sc_tri_z0_head c).trans (sc_tri_tie_tail c)).toSteps, scTriNfS_normal⟩
  | 1, 1, _ => exact sc_wn_of_run 40 rfl
  | 1, c + 2, _ => exact ⟨_, ((sc_tri_z1_head c).trans (sc_tri_tie_tail c)).toSteps, scTriNfS_normal⟩
  | b + 2, C, h =>
      rcases Nat.lt_or_ge (b + 2) C with hlt | hge
      · obtain ⟨u, rfl⟩ : ∃ u, C = b + u + 3 := ⟨C - b - 3, by omega⟩
        have e2 := sc_triple_first b (u + 2) (u + 1) [.C, scTriY]
        rw [show b + (u + 2) = b + u + 2 from by omega, show b + (u + 1) = b + u + 1 from by omega]
          at e2
        exact ⟨_, ((sc_tri_zgen_head b u).trans (e2.trans (sc_tri_zgen_tail u))).toSteps,
          scTriNfG_normal u⟩
      · obtain rfl : C = b + 2 := by omega
        have e2 := sc_triple_first b 1 0 [.C, scTriY]
        exact ⟨_, ((sc_tri_zeq_head b).trans (e2.trans sc_tri_zeq_tail)).toSteps, scTriNfE_normal⟩
  | 1, 0, h => exact absurd h (by omega)

/-- **THE EXITS** (counter `K + 4`, illegal round `x ≤ K + 4`): `D(x, K+4)` reaches some `Z(B, C)`, `B ≤ C`. -/
theorem sc_tri_exit (K x : Nat) (hx : x ≤ K + 4) :
    ∃ B C, B ≤ C ∧ RS.SC.Steps (scTriD x (K + 4)) (scTriZ B C) := by
  unfold scTriD scTriZ
  rcases Nat.lt_or_ge x 2 with h2 | h2
  · match x, h2 with
    | 0, _ =>
        have e1 := sc_tri_pre 0 0 (K + 3) [scTriX, scTriY]
        have e2 := sc_tri_pre (K + 3) 0 (K + 2) [scTriX, scTriY]
        have e3 := sc_tri_pre (K + 2) (K + 3) (K + 1) [scTriX, scTriY]
        have e4 := sc_triple_second (K + 2) 0 0 (scNum (K + 1) :: [scTriX, scTriY])
        exact ⟨0, K + 1, Nat.zero_le _, (e1.trans (e2.trans (e3.trans e4))).toSteps⟩
    | 1, _ =>
        have e1 := sc_tri_pre 1 1 (K + 3) [scTriX, scTriY]
        have e2 := sc_triple_first 1 (K + 3) 0 (scNum (K + 3) :: [scTriX, scTriY])
        rw [show 1 + (K + 3) = K + 4 from by omega] at e2
        have e3 := sc_tri_pre (K + 2) 0 (K + 2) [scTriX, scTriY]
        have e4 := sc_tri_pre (K + 2) (K + 2) (K + 1) [scTriX, scTriY]
        have e5 := sc_triple_first (K + 2) 0 0 (scNum (K + 1) :: [scTriX, scTriY])
        exact ⟨0, K + 1, Nat.zero_le _,
          (e1.trans (e2.trans (e3.trans (e4.trans e5)))).toSteps⟩
  · rcases Nat.lt_or_ge x (K + 3) with h3 | h3
    · obtain ⟨q, w, rfl, rfl⟩ : ∃ q w, x = q + 2 ∧ K = q + w := ⟨x - 2, K + 2 - x, by omega, by omega⟩
      have e1 := sc_tri_pre (q + 2) (q + 2) (q + w + 3) [scTriX, scTriY]
      have e2 := sc_triple_first (q + 2) (w + 2) 0 (scNum (q + w + 3) :: [scTriX, scTriY])
      rw [show q + 2 + (w + 2) = q + w + 4 from by omega] at e2
      have e3 := sc_tri_pre (w + 1) 0 (q + w + 2) [scTriX, scTriY]
      have e4 := sc_tri_pre (q + w + 2) (w + 1) (q + w + 1) [scTriX, scTriY]
      have e5 := sc_triple_first (w + 1) (q + 1) (q + 1) (scNum (q + w + 1) :: [scTriX, scTriY])
      rw [show w + 1 + (q + 1) = q + w + 2 from by omega] at e5
      have e6 := sc_tri_pre q (q + 1) (q + w) [scTriX, scTriY]
      have e7 := sc_triple_third q 0 w (scNum (q + w) :: [scTriX, scTriY])
      exact ⟨w, q + w, Nat.le_add_left w q,
        (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7)))))).toSteps⟩
    · rcases Nat.lt_or_ge x (K + 4) with h4 | h4
      · obtain rfl : x = K + 3 := by omega
        have e1 := sc_tri_pre (K + 3) (K + 3) (K + 3) [scTriX, scTriY]
        have e2 := sc_triple_first (K + 3) 1 0 (scNum (K + 3) :: [scTriX, scTriY])
        have e3 := sc_tri_pre 0 0 (K + 2) [scTriX, scTriY]
        have e4 := sc_tri_pre (K + 2) 0 (K + 1) [scTriX, scTriY]
        have e5 := sc_tri_pre (K + 1) (K + 2) K [scTriX, scTriY]
        have e6 := sc_triple_second (K + 1) 0 0 (scNum K :: [scTriX, scTriY])
        exact ⟨0, K, Nat.zero_le _,
          (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))).toSteps⟩
      · obtain rfl : x = K + 4 := by omega
        have e1 := sc_tri_pre (K + 4) (K + 4) (K + 3) [scTriX, scTriY]
        have e2 := sc_triple_first (K + 4) 0 0 (scNum (K + 3) :: [scTriX, scTriY])
        exact ⟨0, K + 3, Nat.zero_le _, (e1.trans e2).toSteps⟩

theorem scTri_zero : scTri 0 = 0 := rfl
theorem scTri_one : scTri 1 = 1 := rfl
theorem scTri_two : scTri 2 = 3 := rfl
theorem scTri_three : scTri 3 = 6 := rfl

/-- Unfolding `T` four times: `T(j+4) = T(j) + 4j + 10`. -/
theorem scTri_add_four (j : Nat) : scTri (j + 4) = scTri j + (j + 1) + (j + 2) + (j + 3) + (j + 4) :=
  rfl

/-- A legal round preserves the divergence rule: `T(k+1) + (k+1) = T(k) + k + (k + 2)`. -/
theorem scTriDiv_round (k z : Nat) : scTriDiv (k + 2 + z) (k + 1) ↔ scTriDiv z k := by
  unfold scTriDiv
  rw [show scTri (k + 1) = scTri k + (k + 1) from rfl]
  constructor
  · intro h
    rcases h with h | h | h | h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  · intro h
    rcases h with h | h | h | h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

/-- The rule in the coordinates of `Q0`: `d = a + x + 1`, offsets of `d − T(a) − 2a`. -/
theorem scTriDiv_entry (a x : Nat) : scTriDiv x a ↔
    (a + x + 1 = scTri a + 2 * a + 1 ∨ a + x + 1 + 1 = scTri a + 2 * a ∨
      a + x + 1 + 3 = scTri a + 2 * a ∨ a + x + 1 + 4 = scTri a + 2 * a ∨
      a + x + 1 + 6 = scTri a + 2 * a) := by
  unfold scTriDiv
  constructor
  · intro h
    rcases h with h | h | h | h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  · intro h
    rcases h with h | h | h | h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

/-- **THE FATE OF A DESCENT STATE**: `D(x, k)` normalizes exactly when `¬ scTriDiv x k` — by induction on
the counter `k`. -/
theorem sc_tri_fate : ∀ (k x : Nat), SCWN (scTriD x k) ↔ ¬ scTriDiv x k
  | 0, x => by
      unfold scTriDiv
      match x with
      | 0 =>
          refine ⟨fun hwn => absurd hwn ?_, fun h => absurd (Or.inl rfl) h⟩
          exact sc_not_wn_of_rep (n := 12) sc_tri_one_entry.toSteps sc_tri_one_rep
      | 1 =>
          refine ⟨fun _ => by rw [scTri_zero]; omega, fun _ => ?_⟩
          exact ⟨scTriNfTwo, sc_tri_end_two.toSteps, scTriNfTwo_normal⟩
      | y + 2 =>
          refine ⟨fun _ => by rw [scTri_zero]; omega, fun _ => ?_⟩
          exact ⟨scTriNfBig, (sc_tri_end_big y).toSteps, scTriNfBig_normal⟩
  | k + 1, x => by
      rcases Nat.lt_or_ge x (k + 2) with hx | hx
      · -- the round at counter `k + 1` is illegal: an exit
        match k, x, hx with
        | 0, 0, _ => exact ⟨fun hwn => absurd hwn (sc_not_wn_of_run_rep 14 12 [(.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))), .C] rfl),
            fun h => absurd (Or.inr (Or.inl rfl)) h⟩
        | 0, 1, _ => exact ⟨fun _ => by unfold scTriDiv; rw [scTri_one]; omega,
            fun _ => sc_wn_of_run 40 rfl⟩
        | 1, 0, _ => exact ⟨fun hwn => absurd hwn (sc_not_wn_of_run_rep 40 6 [(.app (.app .S (.app .C .C)) (.app .C (.app .S (.app .C .C))))] rfl),
            fun h => absurd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h⟩
        | 1, 1, _ => exact ⟨fun hwn => absurd hwn (sc_not_wn_of_run_rep 25 12 [(.app (.app .S (.app .C .C)) (.app (.app (.app (.app .C .C) .C) (.app .S (.app (.app .C .C) .C))) (.app .S (.app .C .C)))), .C] rfl),
            fun h => absurd (Or.inr (Or.inr (Or.inl rfl))) h⟩
        | 1, 2, _ => exact ⟨fun _ => by unfold scTriDiv; rw [scTri_two]; omega,
            fun _ => sc_wn_of_run 40 rfl⟩
        | 2, 0, _ => exact ⟨fun _ => by unfold scTriDiv; rw [scTri_three]; omega,
            fun _ => sc_wn_of_run 50 rfl⟩
        | 2, 1, _ => exact ⟨fun _ => by unfold scTriDiv; rw [scTri_three]; omega,
            fun _ => sc_wn_of_run 50 rfl⟩
        | 2, 2, _ => exact ⟨fun hwn => absurd hwn (sc_not_wn_of_run_rep 57 6 [(.app (.app .S (.app .C .C)) (.app .C (.app .S (.app .C .C))))] rfl),
            fun h => absurd (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h⟩
        | 2, 3, _ => exact ⟨fun _ => by unfold scTriDiv; rw [scTri_three]; omega,
            fun _ => sc_wn_of_run 50 rfl⟩
        | 0, x + 2, hx => exact absurd hx (by omega)
        | 1, x + 3, hx => exact absurd hx (by omega)
        | 2, x + 4, hx => exact absurd hx (by omega)
        | j + 3, x, hx =>
            obtain ⟨B, C, hBC, hs⟩ := sc_tri_exit j x (by omega)
            refine ⟨fun _ => ?_, fun _ => scWN_of_steps hs (sc_tri_z_halts B C hBC)⟩
            unfold scTriDiv
            rw [scTri_add_four j]
            omega
      · -- a legal round: `D(k + 2 + z, k + 1) ⟶ D(z, k)`
        obtain ⟨z, rfl⟩ : ∃ z, x = k + 2 + z := ⟨x - (k + 2), by omega⟩
        have hr := sc_tri_round k z [scTriX, scTriY]
        have hs : RS.SC.Steps (scTriD (k + 2 + z) (k + 1)) (scTriD z k) := by
          unfold scTriD
          rw [show k + 2 + z + 1 = k + z + 3 from by omega, show k + 2 + z = k + z + 2 from by omega]
          exact hr.toSteps
        rw [sc_wn_iff_of_steps hs, sc_tri_fate k z, scTriDiv_round]

/-- **THE FULL TRIANGULAR RULE** (Stage 408): for every `a < d`, `Q0(a, d)` normalizes exactly when
`d − T(a) − 2a ∉ {1, −1, −3, −4, −6}`. -/
theorem sc_tri_full (a d : Nat) (h : a < d) :
    SCWN (scQ0 a d) ↔ ¬ (d = scTri a + 2 * a + 1 ∨ d + 1 = scTri a + 2 * a ∨
      d + 3 = scTri a + 2 * a ∨ d + 4 = scTri a + 2 * a ∨ d + 6 = scTri a + 2 * a) := by
  obtain ⟨x, rfl⟩ : ∃ x, d = a + x + 1 := ⟨d - a - 1, by omega⟩
  have hs : RS.SC.Steps (scQ0 a (a + x + 1)) (scTriD x a) := (sc_tri_entry a x [scTriX, scTriY]).toSteps
  rw [sc_wn_iff_of_steps hs, sc_tri_fate a x, scTriDiv_entry]
