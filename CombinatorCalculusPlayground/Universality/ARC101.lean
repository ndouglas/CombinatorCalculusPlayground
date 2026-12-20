import CombinatorCalculusPlayground.Universality.TwinKappa
import CombinatorCalculusPlayground.Universality.HnfAut
import CombinatorCalculusPlayground.Universality.ARBase

/-!
# Stage 564 (promoted from R91's Stage 563 prototype): C101 (the tower residual) — proved

Over `C45.GT Nat` (S-terms with inert constants; no K); atoms `b = c 1`, `c = c 2`.

**Theorem `c101`.** Let `x, y` be atom-free (closed S-terms, not necessarily normal), `x ≠ S`, `τ = S x y`, with
(i) `τ b ⟶* S p q` for some `p, q`; (ii) `τ b c ⟶* N` for some `N` with at least three `c`'s; (iii) not (`x = S S` and not C(y)), C(y): `y b c ⟶* S u v` for some
`u, v` (stated as `x = S S → ¬¬C(y)`, the curried form, no excluded middle). Then `x = t_{i+1}` (`i ∈ {1, 2, 3}`, i.e. `x ∈ {t₂, t₃, t₄}`) and `y` is a tower.

Method: the BEKW head-normalisation automaton (`HnfAut.d`, 35 states; its model property `HnfAut.model` is
kernel-checked in the library) read on terms with atoms, **every atom sent to state 34**. The state `st91` is invariant
under every S-step (`st91_steps`). A term of the form `S p q` (resp. `S p`) has a state in the set H2 (resp. H1).
* (ii) is reduced to hnf shapes (`ii_split`): if `M` is `c`-free and `M c ⟶* N` with `≥ 3` `c`'s, then `M ⟶* S p q`
  with `p ⟶* S p₁` or `p ⟶* S u v` or `q ⟶* S u v` (no normal form, no standardisation used).
* Towers are exactly the atom-free terms of state ≤ 5 (`tower_of_low`).
* x not a tower (state ≥ 6): the state of `τ b` is never in H2, so (i) fails (`certI`).
* x = S S, y not a tower: the state of `y b c` is never in H2, so (iii) fails (`certIII`).
* x = t_{n+1}, n ≥ 2: `τ b ⟶* S Gₙ Gₙ₊₁` (`tw_red91`), with `G₀ = b`, `G₁ = y b`; by confluence any `S p q` reduct
  has `p, q` in the states of `Gₙ, Gₙ₊₁`, which (for `n ∈ {2, 3}` and y not a tower, or for `n ≥ 4` and any y) are
  outside H1 ∪ H2 resp. H2, so (ii) fails (`certII23`, `certII4`).
-/

namespace R91C
open ARBase
open C45 (GT)
open C45.GT (S c)

local infixl:100 " ⬝ " => C45.GT.app

/-! ## The state with atoms at 34 -/

def st91 : GT Nat → Nat
  | .S => 0
  | .c _ => 34
  | .app f x => HnfAut.d (st91 f) (st91 x)

theorem st91_lt : ∀ t : GT Nat, st91 t < 35
  | .S => by decide
  | .c _ => show (34 : Nat) < 35 by decide
  | .app _ _ => HnfAut.d_lt _ _

theorem st91_step {t u : GT Nat} (h : GT.Step t u) : st91 u = st91 t := by
  induction h with
  | S_red a b z =>
    simp only [st91]
    exact (HnfAut.model _ _ _ (st91_lt a) (st91_lt b) (st91_lt z)).symm
  | appL _ ih => simp only [st91, ih]
  | appR _ ih => simp only [st91, ih]

/-- **the state is invariant under reduction** (atoms at state 34). -/
theorem st91_steps {t u : GT Nat} (h : GT.Steps t u) : st91 u = st91 t := by
  induction h with
  | refl => rfl
  | tail s _ ih => rw [ih, st91_step s]

/-! ## The sets H1 (states of `S p`) and H2 (states of `S p q`), as Boolean tables -/

def h1b : List Bool := (List.range 35).map fun s => (List.range 35).any fun a => HnfAut.d 0 a == s
def h2b : List Bool :=
  (List.range 35).map fun s => (List.range 35).any fun a => (List.range 35).any fun q => HnfAut.d (HnfAut.d 0 a) q == s
def inH1 (s : Nat) : Bool := h1b.getD s false
def inH2 (s : Nat) : Bool := h2b.getD s false

theorem h1_ok : HnfAut.allBelow 35 (fun a => inH1 (HnfAut.d 0 a)) = true := by decide
theorem h2_ok : HnfAut.allBelow 35 (fun a => HnfAut.allBelow 35 fun q => inH2 (HnfAut.d (HnfAut.d 0 a) q)) = true := by
  decide

theorem inH1_S {p : GT Nat} : inH1 (st91 (S ⬝ p)) = true :=
  HnfAut.allBelow_spec h1_ok (st91_lt p)

theorem inH2_S {p q : GT Nat} : inH2 (st91 (S ⬝ p ⬝ q)) = true :=
  HnfAut.allBelow_spec (HnfAut.allBelow_spec h2_ok (st91_lt p)) (st91_lt q)

theorem inH1_of_steps {p p₁ : GT Nat} (h : GT.Steps p (S ⬝ p₁)) : inH1 (st91 p) = true := by
  rw [← st91_steps h]; exact inH1_S

theorem inH2_of_steps {p u v : GT Nat} (h : GT.Steps p (S ⬝ u ⬝ v)) : inH2 (st91 p) = true := by
  rw [← st91_steps h]; exact inH2_S

/-! ## Towers are exactly the atom-free terms of state ≤ 5 -/

/-- towers: `twr91 n = t_{n+1}` (`twr91 0 = S`). -/
def twr91 : Nat → GT Nat
  | 0 => S
  | n + 1 => S ⬝ twr91 n

def lowCheck (a b : Nat) : Bool :=
  (HnfAut.d a b != 0) && (!(decide (HnfAut.d a b ≤ 5)) || (a == 0 && decide (b ≤ 5) && HnfAut.d a b == min (b + 1) 5))

theorem low_ok : HnfAut.allBelow 35 (fun a => HnfAut.allBelow 35 fun b => lowCheck a b) = true := by decide

theorem low_spec {a b : Nat} (ha : a < 35) (hb : b < 35) :
    HnfAut.d a b ≠ 0 ∧ (HnfAut.d a b ≤ 5 → a = 0 ∧ b ≤ 5 ∧ HnfAut.d a b = min (b + 1) 5) := by
  have h := HnfAut.allBelow_spec (HnfAut.allBelow_spec low_ok ha) hb
  simp only [lowCheck, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Nat.not_le, beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨h.1, fun hle => ?_⟩
  rcases h.2 with h' | ⟨⟨h1, h2⟩, h3⟩
  · omega
  · exact ⟨h1, h2, h3⟩

theorem st0_S {t : GT Nat} (ht : Cl t) (h : st91 t = 0) : t = S := by
  cases t with
  | S => rfl
  | c _ => exact ht.elim
  | app f x => exact absurd h (low_spec (st91_lt f) (st91_lt x)).1

theorem tower_of_low : ∀ {t : GT Nat}, Cl t → st91 t ≤ 5 → ∃ n, t = twr91 n ∧ st91 t = min n 5
  | .S, _, _ => ⟨0, rfl, rfl⟩
  | .c _, ht, _ => ht.elim
  | .app f x, ht, h => by
    have hl := (low_spec (st91_lt f) (st91_lt x)).2 h
    have hf : f = S := st0_S ht.1 hl.1
    obtain ⟨m, hx, hm⟩ := tower_of_low ht.2 hl.2.1
    refine ⟨m + 1, by rw [hf, hx]; rfl, ?_⟩
    show HnfAut.d (st91 f) (st91 x) = min (m + 1) 5
    rw [hl.2.2, hm]; omega

theorem cnt_AF {t : GT Nat} (h : Cl t) (b : Nat) : cnt b t = 0 := by
  induction t with
  | S => rfl
  | c _ => exact h.elim
  | app f x ihf ihx => simp only [cnt, ihf h.1, ihx h.2]

/-! ## (ii) is a statement about hnf shapes -/

/-- **Lemma C3** (three copies of `c`): if `M` is `c`-free and `M c ⟶* N` with at least three `c`'s, then
`M ⟶* S p q` with `p ⟶* S p₁`, or `p ⟶* S u v`, or `q ⟶* S u v`. -/
theorem ii_split {M N : GT Nat} (hM : cnt 2 M = 0) (h : GT.Steps (M ⬝ c 2) N) (h3 : 3 ≤ cnt 2 N) :
    ∃ p q, GT.Steps M (S ⬝ p ⬝ q) ∧ ((∃ p₁, GT.Steps p (S ⬝ p₁)) ∨ (∃ u v, GT.Steps p (S ⬝ u ⬝ v)) ∨
      (∃ u v, GT.Steps q (S ⬝ u ⬝ v))) := by
  rcases steps_app_cases h with ⟨M', h1, rfl⟩ | ⟨p, q, h1, h2⟩
  · have a0 := Steps.cnt_zero h1 hM
    simp only [cnt, ↓reduceIte, a0] at h3
    exact absurd h3 (by decide)
  · have h0 := Steps.cnt_zero h1 hM
    simp only [cnt] at h0
    have hq : cnt 2 q = 0 := by
      cases e : cnt 2 q with
      | zero => rfl
      | succ k => rw [e] at h0; exact absurd h0 (Nat.succ_ne_zero _)
    have hp : cnt 2 p = 0 := by
      cases e : cnt 2 p with
      | zero => rfl
      | succ k => rw [e, hq] at h0; exact absurd h0 (Nat.succ_ne_zero _)
    refine ⟨p, q, h1, ?_⟩
    rcases steps_split h2 with ⟨F', X', hF, hX, rfl⟩ | ⟨u, v, X', hF, _, _⟩
    · rcases steps_app_cases hF with ⟨p', hp', rfl⟩ | ⟨u, v, hpuv, _⟩
      · rcases steps_app_cases hX with ⟨q', hq', rfl⟩ | ⟨u, v, hquv, _⟩
        · exfalso
          have a1 := Steps.cnt_zero hp' hp
          have a2 := Steps.cnt_zero hq' hq
          simp only [cnt, ↓reduceIte, a1, a2] at h3
          exact absurd h3 (by decide)
        · exact Or.inr (Or.inr ⟨u, v, hquv⟩)
      · exact Or.inr (Or.inl ⟨u, v, hpuv⟩)
    · rcases steps_app_cases hF with ⟨p', hp', e⟩ | ⟨u', v', hp', _⟩
      · injection e with e1 _
        exact Or.inl ⟨u, e1 ▸ hp'⟩
      · exact Or.inr (Or.inl ⟨u', v', hp'⟩)

/-! ## Tower heads: `t_{n+1} u v ⟶* S Gₙ Gₙ₊₁` and the states of the `G`'s -/

def gp91 (u v : GT Nat) : Nat → GT Nat × GT Nat
  | 0 => (u, v)
  | n + 1 => ((gp91 u v n).2, (gp91 u v n).1 ⬝ (gp91 u v n).2)

theorem gp91_shift (u v : GT Nat) : ∀ n, gp91 u v (n + 1) = gp91 v (u ⬝ v) n
  | 0 => rfl
  | n + 1 => by
    show (((gp91 u v (n + 1)).2, (gp91 u v (n + 1)).1 ⬝ (gp91 u v (n + 1)).2) : GT Nat × GT Nat) = _
    rw [gp91_shift u v n]; rfl

theorem tw_red91 : ∀ (n : Nat) (u v : GT Nat),
    GT.Steps (twr91 n ⬝ u ⬝ v) (S ⬝ (gp91 u v n).1 ⬝ (gp91 u v n).2)
  | 0, _, _ => .refl _
  | n + 1, u, v => by
    rw [gp91_shift u v n]
    exact .tail (GT.Step.S_red _ _ _) (tw_red91 n v (u ⬝ v))

/-- the numeric state sequence. -/
def gs91 (u v : Nat) : Nat → Nat × Nat
  | 0 => (u, v)
  | n + 1 => ((gs91 u v n).2, HnfAut.d (gs91 u v n).1 (gs91 u v n).2)

theorem gp91_st (u v : GT Nat) : ∀ n, st91 (gp91 u v n).1 = (gs91 (st91 u) (st91 v) n).1 ∧
    st91 (gp91 u v n).2 = (gs91 (st91 u) (st91 v) n).2
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := gp91_st u v n
    refine ⟨h2, ?_⟩
    show HnfAut.d (st91 (gp91 u v n).1) (st91 (gp91 u v n).2) = _
    rw [h1, h2]; rfl

/-! ## The certificates (finite checks) -/

/-- "bad pair": `p`-state outside H1 ∪ H2 and `q`-state outside H2. -/
def badP (pq : Nat × Nat) : Bool := !inH1 pq.1 && !inH2 pq.1 && !inH2 pq.2

/-- (I) x of state ≥ 6: `τ b` is never in H2. -/
theorem certI : HnfAut.allBelow 35 (fun sx => HnfAut.allBelow 35 fun sy =>
    decide (sx < 6) || !inH2 (HnfAut.d (HnfAut.d (HnfAut.d 0 sx) sy) 34)) = true := by decide

/-- (III) x = S S, y of state ≥ 6: `y b c` is never in H2. -/
theorem certIII : HnfAut.allBelow 35 (fun sy => decide (sy < 6) || !inH2 (HnfAut.d (HnfAut.d sy 34) 34)) = true := by
  decide

/-- (II, n ∈ {2, 3}) x = t₃, t₄, y of state ≥ 6: the hnf components are a bad pair. -/
theorem certII23 : HnfAut.allBelow 35 (fun sy => decide (sy < 6) ||
    (badP (gs91 34 (HnfAut.d sy 34) 2) && badP (gs91 34 (HnfAut.d sy 34) 3))) = true := by decide

/-- (II, n ≥ 4) the state pair is (34, 34) from n = 4 on, whatever y. -/
theorem certII4 : HnfAut.allBelow 35 (fun sy => gs91 34 (HnfAut.d sy 34) 4 == (34, 34)) = true := by decide

theorem bad34 : badP (34, 34) = true := by decide
theorem d3434 : HnfAut.d 34 34 = 34 := by decide

theorem gs_from4 (u v : Nat) (h : gs91 u v 4 = (34, 34)) : ∀ m, gs91 u v (m + 4) = (34, 34)
  | 0 => h
  | m + 1 => by
    show ((gs91 u v (m + 4)).2, HnfAut.d (gs91 u v (m + 4)).1 (gs91 u v (m + 4)).2) = (34, 34)
    rw [gs_from4 u v h m]; simp only [d3434]

theorem af_twr : ∀ n, Cl (twr91 n)
  | 0 => trivial
  | n + 1 => ⟨trivial, af_twr n⟩

/-- tower heads: under (ii), the state pair of the hnf components of `t_{n+1} b (y b)` is not bad. -/
theorem towerHead {n : Nat} {y : GT Nat} (hy : Cl y)
    (h2 : ∃ N, GT.Steps (S ⬝ twr91 n ⬝ y ⬝ c 1 ⬝ c 2) N ∧ 3 ≤ cnt 2 N) :
    badP (gs91 34 (HnfAut.d (st91 y) 34) n) = false := by
  obtain ⟨N, hN, h3N⟩ := h2
  have hM : cnt 2 (S ⬝ twr91 n ⬝ y ⬝ c 1) = 0 := by
    simp only [cnt, cnt_AF (af_twr n), cnt_AF hy]; rfl
  obtain ⟨p, q, hpq, hd⟩ := ii_split hM hN h3N
  have hG := (GT.Steps.single (GT.Step.S_red (twr91 n) y (c 1))).trans (tw_red91 n (c 1) (y ⬝ c 1))
  obtain ⟨w, hw1, hw2⟩ := GT.Steps.confluence hpq hG
  obtain ⟨p', q', hp', hq', rfl⟩ := steps_S2' hw1
  obtain ⟨g', g'', hg', hg'', e⟩ := steps_S2' hw2
  injection e with e1 e2
  injection e1 with _ e3
  subst e3 e2
  have sp : st91 p = st91 (gp91 (c 1) (y ⬝ c 1) n).1 := by rw [← st91_steps hp', st91_steps hg']
  have sq : st91 q = st91 (gp91 (c 1) (y ⬝ c 1) n).2 := by rw [← st91_steps hq', st91_steps hg'']
  obtain ⟨s1, s2⟩ := gp91_st (c 1) (y ⬝ c 1) n
  have e34 : st91 (c 1 : GT Nat) = 34 := rfl
  have ey : st91 (y ⬝ c 1) = HnfAut.d (st91 y) 34 := rfl
  rw [e34, ey] at s1 s2
  rw [s1] at sp
  rw [s2] at sq
  simp only [badP, Bool.and_eq_false_iff, Bool.not_eq_false']
  rcases hd with ⟨p₁, hp₁⟩ | ⟨u, v, huv⟩ | ⟨u, v, huv⟩
  · have := inH1_of_steps hp₁; rw [sp] at this; simp [this]
  · have := inH2_of_steps huv; rw [sp] at this; simp [this]
  · have := inH2_of_steps huv; rw [sq] at this; simp [this]

/-! ## C101 -/

/-- (II, n ≥ 4) is excluded for every `y`. -/
theorem towerHead4 {y : GT Nat} (hy : Cl y) (m : Nat)
    (h2 : ∃ N, GT.Steps (S ⬝ twr91 (m + 4) ⬝ y ⬝ c 1 ⬝ c 2) N ∧ 3 ≤ cnt 2 N) : False := by
  have hb := towerHead hy h2
  have h4 := gs_from4 _ _ (by simpa using HnfAut.allBelow_spec certII4 (st91_lt y)) m
  rw [h4, bad34] at hb
  exact Bool.noConfusion hb

theorem lt6 {s : Nat} (h : ¬ s ≤ 5) (h' : (decide (s < 6) || !true) = true) : False := by
  simp only [Bool.not_true, Bool.or_false, decide_eq_true_eq] at h'
  exact h (Nat.le_of_lt_succ h')

/-- **C101** [kernel]: the residual of Lemma η\*, Lemma η₂ and Theorem 2 is the tower class. -/
theorem c101 {x y : GT Nat} (hx : Cl x) (hy : Cl y) (hxS : x ≠ S)
    (h1 : ∃ p q, GT.Steps (S ⬝ x ⬝ y ⬝ c 1) (S ⬝ p ⬝ q))
    (h2 : ∃ N, GT.Steps (S ⬝ x ⬝ y ⬝ c 1 ⬝ c 2) N ∧ 3 ≤ cnt 2 N)
    (h3 : x = S ⬝ S → ¬ ¬ ∃ u v, GT.Steps (y ⬝ c 1 ⬝ c 2) (S ⬝ u ⬝ v)) :
    ∃ i j, (i = 1 ∨ i = 2 ∨ i = 3) ∧ x = twr91 i ∧ y = twr91 j := by
  have hsx := st91_lt x
  have hsy := st91_lt y
  by_cases hlx : st91 x ≤ 5
  · obtain ⟨n, rfl, _⟩ := tower_of_low hx hlx
    by_cases hty : st91 y ≤ 5
    · obtain ⟨j, hj, _⟩ := tower_of_low hy hty
      match n, hxS, h2 with
      | 0, hxS, _ => exact absurd rfl hxS
      | 1, _, _ => exact ⟨1, j, Or.inl rfl, rfl, hj⟩
      | 2, _, _ => exact ⟨2, j, Or.inr (Or.inl rfl), rfl, hj⟩
      | 3, _, _ => exact ⟨3, j, Or.inr (Or.inr rfl), rfl, hj⟩
      | m + 4, _, h2 => exact (towerHead4 hy m h2).elim
    · exfalso
      have hc := HnfAut.allBelow_spec certII23 hsy
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hc
      match n, hxS, h2, h3 with
      | 0, hxS, _, _ => exact hxS rfl
      | 1, _, _, h3 =>
        -- x = S S: (iii) fails
        refine h3 rfl fun ⟨u, v, huv⟩ => ?_
        have e := inH2_of_steps huv
        have hc := HnfAut.allBelow_spec certIII hsy
        have ey : st91 (y ⬝ c 1 ⬝ c 2) = HnfAut.d (HnfAut.d (st91 y) 34) 34 := rfl
        rw [ey] at e
        rw [e] at hc
        exact lt6 hty hc
      | 2, _, h2, _ =>
        have hb := towerHead hy h2
        rcases hc with hc | ⟨hc2, _⟩
        · exact hty (Nat.le_of_lt_succ hc)
        · rw [hc2] at hb; exact Bool.noConfusion hb
      | 3, _, h2, _ =>
        have hb := towerHead hy h2
        rcases hc with hc | ⟨_, hc3⟩
        · exact hty (Nat.le_of_lt_succ hc)
        · rw [hc3] at hb; exact Bool.noConfusion hb
      | m + 4, _, h2, _ => exact towerHead4 hy m h2
  · exfalso
    obtain ⟨p, q, hpq⟩ := h1
    have e := inH2_of_steps hpq
    have hc := HnfAut.allBelow_spec (HnfAut.allBelow_spec certI hsx) hsy
    have ex : st91 (S ⬝ x ⬝ y ⬝ c 1) = HnfAut.d (HnfAut.d (HnfAut.d 0 (st91 x)) (st91 y)) 34 := rfl
    rw [ex] at e
    rw [e] at hc
    exact lt6 hlx hc

/-! ## Non-vacuity: the hypotheses hold at the residual sides `A₁ = S t₂ t₁` and `B₁ = S t₃ t₁` -/

/-- `A₁ = S (S S) S`: (i), (ii) (three `c`'s) and (iii) hold, and `c101` returns `i = 1`, `j = 0`. -/
theorem c101_A1 : ∃ i j, (i = 1 ∨ i = 2 ∨ i = 3) ∧ (S ⬝ S : GT Nat) = twr91 i ∧ (S : GT Nat) = twr91 j := by
  have r1 : GT.Steps (S ⬝ (S ⬝ S) ⬝ S ⬝ c 1 : GT Nat) (S ⬝ (S ⬝ c 1) ⬝ (c 1 ⬝ (S ⬝ c 1))) :=
    .tail (.S_red _ _ _) (.tail (.S_red _ _ _) (.refl _))
  have r2 : GT.Steps (S ⬝ (S ⬝ S) ⬝ S ⬝ c 1 ⬝ c 2 : GT Nat)
      (c 1 ⬝ (c 1 ⬝ (S ⬝ c 1) ⬝ c 2) ⬝ (c 2 ⬝ (c 1 ⬝ (S ⬝ c 1) ⬝ c 2))) :=
    r1.congL.trans (.tail (.S_red _ _ _) (.tail (.S_red _ _ _) (.refl _)))
  exact c101 (x := S ⬝ S) (y := S) ⟨trivial, trivial⟩ trivial (by decide) ⟨_, _, r1⟩ ⟨_, r2, by decide⟩
    (fun _ h => h ⟨_, _, .refl _⟩)

/-- `B₁ = S (S (S S)) S`: (i), (ii) hold ((iii) is vacuous), and `c101` returns `i = 2`, `j = 0`. -/
theorem c101_B1 : ∃ i j, (i = 1 ∨ i = 2 ∨ i = 3) ∧ (S ⬝ (S ⬝ S) : GT Nat) = twr91 i ∧ (S : GT Nat) = twr91 j := by
  have r1 : GT.Steps (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S ⬝ c 1 : GT Nat)
      (S ⬝ (c 1 ⬝ (S ⬝ c 1)) ⬝ (S ⬝ c 1 ⬝ (c 1 ⬝ (S ⬝ c 1)))) :=
    .tail (.S_red _ _ _) (.tail (.S_red _ _ _) (.tail (.S_red _ _ _) (.refl _)))
  have r2 : GT.Steps (S ⬝ (S ⬝ (S ⬝ S)) ⬝ S ⬝ c 1 ⬝ c 2 : GT Nat)
      (c 1 ⬝ (S ⬝ c 1) ⬝ c 2 ⬝ (c 1 ⬝ c 2 ⬝ (c 1 ⬝ (S ⬝ c 1) ⬝ c 2))) :=
    r1.congL.trans (.tail (.S_red _ _ _) (.tail (.appR (.S_red _ _ _)) (.refl _)))
  exact c101 (x := S ⬝ (S ⬝ S)) (y := S) ⟨trivial, trivial, trivial⟩ trivial (by decide) ⟨_, _, r1⟩
    ⟨_, r2, by decide⟩ (fun h => absurd h (by decide))

/-- **Corollary (R90 §5 sub-question 1)** [kernel]: for closed `y`, C(y) (`y b c ⟶* S u v`) holds iff `y` is
a tower. -/
theorem cy_iff_tower {y : GT Nat} (hy : Cl y) :
    (∃ u v, GT.Steps (y ⬝ c 1 ⬝ c 2) (S ⬝ u ⬝ v)) ↔ ∃ j, y = twr91 j := by
  constructor
  · intro ⟨u, v, huv⟩
    by_cases hty : st91 y ≤ 5
    · obtain ⟨j, hj, _⟩ := tower_of_low hy hty
      exact ⟨j, hj⟩
    · exfalso
      have e := inH2_of_steps huv
      have hc := HnfAut.allBelow_spec certIII (st91_lt y)
      have ey : st91 (y ⬝ c 1 ⬝ c 2) = HnfAut.d (HnfAut.d (st91 y) 34) 34 := rfl
      rw [ey] at e
      rw [e] at hc
      exact lt6 hty hc
  · intro ⟨j, hj⟩
    subst hj
    exact ⟨_, _, tw_red91 j (c 1) (c 2)⟩

end R91C
