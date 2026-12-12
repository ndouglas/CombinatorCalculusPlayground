--! # Stage 494: C45 in the kernel — a context is certified iff H accepts it (`certified_iff_Hacc`)
-- R47 (Stage 491) learned the 39-state automaton H; Stage 492 kernel-checked **certified ⇒ H accepts**
-- (`CertAut.certified_imp_Hacc`). R48 (Stage 493) proved the converse C45 on paper with 929 machine-found symbolic
-- obligations. This module completes the kernel proof of the converse, so `Certified` is decidable.
--
-- * **The Profile lemma for every pure state** (`profile_S0`): strata A (states 0, 2), B (7, strong induction on the
--   normal-form index `m`), C (8, strong induction on size), D (5, 9), each from the generated obligation lists of
--   `C45Data.lean` (`checkObl` + `covers`, `decide +kernel`) via `profile_of_check`; states 6 and 10 are trivial
--   (every live state goes to the dead state 11 there: `covers` with no obligation).
-- * **The invariant** `P_{H(t)}(t)` for every term with one `Y` (`P_of_one`), by structural induction; hence
--   `cert_of_h4`: one `Y`, H state 4 ⇒ certified (any number of `Z`s).
-- * **One hole** (`certified_of_H`): `holes C = 1 → hrun C = 4 → Certified C`, via `emb` (hole ↦ `Y`) and `back`.
-- * **Any number of holes** (`certified_of_Hacc`): label the holes (`labC`), keep one hole as `Y` and turn the others
--   into `Z` (R48 review I2/M5: an inert constant in H state 10, so no no-hnf reasoning is needed), certify each by the
--   one-hole theorem, combine by confluence (`certP_isSome_of_each`). The link from M's acceptance to "every kept hole
--   reaches 4" is a finite check over the 40 M states (`msigOK`, `rmaskOK`, `rmaskAcc`).
-- * **`certified_iff_Hacc : Certified C ↔ Hacc C = true`** and `instance : DecidablePred Certified`.
import CombinatorCalculusPlayground.Universality.C45Data

namespace C45

open GT
open CertAut (hd)
open Certify

-- ## The Profile lemma for every pure state

theorem not_self99 {a : Tm} (pa : Pure a) (ha : h a = 99) : False := by
  have := h_mem_S0 pa; rw [ha] at this; exact absurd this (by decide)

theorem covers6 : covers 6 [] = true := by decide +kernel
theorem covers10 : covers 10 [] = true := by decide +kernel

theorem profile6 : Profile 6 :=
  profile_of_check (L := []) (SELF := 99) rfl covers6 (fun _ h => by cases h)
    (fun _ _ _ _ pa ha _ => (not_self99 pa ha).elim)

theorem profile10 : Profile 10 :=
  profile_of_check (L := []) (SELF := 99) rfl covers10 (fun _ h => by cases h)
    (fun _ _ _ _ pa ha _ => (not_self99 pa ha).elim)

theorem lemA : ∀ r ∈ [6, 10], Profile r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact profile6
  · exact profile10

/-- stratum A: states 0 and 2. -/
theorem profile0 : Profile 0 :=
  profile_of_check obl0_chk obl0_covers lemA (fun _ _ _ _ pa ha _ => (not_self99 pa ha).elim)

theorem profile2 : Profile 2 :=
  profile_of_check obl2_chk obl2_covers lemA (fun _ _ _ _ pa ha _ => (not_self99 pa ha).elim)

/-- stratum B: state 7, by strong induction on the normal-form index `m`. -/
theorem profile7 : Profile 7 := by
  have hlem : ∀ r ∈ [0, 2, 6, 10], Profile r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact profile0
    · exact profile2
    · exact profile6
    · exact profile10
  have key : ∀ n, ∀ a, Pure a → h a = 7 → mu 7 a < n → ProfileAt a := by
    intro n
    induction n with
    | zero => intro a _ _ hn; exact absurd hn (Nat.not_lt_zero _)
    | succ n ih =>
      intro a pa ha hn
      exact profileAt_of_check obl7_chk obl7_covers hlem pa ha
        (fun a' pa' ha' hlt => ih a' pa' ha' (by omega))
  exact fun a pa ha => key _ a pa ha (Nat.lt_succ_self _)

/-- stratum C: state 8, by strong induction on size. -/
theorem profile8 : Profile 8 := by
  have hlem : ∀ r ∈ [0, 2, 7, 6, 10], Profile r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact profile0
    · exact profile2
    · exact profile7
    · exact profile6
    · exact profile10
  have key : ∀ n, ∀ a, Pure a → h a = 8 → mu 8 a < n → ProfileAt a := by
    intro n
    induction n with
    | zero => intro a _ _ hn; exact absurd hn (Nat.not_lt_zero _)
    | succ n ih =>
      intro a pa ha hn
      exact profileAt_of_check obl8_chk obl8_covers hlem pa ha
        (fun a' pa' ha' hlt => ih a' pa' ha' (by omega))
  exact fun a pa ha => key _ a pa ha (Nat.lt_succ_self _)

theorem lemD : ∀ r ∈ [0, 2, 7, 8, 6, 10], Profile r := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact profile0
  · exact profile2
  · exact profile7
  · exact profile8
  · exact profile6
  · exact profile10

/-- stratum D: states 5 and 9. -/
theorem profile5 : Profile 5 :=
  profile_of_check obl5_chk obl5_covers lemD (fun _ _ _ _ pa ha _ => (not_self99 pa ha).elim)

theorem profile9 : Profile 9 :=
  profile_of_check obl9_chk obl9_covers lemD (fun _ _ _ _ pa ha _ => (not_self99 pa ha).elim)

/-- **R48's Profile lemma for every pure state** [kernel]. -/
theorem profile_S0 : ∀ r ∈ S0, Profile r := by
  intro r hr
  simp only [S0, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact profile0
  · exact profile2
  · exact profile5
  · exact profile6
  · exact profile7
  · exact profile8
  · exact profile9
  · exact profile10

-- ## The invariant P_{H(t)}(t) for one-`Y` terms

theorem pairsClosed : (PAIRS.all fun p => S0.all fun r =>
    PAIRS.contains (hd p.1 r, hd p.2 r) && PAIRS.contains (hd r p.1, hd r p.2)) = true := by decide +kernel

theorem pairs_app_left {p : Nat × Nat} (hp : p ∈ PAIRS) {r : Nat} (hr : r ∈ S0) : (hd p.1 r, hd p.2 r) ∈ PAIRS := by
  have := pairsClosed
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at this
  exact (this p hp r hr).1

theorem pairs_app_right {p : Nat × Nat} (hp : p ∈ PAIRS) {r : Nat} (hr : r ∈ S0) : (hd r p.1, hd r p.2) ∈ PAIRS := by
  have := pairsClosed
  simp only [List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem] at this
  exact (this p hp r hr).2

theorem pure_of_countY : ∀ {t : Tm}, countY t = 0 → Pure t
  | .S, _ => rfl
  | .c b, hc => by cases b <;> simp_all [countY, Pure, hasY]
  | .app f x, hc => by
    simp only [countY, Nat.add_eq_zero_iff] at hc
    exact pure_app.mpr ⟨pure_of_countY hc.1, pure_of_countY hc.2⟩

theorem P_Y : P 1 Y := by
  intro xs pxs hrun
  cases xs with
  | nil => cases hrun
  | cons x xs =>
    have px := pxs x (.head _)
    exact cert_apps_pure (t := .app Y x) ⟨.app Y x, .refl _, Or.inl trivial, appliedP_pure px⟩
      (fun y hy => pxs y (List.mem_cons_of_mem _ hy))

/-- **The invariant** [kernel]: every term with exactly one `Y` (and any number of `Z`s) satisfies `P_{H(t)}`, and
its pair (H state, ω-state) is reachable. -/
theorem P_of_one : ∀ t : Tm, countY t = 1 → P (h t) t ∧ (h t, srun t) ∈ PAIRS
  | .S, hc => by cases hc
  | .c b, hc => by
    cases b
    · cases hc
    · exact ⟨P_Y, by decide⟩
  | .app f x, hc => by
    simp only [countY] at hc
    have hfx : (countY f = 1 ∧ countY x = 0) ∨ (countY f = 0 ∧ countY x = 1) := by
      rcases Nat.eq_zero_or_pos (countY f) with h0 | hpos
      · exact Or.inr ⟨h0, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
    rcases hfx with ⟨hf, hx⟩ | ⟨hf, hx⟩
    · have ⟨hP, hp⟩ := P_of_one f hf
      have px := pure_of_countY hx
      refine ⟨P_app hP px, ?_⟩
      simp only [h, srun, srun_pure px]
      exact pairs_app_left hp (h_mem_S0 px)
    · have ⟨hP, hp⟩ := P_of_one x hx
      have pf := pure_of_countY hf
      refine ⟨profile_S0 _ (h_mem_S0 pf) f pf rfl _ _ x hp hP rfl, ?_⟩
      simp only [h, srun, srun_pure pf]
      exact pairs_app_right hp (h_mem_S0 pf)

/-- **C45 for terms** [kernel]: a term with one `Y` (any number of `Z`s) in H state 4 is certified. -/
theorem cert_of_h4 {t : Tm} (h1 : countY t = 1) (h4 : h t = 4) : Cert t := by
  have := (P_of_one t h1).1
  rw [h4] at this
  exact cert_of_P4 this

-- ## From `Tm` to marked contexts

/-- holes become `Y`. -/
def emb : Ctx → Tm
  | .hole => Y
  | .S => .S
  | .app f x => .app (emb f) (emb x)

/-- `Y` becomes a hole, `Z` becomes `S`. -/
def back : Tm → Ctx
  | .S => .S
  | .c b => if b then .hole else .S
  | .app f x => .app (back f) (back x)

theorem back_emb : ∀ C : Ctx, back (emb C) = C
  | .hole => rfl
  | .S => rfl
  | .app f x => by simp only [emb, back, back_emb f, back_emb x]

theorem back_step {t u : Tm} (hs : Step t u) : CStep (back t) (back u) := by
  induction hs with
  | S_red a b c => exact .S_red _ _ _
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

theorem back_steps {t u : Tm} (hs : Steps t u) : CSteps (back t) (back u) := by
  induction hs with
  | refl => exact .refl _
  | tail s _ ih => exact .tail (back_step s) ih

theorem back_applied : ∀ {D : Tm}, AppliedP id D → AppliedHoles (back D)
  | .S, _ => trivial
  | .c b, h => by cases b <;> simp_all [AppliedP, back, AppliedHoles]
  | .app f x, h => by
    simp only [AppliedP] at h
    refine Latent.ah_app ?_ (back_applied h.2)
    rcases h.1 with hc | hf
    · cases f with
      | c b => cases b <;> simp [back, AppliedHoles]
      | S => exact absurd hc id
      | app _ _ => exact absurd hc id
    · exact Or.inr (back_applied hf)

theorem certified_of_cert_emb {C : Ctx} (h : Cert (emb C)) : Certified C := by
  obtain ⟨D, hD, ha⟩ := h
  have := back_steps hD
  rw [back_emb] at this
  exact ⟨_, this, back_applied ha⟩

theorem countY_emb : ∀ C : Ctx, countY (emb C) = CertAut.holes C
  | .hole => rfl
  | .S => rfl
  | .app f x => by simp only [emb, countY, CertAut.holes, countY_emb f, countY_emb x]

theorem h_emb : ∀ {C : Ctx}, CertAut.holes C ≤ 1 → h (emb C) = CertAut.hrun C
  | .S, _ => rfl
  | .hole, _ => rfl
  | .app f x, hC => by
    have hf : CertAut.holes f ≤ 1 := by simp only [CertAut.holes] at hC; omega
    have hx : CertAut.holes x ≤ 1 := by simp only [CertAut.holes] at hC; omega
    have h39 := (CertAut.hrun_spec hC).1
    simp only [CertAut.hrun] at h39 ⊢
    split
    · simp only [emb, h, h_emb hf, h_emb hx]
    · rw [if_neg ‹_›] at h39; exact absurd h39 (Nat.lt_irrefl _)

/-- **C45, one-hole form** [kernel]: if H's run on a one-hole context ends in 4, the context is certified. -/
theorem certified_of_H {C : Ctx} (h1 : CertAut.holes C = 1) (h4 : CertAut.hrun C = 4) : Certified C :=
  certified_of_cert_emb (cert_of_h4 (by rw [countY_emb, h1]) (by rw [h_emb (by omega), h4]))

/-- **Certified ⟺ H accepts, one-hole form** [kernel]. -/
theorem certified_iff_H {C : Ctx} (h1 : CertAut.holes C = 1) : Certified C ↔ CertAut.hrun C = 4 :=
  ⟨CertAut.certified_imp_H h1, certified_of_H h1⟩

-- ## Any number of holes: label, keep one hole as `Y`, the others as `Z`, combine

/-- label the holes `o, o + 1, …` from left to right. -/
def labC : Ctx → Nat → Lab
  | .hole, o => .c (some o)
  | .S, _ => .S
  | .app f x, o => .app (labC f o) (labC x (o + CertAut.holes f))

/-- every hole becomes the inert constant `Z`. -/
def zC : Ctx → Tm
  | .hole => Z
  | .S => .S
  | .app f x => .app (zC f) (zC x)

/-- the H states `H(C^o)` of the hole occurrences `o` (the others in state 10). -/
def hqs : Ctx → List Nat
  | .hole => [1]
  | .S => []
  | .app f x => (hqs f).map (fun q => hd q (CertAut.srun x)) ++ (hqs x).map (fun q => hd (CertAut.srun f) q)

theorem labC_erase : ∀ (C : Ctx) (o : Nat), (labC C o).map Option.isSome = emb C
  | .hole, _ => rfl
  | .S, _ => rfl
  | .app f x, o => by simp only [labC, GT.map, emb, labC_erase f, labC_erase x]

theorem countY_zC : ∀ C : Ctx, countY (zC C) = 0
  | .hole => rfl
  | .S => rfl
  | .app f x => by simp only [zC, countY, countY_zC f, countY_zC x]

theorem h_zC : ∀ C : Ctx, h (zC C) = CertAut.srun C
  | .hole => rfl
  | .S => rfl
  | .app f x => by simp only [zC, h, CertAut.srun, h_zC f, h_zC x]

theorem labC_lt : ∀ (C : Ctx) (o j : Nat), j < o → (labC C o).map (keepAt j) = zC C
  | .hole, o, j, hj => by simp [labC, GT.map, keepAt, zC, Nat.ne_of_gt hj]
  | .S, _, _, _ => rfl
  | .app f x, o, j, hj => by
    simp only [labC, GT.map, zC, labC_lt f o j hj, labC_lt x (o + CertAut.holes f) j (by omega)]

theorem labC_ge : ∀ (C : Ctx) (o j : Nat), o + CertAut.holes C ≤ j → (labC C o).map (keepAt j) = zC C
  | .hole, o, j, hj => by
    have : o ≠ j := by simp only [CertAut.holes] at hj; omega
    simp [labC, GT.map, keepAt, zC, this]
  | .S, _, _, _ => rfl
  | .app f x, o, j, hj => by
    simp only [CertAut.holes] at hj
    simp only [labC, GT.map, zC, labC_ge f o j (by omega), labC_ge x (o + CertAut.holes f) j (by omega)]

theorem labC_in : ∀ (C : Ctx) (o j : Nat), o ≤ j → j < o + CertAut.holes C →
    countY ((labC C o).map (keepAt j)) = 1 ∧ h ((labC C o).map (keepAt j)) ∈ hqs C
  | .hole, o, j, h₁, h₂ => by
    simp only [CertAut.holes] at h₂
    obtain rfl : j = o := by omega
    simp [labC, GT.map, keepAt, countY, h, hqs]
  | .S, _, _, h₁, h₂ => by simp only [CertAut.holes] at h₂; omega
  | .app f x, o, j, h₁, h₂ => by
    simp only [CertAut.holes] at h₂
    simp only [labC, GT.map, countY, h, hqs, List.mem_append, List.mem_map]
    by_cases hj : j < o + CertAut.holes f
    · have ⟨c1, hq⟩ := labC_in f o j h₁ hj
      rw [labC_lt x _ j hj, countY_zC, h_zC]
      exact ⟨by omega, Or.inl ⟨_, hq, rfl⟩⟩
    · have ⟨c1, hq⟩ := labC_in x (o + CertAut.holes f) j (by omega) (by omega)
      rw [labC_ge f o j (by omega), countY_zC, h_zC]
      exact ⟨by omega, Or.inr ⟨_, hq, rfl⟩⟩

theorem labC_labels : ∀ (C : Ctx) (o : Nat),
    AllC (fun a => ∀ i, a = some i → o ≤ i ∧ i < o + CertAut.holes C) (labC C o)
  | .hole, o => by
    intro i hi
    simp only [Option.some.injEq] at hi
    subst hi; exact ⟨Nat.le_refl _, by simp [CertAut.holes]⟩
  | .S, _ => trivial
  | .app f x, o => by
    simp only [labC, CertAut.holes]
    exact ⟨allC_mono (fun a ha i hi => by have := ha i hi; exact ⟨by omega, by omega⟩) (labC_labels f o),
      allC_mono (fun a ha i hi => by have := ha i hi; exact ⟨by omega, by omega⟩)
        (labC_labels x (o + CertAut.holes f))⟩

-- ### The bridge from M's acceptance to the kept holes

/-- bit `q` of row `m` of `rmask`. -/
def rbit (m q : Nat) : Bool := (rmask.getD m 0 >>> q) % 2 == 1

/-- `msig` is the ω-state of the M states: a morphism to H's sort-0 table. -/
def msigOK : Bool :=
  msig.getD 0 0 == 0 && msig.getD 1 0 == 10 &&
  (List.range 40).all fun a => (List.range 40).all fun b =>
    msig.getD (CertAut.M.d a b) 0 == hd (msig.getD a 0) (msig.getD b 0)

theorem msigOK_eq : msigOK = true := by decide +kernel

/-- `rmask` is closed under the transitions (row `a`). -/
def rmaskRow (a : Nat) : Bool :=
  (List.range 40).all fun b => (List.range 64).all fun q =>
    (!rbit a q || rbit (CertAut.M.d a b) (hd q (msig.getD b 0))) &&
    (!rbit a q || rbit (CertAut.M.d b a) (hd (msig.getD b 0) q))

def rmaskRows (lo hi : Nat) : Bool := (List.range (hi - lo)).all fun i => rmaskRow (lo + i)

theorem rmask_0 : rmaskRows 0 10 = true := by decide +kernel
theorem rmask_1 : rmaskRows 10 20 = true := by decide +kernel
theorem rmask_2 : rmaskRows 20 30 = true := by decide +kernel
theorem rmask_3 : rmaskRows 30 40 = true := by decide +kernel

/-- on the reachable (M state, H(t^o)) pairs, an accepting M state has every kept hole in state 4. -/
def rmaskAcc : Bool :=
  rbit 1 1 && (List.range 40).all fun m => !CertAut.macc m || (List.range 64).all fun q => !rbit m q || q == 4

theorem rmaskAcc_eq : rmaskAcc = true := by decide +kernel

theorem rmaskRow_of {a : Nat} (ha : a < 40) : rmaskRow a = true := by
  have key : ∀ lo hi, rmaskRows lo hi = true → lo ≤ a → a < hi → rmaskRow a = true := by
    intro lo hi h h₁ h₂
    simp only [rmaskRows, List.all_eq_true, List.mem_range] at h
    have := h (a - lo) (by omega)
    rwa [show lo + (a - lo) = a by omega] at this
  by_cases h1 : a < 10
  · exact key 0 10 rmask_0 (Nat.zero_le _) h1
  by_cases h2 : a < 20
  · exact key 10 20 rmask_1 (by omega) h2
  by_cases h3 : a < 30
  · exact key 20 30 rmask_2 (by omega) h3
  · exact key 30 40 rmask_3 (by omega) ha

theorem hd_lt (a b : Nat) : hd a b < 64 := Nat.mod_lt _ (by decide)

/-- **the M-bridge invariant**: `msig` gives the ω-state, and every kept-hole state is recorded in `rmask`. -/
theorem mval_inv : ∀ C : Ctx, msig.getD (CertAut.mval C) 0 = CertAut.srun C ∧
    ∀ q ∈ hqs C, q < 64 ∧ rbit (CertAut.mval C) q = true
  | .S => ⟨rfl, fun q hq => by simp [hqs] at hq⟩
  | .hole => ⟨rfl, fun q hq => by
      simp only [hqs, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq; exact ⟨by decide, by decide⟩⟩
  | .app f x => by
    have ⟨sf, qf⟩ := mval_inv f
    have ⟨sx, qx⟩ := mval_inv x
    have hm := msigOK_eq
    simp only [msigOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hm
    refine ⟨?_, ?_⟩
    · simp only [CertAut.mval, CertAut.srun]
      rw [hm.2 _ (CertAut.mval_lt f) _ (CertAut.mval_lt x), sf, sx]
    · intro q hq
      simp only [hqs, List.mem_append, List.mem_map] at hq
      rcases hq with ⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩
      · refine ⟨hd_lt _ _, ?_⟩
        have hr := rmaskRow_of (CertAut.mval_lt f)
        simp only [rmaskRow, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true'] at hr
        have := (hr _ (CertAut.mval_lt x) _ (qf q' hq').1).1
        rw [sx] at this
        simp only [CertAut.mval]
        rcases this with h | h
        · rw [(qf q' hq').2] at h; cases h
        · exact h
      · refine ⟨hd_lt _ _, ?_⟩
        have hr := rmaskRow_of (CertAut.mval_lt x)
        simp only [rmaskRow, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
          Bool.not_eq_true'] at hr
        have := (hr _ (CertAut.mval_lt f) _ (qx q' hq').1).2
        rw [sf] at this
        simp only [CertAut.mval]
        rcases this with h | h
        · rw [(qx q' hq').2] at h; cases h
        · exact h

/-- an accepted marked term has every kept hole in H state 4. -/
theorem hqs_four {C : Ctx} (hC : CertAut.Hacc C = true) : ∀ q ∈ hqs C, q = 4 := by
  intro q hq
  have ⟨hq64, hb⟩ := (mval_inv C).2 q hq
  have ha := rmaskAcc_eq
  simp only [rmaskAcc, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at ha
  rcases ha.2 _ (CertAut.mval_lt C) with h | h
  · simp only [CertAut.Hacc] at hC; rw [hC] at h; cases h
  · rcases h q hq64 with h' | h'
    · rw [hb] at h'; cases h'
    · exact h'

/-- **C45, any number of holes** [kernel]: an H-accepted marked context is certified. -/
theorem certified_of_Hacc {C : Ctx} (hC : CertAut.Hacc C = true) : Certified C := by
  have hi : ∀ i < CertAut.holes C, CertP (keepAt i) (labC C 0) := by
    intro i hi
    have ⟨h1, hq⟩ := labC_in C 0 i (Nat.zero_le _) (by omega)
    have hc := cert_of_h4 h1 (hqs_four hC _ hq)
    exact (CertP.of_map hc).mono (fun a ha => ha)
  have hl : AllC (fun a => ∀ i, a = some i → i < CertAut.holes C) (labC C 0) :=
    allC_mono (fun a ha i hi => by have := ha i hi; omega) (labC_labels C 0)
  have hc := cert_of_isSome (certP_isSome_of_each hi hl)
  rw [labC_erase] at hc
  exact certified_of_cert_emb hc

/-- **Certified ⟺ H accepts** [kernel] (R47's invariance theorem + R48's C45), any number of holes. -/
theorem certified_iff_Hacc {C : Ctx} : Certified C ↔ CertAut.Hacc C = true :=
  ⟨CertAut.certified_imp_Hacc, certified_of_Hacc⟩

/-- **Certifiability is decidable** [kernel], by H's 40-state multi-hole quotient. -/
instance decCertified : DecidablePred Certified := fun _ => decidable_of_iff _ certified_iff_Hacc.symm

-- ## Examples (decided by the instance)

/-- `S Y` is not certified (no step applies the hole); `S Y Y S ⟶ Y S (Y S)` is; `Y S Y S` is not (the second hole
is an argument of the inert head `Y`). -/
example : ¬ Certified (.app .S .hole) := by decide
example : Certified (.app (.app (.app .S .hole) .hole) .S) := by decide
example : ¬ Certified (.app (.app (.app .hole .S) .hole) .S) := by decide

end C45
