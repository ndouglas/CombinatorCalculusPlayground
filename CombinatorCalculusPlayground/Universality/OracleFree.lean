import CombinatorCalculusPlayground.Universality.C91

/-!
# Stage 567 (R94): `q10_iff` and `c91` without `HnfOracle` and without `h14` — Q10 modulo `TopTerm` alone [kernel]

Promoted from the reviewed R94 prototype, in the reviewer's `h14`-free form (Stage 567 review m1). This module
imports only `Universality.C91`: neither `NoArgSpiral` nor `R93Spiral.h14` is in its environment.

**Why the oracle can go.** `q10_terms` concludes `st t = 34`, which is decidable, so it suffices to refute
`st t ≠ 34`. A refutation (a proof of `False`) may case-split on `HasHnf u ∨ NoHnf u` any finite number of times,
because `¬¬ (HasHnf u ∨ NoHnf u)` is constructive (`em_hnf`, via head normalisation `headSteps_of_hnf`). The
library's proof (`Q10.q10_terms`) uses the oracle to build an INFINITE descent; the refutation needs only a finite
prefix:
* one round from a good engine needs at most `n` case splits, `n` the `TopTerm` bound of that engine (`round_nn`);
* while the engine state is not 13, every round strictly lowers the rank `Q10.r` (`round_step`), and `r ≤ 7`
  (`rank_le_7`), so at most 7 such rounds;
* once in state 13 (rank 4), each round either lowers the rank (→ induction) or is the loop `d 13 0 = 13` with item
  `S`; in a loop round the operator strictly shrinks (`loop_shrink`, from `Round.operator_bound`), so a loop block
  has fewer than `|G₀|` rounds (`loop_chain_false`). A loop block is entered at most once (rank 4 is left for good).

**Why `h14` can go.** The loop block closes by operator shrinking, not by a literal argument spiral: the Q10 line
(`q10_iff_top`, `q10_terms_top`, `c91_top`) needs `TopTerm` (Waldmann 1998) and the BEKW Fig. 14 table transcription
(`HnfAut.tab`, R32), and not BEKW Theorem 14.

Main results: `q10_terms_top`, `q10_iff_top : TopTerm → ∀ t, KFree t → (st t = 34 ↔ NoHnf t)`, `c91_top`
(`C91.c91` minus `O` and `h14`, same binder order; applied to `C91.HnfBisim.witness` in `c91_top_witness`), and
`q10_head_nn` (the hnf half, double-negated; the `∃` form needs Markov's principle or classical logic). Statements use
the library's `TopTerm`, `NoHnf`, `KFree`, `Good`, `Round`, `HnfAut.st`; only `HasHnf`, `LoopChain`, `ext` are local.
-/

set_option autoImplicit false

open Term

namespace R94

/-- `t` head-reduces to a head normal form. -/
def HasHnf (t : Term) : Prop := ∃ w, HeadSteps t w ∧ spineLength w ≤ 2

/-- **Excluded middle for head normalisation, double-negated** [kernel]: constructive (`headSteps_of_hnf`). -/
theorem em_hnf {t : Term} (hk : KFree t) : ¬¬ (HasHnf t ∨ NoHnf t) := fun h =>
  h (Or.inr fun u hu =>
    match Nat.decLe 3 (spineLength u) with
    | isTrue h3 => h3
    | isFalse h3 => (h (Or.inl (headSteps_of_hnf hk hu (by omega)))).elim)

/-- The hnf of the operator of a good engine is a two-argument `S`-hnf, and the root step through it keeps the
engine good (`Good.hnf_shape` without the oracle). -/
theorem hnf_shape {G b w : Term} (hg : Good G b) (hs : HeadSteps G w) (hsp : spineLength w ≤ 2) :
    ∃ p q, HeadSteps G (app (app S p) q) ∧ Good (app p b) (app q b) := by
  have hkG : KFree G := by cases hg.1 with | app hl _ => exact hl
  have hsb : app G b ⟶* app w b := (hs.congArg b).steps
  have h3 := hg.2 _ hsb
  have hkw : KFree w := hkG.of_steps hs.steps
  simp only [spineLength] at h3
  have h2 : spineLength w = 2 := by omega
  match w, h2, hkw, hs, hsb with
  | app (app x p) q, h2, hkw, hs, hsb =>
    simp only [spineLength] at h2
    have hx : spineLength x = 0 := by omega
    match x, hx, hkw with
    | Term.K, _, hkw =>
      cases hkw with | app hl _ => cases hl with | app hK _ => cases hK
    | Term.S, _, _ =>
      refine ⟨p, q, hs, ?_⟩
      have hst : app G b ⟶* app (app p b) (app q b) :=
        Steps.trans hsb (Steps.tail (Step.S_red p q b) (Steps.refl _))
      exact ⟨hg.1.of_steps hst, hg.2.of_steps hst⟩

/-- A round from `(p b, q b)` preceded by one root step through `G ⟶h* S p q` is a round from `(G, b)`. -/
theorem round_lift {G b p q G'' b'' c : Term} (hs : HeadSteps G (app (app S p) q))
    (hR : Round (app p b) (app q b) G'' b'' c) : Round G b G'' b'' c := by
  cases hR with
  | zero =>
    refine Round.pos (RootChain.step hs (RootChain.refl _ _)) ?_
    rintro ⟨_, hqb⟩
    have h1 := congrArg leafCount hqb
    have := leafCount_pos q
    simp only [leafCount] at h1
    omega
  | pos hc _ =>
    refine Round.pos (RootChain.step hs hc) ?_
    rintro ⟨_, hcb⟩
    have h1 := hc.subterm.leafCount_le
    rw [hcb] at h1
    have := leafCount_pos q
    simp only [leafCount] at h1
    omega

/-- A good engine whose operator is head-divergent makes a zero-step round. -/
theorem round_zero {G b : Term} (hg : Good G b) (hno : NoHnf G)
    (k : ∀ G' b' c, Round G b G' b' c → Good G' b' → False) : False := by
  have h3 := hno.self
  cases G with
  | S => simp [spineLength] at h3
  | K => simp [spineLength] at h3
  | app G1 b1 =>
    have hk1 : KFree (app G1 b1) := by cases hg.1 with | app hl _ => exact hl
    exact k G1 b1 b (Round.zero G1 b1 b) ⟨hk1, hno⟩

/-- One round within `m` root steps, by at most `m` double-negated case splits (the `zero` case uses none). -/
theorem round_aux : ∀ m (G b : Term), Good G b → (∀ G' b', RootChainN m G b G' b' → NoHnf G') →
    (∀ G' b' c, Round G b G' b' c → Good G' b' → False) → False := by
  intro m
  induction m with
  | zero => intro G b hg hn k; exact round_zero hg (hn G b (RootChainN.refl G b)) k
  | succ m ih =>
    intro G b hg hn k
    have hkG : KFree G := by cases hg.1 with | app hl _ => exact hl
    exact em_hnf hkG fun h => h.elim
      (fun ⟨_, hs, hsp⟩ => by
        obtain ⟨p, q, hs', hg'⟩ := hnf_shape hg hs hsp
        exact ih (app p b) (app q b) hg' (fun G' b' hc => hn G' b' (RootChainN.step hs' hc))
          (fun G' b' c hR hg'' => k G' b' c (round_lift hs' hR) hg''))
      (fun hno => round_zero hg hno k)

/-- **One descent round, double-negated** [kernel, modulo `TopTerm`; no oracle]: to refute, it suffices
to refute every round from a good engine to a good engine. -/
theorem round_nn (htop : TopTerm) {G b : Term} (hg : Good G b)
    (k : ∀ G' b' c, Round G b G' b' c → Good G' b' → False) : False := by
  obtain ⟨n, hn⟩ := htop G b hg.1 hg.2
  exact round_aux n G b hg hn k

/-- The state equation of a round: `st (G b) = d (st (G' b')) (st c)`. -/
theorem st_round {G b G' b' c : Term} (hg : Good G b) (hR : Round G b G' b' c) :
    HnfAut.st (app G b) = HnfAut.d (HnfAut.st (app G' b')) (HnfAut.st c) :=
  (HnfAut.st_steps hg.1 hR.headSteps.steps).symm

/-- A round out of a non-34 engine: the new engine is non-34, and either the rank fell or the round is the loop
`d 13 0 = 13` with item `S`. -/
theorem round_step {G b G' b' c : Term} (hg : Good G b) (hR : Round G b G' b' c)
    (h34 : HnfAut.st (app G b) ≠ 34) :
    HnfAut.st (app G' b') ≠ 34 ∧
      (Q10.r (HnfAut.st (app G' b')) < Q10.r (HnfAut.st (app G b)) ∨
        (HnfAut.st (app G' b') = 13 ∧ c = S ∧ HnfAut.st (app G b) = 13)) := by
  have he := st_round hg hR
  have hne : HnfAut.st (app G' b') ≠ 34 := by
    intro h; apply h34; rw [he, h]; exact Q10.d34 _ (HnfAut.st_lt _)
  refine ⟨hne, ?_⟩
  rcases Q10.rank_step _ _ (HnfAut.st_lt _) (HnfAut.st_lt _) (by rw [← he]; exact h34) with h | ⟨h1, h2⟩
  · rw [he]; exact Or.inl h
  · refine Or.inr ⟨h1, Q10.eq_S_of_st_zero _ h2, ?_⟩
    rw [he, h1, h2]; exact Q10.d_13_0

/-! ## The loop block -/

/-- A finite chain of `L` loop rounds: every engine good and in state 13, every item `S`. -/
def LoopChain (e : Nat → Term × Term) (L : Nat) : Prop :=
  (∀ k, k ≤ L → Good (e k).1 (e k).2 ∧ HnfAut.st (app (e k).1 (e k).2) = 13) ∧
  (∀ k, k < L → Round (e k).1 (e k).2 (e (k + 1)).1 (e (k + 1)).2 S)

/-- Extend a finite sequence by one value after position `L`. -/
def ext (e : Nat → Term × Term) (L : Nat) (x : Term × Term) : Nat → Term × Term :=
  fun k => if k ≤ L then e k else x

theorem ext_le {e : Nat → Term × Term} {L k : Nat} {x : Term × Term} (h : k ≤ L) : ext e L x k = e k := by
  simp only [ext, if_pos h]

theorem ext_succ {e : Nat → Term × Term} {L : Nat} {x : Term × Term} : ext e L x (L + 1) = x := by
  simp only [ext, if_neg (Nat.not_succ_le_self L)]

/-- **Loop chains of every finite length, double-negated** [kernel, modulo `TopTerm`]: from a good engine
in state 13, unless some round lowers the rank (refuted by `IH`), there is a loop chain of length `L`. -/
theorem loop_chain (htop : TopTerm) {G b : Term} (hg : Good G b) (h13 : HnfAut.st (app G b) = 13)
    (IH : ∀ G' b', Good G' b' → Q10.r (HnfAut.st (app G' b')) < Q10.r 13 → HnfAut.st (app G' b') ≠ 34 → False) :
    ∀ L, (∀ e, LoopChain e L → e 0 = (G, b) → False) → False := by
  intro L
  induction L with
  | zero =>
    intro k
    refine k (fun _ => (G, b)) ⟨fun j _ => ⟨hg, h13⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ rfl
  | succ L ih =>
    intro k
    refine ih fun e hc h0 => ?_
    obtain ⟨hgL, h13L⟩ := hc.1 L (Nat.le_refl _)
    refine round_nn htop hgL fun G' b' c hR hg' => ?_
    obtain ⟨hne, hlt | ⟨h13', hcS, _⟩⟩ := round_step hgL hR (by rw [h13L]; decide)
    · rw [h13L] at hlt; exact IH G' b' hg' hlt hne
    · subst hcS
      refine k (ext e L (G', b')) ⟨fun j hj => ?_, fun j hj => ?_⟩ (by rw [ext_le (Nat.zero_le _)]; exact h0)
      · rcases Nat.lt_or_ge j (L + 1) with hj' | hj'
        · rw [ext_le (Nat.le_of_lt_succ hj')]; exact hc.1 j (Nat.le_of_lt_succ hj')
        · have : j = L + 1 := by omega
          subst this; rw [ext_succ]; exact ⟨hg', h13'⟩
      · have hjL : j ≤ L := Nat.le_of_lt_succ hj
        rw [ext_le hjL]
        rcases Nat.lt_or_ge j L with hj' | hj'
        · rw [ext_le (Nat.succ_le_of_lt hj')]; exact hc.2 j hj'
        · have : j = L := by omega
          subst this; rw [ext_succ]; exact hR

theorem leafCount_S : leafCount S = 1 := rfl

/-- In a loop chain the operator strictly shrinks each round: `Round.operator_bound` with item `S` (one leaf)
and `|G| ≥ 1` is `|G'| + 1 ≤ |G|`. -/
theorem loop_shrink {e : Nat → Term × Term} {L : Nat} (hc : LoopChain e L) :
    ∀ k, k ≤ L → leafCount (e k).1 + k ≤ leafCount (e 0).1 := by
  intro k
  induction k with
  | zero => intro _; omega
  | succ k ih =>
    intro hk
    have h1 := (hc.2 k (by omega)).operator_bound
    have h2 := leafCount_pos (e k).1
    rw [leafCount_S, Nat.max_eq_right h2] at h1
    have := ih (by omega)
    omega

/-- **The loop block is finite** [kernel]: there is no loop chain of length `|G₀|` (the operator would run out of
leaves). No `h14`, no pigeonhole, no `smallTerms`. -/
theorem loop_chain_false {e : Nat → Term × Term} (hc : LoopChain e (leafCount (e 0).1)) : False := by
  have h := loop_shrink hc _ (Nat.le_refl _)
  have := leafCount_pos (e (leafCount (e 0).1)).1
  omega

/-- A good engine in state 13 is refuted, given the refutation of every good non-34 engine of lower rank. -/
theorem loop_false (htop : TopTerm) {G b : Term} (hg : Good G b) (h13 : HnfAut.st (app G b) = 13)
    (IH : ∀ G' b', Good G' b' → Q10.r (HnfAut.st (app G' b')) < Q10.r 13 → HnfAut.st (app G' b') ≠ 34 → False) :
    False :=
  loop_chain htop hg h13 IH (leafCount G) fun e hc h0 => by
    have he : (e 0).1 = G := by rw [h0]
    rw [← he] at hc
    exact loop_chain_false hc

/-! ## The main refutation -/

/-- **No good engine is outside state 34** [kernel, modulo `TopTerm`; no oracle]: by strong induction on
the rank, with the loop block (`loop_false`) at state 13. -/
theorem not34 (htop : TopTerm) : ∀ n (G b : Term), Good G b → Q10.r (HnfAut.st (app G b)) ≤ n →
    HnfAut.st (app G b) ≠ 34 → False := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G b hg hr h34
    have IH : ∀ G' b', Good G' b' → Q10.r (HnfAut.st (app G' b')) < Q10.r (HnfAut.st (app G b)) →
        HnfAut.st (app G' b') ≠ 34 → False :=
      fun G' b' hg' hlt h' => ih _ (by omega) G' b' hg' (Nat.le_refl _) h'
    match Nat.decEq (HnfAut.st (app G b)) 13 with
    | isTrue h13 =>
      rw [h13] at IH
      exact loop_false htop hg h13 IH
    | isFalse h13 =>
      refine round_nn htop hg fun G' b' c hR hg' => ?_
      obtain ⟨hne, hlt | ⟨_, _, h13'⟩⟩ := round_step hg hR h34
      · exact IH G' b' hg' hlt hne
      · exact h13 h13'

/-! ## Q10 and C91 modulo `TopTerm` alone -/

/-- **Q10, no-hnf half, without the oracle** [kernel, modulo `TopTerm` only]. -/
theorem q10_terms_top (htop : TopTerm) {t : Term} (hk : KFree t) (hn : NoHnf t) : HnfAut.st t = 34 :=
  match Nat.decEq (HnfAut.st t) 34 with
  | isTrue h => h
  | isFalse h =>
    (not34 htop _ _ _ (GoodEng.ofTerm hk hn).good (Nat.le_refl _)
      (by rw [GoodEng.ofTerm_eng hk hn]; exact h)).elim

/-- **BEKW Question 10 as an iff, without the oracle** [kernel, modulo `TopTerm` only]. -/
theorem q10_iff_top (htop : TopTerm) : ∀ t, KFree t → (HnfAut.st t = 34 ↔ NoHnf t) :=
  fun _ hk => ⟨HnfAut.noHnf_of_st hk, q10_terms_top htop hk⟩

/-- **Q10, hnf half, double-negated** [kernel, modulo `TopTerm` only]: a K-free term not in state 34 does
not fail to have an hnf. The existential form `∃ w, HeadSteps t w ∧ spineLength w ≤ 2` (library `q10_head`)
follows from this by Markov's principle for head reduction; it is not derived here. -/
theorem q10_head_nn (htop : TopTerm) {t : Term} (hk : KFree t) (hst : HnfAut.st t ≠ 34) : ¬¬ HasHnf t :=
  fun hno => em_hnf hk fun h => h.elim hno fun hn => hst (q10_terms_top htop hk hn)

/-- **C91 without the oracle** [kernel, modulo `TopTerm` only]: hnf-bisimilar K-free terms have the same
BEKW state. -/
theorem c91_top {R : Term → Term → Prop} (htop : TopTerm) (hR : C91.HnfBisim R) {t u : Term} (h : R t u) :
    HnfAut.st t = HnfAut.st u :=
  C91.states_eq_of_bisim hR (fun _ hk hn => q10_terms_top htop hk hn) h

/-! ## Checks -/

/-- R93's "ranks ≤ 7" [kernel `decide`]: every state has rank ≤ 7, and state 13 has rank 4. -/
theorem rank_le_7 : HnfAut.allBelow 35 (fun s => decide (Q10.r s ≤ 7)) = true ∧ Q10.r 13 = 4 ∧ Q10.r 23 = 7 := by
  decide

/-- Hypothesis-structure witness at the use site: `c91_top` applied to the library's `HnfBisim.witness`. -/
theorem c91_top_witness (htop : TopTerm) :
    HnfAut.st (app (app (app S S) S) S) = HnfAut.st (app (app S S) (app S S)) :=
  c91_top htop C91.HnfBisim.witness C91.witness_ctl.1

end R94
