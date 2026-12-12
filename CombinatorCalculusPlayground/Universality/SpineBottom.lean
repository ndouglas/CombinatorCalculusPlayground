--! # Stage 496: the right-spine bottom — persistent addresses separate twin substitutions (R49 in the kernel)
-- R49 (`docs/rta97-r49-recon-2026-12-12.md` §2) measures the right spine of a term *from the bottom*: the spine
-- `t = s_k, s_{k-1}, …, s_0` (`s_j` = argument of `s_{j+1}`, `s_0` a leaf), `s_j` the node at **height** `j`. Its
-- Lemmas B (frozen tail), F (recursion into regions), N (no-hnf prefixes) and the hnf rule say that certain
-- *addresses* — structural descriptions re-interpreted in every reduct — are persistent: the subterm at the address in a
-- reduct is a reduct of the subterm there before. A **normal** subterm at a persistent address is therefore permanent,
-- and two terms with distinct normal subterms at a common persistent address have no common reduct. This module proves
-- all of it in the kernel, for K-free terms (with `K`, `K x z` on the spine erases the bottom: Lemma B is false).
--
-- * **Anchored spine nodes** (`anchored`, generalising R49's frozen tail and its N2 node). A term is anchored when
--   every right-spine node `f c` has an *inert head* `f` (`headOk`): `f = S`, `f = S u`, or `f` in BEKW state 34
--   (no head normal form, `HnfAut.noHnf_of_st`). R49's frozen tail is the case without state-34 heads; its N2 node
--   (a no-hnf node directly above the frozen tail) is one state-34 head. An anchored node can never be a redex root,
--   its head stays inert, and its height never changes:
--   - `anchored_step`, `anchored_steps`: reducts of an anchored term are anchored, of the same spine height;
--   - **Lemma B** (`nodeAt_persist`): if the node at height `j` of `t` is anchored, then for every reduct `t'` the
--     node at height `j` of `t'` is defined, anchored, and a reduct of the old node (`nodeAt_normal_persist`: a normal
--     anchored node never changes).
-- * **Tokens and addresses** (`Tok`, `tok`, `extract`): `node j` (the anchored spine node at height `j`), `s1`/`s2`
--   (`u`/`c` of `S u c`), `sc` (`c` of `S c`), `nf`/`na` (`P`/`c` of `P c` with `P` in state 34). An address is a list
--   of tokens, interpreted afresh in each term. Every R49 persistent address is a token list (frozen-tail heights
--   and regions: `node j`, `node j; s1`; no-hnf prefixes and items: `nf^k; na`; hnf arguments: `s1`/`s2`/`sc`; R49's
--   N2 node, the lowest non-frozen node with a no-hnf head: `node j` with a state-34 head).
--   - `tok_persist` (the four rules: B for `node`, the hnf rule for `s1`/`s2`/`sc`, **Lemma N** `noHnf_app_persist`
--     for `nf`/`na`), and **Lemma F** (`extract_persist`): every address defined in `t` is defined in every reduct,
--     with a reduct of the old subterm there; `extract_normal_persist`: a normal subterm at an address is permanent.
-- * **Separation** (`not_joinable_of_extract`, the R49 Corollary): reducts of `t₁`, `t₂` with distinct normal subterms
--   at one address ⇒ `¬ Joinable t₁ t₂`. **Twin form** (`exposed_not_joinable`, `yexposed_not_joinable`): if
--   `C ⟶* D` (marked R₀ steps; or R_Y steps for fillers whose applications reduce to the template) and the hole sits
--   at one address in both fillings (`extract A (fill D τᵢ) = some τᵢ`), then `¬ Joinable (fill C τ₁) (fill C τ₂)`
--   for ANY two distinct normal K-free fillers. The shape `S a b` and equal spine heights are not hypotheses: they are
--   what makes a hole of `D` sit at the same address in both fillings, and the address condition is checked on the
--   fillings themselves.
-- * **Checker** (`expo`, `exposeAt`, `yexposeAt`): a bounded search for a common address of the two twins in the
--   fillings of the `r`-th Gross–Knuth round of `C`, with soundness (`expo_sound`, `exposeAt_sound`,
--   `yexposeAt_sound`); per-class corollaries `P1.exposeAt_not_joinable` … `P4`.
-- * **The C30 pair** (`c30_exposed`): `¬ Joinable t₁ t₂` re-derived by exposure — after two Gross–Knuth rounds the
--   twin sits at the address `[node 3, s1, node 2]` (the region of the permanent normal node `S A_i B` at height 3).
--   Stage 446's proof used an 83-state tree automaton (`twin_ctx_not_joinable`).
-- Instances for the 97 deep-equal pairs and a stratified census sample are in `SpineBottomData.lean`.
import CombinatorCalculusPlayground.Universality.CertAut
import CombinatorCalculusPlayground.Universality.TreeAut

namespace SpineBottom

open Term
open HnfAut (st d st_lt st_step st_steps noHnf_of_st hnf2)

-- ## Spine heights and spine nodes

/-- The right-spine height: the number of `app` nodes on the right spine. -/
def rh : Term → Nat
  | .app _ x => rh x + 1
  | _ => 0

/-- The right-spine node of `t` at height `j` (measured from the bottom leaf, which has height 0). -/
def nodeAt (j : Nat) : Term → Option Term
  | .app f x => if rh x + 1 = j then some (.app f x) else nodeAt j x
  | t => if j = 0 then some t else none

theorem nodeAt_rh : ∀ {j : Nat} {t n : Term}, nodeAt j t = some n → rh n = j
  | j, .app f x, n, h => by
    simp only [nodeAt] at h
    split at h
    · cases h; simp only [rh]; omega
    · exact nodeAt_rh h
  | j, .S, n, h => by
    simp only [nodeAt] at h; split at h
    · cases h; simp only [rh]; omega
    · cases h
  | j, .K, n, h => by
    simp only [nodeAt] at h; split at h
    · cases h; simp only [rh]; omega
    · cases h

theorem nodeAt_le : ∀ {j : Nat} {t n : Term}, nodeAt j t = some n → j ≤ rh t
  | j, .app f x, n, h => by
    simp only [nodeAt] at h
    split at h
    · simp only [rh]; omega
    · have := nodeAt_le h; simp only [rh]; omega
  | j, .S, n, h => by
    simp only [nodeAt] at h; split at h
    · simp only [rh]; omega
    · cases h
  | j, .K, n, h => by
    simp only [nodeAt] at h; split at h
    · simp only [rh]; omega
    · cases h

theorem nodeAt_self : ∀ t : Term, nodeAt (rh t) t = some t
  | .app f x => by simp [nodeAt, rh]
  | .S => by simp [nodeAt, rh]
  | .K => by simp [nodeAt, rh]

theorem nodeAt_eq_self : ∀ {j : Nat} {t n : Term}, nodeAt j t = some n → j = rh t → n = t
  | j, .app f x, n, h, hj => by
    simp only [nodeAt] at h
    simp only [rh] at hj
    rw [if_pos hj.symm] at h
    exact (Option.some.inj h).symm
  | j, .S, n, h, _ => by
    simp only [nodeAt] at h; split at h
    · exact (Option.some.inj h).symm
    · cases h
  | j, .K, n, h, _ => by
    simp only [nodeAt] at h; split at h
    · exact (Option.some.inj h).symm
    · cases h

theorem nodeAt_app_lt {j : Nat} {f x : Term} (hj : j < rh x + 1) : nodeAt j (.app f x) = nodeAt j x := by
  simp only [nodeAt]
  rw [if_neg (by omega)]

-- ## Inert heads and anchored terms

/-- An **inert head**: `S`, `S u`, or a K-free term in BEKW state 34 (no head normal form). A node `f c` with an
inert head is never a redex, and every reduct of `f` is again an inert head. -/
def headOk : Term → Bool
  | .S => true
  | .K => false
  | .app .S _ => true
  | .app .K _ => false
  | .app (.app a b) u => st (.app (.app a b) u) == 34

/-- **Anchored**: every right-spine node has an inert head, down to the leaf `S`. -/
def anchored : Term → Bool
  | .S => true
  | .K => false
  | .app f x => headOk f && anchored x

theorem headOk_of_st {f : Term} (hk : KFree f) (h : st f = 34) : headOk f = true := by
  cases hk with
  | S => simp [st] at h
  | app h1 h2 =>
    rename_i a b
    cases h1 with
    | S => rfl
    | app h3 h4 =>
      simp only [headOk, beq_iff_eq]
      exact h

/-- The head of an S redex `S a b` is not inert (BEKW (C1): `S a b` is never in state 34). -/
theorem headOk_S2 (a b : Term) : headOk (.app (.app .S a) b) = false := by
  simp only [headOk, beq_eq_false_iff_ne]
  exact hnf2 _ _ (st_lt a) (st_lt b)

/-- One step of `S u` stays `S u'` with `u ⟶ u'`. -/
theorem step_S1 {u v : Term} (h : app S u ⟶ v) : ∃ u', v = app S u' ∧ (u ⟶* u') := by
  cases h with
  | appL s => cases s
  | appR s => exact ⟨_, rfl, Steps.single s⟩

/-- Inert heads stay inert. -/
theorem headOk_step {f f' : Term} (hk : KFree f) (hh : headOk f = true) (h : f ⟶ f') : headOk f' = true := by
  cases hk with
  | S => cases h
  | app h1 h2 =>
    rename_i a b
    cases h1 with
    | S =>
      obtain ⟨u', rfl, _⟩ := step_S1 h
      rfl
    | app h3 h4 =>
      rename_i c e
      have hst : st (.app (.app c e) b) = 34 := by simpa [headOk] using hh
      have hk' : KFree (.app (.app c e) b) := KFree.app (KFree.app h3 h4) h2
      exact headOk_of_st (hk'.of_step h) (by rw [st_step hk' h]; exact hst)

/-- **Anchored terms are stable** [kernel]: one step of a K-free anchored term gives an anchored term of the same
spine height. (The root is not a redex: its head is inert; a step in a head keeps it inert; a step in the argument is
the same statement one level down.) -/
theorem anchored_step {t t' : Term} (hk : KFree t) (ha : anchored t = true) (h : t ⟶ t') :
    anchored t' = true ∧ rh t' = rh t := by
  induction h with
  | K_red x y =>
    simp only [app2] at hk
    cases hk with | app h1 _ => cases h1 with | app h2 _ => cases h2
  | S_red f g x =>
    simp only [app3, anchored, headOk_S2, Bool.false_and] at ha
    exact absurd ha (by decide)
  | appL s _ =>
    cases hk with
    | app h1 h2 =>
      simp only [anchored, Bool.and_eq_true] at ha ⊢
      exact ⟨⟨headOk_step h1 ha.1 s, ha.2⟩, rfl⟩
  | appR s ih =>
    cases hk with
    | app h1 h2 =>
      simp only [anchored, Bool.and_eq_true] at ha ⊢
      obtain ⟨h3, h4⟩ := ih h2 ha.2
      exact ⟨⟨ha.1, h3⟩, by simp only [rh, h4]⟩

theorem anchored_steps {t t' : Term} (hk : KFree t) (ha : anchored t = true) (h : t ⟶* t') :
    anchored t' = true ∧ rh t' = rh t := by
  induction h with
  | refl => exact ⟨ha, rfl⟩
  | tail s _ ih =>
    obtain ⟨h1, h2⟩ := anchored_step hk ha s
    obtain ⟨h3, h4⟩ := ih (hk.of_step s) h1
    exact ⟨h3, h4.trans h2⟩

-- ## Lemma B: anchored spine nodes persist at their height

/-- **Lemma B, one step.** -/
theorem nodeAt_step {j : Nat} {t t' n : Term} (hk : KFree t) (h : t ⟶ t') (hn : nodeAt j t = some n)
    (ha : anchored n = true) : ∃ n', nodeAt j t' = some n' ∧ anchored n' = true ∧ (n ⟶* n') := by
  by_cases hj : j = rh t
  · have e := nodeAt_eq_self hn hj
    subst e
    obtain ⟨h1, h2⟩ := anchored_step hk ha h
    refine ⟨t', ?_, h1, Steps.single h⟩
    rw [hj, ← h2]; exact nodeAt_self t'
  · have hlt : j < rh t := Nat.lt_of_le_of_ne (nodeAt_le hn) hj
    induction h generalizing n with
    | K_red x y =>
      simp only [app2] at hk
      cases hk with | app h1 _ => cases h1 with | app h2 _ => cases h2
    | S_red f g x =>
      simp only [app3, rh] at hlt
      simp only [app3] at hn
      rw [nodeAt_app_lt hlt] at hn
      refine ⟨n, ?_, ha, Steps.refl n⟩
      rw [nodeAt_app_lt (by simp only [rh]; omega), nodeAt_app_lt (by omega), hn]
    | appL s _ =>
      rename_i f f' x
      simp only [rh] at hlt
      rw [nodeAt_app_lt hlt] at hn
      exact ⟨n, by rw [nodeAt_app_lt hlt, hn], ha, Steps.refl n⟩
    | appR s ih =>
      rename_i f x x'
      simp only [rh] at hlt
      rw [nodeAt_app_lt hlt] at hn
      cases hk with
      | app _ h2 =>
        by_cases hj' : j = rh x
        · have e := nodeAt_eq_self hn hj'
          subst e
          obtain ⟨h3, h4⟩ := anchored_step h2 ha s
          refine ⟨x', ?_, h3, Steps.single s⟩
          rw [nodeAt_app_lt (by omega), hj', ← h4]; exact nodeAt_self x'
        · obtain ⟨n', h5, h6, h7⟩ := ih h2 hn ha hj' (Nat.lt_of_le_of_ne (nodeAt_le hn) hj')
          have hle := nodeAt_le h5
          exact ⟨n', by rw [nodeAt_app_lt (by omega), h5], h6, h7⟩

/-- **Lemma B** [kernel]: if the right-spine node of a K-free `t` at height `j` is anchored, then in every reduct
`t'` the node at height `j` is defined, anchored, and a reduct of the old node. -/
theorem nodeAt_persist {j : Nat} {t t' n : Term} (hk : KFree t) (h : t ⟶* t') (hn : nodeAt j t = some n)
    (ha : anchored n = true) : ∃ n', nodeAt j t' = some n' ∧ anchored n' = true ∧ (n ⟶* n') := by
  induction h generalizing n with
  | refl => exact ⟨n, hn, ha, Steps.refl n⟩
  | tail s _ ih =>
    obtain ⟨n₁, h1, h2, h3⟩ := nodeAt_step hk s hn ha
    obtain ⟨n', h4, h5, h6⟩ := ih (hk.of_step s) h1 h2
    exact ⟨n', h4, h5, h3.trans h6⟩

/-- **Lemma B, normal nodes** [kernel]: a normal anchored node at height `j` is the node at height `j` of every
reduct (it keeps its height and its exact value forever). -/
theorem nodeAt_normal_persist {j : Nat} {t t' n : Term} (hk : KFree t) (h : t ⟶* t') (hn : nodeAt j t = some n)
    (ha : anchored n = true) (hnf : NormalForm n) : nodeAt j t' = some n := by
  obtain ⟨n', h1, _, h3⟩ := nodeAt_persist hk h hn ha
  rw [h1, hnf.steps_eq h3]

-- ## The hnf rule and Lemma N

/-- Reducts of `S u c` are `S u' c'` (the hnf rule). -/
theorem steps_S2 {u c v : Term} (h : app (app S u) c ⟶* v) :
    ∃ u' c', v = app (app S u') c' ∧ (u ⟶* u') ∧ (c ⟶* c') := by
  generalize ht : app (app S u) c = t at h
  induction h generalizing u c with
  | refl => exact ⟨u, c, ht.symm, Steps.refl u, Steps.refl c⟩
  | tail s _ ih =>
    subst ht
    cases s with
    | appL s =>
      obtain ⟨u₁, rfl, h1⟩ := step_S1 s
      obtain ⟨u', c', e, h2, h3⟩ := ih rfl
      exact ⟨u', c', e, h1.trans h2, h3⟩
    | appR s =>
      obtain ⟨u', c', e, h2, h3⟩ := ih rfl
      exact ⟨u', c', e, h2, (Steps.single s).trans h3⟩

/-- Reducts of `S c` are `S c'`. -/
theorem steps_S1 {c v : Term} (h : app S c ⟶* v) : ∃ c', v = app S c' ∧ (c ⟶* c') := by
  generalize ht : app S c = t at h
  induction h generalizing c with
  | refl => exact ⟨c, ht.symm, Steps.refl c⟩
  | tail s _ ih =>
    subst ht
    obtain ⟨c₁, rfl, h1⟩ := step_S1 s
    obtain ⟨c', e, h2⟩ := ih rfl
    exact ⟨c', e, h1.trans h2⟩

/-- **Lemma N** [kernel]: if `P` is K-free and in BEKW state 34, every reduct of `P c` is `P' c'` with `P ⟶* P'`,
`c ⟶* c'` and `P'` again in state 34 (so the decomposition iterates along a no-hnf prefix `P c₁ … c_r`). -/
theorem noHnf_app_persist {P c v : Term} (hk : KFree P) (hP : st P = 34) (h : app P c ⟶* v) :
    ∃ P' c', v = app P' c' ∧ (P ⟶* P') ∧ (c ⟶* c') ∧ st P' = 34 := by
  obtain ⟨P', c', e, h1, h2⟩ := Steps.app_of_noHnf (noHnf_of_st hk hP) h
  exact ⟨P', c', e, h1, h2, by rw [st_steps hk h1]; exact hP⟩

-- ## Tokens and addresses

/-- Address tokens. -/
inductive Tok : Type
  | node (j : Nat)
  | s1
  | s2
  | sc
  | nf
  | na
  deriving DecidableEq, Repr

/-- The anchored spine node at height `j`. -/
def tokNode (j : Nat) (t : Term) : Option Term :=
  match nodeAt j t with
  | some n => if anchored n = true then some n else none
  | none => none

/-- `u` of `S u c`. -/
def tokS1 : Term → Option Term
  | .app (.app .S u) _ => some u
  | _ => none

/-- `c` of `S u c`. -/
def tokS2 : Term → Option Term
  | .app (.app .S _) c => some c
  | _ => none

/-- `c` of `S c`. -/
def tokSc : Term → Option Term
  | .app .S c => some c
  | _ => none

/-- `P` of `P c`, `P` in state 34. -/
def tokNf : Term → Option Term
  | .app P _ => if st P = 34 then some P else none
  | _ => none

/-- `c` of `P c`, `P` in state 34. -/
def tokNa : Term → Option Term
  | .app P c => if st P = 34 then some c else none
  | _ => none

/-- A token's subterm. -/
def tok : Tok → Term → Option Term
  | .node j => tokNode j
  | .s1 => tokS1
  | .s2 => tokS2
  | .sc => tokSc
  | .nf => tokNf
  | .na => tokNa

/-- **The subterm at an address** (a list of tokens, interpreted afresh in each term). -/
def extract : List Tok → Term → Option Term
  | [], t => some t
  | k :: A, t =>
    match tok k t with
    | some u => extract A u
    | none => none

theorem nodeAt_kfree : ∀ {j : Nat} {t n : Term}, KFree t → nodeAt j t = some n → KFree n
  | j, .app f x, n, hk, h => by
    simp only [nodeAt] at h
    split at h
    · cases h; exact hk
    · cases hk with | app _ h2 => exact nodeAt_kfree h2 h
  | j, .S, n, hk, h => by
    simp only [nodeAt] at h; split at h
    · cases h; exact hk
    · cases h
  | j, .K, n, hk, h => by cases hk

theorem tok_subK : ∀ (k : Tok) {t x : Term}, KFree t → tok k t = some x → KFree x
  | .node j, t, x, hk, h => by
    simp only [tok, tokNode] at h
    split at h
    · rename_i n hn
      split at h
      · cases h; exact nodeAt_kfree hk hn
      · cases h
    · cases h
  | .s1, t, x, hk, h => by
    simp only [tok] at h
    unfold tokS1 at h; split at h
    · cases h; cases hk with | app h1 _ => cases h1 with | app _ h4 => exact h4
    · cases h
  | .s2, t, x, hk, h => by
    simp only [tok] at h
    unfold tokS2 at h; split at h
    · cases h; cases hk with | app _ h2 => exact h2
    · cases h
  | .sc, t, x, hk, h => by
    simp only [tok] at h
    unfold tokSc at h; split at h
    · cases h; cases hk with | app _ h2 => exact h2
    · cases h
  | .nf, t, x, hk, h => by
    simp only [tok] at h
    unfold tokNf at h; split at h
    · split at h
      · cases h; cases hk with | app h1 _ => exact h1
      · cases h
    · cases h
  | .na, t, x, hk, h => by
    simp only [tok] at h
    unfold tokNa at h; split at h
    · split at h
      · cases h; cases hk with | app _ h2 => exact h2
      · cases h
    · cases h

/-- **The four persistence rules** [kernel]: Lemma B (`node`), the hnf rule (`s1`, `s2`, `sc`), Lemma N (`nf`,
`na`). -/
theorem tok_persist : ∀ (k : Tok) {t t' x : Term}, KFree t → (t ⟶* t') → tok k t = some x →
    ∃ x', tok k t' = some x' ∧ (x ⟶* x')
  | .node j, t, t', x, hk, hs, h => by
    simp only [tok, tokNode] at h ⊢
    split at h
    · rename_i n hn
      split at h
      · rename_i ha
        cases h
        obtain ⟨n', h1, h2, h3⟩ := nodeAt_persist hk hs hn ha
        exact ⟨n', by simp only [h1, h2, if_true], h3⟩
      · cases h
    · cases h
  | .s1, t, t', x, hk, hs, h => by
    simp only [tok] at h ⊢
    unfold tokS1 at h; split at h
    · cases h
      obtain ⟨u', c', rfl, h1, _⟩ := steps_S2 hs
      exact ⟨u', rfl, h1⟩
    · cases h
  | .s2, t, t', x, hk, hs, h => by
    simp only [tok] at h ⊢
    unfold tokS2 at h; split at h
    · cases h
      obtain ⟨u', c', rfl, _, h2⟩ := steps_S2 hs
      exact ⟨c', rfl, h2⟩
    · cases h
  | .sc, t, t', x, hk, hs, h => by
    simp only [tok] at h ⊢
    unfold tokSc at h; split at h
    · cases h
      obtain ⟨c', rfl, h1⟩ := steps_S1 hs
      exact ⟨c', rfl, h1⟩
    · cases h
  | .nf, t, t', x, hk, hs, h => by
    simp only [tok] at h ⊢
    unfold tokNf at h; split at h
    · rename_i P c
      split at h
      · rename_i hP
        cases h
        cases hk with
        | app h1 _ =>
          obtain ⟨P', c', rfl, h3, _, h5⟩ := noHnf_app_persist h1 hP hs
          exact ⟨P', by simp only [tokNf, h5, if_true], h3⟩
      · cases h
    · cases h
  | .na, t, t', x, hk, hs, h => by
    simp only [tok] at h ⊢
    unfold tokNa at h; split at h
    · rename_i P c
      split at h
      · rename_i hP
        cases h
        cases hk with
        | app h1 _ =>
          obtain ⟨P', c', rfl, _, h4, h5⟩ := noHnf_app_persist h1 hP hs
          exact ⟨c', by simp only [tokNa, h5, if_true], h4⟩
      · cases h
    · cases h

theorem extract_kfree : ∀ (A : List Tok) {t x : Term}, KFree t → extract A t = some x → KFree x
  | [], t, x, hk, h => by simp only [extract] at h; cases h; exact hk
  | k :: A, t, x, hk, h => by
    simp only [extract] at h
    split at h
    · rename_i u hu
      exact extract_kfree A (tok_subK k hk hu) h
    · cases h

/-- **Lemma F** [kernel]: every address defined in a K-free `t` is defined in every reduct `t'`, and the subterm of
`t'` there is a reduct of the subterm of `t` there. -/
theorem extract_persist : ∀ (A : List Tok) {t t' x : Term}, KFree t → (t ⟶* t') → extract A t = some x →
    ∃ x', extract A t' = some x' ∧ (x ⟶* x')
  | [], t, t', x, _, hs, h => by
    simp only [extract] at h ⊢; cases h; exact ⟨t', rfl, hs⟩
  | k :: A, t, t', x, hk, hs, h => by
    simp only [extract] at h ⊢
    split at h
    · rename_i u hu
      obtain ⟨u', hu', hs'⟩ := tok_persist k hk hs hu
      obtain ⟨x', h1, h2⟩ := extract_persist A (tok_subK k hk hu) hs' h
      exact ⟨x', by simp only [hu', h1], h2⟩
    · cases h

/-- **Permanence** [kernel]: a normal subterm at an address stays there in every reduct. -/
theorem extract_normal_persist {A : List Tok} {t t' n : Term} (hk : KFree t) (hs : t ⟶* t')
    (h : extract A t = some n) (hn : NormalForm n) : extract A t' = some n := by
  obtain ⟨x', h1, h2⟩ := extract_persist A hk hs h
  rw [h1, hn.steps_eq h2]

-- ## Separation

/-- **The R49 Corollary** [kernel]: if reducts of two K-free terms carry distinct normal subterms at one address, the
terms have no common reduct (a common reduct would carry both at that address). -/
theorem not_joinable_of_extract {A : List Tok} {t₁ t₂ u₁ u₂ n₁ n₂ : Term} (hk₁ : KFree t₁) (hk₂ : KFree t₂)
    (h₁ : t₁ ⟶* u₁) (h₂ : t₂ ⟶* u₂) (e₁ : extract A u₁ = some n₁) (e₂ : extract A u₂ = some n₂)
    (hn₁ : NormalForm n₁) (hn₂ : NormalForm n₂) (hne : n₁ ≠ n₂) : ¬ Joinable t₁ t₂ := by
  intro hj
  have hj' : Joinable u₁ u₂ :=
    ((Joinable.of_steps h₁).symm.trans hj).trans (Joinable.of_steps h₂)
  obtain ⟨w, hw₁, hw₂⟩ := hj'
  have a₁ := extract_normal_persist (hk₁.of_steps h₁) hw₁ e₁ hn₁
  have a₂ := extract_normal_persist (hk₂.of_steps h₂) hw₂ e₂ hn₂
  rw [a₁] at a₂
  exact hne (Option.some.inj a₂)

/-- Fillings of a K-free filler are K-free. -/
theorem kfree_fill {τ : Term} (h : KFree τ) : ∀ C : Ctx, KFree (fill C τ)
  | .hole => h
  | .S => KFree.S
  | .app f x => KFree.app (kfree_fill h f) (kfree_fill h x)

/-- **Twin form, R₀** [kernel]: if `C` reduces by marked S steps to `D` and the hole sits at one address `A` in both
fillings of `D`, the fillings of `C` with any two distinct normal K-free fillers are not joinable. -/
theorem exposed_not_joinable {τ₁ τ₂ : Term} (hk₁ : KFree τ₁) (hk₂ : KFree τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hne : τ₁ ≠ τ₂) {C D : Ctx} (hs : CSteps C D) (A : List Tok)
    (e₁ : extract A (fill D τ₁) = some τ₁) (e₂ : extract A (fill D τ₂) = some τ₂) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) :=
  not_joinable_of_extract (kfree_fill hk₁ C) (kfree_fill hk₂ C) (hs.fill τ₁) (hs.fill τ₂) e₁ e₂ hn₁ hn₂ hne

/-- **Twin form, R_Y** [kernel]: the same with the twin rule `□ x ⟶ N[x]` on the way to `D`, for fillers whose
applications reduce to the template (`τᵢ a ⟶* N[a]`, the class's twin property). -/
theorem yexposed_not_joinable {N : Ctx} {τ₁ τ₂ : Term} (ha₁ : ∀ a, Term.app τ₁ a ⟶* fill N a)
    (ha₂ : ∀ a, Term.app τ₂ a ⟶* fill N a) (hk₁ : KFree τ₁) (hk₂ : KFree τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hne : τ₁ ≠ τ₂) {C D : Ctx} (hs : Certify.YSteps N C D) (A : List Tok)
    (e₁ : extract A (fill D τ₁) = some τ₁) (e₂ : extract A (fill D τ₂) = some τ₂) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) :=
  not_joinable_of_extract (kfree_fill hk₁ C) (kfree_fill hk₂ C) (hs.fill ha₁) (hs.fill ha₂) e₁ e₂ hn₁ hn₂ hne

-- ## The checker

/-- Structural Boolean equality of terms (cheap under kernel reduction). -/
def teq : Term → Term → Bool
  | .S, .S => true
  | .K, .K => true
  | .app f x, .app g y => teq f g && teq x y
  | _, _ => false

theorem teq_eq : ∀ {a b : Term}, teq a b = true → a = b
  | .S, .S, _ => rfl
  | .K, .K, _ => rfl
  | .app f x, .app g y, h => by
    simp only [teq, Bool.and_eq_true] at h
    rw [teq_eq h.1, teq_eq h.2]
  | .S, .K, h => by simp [teq] at h
  | .S, .app _ _, h => by simp [teq] at h
  | .K, .S, h => by simp [teq] at h
  | .K, .app _ _, h => by simp [teq] at h
  | .app _ _, .S, h => by simp [teq] at h
  | .app _ _, .K, h => by simp [teq] at h

/-- Is the token a `node` token? (After a `node` token the search does not take another one: a node of a node is a
node of the term it came from.) -/
def Tok.isNode : Tok → Bool
  | .node _ => true
  | _ => false

/-- The candidate tokens at a pair of terms: the hnf / no-hnf tokens (the argument-side ones only when the pair is not
anchored — then the argument is a spine node, reachable by a `node` token), and, if allowed, the spine nodes below the
root. Only completeness of the search depends on this choice; soundness holds for any list. -/
def cands (nodeOk : Bool) (u₁ u₂ : Term) : List Tok :=
  [Tok.s1, Tok.nf] ++ (if anchored u₁ && anchored u₂ then [] else [Tok.s2, Tok.sc, Tok.na]) ++
    (if nodeOk then (List.range (rh u₁)).map Tok.node else [])

/-- **Bounded search for a common address** of `τ₁` in `u₁` and `τ₂` in `u₂` (depth ≤ `n`). -/
def expo (τ₁ τ₂ : Term) : Nat → Bool → Term → Term → Bool
  | 0, _, u₁, u₂ => teq u₁ τ₁ && teq u₂ τ₂
  | n + 1, nodeOk, u₁, u₂ =>
    (teq u₁ τ₁ && teq u₂ τ₂) ||
      (cands nodeOk u₁ u₂).any fun k =>
        match tok k u₁, tok k u₂ with
        | some a, some b => expo τ₁ τ₂ n (!k.isNode) a b
        | _, _ => false

/-- **The search is sound** [kernel]: it returns `true` only with an address holding `τ₁` in `u₁` and `τ₂` in `u₂`. -/
theorem expo_sound (τ₁ τ₂ : Term) : ∀ (n : Nat) (ok : Bool) (u₁ u₂ : Term), expo τ₁ τ₂ n ok u₁ u₂ = true →
    ∃ A, extract A u₁ = some τ₁ ∧ extract A u₂ = some τ₂
  | 0, _, u₁, u₂, h => by
    simp only [expo, Bool.and_eq_true] at h
    exact ⟨[], by simp only [extract, teq_eq h.1], by simp only [extract, teq_eq h.2]⟩
  | n + 1, ok, u₁, u₂, h => by
    simp only [expo, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨k, _, hk⟩
    · exact ⟨[], by simp only [extract, teq_eq h.1], by simp only [extract, teq_eq h.2]⟩
    · split at hk
      · rename_i a b ha hb
        obtain ⟨A, e₁, e₂⟩ := expo_sound τ₁ τ₂ n _ a b hk
        exact ⟨k :: A, by simp only [extract, ha, e₁], by simp only [extract, hb, e₂]⟩
      · cases hk

/-- `r` Gross–Knuth rounds (R₀). -/
def gkN : Nat → Ctx → Ctx
  | 0, C => C
  | r + 1, C => gkN r (Certify.gk C)

theorem csteps_gkN : ∀ (r : Nat) (C : Ctx), CSteps C (gkN r C)
  | 0, C => .refl C
  | r + 1, C => (Certify.csteps_gk C).trans (csteps_gkN r _)

/-- `r` Gross–Knuth rounds with the twin rule (R_Y). -/
def gkYN (N : Ctx) : Nat → Ctx → Ctx
  | 0, C => C
  | r + 1, C => gkYN N r (Certify.gkY N C)

theorem ysteps_gkYN (N : Ctx) : ∀ (r : Nat) (C : Ctx), Certify.YSteps N C (gkYN N r C)
  | 0, C => .refl C
  | r + 1, C => (Certify.ysteps_gkY N C).trans (ysteps_gkYN N r _)

/-- **The exposure check** (R₀): after `r` Gross–Knuth rounds, the search (depth `fuel`) finds the two twins at one
address of the two fillings. -/
def exposeAt (τ₁ τ₂ : Term) (fuel r : Nat) (C : Ctx) : Bool :=
  expo τ₁ τ₂ fuel true (fill (gkN r C) τ₁) (fill (gkN r C) τ₂)

/-- The exposure check with the twin rule (R_Y, template `N`). -/
def yexposeAt (N : Ctx) (τ₁ τ₂ : Term) (fuel r : Nat) (C : Ctx) : Bool :=
  expo τ₁ τ₂ fuel true (fill (gkYN N r C) τ₁) (fill (gkYN N r C) τ₂)

/-- **`exposeAt` is sound** [kernel]. -/
theorem exposeAt_sound {τ₁ τ₂ : Term} (hk₁ : KFree τ₁) (hk₂ : KFree τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hne : τ₁ ≠ τ₂) {fuel r : Nat} {C : Ctx} (h : exposeAt τ₁ τ₂ fuel r C = true) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) := by
  obtain ⟨A, e₁, e₂⟩ := expo_sound τ₁ τ₂ fuel true _ _ h
  exact exposed_not_joinable hk₁ hk₂ hn₁ hn₂ hne (csteps_gkN r C) A e₁ e₂

/-- **`yexposeAt` is sound** [kernel]. -/
theorem yexposeAt_sound {N : Ctx} {τ₁ τ₂ : Term} (ha₁ : ∀ a, Term.app τ₁ a ⟶* fill N a)
    (ha₂ : ∀ a, Term.app τ₂ a ⟶* fill N a) (hk₁ : KFree τ₁) (hk₂ : KFree τ₂) (hn₁ : NormalForm τ₁)
    (hn₂ : NormalForm τ₂) (hne : τ₁ ≠ τ₂) {fuel r : Nat} {C : Ctx} (h : yexposeAt N τ₁ τ₂ fuel r C = true) :
    ¬ Joinable (fill C τ₁) (fill C τ₂) := by
  obtain ⟨A, e₁, e₂⟩ := expo_sound τ₁ τ₂ fuel true _ _ h
  exact yexposed_not_joinable ha₁ ha₂ hk₁ hk₂ hn₁ hn₂ hne (ysteps_gkYN N r C) A e₁ e₂

-- ## The four twin classes

theorem kf_twin₁ : KFree twin₁ := by decide
theorem kf_twin₂ : KFree twin₂ := by decide
theorem kf_twinP2₁ : KFree twinP2₁ := by decide
theorem kf_twinP2₂ : KFree twinP2₂ := by decide
theorem kf_twinP3₁ : KFree twinP3₁ := by decide
theorem kf_twinP3₂ : KFree twinP3₂ := by decide
theorem kf_twinP4₁ : KFree twinP4₁ := by decide
theorem kf_twinP4₂ : KFree twinP4₂ := by decide

theorem ne_P2 : twinP2₁ ≠ twinP2₂ := by decide
theorem ne_P3 : twinP3₁ ≠ twinP3₂ := by decide
theorem ne_P4 : twinP4₁ ≠ twinP4₂ := by decide

/-- P1: exposure (R₀ or R_Y) ⇒ the twin fillings are not joinable. -/
theorem P1.exposeAt_not_joinable {fuel r : Nat} {C : Ctx} (h : exposeAt twin₁ twin₂ fuel r C = true) :
    ¬ Joinable (fill C twin₁) (fill C twin₂) :=
  exposeAt_sound kf_twin₁ kf_twin₂ twin₁_nf twin₂_nf twin_ne_term h

theorem P1.yexposeAt_not_joinable {fuel r : Nat} {C : Ctx}
    (h : yexposeAt Certify.P1.T twin₁ twin₂ fuel r C = true) : ¬ Joinable (fill C twin₁) (fill C twin₂) :=
  yexposeAt_sound twin₁_app twin₂_app kf_twin₁ kf_twin₂ twin₁_nf twin₂_nf twin_ne_term h

theorem P2.exposeAt_not_joinable {fuel r : Nat} {C : Ctx} (h : exposeAt twinP2₁ twinP2₂ fuel r C = true) :
    ¬ Joinable (fill C twinP2₁) (fill C twinP2₂) :=
  exposeAt_sound kf_twinP2₁ kf_twinP2₂ (stepOnce_none_normal rfl) (stepOnce_none_normal rfl) ne_P2 h

theorem P2.yexposeAt_not_joinable {fuel r : Nat} {C : Ctx}
    (h : yexposeAt Certify.P2.T twinP2₁ twinP2₂ fuel r C = true) :
    ¬ Joinable (fill C twinP2₁) (fill C twinP2₂) :=
  yexposeAt_sound twinP2₁_app twinP2₂_app kf_twinP2₁ kf_twinP2₂ (stepOnce_none_normal rfl)
    (stepOnce_none_normal rfl) ne_P2 h

theorem P3.exposeAt_not_joinable {fuel r : Nat} {C : Ctx} (h : exposeAt twinP3₁ twinP3₂ fuel r C = true) :
    ¬ Joinable (fill C twinP3₁) (fill C twinP3₂) :=
  exposeAt_sound kf_twinP3₁ kf_twinP3₂ (stepOnce_none_normal rfl) (stepOnce_none_normal rfl) ne_P3 h

theorem P3.yexposeAt_not_joinable {fuel r : Nat} {C : Ctx}
    (h : yexposeAt Certify.P3.T twinP3₁ twinP3₂ fuel r C = true) :
    ¬ Joinable (fill C twinP3₁) (fill C twinP3₂) :=
  yexposeAt_sound twinP3₁_app twinP3₂_app kf_twinP3₁ kf_twinP3₂ (stepOnce_none_normal rfl)
    (stepOnce_none_normal rfl) ne_P3 h

theorem P4.exposeAt_not_joinable {fuel r : Nat} {C : Ctx} (h : exposeAt twinP4₁ twinP4₂ fuel r C = true) :
    ¬ Joinable (fill C twinP4₁) (fill C twinP4₂) :=
  exposeAt_sound kf_twinP4₁ kf_twinP4₂ (stepOnce_none_normal rfl) (stepOnce_none_normal rfl) ne_P4 h

theorem P4.yexposeAt_not_joinable {fuel r : Nat} {C : Ctx}
    (h : yexposeAt Certify.P4.T twinP4₁ twinP4₂ fuel r C = true) :
    ¬ Joinable (fill C twinP4₁) (fill C twinP4₂) :=
  yexposeAt_sound twinP4₁_app twinP4₂_app kf_twinP4₁ kf_twinP4₂ (stepOnce_none_normal rfl)
    (stepOnce_none_normal rfl) ne_P4 h

-- ## The C30 pair, by exposure

/-- After two Gross–Knuth rounds, `C₀[τᵢ] ⟶* A_i B (S A_i B)` with `A_i = S (S (S τᵢ))`, `B = S (S S)`; the node at
height 3 is the normal `S A_i B`, and `τᵢ` sits at height 2 of its region `A_i`. -/
theorem c30_address :
    extract [.node 3, .s1, .node 2] (fill (gkN 2 C₀) twin₁) = some twin₁ ∧
    extract [.node 3, .s1, .node 2] (fill (gkN 2 C₀) twin₂) = some twin₂ := by decide

/-- **The C30 pair re-derived by exposure** [kernel]: `C₀[twin₁]` and `C₀[twin₂]` have no common reduct, by Lemma B
(the normal node `S A_i B` at spine height 3 is permanent and differs between the twins). Stage 446's proof
(`twin_ctx_not_joinable`) used an 83-state tree automaton. -/
theorem c30_exposed : ¬ Joinable t₁ t₂ :=
  exposed_not_joinable kf_twin₁ kf_twin₂ twin₁_nf twin₂_nf twin_ne_term (csteps_gkN 2 C₀) _
    c30_address.1 c30_address.2

/-- The same through the checker. -/
theorem c30_exposeAt : exposeAt twin₁ twin₂ 8 2 C₀ = true := by decide

end SpineBottom
