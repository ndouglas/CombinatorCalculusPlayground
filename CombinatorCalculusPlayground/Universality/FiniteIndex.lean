import CombinatorCalculusPlayground.Universality.TreeAut
-- Stage 453 (R20): the finite-index obstruction for TreeAut certificates. One checked automaton `A` (with any
-- recorded reducts per pair, the certificate condition of `stage447_sep.check`) separates the members of a list of
-- terms pairwise only if the list has at most `2 ^ |targets A|` members: by confluence, a separated pair differs in
-- which candidate states its reducts reach (`sep_witness`), and there are at most `2 ^ N` such patterns.
--
-- No `Classical`: the reduct-state predicate `U A t q` is not decidable, so the signature `sig` is a list of
-- propositions (equality of signatures uses `propext`), and the pigeonhole `pigeon` runs over Prop-valued patterns
-- given excluded middle for the finitely many `U A t q` involved. That excluded middle is only double-negation
-- true constructively (`not_not_em`, `not_not_forall_mem`); since the conclusion `L.length ≤ 2 ^ N` is decidable
-- (`Nat.decLe`), `Decidable.byContradiction` discharges the double negation.
open Term
namespace TreeAut

/-- the states a term can be in: `sv` or a transition target -/
def Aut.targets (A : Aut) : List Nat := A.sv :: A.trans.flatMap (fun l => l.map Prod.snd)

theorem row_target {A : Aut} {a b r : Nat} (h : (b, r) ∈ A.row a) : r ∈ A.targets := by
  apply List.mem_cons_of_mem
  unfold Aut.row at h
  rw [List.getD_eq_getElem?_getD] at h
  cases hg : A.trans[a]? with
  | none => rw [hg] at h; simp at h
  | some l =>
    rw [hg] at h
    simp only [Option.getD_some] at h
    exact List.mem_flatMap.2 ⟨l, List.mem_of_getElem? hg, List.mem_map.2 ⟨(b, r), h, rfl⟩⟩

theorem Acc.mem_targets {A : Aut} {t : Term} {q : Nat} (h : Acc A t q) : q ∈ A.targets := by
  cases h with
  | leaf => exact List.mem_cons_self
  | node _ _ hm => exact row_target hm

/-- `Sep A t u`: the certificate condition of `stage447_sep.check` (recorded reducts allowed). -/
def Sep (A : Aut) (t u : Term) : Prop :=
  ∃ t' u' q₁ q₂, (t ⟶* t') ∧ (u ⟶* u') ∧ Acc A t' q₁ ∧ Acc A u' q₂ ∧ (q₁, q₂) ∉ A.reach

/-- `U(t)`: the states of the reducts of `t` -/
def U (A : Aut) (t : Term) (q : Nat) : Prop := ∃ t', (t ⟶* t') ∧ Acc A t' q

/-- the signature of `t`: one proposition per candidate state, `q ∈ U(t)` -/
def sig (A : Aut) (t : Term) : List Prop := A.targets.map (U A t)

theorem map_eq_at {β : Type _} {f g : Nat → β} {l : List Nat} (h : l.map f = l.map g) {q : Nat} (hq : q ∈ l) :
    f q = g q := by
  induction l with
  | nil => cases hq
  | cons a l ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 hq with rfl | hq
    · exact h.1
    · exact ih h.2 hq

/-- A separated pair differs at a candidate state: some state of a reduct of `u` is the state of no reduct of `t`
(a common one would put the separating pair in `reach`, by confluence). -/
theorem sep_witness {A : Aut} (hc : A.check = true) {t u : Term} (h : Sep A t u) :
    ∃ q ∈ A.targets, U A u q ∧ ¬ U A t q := by
  obtain ⟨t', u', q₁, q₂, ht, hu, h1, h2, hn⟩ := h
  simp only [Aut.check, Bool.and_eq_true] at hc
  refine ⟨q₂, h2.mem_targets, ⟨u', hu, h2⟩, ?_⟩
  rintro ⟨t'', ht'', h2'⟩
  obtain ⟨w, hw1, hw2⟩ := confluence ht ht''
  exact hn (Acc.pair_mem_reach hc.2 (Acc.steps hc.1 hw1 h1) (Acc.steps hc.1 hw2 h2'))

/-- **Equal signatures are never separated**: by confluence the reducts' states are pairwise in `reach`. -/
theorem not_sep_of_sig_eq {A : Aut} (hc : A.check = true) {t u : Term} (h : sig A t = sig A u) :
    ¬ Sep A t u := by
  intro hs
  obtain ⟨q, hq, hu, hnt⟩ := sep_witness hc hs
  exact hnt ((map_eq_at h hq) ▸ hu)

theorem sig_length (A : Aut) (t : Term) : (sig A t).length = A.targets.length := by
  simp [sig]

/-- `t` and `u` differ at some state of `T` under the pattern `P` -/
def Differ (P : Term → Nat → Prop) (T : List Nat) (t u : Term) : Prop :=
  ∃ q ∈ T, (P t q ∧ ¬ P u q) ∨ (P u q ∧ ¬ P t q)

theorem Differ.symm {P : Term → Nat → Prop} {T : List Nat} {t u : Term} (h : Differ P T t u) :
    Differ P T u t := by
  obtain ⟨q, hq, h⟩ := h
  exact ⟨q, hq, h.symm⟩

/-- split a list by a predicate that is decided (as a disjunction) on each member -/
theorem partition (P : Term → Prop) : ∀ (L : List Term), (∀ t ∈ L, P t ∨ ¬ P t) →
    ∃ A B : List Term, L.Perm (A ++ B) ∧ (∀ t ∈ A, P t) ∧ (∀ t ∈ B, ¬ P t)
  | [], _ => ⟨[], [], by simp, by simp, by simp⟩
  | a :: L, h => by
    obtain ⟨A, B, hp, hA, hB⟩ := partition P L (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rcases h a List.mem_cons_self with ha | ha
    · refine ⟨a :: A, B, hp.cons a, ?_, hB⟩
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ha
      · exact hA t ht
    · refine ⟨A, a :: B, (hp.cons a).trans List.perm_middle.symm, hA, ?_⟩
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ha
      · exact hB t ht

/-- restrict pairwise difference to `T` on a block that agrees at `q0` -/
theorem differ_tail {P : Term → Nat → Prop} {q0 : Nat} {T : List Nat} {M : List Term}
    (hagree : ∀ t ∈ M, ∀ u ∈ M, (P t q0 ↔ P u q0)) (hp : M.Pairwise (Differ P (q0 :: T))) :
    M.Pairwise (Differ P T) := by
  refine List.Pairwise.imp_of_mem ?_ hp
  intro x y hx hy ⟨q, hq, hd⟩
  rcases List.mem_cons.1 hq with rfl | hq
  · exfalso
    have e := hagree x hx y hy
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (e.1 h1)
    · exact h2 (e.2 h1)
  · exact ⟨q, hq, hd⟩

/-- **Pigeonhole over Prop-valued patterns**: members of `L`, pairwise differing at some state of `T`, number at
most `2 ^ |T|` (given each `P t q` is decided as a disjunction). -/
theorem pigeon (P : Term → Nat → Prop) : ∀ (T : List Nat) (L : List Term),
    (∀ t ∈ L, ∀ q ∈ T, P t q ∨ ¬ P t q) → L.Pairwise (Differ P T) → L.length ≤ 2 ^ T.length
  | [], L, _, hp => by
    match L, hp with
    | [], _ => simp
    | [_], _ => simp
    | a :: b :: L, hp =>
      exfalso
      obtain ⟨q, hq, _⟩ := List.rel_of_pairwise_cons hp List.mem_cons_self
      cases hq
  | q0 :: T, L, hd, hp => by
    obtain ⟨A, B, hperm, hA, hB⟩ :=
      partition (fun t => P t q0) L (fun t ht => hd t ht q0 List.mem_cons_self)
    have hp' : (A ++ B).Pairwise (Differ P (q0 :: T)) := hp.perm hperm (fun h => Differ.symm h)
    rw [List.pairwise_append] at hp'
    have memA : ∀ t ∈ A, t ∈ L := fun t ht => hperm.mem_iff.2 (List.mem_append_left _ ht)
    have memB : ∀ t ∈ B, t ∈ L := fun t ht => hperm.mem_iff.2 (List.mem_append_right _ ht)
    have h1 := pigeon P T A (fun t ht q hq => hd t (memA t ht) q (List.mem_cons_of_mem _ hq))
      (differ_tail (fun t ht u hu => ⟨fun _ => hA u hu, fun _ => hA t ht⟩) hp'.1)
    have h2 := pigeon P T B (fun t ht q hq => hd t (memB t ht) q (List.mem_cons_of_mem _ hq))
      (differ_tail (fun t ht u hu => ⟨fun h => absurd h (hB t ht), fun h => absurd h (hB u hu)⟩) hp'.2.1)
    rw [hperm.length_eq, List.length_append, List.length_cons, Nat.pow_succ]
    omega

theorem not_not_em (p : Prop) : ¬¬ (p ∨ ¬ p) := fun h => h (Or.inr fun hp => h (Or.inl hp))

theorem not_not_forall_mem {α : Type _} {R : α → Prop} :
    ∀ (l : List α), (∀ x ∈ l, ¬¬ R x) → ¬¬ ∀ x ∈ l, R x
  | [], _ => fun h => h (fun x hx => by cases hx)
  | a :: l, h => fun hn => h a List.mem_cons_self (fun ha =>
      not_not_forall_mem l (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun hl => hn (by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ha
        · exact hl x hx)))

/-- **The finite-index obstruction.** One checked automaton (with any recorded reducts per pair) separates the
members of a list of terms pairwise only if the list has at most `2 ^ |targets|` members. -/
theorem finite_index {A : Aut} (hc : A.check = true) (L : List Term) (hsep : L.Pairwise (fun t u => Sep A t u)) :
    L.length ≤ 2 ^ A.targets.length := by
  have hdiff : L.Pairwise (Differ (U A) A.targets) := hsep.imp fun h => by
    obtain ⟨q, hq, hu, hnt⟩ := sep_witness hc h
    exact ⟨q, hq, Or.inr ⟨hu, hnt⟩⟩
  refine Decidable.byContradiction fun hlt => ?_
  exact not_not_forall_mem L (fun t _ => not_not_forall_mem A.targets (fun q _ => not_not_em (U A t q)))
    (fun hd => hlt (pigeon (U A) A.targets L hd hdiff))

end TreeAut
