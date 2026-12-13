--! # Stage 511 (part 2): R53's address lift and `decidable_of_AC` in the kernel
-- R53 (`docs/rta97-r53-synthesis-2026-12-12.md` §1.4, §4.4), long pending.
--
-- * **Address lift** (`address_lift`): K-free `t ⟶* t′`, `u ⟶* u′`, one SpineBottom address `A` with
--   `extract A t′ = some a`, `extract A u′ = some b`, and `¬ Joinable a b` give `¬ Joinable t u` (a common reduct
--   of `t′`, `u′` carries one subterm at `A`, reached from `a` and from `b` by `SpineBottom.extract_persist`).
-- * **Address witnesses** (`Sep`, `AddrWitness`, `AddrWitness.not_joinable`): the extracted subterms are (i) distinct
--   normal forms, (ii) in different BEKW states (`HnfAut.not_joinable_of_st_ne`), or (iii) `S`-hnfs of different
--   arity (`not_joinable_hnf_arity`).
-- * **AC (C51)** in its disjunctive form `ACd` (every pair of pure S-terms is joinable or has an address witness;
--   classically R53's "every non-convertible pair has an address witness", `AC`; `ACd → AC` here, the converse needs
--   excluded middle) and **`decidable_of_AC`**: under `ACd`, `Joinable t u` is decidable for pure S-terms, by a
--   search over a bound `n`: common reducts of size ≤ n (`joinB`) or witnesses with reducts of size ≤ n and token
--   lists of length and node index ≤ n (`witB`), using the decidability of reachability (`stepsDecidable`) and an
--   unbounded search that terminates because `ACd` guarantees a hit (`findNat`, by well-founded recursion; core
--   Lean has no `Nat.find`). Both parts of the bounded test are sound (`joinB_sound`, `witB_sound`) and complete
--   (`joinB_complete`, `witB_complete`).
-- Where the content lies: `joinable_or_not_of_AC` is an instance of excluded middle, classically trivial. The point is
-- that `decidable_of_AC` is a Classical-free `Decidable`, i.e. an actual algorithm; `ACd` is used only in its
-- termination proof. From R53's `AC` one gets the same algorithm with `Classical.em` inside the termination proof
-- only; the axiom policy (no Classical), not the mathematics, forces the `ACd` form.
-- AC itself is a conjecture (R53 §1.4, C51); nothing here proves it.
import CombinatorCalculusPlayground.Universality.SpineBottom
import CombinatorCalculusPlayground.Universality.Certificates
import CombinatorCalculusPlayground.Decidability

open Term

namespace AddressAC

open SpineBottom (Tok extract)
open HnfAut (st)

-- ## The address lift

/-- **Address lift** [kernel] (R53 §1.4): non-joinable subterms at one address of reducts separate. -/
theorem address_lift {A : List Tok} {t u t' u' a b : Term} (ht : KFree t) (hu : KFree u) (h₁ : t ⟶* t')
    (h₂ : u ⟶* u') (e₁ : extract A t' = some a) (e₂ : extract A u' = some b) (hab : ¬ Joinable a b) :
    ¬ Joinable t u := by
  intro hj
  obtain ⟨w, hw₁, hw₂⟩ := ((Joinable.of_steps h₁).symm.trans hj).trans (Joinable.of_steps h₂)
  obtain ⟨x₁, ex₁, ha⟩ := SpineBottom.extract_persist A (ht.of_steps h₁) hw₁ e₁
  obtain ⟨x₂, ex₂, hb⟩ := SpineBottom.extract_persist A (hu.of_steps h₂) hw₂ e₂
  rw [ex₁] at ex₂
  obtain rfl := Option.some.inj ex₂
  exact hab ⟨x₁, ha, hb⟩

-- ## Address witnesses

/-- the arity of an `S`-hnf (`S`, `S x`, `S x y`), `none` otherwise. -/
def sArity : Term → Option Nat
  | .S => some 0
  | .app .S _ => some 1
  | .app (.app .S _) _ => some 2
  | _ => none

theorem sArity_apps : ∀ {a : Term} {i : Nat}, sArity a = some i → ∃ as, a = apps S as ∧ as.length = i ∧ i ≤ 2
  | .S, i, h => by
    simp only [sArity, Option.some.injEq] at h
    exact ⟨[], rfl, h, h ▸ Nat.zero_le 2⟩
  | .K, _, h => by simp [sArity] at h
  | .app .S x, i, h => by
    simp only [sArity, Option.some.injEq] at h
    exact ⟨[x], rfl, h, h ▸ Nat.le_succ 1⟩
  | .app .K _, _, h => by simp [sArity] at h
  | .app (.app .S x) y, i, h => by
    simp only [sArity, Option.some.injEq] at h
    exact ⟨[x, y], rfl, h, h ▸ Nat.le_refl 2⟩
  | .app (.app .K _) _, _, h => by simp [sArity] at h
  | .app (.app (.app _ _) _) _, _, h => by simp [sArity] at h

/-- the three separating forms of R53 §1.4 for the subterms `a`, `b` at an address. -/
def Sep (a b : Term) : Prop :=
  (NormalForm a ∧ NormalForm b ∧ a ≠ b) ∨ st a ≠ st b ∨ ∃ i j, sArity a = some i ∧ sArity b = some j ∧ i ≠ j

/-- **Separating subterms do not join** [kernel]. -/
theorem Sep.not_joinable {a b : Term} (ka : KFree a) (kb : KFree b) (h : Sep a b) : ¬ Joinable a b := by
  rcases h with ⟨na, nb, hne⟩ | hst | ⟨i, j, hi, hj, hij⟩
  · rintro ⟨w, ha, hb⟩
    exact hne ((na.steps_eq ha).symm.trans (nb.steps_eq hb))
  · exact HnfAut.not_joinable_of_st_ne ka kb hst
  · obtain ⟨as, rfl, ha, hi2⟩ := sArity_apps hi
    obtain ⟨bs, rfl, hb, hj2⟩ := sArity_apps hj
    exact not_joinable_hnf_arity (ha ▸ hi2) (hb ▸ hj2) (by rw [ha, hb]; exact hij)

/-- **An address witness** for `(t, u)` (R53 §1.4). -/
def AddrWitness (t u : Term) : Prop :=
  ∃ (A : List Tok) (t' u' a b : Term), (t ⟶* t') ∧ (u ⟶* u') ∧ extract A t' = some a ∧ extract A u' = some b ∧
    Sep a b

/-- **Address witnesses are sound** [kernel]. -/
theorem AddrWitness.not_joinable {t u : Term} (ht : KFree t) (hu : KFree u) (h : AddrWitness t u) :
    ¬ Joinable t u := by
  obtain ⟨A, t', u', a, b, h₁, h₂, e₁, e₂, hs⟩ := h
  exact address_lift ht hu h₁ h₂ e₁ e₂ (hs.not_joinable (SpineBottom.extract_kfree A (ht.of_steps h₁) e₁)
    (SpineBottom.extract_kfree A (hu.of_steps h₂) e₂))

/-- **C51 = AC** as R53 states it: every non-joinable pair of pure S-terms has an address witness. -/
def AC : Prop := ∀ t u : Term, KFree t → KFree u → ¬ Joinable t u → AddrWitness t u

/-- **AC in disjunctive form** (constructively stronger; classically equivalent to `AC`). -/
def ACd : Prop := ∀ t u : Term, KFree t → KFree u → Joinable t u ∨ AddrWitness t u

theorem ACd.ac (h : ACd) : AC := fun t u ht hu hn => (h t u ht hu).resolve_left hn

-- ## Bounded tests

/-- `t` is normal, as a Boolean. -/
def isNormal (t : Term) : Bool := (stepOnce t).isNone

theorem isNormal_iff {t : Term} : isNormal t = true ↔ NormalForm t := by
  unfold isNormal
  cases h : stepOnce t with
  | none => exact ⟨fun _ => stepOnce_none_normal h, fun _ => rfl⟩
  | some u => exact ⟨fun e => by simp at e, fun hn => absurd ⟨u, stepOnce_sound h⟩ hn⟩

/-- `Sep`, as a Boolean. -/
def sepB (a b : Term) : Bool :=
  (isNormal a && isNormal b && a != b) || st a != st b ||
    match sArity a, sArity b with
    | some i, some j => i != j
    | _, _ => false

theorem sepB_iff {a b : Term} : sepB a b = true ↔ Sep a b := by
  unfold sepB Sep
  cases ha : sArity a <;> cases hb : sArity b <;>
    simp [isNormal_iff, bne_iff_ne, and_assoc, or_assoc]

/-- the token alphabet with node indices ≤ n. -/
def tokAlph (n : Nat) : List Tok := (List.range (n + 1)).map Tok.node ++ [Tok.s1, Tok.s2, Tok.sc, Tok.nf, Tok.na]

/-- the node index of a token (0 for the others). -/
def tokIdx : Tok → Nat
  | .node j => j
  | _ => 0

theorem mem_tokAlph {n : Nat} : ∀ {k : Tok}, tokIdx k ≤ n → k ∈ tokAlph n
  | .node j, h => List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr (Nat.lt_succ_of_le h), rfl⟩)
  | .s1, _ => by simp [tokAlph]
  | .s2, _ => by simp [tokAlph]
  | .sc, _ => by simp [tokAlph]
  | .nf, _ => by simp [tokAlph]
  | .na, _ => by simp [tokAlph]

/-- all token lists of length ≤ `len` with node indices ≤ `n`. -/
def toks (n : Nat) : Nat → List (List Tok)
  | 0 => [[]]
  | len + 1 => [] :: (tokAlph n).flatMap fun k => (toks n len).map (k :: ·)

theorem mem_toks {n : Nat} : ∀ {A : List Tok} {len : Nat}, A.length ≤ len → (∀ k ∈ A, tokIdx k ≤ n) → A ∈ toks n len
  | [], 0, _, _ => List.mem_singleton_self _
  | [], _ + 1, _, _ => List.mem_cons_self
  | _ :: _, 0, hl, _ => absurd hl (by simp)
  | k :: A, len + 1, hl, hk => by
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, mem_tokAlph (hk k List.mem_cons_self), ?_⟩)
    exact List.mem_map.mpr ⟨A, mem_toks (Nat.le_of_succ_le_succ hl) (fun k' hk' => hk k' (List.mem_cons_of_mem _ hk')),
      rfl⟩

/-- the largest node index of a token list. -/
def maxIdx : List Tok → Nat
  | [] => 0
  | k :: A => max (tokIdx k) (maxIdx A)

theorem le_maxIdx : ∀ {A : List Tok} {k : Tok}, k ∈ A → tokIdx k ≤ maxIdx A
  | _ :: _, _, .head _ => Nat.le_max_left _ _
  | _ :: _, _, .tail _ h => Nat.le_trans (le_maxIdx h) (Nat.le_max_right _ _)

section Search

variable {t u : Term} (ht : KFree t) (hu : KFree u)

/-- a common reduct of size ≤ n. -/
def joinB (n : Nat) : Bool :=
  (smallTerms n).any fun w => @decide (t ⟶* w) (stepsDecidable ht) && @decide (u ⟶* w) (stepsDecidable hu)

/-- an address witness with reducts of size ≤ n and token lists of length and node index ≤ n. -/
def witB (n : Nat) : Bool :=
  (smallTerms n).any fun t' => @decide (t ⟶* t') (stepsDecidable ht) &&
    (smallTerms n).any fun u' => @decide (u ⟶* u') (stepsDecidable hu) &&
      (toks n n).any fun A =>
        match extract A t', extract A u' with
        | some a, some b => sepB a b
        | _, _ => false

theorem joinB_sound {n : Nat} (h : joinB ht hu n = true) : Joinable t u := by
  simp only [joinB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨w, _, h₁, h₂⟩ := h
  exact ⟨w, h₁, h₂⟩

theorem joinB_complete (h : Joinable t u) : ∃ n, joinB ht hu n = true := by
  obtain ⟨w, h₁, h₂⟩ := h
  refine ⟨leafCount w, ?_⟩
  simp only [joinB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨w, mem_smallTerms (ht.of_steps h₁) (Nat.le_refl _), h₁, h₂⟩

theorem witB_sound {n : Nat} (h : witB ht hu n = true) : AddrWitness t u := by
  simp only [witB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨t', _, h₁, u', _, h₂, A, _, hA⟩ := h
  cases e₁ : extract A t' with
  | none => simp [e₁] at hA
  | some a =>
    cases e₂ : extract A u' with
    | none => simp [e₁, e₂] at hA
    | some b =>
      simp only [e₁, e₂] at hA
      exact ⟨A, t', u', a, b, h₁, h₂, e₁, e₂, sepB_iff.mp hA⟩

theorem witB_complete (h : AddrWitness t u) : ∃ n, witB ht hu n = true := by
  obtain ⟨A, t', u', a, b, h₁, h₂, e₁, e₂, hs⟩ := h
  refine ⟨max (max (leafCount t') (leafCount u')) (max A.length (maxIdx A)), ?_⟩
  simp only [witB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨t', mem_smallTerms (ht.of_steps h₁) ?_, h₁, u', mem_smallTerms (hu.of_steps h₂) ?_, h₂, A,
    mem_toks ?_ fun k hk => Nat.le_trans (le_maxIdx hk) ?_, ?_⟩
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  · simp only [e₁, e₂]
    exact sepB_iff.mpr hs

end Search

-- ## Unbounded search

/-- one step up while `p` has failed at every point so far. -/
def Below (p : Nat → Bool) (m k : Nat) : Prop := m = k + 1 ∧ ∀ j, j ≤ k → p j = false

theorem below_wf {p : Nat → Bool} (h : ∃ n, p n = true) : WellFounded (Below p) := by
  obtain ⟨n, hn⟩ := h
  have key : ∀ d k, n - k = d → Acc (Below p) k := by
    intro d
    induction d with
    | zero =>
      intro k hd
      exact ⟨_, fun _ ⟨_, hf⟩ => absurd hn (by rw [hf n (Nat.le_of_sub_eq_zero hd)]; exact Bool.false_ne_true)⟩
    | succ d ih =>
      intro k hd
      exact ⟨_, fun y ⟨hy, _⟩ => hy ▸ ih (k + 1) (by omega)⟩
  exact ⟨fun k => key _ k rfl⟩

/-- **Unbounded search** (no `Nat.find` in core): the first `n` with `p n`, given that one exists. -/
def findNat (p : Nat → Bool) (h : ∃ n, p n = true) : {n // p n = true} :=
  (below_wf h).fix (C := fun k => (∀ j, j < k → p j = false) → {n // p n = true})
    (fun k ih hlow =>
      if hk : p k = true then ⟨k, hk⟩
      else
        have hle : ∀ j, j ≤ k → p j = false := fun j hj => by
          rcases Nat.lt_or_eq_of_le hj with hj | rfl
          · exact hlow j hj
          · exact Bool.eq_false_iff.mpr hk
        ih (k + 1) ⟨rfl, hle⟩ fun j hj => hle j (Nat.le_of_lt_succ hj))
    0 (fun j hj => absurd hj (Nat.not_lt_zero j))

-- ## `decidable_of_AC`

/-- **`decidable_of_AC`** [kernel] (R53 §4.4): under AC (disjunctive form), joinability (= convertibility) of pure
S-terms is decidable: search for the least bound `n` at which a common reduct or an address witness appears. -/
def decidable_of_AC (hac : ACd) {t u : Term} (ht : KFree t) (hu : KFree u) : Decidable (Joinable t u) :=
  match findNat (fun n => joinB ht hu n || witB ht hu n) (by
      rcases hac t u ht hu with hj | hw
      · obtain ⟨n, hn⟩ := joinB_complete ht hu hj
        exact ⟨n, by simp [hn]⟩
      · obtain ⟨n, hn⟩ := witB_complete ht hu hw
        exact ⟨n, by simp [hn]⟩) with
  | ⟨n, hn⟩ =>
    if hj : joinB ht hu n = true then isTrue (joinB_sound ht hu hj)
    else isFalse (AddrWitness.not_joinable ht hu (witB_sound ht hu (by simpa [hj] using hn)))

/-- the propositional form. -/
theorem joinable_or_not_of_AC (hac : ACd) {t u : Term} (ht : KFree t) (hu : KFree u) :
    Joinable t u ∨ ¬ Joinable t u :=
  match decidable_of_AC hac ht hu with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h

end AddressAC
