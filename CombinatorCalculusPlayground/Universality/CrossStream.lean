import CombinatorCalculusPlayground.Universality.EngineStream
/-!
# Stage 467: cross-stream tail equivalence (R31)

Two item streams `S`, `S'` (different engines allowed), both reading their item words (`Reads`).
If `E k · as ~ E' k' · as'`, then with the integer shift
  `c = (A' k' − |as'|) − (A k − |as|)`      (the difference of the two phases `A − items`)
every item `g ≥ A k` with `g + c ≥ A' k'` satisfies `item g ~ item' (g + c)` (`cross_tail`). Hence for any
joinability invariant `κ` the κ-words are tail-equal under that shift (`kind_tailEq`), engine spines of streams whose
κ-words admit no such shift are never convertible (`not_joinable_of_no_shift`), and terms reducing into the streams
inherit the constraint (`terms_tailEq`). Counted from the OUTERMOST argument the shift is always 0 (`outer_pair`):
for head-divergent heads `H`, `H'`, `H · xs ~ H' · ys` makes the `i`-th arguments from the outside joinable — the
peel lemma read from the outside, which is what makes a kind-word comparison of two given terms shift-free.
Source: `docs/rta97-r31-recon-2026-12-08.md`.
-/
open Term

namespace CrossStream
open EngineStream ItemStream

variable (S S' : ItemStream)

/-- **The cross-stream pairing (Nat form).** Item `A k + x` of `S` is joinable with item
`A' k' + (|as| + x − |as'|)` of `S'` whenever position `|as| + x` (counted from the outside) is past
both argument lists. -/
theorem cross_pair (hR : S.Reads) (hR' : S'.Reads) {k k' : Nat} {as as' : List Term}
    (h : Joinable (apps (S.E k) as) (apps (S'.E k') as')) (x : Nat)
    (hx : as'.length ≤ as.length + x) :
    Joinable (S.item (S.A k + x)) (S'.item (S'.A k' + (as.length + x - as'.length))) := by
  -- left: run `x + 1` rounds; right: run `Ll` rounds, `Ll` = the left's full argument count
  have h1 := S.flat_length k (x + 1)
  have h1' := S.A_ge k (x + 1)
  have hL := Joinable.of_steps ((S.chain k (x + 1)).congApps as).steps
  rw [← apps_append] at hL
  generalize hLl : (S.flat k (x + 1)).length + as.length = Ll
  have h2 := S'.flat_length k' Ll
  have h2' := S'.A_ge k' Ll
  have hRr := Joinable.of_steps ((S'.chain k' Ll).congApps as').steps
  rw [← apps_append] at hRr
  have hJ := (hL.symm.trans h).trans hRr
  have ea := S.flat_rev hR k (x + 1) x (by omega)
  have eF := S'.flat_rev hR' k' Ll (as.length + x - as'.length) (by omega)
  generalize S.flat k (x + 1) = L at hJ h1 ea hLl
  generalize S'.flat k' Ll = F at hJ h2 eF
  have eA : (L ++ as).reverse[as.length + x]? = some (S.item (S.A k + x)) := by
    rw [List.reverse_append, List.getElem?_append_right (by simp)]
    simpa using ea
  have hFA : (F ++ as').length = F.length + as'.length := List.length_append
  have hLA : (L ++ as).length = L.length + as.length := List.length_append
  have eB0 : (F ++ as').reverse[as.length + x]? =
      some (S'.item (S'.A k' + (as.length + x - as'.length))) := by
    rw [List.reverse_append, List.getElem?_append_right (by simp; omega)]
    simpa using eF
  generalize L ++ as = LA at hJ eA hLA
  generalize F ++ as' = FA at hJ eB0 hFA
  have hlen : LA.length ≤ FA.length := by omega
  rw [← List.take_append_drop (FA.length - LA.length) FA, apps_append] at hJ
  have hP := joinable_apps_of_noHnf (S.noHnf _) ((S'.noHnf _).apps _)
    (by simp only [List.length_drop]; omega) hJ
  have hrev := JoinList.reverse hP.2
  have eB : (FA.drop (FA.length - LA.length)).reverse[as.length + x]? =
      some (S'.item (S'.A k' + (as.length + x - as'.length))) := by
    rw [List.reverse_drop, List.getElem?_take_of_lt (by omega)]
    exact eB0
  exact JoinList.getElem? hrev eA eB

/-- The integer shift `c = (A' k' − |as'|) − (A k − |as|)`. -/
def shift (k k' : Nat) (as as' : List Term) : Int :=
  ((S'.A k' : Int) - as'.length) - ((S.A k : Int) - as.length)

/-- **Cross-stream tail equivalence (Q1).** For every `g ≥ A k` with `g + c ≥ A' k'`, item `g` of
`S` is joinable with item `g + c` of `S'`. -/
theorem cross_tail (hR : S.Reads) (hR' : S'.Reads) {k k' : Nat} {as as' : List Term}
    (h : Joinable (apps (S.E k) as) (apps (S'.E k') as')) (g : Nat) (hg : S.A k ≤ g)
    (hgc : (S'.A k' : Int) ≤ g + shift S S' k k' as as') :
    Joinable (S.item g) (S'.item ((g : Int) + shift S S' k k' as as').toNat) := by
  unfold shift at hgc ⊢
  have hp := cross_pair S S' hR hR' h (g - S.A k) (by omega)
  have e1 : S.A k + (g - S.A k) = g := by omega
  have e2 : S'.A k' + (as.length + (g - S.A k) - as'.length) =
      ((g : Int) + (((S'.A k' : Int) - as'.length) - ((S.A k : Int) - as.length))).toNat := by omega
  rw [e1, e2] at hp
  exact hp

/-- Tail equality of two kind words up to an integer shift `c`. -/
def TailEqShift {α : Type} (κ : Term → α) (c : Int) : Prop :=
  ∃ g₀ : Nat, ∀ g : Nat, g₀ ≤ g → 0 ≤ (g : Int) + c →
    κ (S.item g) = κ (S'.item ((g : Int) + c).toNat)

/-- **Corollary (κ-words).** For any joinability invariant κ, a conversion forces the κ-words to
be tail-equal under the shift `c`. -/
theorem kind_tailEq {α : Type} (κ : Term → α) (hκ : ∀ t u, Joinable t u → κ t = κ u)
    (hR : S.Reads) (hR' : S'.Reads) {k k' : Nat} {as as' : List Term}
    (h : Joinable (apps (S.E k) as) (apps (S'.E k') as')) :
    TailEqShift S S' κ (shift S S' k k' as as') := by
  refine ⟨S.A k + S'.A k' + as.length + as'.length, fun g hg _ => ?_⟩
  exact hκ _ _ (cross_tail S S' hR hR' h g (by omega) (by unfold shift; omega))

/-- **Corollary (a).** If no integer shift makes the κ-words tail-equal, no engine spine of `S` is
convertible with one of `S'`. -/
theorem not_joinable_of_no_shift {α : Type} (κ : Term → α) (hκ : ∀ t u, Joinable t u → κ t = κ u)
    (hR : S.Reads) (hR' : S'.Reads) (hno : ∀ c : Int, ¬ TailEqShift S S' κ c)
    (k k' : Nat) (as as' : List Term) :
    ¬ Joinable (apps (S.E k) as) (apps (S'.E k') as') :=
  fun h => hno _ (kind_tailEq S S' κ hκ hR hR' h)

/-- **Corollary (b).** Terms that reduce into the two streams: convertibility forces tail-equal
κ-words (some shift). -/
theorem terms_tailEq {α : Type} (κ : Term → α) (hκ : ∀ t u, Joinable t u → κ t = κ u)
    (hR : S.Reads) (hR' : S'.Reads) {t u : Term} {k k' : Nat} {as as' : List Term}
    (ht : t ⟶* apps (S.E k) as) (hu : u ⟶* apps (S'.E k') as') (h : Joinable t u) :
    ∃ c : Int, TailEqShift S S' κ c :=
  ⟨_, kind_tailEq S S' κ hκ hR hR'
    (((Joinable.of_steps ht).symm.trans h).trans (Joinable.of_steps hu))⟩

/-- **Term coordinates (the census's test).** Two head-divergent spine prefixes: convertibility pairs
the argument lists position by position FROM THE OUTSIDE, with shift 0. With `i` counted from the
outermost argument, every common position carries joinable items, hence equal values of any
joinability invariant κ. -/
theorem outer_pair {H H' : Term} (hH : NoHnf H) (hH' : NoHnf H') {xs ys : List Term}
    (h : Joinable (apps H xs) (apps H' ys)) {i : Nat} {a b : Term}
    (ha : xs.reverse[i]? = some a) (hb : ys.reverse[i]? = some b) : Joinable a b := by
  have hia : i < xs.length := by
    have := (List.getElem?_eq_some_iff.mp ha).1; simpa using this
  have hib : i < ys.length := by
    have := (List.getElem?_eq_some_iff.mp hb).1; simpa using this
  rcases Nat.le_total xs.length ys.length with hle | hle
  · rw [← List.take_append_drop (ys.length - xs.length) ys, apps_append] at h
    have hP := joinable_apps_of_noHnf hH (hH'.apps _) (by simp only [List.length_drop]; omega) h
    have hr := JoinList.reverse hP.2
    have hb' : (ys.drop (ys.length - xs.length)).reverse[i]? = some b := by
      rw [List.reverse_drop, List.getElem?_take_of_lt (by omega)]; exact hb
    exact JoinList.getElem? hr ha hb'
  · rw [← List.take_append_drop (xs.length - ys.length) xs, apps_append] at h
    have hP := joinable_apps_of_noHnf hH' (hH.apps _) (by simp only [List.length_drop]; omega) h.symm
    have hr := JoinList.reverse hP.2
    have ha' : (xs.drop (xs.length - ys.length)).reverse[i]? = some a := by
      rw [List.reverse_drop, List.getElem?_take_of_lt (by omega)]; exact ha
    exact (JoinList.getElem? hr hb ha').symm

/-- Sanity: on one stream, the cross pairing gives the shift `0` exactly under the phase law. -/
example (k k' : Nat) (as as' : List Term) (hph : as.length + S.A k' = as'.length + S.A k) :
    shift S S k k' as as' = 0 := by unfold shift; omega

end CrossStream
