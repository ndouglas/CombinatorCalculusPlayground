import CombinatorCalculusPlayground.Universality.CrossStream
import CombinatorCalculusPlayground.Universality.HnfAut

/-!
# Stage 469: an exact separation schema from the BEKW automaton and the outside pairing

R31 (notes §60) separated two head-divergent terms by comparing the KINDS of their permanent items position by
position from the outside (`CrossStream.outer_pair`: shift 0). Its verdicts rested on in-window observations: that the
spine prefix above a position is head-divergent, and (depth 2) that an item with no hnf found is head-divergent.
Stage 468's automaton turns both into finite, computed facts: a K-free prefix in state 34 is head-divergent
(`HnfAut.noHnf_of_st`), and the state of an item is a conversion invariant (`HnfAut.st_conv`). So:

* `not_joinable_of_outer` — the general schema: `t ⟶* H·xs`, `u ⟶* H'·ys`, `st H = st H' = 34`, and the `i`-th
  arguments from the outside are NOT joinable ⇒ `¬ t ~ u`. No window, no permanence assumption.
* `not_joinable_of_outer_st` — the item states differ (the census's main test).
* `not_joinable_of_outer_st₂` — depth 2, block A: both items reduce to spines with heads in state 34 and their `j`-th
  outside arguments differ in state.
* `not_joinable_hnf_args_st`, `not_joinable_of_outer_hnf_args` — depth 2, block B: both items reduce to `S`-hnfs of
  one arity whose `j`-th arguments differ in state (`joinable_hnf_args`).
* `not_joinable_of_outer_arity` — both items reduce to `S`-hnfs of different arity (`not_joinable_hnf_arity`).
* `not_joinable_of_outer_nf` — both items reduce to distinct normal forms (`joinable_iff_nf_eq`).
* Any depth: `not_joinable_of_outer_st34` (through two spines with prefixes in state 34) and `not_joinable_hnf_args`
  (through two `S`-hnfs of one arity) take an arbitrary obstruction for the paired items, so they nest; the census's
  `deep` witnesses are such nests of length ≤ 4 ending in a state difference.

Every hypothesis is a reduction (replayed by the census, `decide`-able via `headStepsN` for a kernel instance), a
state computation, or a list lookup. A worked instance on two terms of the 4,092 closes the file.
-/

open Term

namespace HnfSep
open HnfAut

/-- the arguments of a K-free spine are K-free. -/
theorem KFree.apps_arg {H : Term} {xs : List Term} (h : KFree (apps H xs)) {a : Term} (ha : a ∈ xs) :
    KFree a := by
  induction xs generalizing H with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have := KFree.apps_head (as := xs) h
      cases this with | app _ h₂ => exact h₂
    · exact ih h ha

theorem KFree.apps_rev {H : Term} {xs : List Term} (h : KFree (apps H xs)) {i : Nat} {a : Term}
    (ha : xs.reverse[i]? = some a) : KFree a :=
  KFree.apps_arg h (List.mem_reverse.mp (List.mem_of_getElem? ha))

/-- **The general schema** [kernel]: two terms reducing to head-divergent spine prefixes with non-joinable `i`-th
arguments from the outside are not joinable. -/
theorem not_joinable_of_outer {t u H H' a b : Term} {xs ys : List Term} {i : Nat}
    (ht : t ⟶* apps H xs) (hu : u ⟶* apps H' ys) (hH : NoHnf H) (hH' : NoHnf H')
    (ha : xs.reverse[i]? = some a) (hb : ys.reverse[i]? = some b) (hab : ¬ Joinable a b) :
    ¬ Joinable t u := fun h =>
  hab (CrossStream.outer_pair hH hH'
    (((Joinable.of_steps ht).symm.trans h).trans (Joinable.of_steps hu)) ha hb)

/-- **The exact state schema** [kernel]: K-free `t ⟶* H·xs`, `u ⟶* H'·ys` with both prefixes in state 34 (∞) and
the `i`-th arguments from the outside in different states ⇒ `¬ t ~ u`. -/
theorem not_joinable_of_outer_st {t u H H' a b : Term} {xs ys : List Term} {i : Nat}
    (hkt : KFree t) (hku : KFree u) (ht : t ⟶* apps H xs) (hu : u ⟶* apps H' ys)
    (hH : st H = 34) (hH' : st H' = 34) (ha : xs.reverse[i]? = some a) (hb : ys.reverse[i]? = some b)
    (hne : st a ≠ st b) : ¬ Joinable t u :=
  have k₁ := KFree.of_steps hkt ht
  have k₂ := KFree.of_steps hku hu
  not_joinable_of_outer ht hu (noHnf_of_st (KFree.apps_head k₁) hH) (noHnf_of_st (KFree.apps_head k₂) hH') ha hb
    (not_joinable_of_st_ne (KFree.apps_rev k₁ ha) (KFree.apps_rev k₂ hb) hne)

/-- The schema with an arbitrary item obstruction, for K-free terms with prefixes in state 34; the item lemmas below
plug into `hab`. -/
theorem not_joinable_of_outer_st34 {t u H H' a b : Term} {xs ys : List Term} {i : Nat}
    (hkt : KFree t) (hku : KFree u) (ht : t ⟶* apps H xs) (hu : u ⟶* apps H' ys)
    (hH : st H = 34) (hH' : st H' = 34) (ha : xs.reverse[i]? = some a) (hb : ys.reverse[i]? = some b)
    (hab : KFree a → KFree b → ¬ Joinable a b) : ¬ Joinable t u :=
  have k₁ := KFree.of_steps hkt ht
  have k₂ := KFree.of_steps hku hu
  not_joinable_of_outer ht hu (noHnf_of_st (KFree.apps_head k₁) hH) (noHnf_of_st (KFree.apps_head k₂) hH') ha hb
    (hab (KFree.apps_rev k₁ ha) (KFree.apps_rev k₂ hb))

/-- **Depth 2, block A** [kernel]: the `i`-th outside items themselves reduce to spines with heads in state 34, and
their `j`-th outside arguments differ in state. -/
theorem not_joinable_of_outer_st₂ {t u H H' a b G G' c e : Term} {xs ys as bs : List Term} {i j : Nat}
    (hkt : KFree t) (hku : KFree u) (ht : t ⟶* apps H xs) (hu : u ⟶* apps H' ys)
    (hH : st H = 34) (hH' : st H' = 34) (ha : xs.reverse[i]? = some a) (hb : ys.reverse[i]? = some b)
    (ha₂ : a ⟶* apps G as) (hb₂ : b ⟶* apps G' bs) (hG : st G = 34) (hG' : st G' = 34)
    (hc : as.reverse[j]? = some c) (he : bs.reverse[j]? = some e) (hne : st c ≠ st e) : ¬ Joinable t u :=
  not_joinable_of_outer_st34 hkt hku ht hu hH hH' ha hb fun k₁ k₂ =>
    not_joinable_of_outer_st k₁ k₂ ha₂ hb₂ hG hG' hc he hne

/-- `S`-hnfs of one arity whose `j`-th arguments are not joinable are not joinable (the recursion step through an
hnf; `hce` may use the K-freeness of the arguments). -/
theorem not_joinable_hnf_args {a b c e : Term} {as bs : List Term} {j : Nat}
    (hka : KFree a) (hkb : KFree b) (ha : a ⟶* apps S as) (hb : b ⟶* apps S bs)
    (hl : as.length ≤ 2) (hlen : as.length = bs.length)
    (hc : as[j]? = some c) (he : bs[j]? = some e) (hce : KFree c → KFree e → ¬ Joinable c e) :
    ¬ Joinable a b := fun h => by
  have k₁ := KFree.of_steps hka ha
  have k₂ := KFree.of_steps hkb hb
  have hj := joinable_hnf_args hl hlen (((Joinable.of_steps ha).symm.trans h).trans (Joinable.of_steps hb))
  exact hce (KFree.apps_arg k₁ (List.mem_of_getElem? hc)) (KFree.apps_arg k₂ (List.mem_of_getElem? he))
    (JoinList.getElem? hj hc he)

/-- `S`-hnfs of one arity whose `j`-th arguments differ in state are not joinable. -/
theorem not_joinable_hnf_args_st {a b c e : Term} {as bs : List Term} {j : Nat}
    (hka : KFree a) (hkb : KFree b) (ha : a ⟶* apps S as) (hb : b ⟶* apps S bs)
    (hl : as.length ≤ 2) (hlen : as.length = bs.length)
    (hc : as[j]? = some c) (he : bs[j]? = some e) (hne : st c ≠ st e) : ¬ Joinable a b :=
  not_joinable_hnf_args hka hkb ha hb hl hlen hc he fun k₁ k₂ => not_joinable_of_st_ne k₁ k₂ hne

/-- **Depth 2, block B** [kernel]: the `i`-th outside items reduce to `S`-hnfs of one arity whose `j`-th arguments
differ in state. -/
theorem not_joinable_of_outer_hnf_args {t u H H' a b c e : Term} {xs ys as bs : List Term} {i j : Nat}
    (hkt : KFree t) (hku : KFree u) (ht : t ⟶* apps H xs) (hu : u ⟶* apps H' ys)
    (hH : st H = 34) (hH' : st H' = 34) (ha : xs.reverse[i]? = some a) (hb : ys.reverse[i]? = some b)
    (ha₂ : a ⟶* apps S as) (hb₂ : b ⟶* apps S bs) (hl : as.length ≤ 2) (hlen : as.length = bs.length)
    (hc : as[j]? = some c) (he : bs[j]? = some e) (hne : st c ≠ st e) : ¬ Joinable t u :=
  not_joinable_of_outer_st34 hkt hku ht hu hH hH' ha hb fun k₁ k₂ =>
    not_joinable_hnf_args_st k₁ k₂ ha₂ hb₂ hl hlen hc he hne

/-- **Depth 1, arity** [kernel]: the `i`-th outside items reduce to `S`-hnfs of different arity. -/
theorem not_joinable_of_outer_arity {t u H H' a b : Term} {xs ys as bs : List Term} {i : Nat}
    (hkt : KFree t) (hku : KFree u) (ht : t ⟶* apps H xs) (hu : u ⟶* apps H' ys)
    (hH : st H = 34) (hH' : st H' = 34) (ha : xs.reverse[i]? = some a) (hb : ys.reverse[i]? = some b)
    (ha₂ : a ⟶* apps S as) (hb₂ : b ⟶* apps S bs) (hl : as.length ≤ 2) (hl' : bs.length ≤ 2)
    (hne : as.length ≠ bs.length) : ¬ Joinable t u :=
  not_joinable_of_outer_st34 hkt hku ht hu hH hH' ha hb fun _ _ h =>
    not_joinable_hnf_arity hl hl' hne (((Joinable.of_steps ha₂).symm.trans h).trans (Joinable.of_steps hb₂))

/-- **Depth 1, normal forms** [kernel]: the `i`-th outside items reduce to distinct normal forms. -/
theorem not_joinable_of_outer_nf {t u H H' a b na nb : Term} {xs ys : List Term} {i : Nat}
    (hkt : KFree t) (hku : KFree u) (ht : t ⟶* apps H xs) (hu : u ⟶* apps H' ys)
    (hH : st H = 34) (hH' : st H' = 34) (ha : xs.reverse[i]? = some a) (hb : ys.reverse[i]? = some b)
    (ha₂ : a ⟶* na) (hna : NormalForm na) (hb₂ : b ⟶* nb) (hnb : NormalForm nb) (hne : na ≠ nb) :
    ¬ Joinable t u :=
  not_joinable_of_outer_st34 hkt hku ht hu hH hH' ha hb fun _ _ h =>
    hne ((joinable_iff_nf_eq ha₂ hna hb₂ hnb).mp h)

/-! ## A worked instance (generated by `probes/stage469_kindcensus.py`, `lean_instance`) -/

/-- **Kernel instance**: `S (S S) S (S S S) S S` and `S (S S) (S (S S) S) (S S S) S`
are not joinable (R31 left this pair undecided).
Outside item 0 is in state 0 on the left (after 0 head steps) and 34 on the right (after 3); both prefixes
are in state 34. -/
theorem inst_115_2628 :
    ¬ Joinable (.app (.app (.app (.app (.app S (.app S S)) S) (.app (.app S S) S)) S) S)
      (.app (.app (.app (.app S (.app S S)) (.app (.app S (.app S S)) S)) (.app (.app S S) S)) S) :=
  not_joinable_of_outer_st (H := (.app (.app (.app (.app S (.app S S)) S) (.app (.app S S) S)) S))
    (H' := (.app (.app (.app (.app S (.app S S)) S) (.app (.app S S) S)) S))
    (xs := [S])
    (ys := [(.app (.app (.app (.app S S) S) (.app (.app (.app S (.app S S)) S) (.app (.app S S) S))) S)]) (i := 0)
    (a := S) (b := (.app (.app (.app (.app S S) S) (.app (.app (.app S (.app S S)) S) (.app (.app S S) S))) S))
    (by decide) (by decide) (headStepsN_sound (n := 0) (by decide)).steps
    (headStepsN_sound (n := 3) (by decide)).steps (by decide) (by decide) (by decide) (by decide) (by decide)

end HnfSep
