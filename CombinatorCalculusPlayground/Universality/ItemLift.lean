import CombinatorCalculusPlayground.Universality.TreeAut
import CombinatorCalculusPlayground.Universality.HnfSep

/-!
# Stage 481: item lifting — a generic lemma over `TreeAut`, and kernel instances for the two R40 survivors

R41 (Stage 480, notes §73) separated every R33 signature conflict by *item lifting*: the BEKW table plus a few fresh
states per level of the conflict path, states that never occur in an S-redex configuration. Its two R40 survivors got
43- and 45-state certificates, checked in Python only. This file makes both the construction and the two instances
kernel facts.

**Generic lemma (§§1–5).** `ext A n f₁ f₂ B₁ B₂` adds two fresh states to a certificate `A` with states `< n`: an
application of an `f₁`-term to a `B₁`-term may be in `n`, of an `f₂`-term to a `B₂`-term in `n + 1`; the fresh
states have no rows, and `reach` gains every pair with a fresh component except the two cross pairs. Then
* `ext_closedS`: `closedS` is kept if no two transitions from `sv` end in `f₁` or `f₂` (an S-configuration can use a
  fresh transition only last, from `f₁`/`f₂`);
* `ext_reachClosed`: `reachClosed` is kept unless both `(f₁, f₂)` and some `B₁ × B₂` pair are common-term pairs;
* `ext_sep`: the cross pairs `(n, n + 1)`, `(n + 1, n)` are not in `reach`.
An **item level** for item `j` (`level`) is `zStep` — `(z, q_i) → fresh_i`, z the "no hnf" state — followed by `j`
`aStep`s — `(fresh_i, x) → fresh'_i` for every state `x`; a path (`liftIn`, innermost level first) is a sequence of
levels. The invariant `Good` (checked, well-formed `WF`, the two-step condition `Hnf2` — `sv` and the states one and two
transitions from it are `≠ z` and `< m` — and separated targets) is kept by every step (`Good.zStep`, `Good.aStep`,
`Good.level`, `Good.liftIn`), so **`not_joinable_of_liftIn`**: for ANY `Good` base and ANY path, terms accepted at
the lifted targets are not joinable. The side conditions are Boolean (`wfB`, `hnf2B`, sound by `wfB_sound`,
`hnf2B_sound`). Nothing about BEKW or about item exposure is used in the soundness argument; they matter only for
completeness (that the reducts have runs at the targets).

**BEKW base (§6).** `bekwAut` is `HnfAut.d` as a deterministic `Aut` (diagonal reach); its `closedS` is exactly
`HnfAut.model`, its side conditions hold by `decide` (`bekw_wf`, `bekw_hnf2` = (C1)), so `bekw_good` and
**`not_joinable_of_bekw_lift`**: lifting BEKW from two distinct states along any item path gives a certificate.

**Only item (A) levels are generic.** An hnf-argument (B) level of R41 §1.1 is `ext` with `f₁ = f₂ = sv`
(arity 1 / argument 0) or needs one shared fresh state `G` (argument 1). The first is covered by the `ext` lemmas
instance by instance (the two-step side condition is decidable), but `Hnf2` is not preserved by it, so B levels are
not part of `liftIn`; the second is not an `ext` at all. Neither survivor needs a B level.

**The two survivors (§§7–9).** The generated block holds Stage 480's own certificates (`aut1`: 43 states, 1,233
transitions, 83 reach pairs; `aut2`: 45 / 1,323 / 133), the exposures as redex paths, and the check, split into
`decide +kernel` chunks (`closedSOn`, `reachOn2`, glued by `segAll_trans`; one monolithic `decide +kernel` of
`aut2.check` peaks at 6.9 GB RSS, the chunks keep the file under 1.7 GB). `survivor₁_not_joinable`,
`survivor₂_not_joinable` replay the exposures (`replay_sound`), run the certificate on the reducts and use
`TreeAut.not_joinable_of_cert` plus confluence (`not_joinable_of_reducts`). `survivor₁_not_joinable_lift`,
`survivor₂_not_joinable_lift` prove the same two statements through `not_joinable_of_bekw_lift` (the generic lifts
`lift₁`, `lift₂` have the same 43 / 45 states; their rows differ from Stage 480's — `aStep` labels range over the
states existing at that level, Stage 480's over all final states — and their `reach` is the generous closed set of
`ext`, not the least one): no closure check is computed at all, only the two runs.

Not claimed: anything about signature-equal or Q10-partial pairs (the open part of C33′, R41 §4).
-/

open Term

set_option Elab.async false

namespace ItemLift
open TreeAut

/-! ## 1. Prop views of the two Boolean checks -/

theorem closedS_of {A : Aut}
    (h : ∀ {qx p₂ qy p₁ qz q : Nat}, (qx, p₂) ∈ A.row A.sv → (qy, p₁) ∈ A.row p₂ → (qz, q) ∈ A.row p₁ →
      ∃ a b, (qz, a) ∈ A.row qx ∧ (qz, b) ∈ A.row qy ∧ (b, q) ∈ A.row a) :
    A.closedS = true := by
  unfold Aut.closedS
  refine List.all_eq_true.2 fun ⟨qx, p₂⟩ h1 => List.all_eq_true.2 fun ⟨qy, p₁⟩ h2 =>
    List.all_eq_true.2 fun ⟨qz, q⟩ h3 => ?_
  obtain ⟨a, b, ha, hb, hab⟩ := h h1 h2 h3
  exact List.any_eq_true.2 ⟨a, mem_lookupR.2 ha, List.any_eq_true.2 ⟨b, mem_lookupR.2 hb, memP_iff.2 hab⟩⟩

theorem closedS_spec {A : Aut} (hc : A.closedS = true) {qx p₂ qy p₁ qz q : Nat}
    (h1 : (qx, p₂) ∈ A.row A.sv) (h2 : (qy, p₁) ∈ A.row p₂) (h3 : (qz, q) ∈ A.row p₁) :
    ∃ a b, (qz, a) ∈ A.row qx ∧ (qz, b) ∈ A.row qy ∧ (b, q) ∈ A.row a := by
  have c1 := List.all_eq_true.1 hc _ h1
  have c2 := List.all_eq_true.1 c1 _ h2
  have c3 := List.all_eq_true.1 c2 _ h3
  obtain ⟨a, ha, c4⟩ := List.any_eq_true.1 c3
  obtain ⟨b, hb, c5⟩ := List.any_eq_true.1 c4
  exact ⟨a, b, mem_lookupR.1 ha, mem_lookupR.1 hb, memP_iff.1 c5⟩

theorem reachClosed_of {A : Aut} (h0 : (A.sv, A.sv) ∈ A.reach)
    (h : ∀ {a a' b b' r r' : Nat}, (a, a') ∈ A.reach → (b, b') ∈ A.reach → (b, r) ∈ A.row a →
      (b', r') ∈ A.row a' → (r, r') ∈ A.reach) : A.reachClosed = true := by
  unfold Aut.reachClosed
  rw [memP_iff.2 h0, Bool.true_and]
  refine List.all_eq_true.2 fun ⟨a, a'⟩ ha => List.all_eq_true.2 fun ⟨b, r⟩ hm =>
    List.all_eq_true.2 fun ⟨b', r'⟩ hm' => ?_
  cases hb : memP b b' A.reach with
  | false => simp [hb]
  | true => simp [memP_iff.2 (h ha (memP_iff.1 hb) hm hm')]

theorem check_of {A : Aut} (h₁ : A.closedS = true) (h₂ : A.reachClosed = true) : A.check = true := by
  simp [Aut.check, h₁, h₂]

theorem check_closedS {A : Aut} (h : A.check = true) : A.closedS = true := by
  simp only [Aut.check, Bool.and_eq_true] at h; exact h.1

theorem check_reachClosed {A : Aut} (h : A.check = true) : A.reachClosed = true := by
  simp only [Aut.check, Bool.and_eq_true] at h; exact h.2

/-! ## 2. Well-formedness: all states below `n` -/

/-- every state of `A` (leaf, transition labels and outputs, reach pairs) is `< n`, and rows from `n` on are empty. -/
structure WF (A : Aut) (n : Nat) : Prop where
  sv_lt : A.sv < n
  row_nil : ∀ {a : Nat}, n ≤ a → A.row a = []
  row_lt : ∀ {a b r : Nat}, (b, r) ∈ A.row a → b < n ∧ r < n
  reach_lt : ∀ {x y : Nat}, (x, y) ∈ A.reach → x < n ∧ y < n

theorem WF.src_lt {A : Aut} {n a b r : Nat} (hw : WF A n) (h : (b, r) ∈ A.row a) : a < n := by
  refine Nat.lt_of_not_le fun hc => ?_
  rw [hw.row_nil hc] at h
  simp at h

/-- `p < n` componentwise. -/
def pairLt (n : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 n && Nat.blt p.2 n

/-- `WF` as a Boolean. -/
def wfB (A : Aut) (n : Nat) : Bool :=
  Nat.blt A.sv n && Nat.ble A.trans.length n && A.trans.all (fun row => row.all (pairLt n)) &&
    A.reach.all (pairLt n)

theorem pairLt_spec {n x y : Nat} (h : pairLt n (x, y) = true) : x < n ∧ y < n := by
  simp only [pairLt, Bool.and_eq_true, Nat.blt_eq] at h; exact h

theorem wfB_sound {A : Aut} {n : Nat} (h : wfB A n = true) : WF A n := by
  simp only [wfB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hl : A.trans.length ≤ n := Nat.le_of_ble_eq_true h2
  refine ⟨by simpa using h1, fun ha => ?_, fun {a b r} hm => ?_, fun hm => pairLt_spec (h4 _ hm)⟩
  · unfold Aut.row
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  · unfold Aut.row at hm
    rw [List.getD_eq_getElem?_getD] at hm
    cases hrow : A.trans[a]? with
    | none => rw [hrow] at hm; simp at hm
    | some row =>
      rw [hrow] at hm
      exact pairLt_spec (h3 row (List.mem_of_getElem? hrow) _ hm)

/-! ## 3. The two-step condition: `sv` never reaches `z` (or a state `≥ m`) in one or two transitions -/

/-- `sv`, and the states reached from `sv` by one or two transitions, are `≠ z` and `< m`. This is what keeps the fresh
rows out of every S-configuration (an S-redex `S x y z` is a run through `sv` and two transitions). For BEKW
(`z = 34`, `m = 35`) it is (C1) of `HnfAut`: `S`, `S x`, `S x y` are never in state 34. -/
structure Hnf2 (A : Aut) (z m : Nat) : Prop where
  sv_ne : A.sv ≠ z
  sv_lt : A.sv < m
  one : ∀ {x p₂ : Nat}, (x, p₂) ∈ A.row A.sv → p₂ ≠ z ∧ p₂ < m
  two : ∀ {x p₂ y p₁ : Nat}, (x, p₂) ∈ A.row A.sv → (y, p₁) ∈ A.row p₂ → p₁ ≠ z ∧ p₁ < m

/-- `q ≠ z ∧ q < m` as a Boolean. -/
def okB (z m q : Nat) : Bool := !Nat.beq q z && Nat.blt q m

theorem okB_spec {z m q : Nat} (h : okB z m q = true) : q ≠ z ∧ q < m := by
  simp only [okB, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
  refine ⟨fun e => ?_, h.2⟩
  rw [e, Nat.beq_refl] at h
  exact absurd h.1 (by decide)

/-- `Hnf2` as a Boolean. -/
def hnf2B (A : Aut) (z m : Nat) : Bool :=
  okB z m A.sv && (A.row A.sv).all fun p => okB z m p.2 && (A.row p.2).all fun p' => okB z m p'.2

theorem hnf2B_sound {A : Aut} {z m : Nat} (h : hnf2B A z m = true) : Hnf2 A z m := by
  simp only [hnf2B, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h0, h1⟩ := h
  exact ⟨(okB_spec h0).1, (okB_spec h0).2, fun hm => okB_spec (h1 _ hm).1,
    fun hm hm' => okB_spec ((h1 _ hm).2 _ hm')⟩

/-! ## 4. The primitive lift `ext`: two fresh states, separated by construction -/

/-- the row of `a` after the lift: `A.row a`, plus `(b, n)` for `b ∈ B₁` if `a = f₁`, plus `(b, n + 1)` for `b ∈ B₂`
if `a = f₂`. -/
def extRow (A : Aut) (n f₁ f₂ : Nat) (B₁ B₂ : List Nat) (a : Nat) : List (Nat × Nat) :=
  A.row a ++ ((if a = f₁ then B₁.map fun b => (b, n) else []) ++ (if a = f₂ then B₂.map fun b => (b, n + 1) else []))

/-- the pairs involving a fresh state `n` or `n + 1`, except the two cross pairs `(n, n + 1)`, `(n + 1, n)`. -/
def freshPairs (n : Nat) : List (Nat × Nat) :=
  (n, n) :: (n + 1, n + 1) :: (List.range n).flatMap fun x => [(x, n), (n, x), (x, n + 1), (n + 1, x)]

/-- **The primitive lift.** Base `A` with states `< n`; fresh states `n` (`= f₁ · B₁`) and `n + 1` (`= f₂ · B₂`):
an application of an `f₁`-term to a `B₁`-term may be in `n`, of an `f₂`-term to a `B₂`-term in `n + 1`. Fresh
states have no outgoing transitions. `reach` is `A.reach` plus every pair with a fresh component except the cross
pairs — a deliberately generous closed set (minimality is never used). -/
def ext (A : Aut) (n f₁ f₂ : Nat) (B₁ B₂ : List Nat) : Aut where
  sv := A.sv
  trans := (List.range n).map (extRow A n f₁ f₂ B₁ B₂)
  reach := A.reach ++ freshPairs n

theorem mem_freshPairs {n x y : Nat} :
    (x, y) ∈ freshPairs n ↔ (x = n ∧ y = n) ∨ (x = n + 1 ∧ y = n + 1) ∨ (x < n ∧ (y = n ∨ y = n + 1)) ∨
      (y < n ∧ (x = n ∨ x = n + 1)) := by
  simp only [freshPairs, List.mem_cons, Prod.mk.injEq, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false]
  constructor
  · rintro (h | h | ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨ha, .inl rfl⟩))
    · exact .inr (.inr (.inr ⟨ha, .inl rfl⟩))
    · exact .inr (.inr (.inl ⟨ha, .inr rfl⟩))
    · exact .inr (.inr (.inr ⟨ha, .inr rfl⟩))
  · rintro (h | h | ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨x, h1, .inl ⟨rfl, h2⟩⟩)
    · exact .inr (.inr ⟨x, h1, .inr (.inr (.inl ⟨rfl, h2⟩))⟩)
    · exact .inr (.inr ⟨y, h1, .inr (.inl ⟨h2, rfl⟩)⟩)
    · exact .inr (.inr ⟨y, h1, .inr (.inr (.inr ⟨h2, rfl⟩))⟩)

section ext
variable {A : Aut} {n f₁ f₂ : Nat} {B₁ B₂ : List Nat}

theorem ext_row (a : Nat) :
    (ext A n f₁ f₂ B₁ B₂).row a = if a < n then extRow A n f₁ f₂ B₁ B₂ a else [] := by
  unfold Aut.row ext
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : a < n <;> simp [h]

theorem ext_row_nil {a : Nat} (ha : n ≤ a) : (ext A n f₁ f₂ B₁ B₂).row a = [] := by
  rw [ext_row, if_neg (by omega)]

theorem mem_ite_map {c : Prop} [Decidable c] {B : List Nat} {k b r : Nat} :
    (b, r) ∈ (if c then B.map fun x => (x, k) else []) ↔ c ∧ b ∈ B ∧ r = k := by
  by_cases h : c
  · simp only [h, if_true, List.mem_map, Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨hx, rfl⟩
    · rintro ⟨hb, rfl⟩; exact ⟨b, hb, rfl, rfl⟩
  · simp [h]

theorem mem_ext_row (hw : WF A n) (h₁ : f₁ < n) (h₂ : f₂ < n) {a b r : Nat} :
    (b, r) ∈ (ext A n f₁ f₂ B₁ B₂).row a ↔
      (b, r) ∈ A.row a ∨ (a = f₁ ∧ b ∈ B₁ ∧ r = n) ∨ (a = f₂ ∧ b ∈ B₂ ∧ r = n + 1) := by
  rw [ext_row]
  by_cases ha : a < n
  · rw [if_pos ha]
    simp only [extRow, List.mem_append, mem_ite_map]
  · rw [if_neg ha, hw.row_nil (by omega)]
    simp only [List.not_mem_nil, false_or, false_iff, not_or, not_and]
    exact ⟨fun e => by omega, fun e => by omega⟩

theorem ext_row_of_ne (hw : WF A n) {a : Nat} (e₁ : a ≠ f₁) (e₂ : a ≠ f₂) :
    (ext A n f₁ f₂ B₁ B₂).row a = A.row a := by
  rw [ext_row]
  by_cases ha : a < n
  · simp [ha, extRow, e₁, e₂]
  · rw [if_neg ha, hw.row_nil (by omega)]

theorem mem_ext_row_of (hw : WF A n) (h₁ : f₁ < n) (h₂ : f₂ < n) {a b r : Nat} (h : (b, r) ∈ A.row a) :
    (b, r) ∈ (ext A n f₁ f₂ B₁ B₂).row a :=
  (mem_ext_row hw h₁ h₂).2 (.inl h)

theorem mem_ext_reach {x y : Nat} : (x, y) ∈ (ext A n f₁ f₂ B₁ B₂).reach ↔ (x, y) ∈ A.reach ∨ (x, y) ∈ freshPairs n :=
  List.mem_append

theorem ext_reach_base {x y : Nat} (h : (x, y) ∈ (ext A n f₁ f₂ B₁ B₂).reach) (hx : x < n)
    (hy : y < n) : (x, y) ∈ A.reach := by
  rcases mem_ext_reach.1 h with h | h
  · exact h
  · rcases mem_freshPairs.1 h with h | h | h | h <;> omega

/-- the lifted automaton is well-formed below `n + 2`. -/
theorem ext_wf (hw : WF A n) (h₁ : f₁ < n) (h₂ : f₂ < n) (hB₁ : ∀ b ∈ B₁, b < n) (hB₂ : ∀ b ∈ B₂, b < n) :
    WF (ext A n f₁ f₂ B₁ B₂) (n + 2) := by
  refine ⟨Nat.lt_of_lt_of_le hw.sv_lt (by omega), fun ha => ext_row_nil (by omega), fun {a b r} hm => ?_,
    fun {x y} hm => ?_⟩
  · rcases (mem_ext_row hw h₁ h₂).1 hm with h | ⟨_, hb, rfl⟩ | ⟨_, hb, rfl⟩
    · have ⟨h₃, h₄⟩ := hw.row_lt h; exact ⟨by omega, by omega⟩
    · have := hB₁ b hb; exact ⟨by omega, by omega⟩
    · have := hB₂ b hb; exact ⟨by omega, by omega⟩
  · rcases mem_ext_reach.1 hm with h | h
    · have ⟨h₃, h₄⟩ := hw.reach_lt h; exact ⟨by omega, by omega⟩
    · rcases mem_freshPairs.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h₃, rfl | rfl⟩ | ⟨h₃, rfl | rfl⟩ <;>
        exact ⟨by omega, by omega⟩

/-- **`ext` keeps `closedS`** when no S-configuration of `A` can end in `f₁` or `f₂` after two transitions from
`sv` (the fresh states have no rows, so a configuration through a fresh transition can only use it last, from
`f₁`/`f₂`). -/
theorem ext_closedS (hc : A.closedS = true) (hw : WF A n) (h₁ : f₁ < n) (h₂ : f₂ < n)
    (hp : ∀ {x p₂ y p₁ : Nat}, (x, p₂) ∈ A.row A.sv → (y, p₁) ∈ A.row p₂ → p₁ ≠ f₁ ∧ p₁ ≠ f₂) :
    (ext A n f₁ f₂ B₁ B₂).closedS = true := by
  refine closedS_of fun {qx p₂ qy p₁ qz q} m1 m2 m3 => ?_
  have hp₁ : p₁ < n := Nat.lt_of_not_le fun h => by rw [ext_row_nil h] at m3; simp at m3
  have hp₂ : p₂ < n := Nat.lt_of_not_le fun h => by rw [ext_row_nil h] at m2; simp at m2
  have b2 : (qy, p₁) ∈ A.row p₂ := by
    rcases (mem_ext_row hw h₁ h₂).1 m2 with h | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact h
    · omega
    · omega
  have b1 : (qx, p₂) ∈ A.row A.sv := by
    rcases (mem_ext_row hw h₁ h₂).1 m1 with h | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact h
    · omega
    · omega
  have ⟨e₁, e₂⟩ := hp b1 b2
  have b3 : (qz, q) ∈ A.row p₁ := by rw [ext_row_of_ne hw e₁ e₂] at m3; exact m3
  obtain ⟨a, b, ha, hb, hab⟩ := closedS_spec hc b1 b2 b3
  exact ⟨a, b, mem_ext_row_of hw h₁ h₂ ha, mem_ext_row_of hw h₁ h₂ hb, mem_ext_row_of hw h₁ h₂ hab⟩

/-- **`ext` keeps `reachClosed`** provided the cross pair is not generated: if `(f₁, f₂)` is a common-term pair then
no `B₁ × B₂` pair is (and symmetrically). -/
theorem ext_reachClosed (hr : A.reachClosed = true) (hw : WF A n) (h₁ : f₁ < n) (h₂ : f₂ < n)
    (hB₁ : ∀ b ∈ B₁, b < n) (hB₂ : ∀ b ∈ B₂, b < n)
    (hs₁₂ : (f₁, f₂) ∈ A.reach → ∀ b ∈ B₁, ∀ b' ∈ B₂, (b, b') ∉ A.reach)
    (hs₂₁ : (f₂, f₁) ∈ A.reach → ∀ b ∈ B₂, ∀ b' ∈ B₁, (b, b') ∉ A.reach) :
    (ext A n f₁ f₂ B₁ B₂).reachClosed = true := by
  have hR := Aut.reachClosed_sound hr
  refine reachClosed_of (mem_ext_reach.2 (.inl hR.1)) fun {a a' b b' r r'} ha hb hm hm' => ?_
  have fresh : ∀ {x y : Nat}, (x = n ∨ x = n + 1) → y < n → (x, y) ∈ (ext A n f₁ f₂ B₁ B₂).reach ∧
      (y, x) ∈ (ext A n f₁ f₂ B₁ B₂).reach := fun hx hy =>
    ⟨mem_ext_reach.2 (.inr (mem_freshPairs.2 (.inr (.inr (.inr ⟨hy, hx⟩))))),
      mem_ext_reach.2 (.inr (mem_freshPairs.2 (.inr (.inr (.inl ⟨hy, hx⟩)))))⟩
  rcases (mem_ext_row hw h₁ h₂).1 hm with m | ⟨rfl, mb, rfl⟩ | ⟨rfl, mb, rfl⟩ <;>
    rcases (mem_ext_row hw h₁ h₂).1 hm' with m' | ⟨rfl, mb', rfl⟩ | ⟨rfl, mb', rfl⟩
  · -- base / base
    have := hw.row_lt m; have := hw.row_lt m'
    exact mem_ext_reach.2 (.inl (hR.2 (ext_reach_base ha (hw.src_lt m) (hw.src_lt m'))
      (ext_reach_base hb (hw.row_lt m).1 (hw.row_lt m').1) m m'))
  · exact (fresh (.inl rfl) (hw.row_lt m).2).2
  · exact (fresh (.inr rfl) (hw.row_lt m).2).2
  · exact (fresh (.inl rfl) (hw.row_lt m').2).1
  · exact mem_ext_reach.2 (.inr (mem_freshPairs.2 (.inl ⟨rfl, rfl⟩)))
  · exact absurd (ext_reach_base hb (hB₁ _ mb) (hB₂ _ mb'))
      (hs₁₂ (ext_reach_base ha h₁ h₂) _ mb _ mb')
  · exact (fresh (.inr rfl) (hw.row_lt m').2).1
  · exact absurd (ext_reach_base hb (hB₂ _ mb) (hB₁ _ mb'))
      (hs₂₁ (ext_reach_base ha h₂ h₁) _ mb _ mb')
  · exact mem_ext_reach.2 (.inr (mem_freshPairs.2 (.inr (.inl ⟨rfl, rfl⟩))))

/-- **the fresh states are separated**: neither cross pair is a common-term pair. -/
theorem ext_sep (hw : WF A n) : (n, n + 1) ∉ (ext A n f₁ f₂ B₁ B₂).reach ∧ (n + 1, n) ∉ (ext A n f₁ f₂ B₁ B₂).reach := by
  constructor <;> intro h <;> rcases mem_ext_reach.1 h with h | h
  · have := hw.reach_lt h; omega
  · rcases mem_freshPairs.1 h with h | h | h | h <;> omega
  · have := hw.reach_lt h; omega
  · rcases mem_freshPairs.1 h with h | h | h | h <;> omega

/-- `ext` keeps the two-step condition when `f₁`, `f₂` are `z` or `≥ m` (so the rows of `sv` and of its successors
are untouched). -/
theorem ext_hnf2 {z m : Nat} (hh : Hnf2 A z m) (hw : WF A n)
    (hf₁ : f₁ = z ∨ m ≤ f₁) (hf₂ : f₂ = z ∨ m ≤ f₂) : Hnf2 (ext A n f₁ f₂ B₁ B₂) z m := by
  have ne : ∀ {q : Nat}, q ≠ z → q < m → q ≠ f₁ ∧ q ≠ f₂ := fun h h' => ⟨by omega, by omega⟩
  have rsv : (ext A n f₁ f₂ B₁ B₂).row A.sv = A.row A.sv :=
    ext_row_of_ne hw (ne hh.sv_ne hh.sv_lt).1 (ne hh.sv_ne hh.sv_lt).2
  refine ⟨hh.sv_ne, hh.sv_lt, fun {x p₂} hm => ?_, fun {x p₂ y p₁} hm hm' => ?_⟩
  · exact hh.one (by rw [← rsv]; exact hm)
  · have m1 : (x, p₂) ∈ A.row A.sv := by rw [← rsv]; exact hm
    have ⟨a₁, a₂⟩ := hh.one m1
    rw [ext_row_of_ne hw (ne a₁ a₂).1 (ne a₁ a₂).2] at hm'
    exact hh.two m1 hm'

end ext

/-! ## 5. Item levels and paths -/

/-- a lifting stage: the automaton, its state bound, and the two target states. -/
structure Stage where
  A : Aut
  n : Nat
  q₁ : Nat
  q₂ : Nat

/-- the first step of an item level: `(z, q_i) → fresh_i` (an application of a `z`-term — for BEKW, a term with no
hnf — to a `q_i`-term). -/
def zStep (z : Nat) (s : Stage) : Stage := ⟨ext s.A s.n z z [s.q₁] [s.q₂], s.n + 2, s.n, s.n + 1⟩

/-- one more argument outside: `(fresh_i, x) → fresh'_i` for every state `x < n`. -/
def aStep (s : Stage) : Stage :=
  ⟨ext s.A s.n s.q₁ s.q₂ (List.range s.n) (List.range s.n), s.n + 2, s.n, s.n + 1⟩

/-- `k` argument steps. -/
def aSteps : Nat → Stage → Stage
  | 0, s => s
  | k + 1, s => aStep (aSteps k s)

/-- **the item lift for item `j`** (counted from the outside, item 0 outermost): the term is `P x_j x_{j-1} … x_0`
with `P` in `z` and `x_j` in a target; `2 (j + 1)` fresh states. -/
def level (z j : Nat) (s : Stage) : Stage := aSteps j (zStep z s)

/-- the lift along a path of item levels, **innermost first** (the reverse of the R33 path). -/
def liftIn (z : Nat) : List Nat → Stage → Stage
  | [], s => s
  | j :: js, s => liftIn z js (level z j s)

/-- the invariant: a checked, well-formed certificate satisfying the two-step condition, with separated targets. -/
structure Good (s : Stage) (z m : Nat) : Prop where
  check : s.A.check = true
  wf : WF s.A s.n
  hnf2 : Hnf2 s.A z m
  z_lt : z < s.n
  m_le : m ≤ s.n
  q₁_lt : s.q₁ < s.n
  q₂_lt : s.q₂ < s.n
  sep₁₂ : (s.q₁, s.q₂) ∉ s.A.reach
  sep₂₁ : (s.q₂, s.q₁) ∉ s.A.reach

theorem Good.ext {s : Stage} {z m : Nat} (g : Good s z m) {f₁ f₂ : Nat} {B₁ B₂ : List Nat} (h₁ : f₁ < s.n)
    (h₂ : f₂ < s.n) (hf₁ : f₁ = z ∨ m ≤ f₁) (hf₂ : f₂ = z ∨ m ≤ f₂) (hB₁ : ∀ b ∈ B₁, b < s.n)
    (hB₂ : ∀ b ∈ B₂, b < s.n) (hs₁₂ : (f₁, f₂) ∈ s.A.reach → ∀ b ∈ B₁, ∀ b' ∈ B₂, (b, b') ∉ s.A.reach)
    (hs₂₁ : (f₂, f₁) ∈ s.A.reach → ∀ b ∈ B₂, ∀ b' ∈ B₁, (b, b') ∉ s.A.reach) :
    Good ⟨ext s.A s.n f₁ f₂ B₁ B₂, s.n + 2, s.n, s.n + 1⟩ z m := by
  have hp : ∀ {x p₂ y p₁ : Nat}, (x, p₂) ∈ s.A.row s.A.sv → (y, p₁) ∈ s.A.row p₂ → p₁ ≠ f₁ ∧ p₁ ≠ f₂ :=
    fun m1 m2 => by have ⟨h₃, h₄⟩ := g.hnf2.two m1 m2; exact ⟨by omega, by omega⟩
  exact ⟨check_of (ext_closedS (check_closedS g.check) g.wf h₁ h₂ hp)
      (ext_reachClosed (check_reachClosed g.check) g.wf h₁ h₂ hB₁ hB₂ hs₁₂ hs₂₁),
    ext_wf g.wf h₁ h₂ hB₁ hB₂, ext_hnf2 g.hnf2 g.wf hf₁ hf₂, by have := g.z_lt; dsimp only; omega,
    by have := g.m_le; dsimp only; omega, by dsimp only; omega, by dsimp only; omega, (ext_sep g.wf).1, (ext_sep g.wf).2⟩

theorem Good.zStep {s : Stage} {z m : Nat} (g : Good s z m) : Good (ItemLift.zStep z s) z m ∧
    m ≤ (ItemLift.zStep z s).q₁ ∧ m ≤ (ItemLift.zStep z s).q₂ := by
  refine ⟨g.ext g.z_lt g.z_lt (.inl rfl) (.inl rfl) (by simpa using g.q₁_lt) (by simpa using g.q₂_lt)
    (fun _ b hb b' hb' => ?_) (fun _ b hb b' hb' => ?_), g.m_le, by have := g.m_le; simp [ItemLift.zStep]; omega⟩
  · simp only [List.mem_singleton] at hb hb'; subst hb hb'; exact g.sep₁₂
  · simp only [List.mem_singleton] at hb hb'; subst hb hb'; exact g.sep₂₁

theorem Good.aStep {s : Stage} {z m : Nat} (g : Good s z m) (h₁ : m ≤ s.q₁) (h₂ : m ≤ s.q₂) :
    Good (ItemLift.aStep s) z m ∧ m ≤ (ItemLift.aStep s).q₁ ∧ m ≤ (ItemLift.aStep s).q₂ := by
  refine ⟨g.ext g.q₁_lt g.q₂_lt (.inr h₁) (.inr h₂) (fun b hb => List.mem_range.1 hb)
    (fun b hb => List.mem_range.1 hb) (fun h => absurd h g.sep₁₂) (fun h => absurd h g.sep₂₁), g.m_le, ?_⟩
  have := g.m_le; simp [ItemLift.aStep]; omega

theorem Good.level {s : Stage} {z m : Nat} (g : Good s z m) (j : Nat) : Good (ItemLift.level z j s) z m := by
  suffices ∀ k, Good (aSteps k (ItemLift.zStep z s)) z m ∧
      m ≤ (aSteps k (ItemLift.zStep z s)).q₁ ∧ m ≤ (aSteps k (ItemLift.zStep z s)).q₂ from (this j).1
  intro k
  induction k with
  | zero => exact g.zStep
  | succ k ih => exact ih.1.aStep ih.2.1 ih.2.2

theorem Good.liftIn {s : Stage} {z m : Nat} (g : Good s z m) (js : List Nat) :
    Good (ItemLift.liftIn z js s) z m := by
  induction js generalizing s with
  | nil => exact g
  | cons j js ih => exact ih (g.level j)

/-- **The item-lifting lemma** [kernel]. For any base certificate stage `s` that is `Good` (checked, well-formed,
two-step condition for `z`, separated targets), the lift along any path of item levels is again a checked certificate
whose targets are separated; so two terms accepted at the lifted targets are not joinable. -/
theorem not_joinable_of_liftIn {s : Stage} {z m : Nat} (g : Good s z m) (js : List Nat) {t u : Term}
    (ht : Acc (liftIn z js s).A t (liftIn z js s).q₁) (hu : Acc (liftIn z js s).A u (liftIn z js s).q₂) :
    ¬ Joinable t u :=
  have g' := g.liftIn js
  not_joinable_of_cert g'.check ht hu g'.sep₁₂

/-! ## 6. The base: the BEKW table as a certificate -/

/-- BEKW 2017 Fig. 14 (`HnfAut.d`, 35 states, `S` in state 0) as a deterministic `TreeAut.Aut`: row `a` is
`[(b, d a b) | b < 35]`, and `reach` is the diagonal. -/
def bekwAut : Aut where
  sv := 0
  trans := (List.range 35).map fun a => (List.range 35).map fun b => (b, HnfAut.d a b)
  reach := (List.range 35).map fun a => (a, a)

theorem mem_bekw_row {a b r : Nat} : (b, r) ∈ bekwAut.row a ↔ a < 35 ∧ b < 35 ∧ r = HnfAut.d a b := by
  unfold Aut.row bekwAut
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases ha : a < 35
  · rw [List.getElem?_range ha]
    simp only [Option.map_some, Option.getD_some, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨ha, hx, rfl⟩
    · rintro ⟨-, hb, rfl⟩; exact ⟨b, hb, rfl, rfl⟩
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp [ha]

theorem mem_bekw_reach {x y : Nat} : (x, y) ∈ bekwAut.reach ↔ x < 35 ∧ y = x := by
  simp only [bekwAut, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨ha, rfl⟩
  · rintro ⟨hx, rfl⟩; exact ⟨_, hx, rfl, rfl⟩

/-- `closedS` of the BEKW automaton is exactly the model property `HnfAut.model` (no kernel enumeration). -/
theorem bekw_closedS : bekwAut.closedS = true := closedS_of fun m1 m2 m3 => by
  obtain ⟨-, hx, rfl⟩ := mem_bekw_row.1 m1
  obtain ⟨-, hy, rfl⟩ := mem_bekw_row.1 m2
  obtain ⟨-, hz, rfl⟩ := mem_bekw_row.1 m3
  exact ⟨_, _, mem_bekw_row.2 ⟨hx, hz, rfl⟩, mem_bekw_row.2 ⟨hy, hz, rfl⟩,
    mem_bekw_row.2 ⟨HnfAut.d_lt _ _, HnfAut.d_lt _ _, HnfAut.model _ _ _ hx hy hz⟩⟩

/-- the diagonal is closed (the automaton is deterministic). -/
theorem bekw_reachClosed : bekwAut.reachClosed = true :=
  reachClosed_of (mem_bekw_reach.2 ⟨by decide, rfl⟩) fun ha hb hm hm' => by
    obtain ⟨-, rfl⟩ := mem_bekw_reach.1 ha
    obtain ⟨-, rfl⟩ := mem_bekw_reach.1 hb
    obtain ⟨-, -, rfl⟩ := mem_bekw_row.1 hm
    obtain ⟨-, -, rfl⟩ := mem_bekw_row.1 hm'
    exact mem_bekw_reach.2 ⟨HnfAut.d_lt _ _, rfl⟩

theorem bekw_check : bekwAut.check = true := check_of bekw_closedS bekw_reachClosed

/-- the side conditions, by `decide`: all states `< 35`, and (C1) — `S`, `S x`, `S x y` are never in 34. -/
theorem bekw_wf : WF bekwAut 35 := wfB_sound (by decide +kernel)

theorem bekw_hnf2 : Hnf2 bekwAut 34 35 := hnf2B_sound (by decide +kernel)

/-- **the BEKW base is `Good`** for any two distinct states (34 the `z` of the item levels). -/
theorem bekw_good {q₁ q₂ : Nat} (h₁ : q₁ < 35) (h₂ : q₂ < 35) (hne : q₁ ≠ q₂) :
    Good ⟨bekwAut, 35, q₁, q₂⟩ 34 35 :=
  ⟨bekw_check, bekw_wf, bekw_hnf2, (by decide : 34 < 35), Nat.le_refl _, h₁, h₂,
    fun h => hne (mem_bekw_reach.1 h).2.symm, fun h => hne (mem_bekw_reach.1 h).2⟩

/-- every K-free term has its BEKW state as a run (so the base automaton runs on every argument of a spine). -/
theorem acc_bekw {t : Term} (hk : KFree t) : Acc bekwAut t (HnfAut.st t) := by
  induction hk with
  | S => exact .leaf
  | app _ _ ih₁ ih₂ => exact .node ih₁ ih₂ (mem_bekw_row.2 ⟨HnfAut.st_lt _, HnfAut.st_lt _, rfl⟩)

/-- **The item-lifting lemma over BEKW** [kernel]: lifting the BEKW table along any path of item levels (innermost
first) from two distinct states gives a checked certificate with separated targets. -/
theorem not_joinable_of_bekw_lift {q₁ q₂ : Nat} (h₁ : q₁ < 35) (h₂ : q₂ < 35) (hne : q₁ ≠ q₂) (js : List Nat)
    {t u : Term} (ht : Acc (liftIn 34 js ⟨bekwAut, 35, q₁, q₂⟩).A t (liftIn 34 js ⟨bekwAut, 35, q₁, q₂⟩).q₁)
    (hu : Acc (liftIn 34 js ⟨bekwAut, 35, q₁, q₂⟩).A u (liftIn 34 js ⟨bekwAut, 35, q₁, q₂⟩).q₂) :
    ¬ Joinable t u :=
  not_joinable_of_liftIn (bekw_good h₁ h₂ hne) js ht hu

/-! ## 7. Replaying an exposure (redex paths, as in `stage447_sep`) -/

/-- contract the S-redex at a path (`true` = left); `none` if there is none. -/
def contractAt : List Bool → Term → Option Term
  | [], .app (.app (.app .S f) g) x => some (.app (.app f x) (.app g x))
  | true :: p, .app t u => (contractAt p t).map (.app · u)
  | false :: p, .app t u => (contractAt p u).map (.app t ·)
  | _, _ => none

theorem contractAt_sound : ∀ {p : List Bool} {t t' : Term}, contractAt p t = some t' → t ⟶ t'
  | [], .app (.app (.app .S f) g) x, t', h => by
    simp only [contractAt, Option.some.injEq] at h; subst h; exact Step.S_red f g x
  | true :: p, .app t u, t', h => by
    simp only [contractAt, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact Step.appL (contractAt_sound hv)
  | false :: p, .app t u, t', h => by
    simp only [contractAt, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    exact Step.appR (contractAt_sound hv)
  | [], .S, _, h | [], .K, _, h | [], .app .S _, _, h | [], .app .K _, _, h | [], .app (.app .S _) _, _, h
  | [], .app (.app .K _) _, _, h | [], .app (.app (.app .K _) _) _, _, h
  | [], .app (.app (.app (.app _ _) _) _) _, _, h | _ :: _, .S, _, h | _ :: _, .K, _, h => by
    simp [contractAt] at h

/-- replay a list of redex paths. -/
def replay : List (List Bool) → Term → Option Term
  | [], t => some t
  | p :: ps, t => (contractAt p t).bind (replay ps)

theorem replay_sound : ∀ {ps : List (List Bool)} {t t' : Term}, replay ps t = some t' → t ⟶* t'
  | [], t, t', h => by simp only [replay, Option.some.injEq] at h; subst h; exact Steps.refl t
  | p :: ps, t, t', h => by
    simp only [replay, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    exact Steps.tail (contractAt_sound hv) (replay_sound h)

/-- `t` reduces along `ps` to a term accepted at `q`. -/
def acceptsAfter (A : Aut) (ps : List (List Bool)) (t : Term) (q : Nat) : Bool :=
  match replay ps t with
  | some t' => A.accepts t' q
  | none => false

theorem acceptsAfter_sound {A : Aut} {ps : List (List Bool)} {t : Term} {q : Nat}
    (h : acceptsAfter A ps t q = true) : ∃ t', (t ⟶* t') ∧ Acc A t' q := by
  unfold acceptsAfter at h
  split at h
  · rename_i t' ht'
    exact ⟨t', replay_sound ht', Aut.accepts_sound h⟩
  · cases h

/-- the certificate theorem through recorded reductions: if `t ⟶* t'`, `u ⟶* u'` and a checked automaton separates
`t'` and `u'`, then `t` and `u` are not joinable (confluence, via `Joinable.trans`). -/
theorem not_joinable_of_reducts {t u t' u' : Term} (ht : t ⟶* t') (hu : u ⟶* u') (h : ¬ Joinable t' u') :
    ¬ Joinable t u := fun hj => h (((Joinable.of_steps ht).symm.trans hj).trans (Joinable.of_steps hu))

theorem not_joinable_of_acceptsAfter {A : Aut} (hc : A.check = true) {ps pu : List (List Bool)} {t u : Term}
    {q₁ q₂ : Nat} (ht : acceptsAfter A ps t q₁ = true) (hu : acceptsAfter A pu u q₂ = true)
    (hn : (q₁, q₂) ∉ A.reach) : ¬ Joinable t u := by
  obtain ⟨t', ht', at'⟩ := acceptsAfter_sound ht
  obtain ⟨u', hu', au'⟩ := acceptsAfter_sound hu
  exact not_joinable_of_reducts ht' hu' (not_joinable_of_cert hc at' au' hn)

/-! ## 8. Chunked checks (kernel memory grows with the size of ONE `decide`) -/

/-- `p` on the segment `lo ≤ i < hi` of `l`. -/
def segAll {α : Type} (p : α → Bool) (l : List α) (lo hi : Nat) : Bool := ((l.drop lo).take (hi - lo)).all p

/-- `take` of a sum (local proof: the core `List.take_add` pulls in `Classical.choice`). -/
theorem take_add' {α : Type} : ∀ (l : List α) (m k : Nat), l.take (m + k) = l.take m ++ (l.drop m).take k
  | l, 0, k => by simp
  | [], _ + 1, k => by simp
  | x :: xs, m + 1, k => by
    rw [Nat.succ_add]
    simp only [List.take_succ_cons, List.drop_succ_cons, take_add' xs m k, List.cons_append]

theorem segAll_trans {α : Type} {p : α → Bool} {l : List α} {lo mid hi : Nat} (h₁ : segAll p l lo mid = true)
    (h₂ : segAll p l mid hi = true) (hl : lo ≤ mid) (hh : mid ≤ hi) : segAll p l lo hi = true := by
  unfold segAll at *
  have e : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [e, take_add', List.drop_drop, List.all_append, h₁, Bool.true_and]
  rwa [show lo + (mid - lo) = mid by omega]

theorem all_of_segAll {α : Type} {p : α → Bool} {l : List α} {hi : Nat} (h : segAll p l 0 hi = true)
    (hl : l.length ≤ hi) : l.all p = true := by
  unfold segAll at h
  rwa [List.drop_zero, Nat.sub_zero, List.take_of_length_le hl] at h

/-- the `closedS` condition for one transition `(qx, p₂)` out of `sv`. -/
def closedSBody (A : Aut) (e : Nat × Nat) : Bool :=
  (A.row e.2).all fun e' => (A.row e'.2).all fun e'' =>
    (lookupR e''.1 (A.row e.1)).any fun a => (lookupR e''.1 (A.row e'.1)).any fun b => memP b e''.2 (A.row a)

/-- `closedS` on the transitions `lo ≤ i < hi` of the row of `sv`. -/
def closedSOn (A : Aut) (lo hi : Nat) : Bool := segAll (closedSBody A) (A.row A.sv) lo hi

/-- the `reachClosed` condition for one reach pair `(a, a')`, pair-of-pairs form: for every reach pair `(b, b')`,
every `r ∈ δ(a, b)`, `r' ∈ δ(a', b')` has `(r, r') ∈ reach` (`|reach|²` lookups instead of `|reach| · |row|²`). -/
def reachBody2 (A : Aut) (e : Nat × Nat) : Bool :=
  A.reach.all fun f => (lookupR f.1 (A.row e.1)).all fun r => (lookupR f.2 (A.row e.2)).all fun r' => memP r r' A.reach

/-- `reachClosed` (pair-of-pairs form) on the reach pairs `lo ≤ i < hi`. -/
def reachOn2 (A : Aut) (lo hi : Nat) : Bool := segAll (reachBody2 A) A.reach lo hi

theorem closedS_of_chunks {A : Aut} {hi : Nat} (h : closedSOn A 0 hi = true) (hl : (A.row A.sv).length ≤ hi) :
    A.closedS = true := by
  have h' := List.all_eq_true.1 (all_of_segAll h hl)
  refine closedS_of fun {qx p₂ qy p₁ qz q} m1 m2 m3 => ?_
  have c1 := h' _ m1
  simp only [closedSBody, List.all_eq_true, List.any_eq_true] at c1
  obtain ⟨a, ha, b, hb, hab⟩ := c1 _ m2 _ m3
  exact ⟨a, b, mem_lookupR.1 ha, mem_lookupR.1 hb, memP_iff.1 hab⟩

/-- `reachClosed` from the pair-of-pairs chunks (equivalent to `Aut.reachClosed`'s rows-first enumeration). -/
theorem reachClosed_of_chunks {A : Aut} {hi : Nat} (h0 : memP A.sv A.sv A.reach = true)
    (h : reachOn2 A 0 hi = true) (hl : A.reach.length ≤ hi) : A.reachClosed = true := by
  have h' := List.all_eq_true.1 (all_of_segAll h hl)
  refine reachClosed_of (memP_iff.1 h0) fun {a a' b b' r r'} ha hb hm hm' => ?_
  have c1 := h' _ ha
  simp only [reachBody2, List.all_eq_true] at c1
  exact memP_iff.1 (c1 _ hb _ (mem_lookupR.2 hm) _ (mem_lookupR.2 hm'))

end ItemLift

/-! ## 9. The two R40 survivors -/

-- BEGIN survivors (generated by probes/stage481_itemlift_gen.py --write; do not edit by hand)
namespace ItemLift
open TreeAut

/-- Survivor 1 (`S (S (S (S S S))) (S S S) (S S)` vs `S (S (S S (S S))) (S S S) (S S)`): the Stage 480 item-lift
certificate for the R33 path A0 A0 A0 A0 · st (BEKW states 24 vs 34): 43 states (35 BEKW + 8 fresh), 1233
transitions indexed by first state, 83 reach pairs (the least closed set; Lean only checks closure). Targets 41 /
42. -/
def aut1 : Aut where
  sv := 0
  trans := [
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 5), (6, 7), (7, 8), (8, 9), (9, 10), (10, 10), (11, 12), (12, 8), (13, 12), (14, 15), (15, 8), (16, 8), (17, 9), (18, 19), (19, 9), (20, 21), (21, 9), (22, 10), (23, 10), (24, 10), (25, 10), (26, 27), (27, 10), (28, 9), (29, 9), (30, 9), (31, 27), (32, 9), (33, 10), (34, 10)],
    [(0, 6), (1, 11), (2, 13), (3, 13), (4, 13), (5, 13), (6, 13), (7, 13), (8, 13), (9, 13), (10, 13), (11, 13), (12, 13), (13, 13), (14, 13), (15, 13), (16, 13), (17, 13), (18, 13), (19, 13), (20, 13), (21, 13), (22, 13), (23, 13), (24, 13), (25, 13), (26, 13), (27, 13), (28, 13), (29, 13), (30, 13), (31, 13), (32, 13), (33, 13), (34, 13)],
    [(0, 14), (1, 16), (2, 8), (3, 9), (4, 10), (5, 10), (6, 17), (7, 9), (8, 10), (9, 10), (10, 10), (11, 17), (12, 9), (13, 17), (14, 10), (15, 10), (16, 10), (17, 10), (18, 10), (19, 10), (20, 10), (21, 10), (22, 10), (23, 10), (24, 10), (25, 10), (26, 10), (27, 10), (28, 10), (29, 10), (30, 10), (31, 10), (32, 10), (33, 10), (34, 10)],
    [(0, 18), (1, 20), (2, 20), (3, 20), (4, 20), (5, 20), (6, 20), (7, 20), (8, 20), (9, 20), (10, 20), (11, 20), (12, 20), (13, 20), (14, 20), (15, 20), (16, 20), (17, 20), (18, 20), (19, 20), (20, 20), (21, 20), (22, 20), (23, 20), (24, 20), (25, 20), (26, 20), (27, 20), (28, 20), (29, 20), (30, 20), (31, 20), (32, 20), (33, 20), (34, 20)],
    [(0, 8), (1, 10), (2, 10), (3, 10), (4, 10), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10), (10, 10), (11, 10), (12, 10), (13, 10), (14, 10), (15, 10), (16, 10), (17, 10), (18, 10), (19, 10), (20, 10), (21, 10), (22, 10), (23, 10), (24, 10), (25, 10), (26, 10), (27, 10), (28, 10), (29, 10), (30, 10), (31, 10), (32, 10), (33, 10), (34, 10)],
    [(0, 10), (1, 10), (2, 10), (3, 10), (4, 10), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10), (10, 10), (11, 10), (12, 10), (13, 10), (14, 10), (15, 10), (16, 10), (17, 10), (18, 10), (19, 10), (20, 10), (21, 10), (22, 10), (23, 10), (24, 10), (25, 10), (26, 10), (27, 10), (28, 10), (29, 10), (30, 10), (31, 10), (32, 10), (33, 10), (34, 10)],
    [(0, 11), (1, 8), (2, 20), (3, 10), (4, 10), (5, 10), (6, 22), (7, 23), (8, 23), (9, 23), (10, 23), (11, 22), (12, 23), (13, 22), (14, 24), (15, 23), (16, 23), (17, 23), (18, 25), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 25), (27, 23), (28, 23), (29, 23), (30, 23), (31, 25), (32, 23), (33, 23), (34, 23)],
    [(0, 26), (1, 28), (2, 29), (3, 22), (4, 24), (5, 24), (6, 30), (7, 22), (8, 24), (9, 24), (10, 24), (11, 30), (12, 22), (13, 30), (14, 24), (15, 24), (16, 24), (17, 24), (18, 24), (19, 24), (20, 24), (21, 24), (22, 24), (23, 24), (24, 24), (25, 24), (26, 24), (27, 24), (28, 24), (29, 24), (30, 24), (31, 24), (32, 24), (33, 24), (34, 24)],
    [(0, 24), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 25), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 23), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 13), (1, 17), (2, 20), (3, 10), (4, 10), (5, 10), (6, 30), (7, 23), (8, 23), (9, 23), (10, 23), (11, 29), (12, 23), (13, 29), (14, 24), (15, 23), (16, 23), (17, 23), (18, 25), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 25), (27, 23), (28, 23), (29, 23), (30, 23), (31, 25), (32, 23), (33, 23), (34, 23)],
    [(0, 31), (1, 29), (2, 29), (3, 22), (4, 24), (5, 24), (6, 29), (7, 22), (8, 24), (9, 24), (10, 24), (11, 29), (12, 22), (13, 29), (14, 24), (15, 24), (16, 24), (17, 24), (18, 24), (19, 24), (20, 24), (21, 24), (22, 24), (23, 24), (24, 24), (25, 24), (26, 24), (27, 24), (28, 24), (29, 24), (30, 24), (31, 24), (32, 24), (33, 24), (34, 24)],
    [(0, 13), (1, 10), (2, 20), (3, 10), (4, 10), (5, 10), (6, 24), (7, 23), (8, 23), (9, 23), (10, 23), (11, 24), (12, 23), (13, 24), (14, 24), (15, 23), (16, 23), (17, 23), (18, 25), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 25), (27, 23), (28, 23), (29, 23), (30, 23), (31, 25), (32, 23), (33, 23), (34, 23)],
    [(0, 8), (1, 20), (2, 10), (3, 10), (4, 10), (5, 10), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 24), (1, 24), (2, 24), (3, 24), (4, 24), (5, 24), (6, 24), (7, 24), (8, 24), (9, 24), (10, 24), (11, 24), (12, 24), (13, 24), (14, 24), (15, 24), (16, 24), (17, 24), (18, 24), (19, 24), (20, 24), (21, 24), (22, 24), (23, 24), (24, 24), (25, 24), (26, 24), (27, 24), (28, 24), (29, 24), (30, 24), (31, 24), (32, 24), (33, 24), (34, 24)],
    [(0, 22), (1, 29), (2, 24), (3, 24), (4, 24), (5, 24), (6, 24), (7, 24), (8, 24), (9, 24), (10, 24), (11, 24), (12, 24), (13, 24), (14, 24), (15, 24), (16, 24), (17, 24), (18, 24), (19, 24), (20, 24), (21, 24), (22, 24), (23, 24), (24, 24), (25, 24), (26, 24), (27, 24), (28, 24), (29, 24), (30, 24), (31, 24), (32, 24), (33, 24), (34, 24)],
    [(0, 22), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 20), (1, 24), (2, 23), (3, 23), (4, 23), (5, 23), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 32), (1, 25), (2, 25), (3, 25), (4, 25), (5, 25), (6, 25), (7, 25), (8, 25), (9, 25), (10, 25), (11, 25), (12, 25), (13, 25), (14, 25), (15, 25), (16, 25), (17, 25), (18, 25), (19, 25), (20, 25), (21, 25), (22, 25), (23, 25), (24, 25), (25, 25), (26, 25), (27, 25), (28, 25), (29, 25), (30, 25), (31, 25), (32, 25), (33, 25), (34, 25)],
    [(0, 23), (1, 24), (2, 23), (3, 23), (4, 23), (5, 23), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 33), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 25), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 34), (1, 34), (2, 34), (3, 34), (4, 34), (5, 34), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 23), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 23), (1, 34), (2, 34), (3, 34), (4, 34), (5, 34), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 17), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 25), (1, 25), (2, 25), (3, 25), (4, 25), (5, 25), (6, 25), (7, 25), (8, 25), (9, 25), (10, 25), (11, 25), (12, 25), (13, 25), (14, 25), (15, 25), (16, 25), (17, 25), (18, 25), (19, 25), (20, 25), (21, 25), (22, 25), (23, 25), (24, 25), (25, 25), (26, 25), (27, 25), (28, 25), (29, 25), (30, 25), (31, 25), (32, 25), (33, 25), (34, 25)],
    [(0, 30), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 24), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 29), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 10), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 24), (1, 23), (2, 34), (3, 34), (4, 34), (5, 34), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 34), (1, 23), (2, 34), (3, 34), (4, 34), (5, 34), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 34), (1, 34), (2, 34), (3, 34), (4, 34), (5, 34), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (24, 35), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34), (34, 36), (35, 37), (36, 38), (37, 39), (38, 40), (39, 41), (40, 42)],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []
  ]
  reach := [
    (0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9),
    (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 16), (17, 17), (18, 18), (19, 19),
    (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29),
    (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (34, 35), (34, 36), (34, 37), (34, 38), (34, 39),
    (34, 40), (34, 41), (34, 42), (35, 34), (35, 35), (36, 34), (36, 36), (36, 37), (36, 38), (36, 39),
    (36, 40), (36, 41), (36, 42), (37, 34), (37, 36), (37, 37), (38, 34), (38, 36), (38, 38), (38, 39),
    (38, 40), (38, 41), (38, 42), (39, 34), (39, 36), (39, 38), (39, 39), (40, 34), (40, 36), (40, 38),
    (40, 40), (40, 41), (40, 42), (41, 34), (41, 36), (41, 38), (41, 40), (41, 41), (42, 34), (42, 36),
    (42, 38), (42, 40), (42, 42)
  ]

/-- survivor 1, left term `S (S (S (S S S))) (S S S) (S S)`. -/
def sur1t : Term := (app (app (app S (app S (app S (app (app S S) S)))) (app (app S S) S)) (app S S))

/-- survivor 1, right term `S (S (S S (S S))) (S S S) (S S)`. -/
def sur1u : Term := (app (app (app S (app S (app (app S S) (app S S)))) (app (app S S) S)) (app S S))

/-- the exposure of survivor 1, left: 14 redex paths (`true` = left). -/
def steps1t : List (List Bool) := [
  [], [], [], [true], [], [true], [], [false, true, true],
  [false, true], [false, true], [false], [false, true], [false, true], [false]
  ]

/-- the exposure of survivor 1, right: 16 redex paths (`true` = left). -/
def steps1u : List (List Bool) := [
  [], [], [true], [], [true, true], [true], [true], [],
  [true], [true], [], [false, false, true], [false, false], [false, false, true], [false, false, true], [false, false]
  ]

/-- the targets of survivor 1. -/
def tgt1 : Nat × Nat := (41, 42)

theorem aut1_cs_0 : closedSOn aut1 0 7 = true := by decide +kernel
theorem aut1_cs_7 : closedSOn aut1 7 14 = true := by decide +kernel
theorem aut1_cs_14 : closedSOn aut1 14 21 = true := by decide +kernel
theorem aut1_cs_21 : closedSOn aut1 21 28 = true := by decide +kernel
theorem aut1_cs_28 : closedSOn aut1 28 35 = true := by decide +kernel

theorem aut1_closedS : aut1.closedS = true := by
  have h := aut1_cs_0
  have h := segAll_trans h aut1_cs_7 (by decide) (by decide)
  have h := segAll_trans h aut1_cs_14 (by decide) (by decide)
  have h := segAll_trans h aut1_cs_21 (by decide) (by decide)
  have h := segAll_trans h aut1_cs_28 (by decide) (by decide)
  exact closedS_of_chunks h (by decide +kernel)

theorem aut1_rc_0 : reachOn2 aut1 0 16 = true := by decide +kernel
theorem aut1_rc_16 : reachOn2 aut1 16 32 = true := by decide +kernel
theorem aut1_rc_32 : reachOn2 aut1 32 48 = true := by decide +kernel
theorem aut1_rc_48 : reachOn2 aut1 48 64 = true := by decide +kernel
theorem aut1_rc_64 : reachOn2 aut1 64 80 = true := by decide +kernel
theorem aut1_rc_80 : reachOn2 aut1 80 83 = true := by decide +kernel

theorem aut1_reachClosed : aut1.reachClosed = true := by
  have h := aut1_rc_0
  have h := segAll_trans h aut1_rc_16 (by decide) (by decide)
  have h := segAll_trans h aut1_rc_32 (by decide) (by decide)
  have h := segAll_trans h aut1_rc_48 (by decide) (by decide)
  have h := segAll_trans h aut1_rc_64 (by decide) (by decide)
  have h := segAll_trans h aut1_rc_80 (by decide) (by decide)
  exact reachClosed_of_chunks (by decide +kernel) h (by decide +kernel)

/-- **The survivor certificate `aut1` passes `TreeAut.Aut.check`** [kernel]: closedS in 5 chunks of the 35 transitions
out of `sv`, reachClosed in 6 chunks of the 83 reach pairs (pair-of-pairs form). -/
theorem aut1_check : aut1.check = true := check_of aut1_closedS aut1_reachClosed

/-- Survivor 2 (`S (S (S S)) (S S) (S (S (S S))) S` vs `S S (S S) (S S) (S (S (S S))) S`): the Stage 480 item-lift
certificate for the R33 path A0 A0 A0 A1 · st (BEKW states 10 vs 34): 45 states (35 BEKW + 10 fresh), 1323
transitions indexed by first state, 133 reach pairs (the least closed set; Lean only checks closure). Targets 43 /
44. -/
def aut2 : Aut where
  sv := 0
  trans := [
    [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 5), (6, 7), (7, 8), (8, 9), (9, 10), (10, 10), (11, 12), (12, 8), (13, 12), (14, 15), (15, 8), (16, 8), (17, 9), (18, 19), (19, 9), (20, 21), (21, 9), (22, 10), (23, 10), (24, 10), (25, 10), (26, 27), (27, 10), (28, 9), (29, 9), (30, 9), (31, 27), (32, 9), (33, 10), (34, 10)],
    [(0, 6), (1, 11), (2, 13), (3, 13), (4, 13), (5, 13), (6, 13), (7, 13), (8, 13), (9, 13), (10, 13), (11, 13), (12, 13), (13, 13), (14, 13), (15, 13), (16, 13), (17, 13), (18, 13), (19, 13), (20, 13), (21, 13), (22, 13), (23, 13), (24, 13), (25, 13), (26, 13), (27, 13), (28, 13), (29, 13), (30, 13), (31, 13), (32, 13), (33, 13), (34, 13)],
    [(0, 14), (1, 16), (2, 8), (3, 9), (4, 10), (5, 10), (6, 17), (7, 9), (8, 10), (9, 10), (10, 10), (11, 17), (12, 9), (13, 17), (14, 10), (15, 10), (16, 10), (17, 10), (18, 10), (19, 10), (20, 10), (21, 10), (22, 10), (23, 10), (24, 10), (25, 10), (26, 10), (27, 10), (28, 10), (29, 10), (30, 10), (31, 10), (32, 10), (33, 10), (34, 10)],
    [(0, 18), (1, 20), (2, 20), (3, 20), (4, 20), (5, 20), (6, 20), (7, 20), (8, 20), (9, 20), (10, 20), (11, 20), (12, 20), (13, 20), (14, 20), (15, 20), (16, 20), (17, 20), (18, 20), (19, 20), (20, 20), (21, 20), (22, 20), (23, 20), (24, 20), (25, 20), (26, 20), (27, 20), (28, 20), (29, 20), (30, 20), (31, 20), (32, 20), (33, 20), (34, 20)],
    [(0, 8), (1, 10), (2, 10), (3, 10), (4, 10), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10), (10, 10), (11, 10), (12, 10), (13, 10), (14, 10), (15, 10), (16, 10), (17, 10), (18, 10), (19, 10), (20, 10), (21, 10), (22, 10), (23, 10), (24, 10), (25, 10), (26, 10), (27, 10), (28, 10), (29, 10), (30, 10), (31, 10), (32, 10), (33, 10), (34, 10)],
    [(0, 10), (1, 10), (2, 10), (3, 10), (4, 10), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10), (10, 10), (11, 10), (12, 10), (13, 10), (14, 10), (15, 10), (16, 10), (17, 10), (18, 10), (19, 10), (20, 10), (21, 10), (22, 10), (23, 10), (24, 10), (25, 10), (26, 10), (27, 10), (28, 10), (29, 10), (30, 10), (31, 10), (32, 10), (33, 10), (34, 10)],
    [(0, 11), (1, 8), (2, 20), (3, 10), (4, 10), (5, 10), (6, 22), (7, 23), (8, 23), (9, 23), (10, 23), (11, 22), (12, 23), (13, 22), (14, 24), (15, 23), (16, 23), (17, 23), (18, 25), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 25), (27, 23), (28, 23), (29, 23), (30, 23), (31, 25), (32, 23), (33, 23), (34, 23)],
    [(0, 26), (1, 28), (2, 29), (3, 22), (4, 24), (5, 24), (6, 30), (7, 22), (8, 24), (9, 24), (10, 24), (11, 30), (12, 22), (13, 30), (14, 24), (15, 24), (16, 24), (17, 24), (18, 24), (19, 24), (20, 24), (21, 24), (22, 24), (23, 24), (24, 24), (25, 24), (26, 24), (27, 24), (28, 24), (29, 24), (30, 24), (31, 24), (32, 24), (33, 24), (34, 24)],
    [(0, 24), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 25), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 23), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 13), (1, 17), (2, 20), (3, 10), (4, 10), (5, 10), (6, 30), (7, 23), (8, 23), (9, 23), (10, 23), (11, 29), (12, 23), (13, 29), (14, 24), (15, 23), (16, 23), (17, 23), (18, 25), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 25), (27, 23), (28, 23), (29, 23), (30, 23), (31, 25), (32, 23), (33, 23), (34, 23)],
    [(0, 31), (1, 29), (2, 29), (3, 22), (4, 24), (5, 24), (6, 29), (7, 22), (8, 24), (9, 24), (10, 24), (11, 29), (12, 22), (13, 29), (14, 24), (15, 24), (16, 24), (17, 24), (18, 24), (19, 24), (20, 24), (21, 24), (22, 24), (23, 24), (24, 24), (25, 24), (26, 24), (27, 24), (28, 24), (29, 24), (30, 24), (31, 24), (32, 24), (33, 24), (34, 24)],
    [(0, 13), (1, 10), (2, 20), (3, 10), (4, 10), (5, 10), (6, 24), (7, 23), (8, 23), (9, 23), (10, 23), (11, 24), (12, 23), (13, 24), (14, 24), (15, 23), (16, 23), (17, 23), (18, 25), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 25), (27, 23), (28, 23), (29, 23), (30, 23), (31, 25), (32, 23), (33, 23), (34, 23)],
    [(0, 8), (1, 20), (2, 10), (3, 10), (4, 10), (5, 10), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 24), (1, 24), (2, 24), (3, 24), (4, 24), (5, 24), (6, 24), (7, 24), (8, 24), (9, 24), (10, 24), (11, 24), (12, 24), (13, 24), (14, 24), (15, 24), (16, 24), (17, 24), (18, 24), (19, 24), (20, 24), (21, 24), (22, 24), (23, 24), (24, 24), (25, 24), (26, 24), (27, 24), (28, 24), (29, 24), (30, 24), (31, 24), (32, 24), (33, 24), (34, 24)],
    [(0, 22), (1, 29), (2, 24), (3, 24), (4, 24), (5, 24), (6, 24), (7, 24), (8, 24), (9, 24), (10, 24), (11, 24), (12, 24), (13, 24), (14, 24), (15, 24), (16, 24), (17, 24), (18, 24), (19, 24), (20, 24), (21, 24), (22, 24), (23, 24), (24, 24), (25, 24), (26, 24), (27, 24), (28, 24), (29, 24), (30, 24), (31, 24), (32, 24), (33, 24), (34, 24)],
    [(0, 22), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 20), (1, 24), (2, 23), (3, 23), (4, 23), (5, 23), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 32), (1, 25), (2, 25), (3, 25), (4, 25), (5, 25), (6, 25), (7, 25), (8, 25), (9, 25), (10, 25), (11, 25), (12, 25), (13, 25), (14, 25), (15, 25), (16, 25), (17, 25), (18, 25), (19, 25), (20, 25), (21, 25), (22, 25), (23, 25), (24, 25), (25, 25), (26, 25), (27, 25), (28, 25), (29, 25), (30, 25), (31, 25), (32, 25), (33, 25), (34, 25)],
    [(0, 23), (1, 24), (2, 23), (3, 23), (4, 23), (5, 23), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 33), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 23), (7, 23), (8, 23), (9, 23), (10, 23), (11, 23), (12, 23), (13, 23), (14, 23), (15, 23), (16, 23), (17, 23), (18, 23), (19, 23), (20, 23), (21, 23), (22, 23), (23, 23), (24, 23), (25, 23), (26, 23), (27, 23), (28, 23), (29, 23), (30, 23), (31, 23), (32, 23), (33, 23), (34, 23)],
    [(0, 25), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 34), (1, 34), (2, 34), (3, 34), (4, 34), (5, 34), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 23), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 23), (1, 34), (2, 34), (3, 34), (4, 34), (5, 34), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 17), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 25), (1, 25), (2, 25), (3, 25), (4, 25), (5, 25), (6, 25), (7, 25), (8, 25), (9, 25), (10, 25), (11, 25), (12, 25), (13, 25), (14, 25), (15, 25), (16, 25), (17, 25), (18, 25), (19, 25), (20, 25), (21, 25), (22, 25), (23, 25), (24, 25), (25, 25), (26, 25), (27, 25), (28, 25), (29, 25), (30, 25), (31, 25), (32, 25), (33, 25), (34, 25)],
    [(0, 30), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 24), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 29), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 10), (1, 23), (2, 23), (3, 23), (4, 23), (5, 23), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 24), (1, 23), (2, 34), (3, 34), (4, 34), (5, 34), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 34), (1, 23), (2, 34), (3, 34), (4, 34), (5, 34), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34)],
    [(0, 34), (1, 34), (2, 34), (3, 34), (4, 34), (5, 34), (6, 34), (7, 34), (8, 34), (9, 34), (10, 34), (10, 35), (11, 34), (12, 34), (13, 34), (14, 34), (15, 34), (16, 34), (17, 34), (18, 34), (19, 34), (20, 34), (21, 34), (22, 34), (23, 34), (24, 34), (25, 34), (26, 34), (27, 34), (28, 34), (29, 34), (30, 34), (31, 34), (32, 34), (33, 34), (34, 34), (34, 37), (36, 39), (38, 40), (39, 41), (40, 42), (41, 43), (42, 44)],
    [(0, 36), (1, 36), (2, 36), (3, 36), (4, 36), (5, 36), (6, 36), (7, 36), (8, 36), (9, 36), (10, 36), (11, 36), (12, 36), (13, 36), (14, 36), (15, 36), (16, 36), (17, 36), (18, 36), (19, 36), (20, 36), (21, 36), (22, 36), (23, 36), (24, 36), (25, 36), (26, 36), (27, 36), (28, 36), (29, 36), (30, 36), (31, 36), (32, 36), (33, 36), (34, 36), (35, 36), (36, 36), (37, 36), (38, 36), (39, 36), (40, 36), (41, 36), (42, 36), (43, 36), (44, 36)],
    [],
    [(0, 38), (1, 38), (2, 38), (3, 38), (4, 38), (5, 38), (6, 38), (7, 38), (8, 38), (9, 38), (10, 38), (11, 38), (12, 38), (13, 38), (14, 38), (15, 38), (16, 38), (17, 38), (18, 38), (19, 38), (20, 38), (21, 38), (22, 38), (23, 38), (24, 38), (25, 38), (26, 38), (27, 38), (28, 38), (29, 38), (30, 38), (31, 38), (32, 38), (33, 38), (34, 38), (35, 38), (36, 38), (37, 38), (38, 38), (39, 38), (40, 38), (41, 38), (42, 38), (43, 38), (44, 38)],
    [],
    [],
    [],
    [],
    [],
    [],
    []
  ]
  reach := [
    (0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6), (7, 7), (8, 8), (9, 9),
    (10, 10), (11, 11), (12, 12), (13, 13), (14, 14), (15, 15), (16, 16), (17, 17), (18, 18), (19, 19),
    (20, 20), (21, 21), (22, 22), (23, 23), (24, 24), (25, 25), (26, 26), (27, 27), (28, 28), (29, 29),
    (30, 30), (31, 31), (32, 32), (33, 33), (34, 34), (34, 35), (34, 36), (34, 37), (34, 38), (34, 39),
    (34, 40), (34, 41), (34, 42), (34, 43), (34, 44), (35, 34), (35, 35), (35, 36), (35, 38), (36, 34),
    (36, 35), (36, 36), (36, 37), (36, 39), (36, 40), (36, 41), (36, 42), (36, 43), (36, 44), (37, 34),
    (37, 36), (37, 37), (37, 38), (37, 39), (37, 40), (37, 41), (37, 42), (37, 43), (37, 44), (38, 34),
    (38, 35), (38, 37), (38, 38), (38, 39), (38, 40), (38, 41), (38, 42), (38, 43), (38, 44), (39, 34),
    (39, 36), (39, 37), (39, 38), (39, 39), (39, 41), (39, 42), (39, 43), (39, 44), (40, 34), (40, 36),
    (40, 37), (40, 38), (40, 40), (40, 41), (40, 42), (40, 43), (40, 44), (41, 34), (41, 36), (41, 37),
    (41, 38), (41, 39), (41, 40), (41, 41), (41, 43), (41, 44), (42, 34), (42, 36), (42, 37), (42, 38),
    (42, 39), (42, 40), (42, 42), (42, 43), (42, 44), (43, 34), (43, 36), (43, 37), (43, 38), (43, 39),
    (43, 40), (43, 41), (43, 42), (43, 43), (44, 34), (44, 36), (44, 37), (44, 38), (44, 39), (44, 40),
    (44, 41), (44, 42), (44, 44)
  ]

/-- survivor 2, left term `S (S (S S)) (S S) (S (S (S S))) S`. -/
def sur2t : Term := (app (app (app (app S (app S (app S S))) (app S S)) (app S (app S (app S S)))) S)

/-- survivor 2, right term `S S (S S) (S S) (S (S (S S))) S`. -/
def sur2u : Term := (app (app (app (app (app S S) (app S S)) (app S S)) (app S (app S (app S S)))) S)

/-- the exposure of survivor 2, left: 17 redex paths (`true` = left). -/
def steps2t : List (List Bool) := [
  [true], [true], [true], [], [true], [true], [true], [],
  [], [true, true], [true], [], [false, true], [false, true], [false, true], [false],
  [false, false]
  ]

/-- the exposure of survivor 2, right: 24 redex paths (`true` = left). -/
def steps2u : List (List Bool) := [
  [true, true], [true], [true], [], [true, true], [true], [true], [true],
  [true], [], [false], [false, true, true], [false, true], [false], [false, false, true], [false, false, true],
  [false, false, true], [false, false], [false, false, false], [false, false, false, true, true], [false, false, false, true, true], [false, false, false, true, true], [false, false, false, true], [false, false, false, true]
  ]

/-- the targets of survivor 2. -/
def tgt2 : Nat × Nat := (43, 44)

theorem aut2_cs_0 : closedSOn aut2 0 7 = true := by decide +kernel
theorem aut2_cs_7 : closedSOn aut2 7 14 = true := by decide +kernel
theorem aut2_cs_14 : closedSOn aut2 14 21 = true := by decide +kernel
theorem aut2_cs_21 : closedSOn aut2 21 28 = true := by decide +kernel
theorem aut2_cs_28 : closedSOn aut2 28 35 = true := by decide +kernel

theorem aut2_closedS : aut2.closedS = true := by
  have h := aut2_cs_0
  have h := segAll_trans h aut2_cs_7 (by decide) (by decide)
  have h := segAll_trans h aut2_cs_14 (by decide) (by decide)
  have h := segAll_trans h aut2_cs_21 (by decide) (by decide)
  have h := segAll_trans h aut2_cs_28 (by decide) (by decide)
  exact closedS_of_chunks h (by decide +kernel)

theorem aut2_rc_0 : reachOn2 aut2 0 16 = true := by decide +kernel
theorem aut2_rc_16 : reachOn2 aut2 16 32 = true := by decide +kernel
theorem aut2_rc_32 : reachOn2 aut2 32 48 = true := by decide +kernel
theorem aut2_rc_48 : reachOn2 aut2 48 64 = true := by decide +kernel
theorem aut2_rc_64 : reachOn2 aut2 64 80 = true := by decide +kernel
theorem aut2_rc_80 : reachOn2 aut2 80 96 = true := by decide +kernel
theorem aut2_rc_96 : reachOn2 aut2 96 112 = true := by decide +kernel
theorem aut2_rc_112 : reachOn2 aut2 112 128 = true := by decide +kernel
theorem aut2_rc_128 : reachOn2 aut2 128 133 = true := by decide +kernel

theorem aut2_reachClosed : aut2.reachClosed = true := by
  have h := aut2_rc_0
  have h := segAll_trans h aut2_rc_16 (by decide) (by decide)
  have h := segAll_trans h aut2_rc_32 (by decide) (by decide)
  have h := segAll_trans h aut2_rc_48 (by decide) (by decide)
  have h := segAll_trans h aut2_rc_64 (by decide) (by decide)
  have h := segAll_trans h aut2_rc_80 (by decide) (by decide)
  have h := segAll_trans h aut2_rc_96 (by decide) (by decide)
  have h := segAll_trans h aut2_rc_112 (by decide) (by decide)
  have h := segAll_trans h aut2_rc_128 (by decide) (by decide)
  exact reachClosed_of_chunks (by decide +kernel) h (by decide +kernel)

/-- **The survivor certificate `aut2` passes `TreeAut.Aut.check`** [kernel]: closedS in 5 chunks of the 35 transitions
out of `sv`, reachClosed in 9 chunks of the 133 reach pairs (pair-of-pairs form). -/
theorem aut2_check : aut2.check = true := check_of aut2_closedS aut2_reachClosed

end ItemLift
-- END survivors



namespace ItemLift
open TreeAut

/-- **Survivor 1 is not joinable** [kernel]: `S (S (S (S S S))) (S S S) (S S)` vs `S (S (S S (S S))) (S S S) (S S)`
(the R40 survivor (34, 7993, 7995)). Both terms are reduced along their recorded exposures (14 / 16 steps,
`replay`); the reducts are accepted at 41 / 42 by the 43-state item-lift certificate `aut1` (`aut1_check`), and
`(41, 42)` is not a reach pair. By confluence the terms are not convertible. -/
theorem survivor₁_not_joinable :
    ¬ Joinable (app (app (app S (app S (app S (app (app S S) S)))) (app (app S S) S)) (app S S))
      (app (app (app S (app S (app (app S S) (app S S)))) (app (app S S) S)) (app S S)) :=
  not_joinable_of_acceptsAfter (A := aut1) (ps := steps1t) (pu := steps1u) (q₁ := 41) (q₂ := 42) aut1_check
    (by decide +kernel) (by decide +kernel) (Aut.not_mem_reach (by decide +kernel))

/-- **Survivor 2 is not joinable** [kernel]: `S (S (S S)) (S S) (S (S (S S))) S` vs `S S (S S) (S S) (S (S (S S))) S`
(the R40 survivor (34, 9096, 9102)): exposures of 17 / 24 steps, the 45-state certificate `aut2`, targets 43 / 44. -/
theorem survivor₂_not_joinable :
    ¬ Joinable (app (app (app (app S (app S (app S S))) (app S S)) (app S (app S (app S S)))) S)
      (app (app (app (app (app S S) (app S S)) (app S S)) (app S (app S (app S S)))) S) :=
  not_joinable_of_acceptsAfter (A := aut2) (ps := steps2t) (pu := steps2u) (q₁ := 43) (q₂ := 44) aut2_check
    (by decide +kernel) (by decide +kernel) (Aut.not_mem_reach (by decide +kernel))

/-! ### The same two pairs through the generic lemma (no automaton check by `decide` at all) -/

/-- the generic lift of BEKW for survivor 1: path A0 A0 A0 A0 (innermost first `[0, 0, 0, 0]`), leaf states 24 / 34. -/
def lift₁ : Stage := liftIn 34 [0, 0, 0, 0] ⟨bekwAut, 35, 24, 34⟩

/-- the generic lift of BEKW for survivor 2: path A0 A0 A0 A1 (innermost first `[1, 0, 0, 0]`), leaf states 10 / 34. -/
def lift₂ : Stage := liftIn 34 [1, 0, 0, 0] ⟨bekwAut, 35, 10, 34⟩

/-- the generic lifts have the Stage 480 state counts (43 and 45) and targets. -/
example : lift₁.n = 43 ∧ lift₁.q₁ = 41 ∧ lift₁.q₂ = 42 ∧ lift₂.n = 45 ∧ lift₂.q₁ = 43 ∧ lift₂.q₂ = 44 := by
  decide +kernel

/-- **Survivor 1 via the item-lifting lemma** [kernel]: `not_joinable_of_bekw_lift` (closure and separation are
theorems, not computations); only the two runs on the recorded reducts are evaluated. -/
theorem survivor₁_not_joinable_lift :
    ¬ Joinable (app (app (app S (app S (app S (app (app S S) S)))) (app (app S S) S)) (app S S))
      (app (app (app S (app S (app (app S S) (app S S)))) (app (app S S) S)) (app S S)) := by
  obtain ⟨t', ht, at'⟩ := acceptsAfter_sound (A := lift₁.A) (ps := steps1t) (t := sur1t) (q := lift₁.q₁) (by decide +kernel)
  obtain ⟨u', hu, au'⟩ := acceptsAfter_sound (A := lift₁.A) (ps := steps1u) (t := sur1u) (q := lift₁.q₂) (by decide +kernel)
  exact not_joinable_of_reducts ht hu
    (not_joinable_of_bekw_lift (by decide) (by decide) (by decide) [0, 0, 0, 0] at' au')

/-- **Survivor 2 via the item-lifting lemma** [kernel]. -/
theorem survivor₂_not_joinable_lift :
    ¬ Joinable (app (app (app (app S (app S (app S S))) (app S S)) (app S (app S (app S S)))) S)
      (app (app (app (app (app S S) (app S S)) (app S S)) (app S (app S (app S S)))) S) := by
  obtain ⟨t', ht, at'⟩ := acceptsAfter_sound (A := lift₂.A) (ps := steps2t) (t := sur2t) (q := lift₂.q₁) (by decide +kernel)
  obtain ⟨u', hu, au'⟩ := acceptsAfter_sound (A := lift₂.A) (ps := steps2u) (t := sur2u) (q := lift₂.q₂) (by decide +kernel)
  exact not_joinable_of_reducts ht hu
    (not_joinable_of_bekw_lift (by decide) (by decide) (by decide) [1, 0, 0, 0] at' au')

/-- the literal survivor terms are the generated `sur*` definitions. -/
example : sur1t = app (app (app S (app S (app S (app (app S S) S)))) (app (app S S) S)) (app S S) ∧
    sur1u = app (app (app S (app S (app (app S S) (app S S)))) (app (app S S) S)) (app S S) ∧
    sur2t = app (app (app (app S (app S (app S S))) (app S S)) (app S (app S (app S S)))) S ∧
    sur2u = app (app (app (app (app S S) (app S S)) (app S S)) (app S (app S (app S S)))) S := ⟨rfl, rfl, rfl, rfl⟩

end ItemLift
