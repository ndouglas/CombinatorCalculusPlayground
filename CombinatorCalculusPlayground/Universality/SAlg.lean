import CombinatorCalculusPlayground.Universality.HnfAut

/-!
# Stage 476: finite S-algebras as kernel conversion invariants (generic lemma)

`HnfAut.lean` proves that the 35-state BEKW table is a conversion invariant of K-free terms. Its argument uses
nothing about that table except the **model property** `d(d(d(s,a),b),c) = d(d(a,c),d(b,c))` on all state triples
(and that `d` stays below `n`). This file states that argument once, for any finite deterministic S-algebra given
by data:

* `SAlg` — `n` states, the leaf value `s`, a transition `d : Nat → Nat → Nat` (any encoding: `ofTab` is the HnfAut
  `List (List Nat)` format, `ofRows` packs one row into one `Nat`, `W` bits per entry — the encoding that scales);
* `check` — a Boolean the kernel evaluates: `s < n`, every value `d a b < n` (`checkRanges`), and the model property
  row by row (`checkRows lo hi`: rows `lo ≤ x < hi`; `checkCells x lo hi`: the pairs `(x, y)`, `lo ≤ y < hi`, all
  `z`). `checkRanges_trans` / `checkRows_trans` / `checkCells_trans` glue adjacent ranges and `checkRows_one` turns a
  row's cells into a one-row range, so a big model is verified in small separate `decide +kernel` theorems and
  assembled by `check_of`. (Kernel memory grows with the size of ONE `decide`: one 329-state row of 108 k triples as
  a single theorem peaks at ≈ 3.9 GB, so learned models are checked in cell chunks of ≈ 13 k triples);
* `val` — the evaluation of a term (`S ↦ s`, `app ↦ d`; `K` is sent to `s` and only K-free terms are used);
* **[kernel]** `val_step` / `val_steps` (reduction keeps `val` on K-free terms), `val_conv` (joinable K-free terms
  have equal values) and `not_joinable_of_val_ne`.

Regression test: `bekw` is the HnfAut table as an `SAlg`; its `check` holds by a range theorem and five row-chunk
`decide +kernel` theorems assembled with `checkRows_trans`, and `bekw_val` shows `val = HnfAut.st` on K-free terms.
-/

open Term

/-- a finite deterministic S-algebra given by data: states `0 .. n-1`, `S` in state `s`, `app` acts by `d`. -/
structure SAlg where
  n : Nat
  s : Nat
  d : Nat → Nat → Nat

namespace SAlg

/-- the HnfAut format: row `a` lists `d(a, b)` for `b = 0 .. n-1` (out-of-range entries read as 0). -/
def ofTab (n s : Nat) (tab : List (List Nat)) : SAlg := ⟨n, s, fun a b => (tab.getD a []).getD b 0⟩

/-- one `Nat` per row: `d(a, b)` is bits `W·b .. W·b + W - 1` of `rows[a]`. -/
def ofRows (n s W : Nat) (rows : List Nat) : SAlg := ⟨n, s, fun a b => ((rows.getD a 0) >>> (W * b)) % (2 ^ W)⟩

/-- `p x` for every `lo ≤ x < hi`, as a Boolean the kernel evaluates. -/
def rangeAll (p : Nat → Bool) (lo hi : Nat) : Bool := (List.range' lo (hi - lo)).all p

theorem rangeAll_spec {p : Nat → Bool} {lo hi : Nat} (h : rangeAll p lo hi = true) {x : Nat} (h₁ : lo ≤ x)
    (h₂ : x < hi) : p x = true := by
  unfold rangeAll at h
  rw [List.all_eq_true] at h
  exact h x (List.mem_range'_1.mpr ⟨h₁, by omega⟩)

theorem rangeAll_of {p : Nat → Bool} {lo hi : Nat} (h : ∀ x, lo ≤ x → x < hi → p x = true) :
    rangeAll p lo hi = true := by
  unfold rangeAll
  rw [List.all_eq_true]
  intro x hx
  have := List.mem_range'_1.mp hx
  exact h x this.1 (by omega)

/-- adjacent ranges glue. -/
theorem rangeAll_trans {p : Nat → Bool} {lo mid hi : Nat} (h₁ : rangeAll p lo mid = true)
    (h₂ : rangeAll p mid hi = true) : rangeAll p lo hi = true :=
  rangeAll_of fun x hl hh =>
    if hx : x < mid then rangeAll_spec h₁ hl hx else rangeAll_spec h₂ (by omega) hh

variable (A : SAlg)

/-- the model property for first state `x`, second state `y`, over all third states `z < n`. -/
def cellCheck (x y : Nat) : Bool :=
  (List.range A.n).all fun z => Nat.beq (A.d (A.d (A.d A.s x) y) z) (A.d (A.d x z) (A.d y z))

/-- `cellCheck x y` for `lo ≤ y < hi`. -/
def checkCells (x lo hi : Nat) : Bool := rangeAll (A.cellCheck x) lo hi

/-- row `x` of the table stays below `n`. -/
def rowRange (x : Nat) : Bool := (List.range A.n).all fun b => Nat.blt (A.d x b) A.n

/-- `rowRange x` for `lo ≤ x < hi`. -/
def checkRanges (lo hi : Nat) : Bool := rangeAll A.rowRange lo hi

/-- row `x` of the model property: all `(y, z)`. -/
def rowCheck (x : Nat) : Bool := A.checkCells x 0 A.n

/-- `rowCheck x` for `lo ≤ x < hi`. -/
def checkRows (lo hi : Nat) : Bool := rangeAll A.rowCheck lo hi

/-- the whole check: `s < n`, every value below `n`, and the model property on every row. -/
def check : Bool := Nat.blt A.s A.n && A.checkRanges 0 A.n && A.checkRows 0 A.n

variable {A}

theorem checkCells_trans {x lo mid hi : Nat} (h₁ : A.checkCells x lo mid = true)
    (h₂ : A.checkCells x mid hi = true) : A.checkCells x lo hi = true :=
  rangeAll_trans h₁ h₂

theorem checkRows_trans {lo mid hi : Nat} (h₁ : A.checkRows lo mid = true) (h₂ : A.checkRows mid hi = true) :
    A.checkRows lo hi = true :=
  rangeAll_trans h₁ h₂

theorem checkRanges_trans {lo mid hi : Nat} (h₁ : A.checkRanges lo mid = true)
    (h₂ : A.checkRanges mid hi = true) : A.checkRanges lo hi = true :=
  rangeAll_trans h₁ h₂

/-- one row as a one-row range (a row is itself assembled from `checkCells` chunks by `checkCells_trans`). -/
theorem checkRows_one {x : Nat} (h : A.checkCells x 0 A.n = true) : A.checkRows x (x + 1) = true :=
  rangeAll_of fun y h₁ h₂ => by rw [show y = x by omega]; exact h

/-- **assembly**: `s < n`, all ranges and all rows give `check`. -/
theorem check_of (hs : A.s < A.n) (hr : A.checkRanges 0 A.n = true) (hm : A.checkRows 0 A.n = true) :
    A.check = true := by
  simp only [check, hr, hm, Bool.and_true]
  exact Nat.blt_eq.mpr hs

theorem s_lt (hc : A.check = true) : A.s < A.n := by
  simp only [check, Bool.and_eq_true] at hc
  exact Nat.blt_eq.mp hc.1.1

theorem d_lt (hc : A.check = true) {a b : Nat} (ha : a < A.n) (hb : b < A.n) : A.d a b < A.n := by
  simp only [check, Bool.and_eq_true] at hc
  have h := rangeAll_spec hc.1.2 (Nat.zero_le _) ha
  simp only [rowRange, List.all_eq_true] at h
  exact Nat.blt_eq.mp (h b (List.mem_range.mpr hb))

/-- **the model property** from the check. -/
theorem model (hc : A.check = true) {x y z : Nat} (hx : x < A.n) (hy : y < A.n) (hz : z < A.n) :
    A.d (A.d (A.d A.s x) y) z = A.d (A.d x z) (A.d y z) := by
  simp only [check, Bool.and_eq_true] at hc
  have h := rangeAll_spec hc.2 (Nat.zero_le _) hx
  have h' := rangeAll_spec h (Nat.zero_le _) hy
  simp only [cellCheck, List.all_eq_true] at h'
  exact Nat.eq_of_beq_eq_true (h' z (List.mem_range.mpr hz))

/-- the value of a term (`K` is sent to `s`; only K-free terms are used). -/
def val (A : SAlg) : Term → Nat
  | .S => A.s
  | .K => A.s
  | .app t u => A.d (A.val t) (A.val u)

theorem val_lt (hc : A.check = true) : ∀ t : Term, A.val t < A.n
  | .S => s_lt hc
  | .K => s_lt hc
  | .app t u => d_lt hc (val_lt hc t) (val_lt hc u)

/-- one step of a K-free term keeps the value. -/
theorem val_step (hc : A.check = true) {t t' : Term} (hk : KFree t) (h : t ⟶ t') : A.val t' = A.val t := by
  induction h with
  | K_red x y =>
    simp only [app2] at hk
    cases hk with | app h1 _ => cases h1 with | app h2 _ => cases h2
  | S_red f g x =>
    simp only [app3, val]
    exact (model hc (val_lt hc f) (val_lt hc g) (val_lt hc x)).symm
  | appL _ ih =>
    cases hk with | app h1 _ => simp only [val, ih h1]
  | appR _ ih =>
    cases hk with | app _ h2 => simp only [val, ih h2]

/-- **Reduction keeps the value** of a K-free term [kernel]. -/
theorem val_steps (hc : A.check = true) {t t' : Term} (hk : KFree t) (h : t ⟶* t') : A.val t' = A.val t := by
  induction h with
  | refl => rfl
  | tail h1 _ ih => rw [ih (KFree.of_step hk h1), val_step hc hk h1]

/-- **The value is a conversion invariant** [kernel]: joinable K-free terms have equal values. -/
theorem val_conv (hc : A.check = true) {t u : Term} (ht : KFree t) (hu : KFree u) (h : Joinable t u) :
    A.val t = A.val u := by
  obtain ⟨w, htw, huw⟩ := h
  rw [← val_steps hc ht htw, ← val_steps hc hu huw]

/-- **K-free terms of different values are not joinable** [kernel]. -/
theorem not_joinable_of_val_ne (hc : A.check = true) {t u : Term} (ht : KFree t) (hu : KFree u)
    (h : A.val t ≠ A.val u) : ¬ Joinable t u :=
  fun hj => h (val_conv hc ht hu hj)

end SAlg

/-! ## Regression test: the BEKW table is an `SAlg` -/

namespace SAlg

/-- BEKW 2017 Fig. 14 (`HnfAut.d`, 35 states, `S` in state 0) as an `SAlg`. -/
def bekw : SAlg := ⟨35, 0, HnfAut.d⟩

-- the rows in five kernel-reduction chunks of 7, as in HnfAut.lean
theorem bekw_ranges : bekw.checkRanges 0 35 = true := by decide +kernel
theorem bekw_rows_0 : bekw.checkRows 0 7 = true := by decide +kernel
theorem bekw_rows_1 : bekw.checkRows 7 14 = true := by decide +kernel
theorem bekw_rows_2 : bekw.checkRows 14 21 = true := by decide +kernel
theorem bekw_rows_3 : bekw.checkRows 21 28 = true := by decide +kernel
theorem bekw_rows_4 : bekw.checkRows 28 35 = true := by decide +kernel

/-- **the BEKW table passes the generic check** [kernel], assembled from the chunks. -/
theorem bekw_check : bekw.check = true :=
  check_of (by decide) bekw_ranges <|
    checkRows_trans (checkRows_trans (checkRows_trans (checkRows_trans bekw_rows_0 bekw_rows_1) bekw_rows_2)
      bekw_rows_3) bekw_rows_4

/-- on K-free terms the generic value is the HnfAut state. -/
theorem bekw_val {t : Term} (hk : KFree t) : bekw.val t = HnfAut.st t := by
  induction hk with
  | S => rfl
  | app _ _ ih₁ ih₂ => simp only [val, HnfAut.st, ih₁, ih₂]; rfl

/-- the generic separation reproduces HnfAut's: `S (S S S) S (S S S)` (state 34, no hnf) is not joinable with `S`. -/
example : ¬ Joinable (app (app (app S (app (app S S) S)) S) (app (app S S) S)) S :=
  not_joinable_of_val_ne bekw_check (by repeat constructor) (by repeat constructor) (by decide)

/-- the check rejects a table that is not an S-model, and one with an out-of-range entry. -/
example : (SAlg.mk 2 0 (fun a b => if a = 0 ∧ b = 0 then 1 else 0)).check = false := by decide
example : (SAlg.mk 1 0 (fun _ _ => 1)).check = false := by decide

end SAlg
