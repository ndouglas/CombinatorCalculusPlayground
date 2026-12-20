import CombinatorCalculusPlayground.Universality.Q10
import CombinatorCalculusPlayground.Universality.HeadNorm

/-!
# Stage 554: C91 in the kernel over hnf bisimulations (INF link [paper]) — hnf-bisimilar K-free terms have the same BEKW state

R81 §4 (Theorem 4, [paper + Python], reviewed once): for closed K-free `t`, `u`, INF(t) = INF(u) ⇒ the BEKW state
labellings of the common INF agree at every node (deep-equal), modulo `q10_iff`'s hypotheses. The paper proof:
a disagreement propagates along an infinite path of hnf nodes; arity-1 hnfs are literal, so the path takes arity-2
steps infinitely often; a pair greatest fixed point over `HnfAut.tab` is empty. "The kernel needs a rank
certificate" — this file is that certificate, together with the semantic theorem.

**The certificate** [kernel, `decide +kernel`]. A rank `rk x y ≤ 3` on disagreeing state pairs
(`Dis x y`: `x ≠ y`, both `≠ 34`), with
* `unCheck`  — arity-1 parents never lower the rank: `rk x y ≤ rk (d0 x) (d0 y)`;
* `epCheck`  — arity-2 parent through the p-child with equal q-sides `(l, l)`: the rank goes up by one;
* `eqCheck`  — arity-2 parent through the q-child with equal p-sides: the rank goes up by one;
* `dCheck`   — both children disagree: the parent's rank exceeds the smaller child rank;
* `boundCheck` — `rk ≤ 3`.
The column classes (`cls`, `rep`: on the 14 rows `d0 x`, the 35 columns of the table take only 6 distinct values,
`colCheck`) and the class maximum `sig` (`sigCheck`) keep the both-children check at 35² × 6² evaluations.
The rank is the drop-out level of the pair-gfp iteration of R81 (sizes 1122, 528, 78, 2, 0); any rank passing the
checks would do.

**The semantic theorem.** `HnfBisim R`: every `R`-pair is K-free and either both have no hnf, or both reduce to
`S`, or to `S a` / `S c` with `R a c`, or to `S a b` / `S c e` with `R a c`, `R b e`. This is the hnf skeleton of
INF equality (no-hnf nodes are not compared further, so the hypothesis is weaker than INF equality; INF-equal pairs
are hnf-bisimilar [paper: the INF of a K-free term with an hnf is that hnf's INF; INF itself is not formalised
in the project, see `InfAgree.lean`]). `states_eq_of_bisim`: if no-hnf K-free terms are in state 34 (`hq`), then
`R t u → st t = st u`; `c91` discharges `hq` by `q10_terms` [kernel, modulo `q10_iff`'s hypotheses: the hnf
oracle `O`, top termination `htop`, BEKW Theorem 14 `h14`]. Since a bisimulation relates every pair of
corresponding nodes, the state labellings agree at every node: deep equality (R80).

Proof: by induction on `k`, every disagreeing `R`-pair has rank `≥ k` (`rank_ge`); the arity-1 descent inside a
level is by the size of a literal ancestor (`lit_hnf1`: a K-free term reducing to `S a` is literally `S a₀`,
`a₀ ⟶* a`, by head normalisation). `k = 4` contradicts `boundCheck`.

Consistency witnesses: `HnfBisim.witness` (the pairs of K-free terms with a common normal-form reduct; it relates
distinct but convertible terms, `witness_ctl`) and `bisim_R2` (two syntactically different no-hnf terms `X` and
`X S` in state 34, `X = S (S S S) S (S S S)`, no hypotheses; Stage 554 review n1). Control: `ctl_unary_fix` — `d0` fixes 5 and 10, so without the literal-unary
argument the pair (5, 10) would sustain itself (R81 review).
-/

set_option autoImplicit false

open Term

namespace C91

open HnfAut (d st allBelow allBelow_spec)

/-- the arity-1 transition `x ↦ d 0 x` (`st (S a) = d0 (st a)`). -/
def d0 (x : Nat) : Nat := d 0 x

/-- a disagreeing pair of hnf-able states. -/
def Dis (x y : Nat) : Bool := (x != y) && (x != 34) && (y != 34)

def rkTab : List (List Nat) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 2, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 2, 2, 2, 1, 0, 1, 1, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 2, 0, 2, 3, 2, 0, 2, 2, 2, 2, 2, 2, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 2, 2, 0, 2, 2, 0, 2, 2, 2, 2, 2, 2, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 2, 3, 2, 0, 2, 0, 2, 2, 2, 2, 2, 2, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 2, 2, 2, 0, 0, 1, 1, 1, 2, 2, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 2, 2, 2, 1, 0, 0, 2, 1, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 2, 2, 2, 1, 0, 2, 0, 2, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 2, 2, 2, 1, 0, 1, 2, 0, 1, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 2, 2, 2, 2, 0, 1, 1, 1, 0, 2, 2, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 2, 2, 2, 2, 0, 1, 1, 1, 2, 0, 2, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 2, 2, 2, 2, 0, 1, 1, 1, 2, 2, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def clsTab : List Nat := [0, 1, 2, 3, 4, 4, 5, 3, 4, 4, 4, 5, 3, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
def repTab : List Nat := [0, 1, 2, 3, 4, 6]
def sigTab : List (List Nat) := [[0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 3, 1], [0, 0, 0, 0, 1, 1]]

/-- the rank of a state pair (0 off the disagreeing pairs). -/
def rk (x y : Nat) : Nat := (rkTab.getD x []).getD y 0
/-- the column class of a state (columns agreeing on every row `d0 x`). -/
def cls (l : Nat) : Nat := clsTab.getD l 0
/-- a representative of each class. -/
def rep (k : Nat) : Nat := repTab.getD k 0
/-- the largest rank of a disagreeing pair in a pair of classes. -/
def sig (k₁ k₂ : Nat) : Nat := (sigTab.getD k₁ []).getD k₂ 0

-- ## The checks

def boundCheck : Bool := allBelow 35 fun x => allBelow 35 fun y => !(Dis x y) || decide (rk x y ≤ 3)
def unCheck : Bool := allBelow 35 fun x => allBelow 35 fun y =>
  !(Dis x y) || !(Dis (d0 x) (d0 y)) || decide (rk x y ≤ rk (d0 x) (d0 y))
def clsCheck : Bool := allBelow 35 fun l => decide (cls l < 6) && decide (rep (cls l) < 35)
def colCheck : Bool := allBelow 35 fun x => allBelow 35 fun l => d (d0 x) l == d (d0 x) (rep (cls l))
def sigCheck : Bool := allBelow 35 fun l => allBelow 35 fun m => !(Dis l m) || decide (rk l m ≤ sig (cls l) (cls m))

/-- the p-child disagrees, the q-sides are equal (class `k`). -/
def epRow (x : Nat) : Bool := allBelow 35 fun y => !(Dis x y) || allBelow 6 fun k =>
  !(Dis (d (d0 x) (rep k)) (d (d0 y) (rep k))) || decide (rk x y + 1 ≤ rk (d (d0 x) (rep k)) (d (d0 y) (rep k)))
/-- the q-child disagrees, the p-sides are equal (`l`). -/
def eqRow (x : Nat) : Bool := allBelow 35 fun y => !(Dis x y) || allBelow 35 fun l =>
  !(Dis (d (d0 l) x) (d (d0 l) y)) || decide (rk x y + 1 ≤ rk (d (d0 l) x) (d (d0 l) y))
/-- both children disagree: p-child `(x, y)`, q-child in classes `(k₁, k₂)`. -/
def dRow (x : Nat) : Bool := allBelow 35 fun y => !(Dis x y) || allBelow 6 fun k₁ => allBelow 6 fun k₂ =>
  !(Dis (d (d0 x) (rep k₁)) (d (d0 y) (rep k₂))) ||
    decide (min (rk x y) (sig k₁ k₂) + 1 ≤ rk (d (d0 x) (rep k₁)) (d (d0 y) (rep k₂)))

def epCheck : Bool := allBelow 35 epRow
def eqCheck : Bool := allBelow 35 eqRow
def dCheck : Bool := allBelow 35 dRow

theorem boundCheck_ok : boundCheck = true := by decide +kernel
theorem unCheck_ok : unCheck = true := by decide +kernel
theorem clsCheck_ok : clsCheck = true := by decide +kernel
theorem colCheck_ok : colCheck = true := by decide +kernel
theorem sigCheck_ok : sigCheck = true := by decide +kernel
theorem epCheck_ok : epCheck = true := by decide +kernel
-- `eqCheck` and `dCheck` are checked in five kernel-reduction chunks of 7 rows each (as `HnfAut.modelCheck`).
theorem eq_0 : (List.range' 0 7).all eqRow = true := by decide +kernel
theorem eq_1 : (List.range' 7 7).all eqRow = true := by decide +kernel
theorem eq_2 : (List.range' 14 7).all eqRow = true := by decide +kernel
theorem eq_3 : (List.range' 21 7).all eqRow = true := by decide +kernel
theorem eq_4 : (List.range' 28 7).all eqRow = true := by decide +kernel
theorem eqCheck_ok : eqCheck = true := by
  simp only [eqCheck, allBelow, HnfAut.range_35, List.all_append, eq_0, eq_1, eq_2, eq_3, eq_4, Bool.and_self]
theorem d_0 : (List.range' 0 7).all dRow = true := by decide +kernel
theorem d_1 : (List.range' 7 7).all dRow = true := by decide +kernel
theorem d_2 : (List.range' 14 7).all dRow = true := by decide +kernel
theorem d_3 : (List.range' 21 7).all dRow = true := by decide +kernel
theorem d_4 : (List.range' 28 7).all dRow = true := by decide +kernel
theorem dCheck_ok : dCheck = true := by
  simp only [dCheck, allBelow, HnfAut.range_35, List.all_append, d_0, d_1, d_2, d_3, d_4, Bool.and_self]

-- ## Unpacking the checks

theorem dis_intro {x y : Nat} (h₁ : x ≠ y) (h₂ : x ≠ 34) (h₃ : y ≠ 34) : Dis x y = true := by
  simp [Dis, h₁, h₂, h₃]

/-- `rk ≤ 3` on disagreeing pairs. -/
theorem rk_bound {x y : Nat} (hx : x < 35) (hy : y < 35) (h : Dis x y = true) : rk x y ≤ 3 := by
  have := allBelow_spec (allBelow_spec boundCheck_ok hx) hy
  simpa [h] using this

/-- arity-1 parents never lower the rank. -/
theorem un_step {x y : Nat} (hx : x < 35) (hy : y < 35) (h₁ : Dis x y = true) (h₂ : Dis (d0 x) (d0 y) = true) :
    rk x y ≤ rk (d0 x) (d0 y) := by
  have := allBelow_spec (allBelow_spec unCheck_ok hx) hy
  simpa [h₁, h₂] using this

theorem cls_lt {l : Nat} (hl : l < 35) : cls l < 6 ∧ rep (cls l) < 35 := by
  have := allBelow_spec clsCheck_ok hl
  simpa using this

/-- on the rows `d0 x`, a column is determined by its class. -/
theorem col {x l : Nat} (hx : x < 35) (hl : l < 35) : d (d0 x) l = d (d0 x) (rep (cls l)) := by
  have := allBelow_spec (allBelow_spec colCheck_ok hx) hl
  simpa using this

theorem sig_ge {l m : Nat} (hl : l < 35) (hm : m < 35) (h : Dis l m = true) : rk l m ≤ sig (cls l) (cls m) := by
  have := allBelow_spec (allBelow_spec sigCheck_ok hl) hm
  simpa [h] using this

theorem ep_step {x y k : Nat} (hx : x < 35) (hy : y < 35) (h : Dis x y = true) (hk : k < 6)
    (hP : Dis (d (d0 x) (rep k)) (d (d0 y) (rep k)) = true) :
    rk x y + 1 ≤ rk (d (d0 x) (rep k)) (d (d0 y) (rep k)) := by
  have h1 := allBelow_spec epCheck_ok hx
  unfold epRow at h1
  have h2 := allBelow_spec h1 hy
  simp only [h, Bool.not_true, Bool.false_or] at h2
  have h3 := allBelow_spec h2 hk
  simpa [hP] using h3

theorem eq_step {x y l : Nat} (hx : x < 35) (hy : y < 35) (h : Dis x y = true) (hl : l < 35)
    (hP : Dis (d (d0 l) x) (d (d0 l) y) = true) :
    rk x y + 1 ≤ rk (d (d0 l) x) (d (d0 l) y) := by
  have h1 := allBelow_spec eqCheck_ok hx
  unfold eqRow at h1
  have h2 := allBelow_spec h1 hy
  simp only [h, Bool.not_true, Bool.false_or] at h2
  have h3 := allBelow_spec h2 hl
  simpa [hP] using h3

theorem d_step {x y k₁ k₂ : Nat} (hx : x < 35) (hy : y < 35) (h : Dis x y = true) (hk₁ : k₁ < 6) (hk₂ : k₂ < 6)
    (hP : Dis (d (d0 x) (rep k₁)) (d (d0 y) (rep k₂)) = true) :
    min (rk x y) (sig k₁ k₂) + 1 ≤ rk (d (d0 x) (rep k₁)) (d (d0 y) (rep k₂)) := by
  have h1 := allBelow_spec dCheck_ok hx
  unfold dRow at h1
  have h2 := allBelow_spec h1 hy
  simp only [h, Bool.not_true, Bool.false_or] at h2
  have h3 := allBelow_spec (allBelow_spec h2 hk₁) hk₂
  simpa [hP] using h3

/-- control: `d0` fixes 5 and 10, so an infinite literal arity-1 run could sustain the pair (5, 10); the proof
excludes such runs by `lit_hnf1` (arity-1 hnfs are literal, R81 review). -/
theorem ctl_unary_fix : d0 5 = 5 ∧ d0 10 = 10 := by decide

-- ## States of hnfs and literal arity-1 hnfs

theorem st_S0 {t : Term} (hk : KFree t) (h : t ⟶* S) : st t = 0 := (HnfAut.st_steps hk h).symm

theorem st_S1 {t a : Term} (hk : KFree t) (h : t ⟶* app S a) : st t = d0 (st a) := (HnfAut.st_steps hk h).symm

theorem st_S2 {t a b : Term} (hk : KFree t) (h : t ⟶* app (app S a) b) : st t = d (d0 (st a)) (st b) :=
  (HnfAut.st_steps hk h).symm

/-- a head reduction ending in `S x` is empty (no head step produces spine length one). -/
theorem headSteps_eq_of_S1 {t w : Term} (h : HeadSteps t w) : ∀ {x : Term}, w = app S x → t = w := by
  induction h with
  | refl => intro _ _; rfl
  | tail s _ ih =>
    intro x hw
    have e := ih hw
    subst hw
    subst e
    exact (HeadStep.not_app_S s).elim

/-- **Arity-1 hnfs are literal**: a K-free term reducing to `S a` is `S a₀` with `a₀ ⟶* a`. -/
theorem lit_hnf1 {t a : Term} (hK : KFree t) (h : t ⟶* app S a) : ∃ a₀, t = app S a₀ ∧ (a₀ ⟶* a) := by
  obtain ⟨w, hw, hsp⟩ := headSteps_of_hnf hK h (by simp [_root_.spineLength])
  obtain ⟨z, h1, h2⟩ := confluence hw.steps h
  obtain ⟨a', rfl, _⟩ := Steps.app_S_shape h2
  have hKw : KFree w := hK.of_steps hw.steps
  obtain ⟨x, rfl⟩ : ∃ x, w = app S x := by
    match w, hKw, h1, hsp with
    | .S, _, h, _ => cases Steps.S_shape h
    | .app .S x, _, _, _ => exact ⟨x, rfl⟩
    | .app (.app .S _) _, _, h, _ =>
      obtain ⟨_, _, e, _, _⟩ := Steps.hnf2_shape h
      injection e with e1; cases e1
    | .app (.app (.app _ _) _) _, _, _, hw => simp [_root_.spineLength] at hw
    | .app .K _, .app hk _, _, _ => cases hk
    | .app (.app .K _) _, .app (.app hk _) _, _, _ => cases hk
  have e := headSteps_eq_of_S1 hw rfl
  subst e
  obtain ⟨a'', e, ha⟩ := Steps.app_S_shape h
  injection e with _ e2
  exact ⟨x, rfl, e2 ▸ ha⟩

-- ## The semantic theorem

/-- **hnf bisimulation**: the hnf skeleton of INF equality on K-free terms. Every pair is K-free and either both
have no hnf, or both reduce to `S`, or to `S a` / `S c` with `R a c`, or to `S a b` / `S c e` with `R a c` and
`R b e`. -/
structure HnfBisim (R : Term → Term → Prop) : Prop where
  kfree : ∀ t u, R t u → KFree t ∧ KFree u
  step : ∀ t u, R t u →
    (NoHnf t ∧ NoHnf u) ∨ ((t ⟶* S) ∧ (u ⟶* S)) ∨
    (∃ a c, (t ⟶* app S a) ∧ (u ⟶* app S c) ∧ R a c) ∨
    (∃ a b c e, (t ⟶* app (app S a) b) ∧ (u ⟶* app (app S c) e) ∧ R a c ∧ R b e)

variable {R : Term → Term → Prop}

/-- a disagreeing pair is in hnf-able states. -/
theorem dis_of_ne (hR : HnfBisim R) (hq : ∀ t, KFree t → NoHnf t → st t = 34) {t u : Term} (h : R t u)
    (hne : st t ≠ st u) : Dis (st t) (st u) = true := by
  obtain ⟨kt, ku⟩ := hR.kfree t u h
  rcases hR.step t u h with ⟨n₁, n₂⟩ | ⟨h₁, h₂⟩ | ⟨a, c, h₁, h₂, _⟩ | ⟨a, b, c, e, h₁, h₂, _, _⟩
  · exact absurd (by rw [hq t kt n₁, hq u ku n₂]) hne
  · exact absurd (by rw [st_S0 kt h₁, st_S0 ku h₂]) hne
  · refine dis_intro hne ?_ ?_
    · rw [st_S1 kt h₁]; exact HnfAut.hnf1 _ (HnfAut.st_lt a)
    · rw [st_S1 ku h₂]; exact HnfAut.hnf1 _ (HnfAut.st_lt c)
  · refine dis_intro hne ?_ ?_
    · rw [st_S2 kt h₁]; exact HnfAut.hnf2 _ _ (HnfAut.st_lt a) (HnfAut.st_lt b)
    · rw [st_S2 ku h₂]; exact HnfAut.hnf2 _ _ (HnfAut.st_lt c) (HnfAut.st_lt e)

/-- one level of the rank induction; the arity-1 descent inside the level is by the size of a literal ancestor. -/
theorem rank_level (hR : HnfBisim R) (hq : ∀ t, KFree t → NoHnf t → st t = 34) (k : Nat)
    (IH : ∀ a c, R a c → st a ≠ st c → k ≤ rk (st a) (st c)) :
    ∀ (n : Nat) (t₀ t u : Term), leafCount t₀ ≤ n → KFree t₀ → (t₀ ⟶* t) → R t u → st t ≠ st u →
      k + 1 ≤ rk (st t) (st u) := by
  intro n
  induction n with
  | zero => intro t₀ _ _ hn; have := leafCount_pos t₀; omega
  | succ n ihn =>
    intro t₀ t u hn hk₀ h₀ hRtu hne
    have hdis := dis_of_ne hR hq hRtu hne
    obtain ⟨kt, ku⟩ := hR.kfree t u hRtu
    rcases hR.step t u hRtu with ⟨n₁, n₂⟩ | ⟨h₁, h₂⟩ | ⟨a, c, h₁, h₂, hac⟩ | ⟨a, b, c, e, h₁, h₂, hac, hbe⟩
    · exact absurd (by rw [hq t kt n₁, hq u ku n₂]) hne
    · exact absurd (by rw [st_S0 kt h₁, st_S0 ku h₂]) hne
    · obtain ⟨a₀, rfl, ha₀⟩ := lit_hnf1 hk₀ (h₀.trans h₁)
      have ka₀ : KFree a₀ := by cases hk₀ with | app _ h => exact h
      have hsa := st_S1 kt h₁
      have hsc := st_S1 ku h₂
      have hne' : st a ≠ st c := fun e => hne (by rw [hsa, hsc, e])
      have hl : leafCount a₀ ≤ n := by simp [leafCount] at hn; omega
      have ih := ihn a₀ a c hl ka₀ ha₀ hac hne'
      have hd := dis_of_ne hR hq hac hne'
      rw [hsa, hsc] at hdis ⊢
      exact Nat.le_trans ih (un_step (HnfAut.st_lt a) (HnfAut.st_lt c) hd hdis)
    · have hst := st_S2 kt h₁
      have hsu := st_S2 ku h₂
      by_cases hac' : st a = st c
      · have hbe' : st b ≠ st e := fun e' => hne (by rw [hst, hsu, hac', e'])
        have ih := IH b e hbe hbe'
        have hd := dis_of_ne hR hq hbe hbe'
        rw [hst, hsu, hac'] at hdis ⊢
        exact Nat.le_trans (Nat.succ_le_succ ih)
          (eq_step (HnfAut.st_lt b) (HnfAut.st_lt e) hd (HnfAut.st_lt c) hdis)
      · have ih := IH a c hac hac'
        have hd := dis_of_ne hR hq hac hac'
        by_cases hbe' : st b = st e
        · rw [hst, hsu, ← hbe', col (HnfAut.st_lt a) (HnfAut.st_lt b),
            col (HnfAut.st_lt c) (HnfAut.st_lt b)] at hdis ⊢
          exact Nat.le_trans (Nat.succ_le_succ ih)
            (ep_step (HnfAut.st_lt a) (HnfAut.st_lt c) hd (cls_lt (HnfAut.st_lt b)).1 hdis)
        · have ih₂ := IH b e hbe hbe'
          have hs := sig_ge (HnfAut.st_lt b) (HnfAut.st_lt e) (dis_of_ne hR hq hbe hbe')
          rw [hst, hsu, col (HnfAut.st_lt a) (HnfAut.st_lt b), col (HnfAut.st_lt c) (HnfAut.st_lt e)] at hdis ⊢
          have hP := d_step (HnfAut.st_lt a) (HnfAut.st_lt c) hd (cls_lt (HnfAut.st_lt b)).1
            (cls_lt (HnfAut.st_lt e)).1 hdis
          have hm : k ≤ min (rk (st a) (st c)) (sig (cls (st b)) (cls (st e))) :=
            Nat.le_min.mpr ⟨ih, Nat.le_trans ih₂ hs⟩
          exact Nat.le_trans (Nat.succ_le_succ hm) hP

/-- every disagreeing `R`-pair has rank `≥ k`, for every `k`. -/
theorem rank_ge (hR : HnfBisim R) (hq : ∀ t, KFree t → NoHnf t → st t = 34) :
    ∀ (k : Nat) (t u : Term), R t u → st t ≠ st u → k ≤ rk (st t) (st u) := by
  intro k
  induction k with
  | zero => intro _ _ _ _; exact Nat.zero_le _
  | succ k ih =>
    intro t u h hne
    exact rank_level hR hq k ih (leafCount t) t t u (Nat.le_refl _) (hR.kfree t u h).1 (Steps.refl t) h hne

/-- **hnf-bisimilar K-free terms have the same BEKW state** [kernel], given that K-free no-hnf terms are in state
34 (`hq`, the no-hnf half of Q10). -/
theorem states_eq_of_bisim (hR : HnfBisim R) (hq : ∀ t, KFree t → NoHnf t → st t = 34) {t u : Term}
    (h : R t u) : st t = st u := by
  by_cases hne : st t = st u
  · exact hne
  · have h4 := rank_ge hR hq 4 t u h hne
    have h3 := rk_bound (HnfAut.st_lt t) (HnfAut.st_lt u) (dis_of_ne hR hq h hne)
    omega

/-- **C91** [kernel, modulo `q10_iff`'s hypotheses: the hnf oracle `O`, top termination `htop` (Waldmann 1998),
BEKW Theorem 14 `h14` (Waldmann 2000)]: hnf-bisimilar K-free terms have the same BEKW
state; applied at every pair of corresponding nodes, their state labellings agree (deep equality). The kernel result is
over hnf bisimulations; the link "INF-equal ⇒ hnf-bisimilar" (hence INF-equal ⇒ deep-equal) is [paper]. -/
theorem c91 (O : HnfOracle) (htop : TopTerm) (h14 : ∀ t, KFree t → ¬ ArgSpiral t) (hR : HnfBisim R)
    {t u : Term} (h : R t u) : st t = st u :=
  states_eq_of_bisim hR (fun _ hk hn => Q10.q10_terms O htop h14 hk hn) h

-- ## Consistency witness

/-- K-free literal hnf trees (= K-free normal forms). -/
inductive Lit : Term → Prop
  | S : Lit Term.S
  | S1 {a : Term} : Lit a → Lit (app Term.S a)
  | S2 {a b : Term} : Lit a → Lit b → Lit (app (app Term.S a) b)

theorem Lit.kfree {t : Term} (h : Lit t) : KFree t := by
  induction h with
  | S => exact .S
  | S1 _ ih => exact .app .S ih
  | S2 _ _ iha ihb => exact .app (.app .S iha) ihb

/-- K-free terms with a common normal-form reduct. -/
def NFRel (t u : Term) : Prop := KFree t ∧ KFree u ∧ ∃ v, Lit v ∧ (t ⟶* v) ∧ (u ⟶* v)

theorem NFRel.refl {v : Term} (h : Lit v) : NFRel v v := ⟨h.kfree, h.kfree, v, h, Steps.refl _, Steps.refl _⟩

/-- **Consistency witness** for `HnfBisim`. -/
theorem HnfBisim.witness : HnfBisim NFRel where
  kfree := fun _ _ h => ⟨h.1, h.2.1⟩
  step := by
    rintro t u ⟨_, _, v, hv, ht, hu⟩
    cases hv with
    | S => exact Or.inr (Or.inl ⟨ht, hu⟩)
    | S1 ha => exact Or.inr (Or.inr (Or.inl ⟨_, _, ht, hu, NFRel.refl ha⟩))
    | S2 ha hb => exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, ht, hu, NFRel.refl ha, NFRel.refl hb⟩))

/-- the witness relates distinct terms: `S S S S` and its normal form `S S (S S)`. -/
theorem witness_ctl : NFRel (app (app (app S S) S) S) (app (app S S) (app S S)) ∧
    app (app (app S S) S) S ≠ app (app S S) (app S S) :=
  ⟨⟨.app (.app (.app .S .S) .S) .S, .app (.app .S .S) (.app .S .S), _, .S2 .S (.S1 .S),
    Steps.tail (Step.S_red S S S) (Steps.refl _), Steps.refl _⟩, by decide⟩

/-- `S (S S S) S (S S S)`: in state 34, so without hnf. -/
def X34 : Term := app (app (app S (app (app S S) S)) S) (app (app S S) S)

theorem st_X34 : st X34 = 34 := by decide
theorem st_X34S : st (app X34 S) = 34 := by decide

/-- the pair `(X, X S)`. -/
def R2 (t u : Term) : Prop := t = X34 ∧ u = app X34 S

/-- **A second `HnfBisim` witness** (Stage 554 review n1): it relates two distinct no-hnf terms, `X` and `X S`,
where the rank argument is not needed (no hypotheses: `HnfAut.noHnf_of_st`). -/
theorem bisim_R2 : HnfBisim R2 where
  kfree := by
    rintro t u ⟨rfl, rfl⟩
    exact ⟨kFree_iff.mp rfl, kFree_iff.mp rfl⟩
  step := by
    rintro t u ⟨rfl, rfl⟩
    exact Or.inl ⟨HnfAut.noHnf_of_st (kFree_iff.mp rfl) st_X34, HnfAut.noHnf_of_st (kFree_iff.mp rfl) st_X34S⟩

end C91
