import CombinatorCalculusPlayground.Universality.Certificates
import CombinatorCalculusPlayground.Universality.HnfAut
import CombinatorCalculusPlayground.Universality.HnfSep

/-!
# Stage 598: R33 conflict paths in the kernel — (S1) of route T

R33 (`docs/rta97-r33-recon-2026-12-08.md` §2) separates two K-free terms whose separation signatures differ: the first
disagreement is a finite path `(B j | A P)* · (st | arity)`, and R33 observed that such a path "IS a nested instance of
the kernel schema". This module makes that a kernel theorem.

* `CPath t u` — the conflict-path relation, one constructor per schema lemma, each with that lemma's hypotheses:
  * `CPath.stNe` (leaf `st`) — `HnfAut.not_joinable_of_st_ne`: K-free sides in different BEKW states;
  * `CPath.arity` (leaf `arity`) — `not_joinable_hnf_arity` (`Certificates.lean`): the sides reduce to `S`-hnfs of
    different arity;
  * `CPath.hnfArg` (step `B j`) — `HnfSep.not_joinable_hnf_args`: K-free sides reduce to `S`-hnfs of one arity
    (≤ 2) and the `j`-th arguments are on a conflict path;
  * `CPath.outer` (step `A P`) — `HnfSep.not_joinable_of_outer_st34`: K-free sides reduce to spines `H·xs`,
    `H'·ys` with `st H = st H' = 34` and the `i`-th arguments from the outside are on a conflict path.
* `not_joinable` — **R33's "every conflict path is a witness" [kernel]**: `CPath t u → ¬ Joinable t u`, by induction
  on the path; `not_conv` — the same for conversion (`conv_iff_joinable`, i.e. Church–Rosser).
* `checkPath` — a Boolean checker of a `PathCert` (the path with its recorded head-step counts), and `check_sound`:
  `checkPath c t u = true → CPath t u`. Four instances certified by `decide`: separated by state (`cp_inst_st`), by
  arity (`cp_inst_arity`), through a `B` step (`cp_inst_hnfArg`), through an `A` step (`cp_inst_outer`).

**Not claimed: the converse** (every non-joinable K-free pair has a conflict path). It is not in R33 as a claim; R33
§0 gives evidence against it: the kernel C30 counterexample pair (17 / 20 leaves) has EQUAL signatures at every
configuration tried, so no conflict path was found for it. That is [paper, evidence], not a theorem; non-joinable
pairs of equal total signature are stratum (S3) of route T.
-/

open Term

namespace ConflictPath
open HnfAut

/-- **R33 conflict paths** `(B j | A P)* · (st | arity)`: one constructor per kernel separation lemma, with that
lemma's hypotheses (the recursive premise replaces the lemma's non-joinability hypothesis on the paired items). -/
inductive CPath : Term → Term → Prop
  /-- leaf `st` (`HnfAut.not_joinable_of_st_ne`). -/
  | stNe {t u : Term} (ht : KFree t) (hu : KFree u) (hne : st t ≠ st u) : CPath t u
  /-- leaf `arity` (`not_joinable_hnf_arity`, transported along the reductions). -/
  | arity {t u : Term} {as bs : List Term} (ht : t ⟶* apps S as) (hu : u ⟶* apps S bs) (hl : as.length ≤ 2)
      (hl' : bs.length ≤ 2) (hne : as.length ≠ bs.length) : CPath t u
  /-- step `B j` (`HnfSep.not_joinable_hnf_args`). -/
  | hnfArg {t u c e : Term} {as bs : List Term} {j : Nat} (hkt : KFree t) (hku : KFree u) (ht : t ⟶* apps S as)
      (hu : u ⟶* apps S bs) (hl : as.length ≤ 2) (hlen : as.length = bs.length) (hc : as[j]? = some c)
      (he : bs[j]? = some e) (p : CPath c e) : CPath t u
  /-- step `A P` (`HnfSep.not_joinable_of_outer_st34`). -/
  | outer {t u H H' a b : Term} {xs ys : List Term} {i : Nat} (hkt : KFree t) (hku : KFree u)
      (ht : t ⟶* apps H xs) (hu : u ⟶* apps H' ys) (hH : st H = 34) (hH' : st H' = 34)
      (ha : xs.reverse[i]? = some a) (hb : ys.reverse[i]? = some b) (p : CPath a b) : CPath t u

/-- **Every conflict path is a witness** [kernel] (R33 §2, "that path IS a nested instance of the kernel schema"):
by induction on the path, each constructor is discharged by its schema lemma. -/
theorem not_joinable {t u : Term} (h : CPath t u) : ¬ Joinable t u := by
  induction h with
  | stNe ht hu hne => exact not_joinable_of_st_ne ht hu hne
  | arity ht hu hl hl' hne =>
    exact fun hj => not_joinable_hnf_arity hl hl' hne
      (((Joinable.of_steps ht).symm.trans hj).trans (Joinable.of_steps hu))
  | hnfArg hkt hku ht hu hl hlen hc he _ ih =>
    exact HnfSep.not_joinable_hnf_args hkt hku ht hu hl hlen hc he fun _ _ => ih
  | outer hkt hku ht hu hH hH' ha hb _ ih =>
    exact HnfSep.not_joinable_of_outer_st34 hkt hku ht hu hH hH' ha hb fun _ _ => ih

/-- A conflict path also refutes conversion (`conv_iff_joinable`: Church–Rosser). -/
theorem not_conv {t u : Term} (h : CPath t u) : ¬ RS.SK.Conv t u :=
  fun hc => not_joinable h (conv_iff_joinable.mp hc)

/-! ## A Boolean checker over recorded head-step data -/

/-- A conflict path with its recorded data: head-step counts `n`, `m` for the two sides, the argument index `j`
(from the inside, `B`) or `i` (from the outside, `A`). -/
inductive PathCert
  | st
  | arity (n m : Nat)
  | hnfArg (n m j : Nat) (c : PathCert)
  | outer (n m i : Nat) (c : PathCert)

/-- the arguments of an `S`-hnf (`S`, `S a`, `S a b`). -/
def hnfArgs : Term → Option (List Term)
  | .S => some []
  | .app .S a => some [a]
  | .app (.app .S a) b => some [a, b]
  | _ => none

/-- `splitOuter i t = some (H, xs)`: `t = H·xs` with `xs` the `i + 1` outermost arguments. -/
def splitOuter : Nat → Term → Option (Term × List Term)
  | 0, .app f x => some (f, [x])
  | n + 1, .app f x => (splitOuter n f).map fun p => (p.1, p.2 ++ [x])
  | _, _ => none

/-- the hnf argument lists after `n` resp. `m` head steps. -/
def hnfPair (n m : Nat) (t u : Term) : Option (List Term × List Term) := do
  let t' ← headStepsN n t
  let u' ← headStepsN m u
  let as ← hnfArgs t'
  let bs ← hnfArgs u'
  pure (as, bs)

/-- the outer splits after `n` resp. `m` head steps. -/
def outerPair (n m i : Nat) (t u : Term) : Option ((Term × List Term) × (Term × List Term)) := do
  let t' ← headStepsN n t
  let u' ← headStepsN m u
  let p ← splitOuter i t'
  let q ← splitOuter i u'
  pure (p, q)

/-- the checker. -/
def checkPath : PathCert → Term → Term → Bool
  | .st, t, u => kFree t && kFree u && st t != st u
  | .arity n m, t, u =>
    match hnfPair n m t u with
    | some (as, bs) => as.length != bs.length
    | none => false
  | .hnfArg n m j c, t, u =>
    kFree t && kFree u &&
    match hnfPair n m t u with
    | some (as, bs) =>
      as.length == bs.length &&
      match as[j]?, bs[j]? with
      | some c', some e' => checkPath c c' e'
      | _, _ => false
    | none => false
  | .outer n m i c, t, u =>
    kFree t && kFree u &&
    match outerPair n m i t u with
    | some ((H, xs), (H', ys)) =>
      st H == 34 && st H' == 34 &&
      match xs.reverse[i]?, ys.reverse[i]? with
      | some a, some b => checkPath c a b
      | _, _ => false
    | none => false

theorem hnfArgs_sound {t : Term} {as : List Term} (h : hnfArgs t = some as) : t = apps S as ∧ as.length ≤ 2 := by
  unfold hnfArgs at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp

theorem apps_append_single (H x : Term) : ∀ xs : List Term, apps H (xs ++ [x]) = app (apps H xs) x := by
  intro xs
  induction xs generalizing H with
  | nil => rfl
  | cons y ys ih => exact ih (app H y)

theorem splitOuter_sound {i : Nat} {t H : Term} {xs : List Term} (h : splitOuter i t = some (H, xs)) :
    t = apps H xs := by
  induction i generalizing t H xs with
  | zero =>
    cases t with
    | app f x =>
      simp only [splitOuter, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | _ => simp [splitOuter] at h
  | succ n ih =>
    cases t with
    | app f x =>
      simp only [splitOuter, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨H₀, ys⟩, hp, rfl, rfl⟩ := h
      rw [apps_append_single, ← ih hp]
    | _ => simp [splitOuter] at h

theorem hnfPair_sound {n m : Nat} {t u : Term} {as bs : List Term} (h : hnfPair n m t u = some (as, bs)) :
    (t ⟶* apps S as) ∧ (u ⟶* apps S bs) ∧ as.length ≤ 2 ∧ bs.length ≤ 2 := by
  simp only [hnfPair, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨t', ht, u', hu, as', ha, bs', hb, rfl, rfl⟩ := h
  obtain ⟨rfl, hl⟩ := hnfArgs_sound ha
  obtain ⟨rfl, hl'⟩ := hnfArgs_sound hb
  exact ⟨(headStepsN_sound ht).steps, (headStepsN_sound hu).steps, hl, hl'⟩

theorem outerPair_sound {n m i : Nat} {t u H H' : Term} {xs ys : List Term}
    (h : outerPair n m i t u = some ((H, xs), (H', ys))) : (t ⟶* apps H xs) ∧ (u ⟶* apps H' ys) := by
  simp only [outerPair, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨t', ht, u', hu, p, hp, q, hq, rfl, rfl⟩ := h
  rw [← splitOuter_sound hp, ← splitOuter_sound hq]
  exact ⟨(headStepsN_sound ht).steps, (headStepsN_sound hu).steps⟩

/-- **The checker is sound** [kernel]: an accepted certificate is a conflict path (so, by `not_joinable`, a
non-joinability witness). -/
theorem check_sound : ∀ {c : PathCert} {t u : Term}, checkPath c t u = true → CPath t u
  | .st, t, u, h => by
    simp only [checkPath, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact CPath.stNe (kFree_iff.mp h.1.1) (kFree_iff.mp h.1.2) h.2
  | .arity n m, t, u, h => by
    simp only [checkPath] at h
    split at h
    · rename_i as bs hp
      obtain ⟨ht, hu, hl, hl'⟩ := hnfPair_sound hp
      exact CPath.arity ht hu hl hl' (by simpa [bne_iff_ne] using h)
    · simp at h
  | .hnfArg n m j c, t, u, h => by
    simp only [checkPath, Bool.and_eq_true] at h
    obtain ⟨⟨hkt, hku⟩, h⟩ := h
    split at h
    · rename_i as bs hp
      obtain ⟨ht, hu, hl, _⟩ := hnfPair_sound hp
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hlen, h⟩ := h
      split at h
      · rename_i c' e' hc he
        exact CPath.hnfArg (kFree_iff.mp hkt) (kFree_iff.mp hku) ht hu hl hlen hc he (check_sound h)
      · simp at h
    · simp at h
  | .outer n m i c, t, u, h => by
    simp only [checkPath, Bool.and_eq_true] at h
    obtain ⟨⟨hkt, hku⟩, h⟩ := h
    split at h
    · rename_i H xs H' ys hp
      obtain ⟨ht, hu⟩ := outerPair_sound hp
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hH, hH'⟩, h⟩ := h
      split at h
      · rename_i a b ha hb
        exact CPath.outer (kFree_iff.mp hkt) (kFree_iff.mp hku) ht hu hH hH' ha hb (check_sound h)
      · simp at h
    · simp at h

/-- A checked certificate refutes joinability. -/
theorem check_not_joinable {c : PathCert} {t u : Term} (h : checkPath c t u = true) : ¬ Joinable t u :=
  not_joinable (check_sound h)

/-! ## Instances (certificates from a small search over K-free terms of ≤ 10 leaves; every check by `decide`) -/

/-- **Leaf `st`**: `S (S (S (S S)))` (state 4) and `S (S (S S S))` (state 8). -/
theorem cp_inst_st :
    ¬ Joinable (.app S (.app S (.app S (.app S S)))) (.app S (.app S (.app (.app S S) S))) :=
  check_not_joinable (c := .st) (by decide)

/-- **Leaf `arity`**: `S (S (S S))` is an hnf of arity 1; `S S S S` reaches the arity-2 hnf `S S (S S)` in one head
step. -/
theorem cp_inst_arity :
    ¬ Joinable (.app S (.app S (.app S S))) (.app (.app (.app S S) S) S) :=
  check_not_joinable (c := .arity 0 1) (by decide)

/-- **Step `B 1` then leaf `st`**: `S S S (S (S S))` and `S (S S) S (S S)` are both in state 20 and reach arity-2
`S`-hnfs (after 1 resp. 2 head steps) whose arguments at index 1 differ in state. -/
theorem cp_inst_hnfArg :
    ¬ Joinable (.app (.app (.app S S) S) (.app S (.app S S))) (.app (.app (.app S (.app S S)) S) (.app S S)) :=
  check_not_joinable (c := .hnfArg 1 2 1 .st) (by decide)

/-- **Step `A` (outermost argument) then leaf `st`**: `S (S S S) S (S S S) S` and `S (S S S) S (S S S) (S S)` are
both in state 34 with the common prefix `S (S S S) S (S S S)` in state 34; their outermost arguments `S` and `S S`
differ in state. -/
theorem cp_inst_outer :
    ¬ Joinable (.app (.app (.app (.app S (.app (.app S S) S)) S) (.app (.app S S) S)) S)
      (.app (.app (.app (.app S (.app (.app S S) S)) S) (.app (.app S S) S)) (.app S S)) :=
  check_not_joinable (c := .outer 0 0 0 .st) (by decide)

/-- the `B` instance as a conflict path, with both sides in one state (so a leaf alone does not separate them). -/
theorem cp_inst_hnfArg_path :
    CPath (.app (.app (.app S S) S) (.app S (.app S S))) (.app (.app (.app S (.app S S)) S) (.app S S)) ∧
      st (.app (.app (.app S S) S) (.app S (.app S S))) = 20 ∧
      st (.app (.app (.app S (.app S S)) S) (.app S S)) = 20 :=
  ⟨check_sound (c := .hnfArg 1 2 1 .st) (by decide), by decide, by decide⟩

end ConflictPath
