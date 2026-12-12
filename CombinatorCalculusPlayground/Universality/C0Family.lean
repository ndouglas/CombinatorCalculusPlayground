import CombinatorCalculusPlayground.Universality.TowerFamily

open Term TreeAut

set_option Elab.async false

namespace C0Family

-- ## Pair family expressions

/-- Pair family expressions: regular sets of term pairs `(t, u)` built by synchronized application. `leaf t u` is the
single pair; `app f x` applies members of `f` to members of `x` on both sides; `iterL g e C` is `g (g (… x))` and
`iterR g e C` is `x g g …` (any number `n ≥ 0` of layers, the same `n` on both sides) over members `x` of `e`; `alt`
is a union. `C` is the claimed invariant collection of the star (checked by `ok`, never trusted). -/
inductive PExp : Type
  | leaf (t u : Term)
  | app (f x : PExp)
  | iterL (g : Term) (e : PExp) (C : List (List Nat × List Nat))
  | iterR (g : Term) (e : PExp) (C : List (List Nat × List Nat))
  | alt (e₁ e₂ : PExp)

/-- The members of a pair family expression. -/
inductive Mem : PExp → Term → Term → Prop
  | leaf {t u : Term} : Mem (.leaf t u) t u
  | app {f x : PExp} {t u t' u' : Term} : Mem f t u → Mem x t' u' → Mem (.app f x) (app t t') (app u u')
  | iterL₀ {g : Term} {e : PExp} {C} {t u : Term} : Mem e t u → Mem (.iterL g e C) t u
  | iterLs {g : Term} {e : PExp} {C} {t u : Term} : Mem (.iterL g e C) t u → Mem (.iterL g e C) (app g t) (app g u)
  | iterR₀ {g : Term} {e : PExp} {C} {t u : Term} : Mem e t u → Mem (.iterR g e C) t u
  | iterRs {g : Term} {e : PExp} {C} {t u : Term} : Mem (.iterR g e C) t u → Mem (.iterR g e C) (app t g) (app u g)
  | alt₁ {e₁ e₂ : PExp} {t u : Term} : Mem e₁ t u → Mem (.alt e₁ e₂) t u
  | alt₂ {e₁ e₂ : PExp} {t u : Term} : Mem e₂ t u → Mem (.alt e₁ e₂) t u

/-- `g` applied `n` times on the left: `iterLT g n x = g (g (… x))`. -/
def iterLT (g : Term) : Nat → Term → Term
  | 0, x => x
  | n + 1, x => app g (iterLT g n x)

/-- `g` applied `n` times on the right: `iterRT g n x = x g g … g`. -/
def iterRT (g : Term) : Nat → Term → Term
  | 0, x => x
  | n + 1, x => app (iterRT g n x) g

theorem Mem.iterL {g : Term} {e : PExp} {C} {t u : Term} (h : Mem e t u) :
    ∀ n, Mem (.iterL g e C) (iterLT g n t) (iterLT g n u)
  | 0 => .iterL₀ h
  | n + 1 => .iterLs (Mem.iterL h n)

theorem Mem.iterR {g : Term} {e : PExp} {C} {t u : Term} (h : Mem e t u) :
    ∀ n, Mem (.iterR g e C) (iterRT g n t) (iterRT g n u)
  | 0 => .iterR₀ h
  | n + 1 => .iterRs (Mem.iterR h n)

-- ## Run sets as an exact (determinized) abstraction

/-- The run set of an application from the run sets of its parts (as `Aut.runs` computes it). -/
def appR (A : Aut) (R₁ R₂ : List Nat) : List Nat :=
  R₁.flatMap fun a => R₂.flatMap fun b => lookupR b (A.row a)

/-- `Rep A t R`: the states of `t` are exactly the members of `R`. -/
def Rep (A : Aut) (t : Term) (R : List Nat) : Prop := ∀ q, Acc A t q ↔ q ∈ R

theorem rep_runs (A : Aut) (t : Term) : Rep A t (A.runs t) := fun _ => TowerFamily.acc_iff_runs

theorem rep_app {A : Aut} {t u : Term} {R₁ R₂ : List Nat} (h₁ : Rep A t R₁) (h₂ : Rep A u R₂) :
    Rep A (app t u) (appR A R₁ R₂) := by
  intro q
  simp only [appR, List.mem_flatMap, mem_lookupR]
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, hm⟩ := h.app_inv
    exact ⟨a, (h₁ a).1 ha, b, (h₂ b).1 hb, hm⟩
  · rintro ⟨a, ha, b, hb, hm⟩
    exact .node ((h₁ a).2 ha) ((h₂ b).2 hb) hm

/-- Boolean set equality of state lists. -/
def seteq (R R' : List Nat) : Bool := R.all (fun q => memN q R') && R'.all (fun q => memN q R)

theorem rep_seteq {A : Aut} {t : Term} {R R' : List Nat} (h : Rep A t R) (hs : seteq R R' = true) : Rep A t R' := by
  simp only [seteq, Bool.and_eq_true, List.all_eq_true] at hs
  intro q
  rw [h q]
  exact ⟨fun hq => memN_sound (hs.1 q hq), fun hq => memN_sound (hs.2 q hq)⟩

/-- `RepP A t u p`: `p.1` is the run set of `t` and `p.2` that of `u`. -/
def RepP (A : Aut) (t u : Term) (p : List Nat × List Nat) : Prop := Rep A t p.1 ∧ Rep A u p.2

/-- `C` contains a pair set-equal to `p`. -/
def covers (C : List (List Nat × List Nat)) (p : List Nat × List Nat) : Bool :=
  C.any fun c => seteq p.1 c.1 && seteq p.2 c.2

theorem covers_sound {A : Aut} {t u : Term} {C : List (List Nat × List Nat)} {p : List Nat × List Nat}
    (h : RepP A t u p) (hc : covers C p = true) : ∃ c ∈ C, RepP A t u c := by
  obtain ⟨c, hc, he⟩ := List.any_eq_true.1 hc
  simp only [Bool.and_eq_true] at he
  exact ⟨c, hc, rep_seteq h.1 he.1, rep_seteq h.2 he.2⟩

/-- The pair map of one application layer. -/
def appP (A : Aut) (p q : List Nat × List Nat) : List Nat × List Nat := (appR A p.1 q.1, appR A p.2 q.2)

/-- The abstract value: a collection of run-set pairs, one of which is exact for each member. -/
def coll (A : Aut) : PExp → List (List Nat × List Nat)
  | .leaf t u => [(A.runs t, A.runs u)]
  | .app f x => (coll A f).flatMap fun p => (coll A x).map fun q => appP A p q
  | .iterL _ _ C => C
  | .iterR _ _ C => C
  | .alt e₁ e₂ => coll A e₁ ++ coll A e₂

/-- The local checks: every star's collection contains its base collection and is closed under its layer. -/
def ok (A : Aut) : PExp → Bool
  | .leaf _ _ => true
  | .app f x => ok A f && ok A x
  | .iterL g e C => ok A e && (coll A e).all (covers C) &&
      C.all fun p => covers C (appP A (A.runs g, A.runs g) p)
  | .iterR g e C => ok A e && (coll A e).all (covers C) &&
      C.all fun p => covers C (appP A p (A.runs g, A.runs g))
  | .alt e₁ e₂ => ok A e₁ && ok A e₂

/-- **Soundness of the abstraction**: every member has its exact run-set pair in the collection. -/
theorem mem_coll {A : Aut} {e : PExp} {t u : Term} (hm : Mem e t u) (hok : ok A e = true) :
    ∃ p ∈ coll A e, RepP A t u p := by
  induction hm with
  | leaf => exact ⟨_, List.mem_singleton_self _, rep_runs A _, rep_runs A _⟩
  | app _ _ ihf ihx =>
    simp only [ok, Bool.and_eq_true] at hok
    obtain ⟨p, hp, hpr⟩ := ihf hok.1
    obtain ⟨q, hq, hqr⟩ := ihx hok.2
    refine ⟨appP A p q, ?_, rep_app hpr.1 hqr.1, rep_app hpr.2 hqr.2⟩
    simp only [coll, List.mem_flatMap, List.mem_map]
    exact ⟨p, hp, q, hq, rfl⟩
  | iterL₀ _ ih =>
    simp only [ok, Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨p, hp, hpr⟩ := ih hok.1.1
    exact covers_sound hpr (hok.1.2 p hp)
  | @iterLs g _ _ _ _ _ ih =>
    have hok' := hok
    simp only [ok, Bool.and_eq_true, List.all_eq_true] at hok'
    obtain ⟨p, hp, hpr⟩ := ih hok
    exact covers_sound ⟨rep_app (rep_runs A g) hpr.1, rep_app (rep_runs A g) hpr.2⟩ (hok'.2 p hp)
  | iterR₀ _ ih =>
    simp only [ok, Bool.and_eq_true, List.all_eq_true] at hok
    obtain ⟨p, hp, hpr⟩ := ih hok.1.1
    exact covers_sound hpr (hok.1.2 p hp)
  | @iterRs g _ _ _ _ _ ih =>
    have hok' := hok
    simp only [ok, Bool.and_eq_true, List.all_eq_true] at hok'
    obtain ⟨p, hp, hpr⟩ := ih hok
    exact covers_sound ⟨rep_app hpr.1 (rep_runs A g), rep_app hpr.2 (rep_runs A g)⟩ (hok'.2 p hp)
  | alt₁ _ ih =>
    simp only [ok, Bool.and_eq_true] at hok
    obtain ⟨p, hp, hpr⟩ := ih hok.1
    exact ⟨p, List.mem_append_left _ hp, hpr⟩
  | alt₂ _ ih =>
    simp only [ok, Bool.and_eq_true] at hok
    obtain ⟨p, hp, hpr⟩ := ih hok.2
    exact ⟨p, List.mem_append_right _ hp, hpr⟩

/-- Boolean: every pair of the collection has a state pair outside `reach`. -/
def sepP (A : Aut) (C : List (List Nat × List Nat)) : Bool :=
  C.all fun p => p.1.any fun a => p.2.any fun b => !memP a b A.reach

/-- **The family schema.** A checked automaton and a checked family expression whose collection is separated: no
member pair is joinable. -/
theorem not_joinable_of_pexp {A : Aut} (hc : A.check = true) {e : PExp} (hok : ok A e = true)
    (hs : sepP A (coll A e) = true) {t u : Term} (hm : Mem e t u) : ¬ Joinable t u := by
  obtain ⟨p, hp, h₁, h₂⟩ := mem_coll hm hok
  have h := List.all_eq_true.1 hs p hp
  obtain ⟨a, ha, h⟩ := List.any_eq_true.1 h
  obtain ⟨b, hb, h⟩ := List.any_eq_true.1 h
  simp only [Bool.not_eq_true'] at h
  exact not_joinable_of_cert hc ((h₁ a).2 ha) ((h₂ b).2 hb) (Aut.not_mem_reach h)

end C0Family

namespace C0Family

theorem iterLT_add (g : Term) (d n : Nat) (x : Term) : iterLT g (d + n) x = iterLT g d (iterLT g n x) := by
  induction d with
  | zero => rw [Nat.zero_add]; rfl
  | succ d ih => rw [Nat.succ_add]; exact congrArg (app g) ih

theorem iterRT_add (g : Term) (d n : Nat) (x : Term) : iterRT g (d + n) x = iterRT g d (iterRT g n x) := by
  induction d with
  | zero => rw [Nat.zero_add]; rfl
  | succ d ih => rw [Nat.succ_add]; exact congrArg (fun y => app y g) ih

theorem tow_eq (k : Nat) (z : Term) : TowerFamily.tow k z = iterLT S k z := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (app S) ih

-- ## Row-indexed common-pair sets (a cheaper kernel check than `Aut.reachClosed`'s pair list)

/-- The row-indexed common-pair set: `b ∈ rrow rr a` stands for `(a, b) ∈ reach`. -/
def rrow (rr : List (List Nat)) (a : Nat) : List Nat := rr.getD a []

/-- The closure condition of `reachClosed` for one common pair `(a, a')`. -/
def pairOK (A : Aut) (rr : List (List Nat)) (a a' : Nat) : Bool :=
  (A.row a).all fun (b, r) => (A.row a').all fun (b', r') => !memN b' (rrow rr b) || memN r' (rrow rr r)

/-- `pairOK` over every row of `rr`, the row index running from `a`. -/
def rcGo (A : Aut) (rr : List (List Nat)) : Nat → List (List Nat) → Bool
  | _, [] => true
  | a, row :: rest => row.all (pairOK A rr a) && rcGo A rr (a + 1) rest

/-- `rr` contains `(sv, sv)` and is closed under paired transitions (as `Aut.reachClosed`, row-indexed). -/
def reachClosedR (A : Aut) (rr : List (List Nat)) : Bool := memN A.sv (rrow rr A.sv) && rcGo A rr 0 rr

theorem rcGo_sound {A : Aut} {rr : List (List Nat)} :
    ∀ {L : List (List Nat)} {a : Nat}, rcGo A rr a L = true →
      ∀ (i : Nat) {a' : Nat}, a' ∈ L.getD i [] → pairOK A rr (a + i) a' = true
  | [], _, _, i, _, h => by simp at h
  | row :: rest, a, h, i, a', hm => by
    simp only [rcGo, Bool.and_eq_true, List.all_eq_true] at h
    cases i with
    | zero => exact h.1 a' hm
    | succ i =>
      have := rcGo_sound h.2 i (a' := a') (by simpa using hm)
      rwa [Nat.add_succ, ← Nat.succ_add]

/-- A term in `q` and in `q'` gives `q' ∈ rrow rr q`. -/
theorem pair_mem_rr {A : Aut} {rr : List (List Nat)} (hr : reachClosedR A rr = true) {t : Term} {q q' : Nat}
    (h : Acc A t q) (h' : Acc A t q') : q' ∈ rrow rr q := by
  simp only [reachClosedR, Bool.and_eq_true] at hr
  induction h generalizing q' with
  | leaf => rw [h'.S_inv]; exact memN_sound hr.1
  | @node t u a b r _ _ hm iht ihu =>
    obtain ⟨a', b', ht', hu', hm'⟩ := h'.app_inv
    have hp := rcGo_sound hr.2 a (iht ht')
    rw [Nat.zero_add] at hp
    have c1 := List.all_eq_true.1 hp _ hm
    have c2 := List.all_eq_true.1 c1 _ hm'
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at c2
    rcases c2 with c2 | c2
    · rw [TowerFamily.memN_complete (ihu hu')] at c2; cases c2
    · exact memN_sound c2

/-- The certificate theorem with a row-indexed common-pair set. -/
theorem not_joinable_of_certR {A : Aut} {rr : List (List Nat)} (hc : A.closedS = true)
    (hr : reachClosedR A rr = true) {t u : Term} {q₁ q₂ : Nat} (ht : Acc A t q₁) (hu : Acc A u q₂)
    (hn : memN q₂ (rrow rr q₁) = false) : ¬ Joinable t u := by
  rintro ⟨w, htw, huw⟩
  have := pair_mem_rr hr (Acc.steps hc htw ht) (Acc.steps hc huw hu)
  rw [TowerFamily.memN_complete this] at hn; cases hn

/-- Boolean: every pair of the collection has a state pair outside the row-indexed common-pair set. -/
def sepR (rr : List (List Nat)) (C : List (List Nat × List Nat)) : Bool :=
  C.all fun p => p.1.any fun a => p.2.any fun b => !memN b (rrow rr a)

/-- **The family schema, row-indexed form.** -/
theorem not_joinable_of_pexpR {A : Aut} {rr : List (List Nat)} (hc : A.closedS = true)
    (hr : reachClosedR A rr = true) {e : PExp} (hok : ok A e = true) (hs : sepR rr (coll A e) = true) {t u : Term}
    (hm : Mem e t u) : ¬ Joinable t u := by
  obtain ⟨p, hp, h₁, h₂⟩ := mem_coll hm hok
  have h := List.all_eq_true.1 hs p hp
  obtain ⟨a, ha, h⟩ := List.any_eq_true.1 h
  obtain ⟨b, hb, h⟩ := List.any_eq_true.1 h
  simp only [Bool.not_eq_true'] at h
  exact not_joinable_of_certR hc hr ((h₁ a).2 ha) ((h₂ b).2 hb) h

end C0Family

-- BEGIN autG (generated by probes/stage487_c0gen.py --write; do not edit by hand)
namespace TreeAut

/-- The C0 five-parameter family automaton: Stage 472 / 473 family GF0.0 completion (generic watch of the
twin pair) seeded with `S^a (S^n (S^k z) (S^j S) S^m)` for (n, k, j, m, a) in (3, 2, 2, 0, 0) + [0, 3]⁵,
towers of more than two wrappers named as two, spines of more than two trailing `S` named as two; leaf
state `sv = 0`. 61 states and 243 transitions indexed by first state. The common-term set is
given row-indexed in `C0Family.autG_rr` (171 pairs; checked by `C0Family.reachClosedR`), so
`reach` is left empty here (one kernel `decide` of `Aut.reachClosed` over the 171-pair list peaks at 5.4 GB). -/
def autG : Aut where
  sv := 0
  trans := [
    [(0, 1), (0, 38), (0, 39), (0, 56), (1, 3), (2, 13), (3, 36), (3, 47), (3, 51), (4, 5), (6, 7), (7, 8), (8, 8), (8, 43), (8, 44), (8, 54), (10, 20), (11, 12), (15, 16), (16, 17), (17, 17), (17, 41), (17, 42), (17, 55), (19, 21), (20, 22), (21, 23), (22, 22), (23, 23), (24, 26), (25, 27), (26, 28), (27, 29), (28, 28), (29, 29), (30, 32), (31, 33), (32, 34), (33, 35), (34, 34), (35, 35), (36, 36), (36, 47), (36, 51), (46, 48), (47, 47), (48, 48), (50, 52), (51, 51), (52, 52), (54, 54), (55, 55)],  -- 0
    [(0, 2), (2, 11), (3, 47), (36, 47), (46, 48), (47, 47), (48, 48), (50, 52), (51, 51), (52, 52), (54, 54)],  -- 1
    [(0, 37), (3, 47), (3, 51), (8, 9), (17, 18), (36, 47), (36, 51), (46, 48), (48, 48), (50, 52), (52, 52), (54, 54), (55, 55)],  -- 2
    [(0, 4), (46, 46), (46, 48), (47, 47), (48, 48), (50, 50), (50, 52), (51, 51), (52, 52)],  -- 3
    [(3, 47), (36, 47), (46, 48), (48, 48), (54, 54)],  -- 4
    [(2, 6)],  -- 5
    [(3, 59), (36, 59), (46, 45), (46, 48), (48, 48), (54, 54)],  -- 6
    [(3, 48), (36, 48), (46, 45), (46, 48), (48, 48), (54, 54)],  -- 7
    [(3, 45), (3, 48), (36, 45), (36, 48), (46, 45), (46, 48), (48, 48), (54, 54)],  -- 8
    [(3, 10), (36, 10)],  -- 9
    [(0, 24)],  -- 10
    [(3, 51), (36, 51), (50, 52), (52, 52), (55, 55)],  -- 11
    [(14, 15)],  -- 12
    [(0, 14)],  -- 13
    [(3, 51), (36, 51), (50, 52), (52, 52), (55, 55)],  -- 14
    [(3, 58), (36, 58), (50, 49), (50, 52), (52, 52), (55, 55)],  -- 15
    [(3, 52), (36, 52), (50, 49), (50, 52), (52, 52), (55, 55)],  -- 16
    [(3, 49), (3, 52), (36, 49), (36, 52), (50, 49), (50, 52), (52, 52), (55, 55)],  -- 17
    [(3, 19), (36, 19)],  -- 18
    [(0, 25)],  -- 19
    [],  -- 20
    [],  -- 21
    [],  -- 22
    [],  -- 23
    [(0, 30)],  -- 24
    [(0, 31)],  -- 25
    [],  -- 26
    [],  -- 27
    [],  -- 28
    [],  -- 29
    [(0, 30)],  -- 30
    [(0, 31)],  -- 31
    [],  -- 32
    [],  -- 33
    [],  -- 34
    [],  -- 35
    [(46, 46), (46, 48), (47, 47), (48, 48), (50, 50), (50, 52), (51, 51), (52, 52)],  -- 36
    [(0, 37), (8, 9), (17, 18)],  -- 37
    [(39, 37), (40, 37), (53, 37)],  -- 38
    [(0, 40), (8, 44), (17, 42)],  -- 39
    [(0, 53), (8, 44), (17, 42)],  -- 40
    [(42, 18)],  -- 41
    [(3, 50), (36, 50)],  -- 42
    [(44, 9)],  -- 43
    [(3, 46), (36, 46)],  -- 44
    [(46, 10)],  -- 45
    [(46, 45), (46, 46), (46, 48), (48, 48)],  -- 46
    [(46, 48), (47, 47), (47, 59), (48, 46), (48, 48)],  -- 47
    [(46, 45), (46, 46), (46, 48), (48, 45), (48, 46), (48, 48)],  -- 48
    [(50, 19)],  -- 49
    [(50, 49), (50, 50), (50, 52), (52, 52)],  -- 50
    [(50, 52), (51, 51), (51, 58), (52, 50), (52, 52)],  -- 51
    [(50, 49), (50, 50), (50, 52), (52, 49), (52, 50), (52, 52)],  -- 52
    [(0, 53), (8, 44), (17, 42)],  -- 53
    [(3, 48), (36, 48), (46, 48), (48, 48), (54, 44), (54, 54)],  -- 54
    [(3, 52), (36, 52), (50, 52), (52, 52), (55, 42), (55, 55)],  -- 55
    [(0, 57), (8, 54), (17, 55), (56, 53), (56, 60), (57, 53), (57, 60), (60, 53), (60, 60)],  -- 56
    [(0, 60), (8, 54), (17, 55)],  -- 57
    [(52, 52)],  -- 58
    [(48, 48)],  -- 59
    [(0, 60), (8, 54), (17, 55)]  -- 60
  ]
  reach := []

end TreeAut

namespace C0Family

/-- The common-term set of `autG`, row-indexed: `b ∈ rrow autG_rr a` iff `(a, b)` is a common pair (the
closed pair set of the completion; Lean only checks that it is closed — minimality is never used). -/
def autG_rr : List (List Nat) := [
    [0],  -- 0
    [1, 38, 39, 56],  -- 1
    [2, 40, 57],  -- 2
    [3],  -- 3
    [4],  -- 4
    [5],  -- 5
    [6],  -- 6
    [7],  -- 7
    [8, 43, 44, 54],  -- 8
    [9, 44, 54],  -- 9
    [10, 45, 46, 48],  -- 10
    [11, 37, 53, 60],  -- 11
    [12],  -- 12
    [13],  -- 13
    [14],  -- 14
    [15],  -- 15
    [16],  -- 16
    [17, 41, 42, 55],  -- 17
    [18, 42, 55],  -- 18
    [19, 49, 50, 52],  -- 19
    [20, 48],  -- 20
    [21, 52],  -- 21
    [22, 48],  -- 22
    [23, 52],  -- 23
    [24],  -- 24
    [25],  -- 25
    [26],  -- 26
    [27],  -- 27
    [28],  -- 28
    [29],  -- 29
    [30],  -- 30
    [31],  -- 31
    [32],  -- 32
    [33],  -- 33
    [34],  -- 34
    [35],  -- 35
    [36, 47, 51],  -- 36
    [11, 37, 53, 60],  -- 37
    [1, 38, 39, 56],  -- 38
    [1, 38, 39, 56],  -- 39
    [2, 40, 57],  -- 40
    [17, 41, 42, 55],  -- 41
    [17, 18, 41, 42, 55],  -- 42
    [8, 43, 44, 54],  -- 43
    [8, 9, 43, 44, 54],  -- 44
    [10, 45, 46, 48],  -- 45
    [10, 45, 46, 48],  -- 46
    [36, 47, 51, 58, 59],  -- 47
    [10, 20, 22, 45, 46, 48],  -- 48
    [19, 49, 50, 52],  -- 49
    [19, 49, 50, 52],  -- 50
    [36, 47, 51, 58, 59],  -- 51
    [19, 21, 23, 49, 50, 52],  -- 52
    [11, 37, 53, 60],  -- 53
    [8, 9, 43, 44, 54],  -- 54
    [17, 18, 41, 42, 55],  -- 55
    [1, 38, 39, 56],  -- 56
    [2, 40, 57],  -- 57
    [47, 51, 58, 59],  -- 58
    [47, 51, 58, 59],  -- 59
    [11, 37, 53, 60]  -- 60
  ]

/-- Star 1, the chain `S^n` (layer `x ↦ x S`): its least layer-closed collection of run-set pairs. -/
def famG_C1 : List (List Nat × List Nat) := [([2, 40, 57], [2, 40, 57]), ([37, 53, 60], [37, 53, 60])]

/-- Star 2, the tower `S^k z` (layer `x ↦ S x`): its least layer-closed collection of run-set pairs. -/
def famG_C2 : List (List Nat × List Nat) := [([8], [17]), ([8, 43, 44, 54], [17, 41, 42, 55])]

/-- Star 3, the argument `S^j S` (layer `x ↦ S x`): its least layer-closed collection of run-set pairs. -/
def famG_C3 : List (List Nat × List Nat) := [([3], [3]), ([36, 47, 51], [36, 47, 51])]

/-- Star 4, the trailing `S^m` (layer `x ↦ x S`): its least layer-closed collection of run-set pairs. -/
def famG_C4 : List (List Nat × List Nat) := [([10, 46, 48], [19, 50, 52]), ([24], [25]), ([30], [31])]

/-- Star 5, the outer `S^a` (layer `x ↦ S x`): its least layer-closed collection of run-set pairs. -/
def famG_C5 : List (List Nat × List Nat) := [([10, 46, 48], [19, 50, 52]), ([20, 48], [21, 52]), ([22, 48], [23, 52]), ([24], [25]), ([26], [27]), ([28], [29]), ([30], [31]), ([32], [33]), ([34], [35])]

/-- Parameters `(n, k, j, m, a)` of the census / known frontier pairs in the family (`censusG_eq`). -/
def censusG : List (Nat × Nat × Nat × Nat × Nat) := [(3, 5, 2, 0, 0), (3, 3, 3, 0, 1), (3, 3, 3, 1, 0), (4, 3, 2, 0, 1), (3, 4, 3, 0, 0), (3, 3, 2, 2, 0), (4, 3, 2, 1, 0), (3, 4, 2, 0, 1), (3, 3, 2, 1, 1), (3, 3, 4, 0, 0), (4, 4, 2, 0, 0), (5, 3, 2, 0, 0), (3, 4, 2, 1, 0), (4, 3, 3, 0, 0), (3, 3, 2, 0, 2), (3, 3, 2, 0, 0), (3, 3, 2, 1, 0), (3, 3, 2, 0, 1), (3, 4, 2, 0, 0), (3, 3, 3, 0, 0), (4, 3, 2, 0, 0), (3, 2, 2, 0, 0), (3, 6, 2, 0, 0), (3, 7, 2, 0, 0), (3, 8, 2, 0, 0)]

end C0Family
-- END autG

namespace C0Family

open TowerFamily

theorem autG_closedS : autG.closedS = true := by decide +kernel

theorem autG_reachClosedR : reachClosedR autG autG_rr = true := by decide +kernel

-- ## The five-parameter family

/-- The left-associated chain `S^n = S S … S` (`n` leaves, `n ≥ 1`). -/
def chain (n : Nat) : Term := iterRT S (n - 1) S

/-- **The family** `G n k j m a z = S^a (S^n (S^k z) (S^j S) S^m)`: an outer tower of `a` wrappers, the chain prefix
`S^n`, the tower `S^k z` over the twin, the argument `S^j S` and `m` trailing `S` arguments. -/
def G (n k j m a : Nat) (z : Term) : Term :=
  tow a (iterRT S m (app (app (chain n) (tow k z)) (tow j S)))

/-- `(n, k, j, m, a) = (3, k, 2, 0, 0)` is TowerFamily's `fam z k`. -/
theorem G_fam (k : Nat) (z : Term) : G 3 k 2 0 0 z = fam z k := rfl

/-- `(3, 3, 2, 0, 0)` is the C30 pair `C₀[twin_i]`. -/
theorem G_t₁ : G 3 3 2 0 0 twin₁ = t₁ := rfl

theorem G_t₂ : G 3 3 2 0 0 twin₂ = t₂ := rfl

/-- The family as a pair family expression (stars in post-order C1 … C5). -/
def famG : PExp :=
  .iterL S (.iterR S (.app (.app (.iterR S (.leaf (chain 3) (chain 3)) famG_C1)
      (.iterL S (.leaf (tow 2 twin₁) (tow 2 twin₂)) famG_C2))
    (.iterL S (.leaf (tow 2 S) (tow 2 S)) famG_C3)) famG_C4) famG_C5

theorem famG_ok : ok autG famG = true := by decide +kernel

theorem famG_sep : sepR autG_rr (coll autG famG) = true := by decide +kernel

theorem mem_famG {n k j : Nat} (m a : Nat) (hn : 3 ≤ n) (hk : 2 ≤ k) (hj : 2 ≤ j) :
    Mem famG (G n k j m a twin₁) (G n k j m a twin₂) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hc : chain (n + 3) = iterRT S n (chain 3) := by
    simp only [chain]
    exact iterRT_add S n 2 S
  simp only [G, hc, tow_eq, iterLT_add]
  exact Mem.iterL (Mem.iterR (.app (.app (Mem.iterR .leaf n) (Mem.iterL .leaf k)) (Mem.iterL .leaf j)) m) a

/-- **The five-parameter C₀ family is not joinable**: for all `n ≥ 3`, `k ≥ 2`, `j ≥ 2`, `m`, `a`, the two twin
fillings of `S^a (S^n (S^k □) (S^j S) S^m)` have no common reduct — one kernel-checked automaton (`autG`). -/
theorem famG_not_joinable {n k j : Nat} (m a : Nat) (hn : 3 ≤ n) (hk : 2 ≤ k) (hj : 2 ≤ j) :
    ¬ Joinable (G n k j m a twin₁) (G n k j m a twin₂) :=
  not_joinable_of_pexpR autG_closedS autG_reachClosedR famG_ok famG_sep (mem_famG m a hn hk hj)

/-- By confluence, the members are not convertible. -/
theorem famG_not_conv {n k j : Nat} (m a : Nat) (hn : 3 ≤ n) (hk : 2 ≤ k) (hj : 2 ≤ j) :
    ¬ RS.SK.Conv (G n k j m a twin₁) (G n k j m a twin₂) :=
  fun h => famG_not_joinable m a hn hk hj (conv_iff_joinable.1 h)

/-- **Generalises TowerFamily** (`c30_family_not_joinable` is the slice `n = 3, j = 2, m = a = 0`). -/
theorem tower_family_via_G (k : Nat) (hk : 2 ≤ k) : ¬ Joinable (fam₁ k) (fam₂ k) := by
  simp only [fam₁, fam₂, fill_famCtx, ← G_fam]
  exact famG_not_joinable 0 0 (Nat.le_refl 3) hk (Nat.le_refl 2)

/-- The C30 pair is the member `(3, 3, 2, 0, 0)`. -/
theorem c30_via_G : ¬ Joinable t₁ t₂ := by
  rw [← G_t₁, ← G_t₂]
  exact famG_not_joinable 0 0 (by decide) (by decide) (by decide)

/-- Boolean: the parameter constraints `n ≥ 3`, `k ≥ 2`, `j ≥ 2`. -/
def paramsOK (p : Nat × Nat × Nat × Nat × Nat) : Bool :=
  Nat.ble 3 p.1 && Nat.ble 2 p.2.1 && Nat.ble 2 p.2.2.1

theorem censusG_params : censusG.all paramsOK = true := by decide +kernel

/-- **Census corollary**: every listed census / known frontier pair (`censusG`: 15 of R43's 50 census frontier
pairs, the C30 pair and 9 earlier known pairs) is not joinable. -/
theorem censusG_not_joinable : ∀ p ∈ censusG,
    ¬ Joinable (G p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 twin₁) (G p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 twin₂) := by
  intro p hp
  have h := List.all_eq_true.1 censusG_params p hp
  simp only [paramsOK, Bool.and_eq_true] at h
  exact famG_not_joinable _ _ (Nat.le_of_ble_eq_true h.1.1) (Nat.le_of_ble_eq_true h.1.2) (Nat.le_of_ble_eq_true h.2)

end C0Family
