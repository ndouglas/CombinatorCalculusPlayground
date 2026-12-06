--! # Stage 448: SClass — the F(j, b) family, its head-step identities, and NoHnf of `c S F`
-- N16's Theorem R (`docs/rta97-n16-recon-2026-12-05.md` §1.1) refutes C34: the convertibility class of
-- `F(0,0)` is not a regular tree language. This file holds its reduction ingredients.
--
-- **The family.** `c = S (S S) (S S)`, `T_n x = (S S)ⁿ x` (`T 0 x = x`, `T (n+1) x = S S (T n x)`),
-- `F j b = T_j c (T_{b+1} c) S`, `Φ_a X = S X (T_a c S X)`.
--
-- **The identities** (all head steps, generic in the indices and the arguments):
--   * P  : `T_{n+1} c S X ⟶ₕ² S X (T_n c S X)` (`P_head`);
--   * U1 : `F (j+1) b ⟶ₕ⁴ Φ_b (F j b)` (`U1_head`);
--   * U2 : `F 0 b ⟶ₕ⁵ Φ_{b+1} (F (b+1) (b+1))` (`U2_head`);
--   * W  : `c S X ⟶ₕ⁵ X W' (S X W')`, `W' = S (S S S) X` (`W_head`).
-- `⟶*` versions: `P`, `U1`, `U2`, `W`.
--
-- **NoHnf** (`noHnf_cSF`). Invariant `Inv s :≡ s = F j b r r⃗` (an F-term under at least one argument; N16
-- says ≥ 2, but one suffices). U1/U2 are head steps of `F j b` alone, so under the arguments they take
-- `F j b r r⃗` to `S G Y r r⃗` (`G` an F-term), and one more head step gives `G r (Y r) r⃗` — again in `Inv`
-- (`inv_next`). `NoHnf.of_headCycle` concludes (`noHnf_of_inv`); `c S X` reaches `X W' (S X W')` by W.
--
-- **The refutation** (`c34_refuted`). H (`joinable_hnf2`): convertible `S a b`, `S a' b'` are componentwise
-- convertible. Bump (`bump_not_joinable`): `T_{a+p} c S X ≁ T_a c S X` for `p ≥ 1`, `X = F j b` (peel `a`
-- layers by P + H; then `T_p c S X` has an hnf, `c S X` none). Members (`members`): for every `b`,
-- `F(0,0) ⟶* wrap (Φ_{b+1}(F(b+1,b+1))) Ys` (U2 at the core, U1 iterated in the left component), where
-- `wrap L [Y₁,…,Y_k] = S (… (S L Y₁) …) Y_k`; H down the left path lifts the bump (`bump_wrap_not_joinable`).
-- Pumping: a deterministic complete bottom-up automaton (`SAut`) gives two numerals `T_i c`, `T_j c`
-- (`i < j`) one state (`sc_pigeonhole`); bumping the member's innermost index `i+1 ↦ j+1` keeps the state
-- but leaves the class. Regular tree languages are exactly those of such automata (subset construction,
-- standard, not formalised), so the class of `F(0,0)` (among K-free terms) is not regular; `Joinable` is
-- convertibility by confluence.
import CombinatorCalculusPlayground.Universality.Sawtooth
import CombinatorCalculusPlayground.Universality.SigmaDance

open Term

namespace SClass

/-! ## The family -/

/-- `c = S (S S) (S S)`. -/
def c : Term := app (app S (app S S)) (app S S)

/-- `T n x = (S S)ⁿ x`. -/
def T : Nat → Term → Term
  | 0, x => x
  | n + 1, x => app (app S S) (T n x)

/-- `F j b = T_j c (T_{b+1} c) S`. -/
def F (j b : Nat) : Term := app (app (T j c) (T (b + 1) c)) S

/-- `Φ_a X = S X (T_a c S X)`. -/
def Phi (a : Nat) (X : Term) : Term := app (app S X) (app (app (T a c) S) X)

/-- `W' = S (S S S) X`, the argument produced by W. -/
def Wt (X : Term) : Term := app (app S (app (app S S) S)) X

@[simp] theorem T_zero (x : Term) : T 0 x = x := rfl
theorem T_succ (n : Nat) (x : Term) : T (n + 1) x = app (app S S) (T n x) := rfl

/-! ## Concrete checks (TDD) -/

example : headStepsN 4 (F 1 0) = some (Phi 0 (F 0 0)) := by decide
example : headStepsN 4 (F 3 2) = some (Phi 2 (F 2 2)) := by decide
example : headStepsN 5 (F 0 0) = some (Phi 1 (F 1 1)) := by decide
example : headStepsN 5 (F 0 2) = some (Phi 3 (F 3 3)) := by decide
example : headStepsN 2 (app (app (T 3 c) S) (F 1 1)) =
    some (app (app S (F 1 1)) (app (app (T 2 c) S) (F 1 1))) := by decide
example : headStepsN 5 (app (app c S) (F 0 0)) =
    some (app (app (F 0 0) (Wt (F 0 0))) (app (app S (F 0 0)) (Wt (F 0 0)))) := by decide

/-! ## The identities as head steps -/

/-- **P**: `T_{n+1} c S X ⟶ₕ² S X (T_n c S X)`. -/
theorem P_head (n : Nat) (X : Term) :
    HeadSteps (app (app (T (n + 1) c) S) X) (app (app S X) (app (app (T n c) S) X)) :=
  .tail (.arg X (.root S (T n c) S)) (.tail (.root S (app (T n c) S) X) (.refl _))

/-- **U1**: `F (j+1) b ⟶ₕ⁴ Φ_b (F j b)`; the first step is split off for `NoHnf.of_headCycle`. -/
theorem U1_head (j b : Nat) :
    HeadStep (F (j + 1) b) (app (app (app S (T (b + 1) c)) (app (T j c) (T (b + 1) c))) S) ∧
    HeadSteps (app (app (app S (T (b + 1) c)) (app (T j c) (T (b + 1) c))) S) (Phi b (F j b)) :=
  ⟨.arg S (.root S (T j c) (T (b + 1) c)),
    .tail (.root (T (b + 1) c) (app (T j c) (T (b + 1) c)) S) (P_head b (F j b))⟩

/-- **U2**: `F 0 b ⟶ₕ⁵ Φ_{b+1} (F (b+1) (b+1))`; the first step is split off. -/
theorem U2_head (b : Nat) :
    HeadStep (F 0 b) (app (app (app (app S S) (T (b + 1) c)) (app (app S S) (T (b + 1) c))) S) ∧
    HeadSteps (app (app (app (app S S) (T (b + 1) c)) (app (app S S) (T (b + 1) c))) S)
      (Phi (b + 1) (F (b + 1) (b + 1))) :=
  ⟨.arg S (.root (app S S) (app S S) (T (b + 1) c)),
    .tail (.arg S (.root S (T (b + 1) c) (app (app S S) (T (b + 1) c))))
      (.tail (.root (app (app S S) (T (b + 1) c)) (app (T (b + 1) c) (app (app S S) (T (b + 1) c))) S)
        (P_head (b + 1) (F (b + 1) (b + 1))))⟩

/-- **W**: `c S X ⟶ₕ⁵ X W' (S X W')`, `W' = S (S S S) X`; the first step is split off. -/
theorem W_head (X : Term) :
    HeadStep (app (app c S) X) (app (app (app (app S S) S) (app (app S S) S)) X) ∧
    HeadSteps (app (app (app (app S S) S) (app (app S S) S)) X)
      (app (app X (Wt X)) (app (app S X) (Wt X))) :=
  ⟨.arg X (.root (app S S) (app S S) S),
    .tail (.arg X (.root S S (app (app S S) S)))
      (.tail (.root (app (app S S) S) (app S (app (app S S) S)) X)
        (.tail (.arg (Wt X) (.root S S X)) (.tail (.root X (app S X) (Wt X)) (.refl _))))⟩

/-! ## The identities as reductions -/

/-- **P**: `T_{n+1} c S X ⟶* S X (T_n c S X)`. -/
theorem P (n : Nat) (X : Term) :
    app (app (T (n + 1) c) S) X ⟶* app (app S X) (app (app (T n c) S) X) :=
  (P_head n X).steps

/-- **U1**: `F (j+1) b ⟶* Φ_b (F j b)`. -/
theorem U1 (j b : Nat) : F (j + 1) b ⟶* Phi b (F j b) :=
  (HeadSteps.tail (U1_head j b).1 (U1_head j b).2).steps

/-- **U2**: `F 0 b ⟶* Φ_{b+1} (F (b+1) (b+1))`. -/
theorem U2 (b : Nat) : F 0 b ⟶* Phi (b + 1) (F (b + 1) (b + 1)) :=
  (HeadSteps.tail (U2_head b).1 (U2_head b).2).steps

/-- **W**: `c S X ⟶* X W' (S X W')`. -/
theorem W (X : Term) : app (app c S) X ⟶* app (app X (Wt X)) (app (app S X) (Wt X)) :=
  (HeadSteps.tail (W_head X).1 (W_head X).2).steps

/-! ## K-freeness -/

theorem kFree_c : KFree c := kFree_iff.mp rfl

theorem kFree_T {x : Term} (hx : KFree x) : ∀ n, KFree (T n x)
  | 0 => hx
  | n + 1 => .app (.app .S .S) (kFree_T hx n)

theorem kFree_F (j b : Nat) : KFree (F j b) :=
  .app (.app (kFree_T kFree_c j) (kFree_T kFree_c (b + 1))) .S

/-! ## NoHnf by a head cycle -/

/-- **The head-cycle invariant**: an F-term under at least one argument. -/
def Inv (s : Term) : Prop := ∃ j b r rs, s = apps (F j b) (r :: rs)

/-- Every F-term takes at least one head step to some `Φ_a G` with `G` an F-term (U1 or U2). -/
theorem F_unfold (j b : Nat) :
    ∃ a j' b' s₁, HeadStep (F j b) s₁ ∧ HeadSteps s₁ (Phi a (F j' b')) := by
  cases j with
  | zero => exact ⟨_, _, _, _, (U2_head b).1, (U2_head b).2⟩
  | succ j => exact ⟨_, _, _, _, (U1_head j b).1, (U1_head j b).2⟩

/-- **The head cycle**: every invariant state re-enters the invariant after at least one head step. -/
theorem inv_next {s : Term} (hs : Inv s) :
    ∃ s₁ s', HeadStep s s₁ ∧ HeadSteps s₁ s' ∧ Inv s' := by
  obtain ⟨j, b, r, rs, rfl⟩ := hs
  obtain ⟨a, j', b', s₁, h1, h2⟩ := F_unfold j b
  refine ⟨apps s₁ (r :: rs), apps (F j' b') (r :: app (app (app (T a c) S) (F j' b')) r :: rs),
    h1.apps (r :: rs), ?_, ⟨j', b', r, _, rfl⟩⟩
  exact (h2.congApps (r :: rs)).trans (.tail ((HeadStep.root (F j' b') _ r).apps rs) (.refl _))

/-- **NoHnf of every invariant state** (`NoHnf.of_headCycle`). -/
theorem noHnf_of_inv {s : Term} (hK : KFree s) (hs : Inv s) : NoHnf s :=
  NoHnf.of_headCycle hK Inv (fun _ h => inv_next h) hs

/-- An F-term under at least one K-free argument is head-divergent. -/
theorem noHnf_F_apps {j b : Nat} {r : Term} {rs : List Term} (hK : KFree (apps (F j b) (r :: rs))) :
    NoHnf (apps (F j b) (r :: rs)) :=
  noHnf_of_inv hK ⟨j, b, r, rs, rfl⟩

/-- **N**: `c S (F j b)` is head-divergent (W, then the head cycle). -/
theorem noHnf_cSF (j b : Nat) : NoHnf (app (app c S) (F j b)) := by
  have hK : KFree (app (app c S) (F j b)) := .app (.app kFree_c .S) (kFree_F j b)
  have hW := HeadSteps.tail (W_head (F j b)).1 (W_head (F j b)).2
  exact NoHnf.of_headSteps_to hK hW
    (noHnf_of_inv (hK.of_steps hW.steps) ⟨j, b, Wt (F j b), [app (app S (F j b)) (Wt (F j b))], rfl⟩)

/-! ## H: hnf layers compare componentwise -/

/-- **H**: two convertible spine-two `S`-terms are componentwise convertible (confluence +
`Steps.hnf2_shape`, through `hnf2_of_joinable`). -/
theorem joinable_hnf2 {a b a' b' : Term} (h : Joinable (app (app S a) b) (app (app S a') b')) :
    Joinable a a' ∧ Joinable b b' := by
  obtain ⟨a'', b'', hu, ha, hb⟩ := hnf2_of_joinable h (Steps.refl _)
  obtain ⟨a₂, b₂, heq, ha₂, hb₂⟩ := Steps.hnf2_shape hu
  cases heq
  exact ⟨ha.trans (Joinable.of_steps ha₂).symm, hb.trans (Joinable.of_steps hb₂).symm⟩

/-! ## The bump lemma -/

/-- **The bump**: for `X = F j b` and `p ≥ 1`, `T_{a+p} c S X` and `T_a c S X` are not convertible.
Peel `a` layers with P and H; then `T_p c S X` reaches the hnf `S X (T_{p-1} c S X)` while `c S X`
is head-divergent (`noHnf_cSF`), so `not_joinable_of_noHnf_hnf2` applies. -/
theorem bump_not_joinable (j b : Nat) : ∀ (a p : Nat), 1 ≤ p →
    ¬ Joinable (app (app (T (a + p) c) S) (F j b)) (app (app (T a c) S) (F j b))
  | 0, p, hp => by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    intro h
    have hK : KFree (app (app (T (0 + (q + 1)) c) S) (F j b)) :=
      .app (.app (kFree_T kFree_c _) .S) (kFree_F j b)
    rw [Nat.zero_add] at hK h
    exact not_joinable_of_noHnf_hnf2 hK (noHnf_cSF j b) (P q (F j b)) h.symm
  | a + 1, p, hp => by
    intro h
    rw [show a + 1 + p = (a + p) + 1 from by omega] at h
    have h' : Joinable (app (app S (F j b)) (app (app (T (a + p) c) S) (F j b)))
        (app (app S (F j b)) (app (app (T a c) S) (F j b))) :=
      ((Joinable.of_steps (P (a + p) (F j b))).symm.trans h).trans (Joinable.of_steps (P a (F j b)))
    exact bump_not_joinable j b a p hp (joinable_hnf2 h').2

/-! ## Left-nested layers -/

/-- `wrap L [Y₁, …, Y_k] = S (… (S (S L Y₁) Y₂) …) Y_k`: `L` under left-nested hnf layers. -/
def wrap : Term → List Term → Term
  | L, [] => L
  | L, Y :: Ys => wrap (app (app S L) Y) Ys

theorem wrap_append (L : Term) (Zs : List Term) : ∀ Ys, wrap L (Zs ++ Ys) = wrap (wrap L Zs) Ys := by
  induction Zs generalizing L with
  | nil => intro Ys; rfl
  | cons Z Zs ih => intro Ys; exact ih _ Ys

theorem Steps.wrap {L L' : Term} (h : L ⟶* L') : ∀ Ys, wrap L Ys ⟶* wrap L' Ys
  | [] => h
  | _ :: Ys => Steps.wrap (Steps.congL (Steps.congR h)) Ys

/-- **H down the left path**: convertible wrappings of the same layers have convertible cores. -/
theorem joinable_of_wrap {L L' : Term} : ∀ {Ys}, Joinable (wrap L Ys) (wrap L' Ys) → Joinable L L'
  | [], h => h
  | _ :: _, h => (joinable_hnf2 (joinable_of_wrap h)).1

theorem kFree_of_wrap : ∀ {L : Term} {Ys : List Term}, KFree (wrap L Ys) → KFree L
  | _, [], h => h
  | L, Y :: Ys, h => by
    have h' : KFree (app (app S L) Y) := kFree_of_wrap (Ys := Ys) h
    cases h' with
    | app h1 _ => cases h1 with
      | app _ hL => exact hL

theorem kFree_wrap_swap : ∀ {L L' : Term} {Ys : List Term}, KFree L' → KFree (wrap L Ys) →
    KFree (wrap L' Ys)
  | _, _, [], hL', _ => hL'
  | L, _, Y :: Ys, hL', h => by
    have h' : KFree (app (app S L) Y) := kFree_of_wrap (Ys := Ys) h
    cases h' with
    | app _ hY => exact kFree_wrap_swap (L := app (app S L) Y) (Ys := Ys) (.app (.app .S hL') hY) h

/-! ## Members of the class of `F(0,0)` -/

/-- `F00 = F(0,0) = c (T₁ c) S`. -/
def F00 : Term := F 0 0

/-- U1 iterated in the left component: `F j b ⟶*` `F 0 b` under `j` layers. -/
theorem F_to_F0 (b : Nat) : ∀ j, ∃ Zs, F j b ⟶* wrap (F 0 b) Zs
  | 0 => ⟨[], Steps.refl _⟩
  | j + 1 => by
    obtain ⟨Zs, hZ⟩ := F_to_F0 b j
    refine ⟨Zs ++ [app (app (T b c) S) (F j b)], (U1 j b).trans ?_⟩
    rw [wrap_append]
    exact Steps.wrap hZ [_]

/-- `F(0,0) ⟶*` `F(0, b)` under layers, for every `b` (U2 at the core, then U1 iterated). -/
theorem F00_to_F0 : ∀ b, ∃ Ys, F00 ⟶* wrap (F 0 b) Ys
  | 0 => ⟨[], Steps.refl _⟩
  | b + 1 => by
    obtain ⟨Ys, hY⟩ := F00_to_F0 b
    obtain ⟨Zs, hZ⟩ := F_to_F0 (b + 1) (b + 1)
    refine ⟨Zs ++ app (app (T (b + 1) c) S) (F (b + 1) (b + 1)) :: Ys,
      hY.trans ((Steps.wrap (U2 b) Ys).trans ?_)⟩
    rw [wrap_append]
    exact Steps.wrap hZ (_ :: Ys)

/-- **The members**: for every `b`, a reduct of `F(0,0)` (hence a member of its convertibility class)
whose innermost layer is `Φ_{b+1}(F(b+1, b+1)) = S X (T_{b+1} c S X)` — layer indices are unbounded. -/
theorem members (b : Nat) : ∃ Ys, F00 ⟶* wrap (Phi (b + 1) (F (b + 1) (b + 1))) Ys := by
  obtain ⟨Ys, hY⟩ := F00_to_F0 b
  exact ⟨Ys, hY.trans (Steps.wrap (U2 b) Ys)⟩

/-- **The bump lifted through the layers**: bumping the innermost layer index leaves the class. -/
theorem bump_wrap_not_joinable (j b a p : Nat) (hp : 1 ≤ p) (Ys : List Term) :
    ¬ Joinable (wrap (Phi (a + p) (F j b)) Ys) (wrap (Phi a (F j b)) Ys) := fun h =>
  bump_not_joinable j b a p hp (joinable_hnf2 (joinable_of_wrap h)).2

/-! ## Bottom-up tree automata and the pumping -/

/-- A deterministic, complete, finite bottom-up tree automaton over `Term` (`K` gets a state too, so
`run` is total; the theorem below only consults K-free terms). Regular tree languages are exactly the
languages of such automata (subset construction; standard, not formalised). -/
structure SAut where
  n : Nat
  leafS : Fin n
  leafK : Fin n
  step : Fin n → Fin n → Fin n
  accept : Fin n → Bool

/-- The automaton's run: the state it assigns to a term, bottom-up. -/
def SAut.run (A : SAut) : Term → Fin A.n
  | .S => A.leafS
  | .K => A.leafK
  | .app t u => A.step (A.run t) (A.run u)

/-- Compositionality through the layers: the state of `wrap L Ys` depends on `L` only via its state. -/
theorem SAut.run_wrap (A : SAut) {L L' : Term} (h : A.run L = A.run L') :
    ∀ Ys, A.run (wrap L Ys) = A.run (wrap L' Ys)
  | [] => h
  | Y :: Ys => A.run_wrap (L := app (app S L) Y) (L' := app (app S L') Y)
      (by show A.step (A.step A.leafS (A.run L)) (A.run Y) = A.step (A.step A.leafS (A.run L')) (A.run Y)
          rw [h]) Ys

/-- Compositionality in a layer: `Φ_a X` depends on `T_a c` only via its state. -/
theorem SAut.run_Phi (A : SAut) {a a' : Nat} (X : Term) (h : A.run (T a c) = A.run (T a' c)) :
    A.run (Phi a X) = A.run (Phi a' X) := by
  show A.step (A.step A.leafS (A.run X)) (A.step (A.step (A.run (T a c)) A.leafS) (A.run X)) =
    A.step (A.step A.leafS (A.run X)) (A.step (A.step (A.run (T a' c)) A.leafS) (A.run X))
  rw [h]

/-- The states of the numerals `T_a c` propagate: equal at `i` and `j` gives equal at `i + k`, `j + k`. -/
theorem SAut.run_T_shift (A : SAut) {i j : Nat} (h : A.run (T i c) = A.run (T j c)) :
    ∀ k, A.run (T (i + k) c) = A.run (T (j + k) c)
  | 0 => h
  | k + 1 => by
    show A.step (A.step A.leafS A.leafS) (A.run (T (i + k) c)) =
      A.step (A.step A.leafS A.leafS) (A.run (T (j + k) c))
    rw [A.run_T_shift h k]

/-- **The pigeonhole** (`sc_pigeonhole`): two numerals `T_i c`, `T_j c` (`i < j`) share a state. -/
theorem SAut.numeral_collision (A : SAut) :
    ∃ i j, i < j ∧ A.run (T i c) = A.run (T j c) := by
  obtain ⟨i, j, hij, _, h⟩ := sc_pigeonhole A.n (fun i => (A.run (T i c)).val) (fun i _ => (A.run (T i c)).isLt)
  exact ⟨i, j, hij, Fin.ext h⟩

/-- **C34 REFUTED** (N16 Theorem R): no deterministic complete finite bottom-up tree automaton
recognises, among K-free terms, the convertibility class of `F(0,0)` (`Joinable` is convertibility, by
confluence). So the class `[F(0,0)]` in CL(S) is not a regular tree language (paper step: subset construction plus the K-free
restriction).

Proof: the pigeonhole gives `i < j` with `T_i c`, `T_j c` in one state, hence `T_{i+1} c` and
`T_{j+1} c` too. `members i` gives a reduct `m = wrap (Φ_{i+1} X) Ys` of `F(0,0)`; bumping its innermost
layer to `Φ_{j+1} X` keeps the state, so the automaton accepts the bump, which is K-free — but the bump
is not convertible with `m` (`bump_wrap_not_joinable`), hence not with `F(0,0)`. -/
theorem c34_refuted : ¬ ∃ A : SAut, ∀ t, KFree t → (A.accept (A.run t) = true ↔ Joinable t F00) := by
  intro ⟨A, hA⟩
  obtain ⟨i, j, hij, hq⟩ := A.numeral_collision
  have hq1 : A.run (T (i + 1) c) = A.run (T (j + 1) c) := A.run_T_shift hq 1
  obtain ⟨Ys, hm⟩ := members i
  have hKF : KFree F00 := kFree_F 0 0
  have hKm := hKF.of_steps hm
  have hp : 1 ≤ j - i := by omega
  have hj : j + 1 = (i + 1) + (j - i) := by omega
  -- the bumped member: same state, K-free
  have hrun : A.run (wrap (Phi (j + 1) (F (i + 1) (i + 1))) Ys) =
      A.run (wrap (Phi (i + 1) (F (i + 1) (i + 1))) Ys) :=
    A.run_wrap (A.run_Phi _ hq1.symm) Ys
  have hKb : KFree (wrap (Phi (j + 1) (F (i + 1) (i + 1))) Ys) :=
    kFree_wrap_swap (Ys := Ys) (L := Phi (i + 1) (F (i + 1) (i + 1)))
      (.app (.app .S (kFree_F _ _)) (.app (.app (kFree_T kFree_c _) .S) (kFree_F _ _))) hKm
  have hacc : A.accept (A.run (wrap (Phi (i + 1) (F (i + 1) (i + 1))) Ys)) = true :=
    (hA _ hKm).mpr (Joinable.of_steps hm).symm
  rw [← hrun] at hacc
  have hJ := (hA _ hKb).mp hacc
  rw [hj] at hJ
  exact bump_wrap_not_joinable (i + 1) (i + 1) (i + 1) (j - i) hp Ys
    (hJ.trans (Joinable.of_steps hm))

/-! ## Stage 452: a native-NF engine pair -/

/-- `S S` is normal: `S` takes three arguments and has none of its two subterms' redexes. -/
theorem normalForm_SS : NormalForm (app S S) := by
  rintro ⟨u, h⟩
  cases h with
  | appL h => cases h
  | appR h => cases h

/-- **`F 0 0 S S ≁ F 0 0 S (S S)`** (16 leaves). The common operator `F 0 0 S` is head-divergent
(`noHnf_F_apps`), so joinability peels to the arguments (`joinable_app_iff_of_noHnf`), and the
arguments `S`, `S S` are distinct normal forms. -/
theorem F00_SS_not_joinable : ¬ Joinable (app (app (F 0 0) S) S) (app (app (F 0 0) S) (app S S)) := by
  intro h
  have hE : NoHnf (app (F 0 0) S) := noHnf_F_apps (rs := []) (.app (kFree_F 0 0) .S)
  obtain ⟨w, h1, h2⟩ := ((joinable_app_iff_of_noHnf hE hE).mp h).2
  have hS : NormalForm S := by rintro ⟨u, h⟩; cases h
  have hw : w = S := hS.steps_eq h1
  subst hw
  exact absurd (normalForm_SS.steps_eq h2) (by decide)

end SClass
