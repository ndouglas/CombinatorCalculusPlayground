--! # Stage 509: the C55 counterexample κ = K(S) in the kernel
-- R57 (`docs/rta97-r57-recon-2026-12-13.md` §3.2) refuted C55 (R56 §5: every irreducible arity-1 twin pair is, up to
-- orientation, a member of Θ or of some Ω_k) with the 14 / 18-leaf pair
--
--     κ₁ = `S (S (S S) (S (S S) S)) (S (S S (S S)) S)`,   κ₂ = `S (S (S (S S) S) (S (S S (S S)) S)) (S (S (S S S)) S)`,
--
-- the instance V = S of the one-parameter family
--
--     K₁ V = S (S (S S) (S (S V) S)) (S (S S (S V)) S),   K₂ V = S (S (S (S V) S) (S (S S (S V)) S)) (S (S (S S V)) S).
--
-- This module checks the whole refutation in the kernel.
--
-- **Θ̂ and the side identity.** `Θh₁ X Y₁ Y₂ = S (S (S S) Y₁) (S X Y₂)`, `Θh₂ X Y₁ Y₂ Z = S (S Y₁ (S X Y₂)) (S Z Y₂)`:
-- `Θh₁ … a ⟶* Y₁ a W (a (Y₁ a) W)` and `Θh₂ … a ⟶* Y₁ a W (Z a (Y₂ a))` with `W = X a (Y₂ a)` (`Θh₁_app`, `Θh₂_app`,
-- every X, Y₁, Y₂, Z, a), so Θ̂ is an arity-1 twin law whenever the **side identity** `Z a (Y₂ a) ↓ a (Y₁ a) W` holds
-- (`Θh_app_joinable`). Θ(X, Y) = Θ̂(X, Y, Y, S S X) (`Θ_eq_Θh`, side identity `Θside_red`) and
-- K(V) = Θ̂(S S (S V), S (S V) S, S, S (S S V)) (`K_eq_Θh`, side identity `Kside₁` / `Kside₂`, both sides reducing to
-- `KS V a = a (V (S a) (a (S a))) (a (S a) (V (S a) (a (S a))))`).
--
-- **K(V) is a twin pair** (`K_twin`): `K₁ V a` and `K₂ V a` reduce to the common term `KN V a` (16 / 13 contractions,
-- every V and a: `K₁_app`, `K₂_app`); for normal V both sides are normal and distinct, hence not convertible. Certificate
-- corollaries as in `TwinSchemas` (`K_fill_joinable`, `K_certified_joinable`, `K_Hacc_joinable`, `K_nf_joinable_iff`).
-- κ = K(S) by `rfl` (`kappa_eq`).
--
-- **Not in the schemas** (`K₁_not_shape`, `K₂_not_shape`, `K_not_in_schemas`, `K_pair_not_in_schemas`): every side of
-- Θ and of every Ω_k has the form `S (S A W) (S B Y)` with `W = Y` (Θ₁, Ω₁, Ω₂: the same Y in both positions) or `A = Y`
-- (Θ₂ = `S (S Y (S X Y)) (S (S S X) Y)`) (`SchemaShape`); K₁ V has `(A, W, Y) = (S S, S (S V) S, S)` and K₂ V has
-- `(S (S V) S, S (S S (S V)) S, S)`, so neither side of K(V) is a side of any schema member, for every V, X, Y, k, in
-- both orientations.
--
-- **Irreducibility, with free atoms** (namespace `Free`, terms `C45.GT Nat`: S-terms over inert constants `c i`, with
-- the confluence theorem `C45.GT.Steps.confluence`). R56 §3.3: a twin pair is *reducible* if τ₁ = C[σ₁, …, σ_n],
-- τ₂ = C[σ₁′, …, σ_n′] for a multi-hole context C ≠ □ and smaller twin pairs (σ_i, σ_i′), where "twin" means
-- nf(σ v⃗) = nf(σ′ v⃗) for free atoms v⃗ at some arity. Here: `TwinAt n x y` = `x v₁ … v_n` and `y v₁ … v_n` join
-- (`v_i = c i`), `Twin x y` = `∃ n, TwinAt n x y`; `Rel x y` (x = C[σ⃗], y = C[σ⃗′] for a context C, possibly □, with a
-- `Twin` pair at every hole); `Reducible x y` = both are applications whose two children are `Rel`-related (C ≠ □ has
-- an application at its root: a hole-free leaf S has no hole). `Twin` drops R56's normality / distinctness conditions
-- and asks for a common reduct rather than a common normal form, and `Reducible` drops "n ≥ 1", so `Irreducible`
-- (= ¬ `Reducible`) is **stronger** than R56's notion: `R56Reducible` (R56's definition verbatim, holes `R56Twin`,
-- n ≥ 1) implies `Reducible` (`R56Reducible.reducible`); "smaller" is automatic (the holes sit at proper subterms).
-- `K_irreducible`: K(V) is irreducible for **every** V : GT Nat. The proof is the R57 hand argument: the right root
-- children B₁ = `S (S S (S V)) S` / B₂ = `S (S (S S V)) S` must be `Rel`-related, which forces the sub-pairs at
-- positions 1, 10, 101, 1010 (0 = function, 1 = argument) to be `Twin` or decomposed, and position 1010 is `S S` / `S`
-- (no decomposition). None of the four pairs is a twin at any arity:
--   * 10, 101 (arity 2), 1010 (arity 3): the two sides reduce to terms headed by **different** atoms (`P10₁_red` …),
--     and the head atom of a term is preserved by every step (`steps_hd`; `not_twin_of_hd`);
--   * 1 (arity 1): `B₁ v₁ ⟶* v₁ (S v₁) R`, `B₂ v₁ ⟶* v₁ Q R′` with `Q = V (S v₁) (v₁ (S v₁))`; the first argument of
--     an atom-headed spine only reduces in place (`steps_arg1`), `S v₁` is normal, and `Q` contains the normal,
--     atom-headed `v₁ (S v₁)`, an occurrence that every S-step preserves (`steps_sub`), while `S v₁` does not
--     (`not_twin_of_arg1`, `not_join_SV`).
-- `κ₁ a`, `κ₂ a ⟶* κN a` (26 / 23 contractions, every a), and `κN v₁` is normal (`kappa_nfTwin1`: R56's exact twin
-- condition, a common normal form after one free atom). `emb κ₁ = some Free.κ₁` ties the S-term κ to its free-atom
-- copy. For general V the common reduct `KN V a` need not be normal (it contains `V (S a) (a (S a))`), and R57's "one
-- counterexample per normal V" silently assumes nf(K₁(V) v) exists; here it is proved for the infinite subfamily
-- V = `Sw (j + 2)`, `Sw (j + 1) = S (Sw j) S` (`Free.Sw_nfTwin1`, by an induction on j).
-- `C55` transcribes R56's conjecture with R56's twin condition and R56's reducibility (`Free.R56Reducible`); R56's C55
-- implies it. `not_C55 : ¬ C55` (κ) and `C55_infinitely_many_counterexamples` (κ and every K(Sw (j + 2)), pairwise
-- distinct) are kernel facts; `K_violates_C55_reduct` covers every normal K-free V for the reduct-form variant only
-- (a common reduct in place of a common normal form). `C55_counterexample` collects the facts for κ.
-- The chains were emitted by `probes/stage509_kappa.py lean NAME`.
-- Not formalised: EQ for K(V) (checked in Python, R57), the census claims of R57, and a common normal form of
-- K(V) v for normal V outside {S} ∪ {Sw (j + 2)}.
import CombinatorCalculusPlayground.Universality.TwinSchemas

namespace TwinKappa

open C45 (GT)

-- ## Free atoms: generic chains over `C45.GT α`

namespace Free

open C45.GT (S c)

/-- Application in `C45.GT`, written infix. -/
local infixl:100 " ⬝ " => C45.GT.app

variable {α : Type}

/-- Joinability in `C45.GT`. -/
def Join (t u : GT α) : Prop := ∃ w, GT.Steps t w ∧ GT.Steps u w

/-- `Θh₁ X Y₁ Y₂ = S (S (S S) Y₁) (S X Y₂)`. -/
def Θh₁ (X Y₁ Y₂ : GT α) : GT α := S ⬝ (S ⬝ (S ⬝ S) ⬝ Y₁) ⬝ (S ⬝ X ⬝ Y₂)

/-- `Θh₂ X Y₁ Y₂ Z = S (S Y₁ (S X Y₂)) (S Z Y₂)`. -/
def Θh₂ (X Y₁ Y₂ Z : GT α) : GT α := S ⬝ (S ⬝ Y₁ ⬝ (S ⬝ X ⬝ Y₂)) ⬝ (S ⬝ Z ⬝ Y₂)

/-- **`Θh₁ X Y₁ Y₂ a ⟶* Y₁ a W (a (Y₁ a) W)`**, `W = X a (Y₂ a)` (6 contractions; every `X`, `Y₁`, `Y₂`, `a`). -/
theorem Θh₁_app (X Y₁ Y₂ a : GT α) :
    GT.Steps (Θh₁ X Y₁ Y₂ ⬝ a) (Y₁ ⬝ a ⬝ (X ⬝ a ⬝ (Y₂ ⬝ a)) ⬝ (a ⬝ (Y₁ ⬝ a) ⬝ (X ⬝ a ⬝ (Y₂ ⬝ a)))) := by
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _))) ?_
  exact GT.Steps.refl _

/-- **`Θh₂ X Y₁ Y₂ Z a ⟶* Y₁ a W (Z a (Y₂ a))`**, `W = X a (Y₂ a)` (4 contractions). -/
theorem Θh₂_app (X Y₁ Y₂ Z a : GT α) :
    GT.Steps (Θh₂ X Y₁ Y₂ Z ⬝ a) (Y₁ ⬝ a ⬝ (X ⬝ a ⬝ (Y₂ ⬝ a)) ⬝ (Z ⬝ a ⬝ (Y₂ ⬝ a))) := by
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.S_red _ _ _)) ?_
  exact GT.Steps.refl _

/-- **The Θ̂ twin law**: under the side identity `Z a (Y₂ a) ↓ a (Y₁ a) (X a (Y₂ a))`, the two sides join at `a`. -/
theorem Θh_app_joinable {X Y₁ Y₂ Z a : GT α} (side : Join (Z ⬝ a ⬝ (Y₂ ⬝ a)) (a ⬝ (Y₁ ⬝ a) ⬝ (X ⬝ a ⬝ (Y₂ ⬝ a)))) :
    Join (Θh₁ X Y₁ Y₂ ⬝ a) (Θh₂ X Y₁ Y₂ Z ⬝ a) :=
  let ⟨_, h₁, h₂⟩ := side
  ⟨_, (Θh₁_app X Y₁ Y₂ a).trans (GT.Steps.congR h₂), (Θh₂_app X Y₁ Y₂ Z a).trans (GT.Steps.congR h₁)⟩

/-- Θ's side identity: `S S X a (Y a) ⟶* a (Y a) (X a (Y a))` (2 contractions). -/
theorem Θside_red (X Y a : GT α) : GT.Steps (S ⬝ S ⬝ X ⬝ a ⬝ (Y ⬝ a)) (a ⬝ (Y ⬝ a) ⬝ (X ⬝ a ⬝ (Y ⬝ a))) := by
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  exact GT.Steps.refl _

/-- `K₁ V = S (S (S S) (S (S V) S)) (S (S S (S V)) S)`. -/
def K₁ (V : GT α) : GT α := S ⬝ (S ⬝ (S ⬝ S) ⬝ (S ⬝ (S ⬝ V) ⬝ S)) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ V)) ⬝ S)

/-- `K₂ V = S (S (S (S V) S) (S (S S (S V)) S)) (S (S (S S V)) S)`. -/
def K₂ (V : GT α) : GT α := S ⬝ (S ⬝ (S ⬝ (S ⬝ V) ⬝ S) ⬝ (S ⬝ (S ⬝ S ⬝ (S ⬝ V)) ⬝ S)) ⬝ (S ⬝ (S ⬝ (S ⬝ S ⬝ V)) ⬝ S)

/-- `K(V) = Θ̂(S S (S V), S (S V) S, S, S (S S V))`. -/
theorem K_eq_Θh (V : GT α) :
    K₁ V = Θh₁ (S ⬝ S ⬝ (S ⬝ V)) (S ⬝ (S ⬝ V) ⬝ S) S ∧
      K₂ V = Θh₂ (S ⬝ S ⬝ (S ⬝ V)) (S ⬝ (S ⬝ V) ⬝ S) S (S ⬝ (S ⬝ S ⬝ V)) := ⟨rfl, rfl⟩

/-- The common reduct of K's side identity: `KS V a = a (V (S a) (a (S a))) (a (S a) (V (S a) (a (S a))))`. -/
def KS (V a : GT α) : GT α := a ⬝ (V ⬝ (S ⬝ a) ⬝ (a ⬝ (S ⬝ a))) ⬝ (a ⬝ (S ⬝ a) ⬝ (V ⬝ (S ⬝ a) ⬝ (a ⬝ (S ⬝ a))))

/-- K's side identity, left: `S (S S V) a (S a) ⟶* KS V a` (4 contractions). -/
theorem Kside₁ (V a : GT α) : GT.Steps (S ⬝ (S ⬝ S ⬝ V) ⬝ a ⬝ (S ⬝ a)) (KS V a) := by
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  exact GT.Steps.refl _

/-- K's side identity, right: `a (S (S V) S a) (S S (S V) a (S a)) ⟶* KS V a` (5 contractions). -/
theorem Kside₂ (V a : GT α) : GT.Steps (a ⬝ (S ⬝ (S ⬝ V) ⬝ S ⬝ a) ⬝ (S ⬝ S ⬝ (S ⬝ V) ⬝ a ⬝ (S ⬝ a))) (KS V a) := by
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appL (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _))) ?_
  exact GT.Steps.refl _

/-- **K's side identity holds** for every `V`, `a`. -/
theorem K_side (V a : GT α) :
    Join (S ⬝ (S ⬝ S ⬝ V) ⬝ a ⬝ (S ⬝ a)) (a ⬝ (S ⬝ (S ⬝ V) ⬝ S ⬝ a) ⬝ (S ⬝ S ⬝ (S ⬝ V) ⬝ a ⬝ (S ⬝ a))) :=
  ⟨KS V a, Kside₁ V a, Kside₂ V a⟩

/-- The common reduct `KN V a` of `K₁ V a` and `K₂ V a` (the normal form for variables `V`, `a`). -/
def KN (V a : GT α) : GT α :=
  V ⬝ (S ⬝ a) ⬝ (a ⬝ (S ⬝ a)) ⬝ (a ⬝ (S ⬝ a) ⬝ (V ⬝ (S ⬝ a) ⬝ (a ⬝ (S ⬝ a)))) ⬝
    (a ⬝ (V ⬝ (S ⬝ a) ⬝ (a ⬝ (S ⬝ a))) ⬝ (a ⬝ (S ⬝ a) ⬝ (V ⬝ (S ⬝ a) ⬝ (a ⬝ (S ⬝ a)))))

/-- **`K₁ V a ⟶* KN V a`** (16 contractions; every `V`, `a`). -/
theorem K₁_app (V a : GT α) : GT.Steps (K₁ V ⬝ a) (KN V a) := by
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appL (GT.Step.S_red _ _ _)))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _)))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appL (GT.Step.appR (GT.Step.S_red _ _ _)))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appL (GT.Step.appR (GT.Step.S_red _ _ _)))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appR (GT.Step.appL (GT.Step.S_red _ _ _)))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _)))) ?_
  exact GT.Steps.refl _

/-- **`K₂ V a ⟶* KN V a`** (13 contractions; every `V`, `a`). -/
theorem K₂_app (V a : GT α) : GT.Steps (K₂ V ⬝ a) (KN V a) := by
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appL (GT.Step.S_red _ _ _)))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _)))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appL (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.S_red _ _ _)) ?_
  exact GT.Steps.refl _

/-- **The K(V) twin law**, for every `V`, `a`. -/
theorem K_app_joinable (V a : GT α) : Join (K₁ V ⬝ a) (K₂ V ⬝ a) := ⟨KN V a, K₁_app V a, K₂_app V a⟩

/-- The same law through Θ̂ and the side identity. -/
theorem K_app_joinable_Θh (V a : GT α) : Join (K₁ V ⬝ a) (K₂ V ⬝ a) := Θh_app_joinable (K_side V a)

-- ### Normal forms in `C45.GT`

/-- `t` is normal: no step. -/
def Normal (t : GT α) : Prop := ∀ u, ¬ GT.Step t u

theorem Normal.steps_eq {t u : GT α} (h : Normal t) (hs : GT.Steps t u) : t = u := by
  cases hs with
  | refl => rfl
  | tail s _ => exact absurd s (h _)

/-- Joinable normal forms are equal. -/
theorem Join.eq_of_normal {t u : GT α} (h : Join t u) (ht : Normal t) (hu : Normal u) : t = u :=
  let ⟨_, h₁, h₂⟩ := h
  (ht.steps_eq h₁).trans (hu.steps_eq h₂).symm

theorem nf_S : Normal (S : GT α) := fun _ h => nomatch h

theorem nf_c (a : α) : Normal (c a) := fun _ h => nomatch h

theorem nf_SA {A : GT α} (hA : Normal A) : Normal (S ⬝ A) := by
  intro u h
  cases h with
  | appL h => exact nf_S _ h
  | appR h => exact hA _ h

theorem nf_SAB {A B : GT α} (hA : Normal A) (hB : Normal B) : Normal (S ⬝ A ⬝ B) := by
  intro u h
  cases h with
  | appL h => exact nf_SA hA _ h
  | appR h => exact hB _ h

theorem nf_cA {a : α} {A : GT α} (hA : Normal A) : Normal (c a ⬝ A) := by
  intro u h
  cases h with
  | appL h => exact nf_c a _ h
  | appR h => exact hA _ h

/-- `K₁ V` is normal for normal `V`. -/
theorem K₁_nf {V : GT α} (hV : Normal V) : Normal (K₁ V) :=
  nf_SAB (nf_SAB (nf_SA nf_S) (nf_SAB (nf_SA hV) nf_S)) (nf_SAB (nf_SAB nf_S (nf_SA hV)) nf_S)

/-- `K₂ V` is normal for normal `V`. -/
theorem K₂_nf {V : GT α} (hV : Normal V) : Normal (K₂ V) :=
  nf_SAB (nf_SAB (nf_SAB (nf_SA hV) nf_S) (nf_SAB (nf_SAB nf_S (nf_SA hV)) nf_S)) (nf_SAB (nf_SA (nf_SAB nf_S hV)) nf_S)

/-- `K₁ V ≠ K₂ V` (the first root children `S (S S) _` / `S (S (S V) S) _` differ at `S` against `S (S V)`). -/
theorem K_ne_term (V : GT α) : K₁ V ≠ K₂ V := by
  intro h
  simp [K₁, K₂] at h

/-- For normal `V` the bare sides are not convertible. -/
theorem K_ne {V : GT α} (hV : Normal V) : ¬ Join (K₁ V) (K₂ V) := fun h =>
  K_ne_term V (h.eq_of_normal (K₁_nf hV) (K₂_nf hV))

-- ### Twins and irreducibility with free atoms (R56 §3.3)

/-- `appN t n = t v₁ … v_n` with the free atoms `v_i = c i`. -/
def appN (t : GT Nat) : Nat → GT Nat
  | 0 => t
  | n + 1 => appN t n ⬝ c (n + 1)

/-- `x`, `y` are twins at arity `n`: `x v₁ … v_n` and `y v₁ … v_n` join. -/
def TwinAt (n : Nat) (x y : GT Nat) : Prop := Join (appN x n) (appN y n)

/-- `x`, `y` are twins at some arity (R56's twin condition without its normality / distinctness side conditions, and
with a common reduct rather than a common normal form). -/
def Twin (x y : GT Nat) : Prop := ∃ n, TwinAt n x y

/-- `Rel x y`: `x = C[σ⃗]`, `y = C[σ⃗′]` for a multi-hole context `C` (possibly `□`) with a `Twin` pair at each hole. -/
inductive Rel : GT Nat → GT Nat → Prop
  | hole {x y : GT Nat} : Twin x y → Rel x y
  | app {f f' x x' : GT Nat} : Rel f f' → Rel x x' → Rel (f ⬝ x) (f' ⬝ x')

/-- **Reducible** (R56 §3.3, liberal form): a context `C ≠ □` (an application at the root) with `Twin` pairs at the
holes. -/
def Reducible (x y : GT Nat) : Prop := ∃ f x' f' y', x = f ⬝ x' ∧ y = f' ⬝ y' ∧ Rel f f' ∧ Rel x' y'

/-- **Irreducible**: not reducible (stronger than R56's notion, since `Twin` and `Reducible` are more liberal). -/
def Irreducible (x y : GT Nat) : Prop := ¬ Reducible x y

/-- A twin at arity `n` is a twin at every larger arity. -/
theorem TwinAt.add {n : Nat} {x y : GT Nat} (h : TwinAt n x y) : ∀ m, TwinAt (n + m) x y
  | 0 => h
  | m + 1 =>
    let ⟨w, h₁, h₂⟩ := TwinAt.add h m
    ⟨w ⬝ c (n + m + 1), GT.Steps.congL h₁, GT.Steps.congL h₂⟩

/-- The head (leftmost leaf) of a term. -/
def hd : GT α → GT α
  | .app f _ => hd f
  | t => t

/-- An atom at the head stays at the head under a step. -/
theorem step_hd {t u : GT α} {a : α} (h : GT.Step t u) : hd t = c a → hd u = c a := by
  induction h with
  | S_red => intro ht; simp [hd] at ht
  | appL _ ih => exact ih
  | appR _ => exact id

/-- An atom at the head stays at the head under reduction. -/
theorem steps_hd {t u : GT α} {a : α} (h : GT.Steps t u) (ht : hd t = c a) : hd u = c a := by
  induction h with
  | refl => exact ht
  | tail s _ ih => exact ih (step_hd s ht)

/-- Extending an atom-headed reduct of `x v₁ … v_k` to every larger arity. -/
theorem appN_hd {x u : GT Nat} {k i : Nat} (hx : GT.Steps (appN x k) u) (hu : hd u = c i) :
    ∀ m, ∃ u', GT.Steps (appN x (k + m)) u' ∧ hd u' = c i
  | 0 => ⟨u, hx, hu⟩
  | m + 1 =>
    let ⟨u', h₁, h₂⟩ := appN_hd hx hu m
    ⟨u' ⬝ c (k + m + 1), GT.Steps.congL h₁, h₂⟩

/-- **Distinct head atoms ⇒ twins at no arity**: if `x v₁ … v_k` and `y v₁ … v_k` reduce to terms headed by different
atoms, then `x`, `y` are not twins at any arity (lower arities lift to `k`; at arity ≥ `k` a common reduct would carry
both heads). -/
theorem not_twin_of_hd {x y u w : GT Nat} {k i j : Nat} (hij : i ≠ j)
    (hx : GT.Steps (appN x k) u) (hu : hd u = c i) (hy : GT.Steps (appN y k) w) (hw : hd w = c j) :
    ∀ n, ¬ TwinAt n x y := by
  intro n h
  obtain ⟨z, hz₁, hz₂⟩ := h.add k
  rw [Nat.add_comm n k] at hz₁ hz₂
  obtain ⟨u', hu₁, hu₂⟩ := appN_hd hx hu n
  obtain ⟨w', hw₁, hw₂⟩ := appN_hd hy hw n
  obtain ⟨z₁, h₁, h₂⟩ := GT.Steps.confluence hu₁ hz₁
  obtain ⟨z₂, h₃, h₄⟩ := GT.Steps.confluence hw₁ (hz₂.trans h₂)
  have e₁ := steps_hd (h₁.trans h₄) hu₂
  have e₂ := steps_hd h₃ hw₂
  rw [e₁] at e₂
  exact hij (GT.c.inj e₂)

/-- The first argument of an atom-headed spine `c a t₁ t₂ …` (`none` for other terms). -/
def arg1 : GT α → Option (GT α)
  | .app (.c _) x => some x
  | .app f _ => arg1 f
  | _ => none

/-- Every step yields an application. -/
theorem step_app {t u : GT α} (h : GT.Step t u) : ∃ f x, u = f ⬝ x := by
  cases h <;> exact ⟨_, _, rfl⟩

/-- On an atom-headed spine a step changes the first argument at most by a step. -/
theorem step_arg1 {t u : GT α} {a : α} (h : GT.Step t u) :
    hd t = c a → ∀ p, arg1 t = some p → ∃ p', arg1 u = some p' ∧ GT.Steps p p' := by
  induction h with
  | S_red => intro ht; simp [hd] at ht
  | @appL f f' x hs ih =>
    intro ht p hp
    cases f with
    | S => cases hs
    | c b => cases hs
    | app g y =>
      obtain ⟨g', y', rfl⟩ := step_app hs
      exact ih ht p hp
  | @appR f x x' hs _ =>
    intro ht p hp
    cases f with
    | S => simp [hd] at ht
    | c b =>
      cases hp
      exact ⟨x', rfl, GT.Steps.single hs⟩
    | app g y => exact ⟨p, hp, GT.Steps.refl _⟩

/-- On an atom-headed spine the first argument only reduces in place. -/
theorem steps_arg1 {t u : GT α} {a : α} (h : GT.Steps t u) :
    hd t = c a → ∀ p, arg1 t = some p → ∃ p', arg1 u = some p' ∧ GT.Steps p p' := by
  induction h with
  | refl => intro _ p hp; exact ⟨p, hp, GT.Steps.refl _⟩
  | tail s _ ih =>
    intro ht p hp
    obtain ⟨q, hq, hpq⟩ := step_arg1 s ht p hp
    obtain ⟨r, hr, hqr⟩ := ih (step_hd s ht) q hq
    exact ⟨r, hr, hpq.trans hqr⟩

/-- Extending an atom-headed reduct with a given first argument to every larger arity. -/
theorem appN_hd_arg1 {x u p : GT Nat} {k i : Nat} (hx : GT.Steps (appN x k) u) (hu : hd u = c i)
    (hp : arg1 u = some p) : ∀ m, ∃ u', GT.Steps (appN x (k + m)) u' ∧ hd u' = c i ∧ arg1 u' = some p
  | 0 => ⟨u, hx, hu, hp⟩
  | m + 1 => by
    obtain ⟨u', h₁, h₂, h₃⟩ := appN_hd_arg1 hx hu hp m
    refine ⟨u' ⬝ c (k + m + 1), GT.Steps.congL h₁, h₂, ?_⟩
    cases u' with
    | S => cases h₃
    | c _ => cases h₃
    | app g y => exact h₃

/-- **Non-joinable first arguments ⇒ twins at no arity**: if `x v₁ … v_k` and `y v₁ … v_k` reduce to spines headed by
the same atom whose first arguments `p`, `q` do not join, then `x`, `y` are not twins at any arity. -/
theorem not_twin_of_arg1 {x y u w p q : GT Nat} {k i : Nat}
    (hx : GT.Steps (appN x k) u) (hu : hd u = c i) (hpu : arg1 u = some p)
    (hy : GT.Steps (appN y k) w) (hw : hd w = c i) (hqw : arg1 w = some q) (hpq : ¬ Join p q) :
    ∀ n, ¬ TwinAt n x y := by
  intro n h
  obtain ⟨z, hz₁, hz₂⟩ := h.add k
  rw [Nat.add_comm n k] at hz₁ hz₂
  obtain ⟨u', hu₁, hu₂, hu₃⟩ := appN_hd_arg1 hx hu hpu n
  obtain ⟨w', hw₁, hw₂, hw₃⟩ := appN_hd_arg1 hy hw hqw n
  obtain ⟨z₁, h₁, h₂⟩ := GT.Steps.confluence hu₁ hz₁
  obtain ⟨z₂, h₃, h₄⟩ := GT.Steps.confluence hw₁ (hz₂.trans h₂)
  obtain ⟨p', hp₁, hp₂⟩ := steps_arg1 (h₁.trans h₄) hu₂ p hu₃
  obtain ⟨q', hq₁, hq₂⟩ := steps_arg1 h₃ hw₂ q hw₃
  rw [hp₁, Option.some.injEq] at hq₁
  subst hq₁
  exact hpq ⟨p', hp₂, hq₂⟩

/-- `Sub o t`: `o` occurs in `t`. -/
inductive Sub (o : GT α) : GT α → Prop
  | refl : Sub o o
  | left {f x : GT α} : Sub o f → Sub o (f ⬝ x)
  | right {f x : GT α} : Sub o x → Sub o (f ⬝ x)

/-- **An occurrence of a normal, atom-headed term survives every step** (S is non-erasing, and such a term is neither a
redex nor a part of a redex's spine). -/
theorem step_sub {o : GT α} {a : α} (ho : Normal o) (hh : hd o = c a) {t u : GT α} (h : GT.Step t u) :
    Sub o t → Sub o u := by
  induction h with
  | S_red p q r =>
    intro hs
    cases hs with
    | refl => simp [hd] at hh
    | left h₁ =>
      cases h₁ with
      | refl => simp [hd] at hh
      | left h₂ =>
        cases h₂ with
        | refl => simp [hd] at hh
        | left h₃ => cases h₃ with | refl => simp [hd] at hh
        | right h₃ => exact .left (.left h₃)
      | right h₂ => exact .right (.left h₂)
    | right h₁ => exact .left (.right h₁)
  | appL hs ih =>
    intro h'
    cases h' with
    | refl => exact absurd (GT.Step.appL hs) (ho _)
    | left h₁ => exact .left (ih h₁)
    | right h₁ => exact .right h₁
  | appR hs ih =>
    intro h'
    cases h' with
    | refl => exact absurd (GT.Step.appR hs) (ho _)
    | left h₁ => exact .left h₁
    | right h₁ => exact .right (ih h₁)

/-- Occurrences of a normal, atom-headed term survive reduction. -/
theorem steps_sub {o : GT α} {a : α} (ho : Normal o) (hh : hd o = c a) {t u : GT α} (h : GT.Steps t u)
    (hs : Sub o t) : Sub o u := by
  induction h with
  | refl => exact hs
  | tail s _ ih => exact ih (step_sub ho hh s hs)

/-- A normal `p` and a `q` containing a normal, atom-headed `o` that `p` lacks do not join. -/
theorem not_join_of_sub {p q o : GT α} {a : α} (hp : Normal p) (ho : Normal o) (hh : hd o = c a) (hq : Sub o q)
    (hno : ¬ Sub o p) : ¬ Join p q := by
  rintro ⟨w, h₁, h₂⟩
  rw [← hp.steps_eq h₁] at h₂
  exact hno (steps_sub ho hh h₂ hq)

-- ### The four sub-pairs of K(V)'s right root child

/-- Position 1, side 1: `S (S S (S V)) S v₁ ⟶* v₁ (S v₁) (V (S v₁) (v₁ (S v₁)))` (4 contractions). -/
theorem B₁_red (V : GT Nat) :
    GT.Steps (S ⬝ (S ⬝ S ⬝ (S ⬝ V)) ⬝ S ⬝ c 1) (c 1 ⬝ (S ⬝ c 1) ⬝ (V ⬝ (S ⬝ c 1) ⬝ (c 1 ⬝ (S ⬝ c 1)))) := by
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.S_red _ _ _)) ?_
  exact GT.Steps.refl _

/-- Position 1, side 2: `S (S (S S V)) S v₁ ⟶* v₁ Q (v₁ (S v₁) Q)`, `Q = V (S v₁) (v₁ (S v₁))` (5 contractions). -/
theorem B₂_red (V : GT Nat) :
    GT.Steps (S ⬝ (S ⬝ (S ⬝ S ⬝ V)) ⬝ S ⬝ c 1)
      (c 1 ⬝ (V ⬝ (S ⬝ c 1) ⬝ (c 1 ⬝ (S ⬝ c 1))) ⬝ (c 1 ⬝ (S ⬝ c 1) ⬝ (V ⬝ (S ⬝ c 1) ⬝ (c 1 ⬝ (S ⬝ c 1))))) := by
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  exact GT.Steps.refl _

/-- Position 10, side 1 (arity 2): head `v₂` (4 contractions). -/
theorem P10₁_red (V : GT Nat) :
    GT.Steps (S ⬝ (S ⬝ S ⬝ (S ⬝ V)) ⬝ c 1 ⬝ c 2) (c 2 ⬝ (c 1 ⬝ c 2) ⬝ (V ⬝ (c 1 ⬝ c 2) ⬝ (c 2 ⬝ (c 1 ⬝ c 2)))) := by
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.S_red _ _ _)) ?_
  exact GT.Steps.refl _

/-- Position 10, side 2 (arity 2): head `v₁` (4 contractions). -/
theorem P10₂_red (V : GT Nat) :
    GT.Steps (S ⬝ (S ⬝ (S ⬝ S ⬝ V)) ⬝ c 1 ⬝ c 2)
      (c 1 ⬝ c 2 ⬝ (c 2 ⬝ (c 1 ⬝ c 2)) ⬝ (V ⬝ (c 1 ⬝ c 2) ⬝ (c 2 ⬝ (c 1 ⬝ c 2)))) := by
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  exact GT.Steps.refl _

/-- Position 101, side 1 (arity 2): head `v₁` (3 contractions). -/
theorem P101₁_red (V : GT Nat) : GT.Steps (S ⬝ S ⬝ (S ⬝ V) ⬝ c 1 ⬝ c 2) (c 1 ⬝ c 2 ⬝ (V ⬝ c 2 ⬝ (c 1 ⬝ c 2))) := by
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.S_red _ _ _)) ?_
  exact GT.Steps.refl _

/-- Position 101, side 2 (arity 2): head `v₂` (3 contractions). -/
theorem P101₂_red (V : GT Nat) :
    GT.Steps (S ⬝ (S ⬝ S ⬝ V) ⬝ c 1 ⬝ c 2) (c 2 ⬝ (c 1 ⬝ c 2) ⬝ (V ⬝ c 2 ⬝ (c 1 ⬝ c 2))) := by
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  exact GT.Steps.refl _

/-- Position 1010, side 1 (arity 3): `S S v₁ v₂ v₃ ⟶* v₂ v₃ (v₁ v₂ v₃)` (2 contractions). -/
theorem P1010₁_red : GT.Steps (S ⬝ S ⬝ c 1 ⬝ c 2 ⬝ c 3 : GT Nat) (c 2 ⬝ c 3 ⬝ (c 1 ⬝ c 2 ⬝ c 3)) := by
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  exact GT.Steps.refl _

/-- Position 1010, side 2 (arity 3): `S v₁ v₂ v₃ ⟶* v₁ v₃ (v₂ v₃)` (1 contraction). -/
theorem P1010₂_red : GT.Steps (S ⬝ c 1 ⬝ c 2 ⬝ c 3 : GT Nat) (c 1 ⬝ c 3 ⬝ (c 2 ⬝ c 3)) := by
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  exact GT.Steps.refl _

/-- Position 1010 (`S S` / `S`) is a twin at no arity. -/
theorem not_twin_1010 : ∀ n, ¬ TwinAt n (S ⬝ S) S :=
  not_twin_of_hd (k := 3) (i := 2) (j := 1) (by decide) P1010₁_red rfl P1010₂_red rfl

/-- Position 101 (`S S (S V)` / `S (S S V)`) is a twin at no arity, for every `V`. -/
theorem not_twin_101 (V : GT Nat) : ∀ n, ¬ TwinAt n (S ⬝ S ⬝ (S ⬝ V)) (S ⬝ (S ⬝ S ⬝ V)) :=
  not_twin_of_hd (k := 2) (i := 1) (j := 2) (by decide) (P101₁_red V) rfl (P101₂_red V) rfl

/-- Position 10 (`S (S S (S V))` / `S (S (S S V))`) is a twin at no arity, for every `V`. -/
theorem not_twin_10 (V : GT Nat) : ∀ n, ¬ TwinAt n (S ⬝ (S ⬝ S ⬝ (S ⬝ V))) (S ⬝ (S ⬝ (S ⬝ S ⬝ V))) :=
  not_twin_of_hd (k := 2) (i := 2) (j := 1) (by decide) (P10₁_red V) rfl (P10₂_red V) rfl

/-- `S v₁` and `V (S v₁) (v₁ (S v₁))` never join, for every `V`. -/
theorem not_join_SV (V : GT Nat) : ¬ Join (S ⬝ c 1) (V ⬝ (S ⬝ c 1) ⬝ (c 1 ⬝ (S ⬝ c 1))) := by
  refine not_join_of_sub (o := c 1 ⬝ (S ⬝ c 1)) (a := 1) (nf_SA (nf_c 1)) (nf_cA (nf_SA (nf_c 1))) rfl
    (Sub.right Sub.refl) ?_
  intro h
  cases h with
  | left h => cases h
  | right h => cases h

/-- Position 1 (`S (S S (S V)) S` / `S (S (S S V)) S`) is a twin at no arity, for every `V`. -/
theorem not_twin_1 (V : GT Nat) : ∀ n, ¬ TwinAt n (S ⬝ (S ⬝ S ⬝ (S ⬝ V)) ⬝ S) (S ⬝ (S ⬝ (S ⬝ S ⬝ V)) ⬝ S) :=
  not_twin_of_arg1 (k := 1) (i := 1) (B₁_red V) rfl rfl (B₂_red V) rfl rfl (not_join_SV V)

/-- No context relates position 1010. -/
theorem not_rel_1010 : ¬ Rel (S ⬝ S) S := by
  intro h
  cases h with
  | hole ht => obtain ⟨n, hn⟩ := ht; exact not_twin_1010 n hn

/-- No context relates position 101. -/
theorem not_rel_101 (V : GT Nat) : ¬ Rel (S ⬝ S ⬝ (S ⬝ V)) (S ⬝ (S ⬝ S ⬝ V)) := by
  intro h
  cases h with
  | hole ht => obtain ⟨n, hn⟩ := ht; exact not_twin_101 V n hn
  | app hf _ => exact not_rel_1010 hf

/-- No context relates position 10. -/
theorem not_rel_10 (V : GT Nat) : ¬ Rel (S ⬝ (S ⬝ S ⬝ (S ⬝ V))) (S ⬝ (S ⬝ (S ⬝ S ⬝ V))) := by
  intro h
  cases h with
  | hole ht => obtain ⟨n, hn⟩ := ht; exact not_twin_10 V n hn
  | app _ hx => exact not_rel_101 V hx

/-- No context relates position 1 (the right root children of K(V)). -/
theorem not_rel_1 (V : GT Nat) : ¬ Rel (S ⬝ (S ⬝ S ⬝ (S ⬝ V)) ⬝ S) (S ⬝ (S ⬝ (S ⬝ S ⬝ V)) ⬝ S) := by
  intro h
  cases h with
  | hole ht => obtain ⟨n, hn⟩ := ht; exact not_twin_1 V n hn
  | app hf _ => exact not_rel_10 V hf

/-- **K(V) is irreducible for every `V`** (R57 §3.2, post-review argument m7). -/
theorem K_irreducible (V : GT Nat) : Irreducible (K₁ V) (K₂ V) := by
  rintro ⟨f, x, f', y, h₁, h₂, -, hr⟩
  simp only [K₁, K₂, GT.app.injEq] at h₁ h₂
  obtain ⟨-, rfl⟩ := h₁
  obtain ⟨-, rfl⟩ := h₂
  exact not_rel_1 V hr

/-- K(V) is an arity-1 twin pair with free atoms, for every `V`. -/
theorem K_twinAt1 (V : GT Nat) : TwinAt 1 (K₁ V) (K₂ V) := K_app_joinable V (c 1)

/-- κ with free atoms: `Free.κ₁ = K₁ S`. -/
def κ₁ : GT α := K₁ S

/-- κ with free atoms: `Free.κ₂ = K₂ S`. -/
def κ₂ : GT α := K₂ S

/-- The normal form of `κ₁ a` and `κ₂ a` for an atom `a` (50 leaves; R57 §3.2). -/
def κN (a : GT α) : GT α :=
  a ⬝ (a ⬝ (S ⬝ a) ⬝ (a ⬝ (S ⬝ a) ⬝ (S ⬝ (S ⬝ a) ⬝ (a ⬝ (S ⬝ a))))) ⬝
    (a ⬝ (S ⬝ a) ⬝ (S ⬝ (S ⬝ a) ⬝ (a ⬝ (S ⬝ a))) ⬝ (a ⬝ (S ⬝ a) ⬝ (a ⬝ (S ⬝ a) ⬝ (S ⬝ (S ⬝ a) ⬝ (a ⬝ (S ⬝ a)))))) ⬝
    (a ⬝ (S ⬝ (S ⬝ a) ⬝ (a ⬝ (S ⬝ a))) ⬝ (a ⬝ (S ⬝ a) ⬝ (S ⬝ (S ⬝ a) ⬝ (a ⬝ (S ⬝ a)))))

/-- **`κ₁ a ⟶* κN a`** (26 contractions; every `a`). -/
theorem κ₁_app (a : GT α) : GT.Steps (κ₁ ⬝ a) (κN a) := by
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.appL (GT.Step.S_red _ _ _)))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _)))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appL (GT.Step.S_red _ _ _)))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appL (GT.Step.appL (GT.Step.S_red _ _ _))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appL (GT.Step.S_red _ _ _)))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appL (GT.Step.appR (GT.Step.S_red _ _ _))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.appR (GT.Step.appL (GT.Step.S_red _ _ _)))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _)))))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appL (GT.Step.appR (GT.Step.S_red _ _ _)))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appL (GT.Step.appR (GT.Step.S_red _ _ _)))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appR (GT.Step.appL (GT.Step.S_red _ _ _)))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _)))) ?_
  exact GT.Steps.refl _

/-- **`κ₂ a ⟶* κN a`** (23 contractions; every `a`). -/
theorem κ₂_app (a : GT α) : GT.Steps (κ₂ ⬝ a) (κN a) := by
  refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.appL (GT.Step.S_red _ _ _)))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _)))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appL (GT.Step.S_red _ _ _)))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appL (GT.Step.appL (GT.Step.S_red _ _ _))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appL (GT.Step.S_red _ _ _)))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appL (GT.Step.appR (GT.Step.S_red _ _ _))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.appR (GT.Step.appL (GT.Step.S_red _ _ _)))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _))))) ?_
  refine GT.Steps.tail (GT.Step.appL (GT.Step.appR (GT.Step.appR (GT.Step.appR (GT.Step.appR (GT.Step.S_red _ _ _)))))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.appL (GT.Step.S_red _ _ _))) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.S_red _ _ _)) ?_
  refine GT.Steps.tail (GT.Step.appR (GT.Step.S_red _ _ _)) ?_
  exact GT.Steps.refl _

/-- An atom-headed application of normal terms is normal. -/
theorem nf_app_of_hd {f x : GT α} {a : α} (hf : Normal f) (hx : Normal x) (hh : hd f = c a) : Normal (f ⬝ x) := by
  intro u h
  cases h with
  | S_red => simp [hd] at hh
  | appL h => exact hf _ h
  | appR h => exact hx _ h

/-- `κN v₁` is normal. -/
theorem κN_nf : Normal (κN (c 1 : GT Nat)) := by
  repeat (first | exact nf_S | exact nf_c _ | refine nf_SAB ?_ ?_ | refine nf_SA ?_ | refine nf_app_of_hd ?_ ?_ rfl)

/-- `x`, `y` are arity-1 twins in R56's exact sense: `x v₁` and `y v₁` have the same normal form. -/
def NfTwin1 (x y : GT Nat) : Prop := ∃ w, Normal w ∧ GT.Steps (appN x 1) w ∧ GT.Steps (appN y 1) w

/-- **κ is an arity-1 twin pair in R56's exact sense** (same normal form after one free atom). -/
theorem kappa_nfTwin1 : NfTwin1 κ₁ κ₂ := ⟨_, κN_nf, κ₁_app _, κ₂_app _⟩

-- ### An infinite normalising subfamily: `V = Sw (j + 2)`, `Sw (j + 1) = S (Sw j) S`

/-- `Sw 0 = S`, `Sw (j + 1) = S (Sw j) S`. -/
def Sw : Nat → GT α
  | 0 => S
  | j + 1 => S ⬝ Sw j ⬝ S

/-- Every `Sw j` is normal. -/
theorem Sw_nf : ∀ j, Normal (Sw j : GT α)
  | 0 => nf_S
  | j + 1 => nf_SAB (Sw_nf j) nf_S

/-- `Sw` is injective. -/
theorem Sw_injective : ∀ {i j : Nat}, (Sw i : GT α) = Sw j → i = j
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by simp [Sw] at h
  | _ + 1, 0, h => by simp [Sw] at h
  | i + 1, j + 1, h => by
    simp only [Sw, GT.app.injEq, true_and, and_true] at h
    rw [Sw_injective h]

/-- `reps t x j = t x … x` (`j` copies of `x`). -/
def reps (t x : GT α) : Nat → GT α
  | 0 => t
  | j + 1 => reps t x j ⬝ x

theorem reps_steps {t t' : GT α} (x : GT α) (h : GT.Steps t t') : ∀ j, GT.Steps (reps t x j) (reps t' x j)
  | 0 => h
  | j + 1 => GT.Steps.congL (reps_steps x h j)

/-- An atom-headed normal `t` followed by `j` copies of a normal `x` is normal and keeps its head. -/
theorem reps_nf {t x : GT α} {i : α} (ht : Normal t) (hh : hd t = c i) (hx : Normal x) :
    ∀ j, Normal (reps t x j) ∧ hd (reps t x j) = c i
  | 0 => ⟨ht, hh⟩
  | j + 1 => ⟨nf_app_of_hd (reps_nf ht hh hx j).1 hx (reps_nf ht hh hx j).2, (reps_nf ht hh hx j).2⟩

/-- `Sw (j + 2) p ⟶* p (S p) (S p (S p)) (S p) … (S p)` (`j` trailing copies; induction on `j`). -/
theorem Sw_app (p : GT α) : ∀ j, GT.Steps (Sw (j + 2) ⬝ p) (reps (p ⬝ (S ⬝ p) ⬝ (S ⬝ p ⬝ (S ⬝ p))) (S ⬝ p) j)
  | 0 => by
    refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
    refine GT.Steps.tail (GT.Step.appL (GT.Step.S_red _ _ _)) ?_
    refine GT.Steps.tail (GT.Step.S_red _ _ _) ?_
    exact GT.Steps.refl _
  | j + 1 => GT.Steps.tail (GT.Step.S_red _ _ _) (GT.Steps.congL (Sw_app p j))

/-- The normal form of `Sw (j + 2) (S a) (a (S a))`:
`a (S (S a) (S (S a))) (S (S a) (S (S a) (S (S a)))) (S (S a)) … (S (S a)) (a (S a))`. -/
def Wn (j : Nat) (a : GT α) : GT α :=
  reps (a ⬝ (S ⬝ (S ⬝ a) ⬝ (S ⬝ (S ⬝ a))) ⬝ (S ⬝ (S ⬝ a) ⬝ (S ⬝ (S ⬝ a) ⬝ (S ⬝ (S ⬝ a))))) (S ⬝ (S ⬝ a)) j ⬝
    (a ⬝ (S ⬝ a))

theorem W_steps (j : Nat) (a : GT α) : GT.Steps (Sw (j + 2) ⬝ (S ⬝ a) ⬝ (a ⬝ (S ⬝ a))) (Wn j a) :=
  GT.Steps.congL ((Sw_app (S ⬝ a) j).trans (reps_steps _ (GT.Steps.single (GT.Step.S_red _ _ _)) j))

/-- `KN V a` with its three copies of `W = V (S a) (a (S a))` made explicit. -/
def KNW (W a : GT α) : GT α := W ⬝ (a ⬝ (S ⬝ a) ⬝ W) ⬝ (a ⬝ W ⬝ (a ⬝ (S ⬝ a) ⬝ W))

theorem KN_eq (V a : GT α) : KN V a = KNW (V ⬝ (S ⬝ a) ⬝ (a ⬝ (S ⬝ a))) a := rfl

theorem KNW_steps {W W' : GT α} (a : GT α) (h : GT.Steps W W') : GT.Steps (KNW W a) (KNW W' a) :=
  GT.Steps.congApp (GT.Steps.congApp h (GT.Steps.congR h)) (GT.Steps.congApp (GT.Steps.congR h) (GT.Steps.congR h))

/-- `Wn j v₁` is normal and `v₁`-headed. -/
theorem Wn_nf (j : Nat) : Normal (Wn j (c 1 : GT Nat)) ∧ hd (Wn j (c 1 : GT Nat)) = c 1 := by
  have hA : Normal (S ⬝ (S ⬝ c 1) ⬝ (S ⬝ (S ⬝ c 1)) : GT Nat) := nf_SAB (nf_SA (nf_c 1)) (nf_SA (nf_SA (nf_c 1)))
  have hB : Normal (S ⬝ (S ⬝ c 1) ⬝ (S ⬝ (S ⬝ c 1) ⬝ (S ⬝ (S ⬝ c 1))) : GT Nat) :=
    nf_SAB (nf_SA (nf_c 1)) (nf_SAB (nf_SA (nf_c 1)) (nf_SA (nf_SA (nf_c 1))))
  have h := reps_nf (nf_app_of_hd (nf_app_of_hd (nf_c 1) hA rfl) hB rfl) rfl (nf_SA (nf_SA (nf_c 1))) j
  exact ⟨nf_app_of_hd h.1 (nf_cA (nf_SA (nf_c 1))) h.2, h.2⟩

/-- **`K(Sw (j + 2))` is an arity-1 twin pair in R56's exact sense** (a common normal form), for every `j`. -/
theorem Sw_nfTwin1 (j : Nat) : NfTwin1 (K₁ (Sw (j + 2))) (K₂ (Sw (j + 2))) := by
  have hW := Wn_nf j
  have hR : Normal (c 1 ⬝ (S ⬝ c 1) ⬝ Wn j (c 1) : GT Nat) := nf_app_of_hd (nf_cA (nf_SA (nf_c 1))) hW.1 rfl
  have hT : Normal (c 1 ⬝ Wn j (c 1) ⬝ (c 1 ⬝ (S ⬝ c 1) ⬝ Wn j (c 1)) : GT Nat) :=
    nf_app_of_hd (nf_cA hW.1) hR rfl
  refine ⟨KNW (Wn j (c 1)) (c 1), nf_app_of_hd (nf_app_of_hd hW.1 hR hW.2) hT hW.2, ?_, ?_⟩
  · exact (K₁_app _ _).trans (KNW_steps _ (W_steps j (c 1)))
  · exact (K₂_app _ _).trans (KNW_steps _ (W_steps j (c 1)))

-- ### R56's reducibility, verbatim, implies `Reducible`

/-- R56's twin condition: normal, distinct, and a common normal form after `n` free atoms, for some `n`. -/
def R56Twin (x y : GT Nat) : Prop :=
  Normal x ∧ Normal y ∧ x ≠ y ∧ ∃ n w, Normal w ∧ GT.Steps (appN x n) w ∧ GT.Steps (appN y n) w

/-- `R56Rel b x y`: `x = C[σ⃗]`, `y = C[σ⃗′]` for a context `C` over `{S, □}` with an `R56Twin` pair at each hole;
`b` records whether `C` has a hole. -/
inductive R56Rel : Bool → GT Nat → GT Nat → Prop
  | leafS : R56Rel false S S
  | hole {x y : GT Nat} : R56Twin x y → R56Rel true x y
  | app {b b' : Bool} {f f' x x' : GT Nat} : R56Rel b f f' → R56Rel b' x x' → R56Rel (b || b') (f ⬝ x) (f' ⬝ x')

/-- **R56's reducibility** (§3.3): a context `C ≠ □` with `n ≥ 1` holes and `R56Twin` pairs at the holes (each hole
pair is a proper sub-pair, hence smaller). -/
def R56Reducible (x y : GT Nat) : Prop :=
  ∃ b b' f x' f' y', x = f ⬝ x' ∧ y = f' ⬝ y' ∧ R56Rel b f f' ∧ R56Rel b' x' y' ∧ (b || b') = true

theorem R56Rel.rel {b : Bool} {x y : GT Nat} (h : R56Rel b x y) : Rel x y := by
  induction h with
  | leafS => exact .hole ⟨0, GT.S, GT.Steps.refl _, GT.Steps.refl _⟩
  | hole ht => obtain ⟨-, -, -, n, w, -, h₁, h₂⟩ := ht; exact .hole ⟨n, w, h₁, h₂⟩
  | app _ _ ihf ihx => exact .app ihf ihx

/-- **R56-reducible ⇒ `Reducible`**; so `Irreducible` implies R56's irreducibility. -/
theorem R56Reducible.reducible {x y : GT Nat} (h : R56Reducible x y) : Reducible x y :=
  let ⟨_, _, f, x', f', y', h₁, h₂, hf, hx, _⟩ := h
  ⟨f, x', f', y', h₁, h₂, hf.rel, hx.rel⟩

theorem Irreducible.not_R56Reducible {x y : GT Nat} (h : Irreducible x y) : ¬ R56Reducible x y :=
  fun h' => h h'.reducible

/-- **κ is irreducible** (free atoms). -/
theorem kappa_irreducible : Irreducible κ₁ κ₂ := K_irreducible S

/-- **κ is an arity-1 twin pair** (free atoms). -/
theorem kappa_twinAt1 : TwinAt 1 κ₁ κ₂ := K_twinAt1 S

/-- **Every K(V), V normal, is an irreducible arity-1 twin pair of distinct normal terms** (free atoms). -/
theorem K_counterexample {V : GT Nat} (hV : Normal V) :
    Normal (K₁ V) ∧ Normal (K₂ V) ∧ K₁ V ≠ K₂ V ∧ ¬ Join (K₁ V) (K₂ V) ∧ TwinAt 1 (K₁ V) (K₂ V) ∧
      Irreducible (K₁ V) (K₂ V) :=
  ⟨K₁_nf hV, K₂_nf hV, K_ne_term V, K_ne hV, K_twinAt1 V, K_irreducible V⟩

end Free

-- ## Closed terms: the Θ̂ law, K(V), κ, and the schemas

open Term
open TwinFamilies (nf_S nf_SA nf_SAB)
open TwinSchemas (Θ₁ Θ₂ Ω₁ Ω₂)

/-- Reading a term over constant `Term`s as a `Term` (each constant is its own value). -/
def ev : GT Term → Term
  | .S => S
  | .c t => t
  | .app f x => app (ev f) (ev x)

theorem ev_step {t u : GT Term} (h : GT.Step t u) : ev t ⟶ ev u := by
  induction h with
  | S_red a b c => exact Step.S_red _ _ _
  | appL _ ih => exact Step.appL ih
  | appR _ ih => exact Step.appR ih

/-- **Free-atom chains specialise to every closed instance** (constants are only copied). -/
theorem ev_steps {t u : GT Term} (h : GT.Steps t u) : ev t ⟶* ev u := by
  induction h with
  | refl => exact Steps.refl _
  | tail s _ ih => exact Steps.tail (ev_step s) ih

/-- The `C45.GT` copy of a K-free term (`none` if the term contains `K`). -/
def emb : Term → Option (GT Nat)
  | .S => some .S
  | .K => none
  | .app f x =>
    match emb f, emb x with
    | some f', some x' => some (.app f' x')
    | _, _ => none

/-- `Θh₁ X Y₁ Y₂ = S (S (S S) Y₁) (S X Y₂)`. -/
def Θh₁ (X Y₁ Y₂ : Term) : Term := app (app S (app (app S (app S S)) Y₁)) (app (app S X) Y₂)

/-- `Θh₂ X Y₁ Y₂ Z = S (S Y₁ (S X Y₂)) (S Z Y₂)`. -/
def Θh₂ (X Y₁ Y₂ Z : Term) : Term := app (app S (app (app S Y₁) (app (app S X) Y₂))) (app (app S Z) Y₂)

/-- `Θh₁ X Y₁ Y₂ a ⟶* Y₁ a W (a (Y₁ a) W)`, `W = X a (Y₂ a)` (closed form of `Free.Θh₁_app`). -/
theorem Θh₁_app (X Y₁ Y₂ a : Term) :
    app (Θh₁ X Y₁ Y₂) a ⟶*
      app (app (app Y₁ a) (app (app X a) (app Y₂ a))) (app (app a (app Y₁ a)) (app (app X a) (app Y₂ a))) :=
  ev_steps (Free.Θh₁_app (.c X) (.c Y₁) (.c Y₂) (.c a))

/-- `Θh₂ X Y₁ Y₂ Z a ⟶* Y₁ a W (Z a (Y₂ a))` (closed form of `Free.Θh₂_app`). -/
theorem Θh₂_app (X Y₁ Y₂ Z a : Term) :
    app (Θh₂ X Y₁ Y₂ Z) a ⟶* app (app (app Y₁ a) (app (app X a) (app Y₂ a))) (app (app Z a) (app Y₂ a)) :=
  ev_steps (Free.Θh₂_app (.c X) (.c Y₁) (.c Y₂) (.c Z) (.c a))

/-- **The Θ̂ twin law** (closed terms): the side identity at `a` makes the two sides join at `a`. -/
theorem Θh_app_joinable {X Y₁ Y₂ Z a : Term}
    (side : Joinable (app (app Z a) (app Y₂ a)) (app (app a (app Y₁ a)) (app (app X a) (app Y₂ a)))) :
    Joinable (app (Θh₁ X Y₁ Y₂) a) (app (Θh₂ X Y₁ Y₂ Z) a) :=
  let ⟨_, h₁, h₂⟩ := side
  ⟨_, (Θh₁_app X Y₁ Y₂ a).trans (Steps.congApp (Steps.refl _) h₂),
    (Θh₂_app X Y₁ Y₂ Z a).trans (Steps.congApp (Steps.refl _) h₁)⟩

/-- **Θ is an instance of Θ̂**: `Θ(X, Y) = Θ̂(X, Y, Y, S S X)`. -/
theorem Θ_eq_Θh (X Y : Term) : Θ₁ X Y = Θh₁ X Y Y ∧ Θ₂ X Y = Θh₂ X Y Y (app (app S S) X) := ⟨rfl, rfl⟩

/-- Θ's side identity holds: `S S X a (Y a) ⟶* a (Y a) (X a (Y a))`. -/
theorem Θ_side (X Y a : Term) :
    Joinable (app (app (app (app S S) X) a) (app Y a)) (app (app a (app Y a)) (app (app X a) (app Y a))) :=
  ⟨_, ev_steps (Free.Θside_red (.c X) (.c Y) (.c a)), Steps.refl _⟩

/-- The Θ twin law recovered from the Θ̂ law and Θ's side identity. -/
theorem Θ_app_joinable_Θh (X Y a : Term) : Joinable (app (Θ₁ X Y) a) (app (Θ₂ X Y) a) :=
  Θh_app_joinable (Θ_side X Y a)

/-- `K₁ V = S (S (S S) (S (S V) S)) (S (S S (S V)) S)`. -/
def K₁ (V : Term) : Term :=
  app (app S (app (app S (app S S)) (app (app S (app S V)) S))) (app (app S (app (app S S) (app S V))) S)

/-- `K₂ V = S (S (S (S V) S) (S (S S (S V)) S)) (S (S (S S V)) S)`. -/
def K₂ (V : Term) : Term :=
  app (app S (app (app S (app (app S (app S V)) S)) (app (app S (app (app S S) (app S V))) S)))
    (app (app S (app S (app (app S S) V))) S)

/-- The common reduct `KN V a`. -/
def KN (V a : Term) : Term :=
  app (app (app (app V (app S a)) (app a (app S a))) (app (app a (app S a)) (app (app V (app S a)) (app a (app S a)))))
    (app (app a (app (app V (app S a)) (app a (app S a))))
      (app (app a (app S a)) (app (app V (app S a)) (app a (app S a)))))

/-- `K(V) = Θ̂(S S (S V), S (S V) S, S, S (S S V))`. -/
theorem K_eq_Θh (V : Term) :
    K₁ V = Θh₁ (app (app S S) (app S V)) (app (app S (app S V)) S) S ∧
      K₂ V = Θh₂ (app (app S S) (app S V)) (app (app S (app S V)) S) S (app S (app (app S S) V)) := ⟨rfl, rfl⟩

/-- `K(V)` is the closed reading of `Free.K` at the constant `V`. -/
theorem ev_K (V : Term) : ev (Free.K₁ (.c V)) = K₁ V ∧ ev (Free.K₂ (.c V)) = K₂ V := ⟨rfl, rfl⟩

/-- K's side identity holds (closed terms). -/
theorem K_side (V a : Term) :
    Joinable (app (app (app S (app (app S S) V)) a) (app S a))
      (app (app a (app (app (app S (app S V)) S) a)) (app (app (app (app S S) (app S V)) a) (app S a))) :=
  ⟨_, ev_steps (Free.Kside₁ (.c V) (.c a)), ev_steps (Free.Kside₂ (.c V) (.c a))⟩

/-- **`K₁ V a ⟶* KN V a`** for every `V`, `a`. -/
theorem K₁_app (V a : Term) : app (K₁ V) a ⟶* KN V a := ev_steps (Free.K₁_app (.c V) (.c a))

/-- **`K₂ V a ⟶* KN V a`** for every `V`, `a`. -/
theorem K₂_app (V a : Term) : app (K₂ V) a ⟶* KN V a := ev_steps (Free.K₂_app (.c V) (.c a))

/-- **The K(V) twin law**: `K₁ V a` and `K₂ V a` join for every `V`, `a`. -/
theorem K_app_joinable (V a : Term) : Joinable (app (K₁ V) a) (app (K₂ V) a) := ⟨KN V a, K₁_app V a, K₂_app V a⟩

/-- The same law through Θ̂ and K's side identity. -/
theorem K_app_joinable_Θh (V a : Term) : Joinable (app (K₁ V) a) (app (K₂ V) a) := Θh_app_joinable (K_side V a)

/-- **The certificate theorem for K(V)**: every applied-hole context joins its two fillings. -/
theorem K_fill_joinable (V : Term) (C : Ctx) (h : AppliedHoles C) : Joinable (fill C (K₁ V)) (fill C (K₂ V)) :=
  Certify.fill_joinable_of_app (K_app_joinable V) C h

/-- `K₁ V ≠ K₂ V` for every `V`. -/
theorem K_ne_term (V : Term) : K₁ V ≠ K₂ V := by
  intro h
  simp [K₁, K₂] at h

/-- `K₁ V` is normal for normal `V`. -/
theorem K₁_nf {V : Term} (hV : NormalForm V) : NormalForm (K₁ V) :=
  nf_SAB (nf_SAB (nf_SA nf_S) (nf_SAB (nf_SA hV) nf_S)) (nf_SAB (nf_SAB nf_S (nf_SA hV)) nf_S)

/-- `K₂ V` is normal for normal `V`. -/
theorem K₂_nf {V : Term} (hV : NormalForm V) : NormalForm (K₂ V) :=
  nf_SAB (nf_SAB (nf_SAB (nf_SA hV) nf_S) (nf_SAB (nf_SAB nf_S (nf_SA hV)) nf_S)) (nf_SAB (nf_SA (nf_SAB nf_S hV)) nf_S)

/-- **For normal `V` the bare sides are not convertible**. -/
theorem K_ne {V : Term} (hV : NormalForm V) : ¬ Joinable (K₁ V) (K₂ V) := fun h =>
  K_ne_term V ((K₂_nf hV).steps_eq (h.steps_nf (Steps.refl _) (K₁_nf hV)))

/-- `K₁` is injective. -/
theorem K₁_injective {V V' : Term} (h : K₁ V = K₁ V') : V = V' := by
  simpa [K₁] using h

/-- **C43's easy direction, R₀ form**: an R₀-certified context joins the two fillings, for every `V`. -/
theorem K_certified_joinable (V : Term) {C : Ctx} (h : Certified C) : Joinable (fill C (K₁ V)) (fill C (K₂ V)) :=
  Certify.certified_joinable (K_app_joinable V) h

/-- **H-accepted ⇒ joinable** (C45), for every `V`. -/
theorem K_Hacc_joinable (V : Term) {C : Ctx} (h : CertAut.Hacc C = true) : Joinable (fill C (K₁ V)) (fill C (K₂ V)) :=
  C45.joinable_of_Hacc (K_app_joinable V) h

/-- **Lemma 9** for normal `V`. -/
theorem K_nf_joinable_iff {V : Term} (hV : NormalForm V) {C D : Ctx} (hs : CSteps C D)
    (hD : Certify.ynormal D = true) :
    (Joinable (fill C (K₁ V)) (fill C (K₂ V)) ↔ Certified C) ∧ (Certified C ↔ Certify.hasHole D = false) :=
  Certify.nf_joinable_iff₀ (K_app_joinable V) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (K₁_nf hV) (K₂_nf hV) (K_ne_term V) hs hD

/-- **Every K(V) with normal `V` is a twin pair**: joinable under every application, not convertible. -/
theorem K_twin {V : Term} (hV : NormalForm V) :
    (∀ a, Joinable (app (K₁ V) a) (app (K₂ V) a)) ∧ ¬ Joinable (K₁ V) (K₂ V) :=
  ⟨K_app_joinable V, K_ne hV⟩

-- ### κ

/-- R57's κ₁ (14 leaves): `S (S (S S) (S (S S) S)) (S (S S (S S)) S)`. -/
def κ₁ : Term :=
  app (app S (app (app S (app S S)) (app (app S (app S S)) S))) (app (app S (app (app S S) (app S S))) S)

/-- R57's κ₂ (18 leaves): `S (S (S (S S) S) (S (S S (S S)) S)) (S (S (S S S)) S)`. -/
def κ₂ : Term :=
  app (app S (app (app S (app (app S (app S S)) S)) (app (app S (app (app S S) (app S S))) S)))
    (app (app S (app S (app (app S S) S))) S)

/-- **κ = K(S)**. -/
theorem kappa_eq : κ₁ = K₁ S ∧ κ₂ = K₂ S := ⟨rfl, rfl⟩

/-- **κ is a twin pair**: joinable under every application, not convertible. -/
theorem kappa_twin : (∀ a, Joinable (app κ₁ a) (app κ₂ a)) ∧ ¬ Joinable κ₁ κ₂ := K_twin nf_S

/-- κ's free-atom copy is `Free.κ`. -/
theorem emb_kappa : emb κ₁ = some Free.κ₁ ∧ emb κ₂ = some Free.κ₂ := ⟨rfl, rfl⟩

-- ### Not in the schemas: the "same Y" shape

/-- For `t = S (S A W) (S B Y)`: `some (A, W, B, Y)`. -/
def parts : Term → Option (Term × Term × Term × Term)
  | app (app S (app (app S a) w)) (app (app S b) y) => some (a, w, b, y)
  | _ => none

/-- **The schema shape**: `t = S (S A W) (S B Y)` with `W = Y` or `A = Y`. -/
def SchemaShape (t : Term) : Prop := ∃ a w b y, parts t = some (a, w, b, y) ∧ (w = y ∨ a = y)

/-- `Θ₁ X Y = S (S (S S) Y) (S X Y)` has the same Y in both positions. -/
theorem Θ₁_shape (X Y : Term) : SchemaShape (Θ₁ X Y) := ⟨_, _, _, _, rfl, .inl rfl⟩

/-- `Θ₂ X Y = S (S Y (S X Y)) (S (S S X) Y)`: its `A` is its `Y`. -/
theorem Θ₂_shape (X Y : Term) : SchemaShape (Θ₂ X Y) := ⟨_, _, _, _, rfl, .inr rfl⟩

/-- `Ω₁ k X Y` has the same Y in both positions. -/
theorem Ω₁_shape (k : Nat) (X Y : Term) : SchemaShape (Ω₁ k X Y) := ⟨_, _, _, _, rfl, .inl rfl⟩

/-- `Ω₂ k X Y` has the same Y in both positions. -/
theorem Ω₂_shape (k : Nat) (X Y : Term) : SchemaShape (Ω₂ k X Y) := ⟨_, _, _, _, rfl, .inl rfl⟩

/-- **`K₁ V` does not have the schema shape** (`(A, W, Y) = (S S, S (S V) S, S)`), for every `V`. -/
theorem K₁_not_shape (V : Term) : ¬ SchemaShape (K₁ V) := by
  rintro ⟨a, w, b, y, h, hw | ha⟩ <;>
  · simp only [K₁, parts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -, rfl⟩ := h
    simp_all

/-- **`K₂ V` does not have the schema shape** (`(A, W, Y) = (S (S V) S, S (S S (S V)) S, S)`), for every `V`. -/
theorem K₂_not_shape (V : Term) : ¬ SchemaShape (K₂ V) := by
  rintro ⟨a, w, b, y, h, hw | ha⟩ <;>
  · simp only [K₂, parts, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, -, rfl⟩ := h
    simp_all

/-- **Neither side of K(V) is a side of any Θ or Ω_k member**, for every `V`, `X`, `Y`, `k`. -/
theorem K_not_in_schemas (V : Term) :
    (∀ X Y, K₁ V ≠ Θ₁ X Y ∧ K₁ V ≠ Θ₂ X Y ∧ K₂ V ≠ Θ₁ X Y ∧ K₂ V ≠ Θ₂ X Y) ∧
      (∀ k X Y, K₁ V ≠ Ω₁ k X Y ∧ K₁ V ≠ Ω₂ k X Y ∧ K₂ V ≠ Ω₁ k X Y ∧ K₂ V ≠ Ω₂ k X Y) :=
  ⟨fun X Y => ⟨fun h => K₁_not_shape V (h ▸ Θ₁_shape X Y), fun h => K₁_not_shape V (h ▸ Θ₂_shape X Y),
      fun h => K₂_not_shape V (h ▸ Θ₁_shape X Y), fun h => K₂_not_shape V (h ▸ Θ₂_shape X Y)⟩,
    fun k X Y => ⟨fun h => K₁_not_shape V (h ▸ Ω₁_shape k X Y), fun h => K₁_not_shape V (h ▸ Ω₂_shape k X Y),
      fun h => K₂_not_shape V (h ▸ Ω₁_shape k X Y), fun h => K₂_not_shape V (h ▸ Ω₂_shape k X Y)⟩⟩

/-- **K(V) is not a member of Θ or of any Ω_k, in either orientation**, for every `V`. -/
theorem K_pair_not_in_schemas (V : Term) (k : Nat) (X Y : Term) :
    (K₁ V, K₂ V) ≠ (Θ₁ X Y, Θ₂ X Y) ∧ (K₁ V, K₂ V) ≠ (Θ₂ X Y, Θ₁ X Y) ∧
      (K₁ V, K₂ V) ≠ (Ω₁ k X Y, Ω₂ k X Y) ∧ (K₁ V, K₂ V) ≠ (Ω₂ k X Y, Ω₁ k X Y) := by
  obtain ⟨hΘ, hΩ⟩ := K_not_in_schemas V
  obtain ⟨h₁, h₂, -, -⟩ := hΘ X Y
  obtain ⟨h₃, h₄, -, -⟩ := hΩ k X Y
  exact ⟨fun h => h₁ (Prod.mk.inj h).1, fun h => h₂ (Prod.mk.inj h).1, fun h => h₃ (Prod.mk.inj h).1,
    fun h => h₄ (Prod.mk.inj h).1⟩

/-- **The C55 counterexample**: κ is a pair of distinct normal S-terms, an arity-1 twin pair (closed: under every
application; free atoms: `Free.TwinAt 1` and a common normal form, `Free.NfTwin1`), not convertible, irreducible
(`Free.Irreducible` on its `C45.GT` copy), and neither side is a side of any member of Θ or Ω_k. -/
theorem C55_counterexample :
    NormalForm κ₁ ∧ NormalForm κ₂ ∧ κ₁ ≠ κ₂ ∧ (∀ a, Joinable (app κ₁ a) (app κ₂ a)) ∧ ¬ Joinable κ₁ κ₂ ∧
      emb κ₁ = some Free.κ₁ ∧ emb κ₂ = some Free.κ₂ ∧ Free.TwinAt 1 Free.κ₁ Free.κ₂ ∧
      Free.NfTwin1 Free.κ₁ Free.κ₂ ∧ Free.Irreducible Free.κ₁ Free.κ₂ ∧ ¬ SchemaShape κ₁ ∧ ¬ SchemaShape κ₂ :=
  ⟨K₁_nf nf_S, K₂_nf nf_S, K_ne_term S, kappa_twin.1, kappa_twin.2, rfl, rfl, Free.kappa_twinAt1,
    Free.kappa_nfTwin1, Free.kappa_irreducible, K₁_not_shape S, K₂_not_shape S⟩

/-- `emb` commutes with K: the `C45.GT` copy of `K(V)` is `Free.K` at the copy of `V`. -/
theorem emb_K {V : Term} {x : GT Nat} (hx : emb V = some x) :
    emb (K₁ V) = some (Free.K₁ x) ∧ emb (K₂ V) = some (Free.K₂ x) := by
  simp [K₁, K₂, Free.K₁, Free.K₂, emb, hx]

/-- The conclusion of C55 for `(τ₁, τ₂)`: up to orientation a member of Θ or of some Ω_k (any parameters). -/
def InSchemas (τ₁ τ₂ : Term) : Prop :=
  ∃ k X Y, (τ₁, τ₂) = (Θ₁ X Y, Θ₂ X Y) ∨ (τ₁, τ₂) = (Θ₂ X Y, Θ₁ X Y) ∨
    (τ₁, τ₂) = (Ω₁ k X Y, Ω₂ k X Y) ∨ (τ₁, τ₂) = (Ω₂ k X Y, Ω₁ k X Y)

/-- **C55** (R56 §5), transcribed with R56's own reducibility: every arity-1 twin pair of distinct normal K-free terms
(R56's sense: the same normal form after one free atom, `Free.NfTwin1`; also joinable under every closed application)
that is irreducible in R56's sense (`¬ Free.R56Reducible` on the `C45.GT` copies) is, up to orientation, a member of Θ
or of some Ω_k (any parameters). The extra closed-joinability hypothesis and the parameters left unrestricted (R56 asks
for normal X, Y) only weaken the statement, so R56's C55 implies it. The irreducibility is exactly R56's: R56's
"smaller" is not written out because it holds automatically (a hole of a context `C ≠ □` sits at a proper subterm). -/
def C55 : Prop :=
  ∀ (τ₁ τ₂ : Term) (x₁ x₂ : GT Nat), NormalForm τ₁ → NormalForm τ₂ → τ₁ ≠ τ₂ →
    (∀ a, Joinable (app τ₁ a) (app τ₂ a)) → emb τ₁ = some x₁ → emb τ₂ = some x₂ → Free.NfTwin1 x₁ x₂ →
    ¬ Free.R56Reducible x₁ x₂ → InSchemas τ₁ τ₂

/-- A counterexample to `C55`; it carries the stronger `Free.Irreducible`. -/
def C55Counterexample (τ₁ τ₂ : Term) : Prop :=
  ∃ x₁ x₂ : GT Nat, NormalForm τ₁ ∧ NormalForm τ₂ ∧ τ₁ ≠ τ₂ ∧ (∀ a, Joinable (app τ₁ a) (app τ₂ a)) ∧
    emb τ₁ = some x₁ ∧ emb τ₂ = some x₂ ∧ Free.NfTwin1 x₁ x₂ ∧ Free.Irreducible x₁ x₂ ∧ ¬ InSchemas τ₁ τ₂

/-- A counterexample refutes `C55`. -/
theorem not_C55_of {τ₁ τ₂ : Term} (h : C55Counterexample τ₁ τ₂) : ¬ C55 := fun hC =>
  let ⟨_, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  h₉ (hC _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈.not_R56Reducible)

/-- K(V) is never in the schemas. -/
theorem K_not_InSchemas (V : Term) : ¬ InSchemas (K₁ V) (K₂ V) := by
  rintro ⟨k, X, Y, h | h | h | h⟩
  · exact (K_pair_not_in_schemas V k X Y).1 h
  · exact (K_pair_not_in_schemas V k X Y).2.1 h
  · exact (K_pair_not_in_schemas V k X Y).2.2.1 h
  · exact (K_pair_not_in_schemas V k X Y).2.2.2 h

/-- **Every K(V) with V normal and K-free violates the reduct-form variant of C55**: it satisfies every hypothesis of
`C55` with `Free.TwinAt 1` (a common reduct after one free atom) in place of `Free.NfTwin1` (a common normal form, not
proved for general V; `Free.Sw_nfTwin1` gives it for `V = Sw (j + 2)`), with the stronger `Free.Irreducible`, and
violates the conclusion. -/
theorem K_violates_C55_reduct {V : Term} {x : GT Nat} (hV : NormalForm V) (hx : emb V = some x) :
    NormalForm (K₁ V) ∧ NormalForm (K₂ V) ∧ K₁ V ≠ K₂ V ∧ (∀ a, Joinable (app (K₁ V) a) (app (K₂ V) a)) ∧
      emb (K₁ V) = some (Free.K₁ x) ∧ emb (K₂ V) = some (Free.K₂ x) ∧ Free.TwinAt 1 (Free.K₁ x) (Free.K₂ x) ∧
      Free.Irreducible (Free.K₁ x) (Free.K₂ x) ∧ ¬ InSchemas (K₁ V) (K₂ V) :=
  ⟨K₁_nf hV, K₂_nf hV, K_ne_term V, K_app_joinable V, (emb_K hx).1, (emb_K hx).2, Free.K_twinAt1 x,
    Free.K_irreducible x, K_not_InSchemas V⟩

/-- **κ is a counterexample to C55.** -/
theorem kappa_C55Counterexample : C55Counterexample κ₁ κ₂ :=
  ⟨_, _, K₁_nf nf_S, K₂_nf nf_S, K_ne_term S, K_app_joinable S, rfl, rfl, Free.kappa_nfTwin1, Free.kappa_irreducible,
    K_not_InSchemas S⟩

/-- **C55 is false** (kernel): κ = K(S) is a counterexample. -/
theorem not_C55 : ¬ C55 := not_C55_of kappa_C55Counterexample

/-- `Sw 0 = S`, `Sw (j + 1) = S (Sw j) S` (closed terms). -/
def Sw : Nat → Term
  | 0 => S
  | j + 1 => app (app S (Sw j)) S

theorem Sw_nf : ∀ j, NormalForm (Sw j)
  | 0 => nf_S
  | j + 1 => nf_SAB (Sw_nf j) nf_S

theorem emb_Sw : ∀ j, emb (Sw j) = some (Free.Sw j)
  | 0 => rfl
  | j + 1 => by simp [Sw, Free.Sw, emb, emb_Sw j]

theorem Sw_injective : ∀ {i j : Nat}, Sw i = Sw j → i = j
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by simp [Sw] at h
  | _ + 1, 0, h => by simp [Sw] at h
  | i + 1, j + 1, h => by
    simp only [Sw, Term.app.injEq, true_and, and_true] at h
    rw [Sw_injective h]

/-- **K(Sw (j + 2)) is a counterexample to C55**, for every `j`. -/
theorem Sw_C55Counterexample (j : Nat) : C55Counterexample (K₁ (Sw (j + 2))) (K₂ (Sw (j + 2))) := by
  obtain ⟨h₁, h₂⟩ := emb_K (emb_Sw (j + 2))
  exact ⟨_, _, K₁_nf (Sw_nf _), K₂_nf (Sw_nf _), K_ne_term _, K_app_joinable _, h₁, h₂, Free.Sw_nfTwin1 j,
    Free.K_irreducible _, K_not_InSchemas _⟩

/-- **C55 has infinitely many counterexamples** (kernel): κ = K(S) and the K(Sw (j + 2)), pairwise distinct and
distinct from κ. -/
theorem C55_infinitely_many_counterexamples :
    C55Counterexample κ₁ κ₂ ∧ (∀ j, C55Counterexample (K₁ (Sw (j + 2))) (K₂ (Sw (j + 2)))) ∧
      (∀ i j, K₁ (Sw (i + 2)) = K₁ (Sw (j + 2)) → i = j) ∧ ∀ j, κ₁ ≠ K₁ (Sw (j + 2)) :=
  ⟨kappa_C55Counterexample, Sw_C55Counterexample, fun _ _ h => Nat.add_right_cancel (Sw_injective (K₁_injective h)),
    fun j h => Nat.succ_ne_zero _ (Sw_injective (i := 0) (j := j + 2) (K₁_injective h)).symm⟩

end TwinKappa
