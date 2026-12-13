--! # Stage 507: the twin schemas Θ(X, Y) and Ω_k(X, Y) of R56 in the kernel
-- R56 (`docs/rta97-r56-recon-2026-12-13.md` §3.1) found that every primitive twin pair ≤ 17 leaves is a literal
-- instance of one of two two-parameter schemas:
--
--     Θ(X, Y)   = S (S (S S) Y) (S X Y)                    / S (S Y (S X Y)) (S (S S X) Y)
--     Ω_k(X, Y) = S (S (S^k (S (S S))) Y) (S (S^k (S X)) Y) / S (S (S^k (S S (S X))) Y) (S (S^k (S (S S X))) Y)
--
-- (`S^k` = `sWrap k`, the k-fold S-wrap.) Θ is one symbolic reduction per side (`Θ₁_app`, `Θ₂_app`, common reduct
-- `ΘN X Y a = Y a (X a (Y a)) (a (Y a) (X a (Y a)))`), stated and proved for arbitrary `X`, `Y`, `a` (the chain is
-- uniform because its contractions touch only the fixed prefix). Ω_k rests on R56's **core lemma**: with
-- `core A B p q = A p q (B p q)`,
--   (1) `S (S A Y) (S B Y) a ⟶* core A B a (Y a)`                         (`core_app`, 3 contractions),
--   (2) `core (S A) (S B) p q ⟶* core A B q (p q)`                        (`core_wrap`, 2 contractions),
--   (3) `core (S^k A) (S^k B) p q ⟶* core A B p_k q_k`                    (`core_wrap_iter`, induction on k),
--       with `(p_k, q_k) = wpair k p q`: k iterations of `(p, q) ↦ (q, p q)`,
-- and the **Ω core identity** `core (S (S S)) (S X) p q ⟶* OmN X p q ⟵* core (S S (S X)) (S (S S X)) p q`
-- (`Ωcore₁_red`, `Ωcore₂_red`; `OmN X p q = p q (X q (p q)) (q (p q) (X q (p q)))`), for arbitrary `X`, `p`, `q`.
-- Hence `Ω₁ k X Y a` and `Ω₂ k X Y a` both reduce to `ΩN k X Y a = OmN X p_k q_k`, `(p_k, q_k) = wpair k a (Y a)`, for
-- every k, X, Y, a (`Ω_app_joinable`). Per schema, as in `TwinFamilies.lean`: the certificate theorem
-- (`_fill_joinable`), R₀-certified / H-accepted ⇒ joinable (`_certified_joinable`, `_Hacc_joinable`); the two sides
-- are distinct for every `X`, `Y` (`_ne_term`); for normal `X`, `Y` (every k) both sides are normal (`_nf`), hence not
-- convertible (`_ne`), so each such member is a twin pair (`Θ_twin`, `Ω_twin`), and Lemma 9 holds
-- (`_nf_joinable_iff`). Injectivity: `Θ₁_injective` (in (X, Y)) and `Ω₁_injective` (in (k, X, Y)).
-- Instances (by `rfl`): `T(X) = Θ(X, S)`, `V(X) = Θ(X, S S)`, `U(X) = Ω₀(X, S)` of `TwinFamilies`, with the old common
-- reducts one or two contractions further (`ΘN_S`, `ΘN_SS`, `ΩN_U`); R56's pair A = Ω₀(S, S S) and pair B = Ω₁(S, S),
-- each non-convertible (`pairA_ne`, `pairB_ne`). The chains were emitted by `probes/stage507_twinschemas.py lean NAME`.
-- Coverage of all irreducible twins by Θ ∪ ⋃_k Ω_k is C55 and is not claimed here; EQ for the schemas is not formalised.
import CombinatorCalculusPlayground.Universality.TwinFamilies
import CombinatorCalculusPlayground.SFragment

open Term

namespace TwinSchemas

open TwinFamilies (nf_S nf_SA nf_SAB)

/-- `app f t ≠ t`: a term is not an application with itself on the right (leaf count). -/
theorem app_ne_self_right (f t : Term) : app f t ≠ t := by
  intro h
  have h1 := congrArg leafCount h
  have h2 := leafCount_pos f
  simp only [leafCount] at h1
  omega

-- ## Schema Θ (`T(X) = Θ(X, S)`, `V(X) = Θ(X, S S)`)

/-- `Θ₁ X Y = S (S (S S) Y) (S X Y)`. -/
def Θ₁ (X Y : Term) : Term := app (app S (app (app S (app S S)) Y)) (app (app S X) Y)

/-- `Θ₂ X Y = S (S Y (S X Y)) (S (S S X) Y)`. -/
def Θ₂ (X Y : Term) : Term := app (app S (app (app S Y) (app (app S X) Y))) (app (app S (app (app S S) X)) Y)

/-- The common reduct `ΘN X Y a = Y a (X a (Y a)) (a (Y a) (X a (Y a)))` (the normal form for variables `X`, `Y`, `a`). -/
def ΘN (X Y a : Term) : Term :=
  app (app (app Y a) (app (app X a) (app Y a))) (app (app a (app Y a)) (app (app X a) (app Y a)))

/-- **`Θ₁ X Y a ⟶* ΘN X Y a`** (6 S contractions; valid for every `X`, `Y`, `a`). -/
theorem Θ₁_app (X Y a : Term) : app (Θ₁ X Y) a ⟶* ΘN X Y a := by
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.S_red _ _ _))) ?_
  exact Steps.refl _

/-- **`Θ₂ X Y a ⟶* ΘN X Y a`** (6 S contractions; valid for every `X`, `Y`, `a`). -/
theorem Θ₂_app (X Y a : Term) : app (Θ₂ X Y) a ⟶* ΘN X Y a := by
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  exact Steps.refl _

/-- **The Θ twin law**: `Θ₁ X Y a` and `Θ₂ X Y a` join for every `X`, `Y`, `a`. -/
theorem Θ_app_joinable (X Y a : Term) : Joinable (app (Θ₁ X Y) a) (app (Θ₂ X Y) a) :=
  ⟨ΘN X Y a, Θ₁_app X Y a, Θ₂_app X Y a⟩

/-- **The certificate theorem for Θ**: every applied-hole context joins its two fillings. -/
theorem Θ_fill_joinable (X Y : Term) (C : Ctx) (h : AppliedHoles C) :
    Joinable (fill C (Θ₁ X Y)) (fill C (Θ₂ X Y)) :=
  Certify.fill_joinable_of_app (Θ_app_joinable X Y) C h

/-- `Θ₁ X Y ≠ Θ₂ X Y` for every `X`, `Y` (the right children `S X Y` / `S (S S X) Y` would force `X = S S X`). -/
theorem Θ_ne_term (X Y : Term) : Θ₁ X Y ≠ Θ₂ X Y := by
  intro h
  simp only [Θ₁, Θ₂, Term.app.injEq] at h
  exact app_ne_self_right _ _ h.2.1.2.symm

/-- `Θ₁ X Y` is normal for normal `X`, `Y`. -/
theorem Θ₁_nf {X Y : Term} (hX : NormalForm X) (hY : NormalForm Y) : NormalForm (Θ₁ X Y) :=
  nf_SAB (nf_SAB (nf_SA nf_S) hY) (nf_SAB hX hY)

/-- `Θ₂ X Y` is normal for normal `X`, `Y`. -/
theorem Θ₂_nf {X Y : Term} (hX : NormalForm X) (hY : NormalForm Y) : NormalForm (Θ₂ X Y) :=
  nf_SAB (nf_SAB hY (nf_SAB hX hY)) (nf_SAB (nf_SAB nf_S hX) hY)

/-- **For normal `X`, `Y` the bare twins are not convertible**: distinct normal forms cannot join (confluence). -/
theorem Θ_ne {X Y : Term} (hX : NormalForm X) (hY : NormalForm Y) : ¬ Joinable (Θ₁ X Y) (Θ₂ X Y) := fun h =>
  Θ_ne_term X Y ((Θ₂_nf hX hY).steps_eq (h.steps_nf (Steps.refl _) (Θ₁_nf hX hY)))

/-- `Θ₁` is injective in the parameters `(X, Y)`. -/
theorem Θ₁_injective {X Y X' Y' : Term} (h : Θ₁ X Y = Θ₁ X' Y') : X = X' ∧ Y = Y' := by
  simp only [Θ₁, Term.app.injEq, true_and] at h
  exact h.2

/-- **C43's easy direction, R₀ form**: an R₀-certified context joins the two fillings, for every `X`, `Y`. -/
theorem Θ_certified_joinable (X Y : Term) {C : Ctx} (h : Certified C) :
    Joinable (fill C (Θ₁ X Y)) (fill C (Θ₂ X Y)) :=
  Certify.certified_joinable (Θ_app_joinable X Y) h

/-- **H-accepted ⇒ joinable** (C45), for every `X`, `Y`. -/
theorem Θ_Hacc_joinable (X Y : Term) {C : Ctx} (h : CertAut.Hacc C = true) :
    Joinable (fill C (Θ₁ X Y)) (fill C (Θ₂ X Y)) :=
  C45.joinable_of_Hacc (Θ_app_joinable X Y) h

/-- **Lemma 9** for normal `X`, `Y`: on a context with an R₀ path to an R_Y-normal `D`, the fillings join iff the
context is certified iff `D` has no hole. -/
theorem Θ_nf_joinable_iff {X Y : Term} (hX : NormalForm X) (hY : NormalForm Y) {C D : Ctx} (hs : CSteps C D)
    (hD : Certify.ynormal D = true) :
    (Joinable (fill C (Θ₁ X Y)) (fill C (Θ₂ X Y)) ↔ Certified C) ∧ (Certified C ↔ Certify.hasHole D = false) :=
  Certify.nf_joinable_iff₀ (Θ_app_joinable X Y) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (Θ₁_nf hX hY) (Θ₂_nf hX hY)
    (Θ_ne_term X Y) hs hD

/-- **Every Θ member with normal parameters is a twin pair**: joinable under every application, not convertible. -/
theorem Θ_twin {X Y : Term} (hX : NormalForm X) (hY : NormalForm Y) :
    (∀ a, Joinable (app (Θ₁ X Y) a) (app (Θ₂ X Y) a)) ∧ ¬ Joinable (Θ₁ X Y) (Θ₂ X Y) :=
  ⟨Θ_app_joinable X Y, Θ_ne hX hY⟩

-- ## The core lemma and the S-wrap

/-- `core A B p q = A p q (B p q)` (R56's `C_{A,B}(p, q)`). -/
def core (A B p q : Term) : Term := app (app (app A p) q) (app (app B p) q)

/-- **Core lemma (1)**: `S (S A Y) (S B Y) a ⟶* core A B a (Y a)` (3 contractions; every `A`, `B`, `Y`, `a`). -/
theorem core_app (A B Y a : Term) :
    app (app (app S (app (app S A) Y)) (app (app S B) Y)) a ⟶* core A B a (app Y a) := by
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  exact Steps.refl _

/-- **Core lemma (2), the S-wrap step**: `core (S A) (S B) p q ⟶* core A B q (p q)` (2 contractions). -/
theorem core_wrap (A B p q : Term) : core (app S A) (app S B) p q ⟶* core A B q (app p q) := by
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  exact Steps.refl _

/-- The k-fold S-wrap: `sWrap 0 A = A`, `sWrap (k + 1) A = S (sWrap k A)`. -/
def sWrap : Nat → Term → Term
  | 0, A => A
  | k + 1, A => app S (sWrap k A)

/-- `wpair k p q = (p_k, q_k)`: k iterations of `(p, q) ↦ (q, p q)`. -/
def wpair : Nat → Term → Term → Term × Term
  | 0, p, q => (p, q)
  | k + 1, p, q => wpair k q (app p q)

/-- **Core lemma (3)**: `core (S^k A) (S^k B) p q ⟶* core A B p_k q_k` (induction on k). -/
theorem core_wrap_iter (k : Nat) : ∀ A B p q : Term,
    core (sWrap k A) (sWrap k B) p q ⟶* core A B (wpair k p q).1 (wpair k p q).2 := by
  induction k with
  | zero => intro A B p q; exact Steps.refl _
  | succ k ih => intro A B p q; exact (core_wrap _ _ p q).trans (ih A B q (app p q))

/-- **The S-wrapped core lemma**: `S (S (S^k A) Y) (S (S^k B) Y) a ⟶* core A B p_k q_k`, `(p_k, q_k) = wpair k a (Y a)`. -/
theorem sWrap_core_app (k : Nat) (A B Y a : Term) :
    app (app (app S (app (app S (sWrap k A)) Y)) (app (app S (sWrap k B)) Y)) a ⟶*
      core A B (wpair k a (app Y a)).1 (wpair k a (app Y a)).2 :=
  (core_app _ _ Y a).trans (core_wrap_iter k A B a (app Y a))

/-- `sWrap k A` is normal for normal `A`. -/
theorem sWrap_nf (k : Nat) {A : Term} (hA : NormalForm A) : NormalForm (sWrap k A) := by
  induction k with
  | zero => exact hA
  | succ k ih => exact nf_SA ih

/-- `sWrap k` is injective. -/
theorem sWrap_inj {k : Nat} {A B : Term} : sWrap k A = sWrap k B ↔ A = B := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => simp only [sWrap, Term.app.injEq, true_and]; exact ih

/-- `sWrap k A` has `k + leafCount A` leaves. -/
theorem leafCount_sWrap (k : Nat) (A : Term) : leafCount (sWrap k A) = k + leafCount A := by
  induction k with
  | zero => simp only [sWrap, Nat.zero_add]
  | succ k ih => simp only [sWrap, leafCount, ih]; omega

-- ## Schema Ω_k (`U(X) = Ω₀(X, S)`, pair A = `Ω₀(S, S S)`, pair B = `Ω₁(S, S)`)

/-- `OmN X p q = p q (X q (p q)) (q (p q) (X q (p q)))`, the common reduct of the Ω core. -/
def OmN (X p q : Term) : Term :=
  app (app (app p q) (app (app X q) (app p q))) (app (app q (app p q)) (app (app X q) (app p q)))

/-- **Ω core identity, side 1**: `core (S (S S)) (S X) p q ⟶* OmN X p q` (5 contractions; every `X`, `p`, `q`). -/
theorem Ωcore₁_red (X p q : Term) : core (app S (app S S)) (app S X) p q ⟶* OmN X p q := by
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.S_red _ _ _))) ?_
  exact Steps.refl _

/-- **Ω core identity, side 2**: `core (S S (S X)) (S (S S X)) p q ⟶* OmN X p q` (6 contractions). -/
theorem Ωcore₂_red (X p q : Term) :
    core (app (app S S) (app S X)) (app S (app (app S S) X)) p q ⟶* OmN X p q := by
  refine Steps.tail (Step.appL (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  exact Steps.refl _

/-- `Ω₁ k X Y = S (S (S^k (S (S S))) Y) (S (S^k (S X)) Y)`. -/
def Ω₁ (k : Nat) (X Y : Term) : Term :=
  app (app S (app (app S (sWrap k (app S (app S S)))) Y)) (app (app S (sWrap k (app S X))) Y)

/-- `Ω₂ k X Y = S (S (S^k (S S (S X))) Y) (S (S^k (S (S S X))) Y)`. -/
def Ω₂ (k : Nat) (X Y : Term) : Term :=
  app (app S (app (app S (sWrap k (app (app S S) (app S X)))) Y)) (app (app S (sWrap k (app S (app (app S S) X)))) Y)

/-- The common reduct `ΩN k X Y a = OmN X p_k q_k`, `(p_k, q_k) = wpair k a (Y a)`. -/
def ΩN (k : Nat) (X Y a : Term) : Term := OmN X (wpair k a (app Y a)).1 (wpair k a (app Y a)).2

/-- **`Ω₁ k X Y a ⟶* ΩN k X Y a`** for every k, `X`, `Y`, `a`. -/
theorem Ω₁_app (k : Nat) (X Y a : Term) : app (Ω₁ k X Y) a ⟶* ΩN k X Y a :=
  (sWrap_core_app k _ _ Y a).trans (Ωcore₁_red X _ _)

/-- **`Ω₂ k X Y a ⟶* ΩN k X Y a`** for every k, `X`, `Y`, `a`. -/
theorem Ω₂_app (k : Nat) (X Y a : Term) : app (Ω₂ k X Y) a ⟶* ΩN k X Y a :=
  (sWrap_core_app k _ _ Y a).trans (Ωcore₂_red X _ _)

/-- **The Ω_k twin law**: `Ω₁ k X Y a` and `Ω₂ k X Y a` join for every k, `X`, `Y`, `a`. -/
theorem Ω_app_joinable (k : Nat) (X Y a : Term) : Joinable (app (Ω₁ k X Y) a) (app (Ω₂ k X Y) a) :=
  ⟨ΩN k X Y a, Ω₁_app k X Y a, Ω₂_app k X Y a⟩

/-- **The certificate theorem for Ω_k**: every applied-hole context joins its two fillings. -/
theorem Ω_fill_joinable (k : Nat) (X Y : Term) (C : Ctx) (h : AppliedHoles C) :
    Joinable (fill C (Ω₁ k X Y)) (fill C (Ω₂ k X Y)) :=
  Certify.fill_joinable_of_app (Ω_app_joinable k X Y) C h

/-- `Ω₁ k X Y ≠ Ω₂ k X Y` for every k, `X`, `Y` (`S (S S)` against `S S (S X)` under the same prefix). -/
theorem Ω_ne_term (k : Nat) (X Y : Term) : Ω₁ k X Y ≠ Ω₂ k X Y := by
  intro h
  simp only [Ω₁, Ω₂, Term.app.injEq, sWrap_inj, reduceCtorEq, true_and, false_and, and_false] at h

/-- `Ω₁ k X Y` is normal for normal `X`, `Y` (every k). -/
theorem Ω₁_nf (k : Nat) {X Y : Term} (hX : NormalForm X) (hY : NormalForm Y) : NormalForm (Ω₁ k X Y) :=
  nf_SAB (nf_SAB (sWrap_nf k (nf_SA (nf_SA nf_S))) hY) (nf_SAB (sWrap_nf k (nf_SA hX)) hY)

/-- `Ω₂ k X Y` is normal for normal `X`, `Y` (every k). -/
theorem Ω₂_nf (k : Nat) {X Y : Term} (hX : NormalForm X) (hY : NormalForm Y) : NormalForm (Ω₂ k X Y) :=
  nf_SAB (nf_SAB (sWrap_nf k (nf_SAB nf_S (nf_SA hX))) hY) (nf_SAB (sWrap_nf k (nf_SA (nf_SAB nf_S hX))) hY)

/-- **For normal `X`, `Y` and every k the bare twins are not convertible**. -/
theorem Ω_ne (k : Nat) {X Y : Term} (hX : NormalForm X) (hY : NormalForm Y) : ¬ Joinable (Ω₁ k X Y) (Ω₂ k X Y) :=
  fun h => Ω_ne_term k X Y ((Ω₂_nf k hX hY).steps_eq (h.steps_nf (Steps.refl _) (Ω₁_nf k hX hY)))

/-- `Ω₁` is injective in `(k, X, Y)`: distinct indices or parameters give distinct twin pairs. -/
theorem Ω₁_injective {k k' : Nat} {X Y X' Y' : Term} (h : Ω₁ k X Y = Ω₁ k' X' Y') : k = k' ∧ X = X' ∧ Y = Y' := by
  simp only [Ω₁, Term.app.injEq, true_and] at h
  obtain ⟨⟨hA, hY⟩, hB, -⟩ := h
  have hk : k = k' := by
    have := congrArg leafCount hA
    simp only [leafCount_sWrap] at this
    omega
  subst hk
  simp only [sWrap_inj, Term.app.injEq, true_and] at hB
  exact ⟨rfl, hB, hY⟩

/-- **C43's easy direction, R₀ form**: an R₀-certified context joins the two fillings, for every k, `X`, `Y`. -/
theorem Ω_certified_joinable (k : Nat) (X Y : Term) {C : Ctx} (h : Certified C) :
    Joinable (fill C (Ω₁ k X Y)) (fill C (Ω₂ k X Y)) :=
  Certify.certified_joinable (Ω_app_joinable k X Y) h

/-- **H-accepted ⇒ joinable** (C45), for every k, `X`, `Y`. -/
theorem Ω_Hacc_joinable (k : Nat) (X Y : Term) {C : Ctx} (h : CertAut.Hacc C = true) :
    Joinable (fill C (Ω₁ k X Y)) (fill C (Ω₂ k X Y)) :=
  C45.joinable_of_Hacc (Ω_app_joinable k X Y) h

/-- **Lemma 9** for normal `X`, `Y` and every k. -/
theorem Ω_nf_joinable_iff (k : Nat) {X Y : Term} (hX : NormalForm X) (hY : NormalForm Y) {C D : Ctx}
    (hs : CSteps C D) (hD : Certify.ynormal D = true) :
    (Joinable (fill C (Ω₁ k X Y)) (fill C (Ω₂ k X Y)) ↔ Certified C) ∧ (Certified C ↔ Certify.hasHole D = false) :=
  Certify.nf_joinable_iff₀ (Ω_app_joinable k X Y) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (Ω₁_nf k hX hY) (Ω₂_nf k hX hY)
    (Ω_ne_term k X Y) hs hD

/-- **Every Ω_k member with normal parameters is a twin pair** (every k): joinable under every application, not
convertible. -/
theorem Ω_twin (k : Nat) {X Y : Term} (hX : NormalForm X) (hY : NormalForm Y) :
    (∀ a, Joinable (app (Ω₁ k X Y) a) (app (Ω₂ k X Y) a)) ∧ ¬ Joinable (Ω₁ k X Y) (Ω₂ k X Y) :=
  ⟨Ω_app_joinable k X Y, Ω_ne k hX hY⟩

-- ## Instances: T, U, V of `TwinFamilies`, pair A, pair B

/-- `T(X) = Θ(X, S)`. -/
theorem T_eq_Θ (X : Term) : TwinFamilies.T₁ X = Θ₁ X S ∧ TwinFamilies.T₂ X = Θ₂ X S := ⟨rfl, rfl⟩

/-- `V(X) = Θ(X, S S)`. -/
theorem V_eq_Θ (X : Term) : TwinFamilies.V₁ X = Θ₁ X (app S S) ∧ TwinFamilies.V₂ X = Θ₂ X (app S S) := ⟨rfl, rfl⟩

/-- `U(X) = Ω₀(X, S)`. -/
theorem U_eq_Ω (X : Term) : TwinFamilies.U₁ X = Ω₁ 0 X S ∧ TwinFamilies.U₂ X = Ω₂ 0 X S := ⟨rfl, rfl⟩

/-- At `Y = S` the Θ reduct is one contraction from T's `TN`. -/
theorem ΘN_S (X a : Term) : ΘN X S a ⟶* TwinFamilies.TN X a := Steps.single (Step.S_red _ _ _)

/-- At `Y = S S` the Θ reduct is two contractions from V's `VN`. -/
theorem ΘN_SS (X a : Term) : ΘN X (app S S) a ⟶* TwinFamilies.VN X a :=
  Steps.tail (Step.appL (Step.S_red _ _ _)) (Steps.single (Step.S_red _ _ _))

/-- At `k = 0`, `Y = S` the Ω reduct is one contraction from U's `UN`. -/
theorem ΩN_U (X a : Term) : ΩN 0 X S a ⟶* TwinFamilies.UN X a := Steps.single (Step.appR (Step.S_red _ _ _))

/-- R56's pair A (12 / 15 leaves): `S (S (S (S S)) (S S)) (S (S S) (S S))`. -/
def pairA₁ : Term := app (app S (app (app S (app S (app S S))) (app S S))) (app (app S (app S S)) (app S S))

/-- R56's pair A, side 2: `S (S (S S (S S)) (S S)) (S (S (S S S)) (S S))`. -/
def pairA₂ : Term :=
  app (app S (app (app S (app (app S S) (app S S))) (app S S))) (app (app S (app S (app (app S S) S))) (app S S))

/-- R56's pair B (12 / 15 leaves): `S (S (S (S (S S))) S) (S (S (S S)) S)`. -/
def pairB₁ : Term := app (app S (app (app S (app S (app S (app S S)))) S)) (app (app S (app S (app S S))) S)

/-- R56's pair B, side 2: `S (S (S (S S (S S))) S) (S (S (S (S S S))) S)`. -/
def pairB₂ : Term :=
  app (app S (app (app S (app S (app (app S S) (app S S)))) S)) (app (app S (app S (app S (app (app S S) S)))) S)

/-- Pair A is `Ω₀(S, S S)`. -/
theorem pairA_eq : pairA₁ = Ω₁ 0 S (app S S) ∧ pairA₂ = Ω₂ 0 S (app S S) := ⟨rfl, rfl⟩

/-- Pair B is `Ω₁(S, S)`. -/
theorem pairB_eq : pairB₁ = Ω₁ 1 S S ∧ pairB₂ = Ω₂ 1 S S := ⟨rfl, rfl⟩

/-- Pair A is a twin pair: joinable under every application, not convertible. -/
theorem pairA_twin : (∀ a, Joinable (app pairA₁ a) (app pairA₂ a)) ∧ ¬ Joinable pairA₁ pairA₂ :=
  Ω_twin 0 nf_S (nf_SA nf_S)

/-- Pair B is a twin pair: joinable under every application, not convertible. -/
theorem pairB_twin : (∀ a, Joinable (app pairB₁ a) (app pairB₂ a)) ∧ ¬ Joinable pairB₁ pairB₂ :=
  Ω_twin 1 nf_S nf_S

end TwinSchemas
