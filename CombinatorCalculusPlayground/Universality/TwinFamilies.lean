--! # Stage 505: the parametric twin families T(X), U(X), V(X) of R54 in the kernel
-- R54 (`docs/rta97-r54-recon-2026-12-12.md` §5) found three infinite families of primitive arity-1 twin pairs:
--
--     T(X) = S (S (S S) S) (S X S)          / S (S S (S X S)) (S (S S X) S)            T(S) = P1, T(S S) = P2
--     U(X) = S (S (S (S S)) S) (S (S X) S)  / S (S (S S (S X)) S) (S (S (S S X)) S)    U(S) = P4
--     V(X) = S (S (S S) (S S)) (S X (S S))  / S (S (S S) (S X (S S))) (S (S S X) (S S))  V(S) = P3
--
-- (R54 names the parameters X, y, z; here all three are `X`.) For each family `F`, both sides applied to `a` reduce to
-- one common term `FN X a` by the contractions of the leftmost-outermost path for FREE `X`, `a` (for a concrete `X` that
-- path need not be leftmost-outermost, e.g. `X = S S` makes `X a (S a)` a redex, but it is still a valid reduction):
-- the contractions touch only the fixed prefix and copy `X` and `a` but never contract inside them (the genericity argument of `Twins.lean`), so `F₁_app` / `F₂_app` hold for every `X`
-- and every `a`. (`FN X a` is the normal form when `X`, `a` are free atoms; for concrete `X` it may reduce further, e.g.
-- `TN S a ⟶ twinN a`.) Consequences, per family: joinable under every application (`F_app_joinable`), the applied-hole
-- certificate theorem (`F_fill_joinable`, a corollary of the generic `Certify.fill_joinable_of_app`), and, for every
-- normal `X`, the bare twins are normal and distinct, hence not convertible (`F_ne`); `F₁` is injective in `X`
-- (`F₁_injective`), so each family is an infinite set of twin pairs, pairwise distinct for distinct normal parameters.
-- The generic C43 / C45 lemmas apply to every member: R₀-certified contexts join (`F_certified_joinable`, from
-- `Certify.certified_joinable`), H-accepted contexts join (`F_Hacc_joinable`, from `C45.joinable_of_Hacc`: C43's easy
-- direction), and Lemma 9 (`F_nf_joinable_iff`, from `Certify.nf_joinable_iff₀`) for every normal `X`. `NormalForm X`
-- allows `K` in `X`; R54's twin pairs are the pure-S members. The instance lemmas recover P1–P4 of `Twins.lean` by `rfl`.
-- The chains were emitted by `probes/stage505_twinfam.py lean FAM SIDE` (one `refine` per contraction); the kernel
-- checks each. Primitivity (both root children differ) and EQ are R54's Python facts and are not formalised here.
import CombinatorCalculusPlayground.Universality.Certify
import CombinatorCalculusPlayground.Universality.C45
import CombinatorCalculusPlayground.Invariants

open Term

namespace TwinFamilies

/-- `S A B` is normal when `A` and `B` are (the frozen-head lemma). -/
theorem nf_SAB {A B : Term} (hA : NormalForm A) (hB : NormalForm B) : NormalForm (app (app S A) B) :=
  (frozen_normalForm_iff hA).2 hB

/-- `S A` is normal when `A` is. -/
theorem nf_SA {A : Term} (hA : NormalForm A) : NormalForm (app S A) := noStep_app_S_of_normal hA

/-- `S` is normal. -/
theorem nf_S : NormalForm S := stepOnce_none_normal rfl

/-- Close `NormalForm t` for `t` built from `S` and a normal parameter `hX` by `S A B` / `S A` / `S` steps. -/
macro "nf_tac " hX:term : tactic =>
  `(tactic| repeat (first | exact $hX | exact nf_S | apply nf_SAB | apply nf_SA))

-- ## Family T (`T(S)` = P1, `T(S S)` = P2)

/-- `T₁ X = S (S (S S) S) (S X S)`. -/
def T₁ (X : Term) : Term := app (app S (app (app S (app S S)) S)) (app (app S X) S)

/-- `T₂ X = S (S S (S X S)) (S (S S X) S)`. -/
def T₂ (X : Term) : Term := app (app S (app (app S S) (app (app S X) S))) (app (app S (app (app S S) X)) S)

/-- The common reduct `TN X a = a (a (S a) (X a (S a))) (X a (S a) (a (S a) (X a (S a))))` (the normal form when `X` and `a` are variables). -/
def TN (X a : Term) : Term :=
  app (app a (app (app a (app S a)) (app (app X a) (app S a)))) (app (app (app X a) (app S a)) (app (app a (app S a)) (app (app X a) (app S a))))

/-- **`T₁ X a ⟶* TN X a`** (the 8 S contractions of the leftmost-outermost path for free `X`, `a`; valid for every `X`, `a`). -/
theorem T₁_app (X a : Term) : app (T₁ X) a ⟶* TN X a := by
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _)))) ?_
  exact Steps.refl _

/-- **`T₂ X a ⟶* TN X a`** (the 10 S contractions of the leftmost-outermost path for free `X`, `a`; valid for every `X`, `a`). -/
theorem T₂_app (X a : Term) : app (T₂ X) a ⟶* TN X a := by
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appL (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appL (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.S_red _ _ _))) ?_
  exact Steps.refl _

/-- **The family twin law**: `T₁ X a` and `T₂ X a` join for every `X` and every `a`. -/
theorem T_app_joinable (X a : Term) : Joinable (app (T₁ X) a) (app (T₂ X) a) :=
  ⟨TN X a, T₁_app X a, T₂_app X a⟩

/-- **The certificate theorem for the family**: every applied-hole context joins its two fillings. -/
theorem T_fill_joinable (X : Term) (C : Ctx) (h : AppliedHoles C) : Joinable (fill C (T₁ X)) (fill C (T₂ X)) :=
  Certify.fill_joinable_of_app (T_app_joinable X) C h

/-- `T₁ X ≠ T₂ X` for every `X` (the two sides differ at a fixed position of the prefix). -/
theorem T_ne_term (X : Term) : T₁ X ≠ T₂ X := by
  intro h; simp [T₁, T₂] at h

/-- `T₁ X` is normal for every normal `X`. -/
theorem T₁_nf {X : Term} (hX : NormalForm X) : NormalForm (T₁ X) := by
  unfold T₁; nf_tac hX

/-- `T₂ X` is normal for every normal `X`. -/
theorem T₂_nf {X : Term} (hX : NormalForm X) : NormalForm (T₂ X) := by
  unfold T₂; nf_tac hX

/-- **For every normal `X` the bare twins are not convertible**: distinct normal forms cannot join (confluence). -/
theorem T_ne {X : Term} (hX : NormalForm X) : ¬ Joinable (T₁ X) (T₂ X) := fun h =>
  T_ne_term X ((T₂_nf hX).steps_eq (h.steps_nf (Steps.refl _) (T₁_nf hX)))

/-- `T₁` is injective in the parameter: distinct parameters give distinct twin pairs. -/
theorem T₁_injective : Function.Injective T₁ := by
  intro X Y h; simpa [T₁] using h

/-- **C43's easy direction, R₀ form**: an R₀-certified context joins the two fillings, for every `X`. -/
theorem T_certified_joinable (X : Term) {C : Ctx} (h : Certified C) :
    Joinable (fill C (T₁ X)) (fill C (T₂ X)) :=
  Certify.certified_joinable (T_app_joinable X) h

/-- **H-accepted ⇒ joinable** (C45), for every `X`. -/
theorem T_Hacc_joinable (X : Term) {C : Ctx} (h : CertAut.Hacc C = true) :
    Joinable (fill C (T₁ X)) (fill C (T₂ X)) :=
  C45.joinable_of_Hacc (T_app_joinable X) h

/-- **Lemma 9** for every normal `X`: on a context with an R₀ path to an R_Y-normal `D`, the fillings join iff the
context is certified iff `D` has no hole. -/
theorem T_nf_joinable_iff {X : Term} (hX : NormalForm X) {C D : Ctx} (hs : CSteps C D)
    (hD : Certify.ynormal D = true) :
    (Joinable (fill C (T₁ X)) (fill C (T₂ X)) ↔ Certified C) ∧ (Certified C ↔ Certify.hasHole D = false) :=
  Certify.nf_joinable_iff₀ (T_app_joinable X) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (T₁_nf hX) (T₂_nf hX) (T_ne_term X) hs hD

-- ## Family U (`U(S)` = P4)

/-- `U₁ X = S (S (S (S S)) S) (S (S X) S)`. -/
def U₁ (X : Term) : Term := app (app S (app (app S (app S (app S S))) S)) (app (app S (app S X)) S)

/-- `U₂ X = S (S (S S (S X)) S) (S (S (S S X)) S)`. -/
def U₂ (X : Term) : Term := app (app S (app (app S (app (app S S) (app S X))) S)) (app (app S (app S (app (app S S) X))) S)

/-- The common reduct `UN X a = a (S a) (X (S a) (a (S a))) (a (X (S a) (a (S a))) (a (S a) (X (S a) (a (S a)))))` (the normal form when `X` and `a` are variables). -/
def UN (X a : Term) : Term :=
  app (app (app a (app S a)) (app (app X (app S a)) (app a (app S a)))) (app (app a (app (app X (app S a)) (app a (app S a)))) (app (app a (app S a)) (app (app X (app S a)) (app a (app S a)))))

/-- **`U₁ X a ⟶* UN X a`** (the 12 S contractions of the leftmost-outermost path for free `X`, `a`; valid for every `X`, `a`). -/
theorem U₁_app (X a : Term) : app (U₁ X) a ⟶* UN X a := by
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _)))) ?_
  exact Steps.refl _

/-- **`U₂ X a ⟶* UN X a`** (the 10 S contractions of the leftmost-outermost path for free `X`, `a`; valid for every `X`, `a`). -/
theorem U₂_app (X a : Term) : app (U₂ X) a ⟶* UN X a := by
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appR (Step.S_red _ _ _)) ?_
  exact Steps.refl _

/-- **The family twin law**: `U₁ X a` and `U₂ X a` join for every `X` and every `a`. -/
theorem U_app_joinable (X a : Term) : Joinable (app (U₁ X) a) (app (U₂ X) a) :=
  ⟨UN X a, U₁_app X a, U₂_app X a⟩

/-- **The certificate theorem for the family**: every applied-hole context joins its two fillings. -/
theorem U_fill_joinable (X : Term) (C : Ctx) (h : AppliedHoles C) : Joinable (fill C (U₁ X)) (fill C (U₂ X)) :=
  Certify.fill_joinable_of_app (U_app_joinable X) C h

/-- `U₁ X ≠ U₂ X` for every `X` (the two sides differ at a fixed position of the prefix). -/
theorem U_ne_term (X : Term) : U₁ X ≠ U₂ X := by
  intro h; simp [U₁, U₂] at h

/-- `U₁ X` is normal for every normal `X`. -/
theorem U₁_nf {X : Term} (hX : NormalForm X) : NormalForm (U₁ X) := by
  unfold U₁; nf_tac hX

/-- `U₂ X` is normal for every normal `X`. -/
theorem U₂_nf {X : Term} (hX : NormalForm X) : NormalForm (U₂ X) := by
  unfold U₂; nf_tac hX

/-- **For every normal `X` the bare twins are not convertible**: distinct normal forms cannot join (confluence). -/
theorem U_ne {X : Term} (hX : NormalForm X) : ¬ Joinable (U₁ X) (U₂ X) := fun h =>
  U_ne_term X ((U₂_nf hX).steps_eq (h.steps_nf (Steps.refl _) (U₁_nf hX)))

/-- `U₁` is injective in the parameter: distinct parameters give distinct twin pairs. -/
theorem U₁_injective : Function.Injective U₁ := by
  intro X Y h; simpa [U₁] using h

/-- **C43's easy direction, R₀ form**: an R₀-certified context joins the two fillings, for every `X`. -/
theorem U_certified_joinable (X : Term) {C : Ctx} (h : Certified C) :
    Joinable (fill C (U₁ X)) (fill C (U₂ X)) :=
  Certify.certified_joinable (U_app_joinable X) h

/-- **H-accepted ⇒ joinable** (C45), for every `X`. -/
theorem U_Hacc_joinable (X : Term) {C : Ctx} (h : CertAut.Hacc C = true) :
    Joinable (fill C (U₁ X)) (fill C (U₂ X)) :=
  C45.joinable_of_Hacc (U_app_joinable X) h

/-- **Lemma 9** for every normal `X`: on a context with an R₀ path to an R_Y-normal `D`, the fillings join iff the
context is certified iff `D` has no hole. -/
theorem U_nf_joinable_iff {X : Term} (hX : NormalForm X) {C D : Ctx} (hs : CSteps C D)
    (hD : Certify.ynormal D = true) :
    (Joinable (fill C (U₁ X)) (fill C (U₂ X)) ↔ Certified C) ∧ (Certified C ↔ Certify.hasHole D = false) :=
  Certify.nf_joinable_iff₀ (U_app_joinable X) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (U₁_nf hX) (U₂_nf hX) (U_ne_term X) hs hD

-- ## Family V (`V(S)` = P3)

/-- `V₁ X = S (S (S S) (S S)) (S X (S S))`. -/
def V₁ (X : Term) : Term := app (app S (app (app S (app S S)) (app S S))) (app (app S X) (app S S))

/-- `V₂ X = S (S (S S) (S X (S S))) (S (S S X) (S S))`. -/
def V₂ (X : Term) : Term := app (app S (app (app S (app S S)) (app (app S X) (app S S)))) (app (app S (app (app S S) X)) (app S S))

/-- The common reduct `VN X a = X a (S S a) (a (S S a) (X a (S S a))) (a (X a (S S a)) (a (S S a) (X a (S S a))))` (the normal form when `X` and `a` are variables). -/
def VN (X a : Term) : Term :=
  app (app (app (app X a) (app (app S S) a)) (app (app a (app (app S S) a)) (app (app X a) (app (app S S) a)))) (app (app a (app (app X a) (app (app S S) a))) (app (app a (app (app S S) a)) (app (app X a) (app (app S S) a))))

/-- **`V₁ X a ⟶* VN X a`** (the 10 S contractions of the leftmost-outermost path for free `X`, `a`; valid for every `X`, `a`). -/
theorem V₁_app (X a : Term) : app (V₁ X) a ⟶* VN X a := by
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appR (Step.S_red _ _ _)))) ?_
  exact Steps.refl _

/-- **`V₂ X a ⟶* VN X a`** (the 12 S contractions of the leftmost-outermost path for free `X`, `a`; valid for every `X`, `a`). -/
theorem V₂_app (X a : Term) : app (V₂ X) a ⟶* VN X a := by
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.appL (Step.S_red _ _ _)) ?_
  refine Steps.tail (Step.S_red _ _ _) ?_
  refine Steps.tail (Step.appL (Step.appL (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.appL (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appL (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.appL (Step.appR (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.S_red _ _ _))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.appL (Step.S_red _ _ _)))) ?_
  refine Steps.tail (Step.appR (Step.appR (Step.S_red _ _ _))) ?_
  exact Steps.refl _

/-- **The family twin law**: `V₁ X a` and `V₂ X a` join for every `X` and every `a`. -/
theorem V_app_joinable (X a : Term) : Joinable (app (V₁ X) a) (app (V₂ X) a) :=
  ⟨VN X a, V₁_app X a, V₂_app X a⟩

/-- **The certificate theorem for the family**: every applied-hole context joins its two fillings. -/
theorem V_fill_joinable (X : Term) (C : Ctx) (h : AppliedHoles C) : Joinable (fill C (V₁ X)) (fill C (V₂ X)) :=
  Certify.fill_joinable_of_app (V_app_joinable X) C h

/-- `V₁ X ≠ V₂ X` for every `X` (the two sides differ at a fixed position of the prefix). -/
theorem V_ne_term (X : Term) : V₁ X ≠ V₂ X := by
  intro h; simp [V₁, V₂] at h

/-- `V₁ X` is normal for every normal `X`. -/
theorem V₁_nf {X : Term} (hX : NormalForm X) : NormalForm (V₁ X) := by
  unfold V₁; nf_tac hX

/-- `V₂ X` is normal for every normal `X`. -/
theorem V₂_nf {X : Term} (hX : NormalForm X) : NormalForm (V₂ X) := by
  unfold V₂; nf_tac hX

/-- **For every normal `X` the bare twins are not convertible**: distinct normal forms cannot join (confluence). -/
theorem V_ne {X : Term} (hX : NormalForm X) : ¬ Joinable (V₁ X) (V₂ X) := fun h =>
  V_ne_term X ((V₂_nf hX).steps_eq (h.steps_nf (Steps.refl _) (V₁_nf hX)))

/-- `V₁` is injective in the parameter: distinct parameters give distinct twin pairs. -/
theorem V₁_injective : Function.Injective V₁ := by
  intro X Y h; simpa [V₁] using h

/-- **C43's easy direction, R₀ form**: an R₀-certified context joins the two fillings, for every `X`. -/
theorem V_certified_joinable (X : Term) {C : Ctx} (h : Certified C) :
    Joinable (fill C (V₁ X)) (fill C (V₂ X)) :=
  Certify.certified_joinable (V_app_joinable X) h

/-- **H-accepted ⇒ joinable** (C45), for every `X`. -/
theorem V_Hacc_joinable (X : Term) {C : Ctx} (h : CertAut.Hacc C = true) :
    Joinable (fill C (V₁ X)) (fill C (V₂ X)) :=
  C45.joinable_of_Hacc (V_app_joinable X) h

/-- **Lemma 9** for every normal `X`: on a context with an R₀ path to an R_Y-normal `D`, the fillings join iff the
context is certified iff `D` has no hole. -/
theorem V_nf_joinable_iff {X : Term} (hX : NormalForm X) {C D : Ctx} (hs : CSteps C D)
    (hD : Certify.ynormal D = true) :
    (Joinable (fill C (V₁ X)) (fill C (V₂ X)) ↔ Certified C) ∧ (Certified C ↔ Certify.hasHole D = false) :=
  Certify.nf_joinable_iff₀ (V_app_joinable X) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (V₁_nf hX) (V₂_nf hX) (V_ne_term X) hs hD

-- ## Instances: P1–P4 of `Twins.lean`

/-- `T(S)` is P1. -/
theorem T_S : T₁ S = twin₁ ∧ T₂ S = twin₂ := ⟨rfl, rfl⟩

/-- `T(S S)` is P2. -/
theorem T_SS : T₁ (app S S) = twinP2₁ ∧ T₂ (app S S) = twinP2₂ := ⟨rfl, rfl⟩

/-- `U(S)` is P4, with P4's common normal form. -/
theorem U_S : U₁ S = twinP4₁ ∧ U₂ S = twinP4₂ ∧ ∀ a, UN S a = twinP4N a := ⟨rfl, rfl, fun _ => rfl⟩

/-- `V(S)` is P3. -/
theorem V_S : V₁ S = twinP3₁ ∧ V₂ S = twinP3₂ := ⟨rfl, rfl⟩

/-- At `X = S` the T reduct is one contraction from P1's `twinN`. -/
theorem TN_S (a : Term) : TN S a ⟶* twinN a := Steps.single (Step.appR (Step.S_red _ _ _))

end TwinFamilies
