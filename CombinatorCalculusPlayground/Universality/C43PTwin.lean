--! # Stage 498 (part 1): R50's Theorem A in the kernel — the twin rule preserves M, so YCertified ⟺ Certified ⟺ Hacc
-- R50 (`docs/rta97-r50-recon-2026-12-12.md` §2) observed that CertAut's 40-state multi-hole quotient `M` satisfies
-- `M(N[x]) = M(Y x)` exactly for the twin template `N` of each class P1–P4. Here:
--
-- * `mval_subst`: `mval (subst N x) = mvalAt (mval x) N` (`mval` is compositional; `mvalAt v` evaluates a template
--   with its holes at `v`);
-- * `twinCheck N`: `mvalAt m N = M.d 1 m` for all 40 values `m` — checked by `decide +kernel` for `P1.T` … `P4.T`
--   (`twinCheck_P1` … `twinCheck_P4`). The second route of R50 is recorded too: rows 1 and 4 of `M` are literally
--   equal (`mrow_1_eq_4`, `d1_eq_d4`);
-- * `mval_ystep`, `mval_ysteps`: the M value is invariant under R_Y (S steps and twin steps);
-- * **`ycertified_iff_certified`, `ycertified_iff_Hacc`** for every template passing `twinCheck`, and the per-class
--   instances `P1.ycertified_iff_certified` … `P4.ycertified_iff_Hacc`: for P1–P4, C42 (Y-certification) and C43
--   (certification) are the same statement, and both are H-acceptance (C45, `C45.certified_iff_Hacc`).
import CombinatorCalculusPlayground.Universality.C45

namespace C43P

open Certify
open CertAut (M mval mrows Hacc M_check mval_lt)

/-- M's value of a template whose holes are evaluated at `v`. -/
def mvalAt (v : Nat) : Ctx → Nat
  | .hole => v
  | .S => 0
  | .app f x => M.d (mvalAt v f) (mvalAt v x)

/-- `mval` is compositional: substituting `x` into a template evaluates the template at `mval x`. -/
theorem mval_subst (x : Ctx) : ∀ N : Ctx, mval (subst N x) = mvalAt (mval x) N
  | .hole => rfl
  | .S => rfl
  | .app f g => by simp only [subst, mval, mvalAt, mval_subst x f, mval_subst x g]

/-- the finite check of Theorem A: the template evaluates like `Y x` on all 40 M values. -/
def twinCheck (N : Ctx) : Bool := (List.range 40).all fun m => mvalAt m N == M.d 1 m

theorem twinCheck_P1 : twinCheck P1.T = true := by decide +kernel
theorem twinCheck_P2 : twinCheck P2.T = true := by decide +kernel
theorem twinCheck_P3 : twinCheck P3.T = true := by decide +kernel
theorem twinCheck_P4 : twinCheck P4.T = true := by decide +kernel

/-- R50's second route: rows 1 (`Y`) and 4 (the twins' value) of M are the same packed row. -/
theorem mrow_1_eq_4 : mrows.getD 1 0 = mrows.getD 4 0 := by decide

theorem d1_eq_d4 (m : Nat) : M.d 1 m = M.d 4 m := by
  simp only [M, SAlg.ofRows, mrow_1_eq_4]

theorem twinCheck_spec {N : Ctx} (hN : twinCheck N = true) {m : Nat} (hm : m < 40) : mvalAt m N = M.d 1 m := by
  simp only [twinCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at hN
  exact hN m hm

/-- **One R_Y step keeps the M value** [kernel], for a template passing `twinCheck`. -/
theorem mval_ystep {N : Ctx} (hN : twinCheck N = true) {C D : Ctx} (h : YStep N C D) : mval D = mval C := by
  induction h with
  | S_red a b c => exact (SAlg.model M_check (mval_lt a) (mval_lt b) (mval_lt c)).symm
  | twin x => rw [mval_subst, twinCheck_spec hN (mval_lt x)]; rfl
  | appL _ ih => simp only [mval, ih]
  | appR _ ih => simp only [mval, ih]

/-- **Theorem A** [kernel]: the M value (hence H-acceptance) is invariant under R_Y reduction. -/
theorem mval_ysteps {N : Ctx} (hN : twinCheck N = true) {C D : Ctx} (h : YSteps N C D) : mval D = mval C := by
  induction h with
  | refl => rfl
  | tail s _ ih => rw [ih, mval_ystep hN s]

theorem Hacc_ysteps {N : Ctx} (hN : twinCheck N = true) {C D : Ctx} (h : YSteps N C D) : Hacc D = Hacc C := by
  simp only [Hacc, mval_ysteps hN h]

/-- Y-certified ⇒ H accepts. -/
theorem ycertified_imp_Hacc {N : Ctx} (hN : twinCheck N = true) {C : Ctx} (h : YCertified N C) : Hacc C = true :=
  let ⟨_, hs, ha⟩ := h; (Hacc_ysteps hN hs) ▸ CertAut.Hacc_of_ah ha

/-- **Y-certified ⟺ certified** [kernel] (R50 Theorem A, Corollary 2). -/
theorem ycertified_iff_certified {N : Ctx} (hN : twinCheck N = true) {C : Ctx} : YCertified N C ↔ Certified C :=
  ⟨fun h => C45.certified_of_Hacc (ycertified_imp_Hacc hN h), Certified.ycertified⟩

/-- **Y-certified ⟺ H accepts** [kernel]. -/
theorem ycertified_iff_Hacc {N : Ctx} (hN : twinCheck N = true) {C : Ctx} : YCertified N C ↔ Hacc C = true :=
  (ycertified_iff_certified hN).trans C45.certified_iff_Hacc

/-- R_Y reducts of an H-rejected context are H-rejected (R50 Corollary 3). -/
theorem rejected_ysteps {N : Ctx} (hN : twinCheck N = true) {C D : Ctx} (h : YSteps N C D)
    (hC : Hacc C = false) : Hacc D = false := by rw [Hacc_ysteps hN h]; exact hC

theorem P1.ycertified_iff_certified {C : Ctx} : YCertified P1.T C ↔ Certified C :=
  C43P.ycertified_iff_certified twinCheck_P1
theorem P2.ycertified_iff_certified {C : Ctx} : YCertified P2.T C ↔ Certified C :=
  C43P.ycertified_iff_certified twinCheck_P2
theorem P3.ycertified_iff_certified {C : Ctx} : YCertified P3.T C ↔ Certified C :=
  C43P.ycertified_iff_certified twinCheck_P3
theorem P4.ycertified_iff_certified {C : Ctx} : YCertified P4.T C ↔ Certified C :=
  C43P.ycertified_iff_certified twinCheck_P4

theorem P1.ycertified_iff_Hacc {C : Ctx} : YCertified P1.T C ↔ Hacc C = true := C43P.ycertified_iff_Hacc twinCheck_P1
theorem P2.ycertified_iff_Hacc {C : Ctx} : YCertified P2.T C ↔ Hacc C = true := C43P.ycertified_iff_Hacc twinCheck_P2
theorem P3.ycertified_iff_Hacc {C : Ctx} : YCertified P3.T C ↔ Hacc C = true := C43P.ycertified_iff_Hacc twinCheck_P3
theorem P4.ycertified_iff_Hacc {C : Ctx} : YCertified P4.T C ↔ Hacc C = true := C43P.ycertified_iff_Hacc twinCheck_P4

end C43P
