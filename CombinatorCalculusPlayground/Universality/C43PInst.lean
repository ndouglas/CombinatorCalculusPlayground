--! # Stage 498 (part 5): kernel instances of the stratum P
-- `inP` / `inPM` evaluated by `decide +kernel` on the repo's context lists:
-- * the 97 deep-equal pair contexts (`CertAut.deq_f47 ++ deq_fr50`): **none is in P** (they all lie in the gap G of
--   R50 §5, where C47 is open; Stage 496 separated them by explicit exposure, `SpineBottom.deq97_not_joinable`);
-- * the Stage 496 stratified census sample (`SpineBottom.census`, 200 H-rejected one-hole rows): 11 in P;
-- * the R_Y-normalising rows of Certify (`p1_nf … p4_nf`, 55 rows): 50 in P.
-- For the rows in P, Theorem C re-derives non-joinability with no per-row certificate (`nf_inP_not_joinable_P1`).
import CombinatorCalculusPlayground.Universality.C43P
import CombinatorCalculusPlayground.Universality.SpineBottomData

namespace C43P

open Certify

theorem deq97_not_inP : ((CertAut.deq_f47 ++ CertAut.deq_fr50).all fun C => !inP C && !inPM C) = true := by
  decide +kernel

theorem census_inP_count : (SpineBottom.census.filter fun r => inP r.2.2).length = 11 := by decide +kernel
theorem census_inPM_count : (SpineBottom.census.filter fun r => inPM r.2.2).length = 11 := by decide +kernel

theorem nf_inP_count : ((p1_nf ++ p2_nf ++ p3_nf ++ p4_nf).filter fun r => inP r.2).length = 50 := by decide +kernel

theorem p1_nf_holes : (p1_nf.all fun r => CertAut.holes r.2 == 1) = true := by decide +kernel

/-- the P1 R_Y-normalising rows in P are non-joinable by Theorem C alone. -/
theorem nf_inP_not_joinable_P1 : ∀ r ∈ p1_nf, inP r.2 = true → ¬ Joinable (fill r.2 twin₁) (fill r.2 twin₂) := by
  intro r hr hP
  have h1 := p1_nf_holes
  simp only [List.all_eq_true, beq_iff_eq] at h1
  exact P1.c43_on_P (h1 r hr) hP (inP_rejected tp_P1 (h1 r hr) hP)

end C43P
