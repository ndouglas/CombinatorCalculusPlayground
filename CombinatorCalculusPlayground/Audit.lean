--! # The build-enforced axiom audit
-- Stage 76 found the development's SIXTH `Classical.choice` leak — and unlike the first five, it
-- was PRE-EXISTING: `occurs_bracket`'s `grind` had been leaking since it was written, the Goal 1
-- headline `combinatory_completeness` sat downstream, and the per-stage audit never re-checks old
-- theorems. The global "no Classical.choice" claim was false for an unknown span. This file makes
-- the claim BUILD-ENFORCED: every headline theorem's exact axiom footprint is pinned with
-- `#guard_msgs`, so any future leak — in new code or old — fails the build.
import CombinatorCalculusPlayground.TagGeneral
import CombinatorCalculusPlayground.Universality.RungTermination
import CombinatorCalculusPlayground.Universality.SCConfluence
import CombinatorCalculusPlayground.Universality.SCDecidability
import CombinatorCalculusPlayground.Universality.SCMembers
import CombinatorCalculusPlayground.Universality.DecEngine
import CombinatorCalculusPlayground.Universality.SigmaDance
import CombinatorCalculusPlayground.Conservation
import CombinatorCalculusPlayground.Recurrence
import CombinatorCalculusPlayground.Universality.OneRule
import CombinatorCalculusPlayground.Universality.PureSVerdict
import CombinatorCalculusPlayground.Universality.InfSpine
import CombinatorCalculusPlayground.Universality.ItemGrowth
import CombinatorCalculusPlayground.Universality.Descent
import CombinatorCalculusPlayground.Universality.HeadNorm
import CombinatorCalculusPlayground.Universality.Sawtooth
import CombinatorCalculusPlayground.Universality.Sawtooth2
import CombinatorCalculusPlayground.Universality.Symbolic
import CombinatorCalculusPlayground.Universality.Certificates
import CombinatorCalculusPlayground.Universality.Sawtooth2Y
import CombinatorCalculusPlayground.Universality.Sawtooth2Layers
import CombinatorCalculusPlayground.Universality.Sawtooth2Terms
import CombinatorCalculusPlayground.Universality.Templates
import CombinatorCalculusPlayground.Universality.Sawtooth2Templates
import CombinatorCalculusPlayground.Universality.Sawtooth2Shared
import CombinatorCalculusPlayground.Universality.Sawtooth2Closed
import CombinatorCalculusPlayground.Universality.TemplatesCtx
import CombinatorCalculusPlayground.Universality.Sawtooth2Ctx
import CombinatorCalculusPlayground.Universality.Sawtooth2Unfold
import CombinatorCalculusPlayground.Universality.Twins
import CombinatorCalculusPlayground.Universality.TwinSep
import CombinatorCalculusPlayground.Universality.Exposure
import CombinatorCalculusPlayground.Universality.Latent
import CombinatorCalculusPlayground.Universality.TreeAut
import CombinatorCalculusPlayground.Universality.InfAgree
import CombinatorCalculusPlayground.Universality.TwinInf
import CombinatorCalculusPlayground.Universality.SClass
import CombinatorCalculusPlayground.Universality.FiniteIndex
import CombinatorCalculusPlayground.Universality.Phase
import CombinatorCalculusPlayground.Universality.PhaseAll
import CombinatorCalculusPlayground.Universality.UniformSep
import CombinatorCalculusPlayground.Universality.EngineStream
import CombinatorCalculusPlayground.Universality.TowerStream
import CombinatorCalculusPlayground.Universality.CrossStream
import CombinatorCalculusPlayground.Universality.HnfAut4092
import CombinatorCalculusPlayground.Universality.HnfSep
import CombinatorCalculusPlayground.Universality.HnfSepInstances
import CombinatorCalculusPlayground.Universality.TowerFamily
import CombinatorCalculusPlayground.Universality.SAlg
import CombinatorCalculusPlayground.Universality.ItemLift
import CombinatorCalculusPlayground.Universality.PQFamily
import CombinatorCalculusPlayground.Universality.C0Family
import CombinatorCalculusPlayground.Universality.C0Family2
import CombinatorCalculusPlayground.Universality.NPLift
import CombinatorCalculusPlayground.Universality.Certify
import CombinatorCalculusPlayground.Universality.CertAut
import CombinatorCalculusPlayground.Universality.C45
import CombinatorCalculusPlayground.Universality.SpineBottom
import CombinatorCalculusPlayground.Universality.SpineBottomData
import CombinatorCalculusPlayground.Universality.C43PTwin
import CombinatorCalculusPlayground.Universality.C43PCheck
import CombinatorCalculusPlayground.Universality.C43PData
import CombinatorCalculusPlayground.Universality.C43P
import CombinatorCalculusPlayground.Universality.C43PInst
import CombinatorCalculusPlayground.Universality.SpineHole
import CombinatorCalculusPlayground.Universality.SpineHoleInst
import CombinatorCalculusPlayground.Universality.TwinFamilies
import CombinatorCalculusPlayground.Universality.TwinSchemas
import CombinatorCalculusPlayground.Universality.TwinKappa
import CombinatorCalculusPlayground.Universality.TwinEQ
import CombinatorCalculusPlayground.Universality.AddressAC
import CombinatorCalculusPlayground.Universality.TwinBad
import CombinatorCalculusPlayground.Universality.TwinFinalHit
import CombinatorCalculusPlayground.Universality.TwinOmega
import CombinatorCalculusPlayground.Universality.TwinTowers
import CombinatorCalculusPlayground.Universality.TwinRoute
import CombinatorCalculusPlayground.Universality.TwinRouteCertsHV
import CombinatorCalculusPlayground.Universality.TwinRouteCertsNew8
import CombinatorCalculusPlayground.Universality.TwinRouteCertsNew9
import CombinatorCalculusPlayground.Universality.TwinRouteCertsNew10a
import CombinatorCalculusPlayground.Universality.TwinRouteCertsNew10b
import CombinatorCalculusPlayground.Universality.TwinRouteCertsNew10c
import CombinatorCalculusPlayground.Universality.TwinRouteH
import CombinatorCalculusPlayground.Universality.TwinElim
import CombinatorCalculusPlayground.Universality.TwinHeadHoleCerts
import CombinatorCalculusPlayground.Universality.TwinMH
import CombinatorCalculusPlayground.Universality.TwinMHTheta
import CombinatorCalculusPlayground.Universality.TwinGKCertsCover
import CombinatorCalculusPlayground.Universality.TwinInvariantCertsT2
import CombinatorCalculusPlayground.Universality.TwinInvariantCertsT3
import CombinatorCalculusPlayground.Universality.TwinInvariantSepCerts
import CombinatorCalculusPlayground.Universality.TwinInvariantDeferCertsT3
import CombinatorCalculusPlayground.Universality.TwinInvariantDeferCertsM1
import CombinatorCalculusPlayground.Universality.TwinInvariantDeferCertsM2
import CombinatorCalculusPlayground.Universality.TwinInvariantDeferCertsM3
import CombinatorCalculusPlayground.Universality.TwinInvariantDeferCertsM4
import CombinatorCalculusPlayground.Universality.TwinInvariantDeferCertsM5
import CombinatorCalculusPlayground.Universality.TwinInvariantDeferCertsM6
import CombinatorCalculusPlayground.Universality.TwinInvariantDeferCertsM7
import CombinatorCalculusPlayground.Universality.TwinInvariantDeferCertsM8
import CombinatorCalculusPlayground.Universality.TwinInvariantDeferCertsM9
import CombinatorCalculusPlayground.Universality.TwinInvariantObstr
import CombinatorCalculusPlayground.Universality.TwinInvariantObstrCerts
import CombinatorCalculusPlayground.Universality.TwinPP
import CombinatorCalculusPlayground.Universality.TwinPPCerts
import CombinatorCalculusPlayground.Universality.TwinPPCertsB1
import CombinatorCalculusPlayground.Universality.TwinPPCertsB2
import CombinatorCalculusPlayground.Universality.TwinPPCertsB3
import CombinatorCalculusPlayground.Universality.TwinPPCertsB4
import CombinatorCalculusPlayground.Universality.TwinPPCertsB5
import CombinatorCalculusPlayground.Universality.TwinPPCertsB6
import CombinatorCalculusPlayground.Universality.TwinPPCertsB7
import CombinatorCalculusPlayground.Universality.TwinPPCertsB8
import CombinatorCalculusPlayground.Universality.TwinPPCertsB9
import CombinatorCalculusPlayground.Universality.TwinPPCertsB10
import CombinatorCalculusPlayground.Universality.TwinPPA
import CombinatorCalculusPlayground.Universality.TwinPPACerts
import CombinatorCalculusPlayground.Universality.TwinPPACerts1
import CombinatorCalculusPlayground.Universality.TwinPPACerts2
import CombinatorCalculusPlayground.Universality.TwinPPACerts3
import CombinatorCalculusPlayground.Universality.TwinPPACerts4
import CombinatorCalculusPlayground.Universality.TwinPPACerts5
import CombinatorCalculusPlayground.Universality.TwinPPACerts6
import CombinatorCalculusPlayground.Universality.TwinPPACerts7
import CombinatorCalculusPlayground.Universality.TwinPPACerts8
import CombinatorCalculusPlayground.Universality.TwinPPACerts9
import CombinatorCalculusPlayground.Universality.TwinPPACerts10
import CombinatorCalculusPlayground.Universality.TwinPPACerts11
import CombinatorCalculusPlayground.Universality.TwinPPACerts12
import CombinatorCalculusPlayground.Universality.TwinPPACerts13
import CombinatorCalculusPlayground.Universality.TwinPPACerts14
import CombinatorCalculusPlayground.Universality.TwinPPACerts15
import CombinatorCalculusPlayground.Universality.TwinPPACerts16
import CombinatorCalculusPlayground.Universality.TwinPPACerts17
import CombinatorCalculusPlayground.Universality.TwinPPACerts18
import CombinatorCalculusPlayground.Universality.TwinPPACerts19
import CombinatorCalculusPlayground.Universality.TwinPPACerts20
import CombinatorCalculusPlayground.Universality.TwinPPACerts21
import CombinatorCalculusPlayground.Universality.TwinPPACerts22
import CombinatorCalculusPlayground.Universality.TwinPPACerts23
import CombinatorCalculusPlayground.Universality.TwinPPACerts24
import CombinatorCalculusPlayground.Universality.TwinPPACerts25
import CombinatorCalculusPlayground.Universality.TwinPPACerts26
import CombinatorCalculusPlayground.Universality.TwinPPACerts27
import CombinatorCalculusPlayground.Universality.TwinPPACerts28
import CombinatorCalculusPlayground.Universality.TwinPPACerts29
import CombinatorCalculusPlayground.Universality.TwinPPACerts30
import CombinatorCalculusPlayground.Universality.TwinPPACerts31
import CombinatorCalculusPlayground.Universality.TwinPPACerts32
import CombinatorCalculusPlayground.Universality.TwinPPACerts33
import CombinatorCalculusPlayground.Universality.TwinPPACerts34
import CombinatorCalculusPlayground.Universality.TwinPStar
import CombinatorCalculusPlayground.Universality.TwinPStarCerts

/-- info: 'confluence' depends on axioms: [propext] -/
#guard_msgs in #print axioms confluence

/-- info: 'nf_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms nf_unique

/-- info: 'TermV.combinatory_completeness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TermV.combinatory_completeness

/-- info: 'no_pure_S_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_pure_S_cycle

/-- info: 'conservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms conservation

/-- info: 'c1a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms c1a

/-- info: 'no_pathEncoding_SK_poly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_pathEncoding_SK_poly

/-- info: 'countdownInSK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms countdownInSK

/-- info: 'tagABInSK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tagABInSK

/-- info: 'universalReach_tagAB_SK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms universalReach_tagAB_SK

/-- info: 'absArgs_beta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms absArgs_beta

/-- info: 'selArgs_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms selArgs_normal

/-- info: 'finTagInSK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms finTagInSK

/-- info: 'universalReach_finTag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms universalReach_finTag

/-- info: 'SB_acyclic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SB_acyclic

/-- info: 'no_pathEncoding_SK_SB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_pathEncoding_SK_SB

/-- info: 'sc_no_leaf_self_embed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_no_leaf_self_embed

/-- info: 'scCycle_second_redex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scCycle_second_redex

/-- info: 'sc_no_leaf_collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_no_leaf_collapse

/-- info: 'sc_collapse_needs_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_collapse_needs_root

/-- info: 'sc_root_S_anatomy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_root_S_anatomy

/-- info: 'sc_root_C_anatomy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_root_C_anatomy

/-- info: 'scCycle_rotate_or_descend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scCycle_rotate_or_descend

/-- info: 'RS.acyclic_of_cycle_descent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RS.acyclic_of_cycle_descent

/-- info: 'scRootCycle_rotate_same_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scRootCycle_rotate_same_length

/-- info: 'sc_minimal_cycle_is_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_minimal_cycle_is_root

/-- info: 'sc_cycle_length_ge_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_cycle_length_ge_two

/-- info: 'sc_no_root_two_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_no_root_two_cycle

/-- info: 'sc_cycle_length_ge_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_cycle_length_ge_three

/-- info: 'sc_collapse_length_ge_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_collapse_length_ge_two

/-- info: 'sc_root_S_return_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_root_S_return_length

/-- info: 'SC_cycle' does not depend on any axioms -/
#guard_msgs in #print axioms SC_cycle

/-- info: 'SC_not_acyclic' does not depend on any axioms -/
#guard_msgs in #print axioms SC_not_acyclic

/-- info: 'sc_minimal_cycle_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_minimal_cycle_length

/-- info: 'sc_no_I_like' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_no_I_like

/-- info: 'sb_no_I_like' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sb_no_I_like

/-- info: 'SC_second_cycle' does not depend on any axioms -/
#guard_msgs in #print axioms SC_second_cycle

/-- info: 'sc_min_cycle_not_unique' does not depend on any axioms -/
#guard_msgs in #print axioms sc_min_cycle_not_unique

/-- info: 'sc_no_step_right_embed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_no_step_right_embed

/-- info: 'scInSK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scInSK

/-- info: 'sc_cycle_pump' does not depend on any axioms -/
#guard_msgs in #print axioms sc_cycle_pump

/-- info: 'sc_root_three_cycle_classified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_root_three_cycle_classified

/-- info: 'sc_three_cycles_are_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_three_cycles_are_known

/-- info: 'sc_unbounded_convergence' does not depend on any axioms -/
#guard_msgs in #print axioms sc_unbounded_convergence

/-- info: 'scv_no_single_selector' does not depend on any axioms -/
#guard_msgs in #print axioms scv_no_single_selector

/-- info: 'scRot_beta' does not depend on any axioms -/
#guard_msgs in #print axioms scRot_beta

/-- info: 'scTagA_dispatch' does not depend on any axioms -/
#guard_msgs in #print axioms scTagA_dispatch

/-- info: 'scTagB_dispatch' does not depend on any axioms -/
#guard_msgs in #print axioms scTagB_dispatch

/-- info: 'scWord_step_false' does not depend on any axioms -/
#guard_msgs in #print axioms scWord_step_false

/-- info: 'scWord_step_true' does not depend on any axioms -/
#guard_msgs in #print axioms scWord_step_true

/-- info: 'scWord_normal' does not depend on any axioms -/
#guard_msgs in #print axioms scWord_normal

/-- info: 'scTraversal_step_false' does not depend on any axioms -/
#guard_msgs in #print axioms scTraversal_step_false

/-- info: 'scTraversal_step_true' does not depend on any axioms -/
#guard_msgs in #print axioms scTraversal_step_true

/-- info: 'scRun' does not depend on any axioms -/
#guard_msgs in #print axioms scRun

/-- info: 'tailInSC' does not depend on any axioms -/
#guard_msgs in #print axioms tailInSC

/-- info: 'scPCell_step_acc' does not depend on any axioms -/
#guard_msgs in #print axioms scPCell_step_acc

/-- info: 'scCons_beta' does not depend on any axioms -/
#guard_msgs in #print axioms scCons_beta

/-- info: 'scv_varHead2_step' does not depend on any axioms -/
#guard_msgs in #print axioms scv_varHead2_step

/-- info: 'scTCell_step' does not depend on any axioms -/
#guard_msgs in #print axioms scTCell_step

/-- info: 'scTWord_step' does not depend on any axioms -/
#guard_msgs in #print axioms scTWord_step

/-- info: 'scTCell2_step' does not depend on any axioms -/
#guard_msgs in #print axioms scTCell2_step

/-- info: 'Simulation.steps_iff' does not depend on any axioms -/
#guard_msgs in #print axioms Simulation.steps_iff

/-- info: 'scStepsC_conservation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scStepsC_conservation

/-- info: 'SCC_acyclic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SCC_acyclic

/-- info: 'scSteps_shrink_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scSteps_shrink_le

/-- info: 'scSteps_growth_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scSteps_growth_le

/-- info: 'SC_confluence' depends on axioms: [propext] -/
#guard_msgs in #print axioms SC_confluence

/-- info: 'sc_nf_unique' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_nf_unique

/-- info: 'SCNF_iff' does not depend on any axioms -/
#guard_msgs in #print axioms SCNF_iff

/-- info: 'scReachFrom_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scReachFrom_iff

/-- info: 'scvStep_members' depends on axioms: [propext] -/
#guard_msgs in #print axioms scvStep_members

/-- info: 'scvSteps_countVar_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scvSteps_countVar_mono

/-- info: 'scv_cross_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_cross_last

/-- info: 'scv_lastVar_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_lastVar_step

/-- info: 'scv_lastVar_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_lastVar_steps

/-- info: 'scv_varHead_frozen' depends on axioms: [propext] -/
#guard_msgs in #print axioms scv_varHead_frozen

/-- info: 'scv_pair_pred' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_pair_pred

/-- info: 'scv_pair_funnel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_pair_funnel

/-- info: 'scv_stuck_steps' depends on axioms: [propext] -/
#guard_msgs in #print axioms scv_stuck_steps

/-- info: 'scv_stuck_no_pairPre' depends on axioms: [propext] -/
#guard_msgs in #print axioms scv_stuck_no_pairPre

/-- info: 'scv_sfire_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_sfire_count

/-- info: 'scv_ahead_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_ahead_steps

/-- info: 'scv_no_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_no_pair

/-- info: 'scv_no_pair_swapped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_no_pair_swapped

/-- info: 'scv_swap_reachable' does not depend on any axioms -/
#guard_msgs in #print axioms scv_swap_reachable

/-- info: 'sc_no_max_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_no_max_bound

/-- info: 'scMt_steps' does not depend on any axioms -/
#guard_msgs in #print axioms scMt_steps

/-- info: 'RS.Steps.exists_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms RS.Steps.exists_le

/-- info: 'List.nodup_length_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms List.nodup_length_le

/-- info: 'scReachCapped_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scReachCapped_sound

/-- info: 'scReachCapped_complete_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scReachCapped_complete_start

/-- info: 'scEnumLe_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scEnumLe_complete

/-- info: 'scReachCapped_saturates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scReachCapped_saturates

/-- info: 'scStepsLe_decidable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scStepsLe_decidable

/-- info: 'sc_decidable_of_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_decidable_of_bound

/-- info: 'scCore_pump' does not depend on any axioms -/
#guard_msgs in #print axioms scCore_pump

/-- info: 'sc_glider' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_glider

/-- info: 'scGlider_deterministic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scGlider_deterministic

/-- info: 'scGlider_no_normal_form' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scGlider_no_normal_form

/-- info: 'scReachCapped_excludes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scReachCapped_excludes

/-- info: 'scMt_no_capped_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMt_no_capped_path

/-- info: 'sc_bound_of_decidable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_bound_of_decidable

/-- info: 'sc_decidable_iff_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_decidable_iff_bound

/-- info: 'scChained_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scChained_steps

/-- info: 'scForced_mountain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scForced_mountain

/-- info: 'scMt2_no_capped_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMt2_no_capped_path

/-- info: 'sc_bound_floor_44' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_bound_floor_44

/-- info: 'scGlider_march_unbounded' depends on axioms: [propext] -/
#guard_msgs in #print axioms scGlider_march_unbounded

/-- info: 'RS.SuccKit.decidable_iff_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RS.SuccKit.decidable_iff_bound

/-- info: 'sk_decidable_iff_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sk_decidable_iff_bound

/-- info: 'sc_bound_floor_25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_bound_floor_25

/-- info: 'sb_decidable_iff_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sb_decidable_iff_bound

/-- info: 'si_decidable_iff_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms si_decidable_iff_bound

/-- info: 'sc_cell_synth' does not depend on any axioms -/
#guard_msgs in #print axioms sc_cell_synth

/-- info: 'scv_cell_synth' does not depend on any axioms -/
#guard_msgs in #print axioms scv_cell_synth

/-- info: 'scQCell_fire' does not depend on any axioms -/
#guard_msgs in #print axioms scQCell_fire

/-- info: 'scQWord_step' does not depend on any axioms -/
#guard_msgs in #print axioms scQWord_step

/-- info: 'sc_qcell_synth₃' does not depend on any axioms -/
#guard_msgs in #print axioms sc_qcell_synth₃

/-- info: 'scBCell_fire' does not depend on any axioms -/
#guard_msgs in #print axioms scBCell_fire

/-- info: 'scBWord_two' does not depend on any axioms -/
#guard_msgs in #print axioms scBWord_two

/-- info: 'scBWord_run' does not depend on any axioms -/
#guard_msgs in #print axioms scBWord_run

/-- info: 'scBCell_fuel_blind' does not depend on any axioms -/
#guard_msgs in #print axioms scBCell_fuel_blind

/-- info: 'sc_generation_cycle' does not depend on any axioms -/
#guard_msgs in #print axioms sc_generation_cycle

/-- info: 'sc_words_decay' does not depend on any axioms -/
#guard_msgs in #print axioms sc_words_decay

/-- info: 'sc_harvest_rebuild' does not depend on any axioms -/
#guard_msgs in #print axioms sc_harvest_rebuild

/-- info: 'sc_growth_step' does not depend on any axioms -/
#guard_msgs in #print axioms sc_growth_step

/-- info: 'sc_cellArm_pop' does not depend on any axioms -/
#guard_msgs in #print axioms sc_cellArm_pop

/-- info: 'sc_spiral_descends' does not depend on any axioms -/
#guard_msgs in #print axioms sc_spiral_descends

/-- info: 'sc_pulse14' does not depend on any axioms -/
#guard_msgs in #print axioms sc_pulse14

/-- info: 'sc_read_bitC' does not depend on any axioms -/
#guard_msgs in #print axioms sc_read_bitC

/-- info: 'sc_read_bitB' does not depend on any axioms -/
#guard_msgs in #print axioms sc_read_bitB

/-- info: 'scLatch_run_C' does not depend on any axioms -/
#guard_msgs in #print axioms scLatch_run_C

/-- info: 'scLatch_run_B' does not depend on any axioms -/
#guard_msgs in #print axioms scLatch_run_B

/-- info: 'scModeC_pulse' does not depend on any axioms -/
#guard_msgs in #print axioms scModeC_pulse

/-- info: 'scModeB_pulse' does not depend on any axioms -/
#guard_msgs in #print axioms scModeB_pulse

/-- info: 'scForced_chained' depends on axioms: [propext] -/
#guard_msgs in #print axioms scForced_chained

/-- info: 'sc_reg_write' does not depend on any axioms -/
#guard_msgs in #print axioms sc_reg_write

/-- info: 'sc_two_clocks' does not depend on any axioms -/
#guard_msgs in #print axioms sc_two_clocks

/-- info: 'sc_independent_registers' does not depend on any axioms -/
#guard_msgs in #print axioms sc_independent_registers

/-- info: 'sc_ztest_zero' does not depend on any axioms -/
#guard_msgs in #print axioms sc_ztest_zero

/-- info: 'sc_ztest_nonzero' does not depend on any axioms -/
#guard_msgs in #print axioms sc_ztest_nonzero

/-- info: 'sc_testdec' does not depend on any axioms -/
#guard_msgs in #print axioms sc_testdec

/-- info: 'sc_testdec_twice' does not depend on any axioms -/
#guard_msgs in #print axioms sc_testdec_twice

/-- info: 'scReader_period' does not depend on any axioms -/
#guard_msgs in #print axioms scReader_period

/-- info: 'scReader_unbounded' does not depend on any axioms -/
#guard_msgs in #print axioms scReader_unbounded

/-- info: 'sc_pulse_parametric' does not depend on any axioms -/
#guard_msgs in #print axioms sc_pulse_parametric

/-- info: 'scOrb_forced' depends on axioms: [propext] -/
#guard_msgs in #print axioms scOrb_forced

/-- info: 'scOrb_cycle' does not depend on any axioms -/
#guard_msgs in #print axioms scOrb_cycle

/-- info: 'sc_park' does not depend on any axioms -/
#guard_msgs in #print axioms sc_park

/-- info: 'sc_park_forever' does not depend on any axioms -/
#guard_msgs in #print axioms sc_park_forever

/-- info: 'scPark_entry_C' does not depend on any axioms -/
#guard_msgs in #print axioms scPark_entry_C

/-- info: 'scPark_entry_CC' does not depend on any axioms -/
#guard_msgs in #print axioms scPark_entry_CC

/-- info: 'sc_phase_distinct' does not depend on any axioms -/
#guard_msgs in #print axioms sc_phase_distinct

/-- info: 'scParkTraceC_chained' depends on axioms: [propext] -/
#guard_msgs in #print axioms scParkTraceC_chained

/-- info: 'scParkTraceCC_chained' depends on axioms: [propext] -/
#guard_msgs in #print axioms scParkTraceCC_chained

/-- info: 'scMt4_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMt4_steps

/-- info: 'scMt4_no_capped_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMt4_no_capped_path

/-- info: 'sc_bound_floor_186' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_bound_floor_186

/-- info: 'scFate_entry' does not depend on any axioms -/
#guard_msgs in #print axioms scFate_entry

/-- info: 'scFate_cycle' does not depend on any axioms -/
#guard_msgs in #print axioms scFate_cycle

/-- info: 'scFate_forever' does not depend on any axioms -/
#guard_msgs in #print axioms scFate_forever

/-- info: 'scFate_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scFate_runs

/-- info: 'scFate_halts' does not depend on any axioms -/
#guard_msgs in #print axioms scFate_halts

/-- info: 'scFateNf_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scFateNf_normal

/-- info: 'sc_fate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_fate

/-- info: 'scFateLap_chained' depends on axioms: [propext] -/
#guard_msgs in #print axioms scFateLap_chained

/-- info: 'scRanked_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scRanked_bound

/-- info: 'scFateSpace_ranked' depends on axioms: [propext] -/
#guard_msgs in #print axioms scFateSpace_ranked

/-- info: 'sc_fate_all_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_fate_all_bounded

/-- info: 'sc_fate_unique_exit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_fate_unique_exit

/-- info: 'sc_fate_universal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_fate_universal

/-- info: 'scPair_inv' does not depend on any axioms -/
#guard_msgs in #print axioms scPair_inv

/-- info: 'scPair_decompose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scPair_decompose

/-- info: 'scPair_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scPair_bounded

/-- info: 'scPair_normal' does not depend on any axioms -/
#guard_msgs in #print axioms scPair_normal

/-- info: 'sc_four_fates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_four_fates

/-- info: 'scStep_no_bit' does not depend on any axioms -/
#guard_msgs in #print axioms scStep_no_bit

/-- info: 'sc_bits_are_sources' does not depend on any axioms -/
#guard_msgs in #print axioms sc_bits_are_sources

/-- info: 'scRelay_decompose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scRelay_decompose

/-- info: 'sc_relay_wall' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_relay_wall

/-- info: 'sc_relay_fates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_relay_fates

/-- info: 'sc_pair_reachable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_pair_reachable_iff

/-- info: 'sc_shadow_drifts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_shadow_drifts

/-- info: 'scMt5_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMt5_steps

/-- info: 'scMt5_no_capped_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMt5_no_capped_path

/-- info: 'sc_bound_floor_291' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_bound_floor_291

/-- info: 'sc_metabolic_assembly' does not depend on any axioms -/
#guard_msgs in #print axioms sc_metabolic_assembly

/-- info: 'sc_metabolic_assembly_bit' does not depend on any axioms -/
#guard_msgs in #print axioms sc_metabolic_assembly_bit

/-- info: 'sc_fate_assembly' does not depend on any axioms -/
#guard_msgs in #print axioms sc_fate_assembly

/-- info: 'sc_fate_assembly_halt' does not depend on any axioms -/
#guard_msgs in #print axioms sc_fate_assembly_halt

/-- info: 'sc_fate_assembly_universal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_fate_assembly_universal

/-- info: 'sc_assembly_line' does not depend on any axioms -/
#guard_msgs in #print axioms sc_assembly_line

/-- info: 'scFate_is_frame' does not depend on any axioms -/
#guard_msgs in #print axioms scFate_is_frame

/-- info: 'sc_frame_halt' does not depend on any axioms -/
#guard_msgs in #print axioms sc_frame_halt

/-- info: 'sc_frame_halt_universal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_frame_halt_universal

/-- info: 'scFrame_cycle' does not depend on any axioms -/
#guard_msgs in #print axioms scFrame_cycle

/-- info: 'scGrow_period' does not depend on any axioms -/
#guard_msgs in #print axioms scGrow_period

/-- info: 'sc_frame_grow_unbounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_frame_grow_unbounded

/-- info: 'sc_frame_trichotomy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_frame_trichotomy

/-- info: 'sc_cycle_forever' does not depend on any axioms -/
#guard_msgs in #print axioms sc_cycle_forever

/-- info: 'sc_cycle_unbounded' does not depend on any axioms -/
#guard_msgs in #print axioms sc_cycle_unbounded

/-- info: 'sc_parity_hosted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_parity_hosted

/-- info: 'sc_frame_prelude' does not depend on any axioms -/
#guard_msgs in #print axioms sc_frame_prelude

/-- info: 'scParityNfT_normal' does not depend on any axioms -/
#guard_msgs in #print axioms scParityNfT_normal

/-- info: 'sc_parity_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_parity_even

/-- info: 'sc_parity_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_parity_entry

/-- info: 'sc_parity_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_parity_cycle

/-- info: 'sc_frame_parity_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_frame_parity_law

/-- info: 'sc_frame_handoff' does not depend on any axioms -/
#guard_msgs in #print axioms sc_frame_handoff

/-- info: 'sc_frame_shield' does not depend on any axioms -/
#guard_msgs in #print axioms sc_frame_shield

/-- info: 'sc_wrapper_isa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_wrapper_isa

/-- info: 'sc_frame_omega' does not depend on any axioms -/
#guard_msgs in #print axioms sc_frame_omega

/-- info: 'sc_omega_to_loop' does not depend on any axioms -/
#guard_msgs in #print axioms sc_omega_to_loop

/-- info: 'sc_dispatch_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_dispatch_even

/-- info: 'sc_dispatch_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_dispatch_odd

/-- info: 'sc_addressed_fetch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_addressed_fetch

/-- info: 'scCellArm_popN' does not depend on any axioms -/
#guard_msgs in #print axioms scCellArm_popN

/-- info: 'sc_gene_express' does not depend on any axioms -/
#guard_msgs in #print axioms sc_gene_express

/-- info: 'sc_reproduction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_reproduction

/-- info: 'sc_machines_beget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_machines_beget

/-- info: 'sc_lineage' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_lineage

/-- info: 'sc_dynasty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_dynasty

/-- info: 'sc_branch_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_branch_even

/-- info: 'sc_branch_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_branch_odd

/-- info: 'sc_conditional_dynasty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_conditional_dynasty

/-- info: 'sc_gene_anywhere' does not depend on any axioms -/
#guard_msgs in #print axioms sc_gene_anywhere

/-- info: 'sc_tape_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tape_run

/-- info: 'sc_tape_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tape_stop

/-- info: 'sc_successor' does not depend on any axioms -/
#guard_msgs in #print axioms sc_successor

/-- info: 'sc_routed_successor' does not depend on any axioms -/
#guard_msgs in #print axioms sc_routed_successor

/-- info: 'sc_successor_numeral' does not depend on any axioms -/
#guard_msgs in #print axioms sc_successor_numeral

/-- info: 'scMt6_no_capped_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMt6_no_capped_path

/-- info: 'sc_bound_floor_87' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_bound_floor_87

/-- info: 'sc_cheap_omega' does not depend on any axioms -/
#guard_msgs in #print axioms sc_cheap_omega

/-- info: 'sc_successor_call' does not depend on any axioms -/
#guard_msgs in #print axioms sc_successor_call

/-- info: 'sc_chain_fire' does not depend on any axioms -/
#guard_msgs in #print axioms sc_chain_fire

/-- info: 'sc_chain_run' does not depend on any axioms -/
#guard_msgs in #print axioms sc_chain_run

/-- info: 'sc_bounded_odometer' does not depend on any axioms -/
#guard_msgs in #print axioms sc_bounded_odometer

/-- info: 'scMt7_no_capped_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMt7_no_capped_path

/-- info: 'sc_bound_floor_366' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_bound_floor_366

/-- info: 'sc_spine_dichotomy' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_spine_dichotomy

/-- info: 'sc_call_source' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_call_source

/-- info: 'sc_head_provenance' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_head_provenance

/-- info: 'sc_numerals_are_sources' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_numerals_are_sources

/-- info: 'sc_numeral_speed_limit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_numeral_speed_limit

/-- info: 'sc_numeral_speed_limit_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_numeral_speed_limit_run

/-- info: 'sc_cargo_law' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_cargo_law

/-- info: 'sc_stamp' does not depend on any axioms -/
#guard_msgs in #print axioms sc_stamp

/-- info: 'sc_cell_mint' does not depend on any axioms -/
#guard_msgs in #print axioms sc_cell_mint

/-- info: 'scStepAt_split' does not depend on any axioms -/
#guard_msgs in #print axioms scStepAt_split

/-- info: 'sc_suffix_law' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_suffix_law

/-- info: 'sc_passthrough' does not depend on any axioms -/
#guard_msgs in #print axioms sc_passthrough

/-- info: 'sc_cword_run' does not depend on any axioms -/
#guard_msgs in #print axioms sc_cword_run

/-- info: 'sc_junk_ignition' does not depend on any axioms -/
#guard_msgs in #print axioms sc_junk_ignition

/-- info: 'sc_junk_is_cell' does not depend on any axioms -/
#guard_msgs in #print axioms sc_junk_is_cell

/-- info: 'sc_pulse_core' does not depend on any axioms -/
#guard_msgs in #print axioms sc_pulse_core

/-- info: 'sc_pulse_law' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_pulse_law

/-- info: 'sc_burn_wave' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_burn_wave

/-- info: 'sc_alternator_coexist' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_alternator_coexist

/-- info: 'sc_ouro_writes' does not depend on any axioms -/
#guard_msgs in #print axioms sc_ouro_writes

/-- info: 'sc_ouroboros' does not depend on any axioms -/
#guard_msgs in #print axioms sc_ouroboros

/-- info: 'sc_ouroWave_core' does not depend on any axioms -/
#guard_msgs in #print axioms sc_ouroWave_core

/-- info: 'sc_ouroWave_law' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_ouroWave_law

/-- info: 'sc_ouro_eternal' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_ouro_eternal

/-- info: 'scMaxReg_appList_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms scMaxReg_appList_zero

/-- info: 'sc_pulse_numeral_free' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_pulse_numeral_free

/-- info: 'sc_ouroWave_numeral_free' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_ouroWave_numeral_free

/-- info: 'scMaxReg_parityReg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMaxReg_parityReg

/-- info: 'sc_orbit_carries_depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_orbit_carries_depth

/-- info: 'sc_depth_breadth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_depth_breadth

/-- info: 'sc_depth_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_depth_cost

/-- info: 'sc_order_halts' does not depend on any axioms -/
#guard_msgs in #print axioms sc_order_halts

/-- info: 'scOrderNf_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scOrderNf_normal

/-- info: 'scMt8_no_capped_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMt8_no_capped_path

/-- info: 'sc_bound_floor_308' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_bound_floor_308

/-- info: 'scForced_mountain_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scForced_mountain_last

/-- info: 'scMt9_no_capped_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMt9_no_capped_path

/-- info: 'sc_bound_floor_666' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_bound_floor_666

/-- info: 'sc_spiral_anchor' does not depend on any axioms -/
#guard_msgs in #print axioms sc_spiral_anchor

/-- info: 'sc_spiral_turn0' does not depend on any axioms -/
#guard_msgs in #print axioms sc_spiral_turn0

/-- info: 'sc_spiral_turn1' does not depend on any axioms -/
#guard_msgs in #print axioms sc_spiral_turn1

/-- info: 'sc_spiral_turn2' does not depend on any axioms -/
#guard_msgs in #print axioms sc_spiral_turn2

/-- info: 'sc_spiral_reach3' does not depend on any axioms -/
#guard_msgs in #print axioms sc_spiral_reach3

/-- info: 'sc_mill_descent' does not depend on any axioms -/
#guard_msgs in #print axioms sc_mill_descent

/-- info: 'sc_mill_turnover' does not depend on any axioms -/
#guard_msgs in #print axioms sc_mill_turnover

/-- info: 'sc_mill_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_mill_cycle

/-- info: 'sc_mill_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_mill_eternal

/-- info: 'sc_corridor_unbounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_corridor_unbounded

/-- info: 'scMillT_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMillT_normal

/-- info: 'sc_mill_descent_forced' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_mill_descent_forced

/-- info: 'sc_mill_turnover_forced' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_mill_turnover_forced

/-- info: 'sc_mill_descent_run_forced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_mill_descent_run_forced

/-- info: 'sc_forced_rider' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_forced_rider

/-- info: 'sc_forced_forever_no_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_forced_forever_no_nf

/-- info: 'scMillRevStates_forced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMillRevStates_forced

/-- info: 'sc_forced_riders' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_forced_riders

/-- info: 'sc_mt5T_no_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_mt5T_no_nf

/-- info: 'scNoNFF_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scNoNFF_steps

/-- info: 'sc_corridor_excess' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_corridor_excess

/-- info: 'sc_forced_family_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_forced_family_mem

/-- info: 'sc_mt5T_reach_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_mt5T_reach_iff

/-- info: 'scMt5TReach_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMt5TReach_iff

/-- info: 'scMt5TReach_decidable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMt5TReach_decidable

/-- info: 'sc_champ211_corridor' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_champ211_corridor

/-- info: 'sc_champ159_corridor' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_champ159_corridor

/-- info: 'sc_mt5T_flat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_mt5T_flat

/-- info: 'sc_mt5T_not_deepening' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_mt5T_not_deepening

/-- info: 'scChained_comparable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scChained_comparable

/-- info: 'sc_mt5T_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_mt5T_line

/-- info: 'sc_swap_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_swap_run

/-- info: 'sc_swap_turnover' does not depend on any axioms -/
#guard_msgs in #print axioms sc_swap_turnover

/-- info: 'sc_swap_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_swap_cycle

/-- info: 'sc_swap_reseed' does not depend on any axioms -/
#guard_msgs in #print axioms sc_swap_reseed

/-- info: 'sc_unit_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_unit_drop

/-- info: 'sc_descent_speed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_descent_speed

/-- info: 'scStepC_psi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scStepC_psi

/-- info: 'sc_cold_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_cold_law

/-- info: 'scCInv_succ_le_leaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scCInv_succ_le_leaf

/-- info: 'sc_minting_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_minting_law

/-- info: 'sc_minting_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_minting_run

/-- info: 'sc_swap_rebirth' does not depend on any axioms -/
#guard_msgs in #print axioms sc_swap_rebirth

/-- info: 'sc_swap_revolution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_swap_revolution

/-- info: 'sc_swap_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_swap_eternal

/-- info: 'sc_swap_unbounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_swap_unbounded

/-- info: 'scSwapRun_forced' depends on axioms: [propext] -/
#guard_msgs in #print axioms scSwapRun_forced

/-- info: 'sc_swap_turnover_forced' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_swap_turnover_forced

/-- info: 'sc_swap_rebirth_forced' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_swap_rebirth_forced

/-- info: 'sc_swap_rev_forced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_swap_rev_forced

/-- info: 'sc_swapseed_no_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_swapseed_no_nf

/-- info: 'sc_swapseed_reach_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_swapseed_reach_iff

/-- info: 'sc_forced_family_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_forced_family_line

/-- info: 'sc_swapseed_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_swapseed_line

/-- info: 'scSwapReach_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scSwapReach_iff

/-- info: 'scSwapReach_decidable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scSwapReach_decidable

/-- info: 'sc_champ170_anchor' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_champ170_anchor

/-- info: 'sc_champ170_no_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_champ170_no_nf

/-- info: 'sc_c12_decides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_c12_decides

/-- info: 'sc_driver_law' does not depend on any axioms -/
#guard_msgs in #print axioms sc_driver_law

/-- info: 'sc_l3_descent' does not depend on any axioms -/
#guard_msgs in #print axioms sc_l3_descent

/-- info: 'sc_l3_descent_forced' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_l3_descent_forced

/-- info: 'sc_metro_law' does not depend on any axioms -/
#guard_msgs in #print axioms sc_metro_law

/-- info: 'sc_metro_eternal' does not depend on any axioms -/
#guard_msgs in #print axioms sc_metro_eternal

/-- info: 'sc_metro_no_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_metro_no_nf

/-- info: 'sc_metro_reach_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_metro_reach_iff

/-- info: 'scMetroReach_decidable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scMetroReach_decidable

/-- info: 'sc_millfam_law' does not depend on any axioms -/
#guard_msgs in #print axioms sc_millfam_law

/-- info: 'sc_ten_law' does not depend on any axioms -/
#guard_msgs in #print axioms sc_ten_law

/-- info: 'sc_pump_eternal' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_pump_eternal

/-- info: 'sc_ten_eternal' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_ten_eternal

/-- info: 'sc_climb_eternal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_climb_eternal

/-- info: 'scSN_appL' does not depend on any axioms -/
#guard_msgs in #print axioms scSN_appL

/-- info: 'scSN_wn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scSN_wn

/-- info: 'sc_sn_S_step' does not depend on any axioms -/
#guard_msgs in #print axioms sc_sn_S_step

/-- info: 'sc_sn_C_step' does not depend on any axioms -/
#guard_msgs in #print axioms sc_sn_C_step

/-- info: 'sc_steps_S2' does not depend on any axioms -/
#guard_msgs in #print axioms sc_steps_S2

/-- info: 'sc_steps_C2' does not depend on any axioms -/
#guard_msgs in #print axioms sc_steps_C2

/-- info: 'sc_sn_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_sn_decide

/-- info: 'SCParD.toDev' depends on axioms: [propext] -/
#guard_msgs in #print axioms SCParD.toDev

/-- info: 'scStep_exists_parD' does not depend on any axioms -/
#guard_msgs in #print axioms scStep_exists_parD

/-- info: 'scCount_contractum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scCount_contractum

/-- info: 'sc_inner_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_inner_exists

/-- info: 'sc_proj_ledger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_proj_ledger

/-- info: 'sc_sn_proj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_sn_proj

/-- info: 'sc_wn_sn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_wn_sn

/-- info: 'sc_wn_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_wn_decide

/-- info: 'sc_storm_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_storm_closed

/-- info: 'scSN_of_wn_reduct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scSN_of_wn_reduct

/-- info: 'scSteps_to_proj' depends on axioms: [propext] -/
#guard_msgs in #print axioms scSteps_to_proj

/-- info: 'SCPar.dev_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms SCPar.dev_mono

/-- info: 'sc_dev_cofinal' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_dev_cofinal

/-- info: 'sc_call_law' does not depend on any axioms -/
#guard_msgs in #print axioms sc_call_law

/-- info: 'sc_park_law' does not depend on any axioms -/
#guard_msgs in #print axioms sc_park_law

/-- info: 'sc_countS_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_countS_S

/-- info: 'sc_countS_burn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_countS_burn

/-- info: 'sc_reach_dec_of_source_wn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_reach_dec_of_source_wn

/-- info: 'sc_not_reach_storm_to_wn' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_not_reach_storm_to_wn

/-- info: 'sc_reach_dec_of_either_wn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_reach_dec_of_either_wn

/-- info: 'scStep_sfree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scStep_sfree

/-- info: 'sc_sfree_SN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_sfree_SN

/-- info: 'sc_countS_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_countS_drop

/-- info: 'sc_countS_erosion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_countS_erosion

/-- info: 'sc_burn_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_burn_cost

/-- info: 'scSteps_toStepsLe' does not depend on any axioms -/
#guard_msgs in #print axioms scSteps_toStepsLe

/-- info: 'sc_bounded_orbit_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_bounded_orbit_decide

/-- info: 'sc_forced_prefix_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_forced_prefix_reach

/-- info: 'sc_forced_prefix_decide' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_forced_prefix_decide

/-- info: 'sc_sfree_not_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_sfree_not_reach

/-- info: 'sc_cfree_not_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_cfree_not_reach

/-- info: 'sc_countS_jump_unbounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_countS_jump_unbounded

-- Stage 361: the clean counter gadgets, pinned uniformly in k; the second counter rides along.
/-- info: 'sc_tower_inc' does not depend on any axioms -/
#guard_msgs in #print axioms sc_tower_inc

/-- info: 'sc_tower_peel' does not depend on any axioms -/
#guard_msgs in #print axioms sc_tower_peel

/-- info: 'sc_tower_ride' does not depend on any axioms -/
#guard_msgs in #print axioms sc_tower_ride

/-- info: 'sc_tower_collect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tower_collect

/-- info: 'sc_countdown_dispatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_countdown_dispatch

/-- info: 'sc_zero_dispatch_nonzero' does not depend on any axioms -/
#guard_msgs in #print axioms sc_zero_dispatch_nonzero

-- Stage 362: the minting fire — `C C` delivered onto a tower as an inert member.
/-- info: 'sc_dup_mint' does not depend on any axioms -/
#guard_msgs in #print axioms sc_dup_mint

/-- info: 'sc_tower_mint' does not depend on any axioms -/
#guard_msgs in #print axioms sc_tower_mint

-- Stage 363: THE PREFAB LAW — the kernel of the layer law (C23).
/-- info: 'scStepC_CCs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scStepC_CCs

/-- info: 'scStepC_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scStepC_free

/-- info: 'scStepS_CCs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scStepS_CCs

/-- info: 'sc_prefab_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_prefab_law

/-- info: 'scStep_split' does not depend on any axioms -/
#guard_msgs in #print axioms scStep_split

/-- info: 'scIsTower_no_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms scIsTower_no_step

-- Stage 364: the copy-free increment — a layer landed by C-fires alone.
/-- info: 'sc_inc2' does not depend on any axioms -/
#guard_msgs in #print axioms sc_inc2

/-- info: 'sc_inc2_undone' does not depend on any axioms -/
#guard_msgs in #print axioms sc_inc2_undone

-- Stage 367: the eaters — dead junk launders.
/-- info: 'sc_eat_S' does not depend on any axioms -/
#guard_msgs in #print axioms sc_eat_S

/-- info: 'sc_eat_CC' does not depend on any axioms -/
#guard_msgs in #print axioms sc_eat_CC

/-- info: 'sc_eater_clears' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_eater_clears

/-- info: 'sc_S_trail_clears' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_S_trail_clears

/-- info: 'sc_eat_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_eat_D

-- Stage 368: THE COPY BUDGET — recorded paths, the leaf and S identities, the loop budgets.
/-- info: 'scPath_leaf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scPath_leaf

/-- info: 'scPath_countS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scPath_countS

/-- info: 'scPath_of_stepsN' depends on axioms: [propext] -/
#guard_msgs in #print axioms scPath_of_stepsN

/-- info: 'sc_loop_copies_its_fires' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_loop_copies_its_fires

/-- info: 'sc_loop_S_budget' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_loop_S_budget

/-- info: 'sc_eating_costs_S_fires' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_eating_costs_S_fires

-- Stage 373: THE PEEL LAW — a layer is lost only when the tower itself acts.
/-- info: 'scStepS_layers_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scStepS_layers_mono

/-- info: 'scStepC_layers_drop_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scStepC_layers_drop_le_one

/-- info: 'scStepC_peel_of_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scStepC_peel_of_drop

/-- info: 'sc_layer_lost_is_peel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_layer_lost_is_peel

-- Stage 374: the occurrence law, S-half — towers are born by copying; bases can be assembled.
/-- info: 'scStepS_towers_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scStepS_towers_ge

/-- info: 'scStepS_towers_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scStepS_towers_le

/-- info: 'sc_base_assembled' does not depend on any axioms -/
#guard_msgs in #print axioms sc_base_assembled

-- Stage 375: the occurrence law, C-half — a tower occurrence dies only by DISPATCH.
/-- info: 'scStepC_towers_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scStepC_towers_le

/-- info: 'scStepC_towers_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scStepC_towers_ge

/-- info: 'scStepC_dispatch_of_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scStepC_dispatch_of_drop

/-- info: 'sc_tower_lost_is_dispatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tower_lost_is_dispatch

-- Stage 376: THE GROWTH BOUND — a counter grows at most by the `C C`s copied along the way.
/-- info: 'scPath_CCs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scPath_CCs

/-- info: 'sc_growth_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_growth_bound

/-- info: 'sc_growth_needs_copies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_growth_needs_copies

-- Stage 381: THE BLIND-ARM LEMMA — a σ₂-cell only swaps the arms.
/-- info: 'scWord_true_swap' does not depend on any axioms -/
#guard_msgs in #print axioms scWord_true_swap

/-- info: 'scWord_blind_future' does not depend on any axioms -/
#guard_msgs in #print axioms scWord_blind_future

-- Stage 383: THE ARM CALCULUS — rotate, refill; the first persistent multi-state reader.
/-- info: 'sc_arm_rotate' does not depend on any axioms -/
#guard_msgs in #print axioms sc_arm_rotate

/-- info: 'sc_arm_refill' does not depend on any axioms -/
#guard_msgs in #print axioms sc_arm_refill

/-- info: 'sc_reader_cycle' does not depend on any axioms -/
#guard_msgs in #print axioms sc_reader_cycle

/-- info: 'sc_reader_cycles' does not depend on any axioms -/
#guard_msgs in #print axioms sc_reader_cycles

/-- info: 'sc_reader_drains' does not depend on any axioms -/
#guard_msgs in #print axioms sc_reader_drains

/-- info: 'sc_reader_down' does not depend on any axioms -/
#guard_msgs in #print axioms sc_reader_down

/-- info: 'sc_reader_cycle_k' does not depend on any axioms -/
#guard_msgs in #print axioms sc_reader_cycle_k

/-- info: 'scSpine_eta' depends on axioms: [propext] -/
#guard_msgs in #print axioms scSpine_eta

/-- info: 'sc_relaunch_law' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_relaunch_law

/-- info: 'sc_relaunch_law_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_relaunch_law_true

/-- info: 'sc_new_argument_law' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_new_argument_law

/-- info: 'sc_twin_first' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_twin_first

/-- info: 'sc_insert_layer' does not depend on any axioms -/
#guard_msgs in #print axioms sc_insert_layer

/-- info: 'sc_read_push' does not depend on any axioms -/
#guard_msgs in #print axioms sc_read_push

/-- info: 'sc_pushed_read_flips' does not depend on any axioms -/
#guard_msgs in #print axioms sc_pushed_read_flips

/-- info: 'sc_insert_cell' does not depend on any axioms -/
#guard_msgs in #print axioms sc_insert_cell

/-- info: 'sc_core_handoff' does not depend on any axioms -/
#guard_msgs in #print axioms sc_core_handoff

/-- info: 'sc_destructive_read' does not depend on any axioms -/
#guard_msgs in #print axioms sc_destructive_read

/-- info: 'sc_push_cell' does not depend on any axioms -/
#guard_msgs in #print axioms sc_push_cell

/-- info: 'sc_kill_cell' does not depend on any axioms -/
#guard_msgs in #print axioms sc_kill_cell

/-- info: 'sc_pk_cycle' does not depend on any axioms -/
#guard_msgs in #print axioms sc_pk_cycle

/-- info: 'sc_advance_law' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_advance_law

/-- info: 'scv_spine_dichotomy' depends on axioms: [propext] -/
#guard_msgs in #print axioms scv_spine_dichotomy

/-- info: 'scv_stale_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_stale_first

/-- info: 'scv_stale_first_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_stale_first_steps

/-- info: 'scv_relaunch_first_arg' depends on axioms: [propext] -/
#guard_msgs in #print axioms scv_relaunch_first_arg

/-- info: 'scv_buried_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_buried_step

/-- info: 'scv_buried_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_buried_steps

/-- info: 'scv_buried_not_relaunched' depends on axioms: [propext] -/
#guard_msgs in #print axioms scv_buried_not_relaunched

/-- info: 'scv_clean_relaunch' depends on axioms: [propext] -/
#guard_msgs in #print axioms scv_clean_relaunch

/-- info: 'scv_step_not_grown' depends on axioms: [propext] -/
#guard_msgs in #print axioms scv_step_not_grown

/-- info: 'scv_clean_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_clean_call

/-- info: 'scv_c25_of_latent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_c25_of_latent

/-- info: 'scv_phase_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_phase_run

/-- info: 'scv_latent_call' depends on axioms: [propext] -/
#guard_msgs in #print axioms scv_latent_call

/-- info: 'scv_phase_run'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_phase_run'

/-- info: 'scv_c25_of_no_latent_push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scv_c25_of_no_latent_push

/-- info: 'sc_num_rotator' does not depend on any axioms -/
#guard_msgs in #print axioms sc_num_rotator

/-- info: 'sc_num_rotate' does not depend on any axioms -/
#guard_msgs in #print axioms sc_num_rotate

/-- info: 'sc_triple_countdown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_triple_countdown

/-- info: 'sc_triple_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_triple_first

/-- info: 'sc_triple_second' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_triple_second

/-- info: 'sc_triple_third' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_triple_third

/-- info: 'sc_triple_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_triple_T

/-- info: 'sc_dance_entry' does not depend on any axioms -/
#guard_msgs in #print axioms sc_dance_entry

/-- info: 'sc_dance_AA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_dance_AA

/-- info: 'sc_dance_AZ' does not depend on any axioms -/
#guard_msgs in #print axioms sc_dance_AZ

/-- info: 'sc_dance_ZZ' does not depend on any axioms -/
#guard_msgs in #print axioms sc_dance_ZZ

/-- info: 'sc_dance_ZA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_dance_ZA

/-- info: 'sc_dance_F_stepN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_dance_F_stepN

/-- info: 'sc_dance_orbit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_dance_orbit

/-- info: 'sc_dance_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_dance_run

/-- info: 'sc_dance_run_20' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_dance_run_20

/-- info: 'sc_diag_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_diag_run

/-- info: 'sc_diag_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_diag_nf

/-- info: 'scDiagNf_normal' depends on axioms: [propext] -/
#guard_msgs in #print axioms scDiagNf_normal

/-- info: 'sc_diagonal_halts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_diagonal_halts

/-- info: 'sc_pigeonhole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_pigeonhole

/-- info: 'sc_numeral_collision' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_numeral_collision

/-- info: 'sc_wn_not_regular_of_diagonal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_wn_not_regular_of_diagonal

/-- info: 'sc_wn_not_regular_of_C27Diagonal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_wn_not_regular_of_C27Diagonal

-- Stage 406: the equality tester and unconditional non-regularity.

/-- info: 'sc_pq_entry' does not depend on any axioms -/
#guard_msgs in #print axioms sc_pq_entry

/-- info: 'sc_pq_cycle' does not depend on any axioms -/
#guard_msgs in #print axioms sc_pq_cycle

/-- info: 'sc_stepsN_succ_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_stepsN_succ_inv

/-- info: 'sc_cycle_not_sn' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_cycle_not_sn

/-- info: 'sc_not_wn_of_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_not_wn_of_cycle

/-- info: 'sc_eq_tester_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_eq_tester_run

/-- info: 'sc_eq_tester_diverges' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_eq_tester_diverges

/-- info: 'scEqNf_normal' depends on axioms: [propext] -/
#guard_msgs in #print axioms scEqNf_normal

/-- info: 'sc_eq_tester_tail' does not depend on any axioms -/
#guard_msgs in #print axioms sc_eq_tester_tail

/-- info: 'sc_eq_tester_halts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_eq_tester_halts

/-- info: 'sc_eq_tester' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_eq_tester

/-- info: 'sc_wn_not_regular' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_wn_not_regular

-- Stage 408: the triangular descent and its full halting rule.

/-- info: 'sc_tri_entry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tri_entry

/-- info: 'sc_tri_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tri_round

/-- info: 'sc_tri_rounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tri_rounds

/-- info: 'sc_tri_descent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tri_descent

/-- info: 'sc_tri_end_big' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tri_end_big

/-- info: 'sc_tri_end_two' does not depend on any axioms -/
#guard_msgs in #print axioms sc_tri_end_two

/-- info: 'sc_tri_one_rep' does not depend on any axioms -/
#guard_msgs in #print axioms sc_tri_one_rep

/-- info: 'sc_rep_not_sn' depends on axioms: [propext] -/
#guard_msgs in #print axioms sc_rep_not_sn

/-- info: 'sc_not_wn_of_rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_not_wn_of_rep

/-- info: 'sc_tri_end_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tri_end_one

/-- info: 'sc_tri_tester' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tri_tester

/-- info: 'sc_tri_column' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tri_column

/-- info: 'sc_wn_reduct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_wn_reduct

/-- info: 'scLORun_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms scLORun_sound

/-- info: 'sc_wn_of_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_wn_of_run

/-- info: 'sc_not_wn_of_run_rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_not_wn_of_run_rep

/-- info: 'sc_tri_z_halts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tri_z_halts

/-- info: 'sc_tri_exit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tri_exit

/-- info: 'sc_tri_fate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tri_fate

/-- info: 'sc_tri_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sc_tri_full

-- ## Stage 411: the pure-S verdict at the Simulation class
-- Each transfer is a `def` producing a `Decidable`; its footprint IS the computability
-- pin (no `Classical.choice` ⇒ a program). The last pin is the contrast: the oracle
-- encoder of the negative control is exactly the one the footprint flags.

/-- info: 'RS.PureS.stepsDecidable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RS.PureS.stepsDecidable

/-- info: 'Simulation.decideSourceReach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Simulation.decideSourceReach

/-- info: 'UniversalNorm.toReach' does not depend on any axioms -/
#guard_msgs in #print axioms UniversalNorm.toReach

/-- info: 'UniversalConv.toReach' does not depend on any axioms -/
#guard_msgs in #print axioms UniversalConv.toReach

/-- info: 'RS.Tag.normalizes_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RS.Tag.normalizes_iff

/-- info: 'tagHaltingDecider' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tagHaltingDecider

/-- info: 'finTagHaltingDecider' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms finTagHaltingDecider

/-- info: 'normTransfer' does not depend on any axioms -/
#guard_msgs in #print axioms normTransfer

/-- info: 'convTransfer' does not depend on any axioms -/
#guard_msgs in #print axioms convTransfer

/-- info: 'bareEncNorm_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bareEncNorm_trivial

-- ## Stage 413: the peeling lemma (permanent arguments under head-divergent operators)

/-- info: 'exists_step_of_spine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exists_step_of_spine

/-- info: 'NoHnf.not_normalizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoHnf.not_normalizes

/-- info: 'Steps.app_of_noHnf' depends on axioms: [propext] -/
#guard_msgs in #print axioms Steps.app_of_noHnf

/-- info: 'joinable_app_iff_of_noHnf' depends on axioms: [propext] -/
#guard_msgs in #print axioms joinable_app_iff_of_noHnf

/-- info: 'joinable_app_iff_of_noHnf'' depends on axioms: [propext] -/
#guard_msgs in #print axioms joinable_app_iff_of_noHnf'

-- Stage 417, Theorem B's kernel (`Universality/ItemGrowth.lean`).
/-- info: 'RootChain.operator_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RootChain.operator_bound

-- Stage 418: bounded items force bounded engines (the sequence statement).
/-- info: 'IsStream.engine_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IsStream.engine_bound

-- Stage 419: Theorem B modulo Waldmann (Theorem 14 is the explicit hypothesis `h14`).
/-- info: 'IsStream.items_unbounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IsStream.items_unbounded

-- Stage 420: engine recurrence ⟹ the stream is periodic up to convertibility (Theorem C).
/-- info: 'IsStream.periodic_of_recurrence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IsStream.periodic_of_recurrence

-- Stage 421: a recurrent descent has a non-normalizing item in every period (Theorems B + C).
/-- info: 'IsStream.recurrence_needs_divergent_item' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IsStream.recurrence_needs_divergent_item

/-- info: 'IsStream.not_literally_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IsStream.not_literally_periodic

-- Stage 424: the census certificates (Theorem C read backwards).
/-- info: 'IsStream.no_recurrence_of_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IsStream.no_recurrence_of_not_joinable

/-- info: 'IsStream.no_recurrence_of_nf_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IsStream.no_recurrence_of_nf_ne

-- Stage 426: the descent relative to an hnf oracle (`Universality/Descent.lean`).
/-- info: 'findLeast_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms findLeast_spec

/-- info: 'RootChainN.rootChain' does not depend on any axioms -/
#guard_msgs in #print axioms RootChainN.rootChain

/-- info: 'RootChainN.bottom_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms RootChainN.bottom_lt

/-- info: 'Good.hnf_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Good.hnf_shape

/-- info: 'rootIter_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rootIter_good

/-- info: 'exists_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exists_stop

/-- info: 'split_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms split_eq

/-- info: 'descendRound_round' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms descendRound_round

/-- info: 'descent_isStream' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms descent_isStream

/-- info: 'descent_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms descent_good

/-- info: 'exists_stream' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exists_stream

/-- info: 'items_unbounded_of_noHnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms items_unbounded_of_noHnf

/-- info: 'item_periodic_of_noHnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms item_periodic_of_noHnf

-- Stage 431: head normalisation — an infinite head sequence proves head divergence (`Universality/HeadNorm.lean`).
/-- info: 'headSteps_of_hnf' depends on axioms: [propext] -/
#guard_msgs in #print axioms headSteps_of_hnf
/-- info: 'NoHnf.of_headInvariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoHnf.of_headInvariant
-- Stage 431: hnf arity and head divergence are conversion invariants (`Universality/HeadNorm.lean`).
/-- info: 'hnf2_of_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms hnf2_of_joinable
/-- info: 'NoHnf.of_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoHnf.of_joinable
/-- info: 'not_joinable_of_noHnf_hnf2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms not_joinable_of_noHnf_hnf2
-- Stage 431: every sawtooth engine is head-divergent, whatever its trailing argument (`Universality/Sawtooth.lean`).
/-- info: 'sawA_noHnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sawA_noHnf
/-- info: 'sawR_noHnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sawR_noHnf
-- Stage 431: the explicit permanent stream of the sawtooth (`Universality/Sawtooth.lean`, `Universality/HeadNorm.lean`).
/-- info: 'NoHnf.of_headSteps_to' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoHnf.of_headSteps_to
/-- info: 'sawChain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sawChain
/-- info: 'sawEng_noHnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sawEng_noHnf
-- Stage 431: canonicity of items (`Universality/Sawtooth.lean`).
/-- info: 'items_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms items_canonical

/-- info: 'saw_items_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw_items_canonical
-- Stage 431: the counter reading — items of one sawtooth cycle are pairwise non-convertible (`Universality/Sawtooth.lean`).
/-- info: 'sawItem_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sawItem_not_joinable
-- Stage 431: Theorem S — the sawtooth stream is non-periodic; its engines never recur (`Universality/Sawtooth.lean`).
/-- info: 'sawtooth_nonperiodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sawtooth_nonperiodic
/-- info: 'saw_recurrence_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw_recurrence_periodic
/-- info: 'sawtooth_no_recurrence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sawtooth_no_recurrence
-- Stage 433: head divergence by a head cycle (`Universality/HeadNorm.lean`); every 2-leaf-layer sawtooth engine is head-divergent, generic in the trailing argument (`Universality/Sawtooth2.lean`).
/-- info: 'NoHnf.of_headCycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NoHnf.of_headCycle
/-- info: 'not_joinable_hnf1_hnf2' depends on axioms: [propext] -/
#guard_msgs in #print axioms not_joinable_hnf1_hnf2
/-- info: 'saw2F_noHnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2F_noHnf
/-- info: 'saw2W_noHnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2W_noHnf
-- Stage 433: the explicit stream of the 2-leaf-layer engine from any start state; an engine recurrence makes the block stream periodic (`Universality/Sawtooth2.lean`).
/-- info: 'saw2Chain' depends on axioms: [propext] -/
#guard_msgs in #print axioms saw2Chain
/-- info: 'saw2_recurrence_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2_recurrence_periodic
-- Stage 433: the reading — a tower mismatch shifts the item stream by q-2, a shifted block pairs two slots of different hnf arity; states of one cycle with different counters are not convertible (`Universality/Sawtooth2.lean`).
/-- info: 'saw2_wreading' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2_wreading
/-- info: 'saw2_same_cycle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2_same_cycle
-- Stage 433: Theorem S′ generic in y — the 2-leaf-layer engine never recurs, its block and item streams are non-periodic from every start and for every period; canonicity (`Universality/Sawtooth2.lean`).
/-- info: 'saw2_no_recurrence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2_no_recurrence
/-- info: 'saw2_blocks_nonperiodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2_blocks_nonperiodic
/-- info: 'saw2T_items_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2T_items_canonical
/-- info: 'saw2_nonperiodic_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2_nonperiodic_mul
/-- info: 'saw2_nonperiodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2_nonperiodic
-- Stage 433: Theorem S′ for the 16-leaf hold-out — its y has the round property with three items per round; the hold-out's engines never recur (`Universality/Sawtooth2.lean`).
/-- info: 'holdout_no_recurrence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms holdout_no_recurrence
/-- info: 'holdout_nonperiodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms holdout_nonperiodic
/-- info: 'holdout_nonperiodic_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms holdout_nonperiodic_mul
/-- info: 'holdout_items_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms holdout_items_canonical
-- Stage 433: Theorem S′ for the 14-leaf period-5 companion — five items per round; both 2-leaf-layer instances machine-checked (`Universality/Sawtooth2.lean`).
/-- info: 'companion_no_recurrence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms companion_no_recurrence
/-- info: 'companion_nonperiodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms companion_nonperiodic
/-- info: 'companion_nonperiodic_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms companion_nonperiodic_mul
/-- info: 'companion_items_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms companion_items_canonical
-- Stage 434: symbolic terms with holes — a symbolic head step is a head step of every instance (the substitution lemma); `subst` commutes with `sapps` and renaming (`Universality/Symbolic.lean`).
/-- info: 'sHeadStepsN_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sHeadStepsN_sound
/-- info: 'subst_sapps' depends on axioms: [propext] -/
#guard_msgs in #print axioms subst_sapps
/-- info: 'subst_srename' depends on axioms: [propext] -/
#guard_msgs in #print axioms subst_srename
-- Stage 434: the six-rule mismatch certificate checker is sound — a checked certificate refutes convertibility for every admissible valuation of the atoms; hnf arity and hnf arguments are conversion invariants (`Universality/Certificates.lean`).
/-- info: 'checkCert_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checkCert_sound
/-- info: 'not_joinable_hnf_arity' depends on axioms: [propext] -/
#guard_msgs in #print axioms not_joinable_hnf_arity
/-- info: 'joinable_hnf_args' depends on axioms: [propext] -/
#guard_msgs in #print axioms joinable_hnf_args
-- Stage 434/435: Layer2Round for 40 trailing arguments by computation — symbolic round checked by `decide`; y19 is the hold-out's `y`, y04 the companion's (`Universality/Sawtooth2Y.lean`).
/-- info: 'Layer2Round.ofSym' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Layer2Round.ofSym
/-- info: 'y19S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y19S
/-- info: 'y04S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y04S
-- Stage 434/435: every certified open sawtooth of rows 12–16 never recurs — 794 per-term instances by computation; t0259 is the hold-out, t0018 the companion (`Universality/Certificates.lean`, `Universality/Sawtooth2Terms.lean`).
/-- info: 'Saw2Term.no_recurrence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Saw2Term.no_recurrence
/-- info: 'Saw2Term.nonperiodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Saw2Term.nonperiodic
/-- info: 'Saw2Term.nonperiodic_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Saw2Term.nonperiodic_mul
/-- info: 'Saw2Term.items_canonical' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Saw2Term.items_canonical
/-- info: 'rows12_16_no_recurrence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rows12_16_no_recurrence
-- Stage 435: Layer2Slots is the base case of the W-reading (W(0, y, Z) never joins W(1, y, Z')), so q ≥ 2 suffices; for q ≥ 3 it follows from one slot pair at distance q − 2 (the shift) or from the old all-distance mismatch (`Universality/Sawtooth2.lean`).
/-- info: 'saw2_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2_shift
/-- info: 'Layer2Slots.ofShift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Layer2Slots.ofShift
/-- info: 'Layer2Slots.ofMismatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Layer2Slots.ofMismatch
-- Stage 435: the two certified routes to the base case — one shift certificate at distance q − 2, or one direct certificate on the W-base pair (wbaseLeft against the W-atom), both through the unchanged checker (`Universality/Certificates.lean`).
/-- info: 'wbaseLeft_subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wbaseLeft_subst
/-- info: 'Layer2Slots.ofShiftCert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Layer2Slots.ofShiftCert
/-- info: 'Layer2Slots.ofWCert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Layer2Slots.ofWCert
-- Stage 435: the 40 `y` and the 794 terms — y09 is the `q = 2` `y` (direct W-base certificate); every other `y` uses one shift certificate (`Universality/Sawtooth2Y.lean`, `Universality/Sawtooth2Terms.lean`).
/-- info: 'y09S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y09S
/-- info: 'allTerms_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms allTerms_length
-- Stage 436: ShiftAt y d (no engine of cycle index ≥ 1 joins another under exactly d extra items) — closed under d + q and, for 0 < d < q, under q − d; one engine slot pair at distance d gives it; ShiftAt y (q − 2) is the W-reading's base case (`Universality/Sawtooth2.lean`).
/-- info: 'shiftAt_add_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shiftAt_add_q
/-- info: 'shiftAt_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shiftAt_symm
/-- info: 'shiftAt_of_mismatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shiftAt_of_mismatch
/-- info: 'Layer2Slots.ofShiftAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Layer2Slots.ofShiftAt
-- Stage 436: the seventh rule engShift (engine-headed spines whose argument counts differ, mod q, by a proved distance d ∈ D) with D and q threaded through checkCert; checkCert_sound (pinned at Stage 434) now states D = [] for any head-divergent Z, Z'; checkCert_sound_eng for engines and any proved D; layered certificates prove ShiftAt y (q − 2) one distance at a time (`Universality/Certificates.lean`).
/-- info: 'checkCert_sound_eng' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checkCert_sound_eng
/-- info: 'checkLayers_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checkLayers_sound
/-- info: 'Layer2Slots.ofLayers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Layer2Slots.ofLayers
-- Stage 436: three trailing arguments certified by layered certificates only — yL00 by the q − d closure alone (q = 6: d = 1, 2 give D ∋ 4), yL01 and yL02 with engShift (q = 4: d = 2 uses residues in D = [1, 3]) (`Universality/Sawtooth2Layers.lean`).
/-- info: 'yL00S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yL00S
/-- info: 'yL01S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yL01S
/-- info: 'yL02S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yL02S
-- Stage 436 (Task 3b): the q = 2 layered route — checkLayersW runs the layers (growing D) and then checks the direct W-base pair under the final D (engine valuation with W-atom heights 1, decoupled from the engines' cycle indices: checkCert_sound_eng_gen); Layer2Slots.ofWLayers needs no 3 ≤ q; yL03 (q = 2) by a d = 1 layer and an engShift W-base certificate under D = [1] (`Universality/Certificates.lean`, `Universality/Sawtooth2Layers.lean`).
/-- info: 'checkLayersW_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checkLayersW_sound
/-- info: 'Layer2Slots.ofWLayers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Layer2Slots.ofWLayers
/-- info: 'yL03S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yL03S
-- Stage 437: head-cycle template certificates — checkTemplates (symbolic head steps, one-layer splits of a tower hole at the head, prefix matches with every hole bound once) is sound: every K-free instance of a checked template set has no hnf (NoHnf.of_headCycle); a match is a coherent instance; the split covers every height κ ≥ 2 by cases (`Universality/Templates.lean`).
/-- info: 'checkTemplates_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checkTemplates_sound
/-- info: 'match_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms match_sound
/-- info: 'inst_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms inst_split
-- Stage 437: template-witnessed divergence in the certificate language — eKind (n₀ symbolic entry steps, then the m-argument prefix matches the entry template of a checked set) is sound via checkTemplates_sound; the rules ehnfVsDiv and epeel are hnfVsDiv and peel with that NoHnf source; the unfold rules' kind guard is per rule (only the W-atom side); checkCert_sound keeps its statement, its proof gains the two cases (`Universality/Certificates.lean`).
/-- info: 'eKind_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eKind_sound
/-- info: 'cert_epeel_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cert_epeel_sound
/-- info: 'cert_ehnfVsDiv_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cert_ehnfVsDiv_sound
-- Stage 437: checkCert_sound's statement is unchanged; its pin is the Stage 434 one above (re-verified by every build, since its proof changed).
-- Stage 437: four trailing arguments certified only with template witnesses (q = 2, direct W-base certificates with epeel / ehnfVsDiv; 3, 4, 3, 4 witnesses), by decide; yT03 carries the 567 re-measurement's heaviest witness (|Ts| = 4, N = 46, n₀ = 105) as a decide-feasibility spot-check (`Universality/Sawtooth2Templates.lean`).
/-- info: 'yT00S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yT00S
/-- info: 'yT01S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yT01S
/-- info: 'yT02S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yT02S
/-- info: 'yT03S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yT03S
-- Stage 438: the 11 class-E trailing arguments y (offset-linked tower heights), by decide: seven (i437 109, 203, 235, 237, 266, 267, 268 = yS04–yS10) with witnesses from the share extractor mode (one shared height hole plus explicit layers; five also use one pos witness), four (i437 20, 22, 86, 92 = yS00–yS03) by the template-cap raise (80 → 120) with old pos-mode witnesses; yS00–yS03 are q = 4 (shift route; yS02 = i437 86 carries the heaviest witness, |Ts| = 3, N = 78, n₀ = 79), yS04–yS10 are q = 2 (direct W-base certificates) (`Universality/Sawtooth2Shared.lean`).
/-- info: 'yS00S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS00S
/-- info: 'yS01S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS01S
/-- info: 'yS02S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS02S
/-- info: 'yS03S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS03S
/-- info: 'yS04S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS04S
/-- info: 'yS05S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS05S
/-- info: 'yS06S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS06S
/-- info: 'yS07S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS07S
/-- info: 'yS08S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS08S
/-- info: 'yS09S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS09S
/-- info: 'yS10S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS10S
-- Stage 439: the closed W-base route — the direct pair stated without W-atoms: wbaseLeft against wbaseRight1 = W(1, y, Z') as the closed S S c y Z' (no height alternative); soundness is checkCert_sound (resp. checkCert_sound_eng_gen for the D variant) plus the substitution equation wbaseRight1_subst; checker unchanged (`Universality/Certificates.lean`).
/-- info: 'wbaseRight1_subst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wbaseRight1_subst
/-- info: 'Layer2Slots.ofWCertClosed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Layer2Slots.ofWCertClosed
/-- info: 'Layer2Slots.ofWCertClosedD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Layer2Slots.ofWCertClosedD
-- Stage 439: four closed-route trailing arguments, by decide: yC00 = i437 202 (q = 2, no template witness), yC01 = i437 204 (q = 2, one witness), yC02 = i437 35 (q = 5, three witnesses), yC03 = i437 103 (q = 5, the heaviest witness of the 41: |Ts| = 3, N = 31, n₀ = 96; 33 witness uses over 11 y tie at |Ts| × N = 93; 103 has the largest n₀ (96; next 94, i437 50 and 102)) (`Universality/Sawtooth2Closed.lean`).
/-- info: 'yC00S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yC00S
/-- info: 'yC01S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yC01S
/-- info: 'yC02S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yC02S
/-- info: 'yC03S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yC03S
-- Stage 440 (part 1): context-tower templates — checkTemplatesC (towers of a context C with the reserved hole □ = box any number of times; per-layer □ binding, no binding contains □; the split h := C[C[b]] | C[h'] with a fresh h' < box) is sound: every K-free instance of a checked context-template set has no hnf (NoHnf.of_headCycle); a match is a coherent instance; the split covers every height κ ≥ 2 by cases; subst σ (C[u]) = subst (σ[□ ↦ subst σ u]) C (`Universality/TemplatesCtx.lean`).
/-- info: 'checkTemplatesC_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checkTemplatesC_sound
/-- info: 'match_soundC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms match_soundC
/-- info: 'inst_splitC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms inst_splitC
/-- info: 'subst_plug' depends on axioms: [propext] -/
#guard_msgs in #print axioms subst_plug
-- Stage 440 (part 2): witnesses are EWitness (plain | ctx); eKind dispatches to checkTemplates or checkTemplatesC. The
-- statements of eKind_sound, cert_ehnfVsDiv_sound and cert_epeel_sound are unchanged (the witness type is now
-- EWitness, the Stage 437 witnesses entering through the coercion `.plain`); their proofs gained the ctx case
-- (`checkTemplatesC_sound` via `match_soundC`). The yX theorems (`Universality/Sawtooth2Ctx.lean`) are the y certified
-- with context-tower witnesses, kernel-checked by decide (yX03 is the fix wave's 6-template witness, row i 0 of
-- probes/stage440_rerun183.jsonl; the largest y of the 183 is not committed: its own file peaked at 8.7 GB to build).
/-- info: 'eKind_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms eKind_sound
/-- info: 'cert_ehnfVsDiv_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cert_ehnfVsDiv_sound
/-- info: 'cert_epeel_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cert_epeel_sound
/-- info: 'yX00S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yX00S
/-- info: 'yX01S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yX01S
/-- info: 'yX02S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yX02S
/-- info: 'yX03S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yX03S
-- Stage 441 (part 1): engine unfolding — checkCertE reads the atoms through a growing table of kinds (AKind: an engine
-- saw2F j b y with b ≥ 1, or a W-term saw2W m y Z_e over an engine atom e, m ≥ 1 when pos); engine atoms unfold by the
-- round (unfoldEL/unfoldER: saw2F_round_any, fresh engine and W(b₁ ≥ 1) atoms appended at tab.length, tab.length + 1),
-- W-atoms by saw2W_succ / saw2W_zero (wAltsE: every alternative refuted, the fresh atom appended); sound for EVERY
-- valuation admissible for the table (Adm), the table and valuation quantified inside the induction on the
-- certificate size, the invariant "every hole below tab.length" making the fresh atoms invisible to both sides;
-- Layer2Slots.ofCertE(D) at the table [.eng, .eng] (the engine valuation σc y 1 1 Z Z'). checkCert refuses the two
-- new constructors; its existing cases and checkCert_sound* are unchanged (`Universality/Certificates.lean`).
/-- info: 'checkCertE_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms checkCertE_sound
/-- info: 'Layer2Slots.ofCertE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Layer2Slots.ofCertE
/-- info: 'Layer2Slots.ofCertED' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Layer2Slots.ofCertED
-- Stage 441 (part 2): the 15 trailing arguments no Stage 434-440 route certifies, by decide via Layer2Slots.ofCertE (checkCertE under [.eng, .eng], fuel fuelE; every certificate witness-free): yU00 .. yU14 = i437 71, 72, 73, 74, 80, 81, 82, 83, 107, 108 (q = 3, depth 10), 140, 161, 293 (q = 2, depth 4), 341, 432 (q = 2, depth 3) (`Universality/Sawtooth2Unfold.lean`).
/-- info: 'yU00S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU00S
/-- info: 'yU01S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU01S
/-- info: 'yU02S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU02S
/-- info: 'yU03S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU03S
/-- info: 'yU04S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU04S
/-- info: 'yU05S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU05S
/-- info: 'yU06S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU06S
/-- info: 'yU07S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU07S
/-- info: 'yU08S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU08S
/-- info: 'yU09S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU09S
/-- info: 'yU10S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU10S
/-- info: 'yU11S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU11S
/-- info: 'yU12S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU12S
/-- info: 'yU13S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU13S
/-- info: 'yU14S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU14S
-- Stage 442: the twin pair P1 (twin₁ = S (S (S S) S) (S S S), twin₂ = S (S S (S S S)) (S (S S S) S)): both reduce, once
-- applied to any a, to twinN a = a W (a W (S a W)), W = a (S a) (S a (S a)) (explicit Steps chains, generic in a); the bare
-- twins are distinct normal forms, hence not convertible; in every context whose holes are all applied the two fillings
-- are convertible (branch (a) of C32) (`Universality/Twins.lean`).
/-- info: 'twin_app_joinable' does not depend on any axioms -/
#guard_msgs in #print axioms twin_app_joinable
/-- info: 'twin_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms twin_ne
/-- info: 'twin_fill_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms twin_fill_joinable
-- Stage 443: twin separation in the 2-leaf sawtooth — F(j, b, twin₁) and F(j, b, twin₂) are never convertible, for all
-- j, b, although the twins join under every application: the reset (j = 0), one round, the W-countdown (induction on m,
-- a slot-2 peel per W-round), the W-base slot-0 peel, and the exposure (eKind template witnesses, 54 / 34 head steps to
-- divergent engines under 22 / 13 items; the aligned items at index 7 normalise to the distinct normal forms
-- S (S S twinᵢ) (S (S S twinᵢ))) (`Universality/TwinSep.lean`).
/-- info: 'expose_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms expose_not_joinable
/-- info: 'saw2W_twin_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2W_twin_sep
/-- info: 'saw2F_twin_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2F_twin_sep
-- Stage 444: the level-1 exposure lemma (C32-L1) — marked terms over Twins.Ctx (holes = residuals of a K-free y),
-- the marked head step with unmarking (exact mirror of HeadStep, lifted to reductions), UA (an unapplied residual) is
-- absorbing; the marked hnf_shape (a non-literal approach to a root redex puts p's residual into q = g p); Lemma R (the
-- bottom of a marked round is a right-spine subterm of its last bottom, so a carrying bottom reaches the item); the
-- measure fnSize of the operator strictly drops per round otherwise; hence along every permanent stream of fill C y the
-- marked run is absorbed or some permanent item carries an unapplied residual — modulo HnfOracle and TopTerm only
-- through exists_stream (`Universality/Exposure.lean`).
/-- info: 'exposure_level1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exposure_level1
/-- info: 'exposure_twin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exposure_twin
/-- info: 'IsStream.exposure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms IsStream.exposure
/-- info: 'UA_absorbing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms UA_absorbing
/-- info: 'MRootChain.rsub' depends on axioms: [propext] -/
#guard_msgs in #print axioms MRootChain.rsub
/-- info: 'UA_rsub' depends on axioms: [propext] -/
#guard_msgs in #print axioms UA_rsub
/-- info: 'MHeadSteps.hnf_shape' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MHeadSteps.hnf_shape
/-- info: 'MRootChain.outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MRootChain.outcome
-- Stage 445: latent residuals are certified — marked any-position S steps (CStep; holes are never inspected, so
-- CSteps.fill holds for every filling, no K-freeness), Certified (reduces to an applied-hole context) joins the twins;
-- Latent (every hole applied, or the 1st/2nd argument of an S-spine with ≥ 3 arguments) implies Certified, by
-- structural recursion on the spine, innermost first: certify the arguments, then fire the head redex once
-- (`Universality/Latent.lean`).
/-- info: 'CSteps.fill' does not depend on any axioms -/
#guard_msgs in #print axioms CSteps.fill
/-- info: 'twin_certified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms twin_certified_joinable
/-- info: 'latent_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms latent_certified
/-- info: 'twin_latent_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms twin_latent_joinable
-- Stage 446: tree-automaton certificates for non-joinability — an automaton over {S, app} (K in no state) whose
-- accepted sets are closed under S-contraction at any position (closedS: every S-configuration has a contractum run,
-- by inverting Acc on S x y z) with an explicit, closure-checked common-term pair set reach separates two terms whose
-- states are not a reach pair; the V12 certificate autK4 (83 states, 372 transitions, 99 reach pairs, generated by
-- probes/stage446_autgen.py) is checked by kernel evaluation, so C₀[twin₁] and C₀[twin₂] with
-- C₀ = S S S (S (S (S □))) (S (S S)) have no common reduct (`Universality/TreeAut.lean`).
/-- info: 'TreeAut.Acc.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TreeAut.Acc.step
/-- info: 'TreeAut.Acc.pair_mem_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TreeAut.Acc.pair_mem_reach
/-- info: 'TreeAut.not_joinable_of_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TreeAut.not_joinable_of_cert
/-- info: 'TreeAut.autK4_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms TreeAut.autK4_check
/-- info: 'twin_ctx_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms twin_ctx_not_joinable
-- Stage 446: InfAgree — finite-depth INF agreement (Joinable base, both-sided NoHnf split); closure under reduction,
-- monotone in depth. The soundness link to INF equality is paper-level only.
/-- info: 'InfAgree.of_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms InfAgree.of_joinable
/-- info: 'InfAgree.back' depends on axioms: [propext] -/
#guard_msgs in #print axioms InfAgree.back
/-- info: 'InfAgree.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms InfAgree.mono
/-- info: 'InfAgree.split' depends on axioms: [propext] -/
#guard_msgs in #print axioms InfAgree.split
-- Stage 446: TwinInf — the W13 grammar of marked twin contexts, the block chains, the root chain.
/-- info: 'TwinInf.root_chain' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInf.root_chain
/-- info: 'TwinInf.tf_chain' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInf.tf_chain
-- Stage 446: the Q-spine head cycle (NoHnf of every split head) and the W13 peel of a Good context.
/-- info: 'TwinInf.inv_next' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInf.inv_next
/-- info: 'TwinInf.noHnf_of_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInf.noHnf_of_inv
/-- info: 'TwinInf.noHnf_gq_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInf.noHnf_gq_app
/-- info: 'TwinInf.noHnf_q0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInf.noHnf_q0
/-- info: 'TwinInf.noHnf_yf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInf.noHnf_yf
/-- info: 'TwinInf.good_peel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInf.good_peel
/-- info: 'TwinInf.root_good' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInf.root_good
/-- info: 'TwinInf.good_infAgree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInf.good_infAgree
-- Stage 446: THE C30 COUNTEREXAMPLE (kernel part): C₀[twin₁], C₀[twin₂] are not joinable, yet agree at every finite
-- INF depth. INF equality itself is the paper-level link (InfAgree module docstring).
/-- info: 'twin_ctx_infAgree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms twin_ctx_infAgree
/-- info: 'c30_counterexample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms c30_counterexample
/-- info: 'twin_ctx_not_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms twin_ctx_not_certified
/-- info: 'twin_ctx_noHnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms twin_ctx_noHnf
-- Stage 448: C34 REFUTED — the convertibility class of F(0,0) is not a regular tree language (N16 Theorem R).
/-- info: 'SClass.U2' does not depend on any axioms -/
#guard_msgs in #print axioms SClass.U2
/-- info: 'SClass.noHnf_cSF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SClass.noHnf_cSF
/-- info: 'SClass.members' does not depend on any axioms -/
#guard_msgs in #print axioms SClass.members
/-- info: 'SClass.bump_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SClass.bump_not_joinable
/-- info: 'SClass.bump_wrap_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SClass.bump_wrap_not_joinable
/-- info: 'SClass.c34_refuted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SClass.c34_refuted
-- Stage 452: a native-NF engine pair, F 0 0 S S ≁ F 0 0 S (S S) (peel the head-divergent operator, distinct NFs).
/-- info: 'SClass.F00_SS_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SClass.F00_SS_not_joinable
-- Stage 453: the finite-index obstruction (R20) — one checked TreeAut separates a pairwise-separated list of at most
-- 2 ^ |targets| terms (signatures are Prop lists; constructive pigeonhole, no Classical).
/-- info: 'TreeAut.not_sep_of_sig_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TreeAut.not_sep_of_sig_eq
/-- info: 'TreeAut.finite_index' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TreeAut.finite_index
-- Stage 463: the Phase Theorem — on an engine stream (Layer2Round, Layer2Slots, ShiftAll), convertible spines
-- E(s_n)·as ~ E(s_n')·as' have equal phase |as| + q n' = |as'| + q n; its mod-M shadow; conversion = phase + item-wise
-- convertibility after running the earlier engine forward; the hold-out instance (`Universality/Phase.lean`).
/-- info: 'saw2_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2_phase
/-- info: 'saw2_phase_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2_phase_mod
/-- info: 'saw2_conv_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2_conv_iff
/-- info: 'holdout_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms holdout_phase
/-- info: 'shiftAll_of_mismatch' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shiftAll_of_mismatch
/-- info: 'shiftAll_of_q3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms shiftAll_of_q3
/-- info: 'saw2_not_joinable_of_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2_not_joinable_of_phase
-- BEGIN generated by probes/stage464_shiftall_gen.py (do not edit by hand)
-- Stage 464: ShiftAll for every kernel y and the Phase Theorem instantiated per y (`Universality/PhaseAll.lean`,
-- generated from Python-twin slot certificates); `layerE_sound` is the `checkCertE` analogue of `layer_sound`.
/-- info: 'adm_slot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms adm_slot
/-- info: 'layerE_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms layerE_sound
/-- info: 'compY_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms compY_phase
/-- info: 'holdY_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms holdY_phase
/-- info: 'y00_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y00_phase
/-- info: 'y01_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y01_phase
/-- info: 'y02_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y02_phase
/-- info: 'y03_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y03_phase
/-- info: 'y04_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y04_phase
/-- info: 'y05_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y05_phase
/-- info: 'y06_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y06_phase
/-- info: 'y07_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y07_phase
/-- info: 'y08_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y08_phase
/-- info: 'y09_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y09_phase
/-- info: 'y10_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y10_phase
/-- info: 'y11_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y11_phase
/-- info: 'y12_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y12_phase
/-- info: 'y13_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y13_phase
/-- info: 'y14_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y14_phase
/-- info: 'y15_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y15_phase
/-- info: 'y16_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y16_phase
/-- info: 'y17_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y17_phase
/-- info: 'y18_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y18_phase
/-- info: 'y19_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y19_phase
/-- info: 'y20_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y20_phase
/-- info: 'y21_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y21_phase
/-- info: 'y22_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y22_phase
/-- info: 'y23_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y23_phase
/-- info: 'y24_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y24_phase
/-- info: 'y25_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y25_phase
/-- info: 'y26_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y26_phase
/-- info: 'y27_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y27_phase
/-- info: 'y28_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y28_phase
/-- info: 'y29_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y29_phase
/-- info: 'y30_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y30_phase
/-- info: 'y31_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y31_phase
/-- info: 'y32_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y32_phase
/-- info: 'y33_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y33_phase
/-- info: 'y34_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y34_phase
/-- info: 'y35_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y35_phase
/-- info: 'y36_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y36_phase
/-- info: 'y37_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y37_phase
/-- info: 'y38_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y38_phase
/-- info: 'y39_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms y39_phase
/-- info: 'yC00_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yC00_phase
/-- info: 'yC01_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yC01_phase
/-- info: 'yC02_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yC02_phase
/-- info: 'yC03_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yC03_phase
/-- info: 'yL00_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yL00_phase
/-- info: 'yL01_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yL01_phase
/-- info: 'yL02_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yL02_phase
/-- info: 'yL03_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yL03_phase
/-- info: 'yS00_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS00_phase
/-- info: 'yS01_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS01_phase
/-- info: 'yS02_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS02_phase
/-- info: 'yS03_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS03_phase
/-- info: 'yS04_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS04_phase
/-- info: 'yS05_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS05_phase
/-- info: 'yS06_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS06_phase
/-- info: 'yS07_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS07_phase
/-- info: 'yS08_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS08_phase
/-- info: 'yS09_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS09_phase
/-- info: 'yS10_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yS10_phase
/-- info: 'yT00_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yT00_phase
/-- info: 'yT01_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yT01_phase
/-- info: 'yT02_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yT02_phase
/-- info: 'yT03_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yT03_phase
/-- info: 'yU00_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU00_phase
/-- info: 'yU01_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU01_phase
/-- info: 'yU02_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU02_phase
/-- info: 'yU03_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU03_phase
/-- info: 'yU04_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU04_phase
/-- info: 'yU05_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU05_phase
/-- info: 'yU06_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU06_phase
/-- info: 'yU07_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU07_phase
/-- info: 'yU08_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU08_phase
/-- info: 'yU09_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU09_phase
/-- info: 'yU10_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU10_phase
/-- info: 'yU11_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU11_phase
/-- info: 'yU12_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU12_phase
/-- info: 'yU13_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU13_phase
/-- info: 'yU14_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yU14_phase
/-- info: 'yX00_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yX00_phase
/-- info: 'yX01_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yX01_phase
/-- info: 'yX02_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yX02_phase
/-- info: 'yX03_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yX03_phase
-- END generated by probes/stage464_shiftall_gen.py

-- Stage 465: ONE tree automaton separates a whole infinite family — `autX03` (the yX03 uniform phase automaton,
-- 282 states, 903 transitions, 508 reach pairs, generated by probes/stage465_autgen.py) is kernel-checked, and every
-- engine pair (sₙ, sₙ₊ₚ) of yX03 from (1, 1) with 4 ∤ p runs to distinct phase atoms outside reach
-- (`Universality/UniformSep.lean`): the first uniform regular-separability theorem (evidence for C33′).
/-- info: 'TreeAut.autX03_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TreeAut.autX03_check
/-- info: 'yX03_uniform_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yX03_uniform_sep
/-- info: 'yX03_regular_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms yX03_regular_sep

-- Stage 466: the abstract Phase Theorems for engine streams (`Universality/EngineStream.lean`): (A) distinct +
-- alignable engines give the phase law and the conversion characterisation, with `saw2_phase` an instance; (B) an
-- item word aperiodic under a joinability invariant gives the phase law AND distinctness; the kind `Hnf2Kind`
-- ("reduces to some S a b") and the marker lemma (one kind value at a fixed block offset, nowhere else, block
-- lengths frequently unbounded ⇒ aperiodic).
/-- info: 'EngineStream.phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EngineStream.phase
/-- info: 'EngineStream.conv_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EngineStream.conv_iff
/-- info: 'saw2_phase_via_stream' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms saw2_phase_via_stream
/-- info: 'ItemStream.phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemStream.phase
/-- info: 'ItemStream.phase_of_join' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemStream.phase_of_join
/-- info: 'ItemStream.distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemStream.distinct
/-- info: 'hnf2Kind_invariant' depends on axioms: [propext] -/
#guard_msgs in #print axioms hnf2Kind_invariant
/-- info: 'ItemStream.aperiodic_of_marker' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemStream.aperiodic_of_marker
/-- info: 'ItemStream.phase_of_hnf2Marker' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemStream.phase_of_hnf2Marker
/-- info: 'ItemStream.distinct_of_hnf2Marker' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemStream.distinct_of_hnf2Marker
/-- info: 'EngineStream.phase_of_hnf2Marker' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EngineStream.phase_of_hnf2Marker
/-- info: 'EngineStream.distinct_of_hnf2Marker' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms EngineStream.distinct_of_hnf2Marker
-- Stage 466: the first phase theorem beyond Layer2 — the tower stream of `S (S (S (S S))) (S S) S (S S)`
-- (`Universality/TowerStream.lean`): engines `X (T h)`, X = S (S (S S S)) (S S), round `E h ⟶h* E (h+1) · block h`
-- generic in h (3h + 2 items, marker `S (T (h+1)) Q` at index 0, all other items reach an engine), hence the
-- phase law with growing rounds (2|as| + 3k'² + 7k' = 2|as'| + 3k² + 7k) and non-recurrence.
/-- info: 'twE_round' depends on axioms: [propext] -/
#guard_msgs in #print axioms twE_round
/-- info: 'twE_noHnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms twE_noHnf
/-- info: 'twTerm_to_engine' does not depend on any axioms -/
#guard_msgs in #print axioms twTerm_to_engine
/-- info: 'towerStream_marker' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms towerStream_marker
/-- info: 'towerStream_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms towerStream_phase
/-- info: 'towerStream_phase'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms towerStream_phase'
/-- info: 'towerStream_distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms towerStream_distinct
/-- info: 'twE_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms twE_not_joinable
-- Stage 467: cross-stream tail equivalence — convertible engine spines of two item streams have joinable items under
-- the phase-difference shift; κ-words tail-equal; counted from the outermost argument the shift is 0 (`Universality/CrossStream.lean`).
/-- info: 'CrossStream.cross_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CrossStream.cross_pair
/-- info: 'CrossStream.cross_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CrossStream.cross_tail
/-- info: 'CrossStream.kind_tailEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CrossStream.kind_tailEq
/-- info: 'CrossStream.not_joinable_of_no_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CrossStream.not_joinable_of_no_shift
/-- info: 'CrossStream.terms_tailEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CrossStream.terms_tailEq
/-- info: 'CrossStream.outer_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CrossStream.outer_pair
-- Stage 468: the BEKW 2017 Fig. 14 head-normalisation automaton (35 states, state 34 = ∞) as kernel facts
-- (`Universality/HnfAut.lean`, table generated by `probes/stage468_hnfaut.py`): the table is a model of the S rule, so
-- the state is a conversion invariant of K-free terms; state ∞ ⇒ NoHnf; all 4,092 R31 head-divergent terms ≤ 11
-- leaves are certified (`Universality/HnfAut4092.lean`). The converse (BEKW Question 10) is a conjecture.
/-- info: 'HnfAut.modelCheck_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms HnfAut.modelCheck_ok
/-- info: 'HnfAut.st_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HnfAut.st_steps
/-- info: 'HnfAut.st_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HnfAut.st_conv
/-- info: 'HnfAut.not_joinable_of_st_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HnfAut.not_joinable_of_st_ne
/-- info: 'HnfAut.noHnf_of_st' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HnfAut.noHnf_of_st
/-- info: 'HnfAut.U4092_noHnf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HnfAut.U4092_noHnf

-- Stage 469: the exact separation schema (`Universality/HnfSep.lean`): `outer_pair` + the BEKW state (state 34 ⇒
-- NoHnf; the state is a conversion invariant) — two K-free terms reducing to spines with prefixes in state 34 whose
-- i-th outside items are separated (state, arity, normal form, or one level down) are not joinable; no window.
/-- info: 'HnfSep.not_joinable_of_outer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HnfSep.not_joinable_of_outer
/-- info: 'HnfSep.not_joinable_of_outer_st' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HnfSep.not_joinable_of_outer_st
/-- info: 'HnfSep.not_joinable_of_outer_st34' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HnfSep.not_joinable_of_outer_st34
/-- info: 'HnfSep.not_joinable_of_outer_st₂' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HnfSep.not_joinable_of_outer_st₂
/-- info: 'HnfSep.not_joinable_hnf_args' depends on axioms: [propext] -/
#guard_msgs in #print axioms HnfSep.not_joinable_hnf_args
/-- info: 'HnfSep.not_joinable_hnf_args_st' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HnfSep.not_joinable_hnf_args_st
/-- info: 'HnfSep.not_joinable_of_outer_hnf_args' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HnfSep.not_joinable_of_outer_hnf_args
/-- info: 'HnfSep.not_joinable_of_outer_arity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HnfSep.not_joinable_of_outer_arity
/-- info: 'HnfSep.not_joinable_of_outer_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HnfSep.not_joinable_of_outer_nf
/-- info: 'HnfSep.inst_115_2628' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms HnfSep.inst_115_2628
-- Stage 469: one kernel-checked instance per separation reason of the ≤ 11-leaf census (`Universality/HnfSepInstances.lean`).
/-- info: 'hnfsep_inst_1004_2605' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hnfsep_inst_1004_2605
/-- info: 'hnfsep_inst_2521_2980' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hnfsep_inst_2521_2980
/-- info: 'hnfsep_inst_1679_3101' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hnfsep_inst_1679_3101
/-- info: 'hnfsep_inst_903_2510' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hnfsep_inst_903_2510
/-- info: 'hnfsep_inst_98_832' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hnfsep_inst_98_832
/-- info: 'hnfsep_inst_207_1087' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hnfsep_inst_207_1087
/-- info: 'hnfsep_inst_1376_1749' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hnfsep_inst_1376_1749
/-- info: 'hnfsep_inst_deep_1673_1674' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hnfsep_inst_deep_1673_1674

-- Stage 473: the C30 tower family `S S S (S^k twin_i) (S (S S))` is not joinable for every k ≥ 2 by ONE kernel-checked
-- automaton (`autF`, 30 states; tower run sets a fixed point from k = 3, induction on k) (`Universality/TowerFamily.lean`).
/-- info: 'TowerFamily.autF_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms TowerFamily.autF_check
/-- info: 'TowerFamily.autF2_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms TowerFamily.autF2_check
/-- info: 'TowerFamily.autF4_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms TowerFamily.autF4_check
/-- info: 'TowerFamily.tow_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TowerFamily.tow_fix
/-- info: 'TowerFamily.fam_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TowerFamily.fam_fix
/-- info: 'TowerFamily.c30_family_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TowerFamily.c30_family_not_joinable
/-- info: 'TowerFamily.c30_counterexample_family' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TowerFamily.c30_counterexample_family
/-- info: 'TowerFamily.family_not_joinable_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TowerFamily.family_not_joinable_of
/-- info: 'TowerFamily.c30_familyP2_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TowerFamily.c30_familyP2_not_joinable
/-- info: 'TowerFamily.c30_familyP4_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TowerFamily.c30_familyP4_not_joinable

-- Stage 476: finite S-algebras given by data (`SAlg`: n, s, d) with a chunkable Boolean `check`; a checked algebra is a
-- conversion invariant of K-free terms (`Universality/SAlg.lean`). Regression: the BEKW table is an instance.
/-- info: 'SAlg.check_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms SAlg.check_of
/-- info: 'SAlg.checkRows_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SAlg.checkRows_trans
/-- info: 'SAlg.model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SAlg.model
/-- info: 'SAlg.val_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SAlg.val_steps
/-- info: 'SAlg.val_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SAlg.val_conv
/-- info: 'SAlg.not_joinable_of_val_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SAlg.not_joinable_of_val_ne
/-- info: 'SAlg.bekw_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SAlg.bekw_check
/-- info: 'SAlg.bekw_val' depends on axioms: [propext] -/
#guard_msgs in #print axioms SAlg.bekw_val

-- Stage 481: item lifting (R41) in the kernel — the primitive lift `ext` keeps closedS / reachClosed and separates its
-- fresh states; item levels along any path keep `Good`; BEKW is a `Good` base; the two R40 survivors are not joinable,
-- by Stage 480's own 43- / 45-state certificates and again through the generic lemma (`Universality/ItemLift.lean`).
/-- info: 'ItemLift.ext_closedS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemLift.ext_closedS
/-- info: 'ItemLift.ext_reachClosed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemLift.ext_reachClosed
/-- info: 'ItemLift.ext_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemLift.ext_sep
/-- info: 'ItemLift.ext_hnf2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemLift.ext_hnf2
/-- info: 'ItemLift.Good.liftIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemLift.Good.liftIn
/-- info: 'ItemLift.not_joinable_of_liftIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemLift.not_joinable_of_liftIn
/-- info: 'ItemLift.bekw_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemLift.bekw_good
/-- info: 'ItemLift.not_joinable_of_bekw_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemLift.not_joinable_of_bekw_lift
/-- info: 'ItemLift.aut1_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemLift.aut1_check
/-- info: 'ItemLift.aut2_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemLift.aut2_check
/-- info: 'ItemLift.survivor₁_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemLift.survivor₁_not_joinable
/-- info: 'ItemLift.survivor₂_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemLift.survivor₂_not_joinable
/-- info: 'ItemLift.survivor₁_not_joinable_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemLift.survivor₁_not_joinable_lift
/-- info: 'ItemLift.survivor₂_not_joinable_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ItemLift.survivor₂_not_joinable_lift

-- Stage 485: the (P Q)ⁿ family (R43 §3 / R44 §1.2, signature separation at nesting 2n + 1) is not joinable for
-- every n (and across depths n, m), by ONE 22-state automaton (`autPQ`) and a layer invariant proved by induction on n
-- (`Universality/PQFamily.lean`).
/-- info: 'PQFamily.autPQ_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms PQFamily.autPQ_check
/-- info: 'PQFamily.layerClosed_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PQFamily.layerClosed_sound
/-- info: 'PQFamily.sideSep_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PQFamily.sideSep_sound
/-- info: 'PQFamily.acc_pq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PQFamily.acc_pq
/-- info: 'PQFamily.not_joinable_of_layers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PQFamily.not_joinable_of_layers
/-- info: 'PQFamily.pq_not_joinable_of_acc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PQFamily.pq_not_joinable_of_acc
/-- info: 'PQFamily.pq_family_not_joinable₂' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PQFamily.pq_family_not_joinable₂
/-- info: 'PQFamily.pq_family_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PQFamily.pq_family_not_joinable
/-- info: 'PQFamily.pq_family_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PQFamily.pq_family_not_conv
-- Stage 485 review: the acceptance leaves, and R43's 16 / 17-leaf nesting-7 pair (t, u) via its reductions to the n = 3
-- member (`PQFamily.tu_not_joinable`).
/-- info: 'PQFamily.pq_acc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PQFamily.pq_acc
/-- info: 'PQFamily.R_acc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PQFamily.R_acc
/-- info: 'PQFamily.R'_acc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PQFamily.R'_acc
/-- info: 'PQFamily.t_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PQFamily.t_steps
/-- info: 'PQFamily.u_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PQFamily.u_steps
/-- info: 'PQFamily.tu_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms PQFamily.tu_not_joinable
/-- info: 'PQFamily.autPQ_sideSep' does not depend on any axioms -/
#guard_msgs in #print axioms PQFamily.autPQ_sideSep

-- Stage 487: uniform separation of the C₀ census frontier (R43 §1) — pair family expressions with an exact run-set
-- abstraction (`C0Family.mem_coll`); four families G / P / T / H, one automaton each, covering 36 of the 50 census
-- frontier pairs, the C30 pair and TowerFamily's slice (`Universality/C0Family.lean`).
/-- info: 'C0Family.mem_coll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.mem_coll
/-- info: 'C0Family.not_joinable_of_pexp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.not_joinable_of_pexp
/-- info: 'C0Family.not_joinable_of_pexpR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.not_joinable_of_pexpR
/-- info: 'C0Family.not_joinable_of_certR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.not_joinable_of_certR
/-- info: 'C0Family.pair_mem_rr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.pair_mem_rr
/-- info: 'C0Family.memB_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.memB_sound
/-- info: 'C0Family.autG_reachClosedR' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.autG_reachClosedR
/-- info: 'C0Family.famG_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.famG_ok
/-- info: 'C0Family.famG_sep' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.famG_sep
/-- info: 'C0Family.famG_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.famG_not_joinable
/-- info: 'C0Family.famG_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.famG_not_conv
/-- info: 'C0Family.tower_family_via_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.tower_family_via_G
/-- info: 'C0Family.c30_via_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.c30_via_G
/-- info: 'C0Family.censusG_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.censusG_not_joinable
/-- info: 'C0Family.autP_reachClosedR' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.autP_reachClosedR
/-- info: 'C0Family.famP_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.famP_not_joinable
/-- info: 'C0Family.censusP_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.censusP_not_joinable
/-- info: 'C0Family.autT_reachClosedR' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.autT_reachClosedR
/-- info: 'C0Family.famT_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.famT_not_joinable
/-- info: 'C0Family.censusT_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.censusT_not_joinable
/-- info: 'C0Family.autH_reachClosedR' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.autH_reachClosedR
/-- info: 'C0Family.famH_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.famH_not_joinable
/-- info: 'C0Family.censusH_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.censusH_not_joinable
-- Stage 487 review: the remaining Boolean checks of families P / T / H (and G's closedS / parameter check), and the
-- non-convertibility corollaries of P / T / H.
/-- info: 'C0Family.autP_closedS' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.autP_closedS
/-- info: 'C0Family.famP_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.famP_ok
/-- info: 'C0Family.famP_sep' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.famP_sep
/-- info: 'C0Family.censusP_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.censusP_mem
/-- info: 'C0Family.famP_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.famP_not_conv
/-- info: 'C0Family.autT_closedS' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.autT_closedS
/-- info: 'C0Family.famT_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.famT_ok
/-- info: 'C0Family.famT_sep' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.famT_sep
/-- info: 'C0Family.censusT_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.censusT_mem
/-- info: 'C0Family.famT_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.famT_not_conv
/-- info: 'C0Family.autH_closedS' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.autH_closedS
/-- info: 'C0Family.famH_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.famH_ok
/-- info: 'C0Family.famH_sep' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.famH_sep
/-- info: 'C0Family.censusH_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.censusH_mem
/-- info: 'C0Family.famH_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family.famH_not_conv
/-- info: 'C0Family.autG_closedS' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family.autG_closedS
/-- info: 'C0Family.censusG_params' does not depend on any axioms -/
#guard_msgs in #print axioms C0Family.censusG_params

-- Stage 488: stars over SETS of layer words (`C0Family2.WExp`, `wmem_coll`, `not_joinable_of_wexpR`); three more
-- uniform C₀ families O / D / W (`Universality/C0Family2.lean`); the NP (new-prefix) lift as a semantic lemma
-- (`NPLift.np_lift`, rigid prefixes, `rigid_of_acc`), the NP family uniform in the tower, and all 50 R43 census
-- frontier pairs not joinable (`NPLift.census50_not_joinable`) (`Universality/NPLift.lean`).
/-- info: 'C0Family2.peelW_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.peelW_sound
/-- info: 'C0Family2.memW_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.memW_sound
/-- info: 'C0Family2.repP_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.repP_word
/-- info: 'C0Family2.wmem_coll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.wmem_coll
/-- info: 'C0Family2.not_joinable_of_wexpR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.not_joinable_of_wexpR
/-- info: 'C0Family2.wmem_wrapW' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.wmem_wrapW
/-- info: 'C0Family2.autO_closedS' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.autO_closedS
/-- info: 'C0Family2.autO_reachClosedR' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.autO_reachClosedR
/-- info: 'C0Family2.famO_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.famO_ok
/-- info: 'C0Family2.famO_sep' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.famO_sep
/-- info: 'C0Family2.censusO_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.censusO_mem
/-- info: 'C0Family2.famO_mem_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.famO_mem_not_joinable
/-- info: 'C0Family2.famO_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.famO_not_joinable
/-- info: 'C0Family2.famO_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.famO_not_conv
/-- info: 'C0Family2.censusO_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.censusO_not_joinable
/-- info: 'C0Family2.autD_closedS' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.autD_closedS
/-- info: 'C0Family2.autD_reachClosedR' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.autD_reachClosedR
/-- info: 'C0Family2.famD_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.famD_ok
/-- info: 'C0Family2.famD_sep' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.famD_sep
/-- info: 'C0Family2.censusD_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.censusD_mem
/-- info: 'C0Family2.famD_mem_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.famD_mem_not_joinable
/-- info: 'C0Family2.famD_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.famD_not_joinable
/-- info: 'C0Family2.famD_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.famD_not_conv
/-- info: 'C0Family2.censusD_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.censusD_not_joinable
/-- info: 'C0Family2.autW_closedS' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.autW_closedS
/-- info: 'C0Family2.autW_reachClosedR' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.autW_reachClosedR
/-- info: 'C0Family2.famW_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.famW_ok
/-- info: 'C0Family2.famW_sep' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.famW_sep
/-- info: 'C0Family2.censusW_mem' depends on axioms: [propext] -/
#guard_msgs in #print axioms C0Family2.censusW_mem
/-- info: 'C0Family2.famW_mem_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.famW_mem_not_joinable
/-- info: 'C0Family2.famW_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.famW_not_joinable
/-- info: 'C0Family2.famW_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.famW_not_conv
/-- info: 'C0Family2.censusW_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C0Family2.censusW_not_joinable
/-- info: 'NPLift.Steps.apps_of_rigid' does not depend on any axioms -/
#guard_msgs in #print axioms NPLift.Steps.apps_of_rigid
/-- info: 'NPLift.Step.app_of_rigid' does not depend on any axioms -/
#guard_msgs in #print axioms NPLift.Step.app_of_rigid
/-- info: 'NPLift.Rigid.app' does not depend on any axioms -/
#guard_msgs in #print axioms NPLift.Rigid.app
/-- info: 'NPLift.apps_inj' does not depend on any axioms -/
#guard_msgs in #print axioms NPLift.apps_inj
/-- info: 'NPLift.np_lift' depends on axioms: [propext] -/
#guard_msgs in #print axioms NPLift.np_lift
/-- info: 'NPLift.Rigid.of_noHnf' depends on axioms: [propext] -/
#guard_msgs in #print axioms NPLift.Rigid.of_noHnf
/-- info: 'NPLift.rigid_of_acc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NPLift.rigid_of_acc
/-- info: 'NPLift.np_of_pexpR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NPLift.np_of_pexpR
/-- info: 'NPLift.np_apps_of_pexpR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NPLift.np_apps_of_pexpR
/-- info: 'NPLift.autNP_closedS' depends on axioms: [propext] -/
#guard_msgs in #print axioms NPLift.autNP_closedS
/-- info: 'NPLift.autNP_reachClosedR' depends on axioms: [propext] -/
#guard_msgs in #print axioms NPLift.autNP_reachClosedR
/-- info: 'NPLift.npE_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms NPLift.npE_ok
/-- info: 'NPLift.npE_sepNP' depends on axioms: [propext] -/
#guard_msgs in #print axioms NPLift.npE_sepNP
/-- info: 'NPLift.npFam_apps_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NPLift.npFam_apps_not_joinable
/-- info: 'NPLift.npA_replay' depends on axioms: [propext] -/
#guard_msgs in #print axioms NPLift.npA_replay
/-- info: 'NPLift.npA_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NPLift.npA_not_joinable
/-- info: 'NPLift.npB_replay' depends on axioms: [propext] -/
#guard_msgs in #print axioms NPLift.npB_replay
/-- info: 'NPLift.npB_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NPLift.npB_not_joinable
/-- info: 'NPLift.npC_replay' depends on axioms: [propext] -/
#guard_msgs in #print axioms NPLift.npC_replay
/-- info: 'NPLift.npC_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NPLift.npC_not_joinable
/-- info: 'NPLift.npD_replay' depends on axioms: [propext] -/
#guard_msgs in #print axioms NPLift.npD_replay
/-- info: 'NPLift.npD_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NPLift.npD_not_joinable
/-- info: 'NPLift.npE_replay' depends on axioms: [propext] -/
#guard_msgs in #print axioms NPLift.npE_replay
/-- info: 'NPLift.npE_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NPLift.npE_not_joinable
/-- info: 'NPLift.np_family_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NPLift.np_family_not_joinable
/-- info: 'NPLift.np_family_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NPLift.np_family_not_conv
/-- info: 'NPLift.npB3_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NPLift.npB3_sound
/-- info: 'NPLift.covered_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NPLift.covered_sound
/-- info: 'NPLift.census50_length' does not depend on any axioms -/
#guard_msgs in #print axioms NPLift.census50_length
/-- info: 'NPLift.census50_covered' depends on axioms: [propext] -/
#guard_msgs in #print axioms NPLift.census50_covered
/-- info: 'NPLift.census50_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NPLift.census50_not_joinable
/-- info: 'NPLift.census50_not_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms NPLift.census50_not_conv

-- Stage 490: certifiability ⇒ joinability and the normal-form case of C42 / C43 (R46 Lemmas 1, 2, 9;
-- `Universality/Certify.lean`): `AppliedHoles` closed under marked S steps and the twin rule, (Y-)certified ⇒ joinable
-- for any filler pair joining under application (instances P1–P4), an R_Y-normal reduct with a hole separates any two
-- distinct normal `S a b` fillers, sound Gross–Knuth checkers, and kernel-checked census samples of both strata.
/-- info: 'Certify.YStep.appliedHoles' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.YStep.appliedHoles
/-- info: 'Certify.YSteps.appliedHoles' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.YSteps.appliedHoles
/-- info: 'Certify.CStep.appliedHoles' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.CStep.appliedHoles
/-- info: 'Certify.CSteps.appliedHoles' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.CSteps.appliedHoles
/-- info: 'Certify.fill_joinable_of_app' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.fill_joinable_of_app
/-- info: 'Certify.certified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.certified_joinable
/-- info: 'Certify.ycertified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.ycertified_joinable
/-- info: 'Certify.fill_normal' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.fill_normal
/-- info: 'Certify.nf_not_joinable₀' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.nf_not_joinable₀
/-- info: 'Certify.nf_not_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.nf_not_joinable
/-- info: 'Certify.nf_joinable_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.nf_joinable_iff
/-- info: 'Certify.nf_joinable_iff₀' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.nf_joinable_iff₀
/-- info: 'Certify.certCheck_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.certCheck_sound
/-- info: 'Certify.ycertCheck_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.ycertCheck_sound
/-- info: 'Certify.nfCheck_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.nfCheck_sound
/-- info: 'Certify.nfCheck₀_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.nfCheck₀_sound
/-- info: 'Certify.csteps_gk' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.csteps_gk
/-- info: 'Certify.ysteps_gkY' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.ysteps_gkY
/-- info: 'Certify.P1.fill_T' does not depend on any axioms -/
#guard_msgs in #print axioms Certify.P1.fill_T
/-- info: 'Certify.P1.ycertified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.P1.ycertified_joinable
/-- info: 'Certify.P1.certified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.P1.certified_joinable
/-- info: 'Certify.P1.nf_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P1.nf_not_joinable
/-- info: 'Certify.P1.nf_joinable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P1.nf_joinable_iff
/-- info: 'Certify.P1.nfSep_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P1.nfSep_not_joinable
/-- info: 'Certify.P1.nfSep₀_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P1.nfSep₀_not_joinable
/-- info: 'Certify.P1.nfSep_not_ycertified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P1.nfSep_not_ycertified
/-- info: 'Certify.P1.nfSep₀_not_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P1.nfSep₀_not_certified
/-- info: 'Certify.P2.fill_T' does not depend on any axioms -/
#guard_msgs in #print axioms Certify.P2.fill_T
/-- info: 'Certify.P2.ycertified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.P2.ycertified_joinable
/-- info: 'Certify.P2.certified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.P2.certified_joinable
/-- info: 'Certify.P2.nf_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P2.nf_not_joinable
/-- info: 'Certify.P2.nf_joinable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P2.nf_joinable_iff
/-- info: 'Certify.P2.nfSep_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P2.nfSep_not_joinable
/-- info: 'Certify.P2.nfSep₀_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P2.nfSep₀_not_joinable
/-- info: 'Certify.P2.nfSep_not_ycertified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P2.nfSep_not_ycertified
/-- info: 'Certify.P2.nfSep₀_not_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P2.nfSep₀_not_certified
/-- info: 'Certify.P3.fill_T' does not depend on any axioms -/
#guard_msgs in #print axioms Certify.P3.fill_T
/-- info: 'Certify.P3.ycertified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.P3.ycertified_joinable
/-- info: 'Certify.P3.certified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.P3.certified_joinable
/-- info: 'Certify.P3.nf_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P3.nf_not_joinable
/-- info: 'Certify.P3.nf_joinable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P3.nf_joinable_iff
/-- info: 'Certify.P3.nfSep_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P3.nfSep_not_joinable
/-- info: 'Certify.P3.nfSep₀_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P3.nfSep₀_not_joinable
/-- info: 'Certify.P3.nfSep_not_ycertified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P3.nfSep_not_ycertified
/-- info: 'Certify.P3.nfSep₀_not_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P3.nfSep₀_not_certified
/-- info: 'Certify.P4.fill_T' does not depend on any axioms -/
#guard_msgs in #print axioms Certify.P4.fill_T
/-- info: 'Certify.P4.ycertified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.P4.ycertified_joinable
/-- info: 'Certify.P4.certified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.P4.certified_joinable
/-- info: 'Certify.P4.nf_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P4.nf_not_joinable
/-- info: 'Certify.P4.nf_joinable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P4.nf_joinable_iff
/-- info: 'Certify.P4.nfSep_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P4.nfSep_not_joinable
/-- info: 'Certify.P4.nfSep₀_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P4.nfSep₀_not_joinable
/-- info: 'Certify.P4.nfSep_not_ycertified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P4.nfSep_not_ycertified
/-- info: 'Certify.P4.nfSep₀_not_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.P4.nfSep₀_not_certified
/-- info: 'Certify.p1_cert_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.p1_cert_check
/-- info: 'Certify.p1_nf_check₀' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.p1_nf_check₀
/-- info: 'Certify.p1_nf_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.p1_nf_check
/-- info: 'Certify.p1_cert_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.p1_cert_joinable
/-- info: 'Certify.p1_nf_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.p1_nf_not_joinable
/-- info: 'Certify.p2_cert_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.p2_cert_check
/-- info: 'Certify.p2_nf_check₀' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.p2_nf_check₀
/-- info: 'Certify.p2_nf_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.p2_nf_check
/-- info: 'Certify.p2_cert_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.p2_cert_joinable
/-- info: 'Certify.p2_nf_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.p2_nf_not_joinable
/-- info: 'Certify.p3_cert_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.p3_cert_check
/-- info: 'Certify.p3_nf_check₀' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.p3_nf_check₀
/-- info: 'Certify.p3_nf_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.p3_nf_check
/-- info: 'Certify.p3_cert_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.p3_cert_joinable
/-- info: 'Certify.p3_nf_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.p3_nf_not_joinable
/-- info: 'Certify.p4_cert_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.p4_cert_check
/-- info: 'Certify.p4_nf_check₀' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.p4_nf_check₀
/-- info: 'Certify.p4_nf_check' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.p4_nf_check
/-- info: 'Certify.p4_cert_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.p4_cert_joinable
/-- info: 'Certify.p4_nf_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Certify.p4_nf_not_joinable
/-- info: 'Certify.p1_cert_length' does not depend on any axioms -/
#guard_msgs in #print axioms Certify.p1_cert_length
/-- info: 'Certify.p1_nf_length' does not depend on any axioms -/
#guard_msgs in #print axioms Certify.p1_nf_length
/-- info: 'Certify.csteps_hasHole' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.csteps_hasHole
/-- info: 'Certify.Certified.ycertified' depends on axioms: [propext] -/
#guard_msgs in #print axioms Certify.Certified.ycertified

-- ## Stage 492: the certifiability automaton H in the kernel (`Universality/CertAut.lean`): the 40-state multi-hole
-- quotient M is an S-algebra, applied-hole terms are accepted, M agrees with the 39-state H on ≤ 1 hole; certified ⇒ H
-- accepts; H rejects the contexts of all 97 known deep-equal pairs
/-- info: 'CertAut.M_ranges' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.M_ranges
/-- info: 'CertAut.M_rows_0' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.M_rows_0
/-- info: 'CertAut.M_rows_1' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.M_rows_1
/-- info: 'CertAut.M_rows_2' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.M_rows_2
/-- info: 'CertAut.M_rows_3' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.M_rows_3
/-- info: 'CertAut.M_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.M_check
/-- info: 'CertAut.goodCheck_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.goodCheck_eq
/-- info: 'CertAut.hCheck_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.hCheck_eq
/-- info: 'CertAut.rtrip_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.rtrip_closed
/-- info: 'CertAut.rtrip_acc' does not depend on any axioms -/
#guard_msgs in #print axioms CertAut.rtrip_acc
/-- info: 'CertAut.base_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.base_mem
/-- info: 'CertAut.mval_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.mval_lt
/-- info: 'CertAut.mval_cstep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.mval_cstep
/-- info: 'CertAut.mval_csteps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.mval_csteps
/-- info: 'CertAut.Hacc_csteps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.Hacc_csteps
/-- info: 'CertAut.mgood_of_ah' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.mgood_of_ah
/-- info: 'CertAut.macc_of_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.macc_of_good
/-- info: 'CertAut.Hacc_of_ah' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.Hacc_of_ah
/-- info: 'CertAut.certified_imp_Hacc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.certified_imp_Hacc
/-- info: 'CertAut.Hacc_false_not_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.Hacc_false_not_certified
/-- info: 'CertAut.hrun_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.hrun_spec
/-- info: 'CertAut.link' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.link
/-- info: 'CertAut.Hacc_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.Hacc_eq
/-- info: 'CertAut.certified_imp_H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.certified_imp_H
/-- info: 'CertAut.H_reject_not_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.H_reject_not_certified
/-- info: 'CertAut.joinable_imp_Hacc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.joinable_imp_Hacc
/-- info: 'CertAut.not_joinable_of_C43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.not_joinable_of_C43
/-- info: 'CertAut.deq_f47_length' does not depend on any axioms -/
#guard_msgs in #print axioms CertAut.deq_f47_length
/-- info: 'CertAut.deq_fr50_length' does not depend on any axioms -/
#guard_msgs in #print axioms CertAut.deq_fr50_length
/-- info: 'CertAut.deq_f47_reject' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.deq_f47_reject
/-- info: 'CertAut.deq_fr50_reject' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.deq_fr50_reject
/-- info: 'CertAut.deq_not_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.deq_not_certified
/-- info: 'CertAut.census_nf_reject' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.census_nf_reject
/-- info: 'CertAut.census_cert_accept' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.census_cert_accept
-- Stage 492 review I1: R_Y-normal terms with a hole are H-rejected (55-class closure)
/-- info: 'CertAut.shp_app' does not depend on any axioms -/
#guard_msgs in #print axioms CertAut.shp_app
/-- info: 'CertAut.shpApp_cases' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.shpApp_cases
/-- info: 'CertAut.shp_eq_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.shp_eq_one
/-- info: 'CertAut.shp_eq_two' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.shp_eq_two
/-- info: 'CertAut.shp_ne_zero' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.shp_ne_zero
/-- info: 'CertAut.shp_ne_three' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.shp_ne_three
/-- info: 'CertAut.nfclsCheck_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms CertAut.nfclsCheck_eq
/-- info: 'CertAut.nfcls_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.nfcls_mem
/-- info: 'CertAut.ynormal_hole_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.ynormal_hole_rejected
/-- info: 'CertAut.nfSep₀_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.nfSep₀_rejected
/-- info: 'CertAut.Hacc_of_ynormal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms CertAut.Hacc_of_ynormal

-- ## Stage 494: C45 in the kernel (`Universality/C45*.lean`): R48's proof formalised — confluence over inert
-- constants, the unfolding lemmas Q_r, the symbolic certifier as a checker with per-rule soundness, the 929 generated
-- obligations by decide, the stratified Profile lemma; Certified C ↔ H accepts (any number of holes), decidable
/-- info: 'C45.GT.Steps.confluence' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.GT.Steps.confluence
/-- info: 'C45.GT.Steps.lift' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.GT.Steps.lift
/-- info: 'C45.GT.CertP.combine' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.GT.CertP.combine
/-- info: 'C45.s0Closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.s0Closed
/-- info: 'C45.preCheck' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.preCheck
/-- info: 'C45.q0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.q0
/-- info: 'C45.q2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.q2
/-- info: 'C45.q5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.q5
/-- info: 'C45.q8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.q8
/-- info: 'C45.q9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.q9
/-- info: 'C45.q67' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.q67
/-- info: 'C45.unfold_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.unfold_sound
/-- info: 'C45.split_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.split_sound
/-- info: 'C45.certP_isSome_of_each' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.certP_isSome_of_each
/-- info: 'C45.absT_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.absT_sound
/-- info: 'C45.applySp_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.applySp_sound
/-- info: 'C45.runChk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.runChk_sound
/-- info: 'C45.dead_absorbing' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.dead_absorbing
/-- info: 'C45.profileAt_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.profileAt_of_check
/-- info: 'C45.profile_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.profile_of_check
/-- info: 'C45.obl0_chk_0' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl0_chk_0
/-- info: 'C45.obl0_chk_1' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl0_chk_1
/-- info: 'C45.obl0_chk_2' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl0_chk_2
/-- info: 'C45.obl0_chk_3' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl0_chk_3
/-- info: 'C45.obl0_chk_4' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl0_chk_4
/-- info: 'C45.obl0_chk_5' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl0_chk_5
/-- info: 'C45.obl0_chk_6' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl0_chk_6
/-- info: 'C45.obl0_chk_7' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl0_chk_7
/-- info: 'C45.obl0_chk' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl0_chk
/-- info: 'C45.obl0_covers' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl0_covers
/-- info: 'C45.obl2_chk_0' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl2_chk_0
/-- info: 'C45.obl2_chk_1' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl2_chk_1
/-- info: 'C45.obl2_chk_2' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl2_chk_2
/-- info: 'C45.obl2_chk_3' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl2_chk_3
/-- info: 'C45.obl2_chk_4' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl2_chk_4
/-- info: 'C45.obl2_chk_5' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl2_chk_5
/-- info: 'C45.obl2_chk_6' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl2_chk_6
/-- info: 'C45.obl2_chk_7' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl2_chk_7
/-- info: 'C45.obl2_chk' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl2_chk
/-- info: 'C45.obl2_covers' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl2_covers
/-- info: 'C45.obl7_chk_0' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl7_chk_0
/-- info: 'C45.obl7_chk' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl7_chk
/-- info: 'C45.obl7_covers' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl7_covers
/-- info: 'C45.obl8_chk_0' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl8_chk_0
/-- info: 'C45.obl8_chk' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl8_chk
/-- info: 'C45.obl8_covers' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl8_covers
/-- info: 'C45.obl5_chk_0' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl5_chk_0
/-- info: 'C45.obl5_chk_1' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl5_chk_1
/-- info: 'C45.obl5_chk_2' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl5_chk_2
/-- info: 'C45.obl5_chk_3' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl5_chk_3
/-- info: 'C45.obl5_chk_4' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl5_chk_4
/-- info: 'C45.obl5_chk_5' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl5_chk_5
/-- info: 'C45.obl5_chk' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl5_chk
/-- info: 'C45.obl5_covers' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl5_covers
/-- info: 'C45.obl9_chk_0' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl9_chk_0
/-- info: 'C45.obl9_chk_1' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl9_chk_1
/-- info: 'C45.obl9_chk' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl9_chk
/-- info: 'C45.obl9_covers' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.obl9_covers
/-- info: 'C45.covers6' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.covers6
/-- info: 'C45.covers10' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.covers10
/-- info: 'C45.profile0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.profile0
/-- info: 'C45.profile2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.profile2
/-- info: 'C45.profile5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.profile5
/-- info: 'C45.profile6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.profile6
/-- info: 'C45.profile7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.profile7
/-- info: 'C45.profile8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.profile8
/-- info: 'C45.profile9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.profile9
/-- info: 'C45.profile10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.profile10
/-- info: 'C45.profile_S0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.profile_S0
/-- info: 'C45.pairsClosed' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.pairsClosed
/-- info: 'C45.P_of_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.P_of_one
/-- info: 'C45.cert_of_h4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.cert_of_h4
/-- info: 'C45.certified_of_cert_emb' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.certified_of_cert_emb
/-- info: 'C45.h_emb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.h_emb
/-- info: 'C45.certified_of_H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.certified_of_H
/-- info: 'C45.certified_iff_H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.certified_iff_H
/-- info: 'C45.msigOK_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.msigOK_eq
/-- info: 'C45.rmask_0' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.rmask_0
/-- info: 'C45.rmask_1' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.rmask_1
/-- info: 'C45.rmask_2' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.rmask_2
/-- info: 'C45.rmask_3' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.rmask_3
/-- info: 'C45.rmaskAcc_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms C45.rmaskAcc_eq
/-- info: 'C45.mval_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.mval_inv
/-- info: 'C45.hqs_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.hqs_four
/-- info: 'C45.labC_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.labC_in
/-- info: 'C45.certified_of_Hacc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.certified_of_Hacc
/-- info: 'C45.certified_iff_Hacc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.certified_iff_Hacc
/-- info: 'C45.decCertified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.decCertified
/-- info: 'C45.joinable_of_Hacc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.joinable_of_Hacc
/-- info: 'C45.joinable_iff_Hacc_of_C43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C45.joinable_iff_Hacc_of_C43

-- Stage 496: SpineBottom (Lemmas B, F, N; exposure separation; C30, deq97, census sample)
/-- info: 'SpineBottom.anchored_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.anchored_step
/-- info: 'SpineBottom.anchored_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.anchored_steps
/-- info: 'SpineBottom.nodeAt_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.nodeAt_step
/-- info: 'SpineBottom.nodeAt_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.nodeAt_persist
/-- info: 'SpineBottom.nodeAt_normal_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.nodeAt_normal_persist
/-- info: 'SpineBottom.steps_S2' does not depend on any axioms -/
#guard_msgs in #print axioms SpineBottom.steps_S2
/-- info: 'SpineBottom.steps_S1' does not depend on any axioms -/
#guard_msgs in #print axioms SpineBottom.steps_S1
/-- info: 'SpineBottom.noHnf_app_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.noHnf_app_persist
/-- info: 'SpineBottom.tok_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.tok_persist
/-- info: 'SpineBottom.extract_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.extract_persist
/-- info: 'SpineBottom.extract_normal_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.extract_normal_persist
/-- info: 'SpineBottom.not_joinable_of_extract' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.not_joinable_of_extract
/-- info: 'SpineBottom.exposed_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.exposed_not_joinable
/-- info: 'SpineBottom.yexposed_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.yexposed_not_joinable
/-- info: 'SpineBottom.expo_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.expo_sound
/-- info: 'SpineBottom.exposeAt_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.exposeAt_sound
/-- info: 'SpineBottom.yexposeAt_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.yexposeAt_sound
/-- info: 'SpineBottom.P1.exposeAt_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.P1.exposeAt_not_joinable
/-- info: 'SpineBottom.P1.yexposeAt_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.P1.yexposeAt_not_joinable
/-- info: 'SpineBottom.P2.exposeAt_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.P2.exposeAt_not_joinable
/-- info: 'SpineBottom.P3.exposeAt_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.P3.exposeAt_not_joinable
/-- info: 'SpineBottom.P4.exposeAt_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.P4.exposeAt_not_joinable
/-- info: 'SpineBottom.c30_address' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.c30_address
/-- info: 'SpineBottom.c30_exposed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.c30_exposed
/-- info: 'SpineBottom.c30_exposeAt' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.c30_exposeAt
/-- info: 'SpineBottom.deq97_ctx' does not depend on any axioms -/
#guard_msgs in #print axioms SpineBottom.deq97_ctx
/-- info: 'SpineBottom.deq97_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.deq97_check
/-- info: 'SpineBottom.deq97_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.deq97_not_joinable
/-- info: 'SpineBottom.census_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.census_check
/-- info: 'SpineBottom.census_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.census_not_joinable
/-- info: 'SpineBottom.P2.yexposeAt_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.P2.yexposeAt_not_joinable
/-- info: 'SpineBottom.P3.yexposeAt_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.P3.yexposeAt_not_joinable
/-- info: 'SpineBottom.P4.yexposeAt_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.P4.yexposeAt_not_joinable
/-- info: 'SpineBottom.kf_twin₁' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.kf_twin₁
/-- info: 'SpineBottom.kf_twin₂' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.kf_twin₂
/-- info: 'SpineBottom.kf_twinP2₁' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.kf_twinP2₁
/-- info: 'SpineBottom.kf_twinP2₂' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.kf_twinP2₂
/-- info: 'SpineBottom.kf_twinP3₁' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.kf_twinP3₁
/-- info: 'SpineBottom.kf_twinP3₂' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.kf_twinP3₂
/-- info: 'SpineBottom.kf_twinP4₁' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.kf_twinP4₁
/-- info: 'SpineBottom.kf_twinP4₂' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.kf_twinP4₂
/-- info: 'SpineBottom.ne_P2' does not depend on any axioms -/
#guard_msgs in #print axioms SpineBottom.ne_P2
/-- info: 'SpineBottom.ne_P3' does not depend on any axioms -/
#guard_msgs in #print axioms SpineBottom.ne_P3
/-- info: 'SpineBottom.ne_P4' does not depend on any axioms -/
#guard_msgs in #print axioms SpineBottom.ne_P4
/-- info: 'SpineBottom.tok_subK' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.tok_subK
/-- info: 'SpineBottom.extract_kfree' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.extract_kfree
/-- info: 'SpineBottom.teq_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.teq_eq
/-- info: 'SpineBottom.csteps_gkN' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.csteps_gkN
/-- info: 'SpineBottom.ysteps_gkYN' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.ysteps_gkYN
/-- info: 'SpineBottom.deq97_fr50' does not depend on any axioms -/
#guard_msgs in #print axioms SpineBottom.deq97_fr50
/-- info: 'SpineBottom.census_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineBottom.census_rejected
/-- info: 'SpineBottom.census_not_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineBottom.census_not_certified

-- ## Stage 498: R50 in the kernel (`Universality/C43P*.lean`): Theorem A (the twin rule preserves M; YCertified ⟺
-- Certified ⟺ Hacc for P1–P4), Lemma L (378 decide-checked obligations), Transfer, Theorem C (C43 on L(H) ∪ P)
/-- info: 'C43P.mval_subst' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.mval_subst
/-- info: 'C43P.twinCheck_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.twinCheck_P1
/-- info: 'C43P.twinCheck_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.twinCheck_P2
/-- info: 'C43P.twinCheck_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.twinCheck_P3
/-- info: 'C43P.twinCheck_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.twinCheck_P4
/-- info: 'C43P.mrow_1_eq_4' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.mrow_1_eq_4
/-- info: 'C43P.d1_eq_d4' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.d1_eq_d4
/-- info: 'C43P.mval_ystep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.mval_ystep
/-- info: 'C43P.mval_ysteps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.mval_ysteps
/-- info: 'C43P.Hacc_ysteps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.Hacc_ysteps
/-- info: 'C43P.ycertified_imp_Hacc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.ycertified_imp_Hacc
/-- info: 'C43P.ycertified_iff_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.ycertified_iff_certified
/-- info: 'C43P.ycertified_iff_Hacc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.ycertified_iff_Hacc
/-- info: 'C43P.rejected_ysteps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.rejected_ysteps
/-- info: 'C43P.P1.ycertified_iff_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P1.ycertified_iff_certified
/-- info: 'C43P.P2.ycertified_iff_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P2.ycertified_iff_certified
/-- info: 'C43P.P3.ycertified_iff_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P3.ycertified_iff_certified
/-- info: 'C43P.P4.ycertified_iff_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P4.ycertified_iff_certified
/-- info: 'C43P.P1.ycertified_iff_Hacc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P1.ycertified_iff_Hacc
/-- info: 'C43P.P2.ycertified_iff_Hacc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P2.ycertified_iff_Hacc
/-- info: 'C43P.P3.ycertified_iff_Hacc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P3.ycertified_iff_Hacc
/-- info: 'C43P.P4.ycertified_iff_Hacc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P4.ycertified_iff_Hacc
/-- info: 'C43P.sx_addr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.sx_addr
/-- info: 'C43P.sx_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.sx_map
/-- info: 'C43P.sx_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.sx_mono
/-- info: 'C43P.sx_app_of_head' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.sx_app_of_head
/-- info: 'C43P.fillG_steps' does not depend on any axioms -/
#guard_msgs in #print axioms C43P.fillG_steps
/-- info: 'C43P.fillG_emb' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.fillG_emb
/-- info: 'C43P.labI_trackE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.labI_trackE
/-- info: 'C43P.split_soundE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.split_soundE
/-- info: 'C43P.eapplySp_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.eapplySp_sound
/-- info: 'C43P.runChkE_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.runChkE_sound
/-- info: 'C43P.t2Check_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.t2Check_eq
/-- info: 'C43P.absorb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.absorb
/-- info: 'C43P.ucases_nT' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.ucases_nT
/-- info: 'C43P.eobl_chk_0' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.eobl_chk_0
/-- info: 'C43P.eobl_chk_1' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.eobl_chk_1
/-- info: 'C43P.eobl_chk_2' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.eobl_chk_2
/-- info: 'C43P.eobl_chk_3' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.eobl_chk_3
/-- info: 'C43P.eobl_chk_4' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.eobl_chk_4
/-- info: 'C43P.eobl_chk_5' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.eobl_chk_5
/-- info: 'C43P.eobl_chk_6' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.eobl_chk_6
/-- info: 'C43P.eobl_chk_7' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.eobl_chk_7
/-- info: 'C43P.eobl_chk_8' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.eobl_chk_8
/-- info: 'C43P.eobl_chk_9' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.eobl_chk_9
/-- info: 'C43P.eobl_chk' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.eobl_chk
/-- info: 'C43P.eobl_covers' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.eobl_covers
/-- info: 'C43P.profileE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.profileE
/-- info: 'C43P.lemmaL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.lemmaL
/-- info: 'C43P.lemmaL_live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.lemmaL_live
/-- info: 'C43P.transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.transfer
/-- info: 'C43P.theoremC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.theoremC
/-- info: 'C43P.exp_of_inP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.exp_of_inP
/-- info: 'C43P.not_joinable_of_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.not_joinable_of_exp
/-- info: 'C43P.not_joinable_of_inP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.not_joinable_of_inP
/-- info: 'C43P.not_joinable_of_inPM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.not_joinable_of_inPM
/-- info: 'C43P.labC_keep0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.labC_keep0
/-- info: 'C43P.inPM_of_inP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.inPM_of_inP
/-- info: 'C43P.inPM_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.inPM_rejected
/-- info: 'C43P.inP_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.inP_rejected
/-- info: 'C43P.joinable_iff_Hacc_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.joinable_iff_Hacc_on
/-- info: 'C43P.joinable_iff_Hacc_on₁' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.joinable_iff_Hacc_on₁
/-- info: 'C43P.tp_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.tp_P1
/-- info: 'C43P.tp_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.tp_P2
/-- info: 'C43P.tp_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.tp_P3
/-- info: 'C43P.tp_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.tp_P4
/-- info: 'C43P.P1.c43_on_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P1.c43_on_P
/-- info: 'C43P.P2.c43_on_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P2.c43_on_P
/-- info: 'C43P.P3.c43_on_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P3.c43_on_P
/-- info: 'C43P.P4.c43_on_P' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P4.c43_on_P
/-- info: 'C43P.P1.joinable_iff_Hacc_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P1.joinable_iff_Hacc_on
/-- info: 'C43P.P2.joinable_iff_Hacc_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P2.joinable_iff_Hacc_on
/-- info: 'C43P.P3.joinable_iff_Hacc_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P3.joinable_iff_Hacc_on
/-- info: 'C43P.P4.joinable_iff_Hacc_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.P4.joinable_iff_Hacc_on
/-- info: 'C43P.deq97_not_inP' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.deq97_not_inP
/-- info: 'C43P.census_inP_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.census_inP_count
/-- info: 'C43P.census_inPM_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.census_inPM_count
/-- info: 'C43P.nf_inP_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms C43P.nf_inP_count
/-- info: 'C43P.nf_inP_not_joinable_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.nf_inP_not_joinable_P1
/-- info: 'C43P.p1_nf_holes' does not depend on any axioms -/
#guard_msgs in #print axioms C43P.p1_nf_holes
/-- info: 'C43P.inPM_rejected'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.inPM_rejected'

-- ## Stage 500: R51's P*A in the kernel (`Universality/SpineHole*.lean`): Spine lemma, SpineBottom-address exposure
-- (bridge from C43P's `sx`), generalized Transfer, Lemma N, Lemma A (EA), Theorem P*A, C43 on L(H) ∪ P ∪ P*A; instances
/-- info: 'SpineHole.st_fillG' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.st_fillG
/-- info: 'SpineHole.stG_noC' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.stG_noC
/-- info: 'SpineHole.d34' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.d34
/-- info: 'SpineHole.kfree_fillG' does not depend on any axioms -/
#guard_msgs in #print axioms SpineHole.kfree_fillG
/-- info: 'SpineHole.anchored_of_normal' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.anchored_of_normal
/-- info: 'SpineHole.XE.of_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.XE.of_exp
/-- info: 'SpineHole.not_joinable_of_XE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.not_joinable_of_XE
/-- info: 'SpineHole.spine_nodeAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.spine_nodeAt
/-- info: 'SpineHole.XE.spine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.XE.spine
/-- info: 'SpineHole.spine_extract' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.spine_extract
/-- info: 'SpineHole.spine_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.spine_not_joinable
/-- info: 'SpineHole.extract_node_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.extract_node_app
/-- info: 'SpineHole.XB.app_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.XB.app_left
/-- info: 'SpineHole.XE.sc' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.XE.sc
/-- info: 'SpineHole.XE.s1' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.XE.s1
/-- info: 'SpineHole.XE.s2' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.XE.s2
/-- info: 'SpineHole.XE.na' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.XE.na
/-- info: 'SpineHole.XE.nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.XE.nf
/-- info: 'SpineHole.XE.viaSS' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.XE.viaSS
/-- info: 'SpineHole.transferX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.transferX
/-- info: 'SpineHole.node_route' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.node_route
/-- info: 'SpineHole.eaHead_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.eaHead_sound
/-- info: 'SpineHole.eaStep_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.eaStep_sound
/-- info: 'SpineHole.eaF_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.eaF_sound
/-- info: 'SpineHole.ea_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.ea_sound
/-- info: 'SpineHole.pA_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.pA_sound
/-- info: 'SpineHole.exposed_of_inPStarA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.exposed_of_inPStarA
/-- info: 'SpineHole.not_joinable_of_inPStarA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.not_joinable_of_inPStarA
/-- info: 'SpineHole.inPStarA_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.inPStarA_rejected
/-- info: 'SpineHole.joinable_iff_Hacc_on'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.joinable_iff_Hacc_on'
/-- info: 'SpineHole.cls_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.cls_P1
/-- info: 'SpineHole.cls_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.cls_P2
/-- info: 'SpineHole.cls_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.cls_P3
/-- info: 'SpineHole.cls_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.cls_P4
/-- info: 'SpineHole.P1.spine_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P1.spine_not_joinable
/-- info: 'SpineHole.P2.spine_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P2.spine_not_joinable
/-- info: 'SpineHole.P3.spine_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P3.spine_not_joinable
/-- info: 'SpineHole.P4.spine_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P4.spine_not_joinable
/-- info: 'SpineHole.P1.c43_on_PStarA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P1.c43_on_PStarA
/-- info: 'SpineHole.P2.c43_on_PStarA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P2.c43_on_PStarA
/-- info: 'SpineHole.P3.c43_on_PStarA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P3.c43_on_PStarA
/-- info: 'SpineHole.P4.c43_on_PStarA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P4.c43_on_PStarA
/-- info: 'SpineHole.P1.inPStarA_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P1.inPStarA_rejected
/-- info: 'SpineHole.P3.inPStarA_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P3.inPStarA_rejected
/-- info: 'SpineHole.P4.inPStarA_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P4.inPStarA_rejected
/-- info: 'SpineHole.P1.joinable_iff_Hacc_on'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P1.joinable_iff_Hacc_on'
/-- info: 'SpineHole.P2.joinable_iff_Hacc_on'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P2.joinable_iff_Hacc_on'
/-- info: 'SpineHole.P3.joinable_iff_Hacc_on'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P3.joinable_iff_Hacc_on'
/-- info: 'SpineHole.P4.joinable_iff_Hacc_on'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P4.joinable_iff_Hacc_on'
/-- info: 'SpineHole.pA_of_inPT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.pA_of_inPT
/-- info: 'SpineHole.inPStarA_of_inP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.inPStarA_of_inP
/-- info: 'SpineHole.pA_of_pStar' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.pA_of_pStar
/-- info: 'SpineHole.deq97_PStarA' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.deq97_PStarA
/-- info: 'SpineHole.deqPA_classes' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.deqPA_classes
/-- info: 'SpineHole.deqPA_split' does not depend on any axioms -/
#guard_msgs in #print axioms SpineHole.deqPA_split
/-- info: 'SpineHole.deq97_not_pStar' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.deq97_not_pStar
/-- info: 'SpineHole.deq97_classes' does not depend on any axioms -/
#guard_msgs in #print axioms SpineHole.deq97_classes
/-- info: 'SpineHole.deq97_PStarA_not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.deq97_PStarA_not_joinable
/-- info: 'SpineHole.c30_inPStarA' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.c30_inPStarA
/-- info: 'SpineHole.c30_PStarA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.c30_PStarA
/-- info: 'SpineHole.census_PStarA_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.census_PStarA_count
/-- info: 'SpineHole.nf_PStarA_count' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.nf_PStarA_count
/-- info: 'SpineHole.census_P_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.census_P_sub
/-- info: 'SpineHole.slice_tot' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.slice_tot
/-- info: 'SpineHole.slice_holes' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.slice_holes
/-- info: 'SpineHole.slice24_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.slice24_eq
/-- info: 'SpineHole.slice23_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.slice23_eq
/-- info: 'SpineHole.slice25_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms SpineHole.slice25_eq
/-- info: 'SpineHole.st_ne_34_of_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.st_ne_34_of_normal
/-- info: 'SpineHole.cls34_not_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.cls34_not_normal
/-- info: 'SpineHole.P2.inPStarA_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SpineHole.P2.inPStarA_rejected

-- ## Stage 505: R54's parametric twin families T(X), U(X), V(X) in the kernel (`Universality/TwinFamilies.lean`)
/-- info: 'TwinFamilies.T₁_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinFamilies.T₁_app
/-- info: 'TwinFamilies.T₂_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinFamilies.T₂_app
/-- info: 'TwinFamilies.T_app_joinable' does not depend on any axioms -/
#guard_msgs in #print axioms TwinFamilies.T_app_joinable
/-- info: 'TwinFamilies.T_fill_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinFamilies.T_fill_joinable
/-- info: 'TwinFamilies.T_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFamilies.T_ne
/-- info: 'TwinFamilies.U₁_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinFamilies.U₁_app
/-- info: 'TwinFamilies.U₂_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinFamilies.U₂_app
/-- info: 'TwinFamilies.U_app_joinable' does not depend on any axioms -/
#guard_msgs in #print axioms TwinFamilies.U_app_joinable
/-- info: 'TwinFamilies.U_fill_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinFamilies.U_fill_joinable
/-- info: 'TwinFamilies.U_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFamilies.U_ne
/-- info: 'TwinFamilies.V₁_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinFamilies.V₁_app
/-- info: 'TwinFamilies.V₂_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinFamilies.V₂_app
/-- info: 'TwinFamilies.V_app_joinable' does not depend on any axioms -/
#guard_msgs in #print axioms TwinFamilies.V_app_joinable
/-- info: 'TwinFamilies.V_fill_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinFamilies.V_fill_joinable
/-- info: 'TwinFamilies.V_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFamilies.V_ne
/-- info: 'TwinFamilies.T_S' does not depend on any axioms -/
#guard_msgs in #print axioms TwinFamilies.T_S
/-- info: 'TwinFamilies.T_SS' does not depend on any axioms -/
#guard_msgs in #print axioms TwinFamilies.T_SS
/-- info: 'TwinFamilies.U_S' does not depend on any axioms -/
#guard_msgs in #print axioms TwinFamilies.U_S
/-- info: 'TwinFamilies.V_S' does not depend on any axioms -/
#guard_msgs in #print axioms TwinFamilies.V_S
/-- info: 'TwinFamilies.TN_S' does not depend on any axioms -/
#guard_msgs in #print axioms TwinFamilies.TN_S
/-- info: 'TwinFamilies.T₁_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinFamilies.T₁_injective
/-- info: 'TwinFamilies.T_certified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinFamilies.T_certified_joinable
/-- info: 'TwinFamilies.T_Hacc_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFamilies.T_Hacc_joinable
/-- info: 'TwinFamilies.T_nf_joinable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFamilies.T_nf_joinable_iff
/-- info: 'TwinFamilies.U₁_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinFamilies.U₁_injective
/-- info: 'TwinFamilies.U_certified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinFamilies.U_certified_joinable
/-- info: 'TwinFamilies.U_Hacc_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFamilies.U_Hacc_joinable
/-- info: 'TwinFamilies.U_nf_joinable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFamilies.U_nf_joinable_iff
/-- info: 'TwinFamilies.V₁_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinFamilies.V₁_injective
/-- info: 'TwinFamilies.V_certified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinFamilies.V_certified_joinable
/-- info: 'TwinFamilies.V_Hacc_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFamilies.V_Hacc_joinable
/-- info: 'TwinFamilies.V_nf_joinable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFamilies.V_nf_joinable_iff
/-- info: 'TwinSchemas.app_ne_self_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.app_ne_self_right
/-- info: 'TwinSchemas.Θ₁_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.Θ₁_app
/-- info: 'TwinSchemas.Θ₂_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.Θ₂_app
/-- info: 'TwinSchemas.Θ_app_joinable' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.Θ_app_joinable
/-- info: 'TwinSchemas.Θ_fill_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinSchemas.Θ_fill_joinable
/-- info: 'TwinSchemas.Θ_ne_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.Θ_ne_term
/-- info: 'TwinSchemas.Θ₁_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.Θ₁_nf
/-- info: 'TwinSchemas.Θ₂_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.Θ₂_nf
/-- info: 'TwinSchemas.Θ_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.Θ_ne
/-- info: 'TwinSchemas.Θ₁_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinSchemas.Θ₁_injective
/-- info: 'TwinSchemas.Θ_certified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinSchemas.Θ_certified_joinable
/-- info: 'TwinSchemas.Θ_Hacc_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.Θ_Hacc_joinable
/-- info: 'TwinSchemas.Θ_nf_joinable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.Θ_nf_joinable_iff
/-- info: 'TwinSchemas.Θ_twin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.Θ_twin
/-- info: 'TwinSchemas.core_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.core_app
/-- info: 'TwinSchemas.core_wrap' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.core_wrap
/-- info: 'TwinSchemas.core_wrap_iter' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.core_wrap_iter
/-- info: 'TwinSchemas.sWrap_core_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.sWrap_core_app
/-- info: 'TwinSchemas.sWrap_nf' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.sWrap_nf
/-- info: 'TwinSchemas.sWrap_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinSchemas.sWrap_inj
/-- info: 'TwinSchemas.leafCount_sWrap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.leafCount_sWrap
/-- info: 'TwinSchemas.Ωcore₁_red' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.Ωcore₁_red
/-- info: 'TwinSchemas.Ωcore₂_red' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.Ωcore₂_red
/-- info: 'TwinSchemas.Ω₁_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.Ω₁_app
/-- info: 'TwinSchemas.Ω₂_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.Ω₂_app
/-- info: 'TwinSchemas.Ω_app_joinable' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.Ω_app_joinable
/-- info: 'TwinSchemas.Ω_fill_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinSchemas.Ω_fill_joinable
/-- info: 'TwinSchemas.Ω_ne_term' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinSchemas.Ω_ne_term
/-- info: 'TwinSchemas.Ω₁_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.Ω₁_nf
/-- info: 'TwinSchemas.Ω₂_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.Ω₂_nf
/-- info: 'TwinSchemas.Ω_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.Ω_ne
/-- info: 'TwinSchemas.Ω₁_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.Ω₁_injective
/-- info: 'TwinSchemas.Ω_certified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinSchemas.Ω_certified_joinable
/-- info: 'TwinSchemas.Ω_Hacc_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.Ω_Hacc_joinable
/-- info: 'TwinSchemas.Ω_nf_joinable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.Ω_nf_joinable_iff
/-- info: 'TwinSchemas.Ω_twin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.Ω_twin
/-- info: 'TwinSchemas.T_eq_Θ' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.T_eq_Θ
/-- info: 'TwinSchemas.V_eq_Θ' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.V_eq_Θ
/-- info: 'TwinSchemas.U_eq_Ω' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.U_eq_Ω
/-- info: 'TwinSchemas.ΘN_S' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.ΘN_S
/-- info: 'TwinSchemas.ΘN_SS' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.ΘN_SS
/-- info: 'TwinSchemas.ΩN_U' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.ΩN_U
/-- info: 'TwinSchemas.pairA_eq' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.pairA_eq
/-- info: 'TwinSchemas.pairB_eq' does not depend on any axioms -/
#guard_msgs in #print axioms TwinSchemas.pairB_eq
/-- info: 'TwinSchemas.pairA_twin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.pairA_twin
/-- info: 'TwinSchemas.pairB_twin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinSchemas.pairB_twin
/-- info: 'TwinKappa.Free.Θh₁_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.Θh₁_app
/-- info: 'TwinKappa.Free.Θh₂_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.Θh₂_app
/-- info: 'TwinKappa.Free.Θh_app_joinable' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.Θh_app_joinable
/-- info: 'TwinKappa.Free.Θside_red' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.Θside_red
/-- info: 'TwinKappa.Free.K_eq_Θh' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.K_eq_Θh
/-- info: 'TwinKappa.Free.Kside₁' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.Kside₁
/-- info: 'TwinKappa.Free.Kside₂' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.Kside₂
/-- info: 'TwinKappa.Free.K_side' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.K_side
/-- info: 'TwinKappa.Free.K₁_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.K₁_app
/-- info: 'TwinKappa.Free.K₂_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.K₂_app
/-- info: 'TwinKappa.Free.K_app_joinable' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.K_app_joinable
/-- info: 'TwinKappa.Free.K_app_joinable_Θh' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.K_app_joinable_Θh
/-- info: 'TwinKappa.Free.Normal.steps_eq' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.Normal.steps_eq
/-- info: 'TwinKappa.Free.Join.eq_of_normal' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.Join.eq_of_normal
/-- info: 'TwinKappa.Free.nf_S' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.nf_S
/-- info: 'TwinKappa.Free.nf_c' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.nf_c
/-- info: 'TwinKappa.Free.nf_SA' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.nf_SA
/-- info: 'TwinKappa.Free.nf_SAB' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.nf_SAB
/-- info: 'TwinKappa.Free.nf_cA' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.nf_cA
/-- info: 'TwinKappa.Free.K₁_nf' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.K₁_nf
/-- info: 'TwinKappa.Free.K₂_nf' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.K₂_nf
/-- info: 'TwinKappa.Free.K_ne_term' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.K_ne_term
/-- info: 'TwinKappa.Free.K_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.K_ne
/-- info: 'TwinKappa.Free.TwinAt.add' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.TwinAt.add
/-- info: 'TwinKappa.Free.step_hd' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.step_hd
/-- info: 'TwinKappa.Free.steps_hd' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.steps_hd
/-- info: 'TwinKappa.Free.appN_hd' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.appN_hd
/-- info: 'TwinKappa.Free.not_twin_of_hd' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.not_twin_of_hd
/-- info: 'TwinKappa.Free.step_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.step_app
/-- info: 'TwinKappa.Free.step_arg1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.step_arg1
/-- info: 'TwinKappa.Free.steps_arg1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.steps_arg1
/-- info: 'TwinKappa.Free.appN_hd_arg1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.appN_hd_arg1
/-- info: 'TwinKappa.Free.not_twin_of_arg1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.not_twin_of_arg1
/-- info: 'TwinKappa.Free.step_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.step_sub
/-- info: 'TwinKappa.Free.steps_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.steps_sub
/-- info: 'TwinKappa.Free.not_join_of_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.not_join_of_sub
/-- info: 'TwinKappa.Free.B₁_red' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.B₁_red
/-- info: 'TwinKappa.Free.B₂_red' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.B₂_red
/-- info: 'TwinKappa.Free.P10₁_red' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.P10₁_red
/-- info: 'TwinKappa.Free.P10₂_red' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.P10₂_red
/-- info: 'TwinKappa.Free.P101₁_red' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.P101₁_red
/-- info: 'TwinKappa.Free.P101₂_red' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.P101₂_red
/-- info: 'TwinKappa.Free.P1010₁_red' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.P1010₁_red
/-- info: 'TwinKappa.Free.P1010₂_red' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.P1010₂_red
/-- info: 'TwinKappa.Free.not_twin_1010' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.not_twin_1010
/-- info: 'TwinKappa.Free.not_twin_101' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.not_twin_101
/-- info: 'TwinKappa.Free.not_twin_10' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.not_twin_10
/-- info: 'TwinKappa.Free.not_join_SV' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.not_join_SV
/-- info: 'TwinKappa.Free.not_twin_1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.not_twin_1
/-- info: 'TwinKappa.Free.not_rel_1010' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.not_rel_1010
/-- info: 'TwinKappa.Free.not_rel_101' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.not_rel_101
/-- info: 'TwinKappa.Free.not_rel_10' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.not_rel_10
/-- info: 'TwinKappa.Free.not_rel_1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.not_rel_1
/-- info: 'TwinKappa.Free.K_irreducible' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.K_irreducible
/-- info: 'TwinKappa.Free.K_twinAt1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.K_twinAt1
/-- info: 'TwinKappa.Free.κ₁_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.κ₁_app
/-- info: 'TwinKappa.Free.κ₂_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.κ₂_app
/-- info: 'TwinKappa.Free.nf_app_of_hd' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.nf_app_of_hd
/-- info: 'TwinKappa.Free.κN_nf' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.κN_nf
/-- info: 'TwinKappa.Free.kappa_nfTwin1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.kappa_nfTwin1
/-- info: 'TwinKappa.Free.Sw_nf' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.Sw_nf
/-- info: 'TwinKappa.Free.Sw_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.Sw_injective
/-- info: 'TwinKappa.Free.reps_steps' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.reps_steps
/-- info: 'TwinKappa.Free.reps_nf' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.reps_nf
/-- info: 'TwinKappa.Free.Sw_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.Sw_app
/-- info: 'TwinKappa.Free.W_steps' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.W_steps
/-- info: 'TwinKappa.Free.KN_eq' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.KN_eq
/-- info: 'TwinKappa.Free.KNW_steps' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.KNW_steps
/-- info: 'TwinKappa.Free.Wn_nf' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.Wn_nf
/-- info: 'TwinKappa.Free.Sw_nfTwin1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.Sw_nfTwin1
/-- info: 'TwinKappa.Free.R56Rel.rel' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.R56Rel.rel
/-- info: 'TwinKappa.Free.R56Reducible.reducible' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.R56Reducible.reducible
/-- info: 'TwinKappa.Free.Irreducible.not_R56Reducible' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.Irreducible.not_R56Reducible
/-- info: 'TwinKappa.Free.kappa_irreducible' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.kappa_irreducible
/-- info: 'TwinKappa.Free.kappa_twinAt1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Free.kappa_twinAt1
/-- info: 'TwinKappa.Free.K_counterexample' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Free.K_counterexample
/-- info: 'TwinKappa.ev_step' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.ev_step
/-- info: 'TwinKappa.ev_steps' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.ev_steps
/-- info: 'TwinKappa.Θh₁_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Θh₁_app
/-- info: 'TwinKappa.Θh₂_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Θh₂_app
/-- info: 'TwinKappa.Θh_app_joinable' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Θh_app_joinable
/-- info: 'TwinKappa.Θ_eq_Θh' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Θ_eq_Θh
/-- info: 'TwinKappa.Θ_side' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Θ_side
/-- info: 'TwinKappa.Θ_app_joinable_Θh' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.Θ_app_joinable_Θh
/-- info: 'TwinKappa.K_eq_Θh' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.K_eq_Θh
/-- info: 'TwinKappa.ev_K' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.ev_K
/-- info: 'TwinKappa.K_side' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.K_side
/-- info: 'TwinKappa.K₁_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.K₁_app
/-- info: 'TwinKappa.K₂_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.K₂_app
/-- info: 'TwinKappa.K_app_joinable' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.K_app_joinable
/-- info: 'TwinKappa.K_app_joinable_Θh' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.K_app_joinable_Θh
/-- info: 'TwinKappa.K_fill_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.K_fill_joinable
/-- info: 'TwinKappa.K_ne_term' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.K_ne_term
/-- info: 'TwinKappa.K₁_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinKappa.K₁_nf
/-- info: 'TwinKappa.K₂_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinKappa.K₂_nf
/-- info: 'TwinKappa.K_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinKappa.K_ne
/-- info: 'TwinKappa.K₁_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.K₁_injective
/-- info: 'TwinKappa.K_certified_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.K_certified_joinable
/-- info: 'TwinKappa.K_Hacc_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinKappa.K_Hacc_joinable
/-- info: 'TwinKappa.K_nf_joinable_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinKappa.K_nf_joinable_iff
/-- info: 'TwinKappa.K_twin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinKappa.K_twin
/-- info: 'TwinKappa.kappa_eq' does not depend on any axioms -/
#guard_msgs in #print axioms TwinKappa.kappa_eq
/-- info: 'TwinKappa.kappa_twin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinKappa.kappa_twin
/-- info: 'TwinKappa.emb_kappa' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.emb_kappa
/-- info: 'TwinKappa.Θ₁_shape' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Θ₁_shape
/-- info: 'TwinKappa.Θ₂_shape' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Θ₂_shape
/-- info: 'TwinKappa.Ω₁_shape' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Ω₁_shape
/-- info: 'TwinKappa.Ω₂_shape' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Ω₂_shape
/-- info: 'TwinKappa.K₁_not_shape' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.K₁_not_shape
/-- info: 'TwinKappa.K₂_not_shape' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.K₂_not_shape
/-- info: 'TwinKappa.K_not_in_schemas' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.K_not_in_schemas
/-- info: 'TwinKappa.K_pair_not_in_schemas' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.K_pair_not_in_schemas
/-- info: 'TwinKappa.C55_counterexample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinKappa.C55_counterexample
/-- info: 'TwinKappa.emb_K' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.emb_K
/-- info: 'TwinKappa.not_C55_of' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.not_C55_of
/-- info: 'TwinKappa.K_not_InSchemas' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.K_not_InSchemas
/-- info: 'TwinKappa.K_violates_C55_reduct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinKappa.K_violates_C55_reduct
/-- info: 'TwinKappa.kappa_C55Counterexample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinKappa.kappa_C55Counterexample
/-- info: 'TwinKappa.not_C55' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinKappa.not_C55
/-- info: 'TwinKappa.Sw_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinKappa.Sw_nf
/-- info: 'TwinKappa.emb_Sw' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.emb_Sw
/-- info: 'TwinKappa.Sw_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinKappa.Sw_injective
/-- info: 'TwinKappa.Sw_C55Counterexample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinKappa.Sw_C55Counterexample
/-- info: 'TwinKappa.C55_infinitely_many_counterexamples' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinKappa.C55_infinitely_many_counterexamples

-- ## Stage 511: the generic twin layer (`Universality/TwinEQ.lean`): st-EQ for every TwinPair, P*A without st
-- hypotheses, the FreeTwin → TwinPair bridge, twinCheck (C42 ≡ C43) for every free-atom twin pair whose sides are not
-- both `S S _` (hence for every pair irreducible in TwinKappa's liberal sense, and every R56-irreducible `NfTwin1` pair),
-- instances Θ, Ω_k, K(V)

/-- info: 'TwinEQ.rzCheck_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.rzCheck_ok
/-- info: 'TwinEQ.rzv_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.rzv_spec
/-- info: 'TwinEQ.injCheck_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.injCheck_ok
/-- info: 'TwinEQ.row_23_eq_34' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.row_23_eq_34
/-- info: 'TwinEQ.row_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.row_inj
/-- info: 'TwinEQ.st_lt_34' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.st_lt_34
/-- info: 'TwinEQ.st_eq_of_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.st_eq_of_app
/-- info: 'C43P.TwinPair.st_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.TwinPair.st_eq
/-- info: 'TwinEQ.cls_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.cls_pair
/-- info: 'TwinEQ.not_joinable_of_XE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.not_joinable_of_XE
/-- info: 'TwinEQ.not_joinable_of_inPStarA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.not_joinable_of_inPStarA
/-- info: 'TwinEQ.inPStarA_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.inPStarA_rejected
/-- info: 'TwinEQ.joinable_iff_Hacc_on'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.joinable_iff_Hacc_on'
/-- info: 'TwinEQ.emb_S' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.emb_S
/-- info: 'TwinEQ.emb_app' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.emb_app
/-- info: 'TwinEQ.emb_kfree' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.emb_kfree
/-- info: 'TwinEQ.emb_of_kfree' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.emb_of_kfree
/-- info: 'TwinEQ.emb_noC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.emb_noC
/-- info: 'TwinEQ.ev_map_emb' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.ev_map_emb
/-- info: 'TwinEQ.emb_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.emb_inj
/-- info: 'TwinEQ.emb_normal' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.emb_normal
/-- info: 'TwinEQ.cstep_toCtx' does not depend on any axioms -/
#guard_msgs in #print axioms TwinEQ.cstep_toCtx
/-- info: 'TwinEQ.csteps_toCtx' does not depend on any axioms -/
#guard_msgs in #print axioms TwinEQ.csteps_toCtx
/-- info: 'TwinEQ.ev_map_toCtx' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.ev_map_toCtx
/-- info: 'TwinEQ.app_steps_fill' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.app_steps_fill
/-- info: 'TwinEQ.FreeTwin.of_nfTwin1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.FreeTwin.of_nfTwin1
/-- info: 'TwinEQ.template_of_join' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.template_of_join
/-- info: 'TwinEQ.FreeTwin.twinPair' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.FreeTwin.twinPair
/-- info: 'TwinEQ.FreeTwin.st_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.FreeTwin.st_eq
/-- info: 'TwinEQ.mvalAt_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.mvalAt_lt
/-- info: 'TwinEQ.mvalAt_cstep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.mvalAt_cstep
/-- info: 'TwinEQ.mvalAt_csteps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.mvalAt_csteps
/-- info: 'TwinEQ.mvalAt_toCtx_emb' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.mvalAt_toCtx_emb
/-- info: 'TwinEQ.cvCheck_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.cvCheck_ok
/-- info: 'TwinEQ.sabCheck_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.sabCheck_ok
/-- info: 'TwinEQ.cv_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.cv_app
/-- info: 'TwinEQ.mT_cv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.mT_cv
/-- info: 'TwinEQ.mT_Sab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.mT_Sab
/-- info: 'TwinEQ.mT_of_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.mT_of_eq
/-- info: 'TwinEQ.twinCheck_of_mT4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.twinCheck_of_mT4
/-- info: 'TwinEQ.side_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.side_cases
/-- info: 'TwinEQ.small_normal' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.small_normal
/-- info: 'TwinEQ.steps_Spq' does not depend on any axioms -/
#guard_msgs in #print axioms TwinEQ.steps_Spq
/-- info: 'TwinEQ.ss_reduct' does not depend on any axioms -/
#guard_msgs in #print axioms TwinEQ.ss_reduct
/-- info: 'TwinEQ.emb_SS' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.emb_SS
/-- info: 'TwinEQ.not_small_ss' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.not_small_ss
/-- info: 'TwinEQ.twinCheck_of_twin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.twinCheck_of_twin
/-- info: 'TwinEQ.ss_reducible' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.ss_reducible
/-- info: 'TwinEQ.FreeTwin.c42_eq_c43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.FreeTwin.c42_eq_c43
/-- info: 'TwinEQ.FreeTwin.c42_eq_c43_of_irreducible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.FreeTwin.c42_eq_c43_of_irreducible
/-- info: 'TwinEQ.ycertified_iff_of_twinCheck' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.ycertified_iff_of_twinCheck
/-- info: 'TwinEQ.FreeTwin.ycertified_iff_certified' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.FreeTwin.ycertified_iff_certified
/-- info: 'TwinEQ.c42_eq_c43_of_side' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.c42_eq_c43_of_side
/-- info: 'TwinEQ.emb_Θ' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.emb_Θ
/-- info: 'TwinEQ.Θ_steps' does not depend on any axioms -/
#guard_msgs in #print axioms TwinEQ.Θ_steps
/-- info: 'TwinEQ.Θ_twinAt1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinEQ.Θ_twinAt1
/-- info: 'TwinEQ.Θ_c42_eq_c43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.Θ_c42_eq_c43
/-- info: 'TwinEQ.K_c42_eq_c43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.K_c42_eq_c43
/-- info: 'TwinEQ.kappa_c42_eq_c43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.kappa_c42_eq_c43
/-- info: 'TwinEQ.FreeΩ.core_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinEQ.FreeΩ.core_app
/-- info: 'TwinEQ.FreeΩ.core_wrap' does not depend on any axioms -/
#guard_msgs in #print axioms TwinEQ.FreeΩ.core_wrap
/-- info: 'TwinEQ.FreeΩ.core_wrap_iter' does not depend on any axioms -/
#guard_msgs in #print axioms TwinEQ.FreeΩ.core_wrap_iter
/-- info: 'TwinEQ.FreeΩ.Ωcore₁_red' does not depend on any axioms -/
#guard_msgs in #print axioms TwinEQ.FreeΩ.Ωcore₁_red
/-- info: 'TwinEQ.FreeΩ.Ωcore₂_red' does not depend on any axioms -/
#guard_msgs in #print axioms TwinEQ.FreeΩ.Ωcore₂_red
/-- info: 'TwinEQ.FreeΩ.Ω₁_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinEQ.FreeΩ.Ω₁_app
/-- info: 'TwinEQ.FreeΩ.Ω₂_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinEQ.FreeΩ.Ω₂_app
/-- info: 'TwinEQ.emb_sWrap' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.emb_sWrap
/-- info: 'TwinEQ.emb_Ω' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.emb_Ω
/-- info: 'TwinEQ.Ω_twinAt1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinEQ.Ω_twinAt1
/-- info: 'TwinEQ.Ω_c42_eq_c43' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.Ω_c42_eq_c43
/-- info: 'TwinEQ.Θ_freeTwin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.Θ_freeTwin
/-- info: 'TwinEQ.Ω_freeTwin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.Ω_freeTwin
/-- info: 'TwinEQ.K_freeTwin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.K_freeTwin
/-- info: 'TwinEQ.schemas_st_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.schemas_st_eq
/-- info: 'TwinEQ.coincCheck_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.coincCheck_ok
/-- info: 'TwinEQ.normal_appR_G' does not depend on any axioms -/
#guard_msgs in #print axioms TwinEQ.normal_appR_G
/-- info: 'TwinEQ.ss_R56reducible' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinEQ.ss_R56reducible
/-- info: 'TwinEQ.FreeTwin.c42_eq_c43_of_R56irreducible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinEQ.FreeTwin.c42_eq_c43_of_R56irreducible

-- ## Stage 511 (part 2): R53's address lift, address witnesses and `decidable_of_AC` (`Universality/AddressAC.lean`)

/-- info: 'AddressAC.address_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddressAC.address_lift
/-- info: 'AddressAC.sArity_apps' depends on axioms: [propext] -/
#guard_msgs in #print axioms AddressAC.sArity_apps
/-- info: 'AddressAC.Sep.not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddressAC.Sep.not_joinable
/-- info: 'AddressAC.AddrWitness.not_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddressAC.AddrWitness.not_joinable
/-- info: 'AddressAC.ACd.ac' depends on axioms: [propext] -/
#guard_msgs in #print axioms AddressAC.ACd.ac
/-- info: 'AddressAC.isNormal_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddressAC.isNormal_iff
/-- info: 'AddressAC.sepB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddressAC.sepB_iff
/-- info: 'AddressAC.mem_tokAlph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddressAC.mem_tokAlph
/-- info: 'AddressAC.mem_toks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddressAC.mem_toks
/-- info: 'AddressAC.le_maxIdx' depends on axioms: [propext] -/
#guard_msgs in #print axioms AddressAC.le_maxIdx
/-- info: 'AddressAC.joinB_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddressAC.joinB_sound
/-- info: 'AddressAC.joinB_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddressAC.joinB_complete
/-- info: 'AddressAC.witB_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddressAC.witB_sound
/-- info: 'AddressAC.witB_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddressAC.witB_complete
/-- info: 'AddressAC.below_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddressAC.below_wf
/-- info: 'AddressAC.joinable_or_not_of_AC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddressAC.joinable_or_not_of_AC
/-- info: 'AddressAC.findNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddressAC.findNat
/-- info: 'AddressAC.decidable_of_AC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms AddressAC.decidable_of_AC

-- ## Stage 513: the bad-state ports of R59 (`Universality/TwinBad.lean`): tower st-chain table facts (R59 §1.1, §1.4(a))

/-- info: 'TwinBad.st_tow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinBad.st_tow
/-- info: 'TwinBad.row5Check_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinBad.row5Check_ok
/-- info: 'TwinBad.row5_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinBad.row5_const
/-- info: 'TwinBad.st_S_tow_ge5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinBad.st_S_tow_ge5
/-- info: 'TwinBad.plateauCheck_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinBad.plateauCheck_ok
/-- info: 'TwinBad.chain_plateau' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinBad.chain_plateau
/-- info: 'TwinBad.sepCheck_0' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinBad.sepCheck_0
/-- info: 'TwinBad.sepCheck_1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinBad.sepCheck_1
/-- info: 'TwinBad.sepCheck_2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinBad.sepCheck_2
/-- info: 'TwinBad.sepCheck_3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinBad.sepCheck_3
/-- info: 'TwinBad.sepCheck_4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinBad.sepCheck_4
/-- info: 'TwinBad.chain_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinBad.chain_sep

-- Stage 513 (2): Lemma T over `C45.GT`, Lemma U, Lemma H (R59 §1.2), and R59 §1.4(a) for every `TwinPair` of towers

/-- info: 'TwinBad.Free.towerT_a' does not depend on any axioms -/
#guard_msgs in #print axioms TwinBad.Free.towerT_a
/-- info: 'TwinBad.Free.towerT_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinBad.Free.towerT_b
/-- info: 'TwinBad.Free.lemmaU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinBad.Free.lemmaU
/-- info: 'TwinBad.Free.lemmaH_tow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinBad.Free.lemmaH_tow
/-- info: 'TwinBad.Free.lemmaH_SSS' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinBad.Free.lemmaH_SSS
/-- info: 'TwinBad.Free.R56reducible_tow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinBad.Free.R56reducible_tow
/-- info: 'TwinBad.Free.R56reducible_SSS' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinBad.Free.R56reducible_SSS
/-- info: 'TwinBad.FreeTwin.not_S_tow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinBad.FreeTwin.not_S_tow
/-- info: 'TwinBad.tow_R56reducible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinBad.tow_R56reducible
/-- info: 'TwinBad.tower_mixed_ge5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinBad.tower_mixed_ge5

-- Stage 513 (3): final-hit exposure XE-FH and Lemma S under rh-SUF (`Universality/TwinFinalHit.lean`, R59 §3.2): P*A
-- is shape-free XE-FH, so TwinEQ's P*A lemmas hold with rh-EQ replaced by rh-SUF for every twin pair (and subsume the
-- rh-EQ forms); non-vacuity at state 13

/-- info: 'TwinFinalHit.XEFH0.of_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.XEFH0.of_exp
/-- info: 'TwinFinalHit.XEFH0.toXEFH' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinFinalHit.XEFH0.toXEFH
/-- info: 'TwinFinalHit.transferFH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.transferFH
/-- info: 'TwinFinalHit.node_routeFH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.node_routeFH
/-- info: 'TwinFinalHit.pA_soundFH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.pA_soundFH
/-- info: 'TwinFinalHit.exposedFH_of_inPStarA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.exposedFH_of_inPStarA
/-- info: 'TwinFinalHit.rhSuf_of_rh_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinFinalHit.rhSuf_of_rh_eq
/-- info: 'TwinFinalHit.nodeAt_fillG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.nodeAt_fillG
/-- info: 'TwinFinalHit.extract_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.extract_final
/-- info: 'TwinFinalHit.not_joinable_of_final_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.not_joinable_of_final_le
/-- info: 'TwinFinalHit.not_joinable_of_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.not_joinable_of_final
/-- info: 'TwinFinalHit.not_joinable_of_XEFH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.not_joinable_of_XEFH
/-- info: 'TwinFinalHit.not_joinable_of_XEFH0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.not_joinable_of_XEFH0
/-- info: 'C43P.TwinPair.not_joinable_of_XEFH0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.TwinPair.not_joinable_of_XEFH0
/-- info: 'C43P.TwinPair.not_joinable_of_XEFH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms C43P.TwinPair.not_joinable_of_XEFH
/-- info: 'TwinFinalHit.not_joinable_of_inPStarA_FH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.not_joinable_of_inPStarA_FH
/-- info: 'TwinFinalHit.not_joinable_of_inPStarA_of_rh_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.not_joinable_of_inPStarA_of_rh_eq
/-- info: 'TwinFinalHit.inPStarA_rejected_FH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.inPStarA_rejected_FH
/-- info: 'TwinFinalHit.joinable_iff_Hacc_on_FH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.joinable_iff_Hacc_on_FH
/-- info: 'TwinFinalHit.t13_separated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinFinalHit.t13_separated
/-- info: 'TwinFinalHit.t13_not_rhSuf' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinFinalHit.t13_not_rhSuf

-- ## Stage 515: Lemma Ω, ω-EQ, C60 and Lemma U′ in the kernel (`Universality/TwinOmega.lean`, R60 §2): every R56 twin
-- pair (`NfTwin1`) satisfies rh-SUF, so TwinFinalHit's shape-free P*A lemmas need no rh hypothesis for such pairs

/-- info: 'TwinOmega.Free.step_bf' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinOmega.Free.step_bf
/-- info: 'TwinOmega.Free.lemmaOmega' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinOmega.Free.lemmaOmega
/-- info: 'TwinOmega.Free.omega_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinOmega.Free.omega_eq
/-- info: 'TwinOmega.Free.not_rsub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinOmega.Free.not_rsub
/-- info: 'TwinOmega.Free.lemmaU'' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinOmega.Free.lemmaU'
/-- info: 'TwinOmega.Free.lemmaU'_nfTwin1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinOmega.Free.lemmaU'_nfTwin1
/-- info: 'TwinOmega.rhSuf_of_nfTwin1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinOmega.rhSuf_of_nfTwin1
/-- info: 'TwinOmega.not_joinable_of_XEFH0_nfTwin1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinOmega.not_joinable_of_XEFH0_nfTwin1
/-- info: 'TwinOmega.not_joinable_of_inPStarA_nfTwin1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinOmega.not_joinable_of_inPStarA_nfTwin1
/-- info: 'TwinOmega.inPStarA_rejected_nfTwin1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinOmega.inPStarA_rejected_nfTwin1
/-- info: 'TwinOmega.joinable_iff_Hacc_on_nfTwin1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinOmega.joinable_iff_Hacc_on_nfTwin1
/-- info: 'TwinOmega.FreeTwin.not_S_Sab' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinOmega.FreeTwin.not_S_Sab
/-- info: 'TwinOmega.kappa_rhSuf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinOmega.kappa_rhSuf

-- Stage 515 (2): Lemma D and Theorem C58 in the kernel (`Universality/TwinTowers.lean`, R60 §1): no mixed-height
-- tower twin (`NfTwin1`), table-free

/-- info: 'TwinTowers.Free.lift_steps' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinTowers.Free.lift_steps
/-- info: 'TwinTowers.Free.mono_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinTowers.Free.mono_lt
/-- info: 'TwinTowers.Free.not_same_alpha' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinTowers.Free.not_same_alpha
/-- info: 'TwinTowers.Free.lemmaD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinTowers.Free.lemmaD
/-- info: 'TwinTowers.Free.lemmaD_twin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinTowers.Free.lemmaD_twin
/-- info: 'TwinTowers.Free.not_TW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinTowers.Free.not_TW
/-- info: 'TwinTowers.Free.C58' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinTowers.Free.C58
/-- info: 'TwinTowers.tower_mixed_not_nfTwin1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinTowers.tower_mixed_not_nfTwin1

-- Stage 517 (1): the flat route checker (`Universality/TwinRoute.lean`, R61 §2.4): replay of redex paths is an R₀
-- reduction

/-- info: 'TwinRoute.contractAt_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRoute.contractAt_step
/-- info: 'TwinRoute.replay_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRoute.replay_sound

-- Stage 517 (2): the one-Y reading and Lemma C (R61 §2.2, soundness direction, shape-free: every ClsFH0 filler)

/-- info: 'TwinRoute.nodeAt_fillG_of_sEnded' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRoute.nodeAt_fillG_of_sEnded
/-- info: 'TwinRoute.headOk_fillG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRoute.headOk_fillG
/-- info: 'TwinRoute.anchored_fillG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRoute.anchored_fillG
/-- info: 'TwinRoute.tokG_fill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRoute.tokG_fill
/-- info: 'TwinRoute.extractG_fill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRoute.extractG_fill

-- Stage 517 (3): the checker `certOK` and its soundness (certificate ⇒ XEFH0), consumption by twin pairs, and κ
-- separated by a certified H-rejected context outside P*A

/-- info: 'TwinRoute.certOK_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRoute.certOK_sound
/-- info: 'TwinRoute.certsOK_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRoute.certsOK_sound
/-- info: 'TwinRoute.not_joinable_of_certOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRoute.not_joinable_of_certOK
/-- info: 'TwinRoute.not_joinable_of_certOK_nfTwin1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRoute.not_joinable_of_certOK_nfTwin1
/-- info: 'TwinRoute.kCtx_new' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRoute.kCtx_new
/-- info: 'TwinRoute.kappa_not_joinable_kCtx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRoute.kappa_not_joinable_kCtx

-- Stage 517 (4, review MJ1/m4/m5): decide-checked flat certificates (`Universality/TwinRouteCerts*.lean`, generated by
-- `probes/stage517_routecert.py`). Bundles of new pairs (`certsNewOK`: certificate + one Y + H-rejected + not in P*A,
-- all in the kernel per listed pair) cover 1,029 + 5,495 + 26,155 one-Y pairs outside P*A at N = 8, 9, 10 (that this
-- is every such pair: Python enumeration + Lean #eval census) and the 45 hv10r pairs; the hv2fix-only N = 8 / 9 pairs are regression bundles (`certsPAOK`: already in P*A). Every bundle's
-- `_ok` theorem is pinned in the generated `TwinRouteCertsPins.lean`; here the soundness lemmas, the κ instance and
-- one `_sound` corollary per group.

/-- info: 'TwinRoute.rh_fillG_of_sEnded' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRoute.rh_fillG_of_sEnded
/-- info: 'TwinRoute.nodeAtG_ySpine' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRoute.nodeAtG_ySpine
/-- info: 'TwinRoute.certsNewOK_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRoute.certsNewOK_sound
/-- info: 'TwinRoute.certsPAOK_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRoute.certsPAOK_sound
/-- info: 'TwinRoute.kCtx_cert' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRoute.kCtx_cert
/-- info: 'TwinRouteCerts.hv8_22_0_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteCerts.hv8_22_0_sound
/-- info: 'TwinRouteCerts.hv9_33_0_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteCerts.hv9_33_0_sound
/-- info: 'TwinRouteCerts.hv10r_23_0_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteCerts.hv10r_23_0_sound
/-- info: 'TwinRouteCerts.new8_22_0_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteCerts.new8_22_0_sound
/-- info: 'TwinRouteCerts.new9_28_0_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteCerts.new9_28_0_sound
/-- info: 'TwinRouteCerts.new10_33_0_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteCerts.new10_33_0_sound

-- Stage 519: the heterogeneous route (`Universality/TwinRouteH.lean`, R62 §3.1): terms over several inert constants
-- (`GT α`), state map σ and filler map τ. Lemma C^H (`tokH_fill`/`extractH_fill`), uniform agreement with TwinRoute,
-- `certOKH_sound` (exposure at the final constant j), Lemma S^H, Lemma P^H (node and route form α⁺_τ), and
-- σ-persistence (`extractH_persist`, `extractG_persist`; R62's open item, proved), with non-vacuity instances.
/-- info: 'TwinRouteH.st_fillH' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRouteH.st_fillH
/-- info: 'TwinRouteH.ClsH.st_fill' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRouteH.ClsH.st_fill
/-- info: 'TwinRouteH.fillH_steps' does not depend on any axioms -/
#guard_msgs in #print axioms TwinRouteH.fillH_steps
/-- info: 'TwinRouteH.tokH_uniform' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRouteH.tokH_uniform
/-- info: 'TwinRouteH.extractH_uniform' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRouteH.extractH_uniform
/-- info: 'TwinRouteH.replayH_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRouteH.replayH_eq
/-- info: 'TwinRouteH.nodeAt_fillH_of_sEnded' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRouteH.nodeAt_fillH_of_sEnded
/-- info: 'TwinRouteH.headOk_fillH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.headOk_fillH
/-- info: 'TwinRouteH.anchored_fillH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.anchored_fillH
/-- info: 'TwinRouteH.tokH_fill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.tokH_fill
/-- info: 'TwinRouteH.extractH_fill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.extractH_fill
/-- info: 'TwinRouteH.replayH_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRouteH.replayH_sound
/-- info: 'TwinRouteH.certOKH_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.certOKH_sound
/-- info: 'TwinRouteH.nodeAt_fillH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.nodeAt_fillH
/-- info: 'TwinRouteH.not_joinable_of_XEFH0H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.not_joinable_of_XEFH0H
/-- info: 'TwinRouteH.not_joinable_of_certOKH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.not_joinable_of_certOKH
/-- info: 'TwinRouteH.not_joinable_of_certOKH_twin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.not_joinable_of_certOKH_twin
/-- info: 'TwinRouteH.nodeAt_fillH_cEnded' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRouteH.nodeAt_fillH_cEnded
/-- info: 'TwinRouteH.tokNode_fillH_cEnded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.tokNode_fillH_cEnded
/-- info: 'TwinRouteH.tokPH_fill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.tokPH_fill
/-- info: 'TwinRouteH.extractPH_fill' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.extractPH_fill
/-- info: 'TwinRouteH.stH_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.stH_step
/-- info: 'TwinRouteH.stH_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.stH_steps
/-- info: 'TwinRouteH.anchoredH_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.anchoredH_steps
/-- info: 'TwinRouteH.nodeAtH_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.nodeAtH_persist
/-- info: 'TwinRouteH.noHnf_app_persistH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.noHnf_app_persistH
/-- info: 'TwinRouteH.tokH_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.tokH_persist
/-- info: 'TwinRouteH.extractH_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.extractH_persist
/-- info: 'TwinRouteH.tokPH_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.tokPH_persist
/-- info: 'TwinRouteH.extractPH_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.extractPH_persist
/-- info: 'TwinRouteH.extractG_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.extractG_persist
/-- info: 'TwinRouteH.spineC_steps' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRouteH.spineC_steps
/-- info: 'TwinRouteH.extractH_persist_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.extractH_persist_final
/-- info: 'TwinRouteH.XEFH0H.of_reduct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.XEFH0H.of_reduct
-- Stage 519 review (m1, n1, n3–n5): uniform `Ctx` bridge and R57's multi-hole step, uniform links to certOK / XEFH0,
-- the normal-form transport, the named step lemmas, the state-dependent P^H instance.
/-- info: 'TwinRouteH.fillH_uniform' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRouteH.fillH_uniform
/-- info: 'TwinRouteH.headOkH_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.headOkH_step
/-- info: 'TwinRouteH.anchoredH_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.anchoredH_step
/-- info: 'TwinRouteH.extractH_at_nf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.extractH_at_nf
/-- info: 'TwinRouteH.fillH_toCtx' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRouteH.fillH_toCtx
/-- info: 'TwinRouteH.liftRoute_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRouteH.liftRoute_congr
/-- info: 'TwinRouteH.extractPH_fill_ctx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.extractPH_fill_ctx
/-- info: 'TwinRouteH.not_joinable_multi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.not_joinable_multi
/-- info: 'TwinRouteH.certOK_of_certOKH' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRouteH.certOK_of_certOKH
/-- info: 'TwinRouteH.XEFH0_of_XEFH0H' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRouteH.XEFH0_of_XEFH0H
/-- info: 'TwinRouteH.Ex.pH_example2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.Ex.pH_example2
/-- info: 'TwinRouteH.Ex.t2_cert' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinRouteH.Ex.t2_cert
/-- info: 'TwinRouteH.Ex.t2_separated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.Ex.t2_separated
/-- info: 'TwinRouteH.Ex.pH_example' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.Ex.pH_example
/-- info: 'TwinRouteH.Ex.dP_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinRouteH.Ex.dP_persist

-- Stage 521: applied-hole elimination (`Universality/TwinElim.lean`, R63 §2.1–2.3): Lemma E (closed twin law at
-- arity k, every occurrence of the applied constant with ≥ k arguments), the side rule, the elimination iff, Lemma 2E
-- at two holes (`ClsH` from two `ClsFH0` fillers), the `S a` state fact (d(0, s) ∉ Σ_good), non-vacuity instances.
/-- info: 'TwinElim.lemmaE' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.lemmaE
/-- info: 'TwinElim.lemmaE_conv' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.lemmaE_conv
/-- info: 'TwinElim.fillH_joinable_of_appliedGE' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.fillH_joinable_of_appliedGE
/-- info: 'TwinElim.elim_aux' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.elim_aux
/-- info: 'TwinElim.TwinLaw.one' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.TwinLaw.one
/-- info: 'TwinElim.sideRule' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.sideRule
/-- info: 'TwinElim.elim_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.elim_iff
/-- info: 'TwinElim.clsH_pair2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.clsH_pair2
/-- info: 'TwinElim.lemma2E_0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinElim.lemma2E_0
/-- info: 'TwinElim.lemma2E_1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinElim.lemma2E_1
/-- info: 'TwinElim.d0_not_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinElim.d0_not_good
/-- info: 'TwinElim.st_S_not_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinElim.st_S_not_good
/-- info: 'TwinElim.stH_S_not_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinElim.stH_S_not_good
/-- info: 'TwinElim.not_good_of_clsFH0_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinElim.not_good_of_clsFH0_S
/-- info: 'TwinElim.Ex.C0_kappa_joinable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinElim.Ex.C0_kappa_joinable
/-- info: 'TwinElim.Ex.C0_cert' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.Ex.C0_cert
/-- info: 'TwinElim.Ex.C0_P1_kappa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinElim.Ex.C0_P1_kappa
/-- info: 'TwinElim.Ex.C0_P1_kappa₂' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinElim.Ex.C0_P1_kappa₂
/-- info: 'TwinElim.Ex.C0_elim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinElim.Ex.C0_elim

-- Stage 521: the pinned head-hole certificates (`Universality/TwinHeadHoleCerts*.lean`, generated by
-- probes/stage521_headhole.py from a committed fixture): bundle soundness, Lemma 2E per entry, the elimination rows
-- (Lemma E per placement), and the bundle non-vacuity instance; every chunk is pinned in TwinHeadHoleCertsPins.lean.
/-- info: 'TwinElim.bundleOK_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinElim.bundleOK_sound
/-- info: 'TwinElim.HCert.separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinElim.HCert.separates
/-- info: 'TwinElim.HRow.ok_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.HRow.ok_sound
/-- info: 'TwinElim.HRow.sideRule' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.HRow.sideRule
/-- info: 'TwinElim.rowsOK_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinElim.rowsOK_sound
/-- info: 'TwinHeadHoleCerts.C0_separated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinHeadHoleCerts.C0_separated

-- Stage 521 review (n1, n2, n4): Lemma E on occurring constants (`fillH_congr`, `lemmaE_occ`, `pair2` forms), the
-- closed twin law from free-atom `TwinAt` (`twinLaw_of_twinAt`), certificate-row pairing (`pairedOK_sound`).
/-- info: 'TwinElim.fillH_congr' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.fillH_congr
/-- info: 'TwinElim.lemmaE_occ' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.lemmaE_occ
/-- info: 'TwinElim.twinLaw_of_twinAt' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.twinLaw_of_twinAt
/-- info: 'TwinElim.kappa_twinLaw' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.kappa_twinLaw
/-- info: 'TwinElim.lemmaE_pair2_0' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.lemmaE_pair2_0
/-- info: 'TwinElim.lemmaE_pair2_1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.lemmaE_pair2_1
/-- info: 'TwinElim.HRow.joinable_pair2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinElim.HRow.joinable_pair2
/-- info: 'TwinElim.pairedOK_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinElim.pairedOK_sound

-- Stage 523: the MH head-hole glue theorem (`Universality/TwinMH.lean`, R64 review n2): substitution commutes with
-- filling (`fillH_Dof`), separation on a reduct (`not_joinable_of_steps`), `mh_headhole_sep`, the `MHCert` bundle,
-- relabelling (`fillH_swap01`, `separates_swap`), non-vacuity (P1 at both holes, `Ex.C1_P1_P1`).
/-- info: 'TwinMH.mh_headhole_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinMH.mh_headhole_sep
/-- info: 'TwinMH.fillH_Dof' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinMH.fillH_Dof
/-- info: 'TwinMH.not_joinable_of_steps' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinMH.not_joinable_of_steps
/-- info: 'TwinMH.hmap_joinable' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinMH.hmap_joinable
/-- info: 'TwinMH.MHCert.separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinMH.MHCert.separates
/-- info: 'TwinMH.mhOK_separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinMH.mhOK_separates
/-- info: 'TwinMH.fillH_swap01' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinMH.fillH_swap01
/-- info: 'TwinMH.separates_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinMH.separates_swap
/-- info: 'TwinMH.fillH_hmap_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinMH.fillH_hmap_one
/-- info: 'TwinMH.Ex.e1_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinMH.Ex.e1_ok
/-- info: 'TwinMH.Ex.C1_P1_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinMH.Ex.C1_P1_P1

-- Stage 523: the Θ(X, S) family glue (`Universality/TwinMHTheta.lean`, R64 §1.4): two-constant certificates on
-- Dof i (ΘG x̂) B ⇒ MH separation for every V ∈ ClsFH0 s at c₁ (`theta_family_sep`, `ThCert` bundle).
/-- info: 'TwinMH.fillH_Dof_gen' does not depend on any axioms -/
#guard_msgs in #print axioms TwinMH.fillH_Dof_gen
/-- info: 'TwinMH.theta_family_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinMH.theta_family_sep
/-- info: 'TwinMH.ThCert.separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinMH.ThCert.separates
/-- info: 'TwinMH.thOK_separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinMH.thOK_separates
/-- info: 'TwinMH.ThCert.separates_Θ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinMH.ThCert.separates_Θ
/-- info: 'TwinMH.ThCert.separates_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinMH.ThCert.separates_swap
/-- info: 'TwinMH.Θ₂_law' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinMH.Θ₂_law
/-- info: 'TwinMH.cls_of_normal' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinMH.cls_of_normal
/-- info: 'TwinMH.cls_S' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinMH.cls_S

-- Stage 523 review n3: the small lemmas of TwinMH / TwinMHTheta.
/-- info: 'TwinMH.hmap_zero' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms TwinMH.hmap_zero
/-- info: 'TwinMH.TwinLaw.refl' does not depend on any axioms -/
#guard_msgs in #print axioms TwinMH.TwinLaw.refl
/-- info: 'TwinMH.TwinLaw.symm' does not depend on any axioms -/
#guard_msgs in #print axioms TwinMH.TwinLaw.symm
/-- info: 'TwinMH.occ_of_constsLE1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinMH.occ_of_constsLE1
/-- info: 'TwinMH.ne_one_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinMH.ne_one_sub
/-- info: 'TwinMH.Θ₁_law' does not depend on any axioms -/
#guard_msgs in #print axioms TwinMH.Θ₁_law
/-- info: 'TwinMH.fillH_ΘG' does not depend on any axioms -/
#guard_msgs in #print axioms TwinMH.fillH_ΘG
/-- info: 'TwinMH.fillH_pair2_xg' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinMH.fillH_pair2_xg

-- Stage 525: the Gross–Knuth form of C61 (`Universality/TwinGK.lean`, R65 §1): gkT = complete development, monotone
-- (`dev_mono`) and cofinal (`cofinal`); replay completeness; route persistence; `c61_gk_iff`; the decidable checker
-- `gkCertOK` and bundles; the one-Y enumeration (`mem_enum`, `all_of_cover`); `noRoute_sound`; C67 (review CR1); the
-- pinned certificates (`TwinGKCerts*.lean`): the 99 frontier pairs, C67, every H-rejected one-Y term with N ≤ 9 (`gk_le9`).
/-- info: 'TwinGK.dev_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinGK.dev_mono
/-- info: 'TwinGK.cofinal_dev' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinGK.cofinal_dev
/-- info: 'TwinGK.steps_gkT' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinGK.steps_gkT
/-- info: 'TwinGK.steps_gkT_iter' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinGK.steps_gkT_iter
/-- info: 'TwinGK.cofinal' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinGK.cofinal
/-- info: 'TwinGK.steps_replay' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinGK.steps_replay
/-- info: 'TwinGK.routeOK_persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGK.routeOK_persist
/-- info: 'TwinGK.routeOK_iter_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGK.routeOK_iter_mono
/-- info: 'TwinGK.c61_gk_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGK.c61_gk_iff
/-- info: 'TwinGK.gkCertOK_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGK.gkCertOK_sound
/-- info: 'TwinGK.gkEntryOK_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGK.gkEntryOK_sound
/-- info: 'TwinGK.gkBundleOK_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGK.gkBundleOK_sound
/-- info: 'TwinGK.mem_enum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGK.mem_enum
/-- info: 'TwinGK.rejOneY_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGK.rejOneY_of
/-- info: 'TwinGK.all_of_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGK.all_of_cover
/-- info: 'TwinGK.noRoute_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGK.noRoute_sound
/-- info: 'TwinGK.C67.bcore' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinGK.C67.bcore
/-- info: 'TwinGK.C67.routes' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinGK.C67.routes
/-- info: 'TwinGK.C67.exposed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGK.C67.exposed
/-- info: 'TwinGK.C67.bcore_noRoute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGK.C67.bcore_noRoute
/-- info: 'TwinGKCerts.frontier_exposed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGKCerts.frontier_exposed
/-- info: 'TwinGKCerts.c67_exposed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGKCerts.c67_exposed
/-- info: 'TwinGKCerts.gk_le9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGKCerts.gk_le9
-- Stage 525 review: C61 itself (flat certificates) at N ≤ 9 (m1), `good` = Σ_good (m3), coverage negatives (n1).
/-- info: 'TwinGK.good_eq' does not depend on any axioms -/
#guard_msgs in #print axioms TwinGK.good_eq
/-- info: 'TwinGK.gkEntryOK_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGK.gkEntryOK_cert
/-- info: 'TwinGK.cert_of_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGK.cert_of_cover
/-- info: 'TwinGKCerts.c61_le9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinGKCerts.c61_le9
/-- info: 'TwinGKCerts.cover_neg' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinGKCerts.cover_neg

-- Stage 528: C70 and ¬C61 in the kernel (tree-automaton invariants, `Universality/TwinInvariant.lean`, R67 §1),
-- t₂ / t₃ certificates (grouped), and the t₁ / t₂ separations for P1–P4 (`TwinInvariantSep.lean`, R67 §4.2).
/-- info: 'TwinInv.runStates_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.runStates_sound
/-- info: 'TwinInv.memOK_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.memOK_sound
/-- info: 'TwinInv.closed_of_closedOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.closed_of_closedOK
/-- info: 'TwinInv.runs_step' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInv.runs_step
/-- info: 'TwinInv.runs_steps' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInv.runs_steps
/-- info: 'TwinInv.mem_flatFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.mem_flatFrom
/-- info: 'TwinInv.closed_of_closedOKG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.closed_of_closedOKG
/-- info: 'TwinInv.valOf_st' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInv.valOf_st
/-- info: 'TwinInv.valOf_ye' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInv.valOf_ye
/-- info: 'TwinInv.valOf_an' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInv.valOf_an
/-- info: 'TwinInv.R_of_tok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.R_of_tok
/-- info: 'TwinInv.R_of_route' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.R_of_route
/-- info: 'TwinInv.runs_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.runs_val
/-- info: 'TwinInv.noRoute_of_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.noRoute_of_inv
/-- info: 'TwinInv.noCert_of_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.noCert_of_inv
/-- info: 'TwinInv.noRoute_of_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.noRoute_of_closed
/-- info: 'TwinInv.noCert_of_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.noCert_of_closed
/-- info: 'TwinInv.noRoute_of_grouped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.noRoute_of_grouped
/-- info: 'TwinInv.noCert_of_grouped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.noCert_of_grouped
/-- info: 'TwinInv.noCert_of_invOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.noCert_of_invOK
/-- info: 'TwinInv.noRoute_of_invOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.noRoute_of_invOK
/-- info: 'TwinInv.not_C61_of_invOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.not_C61_of_invOK
/-- info: 'TwinInvCerts.t1_invOK' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvCerts.t1_invOK
/-- info: 'TwinInvCerts.t1_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvCerts.t1_rej
/-- info: 'TwinInvCerts.c70' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvCerts.c70
/-- info: 'TwinInvCerts.c61_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvCerts.c61_false
/-- info: 'TwinInvCerts.t1_noCert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvCerts.t1_noCert
/-- info: 'TwinInvCerts.t2_noRoute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvCerts.t2_noRoute
/-- info: 'TwinInvCerts.t2_noCert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvCerts.t2_noCert
/-- info: 'TwinInvCerts.t2_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvCerts.t2_rej
/-- info: 'TwinInvCerts.t3_noRoute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvCerts.t3_noRoute
/-- info: 'TwinInvCerts.t3_noCert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvCerts.t3_noCert
/-- info: 'TwinInvCerts.t3_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvCerts.t3_rej
/-- info: 'TwinInvSep.gkCertOKH_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvSep.gkCertOKH_sound
/-- info: 'TwinInvSep.sep_of_elim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvSep.sep_of_elim
/-- info: 'TwinInvSepCerts.t2_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvSepCerts.t2_rej
/-- info: 'TwinInvSepCerts.sep_t1_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvSepCerts.sep_t1_P1
/-- info: 'TwinInvSepCerts.sep_t1_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvSepCerts.sep_t1_P2
/-- info: 'TwinInvSepCerts.sep_t1_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvSepCerts.sep_t1_P3
/-- info: 'TwinInvSepCerts.sep_t1_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvSepCerts.sep_t1_P4
/-- info: 'TwinInvSepCerts.sep_t2_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvSepCerts.sep_t2_P1
/-- info: 'TwinInvSepCerts.sep_t2_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvSepCerts.sep_t2_P2
/-- info: 'TwinInvSepCerts.sep_t2_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvSepCerts.sep_t2_P3
/-- info: 'TwinInvSepCerts.sep_t2_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvSepCerts.sep_t2_P4

-- Stage 528 review m1: the two definitions of t₂ (separations / invariant certificate) are the same term.
theorem Stage528.t2_link : TwinInvSepCerts.t2 = TwinInvCerts.t2 := rfl
/-- info: 'Stage528.t2_link' does not depend on any axioms -/
#guard_msgs in #print axioms Stage528.t2_link
-- Stage 528 review n3, n6: `c61_false` states `¬ TwinInv.C61`, `C61_iff` unfolds it; the remaining lemmas pinned.
/-- info: 'TwinInvCerts.C61_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvCerts.C61_iff
/-- info: 'TwinInv.closeAt_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.closeAt_sound
/-- info: 'TwinInv.closedOK_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.closedOK_sound
/-- info: 'TwinInv.mem_flat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInv.mem_flat
/-- info: 'TwinInvCerts.t1_noRoute' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvCerts.t1_noRoute
/-- info: 'TwinInvCerts.t1_mem' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvCerts.t1_mem
/-- info: 'TwinInvCerts.t1_closed' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvCerts.t1_closed
/-- info: 'TwinInvCerts.t2_vals' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvCerts.t2_vals
/-- info: 'TwinInvCerts.t3_vals' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvCerts.t3_vals

-- Stage 530: deferred Lemma E elimination (`TwinInvSep.sep_of_elim_defer`, R68 §1.1) and its 40 instances for t₃ and
-- nine further P₁-conveyor members against P1–P4 (`TwinInvariantDeferCerts*.lean`, generated by
-- `probes/stage530_defercert.py`), with their negative controls; every theorem pinned.
/-- info: 'TwinInvSep.sep_of_elim_defer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvSep.sep_of_elim_defer
/-- info: 'TwinInvDeferCerts.m1_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.m1_rej
/-- info: 'TwinInvDeferCerts.ctx_m1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ctx_m1
/-- info: 'TwinInvDeferCerts.he_m1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.he_m1
/-- info: 'TwinInvDeferCerts.ha_m1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha_m1
/-- info: 'TwinInvDeferCerts.ha0_m1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha0_m1
/-- info: 'TwinInvDeferCerts.final_free_m1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.final_free_m1
/-- info: 'TwinInvDeferCerts.emb_m1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m1_P1
/-- info: 'TwinInvDeferCerts.cert_m1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m1_P1
/-- info: 'TwinInvDeferCerts.cert_drop_m1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m1_P1
/-- info: 'TwinInvDeferCerts.sep_m1_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m1_P1
/-- info: 'TwinInvDeferCerts.emb_m1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m1_P2
/-- info: 'TwinInvDeferCerts.cert_m1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m1_P2
/-- info: 'TwinInvDeferCerts.cert_drop_m1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m1_P2
/-- info: 'TwinInvDeferCerts.sep_m1_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m1_P2
/-- info: 'TwinInvDeferCerts.emb_m1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m1_P3
/-- info: 'TwinInvDeferCerts.cert_m1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m1_P3
/-- info: 'TwinInvDeferCerts.cert_drop_m1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m1_P3
/-- info: 'TwinInvDeferCerts.sep_m1_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m1_P3
/-- info: 'TwinInvDeferCerts.emb_m1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m1_P4
/-- info: 'TwinInvDeferCerts.cert_m1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m1_P4
/-- info: 'TwinInvDeferCerts.cert_drop_m1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m1_P4
/-- info: 'TwinInvDeferCerts.sep_m1_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m1_P4
/-- info: 'TwinInvDeferCerts.m2_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.m2_rej
/-- info: 'TwinInvDeferCerts.ctx_m2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ctx_m2
/-- info: 'TwinInvDeferCerts.he_m2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.he_m2
/-- info: 'TwinInvDeferCerts.ha_m2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha_m2
/-- info: 'TwinInvDeferCerts.ha0_m2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha0_m2
/-- info: 'TwinInvDeferCerts.final_free_m2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.final_free_m2
/-- info: 'TwinInvDeferCerts.emb_m2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m2_P1
/-- info: 'TwinInvDeferCerts.cert_m2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m2_P1
/-- info: 'TwinInvDeferCerts.cert_drop_m2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m2_P1
/-- info: 'TwinInvDeferCerts.sep_m2_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m2_P1
/-- info: 'TwinInvDeferCerts.emb_m2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m2_P2
/-- info: 'TwinInvDeferCerts.cert_m2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m2_P2
/-- info: 'TwinInvDeferCerts.cert_drop_m2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m2_P2
/-- info: 'TwinInvDeferCerts.sep_m2_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m2_P2
/-- info: 'TwinInvDeferCerts.emb_m2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m2_P3
/-- info: 'TwinInvDeferCerts.cert_m2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m2_P3
/-- info: 'TwinInvDeferCerts.cert_drop_m2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m2_P3
/-- info: 'TwinInvDeferCerts.sep_m2_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m2_P3
/-- info: 'TwinInvDeferCerts.emb_m2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m2_P4
/-- info: 'TwinInvDeferCerts.cert_m2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m2_P4
/-- info: 'TwinInvDeferCerts.cert_drop_m2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m2_P4
/-- info: 'TwinInvDeferCerts.sep_m2_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m2_P4
/-- info: 'TwinInvDeferCerts.m3_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.m3_rej
/-- info: 'TwinInvDeferCerts.ctx_m3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ctx_m3
/-- info: 'TwinInvDeferCerts.he_m3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.he_m3
/-- info: 'TwinInvDeferCerts.ha_m3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha_m3
/-- info: 'TwinInvDeferCerts.ha0_m3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha0_m3
/-- info: 'TwinInvDeferCerts.final_free_m3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.final_free_m3
/-- info: 'TwinInvDeferCerts.emb_m3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m3_P1
/-- info: 'TwinInvDeferCerts.cert_m3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m3_P1
/-- info: 'TwinInvDeferCerts.cert_drop_m3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m3_P1
/-- info: 'TwinInvDeferCerts.sep_m3_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m3_P1
/-- info: 'TwinInvDeferCerts.emb_m3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m3_P2
/-- info: 'TwinInvDeferCerts.cert_m3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m3_P2
/-- info: 'TwinInvDeferCerts.cert_drop_m3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m3_P2
/-- info: 'TwinInvDeferCerts.sep_m3_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m3_P2
/-- info: 'TwinInvDeferCerts.emb_m3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m3_P3
/-- info: 'TwinInvDeferCerts.cert_m3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m3_P3
/-- info: 'TwinInvDeferCerts.cert_drop_m3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m3_P3
/-- info: 'TwinInvDeferCerts.sep_m3_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m3_P3
/-- info: 'TwinInvDeferCerts.emb_m3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m3_P4
/-- info: 'TwinInvDeferCerts.cert_m3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m3_P4
/-- info: 'TwinInvDeferCerts.cert_drop_m3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m3_P4
/-- info: 'TwinInvDeferCerts.sep_m3_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m3_P4
/-- info: 'TwinInvDeferCerts.m4_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.m4_rej
/-- info: 'TwinInvDeferCerts.ctx_m4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ctx_m4
/-- info: 'TwinInvDeferCerts.he_m4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.he_m4
/-- info: 'TwinInvDeferCerts.ha_m4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha_m4
/-- info: 'TwinInvDeferCerts.ha0_m4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha0_m4
/-- info: 'TwinInvDeferCerts.final_free_m4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.final_free_m4
/-- info: 'TwinInvDeferCerts.emb_m4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m4_P1
/-- info: 'TwinInvDeferCerts.cert_m4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m4_P1
/-- info: 'TwinInvDeferCerts.cert_drop_m4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m4_P1
/-- info: 'TwinInvDeferCerts.sep_m4_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m4_P1
/-- info: 'TwinInvDeferCerts.emb_m4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m4_P2
/-- info: 'TwinInvDeferCerts.cert_m4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m4_P2
/-- info: 'TwinInvDeferCerts.cert_drop_m4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m4_P2
/-- info: 'TwinInvDeferCerts.sep_m4_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m4_P2
/-- info: 'TwinInvDeferCerts.emb_m4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m4_P3
/-- info: 'TwinInvDeferCerts.cert_m4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m4_P3
/-- info: 'TwinInvDeferCerts.cert_drop_m4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m4_P3
/-- info: 'TwinInvDeferCerts.sep_m4_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m4_P3
/-- info: 'TwinInvDeferCerts.emb_m4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m4_P4
/-- info: 'TwinInvDeferCerts.cert_m4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m4_P4
/-- info: 'TwinInvDeferCerts.cert_drop_m4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m4_P4
/-- info: 'TwinInvDeferCerts.sep_m4_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m4_P4
/-- info: 'TwinInvDeferCerts.m5_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.m5_rej
/-- info: 'TwinInvDeferCerts.ctx_m5' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ctx_m5
/-- info: 'TwinInvDeferCerts.he_m5' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.he_m5
/-- info: 'TwinInvDeferCerts.ha_m5' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha_m5
/-- info: 'TwinInvDeferCerts.ha0_m5' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha0_m5
/-- info: 'TwinInvDeferCerts.final_free_m5' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.final_free_m5
/-- info: 'TwinInvDeferCerts.emb_m5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m5_P1
/-- info: 'TwinInvDeferCerts.cert_m5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m5_P1
/-- info: 'TwinInvDeferCerts.cert_drop_m5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m5_P1
/-- info: 'TwinInvDeferCerts.sep_m5_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m5_P1
/-- info: 'TwinInvDeferCerts.emb_m5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m5_P2
/-- info: 'TwinInvDeferCerts.cert_m5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m5_P2
/-- info: 'TwinInvDeferCerts.cert_drop_m5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m5_P2
/-- info: 'TwinInvDeferCerts.sep_m5_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m5_P2
/-- info: 'TwinInvDeferCerts.emb_m5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m5_P3
/-- info: 'TwinInvDeferCerts.cert_m5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m5_P3
/-- info: 'TwinInvDeferCerts.cert_drop_m5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m5_P3
/-- info: 'TwinInvDeferCerts.sep_m5_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m5_P3
/-- info: 'TwinInvDeferCerts.emb_m5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m5_P4
/-- info: 'TwinInvDeferCerts.cert_m5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m5_P4
/-- info: 'TwinInvDeferCerts.cert_drop_m5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m5_P4
/-- info: 'TwinInvDeferCerts.sep_m5_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m5_P4
/-- info: 'TwinInvDeferCerts.m6_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.m6_rej
/-- info: 'TwinInvDeferCerts.ctx_m6' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ctx_m6
/-- info: 'TwinInvDeferCerts.he_m6' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.he_m6
/-- info: 'TwinInvDeferCerts.ha_m6' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha_m6
/-- info: 'TwinInvDeferCerts.ha0_m6' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha0_m6
/-- info: 'TwinInvDeferCerts.final_free_m6' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.final_free_m6
/-- info: 'TwinInvDeferCerts.emb_m6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m6_P1
/-- info: 'TwinInvDeferCerts.cert_m6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m6_P1
/-- info: 'TwinInvDeferCerts.cert_drop_m6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m6_P1
/-- info: 'TwinInvDeferCerts.sep_m6_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m6_P1
/-- info: 'TwinInvDeferCerts.emb_m6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m6_P2
/-- info: 'TwinInvDeferCerts.cert_m6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m6_P2
/-- info: 'TwinInvDeferCerts.cert_drop_m6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m6_P2
/-- info: 'TwinInvDeferCerts.sep_m6_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m6_P2
/-- info: 'TwinInvDeferCerts.emb_m6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m6_P3
/-- info: 'TwinInvDeferCerts.cert_m6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m6_P3
/-- info: 'TwinInvDeferCerts.cert_drop_m6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m6_P3
/-- info: 'TwinInvDeferCerts.sep_m6_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m6_P3
/-- info: 'TwinInvDeferCerts.emb_m6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m6_P4
/-- info: 'TwinInvDeferCerts.cert_m6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m6_P4
/-- info: 'TwinInvDeferCerts.cert_drop_m6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m6_P4
/-- info: 'TwinInvDeferCerts.sep_m6_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m6_P4
/-- info: 'TwinInvDeferCerts.m7_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.m7_rej
/-- info: 'TwinInvDeferCerts.ctx_m7' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ctx_m7
/-- info: 'TwinInvDeferCerts.he_m7' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.he_m7
/-- info: 'TwinInvDeferCerts.ha_m7' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha_m7
/-- info: 'TwinInvDeferCerts.ha0_m7' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha0_m7
/-- info: 'TwinInvDeferCerts.final_free_m7' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.final_free_m7
/-- info: 'TwinInvDeferCerts.emb_m7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m7_P1
/-- info: 'TwinInvDeferCerts.cert_m7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m7_P1
/-- info: 'TwinInvDeferCerts.cert_drop_m7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m7_P1
/-- info: 'TwinInvDeferCerts.sep_m7_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m7_P1
/-- info: 'TwinInvDeferCerts.emb_m7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m7_P2
/-- info: 'TwinInvDeferCerts.cert_m7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m7_P2
/-- info: 'TwinInvDeferCerts.cert_drop_m7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m7_P2
/-- info: 'TwinInvDeferCerts.sep_m7_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m7_P2
/-- info: 'TwinInvDeferCerts.emb_m7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m7_P3
/-- info: 'TwinInvDeferCerts.cert_m7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m7_P3
/-- info: 'TwinInvDeferCerts.cert_drop_m7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m7_P3
/-- info: 'TwinInvDeferCerts.sep_m7_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m7_P3
/-- info: 'TwinInvDeferCerts.emb_m7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m7_P4
/-- info: 'TwinInvDeferCerts.cert_m7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m7_P4
/-- info: 'TwinInvDeferCerts.cert_drop_m7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m7_P4
/-- info: 'TwinInvDeferCerts.sep_m7_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m7_P4
/-- info: 'TwinInvDeferCerts.m8_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.m8_rej
/-- info: 'TwinInvDeferCerts.ctx_m8' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ctx_m8
/-- info: 'TwinInvDeferCerts.he_m8' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.he_m8
/-- info: 'TwinInvDeferCerts.ha_m8' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha_m8
/-- info: 'TwinInvDeferCerts.ha0_m8' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha0_m8
/-- info: 'TwinInvDeferCerts.final_free_m8' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.final_free_m8
/-- info: 'TwinInvDeferCerts.emb_m8_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m8_P1
/-- info: 'TwinInvDeferCerts.cert_m8_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m8_P1
/-- info: 'TwinInvDeferCerts.cert_drop_m8_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m8_P1
/-- info: 'TwinInvDeferCerts.sep_m8_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m8_P1
/-- info: 'TwinInvDeferCerts.emb_m8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m8_P2
/-- info: 'TwinInvDeferCerts.cert_m8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m8_P2
/-- info: 'TwinInvDeferCerts.cert_drop_m8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m8_P2
/-- info: 'TwinInvDeferCerts.sep_m8_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m8_P2
/-- info: 'TwinInvDeferCerts.emb_m8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m8_P3
/-- info: 'TwinInvDeferCerts.cert_m8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m8_P3
/-- info: 'TwinInvDeferCerts.cert_drop_m8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m8_P3
/-- info: 'TwinInvDeferCerts.sep_m8_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m8_P3
/-- info: 'TwinInvDeferCerts.emb_m8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m8_P4
/-- info: 'TwinInvDeferCerts.cert_m8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m8_P4
/-- info: 'TwinInvDeferCerts.cert_drop_m8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m8_P4
/-- info: 'TwinInvDeferCerts.sep_m8_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m8_P4
/-- info: 'TwinInvDeferCerts.m9_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.m9_rej
/-- info: 'TwinInvDeferCerts.ctx_m9' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ctx_m9
/-- info: 'TwinInvDeferCerts.he_m9' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.he_m9
/-- info: 'TwinInvDeferCerts.ha_m9' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha_m9
/-- info: 'TwinInvDeferCerts.ha0_m9' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha0_m9
/-- info: 'TwinInvDeferCerts.final_free_m9' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.final_free_m9
/-- info: 'TwinInvDeferCerts.emb_m9_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m9_P1
/-- info: 'TwinInvDeferCerts.cert_m9_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m9_P1
/-- info: 'TwinInvDeferCerts.cert_drop_m9_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m9_P1
/-- info: 'TwinInvDeferCerts.sep_m9_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m9_P1
/-- info: 'TwinInvDeferCerts.emb_m9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m9_P2
/-- info: 'TwinInvDeferCerts.cert_m9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m9_P2
/-- info: 'TwinInvDeferCerts.cert_drop_m9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m9_P2
/-- info: 'TwinInvDeferCerts.sep_m9_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m9_P2
/-- info: 'TwinInvDeferCerts.emb_m9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m9_P3
/-- info: 'TwinInvDeferCerts.cert_m9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m9_P3
/-- info: 'TwinInvDeferCerts.cert_drop_m9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m9_P3
/-- info: 'TwinInvDeferCerts.sep_m9_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m9_P3
/-- info: 'TwinInvDeferCerts.emb_m9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_m9_P4
/-- info: 'TwinInvDeferCerts.cert_m9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_m9_P4
/-- info: 'TwinInvDeferCerts.cert_drop_m9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_m9_P4
/-- info: 'TwinInvDeferCerts.sep_m9_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_m9_P4
/-- info: 'TwinInvDeferCerts.t3_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.t3_rej
/-- info: 'TwinInvDeferCerts.ctx_t3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ctx_t3
/-- info: 'TwinInvDeferCerts.he_t3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.he_t3
/-- info: 'TwinInvDeferCerts.ha_t3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha_t3
/-- info: 'TwinInvDeferCerts.ha0_t3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinInvDeferCerts.ha0_t3
/-- info: 'TwinInvDeferCerts.final_free_t3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.final_free_t3
/-- info: 'TwinInvDeferCerts.emb_t3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_t3_P1
/-- info: 'TwinInvDeferCerts.cert_t3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_t3_P1
/-- info: 'TwinInvDeferCerts.cert_drop_t3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_t3_P1
/-- info: 'TwinInvDeferCerts.sep_t3_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_t3_P1
/-- info: 'TwinInvDeferCerts.emb_t3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_t3_P2
/-- info: 'TwinInvDeferCerts.cert_t3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_t3_P2
/-- info: 'TwinInvDeferCerts.cert_drop_t3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_t3_P2
/-- info: 'TwinInvDeferCerts.sep_t3_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_t3_P2
/-- info: 'TwinInvDeferCerts.emb_t3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_t3_P3
/-- info: 'TwinInvDeferCerts.cert_t3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_t3_P3
/-- info: 'TwinInvDeferCerts.cert_drop_t3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_t3_P3
/-- info: 'TwinInvDeferCerts.sep_t3_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_t3_P3
/-- info: 'TwinInvDeferCerts.emb_t3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.emb_t3_P4
/-- info: 'TwinInvDeferCerts.cert_t3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_t3_P4
/-- info: 'TwinInvDeferCerts.cert_drop_t3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinInvDeferCerts.cert_drop_t3_P4
/-- info: 'TwinInvDeferCerts.sep_t3_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinInvDeferCerts.sep_t3_P4

-- Stage 530: t₃ of the deferred separations is Stage 528's t₃ (the invariant certificate `TwinInvCerts.t3_noCert`).
theorem Stage530.t3_link : TwinInvDeferCerts.t3 = TwinInvCerts.t3 := rfl
/-- info: 'Stage530.t3_link' does not depend on any axioms -/
#guard_msgs in #print axioms Stage530.t3_link

-- Stage 530: the R68 §1.3 obstruction in the kernel (`TwinInvariantObstr.lean`: `no_route_of_yrule`, `no_elimSep`,
-- `no_elimSep_of_obstrOK`) and five blocked (member, pair) instances with controls (`TwinInvariantObstrCerts.lean`,
-- generated by `probes/stage530_obstrcert.py`); every theorem pinned.
/-- info: 'TwinObstr.stH_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstr.stH_map
/-- info: 'TwinObstr.headOkH_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstr.headOkH_map
/-- info: 'TwinObstr.anchoredH_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstr.anchoredH_map
/-- info: 'TwinObstr.rhH_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstr.rhH_map
/-- info: 'TwinObstr.ySpineH_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstr.ySpineH_map
/-- info: 'TwinObstr.spineC_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstr.spineC_map
/-- info: 'TwinObstr.nodeAtH_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstr.nodeAtH_map
/-- info: 'TwinObstr.tokH_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstr.tokH_map
/-- info: 'TwinObstr.extractH_map' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstr.extractH_map
/-- info: 'TwinObstr.toY_erase' does not depend on any axioms -/
#guard_msgs in #print axioms TwinObstr.toY_erase
/-- info: 'TwinObstr.R_of_routeH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstr.R_of_routeH
/-- info: 'TwinObstr.Step.subst2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinObstr.Step.subst2
/-- info: 'TwinObstr.Steps.subst2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinObstr.Steps.subst2
/-- info: 'TwinObstr.runs_subst2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstr.runs_subst2
/-- info: 'TwinObstr.no_route_of_yrule' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstr.no_route_of_yrule
/-- info: 'TwinObstr.no_elimSep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstr.no_elimSep
/-- info: 'TwinObstr.yRule_of_yRuleOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstr.yRule_of_yRuleOK
/-- info: 'TwinObstr.no_elimSep_of_obstrOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstr.no_elimSep_of_obstrOK
/-- info: 'TwinObstr.toY_of_toCtx' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstr.toY_of_toCtx
/-- info: 'TwinObstr.no_elimSep_of_obstrOK_ctx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstr.no_elimSep_of_obstrOK_ctx
/-- info: 'TwinObstrCerts.emb_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.emb_P1
/-- info: 'TwinObstrCerts.emb_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.emb_P2
/-- info: 'TwinObstrCerts.emb_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.emb_P3
/-- info: 'TwinObstrCerts.emb_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.emb_P4
/-- info: 'TwinObstrCerts.b1_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.b1_rej
/-- info: 'TwinObstrCerts.ctx_b1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinObstrCerts.ctx_b1
/-- info: 'TwinObstrCerts.b5_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.b5_rej
/-- info: 'TwinObstrCerts.ctx_b5' does not depend on any axioms -/
#guard_msgs in #print axioms TwinObstrCerts.ctx_b5
/-- info: 'TwinObstrCerts.b6_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.b6_rej
/-- info: 'TwinObstrCerts.ctx_b6' does not depend on any axioms -/
#guard_msgs in #print axioms TwinObstrCerts.ctx_b6
/-- info: 'TwinObstrCerts.ctx_t1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinObstrCerts.ctx_t1
/-- info: 'TwinObstrCerts.ok_b1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.ok_b1_P1
/-- info: 'TwinObstrCerts.blocked_b1_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstrCerts.blocked_b1_P1
/-- info: 'TwinObstrCerts.noDefer_b1_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstrCerts.noDefer_b1_P1
/-- info: 'TwinObstrCerts.ok_b1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.ok_b1_P3
/-- info: 'TwinObstrCerts.blocked_b1_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstrCerts.blocked_b1_P3
/-- info: 'TwinObstrCerts.noDefer_b1_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstrCerts.noDefer_b1_P3
/-- info: 'TwinObstrCerts.ok_b1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.ok_b1_P4
/-- info: 'TwinObstrCerts.blocked_b1_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstrCerts.blocked_b1_P4
/-- info: 'TwinObstrCerts.noDefer_b1_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstrCerts.noDefer_b1_P4
/-- info: 'TwinObstrCerts.ok_b5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.ok_b5_P3
/-- info: 'TwinObstrCerts.blocked_b5_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstrCerts.blocked_b5_P3
/-- info: 'TwinObstrCerts.noDefer_b5_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstrCerts.noDefer_b5_P3
/-- info: 'TwinObstrCerts.ok_b6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.ok_b6_P2
/-- info: 'TwinObstrCerts.blocked_b6_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstrCerts.blocked_b6_P2
/-- info: 'TwinObstrCerts.noDefer_b6_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinObstrCerts.noDefer_b6_P2
/-- info: 'TwinObstrCerts.noy_closed' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.noy_closed
/-- info: 'TwinObstrCerts.noy_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.noy_fails
/-- info: 'TwinObstrCerts.pos_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.pos_fails
/-- info: 'TwinObstrCerts.elimSep_m6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinObstrCerts.elimSep_m6_P3

/-- info: 'TwinPP.hasY_ofT' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.hasY_ofT
/-- info: 'TwinPP.sub_of_hasY' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.sub_of_hasY
/-- info: 'TwinPP.ofT_inj' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.ofT_inj
/-- info: 'TwinPP.sub_eq_S' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.sub_eq_S
/-- info: 'TwinPP.sub_eq_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.sub_eq_app
/-- info: 'TwinPP.GSub.app_inv' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.GSub.app_inv
/-- info: 'TwinPP.gsub_sub' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.gsub_sub
/-- info: 'TwinPP.subterm_of_gsub' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.subterm_of_gsub
/-- info: 'TwinPP.ofT_step' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.ofT_step
/-- info: 'TwinPP.ofT_steps' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.ofT_steps
/-- info: 'TwinPP.ofT_eq_S' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.ofT_eq_S
/-- info: 'TwinPP.ofT_eq_app' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.ofT_eq_app
/-- info: 'TwinPP.step_of_ofT' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.step_of_ofT
/-- info: 'TwinPP.normal_ofT' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.normal_ofT
/-- info: 'TwinPP.ofT_fill' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.ofT_fill
/-- info: 'TwinPP.kfree_fill' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.kfree_fill
/-- info: 'TwinPP.expose' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.expose
/-- info: 'TwinPP.lift_redex' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.lift_redex
/-- info: 'TwinPP.lift_step' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.lift_step
/-- info: 'TwinPP.lift_steps' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.lift_steps
/-- info: 'TwinPP.lemmaL' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.lemmaL
/-- info: 'TwinPP.leafL' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.leafL
/-- info: 'TwinPP.leafR' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.leafR
/-- info: 'TwinPP.lemmaJ' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.lemmaJ
/-- info: 'TwinPP.lt_of_mem_look' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPP.lt_of_mem_look
/-- info: 'TwinPP.covers_look' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.covers_look
/-- info: 'TwinPP.covers_of_coverOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.covers_of_coverOK
/-- info: 'TwinPP.pairClosedF_eq' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.pairClosedF_eq
/-- info: 'TwinPP.closedOn_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPP.closedOn_append
/-- info: 'TwinPP.pairOKF_intro' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPP.pairOKF_intro
/-- info: 'TwinPP.runStates_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.runStates_complete
/-- info: 'TwinPP.closed_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.closed_app
/-- info: 'TwinPP.inR_of_PRunsF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.inR_of_PRunsF
/-- info: 'TwinPP.pairOKF_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.pairOKF_sound
/-- info: 'TwinPP.pairOKR_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.pairOKR_sound
/-- info: 'TwinPP.psubB_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPP.psubB_iff
/-- info: 'TwinPP.not_subterm' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.not_subterm
/-- info: 'TwinPP.sides_of_sidesOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.sides_of_sidesOK
/-- info: 'TwinPP.not_joinable_of_noPRuns' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPP.not_joinable_of_noPRuns
/-- info: 'TwinPP.not_joinable_of_pairOKR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.not_joinable_of_pairOKR
/-- info: 'TwinPP.not_joinable_of_pairOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.not_joinable_of_pairOK
/-- info: 'TwinPP.not_joinable_of_checks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.not_joinable_of_checks
/-- info: 'TwinPP.not_joinable_of_ppOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.not_joinable_of_ppOK
/-- info: 'TwinPP.diag_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.diag_mem
/-- info: 'TwinPP.yy_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.yy_root
/-- info: 'TwinPP.pure_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.pure_mem
/-- info: 'TwinPP.no_pairOKF_of_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.no_pairOKF_of_pure
/-- info: 'TwinPP.no_pairOKR_of_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPP.no_pairOKR_of_pure
/-- info: 'TwinPPCerts.sides_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.sides_P1
/-- info: 'TwinPPCerts.pair_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.pair_P1
/-- info: 'TwinPPCerts.sides_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.sides_P2
/-- info: 'TwinPPCerts.pair_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.pair_P2
/-- info: 'TwinPPCerts.sides_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.sides_P3
/-- info: 'TwinPPCerts.pair_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.pair_P3
/-- info: 'TwinPPCerts.sides_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.sides_P4
/-- info: 'TwinPPCerts.pair_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.pair_P4
/-- info: 'TwinPPCerts.ctx_b1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.ctx_b1
/-- info: 'TwinPPCerts.b1_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.b1_rej
/-- info: 'TwinPPCerts.ctx_b2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.ctx_b2
/-- info: 'TwinPPCerts.b2_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.b2_rej
/-- info: 'TwinPPCerts.ctx_b3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.ctx_b3
/-- info: 'TwinPPCerts.b3_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.b3_rej
/-- info: 'TwinPPCerts.ctx_b4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.ctx_b4
/-- info: 'TwinPPCerts.b4_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.b4_rej
/-- info: 'TwinPPCerts.ctx_b5' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.ctx_b5
/-- info: 'TwinPPCerts.b5_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.b5_rej
/-- info: 'TwinPPCerts.ctx_b6' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.ctx_b6
/-- info: 'TwinPPCerts.b6_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.b6_rej
/-- info: 'TwinPPCerts.ctx_b7' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.ctx_b7
/-- info: 'TwinPPCerts.b7_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.b7_rej
/-- info: 'TwinPPCerts.ctx_b8' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.ctx_b8
/-- info: 'TwinPPCerts.b8_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.b8_rej
/-- info: 'TwinPPCerts.ctx_b9' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.ctx_b9
/-- info: 'TwinPPCerts.b9_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.b9_rej
/-- info: 'TwinPPCerts.ctx_b10' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.ctx_b10
/-- info: 'TwinPPCerts.b10_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.b10_rej
/-- info: 'TwinPPCerts.acc_yS_acc' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.acc_yS_acc
/-- info: 'TwinPPCerts.acc_yS_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.acc_yS_fails
/-- info: 'TwinPPCerts.acc_yS_noPP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.acc_yS_noPP
/-- info: 'TwinPPCerts.acc_SSyS_acc' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.acc_SSyS_acc
/-- info: 'TwinPPCerts.acc_SSyS_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.acc_SSyS_fails
/-- info: 'TwinPPCerts.acc_SSyS_noPP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.acc_SSyS_noPP
/-- info: 'TwinPPCerts.noy_fails' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.noy_fails
/-- info: 'TwinPPCerts.ctx_t1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.ctx_t1
/-- info: 'TwinPPCerts.mem_pos_t1_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_pos_t1_P3
/-- info: 'TwinPPCerts.closed_pos_t1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_pos_t1_P3
/-- info: 'TwinPPCerts.y1_pos_t1_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_pos_t1_P3
/-- info: 'TwinPPCerts.y2_pos_t1_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_pos_t1_P3
/-- info: 'TwinPPCerts.cover_pos_t1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_pos_t1_P3
/-- info: 'TwinPPCerts.seeds_pos_t1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_pos_t1_P3
/-- info: 'TwinPPCerts.range_pos_t1_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_pos_t1_P3
/-- info: 'TwinPPCerts.cl0_pos_t1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_pos_t1_P3
/-- info: 'TwinPPCerts.pp_pos_t1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_pos_t1_P3
/-- info: 'TwinPPCerts.pos_sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.pos_sep
/-- info: 'TwinPPCerts.mem_b1_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b1_P1
/-- info: 'TwinPPCerts.closed_b1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b1_P1
/-- info: 'TwinPPCerts.y1_b1_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b1_P1
/-- info: 'TwinPPCerts.y2_b1_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b1_P1
/-- info: 'TwinPPCerts.cover_b1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b1_P1
/-- info: 'TwinPPCerts.seeds_b1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b1_P1
/-- info: 'TwinPPCerts.range_b1_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b1_P1
/-- info: 'TwinPPCerts.cl0_b1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b1_P1
/-- info: 'TwinPPCerts.pp_b1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b1_P1
/-- info: 'TwinPPCerts.sep_b1_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b1_P1
/-- info: 'TwinPPCerts.mem_b1_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b1_P2
/-- info: 'TwinPPCerts.closed_b1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b1_P2
/-- info: 'TwinPPCerts.y1_b1_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b1_P2
/-- info: 'TwinPPCerts.y2_b1_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b1_P2
/-- info: 'TwinPPCerts.cover_b1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b1_P2
/-- info: 'TwinPPCerts.seeds_b1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b1_P2
/-- info: 'TwinPPCerts.range_b1_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b1_P2
/-- info: 'TwinPPCerts.cl0_b1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b1_P2
/-- info: 'TwinPPCerts.pp_b1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b1_P2
/-- info: 'TwinPPCerts.sep_b1_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b1_P2
/-- info: 'TwinPPCerts.mem_b1_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b1_P3
/-- info: 'TwinPPCerts.closed_b1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b1_P3
/-- info: 'TwinPPCerts.y1_b1_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b1_P3
/-- info: 'TwinPPCerts.y2_b1_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b1_P3
/-- info: 'TwinPPCerts.cover_b1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b1_P3
/-- info: 'TwinPPCerts.seeds_b1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b1_P3
/-- info: 'TwinPPCerts.range_b1_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b1_P3
/-- info: 'TwinPPCerts.cl0_b1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b1_P3
/-- info: 'TwinPPCerts.pp_b1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b1_P3
/-- info: 'TwinPPCerts.sep_b1_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b1_P3
/-- info: 'TwinPPCerts.yy_b1_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.yy_b1_P3
/-- info: 'TwinPPCerts.yy_b1_P3_seed' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.yy_b1_P3_seed
/-- info: 'TwinPPCerts.mem_b1_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b1_P4
/-- info: 'TwinPPCerts.closed_b1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b1_P4
/-- info: 'TwinPPCerts.y1_b1_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b1_P4
/-- info: 'TwinPPCerts.y2_b1_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b1_P4
/-- info: 'TwinPPCerts.cover_b1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b1_P4
/-- info: 'TwinPPCerts.seeds_b1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b1_P4
/-- info: 'TwinPPCerts.range_b1_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b1_P4
/-- info: 'TwinPPCerts.cl0_b1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b1_P4
/-- info: 'TwinPPCerts.pp_b1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b1_P4
/-- info: 'TwinPPCerts.sep_b1_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b1_P4
/-- info: 'TwinPPCerts.mem_b2_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b2_P1
/-- info: 'TwinPPCerts.closed_b2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b2_P1
/-- info: 'TwinPPCerts.y1_b2_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b2_P1
/-- info: 'TwinPPCerts.y2_b2_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b2_P1
/-- info: 'TwinPPCerts.cover_b2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b2_P1
/-- info: 'TwinPPCerts.seeds_b2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b2_P1
/-- info: 'TwinPPCerts.range_b2_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b2_P1
/-- info: 'TwinPPCerts.cl0_b2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b2_P1
/-- info: 'TwinPPCerts.pp_b2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b2_P1
/-- info: 'TwinPPCerts.sep_b2_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b2_P1
/-- info: 'TwinPPCerts.mem_b2_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b2_P2
/-- info: 'TwinPPCerts.closed_b2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b2_P2
/-- info: 'TwinPPCerts.y1_b2_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b2_P2
/-- info: 'TwinPPCerts.y2_b2_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b2_P2
/-- info: 'TwinPPCerts.cover_b2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b2_P2
/-- info: 'TwinPPCerts.seeds_b2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b2_P2
/-- info: 'TwinPPCerts.range_b2_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b2_P2
/-- info: 'TwinPPCerts.cl0_b2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b2_P2
/-- info: 'TwinPPCerts.pp_b2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b2_P2
/-- info: 'TwinPPCerts.sep_b2_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b2_P2
/-- info: 'TwinPPCerts.mem_b2_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b2_P3
/-- info: 'TwinPPCerts.closed_b2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b2_P3
/-- info: 'TwinPPCerts.y1_b2_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b2_P3
/-- info: 'TwinPPCerts.y2_b2_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b2_P3
/-- info: 'TwinPPCerts.cover_b2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b2_P3
/-- info: 'TwinPPCerts.seeds_b2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b2_P3
/-- info: 'TwinPPCerts.range_b2_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b2_P3
/-- info: 'TwinPPCerts.cl0_b2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b2_P3
/-- info: 'TwinPPCerts.pp_b2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b2_P3
/-- info: 'TwinPPCerts.sep_b2_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b2_P3
/-- info: 'TwinPPCerts.mem_b2_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b2_P4
/-- info: 'TwinPPCerts.closed_b2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b2_P4
/-- info: 'TwinPPCerts.y1_b2_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b2_P4
/-- info: 'TwinPPCerts.y2_b2_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b2_P4
/-- info: 'TwinPPCerts.cover_b2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b2_P4
/-- info: 'TwinPPCerts.seeds_b2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b2_P4
/-- info: 'TwinPPCerts.range_b2_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b2_P4
/-- info: 'TwinPPCerts.cl0_b2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b2_P4
/-- info: 'TwinPPCerts.pp_b2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b2_P4
/-- info: 'TwinPPCerts.sep_b2_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b2_P4
/-- info: 'TwinPPCerts.mem_b3_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b3_P1
/-- info: 'TwinPPCerts.closed_b3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b3_P1
/-- info: 'TwinPPCerts.y1_b3_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b3_P1
/-- info: 'TwinPPCerts.y2_b3_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b3_P1
/-- info: 'TwinPPCerts.cover_b3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b3_P1
/-- info: 'TwinPPCerts.seeds_b3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b3_P1
/-- info: 'TwinPPCerts.range_b3_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b3_P1
/-- info: 'TwinPPCerts.cl0_b3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b3_P1
/-- info: 'TwinPPCerts.pp_b3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b3_P1
/-- info: 'TwinPPCerts.sep_b3_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b3_P1
/-- info: 'TwinPPCerts.mem_b3_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b3_P2
/-- info: 'TwinPPCerts.closed_b3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b3_P2
/-- info: 'TwinPPCerts.y1_b3_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b3_P2
/-- info: 'TwinPPCerts.y2_b3_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b3_P2
/-- info: 'TwinPPCerts.cover_b3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b3_P2
/-- info: 'TwinPPCerts.seeds_b3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b3_P2
/-- info: 'TwinPPCerts.range_b3_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b3_P2
/-- info: 'TwinPPCerts.cl0_b3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b3_P2
/-- info: 'TwinPPCerts.pp_b3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b3_P2
/-- info: 'TwinPPCerts.sep_b3_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b3_P2
/-- info: 'TwinPPCerts.mem_b3_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b3_P3
/-- info: 'TwinPPCerts.closed_b3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b3_P3
/-- info: 'TwinPPCerts.y1_b3_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b3_P3
/-- info: 'TwinPPCerts.y2_b3_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b3_P3
/-- info: 'TwinPPCerts.cover_b3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b3_P3
/-- info: 'TwinPPCerts.seeds_b3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b3_P3
/-- info: 'TwinPPCerts.range_b3_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b3_P3
/-- info: 'TwinPPCerts.cl0_b3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b3_P3
/-- info: 'TwinPPCerts.pp_b3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b3_P3
/-- info: 'TwinPPCerts.sep_b3_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b3_P3
/-- info: 'TwinPPCerts.mem_b3_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b3_P4
/-- info: 'TwinPPCerts.closed_b3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b3_P4
/-- info: 'TwinPPCerts.y1_b3_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b3_P4
/-- info: 'TwinPPCerts.y2_b3_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b3_P4
/-- info: 'TwinPPCerts.cover_b3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b3_P4
/-- info: 'TwinPPCerts.seeds_b3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b3_P4
/-- info: 'TwinPPCerts.range_b3_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b3_P4
/-- info: 'TwinPPCerts.cl0_b3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b3_P4
/-- info: 'TwinPPCerts.pp_b3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b3_P4
/-- info: 'TwinPPCerts.sep_b3_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b3_P4
/-- info: 'TwinPPCerts.mem_b4_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b4_P1
/-- info: 'TwinPPCerts.closed_b4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b4_P1
/-- info: 'TwinPPCerts.y1_b4_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b4_P1
/-- info: 'TwinPPCerts.y2_b4_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b4_P1
/-- info: 'TwinPPCerts.cover_b4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b4_P1
/-- info: 'TwinPPCerts.seeds_b4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b4_P1
/-- info: 'TwinPPCerts.range_b4_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b4_P1
/-- info: 'TwinPPCerts.cl0_b4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b4_P1
/-- info: 'TwinPPCerts.pp_b4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b4_P1
/-- info: 'TwinPPCerts.sep_b4_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b4_P1
/-- info: 'TwinPPCerts.mem_b4_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b4_P2
/-- info: 'TwinPPCerts.closed_b4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b4_P2
/-- info: 'TwinPPCerts.y1_b4_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b4_P2
/-- info: 'TwinPPCerts.y2_b4_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b4_P2
/-- info: 'TwinPPCerts.cover_b4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b4_P2
/-- info: 'TwinPPCerts.seeds_b4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b4_P2
/-- info: 'TwinPPCerts.range_b4_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b4_P2
/-- info: 'TwinPPCerts.cl0_b4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b4_P2
/-- info: 'TwinPPCerts.pp_b4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b4_P2
/-- info: 'TwinPPCerts.sep_b4_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b4_P2
/-- info: 'TwinPPCerts.mem_b4_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b4_P3
/-- info: 'TwinPPCerts.closed_b4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b4_P3
/-- info: 'TwinPPCerts.y1_b4_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b4_P3
/-- info: 'TwinPPCerts.y2_b4_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b4_P3
/-- info: 'TwinPPCerts.cover_b4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b4_P3
/-- info: 'TwinPPCerts.seeds_b4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b4_P3
/-- info: 'TwinPPCerts.range_b4_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b4_P3
/-- info: 'TwinPPCerts.cl0_b4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b4_P3
/-- info: 'TwinPPCerts.pp_b4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b4_P3
/-- info: 'TwinPPCerts.sep_b4_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b4_P3
/-- info: 'TwinPPCerts.mem_b4_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b4_P4
/-- info: 'TwinPPCerts.closed_b4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b4_P4
/-- info: 'TwinPPCerts.y1_b4_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b4_P4
/-- info: 'TwinPPCerts.y2_b4_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b4_P4
/-- info: 'TwinPPCerts.cover_b4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b4_P4
/-- info: 'TwinPPCerts.seeds_b4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b4_P4
/-- info: 'TwinPPCerts.range_b4_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b4_P4
/-- info: 'TwinPPCerts.cl0_b4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b4_P4
/-- info: 'TwinPPCerts.pp_b4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b4_P4
/-- info: 'TwinPPCerts.sep_b4_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b4_P4
/-- info: 'TwinPPCerts.mem_b5_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b5_P1
/-- info: 'TwinPPCerts.closed_b5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b5_P1
/-- info: 'TwinPPCerts.y1_b5_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b5_P1
/-- info: 'TwinPPCerts.y2_b5_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b5_P1
/-- info: 'TwinPPCerts.cover_b5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b5_P1
/-- info: 'TwinPPCerts.seeds_b5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b5_P1
/-- info: 'TwinPPCerts.range_b5_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b5_P1
/-- info: 'TwinPPCerts.cl0_b5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b5_P1
/-- info: 'TwinPPCerts.pp_b5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b5_P1
/-- info: 'TwinPPCerts.sep_b5_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b5_P1
/-- info: 'TwinPPCerts.mem_b5_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b5_P2
/-- info: 'TwinPPCerts.closed_b5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b5_P2
/-- info: 'TwinPPCerts.y1_b5_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b5_P2
/-- info: 'TwinPPCerts.y2_b5_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b5_P2
/-- info: 'TwinPPCerts.cover_b5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b5_P2
/-- info: 'TwinPPCerts.seeds_b5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b5_P2
/-- info: 'TwinPPCerts.range_b5_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b5_P2
/-- info: 'TwinPPCerts.cl0_b5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b5_P2
/-- info: 'TwinPPCerts.pp_b5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b5_P2
/-- info: 'TwinPPCerts.sep_b5_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b5_P2
/-- info: 'TwinPPCerts.mem_b5_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b5_P3
/-- info: 'TwinPPCerts.closed_b5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b5_P3
/-- info: 'TwinPPCerts.y1_b5_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b5_P3
/-- info: 'TwinPPCerts.y2_b5_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b5_P3
/-- info: 'TwinPPCerts.cover_b5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b5_P3
/-- info: 'TwinPPCerts.seeds_b5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b5_P3
/-- info: 'TwinPPCerts.range_b5_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b5_P3
/-- info: 'TwinPPCerts.cl0_b5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b5_P3
/-- info: 'TwinPPCerts.pp_b5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b5_P3
/-- info: 'TwinPPCerts.sep_b5_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b5_P3
/-- info: 'TwinPPCerts.mem_b5_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b5_P4
/-- info: 'TwinPPCerts.closed_b5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b5_P4
/-- info: 'TwinPPCerts.y1_b5_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b5_P4
/-- info: 'TwinPPCerts.y2_b5_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b5_P4
/-- info: 'TwinPPCerts.cover_b5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b5_P4
/-- info: 'TwinPPCerts.seeds_b5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b5_P4
/-- info: 'TwinPPCerts.range_b5_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b5_P4
/-- info: 'TwinPPCerts.cl0_b5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b5_P4
/-- info: 'TwinPPCerts.pp_b5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b5_P4
/-- info: 'TwinPPCerts.sep_b5_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b5_P4
/-- info: 'TwinPPCerts.mem_b6_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b6_P1
/-- info: 'TwinPPCerts.closed_b6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b6_P1
/-- info: 'TwinPPCerts.y1_b6_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b6_P1
/-- info: 'TwinPPCerts.y2_b6_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b6_P1
/-- info: 'TwinPPCerts.cover_b6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b6_P1
/-- info: 'TwinPPCerts.seeds_b6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b6_P1
/-- info: 'TwinPPCerts.range_b6_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b6_P1
/-- info: 'TwinPPCerts.cl0_b6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b6_P1
/-- info: 'TwinPPCerts.pp_b6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b6_P1
/-- info: 'TwinPPCerts.sep_b6_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b6_P1
/-- info: 'TwinPPCerts.mem_b6_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b6_P2
/-- info: 'TwinPPCerts.closed_b6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b6_P2
/-- info: 'TwinPPCerts.y1_b6_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b6_P2
/-- info: 'TwinPPCerts.y2_b6_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b6_P2
/-- info: 'TwinPPCerts.cover_b6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b6_P2
/-- info: 'TwinPPCerts.seeds_b6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b6_P2
/-- info: 'TwinPPCerts.range_b6_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b6_P2
/-- info: 'TwinPPCerts.cl0_b6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b6_P2
/-- info: 'TwinPPCerts.pp_b6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b6_P2
/-- info: 'TwinPPCerts.sep_b6_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b6_P2
/-- info: 'TwinPPCerts.mem_b6_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b6_P3
/-- info: 'TwinPPCerts.closed_b6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b6_P3
/-- info: 'TwinPPCerts.y1_b6_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b6_P3
/-- info: 'TwinPPCerts.y2_b6_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b6_P3
/-- info: 'TwinPPCerts.cover_b6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b6_P3
/-- info: 'TwinPPCerts.seeds_b6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b6_P3
/-- info: 'TwinPPCerts.range_b6_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b6_P3
/-- info: 'TwinPPCerts.cl0_b6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b6_P3
/-- info: 'TwinPPCerts.pp_b6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b6_P3
/-- info: 'TwinPPCerts.sep_b6_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b6_P3
/-- info: 'TwinPPCerts.mem_b6_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b6_P4
/-- info: 'TwinPPCerts.closed_b6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b6_P4
/-- info: 'TwinPPCerts.y1_b6_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b6_P4
/-- info: 'TwinPPCerts.y2_b6_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b6_P4
/-- info: 'TwinPPCerts.cover_b6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b6_P4
/-- info: 'TwinPPCerts.seeds_b6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b6_P4
/-- info: 'TwinPPCerts.range_b6_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b6_P4
/-- info: 'TwinPPCerts.cl0_b6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b6_P4
/-- info: 'TwinPPCerts.pp_b6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b6_P4
/-- info: 'TwinPPCerts.sep_b6_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b6_P4
/-- info: 'TwinPPCerts.mem_b7_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b7_P1
/-- info: 'TwinPPCerts.closed_b7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b7_P1
/-- info: 'TwinPPCerts.y1_b7_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b7_P1
/-- info: 'TwinPPCerts.y2_b7_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b7_P1
/-- info: 'TwinPPCerts.cover_b7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b7_P1
/-- info: 'TwinPPCerts.seeds_b7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b7_P1
/-- info: 'TwinPPCerts.range_b7_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b7_P1
/-- info: 'TwinPPCerts.cl0_b7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b7_P1
/-- info: 'TwinPPCerts.pp_b7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b7_P1
/-- info: 'TwinPPCerts.sep_b7_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b7_P1
/-- info: 'TwinPPCerts.mem_b7_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b7_P2
/-- info: 'TwinPPCerts.closed_b7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b7_P2
/-- info: 'TwinPPCerts.y1_b7_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b7_P2
/-- info: 'TwinPPCerts.y2_b7_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b7_P2
/-- info: 'TwinPPCerts.cover_b7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b7_P2
/-- info: 'TwinPPCerts.seeds_b7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b7_P2
/-- info: 'TwinPPCerts.range_b7_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b7_P2
/-- info: 'TwinPPCerts.cl0_b7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b7_P2
/-- info: 'TwinPPCerts.pp_b7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b7_P2
/-- info: 'TwinPPCerts.sep_b7_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b7_P2
/-- info: 'TwinPPCerts.mem_b7_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b7_P3
/-- info: 'TwinPPCerts.closed_b7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b7_P3
/-- info: 'TwinPPCerts.y1_b7_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b7_P3
/-- info: 'TwinPPCerts.y2_b7_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b7_P3
/-- info: 'TwinPPCerts.cover_b7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b7_P3
/-- info: 'TwinPPCerts.seeds_b7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b7_P3
/-- info: 'TwinPPCerts.range_b7_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b7_P3
/-- info: 'TwinPPCerts.cl0_b7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b7_P3
/-- info: 'TwinPPCerts.pp_b7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b7_P3
/-- info: 'TwinPPCerts.sep_b7_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b7_P3
/-- info: 'TwinPPCerts.mem_b7_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b7_P4
/-- info: 'TwinPPCerts.closed_b7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b7_P4
/-- info: 'TwinPPCerts.y1_b7_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b7_P4
/-- info: 'TwinPPCerts.y2_b7_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b7_P4
/-- info: 'TwinPPCerts.cover_b7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b7_P4
/-- info: 'TwinPPCerts.seeds_b7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b7_P4
/-- info: 'TwinPPCerts.range_b7_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b7_P4
/-- info: 'TwinPPCerts.cl0_b7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b7_P4
/-- info: 'TwinPPCerts.pp_b7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b7_P4
/-- info: 'TwinPPCerts.sep_b7_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b7_P4
/-- info: 'TwinPPCerts.mem_b8_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b8_P1
/-- info: 'TwinPPCerts.closed_b8_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b8_P1
/-- info: 'TwinPPCerts.y1_b8_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b8_P1
/-- info: 'TwinPPCerts.y2_b8_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b8_P1
/-- info: 'TwinPPCerts.cover_b8_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b8_P1
/-- info: 'TwinPPCerts.seeds_b8_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b8_P1
/-- info: 'TwinPPCerts.range_b8_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b8_P1
/-- info: 'TwinPPCerts.cl0_b8_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b8_P1
/-- info: 'TwinPPCerts.pp_b8_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b8_P1
/-- info: 'TwinPPCerts.sep_b8_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b8_P1
/-- info: 'TwinPPCerts.mem_b8_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b8_P2
/-- info: 'TwinPPCerts.closed_b8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b8_P2
/-- info: 'TwinPPCerts.y1_b8_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b8_P2
/-- info: 'TwinPPCerts.y2_b8_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b8_P2
/-- info: 'TwinPPCerts.cover_b8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b8_P2
/-- info: 'TwinPPCerts.seeds_b8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b8_P2
/-- info: 'TwinPPCerts.range_b8_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b8_P2
/-- info: 'TwinPPCerts.cl0_b8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b8_P2
/-- info: 'TwinPPCerts.pp_b8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b8_P2
/-- info: 'TwinPPCerts.sep_b8_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b8_P2
/-- info: 'TwinPPCerts.mem_b8_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b8_P3
/-- info: 'TwinPPCerts.closed_b8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b8_P3
/-- info: 'TwinPPCerts.y1_b8_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b8_P3
/-- info: 'TwinPPCerts.y2_b8_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b8_P3
/-- info: 'TwinPPCerts.cover_b8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b8_P3
/-- info: 'TwinPPCerts.seeds_b8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b8_P3
/-- info: 'TwinPPCerts.range_b8_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b8_P3
/-- info: 'TwinPPCerts.cl0_b8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b8_P3
/-- info: 'TwinPPCerts.pp_b8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b8_P3
/-- info: 'TwinPPCerts.sep_b8_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b8_P3
/-- info: 'TwinPPCerts.mem_b8_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b8_P4
/-- info: 'TwinPPCerts.closed_b8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b8_P4
/-- info: 'TwinPPCerts.y1_b8_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b8_P4
/-- info: 'TwinPPCerts.y2_b8_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b8_P4
/-- info: 'TwinPPCerts.cover_b8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b8_P4
/-- info: 'TwinPPCerts.seeds_b8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b8_P4
/-- info: 'TwinPPCerts.range_b8_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b8_P4
/-- info: 'TwinPPCerts.cl0_b8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b8_P4
/-- info: 'TwinPPCerts.pp_b8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b8_P4
/-- info: 'TwinPPCerts.sep_b8_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b8_P4
/-- info: 'TwinPPCerts.mem_b9_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b9_P1
/-- info: 'TwinPPCerts.closed_b9_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b9_P1
/-- info: 'TwinPPCerts.y1_b9_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b9_P1
/-- info: 'TwinPPCerts.y2_b9_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b9_P1
/-- info: 'TwinPPCerts.cover_b9_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b9_P1
/-- info: 'TwinPPCerts.seeds_b9_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b9_P1
/-- info: 'TwinPPCerts.range_b9_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b9_P1
/-- info: 'TwinPPCerts.cl0_b9_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b9_P1
/-- info: 'TwinPPCerts.cl1_b9_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl1_b9_P1
/-- info: 'TwinPPCerts.cl2_b9_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl2_b9_P1
/-- info: 'TwinPPCerts.pp_b9_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b9_P1
/-- info: 'TwinPPCerts.sep_b9_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b9_P1
/-- info: 'TwinPPCerts.mem_b9_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b9_P2
/-- info: 'TwinPPCerts.closed_b9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b9_P2
/-- info: 'TwinPPCerts.y1_b9_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b9_P2
/-- info: 'TwinPPCerts.y2_b9_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b9_P2
/-- info: 'TwinPPCerts.cover_b9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b9_P2
/-- info: 'TwinPPCerts.seeds_b9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b9_P2
/-- info: 'TwinPPCerts.range_b9_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b9_P2
/-- info: 'TwinPPCerts.cl0_b9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b9_P2
/-- info: 'TwinPPCerts.cl1_b9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl1_b9_P2
/-- info: 'TwinPPCerts.cl2_b9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl2_b9_P2
/-- info: 'TwinPPCerts.pp_b9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b9_P2
/-- info: 'TwinPPCerts.sep_b9_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b9_P2
/-- info: 'TwinPPCerts.mem_b9_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b9_P3
/-- info: 'TwinPPCerts.closed_b9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b9_P3
/-- info: 'TwinPPCerts.y1_b9_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b9_P3
/-- info: 'TwinPPCerts.y2_b9_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b9_P3
/-- info: 'TwinPPCerts.cover_b9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b9_P3
/-- info: 'TwinPPCerts.seeds_b9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b9_P3
/-- info: 'TwinPPCerts.range_b9_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b9_P3
/-- info: 'TwinPPCerts.cl0_b9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b9_P3
/-- info: 'TwinPPCerts.cl1_b9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl1_b9_P3
/-- info: 'TwinPPCerts.cl2_b9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl2_b9_P3
/-- info: 'TwinPPCerts.pp_b9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b9_P3
/-- info: 'TwinPPCerts.sep_b9_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b9_P3
/-- info: 'TwinPPCerts.mem_b9_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b9_P4
/-- info: 'TwinPPCerts.closed_b9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b9_P4
/-- info: 'TwinPPCerts.y1_b9_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b9_P4
/-- info: 'TwinPPCerts.y2_b9_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b9_P4
/-- info: 'TwinPPCerts.cover_b9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b9_P4
/-- info: 'TwinPPCerts.seeds_b9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b9_P4
/-- info: 'TwinPPCerts.range_b9_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b9_P4
/-- info: 'TwinPPCerts.cl0_b9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b9_P4
/-- info: 'TwinPPCerts.cl1_b9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl1_b9_P4
/-- info: 'TwinPPCerts.cl2_b9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl2_b9_P4
/-- info: 'TwinPPCerts.pp_b9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b9_P4
/-- info: 'TwinPPCerts.sep_b9_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b9_P4
/-- info: 'TwinPPCerts.mem_b10_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b10_P1
/-- info: 'TwinPPCerts.closed_b10_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b10_P1
/-- info: 'TwinPPCerts.y1_b10_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b10_P1
/-- info: 'TwinPPCerts.y2_b10_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b10_P1
/-- info: 'TwinPPCerts.cover_b10_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b10_P1
/-- info: 'TwinPPCerts.seeds_b10_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b10_P1
/-- info: 'TwinPPCerts.range_b10_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b10_P1
/-- info: 'TwinPPCerts.cl0_b10_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b10_P1
/-- info: 'TwinPPCerts.cl1_b10_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl1_b10_P1
/-- info: 'TwinPPCerts.cl2_b10_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl2_b10_P1
/-- info: 'TwinPPCerts.cl3_b10_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl3_b10_P1
/-- info: 'TwinPPCerts.pp_b10_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b10_P1
/-- info: 'TwinPPCerts.sep_b10_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b10_P1
/-- info: 'TwinPPCerts.mem_b10_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b10_P2
/-- info: 'TwinPPCerts.closed_b10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b10_P2
/-- info: 'TwinPPCerts.y1_b10_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b10_P2
/-- info: 'TwinPPCerts.y2_b10_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b10_P2
/-- info: 'TwinPPCerts.cover_b10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b10_P2
/-- info: 'TwinPPCerts.seeds_b10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b10_P2
/-- info: 'TwinPPCerts.range_b10_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b10_P2
/-- info: 'TwinPPCerts.cl0_b10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b10_P2
/-- info: 'TwinPPCerts.cl1_b10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl1_b10_P2
/-- info: 'TwinPPCerts.cl2_b10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl2_b10_P2
/-- info: 'TwinPPCerts.cl3_b10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl3_b10_P2
/-- info: 'TwinPPCerts.cl4_b10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl4_b10_P2
/-- info: 'TwinPPCerts.pp_b10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b10_P2
/-- info: 'TwinPPCerts.sep_b10_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b10_P2
/-- info: 'TwinPPCerts.mem_b10_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b10_P3
/-- info: 'TwinPPCerts.closed_b10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b10_P3
/-- info: 'TwinPPCerts.y1_b10_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b10_P3
/-- info: 'TwinPPCerts.y2_b10_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b10_P3
/-- info: 'TwinPPCerts.cover_b10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b10_P3
/-- info: 'TwinPPCerts.seeds_b10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b10_P3
/-- info: 'TwinPPCerts.range_b10_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b10_P3
/-- info: 'TwinPPCerts.cl0_b10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b10_P3
/-- info: 'TwinPPCerts.cl1_b10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl1_b10_P3
/-- info: 'TwinPPCerts.cl2_b10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl2_b10_P3
/-- info: 'TwinPPCerts.cl3_b10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl3_b10_P3
/-- info: 'TwinPPCerts.cl4_b10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl4_b10_P3
/-- info: 'TwinPPCerts.pp_b10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b10_P3
/-- info: 'TwinPPCerts.sep_b10_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b10_P3
/-- info: 'TwinPPCerts.mem_b10_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.mem_b10_P4
/-- info: 'TwinPPCerts.closed_b10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.closed_b10_P4
/-- info: 'TwinPPCerts.y1_b10_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y1_b10_P4
/-- info: 'TwinPPCerts.y2_b10_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.y2_b10_P4
/-- info: 'TwinPPCerts.cover_b10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cover_b10_P4
/-- info: 'TwinPPCerts.seeds_b10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.seeds_b10_P4
/-- info: 'TwinPPCerts.range_b10_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPCerts.range_b10_P4
/-- info: 'TwinPPCerts.cl0_b10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl0_b10_P4
/-- info: 'TwinPPCerts.cl1_b10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl1_b10_P4
/-- info: 'TwinPPCerts.cl2_b10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl2_b10_P4
/-- info: 'TwinPPCerts.cl3_b10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl3_b10_P4
/-- info: 'TwinPPCerts.cl4_b10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.cl4_b10_P4
/-- info: 'TwinPPCerts.pp_b10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPCerts.pp_b10_P4
/-- info: 'TwinPPCerts.sep_b10_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPCerts.sep_b10_P4

-- ## Stage 535: Lemma M and Proposition A in the kernel (`Universality/TwinPPA.lean`): product-free PP certificates
/-- info: 'TwinPPA.of_allFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.of_allFrom
/-- info: 'TwinPPA.mv_toY' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPA.mv_toY
/-- info: 'TwinPPA.mv_of_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPA.mv_of_runs
/-- info: 'TwinPPA.mlabel_of_mlabOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.mlabel_of_mlabOK
/-- info: 'TwinPPA.pureClosed' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPA.pureClosed
/-- info: 'TwinPPA.mv_lt_of_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.mv_lt_of_runs
/-- info: 'TwinPPA.macc_of_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.macc_of_pure
/-- info: 'TwinPPA.pure_free_of_Mlabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.pure_free_of_Mlabel
/-- info: 'TwinPPA.not_mlabel_of_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPA.not_mlabel_of_runs
/-- info: 'TwinPPA.pure_mem_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.pure_mem_fix
/-- info: 'TwinPPA.pure_free_of_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.pure_free_of_fix
/-- info: 'TwinPPA.pswap' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPA.pswap
/-- info: 'TwinPPA.claimA' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPA.claimA
/-- info: 'TwinPPA.pairOK_of_argFree' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPA.pairOK_of_argFree
/-- info: 'TwinPPA.pairOK_of_argFree₂' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPA.pairOK_of_argFree₂
/-- info: 'TwinPPA.argFree_of_argFreeOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.argFree_of_argFreeOK
/-- info: 'TwinPPA.not_joinable_of_argFree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.not_joinable_of_argFree
/-- info: 'TwinPPA.not_joinable_of_mlab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.not_joinable_of_mlab
/-- info: 'TwinPPA.not_joinable_of_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.not_joinable_of_fix
/-- info: 'TwinPPA.pureVals_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPA.pureVals_eq
/-- info: 'TwinPPA.M_row1_row4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPA.M_row1_row4
/-- info: 'TwinPPA.M_rows_eq_row1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPA.M_rows_eq_row1
/-- info: 'TwinPPA.mv_sides' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPA.mv_sides
/-- info: 'TwinPPA.mem_toTrans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.mem_toTrans
/-- info: 'TwinPPA.mem_entPairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.mem_entPairs
/-- info: 'TwinPPA.getD_ge' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPA.getD_ge
/-- info: 'TwinPPA.mem_rowPairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.mem_rowPairs
/-- info: 'TwinPPA.eq_of_eqPL' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPA.eq_of_eqPL
/-- info: 'TwinPPA.adj_of_outOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.adj_of_outOK
/-- info: 'TwinPPA.mem_O' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPA.mem_O
/-- info: 'TwinPPA.lt_of_T' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPA.lt_of_T
/-- info: 'TwinPPA.runsT_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.runsT_lt
/-- info: 'TwinPPA.runs_of_runsT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.runs_of_runsT
/-- info: 'TwinPPA.runsT_of_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.runsT_of_runs
/-- info: 'TwinPPA.closedT_append' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPA.closedT_append
/-- info: 'TwinPPA.closed_of_closedT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.closed_of_closedT
/-- info: 'TwinPPA.yRule_of_yRuleT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.yRule_of_yRuleT
/-- info: 'TwinPPA.mlabel_of_mlabT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.mlabel_of_mlabT
/-- info: 'TwinPPA.argFree_of_argFreeT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.argFree_of_argFreeT
/-- info: 'TwinPPA.not_joinable_of_tab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPA.not_joinable_of_tab

-- ## Stage 535: the product-free PP instances (`Universality/TwinPPACerts*.lean`, generated by `probes/stage535_acert.py`)
/-- info: 'TwinPPACerts.ctx_nv7' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_nv7
/-- info: 'TwinPPACerts.nv7_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.nv7_rej
/-- info: 'TwinPPACerts.nv7_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.nv7_rejC
/-- info: 'TwinPPACerts.ctx_nv5' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_nv5
/-- info: 'TwinPPACerts.nv5_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.nv5_rej
/-- info: 'TwinPPACerts.nv5_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.nv5_rejC
/-- info: 'TwinPPACerts.ctx_nv3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_nv3
/-- info: 'TwinPPACerts.nv3_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.nv3_rej
/-- info: 'TwinPPACerts.nv3_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.nv3_rejC
/-- info: 'TwinPPACerts.ctx_nv1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_nv1
/-- info: 'TwinPPACerts.nv1_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.nv1_rej
/-- info: 'TwinPPACerts.nv1_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.nv1_rejC
/-- info: 'TwinPPACerts.ctx_nv6' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_nv6
/-- info: 'TwinPPACerts.nv6_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.nv6_rej
/-- info: 'TwinPPACerts.nv6_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.nv6_rejC
/-- info: 'TwinPPACerts.ctx_nv4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_nv4
/-- info: 'TwinPPACerts.nv4_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.nv4_rej
/-- info: 'TwinPPACerts.nv4_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.nv4_rejC
/-- info: 'TwinPPACerts.ctx_nv2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_nv2
/-- info: 'TwinPPACerts.nv2_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.nv2_rej
/-- info: 'TwinPPACerts.nv2_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.nv2_rejC
/-- info: 'TwinPPACerts.ctx_om8' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om8
/-- info: 'TwinPPACerts.om8_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om8_rej
/-- info: 'TwinPPACerts.om8_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om8_rejC
/-- info: 'TwinPPACerts.ctx_om9' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om9
/-- info: 'TwinPPACerts.om9_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om9_rej
/-- info: 'TwinPPACerts.om9_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om9_rejC
/-- info: 'TwinPPACerts.ctx_om1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om1
/-- info: 'TwinPPACerts.om1_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om1_rej
/-- info: 'TwinPPACerts.om1_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om1_rejC
/-- info: 'TwinPPACerts.ctx_om10' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om10
/-- info: 'TwinPPACerts.om10_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om10_rej
/-- info: 'TwinPPACerts.om10_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om10_rejC
/-- info: 'TwinPPACerts.ctx_om4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om4
/-- info: 'TwinPPACerts.om4_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om4_rej
/-- info: 'TwinPPACerts.om4_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om4_rejC
/-- info: 'TwinPPACerts.ctx_om5' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om5
/-- info: 'TwinPPACerts.om5_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om5_rej
/-- info: 'TwinPPACerts.om5_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om5_rejC
/-- info: 'TwinPPACerts.ctx_om12' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om12
/-- info: 'TwinPPACerts.om12_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om12_rej
/-- info: 'TwinPPACerts.om12_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om12_rejC
/-- info: 'TwinPPACerts.ctx_om3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om3
/-- info: 'TwinPPACerts.om3_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om3_rej
/-- info: 'TwinPPACerts.om3_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om3_rejC
/-- info: 'TwinPPACerts.ctx_om7' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om7
/-- info: 'TwinPPACerts.om7_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om7_rej
/-- info: 'TwinPPACerts.om7_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om7_rejC
/-- info: 'TwinPPACerts.ctx_om11' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om11
/-- info: 'TwinPPACerts.om11_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om11_rej
/-- info: 'TwinPPACerts.om11_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om11_rejC
/-- info: 'TwinPPACerts.ctx_om6' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om6
/-- info: 'TwinPPACerts.om6_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om6_rej
/-- info: 'TwinPPACerts.om6_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om6_rejC
/-- info: 'TwinPPACerts.ctx_om131' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om131
/-- info: 'TwinPPACerts.om131_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om131_rej
/-- info: 'TwinPPACerts.om131_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om131_rejC
/-- info: 'TwinPPACerts.ctx_om146' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om146
/-- info: 'TwinPPACerts.om146_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om146_rej
/-- info: 'TwinPPACerts.om146_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om146_rejC
/-- info: 'TwinPPACerts.ctx_om48' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om48
/-- info: 'TwinPPACerts.om48_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om48_rej
/-- info: 'TwinPPACerts.om48_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om48_rejC
/-- info: 'TwinPPACerts.ctx_om18' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om18
/-- info: 'TwinPPACerts.om18_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om18_rej
/-- info: 'TwinPPACerts.om18_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om18_rejC
/-- info: 'TwinPPACerts.ctx_om32' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om32
/-- info: 'TwinPPACerts.om32_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om32_rej
/-- info: 'TwinPPACerts.om32_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om32_rejC
/-- info: 'TwinPPACerts.ctx_om185' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om185
/-- info: 'TwinPPACerts.om185_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om185_rej
/-- info: 'TwinPPACerts.om185_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om185_rejC
/-- info: 'TwinPPACerts.ctx_om194' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om194
/-- info: 'TwinPPACerts.om194_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om194_rej
/-- info: 'TwinPPACerts.om194_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om194_rejC
/-- info: 'TwinPPACerts.ctx_om33' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om33
/-- info: 'TwinPPACerts.om33_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om33_rej
/-- info: 'TwinPPACerts.om33_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om33_rejC
/-- info: 'TwinPPACerts.ctx_om69' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om69
/-- info: 'TwinPPACerts.om69_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om69_rej
/-- info: 'TwinPPACerts.om69_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om69_rejC
/-- info: 'TwinPPACerts.ctx_om70' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om70
/-- info: 'TwinPPACerts.om70_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om70_rej
/-- info: 'TwinPPACerts.om70_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om70_rejC
/-- info: 'TwinPPACerts.ctx_om133' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om133
/-- info: 'TwinPPACerts.om133_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om133_rej
/-- info: 'TwinPPACerts.om133_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om133_rejC
/-- info: 'TwinPPACerts.ctx_om210' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om210
/-- info: 'TwinPPACerts.om210_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om210_rej
/-- info: 'TwinPPACerts.om210_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om210_rejC
/-- info: 'TwinPPACerts.ctx_om31' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om31
/-- info: 'TwinPPACerts.om31_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om31_rej
/-- info: 'TwinPPACerts.om31_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om31_rejC
/-- info: 'TwinPPACerts.ctx_om141' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om141
/-- info: 'TwinPPACerts.om141_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om141_rej
/-- info: 'TwinPPACerts.om141_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om141_rejC
/-- info: 'TwinPPACerts.ctx_om64' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om64
/-- info: 'TwinPPACerts.om64_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om64_rej
/-- info: 'TwinPPACerts.om64_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om64_rejC
/-- info: 'TwinPPACerts.ctx_om121' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om121
/-- info: 'TwinPPACerts.om121_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om121_rej
/-- info: 'TwinPPACerts.om121_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om121_rejC
/-- info: 'TwinPPACerts.ctx_om142' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om142
/-- info: 'TwinPPACerts.om142_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om142_rej
/-- info: 'TwinPPACerts.om142_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om142_rejC
/-- info: 'TwinPPACerts.ctx_om147' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om147
/-- info: 'TwinPPACerts.om147_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om147_rej
/-- info: 'TwinPPACerts.om147_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om147_rejC
/-- info: 'TwinPPACerts.ctx_om81' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om81
/-- info: 'TwinPPACerts.om81_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om81_rej
/-- info: 'TwinPPACerts.om81_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om81_rejC
/-- info: 'TwinPPACerts.ctx_om83' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om83
/-- info: 'TwinPPACerts.om83_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om83_rej
/-- info: 'TwinPPACerts.om83_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om83_rejC
/-- info: 'TwinPPACerts.ctx_om84' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om84
/-- info: 'TwinPPACerts.om84_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om84_rej
/-- info: 'TwinPPACerts.om84_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om84_rejC
/-- info: 'TwinPPACerts.ctx_om86' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om86
/-- info: 'TwinPPACerts.om86_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om86_rej
/-- info: 'TwinPPACerts.om86_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om86_rejC
/-- info: 'TwinPPACerts.ctx_om46' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om46
/-- info: 'TwinPPACerts.om46_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om46_rej
/-- info: 'TwinPPACerts.om46_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om46_rejC
/-- info: 'TwinPPACerts.ctx_om87' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om87
/-- info: 'TwinPPACerts.om87_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om87_rej
/-- info: 'TwinPPACerts.om87_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om87_rejC
/-- info: 'TwinPPACerts.ctx_om47' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om47
/-- info: 'TwinPPACerts.om47_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om47_rej
/-- info: 'TwinPPACerts.om47_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om47_rejC
/-- info: 'TwinPPACerts.ctx_om20' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om20
/-- info: 'TwinPPACerts.om20_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om20_rej
/-- info: 'TwinPPACerts.om20_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om20_rejC
/-- info: 'TwinPPACerts.ctx_om36' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om36
/-- info: 'TwinPPACerts.om36_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om36_rej
/-- info: 'TwinPPACerts.om36_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om36_rejC
/-- info: 'TwinPPACerts.ctx_om42' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om42
/-- info: 'TwinPPACerts.om42_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om42_rej
/-- info: 'TwinPPACerts.om42_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om42_rejC
/-- info: 'TwinPPACerts.ctx_om186' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om186
/-- info: 'TwinPPACerts.om186_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om186_rej
/-- info: 'TwinPPACerts.om186_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om186_rejC
/-- info: 'TwinPPACerts.ctx_om37' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om37
/-- info: 'TwinPPACerts.om37_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om37_rej
/-- info: 'TwinPPACerts.om37_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om37_rejC
/-- info: 'TwinPPACerts.ctx_om43' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om43
/-- info: 'TwinPPACerts.om43_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om43_rej
/-- info: 'TwinPPACerts.om43_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om43_rejC
/-- info: 'TwinPPACerts.ctx_om44' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om44
/-- info: 'TwinPPACerts.om44_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om44_rej
/-- info: 'TwinPPACerts.om44_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om44_rejC
/-- info: 'TwinPPACerts.ctx_om24' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om24
/-- info: 'TwinPPACerts.om24_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om24_rej
/-- info: 'TwinPPACerts.om24_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om24_rejC
/-- info: 'TwinPPACerts.ctx_om29' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om29
/-- info: 'TwinPPACerts.om29_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om29_rej
/-- info: 'TwinPPACerts.om29_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om29_rejC
/-- info: 'TwinPPACerts.ctx_om130' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om130
/-- info: 'TwinPPACerts.om130_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om130_rej
/-- info: 'TwinPPACerts.om130_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om130_rejC
/-- info: 'TwinPPACerts.ctx_om22' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om22
/-- info: 'TwinPPACerts.om22_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om22_rej
/-- info: 'TwinPPACerts.om22_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om22_rejC
/-- info: 'TwinPPACerts.ctx_om39' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om39
/-- info: 'TwinPPACerts.om39_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om39_rej
/-- info: 'TwinPPACerts.om39_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om39_rejC
/-- info: 'TwinPPACerts.ctx_om118' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om118
/-- info: 'TwinPPACerts.om118_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om118_rej
/-- info: 'TwinPPACerts.om118_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om118_rejC
/-- info: 'TwinPPACerts.ctx_om45' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om45
/-- info: 'TwinPPACerts.om45_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om45_rej
/-- info: 'TwinPPACerts.om45_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om45_rejC
/-- info: 'TwinPPACerts.ctx_om76' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om76
/-- info: 'TwinPPACerts.om76_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om76_rej
/-- info: 'TwinPPACerts.om76_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om76_rejC
/-- info: 'TwinPPACerts.ctx_om25' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om25
/-- info: 'TwinPPACerts.om25_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om25_rej
/-- info: 'TwinPPACerts.om25_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om25_rejC
/-- info: 'TwinPPACerts.ctx_om136' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om136
/-- info: 'TwinPPACerts.om136_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om136_rej
/-- info: 'TwinPPACerts.om136_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om136_rejC
/-- info: 'TwinPPACerts.ctx_om21' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om21
/-- info: 'TwinPPACerts.om21_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om21_rej
/-- info: 'TwinPPACerts.om21_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om21_rejC
/-- info: 'TwinPPACerts.ctx_om63' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om63
/-- info: 'TwinPPACerts.om63_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om63_rej
/-- info: 'TwinPPACerts.om63_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om63_rejC
/-- info: 'TwinPPACerts.ctx_om82' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om82
/-- info: 'TwinPPACerts.om82_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om82_rej
/-- info: 'TwinPPACerts.om82_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om82_rejC
/-- info: 'TwinPPACerts.ctx_om75' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om75
/-- info: 'TwinPPACerts.om75_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om75_rej
/-- info: 'TwinPPACerts.om75_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om75_rejC
/-- info: 'TwinPPACerts.ctx_om120' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om120
/-- info: 'TwinPPACerts.om120_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om120_rej
/-- info: 'TwinPPACerts.om120_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om120_rejC
/-- info: 'TwinPPACerts.ctx_om143' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om143
/-- info: 'TwinPPACerts.om143_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om143_rej
/-- info: 'TwinPPACerts.om143_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om143_rejC
/-- info: 'TwinPPACerts.ctx_om213' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om213
/-- info: 'TwinPPACerts.om213_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om213_rej
/-- info: 'TwinPPACerts.om213_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om213_rejC
/-- info: 'TwinPPACerts.ctx_om117' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om117
/-- info: 'TwinPPACerts.om117_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om117_rej
/-- info: 'TwinPPACerts.om117_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om117_rejC
/-- info: 'TwinPPACerts.ctx_om211' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om211
/-- info: 'TwinPPACerts.om211_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om211_rej
/-- info: 'TwinPPACerts.om211_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om211_rejC
/-- info: 'TwinPPACerts.ctx_om135' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om135
/-- info: 'TwinPPACerts.om135_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om135_rej
/-- info: 'TwinPPACerts.om135_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om135_rejC
/-- info: 'TwinPPACerts.ctx_om198' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om198
/-- info: 'TwinPPACerts.om198_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om198_rej
/-- info: 'TwinPPACerts.om198_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om198_rejC
/-- info: 'TwinPPACerts.ctx_om188' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om188
/-- info: 'TwinPPACerts.om188_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om188_rej
/-- info: 'TwinPPACerts.om188_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om188_rejC
/-- info: 'TwinPPACerts.ctx_om219' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om219
/-- info: 'TwinPPACerts.om219_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om219_rej
/-- info: 'TwinPPACerts.om219_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om219_rejC
/-- info: 'TwinPPACerts.ctx_om85' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om85
/-- info: 'TwinPPACerts.om85_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om85_rej
/-- info: 'TwinPPACerts.om85_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om85_rejC
/-- info: 'TwinPPACerts.ctx_om62' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om62
/-- info: 'TwinPPACerts.om62_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om62_rej
/-- info: 'TwinPPACerts.om62_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om62_rejC
/-- info: 'TwinPPACerts.ctx_om220' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om220
/-- info: 'TwinPPACerts.om220_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om220_rej
/-- info: 'TwinPPACerts.om220_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om220_rejC
/-- info: 'TwinPPACerts.ctx_om221' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om221
/-- info: 'TwinPPACerts.om221_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om221_rej
/-- info: 'TwinPPACerts.om221_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om221_rejC
/-- info: 'TwinPPACerts.ctx_om222' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om222
/-- info: 'TwinPPACerts.om222_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om222_rej
/-- info: 'TwinPPACerts.om222_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om222_rejC
/-- info: 'TwinPPACerts.ctx_om218' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om218
/-- info: 'TwinPPACerts.om218_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om218_rej
/-- info: 'TwinPPACerts.om218_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om218_rejC
/-- info: 'TwinPPACerts.ctx_om223' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om223
/-- info: 'TwinPPACerts.om223_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om223_rej
/-- info: 'TwinPPACerts.om223_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om223_rejC
/-- info: 'TwinPPACerts.ctx_om28' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om28
/-- info: 'TwinPPACerts.om28_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om28_rej
/-- info: 'TwinPPACerts.om28_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om28_rejC
/-- info: 'TwinPPACerts.ctx_om23' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om23
/-- info: 'TwinPPACerts.om23_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om23_rej
/-- info: 'TwinPPACerts.om23_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om23_rejC
/-- info: 'TwinPPACerts.ctx_om17' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om17
/-- info: 'TwinPPACerts.om17_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om17_rej
/-- info: 'TwinPPACerts.om17_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om17_rejC
/-- info: 'TwinPPACerts.ctx_om80' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om80
/-- info: 'TwinPPACerts.om80_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om80_rej
/-- info: 'TwinPPACerts.om80_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om80_rejC
/-- info: 'TwinPPACerts.ctx_om41' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om41
/-- info: 'TwinPPACerts.om41_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om41_rej
/-- info: 'TwinPPACerts.om41_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om41_rejC
/-- info: 'TwinPPACerts.ctx_om132' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om132
/-- info: 'TwinPPACerts.om132_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om132_rej
/-- info: 'TwinPPACerts.om132_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om132_rejC
/-- info: 'TwinPPACerts.ctx_om111' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om111
/-- info: 'TwinPPACerts.om111_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om111_rej
/-- info: 'TwinPPACerts.om111_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om111_rejC
/-- info: 'TwinPPACerts.ctx_om112' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om112
/-- info: 'TwinPPACerts.om112_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om112_rej
/-- info: 'TwinPPACerts.om112_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om112_rejC
/-- info: 'TwinPPACerts.ctx_om61' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om61
/-- info: 'TwinPPACerts.om61_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om61_rej
/-- info: 'TwinPPACerts.om61_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om61_rejC
/-- info: 'TwinPPACerts.ctx_om56' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om56
/-- info: 'TwinPPACerts.om56_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om56_rej
/-- info: 'TwinPPACerts.om56_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om56_rejC
/-- info: 'TwinPPACerts.ctx_om110' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om110
/-- info: 'TwinPPACerts.om110_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om110_rej
/-- info: 'TwinPPACerts.om110_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om110_rejC
/-- info: 'TwinPPACerts.ctx_om113' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om113
/-- info: 'TwinPPACerts.om113_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om113_rej
/-- info: 'TwinPPACerts.om113_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om113_rejC
/-- info: 'TwinPPACerts.ctx_om114' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om114
/-- info: 'TwinPPACerts.om114_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om114_rej
/-- info: 'TwinPPACerts.om114_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om114_rejC
/-- info: 'TwinPPACerts.ctx_om115' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om115
/-- info: 'TwinPPACerts.om115_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om115_rej
/-- info: 'TwinPPACerts.om115_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om115_rejC
/-- info: 'TwinPPACerts.ctx_om60' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om60
/-- info: 'TwinPPACerts.om60_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om60_rej
/-- info: 'TwinPPACerts.om60_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om60_rejC
/-- info: 'TwinPPACerts.ctx_om191' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om191
/-- info: 'TwinPPACerts.om191_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om191_rej
/-- info: 'TwinPPACerts.om191_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om191_rejC
/-- info: 'TwinPPACerts.ctx_om192' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om192
/-- info: 'TwinPPACerts.om192_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om192_rej
/-- info: 'TwinPPACerts.om192_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om192_rejC
/-- info: 'TwinPPACerts.ctx_om140' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om140
/-- info: 'TwinPPACerts.om140_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om140_rej
/-- info: 'TwinPPACerts.om140_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om140_rejC
/-- info: 'TwinPPACerts.ctx_om27' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om27
/-- info: 'TwinPPACerts.om27_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om27_rej
/-- info: 'TwinPPACerts.om27_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om27_rejC
/-- info: 'TwinPPACerts.ctx_om58' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om58
/-- info: 'TwinPPACerts.om58_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om58_rej
/-- info: 'TwinPPACerts.om58_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om58_rejC
/-- info: 'TwinPPACerts.ctx_om57' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om57
/-- info: 'TwinPPACerts.om57_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om57_rej
/-- info: 'TwinPPACerts.om57_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om57_rejC
/-- info: 'TwinPPACerts.ctx_om59' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om59
/-- info: 'TwinPPACerts.om59_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om59_rej
/-- info: 'TwinPPACerts.om59_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om59_rejC
/-- info: 'TwinPPACerts.ctx_om190' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om190
/-- info: 'TwinPPACerts.om190_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om190_rej
/-- info: 'TwinPPACerts.om190_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om190_rejC
/-- info: 'TwinPPACerts.ctx_om91' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om91
/-- info: 'TwinPPACerts.om91_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om91_rej
/-- info: 'TwinPPACerts.om91_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om91_rejC
/-- info: 'TwinPPACerts.ctx_om166' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om166
/-- info: 'TwinPPACerts.om166_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om166_rej
/-- info: 'TwinPPACerts.om166_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om166_rejC
/-- info: 'TwinPPACerts.ctx_om167' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om167
/-- info: 'TwinPPACerts.om167_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om167_rej
/-- info: 'TwinPPACerts.om167_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om167_rejC
/-- info: 'TwinPPACerts.ctx_om89' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om89
/-- info: 'TwinPPACerts.om89_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om89_rej
/-- info: 'TwinPPACerts.om89_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om89_rejC
/-- info: 'TwinPPACerts.ctx_om19' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om19
/-- info: 'TwinPPACerts.om19_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om19_rej
/-- info: 'TwinPPACerts.om19_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om19_rejC
/-- info: 'TwinPPACerts.ctx_om163' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om163
/-- info: 'TwinPPACerts.om163_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om163_rej
/-- info: 'TwinPPACerts.om163_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om163_rejC
/-- info: 'TwinPPACerts.ctx_om134' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om134
/-- info: 'TwinPPACerts.om134_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om134_rej
/-- info: 'TwinPPACerts.om134_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om134_rejC
/-- info: 'TwinPPACerts.ctx_om196' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om196
/-- info: 'TwinPPACerts.om196_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om196_rej
/-- info: 'TwinPPACerts.om196_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om196_rejC
/-- info: 'TwinPPACerts.ctx_om148' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om148
/-- info: 'TwinPPACerts.om148_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om148_rej
/-- info: 'TwinPPACerts.om148_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om148_rejC
/-- info: 'TwinPPACerts.ctx_om72' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om72
/-- info: 'TwinPPACerts.om72_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om72_rej
/-- info: 'TwinPPACerts.om72_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om72_rejC
/-- info: 'TwinPPACerts.ctx_om13' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.ctx_om13
/-- info: 'TwinPPACerts.om13_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om13_rej
/-- info: 'TwinPPACerts.om13_rejC' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.om13_rejC
/-- info: 'TwinPPACerts.ctl_argFails' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.ctl_argFails
/-- info: 'TwinPPACerts.ctl_mlabFails' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.ctl_mlabFails
/-- info: 'TwinPPACerts.ctl_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.ctl_runs
/-- info: 'TwinPPACerts.ctl_noMlabel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.ctl_noMlabel
/-- info: 'TwinPPACerts.acc_SSyS_acc' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.acc_SSyS_acc
/-- info: 'TwinPPACerts.acc_SSyS_checks' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.acc_SSyS_checks
/-- info: 'TwinPPACerts.acc_SSyS_pure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.acc_SSyS_pure
/-- info: 'TwinPPACerts.n_nv7_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv7_P1
/-- info: 'TwinPPACerts.out_nv7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv7_P1
/-- info: 'TwinPPACerts.mem_nv7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv7_P1
/-- info: 'TwinPPACerts.range_nv7_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv7_P1
/-- info: 'TwinPPACerts.cl0_nv7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv7_P1
/-- info: 'TwinPPACerts.closed_nv7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv7_P1
/-- info: 'TwinPPACerts.y1_nv7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv7_P1
/-- info: 'TwinPPACerts.y2_nv7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv7_P1
/-- info: 'TwinPPACerts.mlab_nv7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv7_P1
/-- info: 'TwinPPACerts.arg_nv7_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv7_P1
/-- info: 'TwinPPACerts.sep_nv7_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv7_P1
/-- info: 'TwinPPACerts.n_nv7_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv7_P3
/-- info: 'TwinPPACerts.out_nv7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv7_P3
/-- info: 'TwinPPACerts.mem_nv7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv7_P3
/-- info: 'TwinPPACerts.range_nv7_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv7_P3
/-- info: 'TwinPPACerts.cl0_nv7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv7_P3
/-- info: 'TwinPPACerts.closed_nv7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv7_P3
/-- info: 'TwinPPACerts.y1_nv7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv7_P3
/-- info: 'TwinPPACerts.y2_nv7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv7_P3
/-- info: 'TwinPPACerts.mlab_nv7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv7_P3
/-- info: 'TwinPPACerts.arg_nv7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv7_P3
/-- info: 'TwinPPACerts.sep_nv7_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv7_P3
/-- info: 'TwinPPACerts.n_nv7_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv7_P2
/-- info: 'TwinPPACerts.out_nv7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv7_P2
/-- info: 'TwinPPACerts.mem_nv7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv7_P2
/-- info: 'TwinPPACerts.range_nv7_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv7_P2
/-- info: 'TwinPPACerts.cl0_nv7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv7_P2
/-- info: 'TwinPPACerts.closed_nv7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv7_P2
/-- info: 'TwinPPACerts.y1_nv7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv7_P2
/-- info: 'TwinPPACerts.y2_nv7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv7_P2
/-- info: 'TwinPPACerts.mlab_nv7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv7_P2
/-- info: 'TwinPPACerts.arg_nv7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv7_P2
/-- info: 'TwinPPACerts.sep_nv7_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv7_P2
/-- info: 'TwinPPACerts.n_nv7_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv7_P4
/-- info: 'TwinPPACerts.out_nv7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv7_P4
/-- info: 'TwinPPACerts.mem_nv7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv7_P4
/-- info: 'TwinPPACerts.range_nv7_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv7_P4
/-- info: 'TwinPPACerts.cl0_nv7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv7_P4
/-- info: 'TwinPPACerts.closed_nv7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv7_P4
/-- info: 'TwinPPACerts.y1_nv7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv7_P4
/-- info: 'TwinPPACerts.y2_nv7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv7_P4
/-- info: 'TwinPPACerts.mlab_nv7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv7_P4
/-- info: 'TwinPPACerts.arg_nv7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv7_P4
/-- info: 'TwinPPACerts.sep_nv7_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv7_P4
/-- info: 'TwinPPACerts.n_nv5_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv5_P2
/-- info: 'TwinPPACerts.out_nv5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv5_P2
/-- info: 'TwinPPACerts.mem_nv5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv5_P2
/-- info: 'TwinPPACerts.range_nv5_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv5_P2
/-- info: 'TwinPPACerts.cl0_nv5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv5_P2
/-- info: 'TwinPPACerts.cl1_nv5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_nv5_P2
/-- info: 'TwinPPACerts.closed_nv5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv5_P2
/-- info: 'TwinPPACerts.y1_nv5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv5_P2
/-- info: 'TwinPPACerts.y2_nv5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv5_P2
/-- info: 'TwinPPACerts.mlab_nv5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv5_P2
/-- info: 'TwinPPACerts.arg_nv5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv5_P2
/-- info: 'TwinPPACerts.sep_nv5_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv5_P2
/-- info: 'TwinPPACerts.n_nv3_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv3_P2
/-- info: 'TwinPPACerts.out_nv3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv3_P2
/-- info: 'TwinPPACerts.mem_nv3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv3_P2
/-- info: 'TwinPPACerts.range_nv3_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv3_P2
/-- info: 'TwinPPACerts.cl0_nv3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv3_P2
/-- info: 'TwinPPACerts.cl1_nv3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_nv3_P2
/-- info: 'TwinPPACerts.closed_nv3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv3_P2
/-- info: 'TwinPPACerts.y1_nv3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv3_P2
/-- info: 'TwinPPACerts.y2_nv3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv3_P2
/-- info: 'TwinPPACerts.mlab_nv3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv3_P2
/-- info: 'TwinPPACerts.arg_nv3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv3_P2
/-- info: 'TwinPPACerts.sep_nv3_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv3_P2
/-- info: 'TwinPPACerts.n_nv1_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv1_P2
/-- info: 'TwinPPACerts.out_nv1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv1_P2
/-- info: 'TwinPPACerts.mem_nv1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv1_P2
/-- info: 'TwinPPACerts.range_nv1_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv1_P2
/-- info: 'TwinPPACerts.cl0_nv1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv1_P2
/-- info: 'TwinPPACerts.cl1_nv1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_nv1_P2
/-- info: 'TwinPPACerts.closed_nv1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv1_P2
/-- info: 'TwinPPACerts.y1_nv1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv1_P2
/-- info: 'TwinPPACerts.y2_nv1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv1_P2
/-- info: 'TwinPPACerts.mlab_nv1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv1_P2
/-- info: 'TwinPPACerts.arg_nv1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv1_P2
/-- info: 'TwinPPACerts.sep_nv1_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv1_P2
/-- info: 'TwinPPACerts.n_nv5_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv5_P4
/-- info: 'TwinPPACerts.out_nv5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv5_P4
/-- info: 'TwinPPACerts.mem_nv5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv5_P4
/-- info: 'TwinPPACerts.range_nv5_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv5_P4
/-- info: 'TwinPPACerts.cl0_nv5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv5_P4
/-- info: 'TwinPPACerts.cl1_nv5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_nv5_P4
/-- info: 'TwinPPACerts.cl2_nv5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_nv5_P4
/-- info: 'TwinPPACerts.cl3_nv5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_nv5_P4
/-- info: 'TwinPPACerts.cl4_nv5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_nv5_P4
/-- info: 'TwinPPACerts.closed_nv5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv5_P4
/-- info: 'TwinPPACerts.y1_nv5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv5_P4
/-- info: 'TwinPPACerts.y2_nv5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv5_P4
/-- info: 'TwinPPACerts.mlab_nv5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv5_P4
/-- info: 'TwinPPACerts.arg_nv5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv5_P4
/-- info: 'TwinPPACerts.sep_nv5_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv5_P4
/-- info: 'TwinPPACerts.n_nv3_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv3_P4
/-- info: 'TwinPPACerts.out_nv3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv3_P4
/-- info: 'TwinPPACerts.mem_nv3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv3_P4
/-- info: 'TwinPPACerts.range_nv3_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv3_P4
/-- info: 'TwinPPACerts.cl0_nv3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv3_P4
/-- info: 'TwinPPACerts.cl1_nv3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_nv3_P4
/-- info: 'TwinPPACerts.cl2_nv3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_nv3_P4
/-- info: 'TwinPPACerts.cl3_nv3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_nv3_P4
/-- info: 'TwinPPACerts.cl4_nv3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_nv3_P4
/-- info: 'TwinPPACerts.closed_nv3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv3_P4
/-- info: 'TwinPPACerts.y1_nv3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv3_P4
/-- info: 'TwinPPACerts.y2_nv3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv3_P4
/-- info: 'TwinPPACerts.mlab_nv3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv3_P4
/-- info: 'TwinPPACerts.arg_nv3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv3_P4
/-- info: 'TwinPPACerts.sep_nv3_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv3_P4
/-- info: 'TwinPPACerts.n_nv1_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv1_P4
/-- info: 'TwinPPACerts.out_nv1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv1_P4
/-- info: 'TwinPPACerts.mem_nv1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv1_P4
/-- info: 'TwinPPACerts.range_nv1_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv1_P4
/-- info: 'TwinPPACerts.cl0_nv1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv1_P4
/-- info: 'TwinPPACerts.cl1_nv1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_nv1_P4
/-- info: 'TwinPPACerts.cl2_nv1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_nv1_P4
/-- info: 'TwinPPACerts.cl3_nv1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_nv1_P4
/-- info: 'TwinPPACerts.cl4_nv1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_nv1_P4
/-- info: 'TwinPPACerts.closed_nv1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv1_P4
/-- info: 'TwinPPACerts.y1_nv1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv1_P4
/-- info: 'TwinPPACerts.y2_nv1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv1_P4
/-- info: 'TwinPPACerts.mlab_nv1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv1_P4
/-- info: 'TwinPPACerts.arg_nv1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv1_P4
/-- info: 'TwinPPACerts.sep_nv1_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv1_P4
/-- info: 'TwinPPACerts.n_nv6_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv6_P3
/-- info: 'TwinPPACerts.out_nv6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv6_P3
/-- info: 'TwinPPACerts.mem_nv6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv6_P3
/-- info: 'TwinPPACerts.range_nv6_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv6_P3
/-- info: 'TwinPPACerts.cl0_nv6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv6_P3
/-- info: 'TwinPPACerts.closed_nv6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv6_P3
/-- info: 'TwinPPACerts.y1_nv6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv6_P3
/-- info: 'TwinPPACerts.y2_nv6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv6_P3
/-- info: 'TwinPPACerts.mlab_nv6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv6_P3
/-- info: 'TwinPPACerts.arg_nv6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv6_P3
/-- info: 'TwinPPACerts.sep_nv6_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv6_P3
/-- info: 'TwinPPACerts.n_nv4_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv4_P3
/-- info: 'TwinPPACerts.out_nv4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv4_P3
/-- info: 'TwinPPACerts.mem_nv4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv4_P3
/-- info: 'TwinPPACerts.range_nv4_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv4_P3
/-- info: 'TwinPPACerts.cl0_nv4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv4_P3
/-- info: 'TwinPPACerts.closed_nv4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv4_P3
/-- info: 'TwinPPACerts.y1_nv4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv4_P3
/-- info: 'TwinPPACerts.y2_nv4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv4_P3
/-- info: 'TwinPPACerts.mlab_nv4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv4_P3
/-- info: 'TwinPPACerts.arg_nv4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv4_P3
/-- info: 'TwinPPACerts.sep_nv4_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv4_P3
/-- info: 'TwinPPACerts.n_nv2_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv2_P3
/-- info: 'TwinPPACerts.out_nv2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv2_P3
/-- info: 'TwinPPACerts.mem_nv2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv2_P3
/-- info: 'TwinPPACerts.range_nv2_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv2_P3
/-- info: 'TwinPPACerts.cl0_nv2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv2_P3
/-- info: 'TwinPPACerts.closed_nv2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv2_P3
/-- info: 'TwinPPACerts.y1_nv2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv2_P3
/-- info: 'TwinPPACerts.y2_nv2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv2_P3
/-- info: 'TwinPPACerts.mlab_nv2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv2_P3
/-- info: 'TwinPPACerts.arg_nv2_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv2_P3
/-- info: 'TwinPPACerts.sep_nv2_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv2_P3
/-- info: 'TwinPPACerts.n_nv6_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv6_P1
/-- info: 'TwinPPACerts.out_nv6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv6_P1
/-- info: 'TwinPPACerts.mem_nv6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv6_P1
/-- info: 'TwinPPACerts.range_nv6_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv6_P1
/-- info: 'TwinPPACerts.cl0_nv6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv6_P1
/-- info: 'TwinPPACerts.closed_nv6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv6_P1
/-- info: 'TwinPPACerts.y1_nv6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv6_P1
/-- info: 'TwinPPACerts.y2_nv6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv6_P1
/-- info: 'TwinPPACerts.mlab_nv6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv6_P1
/-- info: 'TwinPPACerts.arg_nv6_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv6_P1
/-- info: 'TwinPPACerts.sep_nv6_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv6_P1
/-- info: 'TwinPPACerts.n_nv6_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv6_P2
/-- info: 'TwinPPACerts.out_nv6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv6_P2
/-- info: 'TwinPPACerts.mem_nv6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv6_P2
/-- info: 'TwinPPACerts.range_nv6_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv6_P2
/-- info: 'TwinPPACerts.cl0_nv6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv6_P2
/-- info: 'TwinPPACerts.closed_nv6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv6_P2
/-- info: 'TwinPPACerts.y1_nv6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv6_P2
/-- info: 'TwinPPACerts.y2_nv6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv6_P2
/-- info: 'TwinPPACerts.mlab_nv6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv6_P2
/-- info: 'TwinPPACerts.arg_nv6_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv6_P2
/-- info: 'TwinPPACerts.sep_nv6_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv6_P2
/-- info: 'TwinPPACerts.n_nv4_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv4_P1
/-- info: 'TwinPPACerts.out_nv4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv4_P1
/-- info: 'TwinPPACerts.mem_nv4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv4_P1
/-- info: 'TwinPPACerts.range_nv4_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv4_P1
/-- info: 'TwinPPACerts.cl0_nv4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv4_P1
/-- info: 'TwinPPACerts.closed_nv4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv4_P1
/-- info: 'TwinPPACerts.y1_nv4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv4_P1
/-- info: 'TwinPPACerts.y2_nv4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv4_P1
/-- info: 'TwinPPACerts.mlab_nv4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv4_P1
/-- info: 'TwinPPACerts.arg_nv4_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv4_P1
/-- info: 'TwinPPACerts.sep_nv4_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv4_P1
/-- info: 'TwinPPACerts.n_nv2_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv2_P1
/-- info: 'TwinPPACerts.out_nv2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv2_P1
/-- info: 'TwinPPACerts.mem_nv2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv2_P1
/-- info: 'TwinPPACerts.range_nv2_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv2_P1
/-- info: 'TwinPPACerts.cl0_nv2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv2_P1
/-- info: 'TwinPPACerts.closed_nv2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv2_P1
/-- info: 'TwinPPACerts.y1_nv2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv2_P1
/-- info: 'TwinPPACerts.y2_nv2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv2_P1
/-- info: 'TwinPPACerts.mlab_nv2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv2_P1
/-- info: 'TwinPPACerts.arg_nv2_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv2_P1
/-- info: 'TwinPPACerts.sep_nv2_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv2_P1
/-- info: 'TwinPPACerts.n_nv4_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv4_P2
/-- info: 'TwinPPACerts.out_nv4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv4_P2
/-- info: 'TwinPPACerts.mem_nv4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv4_P2
/-- info: 'TwinPPACerts.range_nv4_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv4_P2
/-- info: 'TwinPPACerts.cl0_nv4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv4_P2
/-- info: 'TwinPPACerts.closed_nv4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv4_P2
/-- info: 'TwinPPACerts.y1_nv4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv4_P2
/-- info: 'TwinPPACerts.y2_nv4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv4_P2
/-- info: 'TwinPPACerts.mlab_nv4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv4_P2
/-- info: 'TwinPPACerts.arg_nv4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv4_P2
/-- info: 'TwinPPACerts.sep_nv4_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv4_P2
/-- info: 'TwinPPACerts.n_nv2_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv2_P2
/-- info: 'TwinPPACerts.out_nv2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv2_P2
/-- info: 'TwinPPACerts.mem_nv2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv2_P2
/-- info: 'TwinPPACerts.range_nv2_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv2_P2
/-- info: 'TwinPPACerts.cl0_nv2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv2_P2
/-- info: 'TwinPPACerts.closed_nv2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv2_P2
/-- info: 'TwinPPACerts.y1_nv2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv2_P2
/-- info: 'TwinPPACerts.y2_nv2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv2_P2
/-- info: 'TwinPPACerts.mlab_nv2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv2_P2
/-- info: 'TwinPPACerts.arg_nv2_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv2_P2
/-- info: 'TwinPPACerts.sep_nv2_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv2_P2
/-- info: 'TwinPPACerts.n_nv6_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv6_P4
/-- info: 'TwinPPACerts.out_nv6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv6_P4
/-- info: 'TwinPPACerts.mem_nv6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv6_P4
/-- info: 'TwinPPACerts.range_nv6_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv6_P4
/-- info: 'TwinPPACerts.cl0_nv6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv6_P4
/-- info: 'TwinPPACerts.cl1_nv6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_nv6_P4
/-- info: 'TwinPPACerts.closed_nv6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv6_P4
/-- info: 'TwinPPACerts.y1_nv6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv6_P4
/-- info: 'TwinPPACerts.y2_nv6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv6_P4
/-- info: 'TwinPPACerts.mlab_nv6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv6_P4
/-- info: 'TwinPPACerts.arg_nv6_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv6_P4
/-- info: 'TwinPPACerts.sep_nv6_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv6_P4
/-- info: 'TwinPPACerts.n_nv4_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv4_P4
/-- info: 'TwinPPACerts.out_nv4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv4_P4
/-- info: 'TwinPPACerts.mem_nv4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv4_P4
/-- info: 'TwinPPACerts.range_nv4_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv4_P4
/-- info: 'TwinPPACerts.cl0_nv4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv4_P4
/-- info: 'TwinPPACerts.cl1_nv4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_nv4_P4
/-- info: 'TwinPPACerts.closed_nv4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv4_P4
/-- info: 'TwinPPACerts.y1_nv4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv4_P4
/-- info: 'TwinPPACerts.y2_nv4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv4_P4
/-- info: 'TwinPPACerts.mlab_nv4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv4_P4
/-- info: 'TwinPPACerts.arg_nv4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv4_P4
/-- info: 'TwinPPACerts.sep_nv4_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv4_P4
/-- info: 'TwinPPACerts.n_nv2_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv2_P4
/-- info: 'TwinPPACerts.out_nv2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv2_P4
/-- info: 'TwinPPACerts.mem_nv2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv2_P4
/-- info: 'TwinPPACerts.range_nv2_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv2_P4
/-- info: 'TwinPPACerts.cl0_nv2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv2_P4
/-- info: 'TwinPPACerts.cl1_nv2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_nv2_P4
/-- info: 'TwinPPACerts.closed_nv2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv2_P4
/-- info: 'TwinPPACerts.y1_nv2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv2_P4
/-- info: 'TwinPPACerts.y2_nv2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv2_P4
/-- info: 'TwinPPACerts.mlab_nv2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv2_P4
/-- info: 'TwinPPACerts.arg_nv2_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv2_P4
/-- info: 'TwinPPACerts.sep_nv2_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv2_P4
/-- info: 'TwinPPACerts.n_nv5_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv5_P3
/-- info: 'TwinPPACerts.out_nv5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv5_P3
/-- info: 'TwinPPACerts.mem_nv5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv5_P3
/-- info: 'TwinPPACerts.range_nv5_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv5_P3
/-- info: 'TwinPPACerts.cl0_nv5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv5_P3
/-- info: 'TwinPPACerts.cl1_nv5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_nv5_P3
/-- info: 'TwinPPACerts.cl2_nv5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_nv5_P3
/-- info: 'TwinPPACerts.closed_nv5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv5_P3
/-- info: 'TwinPPACerts.y1_nv5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv5_P3
/-- info: 'TwinPPACerts.y2_nv5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv5_P3
/-- info: 'TwinPPACerts.mlab_nv5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv5_P3
/-- info: 'TwinPPACerts.arg_nv5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv5_P3
/-- info: 'TwinPPACerts.sep_nv5_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv5_P3
/-- info: 'TwinPPACerts.n_nv3_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv3_P3
/-- info: 'TwinPPACerts.out_nv3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv3_P3
/-- info: 'TwinPPACerts.mem_nv3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv3_P3
/-- info: 'TwinPPACerts.range_nv3_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv3_P3
/-- info: 'TwinPPACerts.cl0_nv3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv3_P3
/-- info: 'TwinPPACerts.cl1_nv3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_nv3_P3
/-- info: 'TwinPPACerts.cl2_nv3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_nv3_P3
/-- info: 'TwinPPACerts.closed_nv3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv3_P3
/-- info: 'TwinPPACerts.y1_nv3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv3_P3
/-- info: 'TwinPPACerts.y2_nv3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv3_P3
/-- info: 'TwinPPACerts.mlab_nv3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv3_P3
/-- info: 'TwinPPACerts.arg_nv3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv3_P3
/-- info: 'TwinPPACerts.sep_nv3_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv3_P3
/-- info: 'TwinPPACerts.n_nv1_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv1_P3
/-- info: 'TwinPPACerts.out_nv1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv1_P3
/-- info: 'TwinPPACerts.mem_nv1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv1_P3
/-- info: 'TwinPPACerts.range_nv1_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv1_P3
/-- info: 'TwinPPACerts.cl0_nv1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv1_P3
/-- info: 'TwinPPACerts.cl1_nv1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_nv1_P3
/-- info: 'TwinPPACerts.cl2_nv1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_nv1_P3
/-- info: 'TwinPPACerts.closed_nv1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv1_P3
/-- info: 'TwinPPACerts.y1_nv1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv1_P3
/-- info: 'TwinPPACerts.y2_nv1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv1_P3
/-- info: 'TwinPPACerts.mlab_nv1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv1_P3
/-- info: 'TwinPPACerts.arg_nv1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv1_P3
/-- info: 'TwinPPACerts.sep_nv1_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv1_P3
/-- info: 'TwinPPACerts.n_nv5_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv5_P1
/-- info: 'TwinPPACerts.out_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv5_P1
/-- info: 'TwinPPACerts.mem_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv5_P1
/-- info: 'TwinPPACerts.range_nv5_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv5_P1
/-- info: 'TwinPPACerts.cl0_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv5_P1
/-- info: 'TwinPPACerts.cl1_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_nv5_P1
/-- info: 'TwinPPACerts.cl2_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_nv5_P1
/-- info: 'TwinPPACerts.cl3_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_nv5_P1
/-- info: 'TwinPPACerts.cl4_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_nv5_P1
/-- info: 'TwinPPACerts.cl5_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl5_nv5_P1
/-- info: 'TwinPPACerts.cl6_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl6_nv5_P1
/-- info: 'TwinPPACerts.cl7_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl7_nv5_P1
/-- info: 'TwinPPACerts.cl8_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl8_nv5_P1
/-- info: 'TwinPPACerts.cl9_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl9_nv5_P1
/-- info: 'TwinPPACerts.cl10_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl10_nv5_P1
/-- info: 'TwinPPACerts.cl11_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl11_nv5_P1
/-- info: 'TwinPPACerts.cl12_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl12_nv5_P1
/-- info: 'TwinPPACerts.cl13_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl13_nv5_P1
/-- info: 'TwinPPACerts.cl14_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl14_nv5_P1
/-- info: 'TwinPPACerts.cl15_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl15_nv5_P1
/-- info: 'TwinPPACerts.cl16_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl16_nv5_P1
/-- info: 'TwinPPACerts.cl17_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl17_nv5_P1
/-- info: 'TwinPPACerts.cl18_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl18_nv5_P1
/-- info: 'TwinPPACerts.cl19_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl19_nv5_P1
/-- info: 'TwinPPACerts.cl20_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl20_nv5_P1
/-- info: 'TwinPPACerts.cl21_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl21_nv5_P1
/-- info: 'TwinPPACerts.cl22_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl22_nv5_P1
/-- info: 'TwinPPACerts.cl23_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl23_nv5_P1
/-- info: 'TwinPPACerts.cl24_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl24_nv5_P1
/-- info: 'TwinPPACerts.cl25_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl25_nv5_P1
/-- info: 'TwinPPACerts.cl26_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl26_nv5_P1
/-- info: 'TwinPPACerts.cl27_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl27_nv5_P1
/-- info: 'TwinPPACerts.cl28_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl28_nv5_P1
/-- info: 'TwinPPACerts.cl29_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl29_nv5_P1
/-- info: 'TwinPPACerts.cl30_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl30_nv5_P1
/-- info: 'TwinPPACerts.cl31_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl31_nv5_P1
/-- info: 'TwinPPACerts.cl32_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl32_nv5_P1
/-- info: 'TwinPPACerts.cl33_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl33_nv5_P1
/-- info: 'TwinPPACerts.cl34_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl34_nv5_P1
/-- info: 'TwinPPACerts.cl35_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl35_nv5_P1
/-- info: 'TwinPPACerts.cl36_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl36_nv5_P1
/-- info: 'TwinPPACerts.cl37_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl37_nv5_P1
/-- info: 'TwinPPACerts.cl38_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl38_nv5_P1
/-- info: 'TwinPPACerts.cl39_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl39_nv5_P1
/-- info: 'TwinPPACerts.cl40_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl40_nv5_P1
/-- info: 'TwinPPACerts.cl41_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl41_nv5_P1
/-- info: 'TwinPPACerts.cl42_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl42_nv5_P1
/-- info: 'TwinPPACerts.cl43_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl43_nv5_P1
/-- info: 'TwinPPACerts.cl44_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl44_nv5_P1
/-- info: 'TwinPPACerts.cl45_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl45_nv5_P1
/-- info: 'TwinPPACerts.cl46_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl46_nv5_P1
/-- info: 'TwinPPACerts.cl47_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl47_nv5_P1
/-- info: 'TwinPPACerts.cl48_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl48_nv5_P1
/-- info: 'TwinPPACerts.cl49_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl49_nv5_P1
/-- info: 'TwinPPACerts.cl50_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl50_nv5_P1
/-- info: 'TwinPPACerts.cl51_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl51_nv5_P1
/-- info: 'TwinPPACerts.cl52_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl52_nv5_P1
/-- info: 'TwinPPACerts.cl53_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl53_nv5_P1
/-- info: 'TwinPPACerts.cl54_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl54_nv5_P1
/-- info: 'TwinPPACerts.cl55_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl55_nv5_P1
/-- info: 'TwinPPACerts.cl56_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl56_nv5_P1
/-- info: 'TwinPPACerts.closed_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv5_P1
/-- info: 'TwinPPACerts.y1_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv5_P1
/-- info: 'TwinPPACerts.y2_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv5_P1
/-- info: 'TwinPPACerts.mlab_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv5_P1
/-- info: 'TwinPPACerts.arg_nv5_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv5_P1
/-- info: 'TwinPPACerts.sep_nv5_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv5_P1
/-- info: 'TwinPPACerts.n_nv3_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv3_P1
/-- info: 'TwinPPACerts.out_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv3_P1
/-- info: 'TwinPPACerts.mem_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv3_P1
/-- info: 'TwinPPACerts.range_nv3_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv3_P1
/-- info: 'TwinPPACerts.cl0_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv3_P1
/-- info: 'TwinPPACerts.cl1_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_nv3_P1
/-- info: 'TwinPPACerts.cl2_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_nv3_P1
/-- info: 'TwinPPACerts.cl3_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_nv3_P1
/-- info: 'TwinPPACerts.cl4_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_nv3_P1
/-- info: 'TwinPPACerts.cl5_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl5_nv3_P1
/-- info: 'TwinPPACerts.cl6_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl6_nv3_P1
/-- info: 'TwinPPACerts.cl7_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl7_nv3_P1
/-- info: 'TwinPPACerts.cl8_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl8_nv3_P1
/-- info: 'TwinPPACerts.cl9_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl9_nv3_P1
/-- info: 'TwinPPACerts.cl10_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl10_nv3_P1
/-- info: 'TwinPPACerts.cl11_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl11_nv3_P1
/-- info: 'TwinPPACerts.cl12_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl12_nv3_P1
/-- info: 'TwinPPACerts.cl13_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl13_nv3_P1
/-- info: 'TwinPPACerts.cl14_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl14_nv3_P1
/-- info: 'TwinPPACerts.cl15_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl15_nv3_P1
/-- info: 'TwinPPACerts.cl16_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl16_nv3_P1
/-- info: 'TwinPPACerts.cl17_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl17_nv3_P1
/-- info: 'TwinPPACerts.cl18_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl18_nv3_P1
/-- info: 'TwinPPACerts.cl19_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl19_nv3_P1
/-- info: 'TwinPPACerts.cl20_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl20_nv3_P1
/-- info: 'TwinPPACerts.cl21_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl21_nv3_P1
/-- info: 'TwinPPACerts.cl22_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl22_nv3_P1
/-- info: 'TwinPPACerts.cl23_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl23_nv3_P1
/-- info: 'TwinPPACerts.cl24_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl24_nv3_P1
/-- info: 'TwinPPACerts.cl25_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl25_nv3_P1
/-- info: 'TwinPPACerts.cl26_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl26_nv3_P1
/-- info: 'TwinPPACerts.cl27_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl27_nv3_P1
/-- info: 'TwinPPACerts.cl28_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl28_nv3_P1
/-- info: 'TwinPPACerts.cl29_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl29_nv3_P1
/-- info: 'TwinPPACerts.cl30_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl30_nv3_P1
/-- info: 'TwinPPACerts.cl31_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl31_nv3_P1
/-- info: 'TwinPPACerts.cl32_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl32_nv3_P1
/-- info: 'TwinPPACerts.cl33_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl33_nv3_P1
/-- info: 'TwinPPACerts.cl34_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl34_nv3_P1
/-- info: 'TwinPPACerts.cl35_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl35_nv3_P1
/-- info: 'TwinPPACerts.cl36_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl36_nv3_P1
/-- info: 'TwinPPACerts.cl37_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl37_nv3_P1
/-- info: 'TwinPPACerts.cl38_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl38_nv3_P1
/-- info: 'TwinPPACerts.cl39_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl39_nv3_P1
/-- info: 'TwinPPACerts.cl40_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl40_nv3_P1
/-- info: 'TwinPPACerts.cl41_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl41_nv3_P1
/-- info: 'TwinPPACerts.cl42_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl42_nv3_P1
/-- info: 'TwinPPACerts.cl43_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl43_nv3_P1
/-- info: 'TwinPPACerts.cl44_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl44_nv3_P1
/-- info: 'TwinPPACerts.cl45_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl45_nv3_P1
/-- info: 'TwinPPACerts.cl46_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl46_nv3_P1
/-- info: 'TwinPPACerts.cl47_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl47_nv3_P1
/-- info: 'TwinPPACerts.cl48_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl48_nv3_P1
/-- info: 'TwinPPACerts.cl49_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl49_nv3_P1
/-- info: 'TwinPPACerts.cl50_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl50_nv3_P1
/-- info: 'TwinPPACerts.cl51_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl51_nv3_P1
/-- info: 'TwinPPACerts.cl52_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl52_nv3_P1
/-- info: 'TwinPPACerts.cl53_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl53_nv3_P1
/-- info: 'TwinPPACerts.cl54_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl54_nv3_P1
/-- info: 'TwinPPACerts.cl55_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl55_nv3_P1
/-- info: 'TwinPPACerts.cl56_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl56_nv3_P1
/-- info: 'TwinPPACerts.closed_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv3_P1
/-- info: 'TwinPPACerts.y1_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv3_P1
/-- info: 'TwinPPACerts.y2_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv3_P1
/-- info: 'TwinPPACerts.mlab_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv3_P1
/-- info: 'TwinPPACerts.arg_nv3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv3_P1
/-- info: 'TwinPPACerts.sep_nv3_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv3_P1
/-- info: 'TwinPPACerts.n_nv1_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_nv1_P1
/-- info: 'TwinPPACerts.out_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_nv1_P1
/-- info: 'TwinPPACerts.mem_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_nv1_P1
/-- info: 'TwinPPACerts.range_nv1_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_nv1_P1
/-- info: 'TwinPPACerts.cl0_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_nv1_P1
/-- info: 'TwinPPACerts.cl1_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_nv1_P1
/-- info: 'TwinPPACerts.cl2_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_nv1_P1
/-- info: 'TwinPPACerts.cl3_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_nv1_P1
/-- info: 'TwinPPACerts.cl4_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_nv1_P1
/-- info: 'TwinPPACerts.cl5_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl5_nv1_P1
/-- info: 'TwinPPACerts.cl6_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl6_nv1_P1
/-- info: 'TwinPPACerts.cl7_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl7_nv1_P1
/-- info: 'TwinPPACerts.cl8_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl8_nv1_P1
/-- info: 'TwinPPACerts.cl9_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl9_nv1_P1
/-- info: 'TwinPPACerts.cl10_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl10_nv1_P1
/-- info: 'TwinPPACerts.cl11_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl11_nv1_P1
/-- info: 'TwinPPACerts.cl12_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl12_nv1_P1
/-- info: 'TwinPPACerts.cl13_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl13_nv1_P1
/-- info: 'TwinPPACerts.cl14_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl14_nv1_P1
/-- info: 'TwinPPACerts.cl15_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl15_nv1_P1
/-- info: 'TwinPPACerts.cl16_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl16_nv1_P1
/-- info: 'TwinPPACerts.cl17_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl17_nv1_P1
/-- info: 'TwinPPACerts.cl18_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl18_nv1_P1
/-- info: 'TwinPPACerts.cl19_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl19_nv1_P1
/-- info: 'TwinPPACerts.cl20_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl20_nv1_P1
/-- info: 'TwinPPACerts.cl21_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl21_nv1_P1
/-- info: 'TwinPPACerts.cl22_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl22_nv1_P1
/-- info: 'TwinPPACerts.cl23_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl23_nv1_P1
/-- info: 'TwinPPACerts.cl24_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl24_nv1_P1
/-- info: 'TwinPPACerts.cl25_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl25_nv1_P1
/-- info: 'TwinPPACerts.cl26_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl26_nv1_P1
/-- info: 'TwinPPACerts.cl27_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl27_nv1_P1
/-- info: 'TwinPPACerts.cl28_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl28_nv1_P1
/-- info: 'TwinPPACerts.cl29_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl29_nv1_P1
/-- info: 'TwinPPACerts.cl30_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl30_nv1_P1
/-- info: 'TwinPPACerts.cl31_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl31_nv1_P1
/-- info: 'TwinPPACerts.cl32_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl32_nv1_P1
/-- info: 'TwinPPACerts.cl33_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl33_nv1_P1
/-- info: 'TwinPPACerts.cl34_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl34_nv1_P1
/-- info: 'TwinPPACerts.cl35_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl35_nv1_P1
/-- info: 'TwinPPACerts.cl36_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl36_nv1_P1
/-- info: 'TwinPPACerts.cl37_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl37_nv1_P1
/-- info: 'TwinPPACerts.cl38_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl38_nv1_P1
/-- info: 'TwinPPACerts.cl39_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl39_nv1_P1
/-- info: 'TwinPPACerts.cl40_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl40_nv1_P1
/-- info: 'TwinPPACerts.cl41_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl41_nv1_P1
/-- info: 'TwinPPACerts.cl42_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl42_nv1_P1
/-- info: 'TwinPPACerts.cl43_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl43_nv1_P1
/-- info: 'TwinPPACerts.cl44_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl44_nv1_P1
/-- info: 'TwinPPACerts.cl45_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl45_nv1_P1
/-- info: 'TwinPPACerts.cl46_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl46_nv1_P1
/-- info: 'TwinPPACerts.cl47_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl47_nv1_P1
/-- info: 'TwinPPACerts.cl48_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl48_nv1_P1
/-- info: 'TwinPPACerts.cl49_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl49_nv1_P1
/-- info: 'TwinPPACerts.cl50_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl50_nv1_P1
/-- info: 'TwinPPACerts.cl51_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl51_nv1_P1
/-- info: 'TwinPPACerts.cl52_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl52_nv1_P1
/-- info: 'TwinPPACerts.cl53_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl53_nv1_P1
/-- info: 'TwinPPACerts.cl54_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl54_nv1_P1
/-- info: 'TwinPPACerts.cl55_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl55_nv1_P1
/-- info: 'TwinPPACerts.cl56_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl56_nv1_P1
/-- info: 'TwinPPACerts.closed_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_nv1_P1
/-- info: 'TwinPPACerts.y1_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_nv1_P1
/-- info: 'TwinPPACerts.y2_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_nv1_P1
/-- info: 'TwinPPACerts.mlab_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_nv1_P1
/-- info: 'TwinPPACerts.arg_nv1_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_nv1_P1
/-- info: 'TwinPPACerts.sep_nv1_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_nv1_P1
/-- info: 'TwinPPACerts.n_om8_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om8_P2
/-- info: 'TwinPPACerts.out_om8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om8_P2
/-- info: 'TwinPPACerts.mem_om8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om8_P2
/-- info: 'TwinPPACerts.range_om8_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om8_P2
/-- info: 'TwinPPACerts.cl0_om8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om8_P2
/-- info: 'TwinPPACerts.cl1_om8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om8_P2
/-- info: 'TwinPPACerts.closed_om8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om8_P2
/-- info: 'TwinPPACerts.y1_om8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om8_P2
/-- info: 'TwinPPACerts.y2_om8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om8_P2
/-- info: 'TwinPPACerts.mlab_om8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om8_P2
/-- info: 'TwinPPACerts.arg_om8_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om8_P2
/-- info: 'TwinPPACerts.sep_om8_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om8_P2
/-- info: 'TwinPPACerts.n_om9_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om9_P2
/-- info: 'TwinPPACerts.out_om9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om9_P2
/-- info: 'TwinPPACerts.mem_om9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om9_P2
/-- info: 'TwinPPACerts.range_om9_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om9_P2
/-- info: 'TwinPPACerts.cl0_om9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om9_P2
/-- info: 'TwinPPACerts.cl1_om9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om9_P2
/-- info: 'TwinPPACerts.closed_om9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om9_P2
/-- info: 'TwinPPACerts.y1_om9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om9_P2
/-- info: 'TwinPPACerts.y2_om9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om9_P2
/-- info: 'TwinPPACerts.mlab_om9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om9_P2
/-- info: 'TwinPPACerts.arg_om9_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om9_P2
/-- info: 'TwinPPACerts.sep_om9_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om9_P2
/-- info: 'TwinPPACerts.n_om1_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om1_P2
/-- info: 'TwinPPACerts.out_om1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om1_P2
/-- info: 'TwinPPACerts.mem_om1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om1_P2
/-- info: 'TwinPPACerts.range_om1_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om1_P2
/-- info: 'TwinPPACerts.cl0_om1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om1_P2
/-- info: 'TwinPPACerts.cl1_om1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om1_P2
/-- info: 'TwinPPACerts.closed_om1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om1_P2
/-- info: 'TwinPPACerts.y1_om1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om1_P2
/-- info: 'TwinPPACerts.y2_om1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om1_P2
/-- info: 'TwinPPACerts.mlab_om1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om1_P2
/-- info: 'TwinPPACerts.arg_om1_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om1_P2
/-- info: 'TwinPPACerts.sep_om1_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om1_P2
/-- info: 'TwinPPACerts.n_om10_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om10_P2
/-- info: 'TwinPPACerts.out_om10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om10_P2
/-- info: 'TwinPPACerts.mem_om10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om10_P2
/-- info: 'TwinPPACerts.range_om10_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om10_P2
/-- info: 'TwinPPACerts.cl0_om10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om10_P2
/-- info: 'TwinPPACerts.cl1_om10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om10_P2
/-- info: 'TwinPPACerts.closed_om10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om10_P2
/-- info: 'TwinPPACerts.y1_om10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om10_P2
/-- info: 'TwinPPACerts.y2_om10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om10_P2
/-- info: 'TwinPPACerts.mlab_om10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om10_P2
/-- info: 'TwinPPACerts.arg_om10_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om10_P2
/-- info: 'TwinPPACerts.sep_om10_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om10_P2
/-- info: 'TwinPPACerts.n_om4_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om4_P2
/-- info: 'TwinPPACerts.out_om4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om4_P2
/-- info: 'TwinPPACerts.mem_om4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om4_P2
/-- info: 'TwinPPACerts.range_om4_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om4_P2
/-- info: 'TwinPPACerts.cl0_om4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om4_P2
/-- info: 'TwinPPACerts.cl1_om4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om4_P2
/-- info: 'TwinPPACerts.closed_om4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om4_P2
/-- info: 'TwinPPACerts.y1_om4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om4_P2
/-- info: 'TwinPPACerts.y2_om4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om4_P2
/-- info: 'TwinPPACerts.mlab_om4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om4_P2
/-- info: 'TwinPPACerts.arg_om4_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om4_P2
/-- info: 'TwinPPACerts.sep_om4_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om4_P2
/-- info: 'TwinPPACerts.n_om5_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om5_P2
/-- info: 'TwinPPACerts.out_om5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om5_P2
/-- info: 'TwinPPACerts.mem_om5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om5_P2
/-- info: 'TwinPPACerts.range_om5_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om5_P2
/-- info: 'TwinPPACerts.cl0_om5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om5_P2
/-- info: 'TwinPPACerts.cl1_om5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om5_P2
/-- info: 'TwinPPACerts.closed_om5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om5_P2
/-- info: 'TwinPPACerts.y1_om5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om5_P2
/-- info: 'TwinPPACerts.y2_om5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om5_P2
/-- info: 'TwinPPACerts.mlab_om5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om5_P2
/-- info: 'TwinPPACerts.arg_om5_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om5_P2
/-- info: 'TwinPPACerts.sep_om5_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om5_P2
/-- info: 'TwinPPACerts.n_om12_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om12_P2
/-- info: 'TwinPPACerts.out_om12_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om12_P2
/-- info: 'TwinPPACerts.mem_om12_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om12_P2
/-- info: 'TwinPPACerts.range_om12_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om12_P2
/-- info: 'TwinPPACerts.cl0_om12_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om12_P2
/-- info: 'TwinPPACerts.cl1_om12_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om12_P2
/-- info: 'TwinPPACerts.closed_om12_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om12_P2
/-- info: 'TwinPPACerts.y1_om12_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om12_P2
/-- info: 'TwinPPACerts.y2_om12_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om12_P2
/-- info: 'TwinPPACerts.mlab_om12_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om12_P2
/-- info: 'TwinPPACerts.arg_om12_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om12_P2
/-- info: 'TwinPPACerts.sep_om12_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om12_P2
/-- info: 'TwinPPACerts.n_om3_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om3_P2
/-- info: 'TwinPPACerts.out_om3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om3_P2
/-- info: 'TwinPPACerts.mem_om3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om3_P2
/-- info: 'TwinPPACerts.range_om3_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om3_P2
/-- info: 'TwinPPACerts.cl0_om3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om3_P2
/-- info: 'TwinPPACerts.cl1_om3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om3_P2
/-- info: 'TwinPPACerts.cl2_om3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om3_P2
/-- info: 'TwinPPACerts.closed_om3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om3_P2
/-- info: 'TwinPPACerts.y1_om3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om3_P2
/-- info: 'TwinPPACerts.y2_om3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om3_P2
/-- info: 'TwinPPACerts.mlab_om3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om3_P2
/-- info: 'TwinPPACerts.arg_om3_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om3_P2
/-- info: 'TwinPPACerts.sep_om3_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om3_P2
/-- info: 'TwinPPACerts.n_om7_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om7_P2
/-- info: 'TwinPPACerts.out_om7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om7_P2
/-- info: 'TwinPPACerts.mem_om7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om7_P2
/-- info: 'TwinPPACerts.range_om7_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om7_P2
/-- info: 'TwinPPACerts.cl0_om7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om7_P2
/-- info: 'TwinPPACerts.cl1_om7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om7_P2
/-- info: 'TwinPPACerts.closed_om7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om7_P2
/-- info: 'TwinPPACerts.y1_om7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om7_P2
/-- info: 'TwinPPACerts.y2_om7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om7_P2
/-- info: 'TwinPPACerts.mlab_om7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om7_P2
/-- info: 'TwinPPACerts.arg_om7_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om7_P2
/-- info: 'TwinPPACerts.sep_om7_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om7_P2
/-- info: 'TwinPPACerts.n_om3_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om3_P1
/-- info: 'TwinPPACerts.out_om3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om3_P1
/-- info: 'TwinPPACerts.mem_om3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om3_P1
/-- info: 'TwinPPACerts.range_om3_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om3_P1
/-- info: 'TwinPPACerts.cl0_om3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om3_P1
/-- info: 'TwinPPACerts.cl1_om3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om3_P1
/-- info: 'TwinPPACerts.cl2_om3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om3_P1
/-- info: 'TwinPPACerts.cl3_om3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om3_P1
/-- info: 'TwinPPACerts.closed_om3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om3_P1
/-- info: 'TwinPPACerts.y1_om3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om3_P1
/-- info: 'TwinPPACerts.y2_om3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om3_P1
/-- info: 'TwinPPACerts.mlab_om3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om3_P1
/-- info: 'TwinPPACerts.arg_om3_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om3_P1
/-- info: 'TwinPPACerts.sep_om3_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om3_P1
/-- info: 'TwinPPACerts.n_om8_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om8_P4
/-- info: 'TwinPPACerts.out_om8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om8_P4
/-- info: 'TwinPPACerts.mem_om8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om8_P4
/-- info: 'TwinPPACerts.range_om8_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om8_P4
/-- info: 'TwinPPACerts.cl0_om8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om8_P4
/-- info: 'TwinPPACerts.cl1_om8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om8_P4
/-- info: 'TwinPPACerts.cl2_om8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om8_P4
/-- info: 'TwinPPACerts.cl3_om8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om8_P4
/-- info: 'TwinPPACerts.cl4_om8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_om8_P4
/-- info: 'TwinPPACerts.closed_om8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om8_P4
/-- info: 'TwinPPACerts.y1_om8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om8_P4
/-- info: 'TwinPPACerts.y2_om8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om8_P4
/-- info: 'TwinPPACerts.mlab_om8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om8_P4
/-- info: 'TwinPPACerts.arg_om8_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om8_P4
/-- info: 'TwinPPACerts.sep_om8_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om8_P4
/-- info: 'TwinPPACerts.n_om9_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om9_P4
/-- info: 'TwinPPACerts.out_om9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om9_P4
/-- info: 'TwinPPACerts.mem_om9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om9_P4
/-- info: 'TwinPPACerts.range_om9_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om9_P4
/-- info: 'TwinPPACerts.cl0_om9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om9_P4
/-- info: 'TwinPPACerts.cl1_om9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om9_P4
/-- info: 'TwinPPACerts.cl2_om9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om9_P4
/-- info: 'TwinPPACerts.cl3_om9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om9_P4
/-- info: 'TwinPPACerts.cl4_om9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_om9_P4
/-- info: 'TwinPPACerts.closed_om9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om9_P4
/-- info: 'TwinPPACerts.y1_om9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om9_P4
/-- info: 'TwinPPACerts.y2_om9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om9_P4
/-- info: 'TwinPPACerts.mlab_om9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om9_P4
/-- info: 'TwinPPACerts.arg_om9_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om9_P4
/-- info: 'TwinPPACerts.sep_om9_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om9_P4
/-- info: 'TwinPPACerts.n_om1_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om1_P4
/-- info: 'TwinPPACerts.out_om1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om1_P4
/-- info: 'TwinPPACerts.mem_om1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om1_P4
/-- info: 'TwinPPACerts.range_om1_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om1_P4
/-- info: 'TwinPPACerts.cl0_om1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om1_P4
/-- info: 'TwinPPACerts.cl1_om1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om1_P4
/-- info: 'TwinPPACerts.cl2_om1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om1_P4
/-- info: 'TwinPPACerts.cl3_om1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om1_P4
/-- info: 'TwinPPACerts.cl4_om1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_om1_P4
/-- info: 'TwinPPACerts.closed_om1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om1_P4
/-- info: 'TwinPPACerts.y1_om1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om1_P4
/-- info: 'TwinPPACerts.y2_om1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om1_P4
/-- info: 'TwinPPACerts.mlab_om1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om1_P4
/-- info: 'TwinPPACerts.arg_om1_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om1_P4
/-- info: 'TwinPPACerts.sep_om1_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om1_P4
/-- info: 'TwinPPACerts.n_om10_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om10_P4
/-- info: 'TwinPPACerts.out_om10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om10_P4
/-- info: 'TwinPPACerts.mem_om10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om10_P4
/-- info: 'TwinPPACerts.range_om10_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om10_P4
/-- info: 'TwinPPACerts.cl0_om10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om10_P4
/-- info: 'TwinPPACerts.cl1_om10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om10_P4
/-- info: 'TwinPPACerts.cl2_om10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om10_P4
/-- info: 'TwinPPACerts.cl3_om10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om10_P4
/-- info: 'TwinPPACerts.cl4_om10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_om10_P4
/-- info: 'TwinPPACerts.closed_om10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om10_P4
/-- info: 'TwinPPACerts.y1_om10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om10_P4
/-- info: 'TwinPPACerts.y2_om10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om10_P4
/-- info: 'TwinPPACerts.mlab_om10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om10_P4
/-- info: 'TwinPPACerts.arg_om10_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om10_P4
/-- info: 'TwinPPACerts.sep_om10_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om10_P4
/-- info: 'TwinPPACerts.n_om4_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om4_P4
/-- info: 'TwinPPACerts.out_om4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om4_P4
/-- info: 'TwinPPACerts.mem_om4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om4_P4
/-- info: 'TwinPPACerts.range_om4_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om4_P4
/-- info: 'TwinPPACerts.cl0_om4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om4_P4
/-- info: 'TwinPPACerts.cl1_om4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om4_P4
/-- info: 'TwinPPACerts.cl2_om4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om4_P4
/-- info: 'TwinPPACerts.cl3_om4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om4_P4
/-- info: 'TwinPPACerts.cl4_om4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_om4_P4
/-- info: 'TwinPPACerts.closed_om4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om4_P4
/-- info: 'TwinPPACerts.y1_om4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om4_P4
/-- info: 'TwinPPACerts.y2_om4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om4_P4
/-- info: 'TwinPPACerts.mlab_om4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om4_P4
/-- info: 'TwinPPACerts.arg_om4_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om4_P4
/-- info: 'TwinPPACerts.sep_om4_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om4_P4
/-- info: 'TwinPPACerts.n_om5_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om5_P4
/-- info: 'TwinPPACerts.out_om5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om5_P4
/-- info: 'TwinPPACerts.mem_om5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om5_P4
/-- info: 'TwinPPACerts.range_om5_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om5_P4
/-- info: 'TwinPPACerts.cl0_om5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om5_P4
/-- info: 'TwinPPACerts.cl1_om5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om5_P4
/-- info: 'TwinPPACerts.cl2_om5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om5_P4
/-- info: 'TwinPPACerts.cl3_om5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om5_P4
/-- info: 'TwinPPACerts.cl4_om5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_om5_P4
/-- info: 'TwinPPACerts.closed_om5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om5_P4
/-- info: 'TwinPPACerts.y1_om5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om5_P4
/-- info: 'TwinPPACerts.y2_om5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om5_P4
/-- info: 'TwinPPACerts.mlab_om5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om5_P4
/-- info: 'TwinPPACerts.arg_om5_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om5_P4
/-- info: 'TwinPPACerts.sep_om5_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om5_P4
/-- info: 'TwinPPACerts.n_om12_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om12_P4
/-- info: 'TwinPPACerts.out_om12_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om12_P4
/-- info: 'TwinPPACerts.mem_om12_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om12_P4
/-- info: 'TwinPPACerts.range_om12_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om12_P4
/-- info: 'TwinPPACerts.cl0_om12_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om12_P4
/-- info: 'TwinPPACerts.cl1_om12_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om12_P4
/-- info: 'TwinPPACerts.cl2_om12_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om12_P4
/-- info: 'TwinPPACerts.cl3_om12_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om12_P4
/-- info: 'TwinPPACerts.cl4_om12_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_om12_P4
/-- info: 'TwinPPACerts.closed_om12_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om12_P4
/-- info: 'TwinPPACerts.y1_om12_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om12_P4
/-- info: 'TwinPPACerts.y2_om12_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om12_P4
/-- info: 'TwinPPACerts.mlab_om12_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om12_P4
/-- info: 'TwinPPACerts.arg_om12_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om12_P4
/-- info: 'TwinPPACerts.sep_om12_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om12_P4
/-- info: 'TwinPPACerts.n_om7_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om7_P4
/-- info: 'TwinPPACerts.out_om7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om7_P4
/-- info: 'TwinPPACerts.mem_om7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om7_P4
/-- info: 'TwinPPACerts.range_om7_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om7_P4
/-- info: 'TwinPPACerts.cl0_om7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om7_P4
/-- info: 'TwinPPACerts.cl1_om7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om7_P4
/-- info: 'TwinPPACerts.cl2_om7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om7_P4
/-- info: 'TwinPPACerts.cl3_om7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om7_P4
/-- info: 'TwinPPACerts.cl4_om7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_om7_P4
/-- info: 'TwinPPACerts.closed_om7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om7_P4
/-- info: 'TwinPPACerts.y1_om7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om7_P4
/-- info: 'TwinPPACerts.y2_om7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om7_P4
/-- info: 'TwinPPACerts.mlab_om7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om7_P4
/-- info: 'TwinPPACerts.arg_om7_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om7_P4
/-- info: 'TwinPPACerts.sep_om7_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om7_P4
/-- info: 'TwinPPACerts.n_om3_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om3_P4
/-- info: 'TwinPPACerts.out_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om3_P4
/-- info: 'TwinPPACerts.mem_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om3_P4
/-- info: 'TwinPPACerts.range_om3_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om3_P4
/-- info: 'TwinPPACerts.cl0_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om3_P4
/-- info: 'TwinPPACerts.cl1_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om3_P4
/-- info: 'TwinPPACerts.cl2_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om3_P4
/-- info: 'TwinPPACerts.cl3_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om3_P4
/-- info: 'TwinPPACerts.cl4_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_om3_P4
/-- info: 'TwinPPACerts.cl5_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl5_om3_P4
/-- info: 'TwinPPACerts.cl6_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl6_om3_P4
/-- info: 'TwinPPACerts.cl7_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl7_om3_P4
/-- info: 'TwinPPACerts.cl8_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl8_om3_P4
/-- info: 'TwinPPACerts.closed_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om3_P4
/-- info: 'TwinPPACerts.y1_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om3_P4
/-- info: 'TwinPPACerts.y2_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om3_P4
/-- info: 'TwinPPACerts.mlab_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om3_P4
/-- info: 'TwinPPACerts.arg_om3_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om3_P4
/-- info: 'TwinPPACerts.sep_om3_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om3_P4
/-- info: 'TwinPPACerts.n_om8_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om8_P3
/-- info: 'TwinPPACerts.out_om8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om8_P3
/-- info: 'TwinPPACerts.mem_om8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om8_P3
/-- info: 'TwinPPACerts.range_om8_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om8_P3
/-- info: 'TwinPPACerts.cl0_om8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om8_P3
/-- info: 'TwinPPACerts.cl1_om8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om8_P3
/-- info: 'TwinPPACerts.cl2_om8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om8_P3
/-- info: 'TwinPPACerts.closed_om8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om8_P3
/-- info: 'TwinPPACerts.y1_om8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om8_P3
/-- info: 'TwinPPACerts.y2_om8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om8_P3
/-- info: 'TwinPPACerts.mlab_om8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om8_P3
/-- info: 'TwinPPACerts.arg_om8_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om8_P3
/-- info: 'TwinPPACerts.sep_om8_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om8_P3
/-- info: 'TwinPPACerts.n_om4_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om4_P3
/-- info: 'TwinPPACerts.out_om4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om4_P3
/-- info: 'TwinPPACerts.mem_om4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om4_P3
/-- info: 'TwinPPACerts.range_om4_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om4_P3
/-- info: 'TwinPPACerts.cl0_om4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om4_P3
/-- info: 'TwinPPACerts.cl1_om4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om4_P3
/-- info: 'TwinPPACerts.cl2_om4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om4_P3
/-- info: 'TwinPPACerts.closed_om4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om4_P3
/-- info: 'TwinPPACerts.y1_om4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om4_P3
/-- info: 'TwinPPACerts.y2_om4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om4_P3
/-- info: 'TwinPPACerts.mlab_om4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om4_P3
/-- info: 'TwinPPACerts.arg_om4_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om4_P3
/-- info: 'TwinPPACerts.sep_om4_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om4_P3
/-- info: 'TwinPPACerts.n_om9_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om9_P3
/-- info: 'TwinPPACerts.out_om9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om9_P3
/-- info: 'TwinPPACerts.mem_om9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om9_P3
/-- info: 'TwinPPACerts.range_om9_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om9_P3
/-- info: 'TwinPPACerts.cl0_om9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om9_P3
/-- info: 'TwinPPACerts.cl1_om9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om9_P3
/-- info: 'TwinPPACerts.cl2_om9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om9_P3
/-- info: 'TwinPPACerts.closed_om9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om9_P3
/-- info: 'TwinPPACerts.y1_om9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om9_P3
/-- info: 'TwinPPACerts.y2_om9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om9_P3
/-- info: 'TwinPPACerts.mlab_om9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om9_P3
/-- info: 'TwinPPACerts.arg_om9_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om9_P3
/-- info: 'TwinPPACerts.sep_om9_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om9_P3
/-- info: 'TwinPPACerts.n_om11_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om11_P3
/-- info: 'TwinPPACerts.out_om11_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om11_P3
/-- info: 'TwinPPACerts.mem_om11_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om11_P3
/-- info: 'TwinPPACerts.range_om11_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om11_P3
/-- info: 'TwinPPACerts.cl0_om11_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om11_P3
/-- info: 'TwinPPACerts.cl1_om11_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om11_P3
/-- info: 'TwinPPACerts.cl2_om11_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om11_P3
/-- info: 'TwinPPACerts.closed_om11_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om11_P3
/-- info: 'TwinPPACerts.y1_om11_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om11_P3
/-- info: 'TwinPPACerts.y2_om11_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om11_P3
/-- info: 'TwinPPACerts.mlab_om11_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om11_P3
/-- info: 'TwinPPACerts.arg_om11_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om11_P3
/-- info: 'TwinPPACerts.sep_om11_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om11_P3
/-- info: 'TwinPPACerts.n_om6_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om6_P3
/-- info: 'TwinPPACerts.out_om6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om6_P3
/-- info: 'TwinPPACerts.mem_om6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om6_P3
/-- info: 'TwinPPACerts.range_om6_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om6_P3
/-- info: 'TwinPPACerts.cl0_om6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om6_P3
/-- info: 'TwinPPACerts.cl1_om6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om6_P3
/-- info: 'TwinPPACerts.cl2_om6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om6_P3
/-- info: 'TwinPPACerts.closed_om6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om6_P3
/-- info: 'TwinPPACerts.y1_om6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om6_P3
/-- info: 'TwinPPACerts.y2_om6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om6_P3
/-- info: 'TwinPPACerts.mlab_om6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om6_P3
/-- info: 'TwinPPACerts.arg_om6_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om6_P3
/-- info: 'TwinPPACerts.sep_om6_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om6_P3
/-- info: 'TwinPPACerts.n_om10_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om10_P3
/-- info: 'TwinPPACerts.out_om10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om10_P3
/-- info: 'TwinPPACerts.mem_om10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om10_P3
/-- info: 'TwinPPACerts.range_om10_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om10_P3
/-- info: 'TwinPPACerts.cl0_om10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om10_P3
/-- info: 'TwinPPACerts.cl1_om10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om10_P3
/-- info: 'TwinPPACerts.cl2_om10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om10_P3
/-- info: 'TwinPPACerts.closed_om10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om10_P3
/-- info: 'TwinPPACerts.y1_om10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om10_P3
/-- info: 'TwinPPACerts.y2_om10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om10_P3
/-- info: 'TwinPPACerts.mlab_om10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om10_P3
/-- info: 'TwinPPACerts.arg_om10_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om10_P3
/-- info: 'TwinPPACerts.sep_om10_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om10_P3
/-- info: 'TwinPPACerts.n_om1_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om1_P3
/-- info: 'TwinPPACerts.out_om1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om1_P3
/-- info: 'TwinPPACerts.mem_om1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om1_P3
/-- info: 'TwinPPACerts.range_om1_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om1_P3
/-- info: 'TwinPPACerts.cl0_om1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om1_P3
/-- info: 'TwinPPACerts.cl1_om1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om1_P3
/-- info: 'TwinPPACerts.cl2_om1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om1_P3
/-- info: 'TwinPPACerts.closed_om1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om1_P3
/-- info: 'TwinPPACerts.y1_om1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om1_P3
/-- info: 'TwinPPACerts.y2_om1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om1_P3
/-- info: 'TwinPPACerts.mlab_om1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om1_P3
/-- info: 'TwinPPACerts.arg_om1_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om1_P3
/-- info: 'TwinPPACerts.sep_om1_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om1_P3
/-- info: 'TwinPPACerts.n_om5_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om5_P3
/-- info: 'TwinPPACerts.out_om5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om5_P3
/-- info: 'TwinPPACerts.mem_om5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om5_P3
/-- info: 'TwinPPACerts.range_om5_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om5_P3
/-- info: 'TwinPPACerts.cl0_om5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om5_P3
/-- info: 'TwinPPACerts.cl1_om5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om5_P3
/-- info: 'TwinPPACerts.cl2_om5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om5_P3
/-- info: 'TwinPPACerts.closed_om5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om5_P3
/-- info: 'TwinPPACerts.y1_om5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om5_P3
/-- info: 'TwinPPACerts.y2_om5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om5_P3
/-- info: 'TwinPPACerts.mlab_om5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om5_P3
/-- info: 'TwinPPACerts.arg_om5_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om5_P3
/-- info: 'TwinPPACerts.sep_om5_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om5_P3
/-- info: 'TwinPPACerts.n_om12_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om12_P3
/-- info: 'TwinPPACerts.out_om12_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om12_P3
/-- info: 'TwinPPACerts.mem_om12_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om12_P3
/-- info: 'TwinPPACerts.range_om12_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om12_P3
/-- info: 'TwinPPACerts.cl0_om12_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om12_P3
/-- info: 'TwinPPACerts.cl1_om12_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om12_P3
/-- info: 'TwinPPACerts.cl2_om12_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om12_P3
/-- info: 'TwinPPACerts.closed_om12_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om12_P3
/-- info: 'TwinPPACerts.y1_om12_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om12_P3
/-- info: 'TwinPPACerts.y2_om12_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om12_P3
/-- info: 'TwinPPACerts.mlab_om12_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om12_P3
/-- info: 'TwinPPACerts.arg_om12_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om12_P3
/-- info: 'TwinPPACerts.sep_om12_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om12_P3
/-- info: 'TwinPPACerts.n_om7_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om7_P3
/-- info: 'TwinPPACerts.out_om7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om7_P3
/-- info: 'TwinPPACerts.mem_om7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om7_P3
/-- info: 'TwinPPACerts.range_om7_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om7_P3
/-- info: 'TwinPPACerts.cl0_om7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om7_P3
/-- info: 'TwinPPACerts.cl1_om7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om7_P3
/-- info: 'TwinPPACerts.cl2_om7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om7_P3
/-- info: 'TwinPPACerts.closed_om7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om7_P3
/-- info: 'TwinPPACerts.y1_om7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om7_P3
/-- info: 'TwinPPACerts.y2_om7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om7_P3
/-- info: 'TwinPPACerts.mlab_om7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om7_P3
/-- info: 'TwinPPACerts.arg_om7_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om7_P3
/-- info: 'TwinPPACerts.sep_om7_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om7_P3
/-- info: 'TwinPPACerts.n_om3_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om3_P3
/-- info: 'TwinPPACerts.out_om3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om3_P3
/-- info: 'TwinPPACerts.mem_om3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om3_P3
/-- info: 'TwinPPACerts.range_om3_P3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om3_P3
/-- info: 'TwinPPACerts.cl0_om3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om3_P3
/-- info: 'TwinPPACerts.cl1_om3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om3_P3
/-- info: 'TwinPPACerts.cl2_om3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om3_P3
/-- info: 'TwinPPACerts.cl3_om3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om3_P3
/-- info: 'TwinPPACerts.cl4_om3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl4_om3_P3
/-- info: 'TwinPPACerts.cl5_om3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl5_om3_P3
/-- info: 'TwinPPACerts.cl6_om3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl6_om3_P3
/-- info: 'TwinPPACerts.cl7_om3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl7_om3_P3
/-- info: 'TwinPPACerts.closed_om3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om3_P3
/-- info: 'TwinPPACerts.y1_om3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om3_P3
/-- info: 'TwinPPACerts.y2_om3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om3_P3
/-- info: 'TwinPPACerts.mlab_om3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om3_P3
/-- info: 'TwinPPACerts.arg_om3_P3' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om3_P3
/-- info: 'TwinPPACerts.sep_om3_P3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om3_P3
/-- info: 'TwinPPACerts.n_om131_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om131_P2
/-- info: 'TwinPPACerts.out_om131_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om131_P2
/-- info: 'TwinPPACerts.mem_om131_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om131_P2
/-- info: 'TwinPPACerts.range_om131_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om131_P2
/-- info: 'TwinPPACerts.cl0_om131_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om131_P2
/-- info: 'TwinPPACerts.closed_om131_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om131_P2
/-- info: 'TwinPPACerts.y1_om131_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om131_P2
/-- info: 'TwinPPACerts.y2_om131_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om131_P2
/-- info: 'TwinPPACerts.mlab_om131_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om131_P2
/-- info: 'TwinPPACerts.arg_om131_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om131_P2
/-- info: 'TwinPPACerts.sep_om131_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om131_P2
/-- info: 'TwinPPACerts.n_om146_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om146_P2
/-- info: 'TwinPPACerts.out_om146_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om146_P2
/-- info: 'TwinPPACerts.mem_om146_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om146_P2
/-- info: 'TwinPPACerts.range_om146_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om146_P2
/-- info: 'TwinPPACerts.cl0_om146_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om146_P2
/-- info: 'TwinPPACerts.closed_om146_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om146_P2
/-- info: 'TwinPPACerts.y1_om146_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om146_P2
/-- info: 'TwinPPACerts.y2_om146_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om146_P2
/-- info: 'TwinPPACerts.mlab_om146_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om146_P2
/-- info: 'TwinPPACerts.arg_om146_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om146_P2
/-- info: 'TwinPPACerts.sep_om146_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om146_P2
/-- info: 'TwinPPACerts.n_om48_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om48_P2
/-- info: 'TwinPPACerts.out_om48_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om48_P2
/-- info: 'TwinPPACerts.mem_om48_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om48_P2
/-- info: 'TwinPPACerts.range_om48_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om48_P2
/-- info: 'TwinPPACerts.cl0_om48_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om48_P2
/-- info: 'TwinPPACerts.closed_om48_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om48_P2
/-- info: 'TwinPPACerts.y1_om48_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om48_P2
/-- info: 'TwinPPACerts.y2_om48_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om48_P2
/-- info: 'TwinPPACerts.mlab_om48_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om48_P2
/-- info: 'TwinPPACerts.arg_om48_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om48_P2
/-- info: 'TwinPPACerts.sep_om48_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om48_P2
/-- info: 'TwinPPACerts.n_om18_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om18_P2
/-- info: 'TwinPPACerts.out_om18_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om18_P2
/-- info: 'TwinPPACerts.mem_om18_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om18_P2
/-- info: 'TwinPPACerts.range_om18_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om18_P2
/-- info: 'TwinPPACerts.cl0_om18_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om18_P2
/-- info: 'TwinPPACerts.closed_om18_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om18_P2
/-- info: 'TwinPPACerts.y1_om18_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om18_P2
/-- info: 'TwinPPACerts.y2_om18_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om18_P2
/-- info: 'TwinPPACerts.mlab_om18_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om18_P2
/-- info: 'TwinPPACerts.arg_om18_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om18_P2
/-- info: 'TwinPPACerts.sep_om18_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om18_P2
/-- info: 'TwinPPACerts.n_om32_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om32_P2
/-- info: 'TwinPPACerts.out_om32_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om32_P2
/-- info: 'TwinPPACerts.mem_om32_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om32_P2
/-- info: 'TwinPPACerts.range_om32_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om32_P2
/-- info: 'TwinPPACerts.cl0_om32_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om32_P2
/-- info: 'TwinPPACerts.closed_om32_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om32_P2
/-- info: 'TwinPPACerts.y1_om32_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om32_P2
/-- info: 'TwinPPACerts.y2_om32_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om32_P2
/-- info: 'TwinPPACerts.mlab_om32_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om32_P2
/-- info: 'TwinPPACerts.arg_om32_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om32_P2
/-- info: 'TwinPPACerts.sep_om32_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om32_P2
/-- info: 'TwinPPACerts.n_om185_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om185_P2
/-- info: 'TwinPPACerts.out_om185_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om185_P2
/-- info: 'TwinPPACerts.mem_om185_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om185_P2
/-- info: 'TwinPPACerts.range_om185_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om185_P2
/-- info: 'TwinPPACerts.cl0_om185_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om185_P2
/-- info: 'TwinPPACerts.closed_om185_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om185_P2
/-- info: 'TwinPPACerts.y1_om185_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om185_P2
/-- info: 'TwinPPACerts.y2_om185_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om185_P2
/-- info: 'TwinPPACerts.mlab_om185_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om185_P2
/-- info: 'TwinPPACerts.arg_om185_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om185_P2
/-- info: 'TwinPPACerts.sep_om185_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om185_P2
/-- info: 'TwinPPACerts.n_om194_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om194_P2
/-- info: 'TwinPPACerts.out_om194_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om194_P2
/-- info: 'TwinPPACerts.mem_om194_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om194_P2
/-- info: 'TwinPPACerts.range_om194_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om194_P2
/-- info: 'TwinPPACerts.cl0_om194_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om194_P2
/-- info: 'TwinPPACerts.closed_om194_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om194_P2
/-- info: 'TwinPPACerts.y1_om194_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om194_P2
/-- info: 'TwinPPACerts.y2_om194_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om194_P2
/-- info: 'TwinPPACerts.mlab_om194_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om194_P2
/-- info: 'TwinPPACerts.arg_om194_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om194_P2
/-- info: 'TwinPPACerts.sep_om194_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om194_P2
/-- info: 'TwinPPACerts.n_om33_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om33_P2
/-- info: 'TwinPPACerts.out_om33_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om33_P2
/-- info: 'TwinPPACerts.mem_om33_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om33_P2
/-- info: 'TwinPPACerts.range_om33_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om33_P2
/-- info: 'TwinPPACerts.cl0_om33_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om33_P2
/-- info: 'TwinPPACerts.closed_om33_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om33_P2
/-- info: 'TwinPPACerts.y1_om33_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om33_P2
/-- info: 'TwinPPACerts.y2_om33_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om33_P2
/-- info: 'TwinPPACerts.mlab_om33_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om33_P2
/-- info: 'TwinPPACerts.arg_om33_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om33_P2
/-- info: 'TwinPPACerts.sep_om33_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om33_P2
/-- info: 'TwinPPACerts.n_om69_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om69_P2
/-- info: 'TwinPPACerts.out_om69_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om69_P2
/-- info: 'TwinPPACerts.mem_om69_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om69_P2
/-- info: 'TwinPPACerts.range_om69_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om69_P2
/-- info: 'TwinPPACerts.cl0_om69_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om69_P2
/-- info: 'TwinPPACerts.closed_om69_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om69_P2
/-- info: 'TwinPPACerts.y1_om69_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om69_P2
/-- info: 'TwinPPACerts.y2_om69_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om69_P2
/-- info: 'TwinPPACerts.mlab_om69_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om69_P2
/-- info: 'TwinPPACerts.arg_om69_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om69_P2
/-- info: 'TwinPPACerts.sep_om69_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om69_P2
/-- info: 'TwinPPACerts.n_om70_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om70_P2
/-- info: 'TwinPPACerts.out_om70_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om70_P2
/-- info: 'TwinPPACerts.mem_om70_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om70_P2
/-- info: 'TwinPPACerts.range_om70_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om70_P2
/-- info: 'TwinPPACerts.cl0_om70_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om70_P2
/-- info: 'TwinPPACerts.closed_om70_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om70_P2
/-- info: 'TwinPPACerts.y1_om70_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om70_P2
/-- info: 'TwinPPACerts.y2_om70_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om70_P2
/-- info: 'TwinPPACerts.mlab_om70_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om70_P2
/-- info: 'TwinPPACerts.arg_om70_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om70_P2
/-- info: 'TwinPPACerts.sep_om70_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om70_P2
/-- info: 'TwinPPACerts.n_om133_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om133_P2
/-- info: 'TwinPPACerts.out_om133_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om133_P2
/-- info: 'TwinPPACerts.mem_om133_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om133_P2
/-- info: 'TwinPPACerts.range_om133_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om133_P2
/-- info: 'TwinPPACerts.cl0_om133_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om133_P2
/-- info: 'TwinPPACerts.closed_om133_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om133_P2
/-- info: 'TwinPPACerts.y1_om133_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om133_P2
/-- info: 'TwinPPACerts.y2_om133_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om133_P2
/-- info: 'TwinPPACerts.mlab_om133_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om133_P2
/-- info: 'TwinPPACerts.arg_om133_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om133_P2
/-- info: 'TwinPPACerts.sep_om133_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om133_P2
/-- info: 'TwinPPACerts.n_om210_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om210_P2
/-- info: 'TwinPPACerts.out_om210_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om210_P2
/-- info: 'TwinPPACerts.mem_om210_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om210_P2
/-- info: 'TwinPPACerts.range_om210_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om210_P2
/-- info: 'TwinPPACerts.cl0_om210_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om210_P2
/-- info: 'TwinPPACerts.closed_om210_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om210_P2
/-- info: 'TwinPPACerts.y1_om210_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om210_P2
/-- info: 'TwinPPACerts.y2_om210_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om210_P2
/-- info: 'TwinPPACerts.mlab_om210_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om210_P2
/-- info: 'TwinPPACerts.arg_om210_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om210_P2
/-- info: 'TwinPPACerts.sep_om210_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om210_P2
/-- info: 'TwinPPACerts.n_om31_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om31_P2
/-- info: 'TwinPPACerts.out_om31_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om31_P2
/-- info: 'TwinPPACerts.mem_om31_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om31_P2
/-- info: 'TwinPPACerts.range_om31_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om31_P2
/-- info: 'TwinPPACerts.cl0_om31_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om31_P2
/-- info: 'TwinPPACerts.closed_om31_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om31_P2
/-- info: 'TwinPPACerts.y1_om31_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om31_P2
/-- info: 'TwinPPACerts.y2_om31_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om31_P2
/-- info: 'TwinPPACerts.mlab_om31_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om31_P2
/-- info: 'TwinPPACerts.arg_om31_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om31_P2
/-- info: 'TwinPPACerts.sep_om31_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om31_P2
/-- info: 'TwinPPACerts.n_om141_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om141_P2
/-- info: 'TwinPPACerts.out_om141_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om141_P2
/-- info: 'TwinPPACerts.mem_om141_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om141_P2
/-- info: 'TwinPPACerts.range_om141_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om141_P2
/-- info: 'TwinPPACerts.cl0_om141_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om141_P2
/-- info: 'TwinPPACerts.closed_om141_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om141_P2
/-- info: 'TwinPPACerts.y1_om141_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om141_P2
/-- info: 'TwinPPACerts.y2_om141_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om141_P2
/-- info: 'TwinPPACerts.mlab_om141_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om141_P2
/-- info: 'TwinPPACerts.arg_om141_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om141_P2
/-- info: 'TwinPPACerts.sep_om141_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om141_P2
/-- info: 'TwinPPACerts.n_om64_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om64_P2
/-- info: 'TwinPPACerts.out_om64_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om64_P2
/-- info: 'TwinPPACerts.mem_om64_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om64_P2
/-- info: 'TwinPPACerts.range_om64_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om64_P2
/-- info: 'TwinPPACerts.cl0_om64_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om64_P2
/-- info: 'TwinPPACerts.closed_om64_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om64_P2
/-- info: 'TwinPPACerts.y1_om64_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om64_P2
/-- info: 'TwinPPACerts.y2_om64_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om64_P2
/-- info: 'TwinPPACerts.mlab_om64_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om64_P2
/-- info: 'TwinPPACerts.arg_om64_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om64_P2
/-- info: 'TwinPPACerts.sep_om64_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om64_P2
/-- info: 'TwinPPACerts.n_om121_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om121_P2
/-- info: 'TwinPPACerts.out_om121_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om121_P2
/-- info: 'TwinPPACerts.mem_om121_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om121_P2
/-- info: 'TwinPPACerts.range_om121_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om121_P2
/-- info: 'TwinPPACerts.cl0_om121_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om121_P2
/-- info: 'TwinPPACerts.closed_om121_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om121_P2
/-- info: 'TwinPPACerts.y1_om121_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om121_P2
/-- info: 'TwinPPACerts.y2_om121_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om121_P2
/-- info: 'TwinPPACerts.mlab_om121_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om121_P2
/-- info: 'TwinPPACerts.arg_om121_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om121_P2
/-- info: 'TwinPPACerts.sep_om121_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om121_P2
/-- info: 'TwinPPACerts.n_om142_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om142_P2
/-- info: 'TwinPPACerts.out_om142_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om142_P2
/-- info: 'TwinPPACerts.mem_om142_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om142_P2
/-- info: 'TwinPPACerts.range_om142_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om142_P2
/-- info: 'TwinPPACerts.cl0_om142_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om142_P2
/-- info: 'TwinPPACerts.closed_om142_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om142_P2
/-- info: 'TwinPPACerts.y1_om142_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om142_P2
/-- info: 'TwinPPACerts.y2_om142_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om142_P2
/-- info: 'TwinPPACerts.mlab_om142_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om142_P2
/-- info: 'TwinPPACerts.arg_om142_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om142_P2
/-- info: 'TwinPPACerts.sep_om142_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om142_P2
/-- info: 'TwinPPACerts.n_om147_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om147_P2
/-- info: 'TwinPPACerts.out_om147_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om147_P2
/-- info: 'TwinPPACerts.mem_om147_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om147_P2
/-- info: 'TwinPPACerts.range_om147_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om147_P2
/-- info: 'TwinPPACerts.cl0_om147_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om147_P2
/-- info: 'TwinPPACerts.closed_om147_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om147_P2
/-- info: 'TwinPPACerts.y1_om147_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om147_P2
/-- info: 'TwinPPACerts.y2_om147_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om147_P2
/-- info: 'TwinPPACerts.mlab_om147_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om147_P2
/-- info: 'TwinPPACerts.arg_om147_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om147_P2
/-- info: 'TwinPPACerts.sep_om147_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om147_P2
/-- info: 'TwinPPACerts.n_om81_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om81_P2
/-- info: 'TwinPPACerts.out_om81_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om81_P2
/-- info: 'TwinPPACerts.mem_om81_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om81_P2
/-- info: 'TwinPPACerts.range_om81_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om81_P2
/-- info: 'TwinPPACerts.cl0_om81_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om81_P2
/-- info: 'TwinPPACerts.closed_om81_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om81_P2
/-- info: 'TwinPPACerts.y1_om81_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om81_P2
/-- info: 'TwinPPACerts.y2_om81_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om81_P2
/-- info: 'TwinPPACerts.mlab_om81_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om81_P2
/-- info: 'TwinPPACerts.arg_om81_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om81_P2
/-- info: 'TwinPPACerts.sep_om81_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om81_P2
/-- info: 'TwinPPACerts.n_om83_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om83_P2
/-- info: 'TwinPPACerts.out_om83_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om83_P2
/-- info: 'TwinPPACerts.mem_om83_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om83_P2
/-- info: 'TwinPPACerts.range_om83_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om83_P2
/-- info: 'TwinPPACerts.cl0_om83_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om83_P2
/-- info: 'TwinPPACerts.closed_om83_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om83_P2
/-- info: 'TwinPPACerts.y1_om83_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om83_P2
/-- info: 'TwinPPACerts.y2_om83_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om83_P2
/-- info: 'TwinPPACerts.mlab_om83_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om83_P2
/-- info: 'TwinPPACerts.arg_om83_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om83_P2
/-- info: 'TwinPPACerts.sep_om83_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om83_P2
/-- info: 'TwinPPACerts.n_om84_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om84_P2
/-- info: 'TwinPPACerts.out_om84_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om84_P2
/-- info: 'TwinPPACerts.mem_om84_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om84_P2
/-- info: 'TwinPPACerts.range_om84_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om84_P2
/-- info: 'TwinPPACerts.cl0_om84_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om84_P2
/-- info: 'TwinPPACerts.closed_om84_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om84_P2
/-- info: 'TwinPPACerts.y1_om84_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om84_P2
/-- info: 'TwinPPACerts.y2_om84_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om84_P2
/-- info: 'TwinPPACerts.mlab_om84_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om84_P2
/-- info: 'TwinPPACerts.arg_om84_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om84_P2
/-- info: 'TwinPPACerts.sep_om84_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om84_P2
/-- info: 'TwinPPACerts.n_om86_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om86_P2
/-- info: 'TwinPPACerts.out_om86_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om86_P2
/-- info: 'TwinPPACerts.mem_om86_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om86_P2
/-- info: 'TwinPPACerts.range_om86_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om86_P2
/-- info: 'TwinPPACerts.cl0_om86_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om86_P2
/-- info: 'TwinPPACerts.closed_om86_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om86_P2
/-- info: 'TwinPPACerts.y1_om86_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om86_P2
/-- info: 'TwinPPACerts.y2_om86_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om86_P2
/-- info: 'TwinPPACerts.mlab_om86_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om86_P2
/-- info: 'TwinPPACerts.arg_om86_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om86_P2
/-- info: 'TwinPPACerts.sep_om86_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om86_P2
/-- info: 'TwinPPACerts.n_om46_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om46_P2
/-- info: 'TwinPPACerts.out_om46_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om46_P2
/-- info: 'TwinPPACerts.mem_om46_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om46_P2
/-- info: 'TwinPPACerts.range_om46_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om46_P2
/-- info: 'TwinPPACerts.cl0_om46_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om46_P2
/-- info: 'TwinPPACerts.closed_om46_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om46_P2
/-- info: 'TwinPPACerts.y1_om46_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om46_P2
/-- info: 'TwinPPACerts.y2_om46_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om46_P2
/-- info: 'TwinPPACerts.mlab_om46_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om46_P2
/-- info: 'TwinPPACerts.arg_om46_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om46_P2
/-- info: 'TwinPPACerts.sep_om46_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om46_P2
/-- info: 'TwinPPACerts.n_om87_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om87_P2
/-- info: 'TwinPPACerts.out_om87_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om87_P2
/-- info: 'TwinPPACerts.mem_om87_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om87_P2
/-- info: 'TwinPPACerts.range_om87_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om87_P2
/-- info: 'TwinPPACerts.cl0_om87_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om87_P2
/-- info: 'TwinPPACerts.closed_om87_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om87_P2
/-- info: 'TwinPPACerts.y1_om87_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om87_P2
/-- info: 'TwinPPACerts.y2_om87_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om87_P2
/-- info: 'TwinPPACerts.mlab_om87_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om87_P2
/-- info: 'TwinPPACerts.arg_om87_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om87_P2
/-- info: 'TwinPPACerts.sep_om87_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om87_P2
/-- info: 'TwinPPACerts.n_om47_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om47_P2
/-- info: 'TwinPPACerts.out_om47_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om47_P2
/-- info: 'TwinPPACerts.mem_om47_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om47_P2
/-- info: 'TwinPPACerts.range_om47_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om47_P2
/-- info: 'TwinPPACerts.cl0_om47_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om47_P2
/-- info: 'TwinPPACerts.closed_om47_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om47_P2
/-- info: 'TwinPPACerts.y1_om47_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om47_P2
/-- info: 'TwinPPACerts.y2_om47_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om47_P2
/-- info: 'TwinPPACerts.mlab_om47_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om47_P2
/-- info: 'TwinPPACerts.arg_om47_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om47_P2
/-- info: 'TwinPPACerts.sep_om47_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om47_P2
/-- info: 'TwinPPACerts.n_om20_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om20_P2
/-- info: 'TwinPPACerts.out_om20_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om20_P2
/-- info: 'TwinPPACerts.mem_om20_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om20_P2
/-- info: 'TwinPPACerts.range_om20_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om20_P2
/-- info: 'TwinPPACerts.cl0_om20_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om20_P2
/-- info: 'TwinPPACerts.closed_om20_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om20_P2
/-- info: 'TwinPPACerts.y1_om20_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om20_P2
/-- info: 'TwinPPACerts.y2_om20_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om20_P2
/-- info: 'TwinPPACerts.mlab_om20_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om20_P2
/-- info: 'TwinPPACerts.arg_om20_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om20_P2
/-- info: 'TwinPPACerts.sep_om20_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om20_P2
/-- info: 'TwinPPACerts.n_om36_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om36_P2
/-- info: 'TwinPPACerts.out_om36_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om36_P2
/-- info: 'TwinPPACerts.mem_om36_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om36_P2
/-- info: 'TwinPPACerts.range_om36_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om36_P2
/-- info: 'TwinPPACerts.cl0_om36_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om36_P2
/-- info: 'TwinPPACerts.closed_om36_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om36_P2
/-- info: 'TwinPPACerts.y1_om36_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om36_P2
/-- info: 'TwinPPACerts.y2_om36_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om36_P2
/-- info: 'TwinPPACerts.mlab_om36_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om36_P2
/-- info: 'TwinPPACerts.arg_om36_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om36_P2
/-- info: 'TwinPPACerts.sep_om36_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om36_P2
/-- info: 'TwinPPACerts.n_om42_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om42_P2
/-- info: 'TwinPPACerts.out_om42_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om42_P2
/-- info: 'TwinPPACerts.mem_om42_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om42_P2
/-- info: 'TwinPPACerts.range_om42_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om42_P2
/-- info: 'TwinPPACerts.cl0_om42_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om42_P2
/-- info: 'TwinPPACerts.closed_om42_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om42_P2
/-- info: 'TwinPPACerts.y1_om42_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om42_P2
/-- info: 'TwinPPACerts.y2_om42_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om42_P2
/-- info: 'TwinPPACerts.mlab_om42_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om42_P2
/-- info: 'TwinPPACerts.arg_om42_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om42_P2
/-- info: 'TwinPPACerts.sep_om42_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om42_P2
/-- info: 'TwinPPACerts.n_om186_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om186_P2
/-- info: 'TwinPPACerts.out_om186_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om186_P2
/-- info: 'TwinPPACerts.mem_om186_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om186_P2
/-- info: 'TwinPPACerts.range_om186_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om186_P2
/-- info: 'TwinPPACerts.cl0_om186_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om186_P2
/-- info: 'TwinPPACerts.closed_om186_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om186_P2
/-- info: 'TwinPPACerts.y1_om186_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om186_P2
/-- info: 'TwinPPACerts.y2_om186_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om186_P2
/-- info: 'TwinPPACerts.mlab_om186_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om186_P2
/-- info: 'TwinPPACerts.arg_om186_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om186_P2
/-- info: 'TwinPPACerts.sep_om186_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om186_P2
/-- info: 'TwinPPACerts.n_om37_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om37_P2
/-- info: 'TwinPPACerts.out_om37_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om37_P2
/-- info: 'TwinPPACerts.mem_om37_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om37_P2
/-- info: 'TwinPPACerts.range_om37_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om37_P2
/-- info: 'TwinPPACerts.cl0_om37_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om37_P2
/-- info: 'TwinPPACerts.closed_om37_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om37_P2
/-- info: 'TwinPPACerts.y1_om37_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om37_P2
/-- info: 'TwinPPACerts.y2_om37_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om37_P2
/-- info: 'TwinPPACerts.mlab_om37_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om37_P2
/-- info: 'TwinPPACerts.arg_om37_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om37_P2
/-- info: 'TwinPPACerts.sep_om37_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om37_P2
/-- info: 'TwinPPACerts.n_om43_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om43_P2
/-- info: 'TwinPPACerts.out_om43_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om43_P2
/-- info: 'TwinPPACerts.mem_om43_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om43_P2
/-- info: 'TwinPPACerts.range_om43_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om43_P2
/-- info: 'TwinPPACerts.cl0_om43_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om43_P2
/-- info: 'TwinPPACerts.closed_om43_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om43_P2
/-- info: 'TwinPPACerts.y1_om43_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om43_P2
/-- info: 'TwinPPACerts.y2_om43_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om43_P2
/-- info: 'TwinPPACerts.mlab_om43_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om43_P2
/-- info: 'TwinPPACerts.arg_om43_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om43_P2
/-- info: 'TwinPPACerts.sep_om43_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om43_P2
/-- info: 'TwinPPACerts.n_om44_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om44_P2
/-- info: 'TwinPPACerts.out_om44_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om44_P2
/-- info: 'TwinPPACerts.mem_om44_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om44_P2
/-- info: 'TwinPPACerts.range_om44_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om44_P2
/-- info: 'TwinPPACerts.cl0_om44_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om44_P2
/-- info: 'TwinPPACerts.closed_om44_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om44_P2
/-- info: 'TwinPPACerts.y1_om44_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om44_P2
/-- info: 'TwinPPACerts.y2_om44_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om44_P2
/-- info: 'TwinPPACerts.mlab_om44_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om44_P2
/-- info: 'TwinPPACerts.arg_om44_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om44_P2
/-- info: 'TwinPPACerts.sep_om44_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om44_P2
/-- info: 'TwinPPACerts.n_om24_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om24_P2
/-- info: 'TwinPPACerts.out_om24_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om24_P2
/-- info: 'TwinPPACerts.mem_om24_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om24_P2
/-- info: 'TwinPPACerts.range_om24_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om24_P2
/-- info: 'TwinPPACerts.cl0_om24_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om24_P2
/-- info: 'TwinPPACerts.closed_om24_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om24_P2
/-- info: 'TwinPPACerts.y1_om24_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om24_P2
/-- info: 'TwinPPACerts.y2_om24_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om24_P2
/-- info: 'TwinPPACerts.mlab_om24_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om24_P2
/-- info: 'TwinPPACerts.arg_om24_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om24_P2
/-- info: 'TwinPPACerts.sep_om24_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om24_P2
/-- info: 'TwinPPACerts.n_om29_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om29_P2
/-- info: 'TwinPPACerts.out_om29_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om29_P2
/-- info: 'TwinPPACerts.mem_om29_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om29_P2
/-- info: 'TwinPPACerts.range_om29_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om29_P2
/-- info: 'TwinPPACerts.cl0_om29_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om29_P2
/-- info: 'TwinPPACerts.closed_om29_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om29_P2
/-- info: 'TwinPPACerts.y1_om29_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om29_P2
/-- info: 'TwinPPACerts.y2_om29_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om29_P2
/-- info: 'TwinPPACerts.mlab_om29_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om29_P2
/-- info: 'TwinPPACerts.arg_om29_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om29_P2
/-- info: 'TwinPPACerts.sep_om29_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om29_P2
/-- info: 'TwinPPACerts.n_om130_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om130_P2
/-- info: 'TwinPPACerts.out_om130_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om130_P2
/-- info: 'TwinPPACerts.mem_om130_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om130_P2
/-- info: 'TwinPPACerts.range_om130_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om130_P2
/-- info: 'TwinPPACerts.cl0_om130_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om130_P2
/-- info: 'TwinPPACerts.closed_om130_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om130_P2
/-- info: 'TwinPPACerts.y1_om130_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om130_P2
/-- info: 'TwinPPACerts.y2_om130_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om130_P2
/-- info: 'TwinPPACerts.mlab_om130_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om130_P2
/-- info: 'TwinPPACerts.arg_om130_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om130_P2
/-- info: 'TwinPPACerts.sep_om130_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om130_P2
/-- info: 'TwinPPACerts.n_om22_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om22_P2
/-- info: 'TwinPPACerts.out_om22_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om22_P2
/-- info: 'TwinPPACerts.mem_om22_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om22_P2
/-- info: 'TwinPPACerts.range_om22_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om22_P2
/-- info: 'TwinPPACerts.cl0_om22_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om22_P2
/-- info: 'TwinPPACerts.closed_om22_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om22_P2
/-- info: 'TwinPPACerts.y1_om22_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om22_P2
/-- info: 'TwinPPACerts.y2_om22_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om22_P2
/-- info: 'TwinPPACerts.mlab_om22_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om22_P2
/-- info: 'TwinPPACerts.arg_om22_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om22_P2
/-- info: 'TwinPPACerts.sep_om22_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om22_P2
/-- info: 'TwinPPACerts.n_om39_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om39_P2
/-- info: 'TwinPPACerts.out_om39_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om39_P2
/-- info: 'TwinPPACerts.mem_om39_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om39_P2
/-- info: 'TwinPPACerts.range_om39_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om39_P2
/-- info: 'TwinPPACerts.cl0_om39_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om39_P2
/-- info: 'TwinPPACerts.closed_om39_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om39_P2
/-- info: 'TwinPPACerts.y1_om39_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om39_P2
/-- info: 'TwinPPACerts.y2_om39_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om39_P2
/-- info: 'TwinPPACerts.mlab_om39_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om39_P2
/-- info: 'TwinPPACerts.arg_om39_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om39_P2
/-- info: 'TwinPPACerts.sep_om39_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om39_P2
/-- info: 'TwinPPACerts.n_om118_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om118_P2
/-- info: 'TwinPPACerts.out_om118_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om118_P2
/-- info: 'TwinPPACerts.mem_om118_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om118_P2
/-- info: 'TwinPPACerts.range_om118_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om118_P2
/-- info: 'TwinPPACerts.cl0_om118_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om118_P2
/-- info: 'TwinPPACerts.closed_om118_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om118_P2
/-- info: 'TwinPPACerts.y1_om118_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om118_P2
/-- info: 'TwinPPACerts.y2_om118_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om118_P2
/-- info: 'TwinPPACerts.mlab_om118_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om118_P2
/-- info: 'TwinPPACerts.arg_om118_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om118_P2
/-- info: 'TwinPPACerts.sep_om118_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om118_P2
/-- info: 'TwinPPACerts.n_om45_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om45_P2
/-- info: 'TwinPPACerts.out_om45_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om45_P2
/-- info: 'TwinPPACerts.mem_om45_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om45_P2
/-- info: 'TwinPPACerts.range_om45_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om45_P2
/-- info: 'TwinPPACerts.cl0_om45_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om45_P2
/-- info: 'TwinPPACerts.closed_om45_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om45_P2
/-- info: 'TwinPPACerts.y1_om45_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om45_P2
/-- info: 'TwinPPACerts.y2_om45_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om45_P2
/-- info: 'TwinPPACerts.mlab_om45_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om45_P2
/-- info: 'TwinPPACerts.arg_om45_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om45_P2
/-- info: 'TwinPPACerts.sep_om45_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om45_P2
/-- info: 'TwinPPACerts.n_om76_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om76_P2
/-- info: 'TwinPPACerts.out_om76_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om76_P2
/-- info: 'TwinPPACerts.mem_om76_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om76_P2
/-- info: 'TwinPPACerts.range_om76_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om76_P2
/-- info: 'TwinPPACerts.cl0_om76_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om76_P2
/-- info: 'TwinPPACerts.closed_om76_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om76_P2
/-- info: 'TwinPPACerts.y1_om76_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om76_P2
/-- info: 'TwinPPACerts.y2_om76_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om76_P2
/-- info: 'TwinPPACerts.mlab_om76_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om76_P2
/-- info: 'TwinPPACerts.arg_om76_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om76_P2
/-- info: 'TwinPPACerts.sep_om76_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om76_P2
/-- info: 'TwinPPACerts.n_om25_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om25_P2
/-- info: 'TwinPPACerts.out_om25_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om25_P2
/-- info: 'TwinPPACerts.mem_om25_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om25_P2
/-- info: 'TwinPPACerts.range_om25_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om25_P2
/-- info: 'TwinPPACerts.cl0_om25_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om25_P2
/-- info: 'TwinPPACerts.closed_om25_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om25_P2
/-- info: 'TwinPPACerts.y1_om25_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om25_P2
/-- info: 'TwinPPACerts.y2_om25_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om25_P2
/-- info: 'TwinPPACerts.mlab_om25_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om25_P2
/-- info: 'TwinPPACerts.arg_om25_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om25_P2
/-- info: 'TwinPPACerts.sep_om25_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om25_P2
/-- info: 'TwinPPACerts.n_om136_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om136_P2
/-- info: 'TwinPPACerts.out_om136_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om136_P2
/-- info: 'TwinPPACerts.mem_om136_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om136_P2
/-- info: 'TwinPPACerts.range_om136_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om136_P2
/-- info: 'TwinPPACerts.cl0_om136_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om136_P2
/-- info: 'TwinPPACerts.closed_om136_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om136_P2
/-- info: 'TwinPPACerts.y1_om136_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om136_P2
/-- info: 'TwinPPACerts.y2_om136_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om136_P2
/-- info: 'TwinPPACerts.mlab_om136_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om136_P2
/-- info: 'TwinPPACerts.arg_om136_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om136_P2
/-- info: 'TwinPPACerts.sep_om136_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om136_P2
/-- info: 'TwinPPACerts.n_om21_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om21_P2
/-- info: 'TwinPPACerts.out_om21_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om21_P2
/-- info: 'TwinPPACerts.mem_om21_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om21_P2
/-- info: 'TwinPPACerts.range_om21_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om21_P2
/-- info: 'TwinPPACerts.cl0_om21_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om21_P2
/-- info: 'TwinPPACerts.closed_om21_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om21_P2
/-- info: 'TwinPPACerts.y1_om21_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om21_P2
/-- info: 'TwinPPACerts.y2_om21_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om21_P2
/-- info: 'TwinPPACerts.mlab_om21_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om21_P2
/-- info: 'TwinPPACerts.arg_om21_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om21_P2
/-- info: 'TwinPPACerts.sep_om21_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om21_P2
/-- info: 'TwinPPACerts.n_om63_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om63_P2
/-- info: 'TwinPPACerts.out_om63_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om63_P2
/-- info: 'TwinPPACerts.mem_om63_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om63_P2
/-- info: 'TwinPPACerts.range_om63_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om63_P2
/-- info: 'TwinPPACerts.cl0_om63_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om63_P2
/-- info: 'TwinPPACerts.closed_om63_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om63_P2
/-- info: 'TwinPPACerts.y1_om63_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om63_P2
/-- info: 'TwinPPACerts.y2_om63_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om63_P2
/-- info: 'TwinPPACerts.mlab_om63_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om63_P2
/-- info: 'TwinPPACerts.arg_om63_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om63_P2
/-- info: 'TwinPPACerts.sep_om63_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om63_P2
/-- info: 'TwinPPACerts.n_om131_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om131_P4
/-- info: 'TwinPPACerts.out_om131_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om131_P4
/-- info: 'TwinPPACerts.mem_om131_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om131_P4
/-- info: 'TwinPPACerts.range_om131_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om131_P4
/-- info: 'TwinPPACerts.cl0_om131_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om131_P4
/-- info: 'TwinPPACerts.closed_om131_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om131_P4
/-- info: 'TwinPPACerts.y1_om131_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om131_P4
/-- info: 'TwinPPACerts.y2_om131_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om131_P4
/-- info: 'TwinPPACerts.mlab_om131_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om131_P4
/-- info: 'TwinPPACerts.arg_om131_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om131_P4
/-- info: 'TwinPPACerts.sep_om131_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om131_P4
/-- info: 'TwinPPACerts.n_om82_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om82_P2
/-- info: 'TwinPPACerts.out_om82_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om82_P2
/-- info: 'TwinPPACerts.mem_om82_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om82_P2
/-- info: 'TwinPPACerts.range_om82_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om82_P2
/-- info: 'TwinPPACerts.cl0_om82_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om82_P2
/-- info: 'TwinPPACerts.closed_om82_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om82_P2
/-- info: 'TwinPPACerts.y1_om82_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om82_P2
/-- info: 'TwinPPACerts.y2_om82_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om82_P2
/-- info: 'TwinPPACerts.mlab_om82_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om82_P2
/-- info: 'TwinPPACerts.arg_om82_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om82_P2
/-- info: 'TwinPPACerts.sep_om82_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om82_P2
/-- info: 'TwinPPACerts.n_om146_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om146_P4
/-- info: 'TwinPPACerts.out_om146_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om146_P4
/-- info: 'TwinPPACerts.mem_om146_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om146_P4
/-- info: 'TwinPPACerts.range_om146_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om146_P4
/-- info: 'TwinPPACerts.cl0_om146_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om146_P4
/-- info: 'TwinPPACerts.closed_om146_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om146_P4
/-- info: 'TwinPPACerts.y1_om146_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om146_P4
/-- info: 'TwinPPACerts.y2_om146_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om146_P4
/-- info: 'TwinPPACerts.mlab_om146_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om146_P4
/-- info: 'TwinPPACerts.arg_om146_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om146_P4
/-- info: 'TwinPPACerts.sep_om146_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om146_P4
/-- info: 'TwinPPACerts.n_om48_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om48_P4
/-- info: 'TwinPPACerts.out_om48_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om48_P4
/-- info: 'TwinPPACerts.mem_om48_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om48_P4
/-- info: 'TwinPPACerts.range_om48_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om48_P4
/-- info: 'TwinPPACerts.cl0_om48_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om48_P4
/-- info: 'TwinPPACerts.closed_om48_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om48_P4
/-- info: 'TwinPPACerts.y1_om48_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om48_P4
/-- info: 'TwinPPACerts.y2_om48_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om48_P4
/-- info: 'TwinPPACerts.mlab_om48_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om48_P4
/-- info: 'TwinPPACerts.arg_om48_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om48_P4
/-- info: 'TwinPPACerts.sep_om48_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om48_P4
/-- info: 'TwinPPACerts.n_om75_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om75_P2
/-- info: 'TwinPPACerts.out_om75_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om75_P2
/-- info: 'TwinPPACerts.mem_om75_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om75_P2
/-- info: 'TwinPPACerts.range_om75_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om75_P2
/-- info: 'TwinPPACerts.cl0_om75_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om75_P2
/-- info: 'TwinPPACerts.closed_om75_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om75_P2
/-- info: 'TwinPPACerts.y1_om75_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om75_P2
/-- info: 'TwinPPACerts.y2_om75_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om75_P2
/-- info: 'TwinPPACerts.mlab_om75_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om75_P2
/-- info: 'TwinPPACerts.arg_om75_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om75_P2
/-- info: 'TwinPPACerts.sep_om75_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om75_P2
/-- info: 'TwinPPACerts.n_om141_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om141_P4
/-- info: 'TwinPPACerts.out_om141_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om141_P4
/-- info: 'TwinPPACerts.mem_om141_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om141_P4
/-- info: 'TwinPPACerts.range_om141_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om141_P4
/-- info: 'TwinPPACerts.cl0_om141_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om141_P4
/-- info: 'TwinPPACerts.closed_om141_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om141_P4
/-- info: 'TwinPPACerts.y1_om141_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om141_P4
/-- info: 'TwinPPACerts.y2_om141_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om141_P4
/-- info: 'TwinPPACerts.mlab_om141_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om141_P4
/-- info: 'TwinPPACerts.arg_om141_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om141_P4
/-- info: 'TwinPPACerts.sep_om141_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om141_P4
/-- info: 'TwinPPACerts.n_om142_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om142_P4
/-- info: 'TwinPPACerts.out_om142_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om142_P4
/-- info: 'TwinPPACerts.mem_om142_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om142_P4
/-- info: 'TwinPPACerts.range_om142_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om142_P4
/-- info: 'TwinPPACerts.cl0_om142_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om142_P4
/-- info: 'TwinPPACerts.closed_om142_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om142_P4
/-- info: 'TwinPPACerts.y1_om142_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om142_P4
/-- info: 'TwinPPACerts.y2_om142_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om142_P4
/-- info: 'TwinPPACerts.mlab_om142_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om142_P4
/-- info: 'TwinPPACerts.arg_om142_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om142_P4
/-- info: 'TwinPPACerts.sep_om142_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om142_P4
/-- info: 'TwinPPACerts.n_om18_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om18_P4
/-- info: 'TwinPPACerts.out_om18_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om18_P4
/-- info: 'TwinPPACerts.mem_om18_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om18_P4
/-- info: 'TwinPPACerts.range_om18_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om18_P4
/-- info: 'TwinPPACerts.cl0_om18_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om18_P4
/-- info: 'TwinPPACerts.closed_om18_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om18_P4
/-- info: 'TwinPPACerts.y1_om18_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om18_P4
/-- info: 'TwinPPACerts.y2_om18_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om18_P4
/-- info: 'TwinPPACerts.mlab_om18_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om18_P4
/-- info: 'TwinPPACerts.arg_om18_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om18_P4
/-- info: 'TwinPPACerts.sep_om18_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om18_P4
/-- info: 'TwinPPACerts.n_om32_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om32_P4
/-- info: 'TwinPPACerts.out_om32_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om32_P4
/-- info: 'TwinPPACerts.mem_om32_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om32_P4
/-- info: 'TwinPPACerts.range_om32_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om32_P4
/-- info: 'TwinPPACerts.cl0_om32_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om32_P4
/-- info: 'TwinPPACerts.closed_om32_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om32_P4
/-- info: 'TwinPPACerts.y1_om32_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om32_P4
/-- info: 'TwinPPACerts.y2_om32_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om32_P4
/-- info: 'TwinPPACerts.mlab_om32_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om32_P4
/-- info: 'TwinPPACerts.arg_om32_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om32_P4
/-- info: 'TwinPPACerts.sep_om32_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om32_P4
/-- info: 'TwinPPACerts.n_om185_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om185_P4
/-- info: 'TwinPPACerts.out_om185_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om185_P4
/-- info: 'TwinPPACerts.mem_om185_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om185_P4
/-- info: 'TwinPPACerts.range_om185_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om185_P4
/-- info: 'TwinPPACerts.cl0_om185_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om185_P4
/-- info: 'TwinPPACerts.closed_om185_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om185_P4
/-- info: 'TwinPPACerts.y1_om185_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om185_P4
/-- info: 'TwinPPACerts.y2_om185_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om185_P4
/-- info: 'TwinPPACerts.mlab_om185_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om185_P4
/-- info: 'TwinPPACerts.arg_om185_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om185_P4
/-- info: 'TwinPPACerts.sep_om185_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om185_P4
/-- info: 'TwinPPACerts.n_om194_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om194_P4
/-- info: 'TwinPPACerts.out_om194_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om194_P4
/-- info: 'TwinPPACerts.mem_om194_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om194_P4
/-- info: 'TwinPPACerts.range_om194_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om194_P4
/-- info: 'TwinPPACerts.cl0_om194_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om194_P4
/-- info: 'TwinPPACerts.closed_om194_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om194_P4
/-- info: 'TwinPPACerts.y1_om194_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om194_P4
/-- info: 'TwinPPACerts.y2_om194_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om194_P4
/-- info: 'TwinPPACerts.mlab_om194_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om194_P4
/-- info: 'TwinPPACerts.arg_om194_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om194_P4
/-- info: 'TwinPPACerts.sep_om194_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om194_P4
/-- info: 'TwinPPACerts.n_om33_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om33_P4
/-- info: 'TwinPPACerts.out_om33_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om33_P4
/-- info: 'TwinPPACerts.mem_om33_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om33_P4
/-- info: 'TwinPPACerts.range_om33_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om33_P4
/-- info: 'TwinPPACerts.cl0_om33_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om33_P4
/-- info: 'TwinPPACerts.closed_om33_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om33_P4
/-- info: 'TwinPPACerts.y1_om33_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om33_P4
/-- info: 'TwinPPACerts.y2_om33_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om33_P4
/-- info: 'TwinPPACerts.mlab_om33_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om33_P4
/-- info: 'TwinPPACerts.arg_om33_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om33_P4
/-- info: 'TwinPPACerts.sep_om33_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om33_P4
/-- info: 'TwinPPACerts.n_om69_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om69_P4
/-- info: 'TwinPPACerts.out_om69_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om69_P4
/-- info: 'TwinPPACerts.mem_om69_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om69_P4
/-- info: 'TwinPPACerts.range_om69_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om69_P4
/-- info: 'TwinPPACerts.cl0_om69_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om69_P4
/-- info: 'TwinPPACerts.closed_om69_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om69_P4
/-- info: 'TwinPPACerts.y1_om69_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om69_P4
/-- info: 'TwinPPACerts.y2_om69_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om69_P4
/-- info: 'TwinPPACerts.mlab_om69_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om69_P4
/-- info: 'TwinPPACerts.arg_om69_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om69_P4
/-- info: 'TwinPPACerts.sep_om69_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om69_P4
/-- info: 'TwinPPACerts.n_om70_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om70_P4
/-- info: 'TwinPPACerts.out_om70_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om70_P4
/-- info: 'TwinPPACerts.mem_om70_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om70_P4
/-- info: 'TwinPPACerts.range_om70_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om70_P4
/-- info: 'TwinPPACerts.cl0_om70_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om70_P4
/-- info: 'TwinPPACerts.closed_om70_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om70_P4
/-- info: 'TwinPPACerts.y1_om70_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om70_P4
/-- info: 'TwinPPACerts.y2_om70_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om70_P4
/-- info: 'TwinPPACerts.mlab_om70_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om70_P4
/-- info: 'TwinPPACerts.arg_om70_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om70_P4
/-- info: 'TwinPPACerts.sep_om70_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om70_P4
/-- info: 'TwinPPACerts.n_om133_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om133_P4
/-- info: 'TwinPPACerts.out_om133_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om133_P4
/-- info: 'TwinPPACerts.mem_om133_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om133_P4
/-- info: 'TwinPPACerts.range_om133_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om133_P4
/-- info: 'TwinPPACerts.cl0_om133_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om133_P4
/-- info: 'TwinPPACerts.closed_om133_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om133_P4
/-- info: 'TwinPPACerts.y1_om133_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om133_P4
/-- info: 'TwinPPACerts.y2_om133_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om133_P4
/-- info: 'TwinPPACerts.mlab_om133_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om133_P4
/-- info: 'TwinPPACerts.arg_om133_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om133_P4
/-- info: 'TwinPPACerts.sep_om133_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om133_P4
/-- info: 'TwinPPACerts.n_om210_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om210_P4
/-- info: 'TwinPPACerts.out_om210_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om210_P4
/-- info: 'TwinPPACerts.mem_om210_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om210_P4
/-- info: 'TwinPPACerts.range_om210_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om210_P4
/-- info: 'TwinPPACerts.cl0_om210_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om210_P4
/-- info: 'TwinPPACerts.closed_om210_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om210_P4
/-- info: 'TwinPPACerts.y1_om210_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om210_P4
/-- info: 'TwinPPACerts.y2_om210_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om210_P4
/-- info: 'TwinPPACerts.mlab_om210_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om210_P4
/-- info: 'TwinPPACerts.arg_om210_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om210_P4
/-- info: 'TwinPPACerts.sep_om210_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om210_P4
/-- info: 'TwinPPACerts.n_om64_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om64_P4
/-- info: 'TwinPPACerts.out_om64_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om64_P4
/-- info: 'TwinPPACerts.mem_om64_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om64_P4
/-- info: 'TwinPPACerts.range_om64_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om64_P4
/-- info: 'TwinPPACerts.cl0_om64_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om64_P4
/-- info: 'TwinPPACerts.closed_om64_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om64_P4
/-- info: 'TwinPPACerts.y1_om64_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om64_P4
/-- info: 'TwinPPACerts.y2_om64_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om64_P4
/-- info: 'TwinPPACerts.mlab_om64_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om64_P4
/-- info: 'TwinPPACerts.arg_om64_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om64_P4
/-- info: 'TwinPPACerts.sep_om64_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om64_P4
/-- info: 'TwinPPACerts.n_om121_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om121_P4
/-- info: 'TwinPPACerts.out_om121_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om121_P4
/-- info: 'TwinPPACerts.mem_om121_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om121_P4
/-- info: 'TwinPPACerts.range_om121_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om121_P4
/-- info: 'TwinPPACerts.cl0_om121_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om121_P4
/-- info: 'TwinPPACerts.closed_om121_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om121_P4
/-- info: 'TwinPPACerts.y1_om121_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om121_P4
/-- info: 'TwinPPACerts.y2_om121_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om121_P4
/-- info: 'TwinPPACerts.mlab_om121_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om121_P4
/-- info: 'TwinPPACerts.arg_om121_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om121_P4
/-- info: 'TwinPPACerts.sep_om121_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om121_P4
/-- info: 'TwinPPACerts.n_om81_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om81_P4
/-- info: 'TwinPPACerts.out_om81_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om81_P4
/-- info: 'TwinPPACerts.mem_om81_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om81_P4
/-- info: 'TwinPPACerts.range_om81_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om81_P4
/-- info: 'TwinPPACerts.cl0_om81_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om81_P4
/-- info: 'TwinPPACerts.closed_om81_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om81_P4
/-- info: 'TwinPPACerts.y1_om81_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om81_P4
/-- info: 'TwinPPACerts.y2_om81_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om81_P4
/-- info: 'TwinPPACerts.mlab_om81_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om81_P4
/-- info: 'TwinPPACerts.arg_om81_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om81_P4
/-- info: 'TwinPPACerts.sep_om81_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om81_P4
/-- info: 'TwinPPACerts.n_om130_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om130_P4
/-- info: 'TwinPPACerts.out_om130_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om130_P4
/-- info: 'TwinPPACerts.mem_om130_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om130_P4
/-- info: 'TwinPPACerts.range_om130_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om130_P4
/-- info: 'TwinPPACerts.cl0_om130_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om130_P4
/-- info: 'TwinPPACerts.closed_om130_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om130_P4
/-- info: 'TwinPPACerts.y1_om130_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om130_P4
/-- info: 'TwinPPACerts.y2_om130_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om130_P4
/-- info: 'TwinPPACerts.mlab_om130_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om130_P4
/-- info: 'TwinPPACerts.arg_om130_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om130_P4
/-- info: 'TwinPPACerts.sep_om130_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om130_P4
/-- info: 'TwinPPACerts.n_om31_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om31_P4
/-- info: 'TwinPPACerts.out_om31_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om31_P4
/-- info: 'TwinPPACerts.mem_om31_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om31_P4
/-- info: 'TwinPPACerts.range_om31_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om31_P4
/-- info: 'TwinPPACerts.cl0_om31_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om31_P4
/-- info: 'TwinPPACerts.closed_om31_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om31_P4
/-- info: 'TwinPPACerts.y1_om31_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om31_P4
/-- info: 'TwinPPACerts.y2_om31_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om31_P4
/-- info: 'TwinPPACerts.mlab_om31_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om31_P4
/-- info: 'TwinPPACerts.arg_om31_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om31_P4
/-- info: 'TwinPPACerts.sep_om31_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om31_P4
/-- info: 'TwinPPACerts.n_om83_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om83_P4
/-- info: 'TwinPPACerts.out_om83_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om83_P4
/-- info: 'TwinPPACerts.mem_om83_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om83_P4
/-- info: 'TwinPPACerts.range_om83_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om83_P4
/-- info: 'TwinPPACerts.cl0_om83_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om83_P4
/-- info: 'TwinPPACerts.closed_om83_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om83_P4
/-- info: 'TwinPPACerts.y1_om83_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om83_P4
/-- info: 'TwinPPACerts.y2_om83_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om83_P4
/-- info: 'TwinPPACerts.mlab_om83_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om83_P4
/-- info: 'TwinPPACerts.arg_om83_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om83_P4
/-- info: 'TwinPPACerts.sep_om83_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om83_P4
/-- info: 'TwinPPACerts.n_om84_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om84_P4
/-- info: 'TwinPPACerts.out_om84_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om84_P4
/-- info: 'TwinPPACerts.mem_om84_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om84_P4
/-- info: 'TwinPPACerts.range_om84_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om84_P4
/-- info: 'TwinPPACerts.cl0_om84_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om84_P4
/-- info: 'TwinPPACerts.closed_om84_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om84_P4
/-- info: 'TwinPPACerts.y1_om84_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om84_P4
/-- info: 'TwinPPACerts.y2_om84_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om84_P4
/-- info: 'TwinPPACerts.mlab_om84_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om84_P4
/-- info: 'TwinPPACerts.arg_om84_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om84_P4
/-- info: 'TwinPPACerts.sep_om84_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om84_P4
/-- info: 'TwinPPACerts.n_om120_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om120_P2
/-- info: 'TwinPPACerts.out_om120_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om120_P2
/-- info: 'TwinPPACerts.mem_om120_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om120_P2
/-- info: 'TwinPPACerts.range_om120_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om120_P2
/-- info: 'TwinPPACerts.cl0_om120_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om120_P2
/-- info: 'TwinPPACerts.closed_om120_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om120_P2
/-- info: 'TwinPPACerts.y1_om120_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om120_P2
/-- info: 'TwinPPACerts.y2_om120_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om120_P2
/-- info: 'TwinPPACerts.mlab_om120_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om120_P2
/-- info: 'TwinPPACerts.arg_om120_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om120_P2
/-- info: 'TwinPPACerts.sep_om120_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om120_P2
/-- info: 'TwinPPACerts.n_om46_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om46_P4
/-- info: 'TwinPPACerts.out_om46_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om46_P4
/-- info: 'TwinPPACerts.mem_om46_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om46_P4
/-- info: 'TwinPPACerts.range_om46_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om46_P4
/-- info: 'TwinPPACerts.cl0_om46_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om46_P4
/-- info: 'TwinPPACerts.closed_om46_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om46_P4
/-- info: 'TwinPPACerts.y1_om46_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om46_P4
/-- info: 'TwinPPACerts.y2_om46_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om46_P4
/-- info: 'TwinPPACerts.mlab_om46_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om46_P4
/-- info: 'TwinPPACerts.arg_om46_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om46_P4
/-- info: 'TwinPPACerts.sep_om46_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om46_P4
/-- info: 'TwinPPACerts.n_om47_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om47_P4
/-- info: 'TwinPPACerts.out_om47_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om47_P4
/-- info: 'TwinPPACerts.mem_om47_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om47_P4
/-- info: 'TwinPPACerts.range_om47_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om47_P4
/-- info: 'TwinPPACerts.cl0_om47_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om47_P4
/-- info: 'TwinPPACerts.closed_om47_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om47_P4
/-- info: 'TwinPPACerts.y1_om47_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om47_P4
/-- info: 'TwinPPACerts.y2_om47_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om47_P4
/-- info: 'TwinPPACerts.mlab_om47_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om47_P4
/-- info: 'TwinPPACerts.arg_om47_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om47_P4
/-- info: 'TwinPPACerts.sep_om47_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om47_P4
/-- info: 'TwinPPACerts.n_om86_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om86_P4
/-- info: 'TwinPPACerts.out_om86_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om86_P4
/-- info: 'TwinPPACerts.mem_om86_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om86_P4
/-- info: 'TwinPPACerts.range_om86_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om86_P4
/-- info: 'TwinPPACerts.cl0_om86_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om86_P4
/-- info: 'TwinPPACerts.closed_om86_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om86_P4
/-- info: 'TwinPPACerts.y1_om86_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om86_P4
/-- info: 'TwinPPACerts.y2_om86_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om86_P4
/-- info: 'TwinPPACerts.mlab_om86_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om86_P4
/-- info: 'TwinPPACerts.arg_om86_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om86_P4
/-- info: 'TwinPPACerts.sep_om86_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om86_P4
/-- info: 'TwinPPACerts.n_om87_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om87_P4
/-- info: 'TwinPPACerts.out_om87_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om87_P4
/-- info: 'TwinPPACerts.mem_om87_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om87_P4
/-- info: 'TwinPPACerts.range_om87_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om87_P4
/-- info: 'TwinPPACerts.cl0_om87_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om87_P4
/-- info: 'TwinPPACerts.closed_om87_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om87_P4
/-- info: 'TwinPPACerts.y1_om87_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om87_P4
/-- info: 'TwinPPACerts.y2_om87_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om87_P4
/-- info: 'TwinPPACerts.mlab_om87_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om87_P4
/-- info: 'TwinPPACerts.arg_om87_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om87_P4
/-- info: 'TwinPPACerts.sep_om87_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om87_P4
/-- info: 'TwinPPACerts.n_om136_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om136_P4
/-- info: 'TwinPPACerts.out_om136_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om136_P4
/-- info: 'TwinPPACerts.mem_om136_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om136_P4
/-- info: 'TwinPPACerts.range_om136_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om136_P4
/-- info: 'TwinPPACerts.cl0_om136_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om136_P4
/-- info: 'TwinPPACerts.closed_om136_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om136_P4
/-- info: 'TwinPPACerts.y1_om136_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om136_P4
/-- info: 'TwinPPACerts.y2_om136_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om136_P4
/-- info: 'TwinPPACerts.mlab_om136_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om136_P4
/-- info: 'TwinPPACerts.arg_om136_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om136_P4
/-- info: 'TwinPPACerts.sep_om136_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om136_P4
/-- info: 'TwinPPACerts.n_om20_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om20_P4
/-- info: 'TwinPPACerts.out_om20_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om20_P4
/-- info: 'TwinPPACerts.mem_om20_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om20_P4
/-- info: 'TwinPPACerts.range_om20_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om20_P4
/-- info: 'TwinPPACerts.cl0_om20_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om20_P4
/-- info: 'TwinPPACerts.closed_om20_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om20_P4
/-- info: 'TwinPPACerts.y1_om20_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om20_P4
/-- info: 'TwinPPACerts.y2_om20_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om20_P4
/-- info: 'TwinPPACerts.mlab_om20_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om20_P4
/-- info: 'TwinPPACerts.arg_om20_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om20_P4
/-- info: 'TwinPPACerts.sep_om20_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om20_P4
/-- info: 'TwinPPACerts.n_om36_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om36_P4
/-- info: 'TwinPPACerts.out_om36_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om36_P4
/-- info: 'TwinPPACerts.mem_om36_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om36_P4
/-- info: 'TwinPPACerts.range_om36_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om36_P4
/-- info: 'TwinPPACerts.cl0_om36_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om36_P4
/-- info: 'TwinPPACerts.closed_om36_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om36_P4
/-- info: 'TwinPPACerts.y1_om36_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om36_P4
/-- info: 'TwinPPACerts.y2_om36_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om36_P4
/-- info: 'TwinPPACerts.mlab_om36_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om36_P4
/-- info: 'TwinPPACerts.arg_om36_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om36_P4
/-- info: 'TwinPPACerts.sep_om36_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om36_P4
/-- info: 'TwinPPACerts.n_om42_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om42_P4
/-- info: 'TwinPPACerts.out_om42_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om42_P4
/-- info: 'TwinPPACerts.mem_om42_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om42_P4
/-- info: 'TwinPPACerts.range_om42_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om42_P4
/-- info: 'TwinPPACerts.cl0_om42_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om42_P4
/-- info: 'TwinPPACerts.closed_om42_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om42_P4
/-- info: 'TwinPPACerts.y1_om42_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om42_P4
/-- info: 'TwinPPACerts.y2_om42_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om42_P4
/-- info: 'TwinPPACerts.mlab_om42_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om42_P4
/-- info: 'TwinPPACerts.arg_om42_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om42_P4
/-- info: 'TwinPPACerts.sep_om42_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om42_P4
/-- info: 'TwinPPACerts.n_om76_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om76_P4
/-- info: 'TwinPPACerts.out_om76_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om76_P4
/-- info: 'TwinPPACerts.mem_om76_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om76_P4
/-- info: 'TwinPPACerts.range_om76_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om76_P4
/-- info: 'TwinPPACerts.cl0_om76_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om76_P4
/-- info: 'TwinPPACerts.closed_om76_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om76_P4
/-- info: 'TwinPPACerts.y1_om76_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om76_P4
/-- info: 'TwinPPACerts.y2_om76_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om76_P4
/-- info: 'TwinPPACerts.mlab_om76_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om76_P4
/-- info: 'TwinPPACerts.arg_om76_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om76_P4
/-- info: 'TwinPPACerts.sep_om76_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om76_P4
/-- info: 'TwinPPACerts.n_om118_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om118_P4
/-- info: 'TwinPPACerts.out_om118_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om118_P4
/-- info: 'TwinPPACerts.mem_om118_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om118_P4
/-- info: 'TwinPPACerts.range_om118_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om118_P4
/-- info: 'TwinPPACerts.cl0_om118_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om118_P4
/-- info: 'TwinPPACerts.closed_om118_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om118_P4
/-- info: 'TwinPPACerts.y1_om118_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om118_P4
/-- info: 'TwinPPACerts.y2_om118_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om118_P4
/-- info: 'TwinPPACerts.mlab_om118_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om118_P4
/-- info: 'TwinPPACerts.arg_om118_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om118_P4
/-- info: 'TwinPPACerts.sep_om118_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om118_P4
/-- info: 'TwinPPACerts.n_om186_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om186_P4
/-- info: 'TwinPPACerts.out_om186_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om186_P4
/-- info: 'TwinPPACerts.mem_om186_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om186_P4
/-- info: 'TwinPPACerts.range_om186_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om186_P4
/-- info: 'TwinPPACerts.cl0_om186_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om186_P4
/-- info: 'TwinPPACerts.closed_om186_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om186_P4
/-- info: 'TwinPPACerts.y1_om186_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om186_P4
/-- info: 'TwinPPACerts.y2_om186_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om186_P4
/-- info: 'TwinPPACerts.mlab_om186_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om186_P4
/-- info: 'TwinPPACerts.arg_om186_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om186_P4
/-- info: 'TwinPPACerts.sep_om186_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om186_P4
/-- info: 'TwinPPACerts.n_om37_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om37_P4
/-- info: 'TwinPPACerts.out_om37_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om37_P4
/-- info: 'TwinPPACerts.mem_om37_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om37_P4
/-- info: 'TwinPPACerts.range_om37_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om37_P4
/-- info: 'TwinPPACerts.cl0_om37_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om37_P4
/-- info: 'TwinPPACerts.closed_om37_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om37_P4
/-- info: 'TwinPPACerts.y1_om37_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om37_P4
/-- info: 'TwinPPACerts.y2_om37_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om37_P4
/-- info: 'TwinPPACerts.mlab_om37_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om37_P4
/-- info: 'TwinPPACerts.arg_om37_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om37_P4
/-- info: 'TwinPPACerts.sep_om37_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om37_P4
/-- info: 'TwinPPACerts.n_om24_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om24_P4
/-- info: 'TwinPPACerts.out_om24_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om24_P4
/-- info: 'TwinPPACerts.mem_om24_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om24_P4
/-- info: 'TwinPPACerts.range_om24_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om24_P4
/-- info: 'TwinPPACerts.cl0_om24_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om24_P4
/-- info: 'TwinPPACerts.closed_om24_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om24_P4
/-- info: 'TwinPPACerts.y1_om24_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om24_P4
/-- info: 'TwinPPACerts.y2_om24_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om24_P4
/-- info: 'TwinPPACerts.mlab_om24_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om24_P4
/-- info: 'TwinPPACerts.arg_om24_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om24_P4
/-- info: 'TwinPPACerts.sep_om24_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om24_P4
/-- info: 'TwinPPACerts.n_om43_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om43_P4
/-- info: 'TwinPPACerts.out_om43_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om43_P4
/-- info: 'TwinPPACerts.mem_om43_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om43_P4
/-- info: 'TwinPPACerts.range_om43_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om43_P4
/-- info: 'TwinPPACerts.cl0_om43_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om43_P4
/-- info: 'TwinPPACerts.closed_om43_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om43_P4
/-- info: 'TwinPPACerts.y1_om43_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om43_P4
/-- info: 'TwinPPACerts.y2_om43_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om43_P4
/-- info: 'TwinPPACerts.mlab_om43_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om43_P4
/-- info: 'TwinPPACerts.arg_om43_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om43_P4
/-- info: 'TwinPPACerts.sep_om43_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om43_P4
/-- info: 'TwinPPACerts.n_om22_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om22_P4
/-- info: 'TwinPPACerts.out_om22_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om22_P4
/-- info: 'TwinPPACerts.mem_om22_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om22_P4
/-- info: 'TwinPPACerts.range_om22_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om22_P4
/-- info: 'TwinPPACerts.cl0_om22_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om22_P4
/-- info: 'TwinPPACerts.closed_om22_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om22_P4
/-- info: 'TwinPPACerts.y1_om22_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om22_P4
/-- info: 'TwinPPACerts.y2_om22_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om22_P4
/-- info: 'TwinPPACerts.mlab_om22_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om22_P4
/-- info: 'TwinPPACerts.arg_om22_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om22_P4
/-- info: 'TwinPPACerts.sep_om22_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om22_P4
/-- info: 'TwinPPACerts.n_om39_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om39_P4
/-- info: 'TwinPPACerts.out_om39_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om39_P4
/-- info: 'TwinPPACerts.mem_om39_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om39_P4
/-- info: 'TwinPPACerts.range_om39_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om39_P4
/-- info: 'TwinPPACerts.cl0_om39_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om39_P4
/-- info: 'TwinPPACerts.closed_om39_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om39_P4
/-- info: 'TwinPPACerts.y1_om39_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om39_P4
/-- info: 'TwinPPACerts.y2_om39_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om39_P4
/-- info: 'TwinPPACerts.mlab_om39_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om39_P4
/-- info: 'TwinPPACerts.arg_om39_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om39_P4
/-- info: 'TwinPPACerts.sep_om39_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om39_P4
/-- info: 'TwinPPACerts.n_om44_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om44_P4
/-- info: 'TwinPPACerts.out_om44_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om44_P4
/-- info: 'TwinPPACerts.mem_om44_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om44_P4
/-- info: 'TwinPPACerts.range_om44_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om44_P4
/-- info: 'TwinPPACerts.cl0_om44_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om44_P4
/-- info: 'TwinPPACerts.closed_om44_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om44_P4
/-- info: 'TwinPPACerts.y1_om44_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om44_P4
/-- info: 'TwinPPACerts.y2_om44_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om44_P4
/-- info: 'TwinPPACerts.mlab_om44_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om44_P4
/-- info: 'TwinPPACerts.arg_om44_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om44_P4
/-- info: 'TwinPPACerts.sep_om44_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om44_P4
/-- info: 'TwinPPACerts.n_om29_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om29_P4
/-- info: 'TwinPPACerts.out_om29_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om29_P4
/-- info: 'TwinPPACerts.mem_om29_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om29_P4
/-- info: 'TwinPPACerts.range_om29_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om29_P4
/-- info: 'TwinPPACerts.cl0_om29_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om29_P4
/-- info: 'TwinPPACerts.closed_om29_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om29_P4
/-- info: 'TwinPPACerts.y1_om29_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om29_P4
/-- info: 'TwinPPACerts.y2_om29_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om29_P4
/-- info: 'TwinPPACerts.mlab_om29_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om29_P4
/-- info: 'TwinPPACerts.arg_om29_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om29_P4
/-- info: 'TwinPPACerts.sep_om29_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om29_P4
/-- info: 'TwinPPACerts.n_om25_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om25_P4
/-- info: 'TwinPPACerts.out_om25_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om25_P4
/-- info: 'TwinPPACerts.mem_om25_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om25_P4
/-- info: 'TwinPPACerts.range_om25_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om25_P4
/-- info: 'TwinPPACerts.cl0_om25_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om25_P4
/-- info: 'TwinPPACerts.closed_om25_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om25_P4
/-- info: 'TwinPPACerts.y1_om25_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om25_P4
/-- info: 'TwinPPACerts.y2_om25_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om25_P4
/-- info: 'TwinPPACerts.mlab_om25_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om25_P4
/-- info: 'TwinPPACerts.arg_om25_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om25_P4
/-- info: 'TwinPPACerts.sep_om25_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om25_P4
/-- info: 'TwinPPACerts.n_om45_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om45_P4
/-- info: 'TwinPPACerts.out_om45_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om45_P4
/-- info: 'TwinPPACerts.mem_om45_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om45_P4
/-- info: 'TwinPPACerts.range_om45_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om45_P4
/-- info: 'TwinPPACerts.cl0_om45_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om45_P4
/-- info: 'TwinPPACerts.closed_om45_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om45_P4
/-- info: 'TwinPPACerts.y1_om45_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om45_P4
/-- info: 'TwinPPACerts.y2_om45_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om45_P4
/-- info: 'TwinPPACerts.mlab_om45_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om45_P4
/-- info: 'TwinPPACerts.arg_om45_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om45_P4
/-- info: 'TwinPPACerts.sep_om45_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om45_P4
/-- info: 'TwinPPACerts.n_om131_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om131_P1
/-- info: 'TwinPPACerts.out_om131_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om131_P1
/-- info: 'TwinPPACerts.mem_om131_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om131_P1
/-- info: 'TwinPPACerts.range_om131_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om131_P1
/-- info: 'TwinPPACerts.cl0_om131_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om131_P1
/-- info: 'TwinPPACerts.closed_om131_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om131_P1
/-- info: 'TwinPPACerts.y1_om131_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om131_P1
/-- info: 'TwinPPACerts.y2_om131_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om131_P1
/-- info: 'TwinPPACerts.mlab_om131_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om131_P1
/-- info: 'TwinPPACerts.arg_om131_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om131_P1
/-- info: 'TwinPPACerts.sep_om131_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om131_P1
/-- info: 'TwinPPACerts.n_om143_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om143_P2
/-- info: 'TwinPPACerts.out_om143_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om143_P2
/-- info: 'TwinPPACerts.mem_om143_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om143_P2
/-- info: 'TwinPPACerts.range_om143_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om143_P2
/-- info: 'TwinPPACerts.cl0_om143_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om143_P2
/-- info: 'TwinPPACerts.closed_om143_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om143_P2
/-- info: 'TwinPPACerts.y1_om143_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om143_P2
/-- info: 'TwinPPACerts.y2_om143_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om143_P2
/-- info: 'TwinPPACerts.mlab_om143_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om143_P2
/-- info: 'TwinPPACerts.arg_om143_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om143_P2
/-- info: 'TwinPPACerts.sep_om143_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om143_P2
/-- info: 'TwinPPACerts.n_om213_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om213_P2
/-- info: 'TwinPPACerts.out_om213_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om213_P2
/-- info: 'TwinPPACerts.mem_om213_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om213_P2
/-- info: 'TwinPPACerts.range_om213_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om213_P2
/-- info: 'TwinPPACerts.cl0_om213_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om213_P2
/-- info: 'TwinPPACerts.closed_om213_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om213_P2
/-- info: 'TwinPPACerts.y1_om213_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om213_P2
/-- info: 'TwinPPACerts.y2_om213_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om213_P2
/-- info: 'TwinPPACerts.mlab_om213_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om213_P2
/-- info: 'TwinPPACerts.arg_om213_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om213_P2
/-- info: 'TwinPPACerts.sep_om213_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om213_P2
/-- info: 'TwinPPACerts.n_om21_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om21_P4
/-- info: 'TwinPPACerts.out_om21_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om21_P4
/-- info: 'TwinPPACerts.mem_om21_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om21_P4
/-- info: 'TwinPPACerts.range_om21_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om21_P4
/-- info: 'TwinPPACerts.cl0_om21_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om21_P4
/-- info: 'TwinPPACerts.closed_om21_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om21_P4
/-- info: 'TwinPPACerts.y1_om21_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om21_P4
/-- info: 'TwinPPACerts.y2_om21_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om21_P4
/-- info: 'TwinPPACerts.mlab_om21_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om21_P4
/-- info: 'TwinPPACerts.arg_om21_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om21_P4
/-- info: 'TwinPPACerts.sep_om21_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om21_P4
/-- info: 'TwinPPACerts.n_om82_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om82_P4
/-- info: 'TwinPPACerts.out_om82_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om82_P4
/-- info: 'TwinPPACerts.mem_om82_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om82_P4
/-- info: 'TwinPPACerts.range_om82_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om82_P4
/-- info: 'TwinPPACerts.cl0_om82_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om82_P4
/-- info: 'TwinPPACerts.closed_om82_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om82_P4
/-- info: 'TwinPPACerts.y1_om82_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om82_P4
/-- info: 'TwinPPACerts.y2_om82_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om82_P4
/-- info: 'TwinPPACerts.mlab_om82_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om82_P4
/-- info: 'TwinPPACerts.arg_om82_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om82_P4
/-- info: 'TwinPPACerts.sep_om82_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om82_P4
/-- info: 'TwinPPACerts.n_om63_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om63_P4
/-- info: 'TwinPPACerts.out_om63_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om63_P4
/-- info: 'TwinPPACerts.mem_om63_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om63_P4
/-- info: 'TwinPPACerts.range_om63_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om63_P4
/-- info: 'TwinPPACerts.cl0_om63_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om63_P4
/-- info: 'TwinPPACerts.closed_om63_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om63_P4
/-- info: 'TwinPPACerts.y1_om63_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om63_P4
/-- info: 'TwinPPACerts.y2_om63_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om63_P4
/-- info: 'TwinPPACerts.mlab_om63_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om63_P4
/-- info: 'TwinPPACerts.arg_om63_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om63_P4
/-- info: 'TwinPPACerts.sep_om63_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om63_P4
/-- info: 'TwinPPACerts.n_om146_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om146_P1
/-- info: 'TwinPPACerts.out_om146_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om146_P1
/-- info: 'TwinPPACerts.mem_om146_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om146_P1
/-- info: 'TwinPPACerts.range_om146_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om146_P1
/-- info: 'TwinPPACerts.cl0_om146_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om146_P1
/-- info: 'TwinPPACerts.closed_om146_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om146_P1
/-- info: 'TwinPPACerts.y1_om146_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om146_P1
/-- info: 'TwinPPACerts.y2_om146_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om146_P1
/-- info: 'TwinPPACerts.mlab_om146_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om146_P1
/-- info: 'TwinPPACerts.arg_om146_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om146_P1
/-- info: 'TwinPPACerts.sep_om146_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om146_P1
/-- info: 'TwinPPACerts.n_om117_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om117_P2
/-- info: 'TwinPPACerts.out_om117_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om117_P2
/-- info: 'TwinPPACerts.mem_om117_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om117_P2
/-- info: 'TwinPPACerts.range_om117_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om117_P2
/-- info: 'TwinPPACerts.cl0_om117_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om117_P2
/-- info: 'TwinPPACerts.closed_om117_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om117_P2
/-- info: 'TwinPPACerts.y1_om117_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om117_P2
/-- info: 'TwinPPACerts.y2_om117_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om117_P2
/-- info: 'TwinPPACerts.mlab_om117_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om117_P2
/-- info: 'TwinPPACerts.arg_om117_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om117_P2
/-- info: 'TwinPPACerts.sep_om117_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om117_P2
/-- info: 'TwinPPACerts.n_om211_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om211_P2
/-- info: 'TwinPPACerts.out_om211_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om211_P2
/-- info: 'TwinPPACerts.mem_om211_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om211_P2
/-- info: 'TwinPPACerts.range_om211_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om211_P2
/-- info: 'TwinPPACerts.cl0_om211_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om211_P2
/-- info: 'TwinPPACerts.closed_om211_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om211_P2
/-- info: 'TwinPPACerts.y1_om211_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om211_P2
/-- info: 'TwinPPACerts.y2_om211_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om211_P2
/-- info: 'TwinPPACerts.mlab_om211_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om211_P2
/-- info: 'TwinPPACerts.arg_om211_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om211_P2
/-- info: 'TwinPPACerts.sep_om211_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om211_P2
/-- info: 'TwinPPACerts.n_om75_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om75_P4
/-- info: 'TwinPPACerts.out_om75_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om75_P4
/-- info: 'TwinPPACerts.mem_om75_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om75_P4
/-- info: 'TwinPPACerts.range_om75_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om75_P4
/-- info: 'TwinPPACerts.cl0_om75_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om75_P4
/-- info: 'TwinPPACerts.closed_om75_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om75_P4
/-- info: 'TwinPPACerts.y1_om75_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om75_P4
/-- info: 'TwinPPACerts.y2_om75_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om75_P4
/-- info: 'TwinPPACerts.mlab_om75_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om75_P4
/-- info: 'TwinPPACerts.arg_om75_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om75_P4
/-- info: 'TwinPPACerts.sep_om75_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om75_P4
/-- info: 'TwinPPACerts.n_om185_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om185_P1
/-- info: 'TwinPPACerts.out_om185_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om185_P1
/-- info: 'TwinPPACerts.mem_om185_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om185_P1
/-- info: 'TwinPPACerts.range_om185_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om185_P1
/-- info: 'TwinPPACerts.cl0_om185_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om185_P1
/-- info: 'TwinPPACerts.closed_om185_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om185_P1
/-- info: 'TwinPPACerts.y1_om185_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om185_P1
/-- info: 'TwinPPACerts.y2_om185_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om185_P1
/-- info: 'TwinPPACerts.mlab_om185_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om185_P1
/-- info: 'TwinPPACerts.arg_om185_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om185_P1
/-- info: 'TwinPPACerts.sep_om185_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om185_P1
/-- info: 'TwinPPACerts.n_om194_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om194_P1
/-- info: 'TwinPPACerts.out_om194_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om194_P1
/-- info: 'TwinPPACerts.mem_om194_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om194_P1
/-- info: 'TwinPPACerts.range_om194_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om194_P1
/-- info: 'TwinPPACerts.cl0_om194_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om194_P1
/-- info: 'TwinPPACerts.closed_om194_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om194_P1
/-- info: 'TwinPPACerts.y1_om194_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om194_P1
/-- info: 'TwinPPACerts.y2_om194_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om194_P1
/-- info: 'TwinPPACerts.mlab_om194_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om194_P1
/-- info: 'TwinPPACerts.arg_om194_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om194_P1
/-- info: 'TwinPPACerts.sep_om194_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om194_P1
/-- info: 'TwinPPACerts.n_om69_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om69_P1
/-- info: 'TwinPPACerts.out_om69_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om69_P1
/-- info: 'TwinPPACerts.mem_om69_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om69_P1
/-- info: 'TwinPPACerts.range_om69_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om69_P1
/-- info: 'TwinPPACerts.cl0_om69_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om69_P1
/-- info: 'TwinPPACerts.closed_om69_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om69_P1
/-- info: 'TwinPPACerts.y1_om69_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om69_P1
/-- info: 'TwinPPACerts.y2_om69_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om69_P1
/-- info: 'TwinPPACerts.mlab_om69_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om69_P1
/-- info: 'TwinPPACerts.arg_om69_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om69_P1
/-- info: 'TwinPPACerts.sep_om69_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om69_P1
/-- info: 'TwinPPACerts.n_om70_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om70_P1
/-- info: 'TwinPPACerts.out_om70_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om70_P1
/-- info: 'TwinPPACerts.mem_om70_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om70_P1
/-- info: 'TwinPPACerts.range_om70_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om70_P1
/-- info: 'TwinPPACerts.cl0_om70_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om70_P1
/-- info: 'TwinPPACerts.closed_om70_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om70_P1
/-- info: 'TwinPPACerts.y1_om70_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om70_P1
/-- info: 'TwinPPACerts.y2_om70_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om70_P1
/-- info: 'TwinPPACerts.mlab_om70_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om70_P1
/-- info: 'TwinPPACerts.arg_om70_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om70_P1
/-- info: 'TwinPPACerts.sep_om70_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om70_P1
/-- info: 'TwinPPACerts.n_om133_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om133_P1
/-- info: 'TwinPPACerts.out_om133_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om133_P1
/-- info: 'TwinPPACerts.mem_om133_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om133_P1
/-- info: 'TwinPPACerts.range_om133_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om133_P1
/-- info: 'TwinPPACerts.cl0_om133_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om133_P1
/-- info: 'TwinPPACerts.closed_om133_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om133_P1
/-- info: 'TwinPPACerts.y1_om133_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om133_P1
/-- info: 'TwinPPACerts.y2_om133_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om133_P1
/-- info: 'TwinPPACerts.mlab_om133_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om133_P1
/-- info: 'TwinPPACerts.arg_om133_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om133_P1
/-- info: 'TwinPPACerts.sep_om133_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om133_P1
/-- info: 'TwinPPACerts.n_om210_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om210_P1
/-- info: 'TwinPPACerts.out_om210_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om210_P1
/-- info: 'TwinPPACerts.mem_om210_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om210_P1
/-- info: 'TwinPPACerts.range_om210_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om210_P1
/-- info: 'TwinPPACerts.cl0_om210_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om210_P1
/-- info: 'TwinPPACerts.closed_om210_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om210_P1
/-- info: 'TwinPPACerts.y1_om210_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om210_P1
/-- info: 'TwinPPACerts.y2_om210_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om210_P1
/-- info: 'TwinPPACerts.mlab_om210_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om210_P1
/-- info: 'TwinPPACerts.arg_om210_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om210_P1
/-- info: 'TwinPPACerts.sep_om210_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om210_P1
/-- info: 'TwinPPACerts.n_om147_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om147_P1
/-- info: 'TwinPPACerts.out_om147_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om147_P1
/-- info: 'TwinPPACerts.mem_om147_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om147_P1
/-- info: 'TwinPPACerts.range_om147_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om147_P1
/-- info: 'TwinPPACerts.cl0_om147_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om147_P1
/-- info: 'TwinPPACerts.closed_om147_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om147_P1
/-- info: 'TwinPPACerts.y1_om147_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om147_P1
/-- info: 'TwinPPACerts.y2_om147_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om147_P1
/-- info: 'TwinPPACerts.mlab_om147_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om147_P1
/-- info: 'TwinPPACerts.arg_om147_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om147_P1
/-- info: 'TwinPPACerts.sep_om147_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om147_P1
/-- info: 'TwinPPACerts.n_om135_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om135_P2
/-- info: 'TwinPPACerts.out_om135_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om135_P2
/-- info: 'TwinPPACerts.mem_om135_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om135_P2
/-- info: 'TwinPPACerts.range_om135_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om135_P2
/-- info: 'TwinPPACerts.cl0_om135_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om135_P2
/-- info: 'TwinPPACerts.closed_om135_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om135_P2
/-- info: 'TwinPPACerts.y1_om135_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om135_P2
/-- info: 'TwinPPACerts.y2_om135_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om135_P2
/-- info: 'TwinPPACerts.mlab_om135_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om135_P2
/-- info: 'TwinPPACerts.arg_om135_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om135_P2
/-- info: 'TwinPPACerts.sep_om135_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om135_P2
/-- info: 'TwinPPACerts.n_om198_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om198_P2
/-- info: 'TwinPPACerts.out_om198_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om198_P2
/-- info: 'TwinPPACerts.mem_om198_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om198_P2
/-- info: 'TwinPPACerts.range_om198_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om198_P2
/-- info: 'TwinPPACerts.cl0_om198_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om198_P2
/-- info: 'TwinPPACerts.closed_om198_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om198_P2
/-- info: 'TwinPPACerts.y1_om198_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om198_P2
/-- info: 'TwinPPACerts.y2_om198_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om198_P2
/-- info: 'TwinPPACerts.mlab_om198_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om198_P2
/-- info: 'TwinPPACerts.arg_om198_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om198_P2
/-- info: 'TwinPPACerts.sep_om198_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om198_P2
/-- info: 'TwinPPACerts.n_om188_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om188_P2
/-- info: 'TwinPPACerts.out_om188_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om188_P2
/-- info: 'TwinPPACerts.mem_om188_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om188_P2
/-- info: 'TwinPPACerts.range_om188_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om188_P2
/-- info: 'TwinPPACerts.cl0_om188_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om188_P2
/-- info: 'TwinPPACerts.closed_om188_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om188_P2
/-- info: 'TwinPPACerts.y1_om188_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om188_P2
/-- info: 'TwinPPACerts.y2_om188_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om188_P2
/-- info: 'TwinPPACerts.mlab_om188_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om188_P2
/-- info: 'TwinPPACerts.arg_om188_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om188_P2
/-- info: 'TwinPPACerts.sep_om188_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om188_P2
/-- info: 'TwinPPACerts.n_om83_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om83_P1
/-- info: 'TwinPPACerts.out_om83_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om83_P1
/-- info: 'TwinPPACerts.mem_om83_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om83_P1
/-- info: 'TwinPPACerts.range_om83_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om83_P1
/-- info: 'TwinPPACerts.cl0_om83_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om83_P1
/-- info: 'TwinPPACerts.closed_om83_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om83_P1
/-- info: 'TwinPPACerts.y1_om83_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om83_P1
/-- info: 'TwinPPACerts.y2_om83_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om83_P1
/-- info: 'TwinPPACerts.mlab_om83_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om83_P1
/-- info: 'TwinPPACerts.arg_om83_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om83_P1
/-- info: 'TwinPPACerts.sep_om83_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om83_P1
/-- info: 'TwinPPACerts.n_om84_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om84_P1
/-- info: 'TwinPPACerts.out_om84_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om84_P1
/-- info: 'TwinPPACerts.mem_om84_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om84_P1
/-- info: 'TwinPPACerts.range_om84_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om84_P1
/-- info: 'TwinPPACerts.cl0_om84_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om84_P1
/-- info: 'TwinPPACerts.closed_om84_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om84_P1
/-- info: 'TwinPPACerts.y1_om84_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om84_P1
/-- info: 'TwinPPACerts.y2_om84_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om84_P1
/-- info: 'TwinPPACerts.mlab_om84_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om84_P1
/-- info: 'TwinPPACerts.arg_om84_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om84_P1
/-- info: 'TwinPPACerts.sep_om84_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om84_P1
/-- info: 'TwinPPACerts.n_om86_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om86_P1
/-- info: 'TwinPPACerts.out_om86_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om86_P1
/-- info: 'TwinPPACerts.mem_om86_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om86_P1
/-- info: 'TwinPPACerts.range_om86_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om86_P1
/-- info: 'TwinPPACerts.cl0_om86_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om86_P1
/-- info: 'TwinPPACerts.closed_om86_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om86_P1
/-- info: 'TwinPPACerts.y1_om86_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om86_P1
/-- info: 'TwinPPACerts.y2_om86_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om86_P1
/-- info: 'TwinPPACerts.mlab_om86_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om86_P1
/-- info: 'TwinPPACerts.arg_om86_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om86_P1
/-- info: 'TwinPPACerts.sep_om86_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om86_P1
/-- info: 'TwinPPACerts.n_om141_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om141_P1
/-- info: 'TwinPPACerts.out_om141_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om141_P1
/-- info: 'TwinPPACerts.mem_om141_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om141_P1
/-- info: 'TwinPPACerts.range_om141_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om141_P1
/-- info: 'TwinPPACerts.cl0_om141_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om141_P1
/-- info: 'TwinPPACerts.closed_om141_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om141_P1
/-- info: 'TwinPPACerts.y1_om141_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om141_P1
/-- info: 'TwinPPACerts.y2_om141_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om141_P1
/-- info: 'TwinPPACerts.mlab_om141_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om141_P1
/-- info: 'TwinPPACerts.arg_om141_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om141_P1
/-- info: 'TwinPPACerts.sep_om141_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om141_P1
/-- info: 'TwinPPACerts.n_om64_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om64_P1
/-- info: 'TwinPPACerts.out_om64_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om64_P1
/-- info: 'TwinPPACerts.mem_om64_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om64_P1
/-- info: 'TwinPPACerts.range_om64_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om64_P1
/-- info: 'TwinPPACerts.cl0_om64_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om64_P1
/-- info: 'TwinPPACerts.closed_om64_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om64_P1
/-- info: 'TwinPPACerts.y1_om64_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om64_P1
/-- info: 'TwinPPACerts.y2_om64_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om64_P1
/-- info: 'TwinPPACerts.mlab_om64_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om64_P1
/-- info: 'TwinPPACerts.arg_om64_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om64_P1
/-- info: 'TwinPPACerts.sep_om64_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om64_P1
/-- info: 'TwinPPACerts.n_om87_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om87_P1
/-- info: 'TwinPPACerts.out_om87_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om87_P1
/-- info: 'TwinPPACerts.mem_om87_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om87_P1
/-- info: 'TwinPPACerts.range_om87_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om87_P1
/-- info: 'TwinPPACerts.cl0_om87_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om87_P1
/-- info: 'TwinPPACerts.closed_om87_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om87_P1
/-- info: 'TwinPPACerts.y1_om87_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om87_P1
/-- info: 'TwinPPACerts.y2_om87_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om87_P1
/-- info: 'TwinPPACerts.mlab_om87_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om87_P1
/-- info: 'TwinPPACerts.arg_om87_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om87_P1
/-- info: 'TwinPPACerts.sep_om87_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om87_P1
/-- info: 'TwinPPACerts.n_om121_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om121_P1
/-- info: 'TwinPPACerts.out_om121_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om121_P1
/-- info: 'TwinPPACerts.mem_om121_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om121_P1
/-- info: 'TwinPPACerts.range_om121_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om121_P1
/-- info: 'TwinPPACerts.cl0_om121_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om121_P1
/-- info: 'TwinPPACerts.closed_om121_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om121_P1
/-- info: 'TwinPPACerts.y1_om121_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om121_P1
/-- info: 'TwinPPACerts.y2_om121_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om121_P1
/-- info: 'TwinPPACerts.mlab_om121_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om121_P1
/-- info: 'TwinPPACerts.arg_om121_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om121_P1
/-- info: 'TwinPPACerts.sep_om121_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om121_P1
/-- info: 'TwinPPACerts.n_om142_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om142_P1
/-- info: 'TwinPPACerts.out_om142_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om142_P1
/-- info: 'TwinPPACerts.mem_om142_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om142_P1
/-- info: 'TwinPPACerts.range_om142_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om142_P1
/-- info: 'TwinPPACerts.cl0_om142_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om142_P1
/-- info: 'TwinPPACerts.closed_om142_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om142_P1
/-- info: 'TwinPPACerts.y1_om142_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om142_P1
/-- info: 'TwinPPACerts.y2_om142_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om142_P1
/-- info: 'TwinPPACerts.mlab_om142_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om142_P1
/-- info: 'TwinPPACerts.arg_om142_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om142_P1
/-- info: 'TwinPPACerts.sep_om142_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om142_P1
/-- info: 'TwinPPACerts.n_om120_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om120_P4
/-- info: 'TwinPPACerts.out_om120_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om120_P4
/-- info: 'TwinPPACerts.mem_om120_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om120_P4
/-- info: 'TwinPPACerts.range_om120_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om120_P4
/-- info: 'TwinPPACerts.cl0_om120_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om120_P4
/-- info: 'TwinPPACerts.closed_om120_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om120_P4
/-- info: 'TwinPPACerts.y1_om120_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om120_P4
/-- info: 'TwinPPACerts.y2_om120_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om120_P4
/-- info: 'TwinPPACerts.mlab_om120_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om120_P4
/-- info: 'TwinPPACerts.arg_om120_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om120_P4
/-- info: 'TwinPPACerts.sep_om120_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om120_P4
/-- info: 'TwinPPACerts.n_om186_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om186_P1
/-- info: 'TwinPPACerts.out_om186_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om186_P1
/-- info: 'TwinPPACerts.mem_om186_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om186_P1
/-- info: 'TwinPPACerts.range_om186_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om186_P1
/-- info: 'TwinPPACerts.cl0_om186_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om186_P1
/-- info: 'TwinPPACerts.closed_om186_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om186_P1
/-- info: 'TwinPPACerts.y1_om186_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om186_P1
/-- info: 'TwinPPACerts.y2_om186_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om186_P1
/-- info: 'TwinPPACerts.mlab_om186_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om186_P1
/-- info: 'TwinPPACerts.arg_om186_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om186_P1
/-- info: 'TwinPPACerts.sep_om186_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om186_P1
/-- info: 'TwinPPACerts.n_om143_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om143_P4
/-- info: 'TwinPPACerts.out_om143_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om143_P4
/-- info: 'TwinPPACerts.mem_om143_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om143_P4
/-- info: 'TwinPPACerts.range_om143_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om143_P4
/-- info: 'TwinPPACerts.cl0_om143_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om143_P4
/-- info: 'TwinPPACerts.closed_om143_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om143_P4
/-- info: 'TwinPPACerts.y1_om143_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om143_P4
/-- info: 'TwinPPACerts.y2_om143_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om143_P4
/-- info: 'TwinPPACerts.mlab_om143_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om143_P4
/-- info: 'TwinPPACerts.arg_om143_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om143_P4
/-- info: 'TwinPPACerts.sep_om143_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om143_P4
/-- info: 'TwinPPACerts.n_om213_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om213_P4
/-- info: 'TwinPPACerts.out_om213_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om213_P4
/-- info: 'TwinPPACerts.mem_om213_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om213_P4
/-- info: 'TwinPPACerts.range_om213_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om213_P4
/-- info: 'TwinPPACerts.cl0_om213_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om213_P4
/-- info: 'TwinPPACerts.closed_om213_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om213_P4
/-- info: 'TwinPPACerts.y1_om213_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om213_P4
/-- info: 'TwinPPACerts.y2_om213_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om213_P4
/-- info: 'TwinPPACerts.mlab_om213_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om213_P4
/-- info: 'TwinPPACerts.arg_om213_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om213_P4
/-- info: 'TwinPPACerts.sep_om213_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om213_P4
/-- info: 'TwinPPACerts.n_om81_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om81_P1
/-- info: 'TwinPPACerts.out_om81_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om81_P1
/-- info: 'TwinPPACerts.mem_om81_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om81_P1
/-- info: 'TwinPPACerts.range_om81_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om81_P1
/-- info: 'TwinPPACerts.cl0_om81_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om81_P1
/-- info: 'TwinPPACerts.closed_om81_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om81_P1
/-- info: 'TwinPPACerts.y1_om81_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om81_P1
/-- info: 'TwinPPACerts.y2_om81_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om81_P1
/-- info: 'TwinPPACerts.mlab_om81_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om81_P1
/-- info: 'TwinPPACerts.arg_om81_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om81_P1
/-- info: 'TwinPPACerts.sep_om81_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om81_P1
/-- info: 'TwinPPACerts.n_om118_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om118_P1
/-- info: 'TwinPPACerts.out_om118_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om118_P1
/-- info: 'TwinPPACerts.mem_om118_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om118_P1
/-- info: 'TwinPPACerts.range_om118_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om118_P1
/-- info: 'TwinPPACerts.cl0_om118_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om118_P1
/-- info: 'TwinPPACerts.closed_om118_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om118_P1
/-- info: 'TwinPPACerts.y1_om118_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om118_P1
/-- info: 'TwinPPACerts.y2_om118_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om118_P1
/-- info: 'TwinPPACerts.mlab_om118_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om118_P1
/-- info: 'TwinPPACerts.arg_om118_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om118_P1
/-- info: 'TwinPPACerts.sep_om118_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om118_P1
/-- info: 'TwinPPACerts.n_om76_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om76_P1
/-- info: 'TwinPPACerts.out_om76_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om76_P1
/-- info: 'TwinPPACerts.mem_om76_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om76_P1
/-- info: 'TwinPPACerts.range_om76_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om76_P1
/-- info: 'TwinPPACerts.cl0_om76_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om76_P1
/-- info: 'TwinPPACerts.closed_om76_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om76_P1
/-- info: 'TwinPPACerts.y1_om76_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om76_P1
/-- info: 'TwinPPACerts.y2_om76_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om76_P1
/-- info: 'TwinPPACerts.mlab_om76_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om76_P1
/-- info: 'TwinPPACerts.arg_om76_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om76_P1
/-- info: 'TwinPPACerts.sep_om76_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om76_P1
/-- info: 'TwinPPACerts.n_om136_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om136_P1
/-- info: 'TwinPPACerts.out_om136_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om136_P1
/-- info: 'TwinPPACerts.mem_om136_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om136_P1
/-- info: 'TwinPPACerts.range_om136_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om136_P1
/-- info: 'TwinPPACerts.cl0_om136_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om136_P1
/-- info: 'TwinPPACerts.closed_om136_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om136_P1
/-- info: 'TwinPPACerts.y1_om136_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om136_P1
/-- info: 'TwinPPACerts.y2_om136_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om136_P1
/-- info: 'TwinPPACerts.mlab_om136_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om136_P1
/-- info: 'TwinPPACerts.arg_om136_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om136_P1
/-- info: 'TwinPPACerts.sep_om136_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om136_P1
/-- info: 'TwinPPACerts.n_om117_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om117_P4
/-- info: 'TwinPPACerts.out_om117_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om117_P4
/-- info: 'TwinPPACerts.mem_om117_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om117_P4
/-- info: 'TwinPPACerts.range_om117_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om117_P4
/-- info: 'TwinPPACerts.cl0_om117_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om117_P4
/-- info: 'TwinPPACerts.cl1_om117_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om117_P4
/-- info: 'TwinPPACerts.closed_om117_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om117_P4
/-- info: 'TwinPPACerts.y1_om117_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om117_P4
/-- info: 'TwinPPACerts.y2_om117_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om117_P4
/-- info: 'TwinPPACerts.mlab_om117_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om117_P4
/-- info: 'TwinPPACerts.arg_om117_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om117_P4
/-- info: 'TwinPPACerts.sep_om117_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om117_P4
/-- info: 'TwinPPACerts.n_om211_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om211_P4
/-- info: 'TwinPPACerts.out_om211_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om211_P4
/-- info: 'TwinPPACerts.mem_om211_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om211_P4
/-- info: 'TwinPPACerts.range_om211_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om211_P4
/-- info: 'TwinPPACerts.cl0_om211_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om211_P4
/-- info: 'TwinPPACerts.closed_om211_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om211_P4
/-- info: 'TwinPPACerts.y1_om211_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om211_P4
/-- info: 'TwinPPACerts.y2_om211_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om211_P4
/-- info: 'TwinPPACerts.mlab_om211_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om211_P4
/-- info: 'TwinPPACerts.arg_om211_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om211_P4
/-- info: 'TwinPPACerts.sep_om211_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om211_P4
/-- info: 'TwinPPACerts.n_om130_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om130_P1
/-- info: 'TwinPPACerts.out_om130_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om130_P1
/-- info: 'TwinPPACerts.mem_om130_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om130_P1
/-- info: 'TwinPPACerts.range_om130_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om130_P1
/-- info: 'TwinPPACerts.cl0_om130_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om130_P1
/-- info: 'TwinPPACerts.cl1_om130_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om130_P1
/-- info: 'TwinPPACerts.closed_om130_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om130_P1
/-- info: 'TwinPPACerts.y1_om130_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om130_P1
/-- info: 'TwinPPACerts.y2_om130_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om130_P1
/-- info: 'TwinPPACerts.mlab_om130_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om130_P1
/-- info: 'TwinPPACerts.arg_om130_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om130_P1
/-- info: 'TwinPPACerts.sep_om130_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om130_P1
/-- info: 'TwinPPACerts.n_om82_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om82_P1
/-- info: 'TwinPPACerts.out_om82_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om82_P1
/-- info: 'TwinPPACerts.mem_om82_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om82_P1
/-- info: 'TwinPPACerts.range_om82_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om82_P1
/-- info: 'TwinPPACerts.cl0_om82_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om82_P1
/-- info: 'TwinPPACerts.closed_om82_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om82_P1
/-- info: 'TwinPPACerts.y1_om82_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om82_P1
/-- info: 'TwinPPACerts.y2_om82_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om82_P1
/-- info: 'TwinPPACerts.mlab_om82_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om82_P1
/-- info: 'TwinPPACerts.arg_om82_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om82_P1
/-- info: 'TwinPPACerts.sep_om82_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om82_P1
/-- info: 'TwinPPACerts.n_om75_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om75_P1
/-- info: 'TwinPPACerts.out_om75_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om75_P1
/-- info: 'TwinPPACerts.mem_om75_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om75_P1
/-- info: 'TwinPPACerts.range_om75_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om75_P1
/-- info: 'TwinPPACerts.cl0_om75_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om75_P1
/-- info: 'TwinPPACerts.closed_om75_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om75_P1
/-- info: 'TwinPPACerts.y1_om75_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om75_P1
/-- info: 'TwinPPACerts.y2_om75_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om75_P1
/-- info: 'TwinPPACerts.mlab_om75_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om75_P1
/-- info: 'TwinPPACerts.arg_om75_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om75_P1
/-- info: 'TwinPPACerts.sep_om75_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om75_P1
/-- info: 'TwinPPACerts.n_om219_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om219_P2
/-- info: 'TwinPPACerts.out_om219_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om219_P2
/-- info: 'TwinPPACerts.mem_om219_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om219_P2
/-- info: 'TwinPPACerts.range_om219_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om219_P2
/-- info: 'TwinPPACerts.cl0_om219_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om219_P2
/-- info: 'TwinPPACerts.closed_om219_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om219_P2
/-- info: 'TwinPPACerts.y1_om219_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om219_P2
/-- info: 'TwinPPACerts.y2_om219_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om219_P2
/-- info: 'TwinPPACerts.mlab_om219_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om219_P2
/-- info: 'TwinPPACerts.arg_om219_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om219_P2
/-- info: 'TwinPPACerts.sep_om219_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om219_P2
/-- info: 'TwinPPACerts.n_om135_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om135_P4
/-- info: 'TwinPPACerts.out_om135_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om135_P4
/-- info: 'TwinPPACerts.mem_om135_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om135_P4
/-- info: 'TwinPPACerts.range_om135_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om135_P4
/-- info: 'TwinPPACerts.cl0_om135_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om135_P4
/-- info: 'TwinPPACerts.cl1_om135_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om135_P4
/-- info: 'TwinPPACerts.closed_om135_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om135_P4
/-- info: 'TwinPPACerts.y1_om135_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om135_P4
/-- info: 'TwinPPACerts.y2_om135_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om135_P4
/-- info: 'TwinPPACerts.mlab_om135_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om135_P4
/-- info: 'TwinPPACerts.arg_om135_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om135_P4
/-- info: 'TwinPPACerts.sep_om135_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om135_P4
/-- info: 'TwinPPACerts.n_om198_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om198_P4
/-- info: 'TwinPPACerts.out_om198_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om198_P4
/-- info: 'TwinPPACerts.mem_om198_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om198_P4
/-- info: 'TwinPPACerts.range_om198_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om198_P4
/-- info: 'TwinPPACerts.cl0_om198_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om198_P4
/-- info: 'TwinPPACerts.cl1_om198_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om198_P4
/-- info: 'TwinPPACerts.closed_om198_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om198_P4
/-- info: 'TwinPPACerts.y1_om198_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om198_P4
/-- info: 'TwinPPACerts.y2_om198_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om198_P4
/-- info: 'TwinPPACerts.mlab_om198_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om198_P4
/-- info: 'TwinPPACerts.arg_om198_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om198_P4
/-- info: 'TwinPPACerts.sep_om198_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om198_P4
/-- info: 'TwinPPACerts.n_om188_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om188_P4
/-- info: 'TwinPPACerts.out_om188_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om188_P4
/-- info: 'TwinPPACerts.mem_om188_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om188_P4
/-- info: 'TwinPPACerts.range_om188_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om188_P4
/-- info: 'TwinPPACerts.cl0_om188_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om188_P4
/-- info: 'TwinPPACerts.cl1_om188_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om188_P4
/-- info: 'TwinPPACerts.closed_om188_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om188_P4
/-- info: 'TwinPPACerts.y1_om188_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om188_P4
/-- info: 'TwinPPACerts.y2_om188_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om188_P4
/-- info: 'TwinPPACerts.mlab_om188_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om188_P4
/-- info: 'TwinPPACerts.arg_om188_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om188_P4
/-- info: 'TwinPPACerts.sep_om188_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om188_P4
/-- info: 'TwinPPACerts.n_om120_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om120_P1
/-- info: 'TwinPPACerts.out_om120_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om120_P1
/-- info: 'TwinPPACerts.mem_om120_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om120_P1
/-- info: 'TwinPPACerts.range_om120_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om120_P1
/-- info: 'TwinPPACerts.cl0_om120_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om120_P1
/-- info: 'TwinPPACerts.cl1_om120_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om120_P1
/-- info: 'TwinPPACerts.closed_om120_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om120_P1
/-- info: 'TwinPPACerts.y1_om120_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om120_P1
/-- info: 'TwinPPACerts.y2_om120_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om120_P1
/-- info: 'TwinPPACerts.mlab_om120_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om120_P1
/-- info: 'TwinPPACerts.arg_om120_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om120_P1
/-- info: 'TwinPPACerts.sep_om120_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om120_P1
/-- info: 'TwinPPACerts.n_om85_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om85_P2
/-- info: 'TwinPPACerts.out_om85_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om85_P2
/-- info: 'TwinPPACerts.mem_om85_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om85_P2
/-- info: 'TwinPPACerts.range_om85_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om85_P2
/-- info: 'TwinPPACerts.cl0_om85_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om85_P2
/-- info: 'TwinPPACerts.cl1_om85_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om85_P2
/-- info: 'TwinPPACerts.closed_om85_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om85_P2
/-- info: 'TwinPPACerts.y1_om85_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om85_P2
/-- info: 'TwinPPACerts.y2_om85_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om85_P2
/-- info: 'TwinPPACerts.mlab_om85_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om85_P2
/-- info: 'TwinPPACerts.arg_om85_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om85_P2
/-- info: 'TwinPPACerts.sep_om85_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om85_P2
/-- info: 'TwinPPACerts.n_om62_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om62_P2
/-- info: 'TwinPPACerts.out_om62_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om62_P2
/-- info: 'TwinPPACerts.mem_om62_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om62_P2
/-- info: 'TwinPPACerts.range_om62_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om62_P2
/-- info: 'TwinPPACerts.cl0_om62_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om62_P2
/-- info: 'TwinPPACerts.cl1_om62_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om62_P2
/-- info: 'TwinPPACerts.closed_om62_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om62_P2
/-- info: 'TwinPPACerts.y1_om62_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om62_P2
/-- info: 'TwinPPACerts.y2_om62_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om62_P2
/-- info: 'TwinPPACerts.mlab_om62_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om62_P2
/-- info: 'TwinPPACerts.arg_om62_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om62_P2
/-- info: 'TwinPPACerts.sep_om62_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om62_P2
/-- info: 'TwinPPACerts.n_om143_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om143_P1
/-- info: 'TwinPPACerts.out_om143_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om143_P1
/-- info: 'TwinPPACerts.mem_om143_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om143_P1
/-- info: 'TwinPPACerts.range_om143_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om143_P1
/-- info: 'TwinPPACerts.cl0_om143_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om143_P1
/-- info: 'TwinPPACerts.cl1_om143_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om143_P1
/-- info: 'TwinPPACerts.closed_om143_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om143_P1
/-- info: 'TwinPPACerts.y1_om143_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om143_P1
/-- info: 'TwinPPACerts.y2_om143_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om143_P1
/-- info: 'TwinPPACerts.mlab_om143_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om143_P1
/-- info: 'TwinPPACerts.arg_om143_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om143_P1
/-- info: 'TwinPPACerts.sep_om143_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om143_P1
/-- info: 'TwinPPACerts.n_om213_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om213_P1
/-- info: 'TwinPPACerts.out_om213_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om213_P1
/-- info: 'TwinPPACerts.mem_om213_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om213_P1
/-- info: 'TwinPPACerts.range_om213_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om213_P1
/-- info: 'TwinPPACerts.cl0_om213_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om213_P1
/-- info: 'TwinPPACerts.cl1_om213_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om213_P1
/-- info: 'TwinPPACerts.closed_om213_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om213_P1
/-- info: 'TwinPPACerts.y1_om213_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om213_P1
/-- info: 'TwinPPACerts.y2_om213_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om213_P1
/-- info: 'TwinPPACerts.mlab_om213_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om213_P1
/-- info: 'TwinPPACerts.arg_om213_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om213_P1
/-- info: 'TwinPPACerts.sep_om213_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om213_P1
/-- info: 'TwinPPACerts.n_om135_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om135_P1
/-- info: 'TwinPPACerts.out_om135_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om135_P1
/-- info: 'TwinPPACerts.mem_om135_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om135_P1
/-- info: 'TwinPPACerts.range_om135_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om135_P1
/-- info: 'TwinPPACerts.cl0_om135_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om135_P1
/-- info: 'TwinPPACerts.cl1_om135_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om135_P1
/-- info: 'TwinPPACerts.closed_om135_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om135_P1
/-- info: 'TwinPPACerts.y1_om135_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om135_P1
/-- info: 'TwinPPACerts.y2_om135_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om135_P1
/-- info: 'TwinPPACerts.mlab_om135_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om135_P1
/-- info: 'TwinPPACerts.arg_om135_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om135_P1
/-- info: 'TwinPPACerts.sep_om135_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om135_P1
/-- info: 'TwinPPACerts.n_om198_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om198_P1
/-- info: 'TwinPPACerts.out_om198_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om198_P1
/-- info: 'TwinPPACerts.mem_om198_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om198_P1
/-- info: 'TwinPPACerts.range_om198_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om198_P1
/-- info: 'TwinPPACerts.cl0_om198_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om198_P1
/-- info: 'TwinPPACerts.cl1_om198_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om198_P1
/-- info: 'TwinPPACerts.closed_om198_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om198_P1
/-- info: 'TwinPPACerts.y1_om198_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om198_P1
/-- info: 'TwinPPACerts.y2_om198_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om198_P1
/-- info: 'TwinPPACerts.mlab_om198_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om198_P1
/-- info: 'TwinPPACerts.arg_om198_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om198_P1
/-- info: 'TwinPPACerts.sep_om198_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om198_P1
/-- info: 'TwinPPACerts.n_om188_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om188_P1
/-- info: 'TwinPPACerts.out_om188_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om188_P1
/-- info: 'TwinPPACerts.mem_om188_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om188_P1
/-- info: 'TwinPPACerts.range_om188_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om188_P1
/-- info: 'TwinPPACerts.cl0_om188_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om188_P1
/-- info: 'TwinPPACerts.cl1_om188_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om188_P1
/-- info: 'TwinPPACerts.closed_om188_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om188_P1
/-- info: 'TwinPPACerts.y1_om188_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om188_P1
/-- info: 'TwinPPACerts.y2_om188_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om188_P1
/-- info: 'TwinPPACerts.mlab_om188_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om188_P1
/-- info: 'TwinPPACerts.arg_om188_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om188_P1
/-- info: 'TwinPPACerts.sep_om188_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om188_P1
/-- info: 'TwinPPACerts.n_om220_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om220_P2
/-- info: 'TwinPPACerts.out_om220_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om220_P2
/-- info: 'TwinPPACerts.mem_om220_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om220_P2
/-- info: 'TwinPPACerts.range_om220_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om220_P2
/-- info: 'TwinPPACerts.cl0_om220_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om220_P2
/-- info: 'TwinPPACerts.cl1_om220_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om220_P2
/-- info: 'TwinPPACerts.closed_om220_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om220_P2
/-- info: 'TwinPPACerts.y1_om220_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om220_P2
/-- info: 'TwinPPACerts.y2_om220_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om220_P2
/-- info: 'TwinPPACerts.mlab_om220_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om220_P2
/-- info: 'TwinPPACerts.arg_om220_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om220_P2
/-- info: 'TwinPPACerts.sep_om220_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om220_P2
/-- info: 'TwinPPACerts.n_om221_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om221_P2
/-- info: 'TwinPPACerts.out_om221_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om221_P2
/-- info: 'TwinPPACerts.mem_om221_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om221_P2
/-- info: 'TwinPPACerts.range_om221_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om221_P2
/-- info: 'TwinPPACerts.cl0_om221_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om221_P2
/-- info: 'TwinPPACerts.cl1_om221_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om221_P2
/-- info: 'TwinPPACerts.closed_om221_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om221_P2
/-- info: 'TwinPPACerts.y1_om221_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om221_P2
/-- info: 'TwinPPACerts.y2_om221_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om221_P2
/-- info: 'TwinPPACerts.mlab_om221_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om221_P2
/-- info: 'TwinPPACerts.arg_om221_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om221_P2
/-- info: 'TwinPPACerts.sep_om221_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om221_P2
/-- info: 'TwinPPACerts.n_om222_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om222_P2
/-- info: 'TwinPPACerts.out_om222_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om222_P2
/-- info: 'TwinPPACerts.mem_om222_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om222_P2
/-- info: 'TwinPPACerts.range_om222_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om222_P2
/-- info: 'TwinPPACerts.cl0_om222_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om222_P2
/-- info: 'TwinPPACerts.cl1_om222_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om222_P2
/-- info: 'TwinPPACerts.closed_om222_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om222_P2
/-- info: 'TwinPPACerts.y1_om222_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om222_P2
/-- info: 'TwinPPACerts.y2_om222_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om222_P2
/-- info: 'TwinPPACerts.mlab_om222_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om222_P2
/-- info: 'TwinPPACerts.arg_om222_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om222_P2
/-- info: 'TwinPPACerts.sep_om222_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om222_P2
/-- info: 'TwinPPACerts.n_om211_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om211_P1
/-- info: 'TwinPPACerts.out_om211_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om211_P1
/-- info: 'TwinPPACerts.mem_om211_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om211_P1
/-- info: 'TwinPPACerts.range_om211_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om211_P1
/-- info: 'TwinPPACerts.cl0_om211_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om211_P1
/-- info: 'TwinPPACerts.cl1_om211_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om211_P1
/-- info: 'TwinPPACerts.closed_om211_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om211_P1
/-- info: 'TwinPPACerts.y1_om211_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om211_P1
/-- info: 'TwinPPACerts.y2_om211_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om211_P1
/-- info: 'TwinPPACerts.mlab_om211_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om211_P1
/-- info: 'TwinPPACerts.arg_om211_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om211_P1
/-- info: 'TwinPPACerts.sep_om211_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om211_P1
/-- info: 'TwinPPACerts.n_om117_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om117_P1
/-- info: 'TwinPPACerts.out_om117_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om117_P1
/-- info: 'TwinPPACerts.mem_om117_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om117_P1
/-- info: 'TwinPPACerts.range_om117_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om117_P1
/-- info: 'TwinPPACerts.cl0_om117_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om117_P1
/-- info: 'TwinPPACerts.cl1_om117_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om117_P1
/-- info: 'TwinPPACerts.closed_om117_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om117_P1
/-- info: 'TwinPPACerts.y1_om117_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om117_P1
/-- info: 'TwinPPACerts.y2_om117_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om117_P1
/-- info: 'TwinPPACerts.mlab_om117_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om117_P1
/-- info: 'TwinPPACerts.arg_om117_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om117_P1
/-- info: 'TwinPPACerts.sep_om117_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om117_P1
/-- info: 'TwinPPACerts.n_om218_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om218_P2
/-- info: 'TwinPPACerts.out_om218_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om218_P2
/-- info: 'TwinPPACerts.mem_om218_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om218_P2
/-- info: 'TwinPPACerts.range_om218_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om218_P2
/-- info: 'TwinPPACerts.cl0_om218_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om218_P2
/-- info: 'TwinPPACerts.cl1_om218_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om218_P2
/-- info: 'TwinPPACerts.closed_om218_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om218_P2
/-- info: 'TwinPPACerts.y1_om218_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om218_P2
/-- info: 'TwinPPACerts.y2_om218_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om218_P2
/-- info: 'TwinPPACerts.mlab_om218_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om218_P2
/-- info: 'TwinPPACerts.arg_om218_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om218_P2
/-- info: 'TwinPPACerts.sep_om218_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om218_P2
/-- info: 'TwinPPACerts.n_om85_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om85_P4
/-- info: 'TwinPPACerts.out_om85_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om85_P4
/-- info: 'TwinPPACerts.mem_om85_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om85_P4
/-- info: 'TwinPPACerts.range_om85_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om85_P4
/-- info: 'TwinPPACerts.cl0_om85_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om85_P4
/-- info: 'TwinPPACerts.cl1_om85_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om85_P4
/-- info: 'TwinPPACerts.closed_om85_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om85_P4
/-- info: 'TwinPPACerts.y1_om85_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om85_P4
/-- info: 'TwinPPACerts.y2_om85_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om85_P4
/-- info: 'TwinPPACerts.mlab_om85_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om85_P4
/-- info: 'TwinPPACerts.arg_om85_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om85_P4
/-- info: 'TwinPPACerts.sep_om85_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om85_P4
/-- info: 'TwinPPACerts.n_om62_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om62_P4
/-- info: 'TwinPPACerts.out_om62_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om62_P4
/-- info: 'TwinPPACerts.mem_om62_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om62_P4
/-- info: 'TwinPPACerts.range_om62_P4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om62_P4
/-- info: 'TwinPPACerts.cl0_om62_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om62_P4
/-- info: 'TwinPPACerts.cl1_om62_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om62_P4
/-- info: 'TwinPPACerts.closed_om62_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om62_P4
/-- info: 'TwinPPACerts.y1_om62_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om62_P4
/-- info: 'TwinPPACerts.y2_om62_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om62_P4
/-- info: 'TwinPPACerts.mlab_om62_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om62_P4
/-- info: 'TwinPPACerts.arg_om62_P4' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om62_P4
/-- info: 'TwinPPACerts.sep_om62_P4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om62_P4
/-- info: 'TwinPPACerts.n_om223_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om223_P2
/-- info: 'TwinPPACerts.out_om223_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om223_P2
/-- info: 'TwinPPACerts.mem_om223_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om223_P2
/-- info: 'TwinPPACerts.range_om223_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om223_P2
/-- info: 'TwinPPACerts.cl0_om223_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om223_P2
/-- info: 'TwinPPACerts.cl1_om223_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om223_P2
/-- info: 'TwinPPACerts.closed_om223_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om223_P2
/-- info: 'TwinPPACerts.y1_om223_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om223_P2
/-- info: 'TwinPPACerts.y2_om223_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om223_P2
/-- info: 'TwinPPACerts.mlab_om223_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om223_P2
/-- info: 'TwinPPACerts.arg_om223_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om223_P2
/-- info: 'TwinPPACerts.sep_om223_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om223_P2
/-- info: 'TwinPPACerts.n_om28_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om28_P2
/-- info: 'TwinPPACerts.out_om28_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om28_P2
/-- info: 'TwinPPACerts.mem_om28_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om28_P2
/-- info: 'TwinPPACerts.range_om28_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om28_P2
/-- info: 'TwinPPACerts.cl0_om28_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om28_P2
/-- info: 'TwinPPACerts.cl1_om28_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om28_P2
/-- info: 'TwinPPACerts.closed_om28_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om28_P2
/-- info: 'TwinPPACerts.y1_om28_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om28_P2
/-- info: 'TwinPPACerts.y2_om28_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om28_P2
/-- info: 'TwinPPACerts.mlab_om28_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om28_P2
/-- info: 'TwinPPACerts.arg_om28_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om28_P2
/-- info: 'TwinPPACerts.sep_om28_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om28_P2
/-- info: 'TwinPPACerts.n_om23_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om23_P2
/-- info: 'TwinPPACerts.out_om23_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om23_P2
/-- info: 'TwinPPACerts.mem_om23_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om23_P2
/-- info: 'TwinPPACerts.range_om23_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om23_P2
/-- info: 'TwinPPACerts.cl0_om23_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om23_P2
/-- info: 'TwinPPACerts.cl1_om23_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om23_P2
/-- info: 'TwinPPACerts.closed_om23_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om23_P2
/-- info: 'TwinPPACerts.y1_om23_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om23_P2
/-- info: 'TwinPPACerts.y2_om23_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om23_P2
/-- info: 'TwinPPACerts.mlab_om23_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om23_P2
/-- info: 'TwinPPACerts.arg_om23_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om23_P2
/-- info: 'TwinPPACerts.sep_om23_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om23_P2
/-- info: 'TwinPPACerts.n_om17_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om17_P2
/-- info: 'TwinPPACerts.out_om17_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om17_P2
/-- info: 'TwinPPACerts.mem_om17_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om17_P2
/-- info: 'TwinPPACerts.range_om17_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om17_P2
/-- info: 'TwinPPACerts.cl0_om17_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om17_P2
/-- info: 'TwinPPACerts.cl1_om17_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om17_P2
/-- info: 'TwinPPACerts.closed_om17_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om17_P2
/-- info: 'TwinPPACerts.y1_om17_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om17_P2
/-- info: 'TwinPPACerts.y2_om17_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om17_P2
/-- info: 'TwinPPACerts.mlab_om17_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om17_P2
/-- info: 'TwinPPACerts.arg_om17_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om17_P2
/-- info: 'TwinPPACerts.sep_om17_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om17_P2
/-- info: 'TwinPPACerts.n_om80_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om80_P2
/-- info: 'TwinPPACerts.out_om80_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om80_P2
/-- info: 'TwinPPACerts.mem_om80_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om80_P2
/-- info: 'TwinPPACerts.range_om80_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om80_P2
/-- info: 'TwinPPACerts.cl0_om80_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om80_P2
/-- info: 'TwinPPACerts.cl1_om80_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om80_P2
/-- info: 'TwinPPACerts.closed_om80_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om80_P2
/-- info: 'TwinPPACerts.y1_om80_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om80_P2
/-- info: 'TwinPPACerts.y2_om80_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om80_P2
/-- info: 'TwinPPACerts.mlab_om80_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om80_P2
/-- info: 'TwinPPACerts.arg_om80_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om80_P2
/-- info: 'TwinPPACerts.sep_om80_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om80_P2
/-- info: 'TwinPPACerts.n_om41_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om41_P2
/-- info: 'TwinPPACerts.out_om41_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om41_P2
/-- info: 'TwinPPACerts.mem_om41_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om41_P2
/-- info: 'TwinPPACerts.range_om41_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om41_P2
/-- info: 'TwinPPACerts.cl0_om41_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om41_P2
/-- info: 'TwinPPACerts.cl1_om41_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om41_P2
/-- info: 'TwinPPACerts.closed_om41_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om41_P2
/-- info: 'TwinPPACerts.y1_om41_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om41_P2
/-- info: 'TwinPPACerts.y2_om41_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om41_P2
/-- info: 'TwinPPACerts.mlab_om41_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om41_P2
/-- info: 'TwinPPACerts.arg_om41_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om41_P2
/-- info: 'TwinPPACerts.sep_om41_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om41_P2
/-- info: 'TwinPPACerts.n_om132_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om132_P2
/-- info: 'TwinPPACerts.out_om132_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om132_P2
/-- info: 'TwinPPACerts.mem_om132_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om132_P2
/-- info: 'TwinPPACerts.range_om132_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om132_P2
/-- info: 'TwinPPACerts.cl0_om132_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om132_P2
/-- info: 'TwinPPACerts.cl1_om132_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om132_P2
/-- info: 'TwinPPACerts.closed_om132_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om132_P2
/-- info: 'TwinPPACerts.y1_om132_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om132_P2
/-- info: 'TwinPPACerts.y2_om132_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om132_P2
/-- info: 'TwinPPACerts.mlab_om132_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om132_P2
/-- info: 'TwinPPACerts.arg_om132_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om132_P2
/-- info: 'TwinPPACerts.sep_om132_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om132_P2
/-- info: 'TwinPPACerts.n_om85_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om85_P1
/-- info: 'TwinPPACerts.out_om85_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om85_P1
/-- info: 'TwinPPACerts.mem_om85_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om85_P1
/-- info: 'TwinPPACerts.range_om85_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om85_P1
/-- info: 'TwinPPACerts.cl0_om85_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om85_P1
/-- info: 'TwinPPACerts.cl1_om85_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om85_P1
/-- info: 'TwinPPACerts.cl2_om85_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om85_P1
/-- info: 'TwinPPACerts.closed_om85_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om85_P1
/-- info: 'TwinPPACerts.y1_om85_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om85_P1
/-- info: 'TwinPPACerts.y2_om85_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om85_P1
/-- info: 'TwinPPACerts.mlab_om85_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om85_P1
/-- info: 'TwinPPACerts.arg_om85_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om85_P1
/-- info: 'TwinPPACerts.sep_om85_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om85_P1
/-- info: 'TwinPPACerts.n_om62_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om62_P1
/-- info: 'TwinPPACerts.out_om62_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om62_P1
/-- info: 'TwinPPACerts.mem_om62_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om62_P1
/-- info: 'TwinPPACerts.range_om62_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om62_P1
/-- info: 'TwinPPACerts.cl0_om62_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om62_P1
/-- info: 'TwinPPACerts.cl1_om62_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om62_P1
/-- info: 'TwinPPACerts.cl2_om62_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om62_P1
/-- info: 'TwinPPACerts.closed_om62_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om62_P1
/-- info: 'TwinPPACerts.y1_om62_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om62_P1
/-- info: 'TwinPPACerts.y2_om62_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om62_P1
/-- info: 'TwinPPACerts.mlab_om62_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om62_P1
/-- info: 'TwinPPACerts.arg_om62_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om62_P1
/-- info: 'TwinPPACerts.sep_om62_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om62_P1
/-- info: 'TwinPPACerts.n_om111_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om111_P2
/-- info: 'TwinPPACerts.out_om111_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om111_P2
/-- info: 'TwinPPACerts.mem_om111_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om111_P2
/-- info: 'TwinPPACerts.range_om111_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om111_P2
/-- info: 'TwinPPACerts.cl0_om111_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om111_P2
/-- info: 'TwinPPACerts.cl1_om111_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om111_P2
/-- info: 'TwinPPACerts.closed_om111_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om111_P2
/-- info: 'TwinPPACerts.y1_om111_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om111_P2
/-- info: 'TwinPPACerts.y2_om111_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om111_P2
/-- info: 'TwinPPACerts.mlab_om111_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om111_P2
/-- info: 'TwinPPACerts.arg_om111_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om111_P2
/-- info: 'TwinPPACerts.sep_om111_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om111_P2
/-- info: 'TwinPPACerts.n_om112_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om112_P2
/-- info: 'TwinPPACerts.out_om112_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om112_P2
/-- info: 'TwinPPACerts.mem_om112_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om112_P2
/-- info: 'TwinPPACerts.range_om112_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om112_P2
/-- info: 'TwinPPACerts.cl0_om112_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om112_P2
/-- info: 'TwinPPACerts.cl1_om112_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om112_P2
/-- info: 'TwinPPACerts.closed_om112_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om112_P2
/-- info: 'TwinPPACerts.y1_om112_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om112_P2
/-- info: 'TwinPPACerts.y2_om112_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om112_P2
/-- info: 'TwinPPACerts.mlab_om112_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om112_P2
/-- info: 'TwinPPACerts.arg_om112_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om112_P2
/-- info: 'TwinPPACerts.sep_om112_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om112_P2
/-- info: 'TwinPPACerts.n_om61_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om61_P2
/-- info: 'TwinPPACerts.out_om61_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om61_P2
/-- info: 'TwinPPACerts.mem_om61_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om61_P2
/-- info: 'TwinPPACerts.range_om61_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om61_P2
/-- info: 'TwinPPACerts.cl0_om61_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om61_P2
/-- info: 'TwinPPACerts.cl1_om61_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om61_P2
/-- info: 'TwinPPACerts.closed_om61_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om61_P2
/-- info: 'TwinPPACerts.y1_om61_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om61_P2
/-- info: 'TwinPPACerts.y2_om61_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om61_P2
/-- info: 'TwinPPACerts.mlab_om61_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om61_P2
/-- info: 'TwinPPACerts.arg_om61_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om61_P2
/-- info: 'TwinPPACerts.sep_om61_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om61_P2
/-- info: 'TwinPPACerts.n_om56_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om56_P2
/-- info: 'TwinPPACerts.out_om56_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om56_P2
/-- info: 'TwinPPACerts.mem_om56_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om56_P2
/-- info: 'TwinPPACerts.range_om56_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om56_P2
/-- info: 'TwinPPACerts.cl0_om56_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om56_P2
/-- info: 'TwinPPACerts.cl1_om56_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om56_P2
/-- info: 'TwinPPACerts.closed_om56_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om56_P2
/-- info: 'TwinPPACerts.y1_om56_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om56_P2
/-- info: 'TwinPPACerts.y2_om56_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om56_P2
/-- info: 'TwinPPACerts.mlab_om56_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om56_P2
/-- info: 'TwinPPACerts.arg_om56_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om56_P2
/-- info: 'TwinPPACerts.sep_om56_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om56_P2
/-- info: 'TwinPPACerts.n_om110_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om110_P2
/-- info: 'TwinPPACerts.out_om110_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om110_P2
/-- info: 'TwinPPACerts.mem_om110_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om110_P2
/-- info: 'TwinPPACerts.range_om110_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om110_P2
/-- info: 'TwinPPACerts.cl0_om110_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om110_P2
/-- info: 'TwinPPACerts.cl1_om110_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om110_P2
/-- info: 'TwinPPACerts.closed_om110_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om110_P2
/-- info: 'TwinPPACerts.y1_om110_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om110_P2
/-- info: 'TwinPPACerts.y2_om110_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om110_P2
/-- info: 'TwinPPACerts.mlab_om110_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om110_P2
/-- info: 'TwinPPACerts.arg_om110_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om110_P2
/-- info: 'TwinPPACerts.sep_om110_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om110_P2
/-- info: 'TwinPPACerts.n_om113_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om113_P2
/-- info: 'TwinPPACerts.out_om113_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om113_P2
/-- info: 'TwinPPACerts.mem_om113_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om113_P2
/-- info: 'TwinPPACerts.range_om113_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om113_P2
/-- info: 'TwinPPACerts.cl0_om113_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om113_P2
/-- info: 'TwinPPACerts.cl1_om113_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om113_P2
/-- info: 'TwinPPACerts.cl2_om113_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om113_P2
/-- info: 'TwinPPACerts.closed_om113_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om113_P2
/-- info: 'TwinPPACerts.y1_om113_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om113_P2
/-- info: 'TwinPPACerts.y2_om113_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om113_P2
/-- info: 'TwinPPACerts.mlab_om113_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om113_P2
/-- info: 'TwinPPACerts.arg_om113_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om113_P2
/-- info: 'TwinPPACerts.sep_om113_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om113_P2
/-- info: 'TwinPPACerts.n_om114_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om114_P2
/-- info: 'TwinPPACerts.out_om114_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om114_P2
/-- info: 'TwinPPACerts.mem_om114_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om114_P2
/-- info: 'TwinPPACerts.range_om114_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om114_P2
/-- info: 'TwinPPACerts.cl0_om114_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om114_P2
/-- info: 'TwinPPACerts.cl1_om114_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om114_P2
/-- info: 'TwinPPACerts.cl2_om114_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om114_P2
/-- info: 'TwinPPACerts.closed_om114_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om114_P2
/-- info: 'TwinPPACerts.y1_om114_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om114_P2
/-- info: 'TwinPPACerts.y2_om114_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om114_P2
/-- info: 'TwinPPACerts.mlab_om114_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om114_P2
/-- info: 'TwinPPACerts.arg_om114_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om114_P2
/-- info: 'TwinPPACerts.sep_om114_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om114_P2
/-- info: 'TwinPPACerts.n_om115_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om115_P2
/-- info: 'TwinPPACerts.out_om115_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om115_P2
/-- info: 'TwinPPACerts.mem_om115_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om115_P2
/-- info: 'TwinPPACerts.range_om115_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om115_P2
/-- info: 'TwinPPACerts.cl0_om115_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om115_P2
/-- info: 'TwinPPACerts.cl1_om115_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om115_P2
/-- info: 'TwinPPACerts.cl2_om115_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om115_P2
/-- info: 'TwinPPACerts.closed_om115_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om115_P2
/-- info: 'TwinPPACerts.y1_om115_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om115_P2
/-- info: 'TwinPPACerts.y2_om115_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om115_P2
/-- info: 'TwinPPACerts.mlab_om115_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om115_P2
/-- info: 'TwinPPACerts.arg_om115_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om115_P2
/-- info: 'TwinPPACerts.sep_om115_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om115_P2
/-- info: 'TwinPPACerts.n_om60_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om60_P2
/-- info: 'TwinPPACerts.out_om60_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om60_P2
/-- info: 'TwinPPACerts.mem_om60_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om60_P2
/-- info: 'TwinPPACerts.range_om60_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om60_P2
/-- info: 'TwinPPACerts.cl0_om60_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om60_P2
/-- info: 'TwinPPACerts.cl1_om60_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om60_P2
/-- info: 'TwinPPACerts.cl2_om60_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om60_P2
/-- info: 'TwinPPACerts.closed_om60_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om60_P2
/-- info: 'TwinPPACerts.y1_om60_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om60_P2
/-- info: 'TwinPPACerts.y2_om60_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om60_P2
/-- info: 'TwinPPACerts.mlab_om60_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om60_P2
/-- info: 'TwinPPACerts.arg_om60_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om60_P2
/-- info: 'TwinPPACerts.sep_om60_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om60_P2
/-- info: 'TwinPPACerts.n_om191_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om191_P2
/-- info: 'TwinPPACerts.out_om191_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om191_P2
/-- info: 'TwinPPACerts.mem_om191_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om191_P2
/-- info: 'TwinPPACerts.range_om191_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om191_P2
/-- info: 'TwinPPACerts.cl0_om191_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om191_P2
/-- info: 'TwinPPACerts.cl1_om191_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om191_P2
/-- info: 'TwinPPACerts.cl2_om191_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om191_P2
/-- info: 'TwinPPACerts.closed_om191_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om191_P2
/-- info: 'TwinPPACerts.y1_om191_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om191_P2
/-- info: 'TwinPPACerts.y2_om191_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om191_P2
/-- info: 'TwinPPACerts.mlab_om191_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om191_P2
/-- info: 'TwinPPACerts.arg_om191_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om191_P2
/-- info: 'TwinPPACerts.sep_om191_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om191_P2
/-- info: 'TwinPPACerts.n_om192_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om192_P2
/-- info: 'TwinPPACerts.out_om192_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om192_P2
/-- info: 'TwinPPACerts.mem_om192_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om192_P2
/-- info: 'TwinPPACerts.range_om192_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om192_P2
/-- info: 'TwinPPACerts.cl0_om192_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om192_P2
/-- info: 'TwinPPACerts.cl1_om192_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om192_P2
/-- info: 'TwinPPACerts.cl2_om192_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om192_P2
/-- info: 'TwinPPACerts.closed_om192_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om192_P2
/-- info: 'TwinPPACerts.y1_om192_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om192_P2
/-- info: 'TwinPPACerts.y2_om192_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om192_P2
/-- info: 'TwinPPACerts.mlab_om192_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om192_P2
/-- info: 'TwinPPACerts.arg_om192_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om192_P2
/-- info: 'TwinPPACerts.sep_om192_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om192_P2
/-- info: 'TwinPPACerts.n_om140_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om140_P2
/-- info: 'TwinPPACerts.out_om140_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om140_P2
/-- info: 'TwinPPACerts.mem_om140_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om140_P2
/-- info: 'TwinPPACerts.range_om140_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om140_P2
/-- info: 'TwinPPACerts.cl0_om140_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om140_P2
/-- info: 'TwinPPACerts.cl1_om140_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om140_P2
/-- info: 'TwinPPACerts.cl2_om140_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om140_P2
/-- info: 'TwinPPACerts.closed_om140_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om140_P2
/-- info: 'TwinPPACerts.y1_om140_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om140_P2
/-- info: 'TwinPPACerts.y2_om140_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om140_P2
/-- info: 'TwinPPACerts.mlab_om140_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om140_P2
/-- info: 'TwinPPACerts.arg_om140_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om140_P2
/-- info: 'TwinPPACerts.sep_om140_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om140_P2
/-- info: 'TwinPPACerts.n_om27_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om27_P2
/-- info: 'TwinPPACerts.out_om27_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om27_P2
/-- info: 'TwinPPACerts.mem_om27_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om27_P2
/-- info: 'TwinPPACerts.range_om27_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om27_P2
/-- info: 'TwinPPACerts.cl0_om27_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om27_P2
/-- info: 'TwinPPACerts.cl1_om27_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om27_P2
/-- info: 'TwinPPACerts.cl2_om27_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om27_P2
/-- info: 'TwinPPACerts.closed_om27_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om27_P2
/-- info: 'TwinPPACerts.y1_om27_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om27_P2
/-- info: 'TwinPPACerts.y2_om27_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om27_P2
/-- info: 'TwinPPACerts.mlab_om27_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om27_P2
/-- info: 'TwinPPACerts.arg_om27_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om27_P2
/-- info: 'TwinPPACerts.sep_om27_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om27_P2
/-- info: 'TwinPPACerts.n_om58_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om58_P2
/-- info: 'TwinPPACerts.out_om58_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om58_P2
/-- info: 'TwinPPACerts.mem_om58_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om58_P2
/-- info: 'TwinPPACerts.range_om58_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om58_P2
/-- info: 'TwinPPACerts.cl0_om58_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om58_P2
/-- info: 'TwinPPACerts.cl1_om58_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om58_P2
/-- info: 'TwinPPACerts.cl2_om58_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om58_P2
/-- info: 'TwinPPACerts.closed_om58_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om58_P2
/-- info: 'TwinPPACerts.y1_om58_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om58_P2
/-- info: 'TwinPPACerts.y2_om58_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om58_P2
/-- info: 'TwinPPACerts.mlab_om58_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om58_P2
/-- info: 'TwinPPACerts.arg_om58_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om58_P2
/-- info: 'TwinPPACerts.sep_om58_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om58_P2
/-- info: 'TwinPPACerts.n_om57_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om57_P2
/-- info: 'TwinPPACerts.out_om57_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om57_P2
/-- info: 'TwinPPACerts.mem_om57_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om57_P2
/-- info: 'TwinPPACerts.range_om57_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om57_P2
/-- info: 'TwinPPACerts.cl0_om57_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om57_P2
/-- info: 'TwinPPACerts.cl1_om57_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om57_P2
/-- info: 'TwinPPACerts.cl2_om57_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om57_P2
/-- info: 'TwinPPACerts.closed_om57_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om57_P2
/-- info: 'TwinPPACerts.y1_om57_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om57_P2
/-- info: 'TwinPPACerts.y2_om57_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om57_P2
/-- info: 'TwinPPACerts.mlab_om57_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om57_P2
/-- info: 'TwinPPACerts.arg_om57_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om57_P2
/-- info: 'TwinPPACerts.sep_om57_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om57_P2
/-- info: 'TwinPPACerts.n_om59_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om59_P2
/-- info: 'TwinPPACerts.out_om59_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om59_P2
/-- info: 'TwinPPACerts.mem_om59_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om59_P2
/-- info: 'TwinPPACerts.range_om59_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om59_P2
/-- info: 'TwinPPACerts.cl0_om59_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om59_P2
/-- info: 'TwinPPACerts.cl1_om59_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om59_P2
/-- info: 'TwinPPACerts.cl2_om59_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om59_P2
/-- info: 'TwinPPACerts.closed_om59_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om59_P2
/-- info: 'TwinPPACerts.y1_om59_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om59_P2
/-- info: 'TwinPPACerts.y2_om59_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om59_P2
/-- info: 'TwinPPACerts.mlab_om59_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om59_P2
/-- info: 'TwinPPACerts.arg_om59_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om59_P2
/-- info: 'TwinPPACerts.sep_om59_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om59_P2
/-- info: 'TwinPPACerts.n_om190_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om190_P2
/-- info: 'TwinPPACerts.out_om190_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om190_P2
/-- info: 'TwinPPACerts.mem_om190_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om190_P2
/-- info: 'TwinPPACerts.range_om190_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om190_P2
/-- info: 'TwinPPACerts.cl0_om190_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om190_P2
/-- info: 'TwinPPACerts.cl1_om190_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om190_P2
/-- info: 'TwinPPACerts.cl2_om190_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om190_P2
/-- info: 'TwinPPACerts.closed_om190_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om190_P2
/-- info: 'TwinPPACerts.y1_om190_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om190_P2
/-- info: 'TwinPPACerts.y2_om190_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om190_P2
/-- info: 'TwinPPACerts.mlab_om190_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om190_P2
/-- info: 'TwinPPACerts.arg_om190_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om190_P2
/-- info: 'TwinPPACerts.sep_om190_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om190_P2
/-- info: 'TwinPPACerts.n_om91_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om91_P2
/-- info: 'TwinPPACerts.out_om91_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om91_P2
/-- info: 'TwinPPACerts.mem_om91_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om91_P2
/-- info: 'TwinPPACerts.range_om91_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om91_P2
/-- info: 'TwinPPACerts.cl0_om91_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om91_P2
/-- info: 'TwinPPACerts.cl1_om91_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om91_P2
/-- info: 'TwinPPACerts.cl2_om91_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om91_P2
/-- info: 'TwinPPACerts.closed_om91_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om91_P2
/-- info: 'TwinPPACerts.y1_om91_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om91_P2
/-- info: 'TwinPPACerts.y2_om91_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om91_P2
/-- info: 'TwinPPACerts.mlab_om91_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om91_P2
/-- info: 'TwinPPACerts.arg_om91_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om91_P2
/-- info: 'TwinPPACerts.sep_om91_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om91_P2
/-- info: 'TwinPPACerts.n_om166_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om166_P2
/-- info: 'TwinPPACerts.out_om166_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om166_P2
/-- info: 'TwinPPACerts.mem_om166_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om166_P2
/-- info: 'TwinPPACerts.range_om166_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om166_P2
/-- info: 'TwinPPACerts.cl0_om166_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om166_P2
/-- info: 'TwinPPACerts.cl1_om166_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om166_P2
/-- info: 'TwinPPACerts.closed_om166_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om166_P2
/-- info: 'TwinPPACerts.y1_om166_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om166_P2
/-- info: 'TwinPPACerts.y2_om166_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om166_P2
/-- info: 'TwinPPACerts.mlab_om166_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om166_P2
/-- info: 'TwinPPACerts.arg_om166_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om166_P2
/-- info: 'TwinPPACerts.sep_om166_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om166_P2
/-- info: 'TwinPPACerts.n_om167_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om167_P2
/-- info: 'TwinPPACerts.out_om167_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om167_P2
/-- info: 'TwinPPACerts.mem_om167_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om167_P2
/-- info: 'TwinPPACerts.range_om167_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om167_P2
/-- info: 'TwinPPACerts.cl0_om167_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om167_P2
/-- info: 'TwinPPACerts.cl1_om167_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om167_P2
/-- info: 'TwinPPACerts.closed_om167_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om167_P2
/-- info: 'TwinPPACerts.y1_om167_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om167_P2
/-- info: 'TwinPPACerts.y2_om167_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om167_P2
/-- info: 'TwinPPACerts.mlab_om167_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om167_P2
/-- info: 'TwinPPACerts.arg_om167_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om167_P2
/-- info: 'TwinPPACerts.sep_om167_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om167_P2
/-- info: 'TwinPPACerts.n_om89_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om89_P2
/-- info: 'TwinPPACerts.out_om89_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om89_P2
/-- info: 'TwinPPACerts.mem_om89_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om89_P2
/-- info: 'TwinPPACerts.range_om89_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om89_P2
/-- info: 'TwinPPACerts.cl0_om89_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om89_P2
/-- info: 'TwinPPACerts.cl1_om89_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om89_P2
/-- info: 'TwinPPACerts.cl2_om89_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om89_P2
/-- info: 'TwinPPACerts.closed_om89_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om89_P2
/-- info: 'TwinPPACerts.y1_om89_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om89_P2
/-- info: 'TwinPPACerts.y2_om89_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om89_P2
/-- info: 'TwinPPACerts.mlab_om89_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om89_P2
/-- info: 'TwinPPACerts.arg_om89_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om89_P2
/-- info: 'TwinPPACerts.sep_om89_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om89_P2
/-- info: 'TwinPPACerts.n_om19_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om19_P2
/-- info: 'TwinPPACerts.out_om19_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om19_P2
/-- info: 'TwinPPACerts.mem_om19_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om19_P2
/-- info: 'TwinPPACerts.range_om19_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om19_P2
/-- info: 'TwinPPACerts.cl0_om19_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om19_P2
/-- info: 'TwinPPACerts.cl1_om19_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om19_P2
/-- info: 'TwinPPACerts.cl2_om19_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om19_P2
/-- info: 'TwinPPACerts.cl3_om19_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om19_P2
/-- info: 'TwinPPACerts.closed_om19_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om19_P2
/-- info: 'TwinPPACerts.y1_om19_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om19_P2
/-- info: 'TwinPPACerts.y2_om19_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om19_P2
/-- info: 'TwinPPACerts.mlab_om19_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om19_P2
/-- info: 'TwinPPACerts.arg_om19_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om19_P2
/-- info: 'TwinPPACerts.sep_om19_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om19_P2
/-- info: 'TwinPPACerts.n_om163_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om163_P2
/-- info: 'TwinPPACerts.out_om163_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om163_P2
/-- info: 'TwinPPACerts.mem_om163_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om163_P2
/-- info: 'TwinPPACerts.range_om163_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om163_P2
/-- info: 'TwinPPACerts.cl0_om163_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om163_P2
/-- info: 'TwinPPACerts.cl1_om163_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om163_P2
/-- info: 'TwinPPACerts.cl2_om163_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om163_P2
/-- info: 'TwinPPACerts.closed_om163_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om163_P2
/-- info: 'TwinPPACerts.y1_om163_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om163_P2
/-- info: 'TwinPPACerts.y2_om163_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om163_P2
/-- info: 'TwinPPACerts.mlab_om163_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om163_P2
/-- info: 'TwinPPACerts.arg_om163_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om163_P2
/-- info: 'TwinPPACerts.sep_om163_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om163_P2
/-- info: 'TwinPPACerts.n_om80_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om80_P1
/-- info: 'TwinPPACerts.out_om80_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om80_P1
/-- info: 'TwinPPACerts.mem_om80_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om80_P1
/-- info: 'TwinPPACerts.range_om80_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om80_P1
/-- info: 'TwinPPACerts.cl0_om80_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om80_P1
/-- info: 'TwinPPACerts.cl1_om80_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om80_P1
/-- info: 'TwinPPACerts.cl2_om80_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om80_P1
/-- info: 'TwinPPACerts.closed_om80_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om80_P1
/-- info: 'TwinPPACerts.y1_om80_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om80_P1
/-- info: 'TwinPPACerts.y2_om80_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om80_P1
/-- info: 'TwinPPACerts.mlab_om80_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om80_P1
/-- info: 'TwinPPACerts.arg_om80_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om80_P1
/-- info: 'TwinPPACerts.sep_om80_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om80_P1
/-- info: 'TwinPPACerts.n_om134_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om134_P2
/-- info: 'TwinPPACerts.out_om134_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om134_P2
/-- info: 'TwinPPACerts.mem_om134_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om134_P2
/-- info: 'TwinPPACerts.range_om134_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om134_P2
/-- info: 'TwinPPACerts.cl0_om134_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om134_P2
/-- info: 'TwinPPACerts.cl1_om134_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om134_P2
/-- info: 'TwinPPACerts.cl2_om134_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om134_P2
/-- info: 'TwinPPACerts.cl3_om134_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om134_P2
/-- info: 'TwinPPACerts.closed_om134_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om134_P2
/-- info: 'TwinPPACerts.y1_om134_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om134_P2
/-- info: 'TwinPPACerts.y2_om134_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om134_P2
/-- info: 'TwinPPACerts.mlab_om134_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om134_P2
/-- info: 'TwinPPACerts.arg_om134_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om134_P2
/-- info: 'TwinPPACerts.sep_om134_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om134_P2
/-- info: 'TwinPPACerts.n_om196_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om196_P2
/-- info: 'TwinPPACerts.out_om196_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om196_P2
/-- info: 'TwinPPACerts.mem_om196_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om196_P2
/-- info: 'TwinPPACerts.range_om196_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om196_P2
/-- info: 'TwinPPACerts.cl0_om196_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om196_P2
/-- info: 'TwinPPACerts.cl1_om196_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om196_P2
/-- info: 'TwinPPACerts.cl2_om196_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om196_P2
/-- info: 'TwinPPACerts.cl3_om196_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om196_P2
/-- info: 'TwinPPACerts.closed_om196_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om196_P2
/-- info: 'TwinPPACerts.y1_om196_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om196_P2
/-- info: 'TwinPPACerts.y2_om196_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om196_P2
/-- info: 'TwinPPACerts.mlab_om196_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om196_P2
/-- info: 'TwinPPACerts.arg_om196_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om196_P2
/-- info: 'TwinPPACerts.sep_om196_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om196_P2
/-- info: 'TwinPPACerts.n_om148_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om148_P2
/-- info: 'TwinPPACerts.out_om148_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om148_P2
/-- info: 'TwinPPACerts.mem_om148_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om148_P2
/-- info: 'TwinPPACerts.range_om148_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om148_P2
/-- info: 'TwinPPACerts.cl0_om148_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om148_P2
/-- info: 'TwinPPACerts.cl1_om148_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om148_P2
/-- info: 'TwinPPACerts.cl2_om148_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om148_P2
/-- info: 'TwinPPACerts.closed_om148_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om148_P2
/-- info: 'TwinPPACerts.y1_om148_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om148_P2
/-- info: 'TwinPPACerts.y2_om148_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om148_P2
/-- info: 'TwinPPACerts.mlab_om148_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om148_P2
/-- info: 'TwinPPACerts.arg_om148_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om148_P2
/-- info: 'TwinPPACerts.sep_om148_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om148_P2
/-- info: 'TwinPPACerts.n_om132_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om132_P1
/-- info: 'TwinPPACerts.out_om132_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om132_P1
/-- info: 'TwinPPACerts.mem_om132_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om132_P1
/-- info: 'TwinPPACerts.range_om132_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om132_P1
/-- info: 'TwinPPACerts.cl0_om132_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om132_P1
/-- info: 'TwinPPACerts.cl1_om132_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om132_P1
/-- info: 'TwinPPACerts.cl2_om132_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om132_P1
/-- info: 'TwinPPACerts.closed_om132_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om132_P1
/-- info: 'TwinPPACerts.y1_om132_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om132_P1
/-- info: 'TwinPPACerts.y2_om132_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om132_P1
/-- info: 'TwinPPACerts.mlab_om132_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om132_P1
/-- info: 'TwinPPACerts.arg_om132_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om132_P1
/-- info: 'TwinPPACerts.sep_om132_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om132_P1
/-- info: 'TwinPPACerts.n_om111_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om111_P1
/-- info: 'TwinPPACerts.out_om111_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om111_P1
/-- info: 'TwinPPACerts.mem_om111_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om111_P1
/-- info: 'TwinPPACerts.range_om111_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om111_P1
/-- info: 'TwinPPACerts.cl0_om111_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om111_P1
/-- info: 'TwinPPACerts.cl1_om111_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om111_P1
/-- info: 'TwinPPACerts.cl2_om111_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om111_P1
/-- info: 'TwinPPACerts.closed_om111_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om111_P1
/-- info: 'TwinPPACerts.y1_om111_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om111_P1
/-- info: 'TwinPPACerts.y2_om111_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om111_P1
/-- info: 'TwinPPACerts.mlab_om111_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om111_P1
/-- info: 'TwinPPACerts.arg_om111_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om111_P1
/-- info: 'TwinPPACerts.sep_om111_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om111_P1
/-- info: 'TwinPPACerts.n_om110_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om110_P1
/-- info: 'TwinPPACerts.out_om110_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om110_P1
/-- info: 'TwinPPACerts.mem_om110_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om110_P1
/-- info: 'TwinPPACerts.range_om110_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om110_P1
/-- info: 'TwinPPACerts.cl0_om110_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om110_P1
/-- info: 'TwinPPACerts.cl1_om110_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om110_P1
/-- info: 'TwinPPACerts.cl2_om110_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om110_P1
/-- info: 'TwinPPACerts.closed_om110_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om110_P1
/-- info: 'TwinPPACerts.y1_om110_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om110_P1
/-- info: 'TwinPPACerts.y2_om110_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om110_P1
/-- info: 'TwinPPACerts.mlab_om110_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om110_P1
/-- info: 'TwinPPACerts.arg_om110_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om110_P1
/-- info: 'TwinPPACerts.sep_om110_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om110_P1
/-- info: 'TwinPPACerts.n_om112_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om112_P1
/-- info: 'TwinPPACerts.out_om112_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om112_P1
/-- info: 'TwinPPACerts.mem_om112_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om112_P1
/-- info: 'TwinPPACerts.range_om112_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om112_P1
/-- info: 'TwinPPACerts.cl0_om112_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om112_P1
/-- info: 'TwinPPACerts.cl1_om112_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om112_P1
/-- info: 'TwinPPACerts.cl2_om112_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om112_P1
/-- info: 'TwinPPACerts.closed_om112_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om112_P1
/-- info: 'TwinPPACerts.y1_om112_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om112_P1
/-- info: 'TwinPPACerts.y2_om112_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om112_P1
/-- info: 'TwinPPACerts.mlab_om112_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om112_P1
/-- info: 'TwinPPACerts.arg_om112_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om112_P1
/-- info: 'TwinPPACerts.sep_om112_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om112_P1
/-- info: 'TwinPPACerts.n_om72_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om72_P2
/-- info: 'TwinPPACerts.out_om72_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om72_P2
/-- info: 'TwinPPACerts.mem_om72_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om72_P2
/-- info: 'TwinPPACerts.range_om72_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om72_P2
/-- info: 'TwinPPACerts.cl0_om72_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om72_P2
/-- info: 'TwinPPACerts.cl1_om72_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om72_P2
/-- info: 'TwinPPACerts.cl2_om72_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om72_P2
/-- info: 'TwinPPACerts.cl3_om72_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om72_P2
/-- info: 'TwinPPACerts.closed_om72_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om72_P2
/-- info: 'TwinPPACerts.y1_om72_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om72_P2
/-- info: 'TwinPPACerts.y2_om72_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om72_P2
/-- info: 'TwinPPACerts.mlab_om72_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om72_P2
/-- info: 'TwinPPACerts.arg_om72_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om72_P2
/-- info: 'TwinPPACerts.sep_om72_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om72_P2
/-- info: 'TwinPPACerts.n_om13_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om13_P2
/-- info: 'TwinPPACerts.out_om13_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om13_P2
/-- info: 'TwinPPACerts.mem_om13_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om13_P2
/-- info: 'TwinPPACerts.range_om13_P2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om13_P2
/-- info: 'TwinPPACerts.cl0_om13_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om13_P2
/-- info: 'TwinPPACerts.cl1_om13_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om13_P2
/-- info: 'TwinPPACerts.cl2_om13_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om13_P2
/-- info: 'TwinPPACerts.cl3_om13_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om13_P2
/-- info: 'TwinPPACerts.closed_om13_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om13_P2
/-- info: 'TwinPPACerts.y1_om13_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om13_P2
/-- info: 'TwinPPACerts.y2_om13_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om13_P2
/-- info: 'TwinPPACerts.mlab_om13_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om13_P2
/-- info: 'TwinPPACerts.arg_om13_P2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om13_P2
/-- info: 'TwinPPACerts.sep_om13_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om13_P2
/-- info: 'TwinPPACerts.n_om113_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om113_P1
/-- info: 'TwinPPACerts.out_om113_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om113_P1
/-- info: 'TwinPPACerts.mem_om113_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om113_P1
/-- info: 'TwinPPACerts.range_om113_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om113_P1
/-- info: 'TwinPPACerts.cl0_om113_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om113_P1
/-- info: 'TwinPPACerts.cl1_om113_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om113_P1
/-- info: 'TwinPPACerts.cl2_om113_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om113_P1
/-- info: 'TwinPPACerts.cl3_om113_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om113_P1
/-- info: 'TwinPPACerts.closed_om113_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om113_P1
/-- info: 'TwinPPACerts.y1_om113_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om113_P1
/-- info: 'TwinPPACerts.y2_om113_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om113_P1
/-- info: 'TwinPPACerts.mlab_om113_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om113_P1
/-- info: 'TwinPPACerts.arg_om113_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om113_P1
/-- info: 'TwinPPACerts.sep_om113_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om113_P1
/-- info: 'TwinPPACerts.n_om114_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om114_P1
/-- info: 'TwinPPACerts.out_om114_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om114_P1
/-- info: 'TwinPPACerts.mem_om114_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om114_P1
/-- info: 'TwinPPACerts.range_om114_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om114_P1
/-- info: 'TwinPPACerts.cl0_om114_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om114_P1
/-- info: 'TwinPPACerts.cl1_om114_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om114_P1
/-- info: 'TwinPPACerts.cl2_om114_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om114_P1
/-- info: 'TwinPPACerts.cl3_om114_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om114_P1
/-- info: 'TwinPPACerts.closed_om114_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om114_P1
/-- info: 'TwinPPACerts.y1_om114_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om114_P1
/-- info: 'TwinPPACerts.y2_om114_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om114_P1
/-- info: 'TwinPPACerts.mlab_om114_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om114_P1
/-- info: 'TwinPPACerts.arg_om114_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om114_P1
/-- info: 'TwinPPACerts.sep_om114_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om114_P1
/-- info: 'TwinPPACerts.n_om115_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om115_P1
/-- info: 'TwinPPACerts.out_om115_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om115_P1
/-- info: 'TwinPPACerts.mem_om115_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om115_P1
/-- info: 'TwinPPACerts.range_om115_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om115_P1
/-- info: 'TwinPPACerts.cl0_om115_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om115_P1
/-- info: 'TwinPPACerts.cl1_om115_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om115_P1
/-- info: 'TwinPPACerts.cl2_om115_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om115_P1
/-- info: 'TwinPPACerts.cl3_om115_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om115_P1
/-- info: 'TwinPPACerts.closed_om115_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om115_P1
/-- info: 'TwinPPACerts.y1_om115_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om115_P1
/-- info: 'TwinPPACerts.y2_om115_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om115_P1
/-- info: 'TwinPPACerts.mlab_om115_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om115_P1
/-- info: 'TwinPPACerts.arg_om115_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om115_P1
/-- info: 'TwinPPACerts.sep_om115_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om115_P1
/-- info: 'TwinPPACerts.n_om60_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om60_P1
/-- info: 'TwinPPACerts.out_om60_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om60_P1
/-- info: 'TwinPPACerts.mem_om60_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om60_P1
/-- info: 'TwinPPACerts.range_om60_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om60_P1
/-- info: 'TwinPPACerts.cl0_om60_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om60_P1
/-- info: 'TwinPPACerts.cl1_om60_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om60_P1
/-- info: 'TwinPPACerts.cl2_om60_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om60_P1
/-- info: 'TwinPPACerts.cl3_om60_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om60_P1
/-- info: 'TwinPPACerts.closed_om60_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om60_P1
/-- info: 'TwinPPACerts.y1_om60_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om60_P1
/-- info: 'TwinPPACerts.y2_om60_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om60_P1
/-- info: 'TwinPPACerts.mlab_om60_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om60_P1
/-- info: 'TwinPPACerts.arg_om60_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om60_P1
/-- info: 'TwinPPACerts.sep_om60_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om60_P1
/-- info: 'TwinPPACerts.n_om191_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.n_om191_P1
/-- info: 'TwinPPACerts.out_om191_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.out_om191_P1
/-- info: 'TwinPPACerts.mem_om191_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mem_om191_P1
/-- info: 'TwinPPACerts.range_om191_P1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPPACerts.range_om191_P1
/-- info: 'TwinPPACerts.cl0_om191_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl0_om191_P1
/-- info: 'TwinPPACerts.cl1_om191_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl1_om191_P1
/-- info: 'TwinPPACerts.cl2_om191_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl2_om191_P1
/-- info: 'TwinPPACerts.cl3_om191_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.cl3_om191_P1
/-- info: 'TwinPPACerts.closed_om191_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.closed_om191_P1
/-- info: 'TwinPPACerts.y1_om191_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y1_om191_P1
/-- info: 'TwinPPACerts.y2_om191_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.y2_om191_P1
/-- info: 'TwinPPACerts.mlab_om191_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.mlab_om191_P1
/-- info: 'TwinPPACerts.arg_om191_P1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPPACerts.arg_om191_P1
/-- info: 'TwinPPACerts.sep_om191_P1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPPACerts.sep_om191_P1

-- ## Stage 537: Lemma P*, Theorem A*, the C74 counterexample, one-sided certificates (`Universality/TwinPStar.lean`)
/-- info: 'TwinPStar.argInB_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStar.argInB_iff
/-- info: 'TwinPStar.argOccB_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStar.argOccB_iff
/-- info: 'TwinPStar.argIn_of_ofT' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStar.argIn_of_ofT
/-- info: 'TwinPStar.yArg_of_yArgB' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStar.yArg_of_yArgB
/-- info: 'TwinPStar.yArgB_of_yArg' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStar.yArgB_of_yArg
/-- info: 'TwinPStar.targIn_sub' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStar.targIn_sub
/-- info: 'TwinPStar.arg_state_of_runs' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStar.arg_state_of_runs
/-- info: 'TwinPStar.mv_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.mv_lt
/-- info: 'TwinPStar.mem_δM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.mem_δM
/-- info: 'TwinPStar.noJ_ofT' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStar.noJ_ofT
/-- info: 'TwinPStar.noJ_toY' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStar.noJ_toY
/-- info: 'TwinPStar.runs_mv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.runs_mv
/-- info: 'TwinPStar.mlabel_δM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.mlabel_δM
/-- info: 'TwinPStar.closed_δM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.closed_δM
/-- info: 'TwinPStar.row14' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.row14
/-- info: 'TwinPStar.yRule_δM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.yRule_δM
/-- info: 'TwinPStar.mv_sub_applied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.mv_sub_applied
/-- info: 'TwinPStar.lemmaPStar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.lemmaPStar
/-- info: 'TwinPStar.sides_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStar.sides_ok
/-- info: 'TwinPStar.pside_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.pside_all
/-- info: 'TwinPStar.lemmaPStar_sides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.lemmaPStar_sides
/-- info: 'TwinPStar.ctl_Haccepted' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStar.ctl_Haccepted
/-- info: 'TwinPStar.theoremAStar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.theoremAStar
/-- info: 'TwinPStar.theoremAStar₂' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.theoremAStar₂
/-- info: 'TwinPStar.toY_lit' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStar.toY_lit
/-- info: 'TwinPStar.shape_not_argFree' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStar.shape_not_argFree
/-- info: 'TwinPStar.sub_c74' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStar.sub_c74
/-- info: 'TwinPStar.sub_y' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStar.sub_y
/-- info: 'TwinPStar.c74_not_argFree' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStar.c74_not_argFree
/-- info: 'TwinPStar.c74_argFreeOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.c74_argFreeOK
/-- info: 'TwinPStar.c74_argFreeT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.c74_argFreeT
/-- info: 'TwinPStar.c74_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStar.c74_rejected
/-- info: 'TwinPStar.c74_P1234' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.c74_P1234
/-- info: 'TwinPStar.oneOK_intro' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStar.oneOK_intro
/-- info: 'TwinPStar.h1_of_oneOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.h1_of_oneOK
/-- info: 'TwinPStar.not_joinable_of_oneOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.not_joinable_of_oneOK
/-- info: 'TwinPStar.not_joinable_of_oneOK₂' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.not_joinable_of_oneOK₂
/-- info: 'TwinPStar.c74_oneOK_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStar.c74_oneOK_false
-- ## Stage 537: the one-sided instances (`Universality/TwinPStarCerts.lean`, generated by `probes/stage537_onesided.py`)
/-- info: 'TwinPStarCerts.ctx_hc1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.ctx_hc1
/-- info: 'TwinPStarCerts.hc1_oneY' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.hc1_oneY
/-- info: 'TwinPStarCerts.hc1_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.hc1_rej
/-- info: 'TwinPStarCerts.n_hc1_P2_H2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.n_hc1_P2_H2
/-- info: 'TwinPStarCerts.out_hc1_P2_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.out_hc1_P2_H2
/-- info: 'TwinPStarCerts.mem_hc1_P2_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.mem_hc1_P2_H2
/-- info: 'TwinPStarCerts.closed_hc1_P2_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.closed_hc1_P2_H2
/-- info: 'TwinPStarCerts.arg_hc1_P2_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.arg_hc1_P2_H2
/-- info: 'TwinPStarCerts.root_hc1_P2_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.root_hc1_P2_H2
/-- info: 'TwinPStarCerts.vac_hc1_P2_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.vac_hc1_P2_H2
/-- info: 'TwinPStarCerts.one_hc1_P2_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.one_hc1_P2_H2
/-- info: 'TwinPStarCerts.sep_hc1_P2_H2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sep_hc1_P2_H2
/-- info: 'TwinPStarCerts.sepB_hc1_P2_H2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sepB_hc1_P2_H2
/-- info: 'TwinPStarCerts.ctx_hc2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.ctx_hc2
/-- info: 'TwinPStarCerts.hc2_oneY' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.hc2_oneY
/-- info: 'TwinPStarCerts.hc2_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.hc2_rej
/-- info: 'TwinPStarCerts.n_hc2_P1_H1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.n_hc2_P1_H1
/-- info: 'TwinPStarCerts.out_hc2_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.out_hc2_P1_H1
/-- info: 'TwinPStarCerts.mem_hc2_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.mem_hc2_P1_H1
/-- info: 'TwinPStarCerts.closed_hc2_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.closed_hc2_P1_H1
/-- info: 'TwinPStarCerts.arg_hc2_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.arg_hc2_P1_H1
/-- info: 'TwinPStarCerts.root_hc2_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.root_hc2_P1_H1
/-- info: 'TwinPStarCerts.vac_hc2_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.vac_hc2_P1_H1
/-- info: 'TwinPStarCerts.one_hc2_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.one_hc2_P1_H1
/-- info: 'TwinPStarCerts.sep_hc2_P1_H1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sep_hc2_P1_H1
/-- info: 'TwinPStarCerts.sepB_hc2_P1_H1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sepB_hc2_P1_H1
/-- info: 'TwinPStarCerts.ctx_hc3' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.ctx_hc3
/-- info: 'TwinPStarCerts.hc3_oneY' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.hc3_oneY
/-- info: 'TwinPStarCerts.hc3_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.hc3_rej
/-- info: 'TwinPStarCerts.n_hc3_P4_H1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.n_hc3_P4_H1
/-- info: 'TwinPStarCerts.out_hc3_P4_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.out_hc3_P4_H1
/-- info: 'TwinPStarCerts.mem_hc3_P4_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.mem_hc3_P4_H1
/-- info: 'TwinPStarCerts.closed_hc3_P4_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.closed_hc3_P4_H1
/-- info: 'TwinPStarCerts.arg_hc3_P4_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.arg_hc3_P4_H1
/-- info: 'TwinPStarCerts.root_hc3_P4_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.root_hc3_P4_H1
/-- info: 'TwinPStarCerts.vac_hc3_P4_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.vac_hc3_P4_H1
/-- info: 'TwinPStarCerts.one_hc3_P4_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.one_hc3_P4_H1
/-- info: 'TwinPStarCerts.sep_hc3_P4_H1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sep_hc3_P4_H1
/-- info: 'TwinPStarCerts.sepB_hc3_P4_H1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sepB_hc3_P4_H1
/-- info: 'TwinPStarCerts.ctx_hc4' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.ctx_hc4
/-- info: 'TwinPStarCerts.hc4_oneY' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.hc4_oneY
/-- info: 'TwinPStarCerts.hc4_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.hc4_rej
/-- info: 'TwinPStarCerts.n_hc4_P4_H1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.n_hc4_P4_H1
/-- info: 'TwinPStarCerts.out_hc4_P4_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.out_hc4_P4_H1
/-- info: 'TwinPStarCerts.mem_hc4_P4_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.mem_hc4_P4_H1
/-- info: 'TwinPStarCerts.closed_hc4_P4_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.closed_hc4_P4_H1
/-- info: 'TwinPStarCerts.arg_hc4_P4_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.arg_hc4_P4_H1
/-- info: 'TwinPStarCerts.root_hc4_P4_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.root_hc4_P4_H1
/-- info: 'TwinPStarCerts.vac_hc4_P4_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.vac_hc4_P4_H1
/-- info: 'TwinPStarCerts.one_hc4_P4_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.one_hc4_P4_H1
/-- info: 'TwinPStarCerts.sep_hc4_P4_H1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sep_hc4_P4_H1
/-- info: 'TwinPStarCerts.sepB_hc4_P4_H1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sepB_hc4_P4_H1
/-- info: 'TwinPStarCerts.ctx_hc5' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.ctx_hc5
/-- info: 'TwinPStarCerts.hc5_oneY' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.hc5_oneY
/-- info: 'TwinPStarCerts.hc5_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.hc5_rej
/-- info: 'TwinPStarCerts.n_hc5_P3_H2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.n_hc5_P3_H2
/-- info: 'TwinPStarCerts.out_hc5_P3_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.out_hc5_P3_H2
/-- info: 'TwinPStarCerts.mem_hc5_P3_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.mem_hc5_P3_H2
/-- info: 'TwinPStarCerts.closed_hc5_P3_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.closed_hc5_P3_H2
/-- info: 'TwinPStarCerts.arg_hc5_P3_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.arg_hc5_P3_H2
/-- info: 'TwinPStarCerts.root_hc5_P3_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.root_hc5_P3_H2
/-- info: 'TwinPStarCerts.vac_hc5_P3_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.vac_hc5_P3_H2
/-- info: 'TwinPStarCerts.one_hc5_P3_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.one_hc5_P3_H2
/-- info: 'TwinPStarCerts.sep_hc5_P3_H2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sep_hc5_P3_H2
/-- info: 'TwinPStarCerts.sepB_hc5_P3_H2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sepB_hc5_P3_H2
/-- info: 'TwinPStarCerts.ctx_hc6' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.ctx_hc6
/-- info: 'TwinPStarCerts.hc6_oneY' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.hc6_oneY
/-- info: 'TwinPStarCerts.hc6_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.hc6_rej
/-- info: 'TwinPStarCerts.n_hc6_P3_H1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.n_hc6_P3_H1
/-- info: 'TwinPStarCerts.out_hc6_P3_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.out_hc6_P3_H1
/-- info: 'TwinPStarCerts.mem_hc6_P3_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.mem_hc6_P3_H1
/-- info: 'TwinPStarCerts.closed_hc6_P3_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.closed_hc6_P3_H1
/-- info: 'TwinPStarCerts.arg_hc6_P3_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.arg_hc6_P3_H1
/-- info: 'TwinPStarCerts.root_hc6_P3_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.root_hc6_P3_H1
/-- info: 'TwinPStarCerts.vac_hc6_P3_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.vac_hc6_P3_H1
/-- info: 'TwinPStarCerts.one_hc6_P3_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.one_hc6_P3_H1
/-- info: 'TwinPStarCerts.sep_hc6_P3_H1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sep_hc6_P3_H1
/-- info: 'TwinPStarCerts.sepB_hc6_P3_H1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sepB_hc6_P3_H1
/-- info: 'TwinPStarCerts.ctx_hc7' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.ctx_hc7
/-- info: 'TwinPStarCerts.hc7_oneY' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.hc7_oneY
/-- info: 'TwinPStarCerts.hc7_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.hc7_rej
/-- info: 'TwinPStarCerts.n_hc7_P3_H2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.n_hc7_P3_H2
/-- info: 'TwinPStarCerts.out_hc7_P3_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.out_hc7_P3_H2
/-- info: 'TwinPStarCerts.mem_hc7_P3_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.mem_hc7_P3_H2
/-- info: 'TwinPStarCerts.closed_hc7_P3_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.closed_hc7_P3_H2
/-- info: 'TwinPStarCerts.arg_hc7_P3_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.arg_hc7_P3_H2
/-- info: 'TwinPStarCerts.root_hc7_P3_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.root_hc7_P3_H2
/-- info: 'TwinPStarCerts.vac_hc7_P3_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.vac_hc7_P3_H2
/-- info: 'TwinPStarCerts.one_hc7_P3_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.one_hc7_P3_H2
/-- info: 'TwinPStarCerts.sep_hc7_P3_H2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sep_hc7_P3_H2
/-- info: 'TwinPStarCerts.sepB_hc7_P3_H2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sepB_hc7_P3_H2
/-- info: 'TwinPStarCerts.ctx_hc8' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.ctx_hc8
/-- info: 'TwinPStarCerts.hc8_oneY' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.hc8_oneY
/-- info: 'TwinPStarCerts.hc8_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.hc8_rej
/-- info: 'TwinPStarCerts.n_hc8_P1_H1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.n_hc8_P1_H1
/-- info: 'TwinPStarCerts.out_hc8_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.out_hc8_P1_H1
/-- info: 'TwinPStarCerts.mem_hc8_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.mem_hc8_P1_H1
/-- info: 'TwinPStarCerts.closed_hc8_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.closed_hc8_P1_H1
/-- info: 'TwinPStarCerts.arg_hc8_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.arg_hc8_P1_H1
/-- info: 'TwinPStarCerts.root_hc8_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.root_hc8_P1_H1
/-- info: 'TwinPStarCerts.vac_hc8_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.vac_hc8_P1_H1
/-- info: 'TwinPStarCerts.one_hc8_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.one_hc8_P1_H1
/-- info: 'TwinPStarCerts.sep_hc8_P1_H1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sep_hc8_P1_H1
/-- info: 'TwinPStarCerts.sepB_hc8_P1_H1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sepB_hc8_P1_H1
/-- info: 'TwinPStarCerts.ctx_hc9' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.ctx_hc9
/-- info: 'TwinPStarCerts.hc9_oneY' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.hc9_oneY
/-- info: 'TwinPStarCerts.hc9_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.hc9_rej
/-- info: 'TwinPStarCerts.n_hc9_P2_H2' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.n_hc9_P2_H2
/-- info: 'TwinPStarCerts.out_hc9_P2_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.out_hc9_P2_H2
/-- info: 'TwinPStarCerts.mem_hc9_P2_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.mem_hc9_P2_H2
/-- info: 'TwinPStarCerts.closed_hc9_P2_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.closed_hc9_P2_H2
/-- info: 'TwinPStarCerts.arg_hc9_P2_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.arg_hc9_P2_H2
/-- info: 'TwinPStarCerts.root_hc9_P2_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.root_hc9_P2_H2
/-- info: 'TwinPStarCerts.vac_hc9_P2_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.vac_hc9_P2_H2
/-- info: 'TwinPStarCerts.one_hc9_P2_H2' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.one_hc9_P2_H2
/-- info: 'TwinPStarCerts.sep_hc9_P2_H2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sep_hc9_P2_H2
/-- info: 'TwinPStarCerts.sepB_hc9_P2_H2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sepB_hc9_P2_H2
/-- info: 'TwinPStarCerts.ctx_hc10' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.ctx_hc10
/-- info: 'TwinPStarCerts.hc10_oneY' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.hc10_oneY
/-- info: 'TwinPStarCerts.hc10_rej' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.hc10_rej
/-- info: 'TwinPStarCerts.n_hc10_P1_H1' does not depend on any axioms -/
#guard_msgs in #print axioms TwinPStarCerts.n_hc10_P1_H1
/-- info: 'TwinPStarCerts.out_hc10_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.out_hc10_P1_H1
/-- info: 'TwinPStarCerts.mem_hc10_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.mem_hc10_P1_H1
/-- info: 'TwinPStarCerts.closed_hc10_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.closed_hc10_P1_H1
/-- info: 'TwinPStarCerts.arg_hc10_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.arg_hc10_P1_H1
/-- info: 'TwinPStarCerts.root_hc10_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.root_hc10_P1_H1
/-- info: 'TwinPStarCerts.vac_hc10_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.vac_hc10_P1_H1
/-- info: 'TwinPStarCerts.one_hc10_P1_H1' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.one_hc10_P1_H1
/-- info: 'TwinPStarCerts.sep_hc10_P1_H1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sep_hc10_P1_H1
/-- info: 'TwinPStarCerts.sepB_hc10_P1_H1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.sepB_hc10_P1_H1
/-- info: 'TwinPStarCerts.ctl74_checks' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.ctl74_checks
/-- info: 'TwinPStarCerts.ctl74_generic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.ctl74_generic
/-- info: 'TwinPStarCerts.toy_runs' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.toy_runs
/-- info: 'TwinPStarCerts.toy_one' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.toy_one
/-- info: 'TwinPStarCerts.toy_H1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms TwinPStarCerts.toy_H1
/-- info: 'TwinPStarCerts.toy_mut' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.toy_mut
/-- info: 'TwinPStarCerts.toy_root' depends on axioms: [propext] -/
#guard_msgs in #print axioms TwinPStarCerts.toy_root
