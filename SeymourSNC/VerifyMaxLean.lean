/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SeymourSNC.MaxLeanCirculants
public import SeymourSNC.MaxLeanMFree
public import SeymourSNC.MaxLeanMultiplicity
public import SeymourSNC.MaxLeanOriented6
public import SeymourSNC.MaxLeanOriented6Cert
public import SeymourSNC.MaxLeanCensus
public import SeymourSNC.MaxLeanConvCensusCore
public import SeymourSNC.MaxLeanConvCensus

/-!
# Max-Lean Pure-Kernel Axiom Audit (`VerifyMaxLean.lean`)

Prints `#print axioms` for the 212 public theorems explicitly listed below from the Max-Lean hardening of
`seymour-second-neighborhood` (upgrading main-theorem coverage from `4/9` to `9/9`, abstract
coverage from `5/10` to `10/10`, and overall numbered-claim coverage from `27/38` to `37/38`
plus all 5 universal mathematical theorems of `prop:census` and Remark `rem:mfreegraph`),
spanning:

1. `SeymourSNC.MaxLeanCirculants` (11 theorems: `prop:trap`, `thm:circ`, `thm:prime`, `prop:circcensus`)
2. `SeymourSNC.MaxLeanMFree` (38 theorems: unconditional `thm:mfree` + Remark `rem:mfreegraph`)
3. `SeymourSNC.MaxLeanMultiplicity` (7 theorems: `lem:forcing`, `prop:dual`, `thm:seven`)
4. `SeymourSNC.MaxLeanOriented6` (38 theorems: out-closed reduction, `k ≤ 3`, antitone `d`-coords, `checkCert6_sound`)
5. `SeymourSNC.MaxLeanOriented6Part0`..`7` (38 sharded `k = 6` certificate verification theorems)
6. `SeymourSNC.MaxLeanOriented6Cert` (6 theorems: `k = 4, 5, 6` certificates and `thm:oriented6`)
7. `SeymourSNC.MaxLeanCensus` (7 theorems: all 5 universal mathematical statements of `prop:census`)
8. `SeymourSNC.MaxLeanConvCensusCore` (49 theorems: `Masks8`, `card_evenMatrix`, Orbit-Stabilizer partition, `evenSig8`/`dirSig8`, `countSymAut8`, `eulerCheck8`, `eulerCovers8`)
9. `SeymourSNC.MaxLeanConvCensus` (18 theorems: complete `prop:convcensus` — `n = 1..6` [21 classes], `n = 7` [7959 labeled], `n = 8` 3-regular [5040 labeled])

Five further Max-Lean public theorems (`paper_prop_circcensus`, `CirculantConsec_loopless`,
`CirculantConsec_asymm`, `paper_thm_mfree`, `card_circulantTournamentConnSet`) are listed in
`SeymourSNC/Verify.lean` instead.

Every listed theorem must depend solely on subsets of the three standard Lean 4 axioms
`{propext, Classical.choice, Quot.sound}` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `Lean.trustCompiler`, zero custom axioms).
-/

/-! ## 1. MaxLeanCirculants.lean (11 public theorems) -/
#print axioms SeymourSNC.regular_trap_bound_order_two_mul_add_three
#print axioms SeymourSNC.outDeg_lexProd
#print axioms SeymourSNC.inDeg_lexProd
#print axioms SeymourSNC.secondOutDeg_lexProd
#print axioms SeymourSNC.lexProd_converse
#print axioms SeymourSNC.secondInDeg_lexProd
#print axioms SeymourSNC.circulant_consec_blowup_period_gcd_iff
#print axioms SeymourSNC.dyson_transform_card_bound
#print axioms SeymourSNC.circulant_tournament_all_strong
#print axioms SeymourSNC.zmod_circulant_tournament_all_strong
#print axioms SeymourSNC.prop_circcensus_odd_3_to_21

/-! ## 2. MaxLeanMFree.lean (38 public theorems) -/
#print axioms SeymourSNC.OrientedGraph.hasPathLen_one_iff
#print axioms SeymourSNC.OrientedGraph.hasPathLen_trans
#print axioms SeymourSNC.OrientedGraph.hasPathLen_append_adj
#print axioms SeymourSNC.OrientedGraph.hasPathLen_converse_iff
#print axioms SeymourSNC.OrientedGraph.isMFree_converse
#print axioms SeymourSNC.OrientedGraph.isAcyclic_converse
#print axioms SeymourSNC.OrientedGraph.hasPathLen_mono
#print axioms SeymourSNC.OrientedGraph.isMFree_mono
#print axioms SeymourSNC.OrientedGraph.hasPathLen_induced_lift
#print axioms SeymourSNC.OrientedGraph.isMFree_induced
#print axioms SeymourSNC.OrientedGraph.hasPathLen_iso_iff
#print axioms SeymourSNC.OrientedGraph.two_mul_missingPairs
#print axioms SeymourSNC.OrientedGraph.missingPairs_converse
#print axioms SeymourSNC.OrientedGraph.missingPairs_iso
#print axioms SeymourSNC.OrientedGraph.two_mul_arcCount_add_missingPairs
#print axioms SeymourSNC.exists_sink_of_isAcyclic
#print axioms SeymourSNC.feedback_arc_set_triangular_bound
#print axioms SeymourSNC.feedback_arc_set_min_outDeg_sq_le
#print axioms SeymourSNC.exists_feedback_arc_set_mfree
#print axioms SeymourSNC.exists_vertex_outDeg_sq_le_mfree
#print axioms SeymourSNC.thirdOutDeg_le_of_arc_minimal
#print axioms SeymourSNC.exists_mfree_lemma22_vec
#print axioms SeymourSNC.mfree_reduction_to_hpReducedVec
#print axioms SeymourSNC.sylvesterResidual_eq_zero_of_ten_basis
#print axioms SeymourSNC.sylvester3_nonpos
#print axioms SeymourSNC.sylvester_m3_nonpos
#print axioms SeymourSNC.sylvester_m4_nonpos
#print axioms SeymourSNC.sylvester_m5_nonpos
#print axioms SeymourSNC.sylvester_m6_nonpos
#print axioms SeymourSNC.sylvester_m3_dw0_fails
#print axioms SeymourSNC.mfree_seymour_bound_of_certificate
#print axioms SeymourSNC.mfree3_seymour_bound
#print axioms SeymourSNC.mfree4_seymour_bound
#print axioms SeymourSNC.mfree5_seymour_bound
#print axioms SeymourSNC.mfree6_seymour_bound
#print axioms SeymourSNC.mfree3_gamma3Star_bound
#print axioms SeymourSNC.mfree4_gamma4Star_bound
#print axioms SeymourSNC.mfree5_gamma5Star_bound

/-! ## 3. MaxLeanMultiplicity.lean (7 public theorems) -/
#print axioms SeymourSNC.isSeymourVertex_of_outDeg_one
#print axioms SeymourSNC.forcing_outDeg_ge_three_of_unique_seymour
#print axioms SeymourSNC.exists_seymourVertex_of_sinkFree_card_le_seven
#print axioms SeymourSNC.two_seymour_vertices_card_le_six
#print axioms SeymourSNC.dual_perturbations_of_unique_seymour
#print axioms SeymourSNC.exists_nonzero_seymour_fin7
#print axioms SeymourSNC.two_seymour_vertices_card_le_seven

/-! ## 4. MaxLeanOriented6.lean (38 public theorems) -/
#print axioms SeymourSNC.hasNoProperOutClosed_of_iso
#print axioms SeymourSNC.hasBlowupHallViolation_induced_of_outClosed
#print axioms SeymourSNC.exists_smaller_of_proper_outClosed
#print axioms SeymourSNC.oriented_k1_imposs
#print axioms SeymourSNC.oriented_k2_imposs
#print axioms SeymourSNC.oriented_k3_imposs
#print axioms SeymourSNC.exists_perm_antitone
#print axioms SeymourSNC.weight_eq_sum_dCoord
#print axioms SeymourSNC.sum_weight_eq_sum_dCoord
#print axioms SeymourSNC.sum_weight_sub_eq_sum_dCoord
#print axioms SeymourSNC.Bits6.get_ge_six
#print axioms SeymourSNC.Bits6.get_empty
#print axioms SeymourSNC.Bits6.get_fullK
#print axioms SeymourSNC.Bits6.get_set
#print axioms SeymourSNC.Bits6.get_clr
#print axioms SeymourSNC.Bits6.get_clrLe
#print axioms SeymourSNC.Bits6.get_or
#print axioms SeymourSNC.Bits6.get_and
#print axioms SeymourSNC.Bits6.get_andNot
#print axioms SeymourSNC.Bits6.isEmpty_iff
#print axioms SeymourSNC.Bits6.ext_iff
#print axioms SeymourSNC.State6.getLo_setLo
#print axioms SeymourSNC.State6.getHi_setLo
#print axioms SeymourSNC.State6.getLo_setHi
#print axioms SeymourSNC.State6.getHi_setHi
#print axioms SeymourSNC.NRow6.get_max
#print axioms SeymourSNC.NRow6.get_addScaled
#print axioms SeymourSNC.NRow6.leConst_iff
#print axioms SeymourSNC.NRow6.anyGt8_iff
#print axioms SeymourSNC.makeRow6_int
#print axioms SeymourSNC.all6_iff
#print axioms SeymourSNC.stateMatches6_initK
#print axioms SeymourSNC.stateMatches6_addArc
#print axioms SeymourSNC.stateMatches6_delArc
#print axioms SeymourSNC.maxOptRow6_sound
#print axioms SeymourSNC.checkDualWeights_sound
#print axioms SeymourSNC.checkDeadSC_sound
#print axioms SeymourSNC.checkCert6_sound

/-! ## 5. MaxLeanOriented6Part0..7.lean (38 public shard certificate theorems) -/
#print axioms SeymourSNC.cert6_00_ok
#print axioms SeymourSNC.cert6_01_ok
#print axioms SeymourSNC.cert6_02_ok
#print axioms SeymourSNC.cert6_03_ok
#print axioms SeymourSNC.cert6_04_ok
#print axioms SeymourSNC.cert6_05_ok
#print axioms SeymourSNC.cert6_06_ok
#print axioms SeymourSNC.cert6_07_ok
#print axioms SeymourSNC.cert6_08_ok
#print axioms SeymourSNC.cert6_09_ok
#print axioms SeymourSNC.cert6_10_ok
#print axioms SeymourSNC.cert6_11_ok
#print axioms SeymourSNC.cert6_12_ok
#print axioms SeymourSNC.cert6_13_ok
#print axioms SeymourSNC.cert6_14_ok
#print axioms SeymourSNC.cert6_15_ok
#print axioms SeymourSNC.cert6_16_ok
#print axioms SeymourSNC.cert6_17_ok
#print axioms SeymourSNC.cert6_18_ok
#print axioms SeymourSNC.cert6_19_ok
#print axioms SeymourSNC.cert6_20_ok
#print axioms SeymourSNC.cert6_21_ok
#print axioms SeymourSNC.cert6_22_ok
#print axioms SeymourSNC.cert6_23_ok
#print axioms SeymourSNC.cert6_24_ok
#print axioms SeymourSNC.cert6_25_ok
#print axioms SeymourSNC.cert6_26_ok
#print axioms SeymourSNC.cert6_27_ok
#print axioms SeymourSNC.cert6_28_ok
#print axioms SeymourSNC.cert6_29_ok
#print axioms SeymourSNC.cert6_30_ok
#print axioms SeymourSNC.cert6_31_ok
#print axioms SeymourSNC.cert6_32_ok
#print axioms SeymourSNC.cert6_33_ok
#print axioms SeymourSNC.cert6_34_ok
#print axioms SeymourSNC.cert6_35_ok
#print axioms SeymourSNC.cert6_36_ok
#print axioms SeymourSNC.cert6_37_ok

/-! ## 6. MaxLeanOriented6Cert.lean (6 public theorems) -/
#print axioms SeymourSNC.oriented_k4_imposs
#print axioms SeymourSNC.oriented_k5_imposs
#print axioms SeymourSNC.oriented_k6_hallViolation_iso
#print axioms SeymourSNC.oriented_le_five_blowup_has_strong
#print axioms SeymourSNC.oriented_six_blowup_no_strong_iff
#print axioms SeymourSNC.thm_oriented6_classification

/-! ## 7. MaxLeanCensus.lean (7 public theorems) -/
#print axioms SeymourSNC.oriented_card_le_six_has_strong
#print axioms SeymourSNC.oriented_card_le_six_has_sullivan
#print axioms SeymourSNC.tournament_has_sullivan
#print axioms SeymourSNC.tournament_minOutDeg_le_three_has_strong
#print axioms SeymourSNC.tournament_card_le_nine_has_strong
#print axioms SeymourSNC.tournament_card_le_eight_has_strong
#print axioms SeymourSNC.prop_census_universal

/-! ## 8. MaxLeanConvCensusCore.lean (49 public theorems) -/
#print axioms SeymourSNC.Masks8.get_ge8
#print axioms SeymourSNC.Masks8.get_set
#print axioms SeymourSNC.Masks8.adj_setBit
#print axioms SeymourSNC.Masks8.pop8_eq_sum_fin8
#print axioms SeymourSNC.Masks8.pop8_eq_card
#print axioms SeymourSNC.Masks8.allLt_eq_true
#print axioms SeymourSNC.Masks8.sumLt_eq_sum_fin
#print axioms SeymourSNC.Masks8.twoHop8_testBit
#print axioms SeymourSNC.Masks8.testBit_255
#print axioms SeymourSNC.Masks8.secMask8_testBit
#print axioms SeymourSNC.Masks8.convRow8_testBit
#print axioms SeymourSNC.Masks8.converse8_adj
#print axioms SeymourSNC.Masks8.degs8_get
#print axioms SeymourSNC.Masks8.halfDegs8_get
#print axioms SeymourSNC.Masks8.get_zero
#print axioms SeymourSNC.Masks8.clean_zero
#print axioms SeymourSNC.Masks8.clean_setBit
#print axioms SeymourSNC.OrientedMatrix.toOrientedGraph_ofOrientedGraph
#print axioms SeymourSNC.card_evenMatrix
#print axioms SeymourSNC.actEven_one
#print axioms SeymourSNC.actEven_mul
#print axioms SeymourSNC.actOriented_one
#print axioms SeymourSNC.actOriented_mul
#print axioms SeymourSNC.actOriented_orients_iff
#print axioms SeymourSNC.OrientedGraph.Iso.isEulerian_iff
#print axioms SeymourSNC.OrientedGraph.Iso.isSeymourTight_iff
#print axioms SeymourSNC.stabEven_card_pos
#print axioms SeymourSNC.orbitEven_mul_stabEven
#print axioms SeymourSNC.evenMatrix_orbit_partition
#print axioms SeymourSNC.isValidEven8_spec
#print axioms SeymourSNC.isValidOrient8_spec
#print axioms SeymourSNC.isTight8_iff
#print axioms SeymourSNC.isConverseTight8_iff
#print axioms SeymourSNC.isEuler8_iff
#print axioms SeymourSNC.evenDeg_actEven
#print axioms SeymourSNC.evenVKey_actEven
#print axioms SeymourSNC.evenSig_actEven
#print axioms SeymourSNC.evenSig8_eq
#print axioms SeymourSNC.dirSig_iso
#print axioms SeymourSNC.dirSig8_eq
#print axioms SeymourSNC.countSymAut8_eq_card
#print axioms SeymourSNC.stabEven_const_eq_factorial
#print axioms SeymourSNC.checkDirIsoPerm_sound
#print axioms SeymourSNC.matchesAnyRep8_sound
#print axioms SeymourSNC.eulerCheck8_full_spec
#print axioms SeymourSNC.eulerCovers8_full_spec
#print axioms SeymourSNC.eulerCheck8_fixed_spec
#print axioms SeymourSNC.eulerStateInv_fixed_step
#print axioms SeymourSNC.eulerStateInv_of_valid

/-! ## 9. MaxLeanConvCensus.lean (18 public theorems) -/
#print axioms SeymourSNC.nodupNat_sound
#print axioms SeymourSNC.isEmptyOrComplete8_stab
#print axioms SeymourSNC.verifyAut8_sound
#print axioms SeymourSNC.tightCountOfEven_actEven
#print axioms SeymourSNC.failCountOfEven_actEven
#print axioms SeymourSNC.card_eulerTightMatrix_eq_sum
#print axioms SeymourSNC.verifyEvenOrbitData_sound
#print axioms SeymourSNC.verifyLe6_sound
#print axioms SeymourSNC.eulerTightClasses_equiv_le_six
#print axioms SeymourSNC.converse_seymourTight_eulerian_card_le_six
#print axioms SeymourSNC.converse_seymourTight_eulerian_card_seven
#print axioms SeymourSNC.card_eulerTightMatrix_fin7
#print axioms SeymourSNC.complementMatching8_act
#print axioms SeymourSNC.exists_perm_stdMate8
#print axioms SeymourSNC.card_perfectMatching8
#print axioms SeymourSNC.converse_seymourTight_reg3_card_eight
#print axioms SeymourSNC.card_reg3TightMatrix_fin8
#print axioms SeymourSNC.prop_convcensus
