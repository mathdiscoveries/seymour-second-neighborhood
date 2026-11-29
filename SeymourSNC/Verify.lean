/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import SeymourSNC

/-!
# Exhaustive Pure-Kernel Audit for `SeymourSNC`

Audits 100% of public declarations (structures, inductives, definitions, abbreviations,
instances, and theorems) across all 7 implementation modules of `SeymourSNC` via `#check`
and `#print axioms`.
-/

/-! ## Basic.lean (70 public declarations) -/

#check @SeymourSNC.OrientedGraph
#print axioms SeymourSNC.OrientedGraph
#check @SeymourSNC.OrientedGraph.ext
#print axioms SeymourSNC.OrientedGraph.ext
#check @SeymourSNC.OrientedGraph.converse
#print axioms SeymourSNC.OrientedGraph.converse
#check @SeymourSNC.OrientedGraph.converseDecidableRel
#print axioms SeymourSNC.OrientedGraph.converseDecidableRel
#check @SeymourSNC.OrientedGraph.converse_adj
#print axioms SeymourSNC.OrientedGraph.converse_adj
#check @SeymourSNC.OrientedGraph.converse_converse
#print axioms SeymourSNC.OrientedGraph.converse_converse
#check @SeymourSNC.OrientedGraph.IsTournament
#print axioms SeymourSNC.OrientedGraph.IsTournament
#check @SeymourSNC.OrientedGraph.IsStronglyConnected
#print axioms SeymourSNC.OrientedGraph.IsStronglyConnected
#check @SeymourSNC.OrientedGraph.isTournament_converse_iff
#print axioms SeymourSNC.OrientedGraph.isTournament_converse_iff
#check @SeymourSNC.OrientedGraph.Iso
#print axioms SeymourSNC.OrientedGraph.Iso
#check @SeymourSNC.OrientedGraph.Iso.map_adj
#print axioms SeymourSNC.OrientedGraph.Iso.map_adj
#check @SeymourSNC.OrientedGraph.outNbr
#print axioms SeymourSNC.OrientedGraph.outNbr
#check @SeymourSNC.OrientedGraph.inNbr
#print axioms SeymourSNC.OrientedGraph.inNbr
#check @SeymourSNC.OrientedGraph.outDeg
#print axioms SeymourSNC.OrientedGraph.outDeg
#check @SeymourSNC.OrientedGraph.inDeg
#print axioms SeymourSNC.OrientedGraph.inDeg
#check @SeymourSNC.OrientedGraph.arcCount
#print axioms SeymourSNC.OrientedGraph.arcCount
#check @SeymourSNC.OrientedGraph.IsEulerian
#print axioms SeymourSNC.OrientedGraph.IsEulerian
#check @SeymourSNC.OrientedGraph.IsRegular
#print axioms SeymourSNC.OrientedGraph.IsRegular
#check @SeymourSNC.OrientedGraph.mem_outNbr
#print axioms SeymourSNC.OrientedGraph.mem_outNbr
#check @SeymourSNC.OrientedGraph.mem_inNbr
#print axioms SeymourSNC.OrientedGraph.mem_inNbr
#check @SeymourSNC.OrientedGraph.not_mem_outNbr_self
#print axioms SeymourSNC.OrientedGraph.not_mem_outNbr_self
#check @SeymourSNC.OrientedGraph.not_mem_inNbr_self
#print axioms SeymourSNC.OrientedGraph.not_mem_inNbr_self
#check @SeymourSNC.OrientedGraph.disjoint_outNbr_inNbr
#print axioms SeymourSNC.OrientedGraph.disjoint_outNbr_inNbr
#check @SeymourSNC.OrientedGraph.outNbr_converse
#print axioms SeymourSNC.OrientedGraph.outNbr_converse
#check @SeymourSNC.OrientedGraph.inNbr_converse
#print axioms SeymourSNC.OrientedGraph.inNbr_converse
#check @SeymourSNC.OrientedGraph.outDeg_converse
#print axioms SeymourSNC.OrientedGraph.outDeg_converse
#check @SeymourSNC.OrientedGraph.inDeg_converse
#print axioms SeymourSNC.OrientedGraph.inDeg_converse
#check @SeymourSNC.OrientedGraph.isEulerian_of_isRegular
#print axioms SeymourSNC.OrientedGraph.isEulerian_of_isRegular
#check @SeymourSNC.OrientedGraph.isEulerian_converse_iff
#print axioms SeymourSNC.OrientedGraph.isEulerian_converse_iff
#check @SeymourSNC.OrientedGraph.isRegular_converse_iff
#print axioms SeymourSNC.OrientedGraph.isRegular_converse_iff
#check @SeymourSNC.OrientedGraph.sum_outDeg_eq_sum_inDeg
#print axioms SeymourSNC.OrientedGraph.sum_outDeg_eq_sum_inDeg
#check @SeymourSNC.OrientedGraph.secondOutNbr
#print axioms SeymourSNC.OrientedGraph.secondOutNbr
#check @SeymourSNC.OrientedGraph.secondInNbr
#print axioms SeymourSNC.OrientedGraph.secondInNbr
#check @SeymourSNC.OrientedGraph.secondOutDeg
#print axioms SeymourSNC.OrientedGraph.secondOutDeg
#check @SeymourSNC.OrientedGraph.secondInDeg
#print axioms SeymourSNC.OrientedGraph.secondInDeg
#check @SeymourSNC.OrientedGraph.slack
#print axioms SeymourSNC.OrientedGraph.slack
#check @SeymourSNC.OrientedGraph.IsSeymourVertex
#print axioms SeymourSNC.OrientedGraph.IsSeymourVertex
#check @SeymourSNC.OrientedGraph.IsSeymourTightVertex
#print axioms SeymourSNC.OrientedGraph.IsSeymourTightVertex
#check @SeymourSNC.OrientedGraph.IsSeymourTight
#print axioms SeymourSNC.OrientedGraph.IsSeymourTight
#check @SeymourSNC.OrientedGraph.IsSullivanVertex
#print axioms SeymourSNC.OrientedGraph.IsSullivanVertex
#check @SeymourSNC.OrientedGraph.IsPisaGraph
#print axioms SeymourSNC.OrientedGraph.IsPisaGraph
#check @SeymourSNC.OrientedGraph.IsStrongSeymourVertex
#print axioms SeymourSNC.OrientedGraph.IsStrongSeymourVertex
#check @SeymourSNC.OrientedGraph.MaxMatchingAtLeast
#print axioms SeymourSNC.OrientedGraph.MaxMatchingAtLeast
#check @SeymourSNC.OrientedGraph.MaxMatchingAtMost
#print axioms SeymourSNC.OrientedGraph.MaxMatchingAtMost
#check @SeymourSNC.OrientedGraph.HasExactMaxMatching
#print axioms SeymourSNC.OrientedGraph.HasExactMaxMatching
#check @SeymourSNC.OrientedGraph.mem_secondOutNbr
#print axioms SeymourSNC.OrientedGraph.mem_secondOutNbr
#check @SeymourSNC.OrientedGraph.mem_secondInNbr
#print axioms SeymourSNC.OrientedGraph.mem_secondInNbr
#check @SeymourSNC.OrientedGraph.not_mem_secondOutNbr_self
#print axioms SeymourSNC.OrientedGraph.not_mem_secondOutNbr_self
#check @SeymourSNC.OrientedGraph.not_mem_secondInNbr_self
#print axioms SeymourSNC.OrientedGraph.not_mem_secondInNbr_self
#check @SeymourSNC.OrientedGraph.disjoint_outNbr_secondOutNbr
#print axioms SeymourSNC.OrientedGraph.disjoint_outNbr_secondOutNbr
#check @SeymourSNC.OrientedGraph.disjoint_inNbr_secondInNbr
#print axioms SeymourSNC.OrientedGraph.disjoint_inNbr_secondInNbr
#check @SeymourSNC.OrientedGraph.secondOutNbr_converse
#print axioms SeymourSNC.OrientedGraph.secondOutNbr_converse
#check @SeymourSNC.OrientedGraph.secondInNbr_converse
#print axioms SeymourSNC.OrientedGraph.secondInNbr_converse
#check @SeymourSNC.OrientedGraph.secondOutDeg_converse
#print axioms SeymourSNC.OrientedGraph.secondOutDeg_converse
#check @SeymourSNC.OrientedGraph.secondInDeg_converse
#print axioms SeymourSNC.OrientedGraph.secondInDeg_converse
#check @SeymourSNC.OrientedGraph.isSeymourVertex_converse_iff_in
#print axioms SeymourSNC.OrientedGraph.isSeymourVertex_converse_iff_in
#check @SeymourSNC.OrientedGraph.isSeymourTight_converse_iff
#print axioms SeymourSNC.OrientedGraph.isSeymourTight_converse_iff
#check @SeymourSNC.OrientedGraph.two_mul_sum_outDeg_in_subset_le
#print axioms SeymourSNC.OrientedGraph.two_mul_sum_outDeg_in_subset_le
#check @SeymourSNC.OrientedGraph.two_mul_sum_outDeg_in_subset_eq_of_isTournament
#print axioms SeymourSNC.OrientedGraph.two_mul_sum_outDeg_in_subset_eq_of_isTournament
#check @SeymourSNC.OrientedGraph.outNbr_union_inNbr_of_isTournament
#print axioms SeymourSNC.OrientedGraph.outNbr_union_inNbr_of_isTournament
#check @SeymourSNC.OrientedGraph.card_eq_one_add_outDeg_add_inDeg_of_isTournament
#print axioms SeymourSNC.OrientedGraph.card_eq_one_add_outDeg_add_inDeg_of_isTournament
#check @SeymourSNC.OrientedGraph.isStrongSeymourVertex_of_outDeg_zero
#print axioms SeymourSNC.OrientedGraph.isStrongSeymourVertex_of_outDeg_zero
#check @SeymourSNC.OrientedGraph.isSeymourVertex_of_isStrongSeymourVertex
#print axioms SeymourSNC.OrientedGraph.isSeymourVertex_of_isStrongSeymourVertex
#check @SeymourSNC.OrientedGraph.isStrongSeymourVertex_iff_maxMatchingAtLeast
#print axioms SeymourSNC.OrientedGraph.isStrongSeymourVertex_iff_maxMatchingAtLeast
#check @SeymourSNC.OrientedGraph.isStrongSeymourVertex_iff_hall
#print axioms SeymourSNC.OrientedGraph.isStrongSeymourVertex_iff_hall
#check @SeymourSNC.OrientedGraph.maxMatchingAtMost_of_hall_witness
#print axioms SeymourSNC.OrientedGraph.maxMatchingAtMost_of_hall_witness
#check @SeymourSNC.OrientedGraph.maxMatchingAtLeast_of_hall_deficiency
#print axioms SeymourSNC.OrientedGraph.maxMatchingAtLeast_of_hall_deficiency
#check @SeymourSNC.OrientedGraph.Iso.map_outNbr
#print axioms SeymourSNC.OrientedGraph.Iso.map_outNbr
#check @SeymourSNC.OrientedGraph.Iso.map_secondOutNbr
#print axioms SeymourSNC.OrientedGraph.Iso.map_secondOutNbr
#check @SeymourSNC.OrientedGraph.Iso.isStrongSeymourVertex_iff
#print axioms SeymourSNC.OrientedGraph.Iso.isStrongSeymourVertex_iff

/-! ## HuangPengBarrier.lean (158 public declarations) -/

#check @SeymourSNC.pos_of_bernstein_sum
#print axioms SeymourSNC.pos_of_bernstein_sum
#check @SeymourSNC.existsUnique_root_of_strictMono
#print axioms SeymourSNC.existsUnique_root_of_strictMono
#check @SeymourSNC.existsUnique_root_of_strictAnti
#print axioms SeymourSNC.existsUnique_root_of_strictAnti
#check @SeymourSNC.Lemma22Vec
#print axioms SeymourSNC.Lemma22Vec
#check @SeymourSNC.Lemma22Vec.d1
#print axioms SeymourSNC.Lemma22Vec.d1
#check @SeymourSNC.Lemma22Vec.d2
#print axioms SeymourSNC.Lemma22Vec.d2
#check @SeymourSNC.Lemma22Vec.d3
#print axioms SeymourSNC.Lemma22Vec.d3
#check @SeymourSNC.evalLemma22F
#print axioms SeymourSNC.evalLemma22F
#check @SeymourSNC.IsLemma22Feasible
#print axioms SeymourSNC.IsLemma22Feasible
#check @SeymourSNC.wStar
#print axioms SeymourSNC.wStar
#check @SeymourSNC.evalMFreeF
#print axioms SeymourSNC.evalMFreeF
#check @SeymourSNC.evalMFreeF_eq_of_w_ne_zero
#print axioms SeymourSNC.evalMFreeF_eq_of_w_ne_zero
#check @SeymourSNC.evalMFreeF_zero
#print axioms SeymourSNC.evalMFreeF_zero
#check @SeymourSNC.wParam
#print axioms SeymourSNC.wParam
#check @SeymourSNC.thetaParam
#print axioms SeymourSNC.thetaParam
#check @SeymourSNC.hpReducedVec
#print axioms SeymourSNC.hpReducedVec
#check @SeymourSNC.hpReducedVec_linear_identities
#print axioms SeymourSNC.hpReducedVec_linear_identities
#check @SeymourSNC.sosP1
#print axioms SeymourSNC.sosP1
#check @SeymourSNC.sosP2
#print axioms SeymourSNC.sosP2
#check @SeymourSNC.sosP3
#print axioms SeymourSNC.sosP3
#check @SeymourSNC.sosP4
#print axioms SeymourSNC.sosP4
#check @SeymourSNC.sosP_eq_scaled_products
#print axioms SeymourSNC.sosP_eq_scaled_products
#check @SeymourSNC.sos_nonpos_of_decomp
#print axioms SeymourSNC.sos_nonpos_of_decomp
#check @SeymourSNC.sosResidual
#print axioms SeymourSNC.sosResidual
#check @SeymourSNC.sosResidual_eq_zero_of_ten_basis
#print axioms SeymourSNC.sosResidual_eq_zero_of_ten_basis
#check @SeymourSNC.P_HP
#print axioms SeymourSNC.P_HP
#check @SeymourSNC.P_HP_existsUnique_root
#print axioms SeymourSNC.P_HP_existsUnique_root
#check @SeymourSNC.gammaHP
#print axioms SeymourSNC.gammaHP
#check @SeymourSNC.gammaHP_spec
#print axioms SeymourSNC.gammaHP_spec
#check @SeymourSNC.gammaHP_root
#print axioms SeymourSNC.gammaHP_root
#check @SeymourSNC.gammaHP_in_coarse_bracket
#print axioms SeymourSNC.gammaHP_in_coarse_bracket
#check @SeymourSNC.gammaHP_bounds_12
#print axioms SeymourSNC.gammaHP_bounds_12
#check @SeymourSNC.P_HP_neg_of_gt_gammaHP
#print axioms SeymourSNC.P_HP_neg_of_gt_gammaHP
#check @SeymourSNC.hpInvPoly
#print axioms SeymourSNC.hpInvPoly
#check @SeymourSNC.hp_inv_eq
#print axioms SeymourSNC.hp_inv_eq
#check @SeymourSNC.hp_A11
#print axioms SeymourSNC.hp_A11
#check @SeymourSNC.hp_A12
#print axioms SeymourSNC.hp_A12
#check @SeymourSNC.hp_A22
#print axioms SeymourSNC.hp_A22
#check @SeymourSNC.hp_m1
#print axioms SeymourSNC.hp_m1
#check @SeymourSNC.hp_m2
#print axioms SeymourSNC.hp_m2
#check @SeymourSNC.hp_m3
#print axioms SeymourSNC.hp_m3
#check @SeymourSNC.hp_m4
#print axioms SeymourSNC.hp_m4
#check @SeymourSNC.hp_vanishing_c13_c33_c44
#print axioms SeymourSNC.hp_vanishing_c13_c33_c44
#check @SeymourSNC.hp_10monomial_sos_identity
#print axioms SeymourSNC.hp_10monomial_sos_identity
#check @SeymourSNC.hp_sos_signs
#print axioms SeymourSNC.hp_sos_signs
#check @SeymourSNC.hp_sos_nonpos
#print axioms SeymourSNC.hp_sos_nonpos
#check @SeymourSNC.Q_star
#print axioms SeymourSNC.Q_star
#check @SeymourSNC.g_regime2
#print axioms SeymourSNC.g_regime2
#check @SeymourSNC.q_star_at_796
#print axioms SeymourSNC.q_star_at_796
#check @SeymourSNC.g_regime2_at_796
#print axioms SeymourSNC.g_regime2_at_796
#check @SeymourSNC.Q_star_existsUnique_root
#print axioms SeymourSNC.Q_star_existsUnique_root
#check @SeymourSNC.muStar
#print axioms SeymourSNC.muStar
#check @SeymourSNC.muStar_spec
#print axioms SeymourSNC.muStar_spec
#check @SeymourSNC.muStar_bounds_12
#print axioms SeymourSNC.muStar_bounds_12
#check @SeymourSNC.g_regime2_pos_on_Icc
#print axioms SeymourSNC.g_regime2_pos_on_Icc
#check @SeymourSNC.delta4_num_pos
#print axioms SeymourSNC.delta4_num_pos
#check @SeymourSNC.regimeIILimit
#print axioms SeymourSNC.regimeIILimit
#check @SeymourSNC.regimeIIa_identity
#print axioms SeymourSNC.regimeIIa_identity
#check @SeymourSNC.regimeIIb_identity
#print axioms SeymourSNC.regimeIIb_identity
#check @SeymourSNC.regimeIIb_at_one
#print axioms SeymourSNC.regimeIIb_at_one
#check @SeymourSNC.hp_primal_barrier_unconditional
#print axioms SeymourSNC.hp_primal_barrier_unconditional
#check @SeymourSNC.Lemma22VecQ
#print axioms SeymourSNC.Lemma22VecQ
#check @SeymourSNC.Lemma22VecQ.toReal
#print axioms SeymourSNC.Lemma22VecQ.toReal
#check @SeymourSNC.hp_primal_barrier_rational
#print axioms SeymourSNC.hp_primal_barrier_rational
#check @SeymourSNC.internal_outDeg_concentration_X11
#print axioms SeymourSNC.internal_outDeg_concentration_X11
#check @SeymourSNC.max_sq_ge_tangent
#print axioms SeymourSNC.max_sq_ge_tangent
#check @SeymourSNC.P3_star
#print axioms SeymourSNC.P3_star
#check @SeymourSNC.P3_star_existsUnique_root
#print axioms SeymourSNC.P3_star_existsUnique_root
#check @SeymourSNC.gamma3Star
#print axioms SeymourSNC.gamma3Star
#check @SeymourSNC.gamma3Star_spec
#print axioms SeymourSNC.gamma3Star_spec
#check @SeymourSNC.gamma3Star_root
#print axioms SeymourSNC.gamma3Star_root
#check @SeymourSNC.gamma3Star_in_coarse_bracket
#print axioms SeymourSNC.gamma3Star_in_coarse_bracket
#check @SeymourSNC.gamma3Star_bounds_12
#print axioms SeymourSNC.gamma3Star_bounds_12
#check @SeymourSNC.m3InvPoly
#print axioms SeymourSNC.m3InvPoly
#check @SeymourSNC.m3_inv_eq
#print axioms SeymourSNC.m3_inv_eq
#check @SeymourSNC.m3_A11
#print axioms SeymourSNC.m3_A11
#check @SeymourSNC.m3_A12
#print axioms SeymourSNC.m3_A12
#check @SeymourSNC.m3_A22
#print axioms SeymourSNC.m3_A22
#check @SeymourSNC.m3_m1
#print axioms SeymourSNC.m3_m1
#check @SeymourSNC.m3_m2
#print axioms SeymourSNC.m3_m2
#check @SeymourSNC.m3_m3
#print axioms SeymourSNC.m3_m3
#check @SeymourSNC.m3_m4
#print axioms SeymourSNC.m3_m4
#check @SeymourSNC.m3_vanishing_c13_c33_c44
#print axioms SeymourSNC.m3_vanishing_c13_c33_c44
#check @SeymourSNC.m3_10monomial_sos_identity
#print axioms SeymourSNC.m3_10monomial_sos_identity
#check @SeymourSNC.m3_sos_signs
#print axioms SeymourSNC.m3_sos_signs
#check @SeymourSNC.m3_sos_nonpos
#print axioms SeymourSNC.m3_sos_nonpos
#check @SeymourSNC.P4_star
#print axioms SeymourSNC.P4_star
#check @SeymourSNC.P4_star_existsUnique_root
#print axioms SeymourSNC.P4_star_existsUnique_root
#check @SeymourSNC.gamma4Star
#print axioms SeymourSNC.gamma4Star
#check @SeymourSNC.gamma4Star_spec
#print axioms SeymourSNC.gamma4Star_spec
#check @SeymourSNC.gamma4Star_root
#print axioms SeymourSNC.gamma4Star_root
#check @SeymourSNC.gamma4Star_in_coarse_bracket
#print axioms SeymourSNC.gamma4Star_in_coarse_bracket
#check @SeymourSNC.gamma4Star_bounds_12
#print axioms SeymourSNC.gamma4Star_bounds_12
#check @SeymourSNC.m4InvPoly
#print axioms SeymourSNC.m4InvPoly
#check @SeymourSNC.m4_inv_eq
#print axioms SeymourSNC.m4_inv_eq
#check @SeymourSNC.m4_A11
#print axioms SeymourSNC.m4_A11
#check @SeymourSNC.m4_A12
#print axioms SeymourSNC.m4_A12
#check @SeymourSNC.m4_A22
#print axioms SeymourSNC.m4_A22
#check @SeymourSNC.m4_m1
#print axioms SeymourSNC.m4_m1
#check @SeymourSNC.m4_m2
#print axioms SeymourSNC.m4_m2
#check @SeymourSNC.m4_m3
#print axioms SeymourSNC.m4_m3
#check @SeymourSNC.m4_m4
#print axioms SeymourSNC.m4_m4
#check @SeymourSNC.m4_vanishing_c13_c33_c44
#print axioms SeymourSNC.m4_vanishing_c13_c33_c44
#check @SeymourSNC.m4_10monomial_sos_identity
#print axioms SeymourSNC.m4_10monomial_sos_identity
#check @SeymourSNC.m4_sos_signs
#print axioms SeymourSNC.m4_sos_signs
#check @SeymourSNC.m4_sos_nonpos
#print axioms SeymourSNC.m4_sos_nonpos
#check @SeymourSNC.P5_star
#print axioms SeymourSNC.P5_star
#check @SeymourSNC.P5_star_existsUnique_root
#print axioms SeymourSNC.P5_star_existsUnique_root
#check @SeymourSNC.gamma5Star
#print axioms SeymourSNC.gamma5Star
#check @SeymourSNC.gamma5Star_spec
#print axioms SeymourSNC.gamma5Star_spec
#check @SeymourSNC.gamma5Star_root
#print axioms SeymourSNC.gamma5Star_root
#check @SeymourSNC.gamma5Star_in_coarse_bracket
#print axioms SeymourSNC.gamma5Star_in_coarse_bracket
#check @SeymourSNC.gamma5Star_bounds_12
#print axioms SeymourSNC.gamma5Star_bounds_12
#check @SeymourSNC.m5InvPoly
#print axioms SeymourSNC.m5InvPoly
#check @SeymourSNC.m5_inv_eq
#print axioms SeymourSNC.m5_inv_eq
#check @SeymourSNC.m5_A11
#print axioms SeymourSNC.m5_A11
#check @SeymourSNC.m5_A12
#print axioms SeymourSNC.m5_A12
#check @SeymourSNC.m5_A22
#print axioms SeymourSNC.m5_A22
#check @SeymourSNC.m5_m1
#print axioms SeymourSNC.m5_m1
#check @SeymourSNC.m5_m2
#print axioms SeymourSNC.m5_m2
#check @SeymourSNC.m5_m3
#print axioms SeymourSNC.m5_m3
#check @SeymourSNC.m5_m4
#print axioms SeymourSNC.m5_m4
#check @SeymourSNC.m5_vanishing_c13_c33_c44
#print axioms SeymourSNC.m5_vanishing_c13_c33_c44
#check @SeymourSNC.m5_10monomial_sos_identity
#print axioms SeymourSNC.m5_10monomial_sos_identity
#check @SeymourSNC.m5_sos_signs
#print axioms SeymourSNC.m5_sos_signs
#check @SeymourSNC.m5_sos_nonpos
#print axioms SeymourSNC.m5_sos_nonpos
#check @SeymourSNC.LX_poly3
#print axioms SeymourSNC.LX_poly3
#check @SeymourSNC.LX_poly3_existsUnique_root
#print axioms SeymourSNC.LX_poly3_existsUnique_root
#check @SeymourSNC.lambdaLX3
#print axioms SeymourSNC.lambdaLX3
#check @SeymourSNC.lambdaLX3_bounds_12
#print axioms SeymourSNC.lambdaLX3_bounds_12
#check @SeymourSNC.LX_poly4
#print axioms SeymourSNC.LX_poly4
#check @SeymourSNC.LX_poly4_existsUnique_root
#print axioms SeymourSNC.LX_poly4_existsUnique_root
#check @SeymourSNC.lambdaLX4
#print axioms SeymourSNC.lambdaLX4
#check @SeymourSNC.lambdaLX4_bounds_12
#print axioms SeymourSNC.lambdaLX4_bounds_12
#check @SeymourSNC.LX_poly5
#print axioms SeymourSNC.LX_poly5
#check @SeymourSNC.LX_poly5_existsUnique_root
#print axioms SeymourSNC.LX_poly5_existsUnique_root
#check @SeymourSNC.lambdaLX5
#print axioms SeymourSNC.lambdaLX5
#check @SeymourSNC.lambdaLX5_bounds_12
#print axioms SeymourSNC.lambdaLX5_bounds_12
#check @SeymourSNC.LX_poly6
#print axioms SeymourSNC.LX_poly6
#check @SeymourSNC.LX_poly6_existsUnique_root
#print axioms SeymourSNC.LX_poly6_existsUnique_root
#check @SeymourSNC.lambdaLX6
#print axioms SeymourSNC.lambdaLX6
#check @SeymourSNC.lambdaLX6_bounds_12
#print axioms SeymourSNC.lambdaLX6_bounds_12
#check @SeymourSNC.Seacrest_poly3
#print axioms SeymourSNC.Seacrest_poly3
#check @SeymourSNC.Seacrest_poly3_existsUnique_root
#print axioms SeymourSNC.Seacrest_poly3_existsUnique_root
#check @SeymourSNC.lambdaSea3
#print axioms SeymourSNC.lambdaSea3
#check @SeymourSNC.lambdaSea3_bounds_12
#print axioms SeymourSNC.lambdaSea3_bounds_12
#check @SeymourSNC.Seacrest_poly4
#print axioms SeymourSNC.Seacrest_poly4
#check @SeymourSNC.Seacrest_poly4_existsUnique_root
#print axioms SeymourSNC.Seacrest_poly4_existsUnique_root
#check @SeymourSNC.lambdaSea4
#print axioms SeymourSNC.lambdaSea4
#check @SeymourSNC.lambdaSea4_bounds_12
#print axioms SeymourSNC.lambdaSea4_bounds_12
#check @SeymourSNC.Seacrest_poly5
#print axioms SeymourSNC.Seacrest_poly5
#check @SeymourSNC.Seacrest_poly5_existsUnique_root
#print axioms SeymourSNC.Seacrest_poly5_existsUnique_root
#check @SeymourSNC.lambdaSea5
#print axioms SeymourSNC.lambdaSea5
#check @SeymourSNC.lambdaSea5_bounds_12
#print axioms SeymourSNC.lambdaSea5_bounds_12
#check @SeymourSNC.theorem12_m3_ordering
#print axioms SeymourSNC.theorem12_m3_ordering
#check @SeymourSNC.theorem12_m4_ordering
#print axioms SeymourSNC.theorem12_m4_ordering
#check @SeymourSNC.theorem12_m5_ordering
#print axioms SeymourSNC.theorem12_m5_ordering
#check @SeymourSNC.theorem12_m6_crossover
#print axioms SeymourSNC.theorem12_m6_crossover

/-! ## ConverseAndCirculants.lean (37 public declarations) -/

#check @SeymourSNC.OrientedGraph.mem_secondOutNbr_iff_mem_secondInNbr
#print axioms SeymourSNC.OrientedGraph.mem_secondOutNbr_iff_mem_secondInNbr
#check @SeymourSNC.OrientedGraph.sum_secondInDeg_eq_sum_secondOutDeg
#print axioms SeymourSNC.OrientedGraph.sum_secondInDeg_eq_sum_secondOutDeg
#check @SeymourSNC.OrientedGraph.sum_converse_deficit_eq_zero
#print axioms SeymourSNC.OrientedGraph.sum_converse_deficit_eq_zero
#check @SeymourSNC.OrientedGraph.converse_seymourTight_iff_le
#print axioms SeymourSNC.OrientedGraph.converse_seymourTight_iff_le
#check @SeymourSNC.OrientedGraph.converse_seymourTight_iff_ge
#print axioms SeymourSNC.OrientedGraph.converse_seymourTight_iff_ge
#check @SeymourSNC.OrientedGraph.missedFrom
#print axioms SeymourSNC.OrientedGraph.missedFrom
#check @SeymourSNC.OrientedGraph.missedTo
#print axioms SeymourSNC.OrientedGraph.missedTo
#check @SeymourSNC.OrientedGraph.trap
#print axioms SeymourSNC.OrientedGraph.trap
#check @SeymourSNC.OrientedGraph.mem_missedFrom_iff_mem_missedTo
#print axioms SeymourSNC.OrientedGraph.mem_missedFrom_iff_mem_missedTo
#check @SeymourSNC.OrientedGraph.card_missedFrom_add
#print axioms SeymourSNC.OrientedGraph.card_missedFrom_add
#check @SeymourSNC.OrientedGraph.card_missedTo_add
#print axioms SeymourSNC.OrientedGraph.card_missedTo_add
#check @SeymourSNC.OrientedGraph.card_trap_add
#print axioms SeymourSNC.OrientedGraph.card_trap_add
#check @SeymourSNC.OrientedGraph.outNbr_subset_trap_erase_of_mem_missedTo
#print axioms SeymourSNC.OrientedGraph.outNbr_subset_trap_erase_of_mem_missedTo
#check @SeymourSNC.OrientedGraph.two_mul_add_one_le_card_of_regular_seymourTight
#print axioms SeymourSNC.OrientedGraph.two_mul_add_one_le_card_of_regular_seymourTight
#check @SeymourSNC.OrientedGraph.regular_seymourTight_converse_of_card_eq_two_mul_add_one
#print axioms SeymourSNC.OrientedGraph.regular_seymourTight_converse_of_card_eq_two_mul_add_one
#check @SeymourSNC.OrientedGraph.regular_seymourTight_converse_of_card_eq_two_mul_add_two
#print axioms SeymourSNC.OrientedGraph.regular_seymourTight_converse_of_card_eq_two_mul_add_two
#check @SeymourSNC.OrientedGraph.dense_regular_converse_seymourTight
#print axioms SeymourSNC.OrientedGraph.dense_regular_converse_seymourTight
#check @SeymourSNC.OrientedGraph.regular_three_order_nine_converse_seymourTight
#print axioms SeymourSNC.OrientedGraph.regular_three_order_nine_converse_seymourTight
#check @SeymourSNC.Circ9_123
#print axioms SeymourSNC.Circ9_123
#check @SeymourSNC.circ9_123DecidableRel
#print axioms SeymourSNC.circ9_123DecidableRel
#check @SeymourSNC.circ9_123_regular_tight_converse
#print axioms SeymourSNC.circ9_123_regular_tight_converse
#check @SeymourSNC.C3BlowupE3
#print axioms SeymourSNC.C3BlowupE3
#check @SeymourSNC.c3BlowupE3DecidableRel
#print axioms SeymourSNC.c3BlowupE3DecidableRel
#check @SeymourSNC.c3BlowupE3_regular_tight_converse
#print axioms SeymourSNC.c3BlowupE3_regular_tight_converse
#check @SeymourSNC.D6
#print axioms SeymourSNC.D6
#check @SeymourSNC.d6DecidableRel
#print axioms SeymourSNC.d6DecidableRel
#check @SeymourSNC.D6_isRegular_two
#print axioms SeymourSNC.D6_isRegular_two
#check @SeymourSNC.D6_isSeymourTight
#print axioms SeymourSNC.D6_isSeymourTight
#check @SeymourSNC.D6_converse_isSeymourTight
#print axioms SeymourSNC.D6_converse_isSeymourTight
#check @SeymourSNC.lexProd
#print axioms SeymourSNC.lexProd
#check @SeymourSNC.lexProdDecidableRel
#print axioms SeymourSNC.lexProdDecidableRel
#check @SeymourSNC.outDeg_lexProd_D6
#print axioms SeymourSNC.outDeg_lexProd_D6
#check @SeymourSNC.inDeg_lexProd_D6
#print axioms SeymourSNC.inDeg_lexProd_D6
#check @SeymourSNC.secondOutDeg_lexProd_D6
#print axioms SeymourSNC.secondOutDeg_lexProd_D6
#check @SeymourSNC.secondInDeg_lexProd_D6
#print axioms SeymourSNC.secondInDeg_lexProd_D6
#check @SeymourSNC.lexProd_D6_isEulerian_iff
#print axioms SeymourSNC.lexProd_D6_isEulerian_iff
#check @SeymourSNC.lexProd_D6_period3_rigidity
#print axioms SeymourSNC.lexProd_D6_period3_rigidity

/-! ## StrongSeymourAndZeroSlack.lean (37 public declarations) -/

#check @SeymourSNC.regular_tournament_card_eq_two_mul_add_one
#print axioms SeymourSNC.regular_tournament_card_eq_two_mul_add_one
#check @SeymourSNC.regular_tournament_secondOutNbr_eq_inNbr
#print axioms SeymourSNC.regular_tournament_secondOutNbr_eq_inNbr
#check @SeymourSNC.regular_tournament_isSeymourTight
#print axioms SeymourSNC.regular_tournament_isSeymourTight
#check @SeymourSNC.regular_tournament_matching_bound_arith
#print axioms SeymourSNC.regular_tournament_matching_bound_arith
#check @SeymourSNC.regular_tournament_matching_lower_bound
#print axioms SeymourSNC.regular_tournament_matching_lower_bound
#check @SeymourSNC.regular_tournament_all_strong_of_le_four
#print axioms SeymourSNC.regular_tournament_all_strong_of_le_four
#check @SeymourSNC.r11AdjBool
#print axioms SeymourSNC.r11AdjBool
#check @SeymourSNC.R11Star
#print axioms SeymourSNC.R11Star
#check @SeymourSNC.r11StarDecidableRel
#print axioms SeymourSNC.r11StarDecidableRel
#check @SeymourSNC.R11Star_isTournament
#print axioms SeymourSNC.R11Star_isTournament
#check @SeymourSNC.R11Star_isRegular_five
#print axioms SeymourSNC.R11Star_isRegular_five
#check @SeymourSNC.R11Star_isSeymourTight
#print axioms SeymourSNC.R11Star_isSeymourTight
#check @SeymourSNC.R11Star_arcCount
#print axioms SeymourSNC.R11Star_arcCount
#check @SeymourSNC.R11Star_vertex0_exact_matching
#print axioms SeymourSNC.R11Star_vertex0_exact_matching
#check @SeymourSNC.R11Star_vertex0_not_strong
#print axioms SeymourSNC.R11Star_vertex0_not_strong
#check @SeymourSNC.R11Star_other_vertices_strong
#print axioms SeymourSNC.R11Star_other_vertices_strong
#check @SeymourSNC.HasWeightedSNC
#print axioms SeymourSNC.HasWeightedSNC
#check @SeymourSNC.unitPerturbWeight
#print axioms SeymourSNC.unitPerturbWeight
#check @SeymourSNC.zero_slack_multiplicity_lemma
#print axioms SeymourSNC.zero_slack_multiplicity_lemma
#check @SeymourSNC.unique_seymourVertex_sink_or_strict_slack
#print axioms SeymourSNC.unique_seymourVertex_sink_or_strict_slack
#check @SeymourSNC.C3Graph
#print axioms SeymourSNC.C3Graph
#check @SeymourSNC.c3GraphDecidableRel
#print axioms SeymourSNC.c3GraphDecidableRel
#check @SeymourSNC.C3Graph_isRegular_one
#print axioms SeymourSNC.C3Graph_isRegular_one
#check @SeymourSNC.C3Graph_isSeymourTight
#print axioms SeymourSNC.C3Graph_isSeymourTight
#check @SeymourSNC.C3Graph_isStronglyConnected
#print axioms SeymourSNC.C3Graph_isStronglyConnected
#check @SeymourSNC.C3Graph_isPisaGraph
#print axioms SeymourSNC.C3Graph_isPisaGraph
#check @SeymourSNC.C3Graph_zero_slack_perturb_witness
#print axioms SeymourSNC.C3Graph_zero_slack_perturb_witness
#check @SeymourSNC.pisaNonTight6AdjBool
#print axioms SeymourSNC.pisaNonTight6AdjBool
#check @SeymourSNC.PisaNonTight6
#print axioms SeymourSNC.PisaNonTight6
#check @SeymourSNC.pisaNonTight6DecidableRel
#print axioms SeymourSNC.pisaNonTight6DecidableRel
#check @SeymourSNC.PisaNonTight6_arcCount
#print axioms SeymourSNC.PisaNonTight6_arcCount
#check @SeymourSNC.PisaNonTight6_isStronglyConnected
#print axioms SeymourSNC.PisaNonTight6_isStronglyConnected
#check @SeymourSNC.PisaNonTight6_isPisaGraph
#print axioms SeymourSNC.PisaNonTight6_isPisaGraph
#check @SeymourSNC.PisaNonTight6_not_seymourTight
#print axioms SeymourSNC.PisaNonTight6_not_seymourTight
#check @SeymourSNC.D6_isStronglyConnected
#print axioms SeymourSNC.D6_isStronglyConnected
#check @SeymourSNC.D6_isPisaGraph
#print axioms SeymourSNC.D6_isPisaGraph
#check @SeymourSNC.halkiewicz_pisa_ne_sc_seymourTight_at_six
#print axioms SeymourSNC.halkiewicz_pisa_ne_sc_seymourTight_at_six

/-! ## FarkasEngine.lean (54 public declarations) -/

#check @SeymourSNC.emptyBlowup
#print axioms SeymourSNC.emptyBlowup
#check @SeymourSNC.emptyBlowupDecidableRel
#print axioms SeymourSNC.emptyBlowupDecidableRel
#check @SeymourSNC.ttBlowup
#print axioms SeymourSNC.ttBlowup
#check @SeymourSNC.ttBlowupDecidableRel
#print axioms SeymourSNC.ttBlowupDecidableRel
#check @SeymourSNC.HasBlowupHallViolation
#print axioms SeymourSNC.HasBlowupHallViolation
#check @SeymourSNC.emptyBlowup_isStrongSeymourVertex_iff
#print axioms SeymourSNC.emptyBlowup_isStrongSeymourVertex_iff
#check @SeymourSNC.emptyBlowup_exists_strong_iff
#print axioms SeymourSNC.emptyBlowup_exists_strong_iff
#check @SeymourSNC.ttBlowup_exists_strong_iff
#print axioms SeymourSNC.ttBlowup_exists_strong_iff
#check @SeymourSNC.blowup_hallViolation_iso_iff
#print axioms SeymourSNC.blowup_hallViolation_iso_iff
#check @SeymourSNC.emptyBlowup_arcCount
#print axioms SeymourSNC.emptyBlowup_arcCount
#check @SeymourSNC.ttBlowup_arcCount
#print axioms SeymourSNC.ttBlowup_arcCount
#check @SeymourSNC.FarkasTree
#print axioms SeymourSNC.FarkasTree
#check @SeymourSNC.finsetMask
#print axioms SeymourSNC.finsetMask
#check @SeymourSNC.testBit_finsetMask
#print axioms SeymourSNC.testBit_finsetMask
#check @SeymourSNC.finsetMask_lt_two_pow
#print axioms SeymourSNC.finsetMask_lt_two_pow
#check @SeymourSNC.finsetMask_pos_of_nonempty
#print axioms SeymourSNC.finsetMask_pos_of_nonempty
#check @SeymourSNC.dotMask
#print axioms SeymourSNC.dotMask
#check @SeymourSNC.sumMask
#print axioms SeymourSNC.sumMask
#check @SeymourSNC.RowHolds
#print axioms SeymourSNC.RowHolds
#check @SeymourSNC.rowDominatesSubset
#print axioms SeymourSNC.rowDominatesSubset
#check @SeymourSNC.checkCoveringAux
#print axioms SeymourSNC.checkCoveringAux
#check @SeymourSNC.checkCovering
#print axioms SeymourSNC.checkCovering
#check @SeymourSNC.checkFarkasLeaf
#print axioms SeymourSNC.checkFarkasLeaf
#check @SeymourSNC.checkLPBoundLeaf
#print axioms SeymourSNC.checkLPBoundLeaf
#check @SeymourSNC.checkTree
#print axioms SeymourSNC.checkTree
#check @SeymourSNC.checkTree.checkChildren
#print axioms SeymourSNC.checkTree.checkChildren
#check @SeymourSNC.checkTree_sound
#print axioms SeymourSNC.checkTree_sound
#check @SeymourSNC.checkTree_infeas_sound
#print axioms SeymourSNC.checkTree_infeas_sound
#check @SeymourSNC.checkTree_bound_sound
#print axioms SeymourSNC.checkTree_bound_sound
#check @SeymourSNC.TourMask
#print axioms SeymourSNC.TourMask
#check @SeymourSNC.tourMaskOfOutMasks
#print axioms SeymourSNC.tourMaskOfOutMasks
#check @SeymourSNC.TourMask.toOrientedGraph
#print axioms SeymourSNC.TourMask.toOrientedGraph
#check @SeymourSNC.tourMaskGraphDecidableRel
#print axioms SeymourSNC.tourMaskGraphDecidableRel
#check @SeymourSNC.TourMask.toOrientedGraph_isTournament
#print axioms SeymourSNC.TourMask.toOrientedGraph_isTournament
#check @SeymourSNC.tourMaskOfGraph
#print axioms SeymourSNC.tourMaskOfGraph
#check @SeymourSNC.tourMaskOfGraph_toOrientedGraph
#print axioms SeymourSNC.tourMaskOfGraph_toOrientedGraph
#check @SeymourSNC.card_tourMask
#print axioms SeymourSNC.card_tourMask
#check @SeymourSNC.permTour
#print axioms SeymourSNC.permTour
#check @SeymourSNC.permTour_one
#print axioms SeymourSNC.permTour_one
#check @SeymourSNC.permTour_mul
#print axioms SeymourSNC.permTour_mul
#check @SeymourSNC.permTourIso
#print axioms SeymourSNC.permTourIso
#check @SeymourSNC.tourOrbit
#print axioms SeymourSNC.tourOrbit
#check @SeymourSNC.tourStab
#print axioms SeymourSNC.tourStab
#check @SeymourSNC.tourOrbit_card_mul_stab_card
#print axioms SeymourSNC.tourOrbit_card_mul_stab_card
#check @SeymourSNC.tourOutDeg
#print axioms SeymourSNC.tourOutDeg
#check @SeymourSNC.tourVertSig
#print axioms SeymourSNC.tourVertSig
#check @SeymourSNC.tourOutDeg_permTour
#print axioms SeymourSNC.tourOutDeg_permTour
#check @SeymourSNC.tourVertSig_permTour
#print axioms SeymourSNC.tourVertSig_permTour
#check @SeymourSNC.matchPermsAux
#print axioms SeymourSNC.matchPermsAux
#check @SeymourSNC.matchPerms
#print axioms SeymourSNC.matchPerms
#check @SeymourSNC.perm_toList_mem_matchPerms
#print axioms SeymourSNC.perm_toList_mem_matchPerms
#check @SeymourSNC.isIsoList
#print axioms SeymourSNC.isIsoList
#check @SeymourSNC.isIsoList_perm
#print axioms SeymourSNC.isIsoList_perm
#check @SeymourSNC.tour_orbit_completeness
#print axioms SeymourSNC.tour_orbit_completeness

/-! ## FarkasDzitsoev.lean (44 public declarations) -/

#check @SeymourSNC.dzitsoevOutMask
#print axioms SeymourSNC.dzitsoevOutMask
#check @SeymourSNC.dzitsoevTourMask
#print axioms SeymourSNC.dzitsoevTourMask
#check @SeymourSNC.DzitsoevQ
#print axioms SeymourSNC.DzitsoevQ
#check @SeymourSNC.dzitsoevQDecidableRel
#print axioms SeymourSNC.dzitsoevQDecidableRel
#check @SeymourSNC.DzitsoevQ_isTournament
#print axioms SeymourSNC.DzitsoevQ_isTournament
#check @SeymourSNC.DzitsoevQ_arcCount
#print axioms SeymourSNC.DzitsoevQ_arcCount
#check @SeymourSNC.delOneArc
#print axioms SeymourSNC.delOneArc
#check @SeymourSNC.delOneArcDecidableRel
#print axioms SeymourSNC.delOneArcDecidableRel
#check @SeymourSNC.delTwoArcs
#print axioms SeymourSNC.delTwoArcs
#check @SeymourSNC.delTwoArcsDecidableRel
#print axioms SeymourSNC.delTwoArcsDecidableRel
#check @SeymourSNC.dzDel1Mask
#print axioms SeymourSNC.dzDel1Mask
#check @SeymourSNC.dzDel1Mask_spec
#print axioms SeymourSNC.dzDel1Mask_spec
#check @SeymourSNC.dzDel2Mask
#print axioms SeymourSNC.dzDel2Mask
#check @SeymourSNC.dzDel2Mask_spec
#print axioms SeymourSNC.dzDel2Mask_spec
#check @SeymourSNC.outMasks1
#print axioms SeymourSNC.outMasks1
#check @SeymourSNC.reps1
#print axioms SeymourSNC.reps1
#check @SeymourSNC.tour1_orbit_complete
#print axioms SeymourSNC.tour1_orbit_complete
#check @SeymourSNC.blowup_strong_exists_k1
#print axioms SeymourSNC.blowup_strong_exists_k1
#check @SeymourSNC.outMasks2
#print axioms SeymourSNC.outMasks2
#check @SeymourSNC.reps2
#print axioms SeymourSNC.reps2
#check @SeymourSNC.tour2_orbit_complete
#print axioms SeymourSNC.tour2_orbit_complete
#check @SeymourSNC.blowup_strong_exists_k2
#print axioms SeymourSNC.blowup_strong_exists_k2
#check @SeymourSNC.outMasks3
#print axioms SeymourSNC.outMasks3
#check @SeymourSNC.reps3
#print axioms SeymourSNC.reps3
#check @SeymourSNC.tour3_orbit_complete
#print axioms SeymourSNC.tour3_orbit_complete
#check @SeymourSNC.blowup_strong_exists_k3
#print axioms SeymourSNC.blowup_strong_exists_k3
#check @SeymourSNC.outMasks4
#print axioms SeymourSNC.outMasks4
#check @SeymourSNC.reps4
#print axioms SeymourSNC.reps4
#check @SeymourSNC.tour4_orbit_complete
#print axioms SeymourSNC.tour4_orbit_complete
#check @SeymourSNC.blowup_strong_exists_k4
#print axioms SeymourSNC.blowup_strong_exists_k4
#check @SeymourSNC.outMasks5
#print axioms SeymourSNC.outMasks5
#check @SeymourSNC.reps5
#print axioms SeymourSNC.reps5
#check @SeymourSNC.tour5_orbit_complete
#print axioms SeymourSNC.tour5_orbit_complete
#check @SeymourSNC.blowup_strong_exists_k5
#print axioms SeymourSNC.blowup_strong_exists_k5
#check @SeymourSNC.theorem25_k_le_five_impossibility
#print axioms SeymourSNC.theorem25_k_le_five_impossibility
#check @SeymourSNC.outMasks6
#print axioms SeymourSNC.outMasks6
#check @SeymourSNC.reps6
#print axioms SeymourSNC.reps6
#check @SeymourSNC.tour6_orbit_complete
#print axioms SeymourSNC.tour6_orbit_complete
#check @SeymourSNC.theorem25_k6_dzitsoev_uniqueness_and_min36
#print axioms SeymourSNC.theorem25_k6_dzitsoev_uniqueness_and_min36
#check @SeymourSNC.dzitsoev36Sizes
#print axioms SeymourSNC.dzitsoev36Sizes
#check @SeymourSNC.dzitsoev_36_witness
#print axioms SeymourSNC.dzitsoev_36_witness
#check @SeymourSNC.theorem25_dzitsoev_del1_rigidity
#print axioms SeymourSNC.theorem25_dzitsoev_del1_rigidity
#check @SeymourSNC.dzitsoevDel05Sizes
#print axioms SeymourSNC.dzitsoevDel05Sizes
#check @SeymourSNC.dzitsoev_del05_51_witness
#print axioms SeymourSNC.dzitsoev_del05_51_witness

/-! ## FarkasDeletions.lean (1 public declarations) -/

#check @SeymourSNC.theorem25_dzitsoev_del2_rigidity
#print axioms SeymourSNC.theorem25_dzitsoev_del2_rigidity
