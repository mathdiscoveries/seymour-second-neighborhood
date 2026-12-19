/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import SeymourSNC

import Mathlib.Tactic

/-!
# Hypothesis-Satisfiability Witnesses, Conditional Open-Problem Receipts, and Definition Tests (`SeymourSNC.Sanity`)

Across all 54 compared declarations of `Challenge.lean`, coverage splits into **33 premise/domain
witnesses, 6 one-sided asymmetry checks, 13 closed declarations, and 2 conditional equivalences**:

1. **Hypothesis-satisfiability witnesses and one-sided asymmetry checks (`39` `∃ …, True`
   theorems):** `33` witnesses for jointly satisfiable premises or inhabited domains, plus `6`
   one-sided forward-arc checks for asymmetry lemmas (`D6_asymm`, `CirculantConsec_asymm`,
   `lexProd_asymm`, `ttBlowup_asymm`, `R11Star_asymm`, `PisaNonTight6_asymm`); the remaining `13`
   compared theorems are closed (zero binders).
2. **Conditional open-problem receipts `L ↔ ¬ D` (`2` theorems):** for the two compared theorems
   whose hypotheses characterize a sink-free oriented graph with at most one / a unique Seymour
   vertex (`forcing_outDeg_ge_three_of_unique_seymour` against `SinkFreeSecondSeymourVertex`,
   `dual_perturbations_of_unique_seymour` against `WeightedSinkFreeSecondSeymourVertex`):
   whether such a graph exists is open, so each theorem's hypotheses are satisfiable exactly
   when the registered open proposition fails.
3. **Affirmative and negative kernel-checked tests** for every non-exempt definition and
   structure appearing in `Challenge.lean`, mostly on the directed `3`-cycle
   `CirculantConsec 3 1`, the empty graph `CirculantConsec 3 0`, and the named graphs.

Generated and checked by AI systems.
-/

@[expose] public section

namespace SeymourSNC.Sanity

open SeymourSNC OrientedGraph

/-! ## Section 1: Hypothesis-Satisfiability Witnesses (33) and One-Sided Asymmetry Checks (6) -/

/-- The directed `3`-cycle `0 → 1 → 2 → 0` is strongly connected. -/
private theorem cyc3_reach (u v : Fin 3) :
    Relation.ReflTransGen (CirculantConsec 3 1 (by decide)).adj u v := by
  have step : ∀ x : Fin 3, (CirculantConsec 3 1 (by decide)).adj x (x + 1) := by decide
  have hv : v = u ∨ v = u + 1 ∨ v = u + 1 + 1 := by revert u v; decide
  rcases hv with rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (step u)
  · exact (Relation.ReflTransGen.single (step u)).tail (step (u + 1))

private theorem dzitsoevQ_isTournament : DzitsoevQ.IsTournament := by
  unfold OrientedGraph.IsTournament
  decide

private theorem cyc3_isTournament : (CirculantConsec 3 1 (by decide)).IsTournament := by
  unfold OrientedGraph.IsTournament
  decide

theorem sum_secondInDeg_eq_sum_secondOutDeg_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : OrientedGraph V)
      (_ : DecidableRel D.adj), True :=
  ⟨Fin 3, inferInstance, inferInstance, CirculantConsec 3 1 (by decide), inferInstance, trivial⟩

theorem converse_seymourTight_iff_le_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : OrientedGraph V)
      (_ : DecidableRel D.adj) (_ : D.IsEulerian) (_ : D.IsSeymourTight), True :=
  ⟨Fin 3, inferInstance, inferInstance, CirculantConsec 3 1 (by decide), inferInstance,
    by decide, by decide, trivial⟩

theorem dense_regular_converse_seymourTight_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : OrientedGraph V)
      (_ : DecidableRel D.adj) (k : ℕ) (_ : Fintype.card V ≤ 2 * k + 2) (_ : D.IsRegular k)
      (_ : D.IsSeymourTight) (_ : V), True :=
  ⟨Fin 3, inferInstance, inferInstance, CirculantConsec 3 1 (by decide), inferInstance,
    1, by simp, by decide, by decide, 0, trivial⟩

theorem regular_three_order_nine_converse_seymourTight_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : OrientedGraph V)
      (_ : DecidableRel D.adj) (_ : Fintype.card V = 9) (_ : D.IsRegular 3)
      (_ : D.IsSeymourTight) (_ : V), True :=
  ⟨Fin 9, inferInstance, inferInstance, CirculantConsec 9 3 (by decide), inferInstance,
    Fintype.card_fin 9, by decide +kernel, by decide +kernel, 0, trivial⟩

theorem D6_loopless_nonvacuous : ∃ (_ : Fin 6), True := ⟨0, trivial⟩

theorem D6_asymm_nonvacuous :
    ∃ (i j : Fin 6) (_ : let d := (j.val + 6 - i.val) % 6; d = 1 ∨ d = 2), True :=
  ⟨0, 1, by decide, trivial⟩

theorem lexProd_asymm_nonvacuous :
    ∃ (I : Type) (F : I → Type) (Q : OrientedGraph I) (G : ∀ i : I, OrientedGraph (F i))
      (a b : Σ i : I, F i)
      (_ : Q.adj a.1 b.1 ∨ ∃ h : a.1 = b.1, (G a.1).adj a.2 (h ▸ b.2)), True :=
  ⟨Fin 3, fun _ => Fin 1, CirculantConsec 3 1 (by decide),
    fun _ => CirculantConsec 1 0 (by decide), ⟨0, 0⟩, ⟨1, 0⟩, Or.inl (by decide), trivial⟩

theorem R11Star_loopless_nonvacuous : ∃ (_ : Fin 11), True := ⟨0, trivial⟩

theorem R11Star_asymm_nonvacuous :
    ∃ (u v : Fin 11) (_ : r11AdjBool u v = true), True :=
  ⟨0, 1, by decide, trivial⟩

theorem PisaNonTight6_loopless_nonvacuous : ∃ (_ : Fin 6), True := ⟨0, trivial⟩

theorem PisaNonTight6_asymm_nonvacuous :
    ∃ (u v : Fin 6) (_ : pisaNonTight6AdjBool u v = true), True :=
  ⟨0, 4, by decide, trivial⟩

theorem ttBlowup_asymm_nonvacuous :
    ∃ (I : Type) (Q : OrientedGraph I) (n : I → ℕ) (a b : Σ i : I, Fin (n i))
      (_ : Q.adj a.1 b.1 ∨ ∃ h : a.1 = b.1, a.2.val < (h ▸ b.2).val), True :=
  ⟨Fin 3, CirculantConsec 3 1 (by decide), fun _ => 1, ⟨0, 0⟩, ⟨1, 0⟩, Or.inl (by decide),
    trivial⟩

theorem dzitsoevOutMask_loop_nonvacuous : ∃ (_ : Fin 6), True := ⟨0, trivial⟩

theorem dzitsoevOutMask_tour_nonvacuous : ∃ (i j : Fin 6) (_ : i ≠ j), True :=
  ⟨0, 1, by decide, trivial⟩

theorem CirculantConsec_loopless_nonvacuous : ∃ (n _ : ℕ) (_ : Fin n), True :=
  ⟨1, 0, 0, trivial⟩

theorem CirculantConsec_asymm_nonvacuous :
    ∃ (n k : ℕ) (_ : 2 * k + 1 ≤ n) (i j : Fin n)
      (_ : let d := (j.val + n - i.val) % n; 1 ≤ d ∧ d ≤ k), True :=
  ⟨3, 1, by decide, 0, 1, by decide, trivial⟩

/-- `gammaHP < 1`: the chosen root lies in `[0, 1]` and `P_HP 1 = -1 ≠ 0`. -/
private theorem gammaHP_lt_one : gammaHP < 1 := by
  have hs := (Classical.choose_spec P_HP_existsUnique_root).1
  have hle : gammaHP ≤ 1 := hs.1.2
  have hne : gammaHP ≠ 1 := by
    intro h
    have h0 : P_HP gammaHP = 0 := hs.2
    rw [h] at h0
    norm_num [P_HP] at h0
  exact lt_of_le_of_ne hle hne

theorem hp_primal_barrier_rational_nonvacuous :
    ∃ (μ w : ℚ) (_ : gammaHP < (μ : ℝ)) (_ : μ ≤ 1) (_ : 1 ≤ w), True :=
  ⟨1, 1, by simpa using gammaHP_lt_one, le_rfl, le_rfl, trivial⟩

theorem hp_sos_nonpos_nonvacuous :
    ∃ (y1 y2 y3 y4 : ℝ)
      (_ : 0 ≤ (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x21 -
        (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x12 -
        (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x13)
      (_ : 0 ≤ (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x21)
      (_ : 0 ≤ (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x22)
      (_ : 0 ≤ (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x32)
      (_ : 0 ≤ (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x33),
      True :=
  ⟨0, 0, 0, 0, by simp [hpReducedVec], by simp [hpReducedVec], by simp [hpReducedVec],
    by simp [hpReducedVec], by simp [hpReducedVec], trivial⟩

theorem internal_outDeg_concentration_X11_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : OrientedGraph V)
      (_ : DecidableRel D.adj) (u v : V) (w : ℝ) (_ : 0 < w)
      (_ : ∀ y ∈ D.outNbr u,
        w * ((D.outNbr v ∩ D.outNbr u).card : ℝ) + ((D.outNbr v ∩ D.secondOutNbr u).card : ℝ) ≤
        w * ((D.outNbr y ∩ D.outNbr u).card : ℝ) + ((D.outNbr y ∩ D.secondOutNbr u).card : ℝ))
      (y : V) (_ : y ∈ D.outNbr u ∩ D.outNbr v), True := by
  refine ⟨Fin 3, inferInstance, inferInstance, CirculantConsec 3 1 (by decide), inferInstance,
    0, 0, 1, one_pos, ?_, 1, by decide, trivial⟩
  intro y hy
  have hy1 : y = 1 := by revert y; decide
  subst hy1
  have e1 : ((CirculantConsec 3 1 (by decide)).outNbr 0 ∩
      (CirculantConsec 3 1 (by decide)).outNbr 0).card = 1 := by decide
  have e2 : ((CirculantConsec 3 1 (by decide)).outNbr 0 ∩
      (CirculantConsec 3 1 (by decide)).secondOutNbr 0).card = 0 := by decide
  have e3 : ((CirculantConsec 3 1 (by decide)).outNbr 1 ∩
      (CirculantConsec 3 1 (by decide)).outNbr 0).card = 0 := by decide
  have e4 : ((CirculantConsec 3 1 (by decide)).outNbr 1 ∩
      (CirculantConsec 3 1 (by decide)).secondOutNbr 0).card = 1 := by decide
  rw [e1, e2, e3, e4]
  norm_num

theorem max_sq_ge_tangent_nonvacuous :
    ∃ (α x11 _ : ℝ) (_ : 0 ≤ α) (_ : 0 < x11), True :=
  ⟨0, 1, 0, le_rfl, one_pos, trivial⟩

theorem m3_sos_nonpos_nonvacuous :
    ∃ (y1 y2 y3 y4 : ℝ)
      (_ : 0 ≤ (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14) gamma3Star)
          y1 y2 y3 y4).x21 -
        (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14) gamma3Star)
          y1 y2 y3 y4).x12 -
        (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14) gamma3Star)
          y1 y2 y3 y4).x13)
      (_ : 0 ≤ (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14) gamma3Star)
          y1 y2 y3 y4).x21)
      (_ : 0 ≤ (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14) gamma3Star)
          y1 y2 y3 y4).x22)
      (_ : 0 ≤ (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14) gamma3Star)
          y1 y2 y3 y4).x32)
      (_ : 0 ≤ (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14) gamma3Star)
          y1 y2 y3 y4).x33),
      True :=
  ⟨0, 0, 0, 0, by simp [hpReducedVec], by simp [hpReducedVec], by simp [hpReducedVec],
    by simp [hpReducedVec], by simp [hpReducedVec], trivial⟩

theorem m4_sos_nonpos_nonvacuous :
    ∃ (y1 y2 y3 y4 : ℝ)
      (_ : 0 ≤ (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25) gamma4Star)
          y1 y2 y3 y4).x21 -
        (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25) gamma4Star)
          y1 y2 y3 y4).x12 -
        (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25) gamma4Star)
          y1 y2 y3 y4).x13)
      (_ : 0 ≤ (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25) gamma4Star)
          y1 y2 y3 y4).x21)
      (_ : 0 ≤ (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25) gamma4Star)
          y1 y2 y3 y4).x22)
      (_ : 0 ≤ (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25) gamma4Star)
          y1 y2 y3 y4).x32)
      (_ : 0 ≤ (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25) gamma4Star)
          y1 y2 y3 y4).x33),
      True :=
  ⟨0, 0, 0, 0, by simp [hpReducedVec], by simp [hpReducedVec], by simp [hpReducedVec],
    by simp [hpReducedVec], by simp [hpReducedVec], trivial⟩

theorem m5_sos_nonpos_nonvacuous :
    ∃ (y1 y2 y3 y4 : ℝ)
      (_ : 0 ≤ (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75) gamma5Star)
          y1 y2 y3 y4).x21 -
        (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75) gamma5Star)
          y1 y2 y3 y4).x12 -
        (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75) gamma5Star)
          y1 y2 y3 y4).x13)
      (_ : 0 ≤ (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75) gamma5Star)
          y1 y2 y3 y4).x21)
      (_ : 0 ≤ (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75) gamma5Star)
          y1 y2 y3 y4).x22)
      (_ : 0 ≤ (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75) gamma5Star)
          y1 y2 y3 y4).x32)
      (_ : 0 ≤ (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75) gamma5Star)
          y1 y2 y3 y4).x33),
      True :=
  ⟨0, 0, 0, 0, by simp [hpReducedVec], by simp [hpReducedVec], by simp [hpReducedVec],
    by simp [hpReducedVec], by simp [hpReducedVec], trivial⟩

theorem regular_trap_bound_order_two_mul_add_three_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : OrientedGraph V)
      (_ : DecidableRel D.adj) (k : ℕ) (_ : 1 ≤ k) (_ : Fintype.card V = 2 * k + 3)
      (_ : D.IsRegular k) (_ : V), True :=
  ⟨Fin 5, inferInstance, inferInstance, CirculantConsec 5 1 (by decide), inferInstance,
    1, le_rfl, Fintype.card_fin 5, by decide, 0, trivial⟩

theorem circulant_consec_blowup_period_gcd_iff_nonvacuous :
    ∃ (n k : ℕ) (_ : 1 ≤ k) (_ : 2 * k + 1 ≤ n) (F : Fin n → Type)
      (_ : ∀ i, Fintype (F i)) (_ : ∀ i, DecidableEq (F i)) (_ : ∀ i, Nonempty (F i))
      (G : ∀ i : Fin n, OrientedGraph (F i)) (_ : ∀ i, DecidableRel (G i).adj), True :=
  ⟨3, 1, le_rfl, le_rfl, fun _ => Fin 1, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => CirculantConsec 1 0 (by decide), fun _ => inferInstance,
    trivial⟩

theorem lexProd_D6_period3_rigidity_nonvacuous :
    ∃ (F : Fin 6 → Type) (_ : ∀ i, Fintype (F i)) (_ : ∀ i, DecidableEq (F i))
      (_ : ∀ i, Nonempty (F i)) (G : ∀ i : Fin 6, OrientedGraph (F i))
      (_ : ∀ i, DecidableRel (G i).adj)
      (_ : ∀ i : Fin 6, Fintype.card (F (i + 3)) = Fintype.card (F i))
      (_ : (∃ x : F 0, (G 0).IsSeymourVertex x) ∨ (∃ x : F 3, (G 3).IsSeymourVertex x))
      (_ : (∃ x : F 1, (G 1).IsSeymourVertex x) ∨ (∃ x : F 4, (G 4).IsSeymourVertex x))
      (_ : (∃ x : F 2, (G 2).IsSeymourVertex x) ∨ (∃ x : F 5, (G 5).IsSeymourVertex x)), True :=
  ⟨fun _ => Fin 1, fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => CirculantConsec 1 0 (by decide), fun _ => inferInstance, fun _ => rfl,
    Or.inl ⟨0, by unfold OrientedGraph.IsSeymourVertex; decide⟩,
    Or.inl ⟨0, by unfold OrientedGraph.IsSeymourVertex; decide⟩,
    Or.inl ⟨0, by unfold OrientedGraph.IsSeymourVertex; decide⟩, trivial⟩

theorem emptyBlowup_exists_strong_iff_nonvacuous :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (Q : OrientedGraph I)
      (_ : DecidableRel Q.adj) (n : I → ℕ) (_ : ∀ j, 1 ≤ n j), True :=
  ⟨Fin 3, inferInstance, inferInstance, CirculantConsec 3 1 (by decide), inferInstance,
    fun _ => 1, fun _ => le_rfl, trivial⟩

theorem ttBlowup_exists_strong_iff_nonvacuous :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (Q : OrientedGraph I)
      (_ : DecidableRel Q.adj) (n : I → ℕ) (_ : ∀ j, 1 ≤ n j), True :=
  ⟨Fin 3, inferInstance, inferInstance, CirculantConsec 3 1 (by decide), inferInstance,
    fun _ => 1, fun _ => le_rfl, trivial⟩

theorem regular_tournament_matching_lower_bound_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : OrientedGraph V)
      (_ : DecidableRel T.adj) (k : ℕ) (_ : 1 ≤ k) (_ : T.IsTournament) (_ : T.IsRegular k)
      (_ : V), True :=
  ⟨Fin 3, inferInstance, inferInstance, CirculantConsec 3 1 (by decide), inferInstance,
    1, le_rfl, cyc3_isTournament, by decide, 0, trivial⟩

theorem regular_tournament_all_strong_of_le_four_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : OrientedGraph V)
      (_ : DecidableRel T.adj) (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ 4) (_ : T.IsTournament)
      (_ : T.IsRegular k) (_ : V), True :=
  ⟨Fin 3, inferInstance, inferInstance, CirculantConsec 3 1 (by decide), inferInstance,
    1, le_rfl, by norm_num, cyc3_isTournament, by decide, 0, trivial⟩

theorem R11Star_other_vertices_strong_nonvacuous : ∃ (v : Fin 11) (_ : v ≠ 0), True :=
  ⟨1, by decide, trivial⟩

theorem theorem25_k6_dzitsoev_uniqueness_and_min36_nonvacuous :
    ∃ (Q : OrientedGraph (Fin 6)) (_ : DecidableRel Q.adj) (_ : Q.IsTournament)
      (n : Fin 6 → ℕ) (_ : ∀ i, 1 ≤ n i)
      (_ : (¬ ∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∨
        (¬ ∃ v, (ttBlowup Q n).IsStrongSeymourVertex v)), True :=
  ⟨DzitsoevQ, inferInstance, dzitsoevQ_isTournament, dzitsoev36Sizes, by decide,
    Or.inl dzitsoev_36_witness.2.2.2.1, trivial⟩

theorem theorem25_dzitsoev_del1_rigidity_nonvacuous :
    ∃ (u v : Fin 6) (_ : DzitsoevQ.adj u v) (n : Fin 6 → ℕ) (_ : ∀ i, 1 ≤ n i), True :=
  ⟨0, 1, by decide, fun _ => 1, fun _ => le_rfl, trivial⟩

theorem theorem25_dzitsoev_del2_rigidity_nonvacuous :
    ∃ (u1 v1 u2 v2 : Fin 6) (_ : DzitsoevQ.adj u1 v1) (_ : DzitsoevQ.adj u2 v2)
      (_ : (u1, v1) ≠ (u2, v2)) (n : Fin 6 → ℕ) (_ : ∀ i, 1 ≤ n i), True :=
  ⟨0, 1, 0, 4, by decide, by decide, by decide, fun _ => 1, fun _ => le_rfl, trivial⟩

theorem thm_oriented6_classification_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (Q : OrientedGraph V)
      (_ : DecidableRel Q.adj) (_ : 1 ≤ Fintype.card V) (_ : Fintype.card V ≤ 6), True :=
  ⟨Fin 3, inferInstance, inferInstance, CirculantConsec 3 1 (by decide), inferInstance,
    by simp, by simp, trivial⟩

theorem circulant_tournament_all_strong_nonvacuous :
    ∃ (n : ℕ) (_ : NeZero n) (S : Finset (ZMod n)) (h0 : (0 : ZMod n) ∉ S)
      (hasymm : ∀ s ∈ S, -s ∉ S) (_ : (CirculantGraph S h0 hasymm).IsTournament)
      (_ : ZMod n), True :=
  ⟨3, inferInstance, {1}, by decide, by decide,
    by unfold OrientedGraph.IsTournament; decide, 0, trivial⟩

/-- In the directed `3`-cycle, vertex `1` meets the weighted condition at `unitPerturbWeight 1`. -/
private theorem cyc3_weighted :
    HasWeightedSNC (CirculantConsec 3 1 (by decide)) (unitPerturbWeight (1 : Fin 3)) := by
  refine ⟨1, ?_⟩
  have h1 : (CirculantConsec 3 1 (by decide)).outNbr 1 = {2} := by decide
  have h2 : (CirculantConsec 3 1 (by decide)).secondOutNbr 1 = {0} := by decide
  rw [h1, h2]
  simp [unitPerturbWeight]

theorem zero_slack_multiplicity_lemma_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : OrientedGraph V)
      (_ : DecidableRel D.adj) (v₀ u₀ : V) (_ : u₀ ∈ D.outNbr v₀)
      (_ : D.secondOutDeg v₀ = D.outDeg v₀) (_ : HasWeightedSNC D (unitPerturbWeight u₀)),
      True :=
  ⟨Fin 3, inferInstance, inferInstance, CirculantConsec 3 1 (by decide), inferInstance,
    0, 1, by decide, by decide, cyc3_weighted, trivial⟩

/-- The one-vertex empty graph meets every weighted condition at its sink. -/
private theorem one_weighted (η : Fin 1 → ℚ) :
    HasWeightedSNC (CirculantConsec 1 0 (by decide)) η := by
  refine ⟨0, ?_⟩
  have h1 : (CirculantConsec 1 0 (by decide)).outNbr 0 = ∅ := by decide
  have h2 : (CirculantConsec 1 0 (by decide)).secondOutNbr 0 = ∅ := by decide
  rw [h1, h2]

theorem unique_seymourVertex_sink_or_strict_slack_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : OrientedGraph V)
      (_ : DecidableRel D.adj) (v₀ : V)
      (_ : ∀ u : V, HasWeightedSNC D (unitPerturbWeight u)) (_ : D.IsSeymourVertex v₀)
      (_ : ∀ v : V, D.IsSeymourVertex v → v = v₀), True :=
  ⟨Fin 1, inferInstance, inferInstance, CirculantConsec 1 0 (by decide), inferInstance,
    0, fun _ => one_weighted _, by unfold OrientedGraph.IsSeymourVertex; decide,
    fun v _ => Subsingleton.elim v 0, trivial⟩

theorem two_seymour_vertices_card_le_seven_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : OrientedGraph V)
      (_ : DecidableRel D.adj) (_ : Nonempty V) (_ : Fintype.card V ≤ 7)
      (_ : ∀ v : V, 0 < D.outDeg v), True :=
  ⟨Fin 3, inferInstance, inferInstance, CirculantConsec 3 1 (by decide), inferInstance,
    ⟨0⟩, by simp, by decide, trivial⟩

/-! ## Section 2: Conditional Open-Problem Receipts `L ↔ ¬ D` -/

theorem forcing_outDeg_ge_three_of_unique_seymour_conditional :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : OrientedGraph V)
      (_ : DecidableRel D.adj) (_ : ∀ v : V, 0 < D.outDeg v) (v₀ : V)
      (_ : ∀ v : V, D.IsSeymourVertex v → v = v₀), True) ↔
      ¬ SinkFreeSecondSeymourVertex := by
  constructor
  · rintro ⟨V, hF, hE, D, hD, hsink, v₀, huniq, -⟩ hopen
    obtain ⟨v, hne, hv⟩ := hopen D hsink v₀
    exact hne (huniq v hv)
  · intro h
    unfold SinkFreeSecondSeymourVertex at h
    push Not at h
    obtain ⟨V, hF, hE, D, hD, hsink, v₀, huniq⟩ := h
    exact ⟨V, hF, hE, D, hD, hsink, v₀,
      fun v hv => by_contra fun hne => huniq v hne hv, trivial⟩

theorem dual_perturbations_of_unique_seymour_conditional :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (D : OrientedGraph V)
      (_ : DecidableRel D.adj) (_ : ∀ v : V, 0 < D.outDeg v) (v₀ : V)
      (_ : D.IsSeymourVertex v₀) (_ : ∀ v : V, D.IsSeymourVertex v → v = v₀)
      (_ : ∀ η : V → ℚ, (∀ x : V, 0 < η x) → HasWeightedSNC D η), True) ↔
      ¬ WeightedSinkFreeSecondSeymourVertex := by
  constructor
  · rintro ⟨V, hF, hE, D, hD, hsink, v₀, hSey, huniq, hW, -⟩ hopen
    obtain ⟨v, hne, hv⟩ := hopen D hsink hW v₀ hSey
    exact hne (huniq v hv)
  · intro h
    unfold WeightedSinkFreeSecondSeymourVertex at h
    push Not at h
    obtain ⟨V, hF, hE, D, hD, hsink, hW, v₀, hSey, huniq⟩ := h
    exact ⟨V, hF, hE, D, hD, hsink, v₀, hSey,
      fun v hv => by_contra fun hne => huniq v hne hv, hW, trivial⟩

/-! ## Section 3: Affirmative and Negative Definition Tests -/

/-! ### Neighbourhoods, degrees and the basic graph structure (directed `3`-cycle) -/

theorem sanity_outNbr_pos : OrientedGraph.outNbr (CirculantConsec 3 1 (by decide)) 0 = {1} := by
  decide

theorem sanity_outNbr_neg : OrientedGraph.outNbr (CirculantConsec 3 1 (by decide)) 0 ≠ {2} := by
  decide

theorem sanity_inNbr_pos : OrientedGraph.inNbr (CirculantConsec 3 1 (by decide)) 0 = {2} := by
  decide

theorem sanity_inNbr_neg : OrientedGraph.inNbr (CirculantConsec 3 1 (by decide)) 0 ≠ {1} := by
  decide

theorem sanity_outDeg_pos : OrientedGraph.outDeg (CirculantConsec 3 1 (by decide)) 0 = 1 := by
  decide

theorem sanity_outDeg_neg : OrientedGraph.outDeg (CirculantConsec 3 1 (by decide)) 0 ≠ 2 := by
  decide

theorem sanity_inDeg_pos : OrientedGraph.inDeg (CirculantConsec 3 1 (by decide)) 0 = 1 := by
  decide

theorem sanity_inDeg_neg : OrientedGraph.inDeg (CirculantConsec 3 1 (by decide)) 0 ≠ 0 := by
  decide

theorem sanity_secondOutNbr_pos :
    OrientedGraph.secondOutNbr (CirculantConsec 3 1 (by decide)) 0 = {2} := by
  decide

/-- The out-neighbour `1` of `0` is excluded from the second out-neighbourhood. -/
theorem sanity_secondOutNbr_neg :
    OrientedGraph.secondOutNbr (CirculantConsec 3 1 (by decide)) 0 ≠ {1} := by
  decide

theorem sanity_secondInNbr_pos :
    OrientedGraph.secondInNbr (CirculantConsec 3 1 (by decide)) 0 = {1} := by
  decide

theorem sanity_secondInNbr_neg :
    OrientedGraph.secondInNbr (CirculantConsec 3 1 (by decide)) 0 ≠ {2} := by
  decide

theorem sanity_secondOutDeg_pos :
    OrientedGraph.secondOutDeg (CirculantConsec 3 1 (by decide)) 0 = 1 := by
  decide

theorem sanity_secondOutDeg_neg :
    OrientedGraph.secondOutDeg (CirculantConsec 3 1 (by decide)) 0 ≠ 0 := by
  decide

theorem sanity_secondInDeg_pos :
    OrientedGraph.secondInDeg (CirculantConsec 3 1 (by decide)) 0 = 1 := by
  decide

theorem sanity_secondInDeg_neg :
    OrientedGraph.secondInDeg (CirculantConsec 3 1 (by decide)) 0 ≠ 2 := by
  decide

theorem sanity_arcCount_pos : OrientedGraph.arcCount (CirculantConsec 3 1 (by decide)) = 3 := by
  decide

theorem sanity_arcCount_neg : OrientedGraph.arcCount (CirculantConsec 3 1 (by decide)) ≠ 6 := by
  decide

theorem sanity_converse_pos : OrientedGraph.converse (CirculantConsec 3 1 (by decide)) |>.adj 1 0 := by
  decide

theorem sanity_converse_neg :
    ¬ (OrientedGraph.converse (CirculantConsec 3 1 (by decide))).adj 0 1 := by
  decide

theorem sanity_CirculantConsec_pos : (CirculantConsec 3 1 (by decide)).adj 0 1 := by
  decide

theorem sanity_CirculantConsec_neg : ¬ (CirculantConsec 3 1 (by decide)).adj 1 0 := by
  decide

theorem sanity_IsEulerian_pos : OrientedGraph.IsEulerian (CirculantConsec 3 1 (by decide)) := by
  decide

/-- In `PisaNonTight6`, vertex `5` has out-degree `3` and in-degree `2`. -/
theorem sanity_IsEulerian_neg : ¬ OrientedGraph.IsEulerian PisaNonTight6 := by
  decide

theorem sanity_IsRegular_pos : OrientedGraph.IsRegular (CirculantConsec 3 1 (by decide)) 1 := by
  decide

theorem sanity_IsRegular_neg : ¬ OrientedGraph.IsRegular (CirculantConsec 3 1 (by decide)) 2 := by
  decide

theorem sanity_IsTournament_pos :
    OrientedGraph.IsTournament (CirculantConsec 3 1 (by decide)) :=
  cyc3_isTournament

theorem sanity_IsTournament_neg :
    ¬ OrientedGraph.IsTournament (CirculantConsec 3 0 (by decide)) := by
  unfold OrientedGraph.IsTournament
  decide

theorem sanity_IsStronglyConnected_pos :
    OrientedGraph.IsStronglyConnected (CirculantConsec 3 1 (by decide)) :=
  cyc3_reach

/-- The empty graph on three vertices is not strongly connected. -/
private theorem empty3_not_reach :
    ¬ Relation.ReflTransGen (CirculantConsec 3 0 (by decide)).adj 0 1 := by
  intro h
  rcases h.cases_head with h | ⟨c, hadj, -⟩
  · exact absurd h (by decide)
  · revert hadj
    revert c
    decide

theorem sanity_IsStronglyConnected_neg :
    ¬ OrientedGraph.IsStronglyConnected (CirculantConsec 3 0 (by decide)) :=
  fun h => empty3_not_reach (h 0 1)

/-! ### Seymour, Sullivan, tight and Pisa vertices -/

theorem sanity_IsSeymourVertex_pos :
    OrientedGraph.IsSeymourVertex (CirculantConsec 3 1 (by decide)) 0 := by
  unfold OrientedGraph.IsSeymourVertex
  decide

/-- Vertex `5` of `PisaNonTight6` has out-degree `3` but second out-degree `2`. -/
theorem sanity_IsSeymourVertex_neg : ¬ OrientedGraph.IsSeymourVertex PisaNonTight6 5 := by
  unfold OrientedGraph.IsSeymourVertex
  decide

theorem sanity_IsSeymourTightVertex_pos :
    OrientedGraph.IsSeymourTightVertex (CirculantConsec 3 1 (by decide)) 0 := by
  decide

theorem sanity_IsSeymourTightVertex_neg :
    ¬ OrientedGraph.IsSeymourTightVertex PisaNonTight6 5 := by
  decide

theorem sanity_IsSeymourTight_pos :
    OrientedGraph.IsSeymourTight (CirculantConsec 3 1 (by decide)) := by
  decide

theorem sanity_IsSeymourTight_neg : ¬ OrientedGraph.IsSeymourTight PisaNonTight6 := by
  decide

theorem sanity_IsSullivanVertex_pos :
    OrientedGraph.IsSullivanVertex (CirculantConsec 3 1 (by decide)) 0 := by
  unfold OrientedGraph.IsSullivanVertex
  decide

/-- Vertex `4` of `PisaNonTight6` has in-degree `3` but second out-degree `2`. -/
theorem sanity_IsSullivanVertex_neg : ¬ OrientedGraph.IsSullivanVertex PisaNonTight6 4 := by
  unfold OrientedGraph.IsSullivanVertex
  decide

theorem sanity_IsPisaGraph_pos : OrientedGraph.IsPisaGraph (CirculantConsec 3 1 (by decide)) :=
  ⟨cyc3_reach, by decide, ⟨0, by decide⟩⟩

theorem sanity_IsPisaGraph_neg :
    ¬ OrientedGraph.IsPisaGraph (CirculantConsec 3 0 (by decide)) :=
  fun h => empty3_not_reach (h.1 0 1)

/-! ### Traps and missed sets (directed `5`-cycle) -/

theorem sanity_trap_pos : OrientedGraph.trap (CirculantConsec 5 1 (by decide)) 0 = {1, 2, 3} := by
  decide

theorem sanity_trap_neg : OrientedGraph.trap (CirculantConsec 5 1 (by decide)) 0 ≠ {4} := by
  decide

theorem sanity_missedTo_pos :
    OrientedGraph.missedTo (CirculantConsec 5 1 (by decide)) 0 = {1, 2} := by
  decide

theorem sanity_missedTo_neg : OrientedGraph.missedTo (CirculantConsec 5 1 (by decide)) 0 ≠ ∅ := by
  decide

/-! ### Matchings and strong Seymour vertices -/

theorem sanity_IsStrongSeymourVertex_pos :
    OrientedGraph.IsStrongSeymourVertex (CirculantConsec 3 1 (by decide)) 0 :=
  ⟨fun u => u + 1, Set.injOn_of_injective (add_left_injective 1), by decide⟩

/-- In the path `0 → 1 → 2`, vertex `1` has an out-neighbour but no second out-neighbour. -/
theorem sanity_IsStrongSeymourVertex_neg :
    ¬ OrientedGraph.IsStrongSeymourVertex (delOneArc (CirculantConsec 3 1 (by decide)) 2 0) 1 := by
  rintro ⟨f, -, hf⟩
  have h2 : (2 : Fin 3) ∈ (delOneArc (CirculantConsec 3 1 (by decide)) 2 0).outNbr 1 := by decide
  have hempty : (delOneArc (CirculantConsec 3 1 (by decide)) 2 0).secondOutNbr 1 = ∅ := by decide
  have := (hf 2 h2).1
  rw [hempty] at this
  simp at this

theorem sanity_MaxMatchingAtLeast_pos :
    OrientedGraph.MaxMatchingAtLeast (CirculantConsec 3 1 (by decide)) 0 1 :=
  ⟨{1}, by decide, by decide, fun u => u + 1, Set.injOn_of_injective (add_left_injective 1), by decide⟩

theorem sanity_MaxMatchingAtLeast_neg :
    ¬ OrientedGraph.MaxMatchingAtLeast (CirculantConsec 3 1 (by decide)) 0 2 := by
  rintro ⟨S, hS, hc, -⟩
  have h1 := Finset.card_le_card hS
  have h2 : ((CirculantConsec 3 1 (by decide)).outNbr 0).card = 1 := by decide
  omega

theorem sanity_MaxMatchingAtMost_pos :
    OrientedGraph.MaxMatchingAtMost (CirculantConsec 3 1 (by decide)) 0 1 := by
  intro S hS _
  have h1 := Finset.card_le_card hS
  have h2 : ((CirculantConsec 3 1 (by decide)).outNbr 0).card = 1 := by decide
  omega

theorem sanity_MaxMatchingAtMost_neg :
    ¬ OrientedGraph.MaxMatchingAtMost (CirculantConsec 3 1 (by decide)) 0 0 := by
  intro h
  have := h {1} (by decide) ⟨fun u => u + 1, Set.injOn_of_injective (add_left_injective 1), by decide⟩
  simp at this

theorem sanity_HasExactMaxMatching_pos :
    OrientedGraph.HasExactMaxMatching (CirculantConsec 3 1 (by decide)) 0 1 :=
  ⟨sanity_MaxMatchingAtLeast_pos, sanity_MaxMatchingAtMost_pos⟩

theorem sanity_HasExactMaxMatching_neg :
    ¬ OrientedGraph.HasExactMaxMatching (CirculantConsec 3 1 (by decide)) 0 2 :=
  fun h => sanity_MaxMatchingAtLeast_neg h.1

/-! ### Paths and `m`-freeness -/

theorem sanity_HasPathLen_pos : OrientedGraph.HasPathLen (CirculantConsec 3 1 (by decide)) 3 0 0 := by
  simp only [OrientedGraph.HasPathLen]
  decide

theorem sanity_HasPathLen_neg :
    ¬ OrientedGraph.HasPathLen (CirculantConsec 3 1 (by decide)) 1 0 0 := by
  simp only [OrientedGraph.HasPathLen]
  decide

theorem sanity_IsMFree_pos : OrientedGraph.IsMFree (CirculantConsec 3 1 (by decide)) 2 := by
  intro k hk1 hk2 v h
  interval_cases k
  · simp only [OrientedGraph.HasPathLen] at h
    obtain ⟨w, hvw, rfl⟩ := h
    exact (CirculantConsec 3 1 (by decide)).loopless _ hvw
  · simp only [OrientedGraph.HasPathLen] at h
    obtain ⟨w, hvw, w', hww', rfl⟩ := h
    exact (CirculantConsec 3 1 (by decide)).asymm hvw hww'

theorem sanity_IsMFree_neg : ¬ OrientedGraph.IsMFree (CirculantConsec 3 1 (by decide)) 3 :=
  fun h => h 3 (by norm_num) le_rfl 0 sanity_HasPathLen_pos

/-! ### Named graphs and their adjacency tables -/

theorem sanity_D6_pos : D6.adj 0 1 := by decide

theorem sanity_D6_neg : ¬ D6.adj 0 3 := by decide

theorem sanity_r11AdjBool_pos : r11AdjBool 0 1 = true := by decide

theorem sanity_r11AdjBool_neg : r11AdjBool 1 0 ≠ true := by decide

theorem sanity_R11Star_pos : R11Star.adj 0 1 := by decide

theorem sanity_R11Star_neg : ¬ R11Star.adj 1 0 := by decide

theorem sanity_pisaNonTight6AdjBool_pos : pisaNonTight6AdjBool 0 4 = true := by decide

theorem sanity_pisaNonTight6AdjBool_neg : pisaNonTight6AdjBool 4 0 ≠ true := by decide

theorem sanity_PisaNonTight6_pos : PisaNonTight6.adj 5 4 := by decide

theorem sanity_PisaNonTight6_neg : ¬ PisaNonTight6.adj 4 5 := by decide

theorem sanity_dzitsoevOutMask_pos : dzitsoevOutMask 0 = 50 := by decide

theorem sanity_dzitsoevOutMask_neg : dzitsoevOutMask 0 ≠ 51 := by decide

theorem sanity_tourMaskOfOutMasks_pos :
    (tourMaskOfOutMasks dzitsoevOutMask dzitsoevOutMask_loop dzitsoevOutMask_tour).1 0 1 =
      true := by
  decide

theorem sanity_tourMaskOfOutMasks_neg :
    (tourMaskOfOutMasks dzitsoevOutMask dzitsoevOutMask_loop dzitsoevOutMask_tour).1 1 0 ≠
      true := by
  decide

theorem sanity_dzitsoevTourMask_pos : dzitsoevTourMask.1 0 4 = true := by decide

theorem sanity_dzitsoevTourMask_neg : dzitsoevTourMask.1 4 0 ≠ true := by decide

theorem sanity_TourMask_toOrientedGraph_pos : (TourMask.toOrientedGraph dzitsoevTourMask).adj 0 5 := by
  decide

theorem sanity_TourMask_toOrientedGraph_neg :
    ¬ (TourMask.toOrientedGraph dzitsoevTourMask).adj 5 0 := by
  decide

theorem sanity_DzitsoevQ_pos : DzitsoevQ.adj 0 1 := by decide

theorem sanity_DzitsoevQ_neg : ¬ DzitsoevQ.adj 1 0 := by decide

theorem sanity_TourMask_pos : ∃ T : TourMask 2, T.1 0 1 = true :=
  ⟨⟨fun i j => decide (i.val < j.val), by decide, by decide⟩, rfl⟩

theorem sanity_TourMask_neg : ¬ ∃ T : TourMask 2, T.1 0 1 = true ∧ T.1 1 0 = true := by
  rintro ⟨T, h1, h2⟩
  have := T.2.2 0 1 (by decide)
  rw [h1, h2] at this
  simp at this

theorem sanity_dzitsoev36Sizes_pos : dzitsoev36Sizes 0 = 7 := by decide

theorem sanity_dzitsoev36Sizes_neg : dzitsoev36Sizes 0 ≠ 3 := by decide

theorem sanity_dzitsoevDel05Sizes_pos : dzitsoevDel05Sizes 0 = 8 := by decide

theorem sanity_dzitsoevDel05Sizes_neg : dzitsoevDel05Sizes 0 ≠ 7 := by decide

theorem sanity_delOneArc_pos : (delOneArc (CirculantConsec 3 1 (by decide)) 2 0).adj 0 1 := by
  decide

theorem sanity_delOneArc_neg : ¬ (delOneArc (CirculantConsec 3 1 (by decide)) 2 0).adj 2 0 := by
  decide

theorem sanity_delTwoArcs_pos :
    (delTwoArcs (CirculantConsec 3 1 (by decide)) 2 0 1 2).adj 0 1 := by
  decide

theorem sanity_delTwoArcs_neg :
    ¬ (delTwoArcs (CirculantConsec 3 1 (by decide)) 2 0 1 2).adj 1 2 := by
  decide

/-! ### Products and blow-ups -/

theorem sanity_lexProd_pos :
    (lexProd (CirculantConsec 3 1 (by decide)) (fun _ => CirculantConsec 3 1 (by decide))).adj
      (⟨0, 0⟩ : Σ _ : Fin 3, Fin 3) ⟨0, 1⟩ := by
  decide

theorem sanity_lexProd_neg :
    ¬ (lexProd (CirculantConsec 3 1 (by decide)) (fun _ => CirculantConsec 3 1 (by decide))).adj
      (⟨0, 1⟩ : Σ _ : Fin 3, Fin 3) ⟨0, 0⟩ := by
  decide

theorem sanity_emptyBlowup_pos :
    (emptyBlowup (CirculantConsec 3 1 (by decide)) (fun _ => 2)).adj
      (⟨0, 0⟩ : Σ _ : Fin 3, Fin 2) ⟨1, 1⟩ := by
  decide

theorem sanity_emptyBlowup_neg :
    ¬ (emptyBlowup (CirculantConsec 3 1 (by decide)) (fun _ => 2)).adj
      (⟨0, 0⟩ : Σ _ : Fin 3, Fin 2) ⟨0, 1⟩ := by
  decide

theorem sanity_ttBlowup_pos :
    (ttBlowup (CirculantConsec 3 1 (by decide)) (fun _ => 2)).adj
      (⟨0, 0⟩ : Σ _ : Fin 3, Fin 2) ⟨0, 1⟩ := by
  decide

theorem sanity_ttBlowup_neg :
    ¬ (ttBlowup (CirculantConsec 3 1 (by decide)) (fun _ => 2)).adj
      (⟨0, 1⟩ : Σ _ : Fin 3, Fin 2) ⟨0, 0⟩ := by
  decide

/-- In the path `0 → 1 → 2`, the out-neighbour `2` of `1` is a sink, so `S = {2}` violates
Hall's condition at `1` with unit part sizes. -/
theorem sanity_HasBlowupHallViolation_pos :
    HasBlowupHallViolation (delOneArc (CirculantConsec 3 1 (by decide)) 2 0) (fun _ => 1) 1 :=
  ⟨{2}, by decide, by decide, by decide⟩

theorem sanity_HasBlowupHallViolation_neg :
    ¬ HasBlowupHallViolation (CirculantConsec 3 1 (by decide)) (fun _ => 1) 0 := by
  unfold HasBlowupHallViolation
  decide

/-! ### Circulant graphs -/

theorem sanity_CirculantGraph_pos :
    (CirculantGraph ({1} : Finset (ZMod 3)) (by decide) (by decide)).adj 0 1 := by
  decide

theorem sanity_CirculantGraph_neg :
    ¬ (CirculantGraph ({1} : Finset (ZMod 3)) (by decide) (by decide)).adj 1 0 := by
  decide

theorem sanity_IsCirculantTournamentConnSet_pos : IsCirculantTournamentConnSet 3 {1} := by
  decide

theorem sanity_IsCirculantTournamentConnSet_neg : ¬ IsCirculantTournamentConnSet 3 {1, 2} := by
  decide

theorem sanity_CirculantTournamentConnSet_pos : Nonempty (CirculantTournamentConnSet 3) :=
  ⟨⟨{1}, sanity_IsCirculantTournamentConnSet_pos⟩⟩

/-- In `ZMod 2`, `1 = -1`, so no connection set can contain exactly one of `1` and `-1`. -/
theorem sanity_CirculantTournamentConnSet_neg : ¬ Nonempty (CirculantTournamentConnSet 2) := by
  rintro ⟨⟨S, -, hasymm, htour⟩⟩
  have hneg : (-1 : ZMod 2) = 1 := by decide
  have h1 : (1 : ZMod 2) ∈ S := by
    rcases htour 1 (by decide) with h | h
    · exact h
    · rwa [hneg] at h
  exact hasymm 1 h1 (by rwa [hneg])

/-! ### Oriented matrices and their isomorphism classes -/





theorem sanity_IsOrientedMatrix_pos :
    IsOrientedMatrix (fun u v : Fin 2 => decide (u.val = 0 ∧ v.val = 1)) := by
  decide

theorem sanity_IsOrientedMatrix_neg : ¬ IsOrientedMatrix (fun _ _ : Fin 2 => true) := by
  decide

theorem sanity_OrientedMatrix_pos : ∃ M : OrientedMatrix 2, M.1 0 1 = true :=
  ⟨(⟨fun u v : Fin 2 => decide (u.val = 0 ∧ v.val = 1), by decide⟩ : OrientedMatrix 2), rfl⟩

theorem sanity_OrientedMatrix_neg : ¬ ∃ M : OrientedMatrix 1, M.1 0 0 = true := by
  rintro ⟨M, h⟩
  rw [M.2.1 0] at h
  exact Bool.false_ne_true h

theorem sanity_OrientedMatrix_toOrientedGraph_pos :
    (OrientedMatrix.toOrientedGraph (⟨fun u v : Fin 3 => decide (v.val = (u.val + 1) % 3), by decide⟩ : OrientedMatrix 3)).adj 0 1 := by
  decide

theorem sanity_OrientedMatrix_toOrientedGraph_neg :
    ¬ (OrientedMatrix.toOrientedGraph (⟨fun u v : Fin 3 => decide (v.val = (u.val + 1) % 3), by decide⟩ : OrientedMatrix 3)).adj 1 0 := by
  decide

theorem sanity_EulerTightMatrix_pos : ∃ M : EulerTightMatrix 3, M.1 = (⟨fun u v : Fin 3 => decide (v.val = (u.val + 1) % 3), by decide⟩ : OrientedMatrix 3) :=
  ⟨⟨(⟨fun u v : Fin 3 => decide (v.val = (u.val + 1) % 3), by decide⟩ : OrientedMatrix 3), by decide, by decide⟩, rfl⟩

/-- The single arc `0 → 1` is not Eulerian, so it is not an Euler-tight matrix. -/
theorem sanity_EulerTightMatrix_neg : ¬ ∃ M : EulerTightMatrix 2, M.1 = (⟨fun u v : Fin 2 => decide (u.val = 0 ∧ v.val = 1), by decide⟩ : OrientedMatrix 2) := by
  rintro ⟨⟨M, hE, -⟩, rfl⟩
  revert hE
  decide

theorem sanity_RegTightMatrix_pos : ∃ M : RegTightMatrix 3 1, M.1 = (⟨fun u v : Fin 3 => decide (v.val = (u.val + 1) % 3), by decide⟩ : OrientedMatrix 3) :=
  ⟨⟨(⟨fun u v : Fin 3 => decide (v.val = (u.val + 1) % 3), by decide⟩ : OrientedMatrix 3), by decide, by decide⟩, rfl⟩

theorem sanity_RegTightMatrix_neg : ¬ ∃ M : RegTightMatrix 2 1, M.1 = (⟨fun u v : Fin 2 => decide (u.val = 0 ∧ v.val = 1), by decide⟩ : OrientedMatrix 2) := by
  rintro ⟨⟨M, hR, -⟩, rfl⟩
  revert hR
  decide

theorem sanity_Iso_pos :
    Nonempty ((OrientedMatrix.toOrientedGraph (⟨fun u v : Fin 3 => decide (v.val = (u.val + 1) % 3), by decide⟩ : OrientedMatrix 3)).Iso (OrientedMatrix.toOrientedGraph (⟨fun u v : Fin 3 => decide (u.val = (v.val + 1) % 3), by decide⟩ : OrientedMatrix 3))) :=
  ⟨⟨Equiv.swap 1 2, by decide⟩⟩

/-- An isomorphism would send the arc `0 → 1` of the cycle to an arc of the empty graph. -/
theorem sanity_Iso_neg :
    ¬ Nonempty
      ((OrientedMatrix.toOrientedGraph (⟨fun u v : Fin 3 => decide (v.val = (u.val + 1) % 3), by decide⟩ : OrientedMatrix 3)).Iso (OrientedMatrix.toOrientedGraph (⟨fun _ _ : Fin 3 => false, by decide⟩ : OrientedMatrix 3))) := by
  rintro ⟨e⟩
  exact Bool.false_ne_true ((e.map_adj' 0 1).1 (by decide))

theorem sanity_eulerTightSetoid_pos :
    (eulerTightSetoid 3).r ⟨(⟨fun u v : Fin 3 => decide (v.val = (u.val + 1) % 3), by decide⟩ : OrientedMatrix 3), by decide, by decide⟩ ⟨(⟨fun u v : Fin 3 => decide (u.val = (v.val + 1) % 3), by decide⟩ : OrientedMatrix 3), by decide, by decide⟩ :=
  sanity_Iso_pos

theorem sanity_eulerTightSetoid_neg :
    ¬ (eulerTightSetoid 3).r ⟨(⟨fun u v : Fin 3 => decide (v.val = (u.val + 1) % 3), by decide⟩ : OrientedMatrix 3), by decide, by decide⟩ ⟨(⟨fun _ _ : Fin 3 => false, by decide⟩ : OrientedMatrix 3), by decide, by decide⟩ :=
  sanity_Iso_neg

theorem sanity_EulerTightClasses_pos :
    (Quotient.mk (eulerTightSetoid 3) ⟨(⟨fun u v : Fin 3 => decide (v.val = (u.val + 1) % 3), by decide⟩ : OrientedMatrix 3), by decide, by decide⟩ : EulerTightClasses 3) =
      Quotient.mk (eulerTightSetoid 3) ⟨(⟨fun u v : Fin 3 => decide (u.val = (v.val + 1) % 3), by decide⟩ : OrientedMatrix 3), by decide, by decide⟩ :=
  Quotient.sound sanity_eulerTightSetoid_pos

theorem sanity_EulerTightClasses_neg :
    (Quotient.mk (eulerTightSetoid 3) ⟨(⟨fun u v : Fin 3 => decide (v.val = (u.val + 1) % 3), by decide⟩ : OrientedMatrix 3), by decide, by decide⟩ : EulerTightClasses 3) ≠
      Quotient.mk (eulerTightSetoid 3) ⟨(⟨fun _ _ : Fin 3 => false, by decide⟩ : OrientedMatrix 3), by decide, by decide⟩ :=
  fun h => sanity_eulerTightSetoid_neg (Quotient.exact h)

theorem sanity_EulerTightClasses_card_three_pos : Nonempty (EulerTightClasses 3 ≃ Fin 2) :=
  prop_convcensus.2.1.2.2.1

theorem sanity_EulerTightClasses_card_three_neg : ¬ Nonempty (EulerTightClasses 3 ≃ Fin 1) := by
  rintro ⟨e⟩
  obtain ⟨f⟩ := sanity_EulerTightClasses_card_three_pos
  have h := Fintype.card_congr (f.symm.trans e)
  simp at h

/-! ### Weights and the weighted second neighbourhood property -/

theorem sanity_unitPerturbWeight_pos : unitPerturbWeight (0 : Fin 2) 0 = 3 / 2 := by
  simp [unitPerturbWeight]

theorem sanity_unitPerturbWeight_neg : unitPerturbWeight (0 : Fin 2) 1 ≠ 3 / 2 := by
  simp [unitPerturbWeight]
  norm_num

theorem sanity_HasWeightedSNC_pos :
    HasWeightedSNC (CirculantConsec 3 1 (by decide)) (unitPerturbWeight (1 : Fin 3)) :=
  cyc3_weighted

/-- With no vertices there is no vertex at which the weighted condition can hold. -/
theorem sanity_HasWeightedSNC_neg :
    ¬ HasWeightedSNC (emptyBlowup (CirculantConsec 3 1 (by decide)) (fun _ => 0)) (fun _ => 1) := by
  rintro ⟨⟨_, v⟩, -⟩
  exact v.elim0

/-! ### Polynomials, roots and the Lemma 22 algebra -/

theorem sanity_P_HP_pos : P_HP 1 = -1 := by norm_num [P_HP]

theorem sanity_P_HP_neg : P_HP 1 ≠ 0 := by norm_num [P_HP]

theorem sanity_P3_star_pos : P3_star 0 = -22378050 := by norm_num [P3_star]

theorem sanity_P3_star_neg : P3_star 0 ≠ 0 := by norm_num [P3_star]

theorem sanity_P4_star_pos : P4_star 0 = -169364196 := by norm_num [P4_star]

theorem sanity_P4_star_neg : P4_star 0 ≠ 0 := by norm_num [P4_star]

theorem sanity_P5_star_pos : P5_star 0 = -13743810756 := by norm_num [P5_star]

theorem sanity_P5_star_neg : P5_star 0 ≠ 0 := by norm_num [P5_star]

theorem sanity_gammaHP_pos : gammaHP ∈ Set.Icc (0 : ℝ) 1 ∧ P_HP gammaHP = 0 :=
  (Classical.choose_spec P_HP_existsUnique_root).1

theorem sanity_gammaHP_neg : gammaHP ≠ 1 := ne_of_lt gammaHP_lt_one

theorem sanity_gamma3Star_pos :
    gamma3Star ∈ Set.Icc (715 / 1000 : ℝ) (720 / 1000) ∧ P3_star gamma3Star = 0 :=
  (Classical.choose_spec P3_star_existsUnique_root).1

theorem sanity_gamma3Star_neg : gamma3Star ≠ 0 := by
  have h := (Classical.choose_spec P3_star_existsUnique_root).1.1.1
  intro h0
  change (715 / 1000 : ℝ) ≤ gamma3Star at h
  rw [h0] at h
  norm_num at h

theorem sanity_gamma4Star_pos :
    gamma4Star ∈ Set.Icc (715 / 1000 : ℝ) (720 / 1000) ∧ P4_star gamma4Star = 0 :=
  (Classical.choose_spec P4_star_existsUnique_root).1

theorem sanity_gamma4Star_neg : gamma4Star ≠ 0 := by
  have h := (Classical.choose_spec P4_star_existsUnique_root).1.1.1
  intro h0
  change (715 / 1000 : ℝ) ≤ gamma4Star at h
  rw [h0] at h
  norm_num at h

theorem sanity_gamma5Star_pos :
    gamma5Star ∈ Set.Icc (715 / 1000 : ℝ) (720 / 1000) ∧ P5_star gamma5Star = 0 :=
  (Classical.choose_spec P5_star_existsUnique_root).1

theorem sanity_gamma5Star_neg : gamma5Star ≠ 0 := by
  have h := (Classical.choose_spec P5_star_existsUnique_root).1.1.1
  intro h0
  change (715 / 1000 : ℝ) ≤ gamma5Star at h
  rw [h0] at h
  norm_num at h

theorem sanity_hpInvPoly_pos : hpInvPoly 0 = -1 / 2 := by norm_num [hpInvPoly]

theorem sanity_hpInvPoly_neg : hpInvPoly 0 ≠ 0 := by norm_num [hpInvPoly]

theorem sanity_m3InvPoly_pos : m3InvPoly 0 = -7463 / 6690 := by norm_num [m3InvPoly]

theorem sanity_m3InvPoly_neg : m3InvPoly 0 ≠ 0 := by norm_num [m3InvPoly]

theorem sanity_m4InvPoly_pos : m4InvPoly 0 = -13993 / 13014 := by norm_num [m4InvPoly]

theorem sanity_m4InvPoly_neg : m4InvPoly 0 ≠ 0 := by norm_num [m4InvPoly]

theorem sanity_m5InvPoly_pos : m5InvPoly 0 = -126083 / 117234 := by norm_num [m5InvPoly]

theorem sanity_m5InvPoly_neg : m5InvPoly 0 ≠ 0 := by norm_num [m5InvPoly]

theorem sanity_wParam_pos : wParam 0 0 1 = 3 := by norm_num [wParam]

theorem sanity_wParam_neg : wParam 0 0 1 ≠ 0 := by norm_num [wParam]

theorem sanity_thetaParam_pos : thetaParam 0 0 1 = 0 := by norm_num [thetaParam, wParam]

theorem sanity_thetaParam_neg : thetaParam 0 0 1 ≠ 1 := by norm_num [thetaParam, wParam]

theorem sanity_hpReducedVec_pos : (hpReducedVec 1 0 0 1 0 0 0).x13 = 2 := by
  norm_num [hpReducedVec]

theorem sanity_hpReducedVec_neg : (hpReducedVec 1 0 0 1 0 0 0).x11 ≠ 1 := by
  norm_num [hpReducedVec]


theorem sanity_Lemma22Vec_d1_pos : Lemma22Vec.d1 (⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22Vec) = 1 := by norm_num [Lemma22Vec.d1]

theorem sanity_Lemma22Vec_d1_neg : Lemma22Vec.d1 (⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22Vec) ≠ 0 := by norm_num [Lemma22Vec.d1]

theorem sanity_Lemma22Vec_d2_pos : Lemma22Vec.d2 (⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22Vec) = 1 := by norm_num [Lemma22Vec.d2]

theorem sanity_Lemma22Vec_d2_neg : Lemma22Vec.d2 (⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22Vec) ≠ 0 := by norm_num [Lemma22Vec.d2]

theorem sanity_Lemma22Vec_d3_pos : Lemma22Vec.d3 (⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22Vec) = 0 := by norm_num [Lemma22Vec.d3]

theorem sanity_Lemma22Vec_d3_neg : Lemma22Vec.d3 (⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22Vec) ≠ 1 := by norm_num [Lemma22Vec.d3]

theorem sanity_evalLemma22F_pos : evalLemma22F (⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22Vec) (-2) = 1 / 2 := by norm_num [evalLemma22F]

theorem sanity_evalLemma22F_neg : evalLemma22F (⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22Vec) 1 ≠ 0 := by norm_num [evalLemma22F]

theorem sanity_evalMFreeF_pos : evalMFreeF 0 0 (⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22Vec) (-2) = 1 / 2 := by
  norm_num [evalMFreeF, evalLemma22F]

theorem sanity_evalMFreeF_neg : evalMFreeF 0 0 (⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22Vec) 1 ≠ 0 := by
  norm_num [evalMFreeF, evalLemma22F]

/-- `(⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22Vec)` is feasible at `μ = 2`, `w = -2`, where `F = 1/2 > 0`. -/
theorem sanity_IsLemma22Feasible_pos : IsLemma22Feasible (⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22Vec) 2 (-2) := by
  norm_num [IsLemma22Feasible, evalLemma22F, Lemma22Vec.d1, Lemma22Vec.d2, Lemma22Vec.d3]

/-- At `w = 1` the objective of `(⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22Vec)` is `-1`, so the last constraint fails. -/
theorem sanity_IsLemma22Feasible_neg : ¬ IsLemma22Feasible (⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22Vec) 2 1 := by
  norm_num [IsLemma22Feasible, evalLemma22F, Lemma22Vec.d1, Lemma22Vec.d2, Lemma22Vec.d3]


theorem sanity_Lemma22VecQ_toReal_pos : (Lemma22VecQ.toReal (⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22VecQ)).x21 = 1 := by
  norm_num [Lemma22VecQ.toReal]

theorem sanity_Lemma22VecQ_toReal_neg : (Lemma22VecQ.toReal (⟨1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩ : Lemma22VecQ)).x12 ≠ 1 := by
  norm_num [Lemma22VecQ.toReal]

end SeymourSNC.Sanity
