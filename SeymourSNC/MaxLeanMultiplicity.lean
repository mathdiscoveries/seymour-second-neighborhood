/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SeymourSNC.Basic
public import SeymourSNC.StrongSeymourAndZeroSlack
public import SeymourSNC.FarkasEngine
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Fintype.Perm

import Mathlib.Tactic
import SeymourSNC.MaxLeanMFree

/-!
# Max Lean Hardening (Part 2): Forcing Lemma, Dual Perturbations, and Two Seymour Vertices (`n ≤ 7`)

Formalizes ALL remaining multiplicity claims of `papers/seymour-second-neighborhood/draft1`
(Section 3.4) in 100% pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only):

1. **Lemma `lem:forcing` (`forcing_outDeg_ge_three_of_unique_seymour`):**
   If $D$ is a finite sink-free oriented graph in which $v_0$ is the unique Seymour vertex, then
   every $v \ne v_0$ satisfies $d^+(v) \ge 3$, and if $d^+(v_0) = 1$ with $v_0 \to u$, then
   $N^{++}(v_0) = N^+(u)$ and $d^+(u) \ge 3$.
2. **Proposition `prop:dual` (`dual_perturbations_of_unique_seymour`):**
   Under positive rational weighted SNC, any sink-free oriented graph with unique Seymour vertex
   $v_0$ has positive slack $s = \sigma(v_0) \ge 1$ and witnesses $v_1, v_2 \ne v_0$ achieving the
   exact dual ceiling perturbation inequalities.
3. **Theorem `thm:seven` (`two_seymour_vertices_card_le_seven`):**
   Every nonempty sink-free oriented graph on at most $7$ vertices has at least two distinct
   Seymour vertices.
   - For $1 \le n \le 6$: pure arithmetic consequence of `lem:forcing` (no search needed!).
   - For $n = 7$: no-Seymour-vertex case eliminated via `regular_tournament_all_strong_of_le_four`;
     unique-Seymour-vertex case reduced via `lem:forcing` + `Fin 7` symmetry canonicalization to
     20 canonical `(missing_pairs, outNbr 0)` branches, each exhaustively refuted by a pure-kernel
     budget-pruned bitmask DFS verifier (`decide`).
-/

@[expose] public section

namespace SeymourSNC

open Finset OrientedGraph

/-! ## Section 1: Lemma `lem:forcing` & Existence of a Seymour Vertex for `n ≤ 7` -/

section ForcingAndExistence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every sink-free oriented graph vertex of out-degree 1 is automatically a Seymour vertex. -/
theorem isSeymourVertex_of_outDeg_one (D : OrientedGraph V) [DecidableRel D.adj]
    (hsink : ∀ v : V, 0 < D.outDeg v) {v : V} (h1 : D.outDeg v = 1) :
    D.IsSeymourVertex v := by
  obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp h1
  have hvu : D.adj v u := D.mem_outNbr.mp (huEq ▸ Finset.mem_singleton_self u)
  obtain ⟨w, hw⟩ : (D.outNbr u).Nonempty := Finset.card_pos.mp (hsink u)
  have huw : D.adj u w := D.mem_outNbr.mp hw
  have hw_sec : w ∈ D.secondOutNbr v := by
    rw [D.mem_secondOutNbr]
    refine ⟨fun h => D.asymm hvu (h ▸ huw), ?_, u, hvu, huw⟩
    intro hvw
    have hw_mem : w ∈ D.outNbr v := D.mem_outNbr.mpr hvw
    rw [huEq, Finset.mem_singleton] at hw_mem
    exact D.loopless u (hw_mem ▸ huw)
  have hpos : 1 ≤ D.secondOutDeg v := Finset.card_pos.mpr ⟨w, hw_sec⟩
  unfold IsSeymourVertex; omega

/-- If `d^+(v) = 2` in a sink-free oriented graph and `v` is NOT a Seymour vertex, then
some out-neighbor `b ∈ N^+(v)` has `d^+(b) = 1`. -/
private theorem exists_outNbr_outDeg_one_of_outDeg_two_not_seymour
    (D : OrientedGraph V) [DecidableRel D.adj]
    (hsink : ∀ v : V, 0 < D.outDeg v) {v : V}
    (h2 : D.outDeg v = 2) (hnot : ¬ D.IsSeymourVertex v) :
    ∃ a b : V, D.outNbr v = {a, b} ∧ a ≠ b ∧ ¬ D.adj b a ∧ D.outDeg b = 1 ∧
      ∀ z ∈ D.outNbr b, z ∈ D.secondOutNbr v := by
  obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp h2
  have hsec_le : D.secondOutDeg v ≤ 1 := by
    unfold IsSeymourVertex at hnot; omega
  -- Pick (a, b) among {(x, y), (y, x)} so that ¬ D.adj b a
  have hpair : ∃ a b : V, D.outNbr v = {a, b} ∧ a ≠ b ∧ ¬ D.adj b a := by
    by_cases h : D.adj y x
    · exact ⟨y, x, by rw [hEq, Finset.pair_comm], hxy.symm, D.asymm h⟩
    · exact ⟨x, y, hEq, hxy, h⟩
  obtain ⟨a, b, hEq', hab, hnba⟩ := hpair
  have hvb : D.adj v b := D.mem_outNbr.mp (hEq' ▸ by simp)
  have hsub : D.outNbr b ⊆ D.secondOutNbr v := by
    intro z hz
    have hbz : D.adj b z := D.mem_outNbr.mp hz
    rw [D.mem_secondOutNbr]
    refine ⟨fun h => D.asymm hvb (h ▸ hbz), ?_, b, hvb, hbz⟩
    intro hvz
    have hz_mem : z ∈ D.outNbr v := D.mem_outNbr.mpr hvz
    rw [hEq'] at hz_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
    rcases hz_mem with rfl | rfl
    · exact hnba hbz
    · exact D.loopless _ hbz
  have hb_le : D.outDeg b ≤ 1 := (Finset.card_le_card hsub).trans hsec_le
  have hb_pos := hsink b
  exact ⟨a, b, hEq', hab, hnba, by omega, fun z hz => hsub hz⟩

/-- **Lemma `lem:forcing` (Forcing Lemma):**
Let $D$ be a finite sink-free oriented graph in which $v_0$ is the unique Seymour vertex.
Then:
1. every vertex $v \ne v_0$ satisfies $d^+(v) \ge 3$;
2. if $d^+(v_0) = 1$ with $v_0 \to u$, then $N^{++}(v_0) = N^+(u)$ and $d^+(u) \ge 3$. -/
theorem forcing_outDeg_ge_three_of_unique_seymour
    (D : OrientedGraph V) [DecidableRel D.adj]
    (hsink : ∀ v : V, 0 < D.outDeg v) {v₀ : V}
    (huniq : ∀ v : V, D.IsSeymourVertex v → v = v₀) :
    (∀ v : V, v ≠ v₀ → 3 ≤ D.outDeg v) ∧
    (∀ u : V, D.outDeg v₀ = 1 → D.adj v₀ u → D.secondOutNbr v₀ = D.outNbr u ∧ 3 ≤ D.outDeg u) := by
  have hge2 : ∀ v : V, v ≠ v₀ → 2 ≤ D.outDeg v := by
    intro v hne
    have hpos := hsink v
    by_contra hlt
    have h1 : D.outDeg v = 1 := by omega
    exact hne (huniq v (isSeymourVertex_of_outDeg_one D hsink h1))
  -- Helper: if v ≠ v₀ has outDeg v = 2, then v → v₀ and d^+(v₀) = 1!
  have hdeg2_hits_v0 : ∀ v : V, v ≠ v₀ → D.outDeg v = 2 →
      ∃ a u : V, D.outNbr v = {a, v₀} ∧ a ≠ v₀ ∧ D.outNbr v₀ = {u} ∧ D.secondOutNbr v = {u} ∧
        D.outNbr a = {v₀, u} := by
    intro v hne h2
    have hnot : ¬ D.IsSeymourVertex v := fun h => hne (huniq v h)
    obtain ⟨a, b, hEq, hab, hnba, hb1, hbsub⟩ :=
      exists_outNbr_outDeg_one_of_outDeg_two_not_seymour D hsink h2 hnot
    have hbv0 : b = v₀ := by
      by_contra hbne
      have := hge2 b hbne
      omega
    subst hbv0
    obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hb1
    have hv0u : D.adj b u := D.mem_outNbr.mp (huEq ▸ Finset.mem_singleton_self u)
    have hu_sec : u ∈ D.secondOutNbr v := hbsub u (huEq ▸ Finset.mem_singleton_self u)
    have hsec_eq : D.secondOutNbr v = {u} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_contra hxne
        have h2le : ({u, x} : Finset V).card ≤ D.secondOutDeg v := by
          apply Finset.card_le_card
          intro y hy; simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl <;> assumption
        rw [Finset.card_pair (Ne.symm (Finset.mem_singleton.not.mp hxne))] at h2le
        exact hnot (by unfold IsSeymourVertex; omega)
      · rw [Finset.card_singleton]; exact Finset.card_pos.mpr ⟨u, hu_sec⟩
    have hva : D.adj v a := D.mem_outNbr.mp (hEq ▸ by simp)
    have ha_sub : D.outNbr a ⊆ {b, u} := by
      intro z hz
      have haz : D.adj a z := D.mem_outNbr.mp hz
      by_cases hzv : z ∈ D.outNbr v
      · rw [hEq] at hzv
        simp only [mem_insert, mem_singleton] at hzv
        rcases hzv with rfl | rfl
        · exact absurd haz (D.loopless _)
        · exact Finset.mem_insert_self _ {u}
      · have hz_sec : z ∈ D.secondOutNbr v := by
          rw [D.mem_secondOutNbr]
          exact ⟨fun h => D.asymm hva (h ▸ haz), fun h => hzv (D.mem_outNbr.mpr h), a, hva, haz⟩
        rw [hsec_eq, Finset.mem_singleton] at hz_sec
        subst hz_sec
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
    have hbu : b ≠ u := fun h => D.loopless b (h ▸ hv0u)
    have ha_ge2 : 2 ≤ D.outDeg a := hge2 a hab
    have ha_eq : D.outNbr a = {b, u} := by
      apply Finset.eq_of_subset_of_card_le ha_sub
      rw [Finset.card_pair hbu]; exact ha_ge2
    exact ⟨a, u, hEq, hab, huEq, hsec_eq, ha_eq⟩
  have hge3 : ∀ v : V, v ≠ v₀ → 3 ≤ D.outDeg v := by
    intro v hne
    have hv2 := hge2 v hne
    by_contra hlt
    have hv_eq2 : D.outDeg v = 2 := by omega
    obtain ⟨a, u, _, hav0, hv0u_eq, _, ha_eq⟩ := hdeg2_hits_v0 v hne hv_eq2
    have hv0u : D.adj v₀ u := D.mem_outNbr.mp (hv0u_eq ▸ Finset.mem_singleton_self u)
    have huv0 : u ≠ v₀ := fun h => D.loopless v₀ (h ▸ hv0u)
    have hau : D.adj a u := D.mem_outNbr.mp (ha_eq ▸ by simp)
    have ha_deg : D.outDeg a = 2 := by
      unfold outDeg; rw [ha_eq, Finset.card_pair huv0.symm]
    have hu_ge3 : 3 ≤ D.outDeg u := by
      have hu2 := hge2 u huv0
      by_contra hult
      have hu_eq2 : D.outDeg u = 2 := by omega
      obtain ⟨_, _, hu_out, _, _, _, _⟩ := hdeg2_hits_v0 u huv0 hu_eq2
      have huv0_adj : D.adj u v₀ := D.mem_outNbr.mp (hu_out ▸ by simp)
      exact D.asymm hv0u huv0_adj
    -- Every out-neighbor z of u lies in secondOutNbr a
    have hu_sub : D.outNbr u ⊆ D.secondOutNbr a := by
      intro z hz
      have huz : D.adj u z := D.mem_outNbr.mp hz
      rw [D.mem_secondOutNbr]
      refine ⟨fun h => D.asymm hau (h ▸ huz), ?_, u, hau, huz⟩
      intro haz
      have hz_mem : z ∈ D.outNbr a := D.mem_outNbr.mpr haz
      rw [ha_eq] at hz_mem
      simp only [mem_insert, mem_singleton] at hz_mem
      rcases hz_mem with rfl | rfl
      · exact D.asymm hv0u huz
      · exact D.loopless _ huz
    have ha_sec : 3 ≤ D.secondOutDeg a := hu_ge3.trans (Finset.card_le_card hu_sub)
    have ha_sey : D.IsSeymourVertex a := by unfold IsSeymourVertex; omega
    exact hav0 (huniq a ha_sey)
  refine ⟨hge3, ?_⟩
  intro u h1 hv0u
  have huv0 : u ≠ v₀ := fun h => D.loopless v₀ (h ▸ hv0u)
  have huEq : D.outNbr v₀ = {u} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have hcard := h1
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
      have hu_in : u ∈ D.outNbr v₀ := D.mem_outNbr.mpr hv0u
      rw [hy, Finset.mem_singleton] at hu_in
      rw [hy, Finset.mem_singleton] at hx
      exact Finset.mem_singleton.mpr (hx.trans hu_in.symm)
    · rw [Finset.card_singleton]; unfold outDeg at h1; omega
  have hsec : D.secondOutNbr v₀ = D.outNbr u := by
    ext w
    simp only [mem_secondOutNbr, mem_outNbr]
    constructor
    · rintro ⟨_, _, x, hv0x, hxw⟩
      have hx : x = u := Finset.mem_singleton.mp (huEq ▸ D.mem_outNbr.mpr hv0x)
      exact hx ▸ hxw
    · intro huw
      refine ⟨fun h => D.asymm hv0u (h ▸ huw), ?_, u, hv0u, huw⟩
      intro hv0w
      have hw : w = u := Finset.mem_singleton.mp (huEq ▸ D.mem_outNbr.mpr hv0w)
      exact D.loopless u (hw ▸ huw)
  exact ⟨hsec, hge3 u huv0⟩

/-- Every nonempty sink-free oriented graph on at most 7 vertices has at least one Seymour vertex. -/
theorem exists_seymourVertex_of_sinkFree_card_le_seven
    (D : OrientedGraph V) [DecidableRel D.adj]
    (hne : Nonempty V) (hle : Fintype.card V ≤ 7)
    (hsink : ∀ v : V, 0 < D.outDeg v) :
    ∃ v : V, D.IsSeymourVertex v := by
  by_contra hno
  push Not at hno
  have hge3 : ∀ v : V, 3 ≤ D.outDeg v := by
    intro v
    have hpos := hsink v
    have hne1 : D.outDeg v ≠ 1 := fun h1 => hno v (isSeymourVertex_of_outDeg_one D hsink h1)
    have hne2 : D.outDeg v ≠ 2 := by
      intro h2
      obtain ⟨_, b, _, _, _, hb1, _⟩ :=
        exists_outNbr_outDeg_one_of_outDeg_two_not_seymour D hsink h2 (hno v)
      exact hno b (isSeymourVertex_of_outDeg_one D hsink hb1)
    omega
  have hsum_ge : 3 * Fintype.card V ≤ ∑ v : V, D.outDeg v := by
    calc 3 * Fintype.card V = ∑ _v : V, 3 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ v : V, D.outDeg v := Finset.sum_le_sum fun v _ => hge3 v
  have hsum_le : 2 * ∑ v : V, D.outDeg v ≤ Fintype.card V * (Fintype.card V - 1) := by
    have h := D.two_mul_sum_outDeg_in_subset_le Finset.univ
    have hrew : ∀ v ∈ (Finset.univ : Finset V), (D.outNbr v ∩ Finset.univ).card = D.outDeg v := by
      intro v _; simp [outDeg]
    rw [Finset.sum_congr rfl hrew, Finset.card_univ] at h
    exact h
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hne
  have hn7 : Fintype.card V = 7 := by
    have h6 : 6 * Fintype.card V ≤ Fintype.card V * (Fintype.card V - 1) := by omega
    zify [hn_pos] at h6 hle
    nlinarith
  have hsum21 : ∑ v : V, D.outDeg v = 21 := by rw [hn7] at hsum_ge hsum_le; omega
  have hout3 : ∀ v : V, D.outDeg v = 3 := by
    have hdiff0 : ∑ v : V, (D.outDeg v - 3) = 0 := by
      have hadd : ∑ v : V, (D.outDeg v - 3) + ∑ _v : V, (3 : ℕ) = ∑ v : V, D.outDeg v := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro v _; exact Nat.sub_add_cancel (hge3 v)
      rw [Finset.sum_const, Finset.card_univ, hn7, smul_eq_mul] at hadd
      omega
    intro v
    have h0 := (Finset.sum_eq_zero_iff.mp hdiff0) v (Finset.mem_univ v)
    have := hge3 v; omega
  -- Every unordered pair must have an arc (sum of out-degrees = 21 = C(7, 2))
  have hT : D.IsTournament := by
    intro u w hne_uw
    by_contra hmiss
    push Not at hmiss
    -- Count pairs: ∑_x ∑_y ((adj x y) + (adj y x)) ≤ 7*6 - 2 = 40, contradicting 2 * 21 = 42!
    have hcard : ∀ x : V, D.outDeg x = ∑ y : V, if D.adj x y then 1 else 0 := by
      intro x; rw [outDeg, outNbr, Finset.card_filter]
    have htwo : 2 * ∑ x : V, D.outDeg x =
        ∑ x : V, ∑ y : V, ((if D.adj x y then 1 else 0) + (if D.adj y x then 1 else 0)) := by
      simp_rw [hcard, two_mul]
      conv_lhs => rhs; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_add_distrib]
    have hle_ind : ∑ x : V, ∑ y : V, ((if D.adj x y then 1 else 0) + (if D.adj y x then 1 else 0)) ≤
        ∑ x : V, ∑ y : V, (if x ≠ y ∧ ¬ (x = u ∧ y = w) then 1 else 0) := by
      apply Finset.sum_le_sum; intro x _
      apply Finset.sum_le_sum; intro y _
      by_cases hxy : x = y
      · subst hxy; simp [D.loopless x]
      · by_cases huw : x = u ∧ y = w
        · rcases huw with ⟨rfl, rfl⟩
          simp [hmiss.1, hmiss.2]
        · simp only [hxy, huw, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          by_cases h1 : D.adj x y
          · simp [h1, D.asymm h1]
          · by_cases h2 : D.adj y x <;> simp [h1, h2]
    have hlt_tot : ∑ x : V, ∑ y : V, (if x ≠ y ∧ ¬ (x = u ∧ y = w) then 1 else 0) <
        ∑ x : V, ∑ y : V, (if x ≠ y then 1 else 0) := by
      apply Finset.sum_lt_sum
      · intro x _
        apply Finset.sum_le_sum; intro y _
        by_cases hxy : x = y
        · simp [hxy]
        · by_cases huw : x = u ∧ y = w <;> simp [hxy, huw]
      · refine ⟨u, Finset.mem_univ u, ?_⟩
        apply Finset.sum_lt_sum
        · intro y _
          by_cases huy : u = y
          · simp [huy]
          · by_cases hyw : y = w <;> simp [huy, hyw]
        · exact ⟨w, Finset.mem_univ w, by simp [hne_uw]⟩
    have htot42 : ∑ x : V, ∑ y : V, (if x ≠ y then 1 else 0) = 42 := by
      have hin : ∀ x : V, ∑ y : V, (if x ≠ y then 1 else 0) = 6 := by
        intro x
        rw [← Finset.card_filter]
        have : Finset.univ.filter (fun y : V => x ≠ y) = Finset.univ.erase x := by
          ext y; simp [ne_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hn7]
      simp_rw [hin, Finset.sum_const, Finset.card_univ, hn7, smul_eq_mul]
    omega
  have hreg : D.IsRegular 3 := by
    intro v
    have hcard := D.card_eq_one_add_outDeg_add_inDeg_of_isTournament hT v
    have ho := hout3 v
    exact ⟨ho, by omega⟩
  obtain ⟨v⟩ := hne
  exact hno v (D.isSeymourVertex_of_isStrongSeymourVertex
    (regular_tournament_all_strong_of_le_four D (by norm_num) (by norm_num) hT hreg v))

/-- **Order `n ≤ 6` case of Theorem `thm:seven` (pure arithmetic, zero enumeration!):**
Every nonempty sink-free oriented graph on at most 6 vertices has at least two distinct
Seymour vertices. -/
theorem two_seymour_vertices_card_le_six
    (D : OrientedGraph V) [DecidableRel D.adj]
    (hne : Nonempty V) (hle : Fintype.card V ≤ 6)
    (hsink : ∀ v : V, 0 < D.outDeg v) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ D.IsSeymourVertex v₁ ∧ D.IsSeymourVertex v₂ := by
  obtain ⟨v₀, hv₀⟩ := exists_seymourVertex_of_sinkFree_card_le_seven D hne (by omega) hsink
  by_contra hno2
  push Not at hno2
  have huniq : ∀ v : V, D.IsSeymourVertex v → v = v₀ := by
    intro v hv
    by_contra hne'
    exact hno2 v v₀ hne' hv hv₀
  have hge3 := (forcing_outDeg_ge_three_of_unique_seymour D hsink huniq).1
  have hsum_ge : 3 * (Fintype.card V - 1) + 1 ≤ ∑ v : V, D.outDeg v := by
    rw [← Finset.add_sum_erase Finset.univ (fun v => D.outDeg v) (Finset.mem_univ v₀)]
    have h0 := hsink v₀
    have hrest : 3 * (Fintype.card V - 1) ≤ ∑ v ∈ Finset.univ.erase v₀, D.outDeg v := by
      calc 3 * (Fintype.card V - 1)
          = ∑ _v ∈ Finset.univ.erase v₀, 3 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v₀),
                Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Finset.univ.erase v₀, D.outDeg v :=
            Finset.sum_le_sum fun v hv => hge3 v (Finset.mem_erase.mp hv).1
    omega
  have hsum_le : 2 * ∑ v : V, D.outDeg v ≤ Fintype.card V * (Fintype.card V - 1) := by
    have h := D.two_mul_sum_outDeg_in_subset_le Finset.univ
    have hrew : ∀ v ∈ (Finset.univ : Finset V), (D.outNbr v ∩ Finset.univ).card = D.outDeg v := by
      intro v _; simp [outDeg]
    rw [Finset.sum_congr rfl hrew, Finset.card_univ] at h
    exact h
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hne
  have hbad : 2 * (3 * (Fintype.card V - 1) + 1) ≤ Fintype.card V * (Fintype.card V - 1) := by omega
  zify [hn_pos] at hbad hle
  nlinarith

end ForcingAndExistence

/-! ## Section 2: Proposition `prop:dual` — Dual Weighted-Perturbation Ceiling Bounds -/

section DualPerturbations

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem sum_const_plus_indicator (S T : Finset V) (c : ℚ) :
    ∑ x ∈ S, (if x ∈ T then (1 : ℚ) + c else 1) = (S.card : ℚ) + c * ((S ∩ T).card : ℚ) := by
  have hrew : ∀ x : V, (if x ∈ T then (1 : ℚ) + c else 1) = (1 : ℚ) + if x ∈ T then c else 0 := by
    intro x; split_ifs <;> ring
  simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  apply congrArg ((S.card : ℚ) + ·)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hfilt : S.filter (fun x => x ∈ T) = S ∩ T := by ext x; simp
  rw [hfilt]

/-- **Proposition `prop:dual` (Dual weighted-perturbation bounds):**
Let $D$ be a finite sink-free oriented graph in which $v_0$ is the unique Seymour vertex, put
$s = \sigma(v_0) = d^{++}(v_0) - d^+(v_0)$, and suppose $D$ satisfies weighted SNC for every
positive rational weight. Then $s \ge 1$, and there exist $v_1, v_2 \ne v_0$ such that
1. $|N^{++}(v_1) \cap N^+(v_0)| - |N^+(v_1) \cap N^+(v_0)| \ge \lceil |N^+(v_0)|(-\sigma(v_1))/s \rceil$,
2. $|N^+(v_2) \cap N^{++}(v_0)| - |N^{++}(v_2) \cap N^{++}(v_0)| \ge \lceil |N^{++}(v_0)|(-\sigma(v_2))/s \rceil$. -/
theorem dual_perturbations_of_unique_seymour
    (D : OrientedGraph V) [DecidableRel D.adj]
    (hsink : ∀ v : V, 0 < D.outDeg v) {v₀ : V}
    (hSey : D.IsSeymourVertex v₀)
    (huniq : ∀ v : V, D.IsSeymourVertex v → v = v₀)
    (hWSNC : ∀ η : V → ℚ, (∀ x : V, 0 < η x) → HasWeightedSNC D η) :
    let s : ℕ := D.secondOutDeg v₀ - D.outDeg v₀
    1 ≤ s ∧
    (∃ v₁ : V, v₁ ≠ v₀ ∧
      Int.ceil (((D.outDeg v₀ : ℚ) * ((D.outDeg v₁ : ℚ) - (D.secondOutDeg v₁ : ℚ))) / (s : ℚ)) ≤
        ((D.secondOutNbr v₁ ∩ D.outNbr v₀).card : ℤ) - ((D.outNbr v₁ ∩ D.outNbr v₀).card : ℤ)) ∧
    (∃ v₂ : V, v₂ ≠ v₀ ∧
      Int.ceil (((D.secondOutDeg v₀ : ℚ) * ((D.outDeg v₂ : ℚ) - (D.secondOutDeg v₂ : ℚ))) / (s : ℚ)) ≤
        ((D.outNbr v₂ ∩ D.secondOutNbr v₀).card : ℤ) - ((D.secondOutNbr v₂ ∩ D.secondOutNbr v₀).card : ℤ)) := by
  intro s
  have hunit : ∀ u : V, HasWeightedSNC D (unitPerturbWeight u) := fun u =>
    hWSNC (unitPerturbWeight u) (fun x => by unfold unitPerturbWeight; split_ifs <;> norm_num)
  have hstrict : D.outDeg v₀ < D.secondOutDeg v₀ := by
    rcases unique_seymourVertex_sink_or_strict_slack D hunit hSey huniq with h0 | hlt
    · have := hsink v₀; omega
    · exact hlt
  have hs1 : 1 ≤ s := by dsimp only [s]; omega
  have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs1
  have hd0_pos : (0 : ℚ) < (D.outDeg v₀ : ℚ) := by exact_mod_cast hsink v₀
  have hd20_pos : (0 : ℚ) < (D.secondOutDeg v₀ : ℚ) := by exact_mod_cast (show 0 < D.secondOutDeg v₀ by omega)
  have hs_eq : (s : ℚ) = (D.secondOutDeg v₀ : ℚ) - (D.outDeg v₀ : ℚ) := by
    dsimp only [s]
    have hle : D.outDeg v₀ ≤ D.secondOutDeg v₀ := hstrict.le
    rw [Nat.cast_sub hle]
  let N : ℕ := Fintype.card V
  have hN1 : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨v₀⟩
  let ε : ℚ := 1 / ((N : ℚ) + 1)
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := by
    dsimp only [ε]
    rw [div_lt_one (by positivity)]
    have : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN1
    linarith
  refine ⟨hs1, ?_, ?_⟩
  · -- Part 1: boost N^+(v₀) by (s + ε) / d^+(v₀)
    let c : ℚ := ((s : ℚ) + ε) / (D.outDeg v₀ : ℚ)
    have hc_pos : 0 < c := div_pos (by linarith) hd0_pos
    let η₁ : V → ℚ := fun x => if x ∈ D.outNbr v₀ then 1 + c else 1
    have hη₁_pos : ∀ x, 0 < η₁ x := fun x => by dsimp only [η₁]; split_ifs <;> linarith
    obtain ⟨v₁, hv₁⟩ := hWSNC η₁ hη₁_pos
    rw [sum_const_plus_indicator, sum_const_plus_indicator] at hv₁
    have hv₁_ne : v₁ ≠ v₀ := by
      intro hEq; subst hEq
      have hinter1 : D.outNbr v₁ ∩ D.outNbr v₁ = D.outNbr v₁ := Finset.inter_self _
      have hinter2 : D.secondOutNbr v₁ ∩ D.outNbr v₁ = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (D.disjoint_outNbr_secondOutNbr v₁).symm
      rw [hinter1, hinter2, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hv₁
      change ((D.outDeg v₁ : ℚ) + c * (D.outDeg v₁ : ℚ)) ≤ (D.secondOutDeg v₁ : ℚ) at hv₁
      have hcd : c * (D.outDeg v₁ : ℚ) = (s : ℚ) + ε := div_mul_cancel₀ _ hd0_pos.ne'
      rw [hcd, hs_eq] at hv₁
      linarith
    refine ⟨v₁, hv₁_ne, ?_⟩
    set A : ℤ := ((D.secondOutNbr v₁ ∩ D.outNbr v₀).card : ℤ) - ((D.outNbr v₁ ∩ D.outNbr v₀).card : ℤ)
    have hA_leN : (A : ℚ) ≤ (N : ℚ) := by
      have h1 : (D.secondOutNbr v₁ ∩ D.outNbr v₀).card ≤ N := Finset.card_le_univ _
      have h1Q : ((D.secondOutNbr v₁ ∩ D.outNbr v₀).card : ℚ) ≤ (N : ℚ) := by exact_mod_cast h1
      have h2Q : (0 : ℚ) ≤ ((D.outNbr v₁ ∩ D.outNbr v₀).card : ℚ) := Nat.cast_nonneg _
      have hA_cast : (A : ℚ) = ((D.secondOutNbr v₁ ∩ D.outNbr v₀).card : ℚ) -
          ((D.outNbr v₁ ∩ D.outNbr v₀).card : ℚ) := by push_cast [A]; rfl
      linarith
    have hmul : (D.outDeg v₀ : ℚ) * ((D.outDeg v₁ : ℚ) - (D.secondOutDeg v₁ : ℚ)) ≤
        ((s : ℚ) + ε) * (A : ℚ) := by
      have hA_cast : (A : ℚ) = ((D.secondOutNbr v₁ ∩ D.outNbr v₀).card : ℚ) -
          ((D.outNbr v₁ ∩ D.outNbr v₀).card : ℚ) := by push_cast [A]; rfl
      have h1 : ((D.outDeg v₁ : ℚ) - (D.secondOutDeg v₁ : ℚ)) ≤ c * (A : ℚ) := by
        rw [hA_cast]; change _ at hv₁; unfold outDeg secondOutDeg at *; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hd0_pos.le
      have hc_cancel : (D.outDeg v₀ : ℚ) * (c * (A : ℚ)) = ((s : ℚ) + ε) * (A : ℚ) := by
        dsimp only [c]; field_simp [hd0_pos.ne']
      rwa [hc_cancel] at h2
    have hεA_lt1 : ε * (A : ℚ) < 1 := by
      have hNpos : (0 : ℚ) < (N : ℚ) + 1 := by positivity
      calc ε * (A : ℚ) ≤ ε * (N : ℚ) := mul_le_mul_of_nonneg_left hA_leN hε_pos.le
        _ = (N : ℚ) / ((N : ℚ) + 1) := by dsimp only [ε]; ring
        _ < 1 := by rw [div_lt_one hNpos]; linarith
    have hint_lt : ((D.outDeg v₀ : ℤ) * ((D.outDeg v₁ : ℤ) - (D.secondOutDeg v₁ : ℤ)) : ℚ) <
        ((s : ℤ) * A + 1 : ℤ) := by
      push_cast; linarith
    have hint_le : (D.outDeg v₀ : ℤ) * ((D.outDeg v₁ : ℤ) - (D.secondOutDeg v₁ : ℤ)) ≤ (s : ℤ) * A := by
      have hltZ : (D.outDeg v₀ : ℤ) * ((D.outDeg v₁ : ℤ) - (D.secondOutDeg v₁ : ℤ)) < (s : ℤ) * A + 1 := by
        exact_mod_cast hint_lt
      omega
    rw [Int.ceil_le]
    rw [div_le_iff₀ hs_pos]
    have hleQ : ((D.outDeg v₀ : ℤ) * ((D.outDeg v₁ : ℤ) - (D.secondOutDeg v₁ : ℤ)) : ℚ) ≤
        ((s : ℤ) * A : ℚ) := by exact_mod_cast hint_le
    push_cast at hleQ
    linarith
  · -- Part 2: decrease N^{++}(v₀) by (s + ε) / d^{++}(v₀)
    let c : ℚ := -(((s : ℚ) + ε) / (D.secondOutDeg v₀ : ℚ))
    let η₂ : V → ℚ := fun x => if x ∈ D.secondOutNbr v₀ then 1 + c else 1
    have hη₂_pos : ∀ x, 0 < η₂ x := by
      intro x; dsimp only [η₂, c]
      split_ifs
      · have hd1 : (1 : ℚ) ≤ (D.outDeg v₀ : ℚ) := by exact_mod_cast hsink v₀
        have hnum : (s : ℚ) + ε < (D.secondOutDeg v₀ : ℚ) := by rw [hs_eq]; linarith
        have hlt : ((s : ℚ) + ε) / (D.secondOutDeg v₀ : ℚ) < 1 := (div_lt_one hd20_pos).mpr hnum
        linarith
      · norm_num
    obtain ⟨v₂, hv₂⟩ := hWSNC η₂ hη₂_pos
    rw [sum_const_plus_indicator, sum_const_plus_indicator] at hv₂
    have hv₂_ne : v₂ ≠ v₀ := by
      intro hEq; subst hEq
      have hinter1 : D.outNbr v₂ ∩ D.secondOutNbr v₂ = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (D.disjoint_outNbr_secondOutNbr v₂)
      have hinter2 : D.secondOutNbr v₂ ∩ D.secondOutNbr v₂ = D.secondOutNbr v₂ := Finset.inter_self _
      rw [hinter1, hinter2, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hv₂
      change (D.outDeg v₂ : ℚ) ≤ (D.secondOutDeg v₂ : ℚ) + c * (D.secondOutDeg v₂ : ℚ) at hv₂
      have hcd : c * (D.secondOutDeg v₂ : ℚ) = -((s : ℚ) + ε) := by
        dsimp only [c]; field_simp [hd20_pos.ne']
      rw [hcd, hs_eq] at hv₂
      linarith
    refine ⟨v₂, hv₂_ne, ?_⟩
    set B : ℤ := ((D.outNbr v₂ ∩ D.secondOutNbr v₀).card : ℤ) -
      ((D.secondOutNbr v₂ ∩ D.secondOutNbr v₀).card : ℤ)
    have hB_leN : (B : ℚ) ≤ (N : ℚ) := by
      have h1 : (D.outNbr v₂ ∩ D.secondOutNbr v₀).card ≤ N := Finset.card_le_univ _
      have h1Q : ((D.outNbr v₂ ∩ D.secondOutNbr v₀).card : ℚ) ≤ (N : ℚ) := by exact_mod_cast h1
      have h2Q : (0 : ℚ) ≤ ((D.secondOutNbr v₂ ∩ D.secondOutNbr v₀).card : ℚ) := Nat.cast_nonneg _
      have hB_cast : (B : ℚ) = ((D.outNbr v₂ ∩ D.secondOutNbr v₀).card : ℚ) -
          ((D.secondOutNbr v₂ ∩ D.secondOutNbr v₀).card : ℚ) := by push_cast [B]; rfl
      linarith
    have hmul : (D.secondOutDeg v₀ : ℚ) * ((D.outDeg v₂ : ℚ) - (D.secondOutDeg v₂ : ℚ)) ≤
        ((s : ℚ) + ε) * (B : ℚ) := by
      have hB_cast : (B : ℚ) = ((D.outNbr v₂ ∩ D.secondOutNbr v₀).card : ℚ) -
          ((D.secondOutNbr v₂ ∩ D.secondOutNbr v₀).card : ℚ) := by push_cast [B]; rfl
      have h1 : ((D.outDeg v₂ : ℚ) - (D.secondOutDeg v₂ : ℚ)) ≤ (-c) * (B : ℚ) := by
        rw [hB_cast]; unfold outDeg secondOutDeg at *; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hd20_pos.le
      have hc_cancel : (D.secondOutDeg v₀ : ℚ) * ((-c) * (B : ℚ)) = ((s : ℚ) + ε) * (B : ℚ) := by
        dsimp only [c]; field_simp [hd20_pos.ne']
      rwa [hc_cancel] at h2
    have hεB_lt1 : ε * (B : ℚ) < 1 := by
      have hNpos : (0 : ℚ) < (N : ℚ) + 1 := by positivity
      calc ε * (B : ℚ) ≤ ε * (N : ℚ) := mul_le_mul_of_nonneg_left hB_leN hε_pos.le
        _ = (N : ℚ) / ((N : ℚ) + 1) := by dsimp only [ε]; ring
        _ < 1 := by rw [div_lt_one hNpos]; linarith
    have hint_lt : ((D.secondOutDeg v₀ : ℤ) * ((D.outDeg v₂ : ℤ) - (D.secondOutDeg v₂ : ℤ)) : ℚ) <
        ((s : ℤ) * B + 1 : ℤ) := by
      push_cast; linarith
    have hint_le : (D.secondOutDeg v₀ : ℤ) * ((D.outDeg v₂ : ℤ) - (D.secondOutDeg v₂ : ℤ)) ≤ (s : ℤ) * B := by
      have hltZ : (D.secondOutDeg v₀ : ℤ) * ((D.outDeg v₂ : ℤ) - (D.secondOutDeg v₂ : ℤ)) < (s : ℤ) * B + 1 := by
        exact_mod_cast hint_lt
      omega
    rw [Int.ceil_le]
    rw [div_le_iff₀ hs_pos]
    have hleQ : ((D.secondOutDeg v₀ : ℤ) * ((D.outDeg v₂ : ℤ) - (D.secondOutDeg v₂ : ℤ)) : ℚ) ≤
        ((s : ℤ) * B : ℚ) := by exact_mod_cast hint_le
    push_cast at hleQ
    linarith

end DualPerturbations

/-! ## Section 3: Theorem `thm:seven` — Pure-Kernel Order-7 Multiplicity Refutation -/

section OrderSevenDFS

/-- Fast 7-bit popcount (`0..127`). -/
def pop7 (m : ℕ) : ℕ :=
  m % 2 + (m / 2) % 2 + (m / 4) % 2 + (m / 8) % 2 +
    (m / 16) % 2 + (m / 32) % 2 + (m / 64) % 2

/-- Bitwise union of out-masks of out-neighbors in `m` (for 7-vertex bitmask state). -/
def reach2_7 (m o0 o1 o2 o3 o4 o5 o6 : ℕ) : ℕ :=
  (if m % 2 = 1 then o0 else 0) |||
  (if (m / 2) % 2 = 1 then o1 else 0) |||
  (if (m / 4) % 2 = 1 then o2 else 0) |||
  (if (m / 8) % 2 = 1 then o3 else 0) |||
  (if (m / 16) % 2 = 1 then o4 else 0) |||
  (if (m / 32) % 2 = 1 then o5 else 0) |||
  (if (m / 64) % 2 = 1 then o6 else 0)

/-- Direct bit-`d` (`d = 2^k`) reachability test for `reach2_7` (pure `Nat.div`/`Nat.mod`, zero `Nat.bitwise`). -/
def reach2Bit7 (m o0 o1 o2 o3 o4 o5 o6 d : ℕ) : Bool :=
  ((m % 2 == 1) && ((o0 / d) % 2 == 1)) ||
  (((m / 2) % 2 == 1) && ((o1 / d) % 2 == 1)) ||
  (((m / 4) % 2 == 1) && ((o2 / d) % 2 == 1)) ||
  (((m / 8) % 2 == 1) && ((o3 / d) % 2 == 1)) ||
  (((m / 16) % 2 == 1) && ((o4 / d) % 2 == 1)) ||
  (((m / 32) % 2 == 1) && ((o5 / d) % 2 == 1)) ||
  (((m / 64) % 2 == 1) && ((o6 / d) % 2 == 1))

/-- Direct 7-bit popcount of `reach2_7 mv o0..o6 &&& c` (zero `Nat.bitwise`). -/
def secPop7 (c mv o0 o1 o2 o3 o4 o5 o6 : ℕ) : ℕ :=
  (if (c % 2 == 1) && reach2Bit7 mv o0 o1 o2 o3 o4 o5 o6 1 then 1 else 0) +
  (if ((c / 2) % 2 == 1) && reach2Bit7 mv o0 o1 o2 o3 o4 o5 o6 2 then 1 else 0) +
  (if ((c / 4) % 2 == 1) && reach2Bit7 mv o0 o1 o2 o3 o4 o5 o6 4 then 1 else 0) +
  (if ((c / 8) % 2 == 1) && reach2Bit7 mv o0 o1 o2 o3 o4 o5 o6 8 then 1 else 0) +
  (if ((c / 16) % 2 == 1) && reach2Bit7 mv o0 o1 o2 o3 o4 o5 o6 16 then 1 else 0) +
  (if ((c / 32) % 2 == 1) && reach2Bit7 mv o0 o1 o2 o3 o4 o5 o6 32 then 1 else 0) +
  (if ((c / 64) % 2 == 1) && reach2Bit7 mv o0 o1 o2 o3 o4 o5 o6 64 then 1 else 0)

private theorem reach2Bit7_eq_testBit (m o0 o1 o2 o3 o4 o5 o6 k : ℕ) :
    reach2Bit7 m o0 o1 o2 o3 o4 o5 o6 (2 ^ k) = (reach2_7 m o0 o1 o2 o3 o4 o5 o6).testBit k := by
  have hite : ∀ (a b : ℕ), ((a % 2 == 1) && ((b / 2 ^ k) % 2 == 1)) = (if a % 2 = 1 then b else 0).testBit k := by
    intro a b
    by_cases ha : a % 2 = 1
    · simp only [ha, beq_self_eq_true, Bool.true_and, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
      cases h : (b / 2 ^ k) % 2 == 1 <;> simp_all
    · have hne : (a % 2 == 1) = false := beq_false_of_ne ha
      simp [ha, hne]
  unfold reach2Bit7 reach2_7
  simp only [Nat.testBit_or, hite]

private theorem secPop7_eq_pop7_and (c mv o0 o1 o2 o3 o4 o5 o6 : ℕ) :
    secPop7 c mv o0 o1 o2 o3 o4 o5 o6 = pop7 (reach2_7 mv o0 o1 o2 o3 o4 o5 o6 &&& c) := by
  have hbit : ∀ k : ℕ,
      (if ((c / 2 ^ k) % 2 == 1) && reach2Bit7 mv o0 o1 o2 o3 o4 o5 o6 (2 ^ k) then 1 else 0) =
      ((reach2_7 mv o0 o1 o2 o3 o4 o5 o6 &&& c) / 2 ^ k) % 2 := by
    intro k
    rw [reach2Bit7_eq_testBit]
    have h1 : ((c / 2 ^ k) % 2 == 1) = c.testBit k := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; cases h : (c / 2 ^ k) % 2 == 1 <;> simp_all
    have h2 : (((reach2_7 mv o0 o1 o2 o3 o4 o5 o6 &&& c) / 2 ^ k) % 2) =
        if (reach2_7 mv o0 o1 o2 o3 o4 o5 o6 &&& c).testBit k then 1 else 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hlt : ((reach2_7 mv o0 o1 o2 o3 o4 o5 o6 &&& c) / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
      by_cases h : ((reach2_7 mv o0 o1 o2 o3 o4 o5 o6 &&& c) / 2 ^ k) % 2 = 1
      · simp [h]
      · have h0 : ((reach2_7 mv o0 o1 o2 o3 o4 o5 o6 &&& c) / 2 ^ k) % 2 = 0 := by omega
        simp [h0]
    rw [h1, h2, Nat.testBit_and, Bool.and_comm]
  have s0 := hbit 0; have s1 := hbit 1; have s2 := hbit 2; have s3 := hbit 3
  have s4 := hbit 4; have s5 := hbit 5; have s6 := hbit 6
  simp only [Nat.pow_zero, Nat.div_one, show (2 : ℕ) ^ 1 = 2 by rfl, show (2 : ℕ) ^ 2 = 4 by rfl,
    show (2 : ℕ) ^ 3 = 8 by rfl, show (2 : ℕ) ^ 4 = 16 by rfl, show (2 : ℕ) ^ 5 = 32 by rfl,
    show (2 : ℕ) ^ 6 = 64 by rfl] at s0 s1 s2 s3 s4 s5 s6
  unfold secPop7 pop7
  omega

/-- Check if vertex `v` (`1..6`, bit `b = 2^v`) with out-mask `mv` is a Seymour vertex (`d++ ≥ d+`). -/
def isSey7 (b mv o0 o1 o2 o3 o4 o5 o6 : ℕ) : Bool :=
  decide (pop7 mv ≤ secPop7 (127 - mv - b) mv o0 o1 o2 o3 o4 o5 o6)

/-- Check that at least one vertex in `{1..6}` is a Seymour vertex. -/
def hasSeyNonzero7 (o0 o1 o2 o3 o4 o5 o6 : ℕ) : Bool :=
  isSey7 2 o1 o0 o1 o2 o3 o4 o5 o6 ||
  isSey7 4 o2 o0 o1 o2 o3 o4 o5 o6 ||
  isSey7 8 o3 o0 o1 o2 o3 o4 o5 o6 ||
  isSey7 16 o4 o0 o1 o2 o3 o4 o5 o6 ||
  isSey7 32 o5 o0 o1 o2 o3 o4 o5 o6 ||
  isSey7 64 o6 o0 o1 o2 o3 o4 o5 o6

/-- Get component `i ∈ {1..6}` of a 6-tuple of `Nat`s. -/
def get6 (v1 v2 v3 v4 v5 v6 : ℕ) : ℕ → ℕ
  | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | _ => v6

/-- Fast lookup for `2^b` (`b ≤ 6`), avoiding kernel `Nat.shiftLeft` reduction. -/
def bit7 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | _ => 64

/-- Add `2^b` to slot `a ∈ {1..6}` of a 6-tuple; returns a flat tuple. -/
def addOut7 (a b : ℕ) (o1 o2 o3 o4 o5 o6 : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let bit := bit7 b
  match a with
  | 1 => (o1 + bit, o2, o3, o4, o5, o6)
  | 2 => (o1, o2 + bit, o3, o4, o5, o6)
  | 3 => (o1, o2, o3 + bit, o4, o5, o6)
  | 4 => (o1, o2, o3, o4 + bit, o5, o6)
  | 5 => (o1, o2, o3, o4, o5 + bit, o6)
  | _ => (o1, o2, o3, o4, o5, o6 + bit)

/-- Pure-kernel budget-pruned DFS over undecided pairs among `{1..6}`:
returns `true` iff EVERY completion with `deg(v) ≥ 3` for all `v ∈ {1..6}` and
`∑_{v=1..6} max(0, deg(v) - 3) ≤ budget` has a Seymour vertex in `{1..6}`. -/
def dfs7 (o0 : ℕ) :
    List (ℕ × ℕ) → ℕ →
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, o1, o2, o3, o4, o5, o6, _, _, _, _, _, _, _, _, _, _, _, _ =>
      hasSeyNonzero7 o0 o1 o2 o3 o4 o5 o6
  | (u, v) :: rest, bud, o1, o2, o3, o4, o5, o6,
      d1, d2, d3, d4, d5, d6, l1, l2, l3, l4, l5, l6 =>
      let l1' := if u == 1 || v == 1 then l1 - 1 else l1
      let l2' := if u == 2 || v == 2 then l2 - 1 else l2
      let l3' := if u == 3 || v == 3 then l3 - 1 else l3
      let l4' := if u == 4 || v == 4 then l4 - 1 else l4
      let l5' := if u == 5 || v == 5 then l5 - 1 else l5
      let l6' := if u == 6 || v == 6 then l6 - 1 else l6
      let du := get6 d1 d2 d3 d4 d5 d6 u
      let dv := get6 d1 d2 d3 d4 d5 d6 v
      let lu := get6 l1' l2' l3' l4' l5' l6' u
      let lv := get6 l1' l2' l3' l4' l5' l6' v
      -- Branch 1: u → v (u gets +1 out-degree, v stays at dv)
      let ok1 :=
        if dv + lv < 3 then true
        else if du ≥ 3 && bud == 0 then true
        else
          let bud1 := if du ≥ 3 then bud - 1 else bud
          let (o1', o2', o3', o4', o5', o6') := addOut7 u v o1 o2 o3 o4 o5 o6
          let d1' := if u == 1 then d1 + 1 else d1
          let d2' := if u == 2 then d2 + 1 else d2
          let d3' := if u == 3 then d3 + 1 else d3
          let d4' := if u == 4 then d4 + 1 else d4
          let d5' := if u == 5 then d5 + 1 else d5
          let d6' := if u == 6 then d6 + 1 else d6
          dfs7 o0 rest bud1 o1' o2' o3' o4' o5' o6' d1' d2' d3' d4' d5' d6' l1' l2' l3' l4' l5' l6'
      -- Branch 2: v → u (v gets +1 out-degree, u stays at du)
      let ok2 :=
        if du + lu < 3 then true
        else if dv ≥ 3 && bud == 0 then true
        else
          let bud2 := if dv ≥ 3 then bud - 1 else bud
          let (o1', o2', o3', o4', o5', o6') := addOut7 v u o1 o2 o3 o4 o5 o6
          let d1' := if v == 1 then d1 + 1 else d1
          let d2' := if v == 2 then d2 + 1 else d2
          let d3' := if v == 3 then d3 + 1 else d3
          let d4' := if v == 4 then d4 + 1 else d4
          let d5' := if v == 5 then d5 + 1 else d5
          let d6' := if v == 6 then d6 + 1 else d6
          dfs7 o0 rest bud2 o1' o2' o3' o4' o5' o6' d1' d2' d3' d4' d5' d6' l1' l2' l3' l4' l5' l6'
      ok1 && ok2

/-- All 15 unordered pairs `(u, v)` with `1 ≤ u < v ≤ 6`. -/
def allPairs16 : List (ℕ × ℕ) :=
  [(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]

/-- Run `dfs7` for a canonical `(missing, o0)` configuration. -/
def runCase7 (missing : List (ℕ × ℕ)) (o0 : ℕ) : Bool :=
  let pairs := allPairs16.filter (fun p => !missing.contains p)
  let cnt (w : ℕ) : ℕ := pairs.countP (fun p => p.1 == w || p.2 == w)
  let initOut (w : ℕ) : ℕ :=
    if missing.contains (0, w) || ((o0 / bit7 w) % 2 == 1) then 0 else 1
  let d0 := pop7 o0
  let bud := 3 - missing.length - d0
  dfs7 o0 pairs bud
    (initOut 1) (initOut 2) (initOut 3) (initOut 4) (initOut 5) (initOut 6)
    (initOut 1) (initOut 2) (initOut 3) (initOut 4) (initOut 5) (initOut 6)
    (cnt 1) (cnt 2) (cnt 3) (cnt 4) (cnt 5) (cnt 6)

/-! ### Soundness of `pop7`, `reach2_7`, `hasSeyNonzero7`, and `dfs7` -/

private theorem pop7_eq_card (S : Finset (Fin 7)) :
    pop7 (finsetMask S) = S.card := by
  have hbit : ∀ k : Fin 7, (finsetMask S / 2 ^ k.val) % 2 = if k ∈ S then 1 else 0 := by
    intro k
    have htb := testBit_finsetMask S k
    rw [Nat.testBit_eq_decide_div_mod_eq] at htb
    by_cases hk : k ∈ S
    · simp only [hk, decide_true, decide_eq_true_eq, ↓reduceIte] at htb ⊢; exact htb
    · simp only [hk, decide_false, decide_eq_false_iff_not, ↓reduceIte] at htb ⊢
      have hlt : finsetMask S / 2 ^ k.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
      omega
  have hcard : S.card = ∑ k : Fin 7, if k ∈ S then 1 else 0 := by
    rw [← Finset.card_filter]; simp
  rw [hcard, Fin.sum_univ_seven]
  unfold pop7
  have h0 := hbit 0; have h1 := hbit 1; have h2 := hbit 2; have h3 := hbit 3
  have h4 := hbit 4; have h5 := hbit 5; have h6 := hbit 6
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, Nat.div_one, pow_one] at h0 h1 h2 h3 h4 h5 h6
  norm_num at h2 h3 h4 h5 h6
  omega

private theorem testBit_compl7 {m : ℕ} (hm : m < 128) (v j : Fin 7) (hv : m.testBit v.val = false) :
    (127 - m - 2 ^ v.val).testBit j.val = (decide (j ≠ v) && !(m.testBit j.val)) := by
  have h127 : ∀ x < 128, ∀ k < 7, (127 - x).testBit k = !x.testBit k := by
    intro x hx k hk
    have hmod : ∀ (n : ℕ) (a : ℕ), a < 2 ^ n → ∀ r < n, (2 ^ n - 1 - a).testBit r = !a.testBit r := by
      intro n
      induction n with
      | zero => intro _ _ r hr; omega
      | succ n ih =>
        intro a ha r hr
        have h2p : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
        have hdiv : (2 ^ (n + 1) - 1 - a) / 2 = 2 ^ n - 1 - a / 2 := by omega
        have hmod2 : (2 ^ (n + 1) - 1 - a) % 2 = 1 - a % 2 := by omega
        cases r with
        | zero =>
          simp only [Nat.testBit_zero, hmod2]
          rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
          · simp [h0]
          · simp [h1]
        | succ r' =>
          rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
          exact ih (a / 2) (by omega) r' (by omega)
    exact hmod 7 x (by norm_num; exact hx) k hk
  have hadd_two_pow : ∀ (a x k : ℕ), x.testBit a = false →
      (x + 2 ^ a).testBit k = (decide (k = a) || x.testBit k) := by
    intro a
    induction a with
    | zero =>
      intro x k hx0
      cases k with
      | zero =>
        simp only [Nat.pow_zero, Nat.testBit_zero, decide_true, Bool.true_or,
          decide_eq_false_iff_not, decide_eq_true_eq] at hx0 ⊢
        omega
      | succ k' =>
        simp only [Nat.pow_zero, Nat.testBit_succ, Nat.testBit_zero, Nat.reduceEqDiff, decide_false,
          Bool.false_or, decide_eq_false_iff_not] at hx0 ⊢
        have hdiv : (x + 1) / 2 = x / 2 := by omega
        rw [hdiv]
    | succ a ih =>
      intro x k hxa
      have h2p : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
      cases k with
      | zero =>
        simp only [Nat.testBit_zero, Nat.reduceEqDiff, decide_false, Bool.false_or]
        have hmod : (x + 2 ^ (a + 1)) % 2 = x % 2 := by omega
        rw [hmod]
      | succ k' =>
        simp only [Nat.testBit_succ, Nat.succ.injEq] at hxa ⊢
        have hdiv : (x + 2 ^ (a + 1)) / 2 = x / 2 + 2 ^ a := by omega
        rw [hdiv]
        exact ih (x / 2) k' hxa
  have hadd_bit : ∀ k : ℕ, (m + 2 ^ v.val).testBit k = (decide (k = v.val) || m.testBit k) :=
    fun k => hadd_two_pow v.val m k hv
  have hlt128 : m + 2 ^ v.val < 128 := by
    by_contra hge
    have h7 : 128 ≤ m + 2 ^ v.val := by omega
    have hlt256 : m + 2 ^ v.val < 256 := by
      have : 2 ^ v.val ≤ 64 := by
        calc 2 ^ v.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 64 := by norm_num
      omega
    have hbit7 : (m + 2 ^ v.val).testBit 7 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, show (2 : ℕ) ^ 7 = 128 by norm_num]
      have hdiv1 : (m + 2 ^ v.val) / 128 = 1 := by omega
      simp [hdiv1]
    have hbit7' := hadd_bit 7
    have hm7 : m.testBit 7 = false := Nat.testBit_lt_two_pow (by change m < 128; exact hm)
    have hv7 : (7 : ℕ) ≠ v.val := by omega
    simp [hm7, hv7] at hbit7'
    rw [hbit7'] at hbit7; contradiction
  rw [Nat.sub_sub, h127 (m + 2 ^ v.val) hlt128 j.val j.isLt, hadd_bit j.val]
  by_cases hjv : j = v
  · subst hjv; simp
  · have hjv' : j.val ≠ v.val := fun h => hjv (Fin.ext h)
    simp [hjv, hjv']

private theorem hasSeyNonzero7_sound (D : OrientedGraph (Fin 7)) [DecidableRel D.adj]
    (hchk : hasSeyNonzero7
      (finsetMask (D.outNbr 0)) (finsetMask (D.outNbr 1)) (finsetMask (D.outNbr 2))
      (finsetMask (D.outNbr 3)) (finsetMask (D.outNbr 4)) (finsetMask (D.outNbr 5))
      (finsetMask (D.outNbr 6)) = true) :
    ∃ v : Fin 7, v ≠ 0 ∧ D.IsSeymourVertex v := by
  have hisSey : ∀ (v : Fin 7),
      isSey7 (2 ^ v.val) (finsetMask (D.outNbr v))
        (finsetMask (D.outNbr 0)) (finsetMask (D.outNbr 1)) (finsetMask (D.outNbr 2))
        (finsetMask (D.outNbr 3)) (finsetMask (D.outNbr 4)) (finsetMask (D.outNbr 5))
        (finsetMask (D.outNbr 6)) = true →
      D.IsSeymourVertex v := by
    intro v hv
    unfold isSey7 at hv
    simp only [decide_eq_true_eq, secPop7_eq_pop7_and] at hv
    have hsec_eq : reach2_7 (finsetMask (D.outNbr v))
        (finsetMask (D.outNbr 0)) (finsetMask (D.outNbr 1)) (finsetMask (D.outNbr 2))
        (finsetMask (D.outNbr 3)) (finsetMask (D.outNbr 4)) (finsetMask (D.outNbr 5))
        (finsetMask (D.outNbr 6)) &&& (127 - finsetMask (D.outNbr v) - 2 ^ v.val) =
        finsetMask (D.secondOutNbr v) := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and]
      by_cases hk : k < 7
      · let j : Fin 7 := ⟨k, hk⟩
        have hltm : finsetMask (D.outNbr v) < 128 := finsetMask_lt_two_pow _
        have hv_false : (finsetMask (D.outNbr v)).testBit v.val = false := by
          rw [testBit_finsetMask]; simp [D.not_mem_outNbr_self v]
        have hc := testBit_compl7 hltm v j hv_false
        dsimp [j] at hc
        rw [hc, testBit_finsetMask (D.outNbr v) j, testBit_finsetMask (D.secondOutNbr v) j]
        -- Show reach2_7 testBit k ↔ ∃ u, D.adj v u ∧ D.adj u j
        have hr : (reach2_7 (finsetMask (D.outNbr v))
            (finsetMask (D.outNbr 0)) (finsetMask (D.outNbr 1)) (finsetMask (D.outNbr 2))
            (finsetMask (D.outNbr 3)) (finsetMask (D.outNbr 4)) (finsetMask (D.outNbr 5))
            (finsetMask (D.outNbr 6))).testBit k =
            decide (∃ u : Fin 7, D.adj v u ∧ D.adj u j) := by
          unfold reach2_7
          simp only [Nat.testBit_or]
          have hterm : ∀ (u : Fin 7),
              (if (finsetMask (D.outNbr v) / 2 ^ u.val) % 2 = 1 then finsetMask (D.outNbr u) else 0).testBit k =
              decide (D.adj v u ∧ D.adj u j) := by
            intro u
            have htb := testBit_finsetMask (D.outNbr v) u
            rw [Nat.testBit_eq_decide_div_mod_eq] at htb
            by_cases hvu : D.adj v u
            · have hmem : u ∈ D.outNbr v := D.mem_outNbr.mpr hvu
              simp only [hmem, decide_true, decide_eq_true_eq] at htb
              simp only [htb, ↓reduceIte, hvu, true_and]
              simpa [j, D.mem_outNbr] using testBit_finsetMask (D.outNbr u) j
            · have hmem : u ∉ D.outNbr v := by rwa [D.mem_outNbr]
              simp only [hmem, decide_false, decide_eq_false_iff_not] at htb
              simp [htb, hvu]
          have h0 := hterm 0; have h1 := hterm 1; have h2 := hterm 2; have h3 := hterm 3
          have h4 := hterm 4; have h5 := hterm 5; have h6 := hterm 6
          simp only [Fin.val_zero, Fin.val_one, pow_zero, Nat.div_one, pow_one] at h0 h1
          change (if finsetMask (D.outNbr v) / 4 % 2 = 1 then finsetMask (D.outNbr 2) else 0).testBit k = _ at h2
          change (if finsetMask (D.outNbr v) / 8 % 2 = 1 then finsetMask (D.outNbr 3) else 0).testBit k = _ at h3
          change (if finsetMask (D.outNbr v) / 16 % 2 = 1 then finsetMask (D.outNbr 4) else 0).testBit k = _ at h4
          change (if finsetMask (D.outNbr v) / 32 % 2 = 1 then finsetMask (D.outNbr 5) else 0).testBit k = _ at h5
          change (if finsetMask (D.outNbr v) / 64 % 2 = 1 then finsetMask (D.outNbr 6) else 0).testBit k = _ at h6
          rw [h0, h1, h2, h3, h4, h5, h6]
          cases hb : decide (∃ u : Fin 7, D.adj v u ∧ D.adj u j)
          · simp only [decide_eq_false_iff_not, not_exists] at hb
            have hfalse : ∀ u : Fin 7, decide (D.adj v u ∧ D.adj u j) = false := fun u =>
              decide_eq_false (hb u)
            rw [hfalse 0, hfalse 1, hfalse 2, hfalse 3, hfalse 4, hfalse 5, hfalse 6]
            rfl
          · simp only [decide_eq_true_eq] at hb
            rcases hb with ⟨u, hu⟩
            have huv : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by
              fin_cases u <;> simp
            rcases huv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [hu]
        rw [hr]
        cases h1 : decide (∃ u : Fin 7, D.adj v u ∧ D.adj u j) <;>
          cases h2 : decide (j ≠ v) <;>
          cases h3 : decide (j ∈ D.outNbr v)
        all_goals
          simp only [decide_eq_true_eq, decide_eq_false_iff_not, mem_outNbr] at h1 h2 h3
          simp [mem_secondOutNbr, h1, h2, h3]
      · have hlt1 : 127 - finsetMask (D.outNbr v) - 2 ^ v.val < 2 ^ k := by
          calc 127 - finsetMask (D.outNbr v) - 2 ^ v.val ≤ 127 :=
                (Nat.sub_le _ _).trans (Nat.sub_le _ _)
            _ < 2 ^ 7 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hlt2 : finsetMask (D.secondOutNbr v) < 2 ^ k :=
          lt_of_lt_of_le (finsetMask_lt_two_pow _) (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2, Bool.and_false]
    rw [hsec_eq, pop7_eq_card, pop7_eq_card] at hv
    exact hv
  unfold hasSeyNonzero7 at hchk
  simp only [Bool.or_eq_true] at hchk
  rcases hchk with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · exact ⟨1, by decide, hisSey 1 h1⟩
  · exact ⟨2, by decide, hisSey 2 h2⟩
  · exact ⟨3, by decide, hisSey 3 h3⟩
  · exact ⟨4, by decide, hisSey 4 h4⟩
  · exact ⟨5, by decide, hisSey 5 h5⟩
  · exact ⟨6, by decide, hisSey 6 h6⟩

/-- Safe `Nat`-indexed adjacency boolean for an oriented graph on `Fin 7`. -/
private def adj7b (D : OrientedGraph (Fin 7)) [DecidableRel D.adj] (a b : ℕ) : Bool :=
  if h : a < 7 ∧ b < 7 then decide (D.adj ⟨a, h.1⟩ ⟨b, h.2⟩) else false

private theorem adj7b_eq (D : OrientedGraph (Fin 7)) [DecidableRel D.adj]
    {a b : ℕ} (ha : a < 7) (hb : b < 7) :
    adj7b D a b = decide (D.adj ⟨a, ha⟩ ⟨b, hb⟩) := by
  simp [adj7b, ha, hb]

/-- Helper invariant connecting the 6-tuple bitmask state `(o1..o6)` and degrees `(d1..d6)`
and remaining undecided pair counts `(l1..l6)` to an oriented graph `D` on `Fin 7`. -/
private def StateMatches (D : OrientedGraph (Fin 7)) [DecidableRel D.adj]
    (o0 : ℕ) (pairs : List (ℕ × ℕ)) (bud : ℕ)
    (o1 o2 o3 o4 o5 o6 d1 d2 d3 d4 d5 d6 l1 l2 l3 l4 l5 l6 : ℕ) : Prop :=
  finsetMask (D.outNbr 0) = o0 ∧
  pairs.Nodup ∧
  (∀ p ∈ pairs, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 6 ∧ (adj7b D p.1 p.2 = true ∨ adj7b D p.2 p.1 = true)) ∧
  -- For each v ∈ {1..6}: full mask = current mask + bits from undecided pairs directed out of v
  (∀ v : Fin 7, 1 ≤ v.val →
    finsetMask (D.outNbr v) = get6 o1 o2 o3 o4 o5 o6 v.val +
      ∑ p ∈ pairs.toFinset,
        (if p.1 = v.val ∧ adj7b D p.1 p.2 = true then 2 ^ p.2
         else if p.2 = v.val ∧ adj7b D p.2 p.1 = true then 2 ^ p.1
         else 0)) ∧
  (∀ v : Fin 7, 1 ≤ v.val →
    D.outDeg v = get6 d1 d2 d3 d4 d5 d6 v.val +
      (pairs.countP (fun p =>
        (p.1 == v.val && adj7b D p.1 p.2) ||
        (p.2 == v.val && adj7b D p.2 p.1)))) ∧
  (∀ v : Fin 7, 1 ≤ v.val →
    get6 l1 l2 l3 l4 l5 l6 v.val = pairs.countP (fun p => p.1 == v.val || p.2 == v.val)) ∧
  (∀ v : Fin 7, 1 ≤ v.val → 3 ≤ D.outDeg v) ∧
  (∑ v ∈ (Finset.univ.erase (0 : Fin 7)), (D.outDeg v - 3) ≤
    bud + ∑ v ∈ (Finset.univ.erase (0 : Fin 7)), (get6 d1 d2 d3 d4 d5 d6 v.val - 3))

private theorem get6_update {a : ℕ} (ha1 : 1 ≤ a) (ha6 : a ≤ 6)
    (v1 v2 v3 v4 v5 v6 : ℕ) (x : ℕ) (w : ℕ) (hw1 : 1 ≤ w) (hw6 : w ≤ 6) :
    get6 (if a == 1 then v1 + x else v1) (if a == 2 then v2 + x else v2)
         (if a == 3 then v3 + x else v3) (if a == 4 then v4 + x else v4)
         (if a == 5 then v5 + x else v5) (if a == 6 then v6 + x else v6) w =
    get6 v1 v2 v3 v4 v5 v6 w + (if a = w then x else 0) := by
  interval_cases a <;> interval_cases w <;> simp [get6]

private theorem bit7_eq {b : ℕ} (hb : b ≤ 6) : bit7 b = 2 ^ b := by
  interval_cases b <;> decide

private theorem get6_addOut7 {a b : ℕ} (ha1 : 1 ≤ a) (ha6 : a ≤ 6) (hb6 : b ≤ 6)
    (o1 o2 o3 o4 o5 o6 : ℕ) (w : ℕ) (hw1 : 1 ≤ w) (hw6 : w ≤ 6) :
    let r := addOut7 a b o1 o2 o3 o4 o5 o6
    get6 r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2 w =
    get6 o1 o2 o3 o4 o5 o6 w + (if a = w then 2 ^ b else 0) := by
  have hsh : bit7 b = 2 ^ b := bit7_eq hb6
  interval_cases a <;> interval_cases w <;> simp [addOut7, get6, hsh]

private theorem get6_sub_left {u v : ℕ} (_hu1 : 1 ≤ u) (_hu6 : u ≤ 6) (_hv1 : 1 ≤ v) (_hv6 : v ≤ 6)
    (l1 l2 l3 l4 l5 l6 : ℕ) (w : ℕ) (hw1 : 1 ≤ w) (hw6 : w ≤ 6) :
    get6 (if u == 1 || v == 1 then l1 - 1 else l1)
         (if u == 2 || v == 2 then l2 - 1 else l2)
         (if u == 3 || v == 3 then l3 - 1 else l3)
         (if u == 4 || v == 4 then l4 - 1 else l4)
         (if u == 5 || v == 5 then l5 - 1 else l5)
         (if u == 6 || v == 6 then l6 - 1 else l6) w =
    if u = w ∨ v = w then get6 l1 l2 l3 l4 l5 l6 w - 1 else get6 l1 l2 l3 l4 l5 l6 w := by
  interval_cases w
  · by_cases h : u = 1 ∨ v = 1 <;> simp [get6, h]
  · by_cases h : u = 2 ∨ v = 2 <;> simp [get6, h]
  · by_cases h : u = 3 ∨ v = 3 <;> simp [get6, h]
  · by_cases h : u = 4 ∨ v = 4 <;> simp [get6, h]
  · by_cases h : u = 5 ∨ v = 5 <;> simp [get6, h]
  · by_cases h : u = 6 ∨ v = 6 <;> simp [get6, h]

/-- Soundness of the pure-kernel budget-pruned DFS `dfs7`. -/
private theorem dfs7_sound (D : OrientedGraph (Fin 7)) [DecidableRel D.adj]
    (o0 : ℕ) (pairs : List (ℕ × ℕ)) :
    ∀ (bud o1 o2 o3 o4 o5 o6 d1 d2 d3 d4 d5 d6 l1 l2 l3 l4 l5 l6 : ℕ),
      StateMatches D o0 pairs bud o1 o2 o3 o4 o5 o6 d1 d2 d3 d4 d5 d6 l1 l2 l3 l4 l5 l6 →
      dfs7 o0 pairs bud o1 o2 o3 o4 o5 o6 d1 d2 d3 d4 d5 d6 l1 l2 l3 l4 l5 l6 = true →
      ∃ v : Fin 7, v ≠ 0 ∧ D.IsSeymourVertex v := by
  induction pairs with
  | nil =>
    intro bud o1 o2 o3 o4 o5 o6 d1 d2 d3 d4 d5 d6 l1 l2 l3 l4 l5 l6 hst hchk
    rcases hst with ⟨ho0, _, _, hmasks, _, _, _, _⟩
    have h1 : finsetMask (D.outNbr 1) = o1 := by simpa [get6] using hmasks 1 (by decide)
    have h2 : finsetMask (D.outNbr 2) = o2 := by simpa [get6] using hmasks 2 (by decide)
    have h3 : finsetMask (D.outNbr 3) = o3 := by simpa [get6] using hmasks 3 (by decide)
    have h4 : finsetMask (D.outNbr 4) = o4 := by simpa [get6] using hmasks 4 (by decide)
    have h5 : finsetMask (D.outNbr 5) = o5 := by simpa [get6] using hmasks 5 (by decide)
    have h6 : finsetMask (D.outNbr 6) = o6 := by simpa [get6] using hmasks 6 (by decide)
    unfold dfs7 at hchk
    rw [← ho0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6] at hchk
    exact hasSeyNonzero7_sound D hchk
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    intro bud o1 o2 o3 o4 o5 o6 d1 d2 d3 d4 d5 d6 l1 l2 l3 l4 l5 l6 hst hchk
    rcases hst with ⟨ho0, hnd, hpairs, hmasks, hdegs, hlefts, hge3, hbud⟩
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_rest⟩
    have huv := hpairs (u, v) (by simp)
    rcases huv with ⟨hu1, huv_lt, hv6, hor⟩
    have hu6 : u ≤ 6 := by omega
    have hv1 : 1 ≤ v := by omega
    have huv_ne : u ≠ v := by omega
    unfold dfs7 at hchk
    dsimp only at hchk
    rw [Bool.and_eq_true] at hchk
    -- Count of remaining pairs for every vertex after popping (u, v)
    have hleft_step : ∀ w : Fin 7, 1 ≤ w.val →
        get6 (if u == 1 || v == 1 then l1 - 1 else l1)
             (if u == 2 || v == 2 then l2 - 1 else l2)
             (if u == 3 || v == 3 then l3 - 1 else l3)
             (if u == 4 || v == 4 then l4 - 1 else l4)
             (if u == 5 || v == 5 then l5 - 1 else l5)
             (if u == 6 || v == 6 then l6 - 1 else l6) w.val =
        rest.countP (fun q => q.1 == w.val || q.2 == w.val) := by
      intro w hw1
      rw [get6_sub_left hu1 hu6 hv1 hv6 l1 l2 l3 l4 l5 l6 w.val hw1 (by omega)]
      have hl := hlefts w hw1
      rw [List.countP_cons] at hl
      by_cases hw : u = w.val ∨ v = w.val
      · rcases hw with rfl | rfl <;> simp at hl ⊢ <;> omega
      · push Not at hw
        simp [hw.1, hw.2] at hl ⊢
        omega
    -- Step helper for either direction (a → b) of the arc between u and v
    have hbranch : ∀ (a b : ℕ) (ha1 : 1 ≤ a) (ha6 : a ≤ 6) (hb1 : 1 ≤ b) (hb6 : b ≤ 6)
        (hab_pair : (a = u ∧ b = v) ∨ (a = v ∧ b = u))
        (hadj : adj7b D a b = true),
        (if get6 d1 d2 d3 d4 d5 d6 b +
            get6 (if u == 1 || v == 1 then l1 - 1 else l1)
                 (if u == 2 || v == 2 then l2 - 1 else l2)
                 (if u == 3 || v == 3 then l3 - 1 else l3)
                 (if u == 4 || v == 4 then l4 - 1 else l4)
                 (if u == 5 || v == 5 then l5 - 1 else l5)
                 (if u == 6 || v == 6 then l6 - 1 else l6) b < 3 then true
         else if get6 d1 d2 d3 d4 d5 d6 a ≥ 3 && bud == 0 then true
         else
           let bud' := if get6 d1 d2 d3 d4 d5 d6 a ≥ 3 then bud - 1 else bud
           let r := addOut7 a b o1 o2 o3 o4 o5 o6
           dfs7 o0 rest bud' r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2
             (if a == 1 then d1 + 1 else d1) (if a == 2 then d2 + 1 else d2)
             (if a == 3 then d3 + 1 else d3) (if a == 4 then d4 + 1 else d4)
             (if a == 5 then d5 + 1 else d5) (if a == 6 then d6 + 1 else d6)
             (if u == 1 || v == 1 then l1 - 1 else l1) (if u == 2 || v == 2 then l2 - 1 else l2)
             (if u == 3 || v == 3 then l3 - 1 else l3) (if u == 4 || v == 4 then l4 - 1 else l4)
             (if u == 5 || v == 5 then l5 - 1 else l5) (if u == 6 || v == 6 then l6 - 1 else l6)) = true →
        ∃ w : Fin 7, w ≠ 0 ∧ D.IsSeymourVertex w := by
      intro a b ha1 ha6 hb1 hb6 hab_pair hadj hbr
      have hab_ne : a ≠ b := by rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      have hadj_D : D.adj ⟨a, by omega⟩ ⟨b, by omega⟩ := by
        rw [adj7b_eq D (by omega) (by omega), decide_eq_true_eq] at hadj; exact hadj
      have hna : adj7b D b a = false := by
        rw [adj7b_eq D (by omega) (by omega), decide_eq_false_iff_not]; exact D.asymm hadj_D
      -- Step 1: Show deg(b) + l'(b) ≥ 3 (so first prune is impossible!)
      have hb_ok : ¬ (get6 d1 d2 d3 d4 d5 d6 b +
          get6 (if u == 1 || v == 1 then l1 - 1 else l1)
               (if u == 2 || v == 2 then l2 - 1 else l2)
               (if u == 3 || v == 3 then l3 - 1 else l3)
               (if u == 4 || v == 4 then l4 - 1 else l4)
               (if u == 5 || v == 5 then l5 - 1 else l5)
               (if u == 6 || v == 6 then l6 - 1 else l6) b < 3) := by
        have hdb := hdegs ⟨b, by omega⟩ hb1
        have hlb := hleft_step ⟨b, by omega⟩ hb1
        have hgb := hge3 ⟨b, by omega⟩ hb1
        rw [List.countP_cons] at hdb
        have hhead0 : ((u == b && adj7b D u v) || (v == b && adj7b D v u)) = false := by
          rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [hab_ne, hna]
          · simp [hab_ne, hna]
        rw [hhead0] at hdb
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hdb
        have hcnt_le : rest.countP (fun q =>
            (q.1 == b && adj7b D q.1 q.2) || (q.2 == b && adj7b D q.2 q.1)) ≤
            rest.countP (fun q => q.1 == b || q.2 == b) := by
          apply List.countP_mono_left
          intro q _ hq
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hq ⊢
          rcases hq with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact Or.inl h1
          · exact Or.inr h2
        dsimp only at hdb hlb
        omega
      -- Step 2: Update degrees & check budget
      have hdeg_step : ∀ w : Fin 7, 1 ≤ w.val →
          D.outDeg w = get6 (if a == 1 then d1 + 1 else d1) (if a == 2 then d2 + 1 else d2)
                            (if a == 3 then d3 + 1 else d3) (if a == 4 then d4 + 1 else d4)
                            (if a == 5 then d5 + 1 else d5) (if a == 6 then d6 + 1 else d6) w.val +
            rest.countP (fun q =>
              (q.1 == w.val && adj7b D q.1 q.2) || (q.2 == w.val && adj7b D q.2 q.1)) := by
        intro w hw1
        rw [get6_update ha1 ha6 d1 d2 d3 d4 d5 d6 1 w.val hw1 (by omega)]
        have hdw := hdegs w hw1
        rw [List.countP_cons] at hdw
        have hhead : ((u == w.val && adj7b D u v) || (v == w.val && adj7b D v u)) = decide (a = w.val) := by
          rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · by_cases hwa : a = w.val
            · subst hwa; simp [hadj]
            · by_cases hwb : b = w.val
              · subst hwb; simp [hwa, hna]
              · simp [hwa, hwb]
          · by_cases hwa : a = w.val
            · subst hwa; simp [hadj]
            · by_cases hwb : b = w.val
              · subst hwb; simp [hwa, hna]
              · simp [hwa, hwb]
        rw [hhead] at hdw
        by_cases hwa : a = w.val <;> simp [hwa] at hdw ⊢ <;> omega
      -- Step 3: Show budget prune cannot trigger (`!(da ≥ 3 && bud == 0)`) and new budget invariant holds
      have hsum_step : ∑ w ∈ (Finset.univ.erase (0 : Fin 7)),
            (get6 (if a == 1 then d1 + 1 else d1) (if a == 2 then d2 + 1 else d2)
                  (if a == 3 then d3 + 1 else d3) (if a == 4 then d4 + 1 else d4)
                  (if a == 5 then d5 + 1 else d5) (if a == 6 then d6 + 1 else d6) w.val - 3) =
          (∑ w ∈ (Finset.univ.erase (0 : Fin 7)), (get6 d1 d2 d3 d4 d5 d6 w.val - 3)) +
            if 3 ≤ get6 d1 d2 d3 d4 d5 d6 a then 1 else 0 := by
        let aFin : Fin 7 := ⟨a, by omega⟩
        have ha_mem : aFin ∈ (Finset.univ.erase (0 : Fin 7)) := by
          rw [Finset.mem_erase]; exact ⟨fun h => by have := congr_arg Fin.val h; dsimp [aFin] at this; omega, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase (s := Finset.univ.erase 0) (f := fun w => get6 d1 d2 d3 d4 d5 d6 w.val - 3) ha_mem]
        have hrest_eq : ∑ w ∈ (Finset.univ.erase (0 : Fin 7)).erase aFin,
              (get6 (if a == 1 then d1 + 1 else d1) (if a == 2 then d2 + 1 else d2)
                    (if a == 3 then d3 + 1 else d3) (if a == 4 then d4 + 1 else d4)
                    (if a == 5 then d5 + 1 else d5) (if a == 6 then d6 + 1 else d6) w.val - 3) =
            ∑ w ∈ (Finset.univ.erase (0 : Fin 7)).erase aFin, (get6 d1 d2 d3 d4 d5 d6 w.val - 3) := by
          apply Finset.sum_congr rfl; intro w hw
          have hne_a : a ≠ w.val := fun h => (Finset.mem_erase.mp hw).1 (Fin.ext h.symm)
          have hw1 : 1 ≤ w.val := by
            have := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
            omega
          rw [get6_update ha1 ha6 d1 d2 d3 d4 d5 d6 1 w.val hw1 (by omega)]
          simp only [hne_a, ↓reduceIte, add_zero]
        rw [hrest_eq]
        have hupd_a := get6_update ha1 ha6 d1 d2 d3 d4 d5 d6 1 a ha1 ha6
        simp only [↓reduceIte] at hupd_a
        change (get6 _ _ _ _ _ _ a - 3) + _ = (get6 d1 d2 d3 d4 d5 d6 a - 3) + _ + _
        rw [hupd_a]
        split_ifs <;> omega
      have hsum_le_out : ∑ w ∈ (Finset.univ.erase (0 : Fin 7)),
            (get6 (if a == 1 then d1 + 1 else d1) (if a == 2 then d2 + 1 else d2)
                  (if a == 3 then d3 + 1 else d3) (if a == 4 then d4 + 1 else d4)
                  (if a == 5 then d5 + 1 else d5) (if a == 6 then d6 + 1 else d6) w.val - 3) ≤
          ∑ w ∈ (Finset.univ.erase (0 : Fin 7)), (D.outDeg w - 3) := by
        apply Finset.sum_le_sum; intro w hw
        have hw1 : 1 ≤ w.val := by have := (Finset.mem_erase.mp hw).1; omega
        have hdw := hdeg_step w hw1
        omega
      have hbud_ok : ¬ (get6 d1 d2 d3 d4 d5 d6 a ≥ 3 ∧ bud = 0) := by
        rintro ⟨hda3, rfl⟩
        simp only [hda3, ↓reduceIte] at hsum_step
        omega
      -- Simplify hbr to the recursive call
      simp only [hb_ok, ↓reduceIte] at hbr
      have hcond2 : (decide (get6 d1 d2 d3 d4 d5 d6 a ≥ 3) && (bud == 0)) = false := by
        cases h1 : decide (get6 d1 d2 d3 d4 d5 d6 a ≥ 3) <;> cases h2 : (bud == 0) <;> simp_all
      simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at hbr
      -- Apply induction hypothesis!
      apply ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbr
      refine ⟨ho0, hnd_rest, fun q hq => hpairs q (List.mem_cons_of_mem _ hq), ?_, hdeg_step, hleft_step, hge3, ?_⟩
      · -- Mask invariant
        intro w hw1
        rw [get6_addOut7 ha1 ha6 hb6 o1 o2 o3 o4 o5 o6 w.val hw1 (by omega)]
        have hm := hmasks w hw1
        rw [List.toFinset_cons, Finset.sum_insert (by simp [hnotmem])] at hm
        have hterm : (if u = w.val ∧ adj7b D u v = true then 2 ^ v
            else if v = w.val ∧ adj7b D v u = true then 2 ^ u else 0) =
            if a = w.val then 2 ^ b else 0 := by
          rcases hab_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · by_cases hwa : a = w.val
            · rw [← hwa]; simp [hadj]
            · by_cases hwb : b = w.val
              · rw [← hwb]; simp [hab_ne, hna]
              · simp [hwa, hwb]
          · by_cases hwa : a = w.val
            · rw [← hwa]; simp [hadj, hna]
            · by_cases hwb : b = w.val
              · rw [← hwb]; simp [hab_ne, hna]
              · simp [hwa, hwb]
        rw [hterm] at hm
        omega
      · -- Budget invariant
        rw [hsum_step]
        by_cases hda3 : 3 ≤ get6 d1 d2 d3 d4 d5 d6 a
        · have hbpos : 1 ≤ bud := by
            by_contra h0; exact hbud_ok ⟨hda3, by omega⟩
          simp only [hda3, ↓reduceIte]
          omega
        · simp only [hda3, ↓reduceIte, add_zero]
          exact hbud
    rcases hor with huv_adj | hvu_adj
    · exact hbranch u v hu1 hu6 hv1 hv6 (Or.inl ⟨rfl, rfl⟩) huv_adj hchk.1
    · exact hbranch v u hv1 hv6 hu1 hu6 (Or.inr ⟨rfl, rfl⟩) hvu_adj hchk.2

/-- Soundness of `runCase7`: if `runCase7 missing o0 = true`, then NO oriented graph `D` on `Fin 7`
whose non-adjacent pairs among `{0..6}` are contained in `missing`, whose `outNbr 0` mask is `o0`,
and whose vertices `1..6` all have out-degree at least `3` can have all of `1..6` non-Seymour. -/
private theorem runCase7_sound (missing : List (ℕ × ℕ)) (o0 : ℕ)
    (hmiss_nodup : missing.Nodup)
    (hmiss_valid : ∀ p ∈ missing, p.1 < p.2 ∧ p.2 ≤ 6)
    (hmiss_len : missing.length + pop7 o0 ≤ 3)
    (hrun : runCase7 missing o0 = true)
    (D : OrientedGraph (Fin 7)) [DecidableRel D.adj]
    (ho0 : finsetMask (D.outNbr 0) = o0)
    (hge3 : ∀ v : Fin 7, 1 ≤ v.val → 3 ≤ D.outDeg v)
    (hmiss_D : ∀ u v : Fin 7, u < v → ¬ D.adj u v → ¬ D.adj v u → (u.val, v.val) ∈ missing)
    (hmiss_exact : ∀ p, (hp : p ∈ missing) →
      ¬ D.adj ⟨p.1, by have := hmiss_valid p hp; omega⟩ ⟨p.2, by have := hmiss_valid p hp; omega⟩ ∧
      ¬ D.adj ⟨p.2, by have := hmiss_valid p hp; omega⟩ ⟨p.1, by have := hmiss_valid p hp; omega⟩) :
    ∃ v : Fin 7, v ≠ 0 ∧ D.IsSeymourVertex v := by
  unfold runCase7 at hrun
  dsimp only at hrun
  set pairs := allPairs16.filter (fun p => !missing.contains p)
  have hall_nd : allPairs16.Nodup := by decide
  have hpairs_nd : pairs.Nodup := hall_nd.filter _
  have hall_mem : ∀ u v : ℕ, 1 ≤ u → u < v → v ≤ 6 → (u, v) ∈ allPairs16 := by
    intro u v hu1 huv hv6
    have hu6 : u ≤ 6 := by omega
    interval_cases u <;> interval_cases v <;> decide
  have hall_valid : ∀ p ∈ allPairs16, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 6 := by decide
  have hpairs_valid : ∀ p ∈ pairs, 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 6 ∧
      (adj7b D p.1 p.2 = true ∨ adj7b D p.2 p.1 = true) := by
    intro p hp
    have ⟨hp_all, hp_notm⟩ := List.mem_filter.mp hp
    have hv := hall_valid p hp_all
    refine ⟨hv.1, hv.2.1, hv.2.2, ?_⟩
    rw [adj7b_eq D (by omega) (by omega), adj7b_eq D (by omega) (by omega),
        decide_eq_true_eq, decide_eq_true_eq]
    by_contra hneither
    push Not at hneither
    have hmem := hmiss_D ⟨p.1, by omega⟩ ⟨p.2, by omega⟩ hv.2.1 hneither.1 hneither.2
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hp_notm
    exact hp_notm hmem
  -- Count total arcs = 21 - missing.length
  have htot_arcs : ∑ w : Fin 7, D.outDeg w = 21 - missing.length := by
    -- Sum of (adj x y + adj y x) over x < y equals 21 - missing.length
    have hcard : ∀ x : Fin 7, D.outDeg x = ∑ y : Fin 7, if D.adj x y then 1 else 0 := by
      intro x; rw [outDeg, outNbr, Finset.card_filter]
    have htwo : 2 * ∑ x : Fin 7, D.outDeg x =
        ∑ x : Fin 7, ∑ y : Fin 7, ((if D.adj x y then 1 else 0) + (if D.adj y x then 1 else 0)) := by
      simp_rw [hcard, two_mul]
      conv_lhs => rhs; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_add_distrib]
    -- Count non-adjacent ordered pairs (x ≠ y, ¬adj x y, ¬adj y x) = 2 * missing.length
    let MissFin : Finset (Fin 7 × Fin 7) :=
      Finset.univ.filter (fun q => q.1 < q.2 ∧ ¬ D.adj q.1 q.2 ∧ ¬ D.adj q.2 q.1)
    have hMiss_card : MissFin.card = missing.length := by
      rw [← List.toFinset_card_of_nodup hmiss_nodup]
      apply Finset.card_bij (fun q _ => (q.1.val, q.2.val))
      · intro q hq
        have hq' := (Finset.mem_filter.mp hq).2
        rw [List.mem_toFinset]
        exact hmiss_D q.1 q.2 hq'.1 hq'.2.1 hq'.2.2
      · intro q1 _ q2 _ hEq
        exact Prod.ext (Fin.ext (Prod.mk.inj hEq).1) (Fin.ext (Prod.mk.inj hEq).2)
      · intro p hp
        rw [List.mem_toFinset] at hp
        have hv := hmiss_valid p hp
        have he := hmiss_exact p hp
        refine ⟨(⟨p.1, by omega⟩, ⟨p.2, by omega⟩), ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.1, he.1, he.2⟩
    have hsum_all : ∑ x : Fin 7, ∑ y : Fin 7,
          ((if D.adj x y then 1 else 0) + (if D.adj y x then 1 else 0)) +
          ∑ x : Fin 7, ∑ y : Fin 7, (if x ≠ y ∧ ¬ D.adj x y ∧ ¬ D.adj y x then 1 else 0) = 42 := by
      rw [← Finset.sum_add_distrib]
      have hrow : ∀ x : Fin 7,
          (∑ y : Fin 7, ((if D.adj x y then 1 else 0) + (if D.adj y x then 1 else 0))) +
          (∑ y : Fin 7, (if x ≠ y ∧ ¬ D.adj x y ∧ ¬ D.adj y x then 1 else 0)) = 6 := by
        intro x
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ y : Fin 7,
            ((if D.adj x y then 1 else 0) + (if D.adj y x then 1 else 0)) +
            (if x ≠ y ∧ ¬ D.adj x y ∧ ¬ D.adj y x then 1 else 0) = if x ≠ y then 1 else 0 := by
          intro y
          by_cases hxy : x = y
          · subst hxy; simp [D.loopless x]
          · by_cases h1 : D.adj x y
            · simp [hxy, h1, D.asymm h1]
            · by_cases h2 : D.adj y x <;> simp [hxy, h1, h2]
        simp_rw [hterm, ← Finset.card_filter]
        have : Finset.univ.filter (fun y : Fin 7 => x ≠ y) = Finset.univ.erase x := by
          ext y; simp [ne_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hmiss_sum : ∑ x : Fin 7, ∑ y : Fin 7, (if x ≠ y ∧ ¬ D.adj x y ∧ ¬ D.adj y x then 1 else 0) =
        2 * MissFin.card := by
      have hsplit : ∀ x y : Fin 7,
          (if x ≠ y ∧ ¬ D.adj x y ∧ ¬ D.adj y x then (1 : ℕ) else 0) =
          (if x < y ∧ ¬ D.adj x y ∧ ¬ D.adj y x then 1 else 0) +
          (if y < x ∧ ¬ D.adj y x ∧ ¬ D.adj x y then 1 else 0) := by
        intro x y
        by_cases hlt : x < y
        · have hne : x ≠ y := ne_of_lt hlt
          have hgt : ¬ y < x := not_lt_of_gt hlt
          by_cases h1 : D.adj x y <;> by_cases h2 : D.adj y x <;> simp [hlt, hne, hgt, h1, h2]
        · by_cases hgt : y < x
          · have hne : x ≠ y := ne_of_gt hgt
            by_cases h1 : D.adj x y <;> by_cases h2 : D.adj y x <;> simp [hlt, hne, hgt, h1, h2]
          · have hEq : x = y := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            subst hEq; simp
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hswap : ∑ x : Fin 7, ∑ y : Fin 7, (if y < x ∧ ¬ D.adj y x ∧ ¬ D.adj x y then 1 else 0) =
          ∑ x : Fin 7, ∑ y : Fin 7, (if x < y ∧ ¬ D.adj x y ∧ ¬ D.adj y x then 1 else 0) :=
        Finset.sum_comm
      rw [hswap, ← two_mul]
      apply congrArg (2 * ·)
      rw [← Finset.sum_product']
      simp only [MissFin, Finset.card_filter]
      rfl
    omega
  -- Check initial out-bit to 0 for each vertex w ∈ {1..6}
  have hinit_iff : ∀ (w : Fin 7), 1 ≤ w.val →
      (if missing.contains (0, w.val) || ((o0 / bit7 w.val) % 2 == 1) then (0 : ℕ) else 1) =
      if D.adj w 0 then 1 else 0 := by
    intro w hw1
    have h0w_bit : ((o0 / bit7 w.val) % 2 == 1) = decide (D.adj 0 w) := by
      rw [← ho0, bit7_eq (by omega)]
      have htb := testBit_finsetMask (D.outNbr 0) w
      rw [Nat.testBit_eq_decide_div_mod_eq] at htb
      simp only [mem_outNbr] at htb
      cases h : decide (D.adj 0 w)
      · simp only [h, decide_eq_false_iff_not] at htb ⊢
        simp [htb]
      · simp only [h, decide_eq_true_eq] at htb ⊢
        simp [htb]
    rw [h0w_bit]
    by_cases hw0 : D.adj w 0
    · have hnot0w : ¬ D.adj 0 w := D.asymm hw0
      have hnotm : (0, w.val) ∉ missing := fun hm => (hmiss_exact (0, w.val) hm).2 hw0
      simp [hw0, hnot0w, hnotm]
    · by_cases h0w : D.adj 0 w
      · simp [hw0, h0w]
      · have hm : (0, w.val) ∈ missing := hmiss_D 0 w hw1 h0w hw0
        simp [hw0, h0w, hm]
  apply dfs7_sound D o0 pairs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun
  refine ⟨ho0, hpairs_nd, hpairs_valid, ?_, ?_, ?_, hge3, ?_⟩
  · -- Initial mask invariant
    intro w hw1
    have hget : get6
        (if missing.contains (0, 1) || (o0 / bit7 1) % 2 == 1 then 0 else 1)
        (if missing.contains (0, 2) || (o0 / bit7 2) % 2 == 1 then 0 else 1)
        (if missing.contains (0, 3) || (o0 / bit7 3) % 2 == 1 then 0 else 1)
        (if missing.contains (0, 4) || (o0 / bit7 4) % 2 == 1 then 0 else 1)
        (if missing.contains (0, 5) || (o0 / bit7 5) % 2 == 1 then 0 else 1)
        (if missing.contains (0, 6) || (o0 / bit7 6) % 2 == 1 then 0 else 1) w.val =
        if D.adj w 0 then 1 else 0 := by
      rw [← hinit_iff w hw1]
      have hwv : w.val = 1 ∨ w.val = 2 ∨ w.val = 3 ∨ w.val = 4 ∨ w.val = 5 ∨ w.val = 6 := by omega
      rcases hwv with h | h | h | h | h | h <;> simp [get6, h]
    rw [hget]
    unfold finsetMask
    have hsplit0 : ∑ x ∈ (Finset.univ : Finset (Fin 7)), (if x ∈ D.outNbr w then 2 ^ x.val else 0) =
        (if D.adj w 0 then 1 else 0) +
        ∑ x ∈ Finset.univ.erase (0 : Fin 7), (if D.adj w x then 2 ^ x.val else 0) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 7))]
      simp [mem_outNbr]
    have hfilt : (Finset.univ.filter (fun x : Fin 7 => x ∈ D.outNbr w)) = D.outNbr w := by
      ext x; simp
    rw [← hfilt, Finset.sum_filter, hsplit0]
    apply congrArg ((if D.adj w 0 then 1 else 0) + ·)
    -- Match each nonzero out-neighbor x of w with the unique pair {w, x} in pairs!
    have hsum_eq : ∑ x ∈ Finset.univ.erase (0 : Fin 7), (if D.adj w x then 2 ^ x.val else 0) =
        ∑ p ∈ pairs.toFinset,
          (if p.1 = w.val ∧ adj7b D p.1 p.2 = true then 2 ^ p.2
           else if p.2 = w.val ∧ adj7b D p.2 p.1 = true then 2 ^ p.1 else 0) := by
      rw [← Finset.sum_filter]
      have hrhs : ∑ p ∈ pairs.toFinset,
            (if p.1 = w.val ∧ adj7b D p.1 p.2 = true then 2 ^ p.2
             else if p.2 = w.val ∧ adj7b D p.2 p.1 = true then 2 ^ p.1 else 0) =
          ∑ p ∈ pairs.toFinset.filter (fun p =>
            (p.1 = w.val ∧ adj7b D p.1 p.2 = true) ∨ (p.2 = w.val ∧ adj7b D p.2 p.1 = true)),
            (if p.1 = w.val ∧ adj7b D p.1 p.2 = true then 2 ^ p.2
             else if p.2 = w.val ∧ adj7b D p.2 p.1 = true then 2 ^ p.1 else 0) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro p hp hnot
        simp only [Finset.mem_filter, hp, true_and, not_or] at hnot
        simp [hnot.1, hnot.2]
      rw [hrhs]
      apply Finset.sum_nbij (fun x => if w.val < x.val then (w.val, x.val) else (x.val, w.val))
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hx
        have hwx := hx.2
        have hx0 : 1 ≤ x.val := by omega
        have hne : w.val ≠ x.val := fun h => D.loopless w (Fin.ext h ▸ hwx)
        simp only [Finset.mem_filter, List.mem_toFinset]
        by_cases hlt : w.val < x.val
        · simp only [hlt, ↓reduceIte]
          have hnotm : (w.val, x.val) ∉ missing := fun hm => (hmiss_exact _ hm).1 hwx
          refine ⟨List.mem_filter.mpr ⟨hall_mem w.val x.val hw1 hlt (by omega), by simp [hnotm]⟩,
            Or.inl (by rw [adj7b_eq D w.isLt x.isLt]; simp [hwx])⟩
        · have hgt : x.val < w.val := by omega
          simp only [hlt, ↓reduceIte]
          have hnotm : (x.val, w.val) ∉ missing := fun hm => (hmiss_exact _ hm).2 hwx
          refine ⟨List.mem_filter.mpr ⟨hall_mem x.val w.val hx0 hgt (by omega), by simp [hnotm]⟩,
            Or.inr (by rw [adj7b_eq D w.isLt x.isLt]; simp [hwx])⟩
      · intro x1 hx1 x2 hx2 hEq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hx1 hx2
        have hne1 : w.val ≠ x1.val := fun h => D.loopless w (Fin.ext h ▸ hx1.2)
        have hne2 : w.val ≠ x2.val := fun h => D.loopless w (Fin.ext h ▸ hx2.2)
        by_cases h1 : w.val < x1.val <;> by_cases h2 : w.val < x2.val <;> simp [h1, h2] at hEq
        · exact Fin.ext hEq
        · omega
        · omega
        · exact Fin.ext hEq
      · rintro ⟨p1, p2⟩ hp
        simp only [Finset.mem_coe, Finset.mem_filter, List.mem_toFinset] at hp
        have hv := (hpairs_valid (p1, p2) hp.1)
        dsimp only at hv hp
        rcases hp.2 with ⟨hp1, hadj⟩ | ⟨hp2, hadj⟩
        · rw [adj7b_eq D (by omega) (by omega), decide_eq_true_eq] at hadj
          refine ⟨⟨p2, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨fun h => by have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
            have hw_eq : (⟨p1, by omega⟩ : Fin 7) = w := Fin.ext hp1
            rwa [hw_eq] at hadj
          · simp [← hp1, hv.2.1]
        · rw [adj7b_eq D (by omega) (by omega), decide_eq_true_eq] at hadj
          refine ⟨⟨p1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨fun h => by have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
            have hw_eq : (⟨p2, by omega⟩ : Fin 7) = w := Fin.ext hp2
            rwa [hw_eq] at hadj
          · have hnot : ¬ p2 < p1 := by omega
            simp [← hp2, hnot]
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hx
        have hne : w.val ≠ x.val := fun h => D.loopless w (Fin.ext h ▸ hx.2)
        have hwx_b : adj7b D w.val x.val = true := by rw [adj7b_eq D w.isLt x.isLt]; exact decide_eq_true hx.2
        by_cases hlt : w.val < x.val
        · simp [hlt, hwx_b]
        · have hgt : x.val < w.val := by omega
          simp [hlt, hne.symm, hwx_b]
    exact hsum_eq
  · -- Initial degree invariant
    intro w hw1
    have hget : get6
        (if missing.contains (0, 1) || (o0 / bit7 1) % 2 == 1 then 0 else 1)
        (if missing.contains (0, 2) || (o0 / bit7 2) % 2 == 1 then 0 else 1)
        (if missing.contains (0, 3) || (o0 / bit7 3) % 2 == 1 then 0 else 1)
        (if missing.contains (0, 4) || (o0 / bit7 4) % 2 == 1 then 0 else 1)
        (if missing.contains (0, 5) || (o0 / bit7 5) % 2 == 1 then 0 else 1)
        (if missing.contains (0, 6) || (o0 / bit7 6) % 2 == 1 then 0 else 1) w.val =
        if D.adj w 0 then 1 else 0 := by
      rw [← hinit_iff w hw1]
      have hwv : w.val = 1 ∨ w.val = 2 ∨ w.val = 3 ∨ w.val = 4 ∨ w.val = 5 ∨ w.val = 6 := by omega
      rcases hwv with h | h | h | h | h | h <;> simp [get6, h]
    rw [hget]
    have hsplit0 : D.outDeg w = (if D.adj w 0 then 1 else 0) +
        (Finset.univ.erase (0 : Fin 7) |>.filter (fun x => D.adj w x)).card := by
      unfold outDeg outNbr
      rw [Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 7)),
          ← Finset.card_filter]
    rw [hsplit0]
    apply congrArg ((if D.adj w 0 then 1 else 0) + ·)
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hpairs_nd.filter _)]
    apply Finset.card_bij (fun x _ => if w.val < x.val then (w.val, x.val) else (x.val, w.val))
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hx
      have hwx := hx.2
      have hx0 : 1 ≤ x.val := by omega
      have hne : w.val ≠ x.val := fun h => D.loopless w (Fin.ext h ▸ hwx)
      have hwx_b : adj7b D w.val x.val = true := by rw [adj7b_eq D w.isLt x.isLt]; exact decide_eq_true hwx
      rw [List.mem_toFinset, List.mem_filter]
      by_cases hlt : w.val < x.val
      · simp only [hlt, ↓reduceIte]
        have hnotm : (w.val, x.val) ∉ missing := fun hm => (hmiss_exact _ hm).1 hwx
        exact ⟨List.mem_filter.mpr ⟨hall_mem w.val x.val hw1 hlt (by omega), by simp [hnotm]⟩,
          by simp [hwx_b]⟩
      · have hgt : x.val < w.val := by omega
        simp only [hlt, ↓reduceIte]
        have hnotm : (x.val, w.val) ∉ missing := fun hm => (hmiss_exact _ hm).2 hwx
        exact ⟨List.mem_filter.mpr ⟨hall_mem x.val w.val hx0 hgt (by omega), by simp [hnotm]⟩,
          by simp [hwx_b]⟩
    · intro x1 hx1 x2 hx2 hEq
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hx1 hx2
      have hne1 : w.val ≠ x1.val := fun h => D.loopless w (Fin.ext h ▸ hx1.2)
      have hne2 : w.val ≠ x2.val := fun h => D.loopless w (Fin.ext h ▸ hx2.2)
      by_cases h1 : w.val < x1.val <;> by_cases h2 : w.val < x2.val <;> simp [h1, h2] at hEq
      · exact Fin.ext hEq
      · omega
      · omega
      · exact Fin.ext hEq
    · rintro ⟨p1, p2⟩ hp
      rw [List.mem_toFinset, List.mem_filter] at hp
      have hv := hpairs_valid (p1, p2) hp.1
      dsimp only at hv hp
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
      rcases hp.2 with ⟨hp1, hadj⟩ | ⟨hp2, hadj⟩
      · rw [adj7b_eq D (by omega) (by omega), decide_eq_true_eq] at hadj
        refine ⟨⟨p2, by omega⟩, ?_, by simp [← hp1, hv.2.1]⟩
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun h => by have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
        have hw_eq : (⟨p1, by omega⟩ : Fin 7) = w := Fin.ext hp1
        rwa [hw_eq] at hadj
      · rw [adj7b_eq D (by omega) (by omega), decide_eq_true_eq] at hadj
        refine ⟨⟨p1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          refine ⟨fun h => by have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
          have hw_eq : (⟨p2, by omega⟩ : Fin 7) = w := Fin.ext hp2
          rwa [hw_eq] at hadj
        · have hnot : ¬ p2 < p1 := by omega
          simp [← hp2, hnot]
  · -- Initial remaining-pair count invariant
    intro w hw1
    have hwv : w.val = 1 ∨ w.val = 2 ∨ w.val = 3 ∨ w.val = 4 ∨ w.val = 5 ∨ w.val = 6 := by omega
    rcases hwv with h | h | h | h | h | h <;> simp [get6, h]
  · -- Initial budget invariant: ∑_{w=1..6} (d^+(w) - 3) = (21 - |missing| - d^+(0)) - 18 = 3 - |missing| - d^+(0)
    have hsum_nz : ∑ w ∈ Finset.univ.erase (0 : Fin 7), D.outDeg w = 21 - missing.length - D.outDeg 0 := by
      have h := htot_arcs
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 7))] at h
      omega
    have hsum_sub : ∑ w ∈ Finset.univ.erase (0 : Fin 7), (D.outDeg w - 3) + 18 =
        ∑ w ∈ Finset.univ.erase (0 : Fin 7), D.outDeg w := by
      have h18 : (18 : ℕ) = ∑ _w ∈ Finset.univ.erase (0 : Fin 7), 3 := by decide
      rw [h18, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro w hw
      have hw1 : 1 ≤ w.val := by have := (Finset.mem_erase.mp hw).1; omega
      exact Nat.sub_add_cancel (hge3 w hw1)
    have hd0 : pop7 o0 = D.outDeg 0 := by rw [← ho0, pop7_eq_card]; rfl
    omega

/-! ### The 20 Pure-Kernel Exhaustive Cases for Order 7 -/

private theorem case7_none_1 : runCase7 [] 2 = true := by decide
private theorem case7_none_2 : runCase7 [] 6 = true := by decide
private theorem case7_none_3 : runCase7 [] 14 = true := by decide
private theorem case7_01_1 : runCase7 [(0, 1)] 4 = true := by decide
private theorem case7_01_2 : runCase7 [(0, 1)] 12 = true := by decide
private theorem case7_12_1 : runCase7 [(1, 2)] 2 = true := by decide
private theorem case7_12_2 : runCase7 [(1, 2)] 8 = true := by decide
private theorem case7_12_3 : runCase7 [(1, 2)] 6 = true := by decide
private theorem case7_12_4 : runCase7 [(1, 2)] 10 = true := by decide
private theorem case7_12_5 : runCase7 [(1, 2)] 24 = true := by decide
private theorem case7_0102 : runCase7 [(0, 1), (0, 2)] 8 = true := by decide
private theorem case7_0112_1 : runCase7 [(0, 1), (1, 2)] 4 = true := by decide
private theorem case7_0112_2 : runCase7 [(0, 1), (1, 2)] 8 = true := by decide
private theorem case7_0123_1 : runCase7 [(0, 1), (2, 3)] 4 = true := by decide
private theorem case7_0123_2 : runCase7 [(0, 1), (2, 3)] 16 = true := by decide
private theorem case7_1213_1 : runCase7 [(1, 2), (1, 3)] 2 = true := by decide
private theorem case7_1213_2 : runCase7 [(1, 2), (1, 3)] 4 = true := by decide
private theorem case7_1213_3 : runCase7 [(1, 2), (1, 3)] 16 = true := by decide
private theorem case7_1234_1 : runCase7 [(1, 2), (3, 4)] 2 = true := by decide
private theorem case7_1234_2 : runCase7 [(1, 2), (3, 4)] 32 = true := by decide

/-! ### Symmetry Canonicalization on `Fin 7` Fixing `0` -/

/-- Extend a nodup list `l : List (Fin 7)` not containing `0` to a permutation `σ : Equiv.Perm (Fin 7)`
with `σ 0 = 0` and `σ (l[k]) = ⟨k + 1, _⟩` for all `k < l.length`. -/
private theorem exists_perm_fix0_of_list (l : List (Fin 7)) (h0 : (0 : Fin 7) ∉ l) (hnd : l.Nodup) :
    ∃ σ : Equiv.Perm (Fin 7), σ 0 = 0 ∧
      ∀ (k : ℕ) (hk : k < l.length), (σ l[k]).val = k + 1 := by
  let rest : List (Fin 7) := (List.finRange 7).filter (fun x => x != 0 && !l.contains x)
  let full : List (Fin 7) := 0 :: (l ++ rest)
  have hfull_nd : full.Nodup := by
    have hrest_nd : rest.Nodup := (List.nodup_finRange 7).filter _
    have hdisj : ∀ x ∈ l, x ∉ rest := by
      intro x hx hxr
      have h2 := (List.mem_filter.mp hxr).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h2
      exact h2.2 hx
    have h0rest : (0 : Fin 7) ∉ rest := by
      intro h0r; have := (List.mem_filter.mp h0r).2; simp at this
    rw [List.nodup_cons, List.mem_append, List.nodup_append]
    exact ⟨by push Not; exact ⟨h0, h0rest⟩, hnd, hrest_nd, fun a ha b hb hEq => hdisj a ha (hEq ▸ hb)⟩
  have hfull_mem : ∀ x : Fin 7, x ∈ full := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0; exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      rw [List.mem_append]
      by_cases hxl : x ∈ l
      · exact Or.inl hxl
      · refine Or.inr (List.mem_filter.mpr ⟨List.mem_finRange x, ?_⟩)
        simp [hx0, hxl]
  have hfull_len : full.length = 7 := by
    have hcard := List.toFinset_card_of_nodup hfull_nd
    have huniv : full.toFinset = Finset.univ := by
      ext x; simp [hfull_mem x]
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  let f : Fin 7 → Fin 7 := fun i => full[i.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro i j hEq
    have := (List.Nodup.getElem_inj_iff hfull_nd).mp hEq
    exact Fin.ext this
  let eBij : Equiv.Perm (Fin 7) := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  let σ : Equiv.Perm (Fin 7) := eBij.symm
  refine ⟨σ, ?_, ?_⟩
  · apply σ.symm.injective
    rw [Equiv.symm_apply_apply]
    change (0 : Fin 7) = f 0
    simp [f, full]
  · intro k hk
    have hk7 : k + 1 < 7 := by
      have hlen : l.length + 1 ≤ full.length := by dsimp [full]; simp
      omega
    have hfk : f ⟨k + 1, hk7⟩ = l[k] := by
      dsimp only [f, full]
      simp [List.getElem_append_left hk]
    have hσ : σ l[k] = ⟨k + 1, hk7⟩ := by
      rw [← hfk]
      exact Equiv.symm_apply_apply eBij ⟨k + 1, hk7⟩
    rw [hσ]

/-- Transport `D` along an isomorphism `σ : Equiv.Perm (Fin 7)` (`D'.adj x y ↔ D.adj (σ⁻¹ x) (σ⁻¹ y)`). -/
private def permGraph7 (σ : Equiv.Perm (Fin 7)) (D : OrientedGraph (Fin 7)) : OrientedGraph (Fin 7) where
  adj x y := D.adj (σ.symm x) (σ.symm y)
  loopless x := D.loopless (σ.symm x)
  asymm h1 h2 := D.asymm h1 h2

private instance permGraph7DecidableRel (σ : Equiv.Perm (Fin 7)) (D : OrientedGraph (Fin 7))
    [DecidableRel D.adj] : DecidableRel (permGraph7 σ D).adj :=
  fun x y => inferInstanceAs (Decidable (D.adj (σ.symm x) (σ.symm y)))

private def permGraph7Iso (σ : Equiv.Perm (Fin 7)) (D : OrientedGraph (Fin 7)) :
    D.Iso (permGraph7 σ D) where
  toEquiv := σ
  map_adj' u v := by simp [permGraph7]

/-- Canonicalization helper: apply `runCase7_sound` to `permGraph7 σ D` for a given `σ` fixing `0`. -/
private theorem no_unique_from_perm (D : OrientedGraph (Fin 7)) [DecidableRel D.adj]
    (hge3 : ∀ v : Fin 7, 1 ≤ v.val → 3 ≤ D.outDeg v)
    (σ : Equiv.Perm (Fin 7)) (hσ0 : σ 0 = 0)
    (missing : List (ℕ × ℕ)) (o0 : ℕ) (ho0_lt : o0 < 128)
    (hmiss_nodup : missing.Nodup)
    (hmiss_valid : ∀ p ∈ missing, p.1 < p.2 ∧ p.2 ≤ 6)
    (hmiss_len : missing.length + pop7 o0 ≤ 3)
    (hrun : runCase7 missing o0 = true)
    (ho0 : (D.outNbr 0).image σ = Finset.univ.filter (fun x : Fin 7 => o0.testBit x.val))
    (hmiss_D : ∀ u v : Fin 7, u < v → ¬ (permGraph7 σ D).adj u v → ¬ (permGraph7 σ D).adj v u →
      (u.val, v.val) ∈ missing)
    (hmiss_exact : ∀ p, (hp : p ∈ missing) →
      ¬ (permGraph7 σ D).adj ⟨p.1, by have := hmiss_valid p hp; omega⟩ ⟨p.2, by have := hmiss_valid p hp; omega⟩ ∧
      ¬ (permGraph7 σ D).adj ⟨p.2, by have := hmiss_valid p hp; omega⟩ ⟨p.1, by have := hmiss_valid p hp; omega⟩) :
    ∃ v : Fin 7, v ≠ 0 ∧ D.IsSeymourVertex v := by
  let D' := permGraph7 σ D
  let e : D.Iso D' := permGraph7Iso σ D
  have ho0' : finsetMask (D'.outNbr 0) = o0 := by
    have hout : D'.outNbr 0 = (D.outNbr 0).image σ := by
      have hm := e.map_outNbr 0
      rw [show e.toEquiv 0 = 0 from hσ0] at hm
      rw [hm, Finset.map_eq_image]; rfl
    rw [hout, ho0]
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 7
    · have h := testBit_finsetMask (Finset.univ.filter (fun x : Fin 7 => o0.testBit x.val)) ⟨k, hk⟩
      simpa using h
    · have h1 : finsetMask (Finset.univ.filter (fun x : Fin 7 => o0.testBit x.val)) < 2 ^ k :=
        lt_of_lt_of_le (finsetMask_lt_two_pow _) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : o0 < 2 ^ k :=
        lt_of_lt_of_le ho0_lt (by
          calc (128 : ℕ) = 2 ^ 7 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have hge3' : ∀ v : Fin 7, 1 ≤ v.val → 3 ≤ D'.outDeg v := by
    intro v hv1
    have hne0 : σ.symm v ≠ 0 := fun h => by
      have : v = 0 := by rw [← σ.apply_symm_apply v, h, hσ0]
      omega
    have hm := e.map_outNbr (σ.symm v)
    have hcard := congr_arg Finset.card hm
    rw [Finset.card_map] at hcard
    change D'.outDeg (σ (σ.symm v)) = D.outDeg (σ.symm v) at hcard
    rw [σ.apply_symm_apply] at hcard
    rw [hcard]
    exact hge3 (σ.symm v) (by omega)
  obtain ⟨v', hv'ne, hv'sey⟩ :=
    runCase7_sound missing o0 hmiss_nodup hmiss_valid hmiss_len hrun D' ho0' hge3' hmiss_D hmiss_exact
  refine ⟨σ.symm v', ?_, ?_⟩
  · intro h; apply hv'ne; rw [← σ.apply_symm_apply v', h, hσ0]
  · unfold IsSeymourVertex outDeg secondOutDeg at hv'sey ⊢
    have h1 := congr_arg Finset.card (e.map_outNbr (σ.symm v'))
    have h2 := congr_arg Finset.card (e.map_secondOutNbr (σ.symm v'))
    rw [Finset.card_map] at h1 h2
    have hEq : e.toEquiv (σ.symm v') = v' := σ.apply_symm_apply v'
    rw [hEq] at h1 h2
    omega

private def normPair7 (x y : Fin 7) : ℕ × ℕ :=
  if x.val < y.val then (x.val, y.val) else (y.val, x.val)

private theorem normPair7_comm (x y : Fin 7) : normPair7 x y = normPair7 y x := by
  unfold normPair7
  by_cases h1 : x.val < y.val
  · have h2 : ¬ y.val < x.val := by omega
    simp [h1, h2]
  · by_cases h2 : y.val < x.val
    · simp [h1, h2]
    · have hEq : x.val = y.val := by omega
      simp [hEq]

private theorem no_unique_from_perm_M (D : OrientedGraph (Fin 7)) [DecidableRel D.adj]
    (hge3 : ∀ v : Fin 7, 1 ≤ v.val → 3 ≤ D.outDeg v)
    (σ : Equiv.Perm (Fin 7)) (hσ0 : σ 0 = 0)
    (missing : List (ℕ × ℕ)) (o0 : ℕ) (ho0_lt : o0 < 128)
    (hmiss_nodup : missing.Nodup)
    (hmiss_valid : ∀ p ∈ missing, p.1 < p.2 ∧ p.2 ≤ 6)
    (hmiss_len : missing.length + pop7 o0 ≤ 3)
    (hrun : runCase7 missing o0 = true)
    (ho0 : (D.outNbr 0).image σ = Finset.univ.filter (fun x : Fin 7 => o0.testBit x.val))
    (M : Finset (Fin 7 × Fin 7))
    (hM_def : M = Finset.univ.filter (fun q => q.1 < q.2 ∧ ¬ D.adj q.1 q.2 ∧ ¬ D.adj q.2 q.1))
    (hM_to : ∀ q ∈ M, normPair7 (σ q.1) (σ q.2) ∈ missing)
    (hM_from : ∀ p ∈ missing, ∃ q ∈ M, normPair7 (σ q.1) (σ q.2) = p) :
    ∃ v : Fin 7, v ≠ 0 ∧ D.IsSeymourVertex v := by
  apply no_unique_from_perm D hge3 σ hσ0 missing o0 ho0_lt hmiss_nodup hmiss_valid hmiss_len hrun ho0
  · intro u v huv h1 h2
    let x := σ.symm u
    let y := σ.symm v
    have hxy_ne : x ≠ y := fun h => by
      have : u = v := by
        calc u = σ x := (σ.apply_symm_apply u).symm
          _ = σ y := by rw [h]
          _ = v := σ.apply_symm_apply v
      exact ne_of_lt huv this
    have h1' : ¬ D.adj x y := h1
    have h2' : ¬ D.adj y x := h2
    rcases lt_or_gt_of_ne hxy_ne with hlt | hgt
    · have hmem : (x, y) ∈ M := by rw [hM_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h1', h2'⟩
      have hm := hM_to (x, y) hmem
      simpa [normPair7, x, y, show u.val < v.val from huv] using hm
    · have hmem : (y, x) ∈ M := by rw [hM_def]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, h2', h1'⟩
      have hm := hM_to (y, x) hmem
      have hnot : ¬ v.val < u.val := by omega
      simpa [normPair7, x, y, hnot] using hm
  · intro p hp
    obtain ⟨q, hq, hnorm⟩ := hM_from p hp
    rw [hM_def] at hq
    have hq' := (Finset.mem_filter.mp hq).2
    unfold normPair7 at hnorm
    split_ifs at hnorm with hlt
    · have hp1 : (⟨p.1, by have := hmiss_valid p hp; omega⟩ : Fin 7) = σ q.1 := Fin.ext (congr_arg Prod.fst hnorm).symm
      have hp2 : (⟨p.2, by have := hmiss_valid p hp; omega⟩ : Fin 7) = σ q.2 := Fin.ext (congr_arg Prod.snd hnorm).symm
      rw [hp1, hp2]
      exact ⟨by simpa [permGraph7] using hq'.2.1, by simpa [permGraph7] using hq'.2.2⟩
    · have hp1 : (⟨p.1, by have := hmiss_valid p hp; omega⟩ : Fin 7) = σ q.2 := Fin.ext (congr_arg Prod.fst hnorm).symm
      have hp2 : (⟨p.2, by have := hmiss_valid p hp; omega⟩ : Fin 7) = σ q.1 := Fin.ext (congr_arg Prod.snd hnorm).symm
      rw [hp1, hp2]
      exact ⟨by simpa [permGraph7] using hq'.2.2, by simpa [permGraph7] using hq'.2.1⟩

/-- **Canonical 20-Case Dispatch Lemma on `Fin 7`:**
Any `D` on `Fin 7` with `1 ≤ d^+(0)`, `∀ v ≠ 0, 3 ≤ d^+(v)`, has a Seymour vertex `v ≠ 0`. -/
theorem exists_nonzero_seymour_fin7 (D : OrientedGraph (Fin 7)) [DecidableRel D.adj]
    (hd0 : 1 ≤ D.outDeg 0) (hge3 : ∀ v : Fin 7, 1 ≤ v.val → 3 ≤ D.outDeg v) :
    ∃ v : Fin 7, v ≠ 0 ∧ D.IsSeymourVertex v := by
  let M : Finset (Fin 7 × Fin 7) :=
    Finset.univ.filter (fun q => q.1 < q.2 ∧ ¬ D.adj q.1 q.2 ∧ ¬ D.adj q.2 q.1)
  have hM_le2 : M.card + D.outDeg 0 ≤ 3 := by
    have hcard : ∀ x : Fin 7, D.outDeg x = ∑ y : Fin 7, if D.adj x y then 1 else 0 := by
      intro x; rw [outDeg, outNbr, Finset.card_filter]
    have htwo : 2 * ∑ x : Fin 7, D.outDeg x =
        ∑ x : Fin 7, ∑ y : Fin 7, ((if D.adj x y then 1 else 0) + (if D.adj y x then 1 else 0)) := by
      simp_rw [hcard, two_mul]
      conv_lhs => rhs; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_add_distrib]
    have hsum_all : ∑ x : Fin 7, ∑ y : Fin 7,
          ((if D.adj x y then 1 else 0) + (if D.adj y x then 1 else 0)) +
          ∑ x : Fin 7, ∑ y : Fin 7, (if x ≠ y ∧ ¬ D.adj x y ∧ ¬ D.adj y x then 1 else 0) = 42 := by
      rw [← Finset.sum_add_distrib]
      have hrow : ∀ x : Fin 7,
          (∑ y : Fin 7, ((if D.adj x y then 1 else 0) + (if D.adj y x then 1 else 0))) +
          (∑ y : Fin 7, (if x ≠ y ∧ ¬ D.adj x y ∧ ¬ D.adj y x then 1 else 0)) = 6 := by
        intro x
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ y : Fin 7,
            ((if D.adj x y then 1 else 0) + (if D.adj y x then 1 else 0)) +
            (if x ≠ y ∧ ¬ D.adj x y ∧ ¬ D.adj y x then 1 else 0) = if x ≠ y then 1 else 0 := by
          intro y
          by_cases hxy : x = y
          · subst hxy; simp [D.loopless x]
          · by_cases h1 : D.adj x y
            · simp [hxy, h1, D.asymm h1]
            · by_cases h2 : D.adj y x <;> simp [hxy, h1, h2]
        simp_rw [hterm, ← Finset.card_filter]
        have : Finset.univ.filter (fun y : Fin 7 => x ≠ y) = Finset.univ.erase x := by
          ext y; simp [ne_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hmiss_sum : ∑ x : Fin 7, ∑ y : Fin 7, (if x ≠ y ∧ ¬ D.adj x y ∧ ¬ D.adj y x then 1 else 0) =
        2 * M.card := by
      have hsplit : ∀ x y : Fin 7,
          (if x ≠ y ∧ ¬ D.adj x y ∧ ¬ D.adj y x then (1 : ℕ) else 0) =
          (if x < y ∧ ¬ D.adj x y ∧ ¬ D.adj y x then 1 else 0) +
          (if y < x ∧ ¬ D.adj y x ∧ ¬ D.adj x y then 1 else 0) := by
        intro x y
        by_cases hlt : x < y
        · have hne : x ≠ y := ne_of_lt hlt
          have hgt : ¬ y < x := not_lt_of_gt hlt
          by_cases h1 : D.adj x y <;> by_cases h2 : D.adj y x <;> simp [hlt, hne, hgt, h1, h2]
        · by_cases hgt : y < x
          · have hne : x ≠ y := ne_of_gt hgt
            by_cases h1 : D.adj x y <;> by_cases h2 : D.adj y x <;> simp [hlt, hne, hgt, h1, h2]
          · have hEq : x = y := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            subst hEq; simp
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hswap : ∑ x : Fin 7, ∑ y : Fin 7, (if y < x ∧ ¬ D.adj y x ∧ ¬ D.adj x y then 1 else 0) =
          ∑ x : Fin 7, ∑ y : Fin 7, (if x < y ∧ ¬ D.adj x y ∧ ¬ D.adj y x then 1 else 0) :=
        Finset.sum_comm
      rw [hswap, ← two_mul]
      apply congrArg (2 * ·)
      rw [← Finset.sum_product']; simp only [M, Finset.card_filter]; rfl
    have hsum_ge : 18 + D.outDeg 0 ≤ ∑ x : Fin 7, D.outDeg x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 7))]
      have h18 : (18 : ℕ) ≤ ∑ x ∈ Finset.univ.erase (0 : Fin 7), D.outDeg x := by
        calc (18 : ℕ) = ∑ _x ∈ Finset.univ.erase (0 : Fin 7), 3 := by decide
          _ ≤ ∑ x ∈ Finset.univ.erase (0 : Fin 7), D.outDeg x :=
            Finset.sum_le_sum fun x hx => hge3 x (by have := (Finset.mem_erase.mp hx).1; omega)
      omega
    omega
  have h0_not_out : (0 : Fin 7) ∉ D.outNbr 0 := D.not_mem_outNbr_self 0
  -- Convenience helper to read off σ values from a 1..5 element list
  have perm1 : ∀ (a : Fin 7), a ≠ 0 → ∃ σ : Equiv.Perm (Fin 7), σ 0 = 0 ∧ σ a = 1 := by
    intro a ha
    obtain ⟨σ, h0, hl⟩ := exists_perm_fix0_of_list [a] (by simp [ha.symm]) (by simp)
    exact ⟨σ, h0, Fin.ext (hl 0 (by simp))⟩
  have perm2 : ∀ (a b : Fin 7), a ≠ 0 → b ≠ 0 → a ≠ b →
      ∃ σ : Equiv.Perm (Fin 7), σ 0 = 0 ∧ σ a = 1 ∧ σ b = 2 := by
    intro a b ha hb hab
    obtain ⟨σ, h0, hl⟩ := exists_perm_fix0_of_list [a, b] (by simp [ha.symm, hb.symm]) (by simp [hab])
    exact ⟨σ, h0, Fin.ext (hl 0 (by simp)), Fin.ext (hl 1 (by simp))⟩
  have perm3 : ∀ (a b c : Fin 7), a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
      ∃ σ : Equiv.Perm (Fin 7), σ 0 = 0 ∧ σ a = 1 ∧ σ b = 2 ∧ σ c = 3 := by
    intro a b c ha hb hc hab hac hbc
    obtain ⟨σ, h0, hl⟩ := exists_perm_fix0_of_list [a, b, c]
      (by simp [ha.symm, hb.symm, hc.symm]) (by simp [hab, hac, hbc])
    exact ⟨σ, h0, Fin.ext (hl 0 (by simp)), Fin.ext (hl 1 (by simp)), Fin.ext (hl 2 (by simp))⟩
  have perm4 : ∀ (a b c d : Fin 7), a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ σ : Equiv.Perm (Fin 7), σ 0 = 0 ∧ σ a = 1 ∧ σ b = 2 ∧ σ c = 3 ∧ σ d = 4 := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd
    obtain ⟨σ, h0, hl⟩ := exists_perm_fix0_of_list [a, b, c, d]
      (by simp [ha.symm, hb.symm, hc.symm, hd.symm]) (by simp [hab, hac, had, hbc, hbd, hcd])
    exact ⟨σ, h0, Fin.ext (hl 0 (by simp)), Fin.ext (hl 1 (by simp)),
      Fin.ext (hl 2 (by simp)), Fin.ext (hl 3 (by simp))⟩
  have perm5 : ∀ (a b c d e : Fin 7), a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 →
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      ∃ σ : Equiv.Perm (Fin 7), σ 0 = 0 ∧ σ a = 1 ∧ σ b = 2 ∧ σ c = 3 ∧ σ d = 4 ∧ σ e = 5 := by
    intro a b c d e ha hb hc hd he hab hac had hae hbc hbd hbe hcd hce hde
    obtain ⟨σ, h0, hl⟩ := exists_perm_fix0_of_list [a, b, c, d, e]
      (by simp [ha.symm, hb.symm, hc.symm, hd.symm, he.symm])
      (by simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde])
    exact ⟨σ, h0, Fin.ext (hl 0 (by simp)), Fin.ext (hl 1 (by simp)),
      Fin.ext (hl 2 (by simp)), Fin.ext (hl 3 (by simp)), Fin.ext (hl 4 (by simp))⟩
  -- Split on M.card ∈ {0, 1, 2}
  have hM_cases : M.card = 0 ∨ M.card = 1 ∨ M.card = 2 := by omega
  rcases hM_cases with hM0 | hM1 | hM2
  · -- Case |M| = 0: D is a tournament, d+(0) ∈ {1, 2, 3}
    have hMe : M = ∅ := Finset.card_eq_zero.mp hM0
    have hd0_cases : (D.outNbr 0).card = 1 ∨ (D.outNbr 0).card = 2 ∨ (D.outNbr 0).card = 3 := by
      unfold outDeg at hd0 hM_le2; omega
    rcases hd0_cases with hc1 | hc2 | hc3
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
      have ha0 : a ≠ 0 := fun h => h0_not_out (by rw [ha, h]; simp)
      obtain ⟨σ, hσ0, hσa⟩ := perm1 a ha0
      exact no_unique_from_perm_M D hge3 σ hσ0 [] 2 (by decide) (by decide) (by decide) (by decide)
        case7_none_1 (by rw [ha]; simp [hσa]; decide) M rfl (by simp [hMe]) (by simp)
    · obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hc2
      have ha0 : a ≠ 0 := fun h => h0_not_out (by rw [hS, h]; simp)
      have hb0 : b ≠ 0 := fun h => h0_not_out (by rw [hS, h]; simp)
      obtain ⟨σ, hσ0, hσa, hσb⟩ := perm2 a b ha0 hb0 hab
      exact no_unique_from_perm_M D hge3 σ hσ0 [] 6 (by decide) (by decide) (by decide) (by decide)
        case7_none_2 (by rw [hS]; simp [hσa, hσb]; decide) M rfl (by simp [hMe]) (by simp)
    · obtain ⟨a, b, c, hab, hac, hbc, hS⟩ := Finset.card_eq_three.mp hc3
      have ha0 : a ≠ 0 := fun h => h0_not_out (by rw [hS, h]; simp)
      have hb0 : b ≠ 0 := fun h => h0_not_out (by rw [hS, h]; simp)
      have hc0 : c ≠ 0 := fun h => h0_not_out (by rw [hS, h]; simp)
      obtain ⟨σ, hσ0, hσa, hσb, hσc⟩ := perm3 a b c ha0 hb0 hc0 hab hac hbc
      exact no_unique_from_perm_M D hge3 σ hσ0 [] 14 (by decide) (by decide) (by decide) (by decide)
        case7_none_3 (by rw [hS]; simp [hσa, hσb, hσc]; decide) M rfl (by simp [hMe]) (by simp)
  · -- Case |M| = 1: M = {(a, b)}, d+(0) ∈ {1, 2}
    obtain ⟨⟨a, b⟩, hMe⟩ := Finset.card_eq_one.mp hM1
    have hab_mem : (a, b) ∈ M := by rw [hMe]; simp
    have hab_prop := (Finset.mem_filter.mp hab_mem).2
    have hab_lt : a < b := hab_prop.1
    have hab_ne : a ≠ b := ne_of_lt hab_lt
    have hb0 : b ≠ 0 := by intro h; subst h; exact Nat.not_lt_zero _ hab_lt
    have hd0_cases : (D.outNbr 0).card = 1 ∨ (D.outNbr 0).card = 2 := by
      unfold outDeg at hd0 hM_le2; omega
    by_cases ha0 : a = 0
    · -- Missing pair is (0, b)
      have hb_not_out : b ∉ D.outNbr 0 := by
        rw [mem_outNbr]; simpa [ha0] using hab_prop.2.1
      rcases hd0_cases with hc1 | hc2
      · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
        have hw0 : w ≠ 0 := fun h => h0_not_out (by rw [hw, h]; simp)
        have hbw : b ≠ w := fun h => hb_not_out (by rw [hw, h]; simp)
        obtain ⟨σ, hσ0, hσb, hσw⟩ := perm2 b w hb0 hw0 hbw
        exact no_unique_from_perm_M D hge3 σ hσ0 [(0, 1)] 4 (by decide) (by decide) (by decide) (by decide)
          case7_01_1 (by rw [hw]; simp [hσw]; decide) M rfl
          (by intro q hq; rw [hMe, Finset.mem_singleton] at hq; subst hq; simp [ha0, hσ0, hσb, normPair7])
          (by intro p hp; simp only [List.mem_singleton] at hp; subst hp
              exact ⟨(a, b), hab_mem, by simp [ha0, hσ0, hσb, normPair7]⟩)
      · obtain ⟨w1, w2, hw12, hS⟩ := Finset.card_eq_two.mp hc2
        have hw10 : w1 ≠ 0 := fun h => h0_not_out (by rw [hS, h]; simp)
        have hw20 : w2 ≠ 0 := fun h => h0_not_out (by rw [hS, h]; simp)
        have hbw1 : b ≠ w1 := fun h => hb_not_out (by rw [hS, h]; simp)
        have hbw2 : b ≠ w2 := fun h => hb_not_out (by rw [hS, h]; simp)
        obtain ⟨σ, hσ0, hσb, hσw1, hσw2⟩ := perm3 b w1 w2 hb0 hw10 hw20 hbw1 hbw2 hw12
        exact no_unique_from_perm_M D hge3 σ hσ0 [(0, 1)] 12 (by decide) (by decide) (by decide) (by decide)
          case7_01_2 (by rw [hS]; simp [hσw1, hσw2]; decide) M rfl
          (by intro q hq; rw [hMe, Finset.mem_singleton] at hq; subst hq; simp [ha0, hσ0, hσb, normPair7])
          (by intro p hp; simp only [List.mem_singleton] at hp; subst hp
              exact ⟨(a, b), hab_mem, by simp [ha0, hσ0, hσb, normPair7]⟩)
    · -- Missing pair is (a, b) with a ≠ 0, b ≠ 0
      -- Helper for [(1, 2)] given σ mapping {a, b} = {1, 2}
      have close12 : ∀ (σ : Equiv.Perm (Fin 7)) (o0 : ℕ),
          σ 0 = 0 → o0 < 128 → 1 + pop7 o0 ≤ 3 → runCase7 [(1, 2)] o0 = true →
          ((σ a = 1 ∧ σ b = 2) ∨ (σ a = 2 ∧ σ b = 1)) →
          (D.outNbr 0).image σ = Finset.univ.filter (fun x : Fin 7 => o0.testBit x.val) →
          ∃ v : Fin 7, v ≠ 0 ∧ D.IsSeymourVertex v := by
        intro σ o0 hσ0 ho0_lt hlen hrun hpair ho0
        have hnp : normPair7 (σ a) (σ b) = (1, 2) := by
          rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, normPair7]
        exact no_unique_from_perm_M D hge3 σ hσ0 [(1, 2)] o0 ho0_lt (by decide) (by decide)
          (by simpa using hlen) hrun ho0 M rfl
          (by intro q hq; rw [hMe, Finset.mem_singleton] at hq; subst hq; simp [hnp])
          (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨(a, b), hab_mem, hnp⟩)
      rcases hd0_cases with hc1 | hc2
      · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hc1
        have hw0 : w ≠ 0 := fun h => h0_not_out (by rw [hw, h]; simp)
        by_cases hwa : w = a
        · obtain ⟨σ, hσ0, hσa, hσb⟩ := perm2 a b ha0 hb0 hab_ne
          exact close12 σ 2 hσ0 (by decide) (by decide) case7_12_1 (Or.inl ⟨hσa, hσb⟩)
            (by rw [hw, hwa]; simp [hσa]; decide)
        · by_cases hwb : w = b
          · obtain ⟨σ, hσ0, hσb, hσa⟩ := perm2 b a hb0 ha0 hab_ne.symm
            exact close12 σ 2 hσ0 (by decide) (by decide) case7_12_1 (Or.inr ⟨hσa, hσb⟩)
              (by rw [hw, hwb]; simp [hσb]; decide)
          · obtain ⟨σ, hσ0, hσa, hσb, hσw⟩ := perm3 a b w ha0 hb0 hw0 hab_ne (Ne.symm hwa) (Ne.symm hwb)
            exact close12 σ 8 hσ0 (by decide) (by decide) case7_12_2 (Or.inl ⟨hσa, hσb⟩)
              (by rw [hw]; simp [hσw]; decide)
      · obtain ⟨w1, w2, hw12, hS⟩ := Finset.card_eq_two.mp hc2
        have hw10 : w1 ≠ 0 := fun h => h0_not_out (by rw [hS, h]; simp)
        have hw20 : w2 ≠ 0 := fun h => h0_not_out (by rw [hS, h]; simp)
        by_cases ha_in : a ∈ ({w1, w2} : Finset (Fin 7))
        · by_cases hb_in : b ∈ ({w1, w2} : Finset (Fin 7))
          · -- {w1, w2} = {a, b}
            have hSab : D.outNbr 0 = {a, b} := by
              rw [hS]
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
              rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
              · exact absurd rfl hab_ne
              · rfl
              · exact Finset.pair_comm _ _
              · exact absurd rfl hab_ne
            obtain ⟨σ, hσ0, hσa, hσb⟩ := perm2 a b ha0 hb0 hab_ne
            exact close12 σ 6 hσ0 (by decide) (by decide) case7_12_3 (Or.inl ⟨hσa, hσb⟩)
              (by rw [hSab]; simp [hσa, hσb]; decide)
          · -- a ∈ {w1, w2}, b ∉ {w1, w2}
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
            push Not at hb_in
            rcases ha_in with rfl | rfl
            · obtain ⟨σ, hσ0, hσa, hσb, hσu⟩ := perm3 a b w2 ha0 hb0 hw20 hab_ne hw12 hb_in.2
              exact close12 σ 10 hσ0 (by decide) (by decide) case7_12_4 (Or.inl ⟨hσa, hσb⟩)
                (by rw [hS]; simp [hσa, hσu]; decide)
            · obtain ⟨σ, hσ0, hσa, hσb, hσu⟩ := perm3 a b w1 ha0 hb0 hw10 hab_ne hw12.symm hb_in.1
              exact close12 σ 10 hσ0 (by decide) (by decide) case7_12_4 (Or.inl ⟨hσa, hσb⟩)
                (by rw [hS]; simp [hσa, hσu]; decide)
        · by_cases hb_in : b ∈ ({w1, w2} : Finset (Fin 7))
          · -- b ∈ {w1, w2}, a ∉ {w1, w2}
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
            push Not at ha_in
            rcases hb_in with rfl | rfl
            · obtain ⟨σ, hσ0, hσb, hσa, hσu⟩ := perm3 b a w2 hb0 ha0 hw20 hab_ne.symm hw12 ha_in.2
              exact close12 σ 10 hσ0 (by decide) (by decide) case7_12_4 (Or.inr ⟨hσa, hσb⟩)
                (by rw [hS]; simp [hσb, hσu]; decide)
            · obtain ⟨σ, hσ0, hσb, hσa, hσu⟩ := perm3 b a w1 hb0 ha0 hw10 hab_ne.symm hw12.symm ha_in.1
              exact close12 σ 10 hσ0 (by decide) (by decide) case7_12_4 (Or.inr ⟨hσa, hσb⟩)
                (by rw [hS]; simp [hσb, hσu]; decide)
          · -- a, b ∉ {w1, w2}
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
            push Not at ha_in hb_in
            obtain ⟨σ, hσ0, hσa, hσb, hσ1, hσ2⟩ := perm4 a b w1 w2 ha0 hb0 hw10 hw20
              hab_ne ha_in.1 ha_in.2 hb_in.1 hb_in.2 hw12
            exact close12 σ 24 hσ0 (by decide) (by decide) case7_12_5 (Or.inl ⟨hσa, hσb⟩)
              (by rw [hS]; simp [hσ1, hσ2]; decide)
  · -- Case |M| = 2: M = {e1, e2}, d+(0) = 1
    have hd0_1 : (D.outNbr 0).card = 1 := by unfold outDeg at hd0 hM_le2; omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hd0_1
    have hw0 : w ≠ 0 := fun h => h0_not_out (by rw [hw, h]; simp)
    obtain ⟨e1, e2, he12, hMe0⟩ := Finset.card_eq_two.mp hM2
    -- WLOG order e1, e2 so e1.1 ≤ e2.1
    have hex_ord : ∃ (a b c d : Fin 7), a < b ∧ c < d ∧ (a, b) ≠ (c, d) ∧ a ≤ c ∧
        M = {(a, b), (c, d)} := by
      by_cases hle : e1.1 ≤ e2.1
      · have h1 := (Finset.mem_filter.mp (by rw [hMe0]; simp : e1 ∈ M)).2.1
        have h2 := (Finset.mem_filter.mp (by rw [hMe0]; simp : e2 ∈ M)).2.1
        exact ⟨e1.1, e1.2, e2.1, e2.2, h1, h2, he12, hle, hMe0⟩
      · have h1 := (Finset.mem_filter.mp (by rw [hMe0]; simp : e1 ∈ M)).2.1
        have h2 := (Finset.mem_filter.mp (by rw [hMe0]; simp : e2 ∈ M)).2.1
        exact ⟨e2.1, e2.2, e1.1, e1.2, h2, h1, he12.symm, le_of_not_ge hle, by rw [hMe0, Finset.pair_comm]⟩
    obtain ⟨a, b, c, d, hab_lt, hcd_lt, hp_ne, hac_le, hMe⟩ := hex_ord
    have hab_mem : (a, b) ∈ M := by rw [hMe]; simp
    have hcd_mem : (c, d) ∈ M := by rw [hMe]; simp
    have hab_ne : a ≠ b := ne_of_lt hab_lt
    have hcd_ne : c ≠ d := ne_of_lt hcd_lt
    have hb0 : b ≠ 0 := by intro h; subst h; exact Nat.not_lt_zero _ hab_lt
    have hd0' : d ≠ 0 := by intro h; subst h; exact Nat.not_lt_zero _ hcd_lt
    -- Generic closer for M = {(a, b), (c, d)} and outNbr 0 = {w}
    have close2 : ∀ (σ : Equiv.Perm (Fin 7)) (m1 m2 : ℕ × ℕ) (o0 : ℕ),
        σ 0 = 0 → o0 < 128 → [m1, m2].Nodup →
        (∀ p ∈ [m1, m2], p.1 < p.2 ∧ p.2 ≤ 6) →
        2 + pop7 o0 ≤ 3 → runCase7 [m1, m2] o0 = true →
        ((normPair7 (σ a) (σ b) = m1 ∧ normPair7 (σ c) (σ d) = m2) ∨
         (normPair7 (σ a) (σ b) = m2 ∧ normPair7 (σ c) (σ d) = m1)) →
        ({σ w} : Finset (Fin 7)) = Finset.univ.filter (fun x : Fin 7 => o0.testBit x.val) →
        ∃ v : Fin 7, v ≠ 0 ∧ D.IsSeymourVertex v := by
      intro σ m1 m2 o0 hσ0 ho0_lt hnd hval hlen hrun hmap hwo
      exact no_unique_from_perm_M D hge3 σ hσ0 [m1, m2] o0 ho0_lt hnd hval (by simpa using hlen) hrun
        (by rw [hw]; simpa using hwo) M rfl
        (by intro q hq; rw [hMe, Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with rfl | rfl <;> rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨(a, b), hab_mem, h1⟩
            · exact ⟨(c, d), hcd_mem, h2⟩
            · exact ⟨(c, d), hcd_mem, h2⟩
            · exact ⟨(a, b), hab_mem, h1⟩)
    -- Helper for two sharing-vertex nonzero edges (x, y) and (x, z)
    have close_star : ∀ (x y z : Fin 7), x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
        (∀ σ : Equiv.Perm (Fin 7),
          (normPair7 (σ a) (σ b) = normPair7 (σ x) (σ y) ∧ normPair7 (σ c) (σ d) = normPair7 (σ x) (σ z)) ∨
          (normPair7 (σ a) (σ b) = normPair7 (σ x) (σ z) ∧ normPair7 (σ c) (σ d) = normPair7 (σ x) (σ y))) →
        ∃ v : Fin 7, v ≠ 0 ∧ D.IsSeymourVertex v := by
      intro x y z hx hy hz hxy hxz hyz hstar
      by_cases hwx : w = x
      · obtain ⟨σ, hσ0, hσx, hσy, hσz⟩ := perm3 x y z hx hy hz hxy hxz hyz
        have hm := hstar σ
        have h12 : normPair7 (σ x) (σ y) = (1, 2) := by simp [hσx, hσy, normPair7]
        have h13 : normPair7 (σ x) (σ z) = (1, 3) := by simp [hσx, hσz, normPair7]
        rw [h12, h13] at hm
        exact close2 σ (1, 2) (1, 3) 2 hσ0 (by decide) (by decide) (by decide) (by decide)
          case7_1213_1 hm (by rw [hwx, hσx]; decide)
      · by_cases hwy : w = y
        · obtain ⟨σ, hσ0, hσx, hσy, hσz⟩ := perm3 x y z hx hy hz hxy hxz hyz
          have hm := hstar σ
          have h12 : normPair7 (σ x) (σ y) = (1, 2) := by simp [hσx, hσy, normPair7]
          have h13 : normPair7 (σ x) (σ z) = (1, 3) := by simp [hσx, hσz, normPair7]
          rw [h12, h13] at hm
          exact close2 σ (1, 2) (1, 3) 4 hσ0 (by decide) (by decide) (by decide) (by decide)
            case7_1213_2 hm (by rw [hwy, hσy]; decide)
        · by_cases hwz : w = z
          · obtain ⟨σ, hσ0, hσx, hσz, hσy⟩ := perm3 x z y hx hz hy hxz hxy hyz.symm
            have hm := hstar σ
            have h12 : normPair7 (σ x) (σ z) = (1, 2) := by simp [hσx, hσz, normPair7]
            have h13 : normPair7 (σ x) (σ y) = (1, 3) := by simp [hσx, hσy, normPair7]
            rw [h12, h13] at hm
            exact close2 σ (1, 2) (1, 3) 4 hσ0 (by decide) (by decide) (by decide) (by decide)
              case7_1213_2 hm.symm (by rw [hwz, hσz]; decide)
          · obtain ⟨σ, hσ0, hσx, hσy, hσz, hσw⟩ := perm4 x y z w hx hy hz hw0 hxy hxz (Ne.symm hwx) hyz (Ne.symm hwy) (Ne.symm hwz)
            have hm := hstar σ
            have h12 : normPair7 (σ x) (σ y) = (1, 2) := by simp [hσx, hσy, normPair7]
            have h13 : normPair7 (σ x) (σ z) = (1, 3) := by simp [hσx, hσz, normPair7]
            rw [h12, h13] at hm
            exact close2 σ (1, 2) (1, 3) 16 hσ0 (by decide) (by decide) (by decide) (by decide)
              case7_1213_3 hm (by rw [hσw]; decide)
    by_cases ha0 : a = 0
    · have hb_ne_w : b ≠ w := by
        intro h; have hna := (Finset.mem_filter.mp hab_mem).2.2.1
        have hw_mem : w ∈ D.outNbr 0 := by rw [hw]; simp
        rw [mem_outNbr] at hw_mem
        exact hna (by simpa [ha0, h] using hw_mem)
      by_cases hc0 : c = 0
      · -- Both touch 0: (0, b) and (0, d)
        have hbd : b ≠ d := fun h => hp_ne (by simp [ha0, hc0, h])
        have hd_ne_w : d ≠ w := by
          intro h; have hna := (Finset.mem_filter.mp hcd_mem).2.2.1
          have hw_mem : w ∈ D.outNbr 0 := by rw [hw]; simp
          rw [mem_outNbr] at hw_mem
          exact hna (by simpa [hc0, h] using hw_mem)
        obtain ⟨σ, hσ0, hσb, hσd, hσw⟩ := perm3 b d w hb0 hd0' hw0 hbd hb_ne_w hd_ne_w
        exact close2 σ (0, 1) (0, 2) 8 hσ0 (by decide) (by decide) (by decide) (by decide)
          case7_0102 (Or.inl ⟨by simp [ha0, hσ0, hσb, normPair7], by simp [hc0, hσ0, hσd, normPair7]⟩)
          (by rw [hσw]; decide)
      · -- (0, b) and (c, d) with c ≠ 0, d ≠ 0
        by_cases hbc : b = c
        · by_cases hwd : w = d
          · obtain ⟨σ, hσ0, hσb, hσd⟩ := perm2 b d hb0 hd0' (hbc ▸ hcd_ne)
            exact close2 σ (0, 1) (1, 2) 4 hσ0 (by decide) (by decide) (by decide) (by decide)
              case7_0112_1 (Or.inl ⟨by simp [ha0, hσ0, hσb, normPair7], by simp [← hbc, hσb, hσd, normPair7]⟩)
              (by rw [hwd, hσd]; decide)
          · obtain ⟨σ, hσ0, hσb, hσd, hσw⟩ := perm3 b d w hb0 hd0' hw0 (hbc ▸ hcd_ne) hb_ne_w (Ne.symm hwd)
            exact close2 σ (0, 1) (1, 2) 8 hσ0 (by decide) (by decide) (by decide) (by decide)
              case7_0112_2 (Or.inl ⟨by simp [ha0, hσ0, hσb, normPair7], by simp [← hbc, hσb, hσd, normPair7]⟩)
              (by rw [hσw]; decide)
        · by_cases hbd : b = d
          · by_cases hwc : w = c
            · obtain ⟨σ, hσ0, hσb, hσc⟩ := perm2 b c hb0 hc0 hbc
              exact close2 σ (0, 1) (1, 2) 4 hσ0 (by decide) (by decide) (by decide) (by decide)
                case7_0112_1 (Or.inl ⟨by simp [ha0, hσ0, hσb, normPair7], by simp [← hbd, hσb, hσc, normPair7]⟩)
                (by rw [hwc, hσc]; decide)
            · obtain ⟨σ, hσ0, hσb, hσc, hσw⟩ := perm3 b c w hb0 hc0 hw0 hbc hb_ne_w (Ne.symm hwc)
              exact close2 σ (0, 1) (1, 2) 8 hσ0 (by decide) (by decide) (by decide) (by decide)
                case7_0112_2 (Or.inl ⟨by simp [ha0, hσ0, hσb, normPair7], by simp [← hbd, hσb, hσc, normPair7]⟩)
                (by rw [hσw]; decide)
          · -- (0, b) and (c, d) disjoint!
            by_cases hwc : w = c
            · obtain ⟨σ, hσ0, hσb, hσc, hσd⟩ := perm3 b c d hb0 hc0 hd0' hbc hbd hcd_ne
              exact close2 σ (0, 1) (2, 3) 4 hσ0 (by decide) (by decide) (by decide) (by decide)
                case7_0123_1 (Or.inl ⟨by simp [ha0, hσ0, hσb, normPair7], by simp [hσc, hσd, normPair7]⟩)
                (by rw [hwc, hσc]; decide)
            · by_cases hwd : w = d
              · obtain ⟨σ, hσ0, hσb, hσd, hσc⟩ := perm3 b d c hb0 hd0' hc0 hbd hbc hcd_ne.symm
                exact close2 σ (0, 1) (2, 3) 4 hσ0 (by decide) (by decide) (by decide) (by decide)
                  case7_0123_1 (Or.inl ⟨by simp [ha0, hσ0, hσb, normPair7], by simp [hσc, hσd, normPair7]⟩)
                  (by rw [hwd, hσd]; decide)
              · obtain ⟨σ, hσ0, hσb, hσc, hσd, hσw⟩ := perm4 b c d w hb0 hc0 hd0' hw0 hbc hbd hb_ne_w hcd_ne (Ne.symm hwc) (Ne.symm hwd)
                exact close2 σ (0, 1) (2, 3) 16 hσ0 (by decide) (by decide) (by decide) (by decide)
                  case7_0123_2 (Or.inl ⟨by simp [ha0, hσ0, hσb, normPair7], by simp [hσc, hσd, normPair7]⟩)
                  (by rw [hσw]; decide)
    · -- Neither touches 0 (since a ≠ 0 and a ≤ c implies c ≠ 0)
      have hc0 : c ≠ 0 := by intro h; subst h; exact ha0 (le_antisymm hac_le (Fin.zero_le a))
      by_cases hac : a = c
      · have hbd : b ≠ d := fun h => hp_ne (by simp [hac, h])
        exact close_star a b d ha0 hb0 hd0' hab_ne (hac ▸ hcd_ne) hbd (fun σ => Or.inl ⟨rfl, by simp [hac]⟩)
      · by_cases had : a = d
        · have hbc : b ≠ c := by omega
          exact close_star a b c ha0 hb0 hc0 hab_ne hac hbc
            (fun σ => Or.inl ⟨rfl, by rw [← had, normPair7_comm]⟩)
        · by_cases hbc : b = c
          · have had' : a ≠ d := had
            exact close_star b a d hb0 ha0 hd0' hab_ne.symm (hbc ▸ hcd_ne) had'
              (fun σ => Or.inl ⟨normPair7_comm _ _, by rw [hbc]⟩)
          · by_cases hbd : b = d
            · exact close_star b a c hb0 ha0 hc0 hab_ne.symm hbc hac
                (fun σ => Or.inl ⟨normPair7_comm _ _, by rw [← hbd, normPair7_comm]⟩)
            · -- Disjoint nonzero pairs (a, b) and (c, d)!
              by_cases hwa : w = a
              · obtain ⟨σ, hσ0, hσa, hσb, hσc, hσd⟩ := perm4 a b c d ha0 hb0 hc0 hd0' hab_ne hac had hbc hbd hcd_ne
                exact close2 σ (1, 2) (3, 4) 2 hσ0 (by decide) (by decide) (by decide) (by decide)
                  case7_1234_1 (Or.inl ⟨by simp [hσa, hσb, normPair7], by simp [hσc, hσd, normPair7]⟩)
                  (by rw [hwa, hσa]; decide)
              · by_cases hwb : w = b
                · obtain ⟨σ, hσ0, hσb, hσa, hσc, hσd⟩ := perm4 b a c d hb0 ha0 hc0 hd0' hab_ne.symm hbc hbd hac had hcd_ne
                  exact close2 σ (1, 2) (3, 4) 2 hσ0 (by decide) (by decide) (by decide) (by decide)
                    case7_1234_1 (Or.inl ⟨by simp [hσa, hσb, normPair7], by simp [hσc, hσd, normPair7]⟩)
                    (by rw [hwb, hσb]; decide)
                · by_cases hwc : w = c
                  · obtain ⟨σ, hσ0, hσc, hσd, hσa, hσb⟩ := perm4 c d a b hc0 hd0' ha0 hb0 hcd_ne (Ne.symm hac) (Ne.symm hbc) (Ne.symm had) (Ne.symm hbd) hab_ne
                    exact close2 σ (1, 2) (3, 4) 2 hσ0 (by decide) (by decide) (by decide) (by decide)
                      case7_1234_1 (Or.inr ⟨by simp [hσa, hσb, normPair7], by simp [hσc, hσd, normPair7]⟩)
                      (by rw [hwc, hσc]; decide)
                  · by_cases hwd : w = d
                    · obtain ⟨σ, hσ0, hσd, hσc, hσa, hσb⟩ := perm4 d c a b hd0' hc0 ha0 hb0 hcd_ne.symm (Ne.symm had) (Ne.symm hbd) (Ne.symm hac) (Ne.symm hbc) hab_ne
                      exact close2 σ (1, 2) (3, 4) 2 hσ0 (by decide) (by decide) (by decide) (by decide)
                        case7_1234_1 (Or.inr ⟨by simp [hσa, hσb, normPair7], by simp [hσc, hσd, normPair7]⟩)
                        (by rw [hwd, hσd]; decide)
                    · obtain ⟨σ, hσ0, hσa, hσb, hσc, hσd, hσw⟩ := perm5 a b c d w ha0 hb0 hc0 hd0' hw0
                        hab_ne hac had (Ne.symm hwa) hbc hbd (Ne.symm hwb) hcd_ne (Ne.symm hwc) (Ne.symm hwd)
                      exact close2 σ (1, 2) (3, 4) 32 hσ0 (by decide) (by decide) (by decide) (by decide)
                        case7_1234_2 (Or.inl ⟨by simp [hσa, hσb, normPair7], by simp [hσc, hσd, normPair7]⟩)
                        (by rw [hσw]; decide)

/-- **Theorem `thm:seven` (Two Seymour Vertices through Order Seven):**
Every nonempty sink-free oriented graph on at most $7$ vertices has at least two distinct
Seymour vertices. -/
theorem two_seymour_vertices_card_le_seven {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj]
    (hne : Nonempty V) (hle : Fintype.card V ≤ 7)
    (hsink : ∀ v : V, 0 < D.outDeg v) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ D.IsSeymourVertex v₁ ∧ D.IsSeymourVertex v₂ := by
  by_cases hle6 : Fintype.card V ≤ 6
  · exact two_seymour_vertices_card_le_six D hne hle6 hsink
  · have hcard7 : Fintype.card V = 7 := by omega
    obtain ⟨v₀, hv₀⟩ := exists_seymourVertex_of_sinkFree_card_le_seven D hne hle hsink
    by_contra hno2
    push Not at hno2
    have huniq : ∀ v : V, D.IsSeymourVertex v → v = v₀ := fun v hv => by
      by_contra hne'; exact hno2 v v₀ hne' hv hv₀
    have hge3 := (forcing_outDeg_ge_three_of_unique_seymour D hsink huniq).1
    -- Transport D to Fin 7 with v₀ mapped to 0
    let e0 : V ≃ Fin 7 := Fintype.equivFinOfCardEq hcard7
    let sw : Equiv.Perm (Fin 7) := Equiv.swap (e0 v₀) 0
    let e : V ≃ Fin 7 := e0.trans sw
    have hev0 : e v₀ = 0 := by simp [e, sw]
    let D7 : OrientedGraph (Fin 7) :=
      { adj := fun x y => D.adj (e.symm x) (e.symm y)
        loopless := fun x => D.loopless (e.symm x)
        asymm := fun h1 h2 => D.asymm h1 h2 }
    let : DecidableRel D7.adj := fun x y => inferInstanceAs (Decidable (D.adj (e.symm x) (e.symm y)))
    let iso : D.Iso D7 := { toEquiv := e, map_adj' := fun u v => by simp [D7] }
    have hdeg_eq : ∀ x : Fin 7, D7.outDeg x = D.outDeg (e.symm x) := by
      intro x
      have hm := congr_arg Finset.card (iso.map_outNbr (e.symm x))
      rw [Finset.card_map] at hm
      simpa [iso, outDeg] using hm
    have hd0 : 1 ≤ D7.outDeg 0 := by rw [hdeg_eq]; exact hsink _
    have hge3' : ∀ x : Fin 7, 1 ≤ x.val → 3 ≤ D7.outDeg x := by
      intro x hx1
      rw [hdeg_eq]
      apply hge3
      intro hEq
      have : x = 0 := by rw [← e.apply_symm_apply x, hEq, hev0]
      omega
    obtain ⟨x, hxne, hxsey⟩ := exists_nonzero_seymour_fin7 D7 hd0 hge3'
    have h1 := congr_arg Finset.card (iso.map_outNbr (e.symm x))
    have h2 := congr_arg Finset.card (iso.map_secondOutNbr (e.symm x))
    rw [Finset.card_map] at h1 h2
    have hseyV : D.IsSeymourVertex (e.symm x) := by
      unfold IsSeymourVertex outDeg secondOutDeg at hxsey ⊢
      simp [iso] at h1 h2
      omega
    have hEq0 : e.symm x = v₀ := huniq _ hseyV
    apply hxne
    rw [← e.apply_symm_apply x, hEq0, hev0]

end OrderSevenDFS

end SeymourSNC
