/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SeymourSNC.Basic
public import SeymourSNC.HuangPengBarrier

import Mathlib.Tactic

/-!
# Unconditional Pure-Kernel $m$-Free Second-Neighborhood Bounds (`thm:mfree`)

Proves Theorem `thm:mfree` completely unconditionally in pure-kernel Lean 4 (zero external
hypotheses, zero `sorry`, zero `native_decide`, standard 3 axioms only):

- **Section 1 (Walks, Acyclicity, Missing Pairs, & Hamburger–Haxell–Kostochka Lemma 1.5):**
  `feedback_arc_set_min_outDeg_sq_le` — if deleting `F` arcs makes `D` acyclic, some vertex
  satisfies `d^+(v)^2 ≤ 2 |F|` (in fact `d^+(v) * (d^+(v) + 1) ≤ 2 |F|`).
- **Section 2 (Chudnovsky–Seymour–Sullivan Theorem 1.1 & Liang–Xu Theorem 1.4 / Lemma 1.7):**
  `exists_feedback_arc_set_mfree` — every finite $m$-free oriented graph ($m \ge 3$) admits a
  feedback arc set `F` with `(m - 2) * |F| ≤ missingPairs(D)`;
  `exists_vertex_outDeg_sq_le_mfree` — every nonempty finite $m$-free oriented graph ($m \ge 3$)
  has a vertex `v` with `(m - 2) * d^+(v)^2 ≤ 2 * missingPairs(D)`.
- **Section 3 (Huang–Peng Lemmas 2.1, 2.2 with $m$-Free Penalty, & 2.3 Reduction):**
  `thirdOutDeg_le_of_arc_minimal`, `exists_mfree_lemma22_vec`, and
  `mfree_reduction_to_hpReducedVec`.
- **Section 4 (Sylvester $3 \times 3$ Exact Rational Certificates & $\Delta w = 0$ Failure):**
  `sylvester3_nonpos`, `sylvester_m3_nonpos`, `sylvester_m4_nonpos`, `sylvester_m5_nonpos`,
  `sylvester_m6_nonpos`, and `sylvester_m3_dw0_fails`.
- **Section 5 (Theorem `thm:mfree` & Remark `rem:mfreegraph`):**
  Unconditional bounds `mfree3_seymour_bound` ($7203/10000$), `mfree4_seymour_bound`
  ($361/500$), `mfree5_seymour_bound` ($1807/2500$), `mfree6_seymour_bound` ($3617/5000$),
  plus the $\gamma_3^*, \gamma_4^*, \gamma_5^*$ bounds of Remark `rem:mfreegraph`.
-/

@[expose] public section

namespace SeymourSNC

open Finset OrientedGraph

/-! ## Section 1: Directed Walks, Acyclicity, Missing Pairs, & HHK Lemma 1.5 -/

section WalksAndHHK

variable {V : Type*}

/-- Existence of a directed walk of exact length `k` from `u` to `v` in `D`. -/
def OrientedGraph.HasPathLen (D : OrientedGraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : V, D.adj u w ∧ D.HasPathLen k w v

instance hasPathLenDecidable [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj] :
    ∀ (k : ℕ) (u v : V), Decidable (D.HasPathLen k u v)
  | 0, u, v => inferInstanceAs (Decidable (u = v))
  | k + 1, u, v =>
      letI : ∀ w, Decidable (D.HasPathLen k w v) := fun w => hasPathLenDecidable D k w v
      inferInstanceAs (Decidable (∃ w : V, D.adj u w ∧ D.HasPathLen k w v))

theorem OrientedGraph.hasPathLen_one_iff (D : OrientedGraph V) (u v : V) :
    D.HasPathLen 1 u v ↔ D.adj u v := by
  constructor
  · rintro ⟨w, h, rfl⟩; exact h
  · intro h; exact ⟨v, h, rfl⟩

theorem OrientedGraph.hasPathLen_trans (D : OrientedGraph V) {a b : ℕ} {u w v : V}
    (h1 : D.HasPathLen a u w) (h2 : D.HasPathLen b w v) :
    D.HasPathLen (a + b) u v := by
  induction a generalizing u with
  | zero => rw [show (0 : ℕ) + b = b by omega]; exact h1 ▸ h2
  | succ a ih =>
    rcases h1 with ⟨x, hux, hxw⟩
    rw [Nat.succ_add]
    exact ⟨x, hux, ih hxw⟩

theorem OrientedGraph.hasPathLen_append_adj (D : OrientedGraph V) {k : ℕ} {u w v : V}
    (h1 : D.HasPathLen k u w) (h2 : D.adj w v) :
    D.HasPathLen (k + 1) u v :=
  D.hasPathLen_trans h1 ((D.hasPathLen_one_iff w v).mpr h2)

private theorem OrientedGraph.hasPathLen_converse_mp (D : OrientedGraph V) :
    ∀ {k : ℕ} {u v : V}, D.converse.HasPathLen k u v → D.HasPathLen k v u
  | 0, _, _, h => h.symm
  | _ + 1, _, _, ⟨_, huw, hwv⟩ =>
      D.hasPathLen_append_adj (D.hasPathLen_converse_mp hwv) huw

theorem OrientedGraph.hasPathLen_converse_iff (D : OrientedGraph V) (k : ℕ) (u v : V) :
    D.converse.HasPathLen k u v ↔ D.HasPathLen k v u :=
  ⟨D.hasPathLen_converse_mp, fun h => D.converse.hasPathLen_converse_mp h⟩

/-- An oriented graph `D` is `m`-free if it has no closed directed walk of length `1 ≤ k ≤ m`
(equivalently, no directed cycle of length at most `m`). -/
def OrientedGraph.IsMFree (D : OrientedGraph V) (m : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ v : V, ¬ D.HasPathLen k v v

/-- An oriented graph `D` is acyclic if it has no closed directed walk of positive length. -/
def OrientedGraph.IsAcyclic (D : OrientedGraph V) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ v : V, ¬ D.HasPathLen k v v

theorem OrientedGraph.isMFree_converse (D : OrientedGraph V) {m : ℕ} (h : D.IsMFree m) :
    D.converse.IsMFree m := by
  intro k hk1 hkm v hv
  exact h k hk1 hkm v ((D.hasPathLen_converse_iff k v v).mp hv)

theorem OrientedGraph.isAcyclic_converse (D : OrientedGraph V) (h : D.IsAcyclic) :
    D.converse.IsAcyclic := by
  intro k hk1 v hv
  exact h k hk1 v ((D.hasPathLen_converse_iff k v v).mp hv)

/-- Delete a set of directed arcs `F` from `D`. -/
def OrientedGraph.deleteArcs (D : OrientedGraph V) (F : Finset (V × V)) : OrientedGraph V where
  adj u v := D.adj u v ∧ (u, v) ∉ F
  loopless u h := D.loopless u h.1
  asymm h1 h2 := D.asymm h1.1 h2.1

instance deleteArcsDecidableRel [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj]
    (F : Finset (V × V)) : DecidableRel (D.deleteArcs F).adj :=
  fun u v => inferInstanceAs (Decidable (D.adj u v ∧ (u, v) ∉ F))

/-- Induced subdigraph of `D` on a subset `S : Finset V`. -/
def OrientedGraph.induced (D : OrientedGraph V) (S : Finset V) : OrientedGraph S where
  adj u v := D.adj u.1 v.1
  loopless u := D.loopless u.1
  asymm h1 h2 := D.asymm h1 h2

instance inducedDecidableRel (D : OrientedGraph V) [DecidableRel D.adj] (S : Finset V) :
    DecidableRel (D.induced S).adj :=
  fun u v => inferInstanceAs (Decidable (D.adj u.1 v.1))

theorem OrientedGraph.hasPathLen_mono {D₁ D₂ : OrientedGraph V}
    (hsub : ∀ u v, D₁.adj u v → D₂.adj u v) {k : ℕ} {u v : V}
    (hp : D₁.HasPathLen k u v) : D₂.HasPathLen k u v := by
  induction k generalizing u with
  | zero => exact hp
  | succ k ih =>
    rcases hp with ⟨w, h1, h2⟩
    exact ⟨w, hsub u w h1, ih h2⟩

theorem OrientedGraph.isMFree_mono {D₁ D₂ : OrientedGraph V}
    (hsub : ∀ u v, D₁.adj u v → D₂.adj u v) {m : ℕ} (hm : D₂.IsMFree m) :
    D₁.IsMFree m :=
  fun k hk1 hkm v hv => hm k hk1 hkm v (OrientedGraph.hasPathLen_mono hsub hv)

theorem OrientedGraph.hasPathLen_induced_lift (D : OrientedGraph V) (S : Finset V)
    {k : ℕ} {u v : S} (hp : (D.induced S).HasPathLen k u v) :
    D.HasPathLen k u.1 v.1 := by
  induction k generalizing u with
  | zero => exact congr_arg Subtype.val hp
  | succ k ih =>
    rcases hp with ⟨w, h1, h2⟩
    exact ⟨w.1, h1, ih h2⟩

theorem OrientedGraph.isMFree_induced (D : OrientedGraph V) (S : Finset V) {m : ℕ}
    (hm : D.IsMFree m) : (D.induced S).IsMFree m :=
  fun k hk1 hkm v hv => hm k hk1 hkm v.1 (D.hasPathLen_induced_lift S hv)

theorem OrientedGraph.hasPathLen_iso_iff {W : Type*} {D₁ : OrientedGraph V} {D₂ : OrientedGraph W}
    (e : D₁.Iso D₂) (k : ℕ) (u v : V) :
    D₂.HasPathLen k (e.toEquiv u) (e.toEquiv v) ↔ D₁.HasPathLen k u v := by
  induction k generalizing u with
  | zero => exact e.toEquiv.injective.eq_iff
  | succ k ih =>
    constructor
    · rintro ⟨w', h1, h2⟩
      let w := e.toEquiv.symm w'
      have hw : e.toEquiv w = w' := e.toEquiv.apply_symm_apply w'
      rw [← hw] at h1 h2
      exact ⟨w, (e.map_adj u w).mp h1, (ih w).mp h2⟩
    · rintro ⟨w, h1, h2⟩
      exact ⟨e.toEquiv w, (e.map_adj u w).mpr h1, (ih w).mpr h2⟩

/-- Ordered distinct non-adjacent vertex pairs in `D`. -/
def OrientedGraph.orderedMissing [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj] :
    Finset (V × V) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ ¬ D.adj p.1 p.2 ∧ ¬ D.adj p.2 p.1)

/-- Number of unordered non-adjacent pairs of distinct vertices in `D`. -/
def OrientedGraph.missingPairs [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj] : ℕ :=
  D.orderedMissing.card / 2

theorem OrientedGraph.two_mul_missingPairs [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] :
    2 * D.missingPairs = D.orderedMissing.card := by
  unfold missingPairs
  -- Transport to Fin n where orderedMissing splits cleanly into (i < j) and (j < i)
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let A := D.orderedMissing.filter (fun p => e p.1 < e p.2)
  let B := D.orderedMissing.filter (fun p => e p.2 < e p.1)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have h1 := (Finset.mem_filter.mp hpA).2
    have h2 := (Finset.mem_filter.mp hpB).2
    exact lt_asymm h1 h2
  have hAB_union : A ∪ B = D.orderedMissing := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hne : e p.1 ≠ e p.2 := fun h => (Finset.mem_filter.mp hp).2.1 (e.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have hAB_card : A.card = B.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [A, B, orderedMissing, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨hp.1.1.symm, hp.1.2.2, hp.1.2.1⟩, hp.2⟩
    · intro p1 _ p2 _ hEq
      exact Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1
    · intro q hq
      simp only [B, orderedMissing, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [A, orderedMissing, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hq.1.1.symm, hq.1.2.2, hq.1.2.1⟩, hq.2⟩
  have htot : D.orderedMissing.card = 2 * A.card := by
    rw [← hAB_union, Finset.card_union_of_disjoint hAB_disj, hAB_card, two_mul]
  omega

theorem OrientedGraph.missingPairs_converse [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] :
    D.converse.missingPairs = D.missingPairs := by
  unfold missingPairs orderedMissing
  congr 2
  ext ⟨u, v⟩
  simp [and_comm]

theorem OrientedGraph.missingPairs_iso {W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {D₁ : OrientedGraph V} {D₂ : OrientedGraph W} [DecidableRel D₁.adj] [DecidableRel D₂.adj]
    (e : D₁.Iso D₂) : D₁.missingPairs = D₂.missingPairs := by
  unfold missingPairs
  congr 1
  apply Finset.card_bij (fun p _ => (e.toEquiv p.1, e.toEquiv p.2))
  · intro p hp
    simp only [orderedMissing, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨fun h => hp.1 (e.toEquiv.injective h),
           fun h => hp.2.1 ((e.map_adj p.1 p.2).mp h),
           fun h => hp.2.2 ((e.map_adj p.2 p.1).mp h)⟩
  · intro p1 _ p2 _ hEq
    exact Prod.ext (e.toEquiv.injective (Prod.mk.inj hEq).1) (e.toEquiv.injective (Prod.mk.inj hEq).2)
  · intro q hq
    simp only [orderedMissing, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(e.toEquiv.symm q.1, e.toEquiv.symm q.2), ?_, by simp⟩
    simp only [orderedMissing, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => hq.1 (by rw [← e.toEquiv.apply_symm_apply q.1, ← e.toEquiv.apply_symm_apply q.2, h]),
            fun h => hq.2.1 (by simpa using (e.map_adj _ _).mpr h),
            fun h => hq.2.2 (by simpa using (e.map_adj _ _).mpr h)⟩

/-- Arc count + missing pairs identity: `2 * (arcCount + missingPairs) = |V| * (|V| - 1)`. -/
theorem OrientedGraph.two_mul_arcCount_add_missingPairs [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] :
    2 * (D.arcCount + D.missingPairs) = Fintype.card V * (Fintype.card V - 1) := by
  rw [mul_add, D.two_mul_missingPairs]
  have harc : D.arcCount = (Finset.univ.filter (fun p : V × V => D.adj p.1 p.2)).card := by
    unfold arcCount outDeg outNbr
    simp only [Finset.card_filter]
    rw [← Finset.sum_product']
    rfl
  have harc_rev : D.arcCount = (Finset.univ.filter (fun p : V × V => D.adj p.2 p.1)).card := by
    rw [harc]
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp; simpa using hp
    · intro p1 _ p2 _ hEq; exact Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1
    · intro q hq; exact ⟨(q.2, q.1), by simpa using hq, rfl⟩
  let A := Finset.univ.filter (fun p : V × V => D.adj p.1 p.2)
  let B := Finset.univ.filter (fun p : V × V => D.adj p.2 p.1)
  let C := D.orderedMissing
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro p hpA hpB
    exact D.asymm (Finset.mem_filter.mp hpA).2 (Finset.mem_filter.mp hpB).2
  have hdisjABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]; intro p hpAB hpC
    have hC := (Finset.mem_filter.mp hpC).2
    rcases Finset.mem_union.mp hpAB with hpA | hpB
    · exact hC.2.1 (Finset.mem_filter.mp hpA).2
    · exact hC.2.2 (Finset.mem_filter.mp hpB).2
  have hunion : (A ∪ B) ∪ C = Finset.univ.filter (fun p : V × V => p.1 ≠ p.2) := by
    ext p
    simp only [A, B, C, orderedMissing, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ((h1 | h2) | ⟨hne, _, _⟩)
      · intro hEq; exact D.loopless p.1 (hEq ▸ h1)
      · intro hEq; exact D.loopless p.1 (hEq ▸ h2)
      · exact hne
    · intro hne
      by_cases h1 : D.adj p.1 p.2
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : D.adj p.2 p.1
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨hne, h1, h2⟩
  have hoff : (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2)).card =
      Fintype.card V * (Fintype.card V - 1) := by
    have hsum : (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2)).card =
        ∑ u : V, (Finset.univ.erase u).card := by
      rw [Finset.card_filter]
      change ∑ p : V × V, (if p.1 ≠ p.2 then 1 else 0) = _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro u _
      rw [← Finset.card_filter]
      congr 1; ext v; simp [ne_comm]
    rw [hsum]
    simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.sum_const, smul_eq_mul]
  calc 2 * D.arcCount + D.orderedMissing.card
      = A.card + B.card + C.card := by rw [two_mul, ← harc, ← harc_rev]
    _ = ((A ∪ B) ∪ C).card := by
        rw [Finset.card_union_of_disjoint hdisjABC, Finset.card_union_of_disjoint hdisjAB]
    _ = Fintype.card V * (Fintype.card V - 1) := by rw [hunion, hoff]

/-- Every nonempty finite acyclic oriented graph has a sink (a vertex with out-degree 0). -/
theorem exists_sink_of_isAcyclic [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj]
    (hne : Nonempty V) (hacyc : D.IsAcyclic) :
    ∃ v : V, D.outDeg v = 0 := by
  by_contra hno
  push Not at hno
  have hex : ∀ v : V, ∃ w : V, D.adj v w := by
    intro v
    have hpos : 0 < (D.outNbr v).card := Nat.pos_of_ne_zero (hno v)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (D.mem_outNbr).mp hw⟩
  let step : V → V := fun v => Classical.choose (hex v)
  have hstep : ∀ v : V, D.adj v (step v) := fun v => Classical.choose_spec (hex v)
  let v₀ : V := Classical.arbitrary V
  let f : Fin (Fintype.card V + 1) → V := fun i => step^[i.val] v₀
  have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hwalk : ∀ (a d : ℕ), D.HasPathLen d (step^[a] v₀) (step^[a + d] v₀) := by
    intro a d
    induction d generalizing a with
    | zero => simp [OrientedGraph.HasPathLen]
    | succ d ih =>
      have h1 : D.adj (step^[a] v₀) (step^[a + 1] v₀) := by
        rw [Function.iterate_succ_apply']; exact hstep _
      have h2 := ih (a + 1)
      rw [show a + 1 + d = a + (d + 1) by omega] at h2
      exact ⟨step^[a + 1] v₀, h1, h2⟩
  rcases lt_or_gt_of_ne hij_ne with hlt' | hgt'
  · have hp := hwalk i.val (j.val - i.val)
    rw [show i.val + (j.val - i.val) = j.val by omega] at hp
    have hEq : step^[i.val] v₀ = step^[j.val] v₀ := hij_eq
    rw [← hEq] at hp
    exact hacyc (j.val - i.val) (by omega) _ hp
  · have hp := hwalk j.val (i.val - j.val)
    rw [show j.val + (i.val - j.val) = i.val by omega] at hp
    have hEq : step^[j.val] v₀ = step^[i.val] v₀ := hij_eq.symm
    rw [← hEq] at hp
    exact hacyc (i.val - j.val) (by omega) _ hp

/-- **Hamburger–Haxell–Kostochka Lemma 1.5 (Strengthened Inductive Form):**
If `D \ F` is acyclic and every vertex of nonempty `D` has out-degree at least `k`, then
`k * (k + 1) ≤ 2 * F.card`. -/
theorem feedback_arc_set_triangular_bound :
    ∀ (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (D : OrientedGraph V) [DecidableRel D.adj] (F : Finset (V × V)),
      Nonempty V → (D.deleteArcs F).IsAcyclic → (∀ v : V, k ≤ D.outDeg v) →
      k * (k + 1) ≤ 2 * F.card := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _; simp
  | succ k ih =>
    intro V _ _ D _ F hne hacyc hdeg
    obtain ⟨v₀, hv₀_sink⟩ := exists_sink_of_isAcyclic (D.deleteArcs F) hne hacyc
    let F₀ := F.filter (fun e => e.1 = v₀)
    let F_rest := F.filter (fun e => e.1 ≠ v₀)
    have hF_split : F₀.card + F_rest.card = F.card := by
      have hdisj : Disjoint F₀ F_rest := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext e; simp only [F₀, F_rest, Finset.mem_union, Finset.mem_filter]
      by_cases h : e.1 = v₀ <;> simp [h]
    have hv₀_le_F₀ : D.outDeg v₀ ≤ F₀.card := by
      unfold outDeg
      apply Finset.card_le_card_of_injOn (fun w => (v₀, w))
      · intro w hw
        have hadj : D.adj v₀ w := (D.mem_outNbr).mp hw
        have hmemF : (v₀, w) ∈ F := by
          by_contra hnot
          have hw' : w ∈ (D.deleteArcs F).outNbr v₀ :=
            (D.deleteArcs F).mem_outNbr.mpr ⟨hadj, hnot⟩
          have hpos : 0 < (D.deleteArcs F).outDeg v₀ := Finset.card_pos.mpr ⟨w, hw'⟩
          omega
        exact Finset.mem_filter.mpr ⟨hmemF, rfl⟩
      · intro w1 _ w2 _ hEq; exact (Prod.mk.inj hEq).2
    have hF₀_ge : k + 1 ≤ F₀.card := le_trans (hdeg v₀) hv₀_le_F₀
    by_cases hk0 : k = 0
    · subst hk0; omega
    · -- k ≥ 1, so outDeg v₀ ≥ 2, hence S = univ.erase v₀ is nonempty!
      let S : Finset V := Finset.univ.erase v₀
      have hSne : Nonempty S := by
        have hpos : 0 < (D.outNbr v₀).card := by have := hdeg v₀; unfold outDeg at this; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        have hwne : w ≠ v₀ := by intro h; subst h; exact D.loopless w ((D.mem_outNbr).mp hw)
        exact ⟨⟨w, Finset.mem_erase.mpr ⟨hwne, Finset.mem_univ w⟩⟩⟩
      let D' := D.induced S
      let F' : Finset (S × S) := Finset.univ.filter (fun p => (p.1.1, p.2.1) ∈ F_rest)
      have hF'_le : F'.card ≤ F_rest.card := by
        apply Finset.card_le_card_of_injOn (fun p : S × S => (p.1.1, p.2.1))
        · intro p hp; exact (Finset.mem_filter.mp hp).2
        · intro p1 _ p2 _ hEq
          exact Prod.ext (Subtype.ext (Prod.mk.inj hEq).1) (Subtype.ext (Prod.mk.inj hEq).2)
      have hacyc' : (D'.deleteArcs F').IsAcyclic := by
        intro len hlen x hx
        have hsub : ∀ a b : S, (D'.deleteArcs F').adj a b → (D.deleteArcs F).adj a.1 b.1 := by
          intro a b ⟨hadj, hnotF'⟩
          refine ⟨hadj, fun hmemF => hnotF' ?_⟩
          have ha_ne : a.1 ≠ v₀ := (Finset.mem_erase.mp a.2).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hmemF, ha_ne⟩⟩
        have hlift : ∀ (l : ℕ) (a b : S), (D'.deleteArcs F').HasPathLen l a b →
            (D.deleteArcs F).HasPathLen l a.1 b.1 := by
          intro l
          induction l with
          | zero => intro a b h; exact congr_arg Subtype.val h
          | succ l ihl =>
            rintro a b ⟨w, h1, h2⟩
            exact ⟨w.1, hsub a w h1, ihl w b h2⟩
        exact hacyc len hlen x.1 (hlift len x x hx)
      have hdeg' : ∀ x : S, k ≤ D'.outDeg x := by
        intro x
        have hxdeg : k + 1 ≤ D.outDeg x.1 := hdeg x.1
        have hle : ((D.outNbr x.1).erase v₀).card ≤ D'.outDeg x := by
          unfold outDeg
          apply Finset.card_le_card_of_injOn (fun w =>
            if hw : w ∈ S then (⟨w, hw⟩ : S) else x)
          · intro w hw
            have ⟨hwne, hwout⟩ := Finset.mem_erase.mp hw
            have hwS : w ∈ S := Finset.mem_erase.mpr ⟨hwne, Finset.mem_univ w⟩
            simp only [hwS, ↓reduceDIte]
            exact D'.mem_outNbr.mpr ((D.mem_outNbr).mp hwout)
          · intro w1 hw1 w2 hw2 hEq
            have hw1S : w1 ∈ S := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw1).1, Finset.mem_univ w1⟩
            have hw2S : w2 ∈ S := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw2).1, Finset.mem_univ w2⟩
            simp only [hw1S, hw2S, ↓reduceDIte] at hEq
            exact congr_arg Subtype.val hEq
        have her : D.outDeg x.1 - 1 ≤ ((D.outNbr x.1).erase v₀).card := Finset.pred_card_le_card_erase
        unfold outDeg at hxdeg her hle ⊢
        omega
      have hih := ih D' F' hSne hacyc' hdeg'
      have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      omega

/-- **Hamburger–Haxell–Kostochka Lemma 1.5:**
If deleting `F` arcs makes `D` acyclic, some vertex `v` satisfies `d^+(v)^2 ≤ 2 * |F|`. -/
theorem feedback_arc_set_min_outDeg_sq_le [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (F : Finset (V × V))
    (hne : Nonempty V) (hacyc : (D.deleteArcs F).IsAcyclic) :
    ∃ v : V, D.outDeg v ^ 2 ≤ 2 * F.card := by
  obtain ⟨v, _, hv_min⟩ := Finset.exists_min_image Finset.univ (fun x => D.outDeg x) Finset.univ_nonempty
  refine ⟨v, ?_⟩
  have htri := feedback_arc_set_triangular_bound (D.outDeg v) D F hne hacyc (fun x => hv_min x (Finset.mem_univ x))
  nlinarith

end WalksAndHHK

/-! ## Section 2: Chudnovsky–Seymour–Sullivan (`m = 3`) & Liang–Xu (`m ≥ 4`) Theorem 1.4 / Lemma 1.7 -/

section LiangXuFeedback

/-- Exact shortest directed distance layer `N_k^+(v)` (at distance `k` from `v`, not `< k`). -/
def distLayer {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj]
    (k : ℕ) (v : V) : Finset V :=
  Finset.univ.filter (fun u => D.HasPathLen k v u ∧ ∀ j < k, ¬ D.HasPathLen j v u)

/-- Missing pairs between two disjoint vertex subsets `A` and `B`. -/
def missingBetween {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj]
    (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter (fun p => ¬ D.adj p.1 p.2 ∧ ¬ D.adj p.2 p.1)).card

/-- Directed arcs from `A` to `B`. -/
def arcsBetween {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj]
    (A B : Finset V) : Finset (V × V) :=
  (A ×ˢ B).filter (fun p => D.adj p.1 p.2)

private theorem distLayer_zero {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (v : V) :
    distLayer D 0 v = {v} := by
  ext u; simp [distLayer, OrientedGraph.HasPathLen, eq_comm]

private theorem distLayer_one {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (v : V) :
    distLayer D 1 v = D.outNbr v := by
  ext u
  simp only [distLayer, Finset.mem_filter, Finset.mem_univ, true_and, mem_outNbr,
    D.hasPathLen_one_iff]
  constructor
  · exact And.left
  · intro huv
    refine ⟨huv, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    intro hEq; exact D.loopless v (hEq ▸ huv)

private theorem distLayer_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] {i j : ℕ} (hij : i ≠ j) (v : V) :
    Disjoint (distLayer D i v) (distLayer D j v) := by
  rw [Finset.disjoint_left]; intro u hi hj
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hj'.2 i hlt hi'.1
  · exact hi'.2 j hgt hj'.1

private theorem distLayer_converse_mem_iff {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (k : ℕ) (u v : V) :
    u ∈ distLayer D.converse k v ↔ v ∈ distLayer D k u := by
  simp only [distLayer, Finset.mem_filter, Finset.mem_univ, true_and, D.hasPathLen_converse_iff]

private theorem adj_distLayer_exists_le {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] {i : ℕ} {v u w : V}
    (hu : u ∈ distLayer D i v) (huw : D.adj u w) :
    ∃ j ≤ i + 1, w ∈ distLayer D j v := by
  have hreach : ∃ j, D.HasPathLen j v w :=
    ⟨i + 1, D.hasPathLen_append_adj (Finset.mem_filter.mp hu).2.1 huw⟩
  let j := Nat.find hreach
  have hj : D.HasPathLen j v w := Nat.find_spec hreach
  have hmin : ∀ r < j, ¬ D.HasPathLen r v w := fun r hr => Nat.find_min hreach hr
  have hjle : j ≤ i + 1 := Nat.find_min' hreach (D.hasPathLen_append_adj (Finset.mem_filter.mp hu).2.1 huw)
  exact ⟨j, hjle, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hmin⟩⟩

private theorem inNbr_disjoint_distLayer_of_mfree {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] {m i : ℕ}
    (hm : D.IsMFree m) (hi1 : 1 ≤ i) (him : i ≤ m - 1) (v : V) :
    Disjoint (D.inNbr v) (distLayer D i v) := by
  rw [Finset.disjoint_left]; intro u hu_in hu_lay
  have huv : D.adj u v := (D.mem_inNbr).mp hu_in
  have hp : D.HasPathLen i v u := (Finset.mem_filter.mp hu_lay).2.1
  exact hm (i + 1) (by omega) (by omega) v (D.hasPathLen_append_adj hp huv)

/-- Missing pairs split cleanly across any bipartition `(V1, V \ V1)`. -/
private theorem missingPairs_bipartition {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (V1 : Finset V) :
    D.missingPairs = (D.induced V1).missingPairs +
      (D.induced (Finset.univ \ V1)).missingPairs +
      missingBetween D V1 (Finset.univ \ V1) := by
  let V2 := Finset.univ \ V1
  suffices h2 : 2 * D.missingPairs =
      2 * (D.induced V1).missingPairs + 2 * (D.induced V2).missingPairs +
      2 * missingBetween D V1 V2 by dsimp only [V2] at h2; omega
  rw [D.two_mul_missingPairs, (D.induced V1).two_mul_missingPairs, (D.induced V2).two_mul_missingPairs]
  let M := D.orderedMissing
  let M11 := M.filter (fun p => p.1 ∈ V1 ∧ p.2 ∈ V1)
  let M22 := M.filter (fun p => p.1 ∈ V2 ∧ p.2 ∈ V2)
  let M12 := M.filter (fun p => p.1 ∈ V1 ∧ p.2 ∈ V2)
  let M21 := M.filter (fun p => p.1 ∈ V2 ∧ p.2 ∈ V1)
  have h11 : (D.induced V1).orderedMissing.card = M11.card := by
    apply Finset.card_bij (fun p _ => (p.1.1, p.2.1))
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => hp'.1 (Subtype.ext h), hp'.2.1, hp'.2.2⟩, p.1.2, p.2.2⟩
    · intro p1 _ p2 _ hEq
      exact Prod.ext (Subtype.ext (Prod.mk.inj hEq).1) (Subtype.ext (Prod.mk.inj hEq).2)
    · intro q hq
      have ⟨hqM, hq1, hq2⟩ := Finset.mem_filter.mp hq
      have hq' := (Finset.mem_filter.mp hqM).2
      refine ⟨(⟨q.1, hq1⟩, ⟨q.2, hq2⟩), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => hq'.1 (congr_arg Subtype.val h), hq'.2.1, hq'.2.2⟩
  have h22 : (D.induced V2).orderedMissing.card = M22.card := by
    apply Finset.card_bij (fun p _ => (p.1.1, p.2.1))
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => hp'.1 (Subtype.ext h), hp'.2.1, hp'.2.2⟩, p.1.2, p.2.2⟩
    · intro p1 _ p2 _ hEq
      exact Prod.ext (Subtype.ext (Prod.mk.inj hEq).1) (Subtype.ext (Prod.mk.inj hEq).2)
    · intro q hq
      have ⟨hqM, hq1, hq2⟩ := Finset.mem_filter.mp hq
      have hq' := (Finset.mem_filter.mp hqM).2
      refine ⟨(⟨q.1, hq1⟩, ⟨q.2, hq2⟩), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => hq'.1 (congr_arg Subtype.val h), hq'.2.1, hq'.2.2⟩
  have h12 : M12.card = missingBetween D V1 V2 := by
    unfold missingBetween
    congr 1; ext ⟨u, v⟩
    simp only [M12, M, orderedMissing, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨⟨_, h1, h2⟩, hu, hv⟩; exact ⟨⟨hu, hv⟩, h1, h2⟩
    · rintro ⟨⟨hu, hv⟩, h1, h2⟩
      have hne : u ≠ v := fun hEq => (Finset.mem_sdiff.mp hv).2 (hEq ▸ hu)
      exact ⟨⟨hne, h1, h2⟩, hu, hv⟩
  have h21 : M21.card = missingBetween D V1 V2 := by
    rw [← h12]
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [M21, M12, M, orderedMissing, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨hp.1.1.symm, hp.1.2.2, hp.1.2.1⟩, hp.2.2, hp.2.1⟩
    · intro p1 _ p2 _ hEq; exact Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1
    · intro q hq
      simp only [M12, M, orderedMissing, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [M21, M, orderedMissing, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hq.1.1.symm, hq.1.2.2, hq.1.2.1⟩, hq.2.2, hq.2.1⟩
  -- M is the disjoint union of M11, M22, M12, M21
  have hdisj1 : Disjoint M11 M22 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2.1).2 (Finset.mem_filter.mp h1).2.1
  have hdisj2 : Disjoint (M11 ∪ M22) M12 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have hp12 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h11 | h22
    · exact (Finset.mem_sdiff.mp hp12.2).2 (Finset.mem_filter.mp h11).2.2
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h22).2.1).2 hp12.1
  have hdisj3 : Disjoint ((M11 ∪ M22) ∪ M12) M21 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have hp21 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1' | h12
    · rcases Finset.mem_union.mp h1' with h11 | h22
      · exact (Finset.mem_sdiff.mp hp21.1).2 (Finset.mem_filter.mp h11).2.1
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h22).2.2).2 hp21.2
    · exact (Finset.mem_sdiff.mp hp21.1).2 (Finset.mem_filter.mp h12).2.1
  have hunion : ((M11 ∪ M22) ∪ M12) ∪ M21 = M := by
    ext p
    simp only [M11, M22, M12, M21, V2, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    by_cases h1 : p.1 ∈ V1 <;> by_cases h2 : p.2 ∈ V1 <;> tauto
  have hcard := congr_arg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1, ← h11, ← h22, h12, h21] at hcard
  dsimp only [M] at hcard
  omega

/-- Combining acyclic feedback sets on `V1` and `V2 = V \ V1` with all arcs `V1 → V2`
produces an acyclic graph on `V` with at most `|F1| + |F2| + |E(V1, V2)|` deleted arcs. -/
private theorem feedback_combine_cut {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (V1 : Finset V)
    (F1 : Finset (V1 × V1)) (F2 : Finset ((Finset.univ \ V1 : Finset V) × (Finset.univ \ V1 : Finset V)))
    (hF1_sub : ∀ e ∈ F1, (D.induced V1).adj e.1 e.2)
    (hF2_sub : ∀ e ∈ F2, (D.induced (Finset.univ \ V1)).adj e.1 e.2)
    (h1 : ((D.induced V1).deleteArcs F1).IsAcyclic)
    (h2 : ((D.induced (Finset.univ \ V1)).deleteArcs F2).IsAcyclic) :
    ∃ F : Finset (V × V), (∀ e ∈ F, D.adj e.1 e.2) ∧ (D.deleteArcs F).IsAcyclic ∧
      F.card ≤ F1.card + F2.card + (arcsBetween D V1 (Finset.univ \ V1)).card := by
  let V2 := Finset.univ \ V1
  let E1 : Finset (V × V) := F1.image (fun p => (p.1.1, p.2.1))
  let E2 : Finset (V × V) := F2.image (fun p => (p.1.1, p.2.1))
  let E3 : Finset (V × V) := arcsBetween D V1 V2
  let F := (E1 ∪ E2) ∪ E3
  refine ⟨F, ?_, ?_, ?_⟩
  · intro e he
    simp only [F, E1, E2, E3, arcsBetween, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at he
    rcases he with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨_, hadj⟩
    · exact hF1_sub p hp
    · exact hF2_sub p hp
    · exact hadj
  · -- Acyclicity: in D.deleteArcs F, no arc crosses from V1 to V2!
    have hno_cross : ∀ u v, (D.deleteArcs F).adj u v → u ∈ V1 → v ∈ V1 := by
      intro u v ⟨hadj, hnotF⟩ hu1
      by_contra hv1
      have hv2 : v ∈ V2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv1⟩
      apply hnotF
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu1, hv2⟩, hadj⟩)
    have hstay1 : ∀ (k : ℕ) (u v : V), (D.deleteArcs F).HasPathLen k u v → u ∈ V1 → v ∈ V1 := by
      intro k
      induction k with
      | zero => intro u v h hu; exact h ▸ hu
      | succ k ih =>
        rintro u v ⟨w, huw, hwv⟩ hu1
        exact ih w v hwv (hno_cross u w huw hu1)
    have hlift1 : ∀ (k : ℕ) (u v : V1), (D.deleteArcs F).HasPathLen k u.1 v.1 →
        ((D.induced V1).deleteArcs F1).HasPathLen k u v := by
      intro k
      induction k with
      | zero => intro u v h; exact Subtype.ext h
      | succ k ih =>
        rintro u v ⟨w, huw, hwv⟩
        have hw1 : w ∈ V1 := hno_cross u.1 w huw u.2
        refine ⟨⟨w, hw1⟩, ⟨huw.1, fun hmem => huw.2 ?_⟩, ih ⟨w, hw1⟩ v hwv⟩
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, ⟨w, hw1⟩), hmem, rfl⟩))
    intro k hk1 v hv
    by_cases hv1 : v ∈ V1
    · exact h1 k hk1 ⟨v, hv1⟩ (hlift1 k ⟨v, hv1⟩ ⟨v, hv1⟩ hv)
    · -- Every vertex on the closed walk from v ∈ V2 to v ∈ V2 must stay in V2!
      have hwalk2 : ∀ (a b : ℕ) (u w : V),
          (D.deleteArcs F).HasPathLen a u w → (D.deleteArcs F).HasPathLen b w v →
          (hu_not1 : u ∉ V1) →
          ∃ (hw2 : w ∈ V2), ((D.induced V2).deleteArcs F2).HasPathLen a ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not1⟩⟩ ⟨w, hw2⟩ := by
        intro a
        induction a with
        | zero =>
          intro b u w h0 _ hu
          subst h0
          exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩
        | succ a iha =>
          rintro b u w ⟨x, hux, hxw⟩ hwv hu
          have hx_not1 : x ∉ V1 := by
            intro hx1
            have hxv := (D.deleteArcs F).hasPathLen_trans hxw hwv
            exact hv1 (hstay1 _ x v hxv hx1)
          obtain ⟨hw2, hpath⟩ := iha b x w hxw hwv hx_not1
          refine ⟨hw2, ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx_not1⟩⟩, ⟨hux.1, fun hmem => hux.2 ?_⟩, hpath⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hmem, rfl⟩))
      obtain ⟨hv2, hcyc2⟩ := hwalk2 k 0 v v hv rfl hv1
      exact h2 k hk1 ⟨v, hv2⟩ hcyc2
  · calc F.card ≤ (E1 ∪ E2).card + E3.card := Finset.card_union_le _ _
      _ ≤ (E1.card + E2.card) + E3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ F1.card + F2.card + E3.card := by
          have h1' : E1.card ≤ F1.card := Finset.card_image_le
          have h2' : E2.card ≤ F2.card := Finset.card_image_le
          omega

/-- Key BFS-layer cut characterization for `m`-free graphs: for `1 ≤ r ≤ m - 2`,
the ONLY arcs leaving `V1 = ⋃_{i=1}^r N_i^+(v)` go from `N_r^+(v)` to `N_{r+1}^+(v)`. -/
private theorem arcsBetween_distLayers_eq {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] {m r : ℕ}
    (hm : D.IsMFree m) (hr1 : 1 ≤ r) (hrm : r ≤ m - 2) (v : V) :
    let V1 := (Finset.Icc 1 r).biUnion (fun i => distLayer D i v)
    arcsBetween D V1 (Finset.univ \ V1) = arcsBetween D (distLayer D r v) (distLayer D (r + 1) v) := by
  intro V1
  ext ⟨u, w⟩
  simp only [arcsBetween, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hu1, hw_not1⟩, huw⟩
    rcases Finset.mem_biUnion.mp hu1 with ⟨i, hi, hui⟩
    rw [Finset.mem_Icc] at hi
    obtain ⟨j, hjle, hwj⟩ := adj_distLayer_exists_le D hui huw
    have hj_ne0 : j ≠ 0 := by
      intro hj0; subst hj0
      rw [distLayer_zero, Finset.mem_singleton] at hwj
      rw [hwj] at huw
      have hcyc := D.hasPathLen_append_adj (Finset.mem_filter.mp hui).2.1 huw
      exact hm (i + 1) (by omega) (by omega) v hcyc
    have hj_gt_r : r < j := by
      by_contra hle
      exact hw_not1 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hwj⟩)
    have hir : i = r := by omega
    have hjr : j = r + 1 := by omega
    subst hir; subst hjr
    exact ⟨⟨hui, hwj⟩, huw⟩
  · rintro ⟨⟨hur, hwr1⟩, huw⟩
    refine ⟨⟨Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, le_rfl⟩, hur⟩, ?_⟩, huw⟩
    intro hw1
    rcases Finset.mem_biUnion.mp hw1 with ⟨i, hi, hwi⟩
    rw [Finset.mem_Icc] at hi
    exact (Finset.disjoint_left.mp (distLayer_disjoint D (by omega : i ≠ r + 1) v)) hwi hwr1

/-- Core induction on `n` for `OrientedGraph (Fin n)` proving CSS (`m = 3`) & Liang–Xu (`m ≥ 4`). -/
private theorem exists_feedback_arc_set_mfree_fin (m : ℕ) (hm3 : 3 ≤ m) :
    ∀ (n : ℕ) (D : OrientedGraph (Fin n)) [DecidableRel D.adj],
      D.IsMFree m →
      ∃ F : Finset (Fin n × Fin n), (∀ e ∈ F, D.adj e.1 e.2) ∧
        (D.deleteArcs F).IsAcyclic ∧ (m - 2) * F.card ≤ D.missingPairs := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro D _ hm
    -- Helper: invoke IH on any induced subgraph D.induced S with S.card < n
    have ih_sub : ∀ (S : Finset (Fin n)), S.card < n →
        ∃ F : Finset (S × S), (∀ e ∈ F, (D.induced S).adj e.1 e.2) ∧
          ((D.induced S).deleteArcs F).IsAcyclic ∧
          (m - 2) * F.card ≤ (D.induced S).missingPairs := by
      intro S hSlt
      let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
      let D' : OrientedGraph (Fin S.card) :=
        { adj := fun a b => (D.induced S).adj (e.symm a) (e.symm b)
          loopless := fun a => (D.induced S).loopless (e.symm a)
          asymm := fun h1 h2 => (D.induced S).asymm h1 h2 }
      let _ : DecidableRel D'.adj := fun a b => inferInstanceAs (Decidable ((D.induced S).adj (e.symm a) (e.symm b)))
      let iso : (D.induced S).Iso D' := { toEquiv := e, map_adj' := fun a b => by simp [D'] }
      have hm' : D'.IsMFree m := by
        intro k hk1 hkm v hv
        have := (OrientedGraph.hasPathLen_iso_iff iso k (e.symm v) (e.symm v)).mp (by simpa [iso] using hv)
        exact D.isMFree_induced S hm k hk1 hkm (e.symm v) this
      obtain ⟨F', hF'_sub, hF'_acyc, hF'_bd⟩ := ih S.card hSlt D' hm'
      let F : Finset (S × S) := F'.image (fun p => (e.symm p.1, e.symm p.2))
      refine ⟨F, ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
        exact hF'_sub q hq
      · intro k hk1 x hx
        have hlift : ∀ (l : ℕ) (a b : S), ((D.induced S).deleteArcs F).HasPathLen l a b →
            (D'.deleteArcs F').HasPathLen l (e a) (e b) := by
          intro l
          induction l with
          | zero => intro a b h; exact congr_arg e h
          | succ l ihl =>
            rintro a b ⟨w, ⟨hadj, hnotF⟩, hw⟩
            refine ⟨e w, ⟨by simpa [D'] using hadj, fun hmem => hnotF ?_⟩, ihl w b hw⟩
            exact Finset.mem_image.mpr ⟨(e a, e w), hmem, by simp⟩
        exact hF'_acyc k hk1 (e x) (hlift k x x hx)
      · have hcardF : F.card ≤ F'.card := Finset.card_image_le
        have hmiss : (D.induced S).missingPairs = D'.missingPairs := OrientedGraph.missingPairs_iso iso
        rw [hmiss]
        calc (m - 2) * F.card ≤ (m - 2) * F'.card := Nat.mul_le_mul_left _ hcardF
          _ ≤ D'.missingPairs := hF'_bd
    -- Base case: n ≤ 1
    by_cases hn1 : n ≤ 1
    · refine ⟨∅, by simp, ?_, by simp⟩
      intro k hk1 v hv
      cases k with
      | zero => omega
      | succ k' =>
        rcases hv with ⟨w, hvw, _⟩
        have hEq : v = w := Fin.ext (by omega)
        exact D.loopless v (hEq ▸ hvw.1)
    -- If any vertex has outDeg 0 or inDeg 0, peel it off!
    by_cases htriv : ∃ v : Fin n, D.outDeg v = 0 ∨ D.inDeg v = 0
    · obtain ⟨v, hv⟩ := htriv
      rcases hv with hout0 | hin0
      · -- V1 = {v} has zero outgoing arcs to V2 = univ \ {v}
        let V1 : Finset (Fin n) := {v}
        have hV1_lt : V1.card < n := by simp [V1]; omega
        have hV2_lt : (Finset.univ \ V1).card < n := by
          have : (Finset.univ \ V1).card = n - 1 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; simp [V1]
          omega
        obtain ⟨F1, hF1s, hF1a, hF1b⟩ := ih_sub V1 hV1_lt
        obtain ⟨F2, hF2s, hF2a, hF2b⟩ := ih_sub (Finset.univ \ V1) hV2_lt
        obtain ⟨F, hFs, hFa, hFcard⟩ := feedback_combine_cut D V1 F1 F2 hF1s hF2s hF1a hF2a
        have hcut0 : (arcsBetween D V1 (Finset.univ \ V1)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro p hp
          simp only [arcsBetween, V1, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp
          have hpos : 0 < D.outDeg v := Finset.card_pos.mpr ⟨p.2, D.mem_outNbr.mpr (hp.1.1 ▸ hp.2)⟩
          omega
        have hmiss := missingPairs_bipartition D V1
        refine ⟨F, hFs, hFa, ?_⟩
        rw [hcut0, add_zero] at hFcard
        calc (m - 2) * F.card ≤ (m - 2) * (F1.card + F2.card) := Nat.mul_le_mul_left _ hFcard
          _ = (m - 2) * F1.card + (m - 2) * F2.card := Nat.mul_add _ _ _
          _ ≤ (D.induced V1).missingPairs + (D.induced (Finset.univ \ V1)).missingPairs := Nat.add_le_add hF1b hF2b
          _ ≤ D.missingPairs := by omega
      · -- V1 = univ \ {v} has zero outgoing arcs to V2 = {v}
        let V1 : Finset (Fin n) := Finset.univ \ {v}
        have hV2_eq : Finset.univ \ V1 = {v} := by
          ext x; simp [V1]
        have hV1_lt : V1.card < n := by
          have : V1.card = n - 1 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; simp
          omega
        have hV2_lt : (Finset.univ \ V1).card < n := by rw [hV2_eq]; simp; omega
        obtain ⟨F1, hF1s, hF1a, hF1b⟩ := ih_sub V1 hV1_lt
        obtain ⟨F2, hF2s, hF2a, hF2b⟩ := ih_sub (Finset.univ \ V1) hV2_lt
        obtain ⟨F, hFs, hFa, hFcard⟩ := feedback_combine_cut D V1 F1 F2 hF1s hF2s hF1a hF2a
        have hcut0 : (arcsBetween D V1 (Finset.univ \ V1)).card = 0 := by
          rw [hV2_eq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro p hp
          simp only [arcsBetween, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp
          have hpos : 0 < D.inDeg v := Finset.card_pos.mpr ⟨p.1, D.mem_inNbr.mpr (hp.1.2 ▸ hp.2)⟩
          omega
        have hmiss := missingPairs_bipartition D V1
        refine ⟨F, hFs, hFa, ?_⟩
        rw [hcut0, add_zero] at hFcard
        calc (m - 2) * F.card ≤ (m - 2) * (F1.card + F2.card) := Nat.mul_le_mul_left _ hFcard
          _ = (m - 2) * F1.card + (m - 2) * F2.card := Nat.mul_add _ _ _
          _ ≤ (D.induced V1).missingPairs + (D.induced (Finset.univ \ V1)).missingPairs := Nat.add_le_add hF1b hF2b
          _ ≤ D.missingPairs := by omega
    -- Now every vertex has outDeg ≥ 1 and inDeg ≥ 1!
    push Not at htriv
    have hout_pos : ∀ v : Fin n, 0 < D.outDeg v := fun v => Nat.pos_of_ne_zero (htriv v).1
    have hin_pos : ∀ v : Fin n, 0 < D.inDeg v := fun v => Nat.pos_of_ne_zero (htriv v).2
    -- Helper: close the induction from ANY bipartition V1 with 0 < V1.card < n and (m-2)|E(V1,V2)| ≤ miss(V1,V2)
    have close_from_cut : ∀ (V1 : Finset (Fin n)), 0 < V1.card → V1.card < n →
        (m - 2) * (arcsBetween D V1 (Finset.univ \ V1)).card ≤ missingBetween D V1 (Finset.univ \ V1) →
        ∃ F : Finset (Fin n × Fin n), (∀ e ∈ F, D.adj e.1 e.2) ∧
          (D.deleteArcs F).IsAcyclic ∧ (m - 2) * F.card ≤ D.missingPairs := by
      intro V1 hpos1 hlt1 hcut_bd
      have hlt2 : (Finset.univ \ V1).card < n := by
        have : (Finset.univ \ V1).card = n - V1.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨F1, hF1s, hF1a, hF1b⟩ := ih_sub V1 hlt1
      obtain ⟨F2, hF2s, hF2a, hF2b⟩ := ih_sub (Finset.univ \ V1) hlt2
      obtain ⟨F, hFs, hFa, hFcard⟩ := feedback_combine_cut D V1 F1 F2 hF1s hF2s hF1a hF2a
      have hmiss := missingPairs_bipartition D V1
      refine ⟨F, hFs, hFa, ?_⟩
      calc (m - 2) * F.card
          ≤ (m - 2) * (F1.card + F2.card + (arcsBetween D V1 (Finset.univ \ V1)).card) :=
              Nat.mul_le_mul_left _ hFcard
        _ = (m - 2) * F1.card + (m - 2) * F2.card +
              (m - 2) * (arcsBetween D V1 (Finset.univ \ V1)).card := by ring
        _ ≤ (D.induced V1).missingPairs + (D.induced (Finset.univ \ V1)).missingPairs +
              missingBetween D V1 (Finset.univ \ V1) := by omega
        _ = D.missingPairs := hmiss.symm
    -- Split m = 3 (Chudnovsky–Seymour–Sullivan) vs m ≥ 4 (Liang–Xu)
    by_cases hm_eq3 : m = 3
    · subst hm_eq3
      -- CSS triple set: T = {(x, y, z) | x → y → z and z ∈ N_2^+(x)}
      let T : Finset (Fin n × Fin n × Fin n) :=
        Finset.univ.filter (fun t => t.2.1 ∈ distLayer D 1 t.1 ∧ D.adj t.2.1 t.2.2 ∧ t.2.2 ∈ distLayer D 2 t.1)
      let p0 (v : Fin n) : ℕ := (arcsBetween D (distLayer D 1 v) (distLayer D 2 v)).card
      let q0 (v : Fin n) : ℕ := (T.filter (fun t => t.2.1 = v)).card
      have hp0_sum : ∑ v : Fin n, p0 v = T.card := by
        have hfib : ∀ v : Fin n, p0 v = (T.filter (fun t => t.1 = v)).card := by
          intro v
          apply Finset.card_bij (fun e _ => (v, e.1, e.2))
          · intro e he
            have ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
            have ⟨he1, he2⟩ := Finset.mem_product.mp hprod
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1, hadj, he2⟩, rfl⟩
          · intro e1 _ e2 _ hEq
            exact Prod.ext (Prod.mk.inj (Prod.mk.inj hEq).2).1 (Prod.mk.inj (Prod.mk.inj hEq).2).2
          · intro t ht
            have ⟨htT, ht1⟩ := Finset.mem_filter.mp ht
            have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp htT).2
            refine ⟨(t.2.1, t.2.2), ?_, Prod.ext ht1.symm rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht1 ▸ h1, ht1 ▸ h3⟩, h2⟩
        simp_rw [hfib]
        rw [← Finset.card_biUnion]
        · congr 1; ext t; simp
        · intro v1 _ v2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro t h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hq0_sum : ∑ v : Fin n, q0 v = T.card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext t; simp
        · intro v1 _ v2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro t h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hq0_le : ∀ v : Fin n, q0 v ≤ missingBetween D (D.outNbr v) (D.inNbr v) := by
        intro v
        unfold q0 missingBetween
        apply Finset.card_le_card_of_injOn (fun t => (t.2.2, t.1))
        · intro t ht
          have ⟨htT, htv⟩ := Finset.mem_filter.mp ht
          have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp htT).2
          rw [distLayer_one] at h1
          have hxv : D.adj t.1 v := htv ▸ D.mem_outNbr.mp h1
          have hvz : D.adj v t.2.2 := htv ▸ h2
          have hnot_xz : ¬ D.adj t.1 t.2.2 := by
            intro hxz
            exact (Finset.mem_filter.mp h3).2.2 1 (by omega) ((D.hasPathLen_one_iff _ _).mpr hxz)
          have hnot_zx : ¬ D.adj t.2.2 t.1 := by
            intro hzx
            exact hm 3 (by omega) (by omega) t.1 ⟨v, hxv, t.2.2, hvz, t.1, hzx, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨D.mem_outNbr.mpr hvz, D.mem_inNbr.mpr hxv⟩, hnot_zx, hnot_xz⟩
        · intro t1 ht1 t2 ht2 hEq
          have hv1 := (Finset.mem_filter.mp ht1).2
          have hv2 := (Finset.mem_filter.mp ht2).2
          exact Prod.ext (Prod.mk.inj hEq).2 (Prod.ext (hv1.trans hv2.symm) (Prod.mk.inj hEq).1)
      -- Pigeonhole: ∃ v with p0 v ≤ q0 v
      have hex_v : ∃ v : Fin n, p0 v ≤ q0 v := by
        by_contra hall; push Not at hall
        have hlt : ∑ v : Fin n, q0 v < ∑ v : Fin n, p0 v :=
          Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun v _ => hall v)
        omega
      obtain ⟨v, hv_le⟩ := hex_v
      let V1 := D.outNbr v
      have hV1_eq : V1 = (Finset.Icc 1 1).biUnion (fun i => distLayer D i v) := by
        simp [V1, distLayer_one]
      have hpos1 : 0 < V1.card := hout_pos v
      have hv_not1 : v ∉ V1 := D.not_mem_outNbr_self v
      have hlt1 : V1.card < n := by
        have hsub : V1 ⊆ Finset.univ.erase v := by
          intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hv_not1 (h ▸ hx), Finset.mem_univ x⟩
        calc V1.card ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
          _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
          _ < n := by omega
      have hcut_eq : arcsBetween D V1 (Finset.univ \ V1) = arcsBetween D (distLayer D 1 v) (distLayer D 2 v) := by
        rw [hV1_eq]; exact arcsBetween_distLayers_eq D hm (by omega) (by omega) v
      have hin_sub : D.inNbr v ⊆ Finset.univ \ V1 := by
        intro u hu
        rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ u, fun hu1 => ?_⟩
        exact D.asymm (D.mem_outNbr.mp hu1) (D.mem_inNbr.mp hu)
      have hmiss_ge : missingBetween D (D.outNbr v) (D.inNbr v) ≤ missingBetween D V1 (Finset.univ \ V1) := by
        unfold missingBetween
        apply Finset.card_le_card
        apply Finset.filter_subset_filter
        exact Finset.product_subset_product Subset.rfl hin_sub
      apply close_from_cut V1 hpos1 hlt1
      rw [hcut_eq]
      have := hq0_le v
      change (3 - 2) * p0 v ≤ _
      omega
    · -- General Liang–Xu case: m ≥ 4!
      have hm4 : 4 ≤ m := by omega
      -- Define T_k and T'_k for k ∈ Icc 1 (m - 3)
      let Tk (k : ℕ) : Finset (Fin n × Fin n × Fin n) :=
        Finset.univ.filter (fun t => t.2.1 ∈ distLayer D (k + 1) t.1 ∧ D.adj t.2.1 t.2.2 ∧ t.2.2 ∈ distLayer D (k + 2) t.1)
      let T'k (k : ℕ) : Finset (Fin n × Fin n × Fin n) :=
        Finset.univ.filter (fun t => D.adj t.1 t.2.1 ∧ t.2.2 ∈ distLayer D (k + 1) t.2.1 ∧ t.2.2 ∈ distLayer D (k + 2) t.1)
      let pk (k : ℕ) (v : Fin n) : ℕ := ((Tk k).filter (fun t => t.1 = v)).card
      let qk (k : ℕ) (v : Fin n) : ℕ := ((Tk k).filter (fun t => t.2.1 = v)).card
      let rk (k : ℕ) (v : Fin n) : ℕ := ((Tk k).filter (fun t => t.2.2 = v)).card
      let p'k (k : ℕ) (v : Fin n) : ℕ := ((T'k k).filter (fun t => t.1 = v)).card
      let q'k (k : ℕ) (v : Fin n) : ℕ := ((T'k k).filter (fun t => t.2.1 = v)).card
      let r'k (k : ℕ) (v : Fin n) : ℕ := ((T'k k).filter (fun t => t.2.2 = v)).card
      let sk (k : ℕ) (v : Fin n) : ℕ :=
        (∑ i ∈ Finset.Icc k (m - 3), p'k i v) + (∑ i ∈ Finset.Icc 1 k, q'k i v)
      let tk (k : ℕ) (v : Fin n) : ℕ :=
        (∑ i ∈ Finset.Icc k (m - 3), rk i v) + (∑ i ∈ Finset.Icc 1 k, qk i v)
      -- Sum identities (Lemma 2.2 of Liang–Xu)
      have hsum_T : ∀ k, (∑ v : Fin n, pk k v = (Tk k).card) ∧
          (∑ v : Fin n, qk k v = (Tk k).card) ∧ (∑ v : Fin n, rk k v = (Tk k).card) := by
        intro k
        refine ⟨?_, ?_, ?_⟩
        · rw [← Finset.card_biUnion]
          · congr 1; ext t; simp
          · intro a _ b _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        · rw [← Finset.card_biUnion]
          · congr 1; ext t; simp
          · intro a _ b _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        · rw [← Finset.card_biUnion]
          · congr 1; ext t; simp
          · intro a _ b _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsum_T' : ∀ k, (∑ v : Fin n, p'k k v = (T'k k).card) ∧
          (∑ v : Fin n, q'k k v = (T'k k).card) ∧ (∑ v : Fin n, r'k k v = (T'k k).card) := by
        intro k
        refine ⟨?_, ?_, ?_⟩
        · rw [← Finset.card_biUnion]
          · congr 1; ext t; simp
          · intro a _ b _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        · rw [← Finset.card_biUnion]
          · congr 1; ext t; simp
          · intro a _ b _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        · rw [← Finset.card_biUnion]
          · congr 1; ext t; simp
          · intro a _ b _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro t h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      -- Lemma 2.5 double-counting identity: ∑_k ∑_v (sk + tk) = (m - 2) * ∑_k ∑_v (pk + r'k)
      have hsum_sk : ∑ k ∈ Finset.Icc 1 (m - 3), ∑ v : Fin n, sk k v =
          (m - 2) * ∑ k ∈ Finset.Icc 1 (m - 3), (T'k k).card := by
        have hstep : ∀ k ∈ Finset.Icc 1 (m - 3),
            ∑ v : Fin n, sk k v = (∑ i ∈ Finset.Icc 1 (m - 3), (T'k i).card) + (T'k k).card := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          dsimp only [sk]
          rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
          have h1 : ∑ i ∈ Finset.Icc k (m - 3), ∑ v : Fin n, p'k i v =
              ∑ i ∈ Finset.Icc k (m - 3), (T'k i).card :=
            Finset.sum_congr rfl fun i _ => (hsum_T' i).1
          have h2 : ∑ i ∈ Finset.Icc 1 k, ∑ v : Fin n, q'k i v =
              ∑ i ∈ Finset.Icc 1 k, (T'k i).card :=
            Finset.sum_congr rfl fun i _ => (hsum_T' i).2.1
          rw [h1, h2]
          -- Split Icc 1 (m - 3) at k: (Icc 1 k) + (Icc k (m-3)) = Icc 1 (m-3) + {k}
          have hunion : Finset.Icc 1 k ∪ Finset.Icc k (m - 3) = Finset.Icc 1 (m - 3) := by
            ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          have hinter : Finset.Icc 1 k ∩ Finset.Icc k (m - 3) = {k} := by
            ext i; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]; omega
          have hiu := Finset.sum_union_inter (s₁ := Finset.Icc 1 k) (s₂ := Finset.Icc k (m - 3))
            (f := fun i => (T'k i).card)
          rw [hunion, hinter, Finset.sum_singleton] at hiu
          omega
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        have hlen : m - 3 + 1 - 1 = m - 3 := by omega
        rw [hlen]
        have : (m - 3) * (∑ i ∈ Finset.Icc 1 (m - 3), (T'k i).card) +
            ∑ k ∈ Finset.Icc 1 (m - 3), (T'k k).card =
            (m - 2) * ∑ k ∈ Finset.Icc 1 (m - 3), (T'k k).card := by
          have hm2 : m - 2 = (m - 3) + 1 := by omega
          rw [hm2, Nat.add_mul, one_mul]
        exact this
      have hsum_tk : ∑ k ∈ Finset.Icc 1 (m - 3), ∑ v : Fin n, tk k v =
          (m - 2) * ∑ k ∈ Finset.Icc 1 (m - 3), (Tk k).card := by
        have hstep : ∀ k ∈ Finset.Icc 1 (m - 3),
            ∑ v : Fin n, tk k v = (∑ i ∈ Finset.Icc 1 (m - 3), (Tk i).card) + (Tk k).card := by
          intro k hk
          rw [Finset.mem_Icc] at hk
          dsimp only [tk]
          rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
          have h1 : ∑ i ∈ Finset.Icc k (m - 3), ∑ v : Fin n, rk i v =
              ∑ i ∈ Finset.Icc k (m - 3), (Tk i).card :=
            Finset.sum_congr rfl fun i _ => (hsum_T i).2.2
          have h2 : ∑ i ∈ Finset.Icc 1 k, ∑ v : Fin n, qk i v =
              ∑ i ∈ Finset.Icc 1 k, (Tk i).card :=
            Finset.sum_congr rfl fun i _ => (hsum_T i).2.1
          rw [h1, h2]
          have hunion : Finset.Icc 1 k ∪ Finset.Icc k (m - 3) = Finset.Icc 1 (m - 3) := by
            ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
          have hinter : Finset.Icc 1 k ∩ Finset.Icc k (m - 3) = {k} := by
            ext i; simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_singleton]; omega
          have hiu := Finset.sum_union_inter (s₁ := Finset.Icc 1 k) (s₂ := Finset.Icc k (m - 3))
            (f := fun i => (Tk i).card)
          rw [hunion, hinter, Finset.sum_singleton] at hiu
          omega
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
        have hlen : m - 3 + 1 - 1 = m - 3 := by omega
        rw [hlen]
        have hm2 : m - 2 = (m - 3) + 1 := by omega
        rw [hm2, Nat.add_mul, one_mul]
      -- Pigeonhole: ∃ k ∈ Icc 1 (m - 3), ∃ v, (m - 2) * pk k v ≤ sk k v ∨ (m - 2) * r'k k v ≤ tk k v
      have hex_kv : ∃ k ∈ Finset.Icc 1 (m - 3), ∃ v : Fin n,
          (m - 2) * pk k v ≤ sk k v ∨ (m - 2) * r'k k v ≤ tk k v := by
        by_contra hall
        push Not at hall
        have hlt_inner : ∀ k ∈ Finset.Icc 1 (m - 3),
            ∑ v : Fin n, (sk k v + tk k v) <
            ∑ v : Fin n, ((m - 2) * pk k v + (m - 2) * r'k k v) := by
          intro k hk
          apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          intro v _
          have ⟨h1, h2⟩ := hall k hk v
          omega
        have hne_Icc : (Finset.Icc 1 (m - 3)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        have hlt_tot := Finset.sum_lt_sum_of_nonempty hne_Icc hlt_inner
        have hL : ∑ k ∈ Finset.Icc 1 (m - 3), ∑ v : Fin n, (sk k v + tk k v) =
            (m - 2) * ((∑ k ∈ Finset.Icc 1 (m - 3), (T'k k).card) +
                       (∑ k ∈ Finset.Icc 1 (m - 3), (Tk k).card)) := by
          simp_rw [Finset.sum_add_distrib, hsum_sk, hsum_tk, Nat.mul_add]
        have hR : ∑ k ∈ Finset.Icc 1 (m - 3), ∑ v : Fin n, ((m - 2) * pk k v + (m - 2) * r'k k v) =
            (m - 2) * ((∑ k ∈ Finset.Icc 1 (m - 3), (Tk k).card) +
                       (∑ k ∈ Finset.Icc 1 (m - 3), (T'k k).card)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1 : ∀ k, ∑ v : Fin n, pk k v = (Tk k).card := fun k => (hsum_T k).1
          have h2 : ∀ k, ∑ v : Fin n, r'k k v = (T'k k).card := fun k => (hsum_T' k).2.2
          simp_rw [h1, h2]
          rw [← Nat.mul_add]
        rw [Nat.add_comm] at hL
        omega
      -- Helper to prove Liang–Xu Case 1 (and apply identically to D.converse for Case 2!)
      obtain ⟨k, hk_mem, v, hcase⟩ := hex_kv
      rw [Finset.mem_Icc] at hk_mem
      rcases hcase with hcase1 | hcase2
      · -- Case 1: (m - 2) * pk k v ≤ sk k v, cut V1 = ⋃_{i=1}^{k+1} distLayer D i v
        let V1 := (Finset.Icc 1 (k + 1)).biUnion (fun i => distLayer D i v)
        have hpos1 : 0 < V1.card := by
          have hsub : D.outNbr v ⊆ V1 := by
            rw [← distLayer_one D v]
            exact Finset.subset_biUnion_of_mem (fun i => distLayer D i v)
              (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_le_succ (Nat.zero_le k)⟩)
          exact lt_of_lt_of_le (hout_pos v) (Finset.card_le_card hsub)
        have hv_not1 : v ∉ V1 := by
          intro hv1
          rcases Finset.mem_biUnion.mp hv1 with ⟨i, hi, hvi⟩
          rw [Finset.mem_Icc] at hi
          exact (Finset.mem_filter.mp hvi).2.2 0 (by omega) rfl
        have hlt1 : V1.card < n := by
          have hsub : V1 ⊆ Finset.univ.erase v := fun x hx =>
            Finset.mem_erase.mpr ⟨fun h => hv_not1 (h ▸ hx), Finset.mem_univ x⟩
          calc V1.card ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
            _ = n - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
            _ < n := by omega
        -- Check |arcsBetween D V1 V2| = pk k v
        have hcut_eq : (arcsBetween D V1 (Finset.univ \ V1)).card = pk k v := by
          rw [arcsBetween_distLayers_eq D hm (by omega) (by omega) v]
          apply Finset.card_bij (fun e _ => (v, e.1, e.2))
          · intro e he
            have ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
            have ⟨he1, he2⟩ := Finset.mem_product.mp hprod
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1, hadj, he2⟩, rfl⟩
          · intro e1 _ e2 _ hEq
            exact Prod.ext (Prod.mk.inj (Prod.mk.inj hEq).2).1 (Prod.mk.inj (Prod.mk.inj hEq).2).2
          · intro t ht
            have ⟨htT, ht1⟩ := Finset.mem_filter.mp ht
            have ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp htT).2
            refine ⟨(t.2.1, t.2.2), ?_, Prod.ext ht1.symm rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht1 ▸ h1, ht1 ▸ h3⟩, h2⟩
        -- Bound p'k i v and q'k i v by missingBetween of disjoint layer pairs inside V1 × V2
        have hp'_le : ∀ i ∈ Finset.Icc k (m - 3),
            p'k i v ≤ missingBetween D (distLayer D 1 v) (distLayer D (i + 2) v) := by
          intro i hi
          rw [Finset.mem_Icc] at hi
          unfold p'k missingBetween
          apply Finset.card_le_card_of_injOn (fun t => (t.2.1, t.2.2))
          · intro t ht
            have ⟨htT, ht1⟩ := Finset.mem_filter.mp ht
            have ⟨hxy, h_yz, h_xz⟩ := (Finset.mem_filter.mp htT).2
            have hy1 : t.2.1 ∈ distLayer D 1 v := by rw [distLayer_one]; exact D.mem_outNbr.mpr (ht1 ▸ hxy)
            have hnot_yz : ¬ D.adj t.2.1 t.2.2 := fun hadj =>
              (Finset.mem_filter.mp h_yz).2.2 1 (by omega) ((D.hasPathLen_one_iff _ _).mpr hadj)
            have hnot_zy : ¬ D.adj t.2.2 t.2.1 := fun hadj =>
              hm (i + 2) (by omega) (by omega) t.2.1
                (D.hasPathLen_append_adj (Finset.mem_filter.mp h_yz).2.1 hadj)
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy1, ht1 ▸ h_xz⟩, hnot_yz, hnot_zy⟩
          · intro t1 ht1 t2 ht2 hEq
            exact Prod.ext ((Finset.mem_filter.mp ht1).2.trans (Finset.mem_filter.mp ht2).2.symm)
              (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj hEq).2)
        have hq'_le : ∀ i ∈ Finset.Icc 1 k,
            q'k i v ≤ missingBetween D (distLayer D (i + 1) v) (D.inNbr v) := by
          intro i hi
          rw [Finset.mem_Icc] at hi
          unfold q'k missingBetween
          apply Finset.card_le_card_of_injOn (fun t => (t.2.2, t.1))
          · intro t ht
            have ⟨htT, ht21⟩ := Finset.mem_filter.mp ht
            have ⟨hxy, h_yz, h_xz⟩ := (Finset.mem_filter.mp htT).2
            have hx_in : t.1 ∈ D.inNbr v := D.mem_inNbr.mpr (ht21 ▸ hxy)
            have hnot_xz : ¬ D.adj t.1 t.2.2 := fun hadj =>
              (Finset.mem_filter.mp h_xz).2.2 1 (by omega) ((D.hasPathLen_one_iff _ _).mpr hadj)
            have hnot_zx : ¬ D.adj t.2.2 t.1 := fun hadj =>
              hm (i + 3) (by omega) (by omega) t.1
                ⟨t.2.1, hxy, D.hasPathLen_append_adj (Finset.mem_filter.mp h_yz).2.1 hadj⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht21 ▸ h_yz, hx_in⟩, hnot_zx, hnot_xz⟩
          · intro t1 ht1 t2 ht2 hEq
            exact Prod.ext (Prod.mk.inj hEq).2
              (Prod.ext ((Finset.mem_filter.mp ht1).2.trans (Finset.mem_filter.mp ht2).2.symm) (Prod.mk.inj hEq).1)
        -- Sum these pairwise disjoint missing-pair sets inside (V1 × (univ \ V1))!
        let Pset := (Finset.Icc k (m - 3)).biUnion (fun i =>
          ((distLayer D 1 v) ×ˢ (distLayer D (i + 2) v)).filter (fun p => ¬ D.adj p.1 p.2 ∧ ¬ D.adj p.2 p.1))
        let Qset := (Finset.Icc 1 k).biUnion (fun i =>
          ((distLayer D (i + 1) v) ×ˢ (D.inNbr v)).filter (fun p => ¬ D.adj p.1 p.2 ∧ ¬ D.adj p.2 p.1))
        have hP_card : Pset.card = ∑ i ∈ Finset.Icc k (m - 3), missingBetween D (distLayer D 1 v) (distLayer D (i + 2) v) := by
          apply Finset.card_biUnion
          intro i1 _ i2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro p h1 h2
          have h1' := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
          have h2' := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
          exact (Finset.disjoint_left.mp (distLayer_disjoint D (by omega : i1 + 2 ≠ i2 + 2) v)) h1' h2'
        have hQ_card : Qset.card = ∑ i ∈ Finset.Icc 1 k, missingBetween D (distLayer D (i + 1) v) (D.inNbr v) := by
          apply Finset.card_biUnion
          intro i1 _ i2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro p h1 h2
          have h1' := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
          have h2' := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
          exact (Finset.disjoint_left.mp (distLayer_disjoint D (by omega : i1 + 1 ≠ i2 + 1) v)) h1' h2'
        have hPQ_disj : Disjoint Pset Qset := by
          rw [Finset.disjoint_left]; intro p hP hQ
          rcases Finset.mem_biUnion.mp hP with ⟨i1, _, hp1⟩
          rcases Finset.mem_biUnion.mp hQ with ⟨i2, hi2, hp2⟩
          rw [Finset.mem_Icc] at hi2
          have h1' := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
          have h2' := (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
          exact (Finset.disjoint_left.mp (distLayer_disjoint D (by omega : 1 ≠ i2 + 1) v)) h1' h2'
        have hPQ_sub : Pset ∪ Qset ⊆ (V1 ×ˢ (Finset.univ \ V1)).filter (fun p => ¬ D.adj p.1 p.2 ∧ ¬ D.adj p.2 p.1) := by
          intro p hp
          rcases Finset.mem_union.mp hp with hP | hQ
          · rcases Finset.mem_biUnion.mp hP with ⟨i, hi, hp1⟩
            rw [Finset.mem_Icc] at hi
            have ⟨hprod, hna⟩ := Finset.mem_filter.mp hp1
            have ⟨hp1', hp2'⟩ := Finset.mem_product.mp hprod
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hna⟩
            · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hp1'⟩
            · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
              rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hp2j⟩
              rw [Finset.mem_Icc] at hj
              exact (Finset.disjoint_left.mp (distLayer_disjoint D (by omega : j ≠ i + 2) v)) hp2j hp2'
          · rcases Finset.mem_biUnion.mp hQ with ⟨i, hi, hp2⟩
            rw [Finset.mem_Icc] at hi
            have ⟨hprod, hna⟩ := Finset.mem_filter.mp hp2
            have ⟨hp1', hp2'⟩ := Finset.mem_product.mp hprod
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hna⟩
            · exact Finset.mem_biUnion.mpr ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp1'⟩
            · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
              rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hp2j⟩
              rw [Finset.mem_Icc] at hj
              exact (Finset.disjoint_left.mp (inNbr_disjoint_distLayer_of_mfree D hm (by omega) (by omega) v)) hp2' hp2j
        have hsk_le : sk k v ≤ missingBetween D V1 (Finset.univ \ V1) := by
          calc sk k v
              ≤ (∑ i ∈ Finset.Icc k (m - 3), missingBetween D (distLayer D 1 v) (distLayer D (i + 2) v)) +
                (∑ i ∈ Finset.Icc 1 k, missingBetween D (distLayer D (i + 1) v) (D.inNbr v)) :=
                  Nat.add_le_add (Finset.sum_le_sum hp'_le) (Finset.sum_le_sum hq'_le)
            _ = (Pset ∪ Qset).card := by rw [Finset.card_union_of_disjoint hPQ_disj, hP_card, hQ_card]
            _ ≤ missingBetween D V1 (Finset.univ \ V1) := Finset.card_le_card hPQ_sub
        apply close_from_cut V1 hpos1 hlt1
        rw [hcut_eq]; exact le_trans hcase1 hsk_le
      · -- Case 2: (m - 2) * r'k k v ≤ tk k v!
        -- Cut V2_conv = ⋃_{i=1}^{k+1} distLayer D.converse i v, put V1 = univ \ V2_conv so arcs V1 → V2_conv are E(N^-_{k+2}, N^-_{k+1})!
        let V2c := (Finset.Icc 1 (k + 1)).biUnion (fun i => distLayer D.converse i v)
        let V1 := Finset.univ \ V2c
        have hV2c_eq : Finset.univ \ V1 = V2c := by ext x; simp [V1]
        have hpos2c : 0 < V2c.card := by
          have hsub : D.inNbr v ⊆ V2c := by
            have h1 : distLayer D.converse 1 v = D.inNbr v := by
              rw [distLayer_one]; ext x; simp [mem_inNbr]
            rw [← h1]
            exact Finset.subset_biUnion_of_mem (fun i => distLayer D.converse i v)
              (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_le_succ (Nat.zero_le k)⟩)
          exact lt_of_lt_of_le (hin_pos v) (Finset.card_le_card hsub)
        have hv_not2c : v ∉ V2c := by
          intro hv2c
          rcases Finset.mem_biUnion.mp hv2c with ⟨i, hi, hvi⟩
          rw [Finset.mem_Icc] at hi
          exact (Finset.mem_filter.mp hvi).2.2 0 (by omega) rfl
        have hpos1 : 0 < V1.card := Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not2c⟩⟩
        have hlt1 : V1.card < n := by
          have : V1.card = n - V2c.card := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          omega
        -- Arcs from V1 to V2c in D correspond bijectively to arcs from V2c to V1 in D.converse!
        have hcut_eq : (arcsBetween D V1 (Finset.univ \ V1)).card = r'k k v := by
          rw [hV2c_eq]
          have hrev : (arcsBetween D V1 V2c).card = (arcsBetween D.converse V2c (Finset.univ \ V2c)).card := by
            apply Finset.card_bij (fun p _ => (p.2, p.1))
            · intro p hp
              simp only [arcsBetween, V1, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp ⊢
              exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
            · intro p1 _ p2 _ hEq; exact Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1
            · intro q hq
              simp only [arcsBetween, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hq
              refine ⟨(q.2, q.1), ?_, rfl⟩
              simp only [arcsBetween, V1, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and]
              exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩
          rw [hrev, arcsBetween_distLayers_eq D.converse (D.isMFree_converse hm) (by omega) (by omega) v]
          apply Finset.card_bij (fun e _ => (e.2, e.1, v))
          · intro e he
            have ⟨hprod, hadj⟩ := Finset.mem_filter.mp he
            have ⟨he1, he2⟩ := Finset.mem_product.mp hprod
            have h1 : v ∈ distLayer D (k + 1) e.1 := (distLayer_converse_mem_iff D (k + 1) e.1 v).mp he1
            have h2 : v ∈ distLayer D (k + 2) e.2 := (distLayer_converse_mem_iff D (k + 2) e.2 v).mp he2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, h1, h2⟩, rfl⟩
          · intro e1 _ e2 _ hEq
            exact Prod.ext (Prod.mk.inj (Prod.mk.inj hEq).2).1 (Prod.mk.inj hEq).1
          · intro t ht
            have ⟨htT, ht22⟩ := Finset.mem_filter.mp ht
            have ⟨hxy, h1', h2'⟩ := (Finset.mem_filter.mp htT).2
            refine ⟨(t.2.1, t.1), ?_, Prod.ext rfl (Prod.ext rfl ht22.symm)⟩
            have h1 : t.2.1 ∈ distLayer D.converse (k + 1) v :=
              (distLayer_converse_mem_iff D (k + 1) t.2.1 v).mpr (ht22 ▸ h1')
            have h2 : t.1 ∈ distLayer D.converse (k + 2) v :=
              (distLayer_converse_mem_iff D (k + 2) t.1 v).mpr (ht22 ▸ h2')
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, hxy⟩
        -- Bound rk i v and qk i v by disjoint missingBetween sets inside (V1 × V2c)
        have hr_le : ∀ i ∈ Finset.Icc k (m - 3),
            rk i v ≤ missingBetween D (distLayer D.converse (i + 2) v) (distLayer D.converse 1 v) := by
          intro i hi
          rw [Finset.mem_Icc] at hi
          unfold rk missingBetween
          apply Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1))
          · intro t ht
            have ⟨htT, ht22⟩ := Finset.mem_filter.mp ht
            have ⟨h_xy, hyz, h_xz⟩ := (Finset.mem_filter.mp htT).2
            have hx_lay : t.1 ∈ distLayer D.converse (i + 2) v :=
              (distLayer_converse_mem_iff D (i + 2) t.1 v).mpr (ht22 ▸ h_xz)
            have hy_lay : t.2.1 ∈ distLayer D.converse 1 v := by
              rw [distLayer_one]; exact D.converse.mem_outNbr.mpr (ht22 ▸ hyz)
            have hnot_xy : ¬ D.adj t.1 t.2.1 := fun hadj =>
              (Finset.mem_filter.mp h_xy).2.2 1 (by omega) ((D.hasPathLen_one_iff _ _).mpr hadj)
            have hnot_yx : ¬ D.adj t.2.1 t.1 := fun hadj =>
              hm (i + 2) (by omega) (by omega) t.1
                (D.hasPathLen_append_adj (Finset.mem_filter.mp h_xy).2.1 hadj)
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx_lay, hy_lay⟩, hnot_xy, hnot_yx⟩
          · intro t1 ht1 t2 ht2 hEq
            exact Prod.ext (Prod.mk.inj hEq).1
              (Prod.ext (Prod.mk.inj hEq).2 ((Finset.mem_filter.mp ht1).2.trans (Finset.mem_filter.mp ht2).2.symm))
        have hq_le : ∀ i ∈ Finset.Icc 1 k,
            qk i v ≤ missingBetween D (D.outNbr v) (distLayer D.converse (i + 1) v) := by
          intro i hi
          rw [Finset.mem_Icc] at hi
          unfold qk missingBetween
          apply Finset.card_le_card_of_injOn (fun t => (t.2.2, t.1))
          · intro t ht
            have ⟨htT, ht21⟩ := Finset.mem_filter.mp ht
            have ⟨h_xy, hyz, h_xz⟩ := (Finset.mem_filter.mp htT).2
            have hz_out : t.2.2 ∈ D.outNbr v := D.mem_outNbr.mpr (ht21 ▸ hyz)
            have hx_lay : t.1 ∈ distLayer D.converse (i + 1) v :=
              (distLayer_converse_mem_iff D (i + 1) t.1 v).mpr (ht21 ▸ h_xy)
            have hnot_xz : ¬ D.adj t.1 t.2.2 := fun hadj =>
              (Finset.mem_filter.mp h_xz).2.2 1 (by omega) ((D.hasPathLen_one_iff _ _).mpr hadj)
            have hnot_zx : ¬ D.adj t.2.2 t.1 := fun hadj =>
              hm (i + 3) (by omega) (by omega) t.1
                (D.hasPathLen_append_adj (D.hasPathLen_append_adj (Finset.mem_filter.mp h_xy).2.1 hyz) hadj)
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz_out, hx_lay⟩, hnot_zx, hnot_xz⟩
          · intro t1 ht1 t2 ht2 hEq
            exact Prod.ext (Prod.mk.inj hEq).2
              (Prod.ext ((Finset.mem_filter.mp ht1).2.trans (Finset.mem_filter.mp ht2).2.symm) (Prod.mk.inj hEq).1)
        let Rset := (Finset.Icc k (m - 3)).biUnion (fun i =>
          ((distLayer D.converse (i + 2) v) ×ˢ (distLayer D.converse 1 v)).filter (fun p => ¬ D.adj p.1 p.2 ∧ ¬ D.adj p.2 p.1))
        let Qset := (Finset.Icc 1 k).biUnion (fun i =>
          ((D.outNbr v) ×ˢ (distLayer D.converse (i + 1) v)).filter (fun p => ¬ D.adj p.1 p.2 ∧ ¬ D.adj p.2 p.1))
        have hR_card : Rset.card = ∑ i ∈ Finset.Icc k (m - 3), missingBetween D (distLayer D.converse (i + 2) v) (distLayer D.converse 1 v) := by
          apply Finset.card_biUnion
          intro i1 _ i2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro p h1 h2
          have h1' := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
          have h2' := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
          exact (Finset.disjoint_left.mp (distLayer_disjoint D.converse (by omega : i1 + 2 ≠ i2 + 2) v)) h1' h2'
        have hQ_card : Qset.card = ∑ i ∈ Finset.Icc 1 k, missingBetween D (D.outNbr v) (distLayer D.converse (i + 1) v) := by
          apply Finset.card_biUnion
          intro i1 _ i2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro p h1 h2
          have h1' := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
          have h2' := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
          exact (Finset.disjoint_left.mp (distLayer_disjoint D.converse (by omega : i1 + 1 ≠ i2 + 1) v)) h1' h2'
        have hRQ_disj : Disjoint Rset Qset := by
          rw [Finset.disjoint_left]; intro p hR hQ
          rcases Finset.mem_biUnion.mp hR with ⟨i1, _, hp1⟩
          rcases Finset.mem_biUnion.mp hQ with ⟨i2, hi2, hp2⟩
          rw [Finset.mem_Icc] at hi2
          have h1' := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2
          have h2' := (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).2
          exact (Finset.disjoint_left.mp (distLayer_disjoint D.converse (by omega : 1 ≠ i2 + 1) v)) h1' h2'
        have hRQ_sub : Rset ∪ Qset ⊆ (V1 ×ˢ V2c).filter (fun p => ¬ D.adj p.1 p.2 ∧ ¬ D.adj p.2 p.1) := by
          intro p hp
          rcases Finset.mem_union.mp hp with hR | hQ
          · rcases Finset.mem_biUnion.mp hR with ⟨i, hi, hp1⟩
            rw [Finset.mem_Icc] at hi
            have ⟨hprod, hna⟩ := Finset.mem_filter.mp hp1
            have ⟨hp1', hp2'⟩ := Finset.mem_product.mp hprod
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hna⟩
            · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
              rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hp1j⟩
              rw [Finset.mem_Icc] at hj
              exact (Finset.disjoint_left.mp (distLayer_disjoint D.converse (by omega : j ≠ i + 2) v)) hp1j hp1'
            · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hp2'⟩
          · rcases Finset.mem_biUnion.mp hQ with ⟨i, hi, hp2⟩
            rw [Finset.mem_Icc] at hi
            have ⟨hprod, hna⟩ := Finset.mem_filter.mp hp2
            have ⟨hp1', hp2'⟩ := Finset.mem_product.mp hprod
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hna⟩
            · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
              rcases Finset.mem_biUnion.mp hmem with ⟨j, hj, hp1j⟩
              rw [Finset.mem_Icc] at hj
              have hjm : j ≤ m - 1 := by have := hk_mem.2; omega
              have hdisj := inNbr_disjoint_distLayer_of_mfree D.converse (D.isMFree_converse hm) hj.1 hjm v
              have hp1_in : p.1 ∈ D.converse.inNbr v := by
                rw [mem_inNbr]; exact D.mem_outNbr.mp hp1'
              exact (Finset.disjoint_left.mp hdisj) hp1_in hp1j
            · exact Finset.mem_biUnion.mpr ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp2'⟩
        have htk_le : tk k v ≤ missingBetween D V1 (Finset.univ \ V1) := by
          rw [hV2c_eq]
          calc tk k v
              ≤ (∑ i ∈ Finset.Icc k (m - 3), missingBetween D (distLayer D.converse (i + 2) v) (distLayer D.converse 1 v)) +
                (∑ i ∈ Finset.Icc 1 k, missingBetween D (D.outNbr v) (distLayer D.converse (i + 1) v)) :=
                  Nat.add_le_add (Finset.sum_le_sum hr_le) (Finset.sum_le_sum hq_le)
            _ = (Rset ∪ Qset).card := by rw [Finset.card_union_of_disjoint hRQ_disj, hR_card, hQ_card]
            _ ≤ missingBetween D V1 V2c := Finset.card_le_card hRQ_sub
        apply close_from_cut V1 hpos1 hlt1
        rw [hcut_eq]; exact le_trans hcase2 htk_le

/-- **Chudnovsky–Seymour–Sullivan (`m = 3`) & Liang–Xu Theorem 1.4 (`m ≥ 4`):**
Every finite $m$-free oriented graph ($m \ge 3$) admits a feedback arc set `F` with
`(m - 2) * |F| ≤ missingPairs(D)`. -/
theorem exists_feedback_arc_set_mfree {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] {m : ℕ} (hm3 : 3 ≤ m) (hm : D.IsMFree m) :
    ∃ F : Finset (V × V), (∀ e ∈ F, D.adj e.1 e.2) ∧
      (D.deleteArcs F).IsAcyclic ∧ (m - 2) * F.card ≤ D.missingPairs := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let D' : OrientedGraph (Fin (Fintype.card V)) :=
    { adj := fun a b => D.adj (e.symm a) (e.symm b)
      loopless := fun a => D.loopless (e.symm a)
      asymm := fun h1 h2 => D.asymm h1 h2 }
  let : DecidableRel D'.adj := fun a b => inferInstanceAs (Decidable (D.adj (e.symm a) (e.symm b)))
  let iso : D.Iso D' := { toEquiv := e, map_adj' := fun a b => by simp [D'] }
  have hm' : D'.IsMFree m := by
    intro k hk1 hkm v hv
    exact hm k hk1 hkm (e.symm v) ((OrientedGraph.hasPathLen_iso_iff iso k _ _).mp (by simpa [iso] using hv))
  obtain ⟨F', hF's, hF'a, hF'b⟩ := exists_feedback_arc_set_mfree_fin m hm3 (Fintype.card V) D' hm'
  let F : Finset (V × V) := F'.image (fun p => (e.symm p.1, e.symm p.2))
  refine ⟨F, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact hF's q hq
  · intro k hk1 x hx
    have hlift : ∀ (l : ℕ) (a b : V), (D.deleteArcs F).HasPathLen l a b →
        (D'.deleteArcs F').HasPathLen l (e a) (e b) := by
      intro l
      induction l with
      | zero => intro a b h; exact congr_arg e h
      | succ l ihl =>
        rintro a b ⟨w, ⟨hadj, hnotF⟩, hw⟩
        refine ⟨e w, ⟨by simpa [D'] using hadj, fun hmem => hnotF ?_⟩, ihl w b hw⟩
        exact Finset.mem_image.mpr ⟨(e a, e w), hmem, by simp⟩
    exact hF'a k hk1 (e x) (hlift k x x hx)
  · have hmiss : D.missingPairs = D'.missingPairs := OrientedGraph.missingPairs_iso iso
    rw [hmiss]
    calc (m - 2) * F.card ≤ (m - 2) * F'.card := Nat.mul_le_mul_left _ Finset.card_image_le
      _ ≤ D'.missingPairs := hF'b

/-- **Liang–Xu Lemma 1.7 (Unconditional Pure-Kernel Proof):**
Every nonempty finite $m$-free oriented graph ($m \ge 3$) has a vertex `v` satisfying
`(m - 2) * (D.outDeg v)^2 ≤ 2 * D.missingPairs`. -/
theorem exists_vertex_outDeg_sq_le_mfree {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] {m : ℕ} (hm3 : 3 ≤ m)
    (hne : Nonempty V) (hm : D.IsMFree m) :
    ∃ v : V, (m - 2) * D.outDeg v ^ 2 ≤ 2 * D.missingPairs := by
  obtain ⟨F, _, hacyc, hFbd⟩ := exists_feedback_arc_set_mfree D hm3 hm
  obtain ⟨v, hv⟩ := feedback_arc_set_min_outDeg_sq_le D F hne hacyc
  refine ⟨v, ?_⟩
  calc (m - 2) * D.outDeg v ^ 2 ≤ (m - 2) * (2 * F.card) := Nat.mul_le_mul_left _ hv
    _ = 2 * ((m - 2) * F.card) := by ring
    _ ≤ 2 * D.missingPairs := Nat.mul_le_mul_left _ hFbd

end LiangXuFeedback

/-! ## Section 3: Huang–Peng Lemmas 2.1, 2.2 (with $m$-Free Penalty), & 2.3 Reduction -/

section HuangPengReduction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- External out-neighborhood of a set `A`: vertices outside `A` with an in-neighbor in `A`. -/
def setOutNbr (D : OrientedGraph V) [DecidableRel D.adj] (A : Finset V) : Finset V :=
  (Finset.univ \ A).filter (fun w => ∃ a ∈ A, D.adj a w)

/-- Positive-distance third neighborhood `N^{+++}(u) = N^+(N^{++}(u)) \ N^+(u)`. -/
def OrientedGraph.thirdOutNbr (D : OrientedGraph V) [DecidableRel D.adj] (u : V) : Finset V :=
  setOutNbr D (D.secondOutNbr u) \ D.outNbr u

def OrientedGraph.thirdOutDeg (D : OrientedGraph V) [DecidableRel D.adj] (u : V) : ℕ :=
  (D.thirdOutNbr u).card

/-- A finite oriented graph `D` is a `μ`-counterexample if `d^{++}(v) < μ d^+(v)` for all `v`. -/
def IsMuCounterexample (D : OrientedGraph V) [DecidableRel D.adj] (μ : ℝ) : Prop :=
  ∀ v : V, (D.secondOutDeg v : ℝ) < μ * (D.outDeg v : ℝ)

/-- **Huang–Peng Lemma 2.1 (`arXiv:2412.20234`, Lemma 2.1):**
If `D` is an arc-minimal `μ`-counterexample (with `0 ≤ μ`), then every vertex `u` satisfies
`d^{+++}(u) ≤ μ * d^{++}(u) < μ^2 * d^+(u)`. -/
theorem thirdOutDeg_le_of_arc_minimal (D : OrientedGraph V) [DecidableRel D.adj]
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hce : IsMuCounterexample D μ)
    (hmin : ∀ (D' : OrientedGraph V) [DecidableRel D'.adj],
      (∀ a b, D'.adj a b → D.adj a b) → D'.arcCount < D.arcCount → ¬ IsMuCounterexample D' μ)
    (u : V) :
    (D.thirdOutDeg u : ℝ) ≤ μ * (D.secondOutDeg u : ℝ) ∧
    (D.thirdOutDeg u : ℝ) < μ ^ 2 * (D.outDeg u : ℝ) := by
  have h1 : (D.thirdOutDeg u : ℝ) ≤ μ * (D.secondOutDeg u : ℝ) := by
    let Good (T : Finset V) : Prop :=
      T ⊆ D.secondOutNbr u ∧ ((setOutNbr D T \ D.outNbr u).card : ℝ) ≤ μ * (T.card : ℝ)
    -- Pick a subset T ⊆ N^{++}(u) satisfying Good T of maximum cardinality
    let Cands := (D.secondOutNbr u).powerset.filter (fun T => ((setOutNbr D T \ D.outNbr u).card : ℝ) ≤ μ * (T.card : ℝ))
    have hCne : Cands.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
      have h0 : setOutNbr D ∅ = ∅ := by ext w; simp [setOutNbr]
      simp [h0]
    obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image Cands Finset.card hCne
    have hTsub : T ⊆ D.secondOutNbr u := Finset.mem_powerset.mp (Finset.mem_filter.mp hTmem).1
    have hTbd : ((setOutNbr D T \ D.outNbr u).card : ℝ) ≤ μ * (T.card : ℝ) := (Finset.mem_filter.mp hTmem).2
    by_cases hTeq : T = D.secondOutNbr u
    · subst hTeq; exact hTbd
    · exfalso
      let T' := D.secondOutNbr u \ T
      have hT'ne : T'.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        apply hTeq
        exact Finset.Subset.antisymm hTsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      -- Delete all arcs from N^+(u) to T'
      let Fdel : Finset (V × V) := arcsBetween D (D.outNbr u) T'
      let D' := D.deleteArcs Fdel
      have hsubD' : ∀ a b, D'.adj a b → D.adj a b := fun _ _ h => h.1
      have harc_lt : D'.arcCount < D.arcCount := by
        obtain ⟨y, hy⟩ := hT'ne
        have hy2 : y ∈ D.secondOutNbr u := (Finset.mem_sdiff.mp hy).1
        obtain ⟨a, hua, hay⟩ := (D.mem_secondOutNbr.mp hy2).2.2
        have ha1 : a ∈ D.outNbr u := D.mem_outNbr.mpr hua
        have hmemF : (a, y) ∈ Fdel := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha1, hy⟩, hay⟩
        have hle_all : ∀ x : V, D'.outDeg x ≤ D.outDeg x := fun x =>
          Finset.card_le_card (fun z hz => D.mem_outNbr.mpr (D'.mem_outNbr.mp hz).1)
        have hlt_a : D'.outDeg a < D.outDeg a := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => D.mem_outNbr.mpr (D'.mem_outNbr.mp hz).1, fun hEq => ?_⟩
          have hy' : y ∈ D'.outNbr a := hEq ▸ D.mem_outNbr.mpr hay
          exact (D'.mem_outNbr.mp hy').2 hmemF
        exact Finset.sum_lt_sum (fun x _ => hle_all x) ⟨a, Finset.mem_univ a, hlt_a⟩
      have hnotce := hmin D' hsubD' harc_lt
      unfold IsMuCounterexample at hnotce
      push Not at hnotce
      obtain ⟨v, hv_sey⟩ := hnotce
      have hv_orig := hce v
      -- So d'+(v) < d+(v), hence v ∈ N^+(u) and N+(v) \ N'+(v) is nonempty subset of T'
      have hdiff_ne : (D.outNbr v \ D'.outNbr v).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
        have hout_eq : D'.outNbr v = D.outNbr v :=
          Finset.Subset.antisymm (fun z hz => D.mem_outNbr.mpr (D'.mem_outNbr.mp hz).1) hemp
        have hsec_sub : D'.secondOutNbr v ⊆ D.secondOutNbr v := by
          intro z hz
          have ⟨hne, hna', w, h1', h2'⟩ := D'.mem_secondOutNbr.mp hz
          refine D.mem_secondOutNbr.mpr ⟨hne, ?_, w, h1'.1, h2'.1⟩
          intro hadj
          exact hna' (D'.mem_outNbr.mp (hout_eq ▸ D.mem_outNbr.mpr hadj))
        have h1 : D'.outDeg v = D.outDeg v := congr_arg Finset.card hout_eq
        have h2 : D'.secondOutDeg v ≤ D.secondOutDeg v := Finset.card_le_card hsec_sub
        have h2R : (D'.secondOutDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ) := by exact_mod_cast h2
        rw [h1] at hv_sey
        linarith
      have hv_in_N1 : v ∈ D.outNbr u := by
        obtain ⟨y, hy⟩ := hdiff_ne
        have ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
        have hvy : D.adj v y := D.mem_outNbr.mp hy1
        have hmemF : (v, y) ∈ Fdel := by
          by_contra hnot; exact hy2 (D'.mem_outNbr.mpr ⟨hvy, hnot⟩)
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hmemF).1).1
      -- Define A, B, C as in Huang–Peng Lemma 2.1
      let AB := D.outNbr v \ D'.outNbr v
      let B := AB ∩ D'.secondOutNbr v
      let A := AB \ B
      let C := setOutNbr D AB \ (D.outNbr u ∪ T ∪ setOutNbr D T)
      have hAB_sub_T' : AB ⊆ T' := by
        intro y hy
        have ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
        have hvy : D.adj v y := D.mem_outNbr.mp hy1
        have hmemF : (v, y) ∈ Fdel := by
          by_contra hnot; exact hy2 (D'.mem_outNbr.mpr ⟨hvy, hnot⟩)
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hmemF).1).2
      have hC_sub : C ⊆ D.secondOutNbr v \ D'.secondOutNbr v := by
        intro z hz
        have ⟨hz_out, hz_not⟩ := Finset.mem_sdiff.mp hz
        have ⟨hz_notAB, y, hyAB, hyz⟩ := Finset.mem_filter.mp hz_out
        have hz_notN1 : z ∉ D.outNbr u := fun h => hz_not (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hz_notT : z ∉ T := fun h => hz_not (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hz_notNT : z ∉ setOutNbr D T := fun h => hz_not (Finset.mem_union_right _ h)
        have hvy : D.adj v y := D.mem_outNbr.mp (Finset.mem_sdiff.mp hyAB).1
        -- z ∉ D.outNbr v: since v ∈ N+(u), N+(v) ⊆ N+(u) ∪ N++(u) = N+(u) ∪ T ∪ T'
        -- Wait: if v → z, then z ∈ N+(u) (no) or z ∈ T (no) or z ∈ T', in which case (v, z) ∈ Fdel so z ∈ AB (no!)
        have hnot_vz : ¬ D.adj v z := by
          intro hvz
          have hzu_ne : z ≠ u := fun hEq => D.asymm (D.mem_outNbr.mp hv_in_N1) (hEq ▸ hvz)
          have hz2 : z ∈ D.secondOutNbr u :=
            D.mem_secondOutNbr.mpr ⟨hzu_ne, fun huz => hz_notN1 (D.mem_outNbr.mpr huz), v, D.mem_outNbr.mp hv_in_N1, hvz⟩
          have hzT' : z ∈ T' := Finset.mem_sdiff.mpr ⟨hz2, hz_notT⟩
          have hmemF : (v, z) ∈ Fdel := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv_in_N1, hzT'⟩, hvz⟩
          have hzAB : z ∈ AB := Finset.mem_sdiff.mpr ⟨D.mem_outNbr.mpr hvz, fun h => (D'.mem_outNbr.mp h).2 hmemF⟩
          exact (Finset.mem_sdiff.mp hz_notAB).2 hzAB
        have hzv_ne : z ≠ v := fun hEq => D.asymm hvy (hEq ▸ hyz)
        refine Finset.mem_sdiff.mpr ⟨D.mem_secondOutNbr.mpr ⟨hzv_ne, hnot_vz, y, hvy, hyz⟩, ?_⟩
        -- Show z ∉ D'.secondOutNbr v
        intro hz2'
        obtain ⟨_, _, w, hvw', hwz'⟩ := D'.mem_secondOutNbr.mp hz2'
        have hvw : D.adj v w := hvw'.1
        have hwz : D.adj w z := hwz'.1
        -- Where can w lie? w ∈ N'+(v) ⊆ N+(v) ⊆ N+(u) ∪ N++(u), and w ∉ T' (since (v, w) ∉ Fdel)!
        -- Wait: if w ∈ N+(u), then w → z puts z ∈ N+(u) ∪ N++(u) (no! z ∉ N+(u) and if z ∈ N++(u) then z ∈ T' since z ∉ T, so (w, z) ∈ Fdel, contradicting hwz'!)
        by_cases hwN1 : w ∈ D.outNbr u
        · have hzu_ne : z ≠ u := fun hEq => D.asymm (D.mem_outNbr.mp hwN1) (hEq ▸ hwz)
          have hz2 : z ∈ D.secondOutNbr u :=
            D.mem_secondOutNbr.mpr ⟨hzu_ne, fun huz => hz_notN1 (D.mem_outNbr.mpr huz), w, D.mem_outNbr.mp hwN1, hwz⟩
          have hzT' : z ∈ T' := Finset.mem_sdiff.mpr ⟨hz2, hz_notT⟩
          exact hwz'.2 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hwN1, hzT'⟩, hwz⟩)
        · -- w ∉ N+(u), so since u → v → w, w ∈ N++(u)! Since (v, w) ∉ Fdel, w ∉ T', so w ∈ T!
          have hwu_ne : w ≠ u := fun hEq => D.asymm (D.mem_outNbr.mp hv_in_N1) (hEq ▸ hvw)
          have hw2 : w ∈ D.secondOutNbr u :=
            D.mem_secondOutNbr.mpr ⟨hwu_ne, fun huw => hwN1 (D.mem_outNbr.mpr huw), v, D.mem_outNbr.mp hv_in_N1, hvw⟩
          have hwT : w ∈ T := by
            by_contra hw_notT
            exact hvw'.2 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv_in_N1, Finset.mem_sdiff.mpr ⟨hw2, hw_notT⟩⟩, hvw⟩)
          exact hz_notNT (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_notT⟩, w, hwT, hwz⟩)
      have hB_eq : B = D'.secondOutNbr v \ D.secondOutNbr v := by
        ext z
        simp only [B, AB, Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hz1, _⟩, hz2'⟩
          exact ⟨hz2', fun hz2 => (Finset.disjoint_left.mp (D.disjoint_outNbr_secondOutNbr v)) hz1 hz2⟩
        · rintro ⟨hz2', hz_not2⟩
          have ⟨hne, hna', w, hvw', hwz'⟩ := D'.mem_secondOutNbr.mp hz2'
          have hz1 : z ∈ D.outNbr v := by
            by_contra hnot1
            exact hz_not2 (D.mem_secondOutNbr.mpr ⟨hne, fun h => hnot1 (D.mem_outNbr.mpr h), w, hvw'.1, hwz'.1⟩)
          exact ⟨⟨hz1, fun h => hna' (D'.mem_outNbr.mp h)⟩, hz2'⟩
      -- Cardinality identity: |D.secondOutNbr v| - |D'.secondOutNbr v| = |D2 \ D'2| - |D'2 \ D2| ≥ |C| - |B|
      have hC_sub_B : (C.card : ℝ) - (B.card : ℝ) < μ * (AB.card : ℝ) := by
        have h1 : C.card ≤ (D.secondOutNbr v \ D'.secondOutNbr v).card := Finset.card_le_card hC_sub
        have h2 : (D.secondOutNbr v : Finset V).card + (D'.secondOutNbr v \ D.secondOutNbr v).card =
            (D'.secondOutNbr v).card + (D.secondOutNbr v \ D'.secondOutNbr v).card := by
          have ha := Finset.card_sdiff_add_card_inter (D.secondOutNbr v) (D'.secondOutNbr v)
          have hb := Finset.card_sdiff_add_card_inter (D'.secondOutNbr v) (D.secondOutNbr v)
          rw [Finset.inter_comm] at hb
          omega
        have h3 : D'.outDeg v + AB.card = D.outDeg v := by
          have hsub : D'.outNbr v ⊆ D.outNbr v := fun z hz => D.mem_outNbr.mpr (D'.mem_outNbr.mp hz).1
          have := Finset.card_sdiff_add_card_eq_card hsub
          unfold outDeg; dsimp only [AB]; omega
        rw [← hB_eq] at h2
        have h1R : (C.card : ℝ) ≤ ((D.secondOutNbr v \ D'.secondOutNbr v).card : ℝ) := by exact_mod_cast h1
        have h2R : (D.secondOutDeg v : ℝ) + (B.card : ℝ) =
            (D'.secondOutDeg v : ℝ) + ((D.secondOutNbr v \ D'.secondOutNbr v).card : ℝ) := by exact_mod_cast h2
        have h3R : (D'.outDeg v : ℝ) + (AB.card : ℝ) = (D.outDeg v : ℝ) := by exact_mod_cast h3
        nlinarith
      -- Now form T2 = T ∪ AB (strictly larger than T!)
      let T2 := T ∪ AB
      have hT_AB_disj : Disjoint T AB :=
        Disjoint.mono_right hAB_sub_T' disjoint_sdiff_self_right
      have hT2_sub : T2 ⊆ D.secondOutNbr u :=
        Finset.union_subset hTsub (hAB_sub_T'.trans Finset.sdiff_subset)
      -- Claim: (setOutNbr D T2 \ N+(u)) ∪ B ⊆ (setOutNbr D T \ N+(u)) ∪ C
      have hkey_sub : (setOutNbr D T2 \ D.outNbr u) ∪ B ⊆ (setOutNbr D T \ D.outNbr u) ∪ C := by
        intro y hy
        rcases Finset.mem_union.mp hy with hy1 | hyB
        · have ⟨hy_out, hy_notN1⟩ := Finset.mem_sdiff.mp hy1
          have ⟨hy_notT2, x, hxT2, hxy⟩ := Finset.mem_filter.mp hy_out
          have hy_notT : y ∉ T := fun h => (Finset.mem_sdiff.mp hy_notT2).2 (Finset.mem_union_left _ h)
          have hy_notAB : y ∉ AB := fun h => (Finset.mem_sdiff.mp hy_notT2).2 (Finset.mem_union_right _ h)
          rcases Finset.mem_union.mp hxT2 with hxT | hxAB
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_notT⟩, x, hxT, hxy⟩, hy_notN1⟩)
          · by_cases hyNT : y ∈ setOutNbr D T
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyNT, hy_notN1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_notAB⟩, x, hxAB, hxy⟩,
                 fun h => by simp [hy_notN1, hy_notT, hyNT] at h⟩)
        · -- y ∈ B: y ∈ T' and y ∈ D'.secondOutNbr v, so the middle vertex w of v → w → y in D' MUST be in T!
          have ⟨hyAB, hy2'⟩ := Finset.mem_inter.mp hyB
          have hyT' : y ∈ T' := hAB_sub_T' hyAB
          have ⟨hy2u, hy_notT⟩ := Finset.mem_sdiff.mp hyT'
          have hy_notN1 : y ∉ D.outNbr u := fun h => (Finset.disjoint_left.mp (D.disjoint_outNbr_secondOutNbr u)) h hy2u
          obtain ⟨_, _, w, hvw', hwy'⟩ := D'.mem_secondOutNbr.mp hy2'
          have hw_notN1 : w ∉ D.outNbr u := fun hw1 =>
            hwy'.2 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw1, hyT'⟩, hwy'.1⟩)
          have hwu_ne : w ≠ u := fun hEq => D.asymm (D.mem_outNbr.mp hv_in_N1) (hEq ▸ hvw'.1)
          have hw2u : w ∈ D.secondOutNbr u :=
            D.mem_secondOutNbr.mpr ⟨hwu_ne, fun h => hw_notN1 (D.mem_outNbr.mpr h), v, D.mem_outNbr.mp hv_in_N1, hvw'.1⟩
          have hwT : w ∈ T := by
            by_contra hw_notT
            exact hvw'.2 (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv_in_N1, Finset.mem_sdiff.mpr ⟨hw2u, hw_notT⟩⟩, hvw'.1⟩)
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy_notT⟩, w, hwT, hwy'.1⟩, hy_notN1⟩)
      have hB_disj : Disjoint (setOutNbr D T2 \ D.outNbr u) B := by
        rw [Finset.disjoint_left]; intro y hy1 hyB
        have hy_notT2 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy1).1).1).2
        exact hy_notT2 (Finset.mem_union_right _ (Finset.mem_inter.mp hyB).1)
      have hcard_ineq : (setOutNbr D T2 \ D.outNbr u).card + B.card ≤
          (setOutNbr D T \ D.outNbr u).card + C.card := by
        calc (setOutNbr D T2 \ D.outNbr u).card + B.card
            = ((setOutNbr D T2 \ D.outNbr u) ∪ B).card := (Finset.card_union_of_disjoint hB_disj).symm
          _ ≤ ((setOutNbr D T \ D.outNbr u) ∪ C).card := Finset.card_le_card hkey_sub
          _ ≤ (setOutNbr D T \ D.outNbr u).card + C.card := Finset.card_union_le _ _
      have hT2_card : T2.card = T.card + AB.card := Finset.card_union_of_disjoint hT_AB_disj
      have hT2_good : ((setOutNbr D T2 \ D.outNbr u).card : ℝ) ≤ μ * (T2.card : ℝ) := by
        have h1 : ((setOutNbr D T2 \ D.outNbr u).card : ℝ) + (B.card : ℝ) ≤
            ((setOutNbr D T \ D.outNbr u).card : ℝ) + (C.card : ℝ) := by exact_mod_cast hcard_ineq
        have h2 : (T2.card : ℝ) = (T.card : ℝ) + (AB.card : ℝ) := by exact_mod_cast hT2_card
        rw [h2, mul_add]
        linarith only [h1, hTbd, hC_sub_B]
      have hT2_mem : T2 ∈ Cands :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT2_sub, hT2_good⟩
      have hle_max := hTmax T2 hT2_mem
      have hAB_pos : 0 < AB.card := Finset.card_pos.mpr hdiff_ne
      omega
  refine ⟨h1, ?_⟩
  have h2 := hce u
  by_cases hμ0 : μ = 0
  · subst hμ0; simp at h2; linarith [Nat.cast_nonneg (α := ℝ) (D.secondOutDeg u)]
  · have hμpos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
    have hmul : μ * (D.secondOutDeg u : ℝ) < μ * (μ * (D.outDeg u : ℝ)) :=
      mul_lt_mul_of_pos_left h2 hμpos
    linarith

/-- **Huang–Peng Lemma 2.2 with $m$-Free Penalty (`evalMFreeF > 0`):**
If `D` is a nonempty finite $m$-free ($m \ge 3$) arc-minimal `μ`-counterexample (`0 ≤ μ ≤ 1`),
then for every `w ≥ 1` and `α ≥ 0` there exists `x : Lemma22Vec` satisfying all Lemma 2.2
inequalities AND `0 < evalMFreeF (m - 2) α x w`. -/
theorem exists_mfree_lemma22_vec (D : OrientedGraph V) [DecidableRel D.adj]
    {m : ℕ} (hm3 : 3 ≤ m) (hne : Nonempty V) (hm : D.IsMFree m)
    {μ w α : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hw1 : 1 ≤ w) (hα0 : 0 ≤ α)
    (hce : IsMuCounterexample D μ)
    (hmin : ∀ (D' : OrientedGraph V) [DecidableRel D'.adj],
      (∀ a b, D'.adj a b → D.adj a b) → D'.arcCount < D.arcCount → ¬ IsMuCounterexample D' μ) :
    ∃ x : Lemma22Vec,
      0 < x.x11 ∧
      0 ≤ x.x12 ∧ 0 ≤ x.x13 ∧ 0 ≤ x.x14 ∧
      0 ≤ x.x21 ∧ 0 ≤ x.x22 ∧ 0 ≤ x.x23 ∧ 0 ≤ x.x24 ∧
      0 ≤ x.x32 ∧ 0 ≤ x.x33 ∧ 0 ≤ x.x34 ∧
      x.d2 < μ * x.d1 ∧
      x.d3 < μ ^ 2 * x.d1 ∧
      x.x12 + x.x22 + x.x32 < μ * (x.x11 + x.x21) ∧
      x.x12 + x.x13 + x.x14 ≤ x.x21 ∧
      0 < evalMFreeF ((m - 2 : ℕ) : ℝ) α x w := by
  -- 1. Choose global out-degree minimizer u
  obtain ⟨u, _, hu_min⟩ := Finset.exists_min_image Finset.univ (fun z => D.outDeg z) Finset.univ_nonempty
  let X1 := D.outNbr u
  let X2 := D.secondOutNbr u
  let X3 := D.thirdOutNbr u
  have hX1_ne : X1.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : D.outDeg u = 0 := by change X1.card = 0; rw [hemp]; simp
    have h := hce u; rw [h0] at h; simp at h
    linarith [Nat.cast_nonneg (α := ℝ) (D.secondOutDeg u)]
  -- 2. Choose v ∈ X1 minimizing w * |N+(v) ∩ X1| + |N+(v) ∩ X2|
  obtain ⟨v, hvX1, hv_min⟩ := Finset.exists_min_image X1
    (fun z => w * ((D.outNbr z ∩ X1).card : ℝ) + ((D.outNbr z ∩ X2).card : ℝ)) hX1_ne
  -- Note: for any z ∈ X1, N+(z) ⊆ X1 ∪ X2
  have hN1_sub : ∀ z ∈ X1, D.outNbr z ⊆ X1 ∪ X2 := by
    intro z hz y hy
    have huz : D.adj u z := D.mem_outNbr.mp hz
    have hzy : D.adj z y := D.mem_outNbr.mp hy
    by_cases huy : D.adj u y
    · exact Finset.mem_union_left _ (D.mem_outNbr.mpr huy)
    · have hne : y ≠ u := fun hEq => D.asymm huz (hEq ▸ hzy)
      exact Finset.mem_union_right _ (D.mem_secondOutNbr.mpr ⟨hne, huy, z, huz, hzy⟩)
  -- Define the 11 disjoint vertex sets X_{ij}
  let V1 := D.outNbr v
  let V2 := D.secondOutNbr v
  let V3 := D.thirdOutNbr v
  let V4 := Finset.univ \ (V1 ∪ V2 ∪ V3)
  -- Pairwise disjointness of V1, V2, V3, V4 and covering univ
  have hV12 : Disjoint V1 V2 := D.disjoint_outNbr_secondOutNbr v
  have hV13 : Disjoint V1 V3 := by
    rw [Finset.disjoint_left]; intro z hz1 hz3; exact (Finset.mem_sdiff.mp hz3).2 hz1
  have hV23 : Disjoint V2 V3 := by
    rw [Finset.disjoint_left]; intro z hz2 hz3
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz3).1).1).2 hz2
  have hX12 : Disjoint X1 X2 := D.disjoint_outNbr_secondOutNbr u
  have hX13 : Disjoint X1 X3 := by
    rw [Finset.disjoint_left]; intro z hz1 hz3; exact (Finset.mem_sdiff.mp hz3).2 hz1
  have hX23 : Disjoint X2 X3 := by
    rw [Finset.disjoint_left]; intro z hz2 hz3
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz3).1).1).2 hz2
  have hpart4 : ∀ (S : Finset V), S.card =
      (S ∩ V1).card + (S ∩ V2).card + (S ∩ V3).card + (S ∩ V4).card := by
    intro S
    have h1 : Disjoint (S ∩ V1) (S ∩ V2) := hV12.mono Finset.inter_subset_right Finset.inter_subset_right
    have h2 : Disjoint ((S ∩ V1) ∪ (S ∩ V2)) (S ∩ V3) := by
      rw [Finset.disjoint_union_left]
      exact ⟨hV13.mono Finset.inter_subset_right Finset.inter_subset_right,
             hV23.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    have h3 : Disjoint (((S ∩ V1) ∪ (S ∩ V2)) ∪ (S ∩ V3)) (S ∩ V4) := by
      rw [Finset.disjoint_left]; intro z hL hR
      have hnot := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hR).2).2
      rcases Finset.mem_union.mp hL with h12 | h3'
      · rcases Finset.mem_union.mp h12 with h1' | h2'
        · exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp h1').2))
        · exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mp h2').2))
      · exact hnot (Finset.mem_union_right _ (Finset.mem_inter.mp h3').2)
    have hun : (((S ∩ V1) ∪ (S ∩ V2)) ∪ (S ∩ V3)) ∪ (S ∩ V4) = S := by
      ext z; simp only [V4, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases h1' : z ∈ V1 <;> by_cases h2' : z ∈ V2 <;> by_cases h3' : z ∈ V3 <;> tauto
    conv_lhs => rw [← hun]
    rw [Finset.card_union_of_disjoint h3, Finset.card_union_of_disjoint h2,
        Finset.card_union_of_disjoint h1]
  let X11 := X1 ∩ V1; let X12 := X1 ∩ V2; let X13 := X1 ∩ V3; let X14 := X1 ∩ V4
  let X21 := X2 ∩ V1; let X22 := X2 ∩ V2; let X23 := X2 ∩ V3; let X24 := X2 ∩ V4
  let X32 := X3 ∩ V2; let X33 := X3 ∩ V3; let X34 := X3 ∩ V4
  have hX31_empty : X3 ∩ V1 = ∅ := by
    ext z; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
    rintro ⟨hz3, hz1⟩
    rcases Finset.mem_union.mp (hN1_sub v hvX1 hz1) with h1 | h2
    · exact (Finset.disjoint_left.mp hX13) h1 hz3
    · exact (Finset.disjoint_left.mp hX23) h2 hz3
  have hV1_eq : V1 = X11 ∪ X21 := by
    ext z; simp only [X11, X21, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hz; rcases Finset.mem_union.mp (hN1_sub v hvX1 hz) with h1 | h2
      · exact Or.inl ⟨h1, hz⟩
      · exact Or.inr ⟨h2, hz⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hV2_eq : V2 = X12 ∪ X22 ∪ X32 := by
    ext z; simp only [X12, X22, X32, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hz
      obtain ⟨_, _, a, hva, haz⟩ := D.mem_secondOutNbr.mp hz
      have ha12 := hN1_sub v hvX1 (D.mem_outNbr.mpr hva)
      rcases Finset.mem_union.mp ha12 with ha1 | ha2
      · rcases Finset.mem_union.mp (hN1_sub a ha1 (D.mem_outNbr.mpr haz)) with hz1 | hz2
        · exact Or.inl (Or.inl ⟨hz1, hz⟩)
        · exact Or.inl (Or.inr ⟨hz2, hz⟩)
      · by_cases hz1 : z ∈ X1
        · exact Or.inl (Or.inl ⟨hz1, hz⟩)
        · by_cases hz2 : z ∈ X2
          · exact Or.inl (Or.inr ⟨hz2, hz⟩)
          · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz2⟩, a, ha2, haz⟩, hz1⟩, hz⟩
    · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
  -- Cardinality equations for d1, d2, d3, d+(v), d++(v)
  have hd1_nat : D.outDeg u = X11.card + X12.card + X13.card + X14.card := hpart4 X1
  have hd2_nat : D.secondOutDeg u = X21.card + X22.card + X23.card + X24.card := hpart4 X2
  have hd3_nat : D.thirdOutDeg u = X32.card + X33.card + X34.card := by
    change X3.card = X32.card + X33.card + X34.card
    have h := hpart4 X3; rw [hX31_empty] at h; simpa [X32, X33, X34] using h
  have hdv_nat : D.outDeg v = X11.card + X21.card := by
    change V1.card = X11.card + X21.card
    rw [hV1_eq, Finset.card_union_of_disjoint (hX12.mono Finset.inter_subset_left Finset.inter_subset_left)]
  have hdv2_nat : D.secondOutDeg v = X12.card + X22.card + X32.card := by
    change V2.card = X12.card + X22.card + X32.card
    rw [hV2_eq]
    have d1 : Disjoint X12 X22 := hX12.mono Finset.inter_subset_left Finset.inter_subset_left
    have d2 : Disjoint (X12 ∪ X22) X32 := by
      rw [Finset.disjoint_union_left]
      exact ⟨hX13.mono Finset.inter_subset_left Finset.inter_subset_left,
             hX23.mono Finset.inter_subset_left Finset.inter_subset_left⟩
    rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1]
  -- X11 is nonempty: else X21 = V1 implies d++(u) ≥ d+(v) ≥ d+(u) ≥ μ d+(u), contradicting hce u
  have hX11_pos : 0 < X11.card := by
    by_contra h0
    have hX11_0 : X11.card = 0 := by omega
    have hge : D.outDeg u ≤ D.secondOutDeg u := by
      have := hu_min v (Finset.mem_univ v)
      omega
    have hce_u := hce u
    have hgeR : (D.outDeg u : ℝ) ≤ (D.secondOutDeg u : ℝ) := by exact_mod_cast hge
    have hd1_pos : (0 : ℝ) < (D.outDeg u : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr hX1_ne)
    nlinarith
  let vec : Lemma22Vec :=
    { x11 := X11.card, x12 := X12.card, x13 := X13.card, x14 := X14.card,
      x21 := X21.card, x22 := X22.card, x23 := X23.card, x24 := X24.card,
      x32 := X32.card, x33 := X33.card, x34 := X34.card }
  -- Double count e(Y, V) where Y = X11 ∪ X12 ∪ X21 ∪ X22, tracking t = missingPairs(D[X11])!
  let t : ℕ := (D.induced X11).missingPairs
  let Y : Finset V := X11 ∪ X12 ∪ X21 ∪ X22
  have hY_disj_12 : Disjoint X11 X12 := hV12.mono Finset.inter_subset_right Finset.inter_subset_right
  have hY_disj_12_21 : Disjoint (X11 ∪ X12) X21 := by
    rw [Finset.disjoint_union_left]
    exact ⟨hX12.mono Finset.inter_subset_left Finset.inter_subset_left,
           hX12.mono Finset.inter_subset_left Finset.inter_subset_left⟩
  have hY_disj_all : Disjoint (X11 ∪ X12 ∪ X21) X22 := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    exact ⟨⟨hX12.mono Finset.inter_subset_left Finset.inter_subset_left,
            hX12.mono Finset.inter_subset_left Finset.inter_subset_left⟩,
           hV12.mono Finset.inter_subset_right Finset.inter_subset_right⟩
  have hY_card : Y.card = X11.card + X12.card + X21.card + X22.card := by
    simp only [Y, Finset.card_union_of_disjoint hY_disj_all, Finset.card_union_of_disjoint hY_disj_12_21,
      Finset.card_union_of_disjoint hY_disj_12]
  -- Lower bound on ∑_{y ∈ Y} d+(y)
  have hlow_rest : (((X12.card + X21.card + X22.card) * D.outDeg u : ℕ) : ℝ) ≤
      ∑ y ∈ X12 ∪ X21 ∪ X22, (D.outDeg y : ℝ) := by
    have hdisjA : Disjoint X12 X21 := hX12.mono Finset.inter_subset_left Finset.inter_subset_left
    have hdisjB : Disjoint (X12 ∪ X21) X22 := by
      rw [Finset.disjoint_union_left]
      exact ⟨hX12.mono Finset.inter_subset_left Finset.inter_subset_left,
             hV12.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    have hc : (X12 ∪ X21 ∪ X22).card = X12.card + X21.card + X22.card := by
      rw [Finset.card_union_of_disjoint hdisjB, Finset.card_union_of_disjoint hdisjA]
    have hnat : (X12.card + X21.card + X22.card) * D.outDeg u ≤ ∑ y ∈ X12 ∪ X21 ∪ X22, D.outDeg y := by
      calc (X12.card + X21.card + X22.card) * D.outDeg u
          = ∑ _y ∈ X12 ∪ X21 ∪ X22, D.outDeg u := by rw [Finset.sum_const, hc, smul_eq_mul]
        _ ≤ ∑ y ∈ X12 ∪ X21 ∪ X22, D.outDeg y := Finset.sum_le_sum (fun y _ => hu_min y (Finset.mem_univ y))
    exact_mod_cast hnat
  have hlow_X11 : (w * (X11.card : ℝ) + (X21.card : ℝ)) * (X11.card : ℝ) -
      (w - 1) * ((X11.card : ℝ) ^ 2 / 2 - (t : ℝ) + (X11.card : ℝ) * (X12.card : ℝ)) ≤
      ∑ y ∈ X11, (D.outDeg y : ℝ) := by
    -- For each y ∈ X11, d+(y) ≥ w*x11 + x21 - (w - 1)*|N+(y) ∩ X1|
    have hper : ∀ y ∈ X11,
        (w * (X11.card : ℝ) + (X21.card : ℝ)) - (w - 1) * ((D.outNbr y ∩ X1).card : ℝ) ≤ (D.outDeg y : ℝ) := by
      intro y hy
      have hyX1 : y ∈ X1 := (Finset.mem_inter.mp hy).1
      have hmin_y := hv_min y hyX1
      have hdy_split : D.outDeg y = (D.outNbr y ∩ X1).card + (D.outNbr y ∩ X2).card := by
        unfold outDeg
        rw [← Finset.card_union_of_disjoint (hX12.mono Finset.inter_subset_right Finset.inter_subset_right),
            ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hN1_sub y hyX1)]
      have hdyR : (D.outDeg y : ℝ) = ((D.outNbr y ∩ X1).card : ℝ) + ((D.outNbr y ∩ X2).card : ℝ) := by
        exact_mod_cast hdy_split
      have hv1 : (D.outNbr v ∩ X1).card = X11.card := by rw [Finset.inter_comm]
      have hv2 : (D.outNbr v ∩ X2).card = X21.card := by rw [Finset.inter_comm]
      rw [hv1, hv2] at hmin_y
      linarith
    have hsum1 := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum1
    -- Bound ∑_{y ∈ X11} |N+(y) ∩ X1| ≤ (x11^2 / 2 - t) + x11 * x12
    have hX11_in_X1 : ∀ y ∈ X11, D.outNbr y ∩ X1 ⊆ (D.outNbr y ∩ X11) ∪ X12 := by
      intro y hy z hz
      have ⟨hzy, hzX1⟩ := Finset.mem_inter.mp hz
      have hvy : D.adj v y := D.mem_outNbr.mp (Finset.mem_inter.mp hy).2
      have hyz : D.adj y z := D.mem_outNbr.mp hzy
      by_cases hvz : D.adj v z
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzy, Finset.mem_inter.mpr ⟨hzX1, D.mem_outNbr.mpr hvz⟩⟩)
      · have hne : z ≠ v := fun hEq => D.asymm hvy (hEq ▸ hyz)
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzX1, D.mem_secondOutNbr.mpr ⟨hne, hvz, y, hvy, hyz⟩⟩)
    have hsum_X11_internal : ∑ y ∈ X11, (D.outNbr y ∩ X11).card = (D.induced X11).arcCount := by
      unfold arcCount outDeg
      rw [← Finset.sum_attach X11]
      apply Finset.sum_congr rfl; intro y _
      apply Finset.card_bij (fun z hz => (⟨z, (Finset.mem_inter.mp hz).2⟩ : X11))
      · intro z hz
        exact (D.induced X11).mem_outNbr.mpr (D.mem_outNbr.mp (Finset.mem_inter.mp hz).1)
      · intro z1 _ z2 _ hEq; exact congr_arg Subtype.val hEq
      · intro z hz
        exact ⟨z.1, Finset.mem_inter.mpr ⟨D.mem_outNbr.mpr ((D.induced X11).mem_outNbr.mp hz), z.2⟩, rfl⟩
    have hX11_arcs : 2 * ((D.induced X11).arcCount + t) = X11.card * (X11.card - 1) := by
      simpa [t, Fintype.card_coe] using (D.induced X11).two_mul_arcCount_add_missingPairs
    have hsum_X1_le : (∑ y ∈ X11, ((D.outNbr y ∩ X1).card : ℝ)) ≤
        (X11.card : ℝ) ^ 2 / 2 - (t : ℝ) + (X11.card : ℝ) * (X12.card : ℝ) := by
      have hnat_le : ∑ y ∈ X11, (D.outNbr y ∩ X1).card ≤
          (D.induced X11).arcCount + X11.card * X12.card := by
        calc ∑ y ∈ X11, (D.outNbr y ∩ X1).card
            ≤ ∑ y ∈ X11, ((D.outNbr y ∩ X11).card + X12.card) :=
                Finset.sum_le_sum fun y hy => (Finset.card_le_card (hX11_in_X1 y hy)).trans (Finset.card_union_le _ _)
          _ = (∑ y ∈ X11, (D.outNbr y ∩ X11).card) + ∑ _y ∈ X11, X12.card := Finset.sum_add_distrib
          _ = (D.induced X11).arcCount + X11.card * X12.card := by rw [hsum_X11_internal, Finset.sum_const, smul_eq_mul]
      have h1 : (∑ y ∈ X11, ((D.outNbr y ∩ X1).card : ℝ)) ≤
          ((D.induced X11).arcCount : ℝ) + (X11.card : ℝ) * (X12.card : ℝ) := by exact_mod_cast hnat_le
      have h2 : 2 * (((D.induced X11).arcCount : ℝ) + (t : ℝ)) ≤ (X11.card : ℝ) ^ 2 := by
        have hle : X11.card * (X11.card - 1) ≤ X11.card * X11.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have hleR : (2 * ((D.induced X11).arcCount + t) : ℝ) ≤ ((X11.card * X11.card : ℕ) : ℝ) := by
          exact_mod_cast (hX11_arcs.le.trans hle)
        push_cast at hleR; linarith
      linarith
    have hw_sub : 0 ≤ w - 1 := by linarith
    nlinarith
  -- Upper bound on ∑_{y ∈ Y} d+(y) = e(Y, Y) + e(Y, V \ Y)
  have hY_internal_lt : (∑ y ∈ Y, ((D.outNbr y ∩ Y).card : ℝ)) < (Y.card : ℝ) ^ 2 / 2 - (t : ℝ) := by
    have hsum_Y : ∑ y ∈ Y, (D.outNbr y ∩ Y).card = (D.induced Y).arcCount := by
      unfold arcCount outDeg
      rw [← Finset.sum_attach Y]
      apply Finset.sum_congr rfl; intro y _
      apply Finset.card_bij (fun z hz => (⟨z, (Finset.mem_inter.mp hz).2⟩ : Y))
      · intro z hz
        exact (D.induced Y).mem_outNbr.mpr (D.mem_outNbr.mp (Finset.mem_inter.mp hz).1)
      · intro z1 _ z2 _ hEq; exact congr_arg Subtype.val hEq
      · intro z hz
        exact ⟨z.1, Finset.mem_inter.mpr ⟨D.mem_outNbr.mpr ((D.induced Y).mem_outNbr.mp hz), z.2⟩, rfl⟩
    have hY_arcs := (D.induced Y).two_mul_arcCount_add_missingPairs
    simp only [Fintype.card_coe] at hY_arcs
    have ht_le_Y : t ≤ (D.induced Y).missingPairs := by
      have hsub : X11 ⊆ Y := fun z hz =>
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
      have h2 : 2 * t ≤ 2 * (D.induced Y).missingPairs := by
        rw [(D.induced X11).two_mul_missingPairs, (D.induced Y).two_mul_missingPairs]
        apply Finset.card_le_card_of_injOn (fun p : X11 × X11 => (⟨p.1.1, hsub p.1.2⟩, ⟨p.2.1, hsub p.2.2⟩))
        · intro p hp
          have hp' := (Finset.mem_filter.mp hp).2
          dsimp only
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => hp'.1 (Subtype.ext (congr_arg (Subtype.val : Y → V) h)), hp'.2.1, hp'.2.2⟩
        · intro p1 _ p2 _ hEq
          have h1 := congr_arg Subtype.val (Prod.mk.inj hEq).1
          have h2 := congr_arg Subtype.val (Prod.mk.inj hEq).2
          exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      omega
    have hY_pos : 1 ≤ Y.card := by omega
    have hstrict : Y.card * (Y.card - 1) < Y.card * Y.card := by
      have : Y.card - 1 < Y.card := by omega
      exact Nat.mul_lt_mul_of_pos_left this (by omega)
    have hnat_lt : 2 * ((D.induced Y).arcCount + t) < Y.card * Y.card := by omega
    have hR : (2 * ((D.induced Y).arcCount + t) : ℝ) < ((Y.card * Y.card : ℕ) : ℝ) := by exact_mod_cast hnat_lt
    have hsumR : (∑ y ∈ Y, ((D.outNbr y ∩ Y).card : ℝ)) = ((D.induced Y).arcCount : ℝ) := by
      exact_mod_cast hsum_Y
    push_cast at hR
    linarith
  -- Outgoing arcs from each part of Y into V \ Y
  have hout_X11 : ∀ y ∈ X11, D.outNbr y \ Y = ∅ := by
    intro y hy
    ext z; simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
    intro hzy
    have hyX1 := (Finset.mem_inter.mp hy).1
    have hvy := D.mem_outNbr.mp (Finset.mem_inter.mp hy).2
    have hyz := D.mem_outNbr.mp hzy
    have hz12 : z ∈ X1 ∪ X2 := hN1_sub y hyX1 hzy
    have hzV12 : z ∈ V1 ∪ V2 := by
      by_cases hvz : D.adj v z
      · exact Finset.mem_union_left _ (D.mem_outNbr.mpr hvz)
      · exact Finset.mem_union_right _ (D.mem_secondOutNbr.mpr ⟨fun h => D.asymm hvy (h ▸ hyz), hvz, y, hvy, hyz⟩)
    rcases Finset.mem_union.mp hz12 with hz1 | hz2 <;> rcases Finset.mem_union.mp hzV12 with hV1 | hV2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz1, hV1⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz1, hV2⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz2, hV1⟩))
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz2, hV2⟩)
  have hout_X21 : ∀ y ∈ X21, D.outNbr y \ Y ⊆ X32 := by
    intro y hy z hz
    have ⟨hzy, hz_notY⟩ := Finset.mem_sdiff.mp hz
    have hyX2 := (Finset.mem_inter.mp hy).1
    have hvy := D.mem_outNbr.mp (Finset.mem_inter.mp hy).2
    have hyz := D.mem_outNbr.mp hzy
    have hzV12 : z ∈ V1 ∪ V2 := by
      by_cases hvz : D.adj v z
      · exact Finset.mem_union_left _ (D.mem_outNbr.mpr hvz)
      · exact Finset.mem_union_right _ (D.mem_secondOutNbr.mpr ⟨fun h => D.asymm hvy (h ▸ hyz), hvz, y, hvy, hyz⟩)
    have hz_notX1 : z ∉ X1 := fun hz1 => by
      rcases Finset.mem_union.mp hzV12 with hV1 | hV2
      · exact hz_notY (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz1, hV1⟩))))
      · exact hz_notY (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz1, hV2⟩))))
    have hz_notX2 : z ∉ X2 := fun hz2 => by
      rcases Finset.mem_union.mp hzV12 with hV1 | hV2
      · exact hz_notY (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz2, hV1⟩)))
      · exact hz_notY (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz2, hV2⟩))
    have hzX3 : z ∈ X3 := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_notX2⟩, y, hyX2, hyz⟩, hz_notX1⟩
    rcases Finset.mem_union.mp hzV12 with hV1 | hV2
    · exfalso; have : z ∈ X3 ∩ V1 := Finset.mem_inter.mpr ⟨hzX3, hV1⟩; rw [hX31_empty] at this; exact Finset.notMem_empty z this
    · exact Finset.mem_inter.mpr ⟨hzX3, hV2⟩
  have hout_X12 : ∀ y ∈ X12, D.outNbr y \ Y ⊆ X13 ∪ X23 := by
    intro y hy z hz
    have ⟨hzy, hz_notY⟩ := Finset.mem_sdiff.mp hz
    have hyX1 := (Finset.mem_inter.mp hy).1
    have hyV2 := (Finset.mem_inter.mp hy).2
    have hyz := D.mem_outNbr.mp hzy
    have hz12 : z ∈ X1 ∪ X2 := hN1_sub y hyX1 hzy
    have hz_notV1 : z ∉ V1 := fun hV1 => by
      rcases Finset.mem_union.mp hz12 with hz1 | hz2
      · exact hz_notY (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz1, hV1⟩))))
      · exact hz_notY (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz2, hV1⟩)))
    have hz_notV2 : z ∉ V2 := fun hV2 => by
      rcases Finset.mem_union.mp hz12 with hz1 | hz2
      · exact hz_notY (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz1, hV2⟩))))
      · exact hz_notY (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz2, hV2⟩))
    have hzV3 : z ∈ V3 := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_notV2⟩, y, hyV2, hyz⟩, hz_notV1⟩
    rcases Finset.mem_union.mp hz12 with hz1 | hz2
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz1, hzV3⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz2, hzV3⟩)
  have hout_X22 : ∀ y ∈ X22, D.outNbr y \ Y ⊆ X32 ∪ X13 ∪ X23 ∪ X33 := by
    intro y hy z hz
    have ⟨hzy, hz_notY⟩ := Finset.mem_sdiff.mp hz
    have hyX2 := (Finset.mem_inter.mp hy).1
    have hyV2 := (Finset.mem_inter.mp hy).2
    have hyz := D.mem_outNbr.mp hzy
    have hzX : z ∈ X1 ∪ X2 ∪ X3 := by
      by_cases h1 : z ∈ X1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · by_cases h2 : z ∈ X2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, h2⟩, y, hyX2, hyz⟩, h1⟩)
    have hzV : z ∈ V1 ∪ V2 ∪ V3 := by
      by_cases h1 : z ∈ V1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
      · by_cases h2 : z ∈ V2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, h2⟩, y, hyV2, hyz⟩, h1⟩)
    rcases Finset.mem_union.mp hzX with hX12' | hz3 <;> rcases Finset.mem_union.mp hzV with hV12' | hV3
    · exfalso
      rcases Finset.mem_union.mp hX12' with hz1 | hz2 <;> rcases Finset.mem_union.mp hV12' with hV1 | hV2
      · exact hz_notY (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz1, hV1⟩))))
      · exact hz_notY (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz1, hV2⟩))))
      · exact hz_notY (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz2, hV1⟩)))
      · exact hz_notY (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz2, hV2⟩))
    · rcases Finset.mem_union.mp hX12' with hz1 | hz2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz1, hV3⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz2, hV3⟩))
    · rcases Finset.mem_union.mp hV12' with hV1 | hV2
      · exfalso; have : z ∈ X3 ∩ V1 := Finset.mem_inter.mpr ⟨hz3, hV1⟩; rw [hX31_empty] at this; exact Finset.notMem_empty z this
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz3, hV2⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz3, hV3⟩)
  -- Sum the upper bound over Y
  have hup_ext : ∑ y ∈ Y, ((D.outNbr y \ Y).card : ℝ) ≤
      (X21.card : ℝ) * (X32.card : ℝ) +
      (X12.card : ℝ) * ((X13.card : ℝ) + (X23.card : ℝ)) +
      (X22.card : ℝ) * ((X32.card : ℝ) + (X13.card : ℝ) + (X23.card : ℝ) + (X33.card : ℝ)) := by
    have hnat : ∑ y ∈ Y, (D.outNbr y \ Y).card ≤
        X21.card * X32.card + X12.card * (X13.card + X23.card) +
        X22.card * (X32.card + X13.card + X23.card + X33.card) := by
      have hsplit_sum : ∑ y ∈ Y, (D.outNbr y \ Y).card =
          (∑ y ∈ X11, (D.outNbr y \ Y).card) + (∑ y ∈ X12, (D.outNbr y \ Y).card) +
          (∑ y ∈ X21, (D.outNbr y \ Y).card) + (∑ y ∈ X22, (D.outNbr y \ Y).card) := by
        change ∑ y ∈ X11 ∪ X12 ∪ X21 ∪ X22, (D.outNbr y \ Y).card = _
        rw [Finset.sum_union hY_disj_all, Finset.sum_union hY_disj_12_21, Finset.sum_union hY_disj_12]
      have s11 : ∑ y ∈ X11, (D.outNbr y \ Y).card = 0 :=
        Finset.sum_eq_zero fun y hy => by rw [hout_X11 y hy]; simp
      have s21 : ∑ y ∈ X21, (D.outNbr y \ Y).card ≤ X21.card * X32.card := by
        calc ∑ y ∈ X21, (D.outNbr y \ Y).card ≤ ∑ _y ∈ X21, X32.card :=
              Finset.sum_le_sum fun y hy => Finset.card_le_card (hout_X21 y hy)
          _ = X21.card * X32.card := by rw [Finset.sum_const, smul_eq_mul]
      have s12 : ∑ y ∈ X12, (D.outNbr y \ Y).card ≤ X12.card * (X13.card + X23.card) := by
        calc ∑ y ∈ X12, (D.outNbr y \ Y).card ≤ ∑ _y ∈ X12, (X13.card + X23.card) :=
              Finset.sum_le_sum fun y hy => (Finset.card_le_card (hout_X12 y hy)).trans (Finset.card_union_le _ _)
          _ = X12.card * (X13.card + X23.card) := by rw [Finset.sum_const, smul_eq_mul]
      have s22 : ∑ y ∈ X22, (D.outNbr y \ Y).card ≤ X22.card * (X32.card + X13.card + X23.card + X33.card) := by
        calc ∑ y ∈ X22, (D.outNbr y \ Y).card ≤ ∑ _y ∈ X22, (X32.card + X13.card + X23.card + X33.card) :=
              Finset.sum_le_sum fun y hy => by
                have h1 := Finset.card_le_card (hout_X22 y hy)
                have h2 := Finset.card_union_le (X32 ∪ X13 ∪ X23) X33
                have h3 := Finset.card_union_le (X32 ∪ X13) X23
                have h4 := Finset.card_union_le X32 X13
                omega
          _ = X22.card * (X32.card + X13.card + X23.card + X33.card) := by rw [Finset.sum_const, smul_eq_mul]
      omega
    exact_mod_cast hnat
  -- Combine lower and upper bounds on ∑_{y ∈ Y} d+(y) to get evalLemma22F vec w - w * t > 0
  have hF_pen : 0 < evalLemma22F vec w - w * (t : ℝ) := by
    have hsplit_Y : ∑ y ∈ Y, (D.outDeg y : ℝ) =
        (∑ y ∈ Y, ((D.outNbr y ∩ Y).card : ℝ)) + (∑ y ∈ Y, ((D.outNbr y \ Y).card : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _
      have := Finset.card_sdiff_add_card_inter (D.outNbr y) Y
      have hR : ((D.outNbr y \ Y).card : ℝ) + ((D.outNbr y ∩ Y).card : ℝ) = (D.outDeg y : ℝ) := by
        exact_mod_cast this
      linarith
    have hsplit_low : ∑ y ∈ Y, (D.outDeg y : ℝ) =
        (∑ y ∈ X11, (D.outDeg y : ℝ)) + (∑ y ∈ X12 ∪ X21 ∪ X22, (D.outDeg y : ℝ)) := by
      have hdisj : Disjoint X11 (X12 ∪ X21 ∪ X22) := by
        rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨hY_disj_12, hX12.mono Finset.inter_subset_left Finset.inter_subset_left⟩,
               hX12.mono Finset.inter_subset_left Finset.inter_subset_left⟩
      have hYeq : Y = X11 ∪ (X12 ∪ X21 ∪ X22) := by simp only [Y, Finset.union_assoc]
      rw [hYeq, Finset.sum_union hdisj]
    have hY_cardR : (Y.card : ℝ) = vec.x11 + vec.x12 + vec.x21 + vec.x22 := by
      dsimp only [vec]; exact_mod_cast hY_card
    have hd1R : (D.outDeg u : ℝ) = vec.x11 + vec.x12 + vec.x13 + vec.x14 := by
      dsimp only [vec]; exact_mod_cast hd1_nat
    have hlow_comb :
        (vec.x12 + vec.x21 + vec.x22) * (vec.x11 + vec.x12 + vec.x13 + vec.x14) +
        (w * vec.x11 + vec.x21) * vec.x11 - (w - 1) * (vec.x11 ^ 2 / 2 - (t : ℝ) + vec.x11 * vec.x12) <
        (vec.x11 + vec.x12 + vec.x21 + vec.x22) ^ 2 / 2 - (t : ℝ) +
        vec.x21 * vec.x32 + vec.x12 * (vec.x13 + vec.x23) +
        vec.x22 * (vec.x32 + vec.x13 + vec.x23 + vec.x33) := by
      rw [← hY_cardR]
      have hlow_rest' : (vec.x12 + vec.x21 + vec.x22) * (vec.x11 + vec.x12 + vec.x13 + vec.x14) ≤
          ∑ y ∈ X12 ∪ X21 ∪ X22, (D.outDeg y : ℝ) := by
        rw [← hd1R]; push_cast at hlow_rest; simpa [vec] using hlow_rest
      linarith
    have hid : evalLemma22F vec w - w * (t : ℝ) =
        ((vec.x11 + vec.x12 + vec.x21 + vec.x22) ^ 2 / 2 - (t : ℝ) +
          vec.x21 * vec.x32 + vec.x12 * (vec.x13 + vec.x23) +
          vec.x22 * (vec.x32 + vec.x13 + vec.x23 + vec.x33)) -
        ((vec.x12 + vec.x21 + vec.x22) * (vec.x11 + vec.x12 + vec.x13 + vec.x14) +
          (w * vec.x11 + vec.x21) * vec.x11 - (w - 1) * (vec.x11 ^ 2 / 2 - (t : ℝ) + vec.x11 * vec.x12)) := by
      unfold evalLemma22F; ring
    linarith
  -- Apply Lemma `internal_outDeg_concentration_X11`, Liang–Xu Lemma 1.7, and `max_sq_ge_tangent`!
  have hconc : ∀ y ∈ X11,
      w * ((X11.card : ℝ) - (X12.card : ℝ)) - (X22.card : ℝ) ≤ w * ((D.outNbr y ∩ X11).card : ℝ) := by
    intro y hy
    have hconc0 := internal_outDeg_concentration_X11 D u v (by linarith : 0 < w)
      (fun z hz => by simpa [X1, X2] using hv_min z hz) y (by simpa [X11, X1, V1] using hy)
    simpa [X11, X12, X22, X1, X2, V1, V2, Finset.inter_comm] using hconc0
  have hX11_ne : Nonempty X11 := ⟨⟨(Finset.card_pos.mp hX11_pos).choose, (Finset.card_pos.mp hX11_pos).choose_spec⟩⟩
  obtain ⟨y0, hy0_bd⟩ := exists_vertex_outDeg_sq_le_mfree (D.induced X11) hm3 hX11_ne (D.isMFree_induced X11 hm)
  have hy0_deg : (D.induced X11).outDeg y0 = (D.outNbr y0.1 ∩ X11).card := by
    unfold outDeg
    apply Finset.card_bij (fun z _ => z.1)
    · intro z hz
      exact Finset.mem_inter.mpr ⟨D.mem_outNbr.mpr ((D.induced X11).mem_outNbr.mp hz), z.2⟩
    · intro z1 _ z2 _ hEq; exact Subtype.ext hEq
    · intro z hz
      have ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
      exact ⟨⟨z, hz2⟩, (D.induced X11).mem_outNbr.mpr (D.mem_outNbr.mp hz1), rfl⟩
  let L : ℝ := vec.x11 - vec.x12 - vec.x22 / w
  have hw_pos : 0 < w := by linarith
  have hL_le : max 0 L ≤ ((D.outNbr y0.1 ∩ X11).card : ℝ) := by
    apply max_le (Nat.cast_nonneg _)
    have h1 := hconc y0.1 y0.2
    have h2 : w * L = w * ((X11.card : ℝ) - (X12.card : ℝ)) - (X22.card : ℝ) := by
      dsimp only [L, vec]; field_simp [hw_pos.ne']
    have hle : w * L ≤ w * ((D.outNbr y0.1 ∩ X11).card : ℝ) := by linarith only [h1, h2]
    exact le_of_mul_le_mul_left hle hw_pos
  have hK_nonneg : (0 : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have htan := max_sq_ge_tangent (L := L) hα0 (show (0 : ℝ) < vec.x11 by dsimp [vec]; exact_mod_cast hX11_pos)
  have ht_ge : ((m - 2 : ℕ) : ℝ) / 2 * (2 * (α * vec.x11) * L - (α * vec.x11) ^ 2) ≤ (t : ℝ) := by
    have hsq : max 0 L ^ 2 ≤ (((D.outNbr y0.1 ∩ X11).card : ℝ)) ^ 2 := by
      have h0 : 0 ≤ max 0 L := le_max_left 0 L
      exact sq_le_sq' (by linarith only [h0, hL_le]) hL_le
    have hy0R : ((m - 2 : ℕ) : ℝ) * (((D.outNbr y0.1 ∩ X11).card : ℝ)) ^ 2 ≤ 2 * (t : ℝ) := by
      rw [hy0_deg] at hy0_bd
      exact_mod_cast hy0_bd
    have hmax_bd : ((m - 2 : ℕ) : ℝ) / 2 * max 0 L ^ 2 ≤ (t : ℝ) := by
      have hmul1 := mul_le_mul_of_nonneg_left hsq hK_nonneg
      linarith only [hmul1, hy0R]
    have hmul := mul_le_mul_of_nonneg_left htan (by positivity : (0 : ℝ) ≤ ((m - 2 : ℕ) : ℝ) / 2)
    linarith only [hmul, hmax_bd]
  have hFM_pos : 0 < evalMFreeF ((m - 2 : ℕ) : ℝ) α vec w := by
    rw [evalMFreeF_eq_of_w_ne_zero _ _ _ hw_pos.ne']
    have hrew : 2 * α * vec.x11 * (vec.x11 - vec.x12 - vec.x22 / w) - (α * vec.x11) ^ 2 =
        2 * (α * vec.x11) * L - (α * vec.x11) ^ 2 := by dsimp only [L]; ring
    rw [hrew]
    have hwt : w * ((m - 2 : ℕ) : ℝ) / 2 * (2 * (α * vec.x11) * L - (α * vec.x11) ^ 2) ≤ w * (t : ℝ) := by
      have := mul_le_mul_of_nonneg_left ht_ge hw_pos.le
      linarith
    linarith
  -- Package all inequalities!
  have hd3_lt := (thirdOutDeg_le_of_arc_minimal D hμ0 hce hmin u).2
  have hd2_lt := hce u
  have hdv2_lt := hce v
  have hdv_ge : D.outDeg u ≤ D.outDeg v := hu_min v (Finset.mem_univ v)
  refine ⟨vec, by dsimp [vec]; exact_mod_cast hX11_pos,
    Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _,
    Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _,
    Nat.cast_nonneg _, Nat.cast_nonneg _, Nat.cast_nonneg _, ?_, ?_, ?_, ?_, hFM_pos⟩
  · have h1 : vec.d1 = (D.outDeg u : ℝ) := by dsimp [Lemma22Vec.d1, vec]; exact_mod_cast hd1_nat.symm
    have h2 : vec.d2 = (D.secondOutDeg u : ℝ) := by dsimp [Lemma22Vec.d2, vec]; exact_mod_cast hd2_nat.symm
    rw [h1, h2]; exact hd2_lt
  · have h1 : vec.d1 = (D.outDeg u : ℝ) := by dsimp [Lemma22Vec.d1, vec]; exact_mod_cast hd1_nat.symm
    have h3 : vec.d3 = (D.thirdOutDeg u : ℝ) := by dsimp [Lemma22Vec.d3, vec]; exact_mod_cast hd3_nat.symm
    rw [h1, h3]; exact hd3_lt
  · have h1 : vec.x11 + vec.x21 = (D.outDeg v : ℝ) := by dsimp [vec]; exact_mod_cast hdv_nat.symm
    have h2 : vec.x12 + vec.x22 + vec.x32 = (D.secondOutDeg v : ℝ) := by dsimp [vec]; exact_mod_cast hdv2_nat.symm
    rw [h1, h2]; exact hdv2_lt
  · have hgeR : (D.outDeg u : ℝ) ≤ (D.outDeg v : ℝ) := by exact_mod_cast hdv_ge
    have h1 : (D.outDeg u : ℝ) = vec.x11 + vec.x12 + vec.x13 + vec.x14 := by dsimp [vec]; exact_mod_cast hd1_nat
    have h2 : (D.outDeg v : ℝ) = vec.x11 + vec.x21 := by dsimp [vec]; exact_mod_cast hdv_nat
    linarith

/-- **Huang–Peng Lemma 2.3 with $m$-Free Penalty (Pure Algebraic 4-Step Reduction, Zero Calculus):**
Given a feasible `Lemma22Vec` with `evalMFreeF K α x w > 0` and `(w - 1) * (1 + K * α) < μ^2`,
for EVERY `θ > 0` there exist `y1, y2, y3, y4 : ℝ` whose `hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4`
satisfies the cone inequalities AND `evalMFreeF K α (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4) w > 0`. -/
theorem mfree_reduction_to_hpReducedVec {K α μ w θ : ℝ}
    (hK : 0 ≤ K) (hα : 0 ≤ α) (hμ : 0 < μ) (hw : 1 < w) (hth : 0 < θ)
    (hadj : (w - 1) * (1 + K * α) < μ ^ 2)
    (x : Lemma22Vec)
    (hx11 : 0 < x.x11)
    (hx12 : 0 ≤ x.x12) (hx13 : 0 ≤ x.x13) (hx14 : 0 ≤ x.x14)
    (_hx21 : 0 ≤ x.x21) (hx22 : 0 ≤ x.x22) (hx23 : 0 ≤ x.x23) (hx24 : 0 ≤ x.x24)
    (hx32 : 0 ≤ x.x32) (hx33 : 0 ≤ x.x33) (hx34 : 0 ≤ x.x34)
    (hi1 : x.d2 < μ * x.d1)
    (hi2 : x.d3 < μ ^ 2 * x.d1)
    (hi3 : x.x12 + x.x22 + x.x32 < μ * (x.x11 + x.x21))
    (hi4 : x.x12 + x.x13 + x.x14 ≤ x.x21)
    (hF : 0 < evalMFreeF K α x w) :
    ∃ y1 y2 y3 y4 : ℝ,
      let xr := hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4
      0 ≤ xr.x21 - xr.x12 - xr.x13 ∧
      0 ≤ xr.x21 ∧ 0 ≤ xr.x22 ∧ 0 ≤ xr.x32 ∧ 0 ≤ xr.x33 ∧
      0 < evalMFreeF K α xr w := by
  -- Step 1: Set x13 ← x13 + x14, and x14, x24, x34 ← 0
  let x1 : Lemma22Vec :=
    { x11 := x.x11, x12 := x.x12, x13 := x.x13 + x.x14, x14 := 0,
      x21 := x.x21, x22 := x.x22, x23 := x.x23, x24 := 0,
      x32 := x.x32, x33 := x.x33, x34 := 0 }
  have hF1 : 0 < evalMFreeF K α x1 w := by
    have hdiff : evalMFreeF K α x1 w - evalMFreeF K α x w = (x.x12 + x.x22) * x.x14 := by
      unfold evalMFreeF evalLemma22F; dsimp only [x1]; ring
    have hnn : 0 ≤ (x.x12 + x.x22) * x.x14 := by positivity
    linarith
  have hi1_1 : x1.d2 < μ * x1.d1 := by
    dsimp only [Lemma22Vec.d1, Lemma22Vec.d2, x1] at hi1 ⊢; linarith
  have hi2_1 : x1.d3 < μ ^ 2 * x1.d1 := by
    dsimp only [Lemma22Vec.d1, Lemma22Vec.d3, x1] at hi2 ⊢; linarith
  -- Step 2: Increase x23 and x33 to make (1=) and (2=) equalities
  let δ23 : ℝ := μ * x1.d1 - x1.d2
  let δ33 : ℝ := μ ^ 2 * x1.d1 - x1.d3
  have hδ23 : 0 < δ23 := sub_pos.mpr hi1_1
  have hδ33 : 0 < δ33 := sub_pos.mpr hi2_1
  let x2 : Lemma22Vec :=
    { x1 with x23 := x1.x23 + δ23, x33 := x1.x33 + δ33 }
  have hF2 : 0 < evalMFreeF K α x2 w := by
    have hdiff : evalMFreeF K α x2 w - evalMFreeF K α x1 w =
        (x.x12 + x.x22) * δ23 + x.x22 * δ33 := by
      unfold evalMFreeF evalLemma22F; dsimp only [x2, x1]; ring
    have hnn : 0 ≤ (x.x12 + x.x22) * δ23 + x.x22 * δ33 := by positivity
    linarith
  -- Step 3: Exact single jump δ = x2.x23 ≥ 0: x13 += δ, x22 += δ, x12 -= δ, x23 := 0
  let δ3 : ℝ := x2.x23
  have hδ3 : 0 ≤ δ3 := by dsimp only [δ3, x2, x1]; linarith
  let x3 : Lemma22Vec :=
    { x2 with x12 := x2.x12 - δ3, x13 := x2.x13 + δ3, x22 := x2.x22 + δ3, x23 := 0 }
  have hF3 : 0 < evalMFreeF K α x3 w := by
    have hdiff : evalMFreeF K α x3 w - evalMFreeF K α x2 w =
        δ3 * (x2.x32 + x2.x33 - (w - 1) * (1 + K * α) * x2.x11) := by
      unfold evalMFreeF evalLemma22F; dsimp only [x3, x2, x1, δ3]; ring
    have h32_33 : x2.x32 + x2.x33 = μ ^ 2 * (x.x11 + x.x12 + x.x13 + x.x14) := by
      dsimp only [x2, x1, δ33, Lemma22Vec.d1, Lemma22Vec.d3]; ring
    have hpos_slope : 0 < x2.x32 + x2.x33 - (w - 1) * (1 + K * α) * x2.x11 := by
      have hx211 : x2.x11 = x.x11 := rfl
      have hge : μ ^ 2 * x.x11 ≤ x2.x32 + x2.x33 := by rw [h32_33]; nlinarith
      nlinarith
    have hnn : 0 ≤ δ3 * (x2.x32 + x2.x33 - (w - 1) * (1 + K * α) * x2.x11) :=
      mul_nonneg hδ3 hpos_slope.le
    linarith
  -- Record invariants of x3
  have hx3_eq1 : μ * (x3.x11 + x3.x12 + x3.x13) = x3.x21 + x3.x22 := by
    dsimp only [x3, x2, x1, δ3, δ23, Lemma22Vec.d1, Lemma22Vec.d2]; ring
  have hx3_eq2 : μ ^ 2 * (x3.x11 + x3.x12 + x3.x13) = x3.x32 + x3.x33 := by
    dsimp only [x3, x2, x1, δ3, δ33, Lemma22Vec.d1, Lemma22Vec.d3]; ring
  have hx3_i3 : x3.x12 + x3.x22 + x3.x32 < μ * (x3.x11 + x3.x21) := by
    dsimp only [x3, x2, x1]; linarith only [hi3]
  have hx3_i4 : x3.x12 + x3.x13 ≤ x3.x21 := by dsimp only [x3, x2, x1]; linarith only [hi4]
  have hx3_x11 : 0 < x3.x11 := hx11
  have hx3_x13 : 0 ≤ x3.x13 := by dsimp only [x3, x2, x1]; linarith only [hx13, hx14, hδ3]
  have hx3_x22 : 0 ≤ x3.x22 := by dsimp only [x3, x2, x1]; linarith only [hx22, hδ3]
  have hx3_x32 : 0 ≤ x3.x32 := hx32
  have hx3_x33 : 0 ≤ x3.x33 := by dsimp only [x3, x2, x1]; linarith only [hx33, hδ33]
  have hx3_12_13 : 0 ≤ x3.x12 + x3.x13 := by dsimp only [x3, x2, x1]; linarith only [hx12, hx13, hx14]
  -- Step 4a & 4b: produce x4 with (1=), (2=), (3=), (4), (5=), x21≥0, x22≥0, x32≥0, x33≥0, F_K > 0
  have hex_x4 : ∃ x4 : Lemma22Vec,
      x4.x14 = 0 ∧ x4.x23 = 0 ∧ x4.x24 = 0 ∧ x4.x34 = 0 ∧
      μ * (x4.x11 + x4.x12 + x4.x13) = x4.x21 + x4.x22 ∧
      μ ^ 2 * (x4.x11 + x4.x12 + x4.x13) = x4.x32 + x4.x33 ∧
      μ * (x4.x11 + x4.x21) = x4.x12 + x4.x22 + x4.x32 ∧
      x4.x12 + x4.x13 ≤ x4.x21 ∧
      0 ≤ x4.x21 ∧ 0 ≤ x4.x22 ∧ 0 ≤ x4.x32 ∧ 0 ≤ x4.x33 ∧
      0 < evalMFreeF K α x4 w := by
    let gap : ℝ := μ * (x3.x11 + x3.x21) - (x3.x12 + x3.x22 + x3.x32)
    have hgap_pos : 0 < gap := sub_pos.mpr hx3_i3
    let slack4 : ℝ := x3.x21 - x3.x12 - x3.x13
    have hslack4 : 0 ≤ slack4 := by dsimp only [slack4]; linarith only [hx3_i4]
    by_cases h4a : gap ≤ (1 + μ) * slack4
    · -- Step 4a alone closes (3=) with δ = gap / (1 + μ) ≤ slack4!
      let δ : ℝ := gap / (1 + μ)
      have h1μ : 0 < 1 + μ := by linarith only [hμ]
      have hδ_pos : 0 < δ := div_pos hgap_pos h1μ
      have hδ_le : δ ≤ slack4 := (div_le_iff₀ h1μ).mpr (by linarith only [h4a])
      let x4 : Lemma22Vec := { x3 with x21 := x3.x21 - δ, x22 := x3.x22 + δ }
      have hF4 : 0 < evalMFreeF K α x4 w := by
        have hdiff : evalMFreeF K α x4 w - evalMFreeF K α x3 w =
            δ * ((1 + K * α) * x3.x11 + x3.x13 + x3.x33) := by
          unfold evalMFreeF evalLemma22F; dsimp only [x4, x3, x2, x1]; ring
        have hnn : 0 ≤ δ * ((1 + K * α) * x3.x11 + x3.x13 + x3.x33) := by positivity
        linarith only [hF3, hdiff, hnn]
      refine ⟨x4, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, hx3_x32, hx3_x33, hF4⟩
      · dsimp only [x4]; linarith only [hx3_eq1]
      · exact hx3_eq2
      · dsimp only [x4]
        have hδ_mul : (1 + μ) * δ = gap := mul_div_cancel₀ gap h1μ.ne'
        dsimp only [gap] at hδ_mul; linarith only [hδ_mul]
      · dsimp only [x4]; dsimp only [slack4] at hδ_le; linarith only [hδ_le]
      · dsimp only [x4]; dsimp only [slack4] at hδ_le; linarith only [hδ_le, hx3_12_13]
      · dsimp only [x4]; linarith only [hx3_x22, hδ_pos]
    · -- Step 4a hits equality x21 = x12 + x13 (δa = slack4), then Step 4b jumps x12 += δb, x13 -= δb!
      let x4a : Lemma22Vec := { x3 with x21 := x3.x21 - slack4, x22 := x3.x22 + slack4 }
      have hF4a : 0 < evalMFreeF K α x4a w := by
        have hdiff : evalMFreeF K α x4a w - evalMFreeF K α x3 w =
            slack4 * ((1 + K * α) * x3.x11 + x3.x13 + x3.x33) := by
          unfold evalMFreeF evalLemma22F; dsimp only [x4a, x3, x2, x1]; ring
        have hnn : 0 ≤ slack4 * ((1 + K * α) * x3.x11 + x3.x13 + x3.x33) := by positivity
        linarith only [hF3, hdiff, hnn]
      let δb : ℝ := μ * (x4a.x11 + x4a.x21) - (x4a.x12 + x4a.x22 + x4a.x32)
      have hδb_pos : 0 < δb := by
        have hrel : δb = gap - (1 + μ) * slack4 := by dsimp only [δb, x4a, gap, slack4]; ring
        linarith only [h4a, hrel]
      have hx4a_i4 : x4a.x21 = x4a.x12 + x4a.x13 := by dsimp only [x4a, slack4]; ring
      have hδb_eq : δb = x4a.x13 - x4a.x32 := by
        have h1 : μ * (x4a.x11 + x4a.x21) = x4a.x21 + x4a.x22 := by
          rw [hx4a_i4]
          have h4eq1 : μ * (x4a.x11 + x4a.x12 + x4a.x13) = x4a.x21 + x4a.x22 := by
            dsimp only [x4a]; linarith only [hx3_eq1]
          linarith only [h4eq1]
        dsimp only [δb]; linarith only [h1, hx4a_i4]
      have hδb_le : δb ≤ x4a.x13 := by
        have hx4a_32 : 0 ≤ x4a.x32 := hx3_x32
        linarith only [hδb_eq, hx4a_32]
      let x4 : Lemma22Vec := { x4a with x12 := x4a.x12 + δb, x13 := x4a.x13 - δb }
      have hF4 : 0 < evalMFreeF K α x4 w := by
        have hdiff : evalMFreeF K α x4 w - evalMFreeF K α x4a w =
            δb * ((w - 1) * x4a.x11 + w * K * α * x4a.x11 + (x4a.x13 - δb / 2)) := by
          have h14' : x4a.x14 = 0 := rfl
          have h23' : x4a.x23 = 0 := rfl
          unfold evalMFreeF evalLemma22F
          change (_ - _) = _
          dsimp only [x4]
          rw [h14', h23']
          linear_combination δb * hx4a_i4
        have h1 : 0 ≤ (w - 1) * x4a.x11 := mul_nonneg (by linarith only [hw]) hx3_x11.le
        have h2 : 0 ≤ w * K * α * x4a.x11 := by
          have hw0 : 0 ≤ w := by linarith only [hw]
          have hx0 : 0 ≤ x4a.x11 := hx3_x11.le
          positivity
        have hterm : 0 ≤ (w - 1) * x4a.x11 + w * K * α * x4a.x11 + (x4a.x13 - δb / 2) := by
          linarith only [h1, h2, hδb_le, hδb_pos]
        have hnn : 0 ≤ δb * ((w - 1) * x4a.x11 + w * K * α * x4a.x11 + (x4a.x13 - δb / 2)) :=
          mul_nonneg hδb_pos.le hterm
        linarith only [hF4a, hdiff, hnn]
      refine ⟨x4, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, hx3_x32, hx3_x33, hF4⟩
      · have : x4.x11 + x4.x12 + x4.x13 = x3.x11 + x3.x12 + x3.x13 := by dsimp only [x4, x4a]; ring
        have : x4.x21 + x4.x22 = x3.x21 + x3.x22 := by dsimp only [x4, x4a]; ring
        linarith only [hx3_eq1, ‹x4.x11 + x4.x12 + x4.x13 = x3.x11 + x3.x12 + x3.x13›, ‹x4.x21 + x4.x22 = x3.x21 + x3.x22›]
      · have : x4.x11 + x4.x12 + x4.x13 = x3.x11 + x3.x12 + x3.x13 := by dsimp only [x4, x4a]; ring
        have : x4.x32 + x4.x33 = x3.x32 + x3.x33 := rfl
        rw [‹x4.x11 + x4.x12 + x4.x13 = x3.x11 + x3.x12 + x3.x13›, ‹x4.x32 + x4.x33 = x3.x32 + x3.x33›]
        exact hx3_eq2
      · dsimp only [x4, δb]; ring
      · have : x4.x12 + x4.x13 = x4a.x12 + x4a.x13 := by dsimp only [x4]; ring
        have : x4.x21 = x4a.x21 := rfl
        linarith only [hx4a_i4, ‹x4.x12 + x4.x13 = x4a.x12 + x4a.x13›, ‹x4.x21 = x4a.x21›]
      · have : x4.x21 = x3.x12 + x3.x13 := by dsimp only [x4, x4a, slack4]; ring
        linarith only [hx3_12_13, this]
      · have : x4.x22 = x3.x22 + slack4 := rfl
        linarith only [hx3_x22, hslack4, this]
  -- Map x4 into hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4!
  obtain ⟨x4, h14, h23, h24, h34, heq1, heq2, heq3, hi4_4, hx4_21, hx4_22, hx4_32, hx4_33, hF4⟩ := hex_x4
  let y3 : ℝ := x4.x32 / (μ * θ)
  let y4 : ℝ := x4.x33 / μ ^ 2
  let y1 : ℝ := y3 - x4.x12 / μ
  let y2 : ℝ := x4.x22 / μ - y4
  have hxr_eq : hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4 = x4 := by
    have hμne : μ ≠ 0 := hμ.ne'
    have hthne : θ ≠ 0 := hth.ne'
    have h32 : (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x32 = x4.x32 := by
      dsimp only [hpReducedVec, y3]; field_simp [hμne, hthne]
    have h33 : (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x33 = x4.x33 := by
      dsimp only [hpReducedVec, y4]; field_simp [hμne]
    have h12 : (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x12 = x4.x12 := by
      dsimp only [hpReducedVec, y1]; field_simp [hμne]; ring
    have h22 : (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x22 = x4.x22 := by
      dsimp only [hpReducedVec, y2]; field_simp [hμne]; ring
    have hmul : μ * (x4.x21 + x4.x22) = x4.x32 + x4.x33 := by
      linear_combination -μ * heq1 + heq2
    have h21 : (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x21 = x4.x21 := by
      apply mul_left_cancel₀ hμne
      have h_lhs : μ * (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x21 = x4.x32 + x4.x33 - μ * x4.x22 := by
        dsimp only [hpReducedVec, y2, y3, y4]; field_simp [hμne, hthne]; ring
      rw [h_lhs]; linear_combination -hmul
    have h11 : (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x11 = x4.x11 := by
      apply mul_left_cancel₀ hμne
      have h_lhs : μ * (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x11 = x4.x12 + (1 + μ) * x4.x22 - x4.x33 := by
        dsimp only [hpReducedVec, y1, y2, y3, y4]; field_simp [hμne, hthne]; ring
      rw [h_lhs]; linear_combination -heq3 + hmul
    have h13 : (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x13 = x4.x13 := by
      apply mul_left_cancel₀ hμne
      have hid := (hpReducedVec_linear_identities (mul_inv_cancel₀ hμne) θ y1 y2 y3 y4).1
      dsimp only [Lemma22Vec.d1, Lemma22Vec.d2] at hid
      have hr14 : (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x14 = 0 := rfl
      have hr23 : (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x23 = 0 := rfl
      have hr24 : (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x24 = 0 := rfl
      rw [h11, h12, h21, h22, hr14, hr23, hr24] at hid
      linear_combination hid - heq1
    cases x4; dsimp only at h14 h23 h24 h34 h11 h12 h13 h21 h22 h32 h33
    unfold hpReducedVec at h11 h12 h13 h21 h22 h32 h33 ⊢
    dsimp only at h11 h12 h13 h21 h22 h32 h33
    rw [h11, h12, h13, h14, h21, h22, h23, h24, h32, h33, h34]
  refine ⟨y1, y2, y3, y4, ?_⟩
  dsimp only
  rw [hxr_eq]
  exact ⟨by linarith, hx4_21, hx4_22, hx4_32, hx4_33, hF4⟩

end HuangPengReduction

/-! ## Section 4: Sylvester $3 \times 3$ Exact Rational Certificates & $\Delta w = 0$ Remark -/

noncomputable section SylvesterCertificates

/-- Residual between `evalMFreeF + m3*P1 + m1*P3 + m2*P4` and the $3\times 3$ block form
`c33 * y3^2 + (a11 y1^2 + a12 y1 y2 + a22 y2^2 + r24 y2 y4 + a44 y4^2)`. -/
def sylvesterResidual (γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 y1 y2 y3 y4 : ℝ) : ℝ :=
  (evalMFreeF K α (hpReducedVec γ gI th y1 y2 y3 y4) w +
    m3 * sosP1 gI th y1 y2 y3 y4 + m1 * sosP3 y2 y3 y4 + m2 * sosP4 y3 y4) -
  (c33 * y3 ^ 2 + (a11 * y1 ^ 2 + a12 * y1 * y2 + a22 * y2 ^ 2 + r24 * y2 * y4 + a44 * y4 ^ 2))

/-- Homogeneous quadratic basis theorem: `sylvesterResidual` vanishes identically iff it vanishes
on the 10 basis and pairwise-sum points. -/
theorem sylvesterResidual_eq_zero_of_ten_basis
    (γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 : ℝ)
    (h1000 : sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 1 0 0 0 = 0)
    (h0100 : sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 0 1 0 0 = 0)
    (h0010 : sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 0 0 1 0 = 0)
    (h0001 : sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 0 0 0 1 = 0)
    (h1100 : sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 1 1 0 0 = 0)
    (h1010 : sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 1 0 1 0 = 0)
    (h1001 : sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 1 0 0 1 = 0)
    (h0110 : sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 0 1 1 0 = 0)
    (h0101 : sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 0 1 0 1 = 0)
    (h0011 : sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 0 0 1 1 = 0)
    (y1 y2 y3 y4 : ℝ) :
    sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 y1 y2 y3 y4 = 0 := by
  have hid :
      sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 y1 y2 y3 y4 =
      sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 1 0 0 0 * (y1 ^ 2 - y1 * y2 - y1 * y3 - y1 * y4) +
      sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 0 1 0 0 * (y2 ^ 2 - y1 * y2 - y2 * y3 - y2 * y4) +
      sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 0 0 1 0 * (y3 ^ 2 - y1 * y3 - y2 * y3 - y3 * y4) +
      sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 0 0 0 1 * (y4 ^ 2 - y1 * y4 - y2 * y4 - y3 * y4) +
      sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 1 1 0 0 * (y1 * y2) +
      sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 1 0 1 0 * (y1 * y3) +
      sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 1 0 0 1 * (y1 * y4) +
      sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 0 1 1 0 * (y2 * y3) +
      sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 0 1 0 1 * (y2 * y4) +
      sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 0 0 1 1 * (y3 * y4) := by
    unfold sylvesterResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP3 sosP4
    ring
  rw [hid, h1000, h0100, h0010, h0001, h1100, h1010, h1001, h0110, h0101, h0011]
  ring

/-- Universal Sylvester $3 \times 3$ negative-definite non-positivity certificate (zero matrix theory):
if `a11 < 0`, `d2 = a11*a22 - a12^2/4 > 0`, `d3 = d2*a44 - a11*r24^2/4 < 0`, `c33 ≤ 0`, `m1, m2, m3 > 0`,
and `sylvesterResidual = 0`, then `evalMFreeF ≤ 0` on the feasible cone. -/
theorem sylvester3_nonpos {γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 y1 y2 y3 y4 : ℝ}
    (hγ : 0 < γ) (hth : 0 < th) (hinv : γ * gI = 1)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3) (hc33 : c33 ≤ 0)
    (hd1 : a11 < 0)
    (hd2 : 0 < a11 * a22 - a12 ^ 2 / 4)
    (hd3 : (a11 * a22 - a12 ^ 2 / 4) * a44 - a11 * r24 ^ 2 / 4 < 0)
    (hi4 : 0 ≤ (hpReducedVec γ gI th y1 y2 y3 y4).x21 -
               (hpReducedVec γ gI th y1 y2 y3 y4).x12 -
               (hpReducedVec γ gI th y1 y2 y3 y4).x13)
    (hx22 : 0 ≤ (hpReducedVec γ gI th y1 y2 y3 y4).x22)
    (hx32 : 0 ≤ (hpReducedVec γ gI th y1 y2 y3 y4).x32)
    (hx33 : 0 ≤ (hpReducedVec γ gI th y1 y2 y3 y4).x33)
    (hres : sylvesterResidual γ gI w th K α m1 m2 m3 c33 a11 a12 a22 r24 a44 y1 y2 y3 y4 = 0) :
    evalMFreeF K α (hpReducedVec γ gI th y1 y2 y3 y4) w ≤ 0 := by
  have ⟨hP1, _, hP3, hP4⟩ := sosP_eq_scaled_products hγ.ne' hth.ne' hinv y1 y2 y3 y4
  have h1 : 0 ≤ sosP1 gI th y1 y2 y3 y4 := by rw [hP1]; positivity
  have h3 : 0 ≤ sosP3 y2 y3 y4 := by rw [hP3]; positivity
  have h4 : 0 ≤ sosP4 y3 y4 := by rw [hP4]; positivity
  set d2 : ℝ := a11 * a22 - a12 ^ 2 / 4
  set d3 : ℝ := d2 * a44 - a11 * r24 ^ 2 / 4
  set Q : ℝ := a11 * y1 ^ 2 + a12 * y1 * y2 + a22 * y2 ^ 2 + r24 * y2 * y4 + a44 * y4 ^ 2
  have hQ_nonpos : Q ≤ 0 := by
    have hid : 4 * a11 * d2 * Q =
        d2 * (2 * a11 * y1 + a12 * y2) ^ 2 + (2 * d2 * y2 + a11 * r24 * y4) ^ 2 +
        4 * a11 * d3 * y4 ^ 2 := by
      dsimp only [Q, d3, d2]; ring
    have h4a11_neg : 4 * a11 < 0 := by linarith only [hd1]
    have h4a11d3 : 0 < 4 * a11 * d3 := mul_pos_of_neg_of_neg h4a11_neg hd3
    have hprod_nn : 0 ≤ 4 * a11 * d2 * Q := by
      rw [hid]; positivity
    have h4a11d2_neg : 4 * a11 * d2 < 0 := mul_neg_of_neg_of_pos h4a11_neg hd2
    by_contra hpos
    push Not at hpos
    have hneg : 4 * a11 * d2 * Q < 0 := mul_neg_of_neg_of_pos h4a11d2_neg hpos
    linarith only [hprod_nn, hneg]
  have hc33_le : c33 * y3 ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc33 (sq_nonneg y3)
  have hm1_nn : 0 ≤ m1 * sosP3 y2 y3 y4 := mul_nonneg hm1.le h3
  have hm2_nn : 0 ≤ m2 * sosP4 y3 y4 := mul_nonneg hm2.le h4
  have hm3_nn : 0 ≤ m3 * sosP1 gI th y1 y2 y3 y4 := mul_nonneg hm3.le h1
  have hres' : (evalMFreeF K α (hpReducedVec γ gI th y1 y2 y3 y4) w +
      m3 * sosP1 gI th y1 y2 y3 y4 + m1 * sosP3 y2 y3 y4 + m2 * sosP4 y3 y4) -
      (c33 * y3 ^ 2 + Q) = 0 := hres
  linarith only [hres', hQ_nonpos, hc33_le, hm1_nn, hm2_nn, hm3_nn]

/-- Exact rational Sylvester $3\times 3$ certificate for $m = 3$ (`c_3 = 7203/10000`). -/
theorem sylvester_m3_nonpos (y1 y2 y3 y4 : ℝ)
    (hi4 : 0 ≤ (hpReducedVec (7203 / 10000) (10000 / 7203) (280575471282564797 / 130770465000000000) y1 y2 y3 y4).x21 -
               (hpReducedVec (7203 / 10000) (10000 / 7203) (280575471282564797 / 130770465000000000) y1 y2 y3 y4).x12 -
               (hpReducedVec (7203 / 10000) (10000 / 7203) (280575471282564797 / 130770465000000000) y1 y2 y3 y4).x13)
    (hx22 : 0 ≤ (hpReducedVec (7203 / 10000) (10000 / 7203) (280575471282564797 / 130770465000000000) y1 y2 y3 y4).x22)
    (hx32 : 0 ≤ (hpReducedVec (7203 / 10000) (10000 / 7203) (280575471282564797 / 130770465000000000) y1 y2 y3 y4).x32)
    (hx33 : 0 ≤ (hpReducedVec (7203 / 10000) (10000 / 7203) (280575471282564797 / 130770465000000000) y1 y2 y3 y4).x33) :
    evalMFreeF 1 (13 / 50)
      (hpReducedVec (7203 / 10000) (10000 / 7203) (280575471282564797 / 130770465000000000) y1 y2 y3 y4)
      (828760099427 / 726200000000) ≤ 0 := by
  apply sylvester3_nonpos (by norm_num) (by norm_num) (by norm_num)
    (m1 := 103312925724511272834755538570164564873 / 342018290326324500000000000000000000000)
    (m2 := 3843681042224107449965981 / 26154093000000000000000000)
    (m3 := 419303655645008497 / 363100000000000000)
    (c33 := -861375079593247225358730848017168215319 / 1231778872610257686750000000000000000000000)
    (a11 := -280575471282564797 / 363100000000000000)
    (a12 := 5393932173286396203891 / 3631000000000000000000)
    (a22 := -354275407825342240153333 / 363100000000000000000000)
    (r24 := -1691619981997764861 / 18155000000000000000)
    (a44 := -83513 / 10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    hi4 hx22 hx32 hx33
  apply sylvesterResidual_eq_zero_of_ten_basis <;>
    (unfold sylvesterResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP3 sosP4; norm_num)

/-- Exact rational Sylvester $3\times 3$ certificate for $m = 4$ (`c_4 = 361/500`). -/
theorem sylvester_m4_nonpos (y1 y2 y3 y4 : ℝ)
    (hi4 : 0 ≤ (hpReducedVec (361 / 500) (500 / 361) (475562661809 / 214456562500) y1 y2 y3 y4).x21 -
               (hpReducedVec (361 / 500) (500 / 361) (475562661809 / 214456562500) y1 y2 y3 y4).x12 -
               (hpReducedVec (361 / 500) (500 / 361) (475562661809 / 214456562500) y1 y2 y3 y4).x13)
    (hx22 : 0 ≤ (hpReducedVec (361 / 500) (500 / 361) (475562661809 / 214456562500) y1 y2 y3 y4).x22)
    (hx32 : 0 ≤ (hpReducedVec (361 / 500) (500 / 361) (475562661809 / 214456562500) y1 y2 y3 y4).x32)
    (hx33 : 0 ≤ (hpReducedVec (361 / 500) (500 / 361) (475562661809 / 214456562500) y1 y2 y3 y4).x33) :
    evalMFreeF 2 (7 / 50)
      (hpReducedVec (361 / 500) (500 / 361) (475562661809 / 214456562500) y1 y2 y3 y4)
      (13213007 / 11881250) ≤ 0 := by
  apply sylvester3_nonpos (by norm_num) (by norm_num) (by norm_num)
    (m1 := 452009766229166361534207 / 1437238037478637695312500)
    (m2 := 8385739468495559 / 53614140625000000)
    (m3 := 87873484353 / 74257812500)
    (c33 := -10099397556952495092082099 / 8301486904476611328125000000)
    (a11 := -475562661809 / 594062500000)
    (a12 := 56496349951433 / 37128906250000)
    (a22 := -7248038408156547 / 7425781250000000)
    (r24 := -2386789369983 / 29703125000000)
    (a44 := -32317 / 5000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    hi4 hx22 hx32 hx33
  apply sylvesterResidual_eq_zero_of_ten_basis <;>
    (unfold sylvesterResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP3 sosP4; norm_num)

/-- Exact rational Sylvester $3\times 3$ certificate for $m = 5$ (`c_5 = 1807/2500`). -/
theorem sylvester_m5_nonpos (y1 y2 y3 y4 : ℝ)
    (hi4 : 0 ≤ (hpReducedVec (1807 / 2500) (2500 / 1807) (249649036625987 / 110819921875000) y1 y2 y3 y4).x21 -
               (hpReducedVec (1807 / 2500) (2500 / 1807) (249649036625987 / 110819921875000) y1 y2 y3 y4).x12 -
               (hpReducedVec (1807 / 2500) (2500 / 1807) (249649036625987 / 110819921875000) y1 y2 y3 y4).x13)
    (hx22 : 0 ≤ (hpReducedVec (1807 / 2500) (2500 / 1807) (249649036625987 / 110819921875000) y1 y2 y3 y4).x22)
    (hx32 : 0 ≤ (hpReducedVec (1807 / 2500) (2500 / 1807) (249649036625987 / 110819921875000) y1 y2 y3 y4).x32)
    (hx33 : 0 ≤ (hpReducedVec (1807 / 2500) (2500 / 1807) (249649036625987 / 110819921875000) y1 y2 y3 y4).x33) :
    evalMFreeF 3 (1 / 10)
      (hpReducedVec (1807 / 2500) (2500 / 1807) (249649036625987 / 110819921875000) y1 y2 y3 y4)
      (26948498011 / 24531250000) ≤ 0 := by
  apply sylvester3_nonpos (by norm_num) (by norm_num) (by norm_num)
    (m1 := 40286586551006436305614506036609 / 122810550843811035156250000000000)
    (m2 := 429101106161647040047 / 2770498046875000000000)
    (m3 := 734977161405349 / 613281250000000)
    (c33 := -79421022349812861781951537605669 / 55479666343691635131835937500000000)
    (a11 := -249649036625987 / 306640625000000)
    (a12 := 2369412044565715643 / 1533203125000000000)
    (a22 := -30280419925326144023 / 30664062500000000000)
    (r24 := -503223427984199 / 6132812500000000)
    (a44 := -2669 / 400000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    hi4 hx22 hx32 hx33
  apply sylvesterResidual_eq_zero_of_ten_basis <;>
    (unfold sylvesterResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP3 sosP4; norm_num)

/-- Exact rational Sylvester $3\times 3$ certificate for $m = 6$ (`c_6 = 3617/5000`). -/
theorem sylvester_m6_nonpos (y1 y2 y3 y4 : ℝ)
    (hi4 : 0 ≤ (hpReducedVec (3617 / 5000) (5000 / 3617) (10394732598895407 / 4561941250000000) y1 y2 y3 y4).x21 -
               (hpReducedVec (3617 / 5000) (5000 / 3617) (10394732598895407 / 4561941250000000) y1 y2 y3 y4).x12 -
               (hpReducedVec (3617 / 5000) (5000 / 3617) (10394732598895407 / 4561941250000000) y1 y2 y3 y4).x13)
    (hx22 : 0 ≤ (hpReducedVec (3617 / 5000) (5000 / 3617) (10394732598895407 / 4561941250000000) y1 y2 y3 y4).x22)
    (hx32 : 0 ≤ (hpReducedVec (3617 / 5000) (5000 / 3617) (10394732598895407 / 4561941250000000) y1 y2 y3 y4).x32)
    (hx33 : 0 ≤ (hpReducedVec (3617 / 5000) (5000 / 3617) (10394732598895407 / 4561941250000000) y1 y2 y3 y4).x33) :
    evalMFreeF 4 (2 / 25)
      (hpReducedVec (3617 / 5000) (5000 / 3617) (10394732598895407 / 4561941250000000) y1 y2 y3 y4)
      (109921358613 / 100900000000) ≤ 0 := by
  apply sylvester3_nonpos (by norm_num) (by norm_num) (by norm_num)
    (m1 := 71242281075457823472118905461030267 / 208113079684515625000000000000000000)
    (m2 := 34231038464002390110431 / 228097062500000000000000)
    (m3 := 15266046982697107 / 12612500000000000)
    (c33 := -433068596355675142091044492259397339 / 376372504609446507812500000000000000000)
    (a11 := -10394732598895407 / 12612500000000000)
    (a12 := 98778721499715436019 / 63062500000000000000)
    (a22 := -3160974389934220650213 / 3153125000000000000000)
    (r24 := -13910035600632407 / 157656250000000000)
    (a44 := -19171 / 2500000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    hi4 hx22 hx32 hx33
  apply sylvesterResidual_eq_zero_of_ten_basis <;>
    (unfold sylvesterResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP3 sosP4; norm_num)

/-- Necessity of $\Delta w > 0$: at $m = 3$, $\gamma = 7203/10000$, $\alpha = 13/50$ with
$\Delta w = 0$ ($w = w_1(\gamma)$), the $3\times 3$ determinant $d_3$ is strictly positive,
so the unperturbed Sylvester certificate fails. -/
theorem sylvester_m3_dw0_fails :
    let a11 : ℝ := -281332842328264797 / 363100000000000000
    let a12 : ℝ := 5377545449241483303891 / 3631000000000000000000
    let a22 : ℝ := -347576339106723147453333 / 363100000000000000000000
    let r24 : ℝ := -1283712901341864861 / 18155000000000000000
    let a44 : ℝ := 0
    (∀ y1 y2 y3 y4 : ℝ,
      sylvesterResidual (7203 / 10000) (10000 / 7203) (820408799427 / 726200000000)
        (39057731823999 / 18155000000000) 1 (13 / 50)
        (1905946869838872065707303690497 / 6592080500000000000000000000000)
        (566009507211838090527 / 3631000000000000000000)
        (417028669660708497 / 363100000000000000)
        (-451336740264523909684458058053 / 161505972250000000000000000000000)
        a11 a12 a22 r24 a44 y1 y2 y3 y4 = 0) ∧
    0 < (a11 * a22 - a12 ^ 2 / 4) * a44 - a11 * r24 ^ 2 / 4 := by
  refine ⟨fun y1 y2 y3 y4 => ?_, by norm_num⟩
  apply sylvesterResidual_eq_zero_of_ten_basis <;>
    (unfold sylvesterResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP3 sosP4; norm_num)

end SylvesterCertificates

/-! ## Section 5: Unconditional Pure-Kernel Theorem `thm:mfree` & Remark `rem:mfreegraph` -/

section MainMFreeTheorems

/-- Master bridge: if `evalMFreeF (m - 2) α (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4) w ≤ 0` on the
reduced cone for valid parameters `(μ, α, w, θ)`, then EVERY nonempty finite $m$-free oriented
graph contains a vertex `v` with `d^{++}(v) ≥ μ d^+(v)`. -/
theorem mfree_seymour_bound_of_certificate {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj]
    {m : ℕ} (hm3 : 3 ≤ m) (hne : Nonempty V) (hm : D.IsMFree m)
    {μ α w θ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hα : 0 ≤ α) (hw : 1 < w) (hth : 0 < θ)
    (hadj : (w - 1) * (1 + ((m - 2 : ℕ) : ℝ) * α) < μ ^ 2)
    (hcert : ∀ y1 y2 y3 y4 : ℝ,
      0 ≤ (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x21 - (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x12 -
          (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x13 →
      0 ≤ (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x21 →
      0 ≤ (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x22 →
      0 ≤ (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x32 →
      0 ≤ (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4).x33 →
      evalMFreeF ((m - 2 : ℕ) : ℝ) α (hpReducedVec μ μ⁻¹ θ y1 y2 y3 y4) w ≤ 0) :
    ∃ v : V, μ * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ) := by
  -- Strong induction on D.arcCount!
  suffices h : ∀ (k : ℕ) (G : OrientedGraph V) [DecidableRel G.adj],
      G.arcCount = k → G.IsMFree m → ∃ v : V, μ * (G.outDeg v : ℝ) ≤ (G.secondOutDeg v : ℝ) by
    exact h D.arcCount D rfl hm
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro G _ hk hGm
    by_contra hno
    push Not at hno
    have hce : IsMuCounterexample G μ := hno
    have hmin : ∀ (G' : OrientedGraph V) [DecidableRel G'.adj],
        (∀ a b, G'.adj a b → G.adj a b) → G'.arcCount < G.arcCount → ¬ IsMuCounterexample G' μ := by
      intro G' _ hsub hlt hce'
      obtain ⟨v, hv⟩ := ih G'.arcCount (hk ▸ hlt) G' rfl (OrientedGraph.isMFree_mono hsub hGm)
      exact absurd hv (not_le.mpr (hce' v))
    obtain ⟨x, hx11, hx12, hx13, hx14, hx21, hx22, hx23, hx24, hx32, hx33, hx34,
            hi1, hi2, hi3, hi4, hF⟩ :=
      exists_mfree_lemma22_vec G hm3 hne hGm hμ0.le hμ1 hw.le hα hce hmin
    obtain ⟨y1, y2, y3, y4, hr_i4, hr_21, hr_22, hr_32, hr_33, hr_F⟩ :=
      mfree_reduction_to_hpReducedVec (Nat.cast_nonneg (m - 2)) hα hμ0 hw hth hadj x
        hx11 hx12 hx13 hx14 hx21 hx22 hx23 hx24 hx32 hx33 hx34 hi1 hi2 hi3 hi4 hF
    linarith [hcert y1 y2 y3 y4 hr_i4 hr_21 hr_22 hr_32 hr_33]

/-- **Theorem `thm:mfree` ($m = 3$, Unconditional Pure-Kernel):**
Every nonempty finite $3$-free oriented graph has a vertex `v` with
`d^{++}(v) ≥ (7203 / 10000) * d^+(v)`. -/
theorem mfree3_seymour_bound {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (hne : Nonempty V) (hm : D.IsMFree 3) :
    ∃ v : V, (7203 / 10000 : ℝ) * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ) := by
  apply mfree_seymour_bound_of_certificate D (m := 3) (by decide) hne hm
    (μ := 7203 / 10000) (α := 13 / 50) (w := 828760099427 / 726200000000)
    (θ := 280575471282564797 / 130770465000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro y1 y2 y3 y4 hi4 _ hx22 hx32 hx33
  have hinv : (7203 / 10000 : ℝ)⁻¹ = 10000 / 7203 := by norm_num
  rw [hinv] at hi4 hx22 hx32 hx33 ⊢
  simpa using sylvester_m3_nonpos y1 y2 y3 y4 hi4 hx22 hx32 hx33

/-- **Theorem `thm:mfree` ($m = 4$, Unconditional Pure-Kernel):**
Every nonempty finite $4$-free oriented graph has a vertex `v` with
`d^{++}(v) ≥ (361 / 500) * d^+(v)`. -/
theorem mfree4_seymour_bound {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (hne : Nonempty V) (hm : D.IsMFree 4) :
    ∃ v : V, (361 / 500 : ℝ) * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ) := by
  apply mfree_seymour_bound_of_certificate D (m := 4) (by decide) hne hm
    (μ := 361 / 500) (α := 7 / 50) (w := 13213007 / 11881250)
    (θ := 475562661809 / 214456562500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro y1 y2 y3 y4 hi4 _ hx22 hx32 hx33
  have hinv : (361 / 500 : ℝ)⁻¹ = 500 / 361 := by norm_num
  rw [hinv] at hi4 hx22 hx32 hx33 ⊢
  simpa using sylvester_m4_nonpos y1 y2 y3 y4 hi4 hx22 hx32 hx33

/-- **Theorem `thm:mfree` ($m = 5$, Unconditional Pure-Kernel):**
Every nonempty finite $5$-free oriented graph has a vertex `v` with
`d^{++}(v) ≥ (1807 / 2500) * d^+(v)`. -/
theorem mfree5_seymour_bound {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (hne : Nonempty V) (hm : D.IsMFree 5) :
    ∃ v : V, (1807 / 2500 : ℝ) * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ) := by
  apply mfree_seymour_bound_of_certificate D (m := 5) (by decide) hne hm
    (μ := 1807 / 2500) (α := 1 / 10) (w := 26948498011 / 24531250000)
    (θ := 249649036625987 / 110819921875000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro y1 y2 y3 y4 hi4 _ hx22 hx32 hx33
  have hinv : (1807 / 2500 : ℝ)⁻¹ = 2500 / 1807 := by norm_num
  rw [hinv] at hi4 hx22 hx32 hx33 ⊢
  simpa using sylvester_m5_nonpos y1 y2 y3 y4 hi4 hx22 hx32 hx33

/-- **Theorem `thm:mfree` ($m = 6$, Unconditional Pure-Kernel):**
Every nonempty finite $6$-free oriented graph has a vertex `v` with
`d^{++}(v) ≥ (3617 / 5000) * d^+(v)`. -/
theorem mfree6_seymour_bound {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (hne : Nonempty V) (hm : D.IsMFree 6) :
    ∃ v : V, (3617 / 5000 : ℝ) * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ) := by
  apply mfree_seymour_bound_of_certificate D (m := 6) (by decide) hne hm
    (μ := 3617 / 5000) (α := 2 / 25) (w := 109921358613 / 100900000000)
    (θ := 10394732598895407 / 4561941250000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro y1 y2 y3 y4 hi4 _ hx22 hx32 hx33
  have hinv : (3617 / 5000 : ℝ)⁻¹ = 5000 / 3617 := by norm_num
  rw [hinv] at hi4 hx22 hx32 hx33 ⊢
  simpa using sylvester_m6_nonpos y1 y2 y3 y4 hi4 hx22 hx32 hx33

/-- **Remark `rem:mfreegraph` ($m = 3$, Unconditional Pure-Kernel):**
Connecting `HuangPengBarrier.m3_sos_nonpos` to `mfree_seymour_bound_of_certificate` yields the
exact algebraic lower bound $\gamma_3^* = 0.717933012571\ldots$ from the specified fixed-ansatz
degree-8 certificate unconditionally for every nonempty finite $3$-free oriented graph (strictly
larger numerical lower bounds are also proved in this module with different parameter choices). -/
theorem mfree3_gamma3Star_bound {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (hne : Nonempty V) (hm : D.IsMFree 3) :
    ∃ v : V, gamma3Star * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ) := by
  have hb := gamma3Star_bounds_12
  obtain ⟨hw, hth, hadj, _⟩ := m3_sos_signs
  obtain ⟨_, _, hinv⟩ := m3_inv_eq gamma3Star_root
  apply mfree_seymour_bound_of_certificate D (m := 3) (by decide) hne hm
    (μ := gamma3Star) (α := 1 / 14) (w := wParam 1 (1 / 14 : ℝ) gamma3Star)
    (θ := thetaParam 1 (1 / 14 : ℝ) gamma3Star)
    (by linarith) (by linarith) (by norm_num) hw hth (by simpa using hadj)
  intro y1 y2 y3 y4 hi4 hx21 hx22 hx32 hx33
  rw [hinv] at hi4 hx21 hx22 hx32 hx33 ⊢
  simpa using m3_sos_nonpos y1 y2 y3 y4 hi4 hx21 hx22 hx32 hx33

/-- **Remark `rem:mfreegraph` ($m = 4$, Unconditional Pure-Kernel):**
Exact algebraic lower bound $\gamma_4^* = 0.718322495443\ldots$ from the specified fixed-ansatz
degree-8 certificate unconditionally for every nonempty finite $4$-free oriented graph (strictly
larger numerical lower bounds are also proved in this module with different parameter choices). -/
theorem mfree4_gamma4Star_bound {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (hne : Nonempty V) (hm : D.IsMFree 4) :
    ∃ v : V, gamma4Star * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ) := by
  have hb := gamma4Star_bounds_12
  obtain ⟨hw, hth, hadj, _⟩ := m4_sos_signs
  obtain ⟨_, _, hinv⟩ := m4_inv_eq gamma4Star_root
  apply mfree_seymour_bound_of_certificate D (m := 4) (by decide) hne hm
    (μ := gamma4Star) (α := 1 / 25) (w := wParam 2 (1 / 25 : ℝ) gamma4Star)
    (θ := thetaParam 2 (1 / 25 : ℝ) gamma4Star)
    (by linarith) (by linarith) (by norm_num) hw hth (by simpa using hadj)
  intro y1 y2 y3 y4 hi4 hx21 hx22 hx32 hx33
  rw [hinv] at hi4 hx21 hx22 hx32 hx33 ⊢
  simpa using m4_sos_nonpos y1 y2 y3 y4 hi4 hx21 hx22 hx32 hx33

/-- **Remark `rem:mfreegraph` ($m = 5$, Unconditional Pure-Kernel):**
Exact algebraic lower bound $\gamma_5^* = 0.718379069817\ldots$ from the specified fixed-ansatz
degree-8 certificate unconditionally for every nonempty finite $5$-free oriented graph (strictly
larger numerical lower bounds are also proved in this module with different parameter choices). -/
theorem mfree5_gamma5Star_bound {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (hne : Nonempty V) (hm : D.IsMFree 5) :
    ∃ v : V, gamma5Star * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ) := by
  have hb := gamma5Star_bounds_12
  obtain ⟨hw, hth, hadj, _⟩ := m5_sos_signs
  obtain ⟨_, _, hinv⟩ := m5_inv_eq gamma5Star_root
  apply mfree_seymour_bound_of_certificate D (m := 5) (by decide) hne hm
    (μ := gamma5Star) (α := 2 / 75) (w := wParam 3 (2 / 75 : ℝ) gamma5Star)
    (θ := thetaParam 3 (2 / 75 : ℝ) gamma5Star)
    (by linarith) (by linarith) (by norm_num) hw hth (by simpa using hadj)
  intro y1 y2 y3 y4 hi4 hx21 hx22 hx32 hx33
  rw [hinv] at hi4 hx21 hx22 hx32 hx33 ⊢
  simpa using m5_sos_nonpos y1 y2 y3 y4 hi4 hx21 hx22 hx32 hx33

/-- **Theorem `thm:mfree` (Complete $m \in \{3, 4, 5, 6\}$ Statement, Unconditional Pure-Kernel):**
Combines `mfree3_seymour_bound`, `mfree4_seymour_bound`, `mfree5_seymour_bound`, and
`mfree6_seymour_bound` into a single closed declaration. -/
theorem paper_thm_mfree :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj],
      Nonempty V → D.IsMFree 3 →
      ∃ v : V, (7203 / 10000 : ℝ) * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj],
      Nonempty V → D.IsMFree 4 →
      ∃ v : V, (361 / 500 : ℝ) * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj],
      Nonempty V → D.IsMFree 5 →
      ∃ v : V, (1807 / 2500 : ℝ) * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj],
      Nonempty V → D.IsMFree 6 →
      ∃ v : V, (3617 / 5000 : ℝ) * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ)) :=
  ⟨fun D _ hne hm => mfree3_seymour_bound D hne hm,
   fun D _ hne hm => mfree4_seymour_bound D hne hm,
   fun D _ hne hm => mfree5_seymour_bound D hne hm,
   fun D _ hne hm => mfree6_seymour_bound D hne hm⟩

end MainMFreeTheorems

end SeymourSNC
