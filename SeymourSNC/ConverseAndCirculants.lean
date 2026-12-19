/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import SeymourSNC.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Tactic

/-!
# Distance-2 Reciprocity, Dense Regular Converse-Invariance, and Period-3 Circulant Rigidity

Formalizes Prong 2 (Converse Symmetry) of the companion paper (`seymour-second-neighborhood`):

- **Proposition 2.1 (`sum_secondInDeg_eq_sum_secondOutDeg`, `sum_converse_deficit_eq_zero`,
  `converse_seymourTight_iff_le`, `converse_seymourTight_iff_ge`):**
  Unconditional distance-2 reciprocity $\sum_v |N^{--}(v)| = \sum_v |N^{++}(v)|$ for every
  finite oriented graph and zero-sum converse deficit for Eulerian Seymour-tight graphs.
- **Theorem 2.2 (`dense_regular_converse_seymourTight`,
  `regular_three_order_nine_converse_seymourTight`):**
  Advances Guo–Kang–Zwaneveld (`arXiv:2603.29626v1` §8 Conjecture 8.2) unconditionally
  for every $k$-regular ($k \ge 1$) Seymour-tight oriented graph on $n \le 2k + 2$ vertices
  via the digon-free Trap Source-Uniqueness Bijection $\pi : V \to V$, and at
  $(k = 3, n = 9 = 2k + 3)$ via $\vec{C}_3$ trap in-degree saturation.
- **Theorem 2.3 (`lexProd_D6_isEulerian_iff`, `lexProd_D6_period3_rigidity`):**
  Generalized lexicographic product $D_6[G_0, \dots, G_5]$ over $D_6 = \mathrm{Circ}(\mathbb{Z}_6; \{1, 2\})$,
  exact out/in/second-out/second-in degree identities, and full period-3 rigidity under the
  SSNC-per-mod-3-pair hypothesis (Guo–Kang–Zwaneveld §8 Open Problem 8.3).
-/

@[expose] public section

namespace SeymourSNC

open Finset

namespace OrientedGraph

/-! ## Proposition 2.1: Distance-2 Reciprocity & Zero-Sum Converse Deficit -/

section Proposition21

variable {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj]

/-- Distance-2 reciprocity: `w ∈ N^{++}(u)` iff `u ∈ N^{--}(w)`. -/
theorem mem_secondOutNbr_iff_mem_secondInNbr (u w : V) :
    w ∈ D.secondOutNbr u ↔ u ∈ D.secondInNbr w := by
  simp only [mem_secondOutNbr, mem_secondInNbr, ne_comm]

/-- Proposition 2.1(a): For every finite oriented graph, `∑ v, |N^{--}(v)| = ∑ v, |N^{++}(v)|`. -/
theorem sum_secondInDeg_eq_sum_secondOutDeg :
    ∑ v : V, D.secondInDeg v = ∑ v : V, D.secondOutDeg v := by
  have h1 : ∀ w : V, D.secondInDeg w = ∑ u : V, if u ∈ D.secondInNbr w then 1 else 0 := by
    intro w
    rw [secondInDeg, ← Finset.card_filter]
    congr 1; ext u; simp
  have h2 : ∀ u : V, D.secondOutDeg u = ∑ w : V, if w ∈ D.secondOutNbr u then 1 else 0 := by
    intro u
    rw [secondOutDeg, ← Finset.card_filter]
    congr 1; ext w; simp
  simp_rw [h1, h2]
  have hswap : ∀ w u : V,
      (if u ∈ D.secondInNbr w then (1 : ℕ) else 0) =
      (if w ∈ D.secondOutNbr u then 1 else 0) := by
    intro w u; simp only [D.mem_secondOutNbr_iff_mem_secondInNbr]
  simp_rw [hswap]
  exact Finset.sum_comm

/-- Proposition 2.1(b): If `D` is Eulerian and Seymour-tight, the converse deficits sum to zero. -/
theorem sum_converse_deficit_eq_zero
    (hE : D.IsEulerian) (hST : D.IsSeymourTight) :
    ∑ v : V, ((D.secondInDeg v : ℤ) - (D.inDeg v : ℤ)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ v : V, (D.secondInDeg v : ℤ)) = ∑ v : V, (D.secondOutDeg v : ℤ) := by
    exact_mod_cast D.sum_secondInDeg_eq_sum_secondOutDeg
  have h2 : (∑ v : V, (D.secondOutDeg v : ℤ)) = ∑ v : V, (D.inDeg v : ℤ) := by
    apply Finset.sum_congr rfl; intro v _
    exact_mod_cast (hST v).trans (hE v)
  omega

/-- For an Eulerian Seymour-tight oriented graph, `D.converse` is Seymour-tight iff
`|N^{--}(v)| ≤ |N^-(v)|` everywhere. -/
theorem converse_seymourTight_iff_le
    (hE : D.IsEulerian) (hST : D.IsSeymourTight) :
    D.converse.IsSeymourTight ↔ ∀ v : V, D.secondInDeg v ≤ D.inDeg v := by
  rw [D.isSeymourTight_converse_iff]
  constructor
  · intro h v; exact (h v).le
  · intro hle v
    have hsum : ∑ u : V, D.secondInDeg u = ∑ u : V, D.inDeg u := by
      rw [D.sum_secondInDeg_eq_sum_secondOutDeg]
      apply Finset.sum_congr rfl; intro u _
      exact (hST u).trans (hE u)
    have hdiff : ∑ u : V, (D.inDeg u - D.secondInDeg u) = 0 := by
      have hadd : ∑ u : V, (D.inDeg u - D.secondInDeg u) + ∑ u : V, D.secondInDeg u =
          ∑ u : V, D.inDeg u := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        exact Nat.sub_add_cancel (hle u)
      omega
    have hv0 : D.inDeg v - D.secondInDeg v = 0 :=
      (Finset.sum_eq_zero_iff.mp hdiff) v (Finset.mem_univ v)
    have hvle := hle v
    omega

/-- For an Eulerian Seymour-tight oriented graph, `D.converse` is Seymour-tight iff
`|N^-(v)| ≤ |N^{--}(v)|` everywhere. -/
theorem converse_seymourTight_iff_ge
    (hE : D.IsEulerian) (hST : D.IsSeymourTight) :
    D.converse.IsSeymourTight ↔ ∀ v : V, D.inDeg v ≤ D.secondInDeg v := by
  rw [D.isSeymourTight_converse_iff]
  constructor
  · intro h v; exact (h v).ge
  · intro hge v
    have hsum : ∑ u : V, D.secondInDeg u = ∑ u : V, D.inDeg u := by
      rw [D.sum_secondInDeg_eq_sum_secondOutDeg]
      apply Finset.sum_congr rfl; intro u _
      exact (hST u).trans (hE u)
    have hdiff : ∑ u : V, (D.secondInDeg u - D.inDeg u) = 0 := by
      have hadd : ∑ u : V, (D.secondInDeg u - D.inDeg u) + ∑ u : V, D.inDeg u =
          ∑ u : V, D.secondInDeg u := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u _
        exact Nat.sub_add_cancel (hge u)
      omega
    have hv0 : D.secondInDeg v - D.inDeg v = 0 :=
      (Finset.sum_eq_zero_iff.mp hdiff) v (Finset.mem_univ v)
    have hvge := hge v
    omega

end Proposition21

/-! ## Theorem 2.2: Dense Regular Converse-Invariance (GKZ §8 Conjecture 8.2) -/

section Theorem22

variable {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj]

/-- The set of vertices unreachable from `v` within distance 2. -/
def missedFrom (v : V) : Finset V :=
  Finset.univ \ insert v (D.outNbr v ∪ D.secondOutNbr v)

/-- The set of vertices that cannot reach `w` within distance 2. -/
def missedTo (w : V) : Finset V :=
  Finset.univ \ insert w (D.inNbr w ∪ D.secondInNbr w)

/-- The trap of target `w`: `T(w) = V \ ({w} ∪ N^-(w))`. -/
def trap (w : V) : Finset V :=
  Finset.univ \ insert w (D.inNbr w)

theorem mem_missedFrom_iff_mem_missedTo (v w : V) :
    w ∈ D.missedFrom v ↔ v ∈ D.missedTo w := by
  simp only [missedFrom, missedTo, mem_sdiff, mem_univ, true_and, mem_insert, mem_union,
    mem_outNbr, mem_inNbr, not_or]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Ne.symm h1, h2, fun h => h3 ((D.mem_secondOutNbr_iff_mem_secondInNbr v w).mpr h)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨Ne.symm h1, h2, fun h => h3 ((D.mem_secondOutNbr_iff_mem_secondInNbr v w).mp h)⟩

/-- Partition of `V` around `v`: `1 + d^+(v) + d^{++}(v) + |missedFrom v| = |V|`. -/
theorem card_missedFrom_add (v : V) :
    1 + D.outDeg v + D.secondOutDeg v + (D.missedFrom v).card = Fintype.card V := by
  let reach := insert v (D.outNbr v ∪ D.secondOutNbr v)
  have hv : v ∉ D.outNbr v ∪ D.secondOutNbr v := by
    simp [D.not_mem_outNbr_self, D.not_mem_secondOutNbr_self]
  have hrc : reach.card = 1 + D.outDeg v + D.secondOutDeg v := by
    rw [Finset.card_insert_of_notMem hv,
        Finset.card_union_of_disjoint (D.disjoint_outNbr_secondOutNbr v)]
    unfold outDeg secondOutDeg; omega
  have hsdiff : (D.missedFrom v).card + reach.card = Fintype.card V := by
    simpa [missedFrom, reach, Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ reach)
  omega

/-- Partition of `V` around `w`: `1 + d^-(w) + d^{--}(w) + |missedTo w| = |V|`. -/
theorem card_missedTo_add (w : V) :
    1 + D.inDeg w + D.secondInDeg w + (D.missedTo w).card = Fintype.card V := by
  let reach := insert w (D.inNbr w ∪ D.secondInNbr w)
  have hw : w ∉ D.inNbr w ∪ D.secondInNbr w := by
    simp [D.not_mem_inNbr_self, D.not_mem_secondInNbr_self]
  have hrc : reach.card = 1 + D.inDeg w + D.secondInDeg w := by
    rw [Finset.card_insert_of_notMem hw,
        Finset.card_union_of_disjoint (D.disjoint_inNbr_secondInNbr w)]
    unfold inDeg secondInDeg; omega
  have hsdiff : (D.missedTo w).card + reach.card = Fintype.card V := by
    simpa [missedTo, reach, Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ reach)
  omega

theorem card_trap_add (w : V) :
    1 + D.inDeg w + (D.trap w).card = Fintype.card V := by
  let S := insert w (D.inNbr w)
  have hw : w ∉ D.inNbr w := D.not_mem_inNbr_self w
  have hSc : S.card = 1 + D.inDeg w := by
    rw [Finset.card_insert_of_notMem hw]; unfold inDeg; omega
  have hsdiff : (D.trap w).card + S.card = Fintype.card V := by
    simpa [trap, S, Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  omega

/-- Every vertex in `missedTo w` lies in `trap w` and sends all its out-neighbors inside
`trap w \ {v}`. -/
theorem outNbr_subset_trap_erase_of_mem_missedTo {v w : V} (hv : v ∈ D.missedTo w) :
    v ∈ D.trap w ∧ D.outNbr v ⊆ (D.trap w).erase v := by
  simp only [missedTo, mem_sdiff, mem_univ, true_and, mem_insert, mem_union,
    mem_inNbr, mem_secondInNbr, not_or] at hv
  rcases hv with ⟨hne, hna, hn2⟩
  refine ⟨?_, ?_⟩
  · simp [trap, hne, hna]
  · intro u hu
    have huv : D.adj v u := D.mem_outNbr.mp hu
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · intro hEq; exact D.loopless u (hEq ▸ huv)
    · simp only [trap, mem_sdiff, mem_univ, true_and, mem_insert, mem_inNbr, not_or]
      refine ⟨?_, ?_⟩
      · intro hEq; exact hna (hEq ▸ huv)
      · intro huw; exact hn2 ⟨hne, hna, u, huv, huw⟩

/-- Every nonempty $k$-regular Seymour-tight oriented graph has at least $2k + 1$ vertices. -/
theorem two_mul_add_one_le_card_of_regular_seymourTight
    [Nonempty V] {k : ℕ} (hreg : D.IsRegular k) (hST : D.IsSeymourTight) :
    2 * k + 1 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := D.card_missedFrom_add v
  have ho : D.outDeg v = k := (hreg v).1
  have h2 : D.secondOutDeg v = k := (hST v).trans ho
  omega

/-- Theorem 2.2(1a), Case $n = 2k + 1$: every $k$-regular Seymour-tight graph of order
$2k + 1$ has Seymour-tight converse. -/
theorem regular_seymourTight_converse_of_card_eq_two_mul_add_one
    {k : ℕ} (hcard : Fintype.card V = 2 * k + 1)
    (hreg : D.IsRegular k) (hST : D.IsSeymourTight) :
    D.converse.IsSeymourTight := by
  rw [D.isSeymourTight_converse_iff]
  intro w
  have hm0 : ∀ v : V, (D.missedFrom v).card = 0 := by
    intro v
    have h := D.card_missedFrom_add v
    have ho := (hreg v).1
    have h2 := (hST v).trans ho
    omega
  have hmt0 : D.missedTo w = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    have hw : w ∈ D.missedFrom v := (D.mem_missedFrom_iff_mem_missedTo v w).mpr hv
    have hempty : D.missedFrom v = ∅ := Finset.card_eq_zero.mp (hm0 v)
    rw [hempty] at hw
    exact Finset.notMem_empty w hw
  have h := D.card_missedTo_add w
  have hi := (hreg w).2
  rw [hmt0, Finset.card_empty] at h
  omega

/-- Theorem 2.2(1b), Case $n = 2k + 2$: Trap Source-Uniqueness Bijection proves
`D.converse` is Seymour-tight for every $k \ge 1$. -/
theorem regular_seymourTight_converse_of_card_eq_two_mul_add_two
    {k : ℕ} (hcard : Fintype.card V = 2 * k + 2)
    (hreg : D.IsRegular k) (hST : D.IsSeymourTight) :
    D.converse.IsSeymourTight := by
  have hm1 : ∀ v : V, (D.missedFrom v).card = 1 := by
    intro v
    have h := D.card_missedFrom_add v
    have ho := (hreg v).1
    have h2 := (hST v).trans ho
    omega
  have hex : ∀ v : V, ∃ w : V, D.missedFrom v = {w} :=
    fun v => Finset.card_eq_one.mp (hm1 v)
  let π : V → V := fun v => Classical.choose (hex v)
  have hπ_eq : ∀ v : V, D.missedFrom v = {π v} :=
    fun v => Classical.choose_spec (hex v)
  have hπ_mem : ∀ v w : V, v ∈ D.missedTo w ↔ π v = w := by
    intro v w
    rw [← D.mem_missedFrom_iff_mem_missedTo, hπ_eq v, Finset.mem_singleton, eq_comm]
  have hπ_inj : Function.Injective π := by
    intro v₁ v₂ hEq
    by_contra hne
    set w := π v₁
    have hv₁ : v₁ ∈ D.missedTo w := (hπ_mem v₁ w).mpr rfl
    have hv₂ : v₂ ∈ D.missedTo w := (hπ_mem v₂ w).mpr hEq.symm
    have ⟨hv₁T, hsub₁⟩ := D.outNbr_subset_trap_erase_of_mem_missedTo hv₁
    have ⟨hv₂T, hsub₂⟩ := D.outNbr_subset_trap_erase_of_mem_missedTo hv₂
    have hTcard : (D.trap w).card = k + 1 := by
      have h := D.card_trap_add w; have hi := (hreg w).2; omega
    have hEq₁ : D.outNbr v₁ = (D.trap w).erase v₁ :=
      Finset.eq_of_subset_of_card_le hsub₁ (by
        rw [Finset.card_erase_of_mem hv₁T, hTcard]
        have ho := (hreg v₁).1; unfold outDeg at ho; omega)
    have hEq₂ : D.outNbr v₂ = (D.trap w).erase v₂ :=
      Finset.eq_of_subset_of_card_le hsub₂ (by
        rw [Finset.card_erase_of_mem hv₂T, hTcard]
        have ho := (hreg v₂).1; unfold outDeg at ho; omega)
    have h12 : D.adj v₁ v₂ := by
      rw [← D.mem_outNbr, hEq₁]
      exact Finset.mem_erase.mpr ⟨Ne.symm hne, hv₂T⟩
    have h21 : D.adj v₂ v₁ := by
      rw [← D.mem_outNbr, hEq₂]
      exact Finset.mem_erase.mpr ⟨hne, hv₁T⟩
    exact D.asymm h12 h21
  have hπ_bij : Function.Bijective π := (Finite.injective_iff_bijective).mp hπ_inj
  rw [D.isSeymourTight_converse_iff]
  intro w
  obtain ⟨v, hvEq⟩ := hπ_bij.2 w
  have hmt_eq : D.missedTo w = {v} := by
    ext u
    rw [hπ_mem u w, Finset.mem_singleton]
    constructor
    · intro hu; exact hπ_inj (hu.trans hvEq.symm)
    · intro hu; subst hu; exact hvEq
  have h := D.card_missedTo_add w
  have hi := (hreg w).2
  rw [hmt_eq, Finset.card_singleton] at h
  omega

/-- **Theorem 2.2(1) (Dense Regular Converse-Invariance Theorem):**
For every $k \ge 1$ and every $k$-regular Seymour-tight oriented graph on $n \le 2k + 2$
vertices, the converse $D^{\mathrm{rev}}$ is Seymour-tight. -/
theorem dense_regular_converse_seymourTight
    {k : ℕ} (hle : Fintype.card V ≤ 2 * k + 2)
    (hreg : D.IsRegular k) (hST : D.IsSeymourTight) :
    D.converse.IsSeymourTight := by
  by_cases hne : Nonempty V
  · have hge := D.two_mul_add_one_le_card_of_regular_seymourTight hreg hST
    have hcases : Fintype.card V = 2 * k + 1 ∨ Fintype.card V = 2 * k + 2 := by omega
    rcases hcases with h1 | h2
    · exact D.regular_seymourTight_converse_of_card_eq_two_mul_add_one h1 hreg hST
    · exact D.regular_seymourTight_converse_of_card_eq_two_mul_add_two h2 hreg hST
  · rw [D.isSeymourTight_converse_iff]
    intro v; exact absurd ⟨v⟩ hne

/-- **Theorem 2.2(2) ($k = 3, n = 9$ Converse-Invariance via $\vec{C}_3$ Trap Obstruction):**
Every $3$-regular Seymour-tight oriented graph on $9$ vertices has Seymour-tight converse. -/
theorem regular_three_order_nine_converse_seymourTight
    (hcard : Fintype.card V = 9)
    (hreg : D.IsRegular 3) (hST : D.IsSeymourTight) :
    D.converse.IsSeymourTight := by
  have hE : D.IsEulerian := D.isEulerian_of_isRegular hreg
  rw [D.converse_seymourTight_iff_ge hE hST]
  intro w
  have hmt_add := D.card_missedTo_add w
  have hiw : D.inDeg w = 3 := (hreg w).2
  suffices hle2 : (D.missedTo w).card ≤ 2 by omega
  by_contra hgt2
  set M := D.missedTo w
  set T := D.trap w
  set R := T \ M
  set s := M.card
  have hs3 : 3 ≤ s := by change ¬ s ≤ 2 at hgt2; omega
  have hTcard : T.card = 5 := by
    have h := D.card_trap_add w
    change 1 + D.inDeg w + T.card = Fintype.card V at h
    omega
  have hMsubT : M ⊆ T := by
    intro v hv; exact (D.outNbr_subset_trap_erase_of_mem_missedTo hv).1
  have hRcard : R.card = 5 - s := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hMsubT, hTcard]
  have hsle5 : s ≤ 5 := by
    calc s = M.card := rfl
      _ ≤ T.card := Finset.card_le_card hMsubT
      _ = 5 := hTcard
  have hv_split : ∀ v ∈ M, (D.outNbr v ∩ M).card + (D.outNbr v ∩ R).card = 3 := by
    intro v hv
    have hsubT : D.outNbr v ⊆ T :=
      (D.outNbr_subset_trap_erase_of_mem_missedTo hv).2.trans (Finset.erase_subset v T)
    have hunion : (D.outNbr v ∩ M) ∪ (D.outNbr v ∩ R) = D.outNbr v := by
      ext u
      simp only [mem_union, mem_inter, R, mem_sdiff]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro hu
        by_cases huM : u ∈ M
        · exact Or.inl ⟨hu, huM⟩
        · exact Or.inr ⟨hu, hsubT hu, huM⟩
    have hdisj : Disjoint (D.outNbr v ∩ M) (D.outNbr v ∩ R) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu2).2).2 (Finset.mem_inter.mp hu1).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact (hreg v).1
  have hv_inM_ge : ∀ v ∈ M, s - 2 ≤ (D.outNbr v ∩ M).card := by
    intro v hv
    have hsp := hv_split v hv
    have hRle : (D.outNbr v ∩ R).card ≤ R.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have hsum_ge : s * (s - 2) ≤ ∑ v ∈ M, (D.outNbr v ∩ M).card := by
    calc s * (s - 2) = ∑ _v ∈ M, (s - 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ M, (D.outNbr v ∩ M).card := Finset.sum_le_sum hv_inM_ge
  have hsum_le : 2 * ∑ v ∈ M, (D.outNbr v ∩ M).card ≤ s * (s - 1) :=
    D.two_mul_sum_outDeg_in_subset_le M
  have hs_eq3 : s = 3 := by
    have hcases : s = 3 ∨ s = 4 ∨ s = 5 := by omega
    rcases hcases with h | h | h
    · exact h
    · rw [h] at hsum_ge hsum_le; omega
    · rw [h] at hsum_ge hsum_le; omega
  have hRcard2 : R.card = 2 := by omega
  have hsum_eq3 : ∑ v ∈ M, (D.outNbr v ∩ M).card = 3 := by
    rw [hs_eq3] at hsum_ge hsum_le; omega
  have hv_eq_R : ∀ v ∈ M, R ⊆ D.outNbr v := by
    intro v hv
    have hge1 : ∀ u ∈ M, 1 ≤ (D.outNbr u ∩ M).card := by
      intro u hu; have := hv_inM_ge u hu; omega
    have hdiff0 : ∑ u ∈ M, ((D.outNbr u ∩ M).card - 1) = 0 := by
      have hadd : ∑ u ∈ M, ((D.outNbr u ∩ M).card - 1) + ∑ _u ∈ M, (1 : ℕ) =
          ∑ u ∈ M, (D.outNbr u ∩ M).card := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro u hu
        exact Nat.sub_add_cancel (hge1 u hu)
      rw [Finset.sum_const, smul_eq_mul, mul_one] at hadd
      omega
    have hv1 : (D.outNbr v ∩ M).card = 1 := by
      have h0 := (Finset.sum_eq_zero_iff.mp hdiff0) v hv
      have := hge1 v hv
      omega
    have hsp := hv_split v hv
    have hvRcard : (D.outNbr v ∩ R).card = R.card := by omega
    have hEqR : D.outNbr v ∩ R = R :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right hvRcard.ge
    intro r hr
    rw [← hEqR] at hr
    exact (Finset.mem_inter.mp hr).1
  have hw_not_adj_R : ∀ r ∈ R, ¬ D.adj w r := by
    intro r hr hwr
    have hMsubIn : M ⊆ D.inNbr r := by
      intro v hv
      exact D.mem_inNbr.mpr (D.mem_outNbr.mp (hv_eq_R v hv hr))
    have hEqIn : M = D.inNbr r :=
      Finset.eq_of_subset_of_card_le hMsubIn (by
        have hir : (D.inNbr r).card = 3 := (hreg r).2
        omega)
    have hwIn : w ∈ D.inNbr r := D.mem_inNbr.mpr hwr
    rw [← hEqIn] at hwIn
    have hwT : w ∈ T := hMsubT hwIn
    simp [T, trap] at hwT
  have hw_out_sub_M : D.outNbr w ⊆ M := by
    intro u hu
    have huw : D.adj w u := D.mem_outNbr.mp hu
    have huT : u ∈ T := by
      simp only [T, trap, mem_sdiff, mem_univ, true_and, mem_insert, mem_inNbr, not_or]
      exact ⟨fun h => D.loopless w (h ▸ huw), D.asymm huw⟩
    by_contra huM
    have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨huT, huM⟩
    exact hw_not_adj_R u huR huw
  have hw_out_eq_M : D.outNbr w = M :=
    Finset.eq_of_subset_of_card_le hw_out_sub_M (by
      have how : (D.outNbr w).card = 3 := (hreg w).1
      omega)
  have hw_sec_sub_R : D.secondOutNbr w ⊆ R := by
    intro z hz
    rcases D.mem_secondOutNbr.mp hz with ⟨_, hnwz, u, hwu, huz⟩
    have huM : u ∈ M := by rw [← hw_out_eq_M]; exact D.mem_outNbr.mpr hwu
    have hzT : z ∈ T :=
      ((D.outNbr_subset_trap_erase_of_mem_missedTo huM).2.trans (Finset.erase_subset u T))
        (D.mem_outNbr.mpr huz)
    have hzM : z ∉ M := by
      intro hzM'; rw [← hw_out_eq_M] at hzM'; exact hnwz (D.mem_outNbr.mp hzM')
    exact Finset.mem_sdiff.mpr ⟨hzT, hzM⟩
  have hsec_le : D.secondOutDeg w ≤ 2 := by
    calc D.secondOutDeg w = (D.secondOutNbr w).card := rfl
      _ ≤ R.card := Finset.card_le_card hw_sec_sub_R
      _ = 2 := hRcard2
  have hst_w : D.secondOutDeg w = 3 := (hST w).trans (hreg w).1
  omega

end Theorem22

end OrientedGraph

open OrientedGraph

/-! ## Concrete $k = 3, n = 9$ Witnesses & Theorem 2.3 (Period-3 Circulant Rigidity) -/

/-- Concrete $k = 3, n = 9$ witness 1: $\mathrm{Circ}(\mathbb{Z}_9; \{1, 2, 3\})$. -/
def Circ9_123 : OrientedGraph (Fin 9) where
  adj u v := let d := (v.val + 9 - u.val) % 9; d = 1 ∨ d = 2 ∨ d = 3
  loopless v := by dsimp; omega
  asymm {u v} h1 h2 := by dsimp at h1 h2; omega

instance circ9_123DecidableRel : DecidableRel Circ9_123.adj :=
  fun u v => inferInstanceAs (Decidable (let d := (v.val + 9 - u.val) % 9; d = 1 ∨ d = 2 ∨ d = 3))

theorem circ9_123_regular_tight_converse :
    Circ9_123.IsRegular 3 ∧ Circ9_123.IsSeymourTight ∧ Circ9_123.converse.IsSeymourTight := by
  have hreg : Circ9_123.IsRegular 3 := fun v => by fin_cases v <;> decide
  have hst : Circ9_123.IsSeymourTight := fun v => by
    unfold IsSeymourTightVertex; fin_cases v <;> decide
  exact ⟨hreg, hst, Circ9_123.regular_three_order_nine_converse_seymourTight (by simp) hreg hst⟩

/-- Concrete $k = 3, n = 9$ witness 2: $\vec{C}_3[E_3, E_3, E_3]$. -/
def C3BlowupE3 : OrientedGraph (Fin 9) where
  adj u v := (v.val / 3 + 3 - u.val / 3) % 3 = 1
  loopless v := by omega
  asymm {u v} h1 h2 := by omega

instance c3BlowupE3DecidableRel : DecidableRel C3BlowupE3.adj :=
  fun u v => inferInstanceAs (Decidable ((v.val / 3 + 3 - u.val / 3) % 3 = 1))

theorem c3BlowupE3_regular_tight_converse :
    C3BlowupE3.IsRegular 3 ∧ C3BlowupE3.IsSeymourTight ∧ C3BlowupE3.converse.IsSeymourTight := by
  have hreg : C3BlowupE3.IsRegular 3 := fun v => by fin_cases v <;> decide
  have hst : C3BlowupE3.IsSeymourTight := fun v => by
    unfold IsSeymourTightVertex; fin_cases v <;> decide
  exact ⟨hreg, hst, C3BlowupE3.regular_three_order_nine_converse_seymourTight (by simp) hreg hst⟩

section Theorem23

/-- The 6-vertex 2-regular Seymour-tight circulant $D_6 = \mathrm{Circ}(\mathbb{Z}_6; \{1, 2\})$. -/
theorem D6_loopless (i : Fin 6) : ¬ (let d := (i.val + 6 - i.val) % 6; d = 1 ∨ d = 2) := by
  dsimp; omega

theorem D6_asymm {i j : Fin 6}
    (h1 : let d := (j.val + 6 - i.val) % 6; d = 1 ∨ d = 2)
    (h2 : let d := (i.val + 6 - j.val) % 6; d = 1 ∨ d = 2) : False := by
  dsimp at h1 h2; omega

def D6 : OrientedGraph (Fin 6) where
  adj i j := let d := (j.val + 6 - i.val) % 6; d = 1 ∨ d = 2
  loopless := D6_loopless
  asymm := D6_asymm

instance d6DecidableRel : DecidableRel D6.adj :=
  fun i j => inferInstanceAs (Decidable (let d := (j.val + 6 - i.val) % 6; d = 1 ∨ d = 2))

theorem D6_isRegular_two : D6.IsRegular 2 := fun v => by fin_cases v <;> decide

theorem D6_isSeymourTight : D6.IsSeymourTight := fun v => by
  unfold IsSeymourTightVertex; fin_cases v <;> decide

theorem D6_converse_isSeymourTight : D6.converse.IsSeymourTight :=
  D6.dense_regular_converse_seymourTight (by simp) D6_isRegular_two D6_isSeymourTight

theorem lexProd_asymm {I : Type*} {F : I → Type*} (Q : OrientedGraph I)
    (G : ∀ i : I, OrientedGraph (F i)) {a b : Σ i : I, F i}
    (h1 : Q.adj a.1 b.1 ∨ ∃ h : a.1 = b.1, (G a.1).adj a.2 (h ▸ b.2))
    (h2 : Q.adj b.1 a.1 ∨ ∃ h : b.1 = a.1, (G b.1).adj b.2 (h ▸ a.2)) : False := by
  rcases h1 with hQ1 | ⟨heq1, hG1⟩
  · rcases h2 with hQ2 | ⟨heq2, _⟩
    · exact Q.asymm hQ1 hQ2
    · rw [heq2] at hQ1; exact Q.loopless a.1 hQ1
  · rcases h2 with hQ2 | ⟨heq2, hG2⟩
    · rw [heq1] at hQ2; exact Q.loopless b.1 hQ2
    · rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩
      dsimp at heq1 heq2 hG1 hG2
      subst heq1
      exact (G i).asymm hG1 hG2

/-- Generalized lexicographic product $Q[G_0, \dots, G_{m-1}]$ on the sigma type $\Sigma_i F_i$. -/
def lexProd {I : Type*} {F : I → Type*} (Q : OrientedGraph I)
    (G : ∀ i : I, OrientedGraph (F i)) : OrientedGraph (Σ i : I, F i) where
  adj a b := Q.adj a.1 b.1 ∨ ∃ h : a.1 = b.1, (G a.1).adj a.2 (h ▸ b.2)
  loopless a h := Or.elim h (Q.loopless a.1) (fun h1 => Exists.elim h1 fun _ hG => (G a.1).loopless a.2 hG)
  asymm := lexProd_asymm Q G

instance lexProdDecidableRel {I : Type*} [DecidableEq I] {F : I → Type*}
    (Q : OrientedGraph I) [DecidableRel Q.adj]
    (G : ∀ i : I, OrientedGraph (F i)) [∀ i, DecidableRel (G i).adj] :
    DecidableRel (lexProd Q G).adj := fun a b =>
  if hQ : Q.adj a.1 b.1 then isTrue (Or.inl hQ)
  else if heq : a.1 = b.1 then
    if hG : (G a.1).adj a.2 (heq ▸ b.2) then isTrue (Or.inr ⟨heq, hG⟩)
    else isFalse (fun h => Or.elim h hQ (fun ⟨_, hG'⟩ => hG hG'))
  else isFalse (fun h => Or.elim h hQ (fun ⟨h', _⟩ => heq h'))

variable {F : Fin 6 → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] [∀ i, Nonempty (F i)]
  (G : ∀ i : Fin 6, OrientedGraph (F i)) [∀ i, DecidableRel (G i).adj]

private theorem D6_adj_iff (i j : Fin 6) : D6.adj i j ↔ j = i + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem D6_adj_rev_iff (i j : Fin 6) : D6.adj j i ↔ j = i + 4 ∨ j = i + 5 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem D6_secOut_iff (i j : Fin 6) :
    (j ≠ i ∧ ¬ D6.adj i j ∧ ∃ k, D6.adj i k ∧ D6.adj k j) ↔ j = i + 3 ∨ j = i + 4 := by
  fin_cases i <;> fin_cases j <;> decide

private theorem D6_secIn_iff (i j : Fin 6) :
    (j ≠ i ∧ ¬ D6.adj j i ∧ ∃ k, D6.adj j k ∧ D6.adj k i) ↔ j = i + 2 ∨ j = i + 3 := by
  fin_cases i <;> fin_cases j <;> decide

omit [∀ i, DecidableEq (F i)] [∀ i, Nonempty (F i)] in
/-- Exact out-degree formula in $D_6[G_0, \dots, G_5]$. -/
theorem outDeg_lexProd_D6 (i : Fin 6) (x : F i) :
    (lexProd D6 G).outDeg ⟨i, x⟩ =
      Fintype.card (F (i + 1)) + Fintype.card (F (i + 2)) + (G i).outDeg x := by
  change (Finset.univ.filter (fun b : Σ j, F j => (lexProd D6 G).adj ⟨i, x⟩ b)).card = _
  have hfilt : (Finset.univ.filter (fun b : Σ j, F j => (lexProd D6 G).adj ⟨i, x⟩ b)) =
      Finset.univ.sigma (fun j : Fin 6 =>
        if j = i + 1 ∨ j = i + 2 then Finset.univ
        else if h : i = j then h ▸ (G i).outNbr x
        else ∅) := by
    ext ⟨j, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_sigma]
    by_cases h12 : j = i + 1 ∨ j = i + 2
    · simp only [h12, ↓reduceIte, mem_univ, iff_true]
      exact Or.inl ((D6_adj_iff i j).mpr h12)
    · by_cases hij : i = j
      · subst hij
        simp only [h12, ↓reduceIte, ↓reduceDIte, mem_outNbr]
        constructor
        · rintro (hQ | ⟨_, hG⟩)
          · exact absurd ((D6_adj_iff i i).mp hQ) h12
          · exact hG
        · intro hG; exact Or.inr ⟨rfl, hG⟩
      · simp only [h12, hij, ↓reduceIte, ↓reduceDIte, notMem_empty, iff_false]
        rintro (hQ | ⟨h, _⟩)
        · exact h12 ((D6_adj_iff i j).mp hQ)
        · exact hij h
  rw [hfilt, Finset.card_sigma]
  have hsplit : ∀ j : Fin 6,
      (if j = i + 1 ∨ j = i + 2 then (Finset.univ : Finset (F j))
        else if h : i = j then h ▸ (G i).outNbr x
        else ∅).card =
      (if j = i + 1 then Fintype.card (F j) else 0) +
      (if j = i + 2 then Fintype.card (F j) else 0) +
      (if j = i then (G i).outDeg x else 0) := by
    intro j
    have hne12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    have hne10 : i + 1 ≠ i := by fin_cases i <;> decide
    have hne20 : i + 2 ≠ i := by fin_cases i <;> decide
    by_cases hj1 : j = i + 1
    · subst hj1; simp [hne12, hne10]
    · by_cases hj2 : j = i + 2
      · subst hj2; simp [hj1, hne20]
      · by_cases hj0 : j = i
        · subst hj0; simp [hj1, hj2, outDeg]
        · have hij : i ≠ j := Ne.symm hj0
          simp [hj1, hj2, hj0, hij]
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [∀ i, DecidableEq (F i)] [∀ i, Nonempty (F i)] in
/-- Exact in-degree formula in $D_6[G_0, \dots, G_5]$. -/
theorem inDeg_lexProd_D6 (i : Fin 6) (x : F i) :
    (lexProd D6 G).inDeg ⟨i, x⟩ =
      Fintype.card (F (i + 4)) + Fintype.card (F (i + 5)) + (G i).inDeg x := by
  change (Finset.univ.filter (fun b : Σ j, F j => (lexProd D6 G).adj b ⟨i, x⟩)).card = _
  have hfilt : (Finset.univ.filter (fun b : Σ j, F j => (lexProd D6 G).adj b ⟨i, x⟩)) =
      Finset.univ.sigma (fun j : Fin 6 =>
        if j = i + 4 ∨ j = i + 5 then Finset.univ
        else if h : i = j then h ▸ (G i).inNbr x
        else ∅) := by
    ext ⟨j, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_sigma]
    by_cases h45 : j = i + 4 ∨ j = i + 5
    · simp only [h45, ↓reduceIte, mem_univ, iff_true]
      exact Or.inl ((D6_adj_rev_iff i j).mpr h45)
    · by_cases hij : i = j
      · subst hij
        simp only [h45, ↓reduceIte, ↓reduceDIte, mem_inNbr]
        constructor
        · rintro (hQ | ⟨_, hG⟩)
          · exact absurd ((D6_adj_rev_iff i i).mp hQ) h45
          · exact hG
        · intro hG; exact Or.inr ⟨rfl, hG⟩
      · simp only [h45, hij, ↓reduceIte, ↓reduceDIte, notMem_empty, iff_false]
        rintro (hQ | ⟨h, _⟩)
        · exact h45 ((D6_adj_rev_iff i j).mp hQ)
        · exact hij h.symm
  rw [hfilt, Finset.card_sigma]
  have hsplit : ∀ j : Fin 6,
      (if j = i + 4 ∨ j = i + 5 then (Finset.univ : Finset (F j))
        else if h : i = j then h ▸ (G i).inNbr x
        else ∅).card =
      (if j = i + 4 then Fintype.card (F j) else 0) +
      (if j = i + 5 then Fintype.card (F j) else 0) +
      (if j = i then (G i).inDeg x else 0) := by
    intro j
    have hne45 : i + 4 ≠ i + 5 := by fin_cases i <;> decide
    have hne40 : i + 4 ≠ i := by fin_cases i <;> decide
    have hne50 : i + 5 ≠ i := by fin_cases i <;> decide
    by_cases hj4 : j = i + 4
    · subst hj4; simp [hne45, hne40]
    · by_cases hj5 : j = i + 5
      · subst hj5; simp [hj4, hne50]
      · by_cases hj0 : j = i
        · subst hj0; simp [hj4, hj5, inDeg]
        · have hij : i ≠ j := Ne.symm hj0
          simp [hj4, hj5, hj0, hij]
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact second out-degree formula in $D_6[G_0, \dots, G_5]$ (nonempty fibers). -/
theorem secondOutDeg_lexProd_D6 (i : Fin 6) (x : F i) :
    (lexProd D6 G).secondOutDeg ⟨i, x⟩ =
      Fintype.card (F (i + 3)) + Fintype.card (F (i + 4)) + (G i).secondOutDeg x := by
  change (Finset.univ.filter (fun b : Σ j, F j =>
      b ≠ ⟨i, x⟩ ∧ ¬ (lexProd D6 G).adj ⟨i, x⟩ b ∧
      ∃ u, (lexProd D6 G).adj ⟨i, x⟩ u ∧ (lexProd D6 G).adj u b)).card = _
  have hfilt : (Finset.univ.filter (fun b : Σ j, F j =>
      b ≠ ⟨i, x⟩ ∧ ¬ (lexProd D6 G).adj ⟨i, x⟩ b ∧
      ∃ u, (lexProd D6 G).adj ⟨i, x⟩ u ∧ (lexProd D6 G).adj u b)) =
      Finset.univ.sigma (fun j : Fin 6 =>
        if j = i + 3 ∨ j = i + 4 then Finset.univ
        else if h : i = j then h ▸ (G i).secondOutNbr x
        else ∅) := by
    ext ⟨j, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_sigma]
    by_cases h34 : j = i + 3 ∨ j = i + 4
    · simp only [h34, ↓reduceIte, mem_univ, iff_true]
      obtain ⟨hneij, hnaQ, k, hik, hkj⟩ := (D6_secOut_iff i j).mpr h34
      refine ⟨fun h => hneij (congr_arg Sigma.fst h), ?_, ?_⟩
      · rintro (hQ | ⟨heq, _⟩)
        · exact hnaQ hQ
        · exact hneij heq.symm
      · obtain ⟨z⟩ := ‹∀ r : Fin 6, Nonempty (F r)› k
        exact ⟨⟨k, z⟩, Or.inl hik, Or.inl hkj⟩
    · by_cases hij : i = j
      · subst hij
        simp only [h34, ↓reduceIte, ↓reduceDIte, mem_secondOutNbr]
        constructor
        · rintro ⟨hne, hna, ⟨k, z⟩, h1, h2⟩
          refine ⟨fun hEq => hne (by subst hEq; rfl), fun hG => hna (Or.inr ⟨rfl, hG⟩), ?_⟩
          rcases h1 with hQ1 | ⟨heq1, hG1⟩
          · rcases h2 with hQ2 | ⟨heq2, _⟩
            · exact absurd hQ2 (D6.asymm hQ1)
            · dsimp at heq2; subst heq2; exact absurd hQ1 (D6.loopless k)
          · rcases h2 with hQ2 | ⟨heq2, hG2⟩
            · dsimp at heq1; subst heq1; exact absurd hQ2 (D6.loopless _)
            · dsimp at heq1 heq2 hG1 hG2
              subst heq1
              exact ⟨z, hG1, hG2⟩
        · rintro ⟨hney, hnaG, z, h1, h2⟩
          refine ⟨fun hEq => hney (eq_of_heq (Sigma.mk.inj hEq).2), ?_,
            ⟨i, z⟩, Or.inr ⟨rfl, h1⟩, Or.inr ⟨rfl, h2⟩⟩
          rintro (hQ | ⟨_, hG⟩)
          · exact D6.loopless i hQ
          · exact hnaG hG
      · simp only [h34, hij, ↓reduceIte, ↓reduceDIte, notMem_empty, iff_false]
        rintro ⟨_, hna, ⟨k, z⟩, h1, h2⟩
        have hnaQ : ¬ D6.adj i j := fun h => hna (Or.inl h)
        rcases h1 with hQ1 | ⟨heq1, _⟩
        · rcases h2 with hQ2 | ⟨heq2, _⟩
          · exact h34 ((D6_secOut_iff i j).mp ⟨Ne.symm hij, hnaQ, k, hQ1, hQ2⟩)
          · dsimp at heq2; subst heq2; exact hnaQ hQ1
        · rcases h2 with hQ2 | ⟨heq2, _⟩
          · dsimp at heq1; subst heq1; exact hnaQ hQ2
          · dsimp at heq1 heq2; exact hij (heq1.trans heq2)
  rw [hfilt, Finset.card_sigma]
  have hsplit : ∀ j : Fin 6,
      (if j = i + 3 ∨ j = i + 4 then (Finset.univ : Finset (F j))
        else if h : i = j then h ▸ (G i).secondOutNbr x
        else ∅).card =
      (if j = i + 3 then Fintype.card (F j) else 0) +
      (if j = i + 4 then Fintype.card (F j) else 0) +
      (if j = i then (G i).secondOutDeg x else 0) := by
    intro j
    have hne34 : i + 3 ≠ i + 4 := by fin_cases i <;> decide
    have hne30 : i + 3 ≠ i := by fin_cases i <;> decide
    have hne40 : i + 4 ≠ i := by fin_cases i <;> decide
    by_cases hj3 : j = i + 3
    · subst hj3; simp [hne34, hne30]
    · by_cases hj4 : j = i + 4
      · subst hj4; simp [hj3, hne40]
      · by_cases hj0 : j = i
        · subst hj0; simp [hj3, hj4, secondOutDeg]
        · have hij : i ≠ j := Ne.symm hj0
          simp [hj3, hj4, hj0, hij]
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact second in-degree formula in $D_6[G_0, \dots, G_5]$ (nonempty fibers). -/
theorem secondInDeg_lexProd_D6 (i : Fin 6) (x : F i) :
    (lexProd D6 G).secondInDeg ⟨i, x⟩ =
      Fintype.card (F (i + 2)) + Fintype.card (F (i + 3)) + (G i).secondInDeg x := by
  change (Finset.univ.filter (fun b : Σ j, F j =>
      b ≠ ⟨i, x⟩ ∧ ¬ (lexProd D6 G).adj b ⟨i, x⟩ ∧
      ∃ u, (lexProd D6 G).adj b u ∧ (lexProd D6 G).adj u ⟨i, x⟩)).card = _
  have hfilt : (Finset.univ.filter (fun b : Σ j, F j =>
      b ≠ ⟨i, x⟩ ∧ ¬ (lexProd D6 G).adj b ⟨i, x⟩ ∧
      ∃ u, (lexProd D6 G).adj b u ∧ (lexProd D6 G).adj u ⟨i, x⟩)) =
      Finset.univ.sigma (fun j : Fin 6 =>
        if j = i + 2 ∨ j = i + 3 then Finset.univ
        else if h : i = j then h ▸ (G i).secondInNbr x
        else ∅) := by
    ext ⟨j, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_sigma]
    by_cases h23 : j = i + 2 ∨ j = i + 3
    · simp only [h23, ↓reduceIte, mem_univ, iff_true]
      obtain ⟨hneji, hnaQ, k, hjk, hki⟩ := (D6_secIn_iff i j).mpr h23
      refine ⟨fun h => hneji (congr_arg Sigma.fst h), ?_, ?_⟩
      · rintro (hQ | ⟨heq, _⟩)
        · exact hnaQ hQ
        · exact hneji heq
      · obtain ⟨z⟩ := ‹∀ r : Fin 6, Nonempty (F r)› k
        exact ⟨⟨k, z⟩, Or.inl hjk, Or.inl hki⟩
    · by_cases hij : i = j
      · subst hij
        simp only [h23, ↓reduceIte, ↓reduceDIte, mem_secondInNbr]
        constructor
        · rintro ⟨hne, hna, ⟨k, z⟩, h1, h2⟩
          refine ⟨fun hEq => hne (by subst hEq; rfl), fun hG => hna (Or.inr ⟨rfl, hG⟩), ?_⟩
          rcases h1 with hQ1 | ⟨heq1, hG1⟩
          · rcases h2 with hQ2 | ⟨heq2, _⟩
            · exact absurd hQ2 (D6.asymm hQ1)
            · dsimp at heq2; subst heq2; exact absurd hQ1 (D6.loopless k)
          · rcases h2 with hQ2 | ⟨heq2, hG2⟩
            · dsimp at heq1; subst heq1; exact absurd hQ2 (D6.loopless _)
            · dsimp at heq1 heq2 hG1 hG2
              subst heq1
              exact ⟨z, hG1, hG2⟩
        · rintro ⟨hney, hnaG, z, h1, h2⟩
          refine ⟨fun hEq => hney (eq_of_heq (Sigma.mk.inj hEq).2), ?_,
            ⟨i, z⟩, Or.inr ⟨rfl, h1⟩, Or.inr ⟨rfl, h2⟩⟩
          rintro (hQ | ⟨_, hG⟩)
          · exact D6.loopless i hQ
          · exact hnaG hG
      · simp only [h23, hij, ↓reduceIte, ↓reduceDIte, notMem_empty, iff_false]
        rintro ⟨_, hna, ⟨k, z⟩, h1, h2⟩
        have hnaQ : ¬ D6.adj j i := fun h => hna (Or.inl h)
        rcases h1 with hQ1 | ⟨heq1, _⟩
        · rcases h2 with hQ2 | ⟨heq2, _⟩
          · exact h23 ((D6_secIn_iff i j).mp ⟨Ne.symm hij, hnaQ, k, hQ1, hQ2⟩)
          · dsimp at heq2; subst heq2; exact hnaQ hQ1
        · rcases h2 with hQ2 | ⟨heq2, _⟩
          · dsimp at heq1; subst heq1; exact hnaQ hQ2
          · dsimp at heq1 heq2; exact hij (heq1.trans heq2).symm
  rw [hfilt, Finset.card_sigma]
  have hsplit : ∀ j : Fin 6,
      (if j = i + 2 ∨ j = i + 3 then (Finset.univ : Finset (F j))
        else if h : i = j then h ▸ (G i).secondInNbr x
        else ∅).card =
      (if j = i + 2 then Fintype.card (F j) else 0) +
      (if j = i + 3 then Fintype.card (F j) else 0) +
      (if j = i then (G i).secondInDeg x else 0) := by
    intro j
    have hne23 : i + 2 ≠ i + 3 := by fin_cases i <;> decide
    have hne20 : i + 2 ≠ i := by fin_cases i <;> decide
    have hne30 : i + 3 ≠ i := by fin_cases i <;> decide
    by_cases hj2 : j = i + 2
    · subst hj2; simp [hne23, hne20]
    · by_cases hj3 : j = i + 3
      · subst hj3; simp [hj2, hne30]
      · by_cases hj0 : j = i
        · subst hj0; simp [hj2, hj3, secondInDeg]
        · have hij : i ≠ j := Ne.symm hj0
          simp [hj2, hj3, hj0, hij]
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

omit [∀ i, DecidableEq (F i)] [∀ i, Nonempty (F i)] in
/-- **Theorem 2.3(1):** Under period-3 fiber sizes `|F_{i+3}| = |F_i|`,
`D_6[G_0, ..., G_5]` is Eulerian iff every fiber `G_i` is Eulerian. -/
theorem lexProd_D6_isEulerian_iff
    (hper : ∀ i : Fin 6, Fintype.card (F (i + 3)) = Fintype.card (F i)) :
    (lexProd D6 G).IsEulerian ↔ ∀ i : Fin 6, (G i).IsEulerian := by
  constructor
  · intro hE i x
    have h := hE ⟨i, x⟩
    rw [outDeg_lexProd_D6, inDeg_lexProd_D6] at h
    have h4 : Fintype.card (F (i + 4)) = Fintype.card (F (i + 1)) := by
      have : i + 4 = (i + 1) + 3 := by fin_cases i <;> decide
      rw [this, hper]
    have h5 : Fintype.card (F (i + 5)) = Fintype.card (F (i + 2)) := by
      have : i + 5 = (i + 2) + 3 := by fin_cases i <;> decide
      rw [this, hper]
    omega
  · intro hE ⟨i, x⟩
    rw [outDeg_lexProd_D6, inDeg_lexProd_D6, hE i x]
    have h4 : Fintype.card (F (i + 4)) = Fintype.card (F (i + 1)) := by
      have : i + 4 = (i + 1) + 3 := by fin_cases i <;> decide
      rw [this, hper]
    have h5 : Fintype.card (F (i + 5)) = Fintype.card (F (i + 2)) := by
      have : i + 5 = (i + 2) + 3 := by fin_cases i <;> decide
      rw [this, hper]
    omega

/-- **Theorem 2.3(2) (Period-3 Circulant Blowup Rigidity for §8 Open Problem 8.3):**
Under period-3 fiber sizes `|F_{i+3}| = |F_i|`, whenever each mod-3 fiber pair
`{G_r, G_{r+3}}` ($r \in \{0, 1, 2\}$) has at least one fiber satisfying SSNC,
`O = D_6[G_0, ..., G_5]` is Eulerian and Seymour-tight iff all fibers have equal size
and every `G_i` is Eulerian and Seymour-tight; in that case `O.converse` is Seymour-tight
iff every `G_i.converse` is Seymour-tight. -/
theorem lexProd_D6_period3_rigidity
    (hper : ∀ i : Fin 6, Fintype.card (F (i + 3)) = Fintype.card (F i))
    (hSSNC0 : (∃ x : F 0, (G 0).IsSeymourVertex x) ∨ (∃ x : F 3, (G 3).IsSeymourVertex x))
    (hSSNC1 : (∃ x : F 1, (G 1).IsSeymourVertex x) ∨ (∃ x : F 4, (G 4).IsSeymourVertex x))
    (hSSNC2 : (∃ x : F 2, (G 2).IsSeymourVertex x) ∨ (∃ x : F 5, (G 5).IsSeymourVertex x)) :
    (((lexProd D6 G).IsEulerian ∧ (lexProd D6 G).IsSeymourTight) ↔
      ((∀ i j : Fin 6, Fintype.card (F i) = Fintype.card (F j)) ∧
       (∀ i : Fin 6, (G i).IsEulerian ∧ (G i).IsSeymourTight))) ∧
    ((∀ i j : Fin 6, Fintype.card (F i) = Fintype.card (F j)) →
      ((lexProd D6 G).converse.IsSeymourTight ↔ ∀ i : Fin 6, (G i).converse.IsSeymourTight)) := by
  have hper0 : Fintype.card (F 3) = Fintype.card (F 0) := hper 0
  have hper1 : Fintype.card (F 4) = Fintype.card (F 1) := hper 1
  have hper2 : Fintype.card (F 5) = Fintype.card (F 2) := hper 2
  constructor
  · constructor
    · rintro ⟨hE, hST⟩
      have hEf : ∀ i : Fin 6, (G i).IsEulerian := (lexProd_D6_isEulerian_iff G hper).mp hE
      have h0le2 : Fintype.card (F 0) ≤ Fintype.card (F 2) := by
        rcases hSSNC0 with ⟨x, hx⟩ | ⟨x, hx⟩
        · have ht := hST ⟨0, x⟩
          unfold IsSeymourTightVertex at ht
          rw [secondOutDeg_lexProd_D6, outDeg_lexProd_D6] at ht
          unfold IsSeymourVertex at hx
          change Fintype.card (F 3) + Fintype.card (F 4) + (G 0).secondOutDeg x =
            Fintype.card (F 1) + Fintype.card (F 2) + (G 0).outDeg x at ht
          omega
        · have ht := hST ⟨3, x⟩
          unfold IsSeymourTightVertex at ht
          rw [secondOutDeg_lexProd_D6, outDeg_lexProd_D6] at ht
          unfold IsSeymourVertex at hx
          change Fintype.card (F 0) + Fintype.card (F 1) + (G 3).secondOutDeg x =
            Fintype.card (F 4) + Fintype.card (F 5) + (G 3).outDeg x at ht
          omega
      have h1le0 : Fintype.card (F 1) ≤ Fintype.card (F 0) := by
        rcases hSSNC1 with ⟨x, hx⟩ | ⟨x, hx⟩
        · have ht := hST ⟨1, x⟩
          unfold IsSeymourTightVertex at ht
          rw [secondOutDeg_lexProd_D6, outDeg_lexProd_D6] at ht
          unfold IsSeymourVertex at hx
          change Fintype.card (F 4) + Fintype.card (F 5) + (G 1).secondOutDeg x =
            Fintype.card (F 2) + Fintype.card (F 3) + (G 1).outDeg x at ht
          omega
        · have ht := hST ⟨4, x⟩
          unfold IsSeymourTightVertex at ht
          rw [secondOutDeg_lexProd_D6, outDeg_lexProd_D6] at ht
          unfold IsSeymourVertex at hx
          change Fintype.card (F 1) + Fintype.card (F 2) + (G 4).secondOutDeg x =
            Fintype.card (F 5) + Fintype.card (F 0) + (G 4).outDeg x at ht
          omega
      have h2le1 : Fintype.card (F 2) ≤ Fintype.card (F 1) := by
        rcases hSSNC2 with ⟨x, hx⟩ | ⟨x, hx⟩
        · have ht := hST ⟨2, x⟩
          unfold IsSeymourTightVertex at ht
          rw [secondOutDeg_lexProd_D6, outDeg_lexProd_D6] at ht
          unfold IsSeymourVertex at hx
          change Fintype.card (F 5) + Fintype.card (F 0) + (G 2).secondOutDeg x =
            Fintype.card (F 3) + Fintype.card (F 4) + (G 2).outDeg x at ht
          omega
        · have ht := hST ⟨5, x⟩
          unfold IsSeymourTightVertex at ht
          rw [secondOutDeg_lexProd_D6, outDeg_lexProd_D6] at ht
          unfold IsSeymourVertex at hx
          change Fintype.card (F 2) + Fintype.card (F 3) + (G 5).secondOutDeg x =
            Fintype.card (F 0) + Fintype.card (F 1) + (G 5).outDeg x at ht
          omega
      have hunif : ∀ i j : Fin 6, Fintype.card (F i) = Fintype.card (F j) := by
        intro i j
        have ha : ∀ r : Fin 6, Fintype.card (F r) = Fintype.card (F 0) := by
          intro r
          fin_cases r
          · rfl
          · change Fintype.card (F 1) = Fintype.card (F 0); omega
          · change Fintype.card (F 2) = Fintype.card (F 0); omega
          · change Fintype.card (F 3) = Fintype.card (F 0); omega
          · change Fintype.card (F 4) = Fintype.card (F 0); omega
          · change Fintype.card (F 5) = Fintype.card (F 0); omega
        rw [ha i, ha j]
      refine ⟨hunif, fun i => ⟨hEf i, fun x => ?_⟩⟩
      have ht := hST ⟨i, x⟩
      unfold IsSeymourTightVertex at ht ⊢
      rw [secondOutDeg_lexProd_D6, outDeg_lexProd_D6] at ht
      have h1 := hunif (i + 3) (i + 1)
      have h2 := hunif (i + 4) (i + 2)
      omega
    · rintro ⟨hunif, hfib⟩
      refine ⟨(lexProd_D6_isEulerian_iff G hper).mpr (fun i => (hfib i).1), ?_⟩
      intro ⟨i, x⟩
      unfold IsSeymourTightVertex
      rw [secondOutDeg_lexProd_D6, outDeg_lexProd_D6, (hfib i).2 x]
      rw [hunif (i + 3) (i + 1), hunif (i + 4) (i + 2)]
  · intro hunif
    rw [isSeymourTight_converse_iff]
    simp_rw [isSeymourTight_converse_iff]
    constructor
    · intro h i x
      have hi := h ⟨i, x⟩
      rw [secondInDeg_lexProd_D6, inDeg_lexProd_D6,
          hunif (i + 2) (i + 4), hunif (i + 3) (i + 5)] at hi
      omega
    · intro h ⟨i, x⟩
      rw [secondInDeg_lexProd_D6, inDeg_lexProd_D6,
          hunif (i + 2) (i + 4), hunif (i + 3) (i + 5), h i x]

end Theorem23

end SeymourSNC
