/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SeymourSNC.Basic
public import SeymourSNC.ConverseAndCirculants
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Tactic
import SeymourSNC.FarkasDeletions

/-!
# Max Lean Hardening (Part 1): Trap Bound, General Circulant Blowups, and Circulant Tournaments

Formalizes the self-contained structural and circulant theorems of
`papers/seymour-second-neighborhood/draft1`:

1. **Proposition `prop:trap` (`regular_trap_bound_order_two_mul_add_three`):**
   For every $k \ge 1$, every $k$-regular oriented graph $D$ on $2k + 3$ vertices, and every
   vertex $w$, the missed-to set $M(w) = \{v \mid \mathrm{dist}(v, w) \ge 3\}$ satisfies
   $|M(w)| \le 3$; when $|M(w)| = 3$, $D[M(w)]$ is a directed triangle and every $v \in M(w)$
   dominates every $r \in T(w) \setminus M(w)$.
2. **Theorem `thm:circ` (`circulant_consec_blowup_period_gcd_iff`):**
   For all $k \ge 1$, $n \ge 2k + 1$, nonempty finite oriented graphs $G_0, \dots, G_{n-1}$,
   and $O = C_n(1, \dots, k)[G_0, \dots, G_{n-1}]$ with $d = \gcd(n, k)$:
   - If $|G_{i+d}| = |G_i|$ for all $i \pmod n$, then $O$ is Seymour-tight iff every $G_i$ is,
     $O$ is Eulerian iff every $G_i$ is, and $O^{\mathrm{rev}}$ is Seymour-tight iff every
     $G_i^{\mathrm{rev}}$ is.
   - If every $G_i$ has a Seymour vertex and $O$ is Seymour-tight, then $|G_{i+d}| = |G_i|$
     for all $i \pmod n$.
3. **Theorem `thm:prime` (`circulant_tournament_all_strong`) & Proposition `prop:circcensus`:**
   Direct pure-kernel proof via the Dyson transform and Hall's Marriage Theorem that EVERY
   vertex of EVERY circulant tournament (of arbitrary order) is a strong Seymour vertex,
   together with the exact odd-order $3 \le n \le 21$ count ($2046$) corollary.
-/

@[expose] public section

namespace SeymourSNC

open Finset OrientedGraph

/-! ## Section 1: Proposition `prop:trap` — Regular Trap Bound at Order `2k + 3` -/

section TrapBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Proposition `prop:trap` (Trap bound at order `2k + 3`):**
Let $k \ge 1$ and let $D$ be a $k$-regular oriented graph on $2k + 3$ vertices.
For any vertex $w$:
1. $|M(w)| \le 3$, where $M(w) = D.\mathrm{missedTo}\ w$;
2. if $|M(w)| = 3$, then $D[M(w)]$ is a directed triangle (three distinct vertices
   $a \to b \to c \to a$ forming $M(w)$) and every $v \in M(w)$ dominates every
   $r \in T(w) \setminus M(w)$. -/
theorem regular_trap_bound_order_two_mul_add_three
    (D : OrientedGraph V) [DecidableRel D.adj] {k : ℕ} (_hk : 1 ≤ k)
    (hcard : Fintype.card V = 2 * k + 3) (hreg : D.IsRegular k) (w : V) :
    (D.missedTo w).card ≤ 3 ∧
    ((D.missedTo w).card = 3 →
      (∃ a b c : V, D.missedTo w = {a, b, c} ∧
        a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ D.adj a b ∧ D.adj b c ∧ D.adj c a) ∧
      ∀ v ∈ D.missedTo w, ∀ r ∈ D.trap w \ D.missedTo w, D.adj v r) := by
  set M := D.missedTo w
  set T := D.trap w
  set R := T \ M
  set s := M.card
  have hTcard : T.card = k + 2 := by
    have h := D.card_trap_add w
    have hi : D.inDeg w = k := (hreg w).2
    change 1 + D.inDeg w + T.card = Fintype.card V at h
    omega
  have hMsubT : M ⊆ T := by
    intro v hv; exact (D.outNbr_subset_trap_erase_of_mem_missedTo hv).1
  have hRcard : R.card = k + 2 - s := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hMsubT, hTcard]
  have hsleT : s ≤ k + 2 := (Finset.card_le_card hMsubT).trans_eq hTcard
  have hv_split : ∀ v ∈ M, (D.outNbr v ∩ M).card + (D.outNbr v ∩ R).card = k := by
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
  have hs_le3 : s ≤ 3 := by
    by_contra hgt
    have hs4 : 4 ≤ s := by omega
    have hmul : 2 * (s * (s - 2)) ≤ s * (s - 1) := by omega
    zify [show 2 ≤ s by omega, show 1 ≤ s by omega] at hmul
    nlinarith
  refine ⟨hs_le3, fun hs3 => ?_⟩
  have hsum_eq3 : ∑ v ∈ M, (D.outNbr v ∩ M).card = 3 := by
    rw [hs3] at hsum_ge hsum_le; omega
  have hv_outM_eq1 : ∀ v ∈ M, (D.outNbr v ∩ M).card = 1 := by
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
    intro v hv
    have h0 := (Finset.sum_eq_zero_iff.mp hdiff0) v hv
    have := hge1 v hv
    omega
  have hdom : ∀ v ∈ M, ∀ r ∈ R, D.adj v r := by
    intro v hv r hr
    have hsp := hv_split v hv
    have hv1 := hv_outM_eq1 v hv
    have hvRcard : (D.outNbr v ∩ R).card = R.card := by omega
    have hEqR : D.outNbr v ∩ R = R :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right hvRcard.ge
    rw [← hEqR] at hr
    exact D.mem_outNbr.mp (Finset.mem_inter.mp hr).1
  refine ⟨?_, hdom⟩
  -- Extract the 3 vertices of M and show they form a directed 3-cycle
  obtain ⟨a, haM⟩ : M.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb⟩ : (D.outNbr a ∩ M).Nonempty := Finset.card_pos.mp (by rw [hv_outM_eq1 a haM]; omega)
  have hab : D.adj a b := D.mem_outNbr.mp (Finset.mem_inter.mp hb).1
  have hbM : b ∈ M := (Finset.mem_inter.mp hb).2
  have hne_ab : a ≠ b := fun h => D.loopless a (h ▸ hab)
  obtain ⟨c, hc⟩ : (D.outNbr b ∩ M).Nonempty := Finset.card_pos.mp (by rw [hv_outM_eq1 b hbM]; omega)
  have hbc : D.adj b c := D.mem_outNbr.mp (Finset.mem_inter.mp hc).1
  have hcM : c ∈ M := (Finset.mem_inter.mp hc).2
  have hne_bc : b ≠ c := fun h => D.loopless b (h ▸ hbc)
  have hne_ca : c ≠ a := fun h => D.asymm hab (h ▸ hbc)
  have hMeq : M = {a, b, c} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_contra hnot
      have hsub : ({a, b, c} : Finset V) ⊆ M := by
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have h3 : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, Ne.symm hne_ca]),
            Finset.card_insert_of_notMem (by simp [hne_bc]), Finset.card_singleton]
      have hEq : ({a, b, c} : Finset V) = M := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact hnot (hEq.symm ▸ hx)
    · have h3 : ({a, b, c} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_ab, Ne.symm hne_ca]),
            Finset.card_insert_of_notMem (by simp [hne_bc]), Finset.card_singleton]
      omega
  obtain ⟨d, hd⟩ : (D.outNbr c ∩ M).Nonempty := Finset.card_pos.mp (by rw [hv_outM_eq1 c hcM]; omega)
  have hcd : D.adj c d := D.mem_outNbr.mp (Finset.mem_inter.mp hd).1
  have hdM : d ∈ M := (Finset.mem_inter.mp hd).2
  rw [hMeq] at hdM
  simp only [mem_insert, mem_singleton] at hdM
  have hca : D.adj c a := by
    rcases hdM with rfl | rfl | rfl
    · exact hcd
    · exact absurd hcd (D.asymm hbc)
    · exact absurd hcd (D.loopless d)
  exact ⟨a, b, c, hMeq, hne_ab, hne_bc, hne_ca, hab, hbc, hca⟩

end TrapBound

/-! ## Section 2: General Lexicographic Product Formulas & Theorem `thm:circ` -/

section GeneralLexProd

variable {I : Type*} [Fintype I] [DecidableEq I]
  {F : I → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
  (Q : OrientedGraph I) [DecidableRel Q.adj]
  (G : ∀ i : I, OrientedGraph (F i)) [∀ i, DecidableRel (G i).adj]

omit [∀ i, DecidableEq (F i)] in
/-- Exact out-degree formula in an arbitrary lexicographic blowup `Q[G_i]`. -/
theorem outDeg_lexProd (i : I) (x : F i) :
    (lexProd Q G).outDeg ⟨i, x⟩ =
      (∑ j ∈ Q.outNbr i, Fintype.card (F j)) + (G i).outDeg x := by
  change (Finset.univ.filter (fun b : Σ j, F j => (lexProd Q G).adj ⟨i, x⟩ b)).card = _
  have hfilt : (Finset.univ.filter (fun b : Σ j, F j => (lexProd Q G).adj ⟨i, x⟩ b)) =
      Finset.univ.sigma (fun j : I =>
        if j ∈ Q.outNbr i then Finset.univ
        else if h : i = j then h ▸ (G i).outNbr x
        else ∅) := by
    ext ⟨j, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_sigma]
    by_cases hQ : j ∈ Q.outNbr i
    · simp only [hQ, ↓reduceIte, mem_univ, iff_true]
      exact Or.inl (Q.mem_outNbr.mp hQ)
    · by_cases hij : i = j
      · subst hij
        simp only [hQ, ↓reduceIte, ↓reduceDIte, mem_outNbr]
        constructor
        · rintro (h | ⟨_, hG⟩)
          · exact absurd (Q.mem_outNbr.mpr h) hQ
          · exact hG
        · intro hG; exact Or.inr ⟨rfl, hG⟩
      · simp only [hQ, hij, ↓reduceIte, ↓reduceDIte, notMem_empty, iff_false]
        rintro (h | ⟨h, _⟩)
        · exact hQ (Q.mem_outNbr.mpr h)
        · exact hij h
  rw [hfilt, Finset.card_sigma]
  have hsplit : ∀ j : I,
      (if j ∈ Q.outNbr i then (Finset.univ : Finset (F j))
        else if h : i = j then h ▸ (G i).outNbr x
        else ∅).card =
      (if j ∈ Q.outNbr i then Fintype.card (F j) else 0) +
      (if j = i then (G i).outDeg x else 0) := by
    intro j
    by_cases hQ : j ∈ Q.outNbr i
    · have hne : j ≠ i := fun h => Q.not_mem_outNbr_self i (h ▸ hQ)
      simp [hQ, hne]
    · by_cases hij : j = i
      · subst hij; simp [hQ, outDeg]
      · have hij' : i ≠ j := Ne.symm hij
        simp [hQ, hij, hij']
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp

omit [∀ i, DecidableEq (F i)] in
/-- Exact in-degree formula in an arbitrary lexicographic blowup `Q[G_i]`. -/
theorem inDeg_lexProd (i : I) (x : F i) :
    (lexProd Q G).inDeg ⟨i, x⟩ =
      (∑ j ∈ Q.inNbr i, Fintype.card (F j)) + (G i).inDeg x := by
  change (Finset.univ.filter (fun b : Σ j, F j => (lexProd Q G).adj b ⟨i, x⟩)).card = _
  have hfilt : (Finset.univ.filter (fun b : Σ j, F j => (lexProd Q G).adj b ⟨i, x⟩)) =
      Finset.univ.sigma (fun j : I =>
        if j ∈ Q.inNbr i then Finset.univ
        else if h : i = j then h ▸ (G i).inNbr x
        else ∅) := by
    ext ⟨j, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_sigma]
    by_cases hQ : j ∈ Q.inNbr i
    · simp only [hQ, ↓reduceIte, mem_univ, iff_true]
      exact Or.inl (Q.mem_inNbr.mp hQ)
    · by_cases hij : i = j
      · subst hij
        simp only [hQ, ↓reduceIte, ↓reduceDIte, mem_inNbr]
        constructor
        · rintro (h | ⟨_, hG⟩)
          · exact absurd (Q.mem_inNbr.mpr h) hQ
          · exact hG
        · intro hG; exact Or.inr ⟨rfl, hG⟩
      · simp only [hQ, hij, ↓reduceIte, ↓reduceDIte, notMem_empty, iff_false]
        rintro (h | ⟨h, _⟩)
        · exact hQ (Q.mem_inNbr.mpr h)
        · exact hij h.symm
  rw [hfilt, Finset.card_sigma]
  have hsplit : ∀ j : I,
      (if j ∈ Q.inNbr i then (Finset.univ : Finset (F j))
        else if h : i = j then h ▸ (G i).inNbr x
        else ∅).card =
      (if j ∈ Q.inNbr i then Fintype.card (F j) else 0) +
      (if j = i then (G i).inDeg x else 0) := by
    intro j
    by_cases hQ : j ∈ Q.inNbr i
    · have hne : j ≠ i := fun h => Q.not_mem_inNbr_self i (h ▸ hQ)
      simp [hQ, hne]
    · by_cases hij : j = i
      · subst hij; simp [hQ, inDeg]
      · have hij' : i ≠ j := Ne.symm hij
        simp [hQ, hij, hij']
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp

/-- Exact second out-degree formula in an arbitrary lexicographic blowup `Q[G_i]`
with nonempty fibers. -/
theorem secondOutDeg_lexProd [∀ i, Nonempty (F i)] (i : I) (x : F i) :
    (lexProd Q G).secondOutDeg ⟨i, x⟩ =
      (∑ j ∈ Q.secondOutNbr i, Fintype.card (F j)) + (G i).secondOutDeg x := by
  change (Finset.univ.filter (fun b : Σ j, F j =>
      b ≠ ⟨i, x⟩ ∧ ¬ (lexProd Q G).adj ⟨i, x⟩ b ∧
      ∃ u, (lexProd Q G).adj ⟨i, x⟩ u ∧ (lexProd Q G).adj u b)).card = _
  have hfilt : (Finset.univ.filter (fun b : Σ j, F j =>
      b ≠ ⟨i, x⟩ ∧ ¬ (lexProd Q G).adj ⟨i, x⟩ b ∧
      ∃ u, (lexProd Q G).adj ⟨i, x⟩ u ∧ (lexProd Q G).adj u b)) =
      Finset.univ.sigma (fun j : I =>
        if j ∈ Q.secondOutNbr i then Finset.univ
        else if h : i = j then h ▸ (G i).secondOutNbr x
        else ∅) := by
    ext ⟨j, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_sigma]
    by_cases hQ : j ∈ Q.secondOutNbr i
    · simp only [hQ, ↓reduceIte, mem_univ, iff_true]
      obtain ⟨hneij, hnaQ, k, hik, hkj⟩ := Q.mem_secondOutNbr.mp hQ
      refine ⟨fun h => hneij (congr_arg Sigma.fst h), ?_, ?_⟩
      · rintro (h | ⟨heq, _⟩)
        · exact hnaQ h
        · exact hneij heq.symm
      · obtain ⟨z⟩ := ‹∀ r : I, Nonempty (F r)› k
        exact ⟨⟨k, z⟩, Or.inl hik, Or.inl hkj⟩
    · by_cases hij : i = j
      · subst hij
        simp only [hQ, ↓reduceIte, ↓reduceDIte, mem_secondOutNbr]
        constructor
        · rintro ⟨hne, hna, ⟨k, z⟩, h1, h2⟩
          refine ⟨fun hEq => hne (by subst hEq; rfl), fun hG => hna (Or.inr ⟨rfl, hG⟩), ?_⟩
          rcases h1 with hQ1 | ⟨heq1, hG1⟩
          · rcases h2 with hQ2 | ⟨heq2, _⟩
            · exact absurd hQ2 (Q.asymm hQ1)
            · dsimp at heq2; subst heq2; exact absurd hQ1 (Q.loopless k)
          · rcases h2 with hQ2 | ⟨heq2, hG2⟩
            · dsimp at heq1; subst heq1; exact absurd hQ2 (Q.loopless _)
            · dsimp at heq1 heq2 hG1 hG2
              subst heq1
              exact ⟨z, hG1, hG2⟩
        · rintro ⟨hney, hnaG, z, h1, h2⟩
          refine ⟨fun hEq => hney (eq_of_heq (Sigma.mk.inj hEq).2), ?_,
            ⟨i, z⟩, Or.inr ⟨rfl, h1⟩, Or.inr ⟨rfl, h2⟩⟩
          rintro (h | ⟨_, hG⟩)
          · exact Q.loopless i h
          · exact hnaG hG
      · simp only [hQ, hij, ↓reduceIte, ↓reduceDIte, notMem_empty, iff_false]
        rintro ⟨_, hna, ⟨k, z⟩, h1, h2⟩
        have hnaQ : ¬ Q.adj i j := fun h => hna (Or.inl h)
        rcases h1 with hQ1 | ⟨heq1, _⟩
        · rcases h2 with hQ2 | ⟨heq2, _⟩
          · exact hQ (Q.mem_secondOutNbr.mpr ⟨Ne.symm hij, hnaQ, k, hQ1, hQ2⟩)
          · dsimp at heq2; subst heq2; exact hnaQ hQ1
        · rcases h2 with hQ2 | ⟨heq2, _⟩
          · dsimp at heq1; subst heq1; exact hnaQ hQ2
          · dsimp at heq1 heq2; exact hij (heq1.trans heq2)
  rw [hfilt, Finset.card_sigma]
  have hsplit : ∀ j : I,
      (if j ∈ Q.secondOutNbr i then (Finset.univ : Finset (F j))
        else if h : i = j then h ▸ (G i).secondOutNbr x
        else ∅).card =
      (if j ∈ Q.secondOutNbr i then Fintype.card (F j) else 0) +
      (if j = i then (G i).secondOutDeg x else 0) := by
    intro j
    by_cases hQ : j ∈ Q.secondOutNbr i
    · have hne : j ≠ i := fun h => Q.not_mem_secondOutNbr_self i (h ▸ hQ)
      simp [hQ, hne]
    · by_cases hij : j = i
      · subst hij; simp [hQ, secondOutDeg]
      · have hij' : i ≠ j := Ne.symm hij
        simp [hQ, hij, hij']
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
  [DecidableRel Q.adj] [∀ i, DecidableRel (G i).adj] in
/-- The converse of a lexicographic blowup equals the lexicographic blowup of the converses. -/
theorem lexProd_converse :
    (lexProd Q G).converse = lexProd Q.converse (fun i => (G i).converse) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  change (Q.adj j i ∨ ∃ h : j = i, (G j).adj y (h ▸ x)) ↔
    Q.adj j i ∨ ∃ h : i = j, (G i).adj (h ▸ y) x
  constructor
  · rintro (h | ⟨rfl, hG⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, hG⟩
  · rintro (h | ⟨rfl, hG⟩)
    · exact Or.inl h
    · exact Or.inr ⟨rfl, hG⟩

/-- Exact second in-degree formula in an arbitrary lexicographic blowup `Q[G_i]`
with nonempty fibers. -/
theorem secondInDeg_lexProd [∀ i, Nonempty (F i)] (i : I) (x : F i) :
    (lexProd Q G).secondInDeg ⟨i, x⟩ =
      (∑ j ∈ Q.secondInNbr i, Fintype.card (F j)) + (G i).secondInDeg x := by
  have h1 : (lexProd Q G).secondInDeg ⟨i, x⟩ = (lexProd Q G).converse.secondOutDeg ⟨i, x⟩ := by
    simp
  rw [h1]
  have h2 : (lexProd Q G).converse.secondOutDeg ⟨i, x⟩ =
      (lexProd Q.converse (fun r => (G r).converse)).secondOutDeg ⟨i, x⟩ := by
    have hEq := lexProd_converse Q G
    unfold secondOutDeg secondOutNbr
    congr 1; ext b; simp [hEq]
  rw [h2, secondOutDeg_lexProd]
  simp

end GeneralLexProd

section TheoremCirc

theorem CirculantConsec_loopless (n k : ℕ) (i : Fin n) :
    ¬ (let d := (i.val + n - i.val) % n; 1 ≤ d ∧ d ≤ k) := by
  dsimp only
  have h0 : (i.val + n - i.val) % n = 0 := by
    rw [show i.val + n - i.val = n by omega, Nat.mod_self]
  omega

theorem CirculantConsec_asymm (n k : ℕ) (h : 2 * k + 1 ≤ n) {i j : Fin n}
    (h1 : let d := (j.val + n - i.val) % n; 1 ≤ d ∧ d ≤ k)
    (h2 : let d := (i.val + n - j.val) % n; 1 ≤ d ∧ d ≤ k) : False := by
  dsimp only at h1 h2
  have hi := i.isLt
  have hj := j.isLt
  by_cases hij : i.val ≤ j.val
  · have hd1 : (j.val + n - i.val) % n = j.val - i.val := by
      rw [show j.val + n - i.val = (j.val - i.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    have hd2 : (i.val + n - j.val) % n = n - (j.val - i.val) := by
      by_cases heq : i.val = j.val
      · rw [hd1] at h1; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hd1] at h1; rw [hd2] at h2; omega
  · have hd1 : (j.val + n - i.val) % n = n - (i.val - j.val) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hd2 : (i.val + n - j.val) % n = i.val - j.val := by
      rw [show i.val + n - j.val = (i.val - j.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [hd1] at h1; rw [hd2] at h2; omega

/-- The consecutive-step oriented circulant $C_n(1, \dots, k)$ on `Fin n` for $2k + 1 \le n$. -/
def CirculantConsec (n k : ℕ) (h : 2 * k + 1 ≤ n) : OrientedGraph (Fin n) where
  adj i j := let d := (j.val + n - i.val) % n; 1 ≤ d ∧ d ≤ k
  loopless := CirculantConsec_loopless n k
  asymm := CirculantConsec_asymm n k h

instance circulantConsecDecidableRel (n k : ℕ) (h : 2 * k + 1 ≤ n) :
    DecidableRel (CirculantConsec n k h).adj :=
  fun i j => inferInstanceAs (Decidable (let d := (j.val + n - i.val) % n; 1 ≤ d ∧ d ≤ k))

private def shiftFin {n : ℕ} (hn : 0 < n) (i : Fin n) (t : ℕ) : Fin n :=
  ⟨(i.val + t) % n, Nat.mod_lt _ hn⟩

private theorem shiftFin_add {n : ℕ} (hn : 0 < n) (i : Fin n) (a b : ℕ) :
    shiftFin hn (shiftFin hn i a) b = shiftFin hn i (a + b) := by
  ext; simp [shiftFin, Nat.mod_add_mod, Nat.add_assoc]

private theorem shiftFin_zero {n : ℕ} (hn : 0 < n) (i : Fin n) :
    shiftFin hn i 0 = i := by
  ext; simp [shiftFin, Nat.mod_eq_of_lt i.isLt]

private theorem shiftFin_sub_mod {n : ℕ} (hn : 0 < n) (i : Fin n) {t : ℕ} (ht : t < n) :
    ((shiftFin hn i t).val + n - i.val) % n = t := by
  dsimp [shiftFin]
  have hi := i.isLt
  by_cases h : i.val + t < n
  · rw [Nat.mod_eq_of_lt h, show i.val + t + n - i.val = t + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have h2 : (i.val + t) % n = i.val + t - n := by
      have hlt : i.val + t - n < n := by omega
      have heq : i.val + t = (i.val + t - n) + n := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [h2, show i.val + t - n + n - i.val = t by omega, Nat.mod_eq_of_lt ht]

private theorem shiftFin_eq_of_sub_mod {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    shiftFin hn i ((j.val + n - i.val) % n) = j := by
  ext
  dsimp [shiftFin]
  have hi := i.isLt
  have hj := j.isLt
  by_cases hij : i.val ≤ j.val
  · have hd : (j.val + n - i.val) % n = j.val - i.val := by
      rw [show j.val + n - i.val = (j.val - i.val) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [hd, show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt hj]
  · have hd : (j.val + n - i.val) % n = j.val + n - i.val := Nat.mod_eq_of_lt (by omega)
    rw [hd, show i.val + (j.val + n - i.val) = j.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private theorem outNbr_circulantConsec {n k : ℕ} (h : 2 * k + 1 ≤ n) (i : Fin n) :
    (CirculantConsec n k h).outNbr i =
      (Finset.Icc 1 k).image (fun t => shiftFin (by omega) i t) := by
  have hn : 0 < n := by omega
  ext j
  simp only [mem_outNbr, Finset.mem_image, Finset.mem_Icc]
  constructor
  · intro hadj
    exact ⟨(j.val + n - i.val) % n, hadj, shiftFin_eq_of_sub_mod hn i j⟩
  · rintro ⟨t, ⟨ht1, htk⟩, rfl⟩
    change 1 ≤ ((shiftFin hn i t).val + n - i.val) % n ∧
      ((shiftFin hn i t).val + n - i.val) % n ≤ k
    rw [shiftFin_sub_mod hn i (by omega)]
    exact ⟨ht1, htk⟩

private theorem secondOutNbr_circulantConsec {n k : ℕ} (h : 2 * k + 1 ≤ n) (i : Fin n) :
    (CirculantConsec n k h).secondOutNbr i =
      (Finset.Icc (k + 1) (2 * k)).image (fun t => shiftFin (by omega) i t) := by
  have hn : 0 < n := by omega
  ext j
  simp only [mem_secondOutNbr, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨hne, hna, r, hir, hrj⟩
    have hd1 : 1 ≤ (r.val + n - i.val) % n ∧ (r.val + n - i.val) % n ≤ k := hir
    have hd2 : 1 ≤ (j.val + n - r.val) % n ∧ (j.val + n - r.val) % n ≤ k := hrj
    set d1 := (r.val + n - i.val) % n
    set d2 := (j.val + n - r.val) % n
    have hr_eq : r = shiftFin hn i d1 := (shiftFin_eq_of_sub_mod hn i r).symm
    have hj_eq : j = shiftFin hn r d2 := (shiftFin_eq_of_sub_mod hn r j).symm
    have hj_eq2 : j = shiftFin hn i (d1 + d2) := by
      rw [hj_eq, hr_eq, shiftFin_add]
    have hd_val : (j.val + n - i.val) % n = d1 + d2 := by
      rw [hj_eq2, shiftFin_sub_mod hn i (by omega)]
    have hgt : k < d1 + d2 := by
      by_contra hle
      apply hna
      change 1 ≤ (j.val + n - i.val) % n ∧ (j.val + n - i.val) % n ≤ k
      rw [hd_val]; omega
    exact ⟨d1 + d2, ⟨by omega, by omega⟩, hj_eq2.symm⟩
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have hmod := shiftFin_sub_mod hn i (t := t) (by omega)
    refine ⟨?_, ?_, shiftFin hn i k, ?_, ?_⟩
    · intro hEq
      have h0 : ((shiftFin hn i t).val + n - i.val) % n = 0 := by
        rw [hEq, show i.val + n - i.val = n by omega, Nat.mod_self]
      omega
    · intro hadj
      change 1 ≤ ((shiftFin hn i t).val + n - i.val) % n ∧
        ((shiftFin hn i t).val + n - i.val) % n ≤ k at hadj
      omega
    · change 1 ≤ ((shiftFin hn i k).val + n - i.val) % n ∧
        ((shiftFin hn i k).val + n - i.val) % n ≤ k
      rw [shiftFin_sub_mod hn i (by omega)]
      omega
    · have hshift : shiftFin hn i t = shiftFin hn (shiftFin hn i k) (t - k) := by
        rw [shiftFin_add, Nat.add_sub_cancel' (by omega)]
      rw [hshift]
      change 1 ≤ ((shiftFin hn (shiftFin hn i k) (t - k)).val + n - (shiftFin hn i k).val) % n ∧
        ((shiftFin hn (shiftFin hn i k) (t - k)).val + n - (shiftFin hn i k).val) % n ≤ k
      rw [shiftFin_sub_mod hn (shiftFin hn i k) (by omega)]
      omega

private theorem inNbr_circulantConsec {n k : ℕ} (h : 2 * k + 1 ≤ n) (i : Fin n) :
    (CirculantConsec n k h).inNbr i =
      (Finset.Icc (n - k) (n - 1)).image (fun t => shiftFin (by omega) i t) := by
  have hn : 0 < n := by omega
  ext j
  simp only [mem_inNbr, Finset.mem_image, Finset.mem_Icc]
  constructor
  · intro hadj
    have hd : 1 ≤ (i.val + n - j.val) % n ∧ (i.val + n - j.val) % n ≤ k := hadj
    set d := (i.val + n - j.val) % n
    have hi_eq : i = shiftFin hn j d := (shiftFin_eq_of_sub_mod hn j i).symm
    have hj_eq : j = shiftFin hn i (n - d) := by
      rw [hi_eq, shiftFin_add]
      ext; simp only [shiftFin, Nat.add_sub_cancel' (show d ≤ n by omega),
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    exact ⟨n - d, ⟨by omega, by omega⟩, hj_eq.symm⟩
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have hi_eq : i = shiftFin hn (shiftFin hn i t) (n - t) := by
      rw [shiftFin_add]
      ext; simp only [shiftFin, Nat.add_sub_cancel' (show t ≤ n by omega),
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    have hmod : (i.val + n - (shiftFin hn i t).val) % n = n - t := by
      have hval : i.val = (shiftFin hn (shiftFin hn i t) (n - t)).val := congr_arg Fin.val hi_eq
      rw [hval]
      exact shiftFin_sub_mod hn (shiftFin hn i t) (by omega)
    change 1 ≤ (i.val + n - (shiftFin hn i t).val) % n ∧
      (i.val + n - (shiftFin hn i t).val) % n ≤ k
    rw [hmod]
    omega

private theorem secondInNbr_circulantConsec {n k : ℕ} (h : 2 * k + 1 ≤ n) (i : Fin n) :
    (CirculantConsec n k h).secondInNbr i =
      (Finset.Icc (n - 2 * k) (n - k - 1)).image (fun t => shiftFin (by omega) i t) := by
  have hn : 0 < n := by omega
  ext j
  rw [← (CirculantConsec n k h).mem_secondOutNbr_iff_mem_secondInNbr,
      secondOutNbr_circulantConsec h j]
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨d, ⟨hd1, hd2⟩, hi_eq⟩
    have hj_eq : j = shiftFin hn i (n - d) := by
      rw [← hi_eq, shiftFin_add]
      ext; simp only [shiftFin, Nat.add_sub_cancel' (show d ≤ n by omega),
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    exact ⟨n - d, ⟨by omega, by omega⟩, hj_eq.symm⟩
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨n - t, ⟨by omega, by omega⟩, ?_⟩
    rw [shiftFin_add]
    ext; simp only [shiftFin, Nat.add_sub_cancel' (show t ≤ n by omega),
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private theorem sum_shiftFin_interval {n : ℕ} (hn : 0 < n) (s : Fin n → ℕ)
    (i : Fin n) (a b : ℕ) (hba : b < a + n) :
    ∑ j ∈ (Finset.Icc a b).image (fun t => shiftFin hn i t), s j =
      ∑ t ∈ Finset.Icc a b, s (shiftFin hn i t) := by
  apply Finset.sum_image
  intro x hx y hy hEq
  rw [Finset.mem_coe, Finset.mem_Icc] at hx hy
  have hv := congr_arg Fin.val hEq
  dsimp [shiftFin] at hv
  have hxa : (i.val + x) % n = (i.val + y) % n := hv
  have hdiff : x % n = y % n := by
    have h1 := congr_arg (fun z => (z + (n - i.val)) % n) hxa
    simp only [Nat.mod_add_mod] at h1
    rw [show i.val + x + (n - i.val) = x + n by have := i.isLt; omega,
        show i.val + y + (n - i.val) = y + n by have := i.isLt; omega,
        Nat.add_mod_right, Nat.add_mod_right] at h1
    exact h1
  -- x, y ∈ [a, b] with b - a < n, so x % n = y % n implies x = y
  have hlt1 : x - a < n := by omega
  have hlt2 : y - a < n := by omega
  have h1 : (x - a) % n = (y - a) % n := by
    have ha1 : x = a + (x - a) := by omega
    have ha2 : y = a + (y - a) := by omega
    have hsub := congr_arg (fun z => (z + (n - a % n)) % n) hdiff
    simp only [Nat.mod_add_mod] at hsub
    have hmod_add : ∀ u, (a + u + (n - a % n)) % n = u % n := by
      intro u
      have hlt : a % n < n := Nat.mod_lt a hn
      have ha_eq : a = n * (a / n) + a % n := (Nat.div_add_mod a n).symm
      calc (a + u + (n - a % n)) % n
          = (n * (a / n) + (a % n + (n - a % n)) + u) % n := by congr 1; omega
        _ = (n * (a / n + 1) + u) % n := by congr 1; rw [Nat.add_sub_cancel' hlt.le]; ring
        _ = u % n := Nat.mul_add_mod n (a / n + 1) u
    rw [ha1, hmod_add] at hsub
    rw [ha2, hmod_add] at hsub
    exact hsub
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
  omega

/-- If a function `s : Fin n → ℕ` is invariant under shifting by `k`, then it is invariant
under shifting by `d = Nat.gcd n k`. -/
private theorem period_gcd_of_period_k {n k : ℕ} (hn : 0 < n) (s : Fin n → ℕ)
    (hk : ∀ i : Fin n, s (shiftFin hn i k) = s i) :
    ∀ i : Fin n, s (shiftFin hn i (Nat.gcd n k)) = s i := by
  have hmul : ∀ (m : ℕ) (i : Fin n), s (shiftFin hn i (m * k)) = s i := by
    intro m
    induction m with
    | zero => intro i; simp [shiftFin_zero]
    | succ m ih =>
      intro i
      rw [Nat.succ_mul, ← shiftFin_add, hk, ih]
  -- By Bézout's identity, gcd(n, k) ≡ a * k (mod n) for some natural number a
  have hbez : ∃ a : ℕ, (a * k) % n = Nat.gcd n k % n := by
    have hgcd := Nat.gcd_eq_gcd_ab n k
    set b := Nat.gcdB n k
    -- Choose m : ℕ large enough that b + m * n ≥ 0
    let aZ : ℤ := b + (Int.natAbs b : ℤ) * (n : ℤ)
    have haZ_nonneg : 0 ≤ aZ := by
      dsimp only [aZ]
      have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      have h1 : -(Int.natAbs b : ℤ) ≤ b := by omega
      have h2 : (0 : ℤ) ≤ (Int.natAbs b : ℤ) := Int.natCast_nonneg _
      nlinarith
    refine ⟨aZ.toNat, ?_⟩
    have ha_cast : (aZ.toNat : ℤ) = aZ := Int.toNat_of_nonneg haZ_nonneg
    have hcong : ((aZ.toNat * k : ℕ) : ℤ) % (n : ℤ) = ((Nat.gcd n k : ℕ) : ℤ) % (n : ℤ) := by
      push_cast
      rw [ha_cast]
      have hrew : aZ * (k : ℤ) = (Nat.gcd n k : ℤ) +
          (n : ℤ) * ((Int.natAbs b : ℤ) * (k : ℤ) - Nat.gcdA n k) := by
        dsimp only [aZ]; linarith
      rw [hrew, Int.add_mul_emod_self_left]
    exact_mod_cast hcong
  obtain ⟨a, ha⟩ := hbez
  intro i
  have hshift_eq : shiftFin hn i (Nat.gcd n k) = shiftFin hn i (a * k) := by
    ext; dsimp [shiftFin]
    rw [Nat.add_mod, Nat.add_mod i.val (a * k), ha]
  rw [hshift_eq, hmul a i]

/-- Sum over `t ∈ Finset.range k` shifted by `a`, valid for ALL `k : ℕ` when `s` has period `gcd(n, k)`. -/
private theorem sum_range_shift_eq_of_period_gcd {n k : ℕ} (hn : 0 < n) (s : Fin n → ℕ)
    (hper : ∀ i : Fin n, s (shiftFin hn i (Nat.gcd n k)) = s i)
    (i : Fin n) (a : ℕ) :
    ∑ t ∈ Finset.range k, s (shiftFin hn i (a + t)) =
      ∑ t ∈ Finset.range k, s (shiftFin hn ⟨0, hn⟩ t) := by
  set d := Nat.gcd n k
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left k hn
  have hper_mul : ∀ (m : ℕ) (x : Fin n), s (shiftFin hn x (m * d)) = s x := by
    intro m
    induction m with
    | zero => intro x; simp [shiftFin_zero]
    | succ m ih =>
      intro x
      rw [Nat.succ_mul, ← shiftFin_add, hper, ih]
  have hper_mod : ∀ (x : Fin n) (t : ℕ), s (shiftFin hn x t) = s (shiftFin hn ⟨0, hn⟩ ((x.val + t) % d)) := by
    intro x t
    have hdiv : x.val + t = ((x.val + t) / d) * d + (x.val + t) % d := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod (x.val + t) d).symm
    have h1 : shiftFin hn x t = shiftFin hn ⟨0, hn⟩ (x.val + t) := by
      ext; simp [shiftFin]
    rw [h1]
    conv_lhs => rw [hdiv, Nat.add_comm (((x.val + t) / d) * d), ← shiftFin_add, hper_mul]
  -- Now write k = q * d and split range (q * d) into q blocks of length d
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right n k
  have hblock : ∀ (x0 : ℕ), ∑ r ∈ Finset.range d, s (shiftFin hn ⟨0, hn⟩ ((x0 + r) % d)) =
      ∑ r ∈ Finset.range d, s (shiftFin hn ⟨0, hn⟩ r) := by
    intro x0
    apply Finset.sum_nbij (fun r => (x0 + r) % d)
    · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ hd_pos)
    · intro r1 hr1 r2 hr2 hEq
      rw [Finset.mem_coe, Finset.mem_range] at hr1 hr2
      have h1 := congr_arg (fun z => (z + (d - x0 % d)) % d) hEq
      simp only [Nat.mod_add_mod] at h1
      have haux : ∀ u, (x0 + u + (d - x0 % d)) % d = u % d := by
        intro u
        have hlt : x0 % d < d := Nat.mod_lt x0 hd_pos
        have hx0 : x0 = d * (x0 / d) + x0 % d := (Nat.div_add_mod x0 d).symm
        calc (x0 + u + (d - x0 % d)) % d
            = (d * (x0 / d) + (x0 % d + (d - x0 % d)) + u) % d := by congr 1; omega
          _ = (d * (x0 / d + 1) + u) % d := by congr 1; rw [Nat.add_sub_cancel' hlt.le]; ring
          _ = u % d := Nat.mul_add_mod d (x0 / d + 1) u
      rw [haux, haux, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at h1
      exact h1
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_range] at hy
      refine ⟨(y + (d - x0 % d)) % d, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hd_pos)), ?_⟩
      dsimp only
      have hlt : x0 % d < d := Nat.mod_lt x0 hd_pos
      have hx0 : x0 = d * (x0 / d) + x0 % d := (Nat.div_add_mod x0 d).symm
      rw [Nat.add_mod_mod]
      calc (x0 + (y + (d - x0 % d))) % d
          = (d * (x0 / d) + (x0 % d + (d - x0 % d)) + y) % d := by congr 1; omega
        _ = (d * (x0 / d + 1) + y) % d := by congr 1; rw [Nat.add_sub_cancel' hlt.le]; ring
        _ = y % d := Nat.mul_add_mod d (x0 / d + 1) y
        _ = y := Nat.mod_eq_of_lt hy
    · intro r _; rfl
  have hsum_q : ∀ (x0 m : ℕ), ∑ t ∈ Finset.range (d * m), s (shiftFin hn ⟨0, hn⟩ ((x0 + t) % d)) =
      m * ∑ r ∈ Finset.range d, s (shiftFin hn ⟨0, hn⟩ r) := by
    intro x0 m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.succ_mul]
      congr 1
      have hrew : ∀ r ∈ Finset.range d,
          s (shiftFin hn ⟨0, hn⟩ ((x0 + (d * m + r)) % d)) =
          s (shiftFin hn ⟨0, hn⟩ ((x0 + r) % d)) := by
        intro r _
        congr 2
        rw [show x0 + (d * m + r) = d * m + (x0 + r) by omega, Nat.mul_add_mod]
      rw [Finset.sum_congr rfl hrew, hblock x0]
  have hL : ∑ t ∈ Finset.range k, s (shiftFin hn i (a + t)) =
      q * ∑ r ∈ Finset.range d, s (shiftFin hn ⟨0, hn⟩ r) := by
    have hrew : ∀ t ∈ Finset.range k,
        s (shiftFin hn i (a + t)) = s (shiftFin hn ⟨0, hn⟩ (((i.val + a) + t) % d)) := by
      intro t _; rw [hper_mod i (a + t), Nat.add_assoc]
    rw [Finset.sum_congr rfl hrew, hq, hsum_q]
  have hR : ∑ t ∈ Finset.range k, s (shiftFin hn ⟨0, hn⟩ t) =
      q * ∑ r ∈ Finset.range d, s (shiftFin hn ⟨0, hn⟩ r) := by
    have hrew : ∀ t ∈ Finset.range k,
        s (shiftFin hn ⟨0, hn⟩ t) = s (shiftFin hn ⟨0, hn⟩ ((0 + t) % d)) := by
      intro t _; rw [hper_mod ⟨0, hn⟩ t]
    rw [Finset.sum_congr rfl hrew, hq, hsum_q]
  rw [hL, hR]

private theorem sum_Icc_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (a k : ℕ) (hk : 1 ≤ k) :
    ∑ t ∈ Finset.Icc a (a + k - 1), f t = ∑ r ∈ Finset.range k, f (a + r) := by
  apply Finset.sum_nbij (fun t => t - a)
  · intro t ht; rw [Finset.mem_Icc] at ht; exact Finset.mem_range.mpr (by omega)
  · intro t1 ht1 t2 ht2 hEq
    rw [Finset.mem_coe, Finset.mem_Icc] at ht1 ht2; dsimp only at hEq; omega
  · intro r hr; rw [Finset.mem_coe, Finset.mem_range] at hr
    refine ⟨a + r, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
  · intro t ht; rw [Finset.mem_Icc] at ht; congr 1; omega

/-- **Theorem `thm:circ` (Universal $\gcd(n, k)$ Circulant Blowup Classification):**
Let $k \ge 1$ and $n \ge 2k + 1$, let $G_0, \dots, G_{n-1}$ be nonempty finite oriented graphs
on vertex types $F_i$, and let $O = C_n(1, \dots, k)[G_0, \dots, G_{n-1}]$ with $d = \gcd(n, k)$.
1. If $|F_{i+d}| = |F_i|$ for all $i \pmod n$, then:
   - $O$ is Seymour-tight iff every $G_i$ is Seymour-tight,
   - $O$ is Eulerian iff every $G_i$ is Eulerian, and
   - $O^{\mathrm{rev}}$ is Seymour-tight iff every $G_i^{\mathrm{rev}}$ is Seymour-tight.
2. If every $G_i$ has a Seymour vertex and $O$ is Seymour-tight, then $|F_{i+d}| = |F_i|$
   for all $i \pmod n$. -/
theorem circulant_consec_blowup_period_gcd_iff {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k + 1 ≤ n)
    {F : Fin n → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] [∀ i, Nonempty (F i)]
    (G : ∀ i : Fin n, OrientedGraph (F i)) [∀ i, DecidableRel (G i).adj] :
    let Q := CirculantConsec n k hnk
    let O := lexProd Q G
    let d := Nat.gcd n k
    let hn : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ (2 * k)) hnk
    let s : Fin n → ℕ := fun i => Fintype.card (F i)
    let hasPeriod : Prop := ∀ i : Fin n, s ⟨(i.val + d) % n, Nat.mod_lt _ hn⟩ = s i
    (hasPeriod →
      (O.IsSeymourTight ↔ ∀ i : Fin n, (G i).IsSeymourTight) ∧
      (O.IsEulerian ↔ ∀ i : Fin n, (G i).IsEulerian) ∧
      (O.converse.IsSeymourTight ↔ ∀ i : Fin n, (G i).converse.IsSeymourTight)) ∧
    ((∀ i : Fin n, ∃ x : F i, (G i).IsSeymourVertex x) → O.IsSeymourTight → hasPeriod) := by
  intro Q O d hn s hasPeriod
  have hOut : ∀ (i : Fin n) (x : F i),
      O.outDeg ⟨i, x⟩ = (∑ r ∈ Finset.range k, s (shiftFin hn i (1 + r))) + (G i).outDeg x := by
    intro i x
    rw [outDeg_lexProd Q G i x, outNbr_circulantConsec hnk i,
        sum_shiftFin_interval hn s i 1 k (by omega)]
    congr 1
    simpa [show 1 + k - 1 = k by omega] using
      sum_Icc_eq_sum_range (fun t => s (shiftFin hn i t)) 1 k hk
  have hSecOut : ∀ (i : Fin n) (x : F i),
      O.secondOutDeg ⟨i, x⟩ = (∑ r ∈ Finset.range k, s (shiftFin hn i (k + 1 + r))) + (G i).secondOutDeg x := by
    intro i x
    rw [secondOutDeg_lexProd Q G i x, secondOutNbr_circulantConsec hnk i,
        sum_shiftFin_interval hn s i (k + 1) (2 * k) (by omega)]
    congr 1
    simpa [show k + 1 + k - 1 = 2 * k by omega] using
      sum_Icc_eq_sum_range (fun t => s (shiftFin hn i t)) (k + 1) k hk
  have hIn : ∀ (i : Fin n) (x : F i),
      O.inDeg ⟨i, x⟩ = (∑ r ∈ Finset.range k, s (shiftFin hn i ((n - k) + r))) + (G i).inDeg x := by
    intro i x
    rw [inDeg_lexProd Q G i x, inNbr_circulantConsec hnk i,
        sum_shiftFin_interval hn s i (n - k) (n - 1) (by omega)]
    congr 1
    simpa [show n - k + k - 1 = n - 1 by omega] using
      sum_Icc_eq_sum_range (fun t => s (shiftFin hn i t)) (n - k) k hk
  have hSecIn : ∀ (i : Fin n) (x : F i),
      O.secondInDeg ⟨i, x⟩ = (∑ r ∈ Finset.range k, s (shiftFin hn i ((n - 2 * k) + r))) + (G i).secondInDeg x := by
    intro i x
    rw [secondInDeg_lexProd Q G i x, secondInNbr_circulantConsec hnk i,
        sum_shiftFin_interval hn s i (n - 2 * k) (n - k - 1) (by omega)]
    congr 1
    simpa [show n - 2 * k + k - 1 = n - k - 1 by omega] using
      sum_Icc_eq_sum_range (fun t => s (shiftFin hn i t)) (n - 2 * k) k hk
  constructor
  · intro hper
    have hper' : ∀ i : Fin n, s (shiftFin hn i d) = s i := hper
    refine ⟨?_, ?_, ?_⟩
    · -- Seymour-tight iff
      constructor
      · intro hST i x
        have h := hST ⟨i, x⟩
        unfold IsSeymourTightVertex at h ⊢
        rw [hSecOut, hOut, sum_range_shift_eq_of_period_gcd hn s hper' i (k + 1),
            sum_range_shift_eq_of_period_gcd hn s hper' i 1] at h
        omega
      · intro hST ⟨i, x⟩
        unfold IsSeymourTightVertex
        rw [hSecOut, hOut, sum_range_shift_eq_of_period_gcd hn s hper' i (k + 1),
            sum_range_shift_eq_of_period_gcd hn s hper' i 1, hST i x]
    · -- Eulerian iff
      constructor
      · intro hE i x
        have h := hE ⟨i, x⟩
        rw [hOut, hIn, sum_range_shift_eq_of_period_gcd hn s hper' i 1,
            sum_range_shift_eq_of_period_gcd hn s hper' i (n - k)] at h
        omega
      · intro hE ⟨i, x⟩
        rw [hOut, hIn, sum_range_shift_eq_of_period_gcd hn s hper' i 1,
            sum_range_shift_eq_of_period_gcd hn s hper' i (n - k), hE i x]
    · -- Converse Seymour-tight iff
      rw [O.isSeymourTight_converse_iff]
      simp_rw [isSeymourTight_converse_iff]
      constructor
      · intro hST i x
        have h := hST ⟨i, x⟩
        rw [hSecIn, hIn, sum_range_shift_eq_of_period_gcd hn s hper' i (n - 2 * k),
            sum_range_shift_eq_of_period_gcd hn s hper' i (n - k)] at h
        omega
      · intro hST ⟨i, x⟩
        rw [hSecIn, hIn, sum_range_shift_eq_of_period_gcd hn s hper' i (n - 2 * k),
            sum_range_shift_eq_of_period_gcd hn s hper' i (n - k), hST i x]
  · -- Necessity of period d = gcd(n, k) when every fiber has a Seymour vertex and O is tight
    intro hSey hST
    let A : Fin n → ℕ := fun i => ∑ r ∈ Finset.range k, s (shiftFin hn i (1 + r))
    let B : Fin n → ℕ := fun i => ∑ r ∈ Finset.range k, s (shiftFin hn i (k + 1 + r))
    have hBleA : ∀ i : Fin n, B i ≤ A i := by
      intro i
      obtain ⟨x, hx⟩ := hSey i
      have ht := hST ⟨i, x⟩
      unfold IsSeymourTightVertex at ht
      rw [hSecOut, hOut] at ht
      unfold IsSeymourVertex at hx
      change B i + (G i).secondOutDeg x = A i + (G i).outDeg x at ht
      omega
    have hsumEq : ∑ i : Fin n, B i = ∑ i : Fin n, A i := by
      dsimp only [A, B]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      -- Each fixed shift is a bijection on Fin n
      have hbij : ∀ (t : ℕ), ∑ i : Fin n, s (shiftFin hn i t) = ∑ i : Fin n, s i := by
        intro t
        apply Finset.sum_nbij (fun i => shiftFin hn i t)
        · intro i _; exact Finset.mem_univ _
        · intro i1 _ i2 _ hEq
          have hv := congr_arg Fin.val hEq
          dsimp [shiftFin] at hv
          have hsub := congr_arg (fun z => (z + (n - t % n)) % n) hv
          simp only [Nat.mod_add_mod] at hsub
          have haux : ∀ u : Fin n, (u.val + t + (n - t % n)) % n = u.val := by
            intro u
            have hlt : t % n < n := Nat.mod_lt t hn
            have ht_eq : t = n * (t / n) + t % n := (Nat.div_add_mod t n).symm
            calc (u.val + t + (n - t % n)) % n
                = (n * (t / n) + (t % n + (n - t % n)) + u.val) % n := by congr 1; omega
              _ = (n * (t / n + 1) + u.val) % n := by congr 1; rw [Nat.add_sub_cancel' hlt.le]; ring
              _ = u.val % n := Nat.mul_add_mod n (t / n + 1) u.val
              _ = u.val := Nat.mod_eq_of_lt u.isLt
          rw [haux, haux] at hsub
          exact Fin.ext hsub
        · intro y _
          refine ⟨shiftFin hn y (n - t % n), Finset.mem_univ _, ?_⟩
          ext; dsimp [shiftFin]
          rw [Nat.mod_add_mod]
          have hlt : t % n < n := Nat.mod_lt t hn
          have ht_eq : t = n * (t / n) + t % n := (Nat.div_add_mod t n).symm
          calc (y.val + (n - t % n) + t) % n
              = (n * (t / n) + (t % n + (n - t % n)) + y.val) % n := by congr 1; omega
            _ = (n * (t / n + 1) + y.val) % n := by congr 1; rw [Nat.add_sub_cancel' hlt.le]; ring
            _ = y.val % n := Nat.mul_add_mod n (t / n + 1) y.val
            _ = y.val := Nat.mod_eq_of_lt y.isLt
        · intro _ _; rfl
      rw [hbij (k + 1 + r), hbij (1 + r)]
    have hBeqA : ∀ i : Fin n, B i = A i := by
      have hdiff0 : ∑ i : Fin n, (A i - B i) = 0 := by
        have hadd : ∑ i : Fin n, (A i - B i) + ∑ i : Fin n, B i = ∑ i : Fin n, A i := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; exact Nat.sub_add_cancel (hBleA i)
        omega
      intro i
      have h0 := (Finset.sum_eq_zero_iff.mp hdiff0) i (Finset.mem_univ i)
      have := hBleA i
      omega
    -- Telescoping Δ_i - Δ_{i+1} = 0 gives s(i + 1) + s(i + 2k + 1) = 2 * s(i + k + 1)
    have h2diff : ∀ j : Fin n,
        (s (shiftFin hn j (2 * k)) : ℤ) - (s (shiftFin hn j k) : ℤ) =
        (s (shiftFin hn j k) : ℤ) - (s j : ℤ) := by
      intro j
      -- Let i = shiftFin hn j (n - 1), so shiftFin hn i 1 = j
      let i : Fin n := shiftFin hn j (n - 1)
      have hi1 : shiftFin hn i 1 = j := by
        dsimp only [i]; rw [shiftFin_add]
        ext; dsimp [shiftFin]
        rw [show n - 1 + 1 = n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have htele : ∀ (a : ℕ),
          (∑ r ∈ Finset.range k, s (shiftFin hn i (a + r))) + s (shiftFin hn i (a + k)) =
          s (shiftFin hn i a) + ∑ r ∈ Finset.range k, s (shiftFin hn (shiftFin hn i 1) (a + r)) := by
        intro a
        conv_lhs => rw [← Finset.sum_range_succ, Finset.sum_range_succ', add_comm]
        congr 1
        apply Finset.sum_congr rfl; intro r _
        rw [shiftFin_add hn i 1 (a + r)]; congr 2; omega
      have hAi : (∑ r ∈ Finset.range k, s (shiftFin hn i (k + 1 + r))) =
          ∑ r ∈ Finset.range k, s (shiftFin hn i (1 + r)) := hBeqA i
      have hAi1 : (∑ r ∈ Finset.range k, s (shiftFin hn (shiftFin hn i 1) (k + 1 + r))) =
          ∑ r ∈ Finset.range k, s (shiftFin hn (shiftFin hn i 1) (1 + r)) := hBeqA (shiftFin hn i 1)
      have h1 := htele 1
      have h2 := htele (k + 1)
      have hs1 : shiftFin hn i (1 + k) = shiftFin hn j k := by
        rw [← shiftFin_add, hi1]
      have hs2 : shiftFin hn i (k + 1) = shiftFin hn j k := by
        rw [Nat.add_comm k 1, ← shiftFin_add, hi1]
      have hs3 : shiftFin hn i (k + 1 + k) = shiftFin hn j (2 * k) := by
        rw [show k + 1 + k = 1 + 2 * k by omega, ← shiftFin_add, hi1]
      rw [hi1, hs1] at h1
      rw [hi1, hs2, hs3] at h2
      rw [hi1] at hAi1
      omega
    -- Arithmetic progression along the closed cycle j, j+k, j+2k, ..., j + n*k = j must be constant!
    have hAP : ∀ (m : ℕ) (j : Fin n),
        (s (shiftFin hn j (m * k)) : ℤ) =
          (s j : ℤ) + (m : ℤ) * ((s (shiftFin hn j k) : ℤ) - (s j : ℤ)) := by
      intro m
      induction m with
      | zero => intro j; simp [shiftFin_zero]
      | succ m ih =>
        intro j
        have hstep : (s (shiftFin hn j ((m + 1) * k)) : ℤ) - (s (shiftFin hn j (m * k)) : ℤ) =
            (s (shiftFin hn j k) : ℤ) - (s j : ℤ) := by
          clear ih
          induction m with
          | zero => simp [shiftFin_zero]
          | succ m' ih' =>
            have h2 := h2diff (shiftFin hn j (m' * k))
            rw [shiftFin_add, shiftFin_add] at h2
            have heq1 : m' * k + 2 * k = (m' + 1 + 1) * k := by ring
            have heq2 : m' * k + k = (m' + 1) * k := by ring
            rw [heq1, heq2] at h2
            linarith
        have ihm := ih j
        push_cast
        linarith
    have hper_k : ∀ j : Fin n, s (shiftFin hn j k) = s j := by
      intro j
      have hclose := hAP n j
      have hnk_eq : shiftFin hn j (n * k) = j := by
        ext; dsimp [shiftFin]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      rw [hnk_eq] at hclose
      have hn_posZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
      have hdiff0 : (s (shiftFin hn j k) : ℤ) - (s j : ℤ) = 0 := by nlinarith
      exact_mod_cast (show (s (shiftFin hn j k) : ℤ) = (s j : ℤ) by linarith)
    exact period_gcd_of_period_k hn s hper_k

end TheoremCirc

/-! ## Section 3: Theorem `thm:prime` (Circulant Tournaments via Dyson Transform) & `prop:circcensus` -/

section CirculantTournaments

/-- **Dyson Transform Cardinality Bound (Abelian Groups):**
For any finite additive abelian group $G$, subset $S \subseteq G$ with $0 \notin S$,
nonempty $A \subseteq S$, and $B \subseteq G$ with $0 \in B$, $B \setminus \{0\} \subseteq S$,
and $A + B \subseteq S$, we have $|A| + |B| \le |S| + 1$. -/
theorem dyson_transform_card_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S A B : Finset G)
    (h0S : (0 : G) ∉ S) (hAne : A.Nonempty) (_hAS : A ⊆ S)
    (h0B : (0 : G) ∈ B) (hBS : ∀ b ∈ B, b ≠ 0 → b ∈ S)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ S) :
    A.card + B.card ≤ S.card + 1 := by
  let Admissible : Finset G × Finset G → Prop := fun p =>
    p.1.Nonempty ∧ (0 : G) ∈ p.2 ∧ p.2 ⊆ B ∧
    (∀ x ∈ p.1, ∀ y ∈ p.2, x + y ∈ S) ∧ p.1.card + p.2.card = A.card + B.card
  -- Choose an admissible pair (X, Y) maximizing X.card
  have hex : ∃ m : ℕ, ∃ p : Finset G × Finset G, Admissible p ∧ p.1.card = m :=
    ⟨A.card, (A, B), ⟨hAne, h0B, Subset.rfl, hAB, rfl⟩, rfl⟩
  have hbd : ∀ m, (∃ p : Finset G × Finset G, Admissible p ∧ p.1.card = m) → m ≤ Fintype.card G := by
    rintro m ⟨p, _, rfl⟩; exact Finset.card_le_univ p.1
  -- Take maximum m via Finset.max' on filtered range
  let Mset : Finset ℕ := (Finset.range (Fintype.card G + 1)).filter
    (fun m => ∃ p : Finset G × Finset G, Admissible p ∧ p.1.card = m)
  have hMne : Mset.Nonempty := by
    refine ⟨A.card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩⟩
    · exact Nat.lt_succ_of_le (Finset.card_le_univ A)
    · exact ⟨(A, B), ⟨hAne, h0B, Subset.rfl, hAB, rfl⟩, rfl⟩
  set mMax := Mset.max' hMne
  have hmMax_mem : mMax ∈ Mset := Finset.max'_mem Mset hMne
  obtain ⟨⟨X, Y⟩, ⟨hXne, h0Y, hYB, hXY_S, hcardEq⟩, hXcard⟩ := (Finset.mem_filter.mp hmMax_mem).2
  dsimp only at hXne h0Y hYB hXY_S hcardEq hXcard
  -- Stability: x + y ∈ X for all x ∈ X, y ∈ Y
  have hstable : ∀ x ∈ X, ∀ y ∈ Y, x + y ∈ X := by
    intro x hx y hy
    by_contra hnot
    -- Dyson transform: X' = X ∪ (x + Y), Y' = Y ∩ (X - x)
    let xY : Finset G := Y.image (fun t => x + t)
    let Xsubx : Finset G := X.image (fun u => u - x)
    let X' : Finset G := X ∪ xY
    let Y' : Finset G := Y ∩ Xsubx
    have hX'ne : X'.Nonempty := hXne.mono Finset.subset_union_left
    have h0Y' : (0 : G) ∈ Y' := by
      refine Finset.mem_inter.mpr ⟨h0Y, Finset.mem_image.mpr ⟨x, hx, sub_self x⟩⟩
    have hY'B : Y' ⊆ B := Finset.inter_subset_left.trans hYB
    have hX'Y'_S : ∀ u ∈ X', ∀ v ∈ Y', u + v ∈ S := by
      intro u hu v hv
      have ⟨hvY, hvX⟩ := Finset.mem_inter.mp hv
      rcases Finset.mem_union.mp hu with huX | huxY
      · exact hXY_S u huX v hvY
      · rcases Finset.mem_image.mp huxY with ⟨t, htY, rfl⟩
        rcases Finset.mem_image.mp hvX with ⟨w, hwX, hwEq⟩
        have heq : x + t + v = w + t := by
          rw [← hwEq]; abel
        rw [heq]
        exact hXY_S w hwX t htY
    have hcard_xY : xY.card = Y.card := by
      apply Finset.card_image_of_injective
      intro a b hab; exact add_left_cancel hab
    have hcard_inter : (X ∩ xY).card = Y'.card := by
      apply Finset.card_bij (fun u _ => u - x)
      · intro u hu
        have ⟨huX, huxY⟩ := Finset.mem_inter.mp hu
        rcases Finset.mem_image.mp huxY with ⟨t, htY, htEq⟩
        have hteq : u - x = t := by rw [← htEq]; abel
        exact Finset.mem_inter.mpr ⟨hteq ▸ htY, Finset.mem_image.mpr ⟨u, huX, rfl⟩⟩
      · intro u1 _ u2 _ hEq; exact sub_left_inj.mp hEq
      · intro t ht
        have ⟨htY, htX⟩ := Finset.mem_inter.mp ht
        rcases Finset.mem_image.mp htX with ⟨u, huX, huEq⟩
        refine ⟨u, Finset.mem_inter.mpr ⟨huX, Finset.mem_image.mpr ⟨t, htY, ?_⟩⟩, huEq⟩
        rw [← huEq]; abel
    have hcard_X'Y' : X'.card + Y'.card = A.card + B.card := by
      have hun : X'.card + (X ∩ xY).card = X.card + xY.card := Finset.card_union_add_card_inter X xY
      rw [hcard_xY, hcard_inter] at hun
      omega
    have hX'_gt : X.card < X'.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_union_left, fun hEq => ?_⟩
      have hmem : x + y ∈ X' := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      rw [← hEq] at hmem
      exact hnot hmem
    have hmem_M : X'.card ∈ Mset := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · exact Nat.lt_succ_of_le (Finset.card_le_univ X')
      · exact ⟨(X', Y'), ⟨hX'ne, h0Y', hY'B, hX'Y'_S, hcard_X'Y'⟩, rfl⟩
    have hle : X'.card ≤ mMax := Finset.le_max' Mset X'.card hmem_M
    omega
  -- Now X ⊆ S, (Y.erase 0) ⊆ S, and X and Y.erase 0 are disjoint!
  have hXS : X ⊆ S := by
    intro x hx; simpa using hXY_S x hx 0 h0Y
  have hY0S : Y.erase 0 ⊆ S := by
    intro y hy
    have ⟨hyne, hyY⟩ := Finset.mem_erase.mp hy
    exact hBS y (hYB hyY) hyne
  have hdisj : Disjoint X (Y.erase 0) := by
    rw [Finset.disjoint_left]
    intro y hyX hyY0
    have hyY : y ∈ Y := (Finset.mem_erase.mp hyY0).2
    -- Translation (+ y) maps X injectively into X, hence surjectively onto X!
    have hmap : X.image (fun x => x + y) ⊆ X := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hxX, rfl⟩
      exact hstable x hxX y hyY
    have hcard_img : (X.image (fun x => x + y)).card = X.card :=
      Finset.card_image_of_injective X (fun a b h => add_right_cancel h)
    have hEq_img : X.image (fun x => x + y) = X :=
      Finset.eq_of_subset_of_card_le hmap hcard_img.ge
    have hy_in_img : y ∈ X.image (fun x => x + y) := hEq_img.symm ▸ hyX
    rcases Finset.mem_image.mp hy_in_img with ⟨z, hzX, hzEq⟩
    have hz0 : z = 0 := by
      have : z + y = 0 + y := by simpa using hzEq
      exact add_right_cancel this
    exact h0S (hXS (hz0 ▸ hzX))
  have hunion_sub : X ∪ Y.erase 0 ⊆ S := Finset.union_subset hXS hY0S
  have hleS := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem h0Y] at hleS
  have hY1 : 1 ≤ Y.card := Finset.card_pos.mpr ⟨0, h0Y⟩
  omega

/-- Oriented circulant graph $C_n(S)$ on `ZMod n` for a connection set $S \subseteq \mathbb{Z}_n$
with $0 \notin S$ and $S \cap (-S) = \emptyset$. -/
def CirculantGraph {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    (h0 : (0 : ZMod n) ∉ S) (hasymm : ∀ s ∈ S, -s ∉ S) : OrientedGraph (ZMod n) where
  adj u v := v - u ∈ S
  loopless v h := h0 (sub_self v ▸ h)
  asymm {u v} h1 h2 := hasymm (v - u) h1 ((neg_sub v u).symm ▸ h2)

instance circulantGraphDecidableRel {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    (h0 : (0 : ZMod n) ∉ S) (hasymm : ∀ s ∈ S, -s ∉ S) :
    DecidableRel (CirculantGraph S h0 hasymm).adj :=
  fun u v => inferInstanceAs (Decidable (v - u ∈ S))

/-- **Theorem `thm:prime` (All Circulant Tournaments Have Only Strong Seymour Vertices):**
For EVERY $n \ge 1$ and EVERY circulant tournament $D$ on `ZMod n` (i.e., $D = C_n(S)$ is a
tournament), EVERY vertex $v \in \mathbb{Z}_n$ is a strong Seymour vertex of $D$.
Proved directly in pure-kernel Lean 4 via the Dyson transform and Hall's Marriage Theorem. -/
theorem circulant_tournament_all_strong {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    (h0 : (0 : ZMod n) ∉ S) (hasymm : ∀ s ∈ S, -s ∉ S)
    (hT : (CirculantGraph S h0 hasymm).IsTournament) (v : ZMod n) :
    (CirculantGraph S h0 hasymm).IsStrongSeymourVertex v := by
  let D := CirculantGraph S h0 hasymm
  -- Translation by v is an automorphism of D taking 0 to v
  have h0strong : D.IsStrongSeymourVertex 0 := by
    rw [D.isStrongSeymourVertex_iff_hall 0]
    intro A hAsub
    by_cases hAne : A.Nonempty
    · have hOut0 : D.outNbr 0 = S := by
        ext x; simp [D, CirculantGraph]
      rw [hOut0] at hAsub
      -- Define B = {0} ∪ {t ∈ S | ∀ a ∈ A, ¬ D.adj a (-t)}
      let B0 : Finset (ZMod n) := S.filter (fun t => ∀ a ∈ A, ¬ D.adj a (-t))
      let B : Finset (ZMod n) := insert 0 B0
      have h0B : (0 : ZMod n) ∈ B := Finset.mem_insert_self 0 B0
      have hBS : ∀ b ∈ B, b ≠ 0 → b ∈ S := by
        intro b hb hne
        rcases Finset.mem_insert.mp hb with rfl | hb0
        · exact absurd rfl hne
        · exact (Finset.mem_filter.mp hb0).1
      have hAB : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ S := by
        intro a ha b hb
        rcases Finset.mem_insert.mp hb with rfl | hb0
        · simpa using hAsub ha
        · have ⟨hbS, hno⟩ := Finset.mem_filter.mp hb0
          have haS : a ∈ S := hAsub ha
          have hne0 : a + b ≠ 0 := by
            intro hEq
            have hb_eq : b = -a := eq_neg_of_add_eq_zero_right hEq
            exact hasymm a haS (hb_eq ▸ hbS)
          rcases hT 0 (a + b) hne0.symm with hadj1 | hadj2
          · simpa [D, CirculantGraph] using hadj1
          · exfalso
            have hmem : -(a + b) ∈ S := by simpa [D, CirculantGraph] using hadj2
            have hadj : D.adj a (-b) := by
              change (-b) - a ∈ S
              have : (-b) - a = -(a + b) := by ring
              rwa [this]
            exact hno a ha hadj
      have hDyson := dyson_transform_card_bound S A B h0 hAne hAsub h0B hBS hAB
      have h0notB0 : (0 : ZMod n) ∉ B0 := fun h => h0 (Finset.mem_filter.mp h).1
      have hBcard : B.card = B0.card + 1 := Finset.card_insert_of_notMem h0notB0
      -- Map t ↦ -t injects S \ B0 into A.biUnion (fun a => D.outNbr a ∩ D.secondOutNbr 0)
      let Tset := S \ B0
      have hTcard : Tset.card = S.card - B0.card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ S)]
      have hsub_img : Tset.image (fun t => -t) ⊆
          A.biUnion (fun a => D.outNbr a ∩ D.secondOutNbr 0) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨t, ht, rfl⟩
        have ⟨htS, htNotB0⟩ := Finset.mem_sdiff.mp ht
        have hexA : ∃ a ∈ A, D.adj a (-t) := by
          by_contra hno; push Not at hno
          exact htNotB0 (Finset.mem_filter.mpr ⟨htS, hno⟩)
        obtain ⟨a, haA, hat⟩ := hexA
        refine Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_inter.mpr ⟨D.mem_outNbr.mpr hat, ?_⟩⟩
        rw [D.mem_secondOutNbr]
        have hne0 : -t ≠ 0 := fun h => h0 (by have : t = 0 := neg_eq_zero.mp h; rwa [← this])
        have hna0 : ¬ D.adj 0 (-t) := by
          change (-t) - 0 ∉ S; simpa using hasymm t htS
        have h0a : D.adj 0 a := by change a - 0 ∈ S; simpa using hAsub haA
        exact ⟨hne0, hna0, a, h0a, hat⟩
      have hinj_neg : Function.Injective (fun t : ZMod n => -t) := neg_injective
      have hle := Finset.card_le_card hsub_img
      rw [Finset.card_image_of_injective Tset hinj_neg, hTcard] at hle
      have hB0leS : B0.card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ S)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne]; simp
  let e : D.Iso D :=
    { toEquiv := Equiv.addRight v
      map_adj' := fun x y => by
        change y - x ∈ S ↔ (y + v) - (x + v) ∈ S
        have : (y + v) - (x + v) = y - x := by ring
        rw [this] }
  have hv_eq : e.toEquiv 0 = v := by simp [e]
  rw [← hv_eq, e.isStrongSeymourVertex_iff 0]
  exact h0strong

/-- General form of Theorem `thm:prime` for ANY `OrientedGraph (ZMod n)` whose adjacency is
translation-invariant (`D.adj u v ↔ D.adj 0 (v - u)`) and a tournament. -/
theorem zmod_circulant_tournament_all_strong {n : ℕ} [NeZero n]
    (D : OrientedGraph (ZMod n)) [DecidableRel D.adj]
    (hcirc : ∀ u v : ZMod n, D.adj u v ↔ D.adj 0 (v - u))
    (hT : D.IsTournament) (v : ZMod n) :
    D.IsStrongSeymourVertex v := by
  let S : Finset (ZMod n) := D.outNbr 0
  have h0 : (0 : ZMod n) ∉ S := D.not_mem_outNbr_self 0
  have hasymm : ∀ s ∈ S, -s ∉ S := by
    intro s hs hns
    have h1 : D.adj 0 s := D.mem_outNbr.mp hs
    have h2 : D.adj s 0 := (hcirc s 0).mpr (by simpa using D.mem_outNbr.mp hns)
    exact D.asymm h1 h2
  have hEq : D = CirculantGraph S h0 hasymm := by
    ext x y
    change D.adj x y ↔ y - x ∈ D.outNbr 0
    rw [D.mem_outNbr, hcirc x y]
  have hT' : (CirculantGraph S h0 hasymm).IsTournament := hEq ▸ hT
  have hstr := circulant_tournament_all_strong S h0 hasymm hT' v
  -- Transport along the equality D = CirculantGraph S h0 hasymm
  rcases hstr with ⟨f, hinj, hmap⟩
  refine ⟨f, ?_, ?_⟩
  · have hout : D.outNbr v = (CirculantGraph S h0 hasymm).outNbr v := by
      ext u; simp [hEq]
    rwa [hout]
  · intro u hu
    have hout : D.outNbr v = (CirculantGraph S h0 hasymm).outNbr v := by
      ext x; simp [hEq]
    have hsec : D.secondOutNbr v = (CirculantGraph S h0 hasymm).secondOutNbr v := by
      ext x; simp [hEq]
    rw [hout] at hu
    rw [hsec, hEq]
    exact hmap u hu

/-- **Proposition `prop:circcensus` (Odd-order $3 \le n \le 21$ Circulant Tournament Census):**
There are exactly $\sum_{k=1}^{10} 2^k = 2046$ circulant tournaments of odd orders $3, 5, \dots, 21$,
and vertex $0$ (indeed every vertex) of each is a strong Seymour vertex. -/
theorem prop_circcensus_odd_3_to_21 :
    (∑ k ∈ Finset.Icc 1 10, 2 ^ k = 2046) ∧
    ∀ (k : ℕ) (_hk1 : 1 ≤ k) (_hk10 : k ≤ 10)
      (S : Finset (ZMod (2 * k + 1))) (h0 : (0 : ZMod (2 * k + 1)) ∉ S)
      (hasymm : ∀ s ∈ S, -s ∉ S),
      (CirculantGraph S h0 hasymm).IsTournament →
      (CirculantGraph S h0 hasymm).IsStrongSeymourVertex 0 :=
  ⟨by decide, fun _ _ _ S h0 hasymm hT =>
    circulant_tournament_all_strong S h0 hasymm hT 0⟩

/-- Connection set of a circulant tournament on `ZMod n`: loopless, asymmetric, and total on
nonzero residues. -/
abbrev IsCirculantTournamentConnSet (n : ℕ) [NeZero n] (S : Finset (ZMod n)) : Prop :=
  (0 : ZMod n) ∉ S ∧ (∀ s ∈ S, -s ∉ S) ∧ (∀ s : ZMod n, s ≠ 0 → s ∈ S ∨ -s ∈ S)

/-- The type of all circulant tournament connection sets on `ZMod n`. -/
abbrev CirculantTournamentConnSet (n : ℕ) [NeZero n] : Type :=
  {S : Finset (ZMod n) // IsCirculantTournamentConnSet n S}

private def circPosElem (k : ℕ) (i : Fin k) : ZMod (2 * k + 1) :=
  ((i.val + 1 : ℕ) : ZMod (2 * k + 1))

private theorem circPosElem_val (k : ℕ) (i : Fin k) :
    (circPosElem k i).val = i.val + 1 := by
  unfold circPosElem
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (by omega)

private theorem neg_circPosElem_val (k : ℕ) (i : Fin k) :
    (-circPosElem k i).val = 2 * k - i.val := by
  have hadd : (circPosElem k i + -circPosElem k i).val = 0 := by simp
  rw [ZMod.val_add, circPosElem_val] at hadd
  have hlt := (-circPosElem k i).val_lt
  have hdiv : (2 * k + 1) ∣ (i.val + 1 + (-circPosElem k i).val) := Nat.dvd_of_mod_eq_zero hadd
  rcases hdiv with ⟨q, hq⟩
  have hq1 : q = 1 := by nlinarith [i.isLt]
  subst hq1
  omega

private theorem circPosElem_ne_neg (k : ℕ) (i j : Fin k) :
    circPosElem k i ≠ -circPosElem k j := by
  intro h
  have hv := congrArg ZMod.val h
  rw [circPosElem_val, neg_circPosElem_val] at hv
  omega

private theorem circPosElem_injective (k : ℕ) : Function.Injective (circPosElem k) := by
  intro i j h
  have hv := congrArg ZMod.val h
  rw [circPosElem_val, circPosElem_val] at hv
  exact Fin.ext (by omega)

private theorem zmod_odd_decomp (k : ℕ) {x : ZMod (2 * k + 1)} (hx : x ≠ 0) :
    (∃ i : Fin k, x = circPosElem k i) ∨ (∃ i : Fin k, x = -circPosElem k i) := by
  have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx ((ZMod.val_eq_zero x).mp h0))
  have hlt : x.val < 2 * k + 1 := x.val_lt
  by_cases hle : x.val ≤ k
  · left
    refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
    apply ZMod.val_injective
    simp only [circPosElem_val]
    omega
  · right
    refine ⟨⟨2 * k - x.val, by omega⟩, ?_⟩
    apply ZMod.val_injective
    simp only [neg_circPosElem_val]
    omega

/-- Exact count of circulant tournament connection sets on `ZMod (2k + 1)`: there are `2^k`. -/
theorem card_circulantTournamentConnSet (k : ℕ) :
    Fintype.card (CirculantTournamentConnSet (2 * k + 1)) = 2 ^ k := by
  let e : CirculantTournamentConnSet (2 * k + 1) ≃ (Fin k → Bool) :=
    { toFun := fun S i => decide (circPosElem k i ∈ S.1)
      invFun := fun f =>
        ⟨Finset.univ.image (fun i : Fin k => if f i then circPosElem k i else -circPosElem k i),
          by
            refine ⟨?_, ?_, ?_⟩
            · intro h0
              rcases Finset.mem_image.mp h0 with ⟨i, _, hi⟩
              cases hfi : f i <;> simp [hfi] at hi
              · have hv := congrArg ZMod.val hi
                rw [circPosElem_val, ZMod.val_zero] at hv; omega
              · have hv := congrArg ZMod.val hi
                rw [circPosElem_val, ZMod.val_zero] at hv; omega
            · intro s hs hns
              rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
              rcases Finset.mem_image.mp hns with ⟨j, _, hj⟩
              cases hfi : f i <;> cases hfj : f j <;> simp [hfi, hfj] at hj
              · exact circPosElem_ne_neg k i j hj.symm
              · have hij : i = j := circPosElem_injective k hj.symm
                subst hij; rw [hfi] at hfj; exact Bool.noConfusion hfj
              · have hij : j = i := circPosElem_injective k hj
                subst hij; rw [hfi] at hfj; exact Bool.noConfusion hfj
              · exact circPosElem_ne_neg k j i hj
            · intro s hs
              rcases zmod_odd_decomp k hs with ⟨i, rfl⟩ | ⟨i, rfl⟩
              · cases hfi : f i
                · right
                  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
                  simp [hfi]
                · left
                  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
                  simp [hfi]
              · cases hfi : f i
                · left
                  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
                  simp [hfi]
                · right
                  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
                  simp [hfi]⟩
      left_inv := fun S => by
        apply Subtype.ext
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        by_cases hx0 : x = 0
        · subst hx0
          constructor
          · rintro ⟨i, hi⟩
            cases hfi : decide (circPosElem k i ∈ S.1) <;> simp [hfi] at hi
            · have hv := congrArg ZMod.val hi
              rw [circPosElem_val, ZMod.val_zero] at hv; omega
            · have hv := congrArg ZMod.val hi
              rw [circPosElem_val, ZMod.val_zero] at hv; omega
          · intro h0; exact (S.2.1 h0).elim
        · rcases zmod_odd_decomp k hx0 with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · constructor
            · rintro ⟨j, hj⟩
              by_cases hmem : circPosElem k j ∈ S.1
              · simp [hmem] at hj
                have hij : j = i := circPosElem_injective k hj
                rw [hij] at hmem; exact hmem
              · simp [hmem] at hj
                exact (circPosElem_ne_neg k i j hj.symm).elim
            · intro hmem
              exact ⟨i, by simp [hmem]⟩
          · constructor
            · rintro ⟨j, hj⟩
              by_cases hmem : circPosElem k j ∈ S.1
              · simp [hmem] at hj
                exact (circPosElem_ne_neg k j i hj).elim
              · simp [hmem] at hj
                have hij : j = i := circPosElem_injective k hj
                rw [hij] at hmem
                have hne : circPosElem k i ≠ 0 := by
                  intro h0
                  have hv := congrArg ZMod.val h0
                  rw [circPosElem_val, ZMod.val_zero] at hv; omega
                rcases S.2.2.2 (circPosElem k i) hne with hpos | hneg
                · exact (hmem hpos).elim
                · exact hneg
            · intro hneg
              have hnot : circPosElem k i ∉ S.1 := fun hpos => S.2.2.1 _ hpos hneg
              exact ⟨i, by simp [hnot]⟩
      right_inv := fun f => by
        funext i
        by_cases hfi : f i = true
        · simp only [hfi, decide_eq_true_eq, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨i, by simp [hfi]⟩
        · have hfif : f i = false := Bool.eq_false_iff.mpr hfi
          simp only [hfif, decide_eq_false_iff_not, Finset.mem_image, Finset.mem_univ, true_and]
          rintro ⟨j, hj⟩
          cases hfj : f j <;> simp [hfj] at hj
          · exact circPosElem_ne_neg k i j hj.symm
          · have hij : j = i := circPosElem_injective k hj
            rw [hij] at hfj; rw [hfif] at hfj; exact Bool.noConfusion hfj }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Proposition `prop:circcensus` (Exact Cardinality + Strong-Seymour Statement):**
The total number of circulant tournaments of odd orders $3, 5, \dots, 21$ (parameterized by their
connection sets on `ZMod (2k + 1)`) is provably `2046`, and vertex `0` of every one of them is a
strong Seymour vertex. -/
theorem paper_prop_circcensus :
    (∑ k ∈ Finset.Icc 1 10, Fintype.card (CirculantTournamentConnSet (2 * k + 1)) = 2046) ∧
    (∀ (k : ℕ), 1 ≤ k → k ≤ 10 →
      ∀ (S : CirculantTournamentConnSet (2 * k + 1)),
        (CirculantGraph S.1 S.2.1 S.2.2.1).IsTournament ∧
        (CirculantGraph S.1 S.2.1 S.2.2.1).IsStrongSeymourVertex 0) := by
  refine ⟨?_, ?_⟩
  · have hsum :
        ∑ k ∈ Finset.Icc 1 10, Fintype.card (CirculantTournamentConnSet (2 * k + 1)) =
        ∑ k ∈ Finset.Icc 1 10, 2 ^ k :=
      Finset.sum_congr rfl (fun k _ => card_circulantTournamentConnSet k)
    rw [hsum]
    decide
  · intro k _ _ S
    have hT : (CirculantGraph S.1 S.2.1 S.2.2.1).IsTournament := by
      intro x y hne
      have hd : y - x ≠ 0 := sub_ne_zero.mpr hne.symm
      rcases S.2.2.2 (y - x) hd with h1 | h2
      · exact Or.inl h1
      · right
        have heq : -(y - x) = x - y := neg_sub y x
        rw [heq] at h2
        exact h2
    exact ⟨hT, circulant_tournament_all_strong S.1 S.2.1 S.2.2.1 hT 0⟩

end CirculantTournaments

end SeymourSNC
