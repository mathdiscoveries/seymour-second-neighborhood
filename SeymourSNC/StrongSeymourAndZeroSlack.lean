/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import SeymourSNC.Basic
public import SeymourSNC.ConverseAndCirculants
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Tactic
import SeymourSNC.HuangPengBarrier

/-!
# Regular Tournament Matching Lower Bound, $R_{11}^*$, Zero-Slack Multiplicity, and Pisa Separation

Formalizes Theorem 2.4 (Prong 2) and Theorem 3.1 + Concrete §3 Witnesses (Prong 3) of
the companion paper (`seymour-second-neighborhood`):

- **Theorem 2.4(1) (`regular_tournament_matching_lower_bound`):**
  Unconditional elementary unweighted Hall-complement proof that every vertex $v$ of every
  $k$-regular tournament ($k \ge 1$) satisfies
  $\nu(v) \ge k - \max(0, \lfloor (k - 2)/3 \rfloor) = \min(k, \lceil (2k + 2)/3 \rceil)$.
- **Theorem 2.4(2) (`regular_tournament_all_strong_of_le_four`):**
  Every vertex of every $k$-regular tournament with $1 \le k \le 4$ ($n \in \{3, 5, 7, 9\}$)
  is a strong Seymour vertex (attributing prior statement to `AustinBGibbons/ssnc`, Jul 2026).
- **Theorem 2.4(3) (`R11Star`):**
  Explicit $55$-arc $5$-regular Seymour-tight tournament on $11$ vertices where vertex $0$
  attains exact maximum matching $\nu(0) = 4 = \lceil (2 \cdot 5 + 2)/3 \rceil < 5$ while
  vertices $1, \dots, 10$ are all strong Seymour vertices.
- **Theorem 3.1 (`zero_slack_multiplicity_lemma`, `unique_seymourVertex_sink_or_strict_slack`):**
  Half-integer perturbation $\eta = \mathbf{1} + \frac{1}{2} e_{u_0}$ proves that no non-sink
  zero-slack vertex can be the unique Seymour vertex under vertex-weighted SNC.
- **Concrete §3 Witnesses (`C3Graph`, `PisaNonTight6`, `halkiewicz_pisa_ne_sc_seymourTight_at_six`):**
  Pure-kernel separation at $n = 6$ between Halkiewicz Pisa graphs (strongly connected with
  $\max_v \sigma_D(v) = 0$) and strongly connected Seymour-tight oriented graphs ($\sigma_D \equiv 0$).
-/

@[expose] public section

namespace SeymourSNC

open Finset OrientedGraph

/-! ## Theorem 2.4: Regular Tournament Matching Lower Bound & $R_{11}^*$ -/

section Theorem24

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every nonempty $k$-regular tournament has $2k + 1$ vertices. -/
theorem regular_tournament_card_eq_two_mul_add_one [Nonempty V]
    (T : OrientedGraph V) [DecidableRel T.adj] {k : ℕ}
    (hT : T.IsTournament) (hreg : T.IsRegular k) :
    Fintype.card V = 2 * k + 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := T.card_eq_one_add_outDeg_add_inDeg_of_isTournament hT v
  have ho := (hreg v).1
  have hi := (hreg v).2
  omega

/-- Every $k$-regular tournament ($k \ge 1$) has diameter 2: $N^{++}(v) = N^-(v)$ for all $v$. -/
theorem regular_tournament_secondOutNbr_eq_inNbr
    (T : OrientedGraph V) [DecidableRel T.adj] {k : ℕ}
    (hT : T.IsTournament) (hreg : T.IsRegular k) (v : V) :
    T.secondOutNbr v = T.inNbr v := by
  ext w
  simp only [mem_secondOutNbr, mem_inNbr]
  constructor
  · rintro ⟨hne, hna, _⟩
    rcases hT v w (Ne.symm hne) with hvw | hwv
    · exact absurd hvw hna
    · exact hwv
  · intro hwv
    have hne : w ≠ v := fun h => T.loopless v (h ▸ hwv)
    have hna : ¬ T.adj v w := T.asymm hwv
    refine ⟨hne, hna, ?_⟩
    by_contra hno
    push Not at hno
    -- If no u ∈ N^+(v) has u → w, then w → u for all u ∈ N^+(v) and w → v, so d^+(w) ≥ k + 1
    have hsub : insert v (T.outNbr v) ⊆ T.outNbr w := by
      intro x hx
      rw [mem_outNbr]
      rcases Finset.mem_insert.mp hx with rfl | hxu
      · exact hwv
      · have hvx : T.adj v x := T.mem_outNbr.mp hxu
        have hwx_ne : w ≠ x := fun h => hna (h ▸ hvx)
        rcases hT w x hwx_ne with hwx | hxw
        · exact hwx
        · exact absurd hxw (hno x hvx)
    have hcard : (insert v (T.outNbr v)).card ≤ T.outDeg w := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (T.not_mem_outNbr_self v)] at hcard
    have hov : T.outDeg v = k := (hreg v).1
    have how : T.outDeg w = k := (hreg w).1
    unfold outDeg at hov
    omega

/-- Every regular tournament is Seymour-tight. -/
theorem regular_tournament_isSeymourTight
    (T : OrientedGraph V) [DecidableRel T.adj] {k : ℕ}
    (hT : T.IsTournament) (hreg : T.IsRegular k) :
    T.IsSeymourTight := by
  intro v
  unfold IsSeymourTightVertex secondOutDeg
  rw [regular_tournament_secondOutNbr_eq_inNbr T hT hreg v]
  exact (hreg v).2.trans (hreg v).1.symm

/-- Exact arithmetic identity of Theorem 2.4(1): for all $k \ge 1$,
$k - \max(0, \lfloor (k - 2) / 3 \rfloor) = \min(k, \lceil (2k + 2) / 3 \rceil)$. -/
theorem regular_tournament_matching_bound_arith {k : ℕ} (hk : 1 ≤ k) :
    k - (k - 2) / 3 = min k ((2 * k + 4) / 3) := by
  omega

/-- **Theorem 2.4(1) (Regular Tournament Matching Lower Bound):**
Every vertex $v$ of every $k$-regular tournament ($k \ge 1$) admits an arc-matching from
$N^+(v)$ into $N^{++}(v)$ of size at least
$k - \max(0, \lfloor (k - 2) / 3 \rfloor) = \min(k, \lceil (2k + 2) / 3 \rceil)$. -/
theorem regular_tournament_matching_lower_bound
    (T : OrientedGraph V) [DecidableRel T.adj] {k : ℕ} (hk : 1 ≤ k)
    (hT : T.IsTournament) (hreg : T.IsRegular k) (v : V) :
    T.MaxMatchingAtLeast v (min k ((2 * k + 4) / 3)) := by
  rw [← regular_tournament_matching_bound_arith hk]
  have hov : T.outDeg v = k := (hreg v).1
  rw [← hov]
  apply T.maxMatchingAtLeast_of_hall_deficiency
  intro S hSsub hSne
  set A := T.outNbr v
  set B := T.secondOutNbr v
  set W := S.biUnion (fun u => T.outNbr u ∩ B)
  have hBeq : B = T.inNbr v := regular_tournament_secondOutNbr_eq_inNbr T hT hreg v
  have hAcard : A.card = k := (hreg v).1
  have hBcard : B.card = k := by rw [hBeq]; exact (hreg v).2
  have hWsubB : W ⊆ B := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨u, _, huw⟩
    exact (Finset.mem_inter.mp huw).2
  set s := S.card
  set r := W.card
  have hs1 : 1 ≤ s := Finset.Nonempty.card_pos hSne
  have hslek : s ≤ k := (Finset.card_le_card hSsub).trans_eq hAcard
  have hrlek : r ≤ k := (Finset.card_le_card hWsubB).trans_eq hBcard
  by_contra hgt
  -- Deficiency δ = s - r ≥ (k - 2) / 3 + 1 ≥ 1, so 3 * δ + 2 > k
  set δ := s - r
  have hδ1 : 1 ≤ δ := by omega
  have h3δ : k < 3 * δ + 2 := by omega
  have hr_eq : r + δ = s := by omega
  -- Step 1: Out-degree sum on S gives s ≥ 2 * δ + 1
  have hS_bound : ∀ u ∈ S, k ≤ (T.outNbr u ∩ S).card + (k - s) + r := by
    intro u hu
    have huA : u ∈ A := hSsub hu
    have hvu : T.adj v u := T.mem_outNbr.mp huA
    have hsub : T.outNbr u ⊆ (T.outNbr u ∩ S) ∪ ((A \ S) ∪ W) := by
      intro x hx
      have hux : T.adj u x := T.mem_outNbr.mp hx
      have hxv : x ≠ v := fun h => T.asymm hvu (h ▸ hux)
      have hx_all : x ∈ insert v (A ∪ B) := by
        rw [hBeq, T.outNbr_union_inNbr_of_isTournament hT v]; exact Finset.mem_univ x
      rcases Finset.mem_insert.mp hx_all with rfl | hxAB
      · exact absurd rfl hxv
      · rcases Finset.mem_union.mp hxAB with hxA | hxB
        · by_cases hxS : x ∈ S
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hxS⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, hxS⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_inter.mpr ⟨hx, hxB⟩⟩))
    have h1 : T.outDeg u ≤ ((T.outNbr u ∩ S) ∪ ((A \ S) ∪ W)).card := Finset.card_le_card hsub
    have h2 : ((T.outNbr u ∩ S) ∪ ((A \ S) ∪ W)).card ≤
        (T.outNbr u ∩ S).card + ((A \ S).card + W.card) := by
      calc ((T.outNbr u ∩ S) ∪ ((A \ S) ∪ W)).card
          ≤ (T.outNbr u ∩ S).card + ((A \ S) ∪ W).card := Finset.card_union_le _ _
        _ ≤ (T.outNbr u ∩ S).card + ((A \ S).card + W.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
    have hAS : (A \ S).card = k - s := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSsub, hAcard]
    have hou : T.outDeg u = k := (hreg u).1
    omega
  have hsumS : s * k ≤ (∑ u ∈ S, (T.outNbr u ∩ S).card) + s * (k - s) + s * r := by
    calc s * k = ∑ _u ∈ S, k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ S, ((T.outNbr u ∩ S).card + (k - s) + r) := Finset.sum_le_sum hS_bound
      _ = (∑ u ∈ S, (T.outNbr u ∩ S).card) + s * (k - s) + s * r := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
            smul_eq_mul, smul_eq_mul]
  have htourS : 2 * ∑ u ∈ S, (T.outNbr u ∩ S).card = s * (s - 1) :=
    T.two_mul_sum_outDeg_in_subset_eq_of_isTournament hT S
  have hs_ge : 2 * δ + 1 ≤ s := by
    have hmul : 2 * (s * k) ≤ s * (s - 1) + 2 * (s * (k - s)) + 2 * (s * r) := by
      have h2 := Nat.mul_le_mul_left 2 hsumS
      rw [mul_add, mul_add, htourS] at h2
      exact h2
    zify [hs1, hslek] at hmul hr_eq
    nlinarith
  -- Step 2: Out-degree sum on B \ W gives s + 1 ≤ k - δ
  set B2 := B \ W
  have hB2card : B2.card = k - r := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hWsubB, hBcard]
  have hkr1 : 1 ≤ k - r := by omega
  have hB2_bound : ∀ z ∈ B2, 1 + s + (T.outNbr z ∩ B2).card ≤ k := by
    intro z hz
    have ⟨hzB, hzW⟩ := Finset.mem_sdiff.mp hz
    have hzv : T.adj z v := by rw [hBeq, mem_inNbr] at hzB; exact hzB
    have hzS : ∀ u ∈ S, T.adj z u := by
      intro u hu
      have huA : u ∈ A := hSsub hu
      have hne : z ≠ u := by
        intro hEq; subst hEq
        exact (Finset.disjoint_left.mp (T.disjoint_outNbr_inNbr v)) huA (hBeq ▸ hzB)
      rcases hT z u hne with hzu | huz
      · exact hzu
      · exfalso
        exact hzW (Finset.mem_biUnion.mpr
          ⟨u, hu, Finset.mem_inter.mpr ⟨T.mem_outNbr.mpr huz, hzB⟩⟩)
    have hsub : insert v S ∪ (T.outNbr z ∩ B2) ⊆ T.outNbr z := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_insert.mp hx1 with rfl | hxS
        · exact T.mem_outNbr.mpr hzv
        · exact T.mem_outNbr.mpr (hzS x hxS)
      · exact (Finset.mem_inter.mp hx2).1
    have hvS : v ∉ S := fun hv => T.not_mem_outNbr_self v (hSsub hv)
    have hdisj : Disjoint (insert v S) (T.outNbr z ∩ B2) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxB : x ∈ B := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).1
      rcases Finset.mem_insert.mp hx1 with rfl | hxS
      · exact T.not_mem_secondOutNbr_self x hxB
      · exact (Finset.disjoint_left.mp (T.disjoint_outNbr_secondOutNbr v)) (hSsub hxS) hxB
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hvS] at hcard_le
    have hoz : T.outDeg z = k := (hreg z).1
    unfold outDeg at hoz
    omega
  have hsumB2 : (k - r) * (1 + s) + ∑ z ∈ B2, (T.outNbr z ∩ B2).card ≤ (k - r) * k := by
    calc (k - r) * (1 + s) + ∑ z ∈ B2, (T.outNbr z ∩ B2).card
        = ∑ z ∈ B2, (1 + s + (T.outNbr z ∩ B2).card) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hB2card]
      _ ≤ ∑ _z ∈ B2, k := Finset.sum_le_sum hB2_bound
      _ = (k - r) * k := by rw [Finset.sum_const, smul_eq_mul, hB2card]
  have htourB2 : 2 * ∑ z ∈ B2, (T.outNbr z ∩ B2).card = (k - r) * (k - r - 1) := by
    rw [T.two_mul_sum_outDeg_in_subset_eq_of_isTournament hT B2, hB2card]
  have hs_le : s + 1 + δ ≤ k := by
    have hmul : 2 * ((k - r) * (1 + s)) + (k - r) * (k - r - 1) ≤ 2 * ((k - r) * k) := by
      have h2 := Nat.mul_le_mul_left 2 hsumB2
      rw [mul_add, htourB2] at h2
      exact h2
    zify [hkr1, hrlek] at hmul hr_eq
    nlinarith
  omega

/-- **Theorem 2.4(2) (All-Strong Threshold $k \le 4$, i.e. $n \in \{3, 5, 7, 9\}$):**
Every vertex of every $k$-regular tournament with $1 \le k \le 4$ is a strong Seymour vertex. -/
theorem regular_tournament_all_strong_of_le_four
    (T : OrientedGraph V) [DecidableRel T.adj] {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hT : T.IsTournament) (hreg : T.IsRegular k) (v : V) :
    T.IsStrongSeymourVertex v := by
  rw [T.isStrongSeymourVertex_iff_maxMatchingAtLeast, (hreg v).1]
  have h := regular_tournament_matching_lower_bound T hk1 hT hreg v
  have hmin : min k ((2 * k + 4) / 3) = k := by omega
  rwa [hmin] at h

/-- Adjacency predicate for the explicit $11$-vertex $5$-regular sharpness tournament $R_{11}^*$.
Partition $V = \{0\} \sqcup S \sqcup A_2 \sqcup W \sqcup B_2$ with $S = \{1, 2, 3\}$,
$A_2 = \{4, 5\}$, $W = \{6, 7\}$, $B_2 = \{8, 9, 10\}$. -/
def r11AdjBool (u v : Fin 11) : Bool :=
  let a := u.val
  let b := v.val
  if a = 0 then (1 ≤ b ∧ b ≤ 5)
  else if b = 0 then (6 ≤ a ∧ a ≤ 10)
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then true
  else if (1 ≤ a ∧ a ≤ 3) ∧ (4 ≤ b ∧ b ≤ 7) then true
  else if (8 ≤ a ∧ a ≤ 10) ∧ (1 ≤ b ∧ b ≤ 3) then true
  else if (a = 8 ∧ b = 9) ∨ (a = 9 ∧ b = 10) ∨ (a = 10 ∧ b = 8) then true
  else if (4 ≤ a ∧ a ≤ 7) ∧ (8 ≤ b ∧ b ≤ 10) then true
  else (a = 4 ∧ b = 5) ∨ (a = 6 ∧ b = 7) ∨ (a = 5 ∧ b = 6) ∨
       (a = 5 ∧ b = 7) ∨ (a = 4 ∧ b = 6) ∨ (a = 7 ∧ b = 4)

/-- **Theorem 2.4(3):** Explicit $55$-arc $5$-regular Seymour-tight tournament $R_{11}^*$
on `Fin 11` attaining the exact Theorem 2.4(1) matching lower bound $\nu(0) = 4 < 5$. -/
theorem R11Star_loopless (v : Fin 11) : ¬ (r11AdjBool v v = true) := by
  fin_cases v <;> decide

theorem R11Star_asymm {u v : Fin 11} (h1 : r11AdjBool u v = true)
    (h2 : r11AdjBool v u = true) : False := by
  revert h1 h2; fin_cases u <;> fin_cases v <;> decide

def R11Star : OrientedGraph (Fin 11) where
  adj u v := r11AdjBool u v = true
  loopless := R11Star_loopless
  asymm := R11Star_asymm

instance r11StarDecidableRel : DecidableRel R11Star.adj :=
  fun u v => inferInstanceAs (Decidable (r11AdjBool u v = true))

theorem R11Star_isTournament : R11Star.IsTournament := by
  intro u v hne; revert hne; fin_cases u <;> fin_cases v <;> decide

theorem R11Star_isRegular_five : R11Star.IsRegular 5 := by
  intro v; fin_cases v <;> decide

theorem R11Star_isSeymourTight : R11Star.IsSeymourTight :=
  regular_tournament_isSeymourTight R11Star R11Star_isTournament R11Star_isRegular_five

theorem R11Star_arcCount : R11Star.arcCount = 55 := by
  unfold arcCount
  have h : ∀ v : Fin 11, R11Star.outDeg v = 5 := fun v => (R11Star_isRegular_five v).1
  simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Explicit 4-matching witnessing $\nu(0) \ge 4$ in $R_{11}^*$. -/
private def r11Match0 : Fin 11 → Fin 11
  | ⟨1, _⟩ => 7
  | ⟨2, _⟩ => 6
  | ⟨4, _⟩ => 9
  | ⟨5, _⟩ => 8
  | x => x

/-- **Theorem 2.4(3a):** Vertex $0$ of $R_{11}^*$ attains exact maximum matching size
$\nu(0) = 4 = \lceil (2 \cdot 5 + 2) / 3 \rceil < 5$. -/
theorem R11Star_vertex0_exact_matching : R11Star.HasExactMaxMatching 0 4 := by
  constructor
  · -- Lower bound: explicit 4-matching on {1, 2, 4, 5} → {7, 6, 9, 8}
    refine ⟨{1, 2, 4, 5}, by decide, by decide, r11Match0, ?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂ hEq
      have hu₁' : u₁ ∈ ({1, 2, 4, 5} : Finset (Fin 11)) := hu₁
      have hu₂' : u₂ ∈ ({1, 2, 4, 5} : Finset (Fin 11)) := hu₂
      revert hu₁' hu₂' hEq
      fin_cases u₁ <;> fin_cases u₂ <;> decide
    · intro u hu
      revert hu
      fin_cases u <;> decide
  · -- Upper bound: Hall witness S = {1, 2, 3} ⊆ N^+(0) has N_{N^{++}(0)}(S) = {6, 7} of size 2
    have hS : ({1, 2, 3} : Finset (Fin 11)) ⊆ R11Star.outNbr 0 := by decide
    have hup := R11Star.maxMatchingAtMost_of_hall_witness hS
    have hval : R11Star.outDeg 0 - ({1, 2, 3} : Finset (Fin 11)).card +
        (({1, 2, 3} : Finset (Fin 11)).biUnion
          (fun u => R11Star.outNbr u ∩ R11Star.secondOutNbr 0)).card = 4 := by decide
    rwa [hval] at hup

/-- Vertex $0$ of $R_{11}^*$ is NOT a strong Seymour vertex. -/
theorem R11Star_vertex0_not_strong : ¬ R11Star.IsStrongSeymourVertex 0 := by
  intro hs
  rw [R11Star.isStrongSeymourVertex_iff_maxMatchingAtLeast] at hs
  have hdeg : R11Star.outDeg 0 = 5 := (R11Star_isRegular_five 0).1
  rw [hdeg] at hs
  rcases hs with ⟨S, hSsub, hScard, hM⟩
  have hle : S.card ≤ 4 := R11Star_vertex0_exact_matching.2 S hSsub hM
  omega

/-- Explicit 5-matchings certifying that vertices $1, \dots, 10$ of $R_{11}^*$ are all
strong Seymour vertices. -/
private def r11MatchOther (v u : Fin 11) : Fin 11 :=
  match v.val, u.val with
  | 1, 2 => 3 | 1, 4 => 10 | 1, 5 => 9 | 1, 6 => 8 | 1, 7 => 0
  | 2, 3 => 1 | 2, 4 => 10 | 2, 5 => 9 | 2, 6 => 8 | 2, 7 => 0
  | 3, 1 => 2 | 3, 4 => 10 | 3, 5 => 9 | 3, 6 => 8 | 3, 7 => 0
  | 4, 5 => 7 | 4, 6 => 0  | 4, 8 => 3 | 4, 9 => 2 | 4, 10 => 1
  | 5, 6 => 0 | 5, 7 => 4  | 5, 8 => 3 | 5, 9 => 2 | 5, 10 => 1
  | 6, 0 => 5 | 6, 7 => 4  | 6, 8 => 3 | 6, 9 => 2 | 6, 10 => 1
  | 7, 0 => 5 | 7, 4 => 6  | 7, 8 => 3 | 7, 9 => 2 | 7, 10 => 1
  | 8, 0 => 5 | 8, 1 => 7  | 8, 2 => 6 | 8, 3 => 4 | 8, 9 => 10
  | 9, 0 => 5 | 9, 1 => 7  | 9, 2 => 6 | 9, 3 => 4 | 9, 10 => 8
  | 10, 0 => 5 | 10, 1 => 7 | 10, 2 => 6 | 10, 3 => 4 | 10, 8 => 9
  | _, _ => u

/-- **Theorem 2.4(3b):** Every vertex $v \in \{1, \dots, 10\}$ of $R_{11}^*$ is a strong
Seymour vertex (giving strong-Seymour multiplicity `10`). -/
theorem R11Star_other_vertices_strong :
    ∀ v : Fin 11, v ≠ 0 → R11Star.IsStrongSeymourVertex v := by
  intro v hne
  refine ⟨r11MatchOther v, ?_, ?_⟩
  · intro u₁ hu₁ u₂ hu₂ hEq
    have h1 : u₁ ∈ R11Star.outNbr v := hu₁
    have h2 : u₂ ∈ R11Star.outNbr v := hu₂
    revert hne h1 h2 hEq
    fin_cases v <;> fin_cases u₁ <;> fin_cases u₂ <;> decide
  · intro u hu
    revert hne hu
    fin_cases v <;> fin_cases u <;> decide

end Theorem24

/-! ## Theorem 3.1: Zero-Slack Multiplicity Lemma & Small Concrete Witnesses -/

section Theorem31

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertex-weighted Seymour property at rational vertex weights `η : V → ℚ`. -/
def HasWeightedSNC (D : OrientedGraph V) [DecidableRel D.adj] (η : V → ℚ) : Prop :=
  ∃ v : V, ∑ u ∈ D.outNbr v, η u ≤ ∑ w ∈ D.secondOutNbr v, η w

/-- The $\{1, \frac{3}{2}\}$-perturbation weighting $\eta = \mathbf{1} + \frac{1}{2} e_{u_0}$. -/
def unitPerturbWeight (u₀ : V) (x : V) : ℚ :=
  if x = u₀ then (3 / 2 : ℚ) else 1

omit [Fintype V] in
private theorem sum_unitPerturbWeight (S : Finset V) (u₀ : V) :
    ∑ x ∈ S, unitPerturbWeight u₀ x =
      (S.card : ℚ) + if u₀ ∈ S then (1 / 2 : ℚ) else 0 := by
  have hrew : ∀ x : V, unitPerturbWeight u₀ x = (1 : ℚ) + if x = u₀ then (1 / 2 : ℚ) else 0 := by
    intro x; unfold unitPerturbWeight; split_ifs <;> norm_num
  simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_ite_eq']

/-- **Theorem 3.1 (Zero-Slack Multiplicity Lemma):**
For any finite oriented graph $D$, if $v_0$ is a non-sink ($|N^+(v_0)| \ge 1$) with zero
Seymour slack ($|N^{++}(v_0)| = |N^+(v_0)|$), and $D$ satisfies vertex-weighted SNC at
$\eta = \mathbf{1} + \frac{1}{2} e_{u_0}$ for an out-neighbor $u_0 \in N^+(v_0)$, then
$D$ possesses a *second* unweighted Seymour vertex $v_1 \ne v_0$. -/
theorem zero_slack_multiplicity_lemma
    (D : OrientedGraph V) [DecidableRel D.adj] {v₀ u₀ : V}
    (hu₀ : u₀ ∈ D.outNbr v₀)
    (hzero : D.secondOutDeg v₀ = D.outDeg v₀)
    (hWSNC : HasWeightedSNC D (unitPerturbWeight u₀)) :
    ∃ v₁ : V, v₁ ≠ v₀ ∧ D.IsSeymourVertex v₁ := by
  rcases hWSNC with ⟨v₁, hv₁⟩
  rw [sum_unitPerturbWeight, sum_unitPerturbWeight] at hv₁
  have hne : v₁ ≠ v₀ := by
    intro hEq; subst hEq
    have hu₀_not2 : u₀ ∉ D.secondOutNbr v₁ :=
      Finset.disjoint_left.mp (D.disjoint_outNbr_secondOutNbr v₁) hu₀
    simp only [hu₀, hu₀_not2, ↓reduceIte, add_zero] at hv₁
    have hz : ((D.secondOutNbr v₁).card : ℚ) = ((D.outNbr v₁).card : ℚ) := by
      exact_mod_cast hzero
    linarith
  refine ⟨v₁, hne, ?_⟩
  unfold IsSeymourVertex outDeg secondOutDeg
  have h1 : (0 : ℚ) ≤ if u₀ ∈ D.outNbr v₁ then (1 / 2 : ℚ) else 0 := by
    split_ifs <;> norm_num
  have h2 : (if u₀ ∈ D.secondOutNbr v₁ then (1 / 2 : ℚ) else 0) ≤ (1 / 2 : ℚ) := by
    split_ifs <;> norm_num
  have hq : ((D.outNbr v₁).card : ℚ) ≤ ((D.secondOutNbr v₁).card : ℚ) + (1 / 2 : ℚ) := by
    linarith
  by_contra hlt
  push Not at hlt
  have hstep : (D.secondOutNbr v₁).card + 1 ≤ (D.outNbr v₁).card := hlt
  have hstepQ : ((D.secondOutNbr v₁).card : ℚ) + 1 ≤ ((D.outNbr v₁).card : ℚ) := by
    exact_mod_cast hstep
  linarith

/-- **Theorem 3.1 Corollary:** Under $\{1, \frac{3}{2}\}$-weighted SNC, any unique Seymour
vertex of $D$ must either be a sink ($d^+(v_0) = 0$) or have strict expansion
($|N^{++}(v_0)| > |N^+(v_0)|$). -/
theorem unique_seymourVertex_sink_or_strict_slack
    (D : OrientedGraph V) [DecidableRel D.adj] {v₀ : V}
    (hWSNC : ∀ u : V, HasWeightedSNC D (unitPerturbWeight u))
    (hSey : D.IsSeymourVertex v₀)
    (huniq : ∀ v : V, D.IsSeymourVertex v → v = v₀) :
    D.outDeg v₀ = 0 ∨ D.outDeg v₀ < D.secondOutDeg v₀ := by
  by_cases h0 : D.outDeg v₀ = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    unfold IsSeymourVertex at hSey
    by_contra hnotlt
    have hzero : D.secondOutDeg v₀ = D.outDeg v₀ := by omega
    have hne : (D.outNbr v₀).Nonempty := Finset.card_pos.mp (by unfold outDeg at h0; omega)
    obtain ⟨u₀, hu₀⟩ := hne
    obtain ⟨v₁, hv₁ne, hv₁sey⟩ :=
      zero_slack_multiplicity_lemma D hu₀ hzero (hWSNC u₀)
    exact hv₁ne (huniq v₁ hv₁sey)

/-! ## Concrete Small Witnesses: $\vec{C}_3$ and $n = 6$ Halkiewicz Pisa vs SC Seymour-Tight -/

/-- The directed 3-cycle $\vec{C}_3$ (`0 → 1 → 2 → 0`). -/
def C3Graph : OrientedGraph (Fin 3) where
  adj u v := (v.val + 3 - u.val) % 3 = 1
  loopless v := by omega
  asymm {u v} h1 h2 := by omega

instance c3GraphDecidableRel : DecidableRel C3Graph.adj :=
  fun u v => inferInstanceAs (Decidable ((v.val + 3 - u.val) % 3 = 1))

theorem C3Graph_isRegular_one : C3Graph.IsRegular 1 :=
  fun v => by fin_cases v <;> decide

theorem C3Graph_isSeymourTight : C3Graph.IsSeymourTight :=
  fun v => by unfold IsSeymourTightVertex; fin_cases v <;> decide

theorem C3Graph_isStronglyConnected : C3Graph.IsStronglyConnected := by
  intro u v
  have h01 : C3Graph.adj 0 1 := by decide
  have h12 : C3Graph.adj 1 2 := by decide
  have h20 : C3Graph.adj 2 0 := by decide
  fin_cases u <;> fin_cases v
  · exact .refl
  · exact Relation.ReflTransGen.single h01
  · exact (Relation.ReflTransGen.single h01).tail h12
  · exact (Relation.ReflTransGen.single h12).tail h20
  · exact .refl
  · exact Relation.ReflTransGen.single h12
  · exact Relation.ReflTransGen.single h20
  · exact (Relation.ReflTransGen.single h20).tail h01
  · exact .refl

theorem C3Graph_isPisaGraph : C3Graph.IsPisaGraph :=
  ⟨C3Graph_isStronglyConnected,
   fun v => (C3Graph_isSeymourTight v).le,
   ⟨0, C3Graph_isSeymourTight 0⟩⟩

/-- Concrete Theorem 3.1 perturbation witness on $\vec{C}_3$: putting weight $\frac{3}{2}$ on
$u_0 = 1 \in N^+(0)$ eliminates vertex $0$ while vertex $2$ satisfies $\eta(N^{++}(2)) = \frac{3}{2} \ge 1 = \eta(N^+(2))$. -/
theorem C3Graph_zero_slack_perturb_witness :
    HasWeightedSNC C3Graph (unitPerturbWeight (1 : Fin 3)) ∧
    ∃ v₁ : Fin 3, v₁ ≠ 0 ∧ C3Graph.IsSeymourVertex v₁ := by
  have hW : HasWeightedSNC C3Graph (unitPerturbWeight (1 : Fin 3)) := by
    refine ⟨2, ?_⟩
    have h1 : C3Graph.outNbr 2 = {0} := by decide
    have h2 : C3Graph.secondOutNbr 2 = {1} := by decide
    rw [h1, h2]
    norm_num [unitPerturbWeight]
  exact ⟨hW, zero_slack_multiplicity_lemma C3Graph (by decide) (C3Graph_isSeymourTight 0) hW⟩

/-- Adjacency predicate for one of the 3 unlabeled $n = 6$ non-tight Halkiewicz Pisa graphs
(13 arcs, out-degrees `[2, 2, 2, 2, 2, 3]`, second-out-degrees `[2, 2, 2, 2, 2, 2]`). -/
def pisaNonTight6AdjBool (u v : Fin 6) : Bool :=
  let a := u.val
  let b := v.val
  (a == 0 && (b == 4 || b == 5)) ||
  (a == 1 && (b == 4 || b == 5)) ||
  (a == 2 && (b == 0 || b == 1)) ||
  (a == 3 && (b == 0 || b == 1)) ||
  (a == 4 && (b == 2 || b == 3)) ||
  (a == 5 && (b == 2 || b == 3 || b == 4))

/-- Concrete 13-arc non-tight Halkiewicz Pisa graph on `Fin 6`: strongly connected with
$\max_v \sigma(v) = 0$ ($\sigma = [0, 0, 0, 0, 0, -1]$), yet NOT Seymour-tight! -/
theorem PisaNonTight6_loopless (v : Fin 6) : ¬ (pisaNonTight6AdjBool v v = true) := by
  fin_cases v <;> decide

theorem PisaNonTight6_asymm {u v : Fin 6} (h1 : pisaNonTight6AdjBool u v = true)
    (h2 : pisaNonTight6AdjBool v u = true) : False := by
  revert h1 h2; fin_cases u <;> fin_cases v <;> decide

def PisaNonTight6 : OrientedGraph (Fin 6) where
  adj u v := pisaNonTight6AdjBool u v = true
  loopless := PisaNonTight6_loopless
  asymm := PisaNonTight6_asymm

instance pisaNonTight6DecidableRel : DecidableRel PisaNonTight6.adj :=
  fun u v => inferInstanceAs (Decidable (pisaNonTight6AdjBool u v = true))

theorem PisaNonTight6_arcCount : PisaNonTight6.arcCount = 13 := by decide

theorem PisaNonTight6_isStronglyConnected : PisaNonTight6.IsStronglyConnected := by
  intro u v
  -- Directed cycle 0 → 5 → 4 → 2 → 1 → 4 ... and 5 → 3 → 0 covers all 6 vertices via 0
  have h05 : PisaNonTight6.adj 0 5 := by decide
  have h54 : PisaNonTight6.adj 5 4 := by decide
  have h42 : PisaNonTight6.adj 4 2 := by decide
  have h21 : PisaNonTight6.adj 2 1 := by decide
  have h15 : PisaNonTight6.adj 1 5 := by decide
  have h53 : PisaNonTight6.adj 5 3 := by decide
  have h30 : PisaNonTight6.adj 3 0 := by decide
  -- Every vertex reaches 0 and 0 reaches every vertex
  have hto0 : ∀ x : Fin 6, Relation.ReflTransGen PisaNonTight6.adj x 0 := by
    intro x; fin_cases x
    · exact .refl
    · exact ((Relation.ReflTransGen.single h15).tail h53).tail h30
    · exact (((Relation.ReflTransGen.single h21).tail h15).tail h53).tail h30
    · exact Relation.ReflTransGen.single h30
    · exact ((((Relation.ReflTransGen.single h42).tail h21).tail h15).tail h53).tail h30
    · exact (Relation.ReflTransGen.single h53).tail h30
  have hfrom0 : ∀ y : Fin 6, Relation.ReflTransGen PisaNonTight6.adj 0 y := by
    intro y; fin_cases y
    · exact .refl
    · exact (((Relation.ReflTransGen.single h05).tail h54).tail h42).tail h21
    · exact ((Relation.ReflTransGen.single h05).tail h54).tail h42
    · exact (Relation.ReflTransGen.single h05).tail h53
    · exact (Relation.ReflTransGen.single h05).tail h54
    · exact Relation.ReflTransGen.single h05
  exact (hto0 u).trans (hfrom0 v)

theorem PisaNonTight6_isPisaGraph : PisaNonTight6.IsPisaGraph := by
  refine ⟨PisaNonTight6_isStronglyConnected, ?_, ⟨0, by decide⟩⟩
  intro v; fin_cases v <;> decide

theorem PisaNonTight6_not_seymourTight : ¬ PisaNonTight6.IsSeymourTight := by
  intro hST
  have h5 : PisaNonTight6.secondOutDeg 5 = PisaNonTight6.outDeg 5 := hST 5
  have hne : PisaNonTight6.secondOutDeg 5 ≠ PisaNonTight6.outDeg 5 := by decide
  exact hne h5

theorem D6_isStronglyConnected : D6.IsStronglyConnected := by
  intro u v
  have h01 : D6.adj 0 1 := by decide
  have h12 : D6.adj 1 2 := by decide
  have h23 : D6.adj 2 3 := by decide
  have h34 : D6.adj 3 4 := by decide
  have h45 : D6.adj 4 5 := by decide
  have h50 : D6.adj 5 0 := by decide
  have hto0 : ∀ x : Fin 6, Relation.ReflTransGen D6.adj x 0 := by
    intro x; fin_cases x
    · exact .refl
    · exact ((((Relation.ReflTransGen.single h12).tail h23).tail h34).tail h45).tail h50
    · exact (((Relation.ReflTransGen.single h23).tail h34).tail h45).tail h50
    · exact ((Relation.ReflTransGen.single h34).tail h45).tail h50
    · exact (Relation.ReflTransGen.single h45).tail h50
    · exact Relation.ReflTransGen.single h50
  have hfrom0 : ∀ y : Fin 6, Relation.ReflTransGen D6.adj 0 y := by
    intro y; fin_cases y
    · exact .refl
    · exact Relation.ReflTransGen.single h01
    · exact (Relation.ReflTransGen.single h01).tail h12
    · exact ((Relation.ReflTransGen.single h01).tail h12).tail h23
    · exact (((Relation.ReflTransGen.single h01).tail h12).tail h23).tail h34
    · exact ((((Relation.ReflTransGen.single h01).tail h12).tail h23).tail h34).tail h45
  exact (hto0 u).trans (hfrom0 v)

theorem D6_isPisaGraph : D6.IsPisaGraph :=
  ⟨D6_isStronglyConnected, fun v => (D6_isSeymourTight v).le, ⟨0, D6_isSeymourTight 0⟩⟩

/-- **Exact $n = 6$ Halkiewicz Pisa vs Strongly Connected Seymour-Tight Separation:**
At order $6$, there exists a strongly connected Seymour-tight graph (`D6`) AND a Halkiewicz
Pisa graph (`PisaNonTight6`) that is strictly NOT Seymour-tight. -/
theorem halkiewicz_pisa_ne_sc_seymourTight_at_six :
    (D6.IsPisaGraph ∧ D6.IsSeymourTight) ∧
    (PisaNonTight6.IsPisaGraph ∧ ¬ PisaNonTight6.IsSeymourTight) :=
  ⟨⟨D6_isPisaGraph, D6_isSeymourTight⟩,
   ⟨PisaNonTight6_isPisaGraph, PisaNonTight6_not_seymourTight⟩⟩

end Theorem31

end SeymourSNC
