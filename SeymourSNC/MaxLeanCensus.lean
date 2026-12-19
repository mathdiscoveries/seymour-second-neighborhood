/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SeymourSNC.Basic
public import SeymourSNC.StrongSeymourAndZeroSlack
public import SeymourSNC.FarkasEngine
public import SeymourSNC.FarkasDzitsoev
public import SeymourSNC.MaxLeanMultiplicity
public import SeymourSNC.MaxLeanOriented6Cert

import Mathlib.Tactic

/-!
# Max Lean Hardening (Part 4): Universal Structural Theorems of `prop:census`

Proves ALL FIVE universal mathematical statements of Proposition `prop:census` in pure-kernel
Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only). Items 2, 3 and 4, and the
two-Seymour-vertex clause bundled in item 5, are proved analytically. Item 1 is not: it rests on `thm_oriented6_classification`
(`MaxLeanOriented6Cert`), whose proof checks finite Farkas/LP-dual certificates in the kernel
across the oriented graphs on at most $6$ vertices, and on the Dzitsoev minimum-order (for
`emptyBlowup`/`ttBlowup` fibers) and deletion-rigidity theorems (`FarkasDzitsoev`, `FarkasDeletions`), which are likewise proved by
kernel-checked certificates over finite case lists. `prop_census_universal` inherits these
computational dependencies through item 1:

1. **`oriented_card_le_six_has_strong`:** Every nonempty oriented graph on at most $6$ vertices
   has a strong Seymour vertex (direct corollary of `thm_oriented6_classification` +
   `theorem25_k6_dzitsoev_uniqueness_and_min36` + `theorem25_dzitsoev_del1_rigidity`).
2. **`oriented_card_le_six_has_sullivan`:** Every nonempty oriented graph on at most $6$ vertices
   has a Sullivan vertex ($|N^{++}(v)| \ge |N^-(v)|$), proved via minimal-counterexample
   out-closed reduction and a $2$-regular degree-sum contradiction.
3. **`tournament_has_sullivan`:** Every nonempty finite tournament of arbitrary order (in
   particular $|V| \le 8$) has a king / Sullivan vertex ($N^{++}(v) = N^-(v)$, Landau 1953).
4. **`tournament_minOutDeg_le_three_has_strong` & `tournament_card_le_nine_has_strong`:**
   Every nonempty finite tournament with minimum out-degree $\le 3$ — hence every nonempty
   tournament on at most $8$ vertices (where the compared `prop_census_universal` clause
   stops) — has a strong Seymour vertex; `tournament_card_le_nine_has_strong` extends this
   to order $9$ by handling the regular order-$9$ (`min-out-degree = 4`) case separately
   via `regular_tournament_all_strong_of_le_four` (lines 669–705).
5. **`prop_census_universal`:** Bundles all five universal claims of Proposition `prop:census`
   (together with `two_seymour_vertices_card_le_six` from `MaxLeanMultiplicity`).
-/

@[expose] public section

namespace SeymourSNC

open Finset OrientedGraph

/-! ## Section 1: Every Nonempty Oriented Graph on `≤ 6` Vertices Has a Strong Seymour Vertex -/

section StrongLeSix

/-- The unit blowup `emptyBlowup Q (fun _ => 1)` is isomorphic to `Q`. -/
def emptyBlowupOneIso {V : Type*} (Q : OrientedGraph V) :
    (emptyBlowup Q (fun _ : V => 1)).Iso Q where
  toEquiv :=
    { toFun := fun p => p.1
      invFun := fun v => ⟨v, ⟨0, by decide⟩⟩
      left_inv := fun ⟨v, ⟨k, hk⟩⟩ => by
        have hk0 : k = 0 := by omega
        subst hk0; rfl
      right_inv := fun _ => rfl }
  map_adj' := fun _ _ => Iff.rfl

/-- Every nonempty finite oriented graph on at most $6$ vertices has a strong Seymour vertex. -/
theorem oriented_card_le_six_has_strong {V : Type*} [Fintype V] [DecidableEq V]
    (Q : OrientedGraph V) [DecidableRel Q.adj]
    (hne : Nonempty V) (hle : Fintype.card V ≤ 6) :
    ∃ v : V, Q.IsStrongSeymourVertex v := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hne
  by_contra hno
  let n : V → ℕ := fun _ => 1
  have hn : ∀ i : V, 1 ≤ n i := fun _ => le_rfl
  have hnoB : ¬ ∃ p, (emptyBlowup Q n).IsStrongSeymourVertex p := by
    rintro ⟨p, hp⟩
    exact hno ⟨p.1, ((emptyBlowupOneIso Q).isStrongSeymourVertex_iff p).mpr hp⟩
  have hiso := (thm_oriented6_classification Q h1 hle).1.mp ⟨n, hn, hnoB⟩
  rcases hiso with h15 | h14
  · exact h15.elim fun e => by
      have hnoD : ¬ ∃ p, (emptyBlowup DzitsoevQ (fun _ : Fin 6 => 1)).IsStrongSeymourVertex p := by
        rintro ⟨p, hp⟩
        have hstrongD : DzitsoevQ.IsStrongSeymourVertex p.1 :=
          ((emptyBlowupOneIso DzitsoevQ).isStrongSeymourVertex_iff p).mpr hp
        exact hno ⟨e.toEquiv.symm p.1,
          (e.isStrongSeymourVertex_iff (e.toEquiv.symm p.1)).mp (by simpa using hstrongD)⟩
      have hmin := (theorem25_k6_dzitsoev_uniqueness_and_min36 DzitsoevQ
        DzitsoevQ_isTournament (fun _ => 1) (fun _ => le_rfl) (Or.inl hnoD)).2
      simp at hmin
  · exact h14.elim fun e => by
      have hnoD : ¬ ∃ p, (emptyBlowup (delOneArc DzitsoevQ 0 5) (fun _ : Fin 6 => 1)).IsStrongSeymourVertex p := by
        rintro ⟨p, hp⟩
        have hstrongD : (delOneArc DzitsoevQ 0 5).IsStrongSeymourVertex p.1 :=
          ((emptyBlowupOneIso (delOneArc DzitsoevQ 0 5)).isStrongSeymourVertex_iff p).mpr hp
        exact hno ⟨e.toEquiv.symm p.1,
          (e.isStrongSeymourVertex_iff (e.toEquiv.symm p.1)).mp (by simpa using hstrongD)⟩
      have h05 : DzitsoevQ.adj 0 5 := by decide
      have hmin := (theorem25_dzitsoev_del1_rigidity 0 5 h05 (fun _ => 1) (fun _ => le_rfl)).2
        ⟨rfl, rfl⟩ (Or.inl hnoD)
      simp at hmin

end StrongLeSix

/-! ## Section 2: Every Nonempty Oriented Graph on `≤ 6` Vertices Has a Sullivan Vertex -/

section SullivanLeSix

/-- Induced oriented subgraph on `{x : V // x ∉ C}`. -/
private def inducedOutside {V : Type*} [DecidableEq V] (D : OrientedGraph V) (C : Finset V) :
    OrientedGraph {x : V // x ∉ C} where
  adj a b := D.adj a.1 b.1
  loopless a := D.loopless a.1
  asymm h := D.asymm h

private instance inducedOutsideDecidableRel {V : Type*} [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (C : Finset V) :
    DecidableRel (inducedOutside D C).adj :=
  fun a b => inferInstanceAs (Decidable (D.adj a.1 b.1))

/-- Every nonempty finite oriented graph on at most $6$ vertices has a Sullivan vertex
($|N^-(v)| \le |N^{++}(v)|$). Pure analytical proof by minimal counterexample. -/
theorem oriented_card_le_six_has_sullivan {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj]
    (hne : Nonempty V) (hle : Fintype.card V ≤ 6) :
    ∃ v : V, D.IsSullivanVertex v := by
  suffices h : ∀ (m : ℕ), m ≤ 6 → 1 ≤ m →
      ∀ {W : Type _} [Fintype W] [DecidableEq W] (G : OrientedGraph W) [DecidableRel G.adj],
        Fintype.card W = m → ∃ v : W, G.IsSullivanVertex v by
    exact h (Fintype.card V) hle (Fintype.card_pos_iff.mpr hne) D rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm6 hm1 W _ _ G _ hcardW
    by_contra hno
    push Not at hno
    have hlt : ∀ v : W, G.secondOutDeg v < G.inDeg v := fun v => by
      have hv := hno v
      unfold IsSullivanVertex at hv
      omega
    -- Step 1: G has no proper nonempty out-closed subset C
    have hnoOutClosed : ∀ C : Finset W, C.Nonempty → C.card < Fintype.card W →
        ∃ x ∈ C, ∃ y, y ∉ C ∧ G.adj x y := by
      intro C hCne hClt
      by_contra hcl
      push Not at hcl
      have hcl' : ∀ x ∈ C, ∀ y : W, G.adj x y → y ∈ C := by
        intro x hx y hxy
        by_contra hyC
        exact hcl x hx y hyC hxy
      let G' := inducedOutside G C
      have hcard' : Fintype.card {x : W // x ∉ C} = Fintype.card W - C.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      have hm'_lt : Fintype.card {x : W // x ∉ C} < m := by
        have hCpos : 0 < C.card := Finset.card_pos.mpr hCne
        omega
      have hm'_ge1 : 1 ≤ Fintype.card {x : W // x ∉ C} := by omega
      obtain ⟨v, hv⟩ := ih (Fintype.card {x : W // x ∉ C}) hm'_lt (by omega) hm'_ge1 G' rfl
      have hin_eq : G'.inDeg v = G.inDeg v.1 := by
        unfold inDeg
        apply Finset.card_bij (fun (a : {x : W // x ∉ C}) _ => a.1)
        · intro a ha
          exact G.mem_inNbr.mpr ((G'.mem_inNbr).mp ha)
        · intro a _ b _ hab; exact Subtype.ext hab
        · intro u hu
          have huv : G.adj u v.1 := G.mem_inNbr.mp hu
          have huC : u ∉ C := fun huin => v.2 (hcl' u huin v.1 huv)
          exact ⟨⟨u, huC⟩, G'.mem_inNbr.mpr huv, rfl⟩
      have hsec_le : G'.secondOutDeg v ≤ G.secondOutDeg v.1 := by
        unfold secondOutDeg
        apply Finset.card_le_card_of_injOn (fun (a : {x : W // x ∉ C}) => a.1)
        · intro a ha
          rcases G'.mem_secondOutNbr.mp ha with ⟨hne', hna, u, hvu, hua⟩
          exact G.mem_secondOutNbr.mpr ⟨fun h => hne' (Subtype.ext h), hna, u.1, hvu, hua⟩
        · intro a _ b _ hab; exact Subtype.ext hab
      have hcontra := hlt v.1
      unfold IsSullivanVertex at hv
      omega
    -- Step 2: Every vertex has 2 ≤ inDeg v
    have hin_ge2 : ∀ v : W, 2 ≤ G.inDeg v := by
      intro v
      have hin1 : 1 ≤ G.inDeg v := by have := hlt v; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < G.inDeg v by omega)
      have hwv : G.adj w v := G.mem_inNbr.mp hw
      let C : Finset W := insert v (G.outNbr v)
      have hCne : C.Nonempty := ⟨v, Finset.mem_insert_self v _⟩
      have hwNotC : w ∉ C := by
        simp only [C, Finset.mem_insert, G.mem_outNbr, not_or]
        exact ⟨fun h => G.loopless v (h ▸ hwv), fun h => G.asymm hwv h⟩
      have hClt : C.card < Fintype.card W := by
        have hss : C ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hwNotC (h ▸ Finset.mem_univ w))
        simpa [Finset.card_univ] using Finset.card_lt_card hss
      obtain ⟨x, hxC, y, hyNotC, hxy⟩ := hnoOutClosed C hCne hClt
      have hxv : x ≠ v := by
        intro hEq; subst hEq
        exact hyNotC (Finset.mem_insert_of_mem (G.mem_outNbr.mpr hxy))
      have hxv_adj : G.adj v x := by
        rcases Finset.mem_insert.mp hxC with rfl | hxout
        · exact absurd rfl hxv
        · exact G.mem_outNbr.mp hxout
      have hy_sec : y ∈ G.secondOutNbr v := by
        rw [G.mem_secondOutNbr]
        simp only [C, Finset.mem_insert, G.mem_outNbr, not_or] at hyNotC
        exact ⟨hyNotC.1, hyNotC.2, x, hxv_adj, hxy⟩
      have hsec1 : 1 ≤ G.secondOutDeg v := Finset.card_pos.mpr ⟨y, hy_sec⟩
      have := hlt v
      omega
    -- Step 3: Every vertex has outDeg v + 4 ≤ m
    have hout_le : ∀ v : W, G.outDeg v + 4 ≤ m := by
      intro v
      have hinter_lt : (G.inNbr v ∩ G.secondOutNbr v).card < (G.inNbr v).card :=
        lt_of_le_of_lt (Finset.card_le_card Finset.inter_subset_right) (hlt v)
      have hsdiff_pos : 0 < (G.inNbr v \ G.secondOutNbr v).card := by
        have hadd := Finset.card_sdiff_add_card_inter (G.inNbr v) (G.secondOutNbr v)
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hsdiff_pos
      have ⟨hzin, hznotsec⟩ := Finset.mem_sdiff.mp hz
      have hzv : G.adj z v := G.mem_inNbr.mp hzin
      have hzv_ne : z ≠ v := fun h => G.loopless v (h ▸ hzv)
      have hz_not_out : z ∉ G.outNbr v := fun h => G.asymm hzv (G.mem_outNbr.mp h)
      have hv_not_out : v ∉ G.outNbr v := G.not_mem_outNbr_self v
      let S : Finset W := insert z (insert v (G.outNbr v))
      have hScard : S.card = 2 + G.outDeg v := by
        have hzNot : z ∉ insert v (G.outNbr v) := by
          simp [hzv_ne, hz_not_out]
        rw [Finset.card_insert_of_notMem hzNot, Finset.card_insert_of_notMem hv_not_out]
        unfold outDeg; omega
      have hdisj : Disjoint (G.inNbr z) S := by
        rw [Finset.disjoint_left]
        intro u huz huS
        have huz_adj : G.adj u z := G.mem_inNbr.mp huz
        simp only [S, Finset.mem_insert, G.mem_outNbr] at huS
        rcases huS with h1 | h2 | hvu
        · exact G.loopless _ (h1 ▸ huz_adj)
        · exact G.asymm hzv (h2 ▸ huz_adj)
        · exact hznotsec (G.mem_secondOutNbr.mpr ⟨hzv_ne, fun h => G.asymm hzv h, u, hvu, huz_adj⟩)
      have hle_tot : (G.inNbr z ∪ S).card ≤ Fintype.card W := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj, hScard, hcardW] at hle_tot
      have hz2 := hin_ge2 z
      unfold inDeg at hz2
      omega
    -- Step 4: Degree sum forces m = 6 and G is 2-regular!
    have hsum_in_ge : 2 * m ≤ ∑ v : W, G.inDeg v := by
      calc 2 * m = ∑ _v : W, 2 := by rw [Finset.sum_const, Finset.card_univ, hcardW, smul_eq_mul, mul_comm]
        _ ≤ ∑ v : W, G.inDeg v := Finset.sum_le_sum (fun v _ => hin_ge2 v)
    have hsum_out_le : ∑ v : W, G.outDeg v ≤ (m - 4) * m := by
      calc ∑ v : W, G.outDeg v ≤ ∑ _v : W, (m - 4) :=
            Finset.sum_le_sum (fun v _ => by have := hout_le v; omega)
        _ = (m - 4) * m := by rw [Finset.sum_const, Finset.card_univ, hcardW, smul_eq_mul, mul_comm]
    have hsum_eq : ∑ v : W, G.outDeg v = ∑ v : W, G.inDeg v := G.sum_outDeg_eq_sum_inDeg
    have hm_eq6 : m = 6 := by
      have h4 : 4 ≤ m := by
        obtain ⟨v⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
        have := hout_le v; omega
      have hineq : 2 * m ≤ (m - 4) * m := by omega
      have hcases : m = 4 ∨ m = 5 ∨ m = 6 := by omega
      rcases hcases with rfl | rfl | rfl <;> omega
    have hout_eq2 : ∀ v : W, G.outDeg v = 2 := by
      have hsum_eq12 : ∑ v : W, G.outDeg v = 12 := by rw [hm_eq6] at hsum_in_ge hsum_out_le; omega
      have hle2 : ∀ v : W, G.outDeg v ≤ 2 := fun v => by have := hout_le v; omega
      intro v
      by_contra hne2
      have hv_lt : G.outDeg v ≤ 1 := by have := hle2 v; omega
      have hsum_lt : ∑ x : W, G.outDeg x < ∑ _x : W, 2 := by
        apply Finset.sum_lt_sum (fun x _ => hle2 x)
        exact ⟨v, Finset.mem_univ v, by omega⟩
      rw [Finset.sum_const, Finset.card_univ, hcardW, hm_eq6, smul_eq_mul] at hsum_lt
      omega
    have hin_eq2 : ∀ v : W, G.inDeg v = 2 := by
      have hsum_eq12 : ∑ v : W, G.inDeg v = 12 := by rw [hm_eq6] at hsum_in_ge hsum_out_le; omega
      intro v
      by_contra hne2
      have hv_gt : 3 ≤ G.inDeg v := by have := hin_ge2 v; omega
      have hsum_gt : ∑ _x : W, 2 < ∑ x : W, G.inDeg x := by
        apply Finset.sum_lt_sum (fun x _ => hin_ge2 x)
        exact ⟨v, Finset.mem_univ v, by omega⟩
      rw [Finset.sum_const, Finset.card_univ, hcardW, hm_eq6, smul_eq_mul] at hsum_gt
      omega
    -- Step 5: Pick any vertex v; its 2 out-neighbors {a, b} yield b with ¬ adj b a,
    -- so N+(b) ⊆ N++(v) gives secondOutDeg v ≥ 2 = inDeg v, contradiction!
    obtain ⟨v⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp (hout_eq2 v)
    obtain ⟨a, b, hEq', _, hnba⟩ : ∃ a b : W, G.outNbr v = {a, b} ∧ a ≠ b ∧ ¬ G.adj b a := by
      by_cases h : G.adj y x
      · exact ⟨y, x, by rw [hEq, Finset.pair_comm], hxy.symm, G.asymm h⟩
      · exact ⟨x, y, hEq, hxy, h⟩
    have hvb : G.adj v b := G.mem_outNbr.mp (hEq' ▸ by simp)
    have hsub : G.outNbr b ⊆ G.secondOutNbr v := by
      intro z hz
      have hbz : G.adj b z := G.mem_outNbr.mp hz
      rw [G.mem_secondOutNbr]
      refine ⟨fun h => G.asymm hvb (h ▸ hbz), ?_, b, hvb, hbz⟩
      intro hvz
      have hzmem : z ∈ G.outNbr v := G.mem_outNbr.mpr hvz
      rw [hEq'] at hzmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
      rcases hzmem with hza | hzb
      · exact hnba (hza ▸ hbz)
      · exact G.loopless _ (hzb ▸ hbz)
    have hge : 2 ≤ G.secondOutDeg v := by
      have hle' := Finset.card_le_card hsub
      have hb2 : (G.outNbr b).card = 2 := hout_eq2 b
      change 2 ≤ (G.secondOutNbr v).card
      omega
    have hv_in2 := hin_eq2 v
    have hv_lt := hlt v
    omega

end SullivanLeSix

/-! ## Section 3: Tournament King (Sullivan) Theorem & Strong Seymour for `δ^+ ≤ 3` / `|V| ≤ 9` -/

section TournamentUniversal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Landau's King Theorem (Sullivan for ALL Tournaments):**
Every nonempty finite tournament $T$ has a vertex $v$ with $N^{++}(v) = N^-(v)$ (hence
$|N^-(v)| \le |N^{++}(v)|$, a Sullivan vertex). -/
theorem tournament_has_sullivan (T : OrientedGraph V) [DecidableRel T.adj]
    (hne : Nonempty V) (hT : T.IsTournament) :
    ∃ v : V, T.secondOutNbr v = T.inNbr v ∧ T.IsSullivanVertex v := by
  obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ T.outDeg Finset.univ_nonempty
  have hsub_in : T.inNbr v ⊆ T.secondOutNbr v := by
    intro u hu
    have huv : T.adj u v := T.mem_inNbr.mp hu
    have hne' : u ≠ v := fun h => T.loopless v (h ▸ huv)
    have hna : ¬ T.adj v u := T.asymm huv
    by_contra hnot
    have hsub' : insert v (T.outNbr v) ⊆ T.outNbr u := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxout
      · exact T.mem_outNbr.mpr huv
      · have hvx : T.adj v x := T.mem_outNbr.mp hxout
        have hxu_ne : x ≠ u := fun h => T.asymm huv (h ▸ hvx)
        rcases hT x u hxu_ne with hxu | hux
        · exact absurd (T.mem_secondOutNbr.mpr ⟨hne', hna, x, hvx, hxu⟩) hnot
        · exact T.mem_outNbr.mpr hux
    have hcard := Finset.card_le_card hsub'
    rw [Finset.card_insert_of_notMem (T.not_mem_outNbr_self v)] at hcard
    have hle := hvmax u (Finset.mem_univ u)
    unfold outDeg at hle
    omega
  refine ⟨v, ?_, Finset.card_le_card hsub_in⟩
  apply Finset.Subset.antisymm _ hsub_in
  intro u hu
  rcases T.mem_secondOutNbr.mp hu with ⟨hne', hna, _⟩
  rcases hT v u hne'.symm with hvu | huv
  · exact absurd hvu hna
  · exact T.mem_inNbr.mpr huv

/-- In a tournament, every out-neighbor `x ∈ N^+(v)` splits its out-neighborhood disjointly into
`N^+(x) ∩ N^+(v)` and `N^+(x) ∩ N^-(v)`, and `N^+(x) ∩ N^-(v) ⊆ N^{++}(v)`. -/
private theorem tournament_outNbr_split (T : OrientedGraph V) [DecidableRel T.adj]
    (hT : T.IsTournament) {v x : V} (hx : x ∈ T.outNbr v) :
    (T.outNbr x ∩ T.outNbr v).card + (T.outNbr x ∩ T.inNbr v).card = T.outDeg x ∧
    T.outNbr x ∩ T.inNbr v ⊆ T.secondOutNbr v := by
  have hvx : T.adj v x := T.mem_outNbr.mp hx
  constructor
  · have hunion : (T.outNbr x ∩ T.outNbr v) ∪ (T.outNbr x ∩ T.inNbr v) = T.outNbr x := by
      ext z
      simp only [Finset.mem_union, Finset.mem_inter, T.mem_outNbr, T.mem_inNbr]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro hxz
        have hzv : z ≠ v := fun h => T.asymm hvx (h ▸ hxz)
        rcases hT v z hzv.symm with hvz | hzv'
        · exact Or.inl ⟨hxz, hvz⟩
        · exact Or.inr ⟨hxz, hzv'⟩
    have hdisj : Disjoint (T.outNbr x ∩ T.outNbr v) (T.outNbr x ∩ T.inNbr v) :=
      (T.disjoint_outNbr_inNbr v).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hdisj, hunion]; rfl
  · intro z hz
    have ⟨hxz, hzv⟩ := Finset.mem_inter.mp hz
    have hzv' : T.adj z v := T.mem_inNbr.mp hzv
    exact T.mem_secondOutNbr.mpr
      ⟨fun h => T.loopless v (h ▸ hzv'), T.asymm hzv', x, hvx, T.mem_outNbr.mp hxz⟩

/-- If every vertex in a tournament has out-degree at least $3$, $v$ has out-degree $3$, and
$T[N^+(v)]$ has a sink $c$ (so $T[N^+(v)]$ is a transitive triangle), then $v$ is a strong
Seymour vertex. -/
private theorem tournament_strong_of_minOutDeg_three_transitive
    (T : OrientedGraph V) [DecidableRel T.adj] (hT : T.IsTournament)
    (hmin3 : ∀ x : V, 3 ≤ T.outDeg x) {v c : V}
    (hv3 : T.outDeg v = 3) (hcA : c ∈ T.outNbr v)
    (hc0 : (T.outNbr c ∩ T.outNbr v).card = 0) :
    T.IsStrongSeymourVertex v := by
  have hAcard : (T.outNbr v).card = 3 := hv3
  have hAer : ((T.outNbr v).erase c).card = 2 := by rw [Finset.card_erase_of_mem hcA, hAcard]
  obtain ⟨x, y, hxy, hEq2⟩ := Finset.card_eq_two.mp hAer
  obtain ⟨a, b, hEq2', hab, hab_adj⟩ :
      ∃ a b : V, (T.outNbr v).erase c = {a, b} ∧ a ≠ b ∧ T.adj a b := by
    rcases hT x y hxy with h1 | h2
    · exact ⟨x, y, hEq2, hxy, h1⟩
    · exact ⟨y, x, by rw [hEq2, Finset.pair_comm], hxy.symm, h2⟩
  have hAeq : T.outNbr v = {c, a, b} := by
    rw [← Finset.insert_erase hcA, hEq2']
  have haA : a ∈ T.outNbr v := by rw [hAeq]; simp
  have hbA : b ∈ T.outNbr v := by rw [hAeq]; simp
  have hc_ge3 : 3 ≤ (T.outNbr c ∩ T.secondOutNbr v).card := by
    have ⟨hsp, hsub⟩ := tournament_outNbr_split T hT hcA
    have hle : (T.outNbr c ∩ T.inNbr v).card ≤ (T.outNbr c ∩ T.secondOutNbr v).card :=
      Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hsub)
    have h3 := hmin3 c; omega
  have hb_inA_le1 : (T.outNbr b ∩ T.outNbr v).card ≤ 1 := by
    have hsub : T.outNbr b ∩ T.outNbr v ⊆ {c} := by
      intro z hz
      have ⟨hbz, hzA⟩ := Finset.mem_inter.mp hz
      rw [hAeq] at hzA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzA ⊢
      rcases hzA with hzc | hza | hzb
      · exact hzc
      · subst hza; exact absurd (T.mem_outNbr.mp hbz) (T.asymm hab_adj)
      · subst hzb; exact absurd (T.mem_outNbr.mp hbz) (T.loopless _)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hb_ge2 : 2 ≤ (T.outNbr b ∩ T.secondOutNbr v).card := by
    have ⟨hsp, hsub⟩ := tournament_outNbr_split T hT hbA
    have hle : (T.outNbr b ∩ T.inNbr v).card ≤ (T.outNbr b ∩ T.secondOutNbr v).card :=
      Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hsub)
    have h3 := hmin3 b; omega
  have ha_inA_le2 : (T.outNbr a ∩ T.outNbr v).card ≤ 2 := by
    have hsub : T.outNbr a ∩ T.outNbr v ⊆ (T.outNbr v).erase a := by
      intro z hz
      have ⟨haz, hzA⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_erase.mpr ⟨fun hza => by subst hza; exact T.loopless _ (T.mem_outNbr.mp haz), hzA⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem haA, hAcard] at hle; exact hle
  have ha_ge1 : 1 ≤ (T.outNbr a ∩ T.secondOutNbr v).card := by
    have ⟨hsp, hsub⟩ := tournament_outNbr_split T hT haA
    have hle : (T.outNbr a ∩ T.inNbr v).card ≤ (T.outNbr a ∩ T.secondOutNbr v).card :=
      Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hsub)
    have h3 := hmin3 a; omega
  rw [T.isStrongSeymourVertex_iff_hall v]
  intro S hS
  have hScard_le3 : S.card ≤ 3 := (Finset.card_le_card hS).trans_eq hAcard
  by_cases hcS : c ∈ S
  · have hsub : T.outNbr c ∩ T.secondOutNbr v ⊆ S.biUnion (fun u => T.outNbr u ∩ T.secondOutNbr v) :=
      Finset.subset_biUnion_of_mem (fun u => T.outNbr u ∩ T.secondOutNbr v) hcS
    have := Finset.card_le_card hsub; omega
  · have hSsub2 : S ⊆ {a, b} := by
      intro z hz
      have hzA := hS hz
      rw [hAeq] at hzA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzA ⊢
      rcases hzA with hzc | hza | hzb
      · exact absurd (hzc ▸ hz) hcS
      · exact Or.inl hza
      · exact Or.inr hzb
    have hScard_le2 : S.card ≤ 2 := (Finset.card_le_card hSsub2).trans (by simp [Finset.card_pair hab])
    by_cases hbS : b ∈ S
    · have hsub : T.outNbr b ∩ T.secondOutNbr v ⊆ S.biUnion (fun u => T.outNbr u ∩ T.secondOutNbr v) :=
        Finset.subset_biUnion_of_mem (fun u => T.outNbr u ∩ T.secondOutNbr v) hbS
      have := Finset.card_le_card hsub; omega
    · have hSsub1 : S ⊆ {a} := by
        intro z hz
        rcases Finset.mem_insert.mp (hSsub2 hz) with hza | hzb
        · exact Finset.mem_singleton.mpr hza
        · exact absurd (Finset.mem_singleton.mp hzb ▸ hz) hbS
      have hScard_le1 : S.card ≤ 1 := (Finset.card_le_card hSsub1).trans (by simp)
      by_cases haS : a ∈ S
      · have hsub : T.outNbr a ∩ T.secondOutNbr v ⊆ S.biUnion (fun u => T.outNbr u ∩ T.secondOutNbr v) :=
          Finset.subset_biUnion_of_mem (fun u => T.outNbr u ∩ T.secondOutNbr v) haS
        have := Finset.card_le_card hsub; omega
      · have hSemp : S = ∅ := by
          ext z; simp only [Finset.notMem_empty, iff_false]
          intro hz; exact haS (Finset.mem_singleton.mp (hSsub1 hz) ▸ hz)
        simp [hSemp]

/-- Every nonempty finite tournament with minimum out-degree at most $3$ has a strong Seymour
vertex. -/
theorem tournament_minOutDeg_le_three_has_strong (T : OrientedGraph V) [DecidableRel T.adj]
    (hne : Nonempty V) (hT : T.IsTournament) (hmin : ∃ v : V, T.outDeg v ≤ 3) :
    ∃ v : V, T.IsStrongSeymourVertex v := by
  obtain ⟨v, _, hvmin⟩ := Finset.exists_min_image Finset.univ T.outDeg Finset.univ_nonempty
  have hle3 : T.outDeg v ≤ 3 := by
    rcases hmin with ⟨u, hu⟩
    exact (hvmin u (Finset.mem_univ u)).trans hu
  have hminAll : ∀ x : V, T.outDeg v ≤ T.outDeg x := fun x => hvmin x (Finset.mem_univ x)
  have hcases : T.outDeg v = 0 ∨ T.outDeg v = 1 ∨ T.outDeg v = 2 ∨ T.outDeg v = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact ⟨v, T.isStrongSeymourVertex_of_outDeg_zero h0⟩
  · refine ⟨v, ?_⟩
    rw [T.isStrongSeymourVertex_iff_hall v]
    intro S hS
    by_cases hSne : S.Nonempty
    · obtain ⟨a, haS⟩ := hSne
      have haA : a ∈ T.outNbr v := hS haS
      have hAeq : T.outNbr v = {a} := by
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        have hau : a = u := Finset.mem_singleton.mp (hu ▸ haA)
        rwa [hau]
      have ⟨hsp, hsub⟩ := tournament_outNbr_split T hT haA
      have ha_inA0 : (T.outNbr a ∩ T.outNbr v).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro z hz
        have ⟨haz, hzA⟩ := Finset.mem_inter.mp hz
        rw [hAeq, Finset.mem_singleton] at hzA
        subst hzA; exact T.loopless _ (T.mem_outNbr.mp haz)
      have ha_ge1 : 1 ≤ (T.outNbr a ∩ T.secondOutNbr v).card := by
        have hle := Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hsub)
        have ha1 := hminAll a; omega
      have hScard : S.card ≤ 1 := (Finset.card_le_card hS).trans_eq h1
      have hsubU := Finset.subset_biUnion_of_mem (fun u => T.outNbr u ∩ T.secondOutNbr v) haS
      have := Finset.card_le_card hsubU; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp
  · refine ⟨v, ?_⟩
    obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp h2
    obtain ⟨a, b, hAeq, hab, hab_adj⟩ : ∃ a b : V, T.outNbr v = {a, b} ∧ a ≠ b ∧ T.adj a b := by
      rcases hT x y hxy with h | h
      · exact ⟨x, y, hEq, hxy, h⟩
      · exact ⟨y, x, by rw [hEq, Finset.pair_comm], hxy.symm, h⟩
    have haA : a ∈ T.outNbr v := by rw [hAeq]; simp
    have hbA : b ∈ T.outNbr v := by rw [hAeq]; simp
    have hb_inA0 : (T.outNbr b ∩ T.outNbr v).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have ⟨hbz, hzA⟩ := Finset.mem_inter.mp hz
      rw [hAeq] at hzA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
      rcases hzA with hza | hzb
      · subst hza; exact T.asymm hab_adj (T.mem_outNbr.mp hbz)
      · subst hzb; exact T.loopless _ (T.mem_outNbr.mp hbz)
    have hb_ge2 : 2 ≤ (T.outNbr b ∩ T.secondOutNbr v).card := by
      have ⟨hsp, hsub⟩ := tournament_outNbr_split T hT hbA
      have hle := Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hsub)
      have hb2 := hminAll b; omega
    have ha_inA_le1 : (T.outNbr a ∩ T.outNbr v).card ≤ 1 := by
      have hsub : T.outNbr a ∩ T.outNbr v ⊆ {b} := by
        intro z hz
        have ⟨haz, hzA⟩ := Finset.mem_inter.mp hz
        rw [hAeq] at hzA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzA ⊢
        rcases hzA with hza | hzb
        · subst hza; exact absurd (T.mem_outNbr.mp haz) (T.loopless _)
        · exact hzb
      exact (Finset.card_le_card hsub).trans (by simp)
    have ha_ge1 : 1 ≤ (T.outNbr a ∩ T.secondOutNbr v).card := by
      have ⟨hsp, hsub⟩ := tournament_outNbr_split T hT haA
      have hle := Finset.card_le_card (Finset.subset_inter Finset.inter_subset_left hsub)
      have ha2 := hminAll a; omega
    rw [T.isStrongSeymourVertex_iff_hall v]
    intro S hS
    have hScard_le2 : S.card ≤ 2 := (Finset.card_le_card hS).trans_eq h2
    by_cases hbS : b ∈ S
    · have := Finset.card_le_card
        (Finset.subset_biUnion_of_mem (fun u => T.outNbr u ∩ T.secondOutNbr v) hbS)
      omega
    · have hSsub1 : S ⊆ {a} := by
        intro z hz
        have hzA := hS hz; rw [hAeq] at hzA
        rcases Finset.mem_insert.mp hzA with hza | hzb
        · exact Finset.mem_singleton.mpr hza
        · exact absurd (Finset.mem_singleton.mp hzb ▸ hz) hbS
      have hScard_le1 : S.card ≤ 1 := (Finset.card_le_card hSsub1).trans (by simp)
      by_cases haS : a ∈ S
      · have := Finset.card_le_card
          (Finset.subset_biUnion_of_mem (fun u => T.outNbr u ∩ T.secondOutNbr v) haS)
        omega
      · have hSemp : S = ∅ := by
          ext z; simp only [Finset.notMem_empty, iff_false]
          intro hz; exact haS (Finset.mem_singleton.mp (hSsub1 hz) ▸ hz)
        simp [hSemp]
  · -- Case δ^+ = 3
    have hmin3 : ∀ x : V, 3 ≤ T.outDeg x := fun x => h3 ▸ hminAll x
    by_cases htrans : ∃ c ∈ T.outNbr v, (T.outNbr c ∩ T.outNbr v).card = 0
    · rcases htrans with ⟨c, hcA, hc0⟩
      exact ⟨v, tournament_strong_of_minOutDeg_three_transitive T hT hmin3 h3 hcA hc0⟩
    · push Not at htrans
      have hge1_A : ∀ x ∈ T.outNbr v, 1 ≤ (T.outNbr x ∩ T.outNbr v).card := fun x hx =>
        Nat.pos_of_ne_zero (htrans x hx)
      have hAcard : (T.outNbr v).card = 3 := h3
      have hsumA : ∑ x ∈ T.outNbr v, (T.outNbr x ∩ T.outNbr v).card = 3 := by
        have h2 := T.two_mul_sum_outDeg_in_subset_eq_of_isTournament hT (T.outNbr v)
        rw [hAcard] at h2; omega
      have heq1_A : ∀ x ∈ T.outNbr v, (T.outNbr x ∩ T.outNbr v).card = 1 := by
        intro x hx
        by_contra hne1
        have hx2 : 2 ≤ (T.outNbr x ∩ T.outNbr v).card := by have := hge1_A x hx; omega
        have hlt : ∑ _y ∈ T.outNbr v, 1 < ∑ y ∈ T.outNbr v, (T.outNbr y ∩ T.outNbr v).card :=
          Finset.sum_lt_sum hge1_A ⟨x, hx, by omega⟩
        rw [Finset.sum_const, smul_eq_mul, mul_one, hAcard] at hlt
        omega
      have hx_inB_ge2 : ∀ x ∈ T.outNbr v, 2 ≤ (T.outNbr x ∩ T.inNbr v).card := by
        intro x hx
        have ⟨hsp, _⟩ := tournament_outNbr_split T hT hx
        have h1 := heq1_A x hx
        have h3x := hmin3 x
        omega
      let W : Finset V := (T.outNbr v).biUnion (fun x => T.outNbr x ∩ T.inNbr v)
      by_cases hW3 : 3 ≤ W.card
      · refine ⟨v, ?_⟩
        rw [T.isStrongSeymourVertex_iff_hall v]
        intro S hS
        have hScard_le3 : S.card ≤ 3 := (Finset.card_le_card hS).trans_eq hAcard
        by_cases hS3 : S.card = 3
        · have hSeqA : S = T.outNbr v := Finset.eq_of_subset_of_card_le hS (by omega)
          rw [hSeqA]
          have hWsub : W ⊆ (T.outNbr v).biUnion (fun u => T.outNbr u ∩ T.secondOutNbr v) := by
            intro z hz
            rcases Finset.mem_biUnion.mp hz with ⟨x, hxA, hzx⟩
            exact Finset.mem_biUnion.mpr ⟨x, hxA, Finset.mem_inter.mpr
              ⟨(Finset.mem_inter.mp hzx).1, (tournament_outNbr_split T hT hxA).2 hzx⟩⟩
          have := Finset.card_le_card hWsub; omega
        · by_cases hSne : S.Nonempty
          · obtain ⟨x, hxS⟩ := hSne
            have hxA := hS hxS
            have hsub : T.outNbr x ∩ T.inNbr v ⊆ S.biUnion (fun u => T.outNbr u ∩ T.secondOutNbr v) := by
              intro z hz
              exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_inter.mpr
                ⟨(Finset.mem_inter.mp hz).1, (tournament_outNbr_split T hT hxA).2 hz⟩⟩
            have := Finset.card_le_card hsub
            have := hx_inB_ge2 x hxA
            omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp
      · obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < (T.outNbr v).card)
        have hWcard2 : W.card = 2 := by
          have hsub : T.outNbr a ∩ T.inNbr v ⊆ W :=
            Finset.subset_biUnion_of_mem (fun x => T.outNbr x ∩ T.inNbr v) haA
          have := Finset.card_le_card hsub
          have := hx_inB_ge2 a haA
          omega
        have hEqW : ∀ x ∈ T.outNbr v, T.outNbr x ∩ T.inNbr v = W := by
          intro x hx
          exact Finset.eq_of_subset_of_card_le
            (Finset.subset_biUnion_of_mem (fun u => T.outNbr u ∩ T.inNbr v) hx)
            (by rw [hWcard2]; exact hx_inB_ge2 x hx)
        obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp (heq1_A a haA)
        have hbMem : b ∈ T.outNbr a ∩ T.outNbr v := hbEq ▸ Finset.mem_singleton_self b
        have ⟨_, hbA⟩ := Finset.mem_inter.mp hbMem
        have ha_out : T.outNbr a = insert b W := by
          have hunion : (T.outNbr a ∩ T.outNbr v) ∪ (T.outNbr a ∩ T.inNbr v) = T.outNbr a := by
            ext z
            simp only [Finset.mem_union, Finset.mem_inter, T.mem_outNbr, T.mem_inNbr]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro haz
              have hzv : z ≠ v := fun h => T.asymm (T.mem_outNbr.mp haA) (h ▸ haz)
              rcases hT v z hzv.symm with hvz | hzv'
              · exact Or.inl ⟨haz, hvz⟩
              · exact Or.inr ⟨haz, hzv'⟩
          rw [← hunion, hbEq, hEqW a haA]
          ext z; simp
        have hbNotW : b ∉ W := by
          intro hbW
          have hbin : b ∈ T.inNbr v := (Finset.mem_inter.mp (hEqW a haA ▸ hbW)).2
          exact Finset.disjoint_left.mp (T.disjoint_outNbr_inNbr v) hbA hbin
        have ha3 : T.outDeg a = 3 := by
          unfold outDeg; rw [ha_out, Finset.card_insert_of_notMem hbNotW, hWcard2]
        obtain ⟨w₁, w₂, hwne, hWeq⟩ := Finset.card_eq_two.mp hWcard2
        obtain ⟨u, c, hWeq', _, huc⟩ : ∃ u c : V, W = {u, c} ∧ u ≠ c ∧ T.adj u c := by
          rcases hT w₁ w₂ hwne with h | h
          · exact ⟨w₁, w₂, hWeq, hwne, h⟩
          · exact ⟨w₂, w₁, by rw [hWeq, Finset.pair_comm], hwne.symm, h⟩
        have hcW : c ∈ W := by rw [hWeq']; simp
        have hbc : T.adj b c := T.mem_outNbr.mp (Finset.mem_inter.mp (hEqW b hbA ▸ hcW)).1
        have hc_in_outA : c ∈ T.outNbr a := by rw [ha_out]; exact Finset.mem_insert_of_mem hcW
        have hc0 : (T.outNbr c ∩ T.outNbr a).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro z hz
          have ⟨hcz, hza⟩ := Finset.mem_inter.mp hz
          rw [ha_out, hWeq'] at hza
          simp only [Finset.mem_insert, Finset.mem_singleton] at hza
          rcases hza with hzb | hzu | hzc
          · subst hzb; exact T.asymm hbc (T.mem_outNbr.mp hcz)
          · subst hzu; exact T.asymm huc (T.mem_outNbr.mp hcz)
          · subst hzc; exact T.loopless _ (T.mem_outNbr.mp hcz)
        exact ⟨a, tournament_strong_of_minOutDeg_three_transitive T hT hmin3 ha3 hc_in_outA hc0⟩

/-- Every nonempty finite tournament on at most $9$ vertices (hence at most $8$ vertices) has a
strong Seymour vertex. -/
theorem tournament_card_le_nine_has_strong (T : OrientedGraph V) [DecidableRel T.adj]
    (hne : Nonempty V) (hT : T.IsTournament) (hle : Fintype.card V ≤ 9) :
    ∃ v : V, T.IsStrongSeymourVertex v := by
  by_cases h3 : ∃ v : V, T.outDeg v ≤ 3
  · exact tournament_minOutDeg_le_three_has_strong T hne hT h3
  · push Not at h3
    have hge4 : ∀ v : V, 4 ≤ T.outDeg v := fun v => by have := h3 v; omega
    have hsum := T.two_mul_sum_outDeg_in_subset_eq_of_isTournament hT Finset.univ
    have hsum_eq : ∑ v ∈ (Finset.univ : Finset V), (T.outNbr v ∩ Finset.univ).card =
        ∑ v : V, T.outDeg v := by
      apply Finset.sum_congr rfl; intro v _; simp [outDeg]
    rw [hsum_eq, Finset.card_univ] at hsum
    have hsum_ge : 4 * Fintype.card V ≤ ∑ v : V, T.outDeg v := by
      calc 4 * Fintype.card V = ∑ _v : V, 4 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ v : V, T.outDeg v := Finset.sum_le_sum (fun v _ => hge4 v)
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hne
    have hcard9 : Fintype.card V = 9 := by
      set n := Fintype.card V
      have h8 : 8 * n ≤ n * (n - 1) := by omega
      have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h <;> rw [h] at h8 ⊢ <;> omega
    have hout4 : ∀ v : V, T.outDeg v = 4 := by
      have hsum36 : ∑ v : V, T.outDeg v = 36 := by rw [hcard9] at hsum; omega
      intro v
      by_contra hne4
      have hv5 : 5 ≤ T.outDeg v := by have := hge4 v; omega
      have hlt : ∑ _x : V, 4 < ∑ x : V, T.outDeg x :=
        Finset.sum_lt_sum (fun x _ => hge4 x) ⟨v, Finset.mem_univ v, by omega⟩
      rw [Finset.sum_const, Finset.card_univ, hcard9, smul_eq_mul] at hlt
      omega
    have hreg4 : T.IsRegular 4 := by
      intro v
      have h1 := T.card_eq_one_add_outDeg_add_inDeg_of_isTournament hT v
      have ho := hout4 v
      exact ⟨ho, by omega⟩
    obtain ⟨v⟩ := hne
    exact ⟨v, regular_tournament_all_strong_of_le_four T (k := 4) (by decide) (by decide) hT hreg4 v⟩

/-- Corollary for Proposition `prop:census`: every nonempty finite tournament on at most $8$
vertices has a strong Seymour vertex. -/
theorem tournament_card_le_eight_has_strong (T : OrientedGraph V) [DecidableRel T.adj]
    (hne : Nonempty V) (hT : T.IsTournament) (hle : Fintype.card V ≤ 8) :
    ∃ v : V, T.IsStrongSeymourVertex v :=
  tournament_card_le_nine_has_strong T hne hT (by omega)

end TournamentUniversal

/-! ## Section 4: Bundled Universal Statements of Proposition `prop:census` -/

/-- **Proposition `prop:census` (All 5 Universal Mathematical Theorems):**
1. Every nonempty oriented graph on at most $6$ vertices has a strong Seymour vertex.
2. Every nonempty oriented graph on at most $6$ vertices has a Sullivan vertex
   ($|N^-(v)| \le |N^{++}(v)|$).
3. Every nonempty sink-free oriented graph on at most $6$ vertices has at least two distinct
   Seymour vertices.
4. Every nonempty tournament on at most $8$ vertices has a strong Seymour vertex.
5. Every nonempty tournament on at most $8$ vertices has a Sullivan vertex
   ($|N^-(v)| \le |N^{++}(v)|$). -/
theorem prop_census_universal :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj],
      Nonempty V → Fintype.card V ≤ 6 →
      (∃ v : V, D.IsStrongSeymourVertex v) ∧
      (∃ v : V, D.IsSullivanVertex v) ∧
      ((∀ v : V, 0 < D.outDeg v) → ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ D.IsSeymourVertex v₁ ∧ D.IsSeymourVertex v₂)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (T : OrientedGraph V) [DecidableRel T.adj],
      Nonempty V → T.IsTournament → Fintype.card V ≤ 8 →
      (∃ v : V, T.IsStrongSeymourVertex v) ∧
      (∃ v : V, T.IsSullivanVertex v)) := by
  refine ⟨fun D _ hne h6 => ⟨oriented_card_le_six_has_strong D hne h6,
      oriented_card_le_six_has_sullivan D hne h6,
      fun hsink => two_seymour_vertices_card_le_six D hne h6 hsink⟩,
    fun T _ hne hT h8 => ⟨tournament_card_le_eight_has_strong T hne hT h8,
      let ⟨v, _, hv⟩ := tournament_has_sullivan T hne hT; ⟨v, hv⟩⟩⟩

end SeymourSNC
