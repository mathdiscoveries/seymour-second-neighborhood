/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SeymourSNC.Basic
public import SeymourSNC.FarkasEngine
public import SeymourSNC.FarkasDzitsoev

import Mathlib.Tactic
import SeymourSNC.MaxLeanMultiplicity

/-!
# Max Lean Hardening (Part 3a): Complete $k \le 6$ Oriented-Graph Blowup Classification Engine

Foundational mathematical reductions and pure-kernel certificate verification engine for
Theorem `thm:oriented6` of `papers/seymour-second-neighborhood/draft1`:

1. **Out-Closed Subgraph Reduction (`hasBlowupHallViolation_induced_of_outClosed`):**
   If an oriented graph $Q$ has a nonempty proper out-closed subset $C \subsetneq V(Q)$, every
   vertex $x \in C$ with a blowup Hall violation in $Q$ inherits a blowup Hall violation in the
   induced oriented graph $Q[C]$ on $|C| < |V(Q)|$ vertices. Inductively, classifying all
   oriented graphs of order $k$ reduces to graphs with no nonempty proper out-closed subset.
2. **Exact Small Orders $k \in \{1, 2, 3\}$ (`oriented_k1_imposs`, `oriented_k2_imposs`,
   `oriented_k3_imposs`):**
   Direct algebraic proofs that no oriented graph on $1, 2$, or $3$ vertices admits a positive
   weight vector with Hall violations at every vertex.
3. **Antitone Weight Normalization & Difference Coordinates (`exists_perm_antitone`,
   `sum_weight_sub_eq_sum_dCoord`):**
   Permuting `Fin k` so that $n_0 \ge n_1 \ge \dots \ge n_{k-1} \ge 1$ and writing
   $d_j = n_j - n_{j+1} \ge 0$ ($j < k - 1$), $d_{k-1} = n_{k-1} \ge 1$, expresses every Hall
   violation linearly in the nonnegative cone $d \ge 0$.
4. **Coordinatewise-Max Single-Dual Pure-Kernel Checker (`checkCert6`, `checkCert6_sound`):**
   Verifies compact 1-byte-per-op branch-and-bound certificates over partial oriented graphs
   `(lo, hi)` using 6-`Bool` bitsets (`Bits6`), `+8`-shifted `Nat` optimistic rows (`NRow6`),
   and GMP-packed 56-bit byte streams (`NStream`), proving soundness unconditionally in
   pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms only).
-/

@[expose] public section

namespace SeymourSNC

open Finset OrientedGraph

/-! ## Section 1: Graph Transport and Out-Closed Subgraph Reduction -/

section Reductions

variable {V W : Type*}

/-- Transport an oriented graph along a bijection `e : V ≃ W`. -/
def pullbackGraph (e : V ≃ W) (Q : OrientedGraph V) : OrientedGraph W where
  adj a b := Q.adj (e.symm a) (e.symm b)
  loopless a := Q.loopless (e.symm a)
  asymm h := Q.asymm h

instance pullbackGraphDecidableRel (e : V ≃ W) (Q : OrientedGraph V) [DecidableRel Q.adj] :
    DecidableRel (pullbackGraph e Q).adj :=
  fun a b => inferInstanceAs (Decidable (Q.adj (e.symm a) (e.symm b)))

/-- Canonical isomorphism `Q ≃ pullbackGraph e Q`. -/
def pullbackGraphIso (e : V ≃ W) (Q : OrientedGraph V) : Q.Iso (pullbackGraph e Q) where
  toEquiv := e
  map_adj' u v := by simp [pullbackGraph]

/-- Induced oriented subgraph on a subset `C : Finset V`. -/
def inducedSubgraph (Q : OrientedGraph V) (C : Finset V) : OrientedGraph {x // x ∈ C} where
  adj a b := Q.adj a.1 b.1
  loopless a := Q.loopless a.1
  asymm h := Q.asymm h

instance inducedSubgraphDecidableRel (Q : OrientedGraph V) [DecidableRel Q.adj] (C : Finset V) :
    DecidableRel (inducedSubgraph Q C).adj :=
  fun a b => inferInstanceAs (Decidable (Q.adj a.1 b.1))

/-- A vertex subset `C` is out-closed if no arc leaves `C`. -/
def IsOutClosed (Q : OrientedGraph V) (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ w, Q.adj u w → w ∈ C

/-- `Q` has no nonempty proper out-closed subset (equivalently, `Q` is strongly connected when
`|V| ≥ 1`, or has no proper terminal cut). -/
def HasNoProperOutClosed [Fintype V] (Q : OrientedGraph V) : Prop :=
  ∀ C : Finset V, C.Nonempty → C.card < Fintype.card V → ¬ IsOutClosed Q C

/-- Out-closedness is preserved under graph isomorphism. -/
theorem hasNoProperOutClosed_of_iso [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {Q₁ : OrientedGraph V} {Q₂ : OrientedGraph W} (e : Q₁.Iso Q₂)
    (h : HasNoProperOutClosed Q₁) : HasNoProperOutClosed Q₂ := by
  intro C hCne hClt hCcl
  let C₁ : Finset V := C.map e.toEquiv.symm.toEmbedding
  have hC₁ne : C₁.Nonempty := hCne.map
  have hC₁lt : C₁.card < Fintype.card V := by
    rw [Finset.card_map, Fintype.card_congr e.toEquiv]
    exact hClt
  apply h C₁ hC₁ne hC₁lt
  intro u hu w hadj
  rcases Finset.mem_map.mp hu with ⟨u', hu'C, huEq⟩
  dsimp only [Equiv.toEmbedding_apply] at huEq
  have hu'eq : e.toEquiv u = u' := by rw [← huEq, e.toEquiv.apply_symm_apply]
  have hadj2 : Q₂.adj u' (e.toEquiv w) := by
    rw [← hu'eq]
    exact (e.map_adj u w).mpr hadj
  have hwC : e.toEquiv w ∈ C := hCcl u' hu'C (e.toEquiv w) hadj2
  exact Finset.mem_map.mpr ⟨e.toEquiv w, hwC, by simp⟩

/-- A blowup Hall violation at `x ∈ C` restricts to the induced subgraph on any out-closed `C`. -/
theorem hasBlowupHallViolation_induced_of_outClosed [Fintype V] [DecidableEq V]
    (Q : OrientedGraph V) [DecidableRel Q.adj] (C : Finset V) (hC : IsOutClosed Q C)
    (n : V → ℕ) (x : {a // a ∈ C}) (hv : HasBlowupHallViolation Q n x.1) :
    HasBlowupHallViolation (inducedSubgraph Q C) (fun a => n a.1) x := by
  rcases hv with ⟨S, hSsub, hSne, hlt⟩
  have hSC : ∀ u ∈ S, u ∈ C := fun u hu => hC x.1 x.2 u (Q.mem_outNbr.mp (hSsub hu))
  let S' : Finset {a // a ∈ C} := Finset.univ.filter (fun a => a.1 ∈ S)
  have hS'_img : S'.image Subtype.val = S := by
    ext u
    simp only [S', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hu; exact ⟨⟨u, hSC u hu⟩, hu, rfl⟩
  have hS'_sub : S' ⊆ (inducedSubgraph Q C).outNbr x := by
    intro a ha
    rw [mem_outNbr]
    exact Q.mem_outNbr.mp (hSsub (Finset.mem_filter.mp ha).2)
  have hS'_ne : S'.Nonempty := by
    rcases hSne with ⟨u, hu⟩
    exact ⟨⟨u, hSC u hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  let T := S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr x.1)
  let T' := S'.biUnion (fun a => (inducedSubgraph Q C).outNbr a ∩ (inducedSubgraph Q C).secondOutNbr x)
  have hT'_img : T'.image Subtype.val ⊆ T := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
    rcases Finset.mem_biUnion.mp hb with ⟨a, haS', hab⟩
    rcases Finset.mem_inter.mp hab with ⟨hab1, hab2⟩
    have haS : a.1 ∈ S := (Finset.mem_filter.mp haS').2
    rw [mem_outNbr] at hab1
    rw [mem_secondOutNbr] at hab2
    rcases hab2 with ⟨hne, hna, ⟨z, hz1, hz2⟩⟩
    refine Finset.mem_biUnion.mpr ⟨a.1, haS, Finset.mem_inter.mpr ⟨Q.mem_outNbr.mpr hab1, ?_⟩⟩
    rw [mem_secondOutNbr]
    exact ⟨fun h => hne (Subtype.ext h), hna, z.1, hz1, hz2⟩
  have hsumS' : ∑ a ∈ S', n a.1 = ∑ u ∈ S, n u := by
    rw [← hS'_img, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
  have hsumT' : ∑ b ∈ T', n b.1 ≤ ∑ w ∈ T, n w := by
    calc ∑ b ∈ T', n b.1 = ∑ w ∈ T'.image Subtype.val, n w := by
          rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      _ ≤ ∑ w ∈ T, n w := Finset.sum_le_sum_of_subset hT'_img
  refine ⟨S', hS'_sub, hS'_ne, ?_⟩
  exact lt_of_le_of_lt hsumT' (by rw [hsumS']; exact hlt)

/-- If `Q` on `Fin k` has a nonempty proper out-closed subset `C` and every vertex has a blowup
Hall violation, then some oriented graph on `Fin m` with `1 ≤ m < k` also has a positive weight
vector with blowup Hall violations at every vertex. -/
theorem exists_smaller_of_proper_outClosed {k : ℕ} (Q : OrientedGraph (Fin k)) [DecidableRel Q.adj]
    (C : Finset (Fin k)) (hCne : C.Nonempty) (hClt : C.card < k) (hCcl : IsOutClosed Q C)
    (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) (hV : ∀ i, HasBlowupHallViolation Q n i) :
    ∃ (m : ℕ), 1 ≤ m ∧ m < k ∧
      ∃ (Q' : OrientedGraph (Fin m)) (_ : DecidableRel Q'.adj) (n' : Fin m → ℕ),
        (∀ j, 1 ≤ n' j) ∧ (∀ j, HasBlowupHallViolation Q' n' j) := by
  have hm1 : 1 ≤ C.card := Finset.one_le_card.mpr hCne
  let e : {a : Fin k // a ∈ C} ≃ Fin C.card := Fintype.equivFinOfCardEq (Fintype.card_coe C)
  let Q0 := inducedSubgraph Q C
  let Q' := pullbackGraph e Q0
  let n' : Fin C.card → ℕ := fun j => n (e.symm j).1
  refine ⟨C.card, hm1, hClt, Q', inferInstance, n', ?_, ?_⟩
  · intro j; exact hn (e.symm j).1
  · intro j
    have hv0 : HasBlowupHallViolation Q0 (fun a => n a.1) (e.symm j) :=
      hasBlowupHallViolation_induced_of_outClosed Q C hCcl n (e.symm j) (hV (e.symm j).1)
    have h1 := (blowup_hallViolation_iso_iff (pullbackGraphIso e Q0) (fun a => n a.1) (e.symm j)).mp hv0
    simpa [pullbackGraphIso, n'] using h1

end Reductions

/-! ## Section 2: Trivial Small Orders $k \in \{1, 2, 3\}$ -/

section SmallOrders

/-- No 1-vertex oriented graph has blowup Hall violations at every vertex. -/
theorem oriented_k1_imposs (Q : OrientedGraph (Fin 1)) [DecidableRel Q.adj]
    (n : Fin 1 → ℕ) : ¬ ∀ i, HasBlowupHallViolation Q n i := by
  intro hV
  rcases hV 0 with ⟨S, hSsub, ⟨u, hu⟩, _⟩
  have hu0 : u = 0 := Fin.eq_zero u
  subst hu0
  exact Q.loopless 0 (Q.mem_outNbr.mp (hSsub hu))

/-- No 2-vertex oriented graph has blowup Hall violations at every vertex. -/
theorem oriented_k2_imposs (Q : OrientedGraph (Fin 2)) [DecidableRel Q.adj]
    (n : Fin 2 → ℕ) : ¬ ∀ i, HasBlowupHallViolation Q n i := by
  intro hV
  rcases hV 0 with ⟨S0, hS0sub, ⟨u0, hu0⟩, _⟩
  rcases hV 1 with ⟨S1, hS1sub, ⟨u1, hu1⟩, _⟩
  have h0 : Q.adj 0 u0 := Q.mem_outNbr.mp (hS0sub hu0)
  have h1 : Q.adj 1 u1 := Q.mem_outNbr.mp (hS1sub hu1)
  have hu0_eq : u0 = 1 := by
    fin_cases u0
    · exact absurd h0 (Q.loopless 0)
    · rfl
  have hu1_eq : u1 = 0 := by
    fin_cases u1
    · rfl
    · exact absurd h1 (Q.loopless 1)
  subst hu0_eq; subst hu1_eq
  exact Q.asymm h0 h1

private theorem fin3_trichotomy (x y z : Fin 3) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (t : Fin 3) : t = x ∨ t = y ∨ t = z := by
  revert x y z hxy hyz hzx t
  decide

/-- Helper: in a 3-cycle `a → b → c → a`, Hall violations at `a, b, c` yield `n c < n b < n a < n c`. -/
private theorem oriented_k3_cycle_imposs (Q : OrientedGraph (Fin 3)) [DecidableRel Q.adj]
    (n : Fin 3 → ℕ) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h1 : Q.adj a b) (h2 : Q.adj b c) (h3 : Q.adj c a)
    (hV : ∀ i, HasBlowupHallViolation Q n i) : False := by
  have hstep : ∀ {x y z : Fin 3}, x ≠ y → y ≠ z → z ≠ x →
      Q.adj x y → Q.adj y z → Q.adj z x → n z < n y := by
    intro x y z hxy hyz hzx hxyA hyzA hzxA
    rcases hV x with ⟨S, hSsub, ⟨u, huS⟩, hlt⟩
    have hS_eq : S = {y} := by
      ext w
      simp only [Finset.mem_singleton]
      constructor
      · intro hw
        have hxw : Q.adj x w := Q.mem_outNbr.mp (hSsub hw)
        have hwx : w ≠ x := fun h => Q.loopless x (h ▸ hxw)
        have hwz : w ≠ z := fun h => Q.asymm hzxA (h ▸ hxw)
        rcases fin3_trichotomy x y z hxy hyz hzx w with h1 | h2 | h3
        · exact absurd h1 hwx
        · exact h2
        · exact absurd h3 hwz
      · intro hwy
        rw [hwy]
        have hxu : Q.adj x u := Q.mem_outNbr.mp (hSsub huS)
        have hux : u ≠ x := fun h => Q.loopless x (h ▸ hxu)
        have huz : u ≠ z := fun h => Q.asymm hzxA (h ▸ hxu)
        rcases fin3_trichotomy x y z hxy hyz hzx u with h1 | h2 | h3
        · exact absurd h1 hux
        · exact h2 ▸ huS
        · exact absurd h3 huz
    rw [hS_eq] at hlt
    have hz_mem : z ∈ ({y} : Finset (Fin 3)).biUnion (fun t => Q.outNbr t ∩ Q.secondOutNbr x) := by
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_singleton_self y, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact Q.mem_outNbr.mpr hyzA
      · rw [mem_secondOutNbr]
        exact ⟨hzx, Q.asymm hzxA, y, hxyA, hyzA⟩
    have hle : n z ≤ ∑ w ∈ ({y} : Finset (Fin 3)).biUnion (fun t => Q.outNbr t ∩ Q.secondOutNbr x), n w :=
      Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hz_mem
    simp only [Finset.sum_singleton] at hlt
    omega
  have hc_lt_b : n c < n b := hstep hab hbc hca h1 h2 h3
  have ha_lt_c : n a < n c := hstep hbc hca hab h2 h3 h1
  have hb_lt_a : n b < n a := hstep hca hab hbc h3 h1 h2
  omega

/-- No 3-vertex oriented graph has blowup Hall violations at every vertex. -/
theorem oriented_k3_imposs (Q : OrientedGraph (Fin 3)) [DecidableRel Q.adj]
    (n : Fin 3 → ℕ) (hn : ∀ i, 1 ≤ n i) : ¬ ∀ i, HasBlowupHallViolation Q n i := by
  intro hV
  by_cases hno : HasNoProperOutClosed Q
  · by_cases h01 : Q.adj 0 1
    · have h10 : ¬ Q.adj 1 0 := Q.asymm h01
      have h12 : Q.adj 1 2 := by
        by_contra h12
        apply hno {1} (by decide) (by decide)
        intro u hu w hadj
        have hu1 : u = 1 := Finset.mem_singleton.mp hu
        subst hu1
        fin_cases w
        · exact absurd hadj h10
        · exact absurd hadj (Q.loopless 1)
        · exact absurd hadj h12
      have h21 : ¬ Q.adj 2 1 := Q.asymm h12
      have h20 : Q.adj 2 0 := by
        by_contra h20
        apply hno {1, 2} (by decide) (by decide)
        intro u hu w hadj
        have hu' : u = 1 ∨ u = 2 := by simpa using hu
        rcases hu' with rfl | rfl
        · fin_cases w
          · exact absurd hadj h10
          · exact absurd hadj (Q.loopless 1)
          · decide
        · fin_cases w
          · exact absurd hadj h20
          · exact absurd hadj h21
          · exact absurd hadj (Q.loopless 2)
      exact oriented_k3_cycle_imposs Q n (by decide) (by decide) (by decide) h01 h12 h20 hV
    · have h02 : Q.adj 0 2 := by
        by_contra h02
        apply hno {0} (by decide) (by decide)
        intro u hu w hadj
        have hu0 : u = 0 := Finset.mem_singleton.mp hu
        subst hu0
        fin_cases w
        · exact absurd hadj (Q.loopless 0)
        · exact absurd hadj h01
        · exact absurd hadj h02
      have h20 : ¬ Q.adj 2 0 := Q.asymm h02
      have h21 : Q.adj 2 1 := by
        by_contra h21
        apply hno {2} (by decide) (by decide)
        intro u hu w hadj
        have hu2 : u = 2 := Finset.mem_singleton.mp hu
        subst hu2
        fin_cases w
        · exact absurd hadj h20
        · exact absurd hadj h21
        · exact absurd hadj (Q.loopless 2)
      have h12 : ¬ Q.adj 1 2 := Q.asymm h21
      have h10 : Q.adj 1 0 := by
        by_contra h10
        apply hno {1, 2} (by decide) (by decide)
        intro u hu w hadj
        have hu' : u = 1 ∨ u = 2 := by simpa using hu
        rcases hu' with rfl | rfl
        · fin_cases w
          · exact absurd hadj h10
          · exact absurd hadj (Q.loopless 1)
          · exact absurd hadj h12
        · fin_cases w
          · exact absurd hadj h20
          · decide
          · exact absurd hadj (Q.loopless 2)
      exact oriented_k3_cycle_imposs Q n (by decide) (by decide) (by decide) h02 h21 h10 hV
  · unfold HasNoProperOutClosed at hno
    push Not at hno
    rcases hno with ⟨C, hCne, hClt, hCcl⟩
    simp only [Fintype.card_fin] at hClt
    obtain ⟨m, hm1, hmlt, Q', _, n', _, hV'⟩ :=
      exists_smaller_of_proper_outClosed Q C hCne hClt hCcl n hn hV
    have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · exact oriented_k1_imposs Q' n' hV'
    · exact oriented_k2_imposs Q' n' hV'

end SmallOrders

/-! ## Section 3: Antitone Weight Sorting and Difference Coordinates -/

section WeightSorting

/-- Lift a permutation of `Fin k` to a permutation of `Fin (k + 1)` fixing `0`. -/
def liftPermSucc {k : ℕ} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv i := by refine Fin.cases ?_ ?_ i <;> simp
  right_inv i := by refine Fin.cases ?_ ?_ i <;> simp

/-- Any weight vector `n : Fin k → ℕ` can be permuted into antitone (non-increasing) order. -/
theorem exists_perm_antitone : ∀ {k : ℕ} (n : Fin k → ℕ),
    ∃ σ : Equiv.Perm (Fin k), Antitone (fun i => n (σ i))
  | 0, _ => ⟨1, fun a => Fin.elim0 a⟩
  | k + 1, n => by
    obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (k + 1))) n Finset.univ_nonempty
    let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 m
    let n1 : Fin k → ℕ := fun i => n (τ i.succ)
    obtain ⟨σ1, hσ1⟩ := exists_perm_antitone n1
    refine ⟨(liftPermSucc σ1).trans τ, ?_⟩
    intro a b hab
    revert hab
    refine Fin.cases ?_ ?_ a
    · intro _
      simp only [Equiv.trans_apply, liftPermSucc, Equiv.coe_fn_mk, Fin.cases_zero, τ, Equiv.swap_apply_left]
      exact hm_max _ (Finset.mem_univ _)
    · intro i
      refine Fin.cases ?_ ?_ b
      · intro hle
        exact absurd hle (not_le_of_gt (Fin.succ_pos i))
      · intro j hle
        have hij : i ≤ j := Fin.succ_le_succ_iff.mp hle
        simp only [Equiv.trans_apply, liftPermSucc, Equiv.coe_fn_mk, Fin.cases_succ]
        exact hσ1 hij

/-- Nonnegative difference coordinates `d_j = n_j - n_{j+1}` (`j < k - 1`), `d_{k-1} = n_{k-1}`. -/
def dCoord {k : ℕ} (n : Fin k → ℕ) (j : Fin k) : ℕ :=
  if h : j.val + 1 < k then n j - n ⟨j.val + 1, h⟩ else n j

/-- Telescoping recovery: for antitone `n`, `n i = ∑_{j ≥ i} d_j`. -/
theorem weight_eq_sum_dCoord {k : ℕ} {n : Fin k → ℕ} (hanti : Antitone n) (i : Fin k) :
    n i = ∑ j ∈ Finset.univ.filter (fun j : Fin k => i.val ≤ j.val), dCoord n j := by
  suffices ∀ (m : ℕ) (i : Fin k), k - 1 - i.val = m →
      n i = ∑ j ∈ Finset.univ.filter (fun j : Fin k => i.val ≤ j.val), dCoord n j from
    this (k - 1 - i.val) i rfl
  intro m
  induction m with
  | zero =>
    intro i hi
    have hi_end : ¬ i.val + 1 < k := by omega
    have hfilt : Finset.univ.filter (fun j : Fin k => i.val ≤ j.val) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hle; apply Fin.ext; omega
      · rintro rfl; exact le_rfl
    rw [hfilt, Finset.sum_singleton, dCoord]
    simp only [hi_end, ↓reduceDIte]
  | succ m ih =>
    intro i hi
    have hi_lt : i.val + 1 < k := by omega
    let i' : Fin k := ⟨i.val + 1, hi_lt⟩
    have hi'_m : k - 1 - i'.val = m := by dsimp [i']; omega
    have hih := ih i' hi'_m
    have hfilt : Finset.univ.filter (fun j : Fin k => i.val ≤ j.val) =
        insert i (Finset.univ.filter (fun j : Fin k => i'.val ≤ j.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i']
      constructor
      · intro hle
        by_cases heq : j = i
        · exact Or.inl heq
        · right; have : j.val ≠ i.val := fun h => heq (Fin.ext h); omega
      · rintro (rfl | hle)
        · exact le_rfl
        · omega
    have hnotmem : i ∉ Finset.univ.filter (fun j : Fin k => i'.val ≤ j.val) := by
      simp [i']
    rw [hfilt, Finset.sum_insert hnotmem, dCoord]
    simp only [hi_lt, ↓reduceDIte]
    have hle : n i' ≤ n i := hanti (show i ≤ i' by exact Nat.le_succ i.val)
    dsimp only [i'] at hih hle
    rw [← hih]
    omega

/-- Weight sum in `d`-coordinates: `∑_{u ∈ S} n_u = ∑_j |S ∩ {0..j}| · d_j`. -/
theorem sum_weight_eq_sum_dCoord {k : ℕ} {n : Fin k → ℕ} (hanti : Antitone n) (S : Finset (Fin k)) :
    ∑ u ∈ S, n u = ∑ j : Fin k, (S.filter (fun u => u.val ≤ j.val)).card * dCoord n j := by
  have hrew : ∀ u ∈ S, n u = ∑ j : Fin k, if u.val ≤ j.val then dCoord n j else 0 := by
    intro u _
    rw [weight_eq_sum_dCoord hanti u, Finset.sum_filter]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

/-- Signed difference of weight sums in `d`-coordinates. -/
theorem sum_weight_sub_eq_sum_dCoord {k : ℕ} {n : Fin k → ℕ} (hanti : Antitone n)
    (S T : Finset (Fin k)) :
    (∑ u ∈ S, (n u : ℤ)) - (∑ w ∈ T, (n w : ℤ)) =
      ∑ j : Fin k,
        (((S.filter (fun u => u.val ≤ j.val)).card : ℤ) -
         ((T.filter (fun w => w.val ≤ j.val)).card : ℤ)) * (dCoord n j : ℤ) := by
  rw [← Nat.cast_sum, ← Nat.cast_sum,
      sum_weight_eq_sum_dCoord hanti S, sum_weight_eq_sum_dCoord hanti T]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end WeightSorting

/-! ## Section 4: Pure-Kernel `Bits6`, `State6`, `NRow6`, `NStream`, and `checkCert6` -/

section KernelEngine

/-- 6-bit subset representation using 6 Booleans for O(1) pure-kernel operations. -/
structure Bits6 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  deriving DecidableEq

def Bits6.empty : Bits6 := ⟨false, false, false, false, false, false⟩
def Bits6.full6 : Bits6 := ⟨true, true, true, true, true, true⟩

def Bits6.fullK : Nat → Bits6
  | 0 => ⟨false, false, false, false, false, false⟩
  | 1 => ⟨true, false, false, false, false, false⟩
  | 2 => ⟨true, true, false, false, false, false⟩
  | 3 => ⟨true, true, true, false, false, false⟩
  | 4 => ⟨true, true, true, true, false, false⟩
  | 5 => ⟨true, true, true, true, true, false⟩
  | _ => ⟨true, true, true, true, true, true⟩

def Bits6.get (x : Bits6) : Nat → Bool
  | 0 => x.b0
  | 1 => x.b1
  | 2 => x.b2
  | 3 => x.b3
  | 4 => x.b4
  | 5 => x.b5
  | _ => false

def Bits6.set (x : Bits6) : Nat → Bits6
  | 0 => { x with b0 := true }
  | 1 => { x with b1 := true }
  | 2 => { x with b2 := true }
  | 3 => { x with b3 := true }
  | 4 => { x with b4 := true }
  | 5 => { x with b5 := true }
  | _ => x

def Bits6.clr (x : Bits6) : Nat → Bits6
  | 0 => { x with b0 := false }
  | 1 => { x with b1 := false }
  | 2 => { x with b2 := false }
  | 3 => { x with b3 := false }
  | 4 => { x with b4 := false }
  | 5 => { x with b5 := false }
  | _ => x

def Bits6.clrLe (x : Bits6) : Nat → Bits6
  | 0 => { x with b0 := false }
  | 1 => { x with b0 := false, b1 := false }
  | 2 => { x with b0 := false, b1 := false, b2 := false }
  | 3 => { x with b0 := false, b1 := false, b2 := false, b3 := false }
  | 4 => { x with b0 := false, b1 := false, b2 := false, b3 := false, b4 := false }
  | _ => Bits6.empty

def Bits6.or (x y : Bits6) : Bits6 :=
  ⟨x.b0 || y.b0, x.b1 || y.b1, x.b2 || y.b2, x.b3 || y.b3, x.b4 || y.b4, x.b5 || y.b5⟩

def Bits6.and (x y : Bits6) : Bits6 :=
  ⟨x.b0 && y.b0, x.b1 && y.b1, x.b2 && y.b2, x.b3 && y.b3, x.b4 && y.b4, x.b5 && y.b5⟩

def Bits6.andNot (x y : Bits6) : Bits6 :=
  ⟨x.b0 && !y.b0, x.b1 && !y.b1, x.b2 && !y.b2, x.b3 && !y.b3, x.b4 && !y.b4, x.b5 && !y.b5⟩

def Bits6.isEmpty (x : Bits6) : Bool :=
  !(x.b0 || x.b1 || x.b2 || x.b3 || x.b4 || x.b5)

def Bits6.ofMask (m : Nat) : Bits6 :=
  ⟨m % 2 == 1, (m / 2) % 2 == 1, (m / 4) % 2 == 1,
   (m / 8) % 2 == 1, (m / 16) % 2 == 1, (m / 32) % 2 == 1⟩

theorem Bits6.get_ge_six (x : Bits6) {i : Nat} (hi : 6 ≤ i) : x.get i = false := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => omega
  | _ + 6 => rfl

theorem Bits6.get_empty (i : Nat) : Bits6.empty.get i = false := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

theorem Bits6.get_fullK {k i : Nat} (hk : k ≤ 6) :
    (Bits6.fullK k).get i = decide (i < k) := by
  by_cases hi : i < 6
  · interval_cases k <;> interval_cases i <;> rfl
  · rw [Bits6.get_ge_six _ (by omega)]
    have : ¬ i < k := by omega
    simp [this]

theorem Bits6.get_set (x : Bits6) (a i : Nat) :
    (x.set a).get i = if i = a ∧ a < 6 then true else x.get i := by
  by_cases ha : a < 6
  · by_cases hi : i < 6
    · rcases x with ⟨b0, b1, b2, b3, b4, b5⟩
      interval_cases a <;> interval_cases i <;> rfl
    · rw [Bits6.get_ge_six _ (by omega), Bits6.get_ge_six _ (by omega)]
      have : i ≠ a := by omega
      simp [this]
  · have hset : x.set a = x := by
      match a with
      | 0 | 1 | 2 | 3 | 4 | 5 => omega
      | _ + 6 => rfl
    rw [hset]; simp [ha]

theorem Bits6.get_clr (x : Bits6) (a i : Nat) :
    (x.clr a).get i = if i = a then false else x.get i := by
  by_cases ha : a < 6
  · by_cases hi : i < 6
    · rcases x with ⟨b0, b1, b2, b3, b4, b5⟩
      interval_cases a <;> interval_cases i <;> rfl
    · rw [Bits6.get_ge_six _ (by omega), Bits6.get_ge_six _ (by omega)]
      have : i ≠ a := by omega
      simp [this]
  · have hclr : x.clr a = x := by
      match a with
      | 0 | 1 | 2 | 3 | 4 | 5 => omega
      | _ + 6 => rfl
    rw [hclr]
    by_cases heq : i = a
    · subst heq; rw [Bits6.get_ge_six _ (by omega)]; simp
    · simp [heq]

theorem Bits6.get_clrLe (x : Bits6) (u i : Nat) :
    (x.clrLe u).get i = if i ≤ u then false else x.get i := by
  by_cases hu : u < 5
  · by_cases hi : i < 6
    · rcases x with ⟨b0, b1, b2, b3, b4, b5⟩
      interval_cases u <;> interval_cases i <;> rfl
    · rw [Bits6.get_ge_six _ (by omega), Bits6.get_ge_six _ (by omega)]
      have : ¬ i ≤ u := by omega
      simp [this]
  · have hcl : x.clrLe u = Bits6.empty := by
      match u with
      | 0 | 1 | 2 | 3 | 4 => omega
      | _ + 5 => rfl
    rw [hcl, Bits6.get_empty]
    by_cases hle : i ≤ u
    · simp [hle]
    · simp only [hle, ↓reduceIte]
      exact (Bits6.get_ge_six x (by omega)).symm

theorem Bits6.get_or (x y : Bits6) (i : Nat) : (x.or y).get i = (x.get i || y.get i) := by
  by_cases hi : i < 6
  · rcases x with ⟨x0, x1, x2, x3, x4, x5⟩
    rcases y with ⟨y0, y1, y2, y3, y4, y5⟩
    interval_cases i <;> rfl
  · rw [Bits6.get_ge_six _ (by omega), Bits6.get_ge_six _ (by omega), Bits6.get_ge_six _ (by omega)]
    rfl

theorem Bits6.get_and (x y : Bits6) (i : Nat) : (x.and y).get i = (x.get i && y.get i) := by
  by_cases hi : i < 6
  · rcases x with ⟨x0, x1, x2, x3, x4, x5⟩
    rcases y with ⟨y0, y1, y2, y3, y4, y5⟩
    interval_cases i <;> rfl
  · rw [Bits6.get_ge_six _ (by omega), Bits6.get_ge_six _ (by omega), Bits6.get_ge_six _ (by omega)]
    rfl

theorem Bits6.get_andNot (x y : Bits6) (i : Nat) : (x.andNot y).get i = (x.get i && !y.get i) := by
  by_cases hi : i < 6
  · rcases x with ⟨x0, x1, x2, x3, x4, x5⟩
    rcases y with ⟨y0, y1, y2, y3, y4, y5⟩
    interval_cases i <;> rfl
  · rw [Bits6.get_ge_six _ (by omega), Bits6.get_ge_six _ (by omega), Bits6.get_ge_six _ (by omega)]
    rfl

theorem Bits6.isEmpty_iff (x : Bits6) : x.isEmpty = true ↔ ∀ i, x.get i = false := by
  rcases x with ⟨b0, b1, b2, b3, b4, b5⟩
  constructor
  · intro h i
    by_cases hi : i < 6
    · simp only [isEmpty, Bool.not_eq_true', Bool.or_eq_false_iff] at h
      rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
      interval_cases i <;> assumption
    · exact Bits6.get_ge_six _ (by omega)
  · intro h
    simp only [isEmpty, Bool.not_eq_true', Bool.or_eq_false_iff]
    exact ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩

theorem Bits6.ext_iff (x y : Bits6) : x = y ↔ ∀ i < 6, x.get i = y.get i := by
  constructor
  · rintro rfl _ _; rfl
  · intro h
    rcases x with ⟨x0, x1, x2, x3, x4, x5⟩
    rcases y with ⟨y0, y1, y2, y3, y4, y5⟩
    have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    have h2 := h 2 (by omega)
    have h3 := h 3 (by omega)
    have h4 := h 4 (by omega)
    have h5 := h 5 (by omega)
    dsimp [Bits6.get] at h0 h1 h2 h3 h4 h5
    subst h0 h1 h2 h3 h4 h5; rfl

/-- Partial oriented graph state `(lo, hi)` on up to 6 vertices. -/
structure State6 where
  lo0 : Bits6
  lo1 : Bits6
  lo2 : Bits6
  lo3 : Bits6
  lo4 : Bits6
  lo5 : Bits6
  hi0 : Bits6
  hi1 : Bits6
  hi2 : Bits6
  hi3 : Bits6
  hi4 : Bits6
  hi5 : Bits6
  deriving DecidableEq

def State6.getLo (st : State6) : Nat → Bits6
  | 0 => st.lo0
  | 1 => st.lo1
  | 2 => st.lo2
  | 3 => st.lo3
  | 4 => st.lo4
  | 5 => st.lo5
  | _ => Bits6.empty

def State6.getHi (st : State6) : Nat → Bits6
  | 0 => st.hi0
  | 1 => st.hi1
  | 2 => st.hi2
  | 3 => st.hi3
  | 4 => st.hi4
  | 5 => st.hi5
  | _ => Bits6.empty

def State6.setLo (st : State6) (a : Nat) (v : Bits6) : State6 :=
  match a with
  | 0 => { st with lo0 := v }
  | 1 => { st with lo1 := v }
  | 2 => { st with lo2 := v }
  | 3 => { st with lo3 := v }
  | 4 => { st with lo4 := v }
  | 5 => { st with lo5 := v }
  | _ => st

def State6.setHi (st : State6) (a : Nat) (v : Bits6) : State6 :=
  match a with
  | 0 => { st with hi0 := v }
  | 1 => { st with hi1 := v }
  | 2 => { st with hi2 := v }
  | 3 => { st with hi3 := v }
  | 4 => { st with hi4 := v }
  | 5 => { st with hi5 := v }
  | _ => st

theorem State6.getLo_setLo (st : State6) (a i : Nat) (v : Bits6) :
    (st.setLo a v).getLo i = if i = a ∧ a < 6 then v else st.getLo i := by
  by_cases ha : a < 6
  · by_cases hi : i < 6
    · interval_cases a <;> interval_cases i <;> rfl
    · have h1 : (st.setLo a v).getLo i = Bits6.empty := by
        match i with | 0 | 1 | 2 | 3 | 4 | 5 => omega | _ + 6 => rfl
      have h2 : st.getLo i = Bits6.empty := by
        match i with | 0 | 1 | 2 | 3 | 4 | 5 => omega | _ + 6 => rfl
      have hne : i ≠ a := by omega
      rw [h1, h2]; simp [hne]
  · have hset : st.setLo a v = st := by
      match a with | 0 | 1 | 2 | 3 | 4 | 5 => omega | _ + 6 => rfl
    rw [hset]; simp [ha]

theorem State6.getHi_setLo (st : State6) (a i : Nat) (v : Bits6) :
    (st.setLo a v).getHi i = st.getHi i := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    match i with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
  | _ + 6 => rfl

theorem State6.getLo_setHi (st : State6) (a i : Nat) (v : Bits6) :
    (st.setHi a v).getLo i = st.getLo i := by
  match a with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    match i with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
  | _ + 6 => rfl

theorem State6.getHi_setHi (st : State6) (a i : Nat) (v : Bits6) :
    (st.setHi a v).getHi i = if i = a ∧ a < 6 then v else st.getHi i := by
  by_cases ha : a < 6
  · by_cases hi : i < 6
    · interval_cases a <;> interval_cases i <;> rfl
    · have h1 : (st.setHi a v).getHi i = Bits6.empty := by
        match i with | 0 | 1 | 2 | 3 | 4 | 5 => omega | _ + 6 => rfl
      have h2 : st.getHi i = Bits6.empty := by
        match i with | 0 | 1 | 2 | 3 | 4 | 5 => omega | _ + 6 => rfl
      have hne : i ≠ a := by omega
      rw [h1, h2]; simp [hne]
  · have hset : st.setHi a v = st := by
      match a with | 0 | 1 | 2 | 3 | 4 | 5 => omega | _ + 6 => rfl
    rw [hset]; simp [ha]

/-- Commit arc `a → b` (setting `lo[a][b] = true` and `hi[b][a] = false`). -/
def State6.addArc (st : State6) (a b : Nat) : State6 :=
  let st1 := st.setLo a ((st.getLo a).set b)
  st1.setHi b ((st1.getHi b).clr a)

/-- Forbid arc `a → b` (setting `hi[a][b] = false`). -/
def State6.delArc (st : State6) (a b : Nat) : State6 :=
  st.setHi a ((st.getHi a).clr b)

/-- Force unique out-neighbor `v → u`: commit `v → u` and forbid `u → v` and `u → x` for `x ≤ u`. -/
def State6.forceOutUpd (st : State6) (v u : Nat) : State6 :=
  let st1 := st.setLo v ((st.getLo v).set u)
  st1.setHi u (((st1.getHi u).clr v).clrLe u)

/-- Initial partial state for all loopless oriented graphs on `Fin k`. -/
def State6.initK (k : Nat) : State6 :=
  let f := Bits6.fullK k
  { lo0 := Bits6.empty, lo1 := Bits6.empty, lo2 := Bits6.empty,
    lo3 := Bits6.empty, lo4 := Bits6.empty, lo5 := Bits6.empty,
    hi0 := if 0 < k then f.clr 0 else Bits6.empty,
    hi1 := if 1 < k then f.clr 1 else Bits6.empty,
    hi2 := if 2 < k then f.clr 2 else Bits6.empty,
    hi3 := if 3 < k then f.clr 3 else Bits6.empty,
    hi4 := if 4 < k then f.clr 4 else Bits6.empty,
    hi5 := if 5 < k then f.clr 5 else Bits6.empty }

/-- Build a `State6` from 12 raw bitmasks (`lo0..lo5`, `hi0..hi5`). -/
def State6.ofMasks (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : Nat) : State6 :=
  { lo0 := Bits6.ofMask l0, lo1 := Bits6.ofMask l1, lo2 := Bits6.ofMask l2,
    lo3 := Bits6.ofMask l3, lo4 := Bits6.ofMask l4, lo5 := Bits6.ofMask l5,
    hi0 := Bits6.ofMask h0, hi1 := Bits6.ofMask h1, hi2 := Bits6.ofMask h2,
    hi3 := Bits6.ofMask h3, hi4 := Bits6.ofMask h4, hi5 := Bits6.ofMask h5 }

/-- Pure-`Nat` row of 6 entries shifted by `+8` (so `[-6, 6]` sits in `[2, 14]`). -/
structure NRow6 where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  deriving DecidableEq

def NRow6.zero : NRow6 := ⟨0, 0, 0, 0, 0, 0⟩

def NRow6.get (r : NRow6) : Nat → Nat
  | 0 => r.c0
  | 1 => r.c1
  | 2 => r.c2
  | 3 => r.c3
  | 4 => r.c4
  | 5 => r.c5
  | _ => 0

def NRow6.max (a b : NRow6) : NRow6 :=
  ⟨Nat.max a.c0 b.c0, Nat.max a.c1 b.c1, Nat.max a.c2 b.c2,
   Nat.max a.c3 b.c3, Nat.max a.c4 b.c4, Nat.max a.c5 b.c5⟩

def NRow6.addScaled (acc : NRow6) (y : Nat) (r : NRow6) : NRow6 :=
  ⟨acc.c0 + y * r.c0, acc.c1 + y * r.c1, acc.c2 + y * r.c2,
   acc.c3 + y * r.c3, acc.c4 + y * r.c4, acc.c5 + y * r.c5⟩

def NRow6.anyGt8 (r : NRow6) : Bool :=
  r.c0 > 8 || r.c1 > 8 || r.c2 > 8 || r.c3 > 8 || r.c4 > 8 || r.c5 > 8

def NRow6.leConst (r : NRow6) (B : Nat) : Bool :=
  r.c0 ≤ B && r.c1 ≤ B && r.c2 ≤ B && r.c3 ≤ B && r.c4 ≤ B && r.c5 ≤ B

def NRow6.Le (a b : NRow6) : Prop :=
  ∀ j < 6, a.get j ≤ b.get j

theorem NRow6.get_max (a b : NRow6) {j : Nat} (hj : j < 6) :
    (a.max b).get j = Nat.max (a.get j) (b.get j) := by
  interval_cases j <;> rfl

theorem NRow6.get_addScaled (acc r : NRow6) (y : Nat) {j : Nat} (hj : j < 6) :
    (acc.addScaled y r).get j = acc.get j + y * r.get j := by
  interval_cases j <;> rfl

theorem NRow6.leConst_iff (r : NRow6) (B : Nat) :
    r.leConst B = true ↔ ∀ j < 6, r.get j ≤ B := by
  constructor
  · intro h j hj
    simp only [leConst, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    interval_cases j <;> assumption
  · intro h
    simp only [leConst, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩,
            h 4 (by omega)⟩, h 5 (by omega)⟩

theorem NRow6.anyGt8_iff (r : NRow6) :
    r.anyGt8 = true ↔ ∃ j < 6, 8 < r.get j := by
  constructor
  · intro h
    simp only [anyGt8, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (((((h0 | h1) | h2) | h3) | h4) | h5)
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, h2⟩
    · exact ⟨3, by omega, h3⟩
    · exact ⟨4, by omega, h4⟩
    · exact ⟨5, by omega, h5⟩
  · rintro ⟨j, hj, hgt⟩
    simp only [anyGt8, Bool.or_eq_true, decide_eq_true_eq]
    interval_cases j
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hgt))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hgt))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hgt)))
    · exact Or.inl (Or.inl (Or.inr hgt))
    · exact Or.inl (Or.inr hgt)
    · exact Or.inr hgt

def stepRow6 (d : Nat) (s t : Bool) : Nat :=
  match s, t with
  | true, false => d + 1
  | false, true => d - 1
  | _, _ => d

def makeRow6 (s t : Bits6) : NRow6 :=
  let c0 := stepRow6 8 s.b0 t.b0
  let c1 := stepRow6 c0 s.b1 t.b1
  let c2 := stepRow6 c1 s.b2 t.b2
  let c3 := stepRow6 c2 s.b3 t.b3
  let c4 := stepRow6 c3 s.b4 t.b4
  let c5 := stepRow6 c4 s.b5 t.b5
  ⟨c0, c1, c2, c3, c4, c5⟩

private theorem stepRow6_ge (d : Nat) (s t : Bool) : d - 1 ≤ stepRow6 d s t := by
  cases s <;> cases t <;> simp only [stepRow6] <;> omega

private theorem stepRow6_int (d : Nat) (hd : 1 ≤ d) (s t : Bool) :
    (stepRow6 d s t : ℤ) = (d : ℤ) + (if s then 1 else 0) - (if t then 1 else 0) := by
  cases s <;> cases t <;> simp only [stepRow6, ↓reduceIte]
  · simp
  · rw [Nat.cast_sub hd]; push_cast; ring
  · push_cast; ring
  · simp

theorem makeRow6_int (s t : Bits6) {j : Nat} (hj : j < 6) :
    ((makeRow6 s t).get j : ℤ) =
      8 + (∑ i ∈ Finset.range (j + 1), if s.get i then (1 : ℤ) else 0)
        - (∑ i ∈ Finset.range (j + 1), if t.get i then (1 : ℤ) else 0) := by
  have hc0_ge : 7 ≤ stepRow6 8 s.b0 t.b0 := by have := stepRow6_ge 8 s.b0 t.b0; omega
  have hc1_ge : 6 ≤ stepRow6 (stepRow6 8 s.b0 t.b0) s.b1 t.b1 := by
    have := stepRow6_ge (stepRow6 8 s.b0 t.b0) s.b1 t.b1; omega
  have hc2_ge : 5 ≤ stepRow6 (stepRow6 (stepRow6 8 s.b0 t.b0) s.b1 t.b1) s.b2 t.b2 := by
    have := stepRow6_ge (stepRow6 (stepRow6 8 s.b0 t.b0) s.b1 t.b1) s.b2 t.b2; omega
  have hc3_ge : 4 ≤ stepRow6 (stepRow6 (stepRow6 (stepRow6 8 s.b0 t.b0) s.b1 t.b1) s.b2 t.b2) s.b3 t.b3 := by
    have := stepRow6_ge (stepRow6 (stepRow6 (stepRow6 8 s.b0 t.b0) s.b1 t.b1) s.b2 t.b2) s.b3 t.b3; omega
  have hc4_ge : 3 ≤ stepRow6 (stepRow6 (stepRow6 (stepRow6 (stepRow6 8 s.b0 t.b0) s.b1 t.b1) s.b2 t.b2) s.b3 t.b3) s.b4 t.b4 := by
    have := stepRow6_ge (stepRow6 (stepRow6 (stepRow6 (stepRow6 8 s.b0 t.b0) s.b1 t.b1) s.b2 t.b2) s.b3 t.b3) s.b4 t.b4; omega
  interval_cases j
  · simp only [makeRow6, NRow6.get, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Bits6.get]
    rw [stepRow6_int 8 (by omega)]; ring
  · simp only [makeRow6, NRow6.get, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Bits6.get]
    rw [stepRow6_int _ (by omega), stepRow6_int 8 (by omega)]; ring
  · simp only [makeRow6, NRow6.get, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Bits6.get]
    rw [stepRow6_int _ (by omega), stepRow6_int _ (by omega), stepRow6_int 8 (by omega)]; ring
  · simp only [makeRow6, NRow6.get, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Bits6.get]
    rw [stepRow6_int _ (by omega), stepRow6_int _ (by omega), stepRow6_int _ (by omega),
        stepRow6_int 8 (by omega)]; ring
  · simp only [makeRow6, NRow6.get, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Bits6.get]
    rw [stepRow6_int _ (by omega), stepRow6_int _ (by omega), stepRow6_int _ (by omega),
        stepRow6_int _ (by omega), stepRow6_int 8 (by omega)]; ring
  · simp only [makeRow6, NRow6.get, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Bits6.get]
    rw [stepRow6_int _ (by omega), stepRow6_int _ (by omega), stepRow6_int _ (by omega),
        stepRow6_int _ (by omega), stepRow6_int _ (by omega), stepRow6_int 8 (by omega)]; ring

def mergeOpt (acc : Option NRow6) (r : NRow6) : Option NRow6 :=
  match acc with
  | none => some r
  | some a => some (a.max r)

def foldBits6 (st : State6) (hiV notHi : Bits6) :
    Nat → Bits6 → Bits6 → Option NRow6 → Option NRow6
  | 0, s, tmin, acc =>
    let r := makeRow6 s (tmin.and notHi)
    if r.anyGt8 then mergeOpt acc r else acc
  | u + 1, s, tmin, acc =>
    let acc1 := foldBits6 st hiV notHi u s tmin acc
    if hiV.get u then
      foldBits6 st hiV notHi u (s.set u) (tmin.or (st.getLo u)) acc1
    else acc1

/-- Coordinatewise maximum over all optimistic Hall-violation rows at vertex `v`. -/
def maxOptRow6 (k : Nat) (st : State6) (v : Nat) : Option NRow6 :=
  let hiV := st.getHi v
  let notHi := ((Bits6.fullK k).andNot hiV).clr v
  foldBits6 st hiV notHi 6 Bits6.empty Bits6.empty none

def all6 (p : Nat → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5

theorem all6_iff (p : Nat → Bool) : all6 p = true ↔ ∀ i < 6, p i = true := by
  constructor
  · intro h i hi
    simp only [all6, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
    interval_cases i <;> assumption
  · intro h
    simp only [all6, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩,
            h 4 (by omega)⟩, h 5 (by omega)⟩

/-- Loop checking dual refutation `∑_v y_v * R_v ≤ 8 * ∑_v y_v` (or some active vertex dead). -/
def checkDualLoop (k : Nat) (st : State6) (y : Nat → Nat) : Nat → NRow6 → Nat → Bool
  | 0, acc, ysum => ysum > 0 && acc.leConst (8 * ysum)
  | v + 1, acc, ysum =>
    let yv := y v
    if yv == 0 then checkDualLoop k st y v acc ysum
    else if v < k then
      match maxOptRow6 k st v with
      | none => true
      | some r => checkDualLoop k st y v (acc.addScaled yv r) (ysum + yv)
    else false

/-- Check dual refutation `∑_v y_v * R_v ≤ 8 * ∑_v y_v` (or some active vertex already dead). -/
def checkDualWeights (k : Nat) (st : State6) (y0 y1 y2 y3 y4 y5 : Nat) : Bool :=
  let y : Nat → Nat
    | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3 | 4 => y4 | 5 => y5 | _ => 0
  checkDualLoop k st y 6 NRow6.zero 0

/-- Check that `cmask` defines a nonempty proper out-closed subset under `st.hi`. -/
def checkDeadSC (k : Nat) (st : State6) (cmask : Nat) : Bool :=
  let cb := Bits6.ofMask cmask
  let hasIn := !(all6 (fun u => !(u < k) || !(cb.get u)))
  let hasOut := !(all6 (fun u => !(u < k) || cb.get u))
  let closed := all6 (fun u => !(u < k) || !(cb.get u) || ((st.getHi u).andNot cb).isEmpty)
  hasIn && hasOut && closed

/-- Target out-neighborhoods of `DzitsoevQ` ($Q_{15}$). -/
def q15Bits : Nat → Bits6
  | 0 => Bits6.ofMask 50
  | 1 => Bits6.ofMask 56
  | 2 => Bits6.ofMask 11
  | 3 => Bits6.ofMask 17
  | 4 => Bits6.ofMask 36
  | 5 => Bits6.ofMask 12
  | _ => Bits6.empty

/-- Target out-neighborhoods of `delOneArc DzitsoevQ 0 5` ($Q_{14}$). -/
def q14Bits : Nat → Bits6
  | 0 => Bits6.ofMask 18
  | 1 => Bits6.ofMask 56
  | 2 => Bits6.ofMask 11
  | 3 => Bits6.ofMask 17
  | 4 => Bits6.ofMask 36
  | 5 => Bits6.ofMask 12
  | _ => Bits6.empty

/-- Check complete state isomorphism to `tgt` via permutation `p0..p5`. -/
def checkIso6 (st : State6) (tgt : Nat → Bits6) (p0 p1 p2 p3 p4 p5 : Nat) : Bool :=
  let p : Nat → Nat
    | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4 | 5 => p5 | _ => 6
  let inRange := p0 < 6 && p1 < 6 && p2 < 6 && p3 < 6 && p4 < 6 && p5 < 6
  let isBij :=
    ((((((Bits6.empty.set p0).set p1).set p2).set p3).set p4).set p5) == Bits6.full6
  let isFixed :=
    st.lo0 == st.hi0 && st.lo1 == st.hi1 && st.lo2 == st.hi2 &&
    st.lo3 == st.hi3 && st.lo4 == st.hi4 && st.lo5 == st.hi5
  let adjMatch := all6 (fun a => all6 (fun b => (st.getLo a).get b == (tgt (p a)).get (p b)))
  inRange && isBij && isFixed && adjMatch

/-- GMP-packed byte stream storing 7 bytes per 56-bit `Nat` (little-endian). -/
structure NStream where
  cur : Nat
  rem : Nat
  rest : List Nat
  deriving DecidableEq

def NStream.next (s : NStream) : Option (Nat × NStream) :=
  match s.rem with
  | 0 =>
    match s.rest with
    | [] => none
    | w :: ws => some (w % 256, ⟨w / 256, 6, ws⟩)
  | r + 1 => some (s.cur % 256, ⟨s.cur / 256, r, s.rest⟩)

def NStream.next6 (s : NStream) : Option (Nat × Nat × Nat × Nat × Nat × Nat × NStream) :=
  match s.next with
  | none => none
  | some (b0, s1) =>
  match s1.next with
  | none => none
  | some (b1, s2) =>
  match s2.next with
  | none => none
  | some (b2, s3) =>
  match s3.next with
  | none => none
  | some (b3, s4) =>
  match s4.next with
  | none => none
  | some (b4, s5) =>
  match s5.next with
  | none => none
  | some (b5, s6) =>
    some (b0, b1, b2, b3, b4, b5, s6)

/-- Pure-kernel 1-byte-per-op branch-and-bound certificate verifier for `k ∈ {4, 5, 6}`. -/
def checkCert6 (k : Nat) : Nat → State6 → NStream → Option NStream
  | 0, _, _ => none
  | fuel + 1, st, s =>
    match s.next with
    | none => none
    | some (op, s1) =>
      if op < 36 then
        let a := op / 6
        let b := op % 6
        if a < k && b < k then
          match checkCert6 k fuel (st.addArc a b) s1 with
          | none => none
          | some s2 => checkCert6 k fuel (st.delArc a b) s2
        else none
      else if op < 72 then
        let c := op - 36
        let v := c / 6
        let u := c % 6
        if v < k && u < k && v != u && ((st.getHi v).clr u).isEmpty then
          checkCert6 k fuel (st.forceOutUpd v u) s1
        else none
      else if op < 108 then
        let c := op - 72
        let u := c / 6
        let v := c % 6
        if u < k && v < k && u != v &&
            all6 (fun w => !(w < k) || w == u || !(st.getHi w).get v) then
          checkCert6 k fuel (st.addArc u v) s1
        else none
      else if op < 144 then
        let c := op - 108
        let a := c / 6
        let b := c % 6
        if a < k && b < k && (st.getLo a).get b && !(st.getHi a).get b then some s1 else none
      else if op < 150 then
        let v := op - 144
        if v < k && (st.getHi v).isEmpty then some s1 else none
      else if op < 156 then
        let v := op - 150
        if v < k && all6 (fun u => !(u < k) || !(st.getHi u).get v) then some s1 else none
      else if op < 162 then
        let v := op - 156
        if v < k && (maxOptRow6 k st v).isNone then some s1 else none
      else if op < 225 then
        let mb := Bits6.ofMask (op - 162 + 1)
        if checkDualWeights k st
            (if mb.b0 then 1 else 0) (if mb.b1 then 1 else 0)
            (if mb.b2 then 1 else 0) (if mb.b3 then 1 else 0)
            (if mb.b4 then 1 else 0) (if mb.b5 then 1 else 0) then some s1 else none
      else if op == 225 then
        match s1.next with
        | none => none
        | some (cmask, s2) => if checkDeadSC k st cmask then some s2 else none
      else if op == 226 then
        match s1.next6 with
        | none => none
        | some (y0, y1, y2, y3, y4, y5, s2) =>
          if checkDualWeights k st y0 y1 y2 y3 y4 y5 then some s2 else none
      else if op == 227 then
        match s1.next6 with
        | none => none
        | some (p0, p1, p2, p3, p4, p5, s2) =>
          if k == 6 && checkIso6 st q15Bits p0 p1 p2 p3 p4 p5 then some s2 else none
      else if op == 228 then
        match s1.next6 with
        | none => none
        | some (p0, p1, p2, p3, p4, p5, s2) =>
          if k == 6 && checkIso6 st q14Bits p0 p1 p2 p3 p4 p5 then some s2 else none
      else none

end KernelEngine

/-! ## Section 5: Soundness of `maxOptRow6` and `checkCert6` -/

section Soundness

/-- `StateMatches6 k Q st` states that `st.lo ⊆ Q ⊆ st.hi` and all bits `≥ k` are clear. -/
def StateMatches6 (k : ℕ) (Q : OrientedGraph (Fin k)) (st : State6) : Prop :=
  (∀ a b : Fin k, (st.getLo a.val).get b.val = true → Q.adj a b) ∧
  (∀ a b : Fin k, Q.adj a b → (st.getHi a.val).get b.val = true) ∧
  (∀ v : ℕ, v < k → ∀ w : ℕ, k ≤ w → (st.getHi v).get w = false ∧ (st.getLo v).get w = false)

theorem stateMatches6_initK {k : ℕ} (hk : k ≤ 6) (Q : OrientedGraph (Fin k)) :
    StateMatches6 k Q (State6.initK k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    have hlo : (State6.initK k).getLo a.val = Bits6.empty := by
      have ha : a.val < 6 := by omega
      interval_cases a.val <;> rfl
    rw [hlo, Bits6.get_empty] at h
    exact absurd h (by decide)
  · intro a b hab
    have hne : b.val ≠ a.val := fun heq => Q.loopless a (Fin.ext heq ▸ hab)
    have hhi : (State6.initK k).getHi a.val = (Bits6.fullK k).clr a.val := by
      have ha : a.val < 6 := by omega
      have hak : a.val < k := a.isLt
      interval_cases a.val <;> simp [State6.initK, State6.getHi, hak]
    rw [hhi, Bits6.get_clr]
    simp only [hne, ↓reduceIte, Bits6.get_fullK hk]
    exact decide_eq_true b.isLt
  · intro v hv w hw
    have hlo : (State6.initK k).getLo v = Bits6.empty := by
      have hv6 : v < 6 := by omega
      interval_cases v <;> rfl
    have hhi : (State6.initK k).getHi v = (Bits6.fullK k).clr v := by
      have hv6 : v < 6 := by omega
      interval_cases v <;> simp [State6.initK, State6.getHi, hv]
    constructor
    · rw [hhi, Bits6.get_clr]
      split_ifs
      · rfl
      · rw [Bits6.get_fullK hk]; exact decide_eq_false (by omega)
    · rw [hlo, Bits6.get_empty]

theorem stateMatches6_addArc {k : ℕ} (_hk : k ≤ 6) {Q : OrientedGraph (Fin k)} {st : State6}
    (hm : StateMatches6 k Q st) {a b : Fin k} (hab : Q.adj a b) :
    StateMatches6 k Q (st.addArc a.val b.val) := by
  rcases hm with ⟨hlo, hhi, hclr⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    simp only [State6.addArc, State6.getLo_setHi, State6.getLo_setLo] at hxy
    split_ifs at hxy with hxa
    · rw [Bits6.get_set] at hxy
      split_ifs at hxy with hyb
      · have hx : x = a := Fin.ext hxa.1
        have hy : y = b := Fin.ext hyb.1
        subst hx hy; exact hab
      · rw [← hxa.1] at hxy; exact hlo x y hxy
    · exact hlo x y hxy
  · intro x y hxy
    simp only [State6.addArc, State6.getHi_setHi, State6.getHi_setLo]
    split_ifs with hxb
    · rw [Bits6.get_clr]
      split_ifs with hya
      · exfalso
        have hx : x = b := Fin.ext hxb.1
        have hy : y = a := Fin.ext hya
        subst hx hy
        exact Q.asymm hab hxy
      · rw [← hxb.1]; exact hhi x y hxy
    · exact hhi x y hxy
  · intro v hv w hw
    simp only [State6.addArc, State6.getHi_setHi, State6.getHi_setLo, State6.getLo_setHi, State6.getLo_setLo]
    constructor
    · split_ifs with hvb
      · rw [Bits6.get_clr]; split_ifs
        · rfl
        · rw [← hvb.1]; exact (hclr v hv w hw).1
      · exact (hclr v hv w hw).1
    · split_ifs with hva
      · rw [Bits6.get_set]; split_ifs with hwb
        · omega
        · rw [← hva.1]; exact (hclr v hv w hw).2
      · exact (hclr v hv w hw).2

theorem stateMatches6_delArc {k : ℕ} {Q : OrientedGraph (Fin k)} {st : State6}
    (hm : StateMatches6 k Q st) {a b : Fin k} (hnab : ¬ Q.adj a b) :
    StateMatches6 k Q (st.delArc a.val b.val) := by
  rcases hm with ⟨hlo, hhi, hclr⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    simp only [State6.delArc, State6.getLo_setHi] at hxy
    exact hlo x y hxy
  · intro x y hxy
    simp only [State6.delArc, State6.getHi_setHi]
    split_ifs with hxa
    · rw [Bits6.get_clr]
      split_ifs with hyb
      · exfalso
        have hx : x = a := Fin.ext hxa.1
        have hy : y = b := Fin.ext hyb
        subst hx hy; exact hnab hxy
      · rw [← hxa.1]; exact hhi x y hxy
    · exact hhi x y hxy
  · intro v hv w hw
    simp only [State6.delArc, State6.getHi_setHi, State6.getLo_setHi]
    constructor
    · split_ifs with hva
      · rw [Bits6.get_clr]; split_ifs
        · rfl
        · rw [← hva.1]; exact (hclr v hv w hw).1
      · exact (hclr v hv w hw).1
    · exact (hclr v hv w hw).2

/-- Ordering on `Option NRow6` where `none` is bottom and `some r1 ≤ some r2` is coordinatewise. -/
private def OptRowLe : Option NRow6 → Option NRow6 → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => a.Le b

private theorem optRowLe_refl (x : Option NRow6) : OptRowLe x x := by
  cases x with
  | none => trivial
  | some a => intro j _; exact le_rfl

private theorem optRowLe_trans {x y z : Option NRow6}
    (h1 : OptRowLe x y) (h2 : OptRowLe y z) : OptRowLe x z := by
  cases x with
  | none => trivial
  | some a =>
    cases y with
    | none => exact False.elim h1
    | some b =>
      cases z with
      | none => exact False.elim h2
      | some c => intro j hj; exact (h1 j hj).trans (h2 j hj)

private theorem optRowLe_mergeOpt_left (acc : Option NRow6) (r : NRow6) :
    OptRowLe acc (mergeOpt acc r) := by
  cases acc with
  | none => trivial
  | some a =>
    intro j hj
    rw [NRow6.get_max a r hj]
    exact Nat.le_max_left _ _

private theorem optRowLe_mergeOpt_right (acc : Option NRow6) (r : NRow6) :
    OptRowLe (some r) (mergeOpt acc r) := by
  cases acc with
  | none => intro j _; exact le_rfl
  | some a =>
    intro j hj
    rw [NRow6.get_max a r hj]
    exact Nat.le_max_right _ _

private theorem foldBits6_mono (st : State6) (hiV notHi : Bits6) :
    ∀ (u : Nat) (s tmin : Bits6) (acc : Option NRow6),
      OptRowLe acc (foldBits6 st hiV notHi u s tmin acc)
  | 0, s, tmin, acc => by
    dsimp [foldBits6]
    split_ifs
    · exact optRowLe_mergeOpt_left acc _
    · exact optRowLe_refl acc
  | u + 1, s, tmin, acc => by
    dsimp [foldBits6]
    have h1 := foldBits6_mono st hiV notHi u s tmin acc
    split_ifs
    · exact optRowLe_trans h1 (foldBits6_mono st hiV notHi u _ _ _)
    · exact h1

/-- Any valid subset `S_t ⊆ hiV` whose `makeRow6` has an entry `> 8` is dominated by `foldBits6`. -/
private theorem foldBits6_ge_target (st : State6) (hiV notHi : Bits6) :
    ∀ (u : Nat) (_hu : u ≤ 6) (s tmin sT tT : Bits6) (acc : Option NRow6),
      (∀ i < u, s.get i = false) →
      (∀ i < u, sT.get i = true → hiV.get i = true) →
      (∀ i, u ≤ i → sT.get i = s.get i) →
      (∀ w, tT.get w = (tmin.get w || decide (∃ i < u, sT.get i = true ∧ (st.getLo i).get w = true))) →
      (makeRow6 sT (tT.and notHi)).anyGt8 = true →
      OptRowLe (some (makeRow6 sT (tT.and notHi))) (foldBits6 st hiV notHi u s tmin acc)
  | 0, _, s, tmin, sT, tT, acc, _, _, hseq, hteq, hgt => by
    have hs_eq : sT = s := (Bits6.ext_iff sT s).mpr (fun i _ => hseq i (Nat.zero_le _))
    have ht_eq : tT = tmin := (Bits6.ext_iff tT tmin).mpr (fun w _ => by simpa using hteq w)
    subst hs_eq ht_eq
    dsimp [foldBits6]
    simp only [hgt, ↓reduceIte]
    exact optRowLe_mergeOpt_right acc _
  | u + 1, hu, s, tmin, sT, tT, acc, hsclr, hsub, hseq, hteq, hgt => by
    dsimp [foldBits6]
    by_cases hsu : sT.get u = true
    · have hhiu : hiV.get u = true := hsub u (Nat.lt_succ_self u) hsu
      simp only [hhiu, ↓reduceIte]
      apply foldBits6_ge_target st hiV notHi u (by omega) (s.set u) (tmin.or (st.getLo u)) sT tT _
      · intro i hi
        rw [Bits6.get_set]
        have hne : i ≠ u := by omega
        simp [hne, hsclr i (by omega)]
      · intro i hi hsi; exact hsub i (by omega) hsi
      · intro i hi
        rw [Bits6.get_set]
        by_cases heq : i = u
        · rw [heq]; simp [show u < 6 by omega, hsu]
        · have hgtu : u + 1 ≤ i := by omega
          simp [heq, hseq i hgtu]
      · intro w
        rw [hteq w, Bits6.get_or]
        cases htw : tmin.get w <;> simp only [Bool.true_or, Bool.false_or]
        cases hlw : (st.getLo u).get w <;> simp only [Bool.true_or, Bool.false_or]
        · rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
          constructor
          · rintro ⟨i, hi, hsi, hli⟩
            have hne : i ≠ u := by rintro rfl; rw [hlw] at hli; exact absurd hli (by decide)
            exact ⟨i, by omega, hsi, hli⟩
          · rintro ⟨i, hi, hsi, hli⟩
            exact ⟨i, by omega, hsi, hli⟩
        · rw [decide_eq_true_iff]
          exact ⟨u, Nat.lt_succ_self u, hsu, hlw⟩
      · exact hgt
    · have hsuf : sT.get u = false := Bool.eq_false_iff.mpr hsu
      have h1 : OptRowLe (some (makeRow6 sT (tT.and notHi))) (foldBits6 st hiV notHi u s tmin acc) := by
        apply foldBits6_ge_target st hiV notHi u (by omega) s tmin sT tT acc
        · intro i hi; exact hsclr i (by omega)
        · intro i hi hsi; exact hsub i (by omega) hsi
        · intro i hi
          by_cases heq : i = u
          · rw [heq, hsuf, hsclr u (Nat.lt_succ_self u)]
          · exact hseq i (by omega)
        · intro w
          rw [hteq w]
          congr 1
          rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
          constructor
          · rintro ⟨i, hi, hsi, hli⟩
            have hne : i ≠ u := by rintro rfl; rw [hsuf] at hsi; exact absurd hsi (by decide)
            exact ⟨i, by omega, hsi, hli⟩
          · rintro ⟨i, hi, hsi, hli⟩
            exact ⟨i, by omega, hsi, hli⟩
        · exact hgt
      split_ifs
      · exact optRowLe_trans h1 (foldBits6_mono st hiV notHi u _ _ _)
      · exact h1

/-- Convert a `Finset (Fin k)` (`k ≤ 6`) to `Bits6`. -/
private def bitsOfFinset (k : ℕ) (S : Finset (Fin k)) : Bits6 :=
  ⟨if h : 0 < k then decide (⟨0, h⟩ ∈ S) else false,
   if h : 1 < k then decide (⟨1, h⟩ ∈ S) else false,
   if h : 2 < k then decide (⟨2, h⟩ ∈ S) else false,
   if h : 3 < k then decide (⟨3, h⟩ ∈ S) else false,
   if h : 4 < k then decide (⟨4, h⟩ ∈ S) else false,
   if h : 5 < k then decide (⟨5, h⟩ ∈ S) else false⟩

private theorem bitsOfFinset_get {k : ℕ} (hk : k ≤ 6) (S : Finset (Fin k)) (i : ℕ) :
    (bitsOfFinset k S).get i = if h : i < k then decide (⟨i, h⟩ ∈ S) else false := by
  by_cases hi : i < 6
  · interval_cases i <;> rfl
  · rw [Bits6.get_ge_six _ (by omega)]
    have hnk : ¬ i < k := by omega
    simp [hnk]

private theorem sum_range_bitsOfFinset {k : ℕ} (hk : k ≤ 6) (S : Finset (Fin k)) (j : Fin k) :
    (∑ i ∈ Finset.range (j.val + 1), if (bitsOfFinset k S).get i then (1 : ℤ) else 0) =
      ((S.filter (fun u => u.val ≤ j.val)).card : ℤ) := by
  let f : ℕ → ℤ := fun i => if h : i < k then (if ⟨i, h⟩ ∈ S ∧ i ≤ j.val then (1 : ℤ) else 0) else 0
  have hcard : ((S.filter (fun u => u.val ≤ j.val)).card : ℤ) = ∑ u : Fin k, f u.val := by
    have hfilt : S.filter (fun u => u.val ≤ j.val) =
        Finset.univ.filter (fun u : Fin k => u ∈ S ∧ u.val ≤ j.val) := by
      ext u; simp
    rw [hfilt, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro u _
    simp only [f, u.isLt, ↓reduceDIte, Fin.eta]
  rw [hcard, Fin.sum_univ_eq_sum_range f]
  symm
  rw [← Finset.sum_subset (Finset.range_mono (show j.val + 1 ≤ k by omega))]
  · apply Finset.sum_congr rfl
    intro i hi
    have hij : i ≤ j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hik : i < k := lt_of_le_of_lt hij j.isLt
    rw [bitsOfFinset_get hk S i]
    simp [f, hik, hij]
  · intro i hi hni
    have hik : i < k := Finset.mem_range.mp hi
    have hgt : ¬ i ≤ j.val := by
      rw [Finset.mem_range] at hni; omega
    simp [f, hik, hgt]

/-- Soundness of `maxOptRow6`: every vertex with a blowup Hall violation has `maxOptRow6 = some R`
with `((R - 8) · d) > 0`. -/
theorem maxOptRow6_sound {k : ℕ} (hk : k ≤ 6) (Q : OrientedGraph (Fin k)) [DecidableRel Q.adj]
    (st : State6) (hm : StateMatches6 k Q st) (n : Fin k → ℕ) (hanti : Antitone n)
    (v : Fin k) (hv : HasBlowupHallViolation Q n v) :
    ∃ R : NRow6, maxOptRow6 k st v.val = some R ∧
      0 < ∑ j : Fin k, ((R.get j.val : ℤ) - 8) * (dCoord n j : ℤ) := by
  rcases hv with ⟨S, hSsub, _, hlt⟩
  let T : Finset (Fin k) := S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr v)
  let sT : Bits6 := bitsOfFinset k S
  let hiV : Bits6 := st.getHi v.val
  let notHi : Bits6 := ((Bits6.fullK k).andNot hiV).clr v.val
  let tRaw : Bits6 :=
    ⟨decide (∃ i < (6 : Nat), sT.get i = true ∧ (st.getLo i).get 0 = true),
     decide (∃ i < (6 : Nat), sT.get i = true ∧ (st.getLo i).get 1 = true),
     decide (∃ i < (6 : Nat), sT.get i = true ∧ (st.getLo i).get 2 = true),
     decide (∃ i < (6 : Nat), sT.get i = true ∧ (st.getLo i).get 3 = true),
     decide (∃ i < (6 : Nat), sT.get i = true ∧ (st.getLo i).get 4 = true),
     decide (∃ i < (6 : Nat), sT.get i = true ∧ (st.getLo i).get 5 = true)⟩
  have htRaw_get : ∀ w, tRaw.get w = decide (∃ i < (6 : Nat), sT.get i = true ∧ (st.getLo i).get w = true) := by
    intro w
    by_cases hw : w < 6
    · interval_cases w <;> rfl
    · rw [Bits6.get_ge_six _ (by omega)]
      symm
      rw [decide_eq_false_iff_not]
      rintro ⟨i, _, _, hli⟩
      rw [Bits6.get_ge_six _ (by omega)] at hli
      exact absurd hli (by decide)
  let Tmin : Finset (Fin k) := Finset.univ.filter (fun w => (tRaw.and notHi).get w.val = true)
  have hTmin_bits : bitsOfFinset k Tmin = tRaw.and notHi := by
    rw [Bits6.ext_iff]
    intro w hw
    rw [bitsOfFinset_get hk Tmin w]
    by_cases hwk : w < k
    · simp [hwk, Tmin]
    · simp only [hwk, ↓reduceDIte]
      rw [Bits6.get_and, Bits6.get_clr]
      split_ifs
      · simp
      · rw [Bits6.get_andNot, Bits6.get_fullK hk, decide_eq_false hwk]; simp
  have hTmin_sub : Tmin ⊆ T := by
    intro w hw
    have hw_and : (tRaw.and notHi).get w.val = true := (Finset.mem_filter.mp hw).2
    rw [Bits6.get_and, Bool.and_eq_true] at hw_and
    rcases hw_and with ⟨hw_raw, hw_nh⟩
    rw [htRaw_get, decide_eq_true_iff] at hw_raw
    rcases hw_raw with ⟨i, _, hsi, hli⟩
    rw [bitsOfFinset_get hk S i] at hsi
    have hik : i < k := by
      by_contra h
      simp [h] at hsi
    simp only [hik, ↓reduceDIte, decide_eq_true_eq] at hsi
    let u : Fin k := ⟨i, hik⟩
    have huS : u ∈ S := hsi
    have hvu : Q.adj v u := Q.mem_outNbr.mp (hSsub huS)
    have huw : Q.adj u w := hm.1 u w hli
    have hw_ne_v : w ≠ v := by
      intro heq
      rw [heq] at hw_nh
      simp [notHi, Bits6.get_clr] at hw_nh
    have hnot_vw : ¬ Q.adj v w := by
      intro hvw
      have hhiw : hiV.get w.val = true := hm.2.1 v w hvw
      have hne_val : w.val ≠ v.val := fun h => hw_ne_v (Fin.ext h)
      simp [notHi, Bits6.get_clr, hne_val, Bits6.get_andNot, hhiw] at hw_nh
    refine Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_inter.mpr ⟨Q.mem_outNbr.mpr huw, ?_⟩⟩
    rw [mem_secondOutNbr]
    exact ⟨hw_ne_v, hnot_vw, u, hvu, huw⟩
  let r0 := makeRow6 sT (tRaw.and notHi)
  have hr0_pos : 0 < ∑ j : Fin k, ((r0.get j.val : ℤ) - 8) * (dCoord n j : ℤ) := by
    have hpos_ST : 0 < (∑ u ∈ S, (n u : ℤ)) - (∑ w ∈ T, (n w : ℤ)) := by
      rw [← Nat.cast_sum, ← Nat.cast_sum]
      exact Int.sub_pos.mpr (Int.ofNat_lt.mpr hlt)
    rw [sum_weight_sub_eq_sum_dCoord hanti S T] at hpos_ST
    refine lt_of_lt_of_le hpos_ST ?_
    apply Finset.sum_le_sum
    intro j _
    have hj6 : j.val < 6 := lt_of_lt_of_le j.isLt hk
    have hr0j : ((r0.get j.val : ℤ) - 8) =
        ((S.filter (fun u => u.val ≤ j.val)).card : ℤ) -
        ((Tmin.filter (fun w => w.val ≤ j.val)).card : ℤ) := by
      have hmr := makeRow6_int sT (tRaw.and notHi) hj6
      have ht_sum : (∑ i ∈ Finset.range (j.val + 1), if (tRaw.and notHi).get i then (1 : ℤ) else 0) =
          ((Tmin.filter (fun w => w.val ≤ j.val)).card : ℤ) := by
        rw [← hTmin_bits]
        exact sum_range_bitsOfFinset hk Tmin j
      rw [sum_range_bitsOfFinset hk S j, ht_sum] at hmr
      dsimp only [r0]
      omega
    rw [hr0j]
    have hcard_le : (Tmin.filter (fun w => w.val ≤ j.val)).card ≤
        (T.filter (fun w => w.val ≤ j.val)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ hTmin_sub)
    have hcard_le_z : ((Tmin.filter (fun w => w.val ≤ j.val)).card : ℤ) ≤
        ((T.filter (fun w => w.val ≤ j.val)).card : ℤ) := Int.ofNat_le.mpr hcard_le
    have hd_nn : (0 : ℤ) ≤ (dCoord n j : ℤ) := Int.natCast_nonneg _
    exact mul_le_mul_of_nonneg_right (by omega) hd_nn
  have hr0_gt8 : r0.anyGt8 = true := by
    rw [NRow6.anyGt8_iff]
    by_contra hnone
    push Not at hnone
    have hsum_le : ∑ j : Fin k, ((r0.get j.val : ℤ) - 8) * (dCoord n j : ℤ) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      have hj6 : j.val < 6 := lt_of_lt_of_le j.isLt hk
      have hle8 : r0.get j.val ≤ 8 := hnone j.val hj6
      exact mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
    omega
  have hdom : OptRowLe (some r0) (maxOptRow6 k st v.val) := by
    unfold maxOptRow6
    apply foldBits6_ge_target st hiV notHi 6 le_rfl Bits6.empty Bits6.empty sT tRaw none
    · intro i _; exact Bits6.get_empty i
    · intro i _ hsi
      rw [bitsOfFinset_get hk S i] at hsi
      have hik : i < k := by by_contra h; simp [h] at hsi
      simp only [hik, ↓reduceDIte, decide_eq_true_eq] at hsi
      exact hm.2.1 v ⟨i, hik⟩ (Q.mem_outNbr.mp (hSsub hsi))
    · intro i hi
      rw [Bits6.get_ge_six _ hi, Bits6.get_empty]
    · intro w
      rw [htRaw_get w, Bits6.get_empty, Bool.false_or]
    · exact hr0_gt8
  cases hmax : maxOptRow6 k st v.val with
  | none =>
    rw [hmax] at hdom
    exact False.elim hdom
  | some R =>
    rw [hmax] at hdom
    refine ⟨R, rfl, lt_of_lt_of_le hr0_pos ?_⟩
    apply Finset.sum_le_sum
    intro j _
    have hj6 : j.val < 6 := lt_of_lt_of_le j.isLt hk
    have hle : r0.get j.val ≤ R.get j.val := hdom j.val hj6
    exact mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)

/-- Soundness of `checkDualLoop` and `checkDualWeights`. -/
private theorem checkDualLoop_sound {k : ℕ} (hk : k ≤ 6) (Q : OrientedGraph (Fin k))
    [DecidableRel Q.adj] (st : State6) (hm : StateMatches6 k Q st)
    (n : Fin k → ℕ) (hanti : Antitone n)
    (Rfn : Fin k → NRow6)
    (hRmax : ∀ v : Fin k, maxOptRow6 k st v.val = some (Rfn v))
    (hRpos : ∀ v : Fin k, 0 < ∑ j : Fin k, (((Rfn v).get j.val : ℤ) - 8) * (dCoord n j : ℤ))
    (y : Nat → Nat) :
    ∀ (m : Nat) (_hm6 : m ≤ 6) (acc : NRow6) (ysum : Nat),
      (∀ j : Fin k, (acc.get j.val : ℤ) - 8 * (ysum : ℤ) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin k => m ≤ v.val),
          (y v.val : ℤ) * (((Rfn v).get j.val : ℤ) - 8)) →
      ysum = ∑ v ∈ Finset.univ.filter (fun v : Fin k => m ≤ v.val), y v.val →
      checkDualLoop k st y m acc ysum = true → False
  | 0, _, acc, ysum, hacc, hysum, hchk => by
    simp only [checkDualLoop, Bool.and_eq_true, decide_eq_true_eq, NRow6.leConst_iff] at hchk
    rcases hchk with ⟨hys_pos, hleB⟩
    have hfilt_univ : Finset.univ.filter (fun v : Fin k => 0 ≤ v.val) = Finset.univ := by
      ext v; simp
    rw [hfilt_univ] at hacc hysum
    have hsum_le : ∑ j : Fin k,
        (∑ v : Fin k, (y v.val : ℤ) * (((Rfn v).get j.val : ℤ) - 8)) * (dCoord n j : ℤ) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      have hle : acc.get j.val ≤ 8 * ysum := hleB j.val (lt_of_lt_of_le j.isLt hk)
      have hj_le : ∑ v : Fin k, (y v.val : ℤ) * (((Rfn v).get j.val : ℤ) - 8) ≤ 0 := by
        rw [← hacc j]; omega
      exact mul_nonpos_of_nonpos_of_nonneg hj_le (Int.natCast_nonneg _)
    have hsum_pos : 0 < ∑ v : Fin k,
        (y v.val : ℤ) * (∑ j : Fin k, (((Rfn v).get j.val : ℤ) - 8) * (dCoord n j : ℤ)) := by
      have hex : ∃ v : Fin k, 0 < y v.val := by
        by_contra hall
        push Not at hall
        have hzero : ∑ v : Fin k, y v.val = 0 :=
          Finset.sum_eq_zero (fun v _ => Nat.eq_zero_of_le_zero (hall v))
        omega
      rcases hex with ⟨v0, hv0⟩
      apply Finset.sum_pos'
      · intro v _
        exact mul_nonneg (Int.natCast_nonneg _) (le_of_lt (hRpos v))
      · exact ⟨v0, Finset.mem_univ v0, mul_pos (Int.natCast_pos.mpr hv0) (hRpos v0)⟩
    have hswap : ∑ j : Fin k,
        (∑ v : Fin k, (y v.val : ℤ) * (((Rfn v).get j.val : ℤ) - 8)) * (dCoord n j : ℤ) =
        ∑ v : Fin k,
          (y v.val : ℤ) * (∑ j : Fin k, (((Rfn v).get j.val : ℤ) - 8) * (dCoord n j : ℤ)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      apply Finset.sum_congr rfl; intro j _
      ring
    omega
  | v + 1, hm6, acc, ysum, hacc, hysum, hchk => by
    dsimp only [checkDualLoop] at hchk
    by_cases hyv : y v = 0
    · simp only [hyv, beq_self_eq_true, ↓reduceIte] at hchk
      apply checkDualLoop_sound hk Q st hm n hanti Rfn hRmax hRpos y v (by omega) acc ysum
      · intro j
        rw [hacc j]
        by_cases hvk : v < k
        · let vf : Fin k := ⟨v, hvk⟩
          have hsplit : Finset.univ.filter (fun w : Fin k => v ≤ w.val) =
              insert vf (Finset.univ.filter (fun w : Fin k => v + 1 ≤ w.val)) := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, vf]
            constructor
            · intro hle
              by_cases heq : w = ⟨v, hvk⟩
              · exact Or.inl heq
              · right; have : w.val ≠ v := fun h => heq (Fin.ext h); omega
            · rintro (rfl | hle)
              · exact le_rfl
              · omega
          have hnm : vf ∉ Finset.univ.filter (fun w : Fin k => v + 1 ≤ w.val) := by simp [vf]
          rw [hsplit, Finset.sum_insert hnm]
          simp [vf, hyv]
        · have heq : Finset.univ.filter (fun w : Fin k => v ≤ w.val) =
              Finset.univ.filter (fun w : Fin k => v + 1 ≤ w.val) := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := w.isLt; omega
          rw [heq]
      · rw [hysum]
        by_cases hvk : v < k
        · let vf : Fin k := ⟨v, hvk⟩
          have hsplit : Finset.univ.filter (fun w : Fin k => v ≤ w.val) =
              insert vf (Finset.univ.filter (fun w : Fin k => v + 1 ≤ w.val)) := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, vf]
            constructor
            · intro hle
              by_cases heq : w = ⟨v, hvk⟩
              · exact Or.inl heq
              · right; have : w.val ≠ v := fun h => heq (Fin.ext h); omega
            · rintro (rfl | hle)
              · exact le_rfl
              · omega
          have hnm : vf ∉ Finset.univ.filter (fun w : Fin k => v + 1 ≤ w.val) := by simp [vf]
          rw [hsplit, Finset.sum_insert hnm]
          simp [vf, hyv]
        · have heq : Finset.univ.filter (fun w : Fin k => v ≤ w.val) =
              Finset.univ.filter (fun w : Fin k => v + 1 ≤ w.val) := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := w.isLt; omega
          rw [heq]
      · exact hchk
    · have hbeq : (y v == 0) = false := beq_false_of_ne hyv
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases hvk : v < k
      · simp only [hvk, ↓reduceIte] at hchk
        let vf : Fin k := ⟨v, hvk⟩
        have hmv := hRmax vf
        dsimp [vf] at hmv
        rw [hmv] at hchk
        have hsplit : Finset.univ.filter (fun w : Fin k => v ≤ w.val) =
            insert vf (Finset.univ.filter (fun w : Fin k => v + 1 ≤ w.val)) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, vf]
          constructor
          · intro hle
            by_cases heq : w = ⟨v, hvk⟩
            · exact Or.inl heq
            · right; have : w.val ≠ v := fun h => heq (Fin.ext h); omega
          · rintro (rfl | hle)
            · exact le_rfl
            · omega
        have hnm : vf ∉ Finset.univ.filter (fun w : Fin k => v + 1 ≤ w.val) := by simp [vf]
        apply checkDualLoop_sound hk Q st hm n hanti Rfn hRmax hRpos y v (by omega)
          (acc.addScaled (y v) (Rfn vf)) (ysum + y v)
        · intro j
          rw [NRow6.get_addScaled acc (Rfn vf) (y v) (lt_of_lt_of_le j.isLt hk)]
          rw [hsplit, Finset.sum_insert hnm, ← hacc j]
          push_cast
          dsimp [vf]
          ring
        · rw [hsplit, Finset.sum_insert hnm, ← hysum]
          dsimp [vf]; omega
        · exact hchk
      · simp [hvk] at hchk

theorem checkDualWeights_sound {k : ℕ} (hk : k ≤ 6) (Q : OrientedGraph (Fin k))
    [DecidableRel Q.adj] (st : State6) (hm : StateMatches6 k Q st)
    (n : Fin k → ℕ) (hanti : Antitone n) (hV : ∀ i, HasBlowupHallViolation Q n i)
    (y0 y1 y2 y3 y4 y5 : Nat)
    (hchk : checkDualWeights k st y0 y1 y2 y3 y4 y5 = true) : False := by
  have hall : ∀ v : Fin k, ∃ R : NRow6, maxOptRow6 k st v.val = some R ∧
      0 < ∑ j : Fin k, ((R.get j.val : ℤ) - 8) * (dCoord n j : ℤ) :=
    fun v => maxOptRow6_sound hk Q st hm n hanti v (hV v)
  choose Rfn hRmax hRpos using hall
  unfold checkDualWeights at hchk
  apply checkDualLoop_sound hk Q st hm n hanti Rfn hRmax hRpos _ 6 le_rfl NRow6.zero 0
  · intro j
    have hempty : Finset.univ.filter (fun v : Fin k => 6 ≤ v.val) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := v.isLt; omega
    rw [hempty, Finset.sum_empty]
    have hj6 : j.val < 6 := lt_of_lt_of_le j.isLt hk
    have h0 : NRow6.zero.get j.val = 0 := by interval_cases j.val <;> rfl
    simp [h0]
  · have hempty : Finset.univ.filter (fun v : Fin k => 6 ≤ v.val) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := v.isLt; omega
    rw [hempty, Finset.sum_empty]
  · exact hchk

theorem checkDeadSC_sound {k : ℕ} (hk : k ≤ 6) (Q : OrientedGraph (Fin k))
    (hno : HasNoProperOutClosed Q) (st : State6) (hm : StateMatches6 k Q st) (cmask : Nat)
    (hchk : checkDeadSC k st cmask = true) : False := by
  unfold checkDeadSC at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff] at hchk
  rcases hchk with ⟨⟨hIn, hOut⟩, hCl⟩
  rw [all6_iff] at hCl
  set cb := Bits6.ofMask cmask with hcb_def
  let C : Finset (Fin k) := Finset.univ.filter (fun u => cb.get u.val = true)
  have hCne : C.Nonempty := by
    by_contra hempty
    apply hIn
    rw [all6_iff]
    intro u hu6
    by_cases huk : u < k
    · have hnot : ⟨u, huk⟩ ∉ C := fun h => hempty ⟨⟨u, huk⟩, h⟩
      have hf : cb.get u = false := Bool.eq_false_iff.mpr (by simpa [C] using hnot)
      simp [huk, hf]
    · simp [huk]
  have hClt : C.card < Fintype.card (Fin k) := by
    have hexOut : ∃ u : Fin k, u ∉ C := by
      by_contra hall
      push Not at hall
      apply hOut
      rw [all6_iff]
      intro u hu6
      by_cases huk : u < k
      · have hmem : ⟨u, huk⟩ ∈ C := hall ⟨u, huk⟩
        have ht : cb.get u = true := (Finset.mem_filter.mp hmem).2
        simp [huk, ht]
      · simp [huk]
    rcases hexOut with ⟨u0, hu0⟩
    have hss : C ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun heq => hu0 (heq ▸ Finset.mem_univ u0))
    simpa [Fintype.card_fin] using Finset.card_lt_card hss
  apply hno C hCne hClt
  intro u hu w hadj
  have hcu : cb.get u.val = true := (Finset.mem_filter.mp hu).2
  have hcl_u := hCl u.val (lt_of_lt_of_le u.isLt hk)
  simp only [u.isLt, decide_true, Bool.not_true, Bool.false_or, hcu] at hcl_u
  rw [Bits6.isEmpty_iff] at hcl_u
  have hhi_uw : (st.getHi u.val).get w.val = true := hm.2.1 u w hadj
  have hzero := hcl_u w.val
  rw [Bits6.get_andNot, hhi_uw, Bool.true_and, Bool.not_eq_false'] at hzero
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hzero⟩

private theorem q15Bits_spec (a b : Fin 6) :
    (q15Bits a.val).get b.val = true ↔ DzitsoevQ.adj a b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem q14Bits_spec (a b : Fin 6) :
    (q14Bits a.val).get b.val = true ↔ (delOneArc DzitsoevQ 0 5).adj a b := by
  fin_cases a <;> fin_cases b <;> decide

private theorem checkIso6_sound (Q T : OrientedGraph (Fin 6)) (st : State6)
    (hm : StateMatches6 6 Q st) (tgt : Nat → Bits6)
    (htgt : ∀ a b : Fin 6, (tgt a.val).get b.val = true ↔ T.adj a b)
    (p0 p1 p2 p3 p4 p5 : Nat)
    (hchk : checkIso6 st tgt p0 p1 p2 p3 p4 p5 = true) :
    Nonempty (Q.Iso T) := by
  unfold checkIso6 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hp5⟩, hbij_bits⟩,
    ⟨⟨⟨⟨⟨hf0, hf1⟩, hf2⟩, hf3⟩, hf4⟩, hf5⟩⟩, hadj⟩
  let pf : Fin 6 → Fin 6
    | ⟨0, _⟩ => ⟨p0, hp0⟩
    | ⟨1, _⟩ => ⟨p1, hp1⟩
    | ⟨2, _⟩ => ⟨p2, hp2⟩
    | ⟨3, _⟩ => ⟨p3, hp3⟩
    | ⟨4, _⟩ => ⟨p4, hp4⟩
    | ⟨5, _⟩ => ⟨p5, hp5⟩
  have hsurj : Function.Surjective pf := by
    intro y
    have hbit : ((((((Bits6.empty.set p0).set p1).set p2).set p3).set p4).set p5).get y.val = true := by
      rw [hbij_bits]
      fin_cases y <;> rfl
    simp only [Bits6.get_set, Bits6.get_empty] at hbit
    split_ifs at hbit with h5 h4 h3 h2 h1 h0
    · exact ⟨5, Fin.ext h5.1.symm⟩
    · exact ⟨4, Fin.ext h4.1.symm⟩
    · exact ⟨3, Fin.ext h3.1.symm⟩
    · exact ⟨2, Fin.ext h2.1.symm⟩
    · exact ⟨1, Fin.ext h1.1.symm⟩
    · exact ⟨0, Fin.ext h0.1.symm⟩
  have hbij : Function.Bijective pf := ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  refine ⟨⟨Equiv.ofBijective pf hbij, ?_⟩⟩
  intro a b
  rw [all6_iff] at hadj
  have hab_all := hadj a.val a.isLt
  rw [all6_iff] at hab_all
  have hab_eq := hab_all b.val b.isLt
  simp only [beq_iff_eq] at hab_eq
  have hpa : (match a.val with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4 | 5 => p5 | _ => 6) = (pf a).val := by
    fin_cases a <;> rfl
  have hpb : (match b.val with | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 | 4 => p4 | 5 => p5 | _ => 6) = (pf b).val := by
    fin_cases b <;> rfl
  rw [hpa, hpb] at hab_eq
  have hlo_eq_hi : st.getLo a.val = st.getHi a.val := by
    fin_cases a <;> dsimp [State6.getLo, State6.getHi] <;> assumption
  have hQ_iff : Q.adj a b ↔ (st.getLo a.val).get b.val = true := by
    constructor
    · intro h; rw [hlo_eq_hi]; exact hm.2.1 a b h
    · intro h; exact hm.1 a b h
  rw [hQ_iff, hab_eq, Equiv.ofBijective_apply, Equiv.ofBijective_apply, htgt (pf a) (pf b)]

/-- Soundness of `ForceOut(v, u)`: when `u` is the unique candidate out-neighbor of `v`,
`v → u` is forced, `u → v` is forbidden, and every `u → x` with `x ≤ u` is forbidden. -/
private theorem stateMatches6_forceOut {k : ℕ} (_hk : k ≤ 6) (Q : OrientedGraph (Fin k))
    [DecidableRel Q.adj] (st : State6) (hm : StateMatches6 k Q st)
    (n : Fin k → ℕ) (hanti : Antitone n) (hV : ∀ i, HasBlowupHallViolation Q n i)
    {v u : Fin k} (hvu_ne : v ≠ u)
    (hempty : ((st.getHi v.val).clr u.val).isEmpty = true) :
    StateMatches6 k Q (st.forceOutUpd v.val u.val) := by
  rw [Bits6.isEmpty_iff] at hempty
  have huniq : ∀ w : Fin k, Q.adj v w → w = u := by
    intro w hvw
    by_contra hne
    have hne_val : w.val ≠ u.val := fun h => hne (Fin.ext h)
    have hhi := hm.2.1 v w hvw
    have hclr := hempty w.val
    rw [Bits6.get_clr] at hclr
    simp only [hne_val, ↓reduceIte, hhi] at hclr
    exact absurd hclr (by decide)
  rcases hV v with ⟨S, hSsub, ⟨w0, hw0⟩, hlt⟩
  have hw0_eq : w0 = u := huniq w0 (Q.mem_outNbr.mp (hSsub hw0))
  have hvu : Q.adj v u := hw0_eq ▸ Q.mem_outNbr.mp (hSsub hw0)
  have hS_eq : S = {u} := by
    ext w
    simp only [Finset.mem_singleton]
    constructor
    · intro hw; exact huniq w (Q.mem_outNbr.mp (hSsub hw))
    · rintro rfl; exact hw0_eq ▸ hw0
  rw [hS_eq, Finset.sum_singleton] at hlt
  have hno_le : ∀ x : Fin k, x.val ≤ u.val → ¬ Q.adj u x := by
    intro x hxle hux
    have hx_ne_v : x ≠ v := fun heq => Q.asymm hvu (heq ▸ hux)
    have hnot_vx : ¬ Q.adj v x := fun hvx => Q.loopless u (huniq x hvx ▸ hux)
    have hx_mem : x ∈ ({u} : Finset (Fin k)).biUnion (fun z => Q.outNbr z ∩ Q.secondOutNbr v) := by
      refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_singleton_self u, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact Q.mem_outNbr.mpr hux
      · rw [mem_secondOutNbr]
        exact ⟨hx_ne_v, hnot_vx, u, hvu, hux⟩
    have hnx_lt : n x < n u :=
      lt_of_le_of_lt (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hx_mem) hlt
    have hnu_le : n u ≤ n x := hanti hxle
    omega
  rcases hm with ⟨hlo, hhi, hclr⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    simp only [State6.forceOutUpd, State6.getLo_setHi, State6.getLo_setLo] at hxy
    split_ifs at hxy with hxv
    · rw [Bits6.get_set] at hxy
      split_ifs at hxy with hyu
      · have hx : x = v := Fin.ext hxv.1
        have hy : y = u := Fin.ext hyu.1
        subst hx hy; exact hvu
      · rw [← hxv.1] at hxy; exact hlo x y hxy
    · exact hlo x y hxy
  · intro x y hxy
    simp only [State6.forceOutUpd, State6.getHi_setHi, State6.getHi_setLo]
    split_ifs with hxu
    · rw [Bits6.get_clrLe]
      split_ifs with hyle
      · exfalso
        have hx : x = u := Fin.ext hxu.1
        subst hx
        exact hno_le y hyle hxy
      · rw [Bits6.get_clr]
        split_ifs with hyv
        · exfalso
          have hx : x = u := Fin.ext hxu.1
          have hy : y = v := Fin.ext hyv
          subst hx hy
          exact Q.asymm hvu hxy
        · rw [← hxu.1]; exact hhi x y hxy
    · exact hhi x y hxy
  · intro a ha w hw
    simp only [State6.forceOutUpd, State6.getHi_setHi, State6.getHi_setLo,
               State6.getLo_setHi, State6.getLo_setLo]
    constructor
    · split_ifs with hau
      · rw [Bits6.get_clrLe]
        split_ifs
        · rfl
        · rw [Bits6.get_clr]
          split_ifs
          · rfl
          · rw [← hau.1]; exact (hclr a ha w hw).1
      · exact (hclr a ha w hw).1
    · split_ifs with hav
      · rw [Bits6.get_set]
        split_ifs with hwu
        · omega
        · rw [← hav.1]; exact (hclr a ha w hw).2
      · exact (hclr a ha w hw).2

/-- Main soundness theorem for `checkCert6`: any passing certificate on `k ∈ {2..6}` with no
nonempty proper out-closed subset and antitone Hall-violating weights proves `k = 6` and
`Q ≅ DzitsoevQ` or `Q ≅ delOneArc DzitsoevQ 0 5`. -/
theorem checkCert6_sound {k : ℕ} (hk2 : 2 ≤ k) (hk6 : k ≤ 6)
    (Q : OrientedGraph (Fin k)) [DecidableRel Q.adj]
    (hno : HasNoProperOutClosed Q)
    (n : Fin k → ℕ) (hanti : Antitone n) (hV : ∀ i, HasBlowupHallViolation Q n i) :
    ∀ (fuel : ℕ) (st : State6) (s : NStream),
      StateMatches6 k Q st →
      (checkCert6 k fuel st s).isSome = true →
      ∃ (hk : k = 6),
        Nonempty ((hk ▸ Q).Iso DzitsoevQ) ∨
        Nonempty ((hk ▸ Q).Iso (delOneArc DzitsoevQ 0 5))
  | 0, _, _, _, hchk => by simp [checkCert6] at hchk
  | fuel + 1, st, s, hm, hchk => by
    unfold checkCert6 at hchk
    cases hs : s.next with
    | none => rw [hs] at hchk; simp at hchk
    | some p =>
      rcases p with ⟨op, s1⟩
      rw [hs] at hchk
      dsimp only at hchk
      by_cases h0 : op < 36
      · simp only [h0, ↓reduceIte] at hchk
        split_ifs at hchk with hab_lt
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hab_lt
          let a : Fin k := ⟨op / 6, hab_lt.1⟩
          let b : Fin k := ⟨op % 6, hab_lt.2⟩
          cases hleft : checkCert6 k fuel (st.addArc a.val b.val) s1 with
          | none => rw [hleft] at hchk; simp at hchk
          | some s2 =>
            rw [hleft] at hchk
            by_cases hadj : Q.adj a b
            · exact checkCert6_sound hk2 hk6 Q hno n hanti hV fuel (st.addArc a.val b.val) s1
                (stateMatches6_addArc hk6 hm hadj) (by simp [hleft])
            · exact checkCert6_sound hk2 hk6 Q hno n hanti hV fuel (st.delArc a.val b.val) s2
                (stateMatches6_delArc hm hadj) hchk
        · simp at hchk
      simp only [h0, ↓reduceIte] at hchk
      by_cases h1 : op < 72
      · simp only [h1, ↓reduceIte] at hchk
        split_ifs at hchk with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
          rcases hcond with ⟨⟨⟨hv_lt, hu_lt⟩, hne⟩, hempty⟩
          let v : Fin k := ⟨(op - 36) / 6, hv_lt⟩
          let u : Fin k := ⟨(op - 36) % 6, hu_lt⟩
          have hvu_ne : v ≠ u := fun h => hne (congr_arg Fin.val h)
          exact checkCert6_sound hk2 hk6 Q hno n hanti hV fuel (st.forceOutUpd v.val u.val) s1
            (stateMatches6_forceOut hk6 Q st hm n hanti hV hvu_ne hempty) hchk
        · simp at hchk
      simp only [h1, ↓reduceIte] at hchk
      by_cases h2 : op < 108
      · simp only [h2, ↓reduceIte] at hchk
        split_ifs at hchk with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
          rcases hcond with ⟨⟨⟨hu_lt, hv_lt⟩, hne⟩, hall⟩
          rw [all6_iff] at hall
          let u : Fin k := ⟨(op - 72) / 6, hu_lt⟩
          let v : Fin k := ⟨(op - 72) % 6, hv_lt⟩
          have huv_ne : u ≠ v := fun h => hne (congr_arg Fin.val h)
          have huv : Q.adj u v := by
            by_contra hnuv
            let C : Finset (Fin k) := Finset.univ.erase v
            have hCne : C.Nonempty := ⟨u, Finset.mem_erase.mpr ⟨huv_ne, Finset.mem_univ u⟩⟩
            have hClt : C.card < Fintype.card (Fin k) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
              omega
            apply hno C hCne hClt
            intro a _ b hab
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ b⟩
            rintro rfl
            by_cases hau : a = u
            · subst hau; exact hnuv hab
            · have ha_cond := hall a.val (lt_of_lt_of_le a.isLt hk6)
              have hne_au : a.val ≠ (op - 72) / 6 := fun h => hau (Fin.ext h)
              have hhi_av : (st.getHi a.val).get ((op - 72) % 6) = true := hm.2.1 a v hab
              simp [a.isLt, hne_au, hhi_av] at ha_cond
          exact checkCert6_sound hk2 hk6 Q hno n hanti hV fuel (st.addArc u.val v.val) s1
            (stateMatches6_addArc hk6 hm huv) hchk
        · simp at hchk
      simp only [h2, ↓reduceIte] at hchk
      by_cases h3 : op < 144
      · simp only [h3, ↓reduceIte] at hchk
        exfalso
        split_ifs at hchk with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
          rcases hcond with ⟨⟨⟨ha_lt, hb_lt⟩, hlo⟩, hnhi⟩
          have hhi := hm.2.1 ⟨(op - 108) / 6, ha_lt⟩ ⟨(op - 108) % 6, hb_lt⟩
            (hm.1 ⟨(op - 108) / 6, ha_lt⟩ ⟨(op - 108) % 6, hb_lt⟩ hlo)
          rw [hnhi] at hhi; exact absurd hhi (by decide)
        · simp at hchk
      simp only [h3, ↓reduceIte] at hchk
      by_cases h4 : op < 150
      · simp only [h4, ↓reduceIte] at hchk
        exfalso
        split_ifs at hchk with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨hv_lt, hempty⟩
          rw [Bits6.isEmpty_iff] at hempty
          let v : Fin k := ⟨op - 144, hv_lt⟩
          rcases hV v with ⟨S, hSsub, ⟨w, hwS⟩, _⟩
          have hhi := hm.2.1 v w (Q.mem_outNbr.mp (hSsub hwS))
          rw [hempty w.val] at hhi; exact absurd hhi (by decide)
        · simp at hchk
      simp only [h4, ↓reduceIte] at hchk
      by_cases h5 : op < 156
      · simp only [h5, ↓reduceIte] at hchk
        exfalso
        split_ifs at hchk with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨hv_lt, hall⟩
          rw [all6_iff] at hall
          let v : Fin k := ⟨op - 150, hv_lt⟩
          let C : Finset (Fin k) := Finset.univ.erase v
          have hCne : C.Nonempty := by
            have hcard : 0 < C.card := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
              omega
            exact Finset.card_pos.mp hcard
          have hClt : C.card < Fintype.card (Fin k) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
            omega
          apply hno C hCne hClt
          intro a _ b hab
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ b⟩
          rintro rfl
          have ha_cond := hall a.val (lt_of_lt_of_le a.isLt hk6)
          have hhi : (st.getHi a.val).get (op - 150) = true := hm.2.1 a v hab
          simp [a.isLt, hhi] at ha_cond
        · simp at hchk
      simp only [h5, ↓reduceIte] at hchk
      by_cases h6 : op < 162
      · simp only [h6, ↓reduceIte] at hchk
        exfalso
        split_ifs at hchk with hcond
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨hv_lt, hnone⟩
          obtain ⟨R, hsome, _⟩ := maxOptRow6_sound hk6 Q st hm n hanti ⟨op - 156, hv_lt⟩ (hV ⟨op - 156, hv_lt⟩)
          rw [hsome] at hnone; simp at hnone
        · simp at hchk
      simp only [h6, ↓reduceIte] at hchk
      by_cases h7 : op < 225
      · simp only [h7, ↓reduceIte] at hchk
        exfalso
        set mb := Bits6.ofMask (op - 162 + 1)
        by_cases hdual : checkDualWeights k st
            (if mb.b0 then 1 else 0) (if mb.b1 then 1 else 0)
            (if mb.b2 then 1 else 0) (if mb.b3 then 1 else 0)
            (if mb.b4 then 1 else 0) (if mb.b5 then 1 else 0) = true
        · exact checkDualWeights_sound hk6 Q st hm n hanti hV _ _ _ _ _ _ hdual
        · simp only [hdual] at hchk
          simp at hchk
      simp only [h7, ↓reduceIte] at hchk
      by_cases h8 : op = 225
      · simp only [beq_iff_eq, h8, ↓reduceIte] at hchk
        exfalso
        cases hs1 : s1.next with
        | none => rw [hs1] at hchk; simp at hchk
        | some p1 =>
          rcases p1 with ⟨cmask, s2⟩
          rw [hs1] at hchk
          dsimp only at hchk
          by_cases hsc : checkDeadSC k st cmask = true
          · exact checkDeadSC_sound hk6 Q hno st hm cmask hsc
          · simp only [hsc] at hchk; simp at hchk
      simp only [beq_iff_eq, h8, ↓reduceIte] at hchk
      by_cases h9 : op = 226
      · simp only [h9, ↓reduceIte] at hchk
        exfalso
        cases hs1 : s1.next6 with
        | none => rw [hs1] at hchk; simp at hchk
        | some t =>
          rcases t with ⟨y0, y1, y2, y3, y4, y5, s2⟩
          rw [hs1] at hchk
          dsimp only at hchk
          by_cases hdual : checkDualWeights k st y0 y1 y2 y3 y4 y5 = true
          · exact checkDualWeights_sound hk6 Q st hm n hanti hV y0 y1 y2 y3 y4 y5 hdual
          · simp only [hdual] at hchk; simp at hchk
      simp only [h9, ↓reduceIte] at hchk
      by_cases h10 : op = 227
      · simp only [h10, ↓reduceIte] at hchk
        cases hs1 : s1.next6 with
        | none => rw [hs1] at hchk; simp at hchk
        | some t =>
          rcases t with ⟨p0, p1, p2, p3, p4, p5, s2⟩
          rw [hs1] at hchk
          dsimp only at hchk
          by_cases hiso : (k == 6 && checkIso6 st q15Bits p0 p1 p2 p3 p4 p5) = true
          · simp only [Bool.and_eq_true, beq_iff_eq] at hiso
            rcases hiso with ⟨hk_eq, hiso'⟩
            subst hk_eq
            exact ⟨rfl, Or.inl (checkIso6_sound Q DzitsoevQ st hm q15Bits q15Bits_spec p0 p1 p2 p3 p4 p5 hiso')⟩
          · simp only [hiso] at hchk; simp at hchk
      simp only [h10, ↓reduceIte] at hchk
      by_cases h11 : op = 228
      · simp only [h11, ↓reduceIte] at hchk
        cases hs1 : s1.next6 with
        | none => rw [hs1] at hchk; simp at hchk
        | some t =>
          rcases t with ⟨p0, p1, p2, p3, p4, p5, s2⟩
          rw [hs1] at hchk
          dsimp only at hchk
          by_cases hiso : (k == 6 && checkIso6 st q14Bits p0 p1 p2 p3 p4 p5) = true
          · simp only [Bool.and_eq_true, beq_iff_eq] at hiso
            rcases hiso with ⟨hk_eq, hiso'⟩
            subst hk_eq
            exact ⟨rfl, Or.inr (checkIso6_sound Q (delOneArc DzitsoevQ 0 5) st hm q14Bits q14Bits_spec p0 p1 p2 p3 p4 p5 hiso')⟩
          · simp only [hiso] at hchk; simp at hchk
      simp only [h11, ↓reduceIte] at hchk
      simp at hchk

end Soundness

end SeymourSNC
