/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import SeymourSNC.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Tactic
import SeymourSNC.StrongSeymourAndZeroSlack

/-!
# Blowup Hall Equivalence, Pure-`Nat` Unbounded Farkas Checker, and Orbit-Stabilizer Completeness

General pure-kernel verification engine for Theorem 2.5 of the companion paper (`seymour-second-neighborhood`):

1. **Blowup Constructions & Exact Hall Equivalence (`emptyBlowup`, `ttBlowup`):**
   Proves for EVERY finite oriented graph `Q` and EVERY positive weight vector `n : I → ℕ` that
   BOTH `emptyBlowup Q n` and `ttBlowup Q n` lack a strong Seymour vertex iff every vertex
   `i ∈ V(Q)` admits a Hall-violating subset `S ⊆ N_Q^+(i)` with
   `∑_{w ∈ N_Q^+(S) ∩ N_Q^{++}(i)} n w < ∑_{u ∈ S} n u`.
2. **Pure-`Nat` Unbounded Farkas & LP-Dual Certificate Engine (`FarkasTree`):**
   Verifies arbitrary-depth branching certificate trees over `Nat` bitmasks whose leaves are
   either sinks (`outMask i = 0`), unbounded Farkas duals (`y^T V ≤ 0, y ≥ 0, ∑ y > 0`), or
   exact integer LP lower-bound duals (`V^T y + s ≤ D · 1, ∑ y + ∑ s ≥ D · B`), with zero
   floating-point arithmetic and zero upper bound on `∑ n`.
3. **Pure-Kernel Orbit-Stabilizer Tournament Completeness (`tour_orbit_completeness`):**
   Using the isomorphism-invariant vertex signature `(outDeg(v), ∑_{u ∈ N^+(v)} outDeg(u))`
   and signature-preserving backtracking permutations `matchPerms`, certifies that a list of
   `m` pairwise non-isomorphic `k`-tournaments whose orbit sizes `k! / |Stab(T_i)|` sum to
   `2^(k(k-1)/2)` covers EVERY labeled `k`-tournament up to isomorphism.
-/

@[expose] public section

namespace SeymourSNC

open Finset OrientedGraph

/-! ## Section 1: Empty-Fiber & Transitive-Tournament Blowups + Exact Hall Equivalence -/

section BlowupTheory

variable {I J : Type*}

/-- Empty-fiber (independent-set) blowup $Q[\mathbf{n}]$ on $\Sigma_{i \in I} \mathrm{Fin}(n_i)$. -/
def emptyBlowup (Q : OrientedGraph I) (n : I → ℕ) : OrientedGraph (Σ i : I, Fin (n i)) where
  adj a b := Q.adj a.1 b.1
  loopless a := Q.loopless a.1
  asymm h := Q.asymm h

instance emptyBlowupDecidableRel (Q : OrientedGraph I) [DecidableRel Q.adj] (n : I → ℕ) :
    DecidableRel (emptyBlowup Q n).adj :=
  fun a b => inferInstanceAs (Decidable (Q.adj a.1 b.1))

/-- Transitive-tournament blowup $Q[TT_{n_0}, \dots, TT_{n_{k-1}}]$ on $\Sigma_{i \in I} \mathrm{Fin}(n_i)$,
orienting internal arcs $x \to y$ whenever $x < y$ (so $n_i - 1$ is the internal sink of fiber $i$). -/
theorem ttBlowup_asymm (Q : OrientedGraph I) (n : I → ℕ)
    {a b : Σ i : I, Fin (n i)}
    (h1 : Q.adj a.1 b.1 ∨ ∃ h : a.1 = b.1, a.2.val < (h ▸ b.2).val)
    (h2 : Q.adj b.1 a.1 ∨ ∃ h : b.1 = a.1, b.2.val < (h ▸ a.2).val) : False := by
  rcases h1 with hQ1 | ⟨heq1, hlt1⟩
  · rcases h2 with hQ2 | ⟨heq2, _⟩
    · exact Q.asymm hQ1 hQ2
    · rw [heq2] at hQ1; exact Q.loopless a.1 hQ1
  · rcases h2 with hQ2 | ⟨heq2, hlt2⟩
    · rw [heq1] at hQ2; exact Q.loopless b.1 hQ2
    · rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩
      dsimp at heq1 heq2 hlt1 hlt2
      subst heq1
      exact lt_asymm hlt1 hlt2

def ttBlowup (Q : OrientedGraph I) (n : I → ℕ) : OrientedGraph (Σ i : I, Fin (n i)) where
  adj a b := Q.adj a.1 b.1 ∨ ∃ h : a.1 = b.1, a.2.val < (h ▸ b.2).val
  loopless a h := Or.elim h (Q.loopless a.1) (fun h1 => Exists.elim h1 fun _ hlt => Nat.lt_irrefl _ hlt)
  asymm := ttBlowup_asymm Q n

instance ttBlowupDecidableRel [DecidableEq I] (Q : OrientedGraph I) [DecidableRel Q.adj] (n : I → ℕ) :
    DecidableRel (ttBlowup Q n).adj := fun a b =>
  if hQ : Q.adj a.1 b.1 then isTrue (Or.inl hQ)
  else if heq : a.1 = b.1 then
    if hlt : a.2.val < (heq ▸ b.2).val then isTrue (Or.inr ⟨heq, hlt⟩)
    else isFalse (fun h => Or.elim h hQ (fun ⟨_, h'⟩ => hlt h'))
  else isFalse (fun h => Or.elim h hQ (fun ⟨h', _⟩ => heq h'))

variable [Fintype I] [DecidableEq I]

/-- A vertex `i ∈ V(Q)` has a weighted blowup Hall violation at weights `n` if some nonempty
`S ⊆ N_Q^+(i)` has strictly more total weight than the set of vertices in `N_Q^{++}(i)`
that receive an arc from at least one vertex of `S`. -/
def HasBlowupHallViolation (Q : OrientedGraph I) [DecidableRel Q.adj] (n : I → ℕ) (i : I) : Prop :=
  ∃ S : Finset I, S ⊆ Q.outNbr i ∧ S.Nonempty ∧
    ∑ w ∈ S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr i), n w < ∑ u ∈ S, n u

omit [DecidableEq I] in
private theorem outNbr_emptyBlowup (Q : OrientedGraph I) [DecidableRel Q.adj]
    (n : I → ℕ) (i : I) (x : Fin (n i)) :
    (emptyBlowup Q n).outNbr ⟨i, x⟩ = (Q.outNbr i).sigma (fun _ => Finset.univ) := by
  ext ⟨j, y⟩
  rw [mem_outNbr, mem_sigma]
  simp only [mem_outNbr, mem_univ, and_true]
  rfl

private theorem secondOutNbr_emptyBlowup (Q : OrientedGraph I) [DecidableRel Q.adj]
    (n : I → ℕ) (hn : ∀ j, 1 ≤ n j) (i : I) (x : Fin (n i)) :
    (emptyBlowup Q n).secondOutNbr ⟨i, x⟩ = (Q.secondOutNbr i).sigma (fun _ => Finset.univ) := by
  ext ⟨j, y⟩
  rw [mem_secondOutNbr, mem_sigma]
  simp only [mem_secondOutNbr, mem_univ, and_true]
  constructor
  · rintro ⟨_, hna, ⟨u, _⟩, h1, h2⟩
    have h1' : Q.adj i u := h1
    have h2' : Q.adj u j := h2
    have hne : j ≠ i := fun hEq => Q.asymm h1' (hEq ▸ h2')
    exact ⟨hne, hna, u, h1', h2'⟩
  · rintro ⟨hne, hna, u, h1, h2⟩
    exact ⟨fun h => hne (congr_arg Sigma.fst h), hna, ⟨u, ⟨0, hn u⟩⟩, h1, h2⟩

private theorem secondOutNbr_ttBlowup (Q : OrientedGraph I) [DecidableRel Q.adj]
    (n : I → ℕ) (hn : ∀ j, 1 ≤ n j) (i : I) (x : Fin (n i)) :
    (ttBlowup Q n).secondOutNbr ⟨i, x⟩ = (Q.secondOutNbr i).sigma (fun _ => Finset.univ) := by
  ext ⟨j, y⟩
  rw [mem_secondOutNbr, mem_sigma]
  simp only [mem_secondOutNbr, mem_univ, and_true]
  constructor
  · rintro ⟨_, hna, ⟨u, z⟩, h1, h2⟩
    have hnaQ : ¬ Q.adj i j := fun h => hna (Or.inl h)
    rcases h1 with hQ1 | ⟨heq1, hlt1⟩
    · rcases h2 with hQ2 | ⟨heq2, _⟩
      · have hne : j ≠ i := fun hEq => Q.asymm hQ1 (hEq ▸ hQ2)
        exact ⟨hne, hnaQ, u, hQ1, hQ2⟩
      · dsimp at heq2; subst heq2; exact absurd hQ1 hnaQ
    · dsimp at heq1; subst heq1
      rcases h2 with hQ2 | ⟨heq2, hlt2⟩
      · exact absurd hQ2 hnaQ
      · dsimp at heq2 hlt1 hlt2; subst heq2
        exact absurd (Or.inr ⟨rfl, lt_trans hlt1 hlt2⟩) hna
  · rintro ⟨hne, hnaQ, u, h1, h2⟩
    refine ⟨fun h => hne (congr_arg Sigma.fst h), ?_,
      ⟨u, ⟨0, hn u⟩⟩, Or.inl h1, Or.inl h2⟩
    rintro (hQ | ⟨heq, _⟩)
    · exact hnaQ hQ
    · exact hne heq.symm

/-- Exact Hall characterization of strong Seymour vertices in `emptyBlowup Q n`. -/
theorem emptyBlowup_isStrongSeymourVertex_iff (Q : OrientedGraph I) [DecidableRel Q.adj]
    (n : I → ℕ) (hn : ∀ j, 1 ≤ n j) (i : I) (x : Fin (n i)) :
    (emptyBlowup Q n).IsStrongSeymourVertex ⟨i, x⟩ ↔ ¬ HasBlowupHallViolation Q n i := by
  rw [(emptyBlowup Q n).isStrongSeymourVertex_iff_hall ⟨i, x⟩]
  rw [outNbr_emptyBlowup, secondOutNbr_emptyBlowup Q n hn]
  unfold HasBlowupHallViolation
  push Not
  constructor
  · intro hHall S hSsub _
    let U : Finset (Σ j : I, Fin (n j)) := S.sigma (fun _ => Finset.univ)
    have hUsub : U ⊆ (Q.outNbr i).sigma (fun _ => Finset.univ) := by
      intro ⟨u, y⟩ huy
      exact Finset.mem_sigma.mpr ⟨hSsub (Finset.mem_sigma.mp huy).1, Finset.mem_univ y⟩
    have hUcard : U.card = ∑ u ∈ S, n u := by
      simp [U, Finset.card_sigma]
    have hbi_sub : U.biUnion (fun a => (emptyBlowup Q n).outNbr a ∩ (Q.secondOutNbr i).sigma (fun _ => Finset.univ)) ⊆
        (S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr i)).sigma (fun _ => Finset.univ) := by
      intro ⟨w, z⟩ hw
      rcases Finset.mem_biUnion.mp hw with ⟨⟨u, y⟩, huy, hmem⟩
      have huS : u ∈ S := (Finset.mem_sigma.mp huy).1
      have ⟨h1, h2⟩ := Finset.mem_inter.mp hmem
      have huw : Q.adj u w := (emptyBlowup Q n).mem_outNbr.mp h1
      have hw2 : w ∈ Q.secondOutNbr i := (Finset.mem_sigma.mp h2).1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_inter.mpr ⟨Q.mem_outNbr.mpr huw, hw2⟩⟩, Finset.mem_univ z⟩
    have hle := (hHall U hUsub).trans (Finset.card_le_card hbi_sub)
    rw [hUcard, Finset.card_sigma] at hle
    simpa using hle
  · intro hNoV U hUsub
    let S : Finset I := U.image Sigma.fst
    by_cases hSne : S.Nonempty
    · have hSsub : S ⊆ Q.outNbr i := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨a, haU, rfl⟩
        exact (Finset.mem_sigma.mp (hUsub haU)).1
      have hU_le_S : U.card ≤ ∑ u ∈ S, n u := by
        have hsub : U ⊆ S.sigma (fun _ => Finset.univ) := by
          intro ⟨u, y⟩ huy
          exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨⟨u, y⟩, huy, rfl⟩, Finset.mem_univ y⟩
        calc U.card ≤ (S.sigma (fun _ => Finset.univ)).card := Finset.card_le_card hsub
          _ = ∑ u ∈ S, n u := by simp [Finset.card_sigma]
      have hbi_eq : (S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr i)).sigma (fun _ => Finset.univ) ⊆
          U.biUnion (fun a => (emptyBlowup Q n).outNbr a ∩ (Q.secondOutNbr i).sigma (fun _ => Finset.univ)) := by
        intro ⟨w, z⟩ hw
        have hw1 : w ∈ S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr i) := (Finset.mem_sigma.mp hw).1
        rcases Finset.mem_biUnion.mp hw1 with ⟨u, huS, hmem⟩
        rcases Finset.mem_image.mp huS with ⟨⟨u', y⟩, huyU, huEq⟩
        dsimp at huEq; subst huEq
        have ⟨huw, hw2⟩ := Finset.mem_inter.mp hmem
        refine Finset.mem_biUnion.mpr ⟨⟨u', y⟩, huyU, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · exact (emptyBlowup Q n).mem_outNbr.mpr (Q.mem_outNbr.mp huw)
        · exact Finset.mem_sigma.mpr ⟨hw2, Finset.mem_univ z⟩
      calc U.card ≤ ∑ u ∈ S, n u := hU_le_S
        _ ≤ ∑ w ∈ S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr i), n w := hNoV S hSsub hSne
        _ = ((S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr i)).sigma (fun _ => Finset.univ)).card := by
            simp [Finset.card_sigma]
        _ ≤ (U.biUnion (fun a => (emptyBlowup Q n).outNbr a ∩ (Q.secondOutNbr i).sigma (fun _ => Finset.univ))).card :=
            Finset.card_le_card hbi_eq
    · have hUempty : U = ∅ := by
        rw [Finset.not_nonempty_iff_eq_empty] at hSne
        exact Finset.image_eq_empty.mp hSne
      subst hUempty; simp

/-- Exact Hall characterization of strong Seymour existence in `emptyBlowup Q n`. -/
theorem emptyBlowup_exists_strong_iff (Q : OrientedGraph I) [DecidableRel Q.adj]
    (n : I → ℕ) (hn : ∀ j, 1 ≤ n j) :
    (∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ↔ ∃ i : I, ¬ HasBlowupHallViolation Q n i := by
  constructor
  · rintro ⟨⟨i, x⟩, hx⟩
    exact ⟨i, (emptyBlowup_isStrongSeymourVertex_iff Q n hn i x).mp hx⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨i, ⟨0, hn i⟩⟩, (emptyBlowup_isStrongSeymourVertex_iff Q n hn i ⟨0, hn i⟩).mpr hi⟩

/-- Exact Hall characterization of strong Seymour existence in `ttBlowup Q n`. -/
theorem ttBlowup_exists_strong_iff (Q : OrientedGraph I) [DecidableRel Q.adj]
    (n : I → ℕ) (hn : ∀ j, 1 ≤ n j) :
    (∃ v, (ttBlowup Q n).IsStrongSeymourVertex v) ↔ ∃ i : I, ¬ HasBlowupHallViolation Q n i := by
  constructor
  · rintro ⟨⟨i, x⟩, hx⟩
    refine ⟨i, (emptyBlowup_isStrongSeymourVertex_iff Q n hn i x).mp ?_⟩
    rcases hx with ⟨f, hinj, hmap⟩
    have hsub : (emptyBlowup Q n).outNbr ⟨i, x⟩ ⊆ (ttBlowup Q n).outNbr ⟨i, x⟩ := by
      intro a ha; exact (ttBlowup Q n).mem_outNbr.mpr (Or.inl ((emptyBlowup Q n).mem_outNbr.mp ha))
    refine ⟨f, hinj.mono (by exact_mod_cast hsub), ?_⟩
    intro a ha
    have ⟨hf2, hadj⟩ := hmap a (hsub ha)
    rw [secondOutNbr_ttBlowup Q n hn, ← secondOutNbr_emptyBlowup Q n hn] at hf2
    refine ⟨hf2, ?_⟩
    rcases hadj with hQ | ⟨heq, _⟩
    · exact hQ
    · exfalso
      have ha1 : a.1 ∈ Q.outNbr i := (Finset.mem_sigma.mp (outNbr_emptyBlowup Q n i x ▸ ha)).1
      have hf1 : (f a).1 ∈ Q.secondOutNbr i :=
        (Finset.mem_sigma.mp (secondOutNbr_emptyBlowup Q n hn i x ▸ hf2)).1
      rw [← heq] at hf1
      exact (Finset.disjoint_left.mp (Q.disjoint_outNbr_secondOutNbr i)) ha1 hf1
  · rintro ⟨i, hi⟩
    let x : Fin (n i) := ⟨n i - 1, by have := hn i; omega⟩
    have hstr := (emptyBlowup_isStrongSeymourVertex_iff Q n hn i x).mpr hi
    refine ⟨⟨i, x⟩, ?_⟩
    rcases hstr with ⟨f, hinj, hmap⟩
    have hout_eq : (ttBlowup Q n).outNbr ⟨i, x⟩ = (emptyBlowup Q n).outNbr ⟨i, x⟩ := by
      ext ⟨j, y⟩
      rw [mem_outNbr, mem_outNbr]
      change (Q.adj i j ∨ ∃ h : i = j, x.val < (h ▸ y).val) ↔ Q.adj i j
      constructor
      · rintro (hQ | ⟨heq, hlt⟩)
        · exact hQ
        · subst heq; have hy := y.isLt; dsimp [x] at hlt; omega
      · intro hQ; exact Or.inl hQ
    refine ⟨f, by rwa [hout_eq], ?_⟩
    intro a ha
    rw [hout_eq] at ha
    have ⟨hf2, hadj⟩ := hmap a ha
    rw [secondOutNbr_ttBlowup Q n hn, ← secondOutNbr_emptyBlowup Q n hn]
    exact ⟨hf2, Or.inl hadj⟩

/-- Blowup Hall violations are invariant under graph isomorphism of the quotient `Q`. -/
theorem blowup_hallViolation_iso_iff [Fintype J] [DecidableEq J]
    {Q₁ : OrientedGraph I} {Q₂ : OrientedGraph J}
    [DecidableRel Q₁.adj] [DecidableRel Q₂.adj]
    (e : Q₁.Iso Q₂) (n : I → ℕ) (i : I) :
    HasBlowupHallViolation Q₁ n i ↔
      HasBlowupHallViolation Q₂ (fun j => n (e.toEquiv.symm j)) (e.toEquiv i) := by
  unfold HasBlowupHallViolation
  constructor
  · rintro ⟨S, hSsub, hSne, hlt⟩
    let S' : Finset J := S.map e.toEquiv.toEmbedding
    refine ⟨S', ?_, hSne.map, ?_⟩
    · rw [e.map_outNbr]; exact Finset.map_subset_map.mpr hSsub
    · have hsumS : ∑ u ∈ S', n (e.toEquiv.symm u) = ∑ u ∈ S, n u := by
        simp [S']
      have hbi : S'.biUnion (fun u => Q₂.outNbr u ∩ Q₂.secondOutNbr (e.toEquiv i)) =
          (S.biUnion (fun u => Q₁.outNbr u ∩ Q₁.secondOutNbr i)).map e.toEquiv.toEmbedding := by
        ext w
        simp only [S', mem_biUnion, mem_map, Equiv.toEmbedding_apply, mem_inter]
        constructor
        · rintro ⟨u', ⟨u, huS, rfl⟩, hu'w, hw2⟩
          rw [e.map_outNbr] at hu'w
          rw [e.map_secondOutNbr] at hw2
          rcases Finset.mem_map.mp hu'w with ⟨w₁, hw₁, hw₁Eq⟩
          rcases Finset.mem_map.mp hw2 with ⟨w₂, hw₂, hw₂Eq⟩
          have hwEq : w₁ = w₂ := e.toEquiv.injective (hw₁Eq.trans hw₂Eq.symm)
          subst hwEq
          exact ⟨w₁, ⟨u, huS, hw₁, hw₂⟩, hw₁Eq⟩
        · rintro ⟨w₁, ⟨u, huS, hw₁, hw₂⟩, rfl⟩
          refine ⟨e.toEquiv u, ⟨u, huS, rfl⟩, ?_, ?_⟩
          · rw [e.map_outNbr]; exact Finset.mem_map.mpr ⟨w₁, hw₁, rfl⟩
          · rw [e.map_secondOutNbr]; exact Finset.mem_map.mpr ⟨w₁, hw₂, rfl⟩
      rw [hsumS, hbi, Finset.sum_map]
      simpa using hlt
  · rintro ⟨S', hS'sub, hS'ne, hlt⟩
    let S : Finset I := S'.map e.toEquiv.symm.toEmbedding
    refine ⟨S, ?_, hS'ne.map, ?_⟩
    · intro u hu
      rcases Finset.mem_map.mp hu with ⟨u', hu', rfl⟩
      have hu'out : u' ∈ Q₂.outNbr (e.toEquiv i) := hS'sub hu'
      rw [e.map_outNbr] at hu'out
      rcases Finset.mem_map.mp hu'out with ⟨u₁, hu₁, hu₁Eq⟩
      have hEq : e.toEquiv.symm u' = u₁ := by
        have : e.toEquiv u₁ = u' := hu₁Eq
        rw [← this, e.toEquiv.symm_apply_apply]
      dsimp only [Equiv.toEmbedding_apply]
      rwa [hEq]
    · have hsumS : ∑ u ∈ S, n u = ∑ u' ∈ S', n (e.toEquiv.symm u') := by
        simp [S]
      have hbi : (S.biUnion (fun u => Q₁.outNbr u ∩ Q₁.secondOutNbr i)).map e.toEquiv.toEmbedding =
          S'.biUnion (fun u' => Q₂.outNbr u' ∩ Q₂.secondOutNbr (e.toEquiv i)) := by
        ext w
        simp only [S, mem_map, Equiv.toEmbedding_apply, mem_biUnion, mem_inter]
        constructor
        · rintro ⟨w₁, ⟨u, ⟨u', hu'S', rfl⟩, hw₁, hw₂⟩, rfl⟩
          have huEq : e.toEquiv (e.toEquiv.symm u') = u' := e.toEquiv.apply_symm_apply u'
          refine ⟨u', hu'S', ?_, ?_⟩
          · rw [← huEq, e.map_outNbr]; exact Finset.mem_map.mpr ⟨w₁, hw₁, rfl⟩
          · rw [e.map_secondOutNbr]; exact Finset.mem_map.mpr ⟨w₁, hw₂, rfl⟩
        · rintro ⟨u', hu'S', hu'w, hw2⟩
          have huEq : e.toEquiv (e.toEquiv.symm u') = u' := e.toEquiv.apply_symm_apply u'
          rw [← huEq, e.map_outNbr] at hu'w
          rw [e.map_secondOutNbr] at hw2
          rcases Finset.mem_map.mp hu'w with ⟨w₁, hw₁, hw₁Eq⟩
          rcases Finset.mem_map.mp hw2 with ⟨w₂, hw₂, hw₂Eq⟩
          have hwEq : w₁ = w₂ := e.toEquiv.injective (hw₁Eq.trans hw₂Eq.symm)
          subst hwEq
          exact ⟨w₁, ⟨e.toEquiv.symm u', ⟨u', hu'S', rfl⟩, hw₁, hw₂⟩, hw₁Eq⟩
      have hsumN : ∑ w ∈ S.biUnion (fun u => Q₁.outNbr u ∩ Q₁.secondOutNbr i), n w =
          ∑ w ∈ S'.biUnion (fun u' => Q₂.outNbr u' ∩ Q₂.secondOutNbr (e.toEquiv i)),
            n (e.toEquiv.symm w) := by
        rw [← hbi, Finset.sum_map]; simp
      rw [hsumS, hsumN]
      exact hlt

private theorem sum_fin_sub_one_eq_choose2 (m : ℕ) :
    ∑ x : Fin m, (m - 1 - x.val) = m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.add_sub_cancel]
    have hrew : ∀ x : Fin m, m - (x.val + 1) = m - 1 - x.val := fun x => by omega
    simp_rw [hrew, ih]
    have hmul : (m + 1) * m = 2 * m + m * (m - 1) := by
      cases m with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel]; ring
    rw [hmul, Nat.mul_add_div (by norm_num)]

omit [DecidableEq I] in
/-- Exact arc count of `emptyBlowup Q n`. -/
theorem emptyBlowup_arcCount (Q : OrientedGraph I) [DecidableRel Q.adj] (n : I → ℕ) :
    (emptyBlowup Q n).arcCount = ∑ i : I, n i * ∑ j ∈ Q.outNbr i, n j := by
  unfold arcCount
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro i _
  have hdeg : ∀ x : Fin (n i), (emptyBlowup Q n).outDeg ⟨i, x⟩ = ∑ j ∈ Q.outNbr i, n j := by
    intro x; unfold outDeg; rw [outNbr_emptyBlowup, Finset.card_sigma]; simp
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact arc count of `ttBlowup Q n`. -/
theorem ttBlowup_arcCount (Q : OrientedGraph I) [DecidableRel Q.adj] (n : I → ℕ) :
    (ttBlowup Q n).arcCount =
      (emptyBlowup Q n).arcCount + ∑ i : I, n i * (n i - 1) / 2 := by
  unfold arcCount
  rw [Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  have hdeg : ∀ x : Fin (n i),
      (ttBlowup Q n).outDeg ⟨i, x⟩ = (emptyBlowup Q n).outDeg ⟨i, x⟩ + (n i - 1 - x.val) := by
    intro x
    unfold outDeg
    have hsplit : (ttBlowup Q n).outNbr ⟨i, x⟩ =
        (emptyBlowup Q n).outNbr ⟨i, x⟩ ∪
        ((Finset.univ : Finset (Fin (n i))).filter (fun y => x.val < y.val)).map
          ⟨fun y => ⟨i, y⟩, by intro a b h; exact eq_of_heq (Sigma.mk.inj h).2⟩ := by
      ext ⟨j, y⟩
      rw [mem_outNbr, mem_union, mem_outNbr, mem_map]
      simp only [mem_filter, mem_univ, true_and]
      change (Q.adj i j ∨ ∃ h : i = j, x.val < (h ▸ y).val) ↔
        Q.adj i j ∨ ∃ a : Fin (n i), x.val < a.val ∧ (⟨i, a⟩ : Σ k, Fin (n k)) = ⟨j, y⟩
      constructor
      · rintro (hQ | ⟨heq, hlt⟩)
        · exact Or.inl hQ
        · subst heq; exact Or.inr ⟨y, hlt, rfl⟩
      · rintro (hQ | ⟨y', hlt, hEq⟩)
        · exact Or.inl hQ
        · have hij : i = j := congr_arg Sigma.fst hEq
          subst hij
          have hy : y' = y := eq_of_heq (Sigma.mk.inj hEq).2
          subst hy
          exact Or.inr ⟨rfl, hlt⟩
    have hdisj : Disjoint ((emptyBlowup Q n).outNbr ⟨i, x⟩)
        (((Finset.univ : Finset (Fin (n i))).filter (fun y => x.val < y.val)).map
          ⟨fun y => ⟨i, y⟩, by intro a b h; exact eq_of_heq (Sigma.mk.inj h).2⟩) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rcases Finset.mem_map.mp ha2 with ⟨y, _, rfl⟩
      exact Q.loopless i ((emptyBlowup Q n).mem_outNbr.mp ha1)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    congr 1
    have hbij : ((Finset.univ : Finset (Fin (n i))).filter (fun y => x.val < y.val)).card =
        (Finset.Ioo x.val (n i)).card := by
      apply Finset.card_bij (fun y _ => y.val)
      · intro y hy; rw [Finset.mem_filter] at hy; exact Finset.mem_Ioo.mpr ⟨hy.2, y.isLt⟩
      · intro y₁ _ y₂ _ h; exact Fin.ext h
      · intro m hm; rcases Finset.mem_Ioo.mp hm with ⟨h1, h2⟩
        exact ⟨⟨m, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]
    omega
  simp_rw [hdeg, Finset.sum_add_distrib]
  congr 1
  exact sum_fin_sub_one_eq_choose2 (n i)

end BlowupTheory

/-! ## Section 2: Pure-`Nat` Unbounded Farkas & LP-Dual Certificate Engine -/

section FarkasChecker

/-- Compact pure-`Nat` certificate tree for unbounded blowup Hall feasibility / lower bounds. -/
inductive FarkasTree where
  /-- Vertex `i` is a sink (`outMask i = 0`). -/
  | sink (i : ℕ) : FarkasTree
  /-- Farkas dual `y ≥ 0` (`y.sum > 0`) certifying `y^T V ≤ 0` on chosen Hall rows. -/
  | farkas (y : List ℕ) : FarkasTree
  /-- Exact integer LP dual `(D, y, s)` certifying `∑ n ≥ B` on chosen Hall rows. -/
  | lpBound (D : ℕ) (y : List ℕ) (s : List ℕ) : FarkasTree
  /-- Branch on vertex `i` with covering Pareto rows `rows` and one child per row. -/
  | branch (i : ℕ) (rows : List (ℕ × ℕ)) (children : List FarkasTree) : FarkasTree

/-- Bitmask encoding of a `Finset (Fin k)`. -/
def finsetMask {k : ℕ} (S : Finset (Fin k)) : ℕ :=
  ∑ u ∈ S, 2 ^ u.val

private theorem add_two_pow_testBit (k m j : ℕ) (h : m.testBit k = false) :
    (2 ^ k + m).testBit j = (decide (k = j) || m.testBit j) := by
  induction k generalizing m j with
  | zero =>
    simp only [Nat.pow_zero]
    cases j with
    | zero =>
      simp only [Nat.testBit_zero, decide_true, Bool.true_or, decide_eq_false_iff_not,
        decide_eq_true_eq] at h ⊢
      omega
    | succ j =>
      simp only [Nat.testBit_succ, Nat.testBit_zero, Nat.reduceEqDiff, decide_false,
        Bool.false_or, decide_eq_false_iff_not] at h ⊢
      have hdiv : (1 + m) / 2 = m / 2 := by omega
      rw [hdiv]
  | succ k ih =>
    cases j with
    | zero =>
      simp only [Nat.testBit_zero, Nat.reduceEqDiff, decide_false, Bool.false_or]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hmod : (2 ^ (k + 1) + m) % 2 = m % 2 := by rw [hpow]; omega
      rw [hmod]
    | succ j =>
      simp only [Nat.testBit_succ, Nat.succ.injEq] at h ⊢
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hdiv : (2 ^ (k + 1) + m) / 2 = 2 ^ k + m / 2 := by rw [hpow]; omega
      rw [hdiv]
      exact ih (m / 2) j h

theorem testBit_finsetMask {k : ℕ} (S : Finset (Fin k)) (u : Fin k) :
    (finsetMask S).testBit u.val = decide (u ∈ S) := by
  unfold finsetMask
  induction S using Finset.induction_on generalizing u with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hbit_a : (∑ x ∈ s, 2 ^ x.val).testBit a.val = false := by
      have := ih a
      simpa [ha] using this
    rw [add_two_pow_testBit a.val (∑ x ∈ s, 2 ^ x.val) u.val hbit_a, ih u]
    by_cases hau : a = u
    · subst hau; simp
    · have hne : a.val ≠ u.val := fun h => hau (Fin.ext h)
      simp [hne, Ne.symm hau]

theorem finsetMask_lt_two_pow {k : ℕ} (S : Finset (Fin k)) :
    finsetMask S < 2 ^ k := by
  unfold finsetMask
  calc ∑ u ∈ S, 2 ^ u.val ≤ ∑ u : Fin k, 2 ^ u.val :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ < 2 ^ k := by
        clear S
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
          omega

theorem finsetMask_pos_of_nonempty {k : ℕ} {S : Finset (Fin k)} (hS : S.Nonempty) :
    1 ≤ finsetMask S := by
  obtain ⟨u, hu⟩ := hS
  have h1 : 1 ≤ 2 ^ u.val := Nat.one_le_two_pow
  have h2 : 2 ^ u.val ≤ finsetMask S :=
    Finset.single_le_sum (f := fun x : Fin k => 2 ^ x.val) (fun _ _ => Nat.zero_le _) hu
  omega

/-- Column dot product `∑_r y_r * bit(pos_r / neg_r, j)` for chosen rows and multipliers `y`. -/
def dotMask (chosen : List (ℕ × ℕ)) (y : List ℕ) (isPos : Bool) (j : ℕ) : ℕ :=
  match chosen, y with
  | [], _ => 0
  | _, [] => 0
  | (p, q) :: rs, c :: cs =>
    (if (if isPos then p else q).testBit j then c else 0) + dotMask rs cs isPos j

/-- Sum of `n j` over bits set in `m`. -/
def sumMask {k : ℕ} (m : ℕ) (n : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, if m.testBit j.val then n j else 0

/-- Row `(p, q)` holds strictly at weights `n` iff `sumMask q n + 1 ≤ sumMask p n`. -/
def RowHolds {k : ℕ} (n : Fin k → ℕ) (row : ℕ × ℕ) : Prop :=
  sumMask row.2 n + 1 ≤ sumMask row.1 n

/-- Check whether row `(p, q)` dominates the Hall row of subset `sMask` of `N^+(i)`. -/
def rowDominatesSubset (k : ℕ) (om : Fin k → ℕ) (i : Fin k) (sMask p q : ℕ) : Bool :=
  (List.finRange k).all fun j =>
    let sBit := sMask.testBit j.val
    let rBit := (j != i) && !(om i).testBit j.val &&
      (List.finRange k).any (fun u => sMask.testBit u.val && (om u).testBit j.val)
    (if sBit then 1 else 0) + (if q.testBit j.val then 1 else 0) ≤
    (if p.testBit j.val then 1 else 0) + (if rBit then 1 else 0)

/-- Check that every nonempty `sMask ⊆ om i` (`1 ≤ sMask < 2^k`) is dominated by a row in `rows`. -/
def checkCoveringAux (k : ℕ) (om : Fin k → ℕ) (i : Fin k) (rows : List (ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | m + 1 =>
    let sMask := m + 1
    (if (sMask &&& om i) == sMask then
      rows.any (fun r => rowDominatesSubset k om i sMask r.1 r.2)
     else true) && checkCoveringAux k om i rows m

def checkCovering (k : ℕ) (om : Fin k → ℕ) (i : Fin k) (rows : List (ℕ × ℕ)) : Bool :=
  checkCoveringAux k om i rows (2 ^ k - 1)

/-- Check Farkas infeasibility leaf `y^T V ≤ 0` with `y.sum > 0`. -/
def checkFarkasLeaf (k : ℕ) (chosen : List (ℕ × ℕ)) (y : List ℕ) : Bool :=
  (y.length == chosen.length) &&
  (0 < y.sum) &&
  (List.finRange k).all (fun j => dotMask chosen y true j.val ≤ dotMask chosen y false j.val)

/-- Check exact integer LP dual leaf proving `∑ n ≥ B`. -/
def checkLPBoundLeaf (k B : ℕ) (chosen : List (ℕ × ℕ)) (D : ℕ) (y s : List ℕ) : Bool :=
  (0 < D) &&
  (y.length == chosen.length) &&
  (s.length == k) &&
  (D * B ≤ y.sum + s.sum) &&
  (List.finRange k).all (fun j =>
    dotMask chosen y true j.val + s.getD j.val 0 ≤ D + dotMask chosen y false j.val)

/-- Recursive verifier for a `FarkasTree` certificate. -/
def checkTree (k B : ℕ) (allowBound : Bool) (om : Fin k → ℕ)
    (chosen : List (ℕ × ℕ)) : FarkasTree → Bool
  | .sink i =>
    if h : i < k then om ⟨i, h⟩ == 0 else false
  | .farkas y =>
    checkFarkasLeaf k chosen y
  | .lpBound D y s =>
    allowBound && checkLPBoundLeaf k B chosen D y s
  | .branch i rows children =>
    if h : i < k then
      (rows.length == children.length) &&
      checkCovering k om ⟨i, h⟩ rows &&
      checkChildren k B allowBound om chosen rows children
    else false
where
  checkChildren (k B : ℕ) (allowBound : Bool) (om : Fin k → ℕ)
      (chosen : List (ℕ × ℕ)) : List (ℕ × ℕ) → List FarkasTree → Bool
    | [], [] => true
    | r :: rs, c :: cs =>
      checkTree k B allowBound om (r :: chosen) c &&
      checkChildren k B allowBound om chosen rs cs
    | _, _ => false

private theorem dotMask_swap {k : ℕ} (chosen : List (ℕ × ℕ)) (y : List ℕ)
    (isPos : Bool) (n : Fin k → ℕ) :
    ∑ j : Fin k, n j * dotMask chosen y isPos j.val =
      (chosen.zip y).foldr (fun rc acc => rc.2 * sumMask (if isPos then rc.1.1 else rc.1.2) n + acc) 0 := by
  induction chosen generalizing y with
  | nil => simp [dotMask]
  | cons r rs ih =>
    cases y with
    | nil => simp [dotMask]
    | cons c cs =>
      simp only [dotMask, List.zip_cons_cons, List.foldr_cons, mul_add, Finset.sum_add_distrib]
      rw [ih cs]
      congr 1
      unfold sumMask
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring

private theorem foldr_rowHolds_bound {k : ℕ} (chosen : List (ℕ × ℕ)) (y : List ℕ)
    (n : Fin k → ℕ) (hlen : y.length = chosen.length)
    (hholds : ∀ r ∈ chosen, RowHolds n r) :
    y.sum + (chosen.zip y).foldr (fun rc acc => rc.2 * sumMask rc.1.2 n + acc) 0 ≤
      (chosen.zip y).foldr (fun rc acc => rc.2 * sumMask rc.1.1 n + acc) 0 := by
  induction chosen generalizing y with
  | nil =>
    cases y with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons r rs ih =>
    cases y with
    | nil => simp at hlen
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.sum_cons, List.zip_cons_cons, List.foldr_cons]
      have hr : sumMask r.2 n + 1 ≤ sumMask r.1 n := hholds r (by simp)
      have htail := ih cs hlen (fun r' hr' => hholds r' (by simp [hr']))
      have hmul : c * (sumMask r.2 n + 1) ≤ c * sumMask r.1 n := Nat.mul_le_mul_left c hr
      rw [Nat.mul_add, mul_one] at hmul
      omega

private theorem checkFarkasLeaf_sound {k : ℕ} {chosen : List (ℕ × ℕ)} {y : List ℕ}
    {n : Fin k → ℕ}
    (hchk : checkFarkasLeaf k chosen y = true)
    (hholds : ∀ r ∈ chosen, RowHolds n r) : False := by
  unfold checkFarkasLeaf at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at hchk
  rcases hchk with ⟨⟨hlen, hsum_pos⟩, hcols⟩
  have h1 := foldr_rowHolds_bound chosen y n hlen hholds
  have hle : ∑ j : Fin k, n j * dotMask chosen y true j.val ≤
      ∑ j : Fin k, n j * dotMask chosen y false j.val :=
    Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left (n j) (hcols j)
  rw [dotMask_swap chosen y true n, dotMask_swap chosen y false n] at hle
  simp only [↓reduceIte, Bool.false_eq_true] at hle
  omega

private theorem sum_getD_eq_sum {k : ℕ} (s : List ℕ) (hlen : s.length = k) :
    ∑ j : Fin k, s.getD j.val 0 = s.sum := by
  induction s generalizing k with
  | nil =>
    simp only [List.length_nil] at hlen; subst hlen; simp
  | cons a t ih =>
    simp only [List.length_cons] at hlen
    subst hlen
    rw [Fin.sum_univ_succ, List.sum_cons]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [ih rfl]

private theorem checkLPBoundLeaf_sound {k B : ℕ} {chosen : List (ℕ × ℕ)}
    {D : ℕ} {y s : List ℕ} {n : Fin k → ℕ}
    (hn : ∀ j, 1 ≤ n j)
    (hchk : checkLPBoundLeaf k B chosen D y s = true)
    (hholds : ∀ r ∈ chosen, RowHolds n r) :
    B ≤ ∑ j : Fin k, n j := by
  unfold checkLPBoundLeaf at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies] at hchk
  rcases hchk with ⟨⟨⟨⟨hD, hylen⟩, hslen⟩, hDB⟩, hcols⟩
  have h1 := foldr_rowHolds_bound chosen y n hylen hholds
  have h2 : s.sum ≤ ∑ j : Fin k, n j * s.getD j.val 0 := by
    rw [← sum_getD_eq_sum s hslen]
    apply Finset.sum_le_sum; intro j _
    calc s.getD j.val 0 = 1 * s.getD j.val 0 := (one_mul _).symm
      _ ≤ n j * s.getD j.val 0 := Nat.mul_le_mul_right _ (hn j)
  have h3 : ∑ j : Fin k, n j * (dotMask chosen y true j.val + s.getD j.val 0) ≤
      ∑ j : Fin k, n j * (D + dotMask chosen y false j.val) :=
    Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left (n j) (hcols j)
  simp only [mul_add, Finset.sum_add_distrib] at h3
  rw [dotMask_swap chosen y true n, dotMask_swap chosen y false n] at h3
  simp only [↓reduceIte, Bool.false_eq_true] at h3
  have hDsum : ∑ j : Fin k, n j * D = D * ∑ j : Fin k, n j := by
    rw [← Finset.sum_mul, mul_comm]
  rw [hDsum] at h3
  have hDBle : D * B ≤ D * ∑ j : Fin k, n j := by omega
  exact Nat.le_of_mul_le_mul_left hDBle hD

private theorem checkCoveringAux_mem {k : ℕ} {om : Fin k → ℕ} {i : Fin k}
    {rows : List (ℕ × ℕ)} {m sMask : ℕ}
    (hchk : checkCoveringAux k om i rows m = true)
    (hs1 : 1 ≤ sMask) (hsm : sMask ≤ m) (hsub : (sMask &&& om i) = sMask) :
    ∃ r ∈ rows, rowDominatesSubset k om i sMask r.1 r.2 = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [checkCoveringAux, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hsm with rfl | hlt
    · have h1 := hchk.1
      simp only [hsub, beq_self_eq_true, ↓reduceIte, List.any_eq_true] at h1
      exact h1
    · exact ih hchk.2 (by omega)

private theorem rowDominatesSubset_sound {k : ℕ} {Q : OrientedGraph (Fin k)} [DecidableRel Q.adj]
    {om : Fin k → ℕ} (hom : ∀ u v : Fin k, Q.adj u v ↔ (om u).testBit v.val = true)
    {n : Fin k → ℕ} {i : Fin k} {S : Finset (Fin k)} (hSsub : S ⊆ Q.outNbr i)
    (hviol : ∑ w ∈ S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr i), n w < ∑ u ∈ S, n u)
    {p q : ℕ} (hdom : rowDominatesSubset k om i (finsetMask S) p q = true) :
    RowHolds n (p, q) := by
  unfold rowDominatesSubset at hdom
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hdom
  have hle_j : ∀ j : Fin k,
      (if j ∈ S then n j else 0) + (if q.testBit j.val then n j else 0) ≤
      (if p.testBit j.val then n j else 0) +
      (if j ∈ S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr i) then n j else 0) := by
    intro j
    have hj := hdom j
    rw [testBit_finsetMask S j] at hj
    have hr_iff : (((j != i) && !(om i).testBit j.val &&
        (List.finRange k).any (fun u => (finsetMask S).testBit u.val && (om u).testBit j.val)) = true) ↔
        j ∈ S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr i) := by
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.any_eq_true,
        List.mem_finRange, true_and, testBit_finsetMask, decide_eq_true_eq,
        Finset.mem_biUnion, Finset.mem_inter, mem_outNbr, mem_secondOutNbr]
      constructor
      · rintro ⟨⟨hne, hna⟩, u, huS, huadj⟩
        have hna' : ¬ Q.adj i j := by rw [hom]; simp [hna]
        have hu' : Q.adj u j := (hom u j).mpr huadj
        have hiu : Q.adj i u := Q.mem_outNbr.mp (hSsub huS)
        exact ⟨u, huS, hu', hne, hna', u, hiu, hu'⟩
      · rintro ⟨u, huS, huadj, hne, hna, _⟩
        have hna' : (om i).testBit j.val = false := by
          cases hb : (om i).testBit j.val
          · rfl
          · exact absurd ((hom i j).mpr hb) hna
        exact ⟨⟨hne, hna'⟩, u, huS, (hom u j).mp huadj⟩
    have hr : ((j != i) && !(om i).testBit j.val &&
        (List.finRange k).any (fun u => (finsetMask S).testBit u.val && (om u).testBit j.val)) =
        decide (j ∈ S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr i)) := by
      cases hb : ((j != i) && !(om i).testBit j.val &&
          (List.finRange k).any (fun u => (finsetMask S).testBit u.val && (om u).testBit j.val))
      · simp [← hr_iff, hb]
      · simp [← hr_iff, hb]
    by_cases h1 : j ∈ S <;> cases h2 : q.testBit j.val <;>
      cases h3 : p.testBit j.val <;>
      by_cases h4 : j ∈ S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr i)
    all_goals (
      simp only [h1, h2, h3, h4, hr, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hj ⊢
      try omega)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hle_j j)
  simp only [Finset.sum_add_distrib] at hsum
  have hSsum : ∑ j : Fin k, (if j ∈ S then n j else 0) = ∑ u ∈ S, n u := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hN2sum : ∑ j : Fin k, (if j ∈ S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr i) then n j else 0) =
      ∑ w ∈ S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr i), n w := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hSsum, hN2sum] at hsum
  unfold RowHolds sumMask
  dsimp only
  omega

private theorem finsetMask_and_outMask {k : ℕ} {Q : OrientedGraph (Fin k)} [DecidableRel Q.adj]
    {om : Fin k → ℕ} (hom : ∀ u v : Fin k, Q.adj u v ↔ (om u).testBit v.val = true)
    {i : Fin k} {S : Finset (Fin k)} (hSsub : S ⊆ Q.outNbr i) :
    (finsetMask S &&& om i) = finsetMask S := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and]
  by_cases hj : j < k
  · have h1 := testBit_finsetMask S ⟨j, hj⟩
    dsimp at h1
    rw [h1]
    by_cases hmem : (⟨j, hj⟩ : Fin k) ∈ S
    · have hadj : Q.adj i ⟨j, hj⟩ := Q.mem_outNbr.mp (hSsub hmem)
      simp [hmem, (hom i ⟨j, hj⟩).mp hadj]
    · simp [hmem]
  · have hlt : finsetMask S < 2 ^ j :=
      lt_of_lt_of_le (finsetMask_lt_two_pow S) (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow hlt]; simp

private theorem checkChildren_mem {k B : ℕ} {allowBound : Bool} {om : Fin k → ℕ}
    {chosen : List (ℕ × ℕ)} {r : ℕ × ℕ} :
    ∀ (rows : List (ℕ × ℕ)) (children : List FarkasTree),
      checkTree.checkChildren k B allowBound om chosen rows children = true →
      r ∈ rows →
      ∃ c ∈ children, checkTree k B allowBound om (r :: chosen) c = true
  | [], _, _, hr => by simp at hr
  | _ :: _, [], hkids, _ => by simp [checkTree.checkChildren] at hkids
  | _ :: rs, c₀ :: cs, hkids, hr => by
    simp only [checkTree.checkChildren, Bool.and_eq_true] at hkids
    rcases List.mem_cons.mp hr with rfl | hr_tail
    · exact ⟨c₀, by simp, hkids.1⟩
    · obtain ⟨c, hc_mem, hc_ok⟩ := checkChildren_mem rs cs hkids.2 hr_tail
      exact ⟨c, by simp [hc_mem], hc_ok⟩

/-- Unified soundness of `checkTree` (both unbounded infeasibility and exact LP lower bound `B`). -/
theorem checkTree_sound {k B : ℕ} {allowBound : Bool}
    {Q : OrientedGraph (Fin k)} [DecidableRel Q.adj]
    {om : Fin k → ℕ} (hom : ∀ u v : Fin k, Q.adj u v ↔ (om u).testBit v.val = true)
    {n : Fin k → ℕ} (hn : ∀ j, 1 ≤ n j)
    (hAllViol : ∀ i : Fin k, HasBlowupHallViolation Q n i)
    {chosen : List (ℕ × ℕ)} (hholds : ∀ r ∈ chosen, RowHolds n r)
    {t : FarkasTree} (hchk : checkTree k B allowBound om chosen t = true) :
    allowBound = true ∧ B ≤ ∑ j : Fin k, n j := by
  match t with
  | .sink i =>
    unfold checkTree at hchk
    by_cases hi : i < k
    · simp only [hi, ↓reduceDIte, beq_iff_eq] at hchk
      rcases hAllViol ⟨i, hi⟩ with ⟨S, hSsub, ⟨u, huS⟩, _⟩
      have hadj : Q.adj ⟨i, hi⟩ u := Q.mem_outNbr.mp (hSsub huS)
      have hbit : (om ⟨i, hi⟩).testBit u.val = true := (hom ⟨i, hi⟩ u).mp hadj
      rw [hchk] at hbit; simp at hbit
    · simp only [hi, ↓reduceDIte, Bool.false_eq_true] at hchk
  | .farkas y =>
    exact False.elim (checkFarkasLeaf_sound hchk hholds)
  | .lpBound D y s =>
    unfold checkTree at hchk
    simp only [Bool.and_eq_true] at hchk
    exact ⟨hchk.1, checkLPBoundLeaf_sound hn hchk.2 hholds⟩
  | .branch i rows children =>
    unfold checkTree at hchk
    by_cases hi : i < k
    · simp only [hi, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨_, hcov⟩, hkids⟩
      rcases hAllViol ⟨i, hi⟩ with ⟨S, hSsub, hSne, hviol⟩
      have hm1 : 1 ≤ finsetMask S := finsetMask_pos_of_nonempty hSne
      have hm2 : finsetMask S ≤ 2 ^ k - 1 := by
        have := finsetMask_lt_two_pow S; omega
      have hand := finsetMask_and_outMask hom hSsub
      obtain ⟨r, hr_mem, hr_dom⟩ := checkCoveringAux_mem hcov hm1 hm2 hand
      have hr_holds : RowHolds n r := rowDominatesSubset_sound hom hSsub hviol hr_dom
      obtain ⟨c, hc_mem, hc_ok⟩ := checkChildren_mem rows children hkids hr_mem
      have _hsz : sizeOf c < sizeOf (FarkasTree.branch i rows children) := by
        have h1 : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hc_mem
        simp only [FarkasTree.branch.sizeOf_spec]
        omega
      exact checkTree_sound hom hn hAllViol
        (fun r' hr' => by rcases List.mem_cons.mp hr' with rfl | htail; exact hr_holds; exact hholds r' htail) hc_ok
    · simp only [hi, ↓reduceDIte, Bool.false_eq_true] at hchk
termination_by sizeOf t

/-- Unbounded Farkas infeasibility corollary: if `checkTree k 0 false om [] t = true`, then
for EVERY positive weight vector `n : Fin k → ℕ`, BOTH `emptyBlowup Q n` and `ttBlowup Q n`
contain a strong Seymour vertex. -/
theorem checkTree_infeas_sound {k : ℕ} {Q : OrientedGraph (Fin k)} [DecidableRel Q.adj]
    {om : Fin k → ℕ} (hom : ∀ u v : Fin k, Q.adj u v ↔ (om u).testBit v.val = true)
    {t : FarkasTree} (hchk : checkTree k 0 false om [] t = true)
    (n : Fin k → ℕ) (hn : ∀ j, 1 ≤ n j) :
    (∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∧
    (∃ v, (ttBlowup Q n).IsStrongSeymourVertex v) := by
  have hex : ∃ i : Fin k, ¬ HasBlowupHallViolation Q n i := by
    by_contra hno; push Not at hno
    have hbad := (checkTree_sound hom hn hno (fun _ hr => by simp at hr) hchk).1
    simp at hbad
  exact ⟨(emptyBlowup_exists_strong_iff Q n hn).mpr hex,
         (ttBlowup_exists_strong_iff Q n hn).mpr hex⟩

/-- Unbounded LP lower-bound corollary: if `checkTree k B true om [] t = true`, then
every positive weight vector `n` yielding a no-strong blowup satisfies `B ≤ ∑ j, n j`. -/
theorem checkTree_bound_sound {k B : ℕ} {Q : OrientedGraph (Fin k)} [DecidableRel Q.adj]
    {om : Fin k → ℕ} (hom : ∀ u v : Fin k, Q.adj u v ↔ (om u).testBit v.val = true)
    {t : FarkasTree} (hchk : checkTree k B true om [] t = true)
    (n : Fin k → ℕ) (hn : ∀ j, 1 ≤ n j)
    (hNoStrong : (¬ ∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∨
                 (¬ ∃ v, (ttBlowup Q n).IsStrongSeymourVertex v)) :
    B ≤ ∑ j : Fin k, n j := by
  have hAll : ∀ i : Fin k, HasBlowupHallViolation Q n i := by
    rcases hNoStrong with h1 | h2
    · rw [emptyBlowup_exists_strong_iff Q n hn] at h1; push Not at h1; exact h1
    · rw [ttBlowup_exists_strong_iff Q n hn] at h2; push Not at h2; exact h2
  exact (checkTree_sound hom hn hAll (fun _ hr => by simp at hr) hchk).2

end FarkasChecker

/-! ## Section 3: Pure-Kernel Orbit-Stabilizer Tournament Completeness Engine -/

section OrbitStabilizer

/-- Boolean tournament representation on `Fin k`. -/
abbrev TourMask (k : ℕ) :=
  { f : Fin k → Fin k → Bool // (∀ i, f i i = false) ∧ (∀ i j, i ≠ j → f i j = !f j i) }

/-- Construct a `TourMask k` from `k`-bit out-adjacency masks `om : Fin k → ℕ`. -/
def tourMaskOfOutMasks {k : ℕ} (om : Fin k → ℕ)
    (hloop : ∀ i : Fin k, (om i).testBit i.val = false)
    (htour : ∀ i j : Fin k, i ≠ j → (om i).testBit j.val = !(om j).testBit i.val) : TourMask k :=
  ⟨fun i j => (om i).testBit j.val, hloop, htour⟩

/-- Convert a `TourMask k` to an `OrientedGraph (Fin k)`. -/
def TourMask.toOrientedGraph {k : ℕ} (T : TourMask k) : OrientedGraph (Fin k) where
  adj u v := T.1 u v = true
  loopless v h := Bool.noConfusion ((T.2.1 v).symm.trans h)
  asymm {u v} h1 h2 :=
    Bool.noConfusion
      (h1.symm.trans
        ((T.2.2 u v (fun heq => Bool.noConfusion ((T.2.1 v).symm.trans (Eq.ndrec (motive := fun x => T.1 x v = true) h1 heq)))).trans
          (congrArg not h2)))

instance tourMaskGraphDecidableRel {k : ℕ} (T : TourMask k) :
    DecidableRel T.toOrientedGraph.adj :=
  fun u v => inferInstanceAs (Decidable (T.1 u v = true))

theorem TourMask.toOrientedGraph_isTournament {k : ℕ} (T : TourMask k) :
    T.toOrientedGraph.IsTournament := by
  intro u v hne
  have h := T.2.2 u v hne
  cases hb : T.1 u v
  · rw [hb] at h; right; cases hb2 : T.1 v u <;> simp [hb2, TourMask.toOrientedGraph] at h ⊢
  · left; exact hb

/-- Convert any tournament `Q : OrientedGraph (Fin k)` to its `TourMask k`. -/
def tourMaskOfGraph {k : ℕ} (Q : OrientedGraph (Fin k)) [DecidableRel Q.adj]
    (hT : Q.IsTournament) : TourMask k :=
  ⟨fun u v => decide (Q.adj u v),
   fun i => by simp [Q.loopless i],
   fun i j hne => by
     rcases hT i j hne with h1 | h2
     · simp [h1, Q.asymm h1]
     · simp [h2, Q.asymm h2]⟩

theorem tourMaskOfGraph_toOrientedGraph {k : ℕ} (Q : OrientedGraph (Fin k)) [DecidableRel Q.adj]
    (hT : Q.IsTournament) :
    (tourMaskOfGraph Q hT).toOrientedGraph = Q := by
  ext u v; simp [TourMask.toOrientedGraph, tourMaskOfGraph]

/-- Exact cardinality `Fintype.card (TourMask k) = 2 ^ (k * (k - 1) / 2)`. -/
theorem card_tourMask (k : ℕ) :
    Fintype.card (TourMask k) = 2 ^ (k * (k - 1) / 2) := by
  let Upper := { p : Fin k × Fin k // p.1 < p.2 }
  let e : TourMask k ≃ (Upper → Bool) :=
    { toFun := fun T p => T.1 p.1.1 p.1.2
      invFun := fun g =>
        ⟨fun i j =>
          if h : i < j then g ⟨(i, j), h⟩
          else if h' : j < i then !(g ⟨(j, i), h'⟩)
          else false,
         fun i => by simp,
         fun i j hne => by
           rcases lt_or_gt_of_ne hne with hlt | hgt
           · have hnot : ¬ j < i := not_lt_of_gt hlt
             simp [hlt, hnot]
           · have hnot : ¬ i < j := not_lt_of_gt hgt
             simp [hgt, hnot]⟩
      left_inv := fun T => by
        apply Subtype.ext; funext i j
        by_cases h1 : i < j
        · simp [h1]
        · by_cases h2 : j < i
          · simp [h1, h2, T.2.2 i j (ne_of_gt h2)]
          · have hEq : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
            subst hEq; simp [T.2.1 i]
      right_inv := fun g => by
        funext ⟨⟨i, j⟩, hij⟩; simp [hij] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  congr 1
  have hcard : Fintype.card Upper = ∑ i : Fin k, (k - 1 - i.val) := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)) =
        (Finset.univ : Finset (Fin k)).biUnion (fun i =>
          ((Finset.univ : Finset (Fin k)).filter (fun j => i < j)).map
            ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨i, j⟩
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_map]
      constructor
      · intro h; exact ⟨i, j, h, rfl⟩
      · rintro ⟨a, b, h, hEq⟩; cases hEq; exact h
    rw [hfilt, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro i _
      rw [Finset.card_map]
      have hbij : ((Finset.univ : Finset (Fin k)).filter (fun j => i < j)).card =
          (Finset.Ioo i.val k).card := by
        apply Finset.card_bij (fun j _ => j.val)
        · intro j hj; rw [Finset.mem_filter] at hj; exact Finset.mem_Ioo.mpr ⟨hj.2, j.isLt⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro m hm; rcases Finset.mem_Ioo.mp hm with ⟨h1, h2⟩
          exact ⟨⟨m, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      rw [hbij, Nat.card_Ioo]; omega
    · intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_map.mp hp1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_map.mp hp2 with ⟨j₂, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  rw [hcard, sum_fin_sub_one_eq_choose2]

/-- Permutation action of `Equiv.Perm (Fin k)` on `TourMask k`. -/
def permTour {k : ℕ} (σ : Equiv.Perm (Fin k)) (T : TourMask k) : TourMask k :=
  ⟨fun u v => T.1 (σ.symm u) (σ.symm v),
   fun i => T.2.1 (σ.symm i),
   fun i j hne => T.2.2 (σ.symm i) (σ.symm j) (fun h => hne (σ.symm.injective h))⟩

theorem permTour_one {k : ℕ} (T : TourMask k) : permTour 1 T = T := by
  apply Subtype.ext; funext u v; rfl

theorem permTour_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k)) (T : TourMask k) :
    permTour (σ * τ) T = permTour σ (permTour τ T) := by
  apply Subtype.ext; funext u v; rfl

/-- `T` is isomorphic to `permTour σ T` via `σ`. -/
def permTourIso {k : ℕ} (σ : Equiv.Perm (Fin k)) (T : TourMask k) :
    T.toOrientedGraph.Iso (permTour σ T).toOrientedGraph where
  toEquiv := σ
  map_adj' u v := by simp [TourMask.toOrientedGraph, permTour]

/-- The symmetric-group orbit of `T : TourMask k`. -/
def tourOrbit {k : ℕ} (T : TourMask k) : Finset (TourMask k) :=
  (Finset.univ : Finset (Equiv.Perm (Fin k))).image (fun σ => permTour σ T)

/-- The automorphism stabilizer of `T : TourMask k`. -/
def tourStab {k : ℕ} (T : TourMask k) : Finset (Equiv.Perm (Fin k)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun σ => permTour σ T = T)

/-- Finite Orbit-Stabilizer theorem for `Equiv.Perm (Fin k)` acting on `TourMask k`. -/
theorem tourOrbit_card_mul_stab_card {k : ℕ} (T : TourMask k) :
    (tourOrbit T).card * (tourStab T).card = Nat.factorial k := by
  have htot : (Finset.univ : Finset (Equiv.Perm (Fin k))).card = Nat.factorial k := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← htot]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Equiv.Perm (Fin k))))
    (t := tourOrbit T)
    (f := fun σ => permTour σ T)
    (fun σ _ => Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩)
  rw [hfib]
  have heach : ∀ y ∈ tourOrbit T,
      ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter (fun σ => permTour σ T = y)).card =
      (tourStab T).card := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨σ₀, _, rfl⟩
    apply Finset.card_bij (fun σ _ => σ₀⁻¹ * σ)
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      rw [tourStab, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [permTour_mul, hσ.2, ← permTour_mul, inv_mul_cancel, permTour_one]
    · intro σ₁ _ σ₂ _ hEq
      exact mul_left_cancel hEq
    · intro τ hτ
      rw [tourStab, Finset.mem_filter] at hτ
      refine ⟨σ₀ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [permTour_mul, hτ.2]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]

/-- Out-degree of `v` in `T : TourMask k` (computable via `List.finRange k`). -/
def tourOutDeg {k : ℕ} (T : TourMask k) (v : Fin k) : ℕ :=
  (List.finRange k).countP (fun u => T.1 v u)

/-- Isomorphism-invariant vertex signature `(d^+(v), ∑_{u ∈ N^+(v)} d^+(u))`. -/
def tourVertSig {k : ℕ} (T : TourMask k) (v : Fin k) : ℕ × ℕ :=
  (tourOutDeg T v,
   ((List.finRange k).filter (fun u => T.1 v u)).foldl (fun acc u => acc + tourOutDeg T u) 0)

private theorem tourOutDeg_eq_card {k : ℕ} (T : TourMask k) (v : Fin k) :
    tourOutDeg T v = ((Finset.univ : Finset (Fin k)).filter (fun u => T.1 v u = true)).card := by
  unfold tourOutDeg
  rw [List.countP_eq_length_filter]
  have hnodup : ((List.finRange k).filter (fun u => T.1 v u)).Nodup :=
    (List.nodup_finRange k).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext u; simp

private theorem list_sum_map_eq_toFinset_sum {α : Type*} [DecidableEq α]
    (l : List α) (f : α → ℕ) (hn : l.Nodup) :
    (l.map f).sum = ∑ u ∈ l.toFinset, f u := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hn with ⟨ha, ht⟩
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simp [ha]), ih ht]

private theorem tourVertSig_snd_eq_sum {k : ℕ} (T : TourMask k) (v : Fin k) :
    (tourVertSig T v).2 = ∑ u ∈ (Finset.univ : Finset (Fin k)).filter (fun u => T.1 v u = true),
      tourOutDeg T u := by
  unfold tourVertSig
  dsimp only
  have hfold : ∀ (l : List (Fin k)) (init : ℕ),
      l.foldl (fun acc u => acc + tourOutDeg T u) init = init + (l.map (tourOutDeg T)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hfold, zero_add]
  have hnodup : ((List.finRange k).filter (fun u => T.1 v u)).Nodup :=
    (List.nodup_finRange k).filter _
  have hfinset : ((List.finRange k).filter (fun u => T.1 v u)).toFinset =
      (Finset.univ : Finset (Fin k)).filter (fun u => T.1 v u = true) := by
    ext u; simp
  rw [← hfinset, list_sum_map_eq_toFinset_sum _ _ hnodup]

theorem tourOutDeg_permTour {k : ℕ} (σ : Equiv.Perm (Fin k)) (T : TourMask k) (v : Fin k) :
    tourOutDeg (permTour σ T) (σ v) = tourOutDeg T v := by
  rw [tourOutDeg_eq_card, tourOutDeg_eq_card]
  apply Finset.card_bij (fun u _ => σ.symm u)
  · intro u hu
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [permTour] using hu.2
  · intro u₁ _ u₂ _ h; exact σ.symm.injective h
  · intro w hw
    rw [Finset.mem_filter] at hw
    exact ⟨σ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [permTour] using hw.2⟩, by simp⟩

theorem tourVertSig_permTour {k : ℕ} (σ : Equiv.Perm (Fin k)) (T : TourMask k) (v : Fin k) :
    tourVertSig (permTour σ T) (σ v) = tourVertSig T v := by
  apply Prod.ext
  · exact tourOutDeg_permTour σ T v
  · rw [tourVertSig_snd_eq_sum, tourVertSig_snd_eq_sum]
    apply Finset.sum_nbij (fun u => σ.symm u)
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, by simpa [permTour] using hu.2⟩
    · intro u₁ _ u₂ _ h; exact σ.symm.injective h
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨σ w, ?_, by simp⟩
      simp [permTour, hw]
    · intro u _
      have := tourOutDeg_permTour σ T (σ.symm u)
      rwa [Equiv.apply_symm_apply] at this

/-- Structurally-recursive backtracking enumeration of all value lists `[f 0, ..., f (k-1)]`
of bijections `f : Fin k → Fin k` satisfying `s2 (f v) = s1 v`. -/
def matchPermsAux (k : ℕ) (s1 s2 : Fin k → ℕ × ℕ) (idx : ℕ) (used : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | rem + 1 =>
    if h : idx < k then
      ((List.finRange k).filter (fun u => !(used.contains u.val) && (s2 u == s1 ⟨idx, h⟩))).flatMap
        (fun u => (matchPermsAux k s1 s2 (idx + 1) (u.val :: used) rem).map (fun rest => u.val :: rest))
    else
      [[]]

def matchPerms (k : ℕ) (s1 s2 : Fin k → ℕ × ℕ) : List (List ℕ) :=
  matchPermsAux k s1 s2 0 [] k

private theorem perm_tail_mem_matchPermsAux {k : ℕ} {s1 s2 : Fin k → ℕ × ℕ}
    (σ : Equiv.Perm (Fin k)) (hsig : ∀ v : Fin k, s2 (σ v) = s1 v) :
    ∀ (rem idx : ℕ) (used : List ℕ),
      idx + rem = k →
      (∀ j : Fin k, idx ≤ j.val → (σ j).val ∉ used) →
      ((List.finRange k).drop idx).map (fun j => (σ j).val) ∈ matchPermsAux k s1 s2 idx used rem
  | 0, idx, used, hsum, _ => by
    have hdrop : (List.finRange k).drop idx = [] := by
      rw [List.drop_eq_nil_iff]; simp; omega
    simp [matchPermsAux, hdrop]
  | rem + 1, idx, used, hsum, hused => by
    have h : idx < k := by omega
    unfold matchPermsAux
    simp only [h, ↓reduceDIte]
    have hdrop : (List.finRange k).drop idx = ⟨idx, h⟩ :: (List.finRange k).drop (idx + 1) := by
      have hlen : idx < (List.finRange k).length := by simp [h]
      rw [List.drop_eq_getElem_cons hlen]
      simp
    rw [hdrop, List.map_cons, List.mem_flatMap]
    refine ⟨σ ⟨idx, h⟩, ?_, ?_⟩
    · simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        Bool.not_eq_true', List.contains_eq_mem, beq_iff_eq]
      refine ⟨?_, hsig ⟨idx, h⟩⟩
      cases hmem : decide ((σ ⟨idx, h⟩).val ∈ used)
      · rfl
      · exact absurd (of_decide_eq_true hmem) (hused ⟨idx, h⟩ le_rfl)
    · rw [List.mem_map]
      refine ⟨((List.finRange k).drop (idx + 1)).map (fun j => (σ j).val), ?_, rfl⟩
      apply perm_tail_mem_matchPermsAux σ hsig rem (idx + 1) ((σ ⟨idx, h⟩).val :: used) (by omega)
      intro j hj hmem
      rcases List.mem_cons.mp hmem with hEq | hIn
      · have hfin : j = ⟨idx, h⟩ := σ.injective (Fin.ext hEq)
        have : j.val = idx := congr_arg Fin.val hfin
        omega
      · exact hused j (by omega) hIn

theorem perm_toList_mem_matchPerms {k : ℕ} {s1 s2 : Fin k → ℕ × ℕ}
    (σ : Equiv.Perm (Fin k)) (hsig : ∀ v : Fin k, s2 (σ v) = s1 v) :
    (List.finRange k).map (fun j => (σ j).val) ∈ matchPerms k s1 s2 := by
  simpa [matchPerms] using perm_tail_mem_matchPermsAux σ hsig k 0 [] (by omega) (fun _ _ => by simp)

/-- Check whether a list `l : List ℕ` represents an isomorphism `T1 → T2` (`T1 u v = T2 (l[u]) (l[v])`). -/
def isIsoList {k : ℕ} (T1 T2 : TourMask k) (l : List ℕ) : Bool :=
  (List.finRange k).all fun u =>
    let lu := l.getD u.val 0
    if hu : lu < k then
      (List.finRange k).all fun v =>
        let lv := l.getD v.val 0
        if hv : lv < k then T1.1 u v == T2.1 ⟨lu, hu⟩ ⟨lv, hv⟩
        else false
    else false

theorem isIsoList_perm {k : ℕ} {T1 T2 : TourMask k} (σ : Equiv.Perm (Fin k))
    (hEq : permTour σ T1 = T2) :
    isIsoList T1 T2 ((List.finRange k).map (fun j => (σ j).val)) = true := by
  unfold isIsoList
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  intro u
  have hget : ∀ w : Fin k, ((List.finRange k).map (fun j => (σ j).val)).getD w.val 0 = (σ w).val := by
    intro w
    rw [List.getD_eq_getElem?_getD]
    have hlen : w.val < ((List.finRange k).map (fun j => (σ j).val)).length := by simp [w.isLt]
    rw [List.getElem?_eq_getElem hlen]
    simp
  simp only [hget u, (σ u).isLt, ↓reduceDIte, List.all_eq_true, List.mem_finRange, true_implies]
  intro v
  simp only [hget v, (σ v).isLt, ↓reduceDIte, beq_iff_eq]
  have hT := congr_fun (congr_fun (congr_arg Subtype.val hEq) (σ u)) (σ v)
  simpa [permTour] using hT

/-- **Pure-Kernel Orbit-Stabilizer Tournament Completeness Theorem:**
If `m` representatives `reps : Fin m → TourMask k` satisfy:
1. each stabilizer bound `stabBound i > 0` divides `k!` and upper-bounds the signature-preserving
   automorphism count of `reps i`;
2. every pair `i < j` has zero signature-preserving isomorphisms; and
3. `∑ i, k! / stabBound i = 2^(k(k-1)/2)`,
then EVERY tournament `Q : OrientedGraph (Fin k)` is isomorphic to `(reps i).toOrientedGraph`
for some `i : Fin m`. -/
theorem tour_orbit_completeness {k m : ℕ}
    (reps : Fin m → TourMask k) (stabBound : Fin m → ℕ)
    (hpos : ∀ i : Fin m, 0 < stabBound i ∧ stabBound i ∣ Nat.factorial k)
    (hstab : ∀ i : Fin m,
      (matchPerms k (tourVertSig (reps i)) (tourVertSig (reps i))).countP
        (isIsoList (reps i) (reps i)) ≤ stabBound i)
    (hdisj : ∀ i j : Fin m, i < j →
      (matchPerms k (tourVertSig (reps i)) (tourVertSig (reps j))).all
        (fun l => !(isIsoList (reps i) (reps j) l)) = true)
    (hsum : ∑ i : Fin m, Nat.factorial k / stabBound i = 2 ^ (k * (k - 1) / 2)) :
    ∀ (Q : OrientedGraph (Fin k)) [DecidableRel Q.adj], Q.IsTournament →
      ∃ i : Fin m, Nonempty (Q.Iso (reps i).toOrientedGraph) := by
  -- Step 1: Upper bound (tourStab (reps i)).card ≤ stabBound i
  have hstab_le : ∀ i : Fin m, (tourStab (reps i)).card ≤ stabBound i := by
    intro i
    let toL : Equiv.Perm (Fin k) → List ℕ := fun σ => (List.finRange k).map (fun j => (σ j).val)
    have htoL_inj : Function.Injective toL := by
      intro σ₁ σ₂ hEq
      ext j
      have h1 : (toL σ₁).getD j.val 0 = (σ₁ j).val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [toL, j.isLt])]; simp [toL]
      have h2 : (toL σ₂).getD j.val 0 = (σ₂ j).val := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [toL, j.isLt])]; simp [toL]
      rw [← h1, ← h2, hEq]
    let filt := (matchPerms k (tourVertSig (reps i)) (tourVertSig (reps i))).filter
      (isIsoList (reps i) (reps i))
    have hsub : (tourStab (reps i)).image toL ⊆ filt.toFinset := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨σ, hσ, rfl⟩
      rw [tourStab, Finset.mem_filter] at hσ
      rw [List.mem_toFinset, List.mem_filter]
      refine ⟨perm_toList_mem_matchPerms σ ?_, isIsoList_perm σ hσ.2⟩
      intro v
      have := tourVertSig_permTour σ (reps i) v
      rwa [hσ.2] at this
    calc (tourStab (reps i)).card
        = ((tourStab (reps i)).image toL).card := (Finset.card_image_of_injective _ htoL_inj).symm
      _ ≤ filt.toFinset.card := Finset.card_le_card hsub
      _ ≤ filt.length := List.toFinset_card_le filt
      _ = (matchPerms k (tourVertSig (reps i)) (tourVertSig (reps i))).countP
            (isIsoList (reps i) (reps i)) := List.countP_eq_length_filter.symm
      _ ≤ stabBound i := hstab i
  -- Step 2: Lower bound each orbit size ≥ k! / stabBound i
  have horb_ge : ∀ i : Fin m, Nat.factorial k / stabBound i ≤ (tourOrbit (reps i)).card := by
    intro i
    have hOS := tourOrbit_card_mul_stab_card (reps i)
    have hsb := hstab_le i
    have ⟨hpos_i, hdvd_i⟩ := hpos i
    have hmul : (Nat.factorial k / stabBound i) * stabBound i = Nat.factorial k :=
      Nat.div_mul_cancel hdvd_i
    have hstab_pos : 0 < (tourStab (reps i)).card := by
      apply Finset.card_pos.mpr
      exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, permTour_one _⟩⟩
    have hmul_le : (Nat.factorial k / stabBound i) * (tourStab (reps i)).card ≤
        (tourOrbit (reps i)).card * (tourStab (reps i)).card := by
      calc (Nat.factorial k / stabBound i) * (tourStab (reps i)).card
          ≤ (Nat.factorial k / stabBound i) * stabBound i := Nat.mul_le_mul_left _ hsb
        _ = Nat.factorial k := hmul
        _ = (tourOrbit (reps i)).card * (tourStab (reps i)).card := hOS.symm
    exact Nat.le_of_mul_le_mul_right hmul_le hstab_pos
  -- Step 3: Orbits of distinct reps are pairwise disjoint
  have horb_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m)) (fun i => tourOrbit (reps i)) := by
    intro i _ j _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro T hTi hTj
    rcases Finset.mem_image.mp hTi with ⟨σ₁, _, h1⟩
    rcases Finset.mem_image.mp hTj with ⟨σ₂, _, h2⟩
    have hEq_ij : permTour (σ₂⁻¹ * σ₁) (reps i) = reps j := by
      rw [permTour_mul, h1, ← h2, ← permTour_mul, inv_mul_cancel, permTour_one]
    have hno_iso : ∀ a b : Fin m, a < b → ∀ τ : Equiv.Perm (Fin k), permTour τ (reps a) ≠ reps b := by
      intro a b hab τ hτ
      have hall := hdisj a b hab
      rw [List.all_eq_true] at hall
      have hmem : (List.finRange k).map (fun x => (τ x).val) ∈
          matchPerms k (tourVertSig (reps a)) (tourVertSig (reps b)) := by
        apply perm_toList_mem_matchPerms τ
        intro v
        have := tourVertSig_permTour τ (reps a) v
        rwa [hτ] at this
      have hbad := hall _ hmem
      rw [isIsoList_perm τ hτ] at hbad
      simp at hbad
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno_iso i j hlt (σ₂⁻¹ * σ₁) hEq_ij
    · have hEq_ji : permTour (σ₁⁻¹ * σ₂) (reps j) = reps i := by
        rw [permTour_mul, h2, ← h1, ← permTour_mul, inv_mul_cancel, permTour_one]
      exact hno_iso j i hgt (σ₁⁻¹ * σ₂) hEq_ji
  -- Step 4: Union of orbits has cardinality ≥ 2^(k(k-1)/2) = card (TourMask k), so equals univ
  have huniv : (Finset.univ : Finset (Fin m)).biUnion (fun i => tourOrbit (reps i)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hcard_bi : ((Finset.univ : Finset (Fin m)).biUnion (fun i => tourOrbit (reps i))).card =
        ∑ i : Fin m, (tourOrbit (reps i)).card :=
      Finset.card_biUnion (fun i hi j hj hne => horb_disj hi hj hne)
    have hge : 2 ^ (k * (k - 1) / 2) ≤ ((Finset.univ : Finset (Fin m)).biUnion (fun i => tourOrbit (reps i))).card := by
      rw [hcard_bi, ← hsum]
      exact Finset.sum_le_sum fun i _ => horb_ge i
    have hle : ((Finset.univ : Finset (Fin m)).biUnion (fun i => tourOrbit (reps i))).card ≤
        Fintype.card (TourMask k) := Finset.card_le_univ _
    rw [card_tourMask] at hle ⊢
    omega
  -- Step 5: Every tournament Q lies in some orbit, giving an explicit isomorphism
  intro Q _ hT
  let TQ := tourMaskOfGraph Q hT
  have hmem : TQ ∈ (Finset.univ : Finset (Fin m)).biUnion (fun i => tourOrbit (reps i)) := by
    rw [huniv]; exact Finset.mem_univ TQ
  rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hi⟩
  rcases Finset.mem_image.mp hi with ⟨σ, _, hσ⟩
  refine ⟨i, ⟨?_⟩⟩
  have hQeq : (permTour σ (reps i)).toOrientedGraph = Q := by
    rw [hσ]; exact tourMaskOfGraph_toOrientedGraph Q hT
  exact {
    toEquiv := σ.symm
    map_adj' := fun u v => by
      have hadj : Q.adj u v ↔ (permTour σ (reps i)).toOrientedGraph.adj u v := by
        rw [hQeq]
      rw [hadj]
      rfl
  }

end OrbitStabilizer

end SeymourSNC
