/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Relation

import Mathlib.Tactic

/-!
# Oriented Graphs, Second Neighborhoods, Converse Symmetry, and Hall Matching Bounds

Foundational definitions and structural lemmas for `SeymourSNC` (the companion paper,
`seymour-second-neighborhood`):

- `OrientedGraph V`: loopless, asymmetric directed graphs on a vertex type `V`.
- First and second neighborhoods `outNbr`, `inNbr`, `secondOutNbr` ($N^{++}(v)$),
  `secondInNbr` ($N^{--}(v)$), their cardinalities `outDeg`, `inDeg`, `secondOutDeg`,
  `secondInDeg`, and the integer expansion slack `slack`.
- Predicates `IsSeymourVertex`, `IsSeymourTightVertex`, `IsSeymourTight`,
  `IsStrongSeymourVertex`, `MaxMatchingAtLeast`, `MaxMatchingAtMost`,
  `HasExactMaxMatching`, `IsSullivanVertex`, `IsEulerian`, `IsRegular`,
  `IsTournament`, `IsStronglyConnected`, and `IsPisaGraph` (Halkiewicz).
- Converse `D.converse` ($D^{\mathrm{rev}}$) and core reciprocity / handshaking
  identities (`secondOutNbr_converse`, `isSeymourVertex_converse_iff_in`,
  `sum_outDeg_eq_sum_inDeg`, tournament arc-sum identities).
- Exact Hall matching characterization of `IsStrongSeymourVertex` and the
  general König–Hall deficiency lower bound `maxMatchingAtLeast_of_hall_deficiency`
  (proved purely from `Finset.all_card_le_biUnion_card_iff_existsInjective'` via
  dummy-vertex augmentation).
-/

@[expose] public section

namespace SeymourSNC

open Finset

/-- A loopless, asymmetric directed graph (oriented graph) on vertex type `V`. -/
structure OrientedGraph (V : Type*) where
  /-- Directed adjacency relation `u → v`. -/
  adj : V → V → Prop
  /-- No self-loops. -/
  loopless : ∀ v, ¬ adj v v
  /-- No digons (2-cycles). -/
  asymm : ∀ {u v}, adj u v → ¬ adj v u

namespace OrientedGraph

variable {V W : Type*}

@[ext]
theorem ext {D₁ D₂ : OrientedGraph V} (h : ∀ u v, D₁.adj u v ↔ D₂.adj u v) : D₁ = D₂ := by
  cases D₁; cases D₂; simp only [mk.injEq]; funext u v; exact propext (h u v)

/-- The converse (arc-reversed) oriented graph $D^{\mathrm{rev}}$. -/
def converse (D : OrientedGraph V) : OrientedGraph V where
  adj u v := D.adj v u
  loopless v := D.loopless v
  asymm h := D.asymm h

instance converseDecidableRel (D : OrientedGraph V) [DecidableRel D.adj] :
    DecidableRel D.converse.adj :=
  fun u v => inferInstanceAs (Decidable (D.adj v u))

@[simp]
theorem converse_adj (D : OrientedGraph V) (u v : V) :
    D.converse.adj u v ↔ D.adj v u := Iff.rfl

@[simp]
theorem converse_converse (D : OrientedGraph V) : D.converse.converse = D := by
  ext u v; rfl

/-- An oriented graph is a tournament if every pair of distinct vertices is joined by an arc. -/
def IsTournament (D : OrientedGraph V) : Prop :=
  ∀ u v : V, u ≠ v → D.adj u v ∨ D.adj v u

/-- An oriented graph is strongly connected if every vertex reaches every other via a directed path. -/
def IsStronglyConnected (D : OrientedGraph V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen D.adj u v

theorem isTournament_converse_iff (D : OrientedGraph V) :
    D.converse.IsTournament ↔ D.IsTournament := by
  constructor <;> intro h u v huv <;> exact (h u v huv).symm

/-- An isomorphism of oriented graphs. -/
structure Iso (D₁ : OrientedGraph V) (D₂ : OrientedGraph W) where
  toEquiv : V ≃ W
  map_adj' : ∀ u v, D₁.adj u v ↔ D₂.adj (toEquiv u) (toEquiv v)

theorem Iso.map_adj {D₁ : OrientedGraph V} {D₂ : OrientedGraph W}
    (e : D₁.Iso D₂) (u v : V) :
    D₂.adj (e.toEquiv u) (e.toEquiv v) ↔ D₁.adj u v :=
  (e.map_adj' u v).symm

section FiniteBasic

variable [Fintype V]

/-- First out-neighborhood $N^+(v) = \{u \mid v \to u\}$. -/
def outNbr (D : OrientedGraph V) [DecidableRel D.adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => D.adj v u)

/-- First in-neighborhood $N^-(v) = \{u \mid u \to v\}$. -/
def inNbr (D : OrientedGraph V) [DecidableRel D.adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => D.adj u v)

/-- Out-degree $d^+(v) = |N^+(v)|$. -/
def outDeg (D : OrientedGraph V) [DecidableRel D.adj] (v : V) : ℕ :=
  (D.outNbr v).card

/-- In-degree $d^-(v) = |N^-(v)|$. -/
def inDeg (D : OrientedGraph V) [DecidableRel D.adj] (v : V) : ℕ :=
  (D.inNbr v).card

/-- Total number of directed arcs $|A(D)|$. -/
def arcCount (D : OrientedGraph V) [DecidableRel D.adj] : ℕ :=
  ∑ v : V, D.outDeg v

/-- An oriented graph is Eulerian if $d^+(v) = d^-(v)$ at every vertex. -/
def IsEulerian (D : OrientedGraph V) [DecidableRel D.adj] : Prop :=
  ∀ v : V, D.outDeg v = D.inDeg v

/-- An oriented graph is $k$-regular if $d^+(v) = d^-(v) = k$ at every vertex. -/
def IsRegular (D : OrientedGraph V) [DecidableRel D.adj] (k : ℕ) : Prop :=
  ∀ v : V, D.outDeg v = k ∧ D.inDeg v = k

variable (D : OrientedGraph V) [DecidableRel D.adj]

@[simp]
theorem mem_outNbr {v u : V} : u ∈ D.outNbr v ↔ D.adj v u := by
  simp [outNbr]

@[simp]
theorem mem_inNbr {v u : V} : u ∈ D.inNbr v ↔ D.adj u v := by
  simp [inNbr]

theorem not_mem_outNbr_self (v : V) : v ∉ D.outNbr v := by
  simp [D.loopless v]

theorem not_mem_inNbr_self (v : V) : v ∉ D.inNbr v := by
  simp [D.loopless v]

theorem disjoint_outNbr_inNbr (v : V) : Disjoint (D.outNbr v) (D.inNbr v) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  exact D.asymm (D.mem_outNbr.mp hu1) (D.mem_inNbr.mp hu2)

@[simp]
theorem outNbr_converse (v : V) : D.converse.outNbr v = D.inNbr v := by
  ext u; simp

@[simp]
theorem inNbr_converse (v : V) : D.converse.inNbr v = D.outNbr v := by
  ext u; simp

@[simp]
theorem outDeg_converse (v : V) : D.converse.outDeg v = D.inDeg v := by
  simp [outDeg, inDeg]

@[simp]
theorem inDeg_converse (v : V) : D.converse.inDeg v = D.outDeg v := by
  simp [outDeg, inDeg]

theorem isEulerian_of_isRegular {k : ℕ} (hreg : D.IsRegular k) : D.IsEulerian := by
  intro v; exact (hreg v).1.trans (hreg v).2.symm

theorem isEulerian_converse_iff : D.converse.IsEulerian ↔ D.IsEulerian := by
  simp [IsEulerian, eq_comm]

theorem isRegular_converse_iff (k : ℕ) : D.converse.IsRegular k ↔ D.IsRegular k := by
  simp [IsRegular, and_comm]

/-- Handshaking identity: the sum of out-degrees equals the sum of in-degrees. -/
theorem sum_outDeg_eq_sum_inDeg :
    ∑ v : V, D.outDeg v = ∑ v : V, D.inDeg v := by
  have h1 : ∀ v : V, D.outDeg v = ∑ u : V, if D.adj v u then 1 else 0 := by
    intro v; rw [outDeg, outNbr, Finset.card_filter]
  have h2 : ∀ v : V, D.inDeg v = ∑ u : V, if D.adj u v then 1 else 0 := by
    intro v; rw [inDeg, inNbr, Finset.card_filter]
  simp_rw [h1, h2]
  exact Finset.sum_comm

end FiniteBasic

section Finite

variable [Fintype V] [DecidableEq V]

/-- Second out-neighborhood $N^{++}(v) = \{w \mid w \ne v \land \neg(v \to w) \land \exists u, v \to u \land u \to w\}$. -/
def secondOutNbr (D : OrientedGraph V) [DecidableRel D.adj] (v : V) : Finset V :=
  Finset.univ.filter (fun w => w ≠ v ∧ ¬ D.adj v w ∧ ∃ u, D.adj v u ∧ D.adj u w)

/-- Second in-neighborhood $N^{--}(v) = \{w \mid w \ne v \land \neg(w \to v) \land \exists u, w \to u \land u \to v\}$. -/
def secondInNbr (D : OrientedGraph V) [DecidableRel D.adj] (v : V) : Finset V :=
  Finset.univ.filter (fun w => w ≠ v ∧ ¬ D.adj w v ∧ ∃ u, D.adj w u ∧ D.adj u v)

/-- Second out-degree $d^{++}(v) = |N^{++}(v)|$. -/
def secondOutDeg (D : OrientedGraph V) [DecidableRel D.adj] (v : V) : ℕ :=
  (D.secondOutNbr v).card

/-- Second in-degree $d^{--}(v) = |N^{--}(v)|$. -/
def secondInDeg (D : OrientedGraph V) [DecidableRel D.adj] (v : V) : ℕ :=
  (D.secondInNbr v).card

/-- Integer Seymour expansion slack $\sigma_D(v) = |N^{++}(v)| - |N^+(v)|$. -/
def slack (D : OrientedGraph V) [DecidableRel D.adj] (v : V) : ℤ :=
  (D.secondOutDeg v : ℤ) - (D.outDeg v : ℤ)

/-- A vertex $v$ is a Seymour vertex if $|N^{++}(v)| \ge |N^+(v)|$. -/
def IsSeymourVertex (D : OrientedGraph V) [DecidableRel D.adj] (v : V) : Prop :=
  D.outDeg v ≤ D.secondOutDeg v

/-- A vertex $v$ is Seymour-tight (zero-slack) if $|N^{++}(v)| = |N^+(v)|$. -/
def IsSeymourTightVertex (D : OrientedGraph V) [DecidableRel D.adj] (v : V) : Prop :=
  D.secondOutDeg v = D.outDeg v

/-- An oriented graph is Seymour-tight if every vertex has $|N^{++}(v)| = |N^+(v)|$. -/
def IsSeymourTight (D : OrientedGraph V) [DecidableRel D.adj] : Prop :=
  ∀ v : V, D.IsSeymourTightVertex v

/-- A vertex $v$ is a Sullivan vertex if $|N^{++}(v)| \ge |N^-(v)|$. -/
def IsSullivanVertex (D : OrientedGraph V) [DecidableRel D.adj] (v : V) : Prop :=
  D.inDeg v ≤ D.secondOutDeg v

/-- A Halkiewicz Pisa graph: strongly connected with $\max_v \sigma_D(v) = 0$. -/
def IsPisaGraph (D : OrientedGraph V) [DecidableRel D.adj] : Prop :=
  D.IsStronglyConnected ∧
    (∀ v : V, D.secondOutDeg v ≤ D.outDeg v) ∧
    (∃ v : V, D.secondOutDeg v = D.outDeg v)

/-- A vertex $v$ is a strong Seymour vertex if there is an injective matching along arcs
of $D$ from $N^+(v)$ into $N^{++}(v)$. -/
def IsStrongSeymourVertex (D : OrientedGraph V) [DecidableRel D.adj] (v : V) : Prop :=
  ∃ f : V → V,
    Set.InjOn f (D.outNbr v : Set V) ∧
    ∀ u ∈ D.outNbr v, f u ∈ D.secondOutNbr v ∧ D.adj u (f u)

/-- There exists an arc-matching of size $m$ from $N^+(v)$ into $N^{++}(v)$. -/
def MaxMatchingAtLeast (D : OrientedGraph V) [DecidableRel D.adj] (v : V) (m : ℕ) : Prop :=
  ∃ S : Finset V, S ⊆ D.outNbr v ∧ S.card = m ∧
    ∃ f : V → V, Set.InjOn f (S : Set V) ∧
      ∀ u ∈ S, f u ∈ D.secondOutNbr v ∧ D.adj u (f u)

/-- Every arc-matching from $N^+(v)$ into $N^{++}(v)$ has size at most $m$. -/
def MaxMatchingAtMost (D : OrientedGraph V) [DecidableRel D.adj] (v : V) (m : ℕ) : Prop :=
  ∀ S : Finset V, S ⊆ D.outNbr v →
    (∃ f : V → V, Set.InjOn f (S : Set V) ∧
      ∀ u ∈ S, f u ∈ D.secondOutNbr v ∧ D.adj u (f u)) →
    S.card ≤ m

/-- The maximum arc-matching size $\nu(v)$ from $N^+(v)$ to $N^{++}(v)$ equals $m$. -/
def HasExactMaxMatching (D : OrientedGraph V) [DecidableRel D.adj] (v : V) (m : ℕ) : Prop :=
  D.MaxMatchingAtLeast v m ∧ D.MaxMatchingAtMost v m

variable (D : OrientedGraph V) [DecidableRel D.adj]

@[simp]
theorem mem_secondOutNbr {v w : V} :
    w ∈ D.secondOutNbr v ↔ w ≠ v ∧ ¬ D.adj v w ∧ ∃ u, D.adj v u ∧ D.adj u w := by
  simp [secondOutNbr]

@[simp]
theorem mem_secondInNbr {v w : V} :
    w ∈ D.secondInNbr v ↔ w ≠ v ∧ ¬ D.adj w v ∧ ∃ u, D.adj w u ∧ D.adj u v := by
  simp [secondInNbr]

theorem not_mem_secondOutNbr_self (v : V) : v ∉ D.secondOutNbr v := by
  simp

theorem not_mem_secondInNbr_self (v : V) : v ∉ D.secondInNbr v := by
  simp

theorem disjoint_outNbr_secondOutNbr (v : V) : Disjoint (D.outNbr v) (D.secondOutNbr v) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  exact (D.mem_secondOutNbr.mp hu2).2.1 (D.mem_outNbr.mp hu1)

theorem disjoint_inNbr_secondInNbr (v : V) : Disjoint (D.inNbr v) (D.secondInNbr v) := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  exact (D.mem_secondInNbr.mp hu2).2.1 (D.mem_inNbr.mp hu1)

@[simp]
theorem secondOutNbr_converse (v : V) : D.converse.secondOutNbr v = D.secondInNbr v := by
  ext w
  simp only [mem_secondOutNbr, mem_secondInNbr, converse_adj]
  constructor
  · rintro ⟨hne, hna, u, h1, h2⟩; exact ⟨hne, hna, u, h2, h1⟩
  · rintro ⟨hne, hna, u, h1, h2⟩; exact ⟨hne, hna, u, h2, h1⟩

@[simp]
theorem secondInNbr_converse (v : V) : D.converse.secondInNbr v = D.secondOutNbr v := by
  ext w
  simp only [mem_secondInNbr, mem_secondOutNbr, converse_adj]
  constructor
  · rintro ⟨hne, hna, u, h1, h2⟩; exact ⟨hne, hna, u, h2, h1⟩
  · rintro ⟨hne, hna, u, h1, h2⟩; exact ⟨hne, hna, u, h2, h1⟩

@[simp]
theorem secondOutDeg_converse (v : V) : D.converse.secondOutDeg v = D.secondInDeg v := by
  simp [secondOutDeg, secondInDeg]

@[simp]
theorem secondInDeg_converse (v : V) : D.converse.secondInDeg v = D.secondOutDeg v := by
  simp [secondOutDeg, secondInDeg]

theorem isSeymourVertex_converse_iff_in (v : V) :
    D.converse.IsSeymourVertex v ↔ D.inDeg v ≤ D.secondInDeg v := by
  simp [IsSeymourVertex]

theorem isSeymourTight_converse_iff :
    D.converse.IsSeymourTight ↔ ∀ v : V, D.secondInDeg v = D.inDeg v := by
  simp [IsSeymourTight, IsSeymourTightVertex]

/-- In any oriented graph, twice the number of arcs inside a subset `S` is at most
`|S| * (|S| - 1)`. -/
theorem two_mul_sum_outDeg_in_subset_le (S : Finset V) :
    2 * ∑ u ∈ S, (D.outNbr u ∩ S).card ≤ S.card * (S.card - 1) := by
  have hcard : ∀ u ∈ S, (D.outNbr u ∩ S).card = ∑ w ∈ S, if D.adj u w then 1 else 0 := by
    intro u _
    have : D.outNbr u ∩ S = S.filter (fun w => D.adj u w) := by
      ext w; simp [and_comm]
    rw [this, Finset.card_filter]
  rw [Finset.sum_congr rfl hcard]
  have hcomm : ∑ u ∈ S, ∑ w ∈ S, (if D.adj u w then 1 else 0) =
      ∑ u ∈ S, ∑ w ∈ S, (if D.adj w u then 1 else 0) := Finset.sum_comm
  have htwo : 2 * ∑ u ∈ S, ∑ w ∈ S, (if D.adj u w then 1 else 0) =
      ∑ u ∈ S, ∑ w ∈ S, ((if D.adj u w then 1 else 0) + (if D.adj w u then 1 else 0)) := by
    rw [two_mul]
    conv_lhs => rhs; rw [hcomm]
    simp_rw [← Finset.sum_add_distrib]
  rw [htwo]
  have hbound : ∑ u ∈ S, ∑ w ∈ S,
      ((if D.adj u w then 1 else 0) + (if D.adj w u then 1 else 0)) ≤
      ∑ u ∈ S, ∑ w ∈ S, (if u ≠ w then 1 else 0) := by
    apply Finset.sum_le_sum; intro u _
    apply Finset.sum_le_sum; intro w _
    by_cases heq : u = w
    · subst heq; simp [D.loopless u]
    · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte]
      by_cases h1 : D.adj u w
      · have h2 : ¬ D.adj w u := D.asymm h1
        simp [h1, h2]
      · by_cases h2 : D.adj w u <;> simp [h1, h2]
  refine hbound.trans_eq ?_
  have hinner : ∀ u ∈ S, ∑ w ∈ S, (if u ≠ w then 1 else 0) = S.card - 1 := by
    intro u hu
    rw [← Finset.card_filter]
    have : S.filter (fun w => u ≠ w) = S.erase u := by
      ext w; simp [ne_comm, and_comm]
    rw [this, Finset.card_erase_of_mem hu]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

/-- In a tournament, twice the number of arcs inside a subset `S` equals `|S| * (|S| - 1)`. -/
theorem two_mul_sum_outDeg_in_subset_eq_of_isTournament (hT : D.IsTournament) (S : Finset V) :
    2 * ∑ u ∈ S, (D.outNbr u ∩ S).card = S.card * (S.card - 1) := by
  have hcard : ∀ u ∈ S, (D.outNbr u ∩ S).card = ∑ w ∈ S, if D.adj u w then 1 else 0 := by
    intro u _
    have : D.outNbr u ∩ S = S.filter (fun w => D.adj u w) := by
      ext w; simp [and_comm]
    rw [this, Finset.card_filter]
  rw [Finset.sum_congr rfl hcard]
  have hcomm : ∑ u ∈ S, ∑ w ∈ S, (if D.adj u w then 1 else 0) =
      ∑ u ∈ S, ∑ w ∈ S, (if D.adj w u then 1 else 0) := Finset.sum_comm
  have htwo : 2 * ∑ u ∈ S, ∑ w ∈ S, (if D.adj u w then 1 else 0) =
      ∑ u ∈ S, ∑ w ∈ S, ((if D.adj u w then 1 else 0) + (if D.adj w u then 1 else 0)) := by
    rw [two_mul]
    conv_lhs => rhs; rw [hcomm]
    simp_rw [← Finset.sum_add_distrib]
  rw [htwo]
  have heq : ∑ u ∈ S, ∑ w ∈ S,
      ((if D.adj u w then 1 else 0) + (if D.adj w u then 1 else 0)) =
      ∑ u ∈ S, ∑ w ∈ S, (if u ≠ w then 1 else 0) := by
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro w _
    by_cases h : u = w
    · subst h; simp [D.loopless u]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      rcases hT u w h with h1 | h2
      · simp [h1, D.asymm h1]
      · simp [h2, D.asymm h2]
  rw [heq]
  have hinner : ∀ u ∈ S, ∑ w ∈ S, (if u ≠ w then 1 else 0) = S.card - 1 := by
    intro u hu
    rw [← Finset.card_filter]
    have : S.filter (fun w => u ≠ w) = S.erase u := by
      ext w; simp [ne_comm, and_comm]
    rw [this, Finset.card_erase_of_mem hu]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

/-- In a tournament, every vertex distinct from `v` lies in `outNbr v` or `inNbr v`. -/
theorem outNbr_union_inNbr_of_isTournament (hT : D.IsTournament) (v : V) :
    insert v (D.outNbr v ∪ D.inNbr v) = Finset.univ := by
  ext u
  simp only [mem_insert, mem_union, mem_outNbr, mem_inNbr, mem_univ, iff_true]
  by_cases h : u = v
  · exact Or.inl h
  · exact Or.inr (hT v u (Ne.symm h))

/-- In a tournament, `1 + outDeg v + inDeg v = |V|`. -/
theorem card_eq_one_add_outDeg_add_inDeg_of_isTournament (hT : D.IsTournament) (v : V) :
    Fintype.card V = 1 + D.outDeg v + D.inDeg v := by
  have h := congr_arg Finset.card (D.outNbr_union_inNbr_of_isTournament hT v)
  rw [Finset.card_univ] at h
  have hv : v ∉ D.outNbr v ∪ D.inNbr v := by
    simp [D.not_mem_outNbr_self, D.not_mem_inNbr_self]
  rw [Finset.card_insert_of_notMem hv,
      Finset.card_union_of_disjoint (D.disjoint_outNbr_inNbr v)] at h
  unfold outDeg inDeg
  omega

/-- Every sink (`outDeg v = 0`) is trivially a strong Seymour vertex. -/
theorem isStrongSeymourVertex_of_outDeg_zero {v : V} (h0 : D.outDeg v = 0) :
    D.IsStrongSeymourVertex v := by
  refine ⟨id, Set.injOn_id _, ?_⟩
  intro u hu
  have hempty : D.outNbr v = ∅ := Finset.card_eq_zero.mp h0
  rw [hempty] at hu
  exact absurd hu (Finset.notMem_empty u)

/-- Every strong Seymour vertex is an ordinary Seymour vertex. -/
theorem isSeymourVertex_of_isStrongSeymourVertex {v : V} (hs : D.IsStrongSeymourVertex v) :
    D.IsSeymourVertex v := by
  rcases hs with ⟨f, hinj, hmap⟩
  unfold IsSeymourVertex outDeg secondOutDeg
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
  exact (hmap u hu).1

theorem isStrongSeymourVertex_iff_maxMatchingAtLeast (v : V) :
    D.IsStrongSeymourVertex v ↔ D.MaxMatchingAtLeast v (D.outDeg v) := by
  constructor
  · rintro ⟨f, hinj, hmap⟩
    exact ⟨D.outNbr v, Subset.rfl, rfl, f, hinj, hmap⟩
  · rintro ⟨S, hSsub, hScard, f, hinj, hmap⟩
    have hSeq : S = D.outNbr v := Finset.eq_of_subset_of_card_le hSsub (by rw [hScard]; rfl)
    subst hSeq
    exact ⟨f, hinj, hmap⟩

/-- Exact Hall's Marriage Theorem characterization of `IsStrongSeymourVertex`. -/
theorem isStrongSeymourVertex_iff_hall (v : V) :
    D.IsStrongSeymourVertex v ↔
      ∀ S : Finset V, S ⊆ D.outNbr v →
        S.card ≤ (S.biUnion (fun u => D.outNbr u ∩ D.secondOutNbr v)).card := by
  constructor
  · rintro ⟨f, hinj, hmap⟩ S hS
    have hinjS : Set.InjOn f (S : Set V) := hinj.mono (by exact_mod_cast hS)
    rw [← Finset.card_image_of_injOn hinjS]
    apply Finset.card_le_card
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
    have hu' := hmap u (hS hu)
    exact Finset.mem_inter.mpr ⟨D.mem_outNbr.mpr hu'.2, hu'.1⟩
  · intro hHall
    let t : {u : V // u ∈ D.outNbr v} → Finset V :=
      fun u => D.outNbr u.1 ∩ D.secondOutNbr v
    have hHall' : ∀ s : Finset {u : V // u ∈ D.outNbr v}, s.card ≤ (s.biUnion t).card := by
      intro s
      let S : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
      have hSsub : S ⊆ D.outNbr v := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
        exact u.2
      have hbi : s.biUnion t = S.biUnion (fun u => D.outNbr u ∩ D.secondOutNbr v) := by
        ext w
        simp [S, t]
      rw [hbi, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      exact hHall S hSsub
    obtain ⟨g, hginj, hgmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall'
    refine ⟨fun u => if h : u ∈ D.outNbr v then g ⟨u, h⟩ else u, ?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂ hEq
      have hu₁' : u₁ ∈ D.outNbr v := hu₁
      have hu₂' : u₂ ∈ D.outNbr v := hu₂
      simp only [hu₁', hu₂', ↓reduceDIte] at hEq
      exact congr_arg Subtype.val (hginj hEq)
    · intro u hu
      simp only [hu, ↓reduceDIte]
      have hmem := Finset.mem_inter.mp (hgmem ⟨u, hu⟩)
      exact ⟨hmem.2, D.mem_outNbr.mp hmem.1⟩

/-- Pigeonhole matching upper bound from a single Hall witness `S ⊆ N^+(v)`. -/
theorem maxMatchingAtMost_of_hall_witness {v : V} {S : Finset V} (hS : S ⊆ D.outNbr v) :
    D.MaxMatchingAtMost v
      (D.outDeg v - S.card + (S.biUnion (fun u => D.outNbr u ∩ D.secondOutNbr v)).card) := by
  intro M hMsub ⟨f, hinj, hmap⟩
  let M1 := M ∩ S
  let M2 := M \ S
  have hdisjM : Disjoint M1 M2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hMcard : M.card = M1.card + M2.card := by
    have hunion : M1 ∪ M2 = M := by
      ext x; simp only [M1, M2, mem_union, mem_inter, mem_sdiff]
      by_cases hx : x ∈ S <;> simp [hx]
    rw [← Finset.card_union_of_disjoint hdisjM, hunion]
  have hM1le : M1.card ≤ (S.biUnion (fun u => D.outNbr u ∩ D.secondOutNbr v)).card := by
    have hinj1 : Set.InjOn f (M1 : Set V) := hinj.mono (by
      intro x hx; exact (Finset.mem_inter.mp hx).1)
    rw [← Finset.card_image_of_injOn hinj1]
    apply Finset.card_le_card
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    rcases Finset.mem_inter.mp hu with ⟨huM, huS⟩
    have hm := hmap u huM
    exact Finset.mem_biUnion.mpr ⟨u, huS, Finset.mem_inter.mpr ⟨D.mem_outNbr.mpr hm.2, hm.1⟩⟩
  have hM2le : M2.card ≤ D.outDeg v - S.card := by
    have hsub : M2 ⊆ D.outNbr v \ S := Finset.sdiff_subset_sdiff hMsub Subset.rfl
    have hcard_sdiff : (D.outNbr v \ S).card = D.outDeg v - S.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS]; rfl
    exact (Finset.card_le_card hsub).trans_eq hcard_sdiff
  omega

/-- König–Hall deficiency lower bound: if every nonempty `S ⊆ N^+(v)` satisfies
`|S| ≤ |N_{N^{++}(v)}(S)| + d`, then `v` admits an arc-matching of size at least
`d^+(v) - d`. Proved purely from finite Hall's Marriage Theorem via `V ⊕ Fin d`. -/
theorem maxMatchingAtLeast_of_hall_deficiency {v : V} {d : ℕ}
    (hdef : ∀ S : Finset V, S ⊆ D.outNbr v → S.Nonempty →
      S.card ≤ (S.biUnion (fun u => D.outNbr u ∩ D.secondOutNbr v)).card + d) :
    D.MaxMatchingAtLeast v (D.outDeg v - d) := by
  let t : {u : V // u ∈ D.outNbr v} → Finset (V ⊕ Fin d) :=
    fun u =>
      (D.outNbr u.1 ∩ D.secondOutNbr v).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ : Finset (Fin d)).map ⟨Sum.inr, Sum.inr_injective⟩
  have hHall : ∀ s : Finset {u : V // u ∈ D.outNbr v}, s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s.Nonempty
    · let S : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
      have hSsub : S ⊆ D.outNbr v := by
        intro x hx; rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2
      have hSne : S.Nonempty := hs.map
      have hbi : s.biUnion t =
          (S.biUnion (fun u => D.outNbr u ∩ D.secondOutNbr v)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ : Finset (Fin d)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x
        rcases x with w | j
        · simp [S, t]
        · constructor
          · intro _
            exact Finset.mem_union_right _
              (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
          · intro _
            rcases hs with ⟨u, hu⟩
            refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
            exact Finset.mem_union_right _
              (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      rw [hbi]
      have hdisj : Disjoint
          ((S.biUnion (fun u => D.outNbr u ∩ D.secondOutNbr v)).map ⟨Sum.inl, Sum.inl_injective⟩)
          ((Finset.univ : Finset (Fin d)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩
        exact Sum.inl_ne_inr h.symm
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
          Finset.card_univ, Fintype.card_fin]
      have hsc : s.card = S.card := (Finset.card_map _).symm
      rw [hsc]
      exact hdef S hSsub hSne
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
  obtain ⟨g, hginj, hgmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  let goodSub : Finset {u : V // u ∈ D.outNbr v} :=
    Finset.univ.filter (fun u => (g u).isLeft)
  let badSub : Finset {u : V // u ∈ D.outNbr v} :=
    Finset.univ.filter (fun u => !(g u).isLeft)
  have hpart : goodSub.card + badSub.card = D.outDeg v := by
    have hdisj : Disjoint goodSub badSub := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      simp only [goodSub, badSub, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      simp [hu1] at hu2
    have hunion : goodSub ∪ badSub = Finset.univ := by
      ext u; simp only [goodSub, badSub, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      cases (g u).isLeft <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe]
    rfl
  have hbad : badSub.card ≤ d := by
    have hinjBad : Set.InjOn g (badSub : Set {u : V // u ∈ D.outNbr v}) :=
      hginj.injOn
    have hsub : badSub.image g ⊆ (Finset.univ : Finset (Fin d)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      simp only [badSub, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      cases hx' : g u with
      | inl w => simp [hx'] at hu
      | inr j => exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
    calc badSub.card = (badSub.image g).card := (Finset.card_image_of_injOn hinjBad).symm
      _ ≤ ((Finset.univ : Finset (Fin d)).map ⟨Sum.inr, Sum.inr_injective⟩).card :=
          Finset.card_le_card hsub
      _ = d := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hgood_ge : D.outDeg v - d ≤ goodSub.card := by omega
  obtain ⟨Ssub, hSsub_le, hSsub_card⟩ := Finset.exists_subset_card_eq hgood_ge
  let S : Finset V := Ssub.map ⟨Subtype.val, Subtype.val_injective⟩
  let f : V → V := fun u => if h : u ∈ D.outNbr v then (g ⟨u, h⟩).elim id (fun _ => u) else u
  have hfval : ∀ x : {u : V // u ∈ D.outNbr v}, f x.1 = (g x).elim id (fun _ => x.1) := by
    intro x; simp only [f, x.2, ↓reduceDIte]
  refine ⟨S, ?_, ?_, f, ?_, ?_⟩
  · intro x hx; rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2
  · rw [Finset.card_map]; exact hSsub_card
  · intro u₁ hu₁ u₂ hu₂ hEq
    rcases Finset.mem_map.mp hu₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_map.mp hu₂ with ⟨x₂, hx₂, rfl⟩
    dsimp only [Function.Embedding.coeFn_mk] at hEq ⊢
    have hx₁g := (Finset.mem_filter.mp (hSsub_le hx₁)).2
    have hx₂g := (Finset.mem_filter.mp (hSsub_le hx₂)).2
    have hEq' : (g x₁).elim id (fun _ => x₁.1) = (g x₂).elim id (fun _ => x₂.1) := by
      rwa [← hfval x₁, ← hfval x₂]
    cases h1 : g x₁ with
    | inr _ => simp [h1] at hx₁g
    | inl w₁ =>
      cases h2 : g x₂ with
      | inr _ => simp [h2] at hx₂g
      | inl w₂ =>
        rw [h1, h2] at hEq'
        simp only [Sum.elim_inl, id_eq] at hEq'
        have hgEq : g x₁ = g x₂ := by rw [h1, h2, hEq']
        exact congr_arg Subtype.val (hginj hgEq)
  · intro u hu
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    dsimp only [Function.Embedding.coeFn_mk]
    have hxg := (Finset.mem_filter.mp (hSsub_le hx)).2
    rw [hfval x]
    cases hgx : g x with
    | inr _ => simp [hgx] at hxg
    | inl w =>
      simp only [Sum.elim_inl, id_eq]
      have hmem := hgmem x
      rw [hgx] at hmem
      simp only [t, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false] at hmem
      rcases hmem with ⟨w', hw', rfl⟩
      have hi := Finset.mem_inter.mp hw'
      exact ⟨hi.2, D.mem_outNbr.mp hi.1⟩

omit [DecidableEq V] in
/-- Graph isomorphism preserves `outNbr`. -/
theorem Iso.map_outNbr [Fintype W] [DecidableEq W]
    {D₁ : OrientedGraph V} {D₂ : OrientedGraph W}
    [DecidableRel D₁.adj] [DecidableRel D₂.adj]
    (e : D₁.Iso D₂) (v : V) :
    D₂.outNbr (e.toEquiv v) = (D₁.outNbr v).map e.toEquiv.toEmbedding := by
  ext w
  simp only [mem_outNbr, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · intro h
    refine ⟨e.toEquiv.symm w, ?_, e.toEquiv.apply_symm_apply w⟩
    have h' := (e.map_adj v (e.toEquiv.symm w)).mp
    rw [e.toEquiv.apply_symm_apply] at h'
    exact h' h
  · rintro ⟨u, hu, rfl⟩
    exact (e.map_adj v u).mpr hu

/-- Graph isomorphism preserves `secondOutNbr`. -/
theorem Iso.map_secondOutNbr [Fintype W] [DecidableEq W]
    {D₁ : OrientedGraph V} {D₂ : OrientedGraph W}
    [DecidableRel D₁.adj] [DecidableRel D₂.adj]
    (e : D₁.Iso D₂) (v : V) :
    D₂.secondOutNbr (e.toEquiv v) = (D₁.secondOutNbr v).map e.toEquiv.toEmbedding := by
  ext w
  simp only [mem_secondOutNbr, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨hne, hna, u, h1, h2⟩
    refine ⟨e.toEquiv.symm w, ⟨?_, ?_, e.toEquiv.symm u, ?_, ?_⟩, e.toEquiv.apply_symm_apply w⟩
    · intro heq; apply hne; rw [← heq, e.toEquiv.apply_symm_apply]
    · intro hadj; apply hna
      have h' := (e.map_adj v (e.toEquiv.symm w)).mpr hadj
      rwa [e.toEquiv.apply_symm_apply] at h'
    · have h' := (e.map_adj v (e.toEquiv.symm u)).mp
      rw [e.toEquiv.apply_symm_apply] at h'
      exact h' h1
    · have h' := (e.map_adj (e.toEquiv.symm u) (e.toEquiv.symm w)).mp
      rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h'
      exact h' h2
  · rintro ⟨w', ⟨hne, hna, u', h1, h2⟩, rfl⟩
    refine ⟨fun h => hne (e.toEquiv.injective h), fun h => hna ((e.map_adj v w').mp h),
      e.toEquiv u', (e.map_adj v u').mpr h1, (e.map_adj u' w').mpr h2⟩

/-- Graph isomorphism preserves strong Seymour vertices. -/
theorem Iso.isStrongSeymourVertex_iff [Fintype W] [DecidableEq W]
    {D₁ : OrientedGraph V} {D₂ : OrientedGraph W}
    [DecidableRel D₁.adj] [DecidableRel D₂.adj]
    (e : D₁.Iso D₂) (v : V) :
    D₂.IsStrongSeymourVertex (e.toEquiv v) ↔ D₁.IsStrongSeymourVertex v := by
  constructor
  · rintro ⟨f, hinj, hmap⟩
    let g : V → V := fun u => e.toEquiv.symm (f (e.toEquiv u))
    refine ⟨g, ?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂ hEq
      have h1 : e.toEquiv u₁ ∈ D₂.outNbr (e.toEquiv v) := by
        rw [e.map_outNbr]; exact Finset.mem_map.mpr ⟨u₁, hu₁, rfl⟩
      have h2 : e.toEquiv u₂ ∈ D₂.outNbr (e.toEquiv v) := by
        rw [e.map_outNbr]; exact Finset.mem_map.mpr ⟨u₂, hu₂, rfl⟩
      exact e.toEquiv.injective (hinj h1 h2 (e.toEquiv.symm.injective hEq))
    · intro u hu
      have hu2 : e.toEquiv u ∈ D₂.outNbr (e.toEquiv v) := by
        rw [e.map_outNbr]; exact Finset.mem_map.mpr ⟨u, hu, rfl⟩
      have ⟨hmem, hadj⟩ := hmap (e.toEquiv u) hu2
      rw [e.map_secondOutNbr] at hmem
      rcases Finset.mem_map.mp hmem with ⟨w', hw', hwEq⟩
      have hwEq' : e.toEquiv w' = f (e.toEquiv u) := hwEq
      have hgu : g u = w' := by simp [g, ← hwEq']
      rw [hgu]
      exact ⟨hw', (e.map_adj u w').mp (hwEq'.symm ▸ hadj)⟩
  · rintro ⟨f, hinj, hmap⟩
    let g : W → W := fun w => e.toEquiv (f (e.toEquiv.symm w))
    refine ⟨g, ?_, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      have hw₁' : e.toEquiv.symm w₁ ∈ D₁.outNbr v := by
        rw [e.map_outNbr] at hw₁
        rcases Finset.mem_map.mp hw₁ with ⟨u, hu, huEq⟩
        have huEq' : e.toEquiv u = w₁ := huEq
        rw [← huEq', e.toEquiv.symm_apply_apply]
        exact hu
      have hw₂' : e.toEquiv.symm w₂ ∈ D₁.outNbr v := by
        rw [e.map_outNbr] at hw₂
        rcases Finset.mem_map.mp hw₂ with ⟨u, hu, huEq⟩
        have huEq' : e.toEquiv u = w₂ := huEq
        rw [← huEq', e.toEquiv.symm_apply_apply]
        exact hu
      exact e.toEquiv.symm.injective (hinj hw₁' hw₂' (e.toEquiv.injective hEq))
    · intro w hw
      rw [e.map_outNbr] at hw
      rcases Finset.mem_map.mp hw with ⟨u, hu, huEq⟩
      have huEq' : e.toEquiv u = w := huEq
      have hgw : g w = e.toEquiv (f u) := by simp [g, ← huEq']
      rw [hgw, ← huEq']
      have ⟨hmem, hadj⟩ := hmap u hu
      refine ⟨?_, (e.map_adj u (f u)).mpr hadj⟩
      rw [e.map_secondOutNbr]
      exact Finset.mem_map.mpr ⟨f u, hmem, rfl⟩

end Finite

end OrientedGraph

end SeymourSNC
