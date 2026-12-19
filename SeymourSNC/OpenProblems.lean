/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import SeymourSNC.StrongSeymourAndZeroSlack

/-!
# Open Problems Named by the Unique-Seymour-Vertex Lemmas

Two open propositions, stated only so that the hypotheses of
`forcing_outDeg_ge_three_of_unique_seymour` and `dual_perturbations_of_unique_seymour`
can be tied to them; neither is asserted or refuted anywhere in this library.

- `SinkFreeSecondSeymourVertex`: in every finite sink-free oriented graph, every vertex `v₀`
  is avoided by some Seymour vertex (equivalently, a nonempty sink-free oriented graph has at
  least two Seymour vertices).
- `WeightedSinkFreeSecondSeymourVertex`: the same, for sink-free graphs satisfying the
  vertex-weighted second neighborhood property at every positive rational weight, starting
  from a Seymour vertex `v₀`.
-/

@[expose] public section

namespace SeymourSNC

/-- Every finite sink-free oriented graph has, for each vertex `v₀`, a Seymour vertex other
than `v₀` (open). -/
def SinkFreeSecondSeymourVertex : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj],
    (∀ v : V, 0 < D.outDeg v) → ∀ v₀ : V, ∃ v : V, v ≠ v₀ ∧ D.IsSeymourVertex v

/-- Every finite sink-free oriented graph with the weighted second neighborhood property at
every positive rational weight has, for each Seymour vertex `v₀`, another Seymour vertex
(open). -/
def WeightedSinkFreeSecondSeymourVertex : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj],
    (∀ v : V, 0 < D.outDeg v) →
    (∀ η : V → ℚ, (∀ x : V, 0 < η x) → HasWeightedSNC D η) →
    ∀ v₀ : V, D.IsSeymourVertex v₀ → ∃ v : V, v ≠ v₀ ∧ D.IsSeymourVertex v

end SeymourSNC
