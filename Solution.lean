/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SeymourSNC

/-!
# Seymour's Second Neighborhood Problem — Palomar Solution Module

Re-exports the 54 compared theorems stated in `Challenge.lean`, each proved in
pure-kernel Lean 4.35 + Mathlib inside `SeymourSNC`. This module and the `SeymourSNC`
library contain zero `sorry` and zero `native_decide` and use only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`; `SeymourSNC/Verify.lean` runs
`#print axioms` on the 627 declarations explicitly queried by `Verify.lean` (not every
public definition, e.g. `SeymourSNC.SinkFreeSecondSeymourVertex` is outside that list).
`Challenge.lean` states each compared theorem with an intentional `sorry` placeholder.

Two compared theorems carry conditional hypothesis-satisfiability equivalences in
`SeymourSNC/Sanity.lean` with distinct premises (matching `Challenge.lean` and
`README.md`):
- `forcing_outDeg_ge_three_of_unique_seymour` assumes a finite sink-free oriented graph
  `D` and vertex `v₀` such that every Seymour vertex of `D` equals `v₀` (at most one
  Seymour vertex; it does not assume `v₀` itself is a Seymour vertex); `Sanity.lean`
  proves its premises are satisfiable iff `¬ SeymourSNC.SinkFreeSecondSeymourVertex`.
- `dual_perturbations_of_unique_seymour` assumes a finite sink-free oriented graph `D`
  in which `v₀` is the unique Seymour vertex AND `HasWeightedSNC D η` holds for every
  strictly positive rational weight `η`; `Sanity.lean` proves its premises are
  satisfiable iff `¬ SeymourSNC.WeightedSinkFreeSecondSeymourVertex`.
`SeymourSNC/OpenProblems.lean` states both propositions without asserting or refuting
either; Bourneuf, Charbit, Coulomb, and Thomassé (`arXiv:2611.32872`) announce that
every nonempty sink-free oriented graph has at least two Seymour vertices, which is not
formalized here, so no concrete witness is supplied for either theorem. -/
