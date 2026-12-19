/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import SeymourSNC.FarkasEngine

import Mathlib.Tactic

/-!
# Theorem 2.5 (Parts 1, 2, & 3a): $k \le 5$ Impossibility, $k = 6$ / $n = 36$ Dzitsoev Uniqueness, & 1-Arc Deletions

Formalizes Parts (1), (2), and (3a) of Theorem 2.5 of the companion paper (`seymour-second-neighborhood`):

- **Prior-work attribution & scope:**
  `njallskarp/math_source_code_open` (`2026-09-04`) proved $k = 6$ Dzitsoev quotient uniqueness
  and $n = 36$ minimum across all 56 6-tournaments, for independent-set-fiber and
  transitive-tournament-fiber blowups; `sunnyspot114514/strong-seymour-order13-verification`
  (`2026-08-07`) constructed Strong-Seymour tournament counterexamples of orders 21, 23, and 24;
  `Morten-Ness/StrongSeymour` (`2026-07-23`) gave a 36-vertex cyclic-fiber tournament on $Q$.
  Every minimality and classification statement here concerns only `emptyBlowup`
  (independent-set fibers) and `ttBlowup` (transitive-tournament fibers), never arbitrary
  lexicographic blowups: with arbitrary tournament fibers, those 21-, 23-, and 24-vertex
  counterexamples would already be single-fiber blowups. Thus $n = 36$ is the minimum order
  only among `emptyBlowup`/`ttBlowup` blowups of tournaments on at most $6$ vertices, not the
  general minimum order.
- **Theorem 2.5(1) (`theorem25_k_le_five_impossibility`):**
  Unconditional pure-kernel proof via Orbit-Stabilizer Completeness + unbounded Farkas trees
  that for EVERY $k \in \{1, 2, 3, 4, 5\}$, EVERY labeled tournament $Q$ on `Fin k`
  (all `1 + 2 + 8 + 64 + 1,024 = 1,099` labeled tournaments), and EVERY unbounded positive weight
  vector $\mathbf{n} : \mathrm{Fin}\, k \to \mathbb{N}_{\ge 1}$, BOTH `emptyBlowup Q n` and
  `ttBlowup Q n` contain a strong Seymour vertex.
- **Theorem 2.5(2) (`theorem25_k6_dzitsoev_uniqueness_and_min36`, `dzitsoev_36_witness`):**
  Unconditional pure-kernel proof via Orbit-Stabilizer Completeness (all `56` classes covering
  all `32,768` labeled 6-tournaments) + unbounded Farkas trees + integer LP duals that EVERY
  no-strong `emptyBlowup` or `ttBlowup` of ANY 6-tournament has $Q \cong \mathrm{DzitsoevQ}$ AND $\sum n_i \ge 36$;
  certified sharp at `(7, 3, 11, 3, 9, 3)` (`509` arcs empty-fiber, `630` arcs TT-fiber, `0` strong
  Seymour vertices).
- **Theorem 2.5(3a) (`theorem25_dzitsoev_del1_rigidity`, `dzitsoev_del05_51_witness`):**
  Across all `15` 1-arc deletions of `DzitsoevQ`, the `14` deletions $a \ne (0, 5)$ are
  unbounded-Farkas infeasible, while `DzitsoevQ \ {(0, 5)}` satisfies $\sum n_i \ge 51$,
  attained by `(8, 7, 16, 3, 14, 3)` (`985` arcs empty-fiber, `0` strong Seymour vertices).
-/

@[expose] public section

namespace SeymourSNC

open Finset OrientedGraph

/-! ## Dzitsoev's 6-Vertex Tournament $Q$ (`arXiv:2607.18047v2` Remark 3.1) -/

/-- Out-adjacency bitmasks of Dzitsoev's 6-vertex tournament $Q$. -/
def dzitsoevOutMask (i : Fin 6) : ℕ :=
  if i.val = 0 then 50
  else if i.val = 1 then 56
  else if i.val = 2 then 11
  else if i.val = 3 then 17
  else if i.val = 4 then 36
  else 12

/-- Dzitsoev's 6-vertex tournament `DzitsoevQ` as a `TourMask 6`. -/
theorem dzitsoevOutMask_loop : ∀ i : Fin 6, (dzitsoevOutMask i).testBit i.val = false := by
  intro i; fin_cases i <;> decide

theorem dzitsoevOutMask_tour :
    ∀ i j : Fin 6, i ≠ j → (dzitsoevOutMask i).testBit j.val = !(dzitsoevOutMask j).testBit i.val := by
  intro i j hne; revert hne; fin_cases i <;> fin_cases j <;> decide

def dzitsoevTourMask : TourMask 6 :=
  tourMaskOfOutMasks dzitsoevOutMask dzitsoevOutMask_loop dzitsoevOutMask_tour

/-- Dzitsoev's 6-vertex tournament `DzitsoevQ : OrientedGraph (Fin 6)`. -/
def DzitsoevQ : OrientedGraph (Fin 6) := dzitsoevTourMask.toOrientedGraph

instance dzitsoevQDecidableRel : DecidableRel DzitsoevQ.adj := tourMaskGraphDecidableRel dzitsoevTourMask

theorem DzitsoevQ_isTournament : DzitsoevQ.IsTournament :=
  dzitsoevTourMask.toOrientedGraph_isTournament

theorem DzitsoevQ_arcCount : DzitsoevQ.arcCount = 15 := by decide

/-- Helper: delete a single directed arc `(u, v)` from an oriented graph `Q`. -/
def delOneArc {V : Type*} [DecidableEq V] (Q : OrientedGraph V) (u v : V) : OrientedGraph V where
  adj a b := Q.adj a b ∧ ¬ (a = u ∧ b = v)
  loopless a h := Q.loopless a h.1
  asymm h1 h2 := Q.asymm h1.1 h2.1

instance delOneArcDecidableRel {V : Type*} [DecidableEq V] (Q : OrientedGraph V) [DecidableRel Q.adj]
    (u v : V) : DecidableRel (delOneArc Q u v).adj :=
  fun a b => inferInstanceAs (Decidable (Q.adj a b ∧ ¬ (a = u ∧ b = v)))

/-- Helper: delete two directed arcs `(u1, v1)` and `(u2, v2)` from an oriented graph `Q`. -/
def delTwoArcs {V : Type*} [DecidableEq V] (Q : OrientedGraph V) (u1 v1 u2 v2 : V) :
    OrientedGraph V where
  adj a b := Q.adj a b ∧ ¬ (a = u1 ∧ b = v1) ∧ ¬ (a = u2 ∧ b = v2)
  loopless a h := Q.loopless a h.1
  asymm h1 h2 := Q.asymm h1.1 h2.1

instance delTwoArcsDecidableRel {V : Type*} [DecidableEq V] (Q : OrientedGraph V) [DecidableRel Q.adj]
    (u1 v1 u2 v2 : V) : DecidableRel (delTwoArcs Q u1 v1 u2 v2).adj :=
  fun a b => inferInstanceAs (Decidable (Q.adj a b ∧ ¬ (a = u1 ∧ b = v1) ∧ ¬ (a = u2 ∧ b = v2)))

/-- Out-mask helper for `delOneArc DzitsoevQ u v`. -/
def dzDel1Mask (u v : Fin 6) : Fin 6 → ℕ :=
  fun i => if i = u then dzitsoevOutMask i &&& (63 - 2 ^ v.val) else dzitsoevOutMask i

theorem dzDel1Mask_spec (u v a b : Fin 6) :
    (delOneArc DzitsoevQ u v).adj a b ↔ (dzDel1Mask u v a).testBit b.val = true := by
  revert u v a b
  decide

/-- Out-mask helper for `delTwoArcs DzitsoevQ u1 v1 u2 v2`. -/
def dzDel2Mask (u1 v1 u2 v2 : Fin 6) : Fin 6 → ℕ :=
  fun i =>
    let m0 := dzitsoevOutMask i
    let m1 := if i = u1 then m0 &&& (63 - 2 ^ v1.val) else m0
    if i = u2 then m1 &&& (63 - 2 ^ v2.val) else m1

theorem dzDel2Mask_spec (u1 v1 u2 v2 a b : Fin 6) :
    (delTwoArcs DzitsoevQ u1 v1 u2 v2).adj a b ↔
      (dzDel2Mask u1 v1 u2 v2 a).testBit b.val = true := by
  -- Prove algebraically via testBit without 6^6 = 46656 case explosion!
  have hclr : ∀ (m : ℕ), m < 64 → ∀ (x y : Fin 6),
      (m &&& (63 - 2 ^ x.val)).testBit y.val = (m.testBit y.val && (y != x)) := by
    intro m hm x y
    have h63 : ∀ (x y : Fin 6), (63 - 2 ^ x.val).testBit y.val = (y != x) := by
      intro x' y'; fin_cases x' <;> fin_cases y' <;> decide
    rw [Nat.testBit_and, h63 x y]
  have hm_lt : ∀ i : Fin 6, dzitsoevOutMask i < 64 := by intro i; fin_cases i <;> decide
  unfold delTwoArcs DzitsoevQ TourMask.toOrientedGraph dzitsoevTourMask tourMaskOfOutMasks dzDel2Mask
  dsimp only
  have hstep : ∀ (m : ℕ), m < 64 → ∀ (u v : Fin 6),
      (if a = u then m &&& (63 - 2 ^ v.val) else m).testBit b.val =
        (m.testBit b.val && decide (¬ (a = u ∧ b = v))) := by
    intro m hm u v
    by_cases h : a = u
    · simp only [h, ↓reduceIte, true_and, hclr m hm v b]
      by_cases hb : b = v <;> simp [hb]
    · simp only [h, ↓reduceIte, false_and, not_false_eq_true, decide_true, Bool.and_true]
  have hm1 : (if a = u1 then dzitsoevOutMask a &&& (63 - 2 ^ v1.val) else dzitsoevOutMask a) < 64 := by
    split_ifs
    · exact lt_of_le_of_lt Nat.and_le_left (hm_lt a)
    · exact hm_lt a
  rw [hstep _ hm1 u2 v2, hstep _ (hm_lt a) u1 v1]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-! ## Part (1): Unconditional $k \le 5$ Impossibility (All 1,099 Labeled Tournaments) -/

def outMasks1 : Fin 1 → Fin 1 → ℕ
  | ⟨0, _⟩ => fun i => match i.val with | 0 => 0 | _ => 0

def reps1 (r : Fin 1) : TourMask 1 :=
  tourMaskOfOutMasks (outMasks1 r)
    (by revert r; decide)
    (by revert r; decide)

private def stabs1 : Fin 1 → ℕ
  | ⟨0, _⟩ => 1

/-- Every labeled 1-tournament on `Fin 1` is isomorphic to one of the 1 canonical representatives
(Orbit-Stabilizer completeness: $\sum |\mathrm{orb}| = 1$). -/
theorem tour1_orbit_complete (Q : OrientedGraph (Fin 1)) [DecidableRel Q.adj] (hT : Q.IsTournament) :
    ∃ r : Fin 1, Nonempty (Q.Iso (reps1 r).toOrientedGraph) := by
  apply tour_orbit_completeness reps1 stabs1
  · decide
  · decide
  · decide
  · decide
  · exact hT

private def farkasTrees1 : Fin 1 → FarkasTree
  | ⟨0, _⟩ => (.sink 0)

private theorem farkasTrees1_valid : ∀ r : Fin 1, checkTree 1 0 false (outMasks1 r) [] (farkasTrees1 r) = true := by
  intro r; fin_cases r; decide

/-- Unbounded blowup impossibility for ALL tournaments on `Fin 1` (all 1 labeled). -/
theorem blowup_strong_exists_k1 (Q : OrientedGraph (Fin 1)) [DecidableRel Q.adj] (hT : Q.IsTournament)
    (n : Fin 1 → ℕ) (hn : ∀ i, 1 ≤ n i) :
    (∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∧ (∃ v, (ttBlowup Q n).IsStrongSeymourVertex v) := by
  obtain ⟨r, ⟨e⟩⟩ := tour1_orbit_complete Q hT
  let n' : Fin 1 → ℕ := fun j => n (e.toEquiv.symm j)
  have hn' : ∀ j, 1 ≤ n' j := fun j => hn (e.toEquiv.symm j)
  have hhom : ∀ u v : Fin 1, (reps1 r).toOrientedGraph.adj u v ↔ (outMasks1 r u).testBit v.val = true := by
    intro u v; rfl
  have hstr := (checkTree_infeas_sound hhom (farkasTrees1_valid r) n' hn').1
  rw [emptyBlowup_exists_strong_iff _ n' hn'] at hstr
  rcases hstr with ⟨j, hj⟩
  have hi : ¬ HasBlowupHallViolation Q n (e.toEquiv.symm j) := by
    intro hv; apply hj
    have h1 := (blowup_hallViolation_iso_iff e n (e.toEquiv.symm j)).mp hv
    rwa [e.toEquiv.apply_symm_apply] at h1
  exact ⟨(emptyBlowup_exists_strong_iff Q n hn).mpr ⟨e.toEquiv.symm j, hi⟩,
         (ttBlowup_exists_strong_iff Q n hn).mpr ⟨e.toEquiv.symm j, hi⟩⟩

def outMasks2 : Fin 1 → Fin 2 → ℕ
  | ⟨0, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 1 | _ => 0

def reps2 (r : Fin 1) : TourMask 2 :=
  tourMaskOfOutMasks (outMasks2 r)
    (by revert r; decide)
    (by revert r; decide)

private def stabs2 : Fin 1 → ℕ
  | ⟨0, _⟩ => 1

/-- Every labeled 2-tournament on `Fin 2` is isomorphic to one of the 1 canonical representatives
(Orbit-Stabilizer completeness: $\sum |\mathrm{orb}| = 2$). -/
theorem tour2_orbit_complete (Q : OrientedGraph (Fin 2)) [DecidableRel Q.adj] (hT : Q.IsTournament) :
    ∃ r : Fin 1, Nonempty (Q.Iso (reps2 r).toOrientedGraph) := by
  apply tour_orbit_completeness reps2 stabs2
  · decide
  · decide
  · decide
  · decide
  · exact hT

private def farkasTrees2 : Fin 1 → FarkasTree
  | ⟨0, _⟩ => (.sink 0)

private theorem farkasTrees2_valid : ∀ r : Fin 1, checkTree 2 0 false (outMasks2 r) [] (farkasTrees2 r) = true := by
  intro r; fin_cases r; decide

/-- Unbounded blowup impossibility for ALL tournaments on `Fin 2` (all 2 labeled). -/
theorem blowup_strong_exists_k2 (Q : OrientedGraph (Fin 2)) [DecidableRel Q.adj] (hT : Q.IsTournament)
    (n : Fin 2 → ℕ) (hn : ∀ i, 1 ≤ n i) :
    (∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∧ (∃ v, (ttBlowup Q n).IsStrongSeymourVertex v) := by
  obtain ⟨r, ⟨e⟩⟩ := tour2_orbit_complete Q hT
  let n' : Fin 2 → ℕ := fun j => n (e.toEquiv.symm j)
  have hn' : ∀ j, 1 ≤ n' j := fun j => hn (e.toEquiv.symm j)
  have hhom : ∀ u v : Fin 2, (reps2 r).toOrientedGraph.adj u v ↔ (outMasks2 r u).testBit v.val = true := by
    intro u v; rfl
  have hstr := (checkTree_infeas_sound hhom (farkasTrees2_valid r) n' hn').1
  rw [emptyBlowup_exists_strong_iff _ n' hn'] at hstr
  rcases hstr with ⟨j, hj⟩
  have hi : ¬ HasBlowupHallViolation Q n (e.toEquiv.symm j) := by
    intro hv; apply hj
    have h1 := (blowup_hallViolation_iso_iff e n (e.toEquiv.symm j)).mp hv
    rwa [e.toEquiv.apply_symm_apply] at h1
  exact ⟨(emptyBlowup_exists_strong_iff Q n hn).mpr ⟨e.toEquiv.symm j, hi⟩,
         (ttBlowup_exists_strong_iff Q n hn).mpr ⟨e.toEquiv.symm j, hi⟩⟩

def outMasks3 : Fin 2 → Fin 3 → ℕ
  | ⟨0, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 2 | _ => 0
  | ⟨1, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 0

def reps3 (r : Fin 2) : TourMask 3 :=
  tourMaskOfOutMasks (outMasks3 r)
    (by revert r; decide)
    (by revert r; decide)

private def stabs3 : Fin 2 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 1

/-- Every labeled 3-tournament on `Fin 3` is isomorphic to one of the 2 canonical representatives
(Orbit-Stabilizer completeness: $\sum |\mathrm{orb}| = 8$). -/
theorem tour3_orbit_complete (Q : OrientedGraph (Fin 3)) [DecidableRel Q.adj] (hT : Q.IsTournament) :
    ∃ r : Fin 2, Nonempty (Q.Iso (reps3 r).toOrientedGraph) := by
  apply tour_orbit_completeness reps3 stabs3
  · decide
  · decide
  · decide
  · decide
  · exact hT

private def farkasTrees3 : Fin 2 → FarkasTree
  | ⟨0, _⟩ => (.branch 0 [(4,2)] [(.branch 1 [(1,4)] [(.branch 2 [(2,1)] [(.farkas [1, 1, 1])])])])
  | ⟨1, _⟩ => (.sink 0)

private theorem farkasTrees3_valid : ∀ r : Fin 2, checkTree 3 0 false (outMasks3 r) [] (farkasTrees3 r) = true := by
  intro r; fin_cases r <;> decide

/-- Unbounded blowup impossibility for ALL tournaments on `Fin 3` (all 8 labeled). -/
theorem blowup_strong_exists_k3 (Q : OrientedGraph (Fin 3)) [DecidableRel Q.adj] (hT : Q.IsTournament)
    (n : Fin 3 → ℕ) (hn : ∀ i, 1 ≤ n i) :
    (∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∧ (∃ v, (ttBlowup Q n).IsStrongSeymourVertex v) := by
  obtain ⟨r, ⟨e⟩⟩ := tour3_orbit_complete Q hT
  let n' : Fin 3 → ℕ := fun j => n (e.toEquiv.symm j)
  have hn' : ∀ j, 1 ≤ n' j := fun j => hn (e.toEquiv.symm j)
  have hhom : ∀ u v : Fin 3, (reps3 r).toOrientedGraph.adj u v ↔ (outMasks3 r u).testBit v.val = true := by
    intro u v; rfl
  have hstr := (checkTree_infeas_sound hhom (farkasTrees3_valid r) n' hn').1
  rw [emptyBlowup_exists_strong_iff _ n' hn'] at hstr
  rcases hstr with ⟨j, hj⟩
  have hi : ¬ HasBlowupHallViolation Q n (e.toEquiv.symm j) := by
    intro hv; apply hj
    have h1 := (blowup_hallViolation_iso_iff e n (e.toEquiv.symm j)).mp hv
    rwa [e.toEquiv.apply_symm_apply] at h1
  exact ⟨(emptyBlowup_exists_strong_iff Q n hn).mpr ⟨e.toEquiv.symm j, hi⟩,
         (ttBlowup_exists_strong_iff Q n hn).mpr ⟨e.toEquiv.symm j, hi⟩⟩

def outMasks4 : Fin 4 → Fin 4 → ℕ
  | ⟨0, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 10 | 3 => 3 | _ => 0
  | ⟨1, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 2 | 3 => 7 | _ => 0
  | ⟨2, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 9 | 2 => 3 | 3 => 5 | _ => 0
  | ⟨3, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7 | _ => 0

def reps4 (r : Fin 4) : TourMask 4 :=
  tourMaskOfOutMasks (outMasks4 r)
    (by revert r; decide)
    (by revert r; decide)

private def stabs4 : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 1

/-- Every labeled 4-tournament on `Fin 4` is isomorphic to one of the 4 canonical representatives
(Orbit-Stabilizer completeness: $\sum |\mathrm{orb}| = 64$). -/
theorem tour4_orbit_complete (Q : OrientedGraph (Fin 4)) [DecidableRel Q.adj] (hT : Q.IsTournament) :
    ∃ r : Fin 4, Nonempty (Q.Iso (reps4 r).toOrientedGraph) := by
  apply tour_orbit_completeness reps4 stabs4
  · decide
  · decide
  · decide
  · decide
  · exact hT

private def farkasTrees4 : Fin 4 → FarkasTree
  | ⟨0, _⟩ => (.branch 0 [(4,10)] [(.branch 1 [(1,4)] [(.branch 2 [(10,1)] [(.farkas [1, 1, 1])])])])
  | ⟨1, _⟩ => (.branch 0 [(4,2)] [(.branch 1 [(1,4)] [(.branch 2 [(2,1)] [(.farkas [1, 1, 1])])])])
  | ⟨2, _⟩ => (.sink 0)
  | ⟨3, _⟩ => (.sink 0)

private theorem farkasTrees4_valid : ∀ r : Fin 4, checkTree 4 0 false (outMasks4 r) [] (farkasTrees4 r) = true := by
  intro r; fin_cases r <;> decide

/-- Unbounded blowup impossibility for ALL tournaments on `Fin 4` (all 64 labeled). -/
theorem blowup_strong_exists_k4 (Q : OrientedGraph (Fin 4)) [DecidableRel Q.adj] (hT : Q.IsTournament)
    (n : Fin 4 → ℕ) (hn : ∀ i, 1 ≤ n i) :
    (∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∧ (∃ v, (ttBlowup Q n).IsStrongSeymourVertex v) := by
  obtain ⟨r, ⟨e⟩⟩ := tour4_orbit_complete Q hT
  let n' : Fin 4 → ℕ := fun j => n (e.toEquiv.symm j)
  have hn' : ∀ j, 1 ≤ n' j := fun j => hn (e.toEquiv.symm j)
  have hhom : ∀ u v : Fin 4, (reps4 r).toOrientedGraph.adj u v ↔ (outMasks4 r u).testBit v.val = true := by
    intro u v; rfl
  have hstr := (checkTree_infeas_sound hhom (farkasTrees4_valid r) n' hn').1
  rw [emptyBlowup_exists_strong_iff _ n' hn'] at hstr
  rcases hstr with ⟨j, hj⟩
  have hi : ¬ HasBlowupHallViolation Q n (e.toEquiv.symm j) := by
    intro hv; apply hj
    have h1 := (blowup_hallViolation_iso_iff e n (e.toEquiv.symm j)).mp hv
    rwa [e.toEquiv.apply_symm_apply] at h1
  exact ⟨(emptyBlowup_exists_strong_iff Q n hn).mpr ⟨e.toEquiv.symm j, hi⟩,
         (ttBlowup_exists_strong_iff Q n hn).mpr ⟨e.toEquiv.symm j, hi⟩⟩

def outMasks5 : Fin 12 → Fin 5 → ℕ
  | ⟨0, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 10 | 3 => 19 | 4 => 7 | _ => 0
  | ⟨1, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 26 | 3 => 3 | 4 => 11 | _ => 0
  | ⟨2, _⟩ => fun i => match i.val with | 0 => 20 | 1 => 17 | 2 => 10 | 3 => 3 | 4 => 12 | _ => 0
  | ⟨3, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 17 | 2 => 10 | 3 => 3 | 4 => 13 | _ => 0
  | ⟨4, _⟩ => fun i => match i.val with | 0 => 20 | 1 => 1 | 2 => 10 | 3 => 3 | 4 => 14 | _ => 0
  | ⟨5, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 10 | 3 => 3 | 4 => 15 | _ => 0
  | ⟨6, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 2 | 3 => 7 | 4 => 15 | _ => 0
  | ⟨7, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 9 | 2 => 3 | 3 => 21 | 4 => 7 | _ => 0
  | ⟨8, _⟩ => fun i => match i.val with | 0 => 16 | 1 => 9 | 2 => 3 | 3 => 5 | 4 => 14 | _ => 0
  | ⟨9, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 9 | 2 => 3 | 3 => 5 | 4 => 15 | _ => 0
  | ⟨10, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 19 | 3 => 7 | 4 => 11 | _ => 0
  | ⟨11, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7 | 4 => 15 | _ => 0

def reps5 (r : Fin 12) : TourMask 5 :=
  tourMaskOfOutMasks (outMasks5 r)
    (by revert r; decide)
    (by revert r; decide)

private def stabs5 : Fin 12 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 3
  | ⟨7, _⟩ => 1
  | ⟨8, _⟩ => 3
  | ⟨9, _⟩ => 3
  | ⟨10, _⟩ => 3
  | ⟨11, _⟩ => 1

/-- Every labeled 5-tournament on `Fin 5` is isomorphic to one of the 12 canonical representatives
(Orbit-Stabilizer completeness: $\sum |\mathrm{orb}| = 1024$). -/
theorem tour5_orbit_complete (Q : OrientedGraph (Fin 5)) [DecidableRel Q.adj] (hT : Q.IsTournament) :
    ∃ r : Fin 12, Nonempty (Q.Iso (reps5 r).toOrientedGraph) := by
  apply tour_orbit_completeness reps5 stabs5
  · decide
  · decide
  · decide
  · decide
  · exact hT

private def farkasTrees5 : Fin 12 → FarkasTree
  | ⟨0, _⟩ => (.branch 0 [(4,10)] [(.branch 1 [(1,4)] [(.branch 2 [(2,1), (10,17)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])])])])
  | ⟨1, _⟩ => (.branch 0 [(4,26)] [(.branch 1 [(1,4)] [(.branch 2 [(26,1)] [(.farkas [1, 1, 1])])])])
  | ⟨2, _⟩ => (.branch 0 [(16,8), (20,10)] [(.branch 1 [(1,4), (17,12)] [(.branch 2 [(8,1), (10,17)] [(.branch 3 [(2,16), (3,20)] [(.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 0, 1, 1])]), (.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 1]), (.branch 3 [(2,16), (3,20)] [(.farkas [1, 1, 0, 1, 1]), (.farkas [1, 1, 0, 0, 1])])])]), (.branch 2 [(8,1), (10,17)] [(.branch 3 [(2,16), (3,20)] [(.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 0]), (.branch 3 [(2,16), (3,20)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1])])])])]), (.branch 1 [(1,4), (17,12)] [(.branch 2 [(8,1), (10,17)] [(.branch 3 [(2,16), (3,20)] [(.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1])]), (.farkas [1, 1, 1])]), (.branch 2 [(8,1), (10,17)] [(.branch 3 [(2,16), (3,20)] [(.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.farkas [1, 1, 0, 1])]), (.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 0]), (.branch 3 [(2,16), (3,20)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 1, 1, 1])])])])])])
  | ⟨3, _⟩ => (.branch 0 [(4,10)] [(.branch 1 [(1,4), (17,12)] [(.branch 2 [(8,1), (10,17)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 2 [(8,1), (10,17)] [(.branch 3 [(1,4), (2,16), (3,20)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1])]), (.farkas [1, 1, 1])])])])
  | ⟨4, _⟩ => (.branch 0 [(20,10)] [(.branch 1 [(1,20)] [(.branch 2 [(10,1)] [(.farkas [1, 1, 1])])])])
  | ⟨5, _⟩ => (.branch 0 [(4,10)] [(.branch 1 [(1,4)] [(.branch 2 [(10,1)] [(.farkas [1, 1, 1])])])])
  | ⟨6, _⟩ => (.branch 0 [(4,2)] [(.branch 1 [(1,4)] [(.branch 2 [(2,1)] [(.farkas [1, 1, 1])])])])
  | ⟨7, _⟩ => (.sink 0)
  | ⟨8, _⟩ => (.branch 0 [(16,14)] [(.branch 4 [(14,1)] [(.branch 1 [(1,16), (8,4), (9,20)] [(.farkas [1, 1, 1]), (.branch 2 [(1,16), (2,8), (3,24)] [(.farkas [1, 0, 1, 1]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 1, 1])]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 1, 2, 2])])]), (.branch 2 [(1,16), (2,8), (3,24)] [(.farkas [1, 0, 1, 1]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 1, 2, 2])]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 2, 2]), (.farkas [1, 1, 1, 3, 3])])])])])])
  | ⟨9, _⟩ => (.sink 0)
  | ⟨10, _⟩ => (.sink 0)
  | ⟨11, _⟩ => (.sink 0)

private theorem farkasTrees5_valid : ∀ r : Fin 12, checkTree 5 0 false (outMasks5 r) [] (farkasTrees5 r) = true := by
  intro r; fin_cases r <;> decide

/-- Unbounded blowup impossibility for ALL tournaments on `Fin 5` (all 1024 labeled). -/
theorem blowup_strong_exists_k5 (Q : OrientedGraph (Fin 5)) [DecidableRel Q.adj] (hT : Q.IsTournament)
    (n : Fin 5 → ℕ) (hn : ∀ i, 1 ≤ n i) :
    (∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∧ (∃ v, (ttBlowup Q n).IsStrongSeymourVertex v) := by
  obtain ⟨r, ⟨e⟩⟩ := tour5_orbit_complete Q hT
  let n' : Fin 5 → ℕ := fun j => n (e.toEquiv.symm j)
  have hn' : ∀ j, 1 ≤ n' j := fun j => hn (e.toEquiv.symm j)
  have hhom : ∀ u v : Fin 5, (reps5 r).toOrientedGraph.adj u v ↔ (outMasks5 r u).testBit v.val = true := by
    intro u v; rfl
  have hstr := (checkTree_infeas_sound hhom (farkasTrees5_valid r) n' hn').1
  rw [emptyBlowup_exists_strong_iff _ n' hn'] at hstr
  rcases hstr with ⟨j, hj⟩
  have hi : ¬ HasBlowupHallViolation Q n (e.toEquiv.symm j) := by
    intro hv; apply hj
    have h1 := (blowup_hallViolation_iso_iff e n (e.toEquiv.symm j)).mp hv
    rwa [e.toEquiv.apply_symm_apply] at h1
  exact ⟨(emptyBlowup_exists_strong_iff Q n hn).mpr ⟨e.toEquiv.symm j, hi⟩,
         (ttBlowup_exists_strong_iff Q n hn).mpr ⟨e.toEquiv.symm j, hi⟩⟩

/-- **Theorem 2.5(1) ($k \le 5$ Unbounded Blowup Impossibility):**
Zero tournaments of order $k \le 5$ admit any unbounded positive weight vector
$\mathbf{n} \in \mathbb{Z}_{\ge 1}^k$ whose empty-fiber or transitive-tournament blowup
lacks a strong Seymour vertex. -/
theorem theorem25_k_le_five_impossibility :
    (∀ (Q : OrientedGraph (Fin 1)) [DecidableRel Q.adj], Q.IsTournament →
      ∀ n : Fin 1 → ℕ, (∀ i, 1 ≤ n i) → (∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∧ (∃ v, (ttBlowup Q n).IsStrongSeymourVertex v)) ∧
    (∀ (Q : OrientedGraph (Fin 2)) [DecidableRel Q.adj], Q.IsTournament →
      ∀ n : Fin 2 → ℕ, (∀ i, 1 ≤ n i) → (∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∧ (∃ v, (ttBlowup Q n).IsStrongSeymourVertex v)) ∧
    (∀ (Q : OrientedGraph (Fin 3)) [DecidableRel Q.adj], Q.IsTournament →
      ∀ n : Fin 3 → ℕ, (∀ i, 1 ≤ n i) → (∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∧ (∃ v, (ttBlowup Q n).IsStrongSeymourVertex v)) ∧
    (∀ (Q : OrientedGraph (Fin 4)) [DecidableRel Q.adj], Q.IsTournament →
      ∀ n : Fin 4 → ℕ, (∀ i, 1 ≤ n i) → (∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∧ (∃ v, (ttBlowup Q n).IsStrongSeymourVertex v)) ∧
    (∀ (Q : OrientedGraph (Fin 5)) [DecidableRel Q.adj], Q.IsTournament →
      ∀ n : Fin 5 → ℕ, (∀ i, 1 ≤ n i) → (∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∧ (∃ v, (ttBlowup Q n).IsStrongSeymourVertex v)) :=
  ⟨blowup_strong_exists_k1, blowup_strong_exists_k2, blowup_strong_exists_k3,
   blowup_strong_exists_k4, blowup_strong_exists_k5⟩

/-! ## Part (2): $k = 6$ Dzitsoev Uniqueness, $n = 36$ Minimum (`emptyBlowup`/`ttBlowup`), & Sharp Witnesses -/

def outMasks6 : Fin 56 → Fin 6 → ℕ
  | ⟨0, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 10 | 3 => 19 | 4 => 39 | 5 => 15 | _ => 0
  | ⟨1, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 10 | 3 => 51 | 4 => 7 | 5 => 23 | _ => 0
  | ⟨2, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 33 | 2 => 42 | 3 => 19 | 4 => 7 | 5 => 25 | _ => 0
  | ⟨3, _⟩ => fun i => match i.val with | 0 => 36 | 1 => 1 | 2 => 42 | 3 => 19 | 4 => 7 | 5 => 26 | _ => 0
  | ⟨4, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 42 | 3 => 19 | 4 => 7 | 5 => 27 | _ => 0
  | ⟨5, _⟩ => fun i => match i.val with | 0 => 50 | 1 => 56 | 2 => 11 | 3 => 17 | 4 => 36 | 5 => 12 | _ => 0
  | ⟨6, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 33 | 2 => 10 | 3 => 19 | 4 => 7 | 5 => 29 | _ => 0
  | ⟨7, _⟩ => fun i => match i.val with | 0 => 36 | 1 => 1 | 2 => 10 | 3 => 19 | 4 => 7 | 5 => 30 | _ => 0
  | ⟨8, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 10 | 3 => 19 | 4 => 7 | 5 => 31 | _ => 0
  | ⟨9, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 26 | 3 => 3 | 4 => 43 | 5 => 15 | _ => 0
  | ⟨10, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 33 | 2 => 26 | 3 => 35 | 4 => 11 | 5 => 21 | _ => 0
  | ⟨11, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 26 | 3 => 35 | 4 => 11 | 5 => 23 | _ => 0
  | ⟨12, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 58 | 3 => 3 | 4 => 11 | 5 => 27 | _ => 0
  | ⟨13, _⟩ => fun i => match i.val with | 0 => 36 | 1 => 33 | 2 => 26 | 3 => 3 | 4 => 11 | 5 => 28 | _ => 0
  | ⟨14, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 33 | 2 => 26 | 3 => 3 | 4 => 11 | 5 => 29 | _ => 0
  | ⟨15, _⟩ => fun i => match i.val with | 0 => 36 | 1 => 1 | 2 => 26 | 3 => 3 | 4 => 11 | 5 => 30 | _ => 0
  | ⟨16, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 26 | 3 => 3 | 4 => 11 | 5 => 31 | _ => 0
  | ⟨17, _⟩ => fun i => match i.val with | 0 => 20 | 1 => 17 | 2 => 10 | 3 => 3 | 4 => 44 | 5 => 15 | _ => 0
  | ⟨18, _⟩ => fun i => match i.val with | 0 => 20 | 1 => 17 | 2 => 10 | 3 => 3 | 4 => 12 | 5 => 31 | _ => 0
  | ⟨19, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 17 | 2 => 10 | 3 => 3 | 4 => 45 | 5 => 15 | _ => 0
  | ⟨20, _⟩ => fun i => match i.val with | 0 => 36 | 1 => 17 | 2 => 10 | 3 => 35 | 4 => 13 | 5 => 22 | _ => 0
  | ⟨21, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 17 | 2 => 10 | 3 => 35 | 4 => 13 | 5 => 23 | _ => 0
  | ⟨22, _⟩ => fun i => match i.val with | 0 => 36 | 1 => 17 | 2 => 42 | 3 => 3 | 4 => 13 | 5 => 26 | _ => 0
  | ⟨23, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 17 | 2 => 42 | 3 => 3 | 4 => 13 | 5 => 27 | _ => 0
  | ⟨24, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 49 | 2 => 10 | 3 => 3 | 4 => 13 | 5 => 29 | _ => 0
  | ⟨25, _⟩ => fun i => match i.val with | 0 => 36 | 1 => 17 | 2 => 10 | 3 => 3 | 4 => 13 | 5 => 30 | _ => 0
  | ⟨26, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 17 | 2 => 10 | 3 => 3 | 4 => 13 | 5 => 31 | _ => 0
  | ⟨27, _⟩ => fun i => match i.val with | 0 => 20 | 1 => 1 | 2 => 10 | 3 => 3 | 4 => 46 | 5 => 15 | _ => 0
  | ⟨28, _⟩ => fun i => match i.val with | 0 => 20 | 1 => 33 | 2 => 10 | 3 => 35 | 4 => 14 | 5 => 21 | _ => 0
  | ⟨29, _⟩ => fun i => match i.val with | 0 => 20 | 1 => 1 | 2 => 10 | 3 => 35 | 4 => 14 | 5 => 23 | _ => 0
  | ⟨30, _⟩ => fun i => match i.val with | 0 => 52 | 1 => 1 | 2 => 42 | 3 => 3 | 4 => 14 | 5 => 26 | _ => 0
  | ⟨31, _⟩ => fun i => match i.val with | 0 => 20 | 1 => 1 | 2 => 42 | 3 => 3 | 4 => 14 | 5 => 27 | _ => 0
  | ⟨32, _⟩ => fun i => match i.val with | 0 => 20 | 1 => 33 | 2 => 10 | 3 => 3 | 4 => 14 | 5 => 29 | _ => 0
  | ⟨33, _⟩ => fun i => match i.val with | 0 => 52 | 1 => 1 | 2 => 10 | 3 => 3 | 4 => 14 | 5 => 30 | _ => 0
  | ⟨34, _⟩ => fun i => match i.val with | 0 => 20 | 1 => 1 | 2 => 10 | 3 => 3 | 4 => 14 | 5 => 31 | _ => 0
  | ⟨35, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 10 | 3 => 3 | 4 => 15 | 5 => 31 | _ => 0
  | ⟨36, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 2 | 3 => 39 | 4 => 15 | 5 => 23 | _ => 0
  | ⟨37, _⟩ => fun i => match i.val with | 0 => 4 | 1 => 1 | 2 => 2 | 3 => 7 | 4 => 15 | 5 => 31 | _ => 0
  | ⟨38, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 9 | 2 => 3 | 3 => 21 | 4 => 39 | 5 => 15 | _ => 0
  | ⟨39, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 9 | 2 => 3 | 3 => 53 | 4 => 7 | 5 => 23 | _ => 0
  | ⟨40, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 41 | 2 => 35 | 3 => 21 | 4 => 7 | 5 => 25 | _ => 0
  | ⟨41, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 9 | 2 => 35 | 3 => 21 | 4 => 7 | 5 => 27 | _ => 0
  | ⟨42, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 41 | 2 => 3 | 3 => 21 | 4 => 7 | 5 => 29 | _ => 0
  | ⟨43, _⟩ => fun i => match i.val with | 0 => 32 | 1 => 9 | 2 => 3 | 3 => 21 | 4 => 7 | 5 => 30 | _ => 0
  | ⟨44, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 9 | 2 => 3 | 3 => 21 | 4 => 7 | 5 => 31 | _ => 0
  | ⟨45, _⟩ => fun i => match i.val with | 0 => 16 | 1 => 9 | 2 => 3 | 3 => 5 | 4 => 46 | 5 => 15 | _ => 0
  | ⟨46, _⟩ => fun i => match i.val with | 0 => 16 | 1 => 9 | 2 => 3 | 3 => 37 | 4 => 14 | 5 => 23 | _ => 0
  | ⟨47, _⟩ => fun i => match i.val with | 0 => 48 | 1 => 9 | 2 => 3 | 3 => 5 | 4 => 14 | 5 => 30 | _ => 0
  | ⟨48, _⟩ => fun i => match i.val with | 0 => 16 | 1 => 9 | 2 => 3 | 3 => 5 | 4 => 14 | 5 => 31 | _ => 0
  | ⟨49, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 9 | 2 => 3 | 3 => 5 | 4 => 15 | 5 => 31 | _ => 0
  | ⟨50, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 19 | 3 => 7 | 4 => 43 | 5 => 15 | _ => 0
  | ⟨51, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 33 | 2 => 19 | 3 => 7 | 4 => 11 | 5 => 29 | _ => 0
  | ⟨52, _⟩ => fun i => match i.val with | 0 => 32 | 1 => 1 | 2 => 19 | 3 => 7 | 4 => 11 | 5 => 30 | _ => 0
  | ⟨53, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 19 | 3 => 7 | 4 => 11 | 5 => 31 | _ => 0
  | ⟨54, _⟩ => fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 39 | 4 => 15 | 5 => 23 | _ => 0
  | _ => fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 7 | 4 => 15 | 5 => 31 | _ => 0

def reps6 (r : Fin 56) : TourMask 6 :=
  tourMaskOfOutMasks (outMasks6 r)
    (by revert r; decide)
    (by revert r; decide)

private def stabs6 : Fin 56 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => 1
  | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => 1
  | ⟨10, _⟩ => 1
  | ⟨11, _⟩ => 1
  | ⟨12, _⟩ => 1
  | ⟨13, _⟩ => 1
  | ⟨14, _⟩ => 1
  | ⟨15, _⟩ => 1
  | ⟨16, _⟩ => 1
  | ⟨17, _⟩ => 1
  | ⟨18, _⟩ => 5
  | ⟨19, _⟩ => 1
  | ⟨20, _⟩ => 3
  | ⟨21, _⟩ => 1
  | ⟨22, _⟩ => 1
  | ⟨23, _⟩ => 1
  | ⟨24, _⟩ => 1
  | ⟨25, _⟩ => 1
  | ⟨26, _⟩ => 1
  | ⟨27, _⟩ => 1
  | ⟨28, _⟩ => 3
  | ⟨29, _⟩ => 1
  | ⟨30, _⟩ => 3
  | ⟨31, _⟩ => 1
  | ⟨32, _⟩ => 1
  | ⟨33, _⟩ => 1
  | ⟨34, _⟩ => 1
  | ⟨35, _⟩ => 1
  | ⟨36, _⟩ => 9
  | ⟨37, _⟩ => 3
  | ⟨38, _⟩ => 1
  | ⟨39, _⟩ => 1
  | ⟨40, _⟩ => 5
  | ⟨41, _⟩ => 1
  | ⟨42, _⟩ => 1
  | ⟨43, _⟩ => 1
  | ⟨44, _⟩ => 1
  | ⟨45, _⟩ => 3
  | ⟨46, _⟩ => 1
  | ⟨47, _⟩ => 3
  | ⟨48, _⟩ => 3
  | ⟨49, _⟩ => 3
  | ⟨50, _⟩ => 1
  | ⟨51, _⟩ => 3
  | ⟨52, _⟩ => 3
  | ⟨53, _⟩ => 3
  | ⟨54, _⟩ => 3
  | _ => 1

/-- Every labeled 6-tournament on `Fin 6` is isomorphic to one of the 56 canonical representatives
(Orbit-Stabilizer completeness: $\sum |\mathrm{orb}| = 32768$). -/
theorem tour6_orbit_complete (Q : OrientedGraph (Fin 6)) [DecidableRel Q.adj] (hT : Q.IsTournament) :
    ∃ r : Fin 56, Nonempty (Q.Iso (reps6 r).toOrientedGraph) := by
  apply tour_orbit_completeness reps6 stabs6
  · decide
  · intro i; fin_cases i <;> decide
  · decide
  · decide
  · exact hT

private def farkasTrees6 : Fin 56 → FarkasTree
  | ⟨0, _⟩ => (.branch 0 [(4,10)] [(.branch 1 [(1,4)] [(.branch 2 [(2,1), (10,17)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])])])])
  | ⟨1, _⟩ => (.branch 0 [(4,10)] [(.branch 1 [(1,4)] [(.branch 2 [(2,1), (10,49)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])])])])
  | ⟨2, _⟩ => (.branch 0 [(4,42)] [(.branch 2 [(2,1), (42,17)] [(.branch 1 [(1,4), (32,24), (33,28)] [(.farkas [1, 1, 1]), (.branch 5 [(1,4), (8,2), (25,6)] [(.farkas [1, 0, 1, 1]), (.branch 3 [(2,32), (17,4), (19,36)] [(.farkas [1, 1, 1, 0, 0]), (.farkas [1, 2, 1, 3, 1]), (.farkas [1, 3, 2, 3, 1])]), (.farkas [1, 1, 2, 1])]), (.farkas [1, 1, 1])]), (.branch 1 [(1,4), (32,24), (33,28)] [(.farkas [1, 1, 1]), (.branch 3 [(2,32), (17,4), (19,36)] [(.branch 5 [(1,4), (8,2), (25,6)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 1, 1])]), (.farkas [1, 0, 1, 1]), (.branch 5 [(1,4), (8,2), (25,6)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 1, 2, 2])])]), (.branch 3 [(2,32), (17,4), (19,36)] [(.branch 5 [(1,4), (8,2), (25,6)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 1, 2, 2])]), (.farkas [1, 0, 1, 1]), (.branch 5 [(1,4), (8,2), (25,6)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 2, 2]), (.farkas [1, 1, 1, 3, 3])])])])])])
  | ⟨3, _⟩ => (.branch 1 [(1,36)] [(.branch 0 [(4,10), (36,26)] [(.branch 5 [(10,1), (26,5)] [(.farkas [1, 1, 1]), (.branch 2 [(2,1), (32,16), (42,17)] [(.farkas [1, 0, 1, 1]), (.farkas [1, 1, 2, 1]), (.farkas [1, 0, 1, 1])])]), (.branch 5 [(10,1), (26,5)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])])])])
  | ⟨4, _⟩ => (.branch 0 [(4,42)] [(.branch 1 [(1,4)] [(.branch 2 [(2,1), (42,17)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])])])])
  | ⟨5, _⟩ => (.branch 2 [(8,16), (11,48)] [(.branch 4 [(32,8), (36,11)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 1, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.farkas [1, 1, 1, 1, 0, 1]), (.farkas [1, 1, 0, 1, 1, 1]), (.farkas [1, 1, 0, 1, 0, 1])]), (.farkas [1, 0, 1, 1, 0]), (.branch 0 [(2,8), (16,4), (50,12)] [(.farkas [1, 1, 1, 1, 0, 0]), (.farkas [1, 1, 0, 1, 1, 0]), (.farkas [1, 1, 0, 1, 0, 0])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.farkas [1, 1, 1, 2, 1, 1]), (.farkas [1, 1, 0, 1, 1, 1]), (.farkas [1, 1, 0, 1, 0, 1])]), (.farkas [1, 0, 1, 1, 0]), (.branch 0 [(2,8), (16,4), (50,12)] [(.farkas [1, 1, 1, 2, 1, 0]), (.farkas [1, 1, 0, 1, 1, 0]), (.farkas [1, 1, 0, 1, 0, 0])])])]), (.farkas [1, 1, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1]), (.farkas [1, 1, 1, 0]), (.farkas [1, 1, 1, 0])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 1, 0, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 2, 1, 0, 2]), (.farkas [1, 0, 1, 1, 0, 0]), (.farkas [1, 1, 2, 1, 0, 1])]), (.farkas [1, 3, 2, 1, 3])]), (.farkas [1, 1, 1, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 0])])]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])])]), (.branch 4 [(32,8), (36,11)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 2, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 2, 3, 1, 4, 2]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.lpBound 1 [12, 3, 11, 6, 3, 10] [0, 0, 0, 0, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 1, 2, 0, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 2, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.lpBound 1 [15, 3, 11, 6, 6, 13] [0, 0, 0, 0, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1, 1, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [3, 6, 5, 7, 3, 2])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 2, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [2, 1, 1, 1, 2, 2]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0])])]), (.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 2, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [2, 1, 1, 1, 2, 2]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.lpBound 1 [12, 3, 5, 6, 3, 10] [0, 0, 0, 0, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 2, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.lpBound 1 [15, 3, 5, 6, 6, 13] [0, 0, 0, 0, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.lpBound 1 [17, 8, 5, 11, 8, 15] [0, 0, 0, 0, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 2, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.lpBound 1 [25, 8, 5, 11, 16, 23] [0, 0, 0, 0, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])])])]), (.branch 0 [(2,8), (16,4), (50,12)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 1, 0, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.lpBound 1 [9, 11, 3, 6, 3, 10] [0, 0, 0, 0, 0, 0]), (.farkas [1, 0, 1, 1, 0, 0]), (.farkas [1, 1, 1, 2, 0, 0])]), (.farkas [1, 1, 1, 1, 1])]), (.farkas [1, 0, 1, 1]), (.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 1, 1, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.lpBound 1 [9, 11, 3, 6, 6, 13] [0, 0, 0, 0, 0, 0]), (.farkas [1, 0, 1, 0, 1, 0]), (.farkas [1, 0, 1, 1, 0, 0])]), (.farkas [1, 1, 1, 2, 2])])]), (.farkas [1, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 0, 1, 1, 1, 1]), (.lpBound 1 [5, 9, 3, 6, 3, 10] [0, 0, 0, 0, 0, 0]), (.lpBound 1 [5, 9, 8, 11, 8, 15] [0, 0, 0, 0, 0, 0])]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 0])]), (.farkas [1, 0, 1, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 0, 1, 1, 2, 2]), (.lpBound 1 [5, 9, 3, 6, 6, 13] [0, 0, 0, 0, 0, 0]), (.lpBound 1 [5, 9, 8, 11, 16, 23] [0, 0, 0, 0, 0, 0])]), (.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 1, 1, 1])])])])])])
  | ⟨6, _⟩ => (.branch 0 [(4,10)] [(.branch 1 [(1,4), (33,28)] [(.branch 2 [(2,33), (8,17), (10,49)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 2 [(2,33), (8,17), (10,49)] [(.farkas [1, 1, 1]), (.branch 3 [(2,32), (17,4), (19,36)] [(.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.farkas [1, 1, 1])])])])
  | ⟨7, _⟩ => (.branch 1 [(1,36)] [(.branch 0 [(4,10), (36,26)] [(.branch 2 [(2,1), (10,17)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 2 [(2,1), (10,17)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])])])])
  | ⟨8, _⟩ => (.branch 0 [(4,10)] [(.branch 1 [(1,4)] [(.branch 2 [(2,1), (10,17)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])])])])
  | ⟨9, _⟩ => (.branch 0 [(4,26)] [(.branch 1 [(1,4)] [(.branch 2 [(10,1), (26,33)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])])])])
  | ⟨10, _⟩ => (.branch 0 [(4,26)] [(.branch 1 [(1,4), (33,20)] [(.branch 2 [(16,1), (26,33)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 2 [(16,1), (26,33)] [(.branch 4 [(1,4), (10,32), (11,36)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1])]), (.farkas [1, 1, 1])])])])
  | ⟨11, _⟩ => (.branch 0 [(4,26)] [(.branch 1 [(1,4)] [(.branch 2 [(18,1), (26,33)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])])])])
  | ⟨12, _⟩ => (.branch 0 [(4,58)] [(.branch 1 [(1,4)] [(.branch 2 [(58,1)] [(.farkas [1, 1, 1])])])])
  | ⟨13, _⟩ => (.branch 0 [(32,24), (36,26)] [(.branch 1 [(1,4), (33,28)] [(.branch 2 [(24,1), (26,33)] [(.branch 3 [(2,32), (3,36)] [(.branch 5 [(4,2), (28,3)] [(.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 0, 1, 1])]), (.branch 5 [(4,2), (28,3)] [(.farkas [1, 1, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 5 [(4,2), (28,3)] [(.farkas [1, 1, 1, 1]), (.branch 3 [(2,32), (3,36)] [(.farkas [1, 1, 0, 1, 1]), (.farkas [1, 1, 0, 0, 1])])])]), (.branch 2 [(24,1), (26,33)] [(.branch 3 [(2,32), (3,36)] [(.branch 5 [(4,2), (28,3)] [(.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.branch 5 [(4,2), (28,3)] [(.farkas [1, 1, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 5 [(4,2), (28,3)] [(.farkas [1, 1, 1, 0]), (.branch 3 [(2,32), (3,36)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1])])])])]), (.branch 1 [(1,4), (33,28)] [(.branch 2 [(24,1), (26,33)] [(.branch 3 [(2,32), (3,36)] [(.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1])]), (.farkas [1, 1, 1])]), (.branch 2 [(24,1), (26,33)] [(.branch 3 [(2,32), (3,36)] [(.branch 5 [(4,2), (28,3)] [(.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.farkas [1, 1, 0, 1])]), (.branch 5 [(4,2), (28,3)] [(.farkas [1, 1, 1, 0]), (.branch 3 [(2,32), (3,36)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 1, 1, 1])])])])])])
  | ⟨14, _⟩ => (.branch 0 [(4,26)] [(.branch 1 [(1,4), (33,28)] [(.branch 2 [(24,1), (26,33)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 2 [(24,1), (26,33)] [(.branch 3 [(1,4), (2,32), (3,36)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1])]), (.farkas [1, 1, 1])])])])
  | ⟨15, _⟩ => (.branch 0 [(36,26)] [(.branch 1 [(1,36)] [(.branch 2 [(26,1)] [(.farkas [1, 1, 1])])])])
  | ⟨16, _⟩ => (.branch 0 [(4,26)] [(.branch 1 [(1,4)] [(.branch 2 [(26,1)] [(.farkas [1, 1, 1])])])])
  | ⟨17, _⟩ => (.branch 1 [(1,4), (17,44)] [(.branch 2 [(8,1), (10,17)] [(.branch 3 [(2,16), (3,20)] [(.branch 0 [(4,10), (16,40), (20,42)] [(.farkas [1, 0, 1, 1]), (.branch 4 [(4,2), (44,3)] [(.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 1, 0, 1])]), (.farkas [1, 1, 1, 1])]), (.branch 0 [(4,10), (16,40), (20,42)] [(.farkas [1, 0, 1, 1]), (.branch 4 [(4,2), (44,3)] [(.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 1, 0, 0])]), (.farkas [1, 1, 1, 0])])]), (.branch 0 [(4,10), (16,40), (20,42)] [(.farkas [1, 1, 1]), (.branch 4 [(4,2), (44,3)] [(.farkas [1, 1, 1, 1]), (.branch 3 [(2,16), (3,20)] [(.farkas [1, 1, 1, 0, 1]), (.farkas [1, 1, 1, 0, 0])])]), (.farkas [1, 1, 1])])]), (.branch 2 [(8,1), (10,17)] [(.branch 3 [(2,16), (3,20)] [(.branch 4 [(4,2), (44,3)] [(.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1])]), (.branch 0 [(4,10), (16,40), (20,42)] [(.farkas [1, 1, 1, 0]), (.branch 4 [(4,2), (44,3)] [(.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 1, 0, 0])]), (.farkas [1, 1, 1, 0])])]), (.branch 4 [(4,2), (44,3)] [(.farkas [1, 1, 1]), (.branch 3 [(2,16), (3,20)] [(.farkas [1, 1, 0, 1]), (.branch 0 [(4,10), (16,40), (20,42)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 1, 1])])])])])])
  | ⟨18, _⟩ => (.branch 5 [(31,0)] [(.branch 0 [(16,8), (20,10)] [(.branch 1 [(1,4), (17,12)] [(.branch 2 [(8,1), (10,17)] [(.branch 3 [(2,16), (3,20)] [(.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 1, 1, 0]), (.farkas [1, 1, 0, 1, 1, 0])]), (.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])]), (.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 1, 0]), (.branch 3 [(2,16), (3,20)] [(.farkas [1, 1, 0, 1, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])])]), (.branch 2 [(8,1), (10,17)] [(.branch 3 [(2,16), (3,20)] [(.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 1, 0, 0]), (.farkas [1, 1, 0, 1, 0, 0])]), (.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])]), (.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 0, 0]), (.branch 3 [(2,16), (3,20)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0])])])])]), (.branch 1 [(1,4), (17,12)] [(.branch 2 [(8,1), (10,17)] [(.branch 3 [(2,16), (3,20)] [(.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.farkas [1, 1, 1, 0])]), (.branch 2 [(8,1), (10,17)] [(.branch 3 [(2,16), (3,20)] [(.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 1, 0, 0]), (.farkas [1, 1, 0, 1, 0, 0])]), (.farkas [1, 1, 0, 1, 0])]), (.branch 4 [(4,2), (12,3)] [(.farkas [1, 1, 1, 0, 0]), (.branch 3 [(2,16), (3,20)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 1, 1, 1, 0])])])])])])])
  | ⟨19, _⟩ => (.branch 0 [(4,10)] [(.branch 1 [(1,4), (17,44)] [(.branch 2 [(8,1), (10,17)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 2 [(8,1), (10,17)] [(.branch 3 [(1,4), (2,16), (3,20)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1])]), (.farkas [1, 1, 1])])])])
  | ⟨20, _⟩ => (.branch 0 [(4,10), (32,18), (36,26)] [(.branch 1 [(1,36), (16,12), (17,44)] [(.branch 2 [(2,17), (8,33), (10,49)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 2 [(2,17), (8,33), (10,49)] [(.farkas [1, 1, 1]), (.branch 3 [(1,4), (2,16), (35,20)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 0, 1, 1]), (.farkas [1, 1, 0, 1])]), (.farkas [1, 1, 1])]), (.branch 2 [(2,17), (8,33), (10,49)] [(.farkas [1, 1, 1]), (.branch 3 [(1,4), (2,16), (35,20)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1])]), (.farkas [1, 1, 1])])]), (.branch 1 [(1,36), (16,12), (17,44)] [(.branch 5 [(2,1), (4,8), (22,9)] [(.farkas [1, 1, 1]), (.branch 2 [(2,17), (8,33), (10,49)] [(.farkas [1, 0, 1, 1]), (.farkas [1, 1, 1, 0]), (.farkas [1, 1, 1, 2])]), (.farkas [1, 1, 1])]), (.branch 2 [(2,17), (8,33), (10,49)] [(.branch 4 [(1,32), (4,2), (13,34)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 1, 0]), (.farkas [1, 1, 1, 0])]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 2 [(2,17), (8,33), (10,49)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])])]), (.branch 1 [(1,36), (16,12), (17,44)] [(.branch 2 [(2,17), (8,33), (10,49)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 2 [(2,17), (8,33), (10,49)] [(.branch 4 [(1,32), (4,2), (13,34)] [(.farkas [1, 1, 1, 1]), (.farkas [1, 1, 1, 0]), (.farkas [1, 1, 1, 0])]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 2 [(2,17), (8,33), (10,49)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])])])])
  | ⟨21, _⟩ => (.branch 0 [(4,10)] [(.branch 1 [(1,4), (17,12)] [(.branch 2 [(2,17), (8,33), (10,49)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 2 [(2,17), (8,33), (10,49)] [(.farkas [1, 1, 1]), (.branch 3 [(1,4), (2,16), (35,20)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1])]), (.farkas [1, 1, 1])])])])
  | ⟨22, _⟩ => (.branch 0 [(4,10), (36,26)] [(.branch 5 [(10,1), (26,5)] [(.branch 1 [(1,36), (16,12), (17,44)] [(.farkas [1, 1, 1]), (.branch 3 [(1,36), (2,16), (3,52)] [(.farkas [1, 0, 1, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 1, 2])]), (.branch 2 [(8,1), (32,16), (42,17)] [(.branch 3 [(1,36), (2,16), (3,52)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 2, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1])])]), (.branch 3 [(1,36), (2,16), (3,52)] [(.branch 2 [(8,1), (32,16), (42,17)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 1, 2]), (.farkas [1, 1, 0, 1])]), (.branch 1 [(1,36), (16,12), (17,44)] [(.farkas [1, 1, 1, 2]), (.farkas [1, 1, 0, 1]), (.branch 2 [(8,1), (32,16), (42,17)] [(.farkas [1, 1, 1, 0, 1]), (.farkas [1, 1, 1, 1, 2]), (.farkas [1, 1, 0, 0, 1])])]), (.farkas [1, 1, 2])])]), (.branch 5 [(10,1), (26,5)] [(.branch 1 [(1,36), (16,12), (17,44)] [(.farkas [1, 1, 1]), (.branch 3 [(1,36), (2,16), (3,52)] [(.farkas [1, 0, 1, 1]), (.branch 4 [(1,32), (8,2), (13,34)] [(.farkas [1, 0, 1, 1, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 2, 1, 1])]), (.branch 4 [(1,32), (8,2), (13,34)] [(.farkas [1, 0, 1, 1, 1]), (.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 2, 2, 2])])]), (.farkas [1, 1, 1])]), (.branch 1 [(1,36), (16,12), (17,44)] [(.farkas [1, 1, 1]), (.branch 3 [(1,36), (2,16), (3,52)] [(.farkas [1, 0, 1, 1]), (.branch 4 [(1,32), (8,2), (13,34)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 1, 1])]), (.branch 4 [(1,32), (8,2), (13,34)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 1, 2, 2])])]), (.branch 2 [(8,1), (32,16), (42,17)] [(.farkas [1, 1, 0, 1]), (.branch 3 [(1,36), (2,16), (3,52)] [(.farkas [1, 0, 0, 1, 1]), (.branch 4 [(1,32), (8,2), (13,34)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 0, 1, 1, 1]), (.farkas [1, 1, 0, 1, 2, 2])]), (.branch 4 [(1,32), (8,2), (13,34)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 0, 1, 2, 2]), (.farkas [1, 1, 0, 1, 3, 3])])]), (.branch 3 [(1,36), (2,16), (3,52)] [(.farkas [1, 0, 0, 1, 1]), (.branch 4 [(1,32), (8,2), (13,34)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 0, 1, 1, 1]), (.farkas [1, 1, 0, 1, 2, 2])]), (.branch 4 [(1,32), (8,2), (13,34)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 0, 1, 2, 2]), (.farkas [1, 1, 0, 1, 3, 3])])])])])])])
  | ⟨23, _⟩ => (.branch 0 [(4,42)] [(.branch 1 [(1,4), (17,12)] [(.branch 2 [(8,1), (42,17)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 2 [(8,1), (42,17)] [(.branch 3 [(1,4), (2,16), (3,20)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1])]), (.farkas [1, 1, 1])])])])
  | ⟨24, _⟩ => (.branch 0 [(4,10)] [(.branch 1 [(1,4), (49,12)] [(.branch 2 [(8,1), (10,49)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 2 [(8,1), (10,49)] [(.branch 3 [(1,4), (2,48), (3,52)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1])]), (.farkas [1, 1, 1])])])])
  | ⟨25, _⟩ => (.branch 0 [(4,10), (36,26)] [(.branch 2 [(8,1), (10,17)] [(.branch 3 [(1,36), (2,16), (3,52)] [(.farkas [1, 1, 1]), (.branch 1 [(1,36), (16,12), (17,44)] [(.farkas [1, 0, 1, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 2, 1])]), (.farkas [1, 1, 1])]), (.branch 1 [(1,36), (16,12), (17,44)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])])]), (.branch 2 [(8,1), (10,17)] [(.branch 1 [(1,36), (16,12), (17,44)] [(.farkas [1, 1, 1]), (.branch 3 [(1,36), (2,16), (3,52)] [(.farkas [1, 0, 1, 1]), (.branch 4 [(1,32), (12,2), (13,34)] [(.farkas [1, 1, 1, 2, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 2, 2, 2, 1])]), (.farkas [1, 0, 1, 1])]), (.farkas [1, 1, 1])]), (.branch 1 [(1,36), (16,12), (17,44)] [(.farkas [1, 1, 1]), (.branch 4 [(1,32), (12,2), (13,34)] [(.farkas [1, 1, 1, 1]), (.branch 3 [(1,36), (2,16), (3,52)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 1, 1])]), (.farkas [1, 2, 2, 1])]), (.farkas [1, 1, 1])])])])
  | ⟨26, _⟩ => (.branch 0 [(4,10)] [(.branch 5 [(31,0)] [(.branch 1 [(1,4), (17,12)] [(.branch 2 [(8,1), (10,17)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.branch 2 [(8,1), (10,17)] [(.branch 3 [(1,4), (2,16), (3,20)] [(.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.farkas [1, 1, 0, 1])])])])])
  | ⟨27, _⟩ => (.branch 1 [(1,20)] [(.branch 2 [(10,1)] [(.branch 0 [(4,10), (20,42)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])])])])
  | ⟨28, _⟩ => (.branch 0 [(20,10)] [(.branch 1 [(33,20)] [(.branch 2 [(10,33)] [(.farkas [1, 1, 1])])])])
  | ⟨29, _⟩ => (.branch 0 [(20,10)] [(.branch 1 [(1,20)] [(.branch 2 [(2,1), (10,33)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])])])])
  | ⟨30, _⟩ => (.branch 0 [(52,10)] [(.branch 1 [(1,52)] [(.branch 3 [(2,0), (3,52)] [(.branch 2 [(32,16), (10,1), (42,17)] [(.branch 4 [(4,32), (10,1), (14,33)] [(.branch 5 [(16,4), (10,1), (26,5)] [(.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1])]), (.farkas [1, 0, 0, 1, 1]), (.branch 5 [(16,4), (10,1), (26,5)] [(.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])])]), (.farkas [1, 0, 1, 1]), (.branch 4 [(4,32), (10,1), (14,33)] [(.branch 5 [(16,4), (10,1), (26,5)] [(.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])]), (.farkas [1, 0, 0, 1, 1]), (.branch 5 [(16,4), (10,1), (26,5)] [(.farkas [1, 1, 1, 0, 2, 2]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 3, 3])])])]), (.branch 2 [(32,16), (10,1), (42,17)] [(.branch 4 [(4,32), (10,1), (14,33)] [(.branch 5 [(16,4), (10,1), (26,5)] [(.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1])]), (.farkas [1, 0, 0, 1, 1]), (.branch 5 [(16,4), (10,1), (26,5)] [(.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])])]), (.farkas [1, 0, 1, 1]), (.branch 4 [(4,32), (10,1), (14,33)] [(.branch 5 [(16,4), (10,1), (26,5)] [(.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])]), (.farkas [1, 0, 0, 1, 1]), (.branch 5 [(16,4), (10,1), (26,5)] [(.farkas [1, 1, 1, 0, 2, 2]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 3, 3])])])])])])])
  | ⟨31, _⟩ => (.branch 1 [(1,20)] [(.branch 0 [(16,10), (20,42)] [(.branch 2 [(10,1), (42,17)] [(.farkas [1, 1, 1]), (.branch 4 [(4,32), (10,1), (14,33)] [(.farkas [1, 1, 2, 1]), (.farkas [1, 0, 1, 1]), (.farkas [1, 0, 1, 1])])]), (.branch 2 [(10,1), (42,17)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])])])])
  | ⟨32, _⟩ => (.branch 0 [(20,10)] [(.branch 1 [(1,20), (33,28)] [(.branch 2 [(8,1), (10,33)] [(.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 2 [(8,1), (10,33)] [(.branch 3 [(1,20), (2,32), (3,52)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1])]), (.farkas [1, 1, 1])])])])
  | ⟨33, _⟩ => (.branch 0 [(52,10)] [(.branch 1 [(1,52)] [(.branch 2 [(10,1)] [(.farkas [1, 1, 1])])])])
  | ⟨34, _⟩ => (.branch 0 [(20,10)] [(.branch 1 [(1,20)] [(.branch 2 [(10,1)] [(.farkas [1, 1, 1])])])])
  | ⟨35, _⟩ => (.branch 0 [(4,10)] [(.branch 1 [(1,4)] [(.branch 2 [(10,1)] [(.farkas [1, 1, 1])])])])
  | ⟨36, _⟩ => (.branch 0 [(4,2)] [(.branch 1 [(1,4)] [(.branch 2 [(2,1)] [(.farkas [1, 1, 1])])])])
  | ⟨37, _⟩ => (.branch 0 [(4,2)] [(.branch 1 [(1,4)] [(.branch 2 [(2,1)] [(.farkas [1, 1, 1])])])])
  | ⟨38, _⟩ => (.sink 0)
  | ⟨39, _⟩ => (.sink 0)
  | ⟨40, _⟩ => (.sink 0)
  | ⟨41, _⟩ => (.sink 0)
  | ⟨42, _⟩ => (.sink 0)
  | ⟨43, _⟩ => (.branch 0 [(32,30)] [(.branch 5 [(30,1)] [(.branch 1 [(1,32), (8,20), (9,52)] [(.farkas [1, 1, 1]), (.branch 2 [(1,32), (2,8), (3,40)] [(.farkas [1, 0, 1, 1]), (.branch 3 [(1,32), (20,2), (21,34)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 1, 1])]), (.branch 3 [(1,32), (20,2), (21,34)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 1, 2, 2])])]), (.branch 2 [(1,32), (2,8), (3,40)] [(.farkas [1, 0, 1, 1]), (.branch 3 [(1,32), (20,2), (21,34)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 1, 2, 2])]), (.branch 3 [(1,32), (20,2), (21,34)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 2, 2]), (.farkas [1, 1, 1, 3, 3])])])])])])
  | ⟨44, _⟩ => (.sink 0)
  | ⟨45, _⟩ => (.branch 0 [(16,46)] [(.branch 4 [(46,1)] [(.branch 5 [(14,0), (15,16)] [(.branch 1 [(1,16), (8,4), (9,20)] [(.farkas [1, 0, 1, 1]), (.branch 2 [(1,16), (2,8), (3,24)] [(.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 1, 1, 0, 1, 1])]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])])]), (.branch 2 [(1,16), (2,8), (3,24)] [(.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2]), (.farkas [1, 1, 1, 0, 3, 3])])])]), (.branch 1 [(1,16), (8,4), (9,20)] [(.farkas [1, 0, 1, 1]), (.branch 2 [(1,16), (2,8), (3,24)] [(.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 1, 1, 0, 1, 1])]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])])]), (.branch 2 [(1,16), (2,8), (3,24)] [(.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2]), (.farkas [1, 1, 1, 0, 3, 3])])])])])])])
  | ⟨46, _⟩ => (.branch 0 [(16,14)] [(.branch 4 [(6,1), (14,33)] [(.branch 1 [(1,16), (8,36), (9,52)] [(.farkas [1, 1, 1]), (.branch 3 [(1,16), (4,2), (37,18)] [(.farkas [1, 0, 1, 1]), (.branch 2 [(1,16), (2,8), (3,24)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [2, 3, 4, 3, 2])]), (.farkas [1, 1, 1, 1])]), (.farkas [1, 1, 1])]), (.branch 5 [(5,0), (23,8)] [(.branch 1 [(1,16), (8,36), (9,52)] [(.farkas [1, 0, 1, 1]), (.branch 2 [(1,16), (2,8), (3,24)] [(.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,16), (4,2), (37,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 1, 1, 0, 1, 1])]), (.branch 3 [(1,16), (4,2), (37,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])])]), (.branch 2 [(1,16), (2,8), (3,24)] [(.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,16), (4,2), (37,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])]), (.branch 3 [(1,16), (4,2), (37,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2]), (.farkas [1, 1, 1, 0, 3, 3])])])]), (.branch 1 [(1,16), (8,36), (9,52)] [(.farkas [1, 0, 1, 1]), (.branch 2 [(1,16), (2,8), (3,24)] [(.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,16), (4,2), (37,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 1, 1, 0, 1, 1])]), (.branch 3 [(1,16), (4,2), (37,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])])]), (.branch 2 [(1,16), (2,8), (3,24)] [(.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,16), (4,2), (37,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])]), (.branch 3 [(1,16), (4,2), (37,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2]), (.farkas [1, 1, 1, 0, 3, 3])])])])])])])
  | ⟨47, _⟩ => (.branch 0 [(48,14)] [(.branch 4 [(14,1)] [(.branch 5 [(16,0), (30,1)] [(.branch 1 [(1,48), (8,4), (9,52)] [(.farkas [1, 0, 1, 1]), (.branch 2 [(1,48), (2,8), (3,56)] [(.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,48), (4,2), (5,50)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 1, 1, 0, 1, 1])]), (.branch 3 [(1,48), (4,2), (5,50)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])])]), (.branch 2 [(1,48), (2,8), (3,56)] [(.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,48), (4,2), (5,50)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])]), (.branch 3 [(1,48), (4,2), (5,50)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2]), (.farkas [1, 1, 1, 0, 3, 3])])])]), (.branch 1 [(1,48), (8,4), (9,52)] [(.farkas [1, 0, 1, 1]), (.branch 2 [(1,48), (2,8), (3,56)] [(.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,48), (4,2), (5,50)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 1, 1, 0, 1, 1])]), (.branch 3 [(1,48), (4,2), (5,50)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])])]), (.branch 2 [(1,48), (2,8), (3,56)] [(.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,48), (4,2), (5,50)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])]), (.branch 3 [(1,48), (4,2), (5,50)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2]), (.farkas [1, 1, 1, 0, 3, 3])])])])])])])
  | ⟨48, _⟩ => (.branch 0 [(16,14)] [(.branch 4 [(14,1)] [(.branch 5 [(31,0)] [(.branch 1 [(1,16), (8,4), (9,20)] [(.farkas [1, 0, 1, 1]), (.branch 2 [(1,16), (2,8), (3,24)] [(.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 1, 1, 0, 1, 1])]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])])]), (.branch 2 [(1,16), (2,8), (3,24)] [(.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])]), (.branch 3 [(1,16), (4,2), (5,18)] [(.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2]), (.farkas [1, 1, 1, 0, 3, 3])])])])])])])
  | ⟨49, _⟩ => (.sink 0)
  | ⟨50, _⟩ => (.sink 0)
  | ⟨51, _⟩ => (.sink 0)
  | ⟨52, _⟩ => (.branch 0 [(32,30)] [(.branch 1 [(1,32)] [(.branch 5 [(30,1)] [(.farkas [1, 1, 1])])])])
  | ⟨53, _⟩ => (.sink 0)
  | ⟨54, _⟩ => (.sink 0)
  | _ => (.sink 0)

private theorem farkasTrees6_infeas_valid (r : Fin 56) (hne : r ≠ ⟨5, by omega⟩) :
    checkTree 6 0 false (outMasks6 r) [] (farkasTrees6 r) = true := by
  revert hne; fin_cases r <;> decide

private theorem farkasTree6_dzitsoev_bound_valid :
    checkTree 6 36 true dzitsoevOutMask [] (farkasTrees6 ⟨5, by omega⟩) = true := by
  decide

/-- **Theorem 2.5(2) (Unconditional $k = 6$ Dzitsoev Uniqueness & $n = 36$ Minimum):**
Across ALL `32,768` labeled 6-tournaments and ALL unbounded positive weight vectors
$\mathbf{n} \in \mathbb{Z}_{\ge 1}^6$, if `emptyBlowup Q n` or `ttBlowup Q n` has
no strong Seymour vertex, then $Q \cong \mathrm{DzitsoevQ}$ AND $\sum n_i \ge 36$. -/
theorem theorem25_k6_dzitsoev_uniqueness_and_min36 (Q : OrientedGraph (Fin 6)) [DecidableRel Q.adj]
    (hT : Q.IsTournament) (n : Fin 6 → ℕ) (hn : ∀ i, 1 ≤ n i)
    (hNoStrong : (¬ ∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∨
                 (¬ ∃ v, (ttBlowup Q n).IsStrongSeymourVertex v)) :
    Nonempty (Q.Iso DzitsoevQ) ∧ 36 ≤ ∑ i : Fin 6, n i := by
  have hAllQ : ∀ i : Fin 6, HasBlowupHallViolation Q n i := by
    rcases hNoStrong with h1 | h2
    · rw [emptyBlowup_exists_strong_iff Q n hn] at h1; push Not at h1; exact h1
    · rw [ttBlowup_exists_strong_iff Q n hn] at h2; push Not at h2; exact h2
  obtain ⟨r, ⟨e⟩⟩ := tour6_orbit_complete Q hT
  let n' : Fin 6 → ℕ := fun j => n (e.toEquiv.symm j)
  have hn' : ∀ j, 1 ≤ n' j := fun j => hn (e.toEquiv.symm j)
  have hAllR : ∀ j : Fin 6, HasBlowupHallViolation (reps6 r).toOrientedGraph n' j := by
    intro j
    have h1 := (blowup_hallViolation_iso_iff e n (e.toEquiv.symm j)).mp (hAllQ (e.toEquiv.symm j))
    rwa [e.toEquiv.apply_symm_apply] at h1
  by_cases hrdz : r = ⟨5, by omega⟩
  · subst hrdz
    have hdzIso : (reps6 ⟨5, by omega⟩).toOrientedGraph.Iso DzitsoevQ :=
      { toEquiv := Equiv.refl _
        map_adj' := fun u v => by fin_cases u <;> fin_cases v <;> decide }
    refine ⟨⟨{ toEquiv := e.toEquiv.trans hdzIso.toEquiv
               map_adj' := fun u v => ((hdzIso.map_adj (e.toEquiv u) (e.toEquiv v)).trans (e.map_adj u v)).symm }⟩, ?_⟩
    have hhom : ∀ u v : Fin 6, (reps6 ⟨5, by omega⟩).toOrientedGraph.adj u v ↔
        (dzitsoevOutMask u).testBit v.val = true := by
      intro u v; fin_cases u <;> fin_cases v <;> decide
    have hle := (checkTree_sound hhom hn' hAllR (fun _ hr => by simp at hr) farkasTree6_dzitsoev_bound_valid).2
    have hsum_eq : ∑ j : Fin 6, n' j = ∑ i : Fin 6, n i := by
      exact Equiv.sum_comp e.toEquiv.symm n
    omega
  · exfalso
    have hhom : ∀ u v : Fin 6, (reps6 r).toOrientedGraph.adj u v ↔ (outMasks6 r u).testBit v.val = true := by
      intro u v; rfl
    have hstr := (checkTree_infeas_sound hhom (farkasTrees6_infeas_valid r hrdz) n' hn').1
    rw [emptyBlowup_exists_strong_iff _ n' hn'] at hstr
    rcases hstr with ⟨j, hj⟩
    exact hj (hAllR j)

/-- Optimal 36-vertex blowup fiber sizes `(7, 3, 11, 3, 9, 3)` on `DzitsoevQ`. -/
def dzitsoev36Sizes (i : Fin 6) : ℕ :=
  if i.val = 0 then 7
  else if i.val = 1 then 3
  else if i.val = 2 then 11
  else if i.val = 3 then 3
  else if i.val = 4 then 9
  else 3

/-- **Theorem 2.5(2) Sharpness Witness ($n = 36$):**
On `DzitsoevQ` with weights `(7, 3, 11, 3, 9, 3)`, total order is `36`, empty-fiber blowup
has `509` arcs, TT-fiber blowup has `630` arcs, and BOTH have zero strong Seymour vertices. -/
theorem dzitsoev_36_witness :
    (∑ i : Fin 6, dzitsoev36Sizes i = 36) ∧
    (emptyBlowup DzitsoevQ dzitsoev36Sizes).arcCount = 509 ∧
    (ttBlowup DzitsoevQ dzitsoev36Sizes).arcCount = 630 ∧
    (¬ ∃ v, (emptyBlowup DzitsoevQ dzitsoev36Sizes).IsStrongSeymourVertex v) ∧
    (¬ ∃ v, (ttBlowup DzitsoevQ dzitsoev36Sizes).IsStrongSeymourVertex v) := by
  have hn : ∀ i : Fin 6, 1 ≤ dzitsoev36Sizes i := by intro i; fin_cases i <;> decide
  have hAll : ∀ i : Fin 6, HasBlowupHallViolation DzitsoevQ dzitsoev36Sizes i := by
    intro i; fin_cases i
    · exact ⟨{1, 4, 5}, by decide, by decide, by decide⟩
    · exact ⟨{4, 5}, by decide, by decide, by decide⟩
    · exact ⟨{0, 1, 3}, by decide, by decide, by decide⟩
    · exact ⟨{0}, by decide, by decide, by decide⟩
    · exact ⟨{2, 5}, by decide, by decide, by decide⟩
    · exact ⟨{2}, by decide, by decide, by decide⟩
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · rw [emptyBlowup_arcCount]; decide
  · rw [ttBlowup_arcCount, emptyBlowup_arcCount]; decide
  · rw [emptyBlowup_exists_strong_iff DzitsoevQ dzitsoev36Sizes hn]; push Not; exact hAll
  · rw [ttBlowup_exists_strong_iff DzitsoevQ dzitsoev36Sizes hn]; push Not; exact hAll

/-! ## Part (3a): Exact 1-Arc Deletion Rigidity of `DzitsoevQ` (All 15 Arcs) -/

private def dzArcList : Fin 15 → Fin 6 × Fin 6
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 4)
  | ⟨2, _⟩ => (0, 5)
  | ⟨3, _⟩ => (1, 3)
  | ⟨4, _⟩ => (1, 4)
  | ⟨5, _⟩ => (1, 5)
  | ⟨6, _⟩ => (2, 0)
  | ⟨7, _⟩ => (2, 1)
  | ⟨8, _⟩ => (2, 3)
  | ⟨9, _⟩ => (3, 0)
  | ⟨10, _⟩ => (3, 4)
  | ⟨11, _⟩ => (4, 2)
  | ⟨12, _⟩ => (4, 5)
  | ⟨13, _⟩ => (5, 2)
  | ⟨14, _⟩ => (5, 3)

private def farkasTreesDel1 : Fin 15 → FarkasTree
  | ⟨0, _⟩ => (.branch 0 [(16,4), (48,12)] [(.branch 2 [(8,16), (11,48)] [(.branch 3 [(1,32), (17,36)] [(.branch 4 [(32,8), (36,11)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 1])]), (.farkas [1, 1, 1, 1])]), (.branch 4 [(32,8), (36,11)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 0])]), (.farkas [1, 1, 1, 0])])]), (.branch 4 [(32,8), (36,11)] [(.branch 3 [(1,32), (17,36)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 1, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 1])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 1, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 0])])]), (.farkas [1, 1, 1])])]), (.branch 2 [(8,16), (11,48)] [(.branch 3 [(1,32), (17,36)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.branch 4 [(32,8), (36,11)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 0])]), (.farkas [1, 1, 1, 0])])]), (.branch 3 [(1,32), (17,36)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.branch 4 [(32,8), (36,11)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 1, 1])])])])])])
  | ⟨1, _⟩ => (.branch 4 [(32,8), (36,11)] [(.branch 0 [(2,24), (32,12), (34,28)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.farkas [1, 1, 1, 0])]), (.branch 2 [(1,32), (8,16), (11,48)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 1, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 2, 1, 2, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 1, 1, 2, 0])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 2, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 1, 2, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])])])]), (.branch 1 [(8,1), (48,4), (56,5)] [(.branch 2 [(1,32), (8,16), (11,48)] [(.farkas [1, 1, 0, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 0, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 0, 1, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])])]), (.branch 2 [(1,32), (8,16), (11,48)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])])]), (.branch 2 [(1,32), (8,16), (11,48)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])])])]), (.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.farkas [1, 1, 1, 0])]), (.branch 2 [(1,32), (8,16), (11,48)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])])]), (.branch 2 [(1,32), (8,16), (11,48)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])])])])]), (.branch 0 [(2,24), (32,12), (34,28)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 1, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 2, 0]), (.farkas [1, 0, 1, 1, 0]), (.farkas [1, 1, 1, 2, 0])]), (.farkas [1, 1, 1, 0])]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 1 [(8,1), (48,4), (56,5)] [(.branch 2 [(1,32), (8,16), (11,48)] [(.farkas [1, 1, 1, 0]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 0, 1, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 0, 1, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 2, 1, 1, 2])])]), (.branch 2 [(1,32), (8,16), (11,48)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])])])]), (.branch 2 [(1,32), (8,16), (11,48)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])])])])]), (.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0]), (.branch 2 [(1,32), (8,16), (11,48)] [(.farkas [2, 1, 3, 1, 2]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.farkas [1, 1, 1, 0])]), (.branch 2 [(1,32), (8,16), (11,48)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 2, 0, 1, 1]), (.farkas [1, 1, 0, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])])])]), (.branch 2 [(1,32), (8,16), (11,48)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 6, 2, 1, 3]), (.farkas [1, 1, 0, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])])])])])])])
  | ⟨2, _⟩ => (.branch 2 [(9,16), (11,48)] [(.branch 4 [(32,8), (36,11)] [(.branch 0 [(2,40), (16,36), (18,44)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,2), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 3, 2, 1, 4, 3]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 2, 1, 2, 1])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 1]), (.branch 3 [(1,2), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 1, 0, 0])]), (.branch 3 [(1,2), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [3, 3, 4, 6, 2, 4]), (.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 2, 2, 3, 1, 1])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [3, 3, 2, 3, 4, 5]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [2, 1, 2, 3, 2, 3]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1]), (.farkas [1, 1, 1, 0]), (.farkas [1, 1, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1]), (.branch 3 [(1,2), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.farkas [1, 1, 0, 0])])]), (.branch 0 [(2,40), (16,36), (18,44)] [(.branch 3 [(1,2), (16,36), (17,38)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 1, 0, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0, 1]), (.farkas [1, 0, 1, 1, 0, 0]), (.farkas [1, 1, 0, 1, 0, 0])]), (.farkas [1, 1, 2, 1, 1])]), (.farkas [1, 0, 1, 1]), (.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 2, 1, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0, 1]), (.farkas [1, 0, 1, 0, 1, 0]), (.farkas [1, 0, 1, 1, 0, 0])]), (.farkas [1, 1, 3, 2, 2])])]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])])]), (.branch 4 [(32,8), (36,11)] [(.branch 0 [(2,40), (16,36), (18,44)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,2), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 2, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 3, 5, 1, 7, 3]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.branch 3 [(1,2), (16,36), (17,38)] [(.lpBound 1 [3, 15, 14, 6, 6, 13] [0, 0, 0, 0, 0, 0]), (.farkas [1, 2, 1, 0, 2, 2]), (.lpBound 1 [3, 21, 17, 6, 12, 19] [0, 0, 0, 0, 0, 0])]), (.branch 3 [(1,2), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 1, 0, 0])]), (.branch 3 [(1,2), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1, 1, 1]), (.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 2, 1, 3, 2, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 2, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [2, 1, 1, 1, 3, 2]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 2, 1]), (.farkas [1, 1, 1, 0]), (.farkas [1, 1, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.branch 3 [(1,2), (16,36), (17,38)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 1, 1, 2, 1]), (.lpBound 1 [14, 3, 21, 6, 12, 19] [0, 0, 0, 0, 0, 0]), (.farkas [1, 1, 2, 1, 2, 2])]), (.farkas [1, 1, 0, 2, 1]), (.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 2, 1, 4, 2]), (.lpBound 1 [17, 3, 27, 6, 18, 25] [0, 0, 0, 0, 0, 0]), (.farkas [1, 1, 3, 1, 4, 3])])]), (.branch 3 [(1,2), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.farkas [1, 1, 0, 0])])]), (.branch 0 [(2,40), (16,36), (18,44)] [(.branch 3 [(1,2), (16,36), (17,38)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 1, 0, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.lpBound 1 [9, 14, 3, 6, 6, 13] [0, 0, 0, 0, 0, 0]), (.farkas [1, 0, 1, 1, 0, 0]), (.farkas [1, 1, 0, 1, 0, 0])]), (.farkas [1, 1, 1, 1, 1])]), (.farkas [1, 0, 1, 1]), (.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 1, 1, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.lpBound 1 [9, 17, 3, 6, 12, 19] [0, 0, 0, 0, 0, 0]), (.farkas [1, 0, 1, 0, 1, 0]), (.farkas [1, 0, 1, 1, 0, 0])]), (.farkas [1, 1, 1, 2, 2])])]), (.farkas [1, 1, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.branch 3 [(1,2), (16,36), (17,38)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 0, 1, 1, 1]), (.lpBound 1 [14, 3, 9, 6, 12, 19] [0, 0, 0, 0, 0, 0]), (.farkas [1, 1, 0, 1, 2, 2])]), (.farkas [1, 0, 0, 1, 1]), (.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 0, 1, 2, 2]), (.lpBound 1 [17, 3, 9, 6, 18, 25] [0, 0, 0, 0, 0, 0]), (.farkas [1, 1, 0, 1, 3, 3])])]), (.farkas [1, 1, 1, 0]), (.farkas [1, 1, 0, 0])])])])])
  | ⟨3, _⟩ => (.branch 1 [(16,4), (48,12)] [(.branch 2 [(8,16), (11,48)] [(.branch 4 [(32,8), (36,11)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 1])]), (.farkas [1, 1, 1, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 0])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 1]), (.farkas [1, 1, 1, 0]), (.farkas [1, 1, 1, 0])])]), (.branch 4 [(32,8), (36,11)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 0])])]), (.farkas [1, 1, 1])])]), (.branch 2 [(8,16), (11,48)] [(.branch 4 [(32,8), (36,11)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.farkas [1, 1, 1, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 0])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.farkas [1, 1, 1, 0]), (.farkas [1, 1, 1, 0])])]), (.branch 4 [(32,8), (36,11)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 0])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.farkas [1, 1, 1, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 1, 1])])])])])])
  | ⟨4, _⟩ => (.branch 4 [(32,8), (36,11)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,17), (32,4), (40,21)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.branch 2 [(2,32), (8,16), (11,48)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 2, 3, 2, 0, 2]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 1, 1, 2, 0])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 3, 0, 2, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 1, 2, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 2]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [2, 1, 1, 1, 2, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.farkas [1, 1, 1, 0])])]), (.branch 1 [(8,17), (32,4), (40,21)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.branch 2 [(2,32), (8,16), (11,48)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 1, 0, 1, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 1])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])])]), (.branch 2 [(2,32), (8,16), (11,48)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 1, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 1, 1, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 2, 0, 1, 1, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 1])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])])])]), (.branch 1 [(8,17), (32,4), (40,21)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.branch 2 [(2,32), (8,16), (11,48)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 2]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [4, 1, 3, 1, 2, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])])]), (.branch 2 [(2,32), (8,16), (11,48)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 1, 1, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 2, 0, 1, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [3, 2, 2, 1, 3, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 2]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [5, 2, 4, 1, 3, 2]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])])])])]), (.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,17), (32,4), (40,21)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.branch 2 [(2,32), (8,16), (11,48)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 3, 2, 0, 2]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 1, 0, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 1, 0, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 1, 1, 2, 0])]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 1, 2, 0])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1, 2, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0]), (.branch 2 [(2,32), (8,16), (11,48)] [(.farkas [2, 1, 1, 0, 2]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.farkas [1, 1, 1, 0])])]), (.branch 2 [(2,32), (8,16), (11,48)] [(.branch 1 [(8,17), (32,4), (40,21)] [(.farkas [1, 1, 1, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0]), (.farkas [1, 0, 1, 1, 1]), (.farkas [1, 1, 2, 1, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 2, 5, 2, 4]), (.farkas [1, 1, 2, 0, 2]), (.farkas [1, 2, 5, 1, 4])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.farkas [1, 1, 1])]), (.branch 1 [(8,17), (32,4), (40,21)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.branch 2 [(2,32), (8,16), (11,48)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 3, 2, 0, 2]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 1, 0, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 3, 2, 0, 2])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 1, 0, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 5, 3, 0, 3])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [3, 1, 3, 1, 2, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 1, 0, 1, 1])])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [2, 1, 0, 1]), (.branch 2 [(2,32), (8,16), (11,48)] [(.farkas [2, 1, 1, 0, 2]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 2 [(2,32), (8,16), (11,48)] [(.farkas [2, 1, 1, 0, 2]), (.farkas [1, 1, 0, 0, 1]), (.farkas [2, 3, 1, 0, 4])])])])])])
  | ⟨5, _⟩ => (.branch 2 [(10,16), (11,48)] [(.branch 4 [(32,8), (36,11)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (16,36), (24,37)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 2, 1, 1, 2, 2]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 1]), (.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 2, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [2, 3, 1, 1, 4, 4]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])])]), (.branch 1 [(8,1), (16,36), (24,37)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 1]), (.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 2, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])])]), (.branch 1 [(8,1), (16,36), (24,37)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 1]), (.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 2, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 1, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (16,36), (24,37)] [(.farkas [1, 1, 1, 0, 0]), (.farkas [1, 0, 0, 1, 1]), (.farkas [2, 3, 4, 2, 3])]), (.farkas [1, 1, 1, 1]), (.branch 1 [(8,1), (16,36), (24,37)] [(.farkas [1, 1, 2, 1, 1]), (.farkas [1, 0, 0, 1, 1]), (.farkas [1, 2, 4, 3, 4])])]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])])]), (.branch 4 [(32,8), (36,11)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (16,36), (24,37)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 2, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 2, 3, 1, 4, 2]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 2, 1]), (.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 2, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 1, 1, 0])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0])])]), (.branch 1 [(8,1), (16,36), (24,37)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 0, 2, 1]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [2, 1, 1, 1, 2, 2]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 2, 1]), (.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 1, 0])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 2, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])])])])]), (.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (16,36), (24,37)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 0]), (.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 1, 1])]), (.farkas [1, 0, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 1, 1]), (.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 2, 2])])]), (.farkas [1, 1, 1]), (.branch 1 [(8,1), (16,36), (24,37)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 1, 1]), (.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 2, 2])]), (.farkas [1, 0, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 2, 2]), (.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 3, 3])])])])])])
  | ⟨6, _⟩ => (.branch 4 [(32,8), (36,10)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1]), (.branch 5 [(4,2), (8,17), (12,19)] [(.branch 2 [(2,48), (8,17), (10,49)] [(.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 0, 1, 0, 0, 1]), (.farkas [1, 1, 1, 1, 0, 2])]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 2 [(2,48), (8,17), (10,49)] [(.farkas [1, 1, 2, 0, 2]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 2 [(2,48), (8,17), (10,49)] [(.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 2, 3, 2, 0, 2]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 2]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 2 [(2,48), (8,17), (10,49)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 1]), (.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 1, 2, 1, 0, 2]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 2]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 1, 0, 0, 1])])])]), (.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1]), (.branch 5 [(4,2), (8,17), (12,19)] [(.branch 2 [(2,48), (8,17), (10,49)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 0, 1, 0, 0, 1]), (.farkas [1, 1, 1, 1, 0, 2])]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 2 [(2,48), (8,17), (10,49)] [(.farkas [1, 1, 2, 0, 2]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 2 [(2,48), (8,17), (10,49)] [(.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 1, 0, 2, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 2]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 2 [(2,48), (8,17), (10,49)] [(.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 1, 0, 1, 0]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 1, 0, 2, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 2]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 1, 0, 0, 1])])])]), (.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1]), (.branch 5 [(4,2), (8,17), (12,19)] [(.branch 2 [(2,48), (8,17), (10,49)] [(.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 0, 1, 0, 0, 1]), (.farkas [1, 1, 1, 1, 0, 2])]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 2 [(2,48), (8,17), (10,49)] [(.farkas [1, 1, 2, 0, 2]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 2 [(2,48), (8,17), (10,49)] [(.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 2]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 2 [(2,48), (8,17), (10,49)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 1]), (.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 1, 2, 1, 0, 2]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 1, 1, 0, 0, 2]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 1, 0, 0, 1])])])])]), (.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0]), (.branch 2 [(2,48), (8,17), (10,49)] [(.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 2 [(2,48), (8,17), (10,49)] [(.farkas [1, 1, 2, 1, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 2 [(2,48), (8,17), (10,49)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 0, 1, 1, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 4, 3, 0, 2])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 0, 1, 1, 0, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [2, 4, 3, 1, 3]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 2 [(2,48), (8,17), (10,49)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 3, 2, 0, 2]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 4, 2, 0, 3])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])])])]), (.branch 2 [(2,48), (8,17), (10,49)] [(.farkas [1, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.farkas [1, 1, 1])]), (.branch 1 [(8,1), (48,4), (56,5)] [(.branch 2 [(2,48), (8,17), (10,49)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 2, 1, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 2, 3, 1, 2])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 2 [(2,48), (8,17), (10,49)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 0, 1, 1, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,2), (8,17), (12,19)] [(.farkas [1, 0, 1, 1, 0, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 5, 3, 0, 3])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [2, 4, 2, 1, 3]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 2 [(2,48), (8,17), (10,49)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 3, 2, 0, 2]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 4, 2, 0, 3])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [4, 6, 2, 3, 5]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])])])])])])
  | ⟨7, _⟩ => (.branch 2 [(8,16), (9,50)] [(.branch 4 [(32,8), (36,9)] [(.branch 5 [(4,1), (12,17)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 0, 1, 0, 1, 0]), (.farkas [1, 1, 1, 1, 0, 1]), (.farkas [1, 2, 2, 1, 1, 2])]), (.farkas [1, 1, 1, 1, 1]), (.farkas [1, 1, 1, 0, 1])]), (.farkas [1, 0, 1, 1]), (.farkas [1, 1, 1, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 0, 1, 0, 1, 0]), (.farkas [1, 1, 1, 1, 0, 0]), (.farkas [1, 2, 2, 1, 1, 1])]), (.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 1, 0, 0])]), (.farkas [1, 0, 1, 1]), (.farkas [1, 1, 1, 0])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 5 [(4,1), (12,17)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 1, 1, 0, 1]), (.farkas [1, 2, 0, 2, 1, 2])]), (.farkas [1, 0, 1, 1, 1]), (.farkas [1, 1, 1, 0, 1])]), (.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 0, 1, 0, 0]), (.farkas [1, 1, 1, 1, 0, 0]), (.farkas [1, 2, 0, 2, 1, 2])]), (.farkas [1, 0, 1, 1, 1]), (.farkas [1, 1, 1, 0, 0])])]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])])]), (.branch 4 [(32,8), (36,9)] [(.branch 5 [(4,1), (12,17)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1]), (.farkas [1, 2, 1, 1, 2])]), (.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 0, 1, 0, 1, 0]), (.farkas [1, 1, 1, 1, 0, 0]), (.farkas [1, 2, 1, 1, 1, 1])]), (.farkas [1, 1, 1, 1, 0]), (.farkas [1, 1, 1, 0, 0])]), (.farkas [1, 1, 1, 0]), (.farkas [1, 1, 1, 0])])]), (.branch 5 [(4,1), (12,17)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 2, 3, 0, 1, 2])]), (.farkas [1, 1, 1, 0, 1]), (.farkas [1, 2, 0, 1, 2])]), (.farkas [1, 0, 1, 1]), (.farkas [1, 1, 0, 1])]), (.branch 0 [(2,8), (16,4), (50,12)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 1, 1, 1, 0, 0]), (.farkas [1, 0, 2, 0, 1, 2])]), (.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 0])]), (.farkas [1, 0, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 0]), (.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 1, 1])])])])])])
  | ⟨8, _⟩ => (.branch 2 [(1,48), (3,56)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 1, 0, 0, 1]), (.farkas [1, 0, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 2, 3, 3, 2]), (.farkas [1, 0, 1, 0, 1]), (.farkas [1, 3, 5, 4, 3])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 0, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 2, 2, 1, 3])]), (.farkas [1, 1, 1, 1])]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 1, 1, 2]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 2, 1, 3]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 1, 1, 2])]), (.farkas [1, 2, 1, 3])])]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 1, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 2, 1])]), (.farkas [1, 1, 1])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 0, 1, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 2, 1, 3])]), (.farkas [1, 1, 1])])]), (.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 0, 0, 1]), (.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 0, 1, 0, 0, 1])]), (.farkas [1, 1, 0, 0, 1])]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 2, 3, 1, 2]), (.farkas [1, 1, 2, 0, 1]), (.farkas [1, 3, 5, 1, 3])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 0, 0, 1, 0, 1]), (.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 1, 0, 1, 0])]), (.farkas [1, 1, 0, 1])]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 1, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 0, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 1, 0, 0, 1, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 2, 2, 2, 0, 3]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1, 0])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 2, 2, 0, 3]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 3, 2, 0, 4])])])]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 1, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 1, 1, 0, 0])]), (.farkas [1, 0, 1, 1])]), (.farkas [1, 1, 1])]), (.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 3, 4, 2, 2]), (.farkas [1, 1, 1, 0, 0]), (.farkas [1, 5, 7, 3, 3])]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 1, 0, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 0, 0, 1]), (.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 0, 1, 0, 0, 1])]), (.farkas [1, 1, 0, 0, 1])]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [2, 3, 5, 1, 4]), (.farkas [1, 1, 2, 0, 1]), (.farkas [2, 5, 9, 1, 6])])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 0, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1, 0]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 0, 0, 1, 0, 1]), (.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 1, 0, 0, 0, 1])]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 0, 0, 1, 0, 1]), (.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 1, 1, 0, 0, 0])])]), (.farkas [1, 1, 0, 1])]), (.branch 4 [(4,3), (32,8), (36,11)] [(.farkas [1, 1, 0, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 0, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 1, 1, 0, 0, 0])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 0, 1, 0]), (.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 1, 1, 0, 0, 0])])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 2, 2, 0, 3]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 3, 2, 0, 4])])])])])])
  | ⟨9, _⟩ => (.branch 3 [(16,36)] [(.branch 1 [(8,0), (56,4)] [(.branch 2 [(8,16), (11,48)] [(.branch 4 [(32,8), (36,11)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.branch 4 [(32,8), (36,11)] [(.branch 5 [(4,3), (8,16), (12,19)] [(.farkas [1, 2, 1, 1, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.farkas [1, 1, 0, 1])])]), (.branch 2 [(8,16), (11,48)] [(.branch 4 [(32,8), (36,11)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.branch 4 [(32,8), (36,11)] [(.branch 5 [(4,3), (8,16), (12,19)] [(.farkas [1, 2, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.farkas [1, 1, 0, 1])])])])])
  | ⟨10, _⟩ => (.branch 3 [(1,50)] [(.branch 2 [(8,0), (11,48)] [(.branch 4 [(32,8), (36,11)] [(.branch 5 [(8,1), (12,3)] [(.farkas [1, 1, 0, 1]), (.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 0, 0, 1, 0, 1]), (.farkas [1, 2, 1, 0, 1, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 1, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 5 [(8,1), (12,3)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.farkas [1, 1, 0, 0, 1]), (.farkas [1, 0, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 2, 1, 0, 1, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 0, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1])])])]), (.branch 4 [(32,8), (36,11)] [(.branch 5 [(8,1), (12,3)] [(.farkas [1, 1, 0, 1]), (.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 0, 0, 1, 0, 1]), (.farkas [1, 2, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 1, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1])])]), (.branch 5 [(8,1), (12,3)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.farkas [1, 1, 0, 0, 1]), (.farkas [1, 0, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 0, 0, 0, 1]), (.farkas [1, 2, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 0, 1])]), (.farkas [1, 0, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1])])])])])])
  | ⟨11, _⟩ => (.branch 4 [(32,12)] [(.branch 2 [(8,16), (11,48)] [(.branch 3 [(16,32), (17,34)] [(.farkas [1, 1, 1]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 1, 1, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])])]), (.branch 3 [(16,32), (17,34)] [(.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.branch 5 [(4,3), (8,17), (12,19)] [(.farkas [1, 0, 1, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])])])])])
  | ⟨12, _⟩ => (.branch 4 [(4,11)] [(.branch 2 [(8,16), (11,48)] [(.branch 3 [(1,34), (16,4), (17,38)] [(.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 1, 0, 0]), (.farkas [1, 2, 1, 3, 1]), (.farkas [1, 3, 2, 3, 1])]), (.farkas [1, 0, 1, 1]), (.farkas [1, 1, 2, 1])]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 0 [(2,8), (16,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,4), (17,38)] [(.farkas [1, 1, 1, 0, 0]), (.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 1, 1])]), (.farkas [1, 0, 1, 1]), (.branch 3 [(1,34), (16,4), (17,38)] [(.farkas [1, 1, 1, 1, 1]), (.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 2, 2])])]), (.farkas [1, 1, 1]), (.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,4), (17,38)] [(.farkas [1, 1, 1, 1, 1]), (.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 2, 2])]), (.farkas [1, 0, 1, 1]), (.branch 3 [(1,34), (16,4), (17,38)] [(.farkas [1, 1, 1, 2, 2]), (.farkas [1, 0, 0, 1, 1]), (.farkas [1, 1, 1, 3, 3])])])])])])
  | ⟨13, _⟩ => (.branch 5 [(8,17)] [(.branch 2 [(8,16), (11,48)] [(.branch 4 [(32,8), (36,11)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 0 [(16,4), (34,8), (50,12)] [(.farkas [1, 2, 1, 0, 1]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])])]), (.branch 4 [(32,8), (36,11)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])]), (.branch 3 [(1,34), (16,36), (17,38)] [(.branch 0 [(16,4), (34,8), (50,12)] [(.farkas [1, 0, 1, 1, 0]), (.farkas [1, 1, 0, 0, 1]), (.farkas [1, 1, 0, 0, 1])]), (.farkas [1, 1, 0, 1]), (.farkas [1, 1, 0, 1])])])])])
  | ⟨14, _⟩ => (.branch 5 [(4,11)] [(.branch 2 [(8,16), (11,48)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.branch 0 [(2,8), (48,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.farkas [1, 1, 1, 0, 0]), (.farkas [1, 2, 1, 3, 1]), (.farkas [1, 3, 2, 3, 1])]), (.farkas [1, 1, 1, 1]), (.farkas [1, 1, 2, 1])]), (.farkas [1, 1, 1]), (.farkas [1, 1, 1])]), (.branch 4 [(32,0), (36,11)] [(.branch 0 [(2,8), (48,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 2, 1, 1])]), (.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 1, 1, 1]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 2, 2, 2])])]), (.farkas [1, 0, 1, 1]), (.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 1, 1, 1]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 2, 2, 2])]), (.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 1, 2, 2]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 2, 3, 3])])])]), (.branch 0 [(2,8), (48,4), (50,12)] [(.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 0, 0]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 1, 1])]), (.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])])]), (.farkas [1, 0, 1, 1]), (.branch 1 [(8,1), (48,4), (56,5)] [(.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 1, 1]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 2, 2])]), (.farkas [1, 0, 0, 1, 1]), (.branch 3 [(1,34), (16,36), (17,38)] [(.farkas [1, 1, 1, 0, 2, 2]), (.farkas [1, 0, 0, 0, 1, 1]), (.farkas [1, 1, 1, 0, 3, 3])])])])])])])

private theorem farkasTreesDel1_infeas_valid (idx : Fin 15) (hne : idx ≠ ⟨2, by omega⟩) :
    checkTree 6 0 false (dzDel1Mask (dzArcList idx).1 (dzArcList idx).2) [] (farkasTreesDel1 idx) = true := by
  revert hne; fin_cases idx <;> decide

private theorem farkasTreeDel1_05_bound_valid :
    checkTree 6 51 true (dzDel1Mask 0 5) [] (farkasTreesDel1 ⟨2, by omega⟩) = true := by
  decide

/-- **Theorem 2.5(3a) (Exact 1-Arc Deletion Rigidity Across All 15 Arcs of `DzitsoevQ`):**
For every arc `(u, v)` of `DzitsoevQ`:
- if `(u, v) ≠ (0, 5)`, EVERY unbounded positive blowup of `DzitsoevQ \ {(u, v)}`
  contains a strong Seymour vertex (both empty-fiber and TT-fiber);
- if `(u, v) = (0, 5)`, EVERY no-strong empty-fiber or TT-fiber blowup satisfies
  $\sum n_i \ge 51$. -/
theorem theorem25_dzitsoev_del1_rigidity (u v : Fin 6) (harc : DzitsoevQ.adj u v)
    (n : Fin 6 → ℕ) (hn : ∀ i, 1 ≤ n i) :
    ((u ≠ 0 ∨ v ≠ 5) →
      (∃ x, (emptyBlowup (delOneArc DzitsoevQ u v) n).IsStrongSeymourVertex x) ∧
      (∃ x, (ttBlowup (delOneArc DzitsoevQ u v) n).IsStrongSeymourVertex x)) ∧
    ((u = 0 ∧ v = 5) →
      ((¬ ∃ x, (emptyBlowup (delOneArc DzitsoevQ u v) n).IsStrongSeymourVertex x) ∨
       (¬ ∃ x, (ttBlowup (delOneArc DzitsoevQ u v) n).IsStrongSeymourVertex x)) →
      51 ≤ ∑ i : Fin 6, n i) := by
  have hexIdx : ∃ idx : Fin 15, dzArcList idx = (u, v) := by
    revert harc; fin_cases u <;> fin_cases v <;> decide
  obtain ⟨idx, hidx⟩ := hexIdx
  constructor
  · intro hne05
    have hidxne : idx ≠ ⟨2, by omega⟩ := by
      intro hEq; subst hEq; have h05 : (0, 5) = (u, v) := hidx; rcases Prod.mk.inj h05 with ⟨h1, h2⟩; rcases hne05 with h | h; exact h h1.symm; exact h h2.symm
    have hchk := farkasTreesDel1_infeas_valid idx hidxne
    rw [hidx] at hchk
    exact checkTree_infeas_sound (dzDel1Mask_spec u v) hchk n hn
  · rintro ⟨rfl, rfl⟩ hNo
    exact checkTree_bound_sound (dzDel1Mask_spec 0 5) farkasTreeDel1_05_bound_valid n hn hNo

/-- Optimal 51-vertex blowup fiber sizes `(8, 7, 16, 3, 14, 3)` on `DzitsoevQ \ {(0, 5)}`. -/
def dzitsoevDel05Sizes (i : Fin 6) : ℕ :=
  if i.val = 0 then 8
  else if i.val = 1 then 7
  else if i.val = 2 then 16
  else if i.val = 3 then 3
  else if i.val = 4 then 14
  else 3

/-- **Theorem 2.5(3a) Sharpness Witness ($n = 51$):**
On `DzitsoevQ \ {(0, 5)}` with weights `(8, 7, 16, 3, 14, 3)`, total order is `51`,
empty-fiber blowup has `985` arcs, and BOTH empty-fiber and TT-fiber blowups have zero
strong Seymour vertices. -/
theorem dzitsoev_del05_51_witness :
    (∑ i : Fin 6, dzitsoevDel05Sizes i = 51) ∧
    (emptyBlowup (delOneArc DzitsoevQ 0 5) dzitsoevDel05Sizes).arcCount = 985 ∧
    (¬ ∃ v, (emptyBlowup (delOneArc DzitsoevQ 0 5) dzitsoevDel05Sizes).IsStrongSeymourVertex v) ∧
    (¬ ∃ v, (ttBlowup (delOneArc DzitsoevQ 0 5) dzitsoevDel05Sizes).IsStrongSeymourVertex v) := by
  have hn : ∀ i : Fin 6, 1 ≤ dzitsoevDel05Sizes i := by intro i; fin_cases i <;> decide
  have hAll : ∀ i : Fin 6, HasBlowupHallViolation (delOneArc DzitsoevQ 0 5) dzitsoevDel05Sizes i := by
    intro i; fin_cases i
    · exact ⟨{1}, by decide, by decide, by decide⟩
    · exact ⟨{4, 5}, by decide, by decide, by decide⟩
    · exact ⟨{0, 1, 3}, by decide, by decide, by decide⟩
    · exact ⟨{0}, by decide, by decide, by decide⟩
    · exact ⟨{2, 5}, by decide, by decide, by decide⟩
    · exact ⟨{2}, by decide, by decide, by decide⟩
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [emptyBlowup_arcCount]; decide
  · rw [emptyBlowup_exists_strong_iff (delOneArc DzitsoevQ 0 5) dzitsoevDel05Sizes hn]; push Not; exact hAll
  · rw [ttBlowup_exists_strong_iff (delOneArc DzitsoevQ 0 5) dzitsoevDel05Sizes hn]; push Not; exact hAll

end SeymourSNC
