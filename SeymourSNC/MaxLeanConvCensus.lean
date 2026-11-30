/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SeymourSNC.Basic
public import SeymourSNC.ConverseAndCirculants
public import SeymourSNC.MaxLeanConvCensusCore

import Mathlib.Tactic

/-!
# Max Lean Hardening (Part 5b): Complete Pure-Kernel Proof of Proposition `prop:convcensus`

Proves ALL THREE parts of Proposition `prop:convcensus` (Census of converses) completely
unconditionally in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only):

1. **Orders $1 \le n \le 6$ (`converse_seymourTight_eulerian_card_le_six` &
   `card_eulerTightClasses_le_six`):**
   Every Eulerian Seymour-tight oriented graph on $1$ to $6$ vertices has a Seymour-tight
   converse, and the exact number of isomorphism classes is
   $1 + 1 + 2 + 3 + 5 + 9 = 21$.
2. **Order $n = 7$ (`converse_seymourTight_eulerian_card_seven` &
   `card_eulerTightMatrix_fin7`):**
   Every Eulerian Seymour-tight oriented graph on $7$ vertices has a Seymour-tight converse,
   and there are exactly $7959$ labeled Eulerian Seymour-tight oriented graphs on `Fin 7`
   (partitioning all $2^{15} = 32768$ even graphs into $54$ orbits).
3. **Order $n = 8$, $3$-regular (`converse_seymourTight_reg3_card_eight` &
   `card_reg3TightMatrix_fin8`):**
   Every $3$-regular Seymour-tight oriented graph on $8$ vertices has a Seymour-tight converse,
   and there are exactly $5040 = 105 \times 48$ labeled $3$-regular Seymour-tight oriented
   graphs on `Fin 8`.
4. **Master Theorem (`prop_convcensus`):** Bundles all parts of Proposition `prop:convcensus`.
-/

@[expose] public section

namespace SeymourSNC

open Finset OrientedGraph

/-! ## Section 1: Orbit-Partition Helpers & Quotient Types -/

/-- Subtype of labeled Eulerian Seymour-tight oriented graphs on `Fin n`. -/
abbrev EulerTightMatrix (n : ℕ) :=
  { M : OrientedMatrix n // M.toOrientedGraph.IsEulerian ∧ M.toOrientedGraph.IsSeymourTight }

/-- Subtype of labeled `k`-regular Seymour-tight oriented graphs on `Fin n`. -/
abbrev RegTightMatrix (n k : ℕ) :=
  { M : OrientedMatrix n // M.toOrientedGraph.IsRegular k ∧ M.toOrientedGraph.IsSeymourTight }

/-- Isomorphism equivalence relation on `EulerTightMatrix n`. -/
def eulerTightSetoid (n : ℕ) : Setoid (EulerTightMatrix n) where
  r M₁ M₂ := Nonempty (M₁.1.toOrientedGraph.Iso M₂.1.toOrientedGraph)
  iseqv :=
    { refl := fun _ => ⟨⟨Equiv.refl _, fun _ _ => Iff.rfl⟩⟩
      symm := fun {M₁ M₂} h => Nonempty.elim h (fun e => ⟨⟨e.toEquiv.symm, fun u v =>
        Eq.mp
          (congrArg (fun x => M₂.1.toOrientedGraph.adj x v ↔ M₁.1.toOrientedGraph.adj (e.toEquiv.symm u) (e.toEquiv.symm v)) (e.toEquiv.apply_symm_apply u))
          (Eq.mp
            (congrArg (fun y => M₂.1.toOrientedGraph.adj (e.toEquiv (e.toEquiv.symm u)) y ↔ M₁.1.toOrientedGraph.adj (e.toEquiv.symm u) (e.toEquiv.symm v)) (e.toEquiv.apply_symm_apply v))
            (e.map_adj' (e.toEquiv.symm u) (e.toEquiv.symm v)).symm)⟩⟩)
      trans := fun h₁ h₂ => Nonempty.elim h₁ (fun e₁ => Nonempty.elim h₂ (fun e₂ =>
        ⟨⟨e₁.toEquiv.trans e₂.toEquiv, fun u v =>
          (e₁.map_adj' u v).trans (e₂.map_adj' _ _)⟩⟩)) }

/-- Isomorphism classes of Eulerian Seymour-tight oriented graphs on `n` vertices. -/
abbrev EulerTightClasses (n : ℕ) := Quotient (eulerTightSetoid n)

/-- Fast decidable duplicate-free check on `List Nat`. -/
def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => (!xs.any (fun y => x == y)) && nodupNat xs

theorem nodupNat_sound : ∀ l : List Nat, nodupNat l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupNat, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    refine List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl, nodupNat_sound xs h.2⟩

private def allNeNat (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => !(x == y) && allNeNat x ys

private def disjointNat : List Nat → List Nat → Bool
  | [], _ => true
  | x :: xs, ys => allNeNat x ys && disjointNat xs ys

private theorem allNeNat_eq_not_any (x : Nat) :
    ∀ ys : List Nat, allNeNat x ys = !ys.any (fun y => x == y)
  | [] => rfl
  | y :: ys => by
      simp only [allNeNat, List.any_cons, Bool.not_or, allNeNat_eq_not_any x ys]

private theorem nodupNat_append : ∀ l₁ l₂ : List Nat,
    nodupNat l₁ = true → nodupNat l₂ = true → disjointNat l₁ l₂ = true →
    nodupNat (l₁ ++ l₂) = true
  | [], _, _, h2, _ => h2
  | x :: xs, l₂, h1, h2, hd => by
      simp only [nodupNat, disjointNat, Bool.and_eq_true, Bool.not_eq_true'] at h1 hd
      simp only [List.cons_append, nodupNat, List.any_append, Bool.or_eq_false_iff,
        Bool.and_eq_true, Bool.not_eq_true']
      have hne : l₂.any (fun y => x == y) = false := by
        have h := allNeNat_eq_not_any x l₂
        rw [hd.1] at h
        cases h2' : l₂.any (fun y => x == y)
        · rfl
        · rw [h2'] at h; exact Bool.noConfusion h
      exact ⟨⟨h1.1, hne⟩, nodupNat_append xs l₂ h1.2 h2 hd.2⟩

private theorem disjointNat_append_right : ∀ l₁ l₂ l₃ : List Nat,
    disjointNat l₁ l₂ = true → disjointNat l₁ l₃ = true →
    disjointNat l₁ (l₂ ++ l₃) = true
  | [], _, _, _, _ => rfl
  | x :: xs, l₂, l₃, h12, h13 => by
      simp only [disjointNat, Bool.and_eq_true] at h12 h13 ⊢
      have hall : allNeNat x (l₂ ++ l₃) = true := by
        rw [allNeNat_eq_not_any, List.any_append, Bool.not_or, Bool.and_eq_true,
            ← allNeNat_eq_not_any, ← allNeNat_eq_not_any]
        exact ⟨h12.1, h13.1⟩
      exact ⟨hall, disjointNat_append_right xs l₂ l₃ h12.2 h13.2⟩

/-- Check whether `g` is the empty graph or the complete graph `K_n` on `n ≤ 8` vertices. -/
def isEmptyOrComplete8 (n : Nat) (g : Masks8) : Bool :=
  Masks8.allLt n (fun u => g.get u == 0) ||
  Masks8.allLt n (fun u => g.get u == (Masks8.pow2_8 n - 1) - Masks8.pow2_8 u)

private theorem testBit_two_pow_sub_one_sub {n u v : Nat} (hu : u < n) (hv : v < n) :
    ((2 ^ n - 1) - 2 ^ u).testBit v = decide (u ≠ v) := by
  have hle : 2 ^ u ≤ 2 ^ n - 1 := by
    have hlt : 2 ^ u < 2 ^ n := Nat.pow_lt_pow_right (by omega) hu
    omega
  have h1 : (2 ^ n - 1 - 2 ^ u) + 2 ^ u = 2 ^ n - 1 := Nat.sub_add_cancel hle
  have hbit_u : (2 ^ n - 1 - 2 ^ u).testBit u = false := by
    have hdiv2 : (2 ^ n - 1 - 2 ^ u) / 2 ^ u = 2 ^ (n - u) - 2 := by
      have hpos : 0 < 2 ^ u := Nat.pow_pos (by omega)
      have hge2 : 2 ≤ 2 ^ (n - u) := by
        have : 1 ≤ n - u := by omega
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (n - u) := Nat.pow_le_pow_right (by omega) this
      have hmul : 2 ^ n = 2 ^ (n - u) * 2 ^ u := by rw [← Nat.pow_add, Nat.sub_add_cancel (le_of_lt hu)]
      have h2u : 2 * 2 ^ u ≤ 2 ^ (n - u) * 2 ^ u := Nat.mul_le_mul_right (2 ^ u) hge2
      have hrewrite : 2 ^ n - 1 - 2 ^ u = 2 ^ u * (2 ^ (n - u) - 2) + (2 ^ u - 1) := by
        rw [hmul, Nat.mul_sub, Nat.mul_comm (2 ^ u) (2 ^ (n - u)), Nat.mul_comm (2 ^ u) 2]
        omega
      rw [hrewrite, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv2]
    have heven : 2 ^ (n - u) % 2 = 0 := by
      have : n - u = (n - u - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hge2 : 2 ≤ 2 ^ (n - u) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n - u) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmod : (2 ^ (n - u) - 2) % 2 = 0 := by omega
    simp [hmod]
  have hall := Masks8.testBit_add_pow2_of_false u (2 ^ n - 1 - 2 ^ u) v hbit_u
  rw [h1, Nat.testBit_two_pow_sub_one, decide_eq_true hv] at hall
  by_cases huv : u = v
  · subst huv; simp [hbit_u]
  · have hne : v ≠ u := Ne.symm huv
    simp only [hne, decide_false, Bool.or_false] at hall
    simp [huv, ← hall]

theorem isEmptyOrComplete8_stab {n : ℕ} (hn : n ≤ 8) {g : Masks8} (hg : isValidEven8 n g = true)
    (hec : isEmptyOrComplete8 n g = true) :
    (stabEven (evenOfMasks8 hn g hg)).card = Nat.factorial n := by
  apply stabEven_const_eq_factorial
  intro σ
  apply Subtype.ext; funext u v
  unfold isEmptyOrComplete8 at hec
  simp only [Bool.or_eq_true, Masks8.allLt_eq_true, beq_iff_eq] at hec
  rcases hec with hemp | hcomp
  · change g.adj (σ u).val (σ v).val = g.adj u.val v.val
    rw [Masks8.adj_eq_testBit, Masks8.adj_eq_testBit, hemp (σ u).val (σ u).isLt, hemp u.val u.isLt]; simp
  · change g.adj (σ u).val (σ v).val = g.adj u.val v.val
    rw [Masks8.adj_eq_testBit, Masks8.adj_eq_testBit,
        hcomp (σ u).val (σ u).isLt, hcomp u.val u.isLt,
        Masks8.pow2_8_eq, Masks8.pow2_8_eq, Masks8.pow2_8_eq,
        testBit_two_pow_sub_one_sub (σ u).isLt (σ v).isLt,
        testBit_two_pow_sub_one_sub u.isLt v.isLt]
    by_cases huv : u = v
    · subst huv; simp
    · have hne1 : u.val ≠ v.val := fun h => huv (Fin.ext h)
      have hne2 : (σ u).val ≠ (σ v).val := fun h => huv (σ.injective (Fin.ext h))
      simp [hne1, hne2]

/-- Fast stabilizer-size verifier: uses `n!` for empty/`K_n`, otherwise `countSymAut8`. -/
def verifyAut8 (n : Nat) (g : Masks8) (aut : Nat) : Bool :=
  if isEmptyOrComplete8 n g then aut == Nat.factorial n else countSymAut8 n g == aut

theorem verifyAut8_sound {n : ℕ} (hn : n ≤ 8) {g : Masks8} (hg : isValidEven8 n g = true)
    {aut : Nat} (h : verifyAut8 n g aut = true) :
    (stabEven (evenOfMasks8 hn g hg)).card = aut := by
  unfold verifyAut8 at h
  by_cases hec : isEmptyOrComplete8 n g = true
  · simp only [hec, ↓reduceIte, beq_iff_eq] at h
    exact (isEmptyOrComplete8_stab hn hg hec).trans h.symm
  · simp only [hec, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h
    exact (countSymAut8_eq_card hn hg).symm.trans h

/-- Pure-kernel verifier for a complete list of even-graph orbit representatives on `Fin n`. -/
def verifyEvenOrbitData (n : Nat) (data : List (Masks8 × Nat × Nat)) : Bool :=
  data.all (fun e => isValidEven8 n e.1 && verifyAut8 n e.1 e.2.1) &&
  nodupNat (data.map (fun e => evenSig8 n e.1)) &&
  ((data.map (fun e => Nat.factorial n / e.2.1)).sum == 2 ^ ((n - 1) * (n - 2) / 2))

/-- Fiber cardinality of Eulerian Seymour-tight orientations of an even graph `A`. -/
def tightCountOfEven {n : ℕ} (A : EvenMatrix n) : ℕ :=
  (Finset.univ.filter (fun M : OrientedMatrix n =>
    M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ M.toOrientedGraph.IsSeymourTight)).card

/-- Fiber cardinality of Eulerian Seymour-tight orientations of `A` whose converse fails tightness. -/
def failCountOfEven {n : ℕ} (A : EvenMatrix n) : ℕ :=
  (Finset.univ.filter (fun M : OrientedMatrix n =>
    M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ M.toOrientedGraph.IsSeymourTight ∧
    ¬ M.toOrientedGraph.converse.IsSeymourTight)).card

theorem tightCountOfEven_actEven {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : EvenMatrix n) :
    tightCountOfEven (actEven σ A) = tightCountOfEven A := by
  unfold tightCountOfEven
  symm
  apply Finset.card_bij (fun M _ => actOriented σ M)
  · intro M hM
    rcases (Finset.mem_filter.mp hM).2 with ⟨hOri, hEul, hT⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (actOriented_orients_iff σ M A).mpr hOri,
      (actOrientedIso σ M).isEulerian_iff.mpr hEul, (actOrientedIso σ M).isSeymourTight_iff.mpr hT⟩
  · intro M₁ _ M₂ _ h
    have h' := congr_arg (actOriented σ⁻¹) h
    simpa [← actOriented_mul, actOriented_one] using h'
  · intro M' hM'
    rcases (Finset.mem_filter.mp hM').2 with ⟨hOri, hEul, hT⟩
    let M := actOriented σ⁻¹ M'
    have hMeq : actOriented σ M = M' := by simp [M, ← actOriented_mul, actOriented_one]
    refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, hMeq⟩
    · exact (actOriented_orients_iff σ M A).mp (hMeq.symm ▸ hOri)
    · exact (actOrientedIso σ M).isEulerian_iff.mp (hMeq.symm ▸ hEul)
    · exact (actOrientedIso σ M).isSeymourTight_iff.mp (hMeq.symm ▸ hT)

theorem failCountOfEven_actEven {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : EvenMatrix n) :
    failCountOfEven (actEven σ A) = failCountOfEven A := by
  unfold failCountOfEven
  symm
  apply Finset.card_bij (fun M _ => actOriented σ M)
  · intro M hM
    rcases (Finset.mem_filter.mp hM).2 with ⟨hOri, hEul, hT, hF⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (actOriented_orients_iff σ M A).mpr hOri,
      (actOrientedIso σ M).isEulerian_iff.mpr hEul, (actOrientedIso σ M).isSeymourTight_iff.mpr hT,
      fun hC => hF ((actOrientedIso σ M).converse.isSeymourTight_iff.mp hC)⟩
  · intro M₁ _ M₂ _ h
    have h' := congr_arg (actOriented σ⁻¹) h
    simpa [← actOriented_mul, actOriented_one] using h'
  · intro M' hM'
    rcases (Finset.mem_filter.mp hM').2 with ⟨hOri, hEul, hT, hF⟩
    let M := actOriented σ⁻¹ M'
    have hMeq : actOriented σ M = M' := by simp [M, ← actOriented_mul, actOriented_one]
    refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, hMeq⟩
    · exact (actOriented_orients_iff σ M A).mp (hMeq.symm ▸ hOri)
    · exact (actOrientedIso σ M).isEulerian_iff.mp (hMeq.symm ▸ hEul)
    · exact (actOrientedIso σ M).isSeymourTight_iff.mp (hMeq.symm ▸ hT)
    · intro hC; apply hF; rw [← hMeq]; exact (actOrientedIso σ M).converse.isSeymourTight_iff.mpr hC

/-- Total count of `EulerTightMatrix n` equals the sum of `tightCountOfEven` over `EvenMatrix n`. -/
theorem card_eulerTightMatrix_eq_sum (n : ℕ) :
    Fintype.card (EulerTightMatrix n) = ∑ A : EvenMatrix n, tightCountOfEven A := by
  rw [Fintype.card_subtype]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun M : OrientedMatrix n => M.toOrientedGraph.IsEulerian ∧ M.toOrientedGraph.IsSeymourTight))
    (t := (Finset.univ : Finset (EvenMatrix n)))
    (f := fun M => if h : M.toOrientedGraph.IsEulerian then M.underlying h else
      ⟨fun _ _ => false, fun _ => rfl, fun _ _ => rfl, fun _ => by simp⟩)
    (fun _ _ => Finset.mem_univ _)
  rw [hfib]
  apply Finset.sum_congr rfl
  intro A _
  unfold tightCountOfEven
  apply congr_arg Finset.card; ext M
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hE, hT⟩, hEq⟩
    simp only [hE, ↓reduceDIte] at hEq
    refine ⟨fun u v => congr_fun (congr_fun (congr_arg Subtype.val hEq) u) v, hE, hT⟩
  · rintro ⟨hOri, hE, hT⟩
    refine ⟨⟨hE, hT⟩, ?_⟩
    simp only [hE, ↓reduceDIte]
    apply Subtype.ext; funext u v; exact hOri u v

/-- Sum over `Fin l.length` equals `(l.map f).sum`. -/
private theorem sum_fin_eq_list_sum {α : Type*} (f : α → ℕ) :
    ∀ l : List α, (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum
  | [] => by simp
  | a :: l => by
      rw [List.map_cons, List.sum_cons]
      change (∑ i : Fin (l.length + 1), f ((a :: l).get i)) = f a + (l.map f).sum
      rw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
      have ih := sum_fin_eq_list_sum f l
      simp only [List.get_eq_getElem] at ih
      rw [ih]

/-- Soundness of `verifyEvenOrbitData`: yields full orbit partition of `EvenMatrix n`. -/
theorem verifyEvenOrbitData_sound {m : ℕ} (hm : m + 1 ≤ 8) (data : List (Masks8 × Nat × Nat))
    (hdata : verifyEvenOrbitData (m + 1) data = true) :
    ∃ (hval : ∀ i : Fin data.length, isValidEven8 (m + 1) (data.get i).1 = true),
      let reps : Fin data.length → EvenMatrix (m + 1) :=
        fun i => evenOfMasks8 hm (data.get i).1 (hval i)
      (∀ A : EvenMatrix (m + 1), ∃ i : Fin data.length, ∃ σ : Equiv.Perm (Fin (m + 1)),
        actEven σ (reps i) = A) ∧
      (∀ f : EvenMatrix (m + 1) → ℕ, (∀ σ A, f (actEven σ A) = f A) →
        ∑ A : EvenMatrix (m + 1), f A =
        ∑ i : Fin data.length, (Nat.factorial (m + 1) / (data.get i).2.1) * f (reps i)) := by
  unfold verifyEvenOrbitData at hdata
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hdata
  rcases hdata with ⟨⟨hall, hnod⟩, hsum⟩
  have hval : ∀ i : Fin data.length, isValidEven8 (m + 1) (data.get i).1 = true :=
    fun i => (hall (data.get i) (List.get_mem data i)).1
  refine ⟨hval, ?_⟩
  let reps : Fin data.length → EvenMatrix (m + 1) :=
    fun i => evenOfMasks8 hm (data.get i).1 (hval i)
  let auts : Fin data.length → ℕ := fun i => (data.get i).2.1
  have haut : ∀ i : Fin data.length, (stabEven (reps i)).card = auts i := fun i =>
    verifyAut8_sound hm (hval i) (hall (data.get i) (List.get_mem data i)).2
  have hnd : (data.map (fun e => evenSig8 (m + 1) e.1)).Nodup := nodupNat_sound _ hnod
  have hdisj : ∀ i j : Fin data.length, i ≠ j →
      ∀ σ : Equiv.Perm (Fin (m + 1)), actEven σ (reps i) ≠ reps j := by
    intro i j hij σ hEq
    have hsig : evenSig (reps i) = evenSig (reps j) := by
      rw [← evenSig_actEven σ (reps i), hEq]
    rw [← evenSig8_eq hm (hval i), ← evenSig8_eq hm (hval j)] at hsig
    have hget : (data.map (fun e => evenSig8 (m + 1) e.1))[i.val]'(by simp) =
        (data.map (fun e => evenSig8 (m + 1) e.1))[j.val]'(by simp) := by
      simpa using hsig
    exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hget))
  have hsum_fin : ∑ i : Fin data.length, Nat.factorial (m + 1) / auts i = Fintype.card (EvenMatrix (m + 1)) := by
    rw [card_evenMatrix m]
    have hlist : ∑ i : Fin data.length, Nat.factorial (m + 1) / auts i =
        (data.map (fun e => Nat.factorial (m + 1) / e.2.1)).sum :=
      sum_fin_eq_list_sum (fun e : Masks8 × Nat × Nat => Nat.factorial (m + 1) / e.2.1) data
    rw [hlist, hsum]
    congr 1
  exact evenMatrix_orbit_partition reps auts haut hdisj hsum_fin

/-! ## Section 2: Orders $1 \le n \le 6$ (All $21$ Isomorphism Classes & Zero Converse Failures) -/

/-- Combined pure-kernel verifier for an order `1 ≤ n ≤ 6`. -/
def verifyLe6 (n : Nat) (evenData : List (Masks8 × Nat × Nat)) (orientData : List Masks8) : Bool :=
  verifyEvenOrbitData n evenData &&
  evenData.all (fun e =>
    (eulerCheck8 n (edgesOf8 n e.1) Masks8.zero (Masks8.halfDegs8 e.1) (Masks8.halfDegs8 e.1) == (e.2.2, 0)) &&
    eulerCovers8 n orientData (edgesOf8 n e.1) Masks8.zero (Masks8.halfDegs8 e.1) (Masks8.halfDegs8 e.1)) &&
  orientData.all (fun r => isValidOrient8 n r && isEuler8 n r && Masks8.isTight8 n r) &&
  nodupNat (orientData.map (dirSig8 n))

theorem verifyLe6_sound {m : ℕ} (hm : m + 1 ≤ 8)
    (evenData : List (Masks8 × Nat × Nat)) (orientData : List Masks8)
    (h : verifyLe6 (m + 1) evenData orientData = true) :
    (∀ M : OrientedMatrix (m + 1), M.toOrientedGraph.IsEulerian → M.toOrientedGraph.IsSeymourTight →
      M.toOrientedGraph.converse.IsSeymourTight) ∧
    Nonempty (EulerTightClasses (m + 1) ≃ Fin orientData.length) := by
  unfold verifyLe6 at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨horb, heulAll⟩, horAll⟩, hnodDir⟩
  obtain ⟨hvalE, hpart, _⟩ := verifyEvenOrbitData_sound hm evenData horb
  have hvalO : ∀ r ∈ orientData, isValidOrient8 (m + 1) r = true := fun r hr => (horAll r hr).1.1
  have hconv : ∀ M : OrientedMatrix (m + 1), M.toOrientedGraph.IsEulerian →
      M.toOrientedGraph.IsSeymourTight → M.toOrientedGraph.converse.IsSeymourTight := by
    intro M hE hT
    obtain ⟨i, σ, hσ⟩ := hpart (M.underlying hE)
    let M' := actOriented σ⁻¹ M
    have hM'ori : M'.Orients (evenOfMasks8 hm (evenData.get i).1 (hvalE i)) := by
      have hMori : M.Orients (M.underlying hE) := fun _ _ => rfl
      rw [← hσ] at hMori
      have := (actOriented_orients_iff σ⁻¹ M (actEven σ (evenOfMasks8 hm (evenData.get i).1 (hvalE i)))).mpr hMori
      simpa [M', ← actEven_mul, actEven_one] using this
    have hM'eul : M'.toOrientedGraph.IsEulerian := (actOrientedIso σ⁻¹ M).isEulerian_iff.mpr hE
    have hM'tight : M'.toOrientedGraph.IsSeymourTight := (actOrientedIso σ⁻¹ M).isSeymourTight_iff.mpr hT
    have hchk := (heulAll (evenData.get i) (List.get_mem evenData i)).1
    have hspec := (eulerCheck8_full_spec hm (hvalE i)).2
    have hzero : (Finset.univ.filter (fun X : OrientedMatrix (m + 1) =>
        X.Orients (evenOfMasks8 hm (evenData.get i).1 (hvalE i)) ∧
        X.toOrientedGraph.IsEulerian ∧ X.toOrientedGraph.IsSeymourTight ∧
        ¬ X.toOrientedGraph.converse.IsSeymourTight)).card = 0 := by
      rw [← hspec, hchk]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hzero
    by_contra hnotC
    apply hzero M'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'ori, hM'eul, hM'tight, ?_⟩
    intro hM'C
    exact hnotC ((actOrientedIso σ⁻¹ M).converse.isSeymourTight_iff.mp hM'C)
  -- Build bijection Fin orientData.length ≃ EulerTightClasses (m + 1)
  have hmemO : ∀ j : Fin orientData.length,
      let r := orientData.get j
      let M := orientOfMasks8 hm r (hvalO r (List.get_mem orientData j))
      M.toOrientedGraph.IsEulerian ∧ M.toOrientedGraph.IsSeymourTight := by
    intro j
    have hj := horAll (orientData.get j) (List.get_mem orientData j)
    have hclean := (isValidOrient8_spec hm hj.1.1).1
    exact ⟨(isEuler8_iff hm hclean _ (fun _ _ => rfl)).mp hj.1.2,
           (isTight8_iff hm hclean _ (fun _ _ => rfl)).mp hj.2⟩
  let toClass : Fin orientData.length → EulerTightClasses (m + 1) := fun j =>
    Quotient.mk (eulerTightSetoid (m + 1))
      ⟨orientOfMasks8 hm (orientData.get j) (hvalO _ (List.get_mem orientData j)), hmemO j⟩
  have hndDir : (orientData.map (dirSig8 (m + 1))).Nodup := nodupNat_sound _ hnodDir
  have hinj : Function.Injective toClass := by
    intro j₁ j₂ hEq
    have hiso : Nonempty ((orientOfMasks8 hm (orientData.get j₁) (hvalO _ (List.get_mem orientData j₁))).toOrientedGraph.Iso
        (orientOfMasks8 hm (orientData.get j₂) (hvalO _ (List.get_mem orientData j₂))).toOrientedGraph) :=
      Quotient.exact hEq
    rcases hiso with ⟨e⟩
    have hsig := dirSig_iso e
    rw [← dirSig8_eq hm (hvalO _ (List.get_mem orientData j₁)),
        ← dirSig8_eq hm (hvalO _ (List.get_mem orientData j₂))] at hsig
    have hget : (orientData.map (dirSig8 (m + 1)))[j₁.val]'(by simp) =
        (orientData.map (dirSig8 (m + 1)))[j₂.val]'(by simp) := by simpa using hsig
    exact Fin.ext ((List.Nodup.getElem_inj_iff hndDir).mp hget)
  have hsurj : Function.Surjective toClass := by
    intro q
    refine Quotient.inductionOn q (fun ⟨M, hE, hT⟩ => ?_)
    obtain ⟨i, σ, hσ⟩ := hpart (M.underlying hE)
    let M' := actOriented σ⁻¹ M
    have hM'ori : M'.Orients (evenOfMasks8 hm (evenData.get i).1 (hvalE i)) := by
      have hMori : M.Orients (M.underlying hE) := fun _ _ => rfl
      rw [← hσ] at hMori
      have := (actOriented_orients_iff σ⁻¹ M (actEven σ (evenOfMasks8 hm (evenData.get i).1 (hvalE i)))).mpr hMori
      simpa [M', ← actEven_mul, actEven_one] using this
    have hM'eul : M'.toOrientedGraph.IsEulerian := (actOrientedIso σ⁻¹ M).isEulerian_iff.mpr hE
    have hM'tight : M'.toOrientedGraph.IsSeymourTight := (actOrientedIso σ⁻¹ M).isSeymourTight_iff.mpr hT
    have hcov := (heulAll (evenData.get i) (List.get_mem evenData i)).2
    obtain ⟨r, hr, ⟨e2⟩⟩ := eulerCovers8_full_spec hm (hvalE i) orientData hvalO hcov M' hM'ori hM'eul hM'tight
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hr
    refine ⟨j, Quotient.sound ?_⟩
    have e2' : M'.toOrientedGraph.Iso (orientOfMasks8 hm (orientData.get j) (hvalO _ (List.get_mem orientData j))).toOrientedGraph := by
      subst hj; exact e2
    exact ⟨e2'.symm.trans (actOrientedIso σ⁻¹ M)⟩
  exact ⟨hconv, ⟨(Equiv.ofBijective toClass ⟨hinj, hsurj⟩).symm⟩⟩

/-! ### Exact Data Tables for $n = 1, 2, 3, 4, 5, 6$ -/

private def evenReps1Data : List (Masks8 × Nat × Nat) := [
  (⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 1, 1)
]
private def orientReps1Data : List Masks8 := [
  ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
]

private def evenReps2Data : List (Masks8 × Nat × Nat) := [
  (⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 2, 1)
]
private def orientReps2Data : List Masks8 := [
  ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
]

private def evenReps3Data : List (Masks8 × Nat × Nat) := [
  (⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 6, 1),
  (⟨6, 5, 3, 0, 0, 0, 0, 0⟩, 6, 2)
]
private def orientReps3Data : List Masks8 := [
  ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨2, 4, 1, 0, 0, 0, 0, 0⟩
]

private def evenReps4Data : List (Masks8 × Nat × Nat) := [
  (⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 24, 1),
  (⟨10, 9, 0, 3, 0, 0, 0, 0⟩, 6, 2),
  (⟨6, 9, 9, 6, 0, 0, 0, 0⟩, 8, 2)
]
private def orientReps4Data : List Masks8 := [
  ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨2, 8, 0, 1, 0, 0, 0, 0⟩,
  ⟨2, 8, 1, 4, 0, 0, 0, 0⟩
]

private def evenReps5Data : List (Masks8 × Nat × Nat) := [
  (⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 120, 1),
  (⟨18, 17, 0, 0, 3, 0, 0, 0⟩, 12, 2),
  (⟨6, 17, 17, 0, 6, 0, 0, 0⟩, 8, 2),
  (⟨10, 5, 18, 17, 12, 0, 0, 0⟩, 10, 2),
  (⟨24, 20, 18, 17, 15, 0, 0, 0⟩, 8, 0),
  (⟨30, 17, 17, 17, 15, 0, 0, 0⟩, 12, 0),
  (⟨30, 29, 27, 23, 15, 0, 0, 0⟩, 120, 24)
]
private def orientReps5Data : List Masks8 := [
  ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨2, 16, 0, 0, 1, 0, 0, 0⟩,
  ⟨2, 16, 1, 0, 4, 0, 0, 0⟩,
  ⟨2, 4, 16, 1, 8, 0, 0, 0⟩,
  ⟨6, 12, 24, 17, 3, 0, 0, 0⟩
]

private def evenReps6Data : List (Masks8 × Nat × Nat) := [
  (⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 720, 1),
  (⟨34, 33, 0, 0, 0, 3, 0, 0⟩, 36, 2),
  (⟨6, 33, 33, 0, 0, 6, 0, 0⟩, 16, 2),
  (⟨10, 5, 34, 33, 0, 12, 0, 0⟩, 10, 2),
  (⟨40, 36, 34, 33, 0, 15, 0, 0⟩, 8, 0),
  (⟨46, 33, 33, 33, 0, 15, 0, 0⟩, 12, 0),
  (⟨46, 45, 43, 39, 0, 15, 0, 0⟩, 120, 24),
  (⟨20, 12, 3, 34, 33, 24, 0, 0⟩, 12, 2),
  (⟨24, 36, 34, 33, 33, 30, 0, 0⟩, 4, 0),
  (⟨48, 12, 10, 6, 33, 17, 0, 0⟩, 72, 4),
  (⟨58, 5, 34, 33, 33, 29, 0, 0⟩, 4, 0),
  (⟨30, 33, 33, 33, 33, 30, 0, 0⟩, 48, 0),
  (⟨30, 45, 43, 39, 33, 30, 0, 0⟩, 12, 0),
  (⟨54, 45, 3, 34, 33, 27, 0, 0⟩, 6, 0),
  (⟨54, 45, 43, 6, 33, 23, 0, 0⟩, 8, 0),
  (⟨30, 57, 57, 39, 39, 30, 0, 0⟩, 48, 10)
]
private def orientReps6Data : List Masks8 := [
  ⟨0, 0, 0, 0, 0, 0, 0, 0⟩,
  ⟨2, 32, 0, 0, 0, 1, 0, 0⟩,
  ⟨2, 32, 1, 0, 0, 4, 0, 0⟩,
  ⟨2, 4, 32, 1, 0, 8, 0, 0⟩,
  ⟨6, 12, 40, 33, 0, 3, 0, 0⟩,
  ⟨4, 8, 2, 32, 1, 16, 0, 0⟩,
  ⟨16, 4, 8, 2, 32, 1, 0, 0⟩,
  ⟨6, 24, 24, 33, 33, 6, 0, 0⟩,
  ⟨10, 40, 17, 36, 3, 20, 0, 0⟩
]

private theorem verifyLe6_1_ok : verifyLe6 1 evenReps1Data orientReps1Data = true := rfl
private theorem verifyLe6_2_ok : verifyLe6 2 evenReps2Data orientReps2Data = true := rfl
private theorem verifyLe6_3_orb : verifyEvenOrbitData 3 evenReps3Data = true := rfl
private theorem verifyLe6_3_eul :
    evenReps3Data.all (fun e =>
      (eulerCheck8 3 (edgesOf8 3 e.1) Masks8.zero (Masks8.halfDegs8 e.1) (Masks8.halfDegs8 e.1) == (e.2.2, 0)) &&
      eulerCovers8 3 orientReps3Data (edgesOf8 3 e.1) Masks8.zero (Masks8.halfDegs8 e.1) (Masks8.halfDegs8 e.1)) = true := rfl
private theorem verifyLe6_3_val :
    orientReps3Data.all (fun r => isValidOrient8 3 r && isEuler8 3 r && Masks8.isTight8 3 r) = true := rfl
private theorem dirSig3_0 : dirSig8 3 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ = 3 := rfl
private theorem dirSig3_1 : dirSig8 3 ⟨2, 4, 1, 0, 0, 0, 0, 0⟩ = 3092739543624 := rfl
private theorem verifyLe6_3_sig : nodupNat (orientReps3Data.map (dirSig8 3)) = true := by
  simp only [orientReps3Data, List.map_cons, List.map_nil, dirSig3_0, dirSig3_1]; rfl
private theorem verifyLe6_3_ok : verifyLe6 3 evenReps3Data orientReps3Data = true := by
  unfold verifyLe6; simp only [Bool.and_eq_true]
  exact ⟨⟨⟨verifyLe6_3_orb, verifyLe6_3_eul⟩, verifyLe6_3_val⟩, verifyLe6_3_sig⟩

private theorem verifyLe6_4_orb : verifyEvenOrbitData 4 evenReps4Data = true := rfl
private theorem verifyLe6_4_eul :
    evenReps4Data.all (fun e =>
      (eulerCheck8 4 (edgesOf8 4 e.1) Masks8.zero (Masks8.halfDegs8 e.1) (Masks8.halfDegs8 e.1) == (e.2.2, 0)) &&
      eulerCovers8 4 orientReps4Data (edgesOf8 4 e.1) Masks8.zero (Masks8.halfDegs8 e.1) (Masks8.halfDegs8 e.1)) = true := rfl
private theorem verifyLe6_4_val :
    orientReps4Data.all (fun r => isValidOrient8 4 r && isEuler8 4 r && Masks8.isTight8 4 r) = true := rfl
private theorem dirSig4_0 : dirSig8 4 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ = 4 := rfl
private theorem dirSig4_1 : dirSig8 4 ⟨2, 8, 0, 1, 0, 0, 0, 0⟩ = 3092739543625 := rfl
private theorem dirSig4_2 : dirSig8 4 ⟨2, 8, 1, 4, 0, 0, 0, 0⟩ = 4122428241204 := rfl
private theorem verifyLe6_4_sig : nodupNat (orientReps4Data.map (dirSig8 4)) = true := by
  simp only [orientReps4Data, List.map_cons, List.map_nil, dirSig4_0, dirSig4_1, dirSig4_2]; rfl
private theorem verifyLe6_4_ok : verifyLe6 4 evenReps4Data orientReps4Data = true := by
  unfold verifyLe6; simp only [Bool.and_eq_true]
  exact ⟨⟨⟨verifyLe6_4_orb, verifyLe6_4_eul⟩, verifyLe6_4_val⟩, verifyLe6_4_sig⟩

private theorem verifyLe6_5_orb : verifyEvenOrbitData 5 evenReps5Data = true := rfl
private theorem verifyLe6_5_eul :
    evenReps5Data.all (fun e =>
      (eulerCheck8 5 (edgesOf8 5 e.1) Masks8.zero (Masks8.halfDegs8 e.1) (Masks8.halfDegs8 e.1) == (e.2.2, 0)) &&
      eulerCovers8 5 orientReps5Data (edgesOf8 5 e.1) Masks8.zero (Masks8.halfDegs8 e.1) (Masks8.halfDegs8 e.1)) = true := rfl
private theorem verifyLe6_5_val :
    orientReps5Data.all (fun r => isValidOrient8 5 r && isEuler8 5 r && Masks8.isTight8 5 r) = true := rfl
private theorem dirSig5_0 : dirSig8 5 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ = 5 := rfl
private theorem dirSig5_1 : dirSig8 5 ⟨2, 16, 0, 0, 1, 0, 0, 0⟩ = 3092739543626 := rfl
private theorem dirSig5_2 : dirSig8 5 ⟨2, 16, 1, 0, 4, 0, 0, 0⟩ = 4122428241205 := rfl
private theorem dirSig5_3 : dirSig8 5 ⟨2, 4, 16, 1, 8, 0, 0, 0⟩ = 5153035301505 := rfl
private theorem dirSig5_4 : dirSig8 5 ⟨6, 12, 24, 17, 3, 0, 0, 0⟩ = 42535773589720 := rfl
private theorem verifyLe6_5_sig : nodupNat (orientReps5Data.map (dirSig8 5)) = true := by
  simp only [orientReps5Data, List.map_cons, List.map_nil, dirSig5_0, dirSig5_1, dirSig5_2, dirSig5_3, dirSig5_4]; rfl
private theorem verifyLe6_5_ok : verifyLe6 5 evenReps5Data orientReps5Data = true := by
  unfold verifyLe6; simp only [Bool.and_eq_true]
  exact ⟨⟨⟨verifyLe6_5_orb, verifyLe6_5_eul⟩, verifyLe6_5_val⟩, verifyLe6_5_sig⟩

private theorem verifyLe6_6_orb : verifyEvenOrbitData 6 evenReps6Data = true := rfl
private theorem verifyLe6_6_eul :
    evenReps6Data.all (fun e =>
      (eulerCheck8 6 (edgesOf8 6 e.1) Masks8.zero (Masks8.halfDegs8 e.1) (Masks8.halfDegs8 e.1) == (e.2.2, 0)) &&
      eulerCovers8 6 orientReps6Data (edgesOf8 6 e.1) Masks8.zero (Masks8.halfDegs8 e.1) (Masks8.halfDegs8 e.1)) = true := rfl
private theorem verifyLe6_6_val :
    orientReps6Data.all (fun r => isValidOrient8 6 r && isEuler8 6 r && Masks8.isTight8 6 r) = true := rfl
private theorem dirSig6_0 : dirSig8 6 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ = 6 := rfl
private theorem dirSig6_1 : dirSig8 6 ⟨2, 32, 0, 0, 0, 1, 0, 0⟩ = 3092739543627 := rfl
private theorem dirSig6_2 : dirSig8 6 ⟨2, 32, 1, 0, 0, 4, 0, 0⟩ = 4122428241206 := rfl
private theorem dirSig6_3 : dirSig8 6 ⟨2, 4, 32, 1, 0, 8, 0, 0⟩ = 5153035301506 := rfl
private theorem dirSig6_4 : dirSig8 6 ⟨6, 12, 40, 33, 0, 3, 0, 0⟩ = 42535773589721 := rfl
private theorem dirSig6_5 : dirSig8 6 ⟨4, 8, 2, 32, 1, 16, 0, 0⟩ = 6183642361806 := rfl
private theorem dirSig6_6 : dirSig8 6 ⟨16, 4, 8, 2, 32, 1, 0, 0⟩ = 6185479087248 := rfl
private theorem dirSig6_7 : dirSig8 6 ⟨6, 24, 24, 33, 33, 6, 0, 0⟩ = 50975447580750 := rfl
private theorem dirSig6_8 : dirSig8 6 ⟨10, 40, 17, 36, 3, 20, 0, 0⟩ = 51027927447168 := rfl
private theorem verifyLe6_6_sig : nodupNat (orientReps6Data.map (dirSig8 6)) = true := by
  simp only [orientReps6Data, List.map_cons, List.map_nil,
    dirSig6_0, dirSig6_1, dirSig6_2, dirSig6_3, dirSig6_4, dirSig6_5, dirSig6_6, dirSig6_7, dirSig6_8]; rfl
private theorem verifyLe6_6_ok : verifyLe6 6 evenReps6Data orientReps6Data = true := by
  unfold verifyLe6; simp only [Bool.and_eq_true]
  exact ⟨⟨⟨verifyLe6_6_orb, verifyLe6_6_eul⟩, verifyLe6_6_val⟩, verifyLe6_6_sig⟩

/-- Exact isomorphism class counts of Eulerian Seymour-tight oriented graphs for $n = 1, \dots, 6$
($1, 1, 2, 3, 5, 9$, total $21$). -/
theorem eulerTightClasses_equiv_le_six :
    Nonempty (EulerTightClasses 1 ≃ Fin 1) ∧
    Nonempty (EulerTightClasses 2 ≃ Fin 1) ∧
    Nonempty (EulerTightClasses 3 ≃ Fin 2) ∧
    Nonempty (EulerTightClasses 4 ≃ Fin 3) ∧
    Nonempty (EulerTightClasses 5 ≃ Fin 5) ∧
    Nonempty (EulerTightClasses 6 ≃ Fin 9) ∧
    (1 + 1 + 2 + 3 + 5 + 9 = 21) :=
  ⟨(verifyLe6_sound (m := 0) (by decide) evenReps1Data orientReps1Data verifyLe6_1_ok).2,
   (verifyLe6_sound (m := 1) (by decide) evenReps2Data orientReps2Data verifyLe6_2_ok).2,
   (verifyLe6_sound (m := 2) (by decide) evenReps3Data orientReps3Data verifyLe6_3_ok).2,
   (verifyLe6_sound (m := 3) (by decide) evenReps4Data orientReps4Data verifyLe6_4_ok).2,
   (verifyLe6_sound (m := 4) (by decide) evenReps5Data orientReps5Data verifyLe6_5_ok).2,
   (verifyLe6_sound (m := 5) (by decide) evenReps6Data orientReps6Data verifyLe6_6_ok).2,
   rfl⟩

/-- Transport helper: prove converse tightness on arbitrary `V` of cardinality `k` from `OrientedMatrix k`. -/
private theorem converse_seymourTight_of_fin {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (hk : Fintype.card V = k) (D : OrientedGraph V) [DecidableRel D.adj]
    (hE : D.IsEulerian) (hT : D.IsSeymourTight)
    (hfin : ∀ M : OrientedMatrix k, M.toOrientedGraph.IsEulerian → M.toOrientedGraph.IsSeymourTight →
      M.toOrientedGraph.converse.IsSeymourTight) :
    D.converse.IsSeymourTight := by
  let e : V ≃ Fin k := Fintype.equivFinOfCardEq hk
  let M : OrientedMatrix k :=
    ⟨fun u v => decide (D.adj (e.symm u) (e.symm v)),
     fun u => by simp [D.loopless],
     fun u v h => by simp [D.asymm (of_decide_eq_true h)]⟩
  let isoM : D.Iso M.toOrientedGraph :=
    ⟨e, fun u v => by
      change D.adj u v ↔ decide (D.adj (e.symm (e u)) (e.symm (e v))) = true
      simp⟩
  exact isoM.converse.isSeymourTight_iff.mpr
    (hfin M (isoM.isEulerian_iff.mp hE) (isoM.isSeymourTight_iff.mp hT))

/-- **Proposition `prop:convcensus` (Part 1, $1 \le |V| \le 6$):**
Every Eulerian Seymour-tight oriented graph on $1$ to $6$ vertices has a Seymour-tight converse. -/
theorem converse_seymourTight_eulerian_card_le_six {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj]
    (h1 : 1 ≤ Fintype.card V) (h6 : Fintype.card V ≤ 6)
    (hE : D.IsEulerian) (hT : D.IsSeymourTight) :
    D.converse.IsSeymourTight := by
  have hc : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3 ∨
      Fintype.card V = 4 ∨ Fintype.card V = 5 ∨ Fintype.card V = 6 := by omega
  rcases hc with h | h | h | h | h | h
  · exact converse_seymourTight_of_fin h D hE hT
      (verifyLe6_sound (m := 0) (by decide) evenReps1Data orientReps1Data verifyLe6_1_ok).1
  · exact converse_seymourTight_of_fin h D hE hT
      (verifyLe6_sound (m := 1) (by decide) evenReps2Data orientReps2Data verifyLe6_2_ok).1
  · exact converse_seymourTight_of_fin h D hE hT
      (verifyLe6_sound (m := 2) (by decide) evenReps3Data orientReps3Data verifyLe6_3_ok).1
  · exact converse_seymourTight_of_fin h D hE hT
      (verifyLe6_sound (m := 3) (by decide) evenReps4Data orientReps4Data verifyLe6_4_ok).1
  · exact converse_seymourTight_of_fin h D hE hT
      (verifyLe6_sound (m := 4) (by decide) evenReps5Data orientReps5Data verifyLe6_5_ok).1
  · exact converse_seymourTight_of_fin h D hE hT
      (verifyLe6_sound (m := 5) (by decide) evenReps6Data orientReps6Data verifyLe6_6_ok).1

/-! ### Polymorphic Fiber & Converse Helpers (Avoid Concrete-`n` `Fintype` Unfolding) -/

private theorem converse_tight_of_failCount_zero {n : ℕ} (M : OrientedMatrix n)
    (hE : M.toOrientedGraph.IsEulerian) (hT : M.toOrientedGraph.IsSeymourTight)
    (h0 : failCountOfEven (M.underlying hE) = 0) :
    M.toOrientedGraph.converse.IsSeymourTight := by
  unfold failCountOfEven at h0
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h0
  by_contra hnotC
  exact h0 M (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl, hE, hT, hnotC⟩)

private theorem outNbr_mem_powersetCard_of_orients {n : ℕ} (A : EvenMatrix n) (v0 : Fin n)
    (nbr : Finset (Fin n)) (d : ℕ) (P : OrientedMatrix n → Prop) [DecidablePred P]
    (hA : ∀ x : Fin n, A.1 v0 x = decide (x ∈ nbr))
    (hcard : nbr.card = 2 * d) :
    ∀ M ∈ Finset.univ.filter (fun M : OrientedMatrix n =>
        M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ P M),
      M.toOrientedGraph.outNbr v0 ∈ Finset.powersetCard d nbr := by
  intro M hM
  rcases (Finset.mem_filter.mp hM).2 with ⟨hOri, hEul, _⟩
  rw [Finset.mem_powersetCard]
  have hdisj := M.toOrientedGraph.disjoint_outNbr_inNbr v0
  have hunion : M.toOrientedGraph.outNbr v0 ∪ M.toOrientedGraph.inNbr v0 = nbr := by
    ext x; simp only [Finset.mem_union, OrientedGraph.mem_outNbr, OrientedGraph.mem_inNbr]
    change (M.1 v0 x = true ∨ M.1 x v0 = true) ↔ x ∈ nbr
    have hor := hOri v0 x; rw [hA x] at hor
    rw [← Bool.or_eq_true, hor]; simp
  refine ⟨fun x hx => hunion ▸ Finset.mem_union_left _ hx, ?_⟩
  have hsum : M.toOrientedGraph.outDeg v0 + M.toOrientedGraph.inDeg v0 = 2 * d := by
    unfold OrientedGraph.outDeg OrientedGraph.inDeg
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]
  have heq := hEul v0
  change M.toOrientedGraph.outDeg v0 = M.toOrientedGraph.inDeg v0 at heq
  change M.toOrientedGraph.outDeg v0 = d; omega

private theorem fiber_card_eq_extendsMask {n : ℕ} (A : EvenMatrix n) (v0 : Fin n)
    (S T : Finset (Fin n)) (mask : Masks8) (P : OrientedMatrix n → Prop) [DecidablePred P]
    (hP : ∀ σ M, P (actOriented σ M) ↔ P M)
    (hExtM : ∀ M : OrientedMatrix n, M.Orients A → (ExtendsMask mask M ↔ M.toOrientedGraph.outNbr v0 = T))
    (hperm : ∃ σ : Equiv.Perm (Fin n), actEven σ A = A ∧ σ v0 = v0 ∧ ∀ x : Fin n, x ∈ T ↔ σ x ∈ S) :
    (Finset.filter (fun M => M.toOrientedGraph.outNbr v0 = S)
      (Finset.univ.filter (fun M : OrientedMatrix n =>
        M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ P M))).card =
    (Finset.univ.filter (fun M : OrientedMatrix n =>
      ExtendsMask mask M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ P M)).card := by
  rcases hperm with ⟨σ, hAσ, hσ0, hσS⟩
  apply Finset.card_bij (fun M _ => actOriented σ M)
  · intro M hM
    rw [Finset.mem_filter, Finset.mem_filter] at hM
    rcases hM with ⟨⟨_, hOri, hEul, hPM⟩, hOut⟩
    have hOri' : (actOriented σ M).Orients A := by
      rw [← hAσ]; exact (actOriented_orients_iff σ M A).mpr hOri
    have hOut' : (actOriented σ M).toOrientedGraph.outNbr v0 = T := by
      ext x; rw [OrientedGraph.mem_outNbr]
      change M.1 (σ v0) (σ x) = true ↔ x ∈ T
      rw [hσ0, hσS x, ← hOut, OrientedGraph.mem_outNbr]; rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hExtM _ hOri').mpr hOut', hOri',
      (actOrientedIso σ M).isEulerian_iff.mpr hEul, (hP σ M).mpr hPM⟩
  · intro M₁ _ M₂ _ h
    have h' := congr_arg (actOriented σ⁻¹) h
    simpa [← actOriented_mul, actOriented_one] using h'
  · intro M' hM'
    rcases (Finset.mem_filter.mp hM').2 with ⟨hExt, hOri', hEul', hPM'⟩
    let M := actOriented σ⁻¹ M'
    have hMeq : actOriented σ M = M' := by simp [M, ← actOriented_mul, actOriented_one]
    have hOri : M.Orients A := (actOriented_orients_iff σ M A).mp (by rw [hMeq, hAσ]; exact hOri')
    have hOut' : M'.toOrientedGraph.outNbr v0 = T := (hExtM M' hOri').mp hExt
    have hOut : M.toOrientedGraph.outNbr v0 = S := by
      ext y; rw [OrientedGraph.mem_outNbr]
      change M'.1 (σ⁻¹ v0) (σ⁻¹ y) = true ↔ y ∈ S
      have hσinv0 : σ⁻¹ v0 = v0 := σ.injective (by simp [hσ0])
      have hmem : y ∈ S ↔ σ⁻¹ y ∈ T := by
        have := hσS (σ⁻¹ y); simpa using this.symm
      rw [hσinv0, hmem, ← hOut', OrientedGraph.mem_outNbr]; rfl
    refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hOri,
      (actOrientedIso σ M).isEulerian_iff.mp (hMeq.symm ▸ hEul'),
      (hP σ M).mp (hMeq.symm ▸ hPM')⟩, hOut⟩, hMeq⟩

private theorem countOfEven_const_fiber {n : ℕ} (A : EvenMatrix n) (v0 : Fin n)
    (nbr : Finset (Fin n)) (d : ℕ) (S0 : Finset (Fin n)) (mask : Masks8) (c : ℕ)
    (P : OrientedMatrix n → Prop) [DecidablePred P]
    (hP : ∀ σ M, P (actOriented σ M) ↔ P M)
    (hA : ∀ x : Fin n, A.1 v0 x = decide (x ∈ nbr))
    (hcard : nbr.card = 2 * d)
    (hExt : ∀ M : OrientedMatrix n, M.Orients A → (ExtendsMask mask M ↔ M.toOrientedGraph.outNbr v0 = S0))
    (hmap : ∀ S ∈ Finset.powersetCard d nbr, ∃ σ : Equiv.Perm (Fin n),
      actEven σ A = A ∧ σ v0 = v0 ∧ ∀ x : Fin n, x ∈ S0 ↔ σ x ∈ S)
    (hc : c = (Finset.univ.filter (fun M : OrientedMatrix n =>
      ExtendsMask mask M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ P M)).card) :
    (Finset.univ.filter (fun M : OrientedMatrix n =>
      M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ P M)).card =
      (Finset.powersetCard d nbr).card * c := by
  have hmem := outNbr_mem_powersetCard_of_orients A v0 nbr d P hA hcard
  rw [Finset.card_eq_sum_card_fiberwise hmem]
  have hconst : ∀ S ∈ Finset.powersetCard d nbr,
      (Finset.filter (fun M => M.toOrientedGraph.outNbr v0 = S)
        (Finset.univ.filter (fun M : OrientedMatrix n =>
          M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ P M))).card = c :=
    fun S hS => (fiber_card_eq_extendsMask A v0 S S0 mask P hP hExt (hmap S hS)).trans hc.symm
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

private theorem tightCountOfEven_split_two {n : ℕ} (A : EvenMatrix n) (v0 : Fin n)
    (nbr : Finset (Fin n)) (d : ℕ) (S₁ S₂ : Finset (Finset (Fin n)))
    (T₁ T₂ : Finset (Fin n)) (mask₁ mask₂ : Masks8) (c₁ c₂ : ℕ)
    (hA : ∀ x : Fin n, A.1 v0 x = decide (x ∈ nbr))
    (hcard : nbr.card = 2 * d)
    (hsplit : Finset.powersetCard d nbr = S₁ ∪ S₂)
    (hdisj : Disjoint S₁ S₂)
    (hExt₁ : ∀ M : OrientedMatrix n, M.Orients A → (ExtendsMask mask₁ M ↔ M.toOrientedGraph.outNbr v0 = T₁))
    (hExt₂ : ∀ M : OrientedMatrix n, M.Orients A → (ExtendsMask mask₂ M ↔ M.toOrientedGraph.outNbr v0 = T₂))
    (hmap₁ : ∀ S ∈ S₁, ∃ σ : Equiv.Perm (Fin n), actEven σ A = A ∧ σ v0 = v0 ∧ ∀ x : Fin n, x ∈ T₁ ↔ σ x ∈ S)
    (hmap₂ : ∀ S ∈ S₂, ∃ σ : Equiv.Perm (Fin n), actEven σ A = A ∧ σ v0 = v0 ∧ ∀ x : Fin n, x ∈ T₂ ↔ σ x ∈ S)
    (hc₁ : c₁ = (Finset.univ.filter (fun M : OrientedMatrix n =>
      ExtendsMask mask₁ M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ M.toOrientedGraph.IsSeymourTight)).card)
    (hc₂ : c₂ = (Finset.univ.filter (fun M : OrientedMatrix n =>
      ExtendsMask mask₂ M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ M.toOrientedGraph.IsSeymourTight)).card) :
    tightCountOfEven A = S₁.card * c₁ + S₂.card * c₂ := by
  unfold tightCountOfEven
  have hmem := outNbr_mem_powersetCard_of_orients A v0 nbr d
    (fun M => M.toOrientedGraph.IsSeymourTight) hA hcard
  rw [Finset.card_eq_sum_card_fiberwise hmem, hsplit, Finset.sum_union hdisj]
  have h1 : ∀ S ∈ S₁, (Finset.filter (fun M => M.toOrientedGraph.outNbr v0 = S)
      (Finset.univ.filter (fun M : OrientedMatrix n =>
        M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ M.toOrientedGraph.IsSeymourTight))).card = c₁ :=
    fun S hS => (fiber_card_eq_extendsMask A v0 S T₁ mask₁
      (fun M => M.toOrientedGraph.IsSeymourTight) (fun σ M => (actOrientedIso σ M).isSeymourTight_iff)
      hExt₁ (hmap₁ S hS)).trans hc₁.symm
  have h2 : ∀ S ∈ S₂, (Finset.filter (fun M => M.toOrientedGraph.outNbr v0 = S)
      (Finset.univ.filter (fun M : OrientedMatrix n =>
        M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ M.toOrientedGraph.IsSeymourTight))).card = c₂ :=
    fun S hS => (fiber_card_eq_extendsMask A v0 S T₂ mask₂
      (fun M => M.toOrientedGraph.IsSeymourTight) (fun σ M => (actOrientedIso σ M).isSeymourTight_iff)
      hExt₂ (hmap₂ S hS)).trans hc₂.symm
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]

private theorem card_regTightMatrix_eq_mul {n k c m : ℕ} {α : Type*}
    {instR : Fintype (RegTightMatrix n k)} {instA : Fintype α} [DecidableEq α]
    (toEven : α → EvenMatrix n) (a0 : α)
    (huniq : ∀ M : OrientedMatrix n, M.toOrientedGraph.IsRegular k → ∃! a : α, M.Orients (toEven a))
    (hreg_of : ∀ (a : α) (M : OrientedMatrix n), M.Orients (toEven a) → M.toOrientedGraph.IsEulerian →
      M.toOrientedGraph.IsRegular k)
    (hconst : ∀ a : α, tightCountOfEven (toEven a) = c)
    (hcardA : @Fintype.card α instA = m) :
    @Fintype.card (RegTightMatrix n k) instR = m * c := by
  rw [Subsingleton.elim instR (Subtype.fintype (fun M : OrientedMatrix n =>
        M.toOrientedGraph.IsRegular k ∧ M.toOrientedGraph.IsSeymourTight))]
  rw [Fintype.card_subtype]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter (fun M : OrientedMatrix n => M.toOrientedGraph.IsRegular k ∧ M.toOrientedGraph.IsSeymourTight))
    (t := @Finset.univ α instA)
    (f := fun M => if h : M.toOrientedGraph.IsRegular k then (huniq M h).choose else a0)
    (fun _ _ => @Finset.mem_univ α instA _)
  rw [hfib]
  have heq : ∀ a ∈ @Finset.univ α instA,
      (Finset.filter (fun M => (if h : M.toOrientedGraph.IsRegular k then (huniq M h).choose else a0) = a)
        (Finset.univ.filter (fun M : OrientedMatrix n => M.toOrientedGraph.IsRegular k ∧ M.toOrientedGraph.IsSeymourTight))).card = c := by
    intro a _
    rw [← hconst a]
    unfold tightCountOfEven
    apply congr_arg Finset.card
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hreg, hT⟩, haEq⟩
      simp only [hreg, ↓reduceDIte] at haEq
      exact ⟨haEq ▸ (huniq M hreg).choose_spec.1, M.toOrientedGraph.isEulerian_of_isRegular hreg, hT⟩
    · rintro ⟨hOri, hEul, hT⟩
      have hreg := hreg_of a M hOri hEul
      refine ⟨⟨hreg, hT⟩, ?_⟩
      simp only [hreg, ↓reduceDIte]
      exact ((huniq M hreg).choose_spec.2 a hOri).symm
  rw [Finset.sum_congr rfl heq, Finset.sum_const, @Finset.card_univ α instA, smul_eq_mul, hcardA]

/-! ## Section 3: Order $n = 7$ (All $7959$ Labeled Eulerian Seymour-Tight Graphs) -/

private def evenReps7Data : List (Masks8 × Nat × Nat) := [
  (⟨0, 0, 0, 0, 0, 0, 0, 0⟩, 5040, 1),
  (⟨66, 65, 0, 0, 0, 0, 3, 0⟩, 144, 2),
  (⟨6, 65, 65, 0, 0, 0, 6, 0⟩, 48, 2),
  (⟨10, 5, 66, 65, 0, 0, 12, 0⟩, 20, 2),
  (⟨72, 68, 66, 65, 0, 0, 15, 0⟩, 16, 0),
  (⟨78, 65, 65, 65, 0, 0, 15, 0⟩, 24, 0),
  (⟨78, 77, 75, 71, 0, 0, 15, 0⟩, 240, 24),
  (⟨20, 12, 3, 66, 65, 0, 24, 0⟩, 12, 2),
  (⟨24, 68, 66, 65, 65, 0, 30, 0⟩, 4, 0),
  (⟨80, 12, 10, 6, 65, 0, 17, 0⟩, 72, 4),
  (⟨90, 5, 66, 65, 65, 0, 29, 0⟩, 4, 0),
  (⟨30, 65, 65, 65, 65, 0, 30, 0⟩, 48, 0),
  (⟨30, 77, 75, 71, 65, 0, 30, 0⟩, 12, 0),
  (⟨86, 77, 3, 66, 65, 0, 27, 0⟩, 6, 0),
  (⟨86, 77, 75, 6, 65, 0, 23, 0⟩, 8, 0),
  (⟨30, 89, 89, 71, 71, 0, 30, 0⟩, 48, 10),
  (⟨40, 20, 10, 5, 66, 65, 48, 0⟩, 14, 2),
  (⟨48, 12, 10, 6, 65, 65, 48, 0⟩, 48, 4),
  (⟨48, 12, 66, 66, 65, 65, 60, 0⟩, 8, 0),
  (⟨34, 17, 72, 68, 66, 65, 60, 0⟩, 4, 0),
  (⟨116, 12, 3, 66, 65, 65, 57, 0⟩, 4, 0),
  (⟨102, 17, 9, 68, 66, 65, 57, 0⟩, 4, 0),
  (⟨58, 5, 66, 65, 65, 65, 60, 0⟩, 12, 0),
  (⟨106, 85, 10, 5, 66, 65, 51, 0⟩, 2, 0),
  (⟨106, 89, 24, 71, 6, 65, 43, 0⟩, 4, 0),
  (⟨34, 29, 90, 86, 78, 65, 60, 0⟩, 12, 0),
  (⟨108, 80, 9, 5, 66, 65, 51, 0⟩, 8, 0),
  (⟨114, 77, 10, 6, 65, 65, 51, 0⟩, 8, 0),
  (⟨54, 77, 3, 66, 65, 65, 58, 0⟩, 4, 0),
  (⟨54, 77, 75, 6, 65, 65, 54, 0⟩, 8, 0),
  (⟨46, 29, 75, 71, 66, 65, 60, 0⟩, 4, 0),
  (⟨46, 89, 89, 71, 6, 65, 46, 0⟩, 8, 0),
  (⟨46, 85, 75, 5, 66, 65, 54, 0⟩, 2, 0),
  (⟨58, 29, 90, 71, 71, 65, 60, 0⟩, 4, 0),
  (⟨106, 29, 90, 71, 6, 65, 45, 0⟩, 4, 0),
  (⟨102, 29, 27, 86, 78, 65, 57, 0⟩, 8, 0),
  (⟨96, 80, 72, 68, 66, 65, 63, 0⟩, 48, 0),
  (⟨120, 68, 66, 65, 65, 65, 63, 0⟩, 12, 0),
  (⟨96, 92, 90, 86, 78, 65, 63, 0⟩, 48, 0),
  (⟨114, 77, 66, 66, 65, 65, 63, 0⟩, 8, 0),
  (⟨102, 85, 75, 68, 66, 65, 63, 0⟩, 6, 0),
  (⟨108, 92, 75, 71, 66, 65, 63, 0⟩, 4, 0),
  (⟨120, 92, 90, 71, 71, 65, 63, 0⟩, 4, 0),
  (⟨126, 65, 65, 65, 65, 65, 63, 0⟩, 240, 0),
  (⟨126, 77, 75, 71, 65, 65, 63, 0⟩, 24, 0),
  (⟨126, 89, 89, 71, 71, 65, 63, 0⟩, 16, 0),
  (⟨58, 57, 120, 71, 71, 71, 60, 0⟩, 48, 0),
  (⟨58, 53, 106, 85, 75, 71, 60, 0⟩, 14, 2),
  (⟨120, 120, 120, 71, 71, 71, 63, 0⟩, 72, 0),
  (⟨120, 116, 106, 85, 75, 71, 63, 0⟩, 12, 0),
  (⟨126, 113, 105, 85, 75, 71, 63, 0⟩, 20, 0),
  (⟨126, 125, 99, 83, 75, 71, 63, 0⟩, 48, 0),
  (⟨126, 125, 123, 71, 71, 71, 63, 0⟩, 144, 0),
  (⟨126, 125, 123, 119, 111, 95, 63, 0⟩, 5040, 2640)
]

private def checkValidAut7 (l : List (Masks8 × Nat × Nat)) : Bool :=
  l.all (fun e => isValidEven8 7 e.1 && verifyAut8 7 e.1 e.2.1)

private theorem checkValidAut7_part1 : checkValidAut7 (evenReps7Data.take 20) = true := rfl
private theorem checkValidAut7_part2 : checkValidAut7 ((evenReps7Data.drop 20).take 20) = true := rfl
private theorem checkValidAut7_part3 : checkValidAut7 (evenReps7Data.drop 40) = true := rfl
private def evenSigs7_0 : List Nat := [7, 25476820771610547991, 33959105454782882919, 42448881818478603647, 102916658009466567159, 164911260150394344391, 360284953624161423127, 50938658182174324375, 111391352062822425287, 50953641543221095975, 173373313151369304375, 171833683221456313575, 367122196510759694967, 236907334026985632175]
private def evenSigs7_1 : List Nat := [302011126080449740583, 432217280222971287751, 59428434545870045103, 59435926226393430903, 119866047095430363415, 119881128426518146015, 181863089515065025103, 181835368120550184359, 180318509600111696159, 245369189603897184159, 310472781284632098967, 375607022889415077551, 181865729194535211959, 245384469837024361959]
private def evenSigs7_2 : List Nat := [243824639390686354647, 308877271096713566407, 374000960136232828799, 373959851072040965207, 308900239920645717007, 439085897974287463791, 374006189445960133607, 439109268504734347191, 283303404269955765751, 347334926442882633575, 548910022661367582359, 412905596020151627319, 480076472747172941263, 547282898514929294855]
private def evenSigs7_3 : List Nat := [614473161039281116119, 515389531229208836471, 723211664701579714823, 792504217985204302167, 504149624796813952375, 504180783338834557375, 681615547252804556023, 681678471520394966023, 861859141177735474351, 1044738307067525752759, 1230299102206191026647, 1803550228084577975191]

private theorem evenSigs7_0_eq : (evenReps7Data.take 14).map (fun e => evenSig8 7 e.1) = evenSigs7_0 := rfl
private theorem evenSigs7_1_eq : ((evenReps7Data.drop 14).take 14).map (fun e => evenSig8 7 e.1) = evenSigs7_1 := rfl
private theorem evenSigs7_2_eq : ((evenReps7Data.drop 28).take 14).map (fun e => evenSig8 7 e.1) = evenSigs7_2 := rfl
private theorem evenSigs7_3_eq : (evenReps7Data.drop 42).map (fun e => evenSig8 7 e.1) = evenSigs7_3 := rfl

private theorem evenSigs7_0_nd : nodupNat evenSigs7_0 = true := rfl
private theorem evenSigs7_1_nd : nodupNat evenSigs7_1 = true := rfl
private theorem evenSigs7_2_nd : nodupNat evenSigs7_2 = true := rfl
private theorem evenSigs7_3_nd : nodupNat evenSigs7_3 = true := rfl

private theorem evenSigs7_d01 : disjointNat evenSigs7_0 evenSigs7_1 = true := rfl
private theorem evenSigs7_d02 : disjointNat evenSigs7_0 evenSigs7_2 = true := rfl
private theorem evenSigs7_d03 : disjointNat evenSigs7_0 evenSigs7_3 = true := rfl
private theorem evenSigs7_d12 : disjointNat evenSigs7_1 evenSigs7_2 = true := rfl
private theorem evenSigs7_d13 : disjointNat evenSigs7_1 evenSigs7_3 = true := rfl
private theorem evenSigs7_d23 : disjointNat evenSigs7_2 evenSigs7_3 = true := rfl

private theorem orbSum7_0 : ((evenReps7Data.take 14).map (fun e => Nat.factorial 7 / e.2.1)).sum = 5314 := rfl
private theorem orbSum7_1 : (((evenReps7Data.drop 14).take 14).map (fun e => Nat.factorial 7 / e.2.1)).sum = 11490 := rfl
private theorem orbSum7_2 : (((evenReps7Data.drop 28).take 14).map (fun e => Nat.factorial 7 / e.2.1)).sum = 12810 := rfl
private theorem orbSum7_3 : ((evenReps7Data.drop 42).map (fun e => Nat.factorial 7 / e.2.1)).sum = 3154 := rfl

private theorem checkSigSum7_ok :
    (nodupNat (evenReps7Data.map (fun e => evenSig8 7 e.1)) &&
     ((evenReps7Data.map (fun e => Nat.factorial 7 / e.2.1)).sum == 2 ^ ((7 - 1) * (7 - 2) / 2))) = true := by
  have hsplit4 : evenReps7Data =
      evenReps7Data.take 14 ++
      (((evenReps7Data.drop 14).take 14) ++
       (((evenReps7Data.drop 28).take 14) ++ evenReps7Data.drop 42)) := rfl
  have hnod : nodupNat (evenReps7Data.map (fun e => evenSig8 7 e.1)) = true := by
    rw [hsplit4, List.map_append, List.map_append, List.map_append,
        evenSigs7_0_eq, evenSigs7_1_eq, evenSigs7_2_eq, evenSigs7_3_eq]
    have hnd23 := nodupNat_append _ _ evenSigs7_2_nd evenSigs7_3_nd evenSigs7_d23
    have hd1_23 := disjointNat_append_right _ _ _ evenSigs7_d12 evenSigs7_d13
    have hnd123 := nodupNat_append _ _ evenSigs7_1_nd hnd23 hd1_23
    have hd0_23 := disjointNat_append_right _ _ _ evenSigs7_d02 evenSigs7_d03
    have hd0_123 := disjointNat_append_right _ _ _ evenSigs7_d01 hd0_23
    exact nodupNat_append _ _ evenSigs7_0_nd hnd123 hd0_123
  have hsum : (evenReps7Data.map (fun e => Nat.factorial 7 / e.2.1)).sum = 2 ^ ((7 - 1) * (7 - 2) / 2) := by
    rw [hsplit4, List.map_append, List.map_append, List.map_append,
        List.sum_append, List.sum_append, List.sum_append,
        orbSum7_0, orbSum7_1, orbSum7_2, orbSum7_3]
    rfl
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨hnod, hsum⟩

private theorem verifyEvenOrbit7_ok : verifyEvenOrbitData 7 evenReps7Data = true := by
  unfold verifyEvenOrbitData
  have h1 := checkValidAut7_part1
  have h2 := checkValidAut7_part2
  have h3 := checkValidAut7_part3
  have h4 := checkSigSum7_ok
  have hsplit : evenReps7Data = evenReps7Data.take 20 ++ (evenReps7Data.drop 20).take 20 ++ evenReps7Data.drop 40 := rfl
  have hall : evenReps7Data.all (fun e => isValidEven8 7 e.1 && verifyAut8 7 e.1 e.2.1) = true := by
    rw [hsplit, List.all_append, List.all_append]
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨h1, h2⟩, h3⟩
  simp only [Bool.and_eq_true] at h4 ⊢
  exact ⟨⟨hall, h4.1⟩, h4.2⟩

private def checkEulerList7 (l : List (Masks8 × Nat × Nat)) : Bool :=
  l.all (fun e =>
    eulerCheck8 7 (edgesOf8 7 e.1) Masks8.zero (Masks8.halfDegs8 e.1) (Masks8.halfDegs8 e.1) == (e.2.2, 0))

private theorem checkEuler7_part1 : checkEulerList7 (evenReps7Data.take 20) = true := rfl
private theorem checkEuler7_part2 : checkEulerList7 ((evenReps7Data.drop 20).take 20) = true := rfl
private theorem checkEuler7_part3 : checkEulerList7 ((evenReps7Data.drop 40).take 13) = true := rfl

/-- Complete graph `K_7` mask (`evenReps7Data[53]`). -/
private def k7Mask : Masks8 := ⟨126, 125, 123, 119, 111, 95, 63, 0⟩

private theorem k7Mask_valid : isValidEven8 7 k7Mask = true := rfl

/-- `K_7` with vertex-0 arcs fixed to `0→1, 0→2, 0→3, 4→0, 5→0, 6→0`. -/
private def k7FixedOut : Masks8 := ⟨14, 0, 0, 0, 1, 1, 1, 0⟩
private def k7FixedOutRem : Masks8 := ⟨0, 3, 3, 3, 2, 2, 2, 0⟩
private def k7FixedInRem : Masks8 := ⟨0, 2, 2, 2, 3, 3, 3, 0⟩
private def k7RestEdges : List (Nat × Nat) := (edgesOf8 7 k7Mask).drop 6

private theorem k7Fixed_check :
    eulerCheck8 7 k7RestEdges k7FixedOut k7FixedOutRem k7FixedInRem = (132, 0) := rfl

private theorem k7_eulerStateInv :
    EulerStateInv (evenOfMasks8 (by decide) k7Mask k7Mask_valid)
      k7RestEdges k7FixedOut k7FixedOutRem k7FixedInRem := by
  have h0 := eulerStateInv_of_valid (by decide) k7Mask_valid
  have hEq : edgesOf8 7 k7Mask = (0, 1) :: (0, 2) :: (0, 3) :: (0, 4) :: (0, 5) :: (0, 6) :: k7RestEdges := rfl
  rw [hEq] at h0
  have h1 := eulerStateInv_fixed_step (by decide) h0 0 1 (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
  have h2 := eulerStateInv_fixed_step (by decide) h1 0 2 (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
  have h3 := eulerStateInv_fixed_step (by decide) h2 0 3 (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
  have h4 := eulerStateInv_fixed_step (by decide) h3 4 0 (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide)
  have h5 := eulerStateInv_fixed_step (by decide) h4 5 0 (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide)
  have h6 := eulerStateInv_fixed_step (by decide) h5 6 0 (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide)
  exact h6

/-- Symmetry-reduced exact counts for `K_7`: `20 * 132 = 2640` tight regular 7-tournaments, `0` converse failures. -/
private theorem k7_counts :
    let A := evenOfMasks8 (by decide) k7Mask k7Mask_valid
    tightCountOfEven A = 2640 ∧ failCountOfEven A = 0 := by
  intro A
  have hAconst : ∀ σ : Equiv.Perm (Fin 7), actEven σ A = A := by
    intro σ; apply Subtype.ext; funext u v
    have hneq : ∀ x y : Fin 7, A.1 x y = decide (x ≠ y) := fun x y => by fin_cases x <;> fin_cases y <;> decide
    rw [show (actEven σ A).1 u v = A.1 (σ u) (σ v) from rfl, hneq, hneq]
    simp [σ.injective.ne_iff]
  have hAadj0 : ∀ x : Fin 7, x ≠ 0 → A.1 0 x = true := fun x hx => by
    fin_cases x <;> first | exact absurd rfl hx | decide
  -- For any Eulerian M orienting K_7, outNbr 0 is a 3-element subset of univ.erase 0
  let S3 : Finset (Finset (Fin 7)) := Finset.powersetCard 3 (Finset.univ.erase (0 : Fin 7))
  let S0 : Finset (Fin 7) := {1, 2, 3}
  have hS3card : S3.card = 20 := by
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    decide
  -- Every S ∈ S3 has a permutation σ fixing 0 with σ '' S0 = S (i.e. σ.symm '' S = S0)
  have hexPerm : ∀ S ∈ S3, ∃ σ : Equiv.Perm (Fin 7), σ 0 = 0 ∧
      ∀ x : Fin 7, x ∈ S0 ↔ σ x ∈ S := by
    intro S hS
    have ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
    let T0 : Finset (Fin 7) := (Finset.univ.erase 0) \ S0
    let T : Finset (Fin 7) := (Finset.univ.erase 0) \ S
    have hT0card : T0.card = 3 := by decide
    have hTcard : T.card = 3 := by
      have hadd := Finset.card_sdiff_add_card_inter (Finset.univ.erase (0 : Fin 7)) S
      have her : (Finset.univ.erase (0 : Fin 7)).card = 6 := by decide
      rw [Finset.inter_eq_right.mpr hSsub, hScard, her] at hadd
      change T.card + 3 = 6 at hadd
      omega
    have eS : {x : Fin 7 // x ∈ S0} ≃ {x : Fin 7 // x ∈ S} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hScard]; decide)
    have eT : {x : Fin 7 // x ∈ T0} ≃ {x : Fin 7 // x ∈ T} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hT0card, hTcard])
    let f : Fin 7 → Fin 7 := fun x =>
      if h0 : x = 0 then 0
      else if h1 : x ∈ S0 then (eS ⟨x, h1⟩).1
      else (eT ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h0, Finset.mem_univ x⟩, h1⟩⟩).1
    have hfinj : Function.Injective f := by
      intro x y hxy
      unfold f at hxy
      by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0
      · exact hx0.trans hy0.symm
      · simp only [hx0, hy0, ↓reduceDIte] at hxy
        split_ifs at hxy with hy1
        · exact absurd hxy.symm (Finset.mem_erase.mp (hSsub (eS ⟨y, hy1⟩).2)).1
        · exact absurd hxy.symm (Finset.mem_erase.mp (Finset.mem_sdiff.mp (eT _).2).1).1
      · simp only [hx0, hy0, ↓reduceDIte] at hxy
        split_ifs at hxy with hx1
        · exact absurd hxy (Finset.mem_erase.mp (hSsub (eS ⟨x, hx1⟩).2)).1
        · exact absurd hxy (Finset.mem_erase.mp (Finset.mem_sdiff.mp (eT _).2).1).1
      · simp only [hx0, hy0, ↓reduceDIte] at hxy
        by_cases hx1 : x ∈ S0 <;> by_cases hy1 : y ∈ S0
        · simp only [hx1, hy1, ↓reduceDIte] at hxy
          exact congr_arg Subtype.val (eS.injective (Subtype.ext hxy))
        · simp only [hx1, hy1, ↓reduceDIte] at hxy
          exact absurd (hxy ▸ (eS ⟨x, hx1⟩).2) (Finset.mem_sdiff.mp (eT _).2).2
        · simp only [hx1, hy1, ↓reduceDIte] at hxy
          exact absurd (hxy.symm ▸ (eS ⟨y, hy1⟩).2) (Finset.mem_sdiff.mp (eT _).2).2
        · simp only [hx1, hy1, ↓reduceDIte] at hxy
          exact congr_arg Subtype.val (eT.injective (Subtype.ext hxy))
    let σ : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    refine ⟨σ, by simp [σ, f], fun x => ?_⟩
    change x ∈ S0 ↔ f x ∈ S
    unfold f
    by_cases hx0 : x = 0
    · subst hx0; simp only [↓reduceDIte]
      have h0nS0 : (0 : Fin 7) ∉ S0 := by decide
      have h0nS : (0 : Fin 7) ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
      simp [h0nS0, h0nS]
    · by_cases hx1 : x ∈ S0
      · simp [hx0, hx1, (eS ⟨x, hx1⟩).2]
      · simp only [hx0, hx1, ↓reduceDIte, false_iff]
        exact (Finset.mem_sdiff.mp (eT _).2).2
  -- Characterize ExtendsMask k7FixedOut M ↔ M.toOrientedGraph.outNbr 0 = S0 (for M orienting K_7)
  have hExt_iff : ∀ M : OrientedMatrix 7, M.Orients A →
      (ExtendsMask k7FixedOut M ↔ M.toOrientedGraph.outNbr 0 = S0) := by
    intro M hOri
    constructor
    · intro hExt
      ext x
      simp only [OrientedGraph.mem_outNbr, S0, Finset.mem_insert, Finset.mem_singleton]
      change M.1 0 x = true ↔ _
      fin_cases x
      · change M.1 0 0 = true ↔ _; rw [M.2.1 0]; decide
      · exact ⟨fun _ => Or.inl rfl, fun _ => hExt 0 1 (by decide)⟩
      · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hExt 0 2 (by decide)⟩
      · exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => hExt 0 3 (by decide)⟩
      · have h40 : M.1 4 0 = true := hExt 4 0 (by decide)
        change M.1 0 4 = true ↔ _; rw [M.2.2 4 0 h40]; decide
      · have h50 : M.1 5 0 = true := hExt 5 0 (by decide)
        change M.1 0 5 = true ↔ _; rw [M.2.2 5 0 h50]; decide
      · have h60 : M.1 6 0 = true := hExt 6 0 (by decide)
        change M.1 0 6 = true ↔ _; rw [M.2.2 6 0 h60]; decide
    · intro hOut u v huv
      have hcases : (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 4 ∨ u = 5 ∨ u = 6)) := by
        revert huv; fin_cases u <;> fin_cases v <;> decide
      rcases hcases with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
      · exact M.toOrientedGraph.mem_outNbr.mp (by rw [hOut]; decide)
      · exact M.toOrientedGraph.mem_outNbr.mp (by rw [hOut]; decide)
      · exact M.toOrientedGraph.mem_outNbr.mp (by rw [hOut]; decide)
      · have hnot : ¬ M.1 0 4 = true := fun h => by
          have : (4 : Fin 7) ∈ S0 := hOut ▸ M.toOrientedGraph.mem_outNbr.mpr h
          revert this; decide
        have hor := hOri 0 4; rw [hAadj0 4 (by decide)] at hor
        simp [Bool.eq_false_iff.mpr hnot] at hor; exact hor
      · have hnot : ¬ M.1 0 5 = true := fun h => by
          have : (5 : Fin 7) ∈ S0 := hOut ▸ M.toOrientedGraph.mem_outNbr.mpr h
          revert this; decide
        have hor := hOri 0 5; rw [hAadj0 5 (by decide)] at hor
        simp [Bool.eq_false_iff.mpr hnot] at hor; exact hor
      · have hnot : ¬ M.1 0 6 = true := fun h => by
          have : (6 : Fin 7) ∈ S0 := hOut ▸ M.toOrientedGraph.mem_outNbr.mpr h
          revert this; decide
        have hor := hOri 0 6; rw [hAadj0 6 (by decide)] at hor
        simp [Bool.eq_false_iff.mpr hnot] at hor; exact hor
  -- Fiber count over S ∈ S3 is constant (polymorphic helper avoids concrete-7 Fintype unfolding)
  have hAadj0_mem : ∀ x : Fin 7, A.1 0 x = decide (x ∈ Finset.univ.erase (0 : Fin 7)) := fun x => by
    fin_cases x <;> decide
  have hcard_erase : (Finset.univ.erase (0 : Fin 7)).card = 2 * 3 := by decide
  have hmapS3 : ∀ S ∈ Finset.powersetCard 3 (Finset.univ.erase (0 : Fin 7)),
      ∃ σ : Equiv.Perm (Fin 7), actEven σ A = A ∧ σ 0 = 0 ∧ ∀ x : Fin 7, x ∈ S0 ↔ σ x ∈ S := by
    intro S hS
    obtain ⟨σ, hσ0, hσS⟩ := hexPerm S hS
    exact ⟨σ, hAconst σ, hσ0, hσS⟩
  have hspec := eulerCheck8_fixed_spec (by decide) k7Mask_valid [] k7RestEdges k7FixedOut k7FixedOutRem k7FixedInRem k7_eulerStateInv
  rw [k7Fixed_check] at hspec
  constructor
  · unfold tightCountOfEven
    rw [countOfEven_const_fiber A 0 (Finset.univ.erase (0 : Fin 7)) 3 S0 k7FixedOut 132
          (fun M => M.toOrientedGraph.IsSeymourTight)
          (fun σ M => (actOrientedIso σ M).isSeymourTight_iff)
          hAadj0_mem hcard_erase hExt_iff hmapS3 hspec.1,
        hS3card]
  · unfold failCountOfEven
    rw [countOfEven_const_fiber A 0 (Finset.univ.erase (0 : Fin 7)) 3 S0 k7FixedOut 0
          (fun M => M.toOrientedGraph.IsSeymourTight ∧ ¬ M.toOrientedGraph.converse.IsSeymourTight)
          (fun σ M => and_congr (actOrientedIso σ M).isSeymourTight_iff (not_congr (actOrientedIso σ M).converse.isSeymourTight_iff))
          hAadj0_mem hcard_erase hExt_iff hmapS3 hspec.2,
        hS3card]

private theorem evenReps7_counts :
    let hval := (verifyEvenOrbitData_sound (m := 6) (by decide) evenReps7Data verifyEvenOrbit7_ok).choose
    ∀ i : Fin evenReps7Data.length,
      tightCountOfEven (evenOfMasks8 (by decide) (evenReps7Data.get i).1 (hval i)) = (evenReps7Data.get i).2.2 ∧
      failCountOfEven (evenOfMasks8 (by decide) (evenReps7Data.get i).1 (hval i)) = 0 := by
  intro hval i
  have hlen54 : evenReps7Data.length = 54 := rfl
  by_cases hi53 : i.val = 53
  · have hi_eq : i = ⟨53, by decide⟩ := Fin.ext hi53
    subst hi_eq
    have hAeq : evenOfMasks8 (by decide) (evenReps7Data.get ⟨53, by decide⟩).1 (hval ⟨53, by decide⟩) =
        evenOfMasks8 (by decide) k7Mask k7Mask_valid := Subtype.ext rfl
    rw [hAeq]
    exact k7_counts
  · have hlt53 : i.val < 53 := by have hlt54 : i.val < 54 := hlen54 ▸ i.isLt; omega
    have hmem : evenReps7Data.get i ∈ evenReps7Data.take 20 ∨
        evenReps7Data.get i ∈ (evenReps7Data.drop 20).take 20 ∨
        evenReps7Data.get i ∈ (evenReps7Data.drop 40).take 13 := by
      have hi_cases : i.val < 20 ∨ (20 ≤ i.val ∧ i.val < 40) ∨ (40 ≤ i.val ∧ i.val < 53) := by omega
      rcases hi_cases with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        rw [List.mem_iff_getElem]
        refine ⟨i.val, by simp [hlen54]; omega, by simp [List.get_eq_getElem]⟩
      · right; left
        rw [List.mem_iff_getElem]
        refine ⟨i.val - 20, by simp [hlen54]; omega, by simp only [List.getElem_take, List.getElem_drop, List.get_eq_getElem]; congr 1; omega⟩
      · right; right
        rw [List.mem_iff_getElem]
        refine ⟨i.val - 40, by simp [hlen54]; omega, by simp only [List.getElem_take, List.getElem_drop, List.get_eq_getElem]; congr 1; omega⟩
    have hchk : eulerCheck8 7 (edgesOf8 7 (evenReps7Data.get i).1) Masks8.zero
        (Masks8.halfDegs8 (evenReps7Data.get i).1) (Masks8.halfDegs8 (evenReps7Data.get i).1) =
        ((evenReps7Data.get i).2.2, 0) := by
      rcases hmem with hm | hm | hm
      · exact beq_iff_eq.mp (List.all_eq_true.mp checkEuler7_part1 _ hm)
      · exact beq_iff_eq.mp (List.all_eq_true.mp checkEuler7_part2 _ hm)
      · exact beq_iff_eq.mp (List.all_eq_true.mp checkEuler7_part3 _ hm)
    have hspec := eulerCheck8_full_spec (by decide) (hval i)
    rw [hchk] at hspec
    exact ⟨hspec.1.symm, hspec.2.symm⟩

/-- **Proposition `prop:convcensus` (Part 2a, Order $7$ Converse Tightness):**
Every Eulerian Seymour-tight oriented graph on $7$ vertices has a Seymour-tight converse. -/
theorem converse_seymourTight_eulerian_card_seven {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (h7 : Fintype.card V = 7)
    (hE : D.IsEulerian) (hT : D.IsSeymourTight) :
    D.converse.IsSeymourTight := by
  apply converse_seymourTight_of_fin h7 D hE hT
  intro M hME hMT
  have hpart := (verifyEvenOrbitData_sound (m := 6) (by decide) evenReps7Data verifyEvenOrbit7_ok).choose_spec.1
  obtain ⟨i, σ, hσ⟩ := hpart (M.underlying hME)
  have hfail0 := (evenReps7_counts i).2
  have hfailM : failCountOfEven (M.underlying hME) = 0 := by
    rw [← hσ, failCountOfEven_actEven]; exact hfail0
  exact converse_tight_of_failCount_zero M hME hMT hfailM

/-- **Proposition `prop:convcensus` (Part 2b, Exact Order $7$ Labeled Count = $7959$):**
There are exactly $7959$ labeled Eulerian Seymour-tight oriented graphs on `Fin 7`. -/
theorem card_eulerTightMatrix_fin7 :
    Fintype.card (EulerTightMatrix 7) = 7959 := by
  rw [card_eulerTightMatrix_eq_sum]
  have hsum := (verifyEvenOrbitData_sound (m := 6) (by decide) evenReps7Data verifyEvenOrbit7_ok).choose_spec.2
    tightCountOfEven tightCountOfEven_actEven
  rw [hsum]
  have hcongr : ∑ i : Fin evenReps7Data.length,
      (Nat.factorial 7 / (evenReps7Data.get i).2.1) *
        tightCountOfEven (evenOfMasks8 (by decide) (evenReps7Data.get i).1
          ((verifyEvenOrbitData_sound (m := 6) (by decide) evenReps7Data verifyEvenOrbit7_ok).choose i)) =
      ∑ i : Fin evenReps7Data.length,
        (Nat.factorial 7 / (evenReps7Data.get i).2.1) * (evenReps7Data.get i).2.2 := by
    apply Finset.sum_congr rfl; intro i _; rw [(evenReps7_counts i).1]
  rw [hcongr]
  have hlist : ∑ i : Fin evenReps7Data.length,
      (Nat.factorial 7 / (evenReps7Data.get i).2.1) * (evenReps7Data.get i).2.2 =
      (evenReps7Data.map (fun e => (Nat.factorial 7 / e.2.1) * e.2.2)).sum :=
    sum_fin_eq_list_sum (fun e : Masks8 × Nat × Nat => (Nat.factorial 7 / e.2.1) * e.2.2) evenReps7Data
  rw [hlist]; rfl

/-! ## Section 4: Order $n = 8$, $3$-Regular (All $5040 = 105 \times 48$ Labeled Graphs) -/

/-- Predicate characterizing a fixed-point-free involution (perfect matching) on `Fin 8`. -/
def IsPerfectMatching8 (m : Fin 8 → Fin 8) : Prop :=
  (∀ u : Fin 8, m (m u) = u) ∧ (∀ u : Fin 8, m u ≠ u)

instance isPerfectMatching8Decidable (m : Fin 8 → Fin 8) : Decidable (IsPerfectMatching8 m) :=
  inferInstanceAs (Decidable ((∀ u : Fin 8, m (m u) = u) ∧ (∀ u : Fin 8, m u ≠ u)))

/-- A fixed-point-free involution (perfect matching) on `Fin 8`. -/
abbrev PerfectMatching8 :=
  { m : Fin 8 → Fin 8 // IsPerfectMatching8 m }

/-- Canonical perfect matching `0↔1, 2↔3, 4↔5, 6↔7` on `Fin 8`. -/
def stdMate8 : PerfectMatching8 :=
  ⟨fun u => ⟨u.val ^^^ 1, by fin_cases u <;> decide⟩,
   fun u => by fin_cases u <;> decide,
   fun u => by fin_cases u <;> decide⟩

/-- Complement of a perfect matching on `Fin 8` is a `6`-regular `EvenMatrix 8`. -/
def complementMatching8 (m : PerfectMatching8) : EvenMatrix 8 :=
  ⟨fun u v => decide (u ≠ v ∧ v ≠ m.1 u),
   fun u => by simp,
   fun u v => by
     by_cases huv : u = v
     · subst huv; simp
     · by_cases hvm : v = m.1 u
       · subst hvm; simp [m.2.1 u]
       · have hum : u ≠ m.1 v := fun h => hvm (by rw [h, m.2.1 v])
         simp [huv, Ne.symm huv, hvm, hum],
   fun u => by
     have hfilt : Finset.univ.filter (fun v : Fin 8 => decide (u ≠ v ∧ v ≠ m.1 u) = true) =
         (Finset.univ.erase u).erase (m.1 u) := by
       ext v; simp [ne_comm, and_comm]
     have hmne : m.1 u ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨m.2.2 u, Finset.mem_univ _⟩
     rw [hfilt, Finset.card_erase_of_mem hmne, Finset.card_erase_of_mem (Finset.mem_univ u),
         Finset.card_univ, Fintype.card_fin]⟩

/-- Action of `σ : Equiv.Perm (Fin 8)` on `PerfectMatching8` by conjugation. -/
def actPM8 (σ : Equiv.Perm (Fin 8)) (m : PerfectMatching8) : PerfectMatching8 :=
  ⟨fun u => σ.symm (m.1 (σ u)),
   fun u => by simp [m.2.1],
   fun u h => m.2.2 (σ u) (by have := congr_arg σ h; simpa using this)⟩

theorem complementMatching8_act (σ : Equiv.Perm (Fin 8)) (m : PerfectMatching8) :
    complementMatching8 (actPM8 σ m) = actEven σ (complementMatching8 m) := by
  apply Subtype.ext; funext u v
  change decide (u ≠ v ∧ v ≠ σ.symm (m.1 (σ u))) = decide (σ u ≠ σ v ∧ σ v ≠ m.1 (σ u))
  have h1 : (u ≠ v) ↔ (σ u ≠ σ v) := σ.injective.ne_iff.symm
  have h2 : (v ≠ σ.symm (m.1 (σ u))) ↔ (σ v ≠ m.1 (σ u)) := by
    constructor
    · intro h hEq; apply h; rw [← hEq]; simp
    · intro h hEq; apply h; rw [hEq]; simp
  rw [decide_eq_decide]
  exact and_congr h1 h2

/-- Every `m : PerfectMatching8` is conjugate to `stdMate8`. -/
theorem exists_perm_stdMate8 (m : PerfectMatching8) :
    ∃ σ : Equiv.Perm (Fin 8), actPM8 σ m = stdMate8 := by
  -- Extract 4 disjoint pairs (a0, b0), (a1, b1), (a2, b2), (a3, b3)
  let a0 : Fin 8 := 0
  let b0 : Fin 8 := m.1 a0
  have hb0a0 : b0 ≠ a0 := m.2.2 a0
  let S1 : Finset (Fin 8) := Finset.univ \ {a0, b0}
  have hS1ne : S1.Nonempty := by
    apply Finset.card_pos.mp
    have hsub : ({a0, b0} : Finset (Fin 8)) ⊆ Finset.univ := Finset.subset_univ _
    have hadd := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 8)) {a0, b0}
    rw [Finset.inter_eq_right.mpr hsub, Finset.card_pair hb0a0.symm, Finset.card_univ, Fintype.card_fin] at hadd
    change S1.card + 2 = 8 at hadd
    omega
  obtain ⟨a1, ha1⟩ := hS1ne
  let b1 : Fin 8 := m.1 a1
  have hclosed : ∀ S : Finset (Fin 8), (∀ x ∈ S, m.1 x ∈ S) → ∀ x ∉ S, m.1 x ∉ S := fun S hS x hx hm =>
    hx (m.2.1 x ▸ hS (m.1 x) hm)
  have h0_cl : ∀ x ∈ ({a0, b0} : Finset (Fin 8)), m.1 x ∈ ({a0, b0} : Finset (Fin 8)) := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · simp [b0]
    · rw [Finset.mem_singleton.mp hx']; simp [b0, m.2.1]
  have ha1_not0 : a1 ∉ ({a0, b0} : Finset (Fin 8)) := (Finset.mem_sdiff.mp ha1).2
  have hb1_not0 : b1 ∉ ({a0, b0} : Finset (Fin 8)) := hclosed _ h0_cl a1 ha1_not0
  have hb1a1 : b1 ≠ a1 := m.2.2 a1
  let U1 : Finset (Fin 8) := {a0, b0, a1, b1}
  have hU1card : U1.card = 4 := by
    have hne : b1 ∉ ({a0, b0, a1} : Finset (Fin 8)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hb1_not0 (by simp [h]), fun h => hb1_not0 (by simp [h]), hb1a1⟩
    have hne' : a1 ∉ ({a0, b0} : Finset (Fin 8)) := ha1_not0
    have : U1 = insert b1 (insert a1 {a0, b0}) := by ext x; simp [U1]; tauto
    rw [this, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hne', Finset.card_pair hb0a0.symm]
    intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact hb1a1 h
    · exact hb1_not0 (by simp [h])
    · exact hb1_not0 (by simp [h])
  have h1_cl : ∀ x ∈ U1, m.1 x ∈ U1 := by
    intro x hx; simp only [U1, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · right; left; rfl
    · left; exact m.2.1 a0
    · right; right; right; rfl
    · right; right; left; exact m.2.1 a1
  let S2 : Finset (Fin 8) := Finset.univ \ U1
  have hS2ne : S2.Nonempty := by
    apply Finset.card_pos.mp
    have hadd := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 8)) U1
    rw [Finset.inter_eq_right.mpr (Finset.subset_univ _), hU1card, Finset.card_univ, Fintype.card_fin] at hadd
    change S2.card + 4 = 8 at hadd
    omega
  obtain ⟨a2, ha2⟩ := hS2ne
  let b2 : Fin 8 := m.1 a2
  have ha2_not1 : a2 ∉ U1 := (Finset.mem_sdiff.mp ha2).2
  have hb2_not1 : b2 ∉ U1 := hclosed _ h1_cl a2 ha2_not1
  have hb2a2 : b2 ≠ a2 := m.2.2 a2
  let U2 : Finset (Fin 8) := insert b2 (insert a2 U1)
  have hU2card : U2.card = 6 := by
    have hb2_not : b2 ∉ insert a2 U1 := by simp [hb2a2, hb2_not1]
    rw [Finset.card_insert_of_notMem hb2_not, Finset.card_insert_of_notMem ha2_not1, hU1card]
  have h2_cl : ∀ x ∈ U2, m.1 x ∈ U2 := by
    intro x hx; simp only [U2, Finset.mem_insert] at hx ⊢
    rcases hx with rfl | rfl | hx1
    · right; left; exact m.2.1 a2
    · left; rfl
    · right; right; exact h1_cl x hx1
  let S3 : Finset (Fin 8) := Finset.univ \ U2
  have hS3ne : S3.Nonempty := by
    apply Finset.card_pos.mp
    have hadd := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 8)) U2
    rw [Finset.inter_eq_right.mpr (Finset.subset_univ _), hU2card, Finset.card_univ, Fintype.card_fin] at hadd
    change S3.card + 6 = 8 at hadd
    omega
  obtain ⟨a3, ha3⟩ := hS3ne
  let b3 : Fin 8 := m.1 a3
  have ha3_not2 : a3 ∉ U2 := (Finset.mem_sdiff.mp ha3).2
  have hb3_not2 : b3 ∉ U2 := hclosed _ h2_cl a3 ha3_not2
  have hb3a3 : b3 ≠ a3 := m.2.2 a3
  let f : Fin 8 → Fin 8
    | ⟨0, _⟩ => a0
    | ⟨1, _⟩ => b0
    | ⟨2, _⟩ => a1
    | ⟨3, _⟩ => b1
    | ⟨4, _⟩ => a2
    | ⟨5, _⟩ => b2
    | ⟨6, _⟩ => a3
    | ⟨7, _⟩ => b3
  have hfinj : Function.Injective f := by
    intro x y hxy
    have ha1_ne : a1 ≠ a0 ∧ a1 ≠ b0 := by simp [Finset.mem_insert, Finset.mem_singleton] at ha1_not0; exact ha1_not0
    have hb1_ne : b1 ≠ a0 ∧ b1 ≠ b0 := by simp [Finset.mem_insert, Finset.mem_singleton] at hb1_not0; exact hb1_not0
    have ha2_ne : a2 ≠ a0 ∧ a2 ≠ b0 ∧ a2 ≠ a1 ∧ a2 ≠ b1 := by simp [U1] at ha2_not1; exact ha2_not1
    have hb2_ne : b2 ≠ a0 ∧ b2 ≠ b0 ∧ b2 ≠ a1 ∧ b2 ≠ b1 := by simp [U1] at hb2_not1; exact hb2_not1
    have ha3_ne : a3 ≠ b2 ∧ a3 ≠ a2 ∧ a3 ≠ a0 ∧ a3 ≠ b0 ∧ a3 ≠ a1 ∧ a3 ≠ b1 := by simp [U2, U1] at ha3_not2; exact ha3_not2
    have hb3_ne : b3 ≠ b2 ∧ b3 ≠ a2 ∧ b3 ≠ a0 ∧ b3 ≠ b0 ∧ b3 ≠ a1 ∧ b3 ≠ b1 := by simp [U2, U1] at hb3_not2; exact hb3_not2
    fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢ <;> first
      | exact absurd hxy hb0a0.symm | exact absurd hxy hb0a0
      | exact absurd hxy ha1_ne.1.symm | exact absurd hxy ha1_ne.1
      | exact absurd hxy ha1_ne.2.symm | exact absurd hxy ha1_ne.2
      | exact absurd hxy hb1_ne.1.symm | exact absurd hxy hb1_ne.1
      | exact absurd hxy hb1_ne.2.symm | exact absurd hxy hb1_ne.2
      | exact absurd hxy hb1a1.symm | exact absurd hxy hb1a1
      | exact absurd hxy ha2_ne.1.symm | exact absurd hxy ha2_ne.1
      | exact absurd hxy ha2_ne.2.1.symm | exact absurd hxy ha2_ne.2.1
      | exact absurd hxy ha2_ne.2.2.1.symm | exact absurd hxy ha2_ne.2.2.1
      | exact absurd hxy ha2_ne.2.2.2.symm | exact absurd hxy ha2_ne.2.2.2
      | exact absurd hxy hb2_ne.1.symm | exact absurd hxy hb2_ne.1
      | exact absurd hxy hb2_ne.2.1.symm | exact absurd hxy hb2_ne.2.1
      | exact absurd hxy hb2_ne.2.2.1.symm | exact absurd hxy hb2_ne.2.2.1
      | exact absurd hxy hb2_ne.2.2.2.symm | exact absurd hxy hb2_ne.2.2.2
      | exact absurd hxy hb2a2.symm | exact absurd hxy hb2a2
      | exact absurd hxy ha3_ne.1.symm | exact absurd hxy ha3_ne.1
      | exact absurd hxy ha3_ne.2.1.symm | exact absurd hxy ha3_ne.2.1
      | exact absurd hxy ha3_ne.2.2.1.symm | exact absurd hxy ha3_ne.2.2.1
      | exact absurd hxy ha3_ne.2.2.2.1.symm | exact absurd hxy ha3_ne.2.2.2.1
      | exact absurd hxy ha3_ne.2.2.2.2.1.symm | exact absurd hxy ha3_ne.2.2.2.2.1
      | exact absurd hxy ha3_ne.2.2.2.2.2.symm | exact absurd hxy ha3_ne.2.2.2.2.2
      | exact absurd hxy hb3_ne.1.symm | exact absurd hxy hb3_ne.1
      | exact absurd hxy hb3_ne.2.1.symm | exact absurd hxy hb3_ne.2.1
      | exact absurd hxy hb3_ne.2.2.1.symm | exact absurd hxy hb3_ne.2.2.1
      | exact absurd hxy hb3_ne.2.2.2.1.symm | exact absurd hxy hb3_ne.2.2.2.1
      | exact absurd hxy hb3_ne.2.2.2.2.1.symm | exact absurd hxy hb3_ne.2.2.2.2.1
      | exact absurd hxy hb3_ne.2.2.2.2.2.symm | exact absurd hxy hb3_ne.2.2.2.2.2
      | exact absurd hxy hb3a3.symm | exact absurd hxy hb3a3
  let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hstd : stdMate8.1 0 = 1 ∧ stdMate8.1 1 = 0 ∧ stdMate8.1 2 = 3 ∧ stdMate8.1 3 = 2 ∧
      stdMate8.1 4 = 5 ∧ stdMate8.1 5 = 4 ∧ stdMate8.1 6 = 7 ∧ stdMate8.1 7 = 6 := by decide
  refine ⟨σ, Subtype.ext (funext fun u => ?_)⟩
  apply σ.injective
  simp only [actPM8, Equiv.apply_symm_apply]
  fin_cases u <;> simp [σ, f, hstd, b0, b1, b2, b3, m.2.1]

private def IsPMOn {α : Type*} (S : Finset α) (m : α → α) : Prop :=
  (∀ u ∈ S, m u ∈ S ∧ m (m u) = u ∧ m u ≠ u) ∧ (∀ u ∉ S, m u = u)

private theorem card_isPMOn {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    (k : ℕ) : ∀ (S : Finset α), S.card = 2 * k →
    @Fintype.card { m : α → α // IsPMOn S m } (by classical exact inferInstance) =
      ∏ i ∈ Finset.range k, (2 * i + 1) := by
  classical
  induction k with
  | zero =>
    intro S hcard
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS
    have e : { m : α → α // IsPMOn (∅ : Finset α) m } ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨id, fun _ hu => absurd hu (Finset.notMem_empty _), fun _ _ => rfl⟩
        left_inv := fun ⟨m, _, hout⟩ => Subtype.ext (funext fun u => (hout u (Finset.notMem_empty u)).symm)
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_unit, Finset.prod_range_zero]
  | succ k ih =>
    intro S hcard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let a : α := S.min' hSne
    have ha : a ∈ S := Finset.min'_mem S hSne
    let S' : Finset α := S.erase a
    have hS'card : S'.card = 2 * k + 1 := by
      rw [Finset.card_erase_of_mem ha]; omega
    let e : { m : α → α // IsPMOn S m } ≃
        (b : { b : α // b ∈ S' }) × { m' : α → α // IsPMOn (S'.erase b.1) m' } :=
      { toFun := fun ⟨m, hin, hout⟩ =>
          have hma := hin a ha
          have hbS' : m a ∈ S' := Finset.mem_erase.mpr ⟨hma.2.2, hma.1⟩
          let m' : α → α := fun u => if u = a ∨ u = m a then u else m u
          ⟨⟨m a, hbS'⟩, ⟨m',
            fun u hu => by
              have hne_b : u ≠ m a := (Finset.mem_erase.mp hu).1
              have huS' : u ∈ S' := (Finset.mem_erase.mp hu).2
              have hne_a : u ≠ a := (Finset.mem_erase.mp huS').1
              have huS : u ∈ S := (Finset.mem_erase.mp huS').2
              have hmu := hin u huS
              have hmu_ne_a : m u ≠ a := fun h => hne_b (by rw [← h, hmu.2.1])
              have hmu_ne_b : m u ≠ m a := fun h => hne_a (by rw [← hmu.2.1, h, hma.2.1])
              have hm'u : m' u = m u := by simp [m', hne_a, hne_b]
              have hm'mu : m' (m u) = m (m u) := by simp [m', hmu_ne_a, hmu_ne_b]
              refine ⟨?_, ?_, ?_⟩
              · rw [hm'u]; exact Finset.mem_erase.mpr ⟨hmu_ne_b, Finset.mem_erase.mpr ⟨hmu_ne_a, hmu.1⟩⟩
              · rw [hm'u, hm'mu, hmu.2.1]
              · rw [hm'u]; exact hmu.2.2,
            fun u hu => by
              by_cases hab : u = a ∨ u = m a
              · simp [m', hab]
              · have huS : u ∉ S := fun h => hu (Finset.mem_erase.mpr ⟨by tauto, Finset.mem_erase.mpr ⟨by tauto, h⟩⟩)
                have hm'u : m' u = m u := by simp [m', hab]
                rw [hm'u, hout u huS]⟩⟩
        invFun := fun ⟨⟨b, hb⟩, ⟨m', hin', hout'⟩⟩ =>
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
          let m : α → α := fun u => if u = a then b else if u = b then a else m' u
          ⟨m,
            fun u hu => by
              by_cases hua : u = a
              · subst hua
                have hma : m a = b := by simp [m]
                have hmb : m b = a := by simp [m, hba]
                exact ⟨hma ▸ hbS, by rw [hma, hmb], hma ▸ hba⟩
              · by_cases hub : u = b
                · rw [hub]
                  have hmb : m b = a := by simp [m, hba]
                  have hma : m a = b := by simp [m]
                  exact ⟨hmb ▸ ha, by rw [hmb, hma], hmb ▸ hba.symm⟩
                · have hu' : u ∈ S'.erase b := Finset.mem_erase.mpr ⟨hub, Finset.mem_erase.mpr ⟨hua, hu⟩⟩
                  have hmu' := hin' u hu'
                  have hm'b : m' u ≠ b := (Finset.mem_erase.mp hmu'.1).1
                  have hm'a : m' u ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hmu'.1).2).1
                  have hm'S : m' u ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hmu'.1).2).2
                  have hmu : m u = m' u := by simp [m, hua, hub]
                  refine ⟨hmu ▸ hm'S, ?_, hmu ▸ hmu'.2.2⟩
                  rw [hmu]; simp [m, hm'a, hm'b, hmu'.2.1],
            fun u hu => by
              have hua : u ≠ a := fun h => hu (h ▸ ha)
              have hub : u ≠ b := fun h => hu (h ▸ hbS)
              have hu' : u ∉ S'.erase b := fun h => hu (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
              simp [m, hua, hub, hout' u hu']⟩
        left_inv := fun ⟨m, hin, _⟩ => by
          apply Subtype.ext; funext u
          by_cases hua : u = a
          · subst hua; simp
          · by_cases hub : u = m a
            · subst hub; simp [hua, (hin a ha).2.1]
            · simp [hua, hub]
        right_inv := fun ⟨⟨b, hb⟩, ⟨m', hin', hout'⟩⟩ => by
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          refine Sigma.ext (Subtype.ext (by simp)) ?_
          refine (Subtype.heq_iff_coe_eq (fun _ => by simp)).mpr ?_
          funext u
          by_cases hua : u = a
          · subst hua
            have hu' : a ∉ S'.erase b := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
            simp [hout' a hu']
          · by_cases hub : u = b
            · rw [hub]
              have hu' : b ∉ S'.erase b := fun h => (Finset.mem_erase.mp h).1 rfl
              simp [hout' b hu']
            · simp [hua, hub] }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hconst : ∀ b : { b : α // b ∈ S' },
        @Fintype.card { m' : α → α // IsPMOn (S'.erase b.1) m' } (by classical exact inferInstance) =
        ∏ i ∈ Finset.range k, (2 * i + 1) := by
      intro b
      have hcard' : (S'.erase b.1).card = 2 * k := by rw [Finset.card_erase_of_mem b.2]; omega
      exact ih (S'.erase b.1) hcard'
    have hsum : ∑ b : { b : α // b ∈ S' },
        @Fintype.card { m' : α → α // IsPMOn (S'.erase b.1) m' } (by classical exact inferInstance) =
        S'.card * ∏ i ∈ Finset.range k, (2 * i + 1) := by
      rw [Finset.sum_congr rfl (fun b _ => hconst b), Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, smul_eq_mul]
    rw [hsum, hS'card, Finset.prod_range_succ, mul_comm]

/-- Exact count of perfect matchings on `Fin 8`: `7 * 5 * 3 * 1 = 105`. -/
theorem card_perfectMatching8 : Fintype.card PerfectMatching8 = 105 := by
  have heq : PerfectMatching8 ≃ { m : Fin 8 → Fin 8 // IsPMOn (Finset.univ : Finset (Fin 8)) m } :=
    { toFun := fun ⟨m, h1, h2⟩ =>
        ⟨m, fun u _ => ⟨Finset.mem_univ _, h1 u, h2 u⟩, fun u hu => absurd (Finset.mem_univ u) hu⟩
      invFun := fun ⟨m, h1, _⟩ =>
        ⟨m, fun u => (h1 u (Finset.mem_univ u)).2.1, fun u => (h1 u (Finset.mem_univ u)).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := @Fintype.card_congr _ _ _ (by classical exact inferInstance) heq
  rw [hc, card_isPMOn 4 (Finset.univ : Finset (Fin 8)) (by decide)]
  decide

/-- Octahedral graph `K_{2,2,2,2}` (`complementMatching8 stdMate8`) as a `Masks8`. -/
private def octaMask : Masks8 := ⟨252, 252, 243, 243, 207, 207, 63, 63⟩

private theorem octaMask_valid : isValidEven8 8 octaMask = true := rfl

private theorem octaMask_eq :
    evenOfMasks8 le_rfl octaMask octaMask_valid = complementMatching8 stdMate8 := by
  apply Subtype.ext; funext u v
  fin_cases u <;> fin_cases v <;> decide

/-- Orbit 1 on `octa`: `N+(0) = {2, 4, 6}` (transversal, orbit size 8). -/
private def octaFixedOut1 : Masks8 := ⟨84, 0, 0, 1, 0, 1, 0, 1⟩
private def octaFixedOutRem1 : Masks8 := ⟨0, 3, 3, 2, 3, 2, 3, 2⟩
private def octaFixedInRem1 : Masks8 := ⟨0, 3, 2, 3, 2, 3, 2, 3⟩
private def octaRestEdges : List (Nat × Nat) := (edgesOf8 8 octaMask).drop 6

/-- Orbit 2 on `octa`: `N+(0) = {2, 3, 4}` (pair-containing, orbit size 12). -/
private def octaFixedOut2 : Masks8 := ⟨28, 0, 0, 0, 0, 1, 1, 1⟩
private def octaFixedOutRem2 : Masks8 := ⟨0, 3, 3, 3, 3, 2, 2, 2⟩
private def octaFixedInRem2 : Masks8 := ⟨0, 3, 2, 2, 2, 3, 3, 3⟩

private theorem octaOrbit1_check :
    eulerCheck8 8 octaRestEdges octaFixedOut1 octaFixedOutRem1 octaFixedInRem1 = (6, 0) := rfl

private theorem octaOrbit2_check :
    eulerCheck8 8 octaRestEdges octaFixedOut2 octaFixedOutRem2 octaFixedInRem2 = (0, 0) := rfl

private theorem octa_eulerStateInv1 :
    EulerStateInv (evenOfMasks8 le_rfl octaMask octaMask_valid)
      octaRestEdges octaFixedOut1 octaFixedOutRem1 octaFixedInRem1 := by
  have h0 := eulerStateInv_of_valid le_rfl octaMask_valid
  have hEq : edgesOf8 8 octaMask = (0, 2) :: (0, 3) :: (0, 4) :: (0, 5) :: (0, 6) :: (0, 7) :: octaRestEdges := rfl
  rw [hEq] at h0
  have h1 := eulerStateInv_fixed_step le_rfl h0 0 2 (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
  have h2 := eulerStateInv_fixed_step le_rfl h1 3 0 (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide)
  have h3 := eulerStateInv_fixed_step le_rfl h2 0 4 (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
  have h4 := eulerStateInv_fixed_step le_rfl h3 5 0 (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide)
  have h5 := eulerStateInv_fixed_step le_rfl h4 0 6 (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
  have h6 := eulerStateInv_fixed_step le_rfl h5 7 0 (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide)
  exact h6

private theorem octa_eulerStateInv2 :
    EulerStateInv (evenOfMasks8 le_rfl octaMask octaMask_valid)
      octaRestEdges octaFixedOut2 octaFixedOutRem2 octaFixedInRem2 := by
  have h0 := eulerStateInv_of_valid le_rfl octaMask_valid
  have hEq : edgesOf8 8 octaMask = (0, 2) :: (0, 3) :: (0, 4) :: (0, 5) :: (0, 6) :: (0, 7) :: octaRestEdges := rfl
  rw [hEq] at h0
  have h1 := eulerStateInv_fixed_step le_rfl h0 0 2 (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
  have h2 := eulerStateInv_fixed_step le_rfl h1 0 3 (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
  have h3 := eulerStateInv_fixed_step le_rfl h2 0 4 (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide)
  have h4 := eulerStateInv_fixed_step le_rfl h3 5 0 (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide)
  have h5 := eulerStateInv_fixed_step le_rfl h4 6 0 (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide)
  have h6 := eulerStateInv_fixed_step le_rfl h5 7 0 (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide)
  exact h6

/-- Exact count of Seymour-tight Eulerian (`3`-regular) orientations of `octa` = `8 * 6 + 12 * 0 = 48`. -/
private theorem octa_tight_count :
    tightCountOfEven (complementMatching8 stdMate8) = 48 := by
  rw [← octaMask_eq]
  set A := evenOfMasks8 le_rfl octaMask octaMask_valid
  let nbr0 : Finset (Fin 8) := {2, 3, 4, 5, 6, 7}
  let S3 : Finset (Finset (Fin 8)) := Finset.powersetCard 3 nbr0
  let S1 : Finset (Fin 8) := {2, 4, 6}
  let S2 : Finset (Fin 8) := {2, 3, 4}
  let isTrans (S : Finset (Fin 8)) : Bool :=
    ((S ∩ {2, 3}).card == 1) && ((S ∩ {4, 5}).card == 1) && ((S ∩ {6, 7}).card == 1)
  let Strans := S3.filter (fun S => isTrans S = true)
  let Spair := S3.filter (fun S => isTrans S = false)
  have hcard_trans : Strans.card = 8 := by decide
  have hcard_pair : Spair.card = 12 := by decide
  have hAadj0 : ∀ x : Fin 8, A.1 0 x = decide (x ∈ nbr0) := fun x => by fin_cases x <;> decide
  -- Every transversal S maps to S1 via an explicit octa-automorphism fixing 0; every non-transversal maps to S2!
  have hmap_trans : ∀ S ∈ Strans, ∃ σ : Equiv.Perm (Fin 8),
      actEven σ A = A ∧ σ 0 = 0 ∧ (∀ x : Fin 8, x ∈ S1 ↔ σ x ∈ S) := by
    intro S hS
    have ⟨hS3, htr⟩ := Finset.mem_filter.mp hS
    simp only [isTrans, Bool.and_eq_true, beq_iff_eq] at htr
    rcases htr with ⟨⟨hc1, hc2⟩, hc3⟩
    let sw1 : Equiv.Perm (Fin 8) := if (2 : Fin 8) ∈ S then 1 else Equiv.swap 2 3
    let sw2 : Equiv.Perm (Fin 8) := if (4 : Fin 8) ∈ S then 1 else Equiv.swap 4 5
    let sw3 : Equiv.Perm (Fin 8) := if (6 : Fin 8) ∈ S then 1 else Equiv.swap 6 7
    let σ : Equiv.Perm (Fin 8) := sw1 * sw2 * sw3
    have hsw_pres : ∀ (τ : Equiv.Perm (Fin 8)), actPM8 τ stdMate8 = stdMate8 → actEven τ A = A := fun τ hτ => by
      have := complementMatching8_act τ stdMate8
      rw [hτ, ← octaMask_eq] at this; exact this.symm
    have hpm1 : actPM8 sw1 stdMate8 = stdMate8 := by
      dsimp only [sw1]; split_ifs <;> (apply Subtype.ext; funext u; fin_cases u <;> decide)
    have hpm2 : actPM8 sw2 stdMate8 = stdMate8 := by
      dsimp only [sw2]; split_ifs <;> (apply Subtype.ext; funext u; fin_cases u <;> decide)
    have hpm3 : actPM8 sw3 stdMate8 = stdMate8 := by
      dsimp only [sw3]; split_ifs <;> (apply Subtype.ext; funext u; fin_cases u <;> decide)
    have hAσ : actEven σ A = A := by
      simp only [σ, actEven_mul, hsw_pres sw1 hpm1, hsw_pres sw2 hpm2, hsw_pres sw3 hpm3]
    have hσ0 : σ 0 = 0 := by
      simp only [σ, Equiv.Perm.mul_apply, sw1, sw2, sw3]; split_ifs <;> decide
    have hpair_mem : ∀ a b : Fin 8, a ≠ b → (S ∩ {a, b}).card = 1 → (a ∈ S ↔ b ∉ S) := by
      intro a b hab hc
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · have hsub : ({a, b} : Finset (Fin 8)) ⊆ S ∩ {a, b} := by
          intro z hz; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz with rfl | rfl <;> simp [ha, hb]
        have := Finset.card_le_card hsub; rw [Finset.card_pair hab, hc] at this; omega
      · simp [ha, hb]
      · simp [ha, hb]
      · have hemp : S ∩ {a, b} = ∅ := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨hzS, rfl | rfl⟩ <;> [exact ha hzS; exact hb hzS]
        rw [hemp] at hc; simp at hc
    have h23 := hpair_mem 2 3 (by decide) hc1
    have h45 := hpair_mem 4 5 (by decide) hc2
    have h67 := hpair_mem 6 7 (by decide) hc3
    have h3 : (3 : Fin 8) ∈ S ↔ (2 : Fin 8) ∉ S :=
      ⟨fun h3 h2 => h23.mp h2 h3, fun h2 => by_contra fun h3 => h2 (h23.mpr h3)⟩
    have h5 : (5 : Fin 8) ∈ S ↔ (4 : Fin 8) ∉ S :=
      ⟨fun h5 h4 => h45.mp h4 h5, fun h4 => by_contra fun h5 => h4 (h45.mpr h5)⟩
    have h7 : (7 : Fin 8) ∈ S ↔ (6 : Fin 8) ∉ S :=
      ⟨fun h7 h6 => h67.mp h6 h7, fun h6 => by_contra fun h7 => h6 (h67.mpr h7)⟩
    have hSsub := (Finset.mem_powersetCard.mp hS3).1
    have h0n : (0 : Fin 8) ∉ S := fun h => by have := hSsub h; revert this; decide
    have h1n : (1 : Fin 8) ∉ S := fun h => by have := hSsub h; revert this; decide
    have hsw1_eq : ∀ z : Fin 8, sw1 z = if z = 2 then (if (2 : Fin 8) ∈ S then 2 else 3)
        else if z = 3 then (if (2 : Fin 8) ∈ S then 3 else 2) else z := fun z => by
      dsimp only [sw1]; by_cases h : (2 : Fin 8) ∈ S <;> (simp only [h, ↓reduceIte]; fin_cases z <;> decide)
    have hsw2_eq : ∀ z : Fin 8, sw2 z = if z = 4 then (if (4 : Fin 8) ∈ S then 4 else 5)
        else if z = 5 then (if (4 : Fin 8) ∈ S then 5 else 4) else z := fun z => by
      dsimp only [sw2]; by_cases h : (4 : Fin 8) ∈ S <;> (simp only [h, ↓reduceIte]; fin_cases z <;> decide)
    have hsw3_eq : ∀ z : Fin 8, sw3 z = if z = 6 then (if (6 : Fin 8) ∈ S then 6 else 7)
        else if z = 7 then (if (6 : Fin 8) ∈ S then 7 else 6) else z := fun z => by
      dsimp only [sw3]; by_cases h : (6 : Fin 8) ∈ S <;> (simp only [h, ↓reduceIte]; fin_cases z <;> decide)
    refine ⟨σ, hAσ, hσ0, fun x => ?_⟩
    fin_cases x
    · change (0 : Fin 8) ∈ S1 ↔ σ 0 ∈ S; simp [σ, hsw1_eq, hsw2_eq, hsw3_eq, S1, h0n]
    · change (1 : Fin 8) ∈ S1 ↔ σ 1 ∈ S; simp [σ, hsw1_eq, hsw2_eq, hsw3_eq, S1, h1n]
    · change (2 : Fin 8) ∈ S1 ↔ σ 2 ∈ S
      by_cases h2 : (2 : Fin 8) ∈ S <;> simp [σ, hsw1_eq, hsw2_eq, hsw3_eq, S1, h2, h3]
    · change (3 : Fin 8) ∈ S1 ↔ σ 3 ∈ S
      by_cases h2 : (2 : Fin 8) ∈ S <;> simp [σ, hsw1_eq, hsw2_eq, hsw3_eq, S1, h2, h3]
    · change (4 : Fin 8) ∈ S1 ↔ σ 4 ∈ S
      by_cases h4 : (4 : Fin 8) ∈ S <;> simp [σ, hsw1_eq, hsw2_eq, hsw3_eq, S1, h4, h5]
    · change (5 : Fin 8) ∈ S1 ↔ σ 5 ∈ S
      by_cases h4 : (4 : Fin 8) ∈ S <;> simp [σ, hsw1_eq, hsw2_eq, hsw3_eq, S1, h4, h5]
    · change (6 : Fin 8) ∈ S1 ↔ σ 6 ∈ S
      by_cases h6 : (6 : Fin 8) ∈ S <;> simp [σ, hsw1_eq, hsw2_eq, hsw3_eq, S1, h6, h7]
    · change (7 : Fin 8) ∈ S1 ↔ σ 7 ∈ S
      by_cases h6 : (6 : Fin 8) ∈ S <;> simp [σ, hsw1_eq, hsw2_eq, hsw3_eq, S1, h6, h7]
  have hmap_pair : ∀ S ∈ Spair, ∃ σ : Equiv.Perm (Fin 8),
      actEven σ A = A ∧ σ 0 = 0 ∧ (∀ x : Fin 8, x ∈ S2 ↔ σ x ∈ S) := by
    have hS_cases_all : ∀ S ∈ Spair, S = {2, 3, 4} ∨ S = {2, 3, 5} ∨ S = {2, 3, 6} ∨ S = {2, 3, 7} ∨
        S = {4, 5, 2} ∨ S = {4, 5, 3} ∨ S = {4, 5, 6} ∨ S = {4, 5, 7} ∨
        S = {6, 7, 2} ∨ S = {6, 7, 3} ∨ S = {6, 7, 4} ∨ S = {6, 7, 5} := by
      intro S hS
      have ⟨hS3, hnt⟩ := Finset.mem_filter.mp hS
      have ⟨hsub, hcard3⟩ := Finset.mem_powersetCard.mp hS3
      have hpart : S = (S ∩ {2, 3}) ∪ ((S ∩ {4, 5}) ∪ (S ∩ {6, 7})) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          have hxm := hsub hx
          simp only [nbr0, Finset.mem_insert, Finset.mem_singleton] at hxm
          rcases hxm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hx]
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hd1 : Disjoint (S ∩ {2, 3}) ((S ∩ {4, 5}) ∪ (S ∩ {6, 7})) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have h1 := (Finset.mem_inter.mp hx1).2
        simp only [Finset.mem_union, Finset.mem_inter] at hx2
        rcases hx2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> (revert h1 h2; fin_cases x <;> decide)
      have hd2 : Disjoint (S ∩ {4, 5}) (S ∩ {6, 7}) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have h1 := (Finset.mem_inter.mp hx1).2
        have h2 := (Finset.mem_inter.mp hx2).2
        revert h1 h2; fin_cases x <;> decide
      have hsum3 : (S ∩ {2, 3}).card + (S ∩ {4, 5}).card + (S ∩ {6, 7}).card = 3 := by
        have h := congr_arg Finset.card hpart
        rw [hcard3, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2] at h
        omega
      have hc1 : (S ∩ {2, 3}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
      have hc2 : (S ∩ {4, 5}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
      have hc3 : (S ∩ {6, 7}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
      have hnotall1 : ¬ ((S ∩ {2, 3}).card = 1 ∧ (S ∩ {4, 5}).card = 1 ∧ (S ∩ {6, 7}).card = 1) := by
        rintro ⟨e1, e2, e3⟩
        simp [isTrans, e1, e2, e3] at hnt
      have hpair_full : ∀ (a b : Fin 8), a ≠ b → (S ∩ {a, b}).card = 2 →
          ∃ c ∈ nbr0, c ≠ a ∧ c ≠ b ∧ S = {a, b, c} := by
        intro a b hab h2
        have hab_sub : ({a, b} : Finset (Fin 8)) ⊆ S := by
          have heq : S ∩ {a, b} = {a, b} :=
            Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h2, Finset.card_pair hab])
          exact heq ▸ Finset.inter_subset_left
        have hsdiff : (S \ {a, b}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hab_sub, hcard3, Finset.card_pair hab]
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hsdiff
        have hcmem : c ∈ S \ {a, b} := hc.symm ▸ Finset.mem_singleton_self c
        have ⟨hcS, hcnot⟩ := Finset.mem_sdiff.mp hcmem
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcnot
        refine ⟨c, hsub hcS, hcnot.1, hcnot.2, ?_⟩
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz
          by_cases hzab : z ∈ ({a, b} : Finset (Fin 8))
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hzab
            rcases hzab with rfl | rfl <;> simp
          · have : z ∈ S \ {a, b} := Finset.mem_sdiff.mpr ⟨hz, hzab⟩
            rw [hc, Finset.mem_singleton] at this
            simp [this]
        · rintro (rfl | rfl | rfl)
          · exact hab_sub (by simp)
          · exact hab_sub (by simp)
          · exact hcS
      have htwo : (S ∩ {2, 3}).card = 2 ∨ (S ∩ {4, 5}).card = 2 ∨ (S ∩ {6, 7}).card = 2 := by omega
      rcases htwo with h | h | h
      · obtain ⟨c, hc, hne2, hne3, rfl⟩ := hpair_full 2 3 (by decide) h
        simp only [nbr0, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hne2
        · exact absurd rfl hne3
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · obtain ⟨c, hc, hne4, hne5, rfl⟩ := hpair_full 4 5 (by decide) h
        simp only [nbr0, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact absurd rfl hne4
        · exact absurd rfl hne5
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · obtain ⟨c, hc, hne6, hne7, rfl⟩ := hpair_full 6 7 (by decide) h
        simp only [nbr0, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))
        · exact absurd rfl hne6
        · exact absurd rfl hne7
    intro S hS
    have hS_cases := hS_cases_all S hS
    have mkOcta : ∀ (p2 p3 p4 p5 p6 p7 : Fin 8),
        (let f : Fin 8 → Fin 8 := fun i =>
           match i.val with
           | 0 => 0 | 1 => 1 | 2 => p2 | 3 => p3 | 4 => p4 | 5 => p5 | 6 => p6 | _ => p7;
         (∀ u v, f u = f v → u = v) ∧
         (∀ u v, octaMask.adj (f u).val (f v).val = octaMask.adj u.val v.val) ∧
         (∀ x : Fin 8, x ∈ S2 ↔ f x ∈ S)) →
        ∃ σ : Equiv.Perm (Fin 8), actEven σ A = A ∧ σ 0 = 0 ∧ (∀ x : Fin 8, x ∈ S2 ↔ σ x ∈ S) := by
      intro p2 p3 p4 p5 p6 p7 ⟨hinj, hadj, hmem⟩
      let f : Fin 8 → Fin 8 := fun i =>
        match i.val with
        | 0 => 0 | 1 => 1 | 2 => p2 | 3 => p3 | 4 => p4 | 5 => p5 | 6 => p6 | _ => p7
      let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
      exact ⟨σ, Subtype.ext (funext fun u => funext fun v => hadj u v), rfl, hmem⟩
    rcases hS_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mkOcta 2 3 4 5 6 7 (by decide)
    · exact mkOcta 2 3 5 4 6 7 (by decide)
    · exact mkOcta 2 3 6 7 4 5 (by decide)
    · exact mkOcta 2 3 7 6 4 5 (by decide)
    · exact mkOcta 4 5 2 3 6 7 (by decide)
    · exact mkOcta 4 5 3 2 6 7 (by decide)
    · exact mkOcta 4 5 6 7 2 3 (by decide)
    · exact mkOcta 4 5 7 6 2 3 (by decide)
    · exact mkOcta 6 7 2 3 4 5 (by decide)
    · exact mkOcta 6 7 3 2 4 5 (by decide)
    · exact mkOcta 6 7 4 5 2 3 (by decide)
    · exact mkOcta 6 7 5 4 2 3 (by decide)
  -- Characterize ExtendsMask octaFixedOut1 / octaFixedOut2
  have hExt1 : ∀ M : OrientedMatrix 8, M.Orients A →
      (ExtendsMask octaFixedOut1 M ↔ M.toOrientedGraph.outNbr 0 = S1) := by
    intro M hOri
    constructor
    · intro hExt; ext x
      simp only [OrientedGraph.mem_outNbr, S1, Finset.mem_insert, Finset.mem_singleton]
      change M.1 0 x = true ↔ _
      fin_cases x
      · change M.1 0 0 = true ↔ _; rw [M.2.1 0]; decide
      · change M.1 0 1 = true ↔ _
        have h01 : A.1 0 1 = false := by decide
        have hor := hOri 0 1; rw [h01] at hor; simp only [Bool.or_eq_false_iff] at hor; rw [hor.1]; decide
      · exact ⟨fun _ => Or.inl rfl, fun _ => hExt 0 2 (by decide)⟩
      · change M.1 0 3 = true ↔ _
        have h30 : M.1 3 0 = true := hExt 3 0 (by decide); rw [M.2.2 3 0 h30]; decide
      · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hExt 0 4 (by decide)⟩
      · change M.1 0 5 = true ↔ _
        have h50 : M.1 5 0 = true := hExt 5 0 (by decide); rw [M.2.2 5 0 h50]; decide
      · exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => hExt 0 6 (by decide)⟩
      · change M.1 0 7 = true ↔ _
        have h70 : M.1 7 0 = true := hExt 7 0 (by decide); rw [M.2.2 7 0 h70]; decide
    · intro hOut u v huv
      have hcases : (u = 0 ∧ (v = 2 ∨ v = 4 ∨ v = 6)) ∨ (v = 0 ∧ (u = 3 ∨ u = 5 ∨ u = 7)) := by
        revert huv; fin_cases u <;> fin_cases v <;> decide
      rcases hcases with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
      · exact M.toOrientedGraph.mem_outNbr.mp (by rw [hOut]; decide)
      · exact M.toOrientedGraph.mem_outNbr.mp (by rw [hOut]; decide)
      · exact M.toOrientedGraph.mem_outNbr.mp (by rw [hOut]; decide)
      · have hnot : ¬ M.1 0 3 = true := fun h => by
          have : (3 : Fin 8) ∈ S1 := hOut ▸ M.toOrientedGraph.mem_outNbr.mpr h; revert this; decide
        have hor := hOri 0 3; rw [show A.1 0 3 = true by decide] at hor
        simp [Bool.eq_false_iff.mpr hnot] at hor; exact hor
      · have hnot : ¬ M.1 0 5 = true := fun h => by
          have : (5 : Fin 8) ∈ S1 := hOut ▸ M.toOrientedGraph.mem_outNbr.mpr h; revert this; decide
        have hor := hOri 0 5; rw [show A.1 0 5 = true by decide] at hor
        simp [Bool.eq_false_iff.mpr hnot] at hor; exact hor
      · have hnot : ¬ M.1 0 7 = true := fun h => by
          have : (7 : Fin 8) ∈ S1 := hOut ▸ M.toOrientedGraph.mem_outNbr.mpr h; revert this; decide
        have hor := hOri 0 7; rw [show A.1 0 7 = true by decide] at hor
        simp [Bool.eq_false_iff.mpr hnot] at hor; exact hor
  have hExt2 : ∀ M : OrientedMatrix 8, M.Orients A →
      (ExtendsMask octaFixedOut2 M ↔ M.toOrientedGraph.outNbr 0 = S2) := by
    intro M hOri
    constructor
    · intro hExt; ext x
      simp only [OrientedGraph.mem_outNbr, S2, Finset.mem_insert, Finset.mem_singleton]
      change M.1 0 x = true ↔ _
      fin_cases x
      · change M.1 0 0 = true ↔ _; rw [M.2.1 0]; decide
      · change M.1 0 1 = true ↔ _
        have h01 : A.1 0 1 = false := by decide
        have hor := hOri 0 1; rw [h01] at hor; simp only [Bool.or_eq_false_iff] at hor; rw [hor.1]; decide
      · exact ⟨fun _ => Or.inl rfl, fun _ => hExt 0 2 (by decide)⟩
      · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hExt 0 3 (by decide)⟩
      · exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => hExt 0 4 (by decide)⟩
      · change M.1 0 5 = true ↔ _
        have h50 : M.1 5 0 = true := hExt 5 0 (by decide); rw [M.2.2 5 0 h50]; decide
      · change M.1 0 6 = true ↔ _
        have h60 : M.1 6 0 = true := hExt 6 0 (by decide); rw [M.2.2 6 0 h60]; decide
      · change M.1 0 7 = true ↔ _
        have h70 : M.1 7 0 = true := hExt 7 0 (by decide); rw [M.2.2 7 0 h70]; decide
    · intro hOut u v huv
      have hcases : (u = 0 ∧ (v = 2 ∨ v = 3 ∨ v = 4)) ∨ (v = 0 ∧ (u = 5 ∨ u = 6 ∨ u = 7)) := by
        revert huv; fin_cases u <;> fin_cases v <;> decide
      rcases hcases with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
      · exact M.toOrientedGraph.mem_outNbr.mp (by rw [hOut]; decide)
      · exact M.toOrientedGraph.mem_outNbr.mp (by rw [hOut]; decide)
      · exact M.toOrientedGraph.mem_outNbr.mp (by rw [hOut]; decide)
      · have hnot : ¬ M.1 0 5 = true := fun h => by
          have : (5 : Fin 8) ∈ S2 := hOut ▸ M.toOrientedGraph.mem_outNbr.mpr h; revert this; decide
        have hor := hOri 0 5; rw [show A.1 0 5 = true by decide] at hor
        simp [Bool.eq_false_iff.mpr hnot] at hor; exact hor
      · have hnot : ¬ M.1 0 6 = true := fun h => by
          have : (6 : Fin 8) ∈ S2 := hOut ▸ M.toOrientedGraph.mem_outNbr.mpr h; revert this; decide
        have hor := hOri 0 6; rw [show A.1 0 6 = true by decide] at hor
        simp [Bool.eq_false_iff.mpr hnot] at hor; exact hor
      · have hnot : ¬ M.1 0 7 = true := fun h => by
          have : (7 : Fin 8) ∈ S2 := hOut ▸ M.toOrientedGraph.mem_outNbr.mpr h; revert this; decide
        have hor := hOri 0 7; rw [show A.1 0 7 = true by decide] at hor
        simp [Bool.eq_false_iff.mpr hnot] at hor; exact hor
  -- Fiber decomposition of tightCountOfEven A over S3 = Strans ⊔ Spair (polymorphic helper avoids concrete-8 Fintype unfolding)
  have hcard_nbr0 : nbr0.card = 2 * 3 := by decide
  have hsplitS3 : Finset.powersetCard 3 nbr0 = Strans ∪ Spair := by
    ext S; simp only [Strans, Spair, S3, Finset.mem_union, Finset.mem_filter]
    cases isTrans S <;> simp
  have hdisjS3 : Disjoint Strans Spair := by
    rw [Finset.disjoint_left]; intro S h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [h1'] at h2'; exact Bool.noConfusion h2'
  have hspec1 := (eulerCheck8_fixed_spec le_rfl octaMask_valid [] octaRestEdges octaFixedOut1 octaFixedOutRem1 octaFixedInRem1 octa_eulerStateInv1).1
  have hspec2 := (eulerCheck8_fixed_spec le_rfl octaMask_valid [] octaRestEdges octaFixedOut2 octaFixedOutRem2 octaFixedInRem2 octa_eulerStateInv2).1
  rw [octaOrbit1_check] at hspec1
  rw [octaOrbit2_check] at hspec2
  rw [tightCountOfEven_split_two A 0 nbr0 3 Strans Spair S1 S2 octaFixedOut1 octaFixedOut2 6 0
        hAadj0 hcard_nbr0 hsplitS3 hdisjS3 hExt1 hExt2 hmap_trans hmap_pair hspec1 hspec2,
      hcard_trans, hcard_pair]

/-- **Proposition `prop:convcensus` (Part 3a, Order $8$ $3$-Regular Converse Tightness):**
Every $3$-regular Seymour-tight oriented graph on $8$ vertices has a Seymour-tight converse
(direct corollary of `dense_regular_converse_seymourTight`, since $8 \le 2 \cdot 3 + 2$). -/
theorem converse_seymourTight_reg3_card_eight {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (h8 : Fintype.card V = 8)
    (hreg : D.IsRegular 3) (hT : D.IsSeymourTight) :
    D.converse.IsSeymourTight :=
  D.dense_regular_converse_seymourTight (by omega) hreg hT

/-- **Proposition `prop:convcensus` (Part 3b, Exact Order $8$ $3$-Regular Labeled Count = $5040$):**
There are exactly $5040$ labeled $3$-regular Seymour-tight oriented graphs on `Fin 8`. -/
theorem card_reg3TightMatrix_fin8 :
    Fintype.card (RegTightMatrix 8 3) = 5040 := by
  -- Every 3-regular oriented graph on Fin 8 has a unique non-neighbor mate m : PerfectMatching8!
  have huniqMate : ∀ M : OrientedMatrix 8, M.toOrientedGraph.IsRegular 3 →
      ∃! m : PerfectMatching8, M.Orients (complementMatching8 m) := by
    intro M hreg
    have hnon : ∀ u : Fin 8, (Finset.univ.filter (fun v : Fin 8 => v ≠ u ∧ M.1 u v = false ∧ M.1 v u = false)).card = 1 := by
      intro u
      have hdisj1 : Disjoint (M.toOrientedGraph.outNbr u) (M.toOrientedGraph.inNbr u) :=
        M.toOrientedGraph.disjoint_outNbr_inNbr u
      let N := Finset.univ.filter (fun v : Fin 8 => v ≠ u ∧ M.1 u v = false ∧ M.1 v u = false)
      have hdisj2 : Disjoint (M.toOrientedGraph.outNbr u ∪ M.toOrientedGraph.inNbr u) N := by
        rw [Finset.disjoint_left]; intro v hv hN
        have ⟨_, h1, h2⟩ := (Finset.mem_filter.mp hN).2
        rcases Finset.mem_union.mp hv with ho | hi
        · have : M.1 u v = true := M.toOrientedGraph.mem_outNbr.mp ho
          rw [h1] at this; exact Bool.noConfusion this
        · have : M.1 v u = true := M.toOrientedGraph.mem_inNbr.mp hi
          rw [h2] at this; exact Bool.noConfusion this
      have hunion : (M.toOrientedGraph.outNbr u ∪ M.toOrientedGraph.inNbr u) ∪ N = Finset.univ.erase u := by
        ext v; simp only [N, Finset.mem_union, OrientedGraph.mem_outNbr, OrientedGraph.mem_inNbr,
          Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
        change ((M.1 u v = true ∨ M.1 v u = true) ∨ v ≠ u ∧ M.1 u v = false ∧ M.1 v u = false) ↔ v ≠ u
        constructor
        · rintro ((ho | hi) | ⟨hne, _, _⟩)
          · exact fun h => M.toOrientedGraph.loopless u (h ▸ ho)
          · exact fun h => M.toOrientedGraph.loopless u (h ▸ hi)
          · exact hne
        · intro hne
          cases M.1 u v <;> cases M.1 v u <;> simp [hne]
      have htot : ((M.toOrientedGraph.outNbr u ∪ M.toOrientedGraph.inNbr u) ∪ N).card = 7 := by
        rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at htot
      have ⟨ho, hi⟩ := hreg u
      unfold OrientedGraph.outDeg at ho
      unfold OrientedGraph.inDeg at hi
      change N.card = 1
      omega
    let mateFn : Fin 8 → Fin 8 := fun u => (Finset.card_eq_one.mp (hnon u)).choose
    have hmate_spec : ∀ u : Fin 8,
        Finset.univ.filter (fun v : Fin 8 => v ≠ u ∧ M.1 u v = false ∧ M.1 v u = false) = {mateFn u} :=
      fun u => (Finset.card_eq_one.mp (hnon u)).choose_spec
    have hmate_mem : ∀ u : Fin 8, mateFn u ≠ u ∧ M.1 u (mateFn u) = false ∧ M.1 (mateFn u) u = false := fun u => by
      have : mateFn u ∈ Finset.univ.filter (fun v : Fin 8 => v ≠ u ∧ M.1 u v = false ∧ M.1 v u = false) :=
        (hmate_spec u).symm ▸ Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp this).2
    have hmate_invol : ∀ u : Fin 8, mateFn (mateFn u) = u := fun u => by
      have hu : u ∈ Finset.univ.filter (fun v : Fin 8 => v ≠ mateFn u ∧ M.1 (mateFn u) v = false ∧ M.1 v (mateFn u) = false) := by
        have ⟨h1, h2, h3⟩ := hmate_mem u
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm, h3, h2⟩
      rw [hmate_spec (mateFn u), Finset.mem_singleton] at hu
      exact hu.symm
    let m₀ : PerfectMatching8 := ⟨mateFn, hmate_invol, fun u => (hmate_mem u).1⟩
    refine ⟨m₀, ?_, ?_⟩
    · intro u v
      by_cases huv : u = v
      · subst huv; simp [M.2.1 u, complementMatching8]
      · by_cases hvm : v = mateFn u
        · subst hvm; simp [(hmate_mem u).2.1, (hmate_mem u).2.2, complementMatching8, m₀]
        · have hnot : v ∉ Finset.univ.filter (fun w : Fin 8 => w ≠ u ∧ M.1 u w = false ∧ M.1 w u = false) := by
            rw [hmate_spec u, Finset.mem_singleton]; exact hvm
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
          have hor : M.1 u v = true ∨ M.1 v u = true := by
            cases h1 : M.1 u v <;> cases h2 : M.1 v u
            · exact absurd h2 (hnot (Ne.symm huv) h1)
            · right; rfl
            · left; rfl
            · left; rfl
          rcases hor with h | h <;> simp [h, complementMatching8, m₀, huv, hvm]
    · intro m' hm'
      apply Subtype.ext; funext u
      have hmem' : m'.1 u ∈ Finset.univ.filter (fun v : Fin 8 => v ≠ u ∧ M.1 u v = false ∧ M.1 v u = false) := by
        have hor := hm' u (m'.1 u)
        simp [complementMatching8] at hor
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, m'.2.2 u, hor.1, hor.2⟩
      rw [hmate_spec u, Finset.mem_singleton] at hmem'
      exact hmem'
  -- Express RegTightMatrix 8 3 cardinality as a sum over m : PerfectMatching8 (polymorphic helper avoids concrete-8 Fintype unfolding)
  have hreg_of : ∀ (m : PerfectMatching8) (M : OrientedMatrix 8),
      M.Orients (complementMatching8 m) → M.toOrientedGraph.IsEulerian → M.toOrientedGraph.IsRegular 3 := by
    intro m M hOri hEul u
    have hdisj := M.toOrientedGraph.disjoint_outNbr_inNbr u
    have hunion : M.toOrientedGraph.outNbr u ∪ M.toOrientedGraph.inNbr u = (Finset.univ.erase u).erase (m.1 u) := by
      ext v
      simp only [Finset.mem_union, OrientedGraph.mem_outNbr, OrientedGraph.mem_inNbr,
        Finset.mem_erase, Finset.mem_univ, and_true]
      change (M.1 u v = true ∨ M.1 v u = true) ↔ v ≠ m.1 u ∧ v ≠ u
      have hor := hOri u v
      rw [← Bool.or_eq_true, hor]
      simp [complementMatching8, ne_comm, and_comm]
    have hmne : m.1 u ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨m.2.2 u, Finset.mem_univ _⟩
    have hsum : M.toOrientedGraph.outDeg u + M.toOrientedGraph.inDeg u = 6 := by
      unfold OrientedGraph.outDeg OrientedGraph.inDeg
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
          Finset.card_erase_of_mem hmne, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin]
    have heq := hEul u
    change M.toOrientedGraph.outDeg u = M.toOrientedGraph.inDeg u at heq
    exact ⟨by omega, by omega⟩
  have hconst : ∀ m : PerfectMatching8, tightCountOfEven (complementMatching8 m) = 48 := by
    intro m
    obtain ⟨σ, hσ⟩ := exists_perm_stdMate8 m
    rw [← octa_tight_count, ← hσ, complementMatching8_act, tightCountOfEven_actEven]
  exact card_regTightMatrix_eq_mul complementMatching8 stdMate8 huniqMate hreg_of hconst card_perfectMatching8

/-! ## Section 5: Master Theorem `prop_convcensus` -/

/-- **Proposition `prop:convcensus` (Complete Pure-Kernel Census of Converses):**
1. Every Eulerian Seymour-tight oriented graph on $1$ to $6$ vertices has a Seymour-tight
   converse, and there are exactly $1 + 1 + 2 + 3 + 5 + 9 = 21$ isomorphism classes.
2. Every Eulerian Seymour-tight oriented graph on $7$ vertices has a Seymour-tight converse,
   and there are exactly $7959$ labeled ones on `Fin 7`.
3. Every $3$-regular Seymour-tight oriented graph on $8$ vertices has a Seymour-tight converse,
   and there are exactly $5040$ labeled ones on `Fin 8`. -/
theorem prop_convcensus :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj],
      1 ≤ Fintype.card V → Fintype.card V ≤ 6 → D.IsEulerian → D.IsSeymourTight →
      D.converse.IsSeymourTight) ∧
    (Nonempty (EulerTightClasses 1 ≃ Fin 1) ∧
     Nonempty (EulerTightClasses 2 ≃ Fin 1) ∧
     Nonempty (EulerTightClasses 3 ≃ Fin 2) ∧
     Nonempty (EulerTightClasses 4 ≃ Fin 3) ∧
     Nonempty (EulerTightClasses 5 ≃ Fin 5) ∧
     Nonempty (EulerTightClasses 6 ≃ Fin 9) ∧
     (1 + 1 + 2 + 3 + 5 + 9 = 21)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj],
      Fintype.card V = 7 → D.IsEulerian → D.IsSeymourTight →
      D.converse.IsSeymourTight) ∧
    (Fintype.card (EulerTightMatrix 7) = 7959) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj],
      Fintype.card V = 8 → D.IsRegular 3 → D.IsSeymourTight →
      D.converse.IsSeymourTight) ∧
    (Fintype.card (RegTightMatrix 8 3) = 5040) :=
  ⟨fun D _ h1 h6 hE hT => converse_seymourTight_eulerian_card_le_six D h1 h6 hE hT,
   eulerTightClasses_equiv_le_six,
   fun D _ h7 hE hT => converse_seymourTight_eulerian_card_seven D h7 hE hT,
   card_eulerTightMatrix_fin7,
   fun D _ h8 hreg hT => converse_seymourTight_reg3_card_eight D h8 hreg hT,
   card_reg3TightMatrix_fin8⟩

end SeymourSNC
