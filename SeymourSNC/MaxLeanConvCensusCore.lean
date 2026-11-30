/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import SeymourSNC.Basic
public import SeymourSNC.ConverseAndCirculants
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic
import SeymourSNC.MaxLeanOriented6Cert

/-!
# Max Lean Hardening (Part 5a): Pure-Kernel Bitmask & Orbit-Stabilizer Engine for `prop:convcensus`

Provides the general pure-kernel infrastructure (`0 sorry`, `0 native_decide`, standard 3 axioms
only) backing the complete proof of Proposition `prop:convcensus` in `MaxLeanConvCensus.lean`:

1. **`Masks8`:** Eight-row bitmask representation of graphs on `Fin n` (`n ≤ 8`), with fast
   popcount (`pop8`), second-neighborhood tightness (`isTight8`), converse (`converse8`), and
   bit-level soundness lemmas.
2. **`OrientedMatrix n` & `EvenMatrix n`:** Canonical `Bool`-matrix encodings of labeled oriented
   graphs and labeled even undirected graphs on `Fin n`, with exact cardinality
   `Fintype.card (EvenMatrix (m + 1)) = 2 ^ (m * (m - 1) / 2)` (`card_evenMatrix`).
3. **Orbit-Stabilizer Partition (`evenMatrix_orbit_partition`):** Given pairwise non-isomorphic
   representatives whose orbit sizes `n! / |Aut|` sum to `Fintype.card (EvenMatrix n)`, proves
   their orbits partition `EvenMatrix n` and yields exact weighted sums for any iso-invariant count.
4. **Isomorphism Invariants (`evenSig8`, `dirSig8`):** Single-integer sum-of-cubes degree/triangle
   signatures separating all even graphs (`n ≤ 7`) and all 21 Eulerian tight oriented classes
   (`n ≤ 6`) in one equality check.
5. **Exact Backtracking Automorphism Counter (`countSymIso8`):** Proved equal to the exact
   stabilizer cardinality `(Finset.univ.filter (fun σ => actEven σ A = A)).card`.
6. **Exact Backtracking Eulerian Orientation Counter (`eulerCheck8`) & Directed Iso Checker
   (`checkDirIsoPerm`, `eulerCovers8`):** Exact enumeration of all Eulerian orientations of an
   even graph (with optional pre-fixed arcs for `K_7` and `octa` symmetry reduction).
-/

@[expose] public section

namespace SeymourSNC

open Finset OrientedGraph

/-! ## Section 1: `Masks8` Bitmask Primitives and Soundness -/

/-- Eight-row bitmask table for graphs on `Fin n` with `n ≤ 8`. -/
structure Masks8 where
  m0 : Nat
  m1 : Nat
  m2 : Nat
  m3 : Nat
  m4 : Nat
  m5 : Nat
  m6 : Nat
  m7 : Nat
  deriving DecidableEq

namespace Masks8

/-- All-zero 8-row bitmask table. -/
def zero : Masks8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Row lookup (`0` out of range). -/
def get (g : Masks8) : Nat → Nat
  | 0 => g.m0
  | 1 => g.m1
  | 2 => g.m2
  | 3 => g.m3
  | 4 => g.m4
  | 5 => g.m5
  | 6 => g.m6
  | 7 => g.m7
  | _ => 0

/-- Row update. -/
def set (g : Masks8) (i v : Nat) : Masks8 :=
  match i with
  | 0 => { g with m0 := v }
  | 1 => { g with m1 := v }
  | 2 => { g with m2 := v }
  | 3 => { g with m3 := v }
  | 4 => { g with m4 := v }
  | 5 => { g with m5 := v }
  | 6 => { g with m6 := v }
  | 7 => { g with m7 := v }
  | _ => g

/-- Fast power of 2 for `k < 8` without `Nat.shiftLeft`/`brecOn`. -/
def pow2_8 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8
  | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | k => 2 ^ k

theorem pow2_8_eq (k : Nat) : pow2_8 k = 2 ^ k := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => rfl

/-- Fast bit test via native `Nat.div`/`Nat.mod` (zero `Nat.bitwise`). -/
def bit8 (x k : Nat) : Bool := (x / pow2_8 k) % 2 == 1

theorem bit8_eq_testBit (x k : Nat) : bit8 x k = x.testBit k := by
  unfold bit8
  rw [pow2_8_eq, Nat.testBit_eq_decide_div_mod_eq]
  cases h : (x / 2 ^ k) % 2 == 1 <;> simp_all

@[simp]
theorem bit8_zero (k : Nat) : bit8 0 k = false := by
  rw [bit8_eq_testBit]; simp

theorem testBit_add_pow2_of_false : ∀ (v r w : Nat), r.testBit v = false →
    (r + 2 ^ v).testBit w = (r.testBit w || decide (w = v))
  | 0, r, w, hv => by
    have hr0 : r % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one r with h | h
      · exact h
      · rw [Nat.testBit_zero, h] at hv; exact Bool.noConfusion hv
    cases w with
    | zero =>
      rw [Nat.pow_zero, Nat.testBit_zero, Nat.testBit_zero]
      simp only [decide_true, Bool.or_true]
      rw [show (r + 1) % 2 = 1 by omega]; rfl
    | succ w =>
      rw [Nat.pow_zero, Nat.testBit_succ, Nat.testBit_succ]
      simp only [Nat.succ_ne_zero, decide_false, Bool.or_false]
      rw [show (r + 1) / 2 = r / 2 by omega]
  | v + 1, r, w, hv => by
    rw [Nat.testBit_succ] at hv
    cases w with
    | zero =>
      rw [Nat.pow_succ, Nat.testBit_zero, Nat.testBit_zero]
      simp only [Nat.zero_ne_add_one, decide_false, Bool.or_false]
      rw [show (r + 2 ^ v * 2) % 2 = r % 2 by omega]
    | succ w =>
      rw [Nat.pow_succ, Nat.testBit_succ, Nat.testBit_succ]
      rw [show (r + 2 ^ v * 2) / 2 = r / 2 + 2 ^ v by omega]
      simpa [Nat.succ.injEq] using testBit_add_pow2_of_false v (r / 2) w hv

/-- Adjacency bit `(u, v)` (pure `Nat.div`/`Nat.mod`, zero `Nat.bitwise`). -/
def adj (g : Masks8) (u v : Nat) : Bool := bit8 (g.get u) v

theorem adj_eq_testBit (g : Masks8) (u v : Nat) : g.adj u v = (g.get u).testBit v :=
  bit8_eq_testBit (g.get u) v

/-- Set bit `v` in row `u` (pure arithmetic, zero `Nat.bitwise`). -/
def setBit (g : Masks8) (u v : Nat) : Masks8 :=
  let r := g.get u
  g.set u (if bit8 r v then r else r + pow2_8 v)

/-- Decrement row `u` by `1` (used for remaining-degree tables). -/
def dec (g : Masks8) (u : Nat) : Masks8 := g.set u (g.get u - 1)

theorem get_ge8 (g : Masks8) {i : Nat} (hi : 8 ≤ i) : g.get i = 0 := by
  cases i with
  | zero => omega
  | succ i => cases i with
    | zero => omega
    | succ i => cases i with
      | zero => omega
      | succ i => cases i with
        | zero => omega
        | succ i => cases i with
          | zero => omega
          | succ i => cases i with
            | zero => omega
            | succ i => cases i with
              | zero => omega
              | succ i => cases i with
                | zero => omega
                | succ _ => rfl

theorem get_set (g : Masks8) {i j : Nat} (hi : i < 8) (v : Nat) :
    (g.set i v).get j = if j = i then v else g.get j := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (cases j with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ j => cases j with
        | zero => rfl
        | succ j => cases j with
          | zero => rfl
          | succ j => cases j with
            | zero => rfl
            | succ j => cases j with
              | zero => rfl
              | succ j => cases j with
                | zero => rfl
                | succ j => cases j with
                  | zero => rfl
                  | succ j => simp [get])

theorem adj_setBit (g : Masks8) {a b u v : Nat} (ha : a < 8) :
    (g.setBit a b).adj u v = (g.adj u v || (decide (u = a) && decide (v = b))) := by
  rw [adj_eq_testBit, adj_eq_testBit]
  unfold setBit
  rw [get_set g ha]
  by_cases hua : u = a
  · subst hua
    simp only [↓reduceIte, decide_true, Bool.true_and, bit8_eq_testBit, pow2_8_eq]
    cases hb : (g.get u).testBit b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact testBit_add_pow2_of_false b (g.get u) v hb
    · simp only [↓reduceIte]
      by_cases hvb : v = b
      · subst hvb; simp [hb]
      · simp [hvb]
  · simp [hua]

private theorem mod2_div_pow2_eq_ite (x k : Nat) :
    (x / 2 ^ k) % 2 = if x.testBit k = true then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  by_cases h1 : (x / 2 ^ k) % 2 = 1
  · simp [h1]
  · have h0 : (x / 2 ^ k) % 2 = 0 := by omega
    simp [h0]

/-- Popcount of the low 8 bits of `x` (pure `Nat.div`/`Nat.mod`, zero `Nat.bitwise`). -/
def pop8 (x : Nat) : Nat :=
  (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2) +
  ((x / 16) % 2) + ((x / 32) % 2) + ((x / 64) % 2) + ((x / 128) % 2)

/-- Popcount of the low 8 bits of `x &&& y` (pure `Nat.div`/`Nat.mod`, zero `Nat.bitwise`). -/
def popAnd8 (x y : Nat) : Nat :=
  (x % 2) * (y % 2) + ((x / 2) % 2) * ((y / 2) % 2) +
  ((x / 4) % 2) * ((y / 4) % 2) + ((x / 8) % 2) * ((y / 8) % 2) +
  ((x / 16) % 2) * ((y / 16) % 2) + ((x / 32) % 2) * ((y / 32) % 2) +
  ((x / 64) % 2) * ((y / 64) % 2) + ((x / 128) % 2) * ((y / 128) % 2)

private theorem popAnd8_eq_pop8_and (x y : Nat) : popAnd8 x y = pop8 (x &&& y) := by
  have step : ∀ k : Nat, ((x / 2 ^ k) % 2) * ((y / 2 ^ k) % 2) = (((x &&& y) / 2 ^ k) % 2) := by
    intro k
    rw [mod2_div_pow2_eq_ite x k, mod2_div_pow2_eq_ite y k, mod2_div_pow2_eq_ite (x &&& y) k, Nat.testBit_and]
    cases x.testBit k <;> cases y.testBit k <;> rfl
  have s0 := step 0; have s1 := step 1; have s2 := step 2; have s3 := step 3
  have s4 := step 4; have s5 := step 5; have s6 := step 6; have s7 := step 7
  simp only [Nat.pow_zero, Nat.div_one, show (2 : Nat) ^ 1 = 2 by rfl, show (2 : Nat) ^ 2 = 4 by rfl,
    show (2 : Nat) ^ 3 = 8 by rfl, show (2 : Nat) ^ 4 = 16 by rfl, show (2 : Nat) ^ 5 = 32 by rfl,
    show (2 : Nat) ^ 6 = 64 by rfl, show (2 : Nat) ^ 7 = 128 by rfl] at s0 s1 s2 s3 s4 s5 s6 s7
  unfold popAnd8 pop8
  omega

theorem pop8_eq_sum_fin8 (x : Nat) :
    pop8 x = ∑ i : Fin 8, if x.testBit i.val then 1 else 0 := by
  have s0 := mod2_div_pow2_eq_ite x 0; have s1 := mod2_div_pow2_eq_ite x 1
  have s2 := mod2_div_pow2_eq_ite x 2; have s3 := mod2_div_pow2_eq_ite x 3
  have s4 := mod2_div_pow2_eq_ite x 4; have s5 := mod2_div_pow2_eq_ite x 5
  have s6 := mod2_div_pow2_eq_ite x 6; have s7 := mod2_div_pow2_eq_ite x 7
  simp only [Nat.pow_zero, Nat.div_one, show (2 : Nat) ^ 1 = 2 by rfl, show (2 : Nat) ^ 2 = 4 by rfl,
    show (2 : Nat) ^ 3 = 8 by rfl, show (2 : Nat) ^ 4 = 16 by rfl, show (2 : Nat) ^ 5 = 32 by rfl,
    show (2 : Nat) ^ 6 = 64 by rfl, show (2 : Nat) ^ 7 = 128 by rfl] at s0 s1 s2 s3 s4 s5 s6 s7
  simp only [pop8, Fin.sum_univ_eight]
  change (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2) +
    ((x / 16) % 2) + ((x / 32) % 2) + ((x / 64) % 2) + ((x / 128) % 2) =
    (if x.testBit 0 = true then 1 else 0) + (if x.testBit 1 = true then 1 else 0) +
    (if x.testBit 2 = true then 1 else 0) + (if x.testBit 3 = true then 1 else 0) +
    (if x.testBit 4 = true then 1 else 0) + (if x.testBit 5 = true then 1 else 0) +
    (if x.testBit 6 = true then 1 else 0) + (if x.testBit 7 = true then 1 else 0)
  omega

theorem pop8_eq_card {n : ℕ} (hn : n ≤ 8) {x : Nat}
    (hx : ∀ j, n ≤ j → j < 8 → x.testBit j = false) :
    pop8 x = (Finset.univ.filter (fun i : Fin n => x.testBit i.val = true)).card := by
  rw [pop8_eq_sum_fin8, Finset.card_filter]
  have hsplit : ∑ i : Fin 8, (if x.testBit i.val then 1 else 0) =
      ∑ i ∈ (Finset.univ : Finset (Fin 8)).filter (fun i => i.val < n),
        (if x.testBit i.val then 1 else 0) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hnot
    have hge : n ≤ i.val := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot; exact hnot
    simp [hx i.val hge i.isLt]
  rw [hsplit]
  symm
  apply Finset.sum_nbij (fun (i : Fin n) => (⟨i.val, by omega⟩ : Fin 8))
  · intro i _; simp
  · intro a _ b _ h; exact Fin.ext (by simpa using congr_arg Fin.val h)
  · intro y hy
    have hyn : y.val < n := (Finset.mem_filter.mp hy).2
    exact ⟨⟨y.val, hyn⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

theorem pop8_get_eq_card {n : ℕ} (hn : n ≤ 8) {g : Masks8} {u : Nat}
    (hg : ∀ j, n ≤ j → j < 8 → g.adj u j = false) :
    pop8 (g.get u) = (Finset.univ.filter (fun i : Fin n => g.adj u i.val = true)).card := by
  rw [pop8_eq_card hn (fun j hj hj8 => by rw [← adj_eq_testBit]; exact hg j hj hj8)]
  apply congr_arg Finset.card; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, adj_eq_testBit]

/-- Bounded universal quantifier over `0 ≤ i < n`. -/
def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allLt k p

theorem allLt_eq_true (p : Nat → Bool) :
    ∀ n : Nat, allLt n p = true ↔ ∀ i < n, p i = true
  | 0 => by simp [allLt]
  | k + 1 => by
    simp only [allLt, Bool.and_eq_true, allLt_eq_true p k]
    constructor
    · rintro ⟨hk, hlt⟩ i hi
      by_cases h : i = k
      · exact h ▸ hk
      · exact hlt i (by omega)
    · intro hall
      exact ⟨hall k (by omega), fun i hi => hall i (by omega)⟩

/-- Bounded sum over `0 ≤ i < n`. -/
def sumLt : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumLt k f + f k

theorem sumLt_eq_sum_fin (f : Nat → Nat) :
    ∀ n : Nat, sumLt n f = ∑ i : Fin n, f i.val
  | 0 => by simp [sumLt]
  | k + 1 => by
    rw [sumLt, sumLt_eq_sum_fin f k, Fin.sum_univ_castSucc]; rfl

/-- Direct two-hop reachability test `∃ u < 8, outM[u] ∧ g[u][w]` (zero `Nat.bitwise`). -/
def hasTwoHop8 (g : Masks8) (outM w : Nat) : Bool :=
  (bit8 outM 0 && bit8 g.m0 w) || (bit8 outM 1 && bit8 g.m1 w) ||
  (bit8 outM 2 && bit8 g.m2 w) || (bit8 outM 3 && bit8 g.m3 w) ||
  (bit8 outM 4 && bit8 g.m4 w) || (bit8 outM 5 && bit8 g.m5 w) ||
  (bit8 outM 6 && bit8 g.m6 w) || (bit8 outM 7 && bit8 g.m7 w)

theorem hasTwoHop8_eq_true (g : Masks8) (outM w : Nat) :
    hasTwoHop8 g outM w = true ↔
      ∃ u : Fin 8, outM.testBit u.val = true ∧ g.adj u.val w = true := by
  unfold hasTwoHop8
  simp only [Bool.or_eq_true, Bool.and_eq_true, bit8_eq_testBit, adj_eq_testBit]
  constructor
  · rintro (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
    · exact ⟨2, h2⟩
    · exact ⟨3, h3⟩
    · exact ⟨4, h4⟩
    · exact ⟨5, h5⟩
    · exact ⟨6, h6⟩
    · exact ⟨7, h7⟩
  · rintro ⟨u, hu, hgw⟩
    fin_cases u
    · left; left; left; left; left; left; left; exact ⟨hu, hgw⟩
    · left; left; left; left; left; left; right; exact ⟨hu, hgw⟩
    · left; left; left; left; left; right; exact ⟨hu, hgw⟩
    · left; left; left; left; right; exact ⟨hu, hgw⟩
    · left; left; left; right; exact ⟨hu, hgw⟩
    · left; left; right; exact ⟨hu, hgw⟩
    · left; right; exact ⟨hu, hgw⟩
    · right; exact ⟨hu, hgw⟩

/-- Whether `w` lies in the second out-neighborhood of `v` in `g` (zero `Nat.bitwise`). -/
def secBit8 (g : Masks8) (v w : Nat) : Bool :=
  let ov := g.get v
  !(w == v) && !bit8 ov w && hasTwoHop8 g ov w

/-- Second out-neighborhood bitmask of vertex `v` in `g` (Horner arithmetic, zero `Nat.bitwise`). -/
def secMask8 (g : Masks8) (v : Nat) : Nat :=
  (if secBit8 g v 0 then 1 else 0) + 2 * (
  (if secBit8 g v 1 then 1 else 0) + 2 * (
  (if secBit8 g v 2 then 1 else 0) + 2 * (
  (if secBit8 g v 3 then 1 else 0) + 2 * (
  (if secBit8 g v 4 then 1 else 0) + 2 * (
  (if secBit8 g v 5 then 1 else 0) + 2 * (
  (if secBit8 g v 6 then 1 else 0) + 2 * (
  (if secBit8 g v 7 then 1 else 0) + 2 * 0)))))))

private theorem testBit_bit_add_two_mul_zero' (c : Bool) (r : Nat) :
    ((if c = true then 1 else 0) + 2 * r).testBit 0 = c := by
  rw [Nat.testBit_zero]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [show (2 * r) % 2 = 0 by omega]; rfl
  · simp only [↓reduceIte]
    rw [show (1 + 2 * r) % 2 = 1 by omega]; rfl

private theorem testBit_bit_add_two_mul_succ' (c : Bool) (r k : Nat) :
    ((if c = true then 1 else 0) + 2 * r).testBit (k + 1) = r.testBit k := by
  rw [Nat.testBit_succ]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [show (2 * r) / 2 = r by omega]
  · simp only [↓reduceIte]
    rw [show (1 + 2 * r) / 2 = r by omega]

theorem secMask8_testBit (g : Masks8) {v w : Nat} (hw : w < 8) :
    (secMask8 g v).testBit w = true ↔
      w ≠ v ∧ g.adj v w = false ∧ ∃ u : Fin 8, g.adj v u.val = true ∧ g.adj u.val w = true := by
  have hbit : (secMask8 g v).testBit w = secBit8 g v w := by
    have hw' : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    unfold secMask8
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact testBit_bit_add_two_mul_zero' _ _
    · rw [testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_zero']
    · rw [testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_zero']
    · rw [testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ',
          testBit_bit_add_two_mul_zero']
    · rw [testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ',
          testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_zero']
    · rw [testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ',
          testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_zero']
    · rw [testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ',
          testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ',
          testBit_bit_add_two_mul_zero']
    · rw [testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ',
          testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_succ',
          testBit_bit_add_two_mul_succ', testBit_bit_add_two_mul_zero']
  rw [hbit]
  unfold secBit8
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
    hasTwoHop8_eq_true, adj_eq_testBit, bit8_eq_testBit, and_assoc]

/-- Row `v` of the converse bitmask matrix on `n` vertices (Horner arithmetic, zero `Nat.bitwise`). -/
def convRow8 (n : Nat) (g : Masks8) (v : Nat) : Nat :=
  (if (decide (0 < n) && g.adj 0 v) = true then 1 else 0) + 2 * (
  (if (decide (1 < n) && g.adj 1 v) = true then 1 else 0) + 2 * (
  (if (decide (2 < n) && g.adj 2 v) = true then 1 else 0) + 2 * (
  (if (decide (3 < n) && g.adj 3 v) = true then 1 else 0) + 2 * (
  (if (decide (4 < n) && g.adj 4 v) = true then 1 else 0) + 2 * (
  (if (decide (5 < n) && g.adj 5 v) = true then 1 else 0) + 2 * (
  (if (decide (6 < n) && g.adj 6 v) = true then 1 else 0) + 2 * (
  (if (decide (7 < n) && g.adj 7 v) = true then 1 else 0) + 2 * 0)))))))

/-- Converse (transpose) bitmask table on `n ≤ 8` vertices. -/
def converse8 (n : Nat) (g : Masks8) : Masks8 :=
  ⟨convRow8 n g 0, convRow8 n g 1, convRow8 n g 2, convRow8 n g 3,
   convRow8 n g 4, convRow8 n g 5, convRow8 n g 6, convRow8 n g 7⟩

private theorem testBit_bit_add_two_mul_zero (c : Bool) (r : Nat) :
    ((if c = true then 1 else 0) + 2 * r).testBit 0 = c := by
  rw [Nat.testBit_zero]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [show (2 * r) % 2 = 0 by omega]; rfl
  · simp only [↓reduceIte]
    rw [show (1 + 2 * r) % 2 = 1 by omega]; rfl

private theorem testBit_bit_add_two_mul_succ (c : Bool) (r k : Nat) :
    ((if c = true then 1 else 0) + 2 * r).testBit (k + 1) = r.testBit k := by
  rw [Nat.testBit_succ]
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [show (2 * r) / 2 = r by omega]
  · simp only [↓reduceIte]
    rw [show (1 + 2 * r) / 2 = r by omega]

theorem convRow8_testBit (n : Nat) (g : Masks8) (v u : Nat) :
    (convRow8 n g v).testBit u = (decide (u < 8) && decide (u < n) && g.adj u v) := by
  unfold convRow8
  cases u with
  | zero =>
    rw [testBit_bit_add_two_mul_zero]; simp
  | succ u => cases u with
    | zero =>
      rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_zero]; simp
    | succ u => cases u with
      | zero =>
        rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_zero]; simp
      | succ u => cases u with
        | zero =>
          rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
              testBit_bit_add_two_mul_zero]; simp
        | succ u => cases u with
          | zero =>
            rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
                testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_zero]; simp
          | succ u => cases u with
            | zero =>
              rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
                  testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_zero]; simp
            | succ u => cases u with
              | zero =>
                rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
                    testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
                    testBit_bit_add_two_mul_zero]; simp
              | succ u => cases u with
                | zero =>
                  rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
                      testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
                      testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_zero]; simp
                | succ u =>
                  rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
                      testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
                      testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ]
                  have hge : ¬ (u + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 < 8) := by omega
                  simp [hge]

theorem converse8_adj (n : Nat) (g : Masks8) {v u : Nat} (hv : v < 8) :
    (converse8 n g).adj v u = (decide (u < 8) && decide (u < n) && g.adj u v) := by
  rw [adj_eq_testBit]
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
  rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact convRow8_testBit n g _ u

/-- Check Seymour-tightness (`d^{++}(v) = d^+(v)` for all `v < n`). -/
def isTight8 (n : Nat) (g : Masks8) : Bool :=
  allLt n (fun v => pop8 (secMask8 g v) == pop8 (g.get v))

/-- Check converse Seymour-tightness. -/
def isConverseTight8 (n : Nat) (g : Masks8) : Bool :=
  isTight8 n (converse8 n g)

/-- Row-wise degree table of `g`. -/
def degs8 (g : Masks8) : Masks8 :=
  ⟨pop8 g.m0, pop8 g.m1, pop8 g.m2, pop8 g.m3,
   pop8 g.m4, pop8 g.m5, pop8 g.m6, pop8 g.m7⟩

theorem degs8_get (g : Masks8) {i : Nat} (hi : i < 8) :
    (degs8 g).get i = pop8 (g.get i) := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Row-wise half-degree table (`deg / 2`) for even graphs. -/
def halfDegs8 (g : Masks8) : Masks8 :=
  ⟨pop8 g.m0 / 2, pop8 g.m1 / 2, pop8 g.m2 / 2, pop8 g.m3 / 2,
   pop8 g.m4 / 2, pop8 g.m5 / 2, pop8 g.m6 / 2, pop8 g.m7 / 2⟩

theorem halfDegs8_get (g : Masks8) {i : Nat} (hi : i < 8) :
    (halfDegs8 g).get i = pop8 (g.get i) / 2 := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Clean row validity predicate: rows `≥ n` are `0` and all bits `≥ n` are `false`. -/
def Clean (n : Nat) (g : Masks8) : Prop :=
  (∀ u, n ≤ u → g.get u = 0) ∧ (∀ u v, n ≤ v → g.adj u v = false)

theorem get_zero (u : Nat) : zero.get u = 0 := by
  by_cases hu : u < 8
  · have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact get_ge8 zero (by omega)

theorem clean_zero (n : Nat) : Clean n zero :=
  ⟨fun u _ => get_zero u, fun u v _ => by unfold adj; rw [get_zero u]; simp⟩

theorem clean_setBit {n : Nat} (hn : n ≤ 8) {g : Masks8} (hg : Clean n g)
    {a b : Nat} (ha : a < n) (hb : b < n) : Clean n (g.setBit a b) := by
  constructor
  · intro u hu
    unfold setBit; rw [get_set g (by omega)]
    have hne : u ≠ a := by omega
    simp [hne, hg.1 u hu]
  · intro u v hv
    rw [adj_setBit g (by omega)]
    have hne : v ≠ b := by omega
    simp [hg.2 u v hv, hne]

end Masks8

/-! ## Section 2: `OrientedMatrix n`, `EvenMatrix n`, and Exact Cardinality -/

/-- Predicate characterizing canonical `Bool`-matrix oriented graphs on `Fin n`. -/
def IsOrientedMatrix {n : ℕ} (M : Fin n → Fin n → Bool) : Prop :=
  (∀ u, M u u = false) ∧ (∀ u v, M u v = true → M v u = false)

instance isOrientedMatrixDecidable {n : ℕ} (M : Fin n → Fin n → Bool) :
    Decidable (IsOrientedMatrix M) :=
  inferInstanceAs (Decidable ((∀ u, M u u = false) ∧ (∀ u v, M u v = true → M v u = false)))

/-- Canonical `Bool`-matrix encoding of a labeled oriented graph on `Fin n`. -/
abbrev OrientedMatrix (n : ℕ) :=
  { M : Fin n → Fin n → Bool // IsOrientedMatrix M }

/-- Convert an `OrientedMatrix n` to an `OrientedGraph (Fin n)`. -/
def OrientedMatrix.toOrientedGraph {n : ℕ} (M : OrientedMatrix n) : OrientedGraph (Fin n) where
  adj u v := M.1 u v = true
  loopless u h := Bool.noConfusion ((M.2.1 u).symm.trans h)
  asymm {u v} h1 h2 := Bool.noConfusion ((M.2.2 u v h1).symm.trans h2)

instance orientedMatrixGraphDecidableRel {n : ℕ} (M : OrientedMatrix n) :
    DecidableRel M.toOrientedGraph.adj :=
  fun u v => inferInstanceAs (Decidable (M.1 u v = true))

instance isEulerianDecidable {V : Type*} [Fintype V] (D : OrientedGraph V) [DecidableRel D.adj] :
    Decidable D.IsEulerian :=
  inferInstanceAs (Decidable (∀ v : V, D.outDeg v = D.inDeg v))

instance isSeymourTightVertexDecidable {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (v : V) :
    Decidable (D.IsSeymourTightVertex v) :=
  inferInstanceAs (Decidable (D.secondOutDeg v = D.outDeg v))

instance isSeymourTightDecidable {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] :
    Decidable D.IsSeymourTight :=
  inferInstanceAs (Decidable (∀ v : V, D.IsSeymourTightVertex v))

instance isRegularDecidable {V : Type*} [Fintype V] (D : OrientedGraph V) [DecidableRel D.adj] (k : ℕ) :
    Decidable (D.IsRegular k) :=
  inferInstanceAs (Decidable (∀ v : V, D.outDeg v = k ∧ D.inDeg v = k))

/-- Convert any decidable `OrientedGraph (Fin n)` to its canonical `OrientedMatrix n`. -/
def OrientedMatrix.ofOrientedGraph {n : ℕ} (D : OrientedGraph (Fin n)) [DecidableRel D.adj] :
    OrientedMatrix n :=
  ⟨fun u v => decide (D.adj u v),
   fun u => by simp [D.loopless u],
   fun u v h => by
     have huv : D.adj u v := of_decide_eq_true h
     simp [D.asymm huv]⟩

theorem OrientedMatrix.toOrientedGraph_ofOrientedGraph {n : ℕ}
    (D : OrientedGraph (Fin n)) [DecidableRel D.adj] :
    (OrientedMatrix.ofOrientedGraph D).toOrientedGraph = D := by
  ext u v; simp [toOrientedGraph, ofOrientedGraph]

/-- Predicate characterizing canonical `Bool`-matrix even undirected graphs on `Fin n`. -/
def IsEvenMatrix {n : ℕ} (A : Fin n → Fin n → Bool) : Prop :=
  (∀ u, A u u = false) ∧ (∀ u v, A u v = A v u) ∧
  (∀ u, (Finset.univ.filter (fun v => A u v = true)).card % 2 = 0)

instance isEvenMatrixDecidable {n : ℕ} (A : Fin n → Fin n → Bool) :
    Decidable (IsEvenMatrix A) :=
  inferInstanceAs (Decidable ((∀ u, A u u = false) ∧ (∀ u v, A u v = A v u) ∧
    (∀ u, (Finset.univ.filter (fun v => A u v = true)).card % 2 = 0)))

/-- Canonical `Bool`-matrix encoding of a labeled even undirected graph on `Fin n`. -/
abbrev EvenMatrix (n : ℕ) :=
  { A : Fin n → Fin n → Bool // IsEvenMatrix A }

/-- Underlying undirected graph of an Eulerian `OrientedMatrix n` is an `EvenMatrix n`. -/
def OrientedMatrix.underlying {n : ℕ} (M : OrientedMatrix n)
    (hE : M.toOrientedGraph.IsEulerian) : EvenMatrix n :=
  ⟨fun u v => M.1 u v || M.1 v u,
   fun u => by simp [M.2.1 u],
   fun u v => Bool.or_comm _ _,
   fun u => by
     have hdisj : Disjoint (M.toOrientedGraph.outNbr u) (M.toOrientedGraph.inNbr u) :=
       M.toOrientedGraph.disjoint_outNbr_inNbr u
     have hunion : Finset.univ.filter (fun v => (M.1 u v || M.1 v u) = true) =
         M.toOrientedGraph.outNbr u ∪ M.toOrientedGraph.inNbr u := by
       ext v
       simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
         OrientedGraph.mem_outNbr, OrientedGraph.mem_inNbr, Bool.or_eq_true]
       rfl
     rw [hunion, Finset.card_union_of_disjoint hdisj]
     have hu := hE u
     change M.toOrientedGraph.outDeg u = M.toOrientedGraph.inDeg u at hu
     unfold OrientedGraph.outDeg OrientedGraph.inDeg at hu
     omega⟩

/-- Whether `M : OrientedMatrix n` is an orientation of `A : EvenMatrix n`. -/
def OrientedMatrix.Orients {n : ℕ} (M : OrientedMatrix n) (A : EvenMatrix n) : Prop :=
  ∀ u v : Fin n, (M.1 u v || M.1 v u) = A.1 u v

instance orientsDecidable {n : ℕ} (M : OrientedMatrix n) (A : EvenMatrix n) :
    Decidable (M.Orients A) :=
  inferInstanceAs (Decidable (∀ u v : Fin n, (M.1 u v || M.1 v u) = A.1 u v))

/-- Exact count of labeled even graphs on `m + 1` vertices: `2 ^ (m * (m - 1) / 2)`. -/
theorem card_evenMatrix (m : ℕ) :
    Fintype.card (EvenMatrix (m + 1)) = 2 ^ (m * (m - 1) / 2) := by
  let Upper := { p : Fin m × Fin m // p.1 < p.2 }
  let innerAdj (f : Upper → Bool) (u v : Fin m) : Bool :=
    if h1 : u < v then f ⟨(u, v), h1⟩
    else if h2 : v < u then f ⟨(v, u), h2⟩
    else false
  have hinner_symm : ∀ f u v, innerAdj f u v = innerAdj f v u := by
    intro f u v
    unfold innerAdj
    by_cases h1 : u < v
    · have h2 : ¬ v < u := not_lt_of_gt h1; simp [h1, h2]
    · by_cases h2 : v < u
      · simp [h1, h2]
      · simp [h1, h2]
  have hinner_irref : ∀ f u, innerAdj f u u = false := by
    intro f u; simp [innerAdj]
  have hinner_sum_even : ∀ f : Upper → Bool,
      (∑ u : Fin m, (Finset.univ.filter (fun v : Fin m => innerAdj f u v = true)).card) % 2 = 0 := by
    intro f
    have hcard : ∀ u : Fin m,
        (Finset.univ.filter (fun v : Fin m => innerAdj f u v = true)).card =
        ∑ v : Fin m, if innerAdj f u v = true then 1 else 0 := fun u => Finset.card_filter _ _
    simp_rw [hcard]
    have hsplit : ∑ u : Fin m, ∑ v : Fin m, (if innerAdj f u v = true then 1 else 0) =
        2 * ∑ p : Upper, (if f p = true then 1 else 0) := by
      rw [← Fintype.sum_prod_type']
      let S1 : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 < p.2)
      let S2 : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.2 < p.1)
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact not_lt_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hsub : ∑ p : Fin m × Fin m, (if innerAdj f p.1 p.2 = true then 1 else 0) =
          ∑ p ∈ S1 ∪ S2, (if innerAdj f p.1 p.2 = true then 1 else 0) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro p _ hnot
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
        have heq : p.1 = p.2 := le_antisymm (not_lt.mp hnot.2) (not_lt.mp hnot.1)
        rw [heq, hinner_irref]; simp
      rw [hsub, Finset.sum_union hdisj]
      have hS2 : ∑ p ∈ S2, (if innerAdj f p.1 p.2 = true then 1 else 0) =
          ∑ p ∈ S1, (if innerAdj f p.1 p.2 = true then 1 else 0) := by
        apply Finset.sum_nbij (fun p => (p.2, p.1))
        · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
        · intro a _ b _ h; exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
        · intro p hp; exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
        · intro p _; rw [hinner_symm]
      rw [hS2, ← two_mul]
      congr 1
      symm
      apply Finset.sum_nbij (fun p : Upper => p.1)
      · intro p _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro p hp; exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
      · intro p _; simp [innerAdj, p.2]
    rw [hsplit]; omega
  let toUpper : EvenMatrix (m + 1) → (Upper → Bool) :=
    fun A p => A.1 p.1.1.castSucc p.1.2.castSucc
  let oddBit (f : Upper → Bool) (u : Fin m) : Bool :=
    decide ((Finset.univ.filter (fun v : Fin m => innerAdj f u v = true)).card % 2 = 1)
  let fromUpper : (Upper → Bool) → EvenMatrix (m + 1) := fun f =>
    ⟨fun u v =>
       if hu : u.val < m then
         if hv : v.val < m then innerAdj f ⟨u.val, hu⟩ ⟨v.val, hv⟩
         else oddBit f ⟨u.val, hu⟩
       else
         if hv : v.val < m then oddBit f ⟨v.val, hv⟩
         else false,
     fun u => by
       by_cases hu : u.val < m
       · simp [hu, hinner_irref]
       · simp [hu],
     fun u v => by
       by_cases hu : u.val < m <;> by_cases hv : v.val < m <;> simp [hu, hv, hinner_symm],
     fun u => by
       by_cases hu : u.val < m
       · have hcard : (Finset.univ.filter (fun v : Fin (m + 1) =>
             (if hu' : u.val < m then
               if hv : v.val < m then innerAdj f ⟨u.val, hu'⟩ ⟨v.val, hv⟩
               else oddBit f ⟨u.val, hu'⟩
             else if hv : v.val < m then oddBit f ⟨v.val, hv⟩ else false) = true)).card =
             (Finset.univ.filter (fun v : Fin m => innerAdj f ⟨u.val, hu⟩ v = true)).card +
             (if oddBit f ⟨u.val, hu⟩ = true then 1 else 0) := by
           simp only [Finset.card_filter, Fin.sum_univ_castSucc]
           have hlast : ¬ (Fin.last m).val < m := by simp
           simp only [hu, ↓reduceDIte, hlast, Fin.val_castSucc, Fin.isLt]
         rw [hcard]; unfold oddBit
         set c := (Finset.univ.filter (fun v : Fin m => innerAdj f ⟨u.val, hu⟩ v = true)).card
         by_cases h : c % 2 = 1 <;> simp [h] <;> omega
       · have hcard : (Finset.univ.filter (fun v : Fin (m + 1) =>
             (if hu' : u.val < m then
               if hv : v.val < m then innerAdj f ⟨u.val, hu'⟩ ⟨v.val, hv⟩
               else oddBit f ⟨u.val, hu'⟩
             else if hv : v.val < m then oddBit f ⟨v.val, hv⟩ else false) = true)).card =
             ∑ v : Fin m, (Finset.univ.filter (fun w : Fin m => innerAdj f v w = true)).card % 2 := by
           simp only [Finset.card_filter, Fin.sum_univ_castSucc]
           have hlast : ¬ (Fin.last m).val < m := by simp
           simp only [hu, ↓reduceDIte, hlast, Fin.val_castSucc, Fin.isLt, Bool.false_eq_true,
             ↓reduceIte, add_zero]
           apply Finset.sum_congr rfl; intro v _
           unfold oddBit
           set c := (Finset.univ.filter (fun w : Fin m => innerAdj f v w = true)).card
           by_cases h : c % 2 = 1 <;> simp [h] <;> omega
         rw [hcard]
         have hmod : (∑ v : Fin m, (Finset.univ.filter (fun w : Fin m => innerAdj f v w = true)).card % 2) % 2 =
             (∑ v : Fin m, (Finset.univ.filter (fun w : Fin m => innerAdj f v w = true)).card) % 2 := by
           have : ∀ (s : Finset (Fin m)) (g : Fin m → ℕ), (∑ v ∈ s, g v % 2) % 2 = (∑ v ∈ s, g v) % 2 := by
             intro s g
             induction s using Finset.cons_induction with
             | empty => simp
             | cons a s ha ih => simp only [Finset.sum_cons]; omega
           exact this Finset.univ _
         rw [hmod]; exact hinner_sum_even f⟩
  have hbij : EvenMatrix (m + 1) ≃ (Upper → Bool) :=
    { toFun := toUpper
      invFun := fromUpper
      left_inv := fun A => by
        apply Subtype.ext; funext u v
        have hlt_eq : ∀ (a b : Fin m), innerAdj (toUpper A) a b = A.1 a.castSucc b.castSucc := by
          intro a b; unfold innerAdj toUpper
          by_cases h1 : a < b
          · simp [h1]
          · by_cases h2 : b < a
            · simp [h1, h2, A.2.2.1]
            · have heq : a = b := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
              subst heq; simp [A.2.1]
        have hlast_eq : ∀ (a : Fin m), oddBit (toUpper A) a = A.1 a.castSucc (Fin.last m) := by
          intro a
          have hpar := A.2.2.2 a.castSucc
          rw [Finset.card_filter, Fin.sum_univ_castSucc] at hpar
          have hsum : ∑ i : Fin m, (if A.1 a.castSucc i.castSucc = true then 1 else 0) =
              (Finset.univ.filter (fun w : Fin m => innerAdj (toUpper A) a w = true)).card := by
            rw [Finset.card_filter]
            apply Finset.sum_congr rfl; intro i _; rw [hlt_eq]
          rw [hsum] at hpar
          unfold oddBit
          cases hval : A.1 a.castSucc (Fin.last m) <;> simp [hval] at hpar ⊢ <;> omega
        by_cases hu : u.val < m <;> by_cases hv : v.val < m
        · simp only [fromUpper, hu, hv, ↓reduceDIte]
          rw [hlt_eq]
          congr 1
        · have hvlast : v = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
          subst hvlast
          simp only [fromUpper, hu, hv, ↓reduceDIte]
          rw [hlast_eq]
          have : (⟨u.val, hu⟩ : Fin m).castSucc = u := Fin.ext rfl
          rw [this]
        · have hulast : u = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
          subst hulast
          simp only [fromUpper, hu, hv, ↓reduceDIte]
          rw [hlast_eq, A.2.2.1]
          have : (⟨v.val, hv⟩ : Fin m).castSucc = v := Fin.ext rfl
          rw [this]
        · have hulast : u = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
          have hvlast : v = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
          subst hulast; subst hvlast
          simp [fromUpper, A.2.1]
      right_inv := fun f => by
        funext p
        simp [toUpper, fromUpper, innerAdj, p.2] }
  rw [Fintype.card_congr hbij, Fintype.card_fun, Fintype.card_bool]
  congr 1
  have h2 : 2 * Fintype.card Upper = m * (m - 1) := by
    let S1 : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 < p.2)
    let S2 : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.2 < p.1)
    let S0 : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 = p.2)
    have hU : Fintype.card Upper = S1.card := Fintype.card_subtype _
    have hS1S2 : S1.card = S2.card := by
      apply Finset.card_bij (fun p _ => (p.2, p.1))
      · intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
      · intro a _ b _ h; exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
      · intro p hp; exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩
    have hS0 : S0.card = m := by
      have : S0.card = (Finset.univ : Finset (Fin m)).card := by
        apply Finset.card_bij (fun p _ => p.1)
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb h
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          exact Prod.ext h (ha'.symm.trans (h.trans hb'))
        · intro x _; exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      simpa using this
    have hunion : S1 ∪ S2 ∪ S0 = Finset.univ := by
      ext p; simp only [S1, S2, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact not_lt_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hd120 : Disjoint (S1 ∪ S2) S0 := by
      rw [Finset.disjoint_left]; intro p h12 h0
      have heq := (Finset.mem_filter.mp h0).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact ne_of_lt (Finset.mem_filter.mp h1).2 heq
      · exact ne_of_gt (Finset.mem_filter.mp h2).2 heq
    have htot : (S1 ∪ S2 ∪ S0).card = m * m := by
      rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hd120, Finset.card_union_of_disjoint hd12, hS0, ← hS1S2] at htot
    cases m with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel]; nlinarith
  omega

/-! ## Section 3: Permutation Action & Orbit-Stabilizer Partition on `EvenMatrix n` -/

/-- Right action of `Equiv.Perm (Fin n)` on `EvenMatrix n` by vertex relabeling. -/
def actEven {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : EvenMatrix n) : EvenMatrix n :=
  ⟨fun u v => A.1 (σ u) (σ v),
   fun u => A.2.1 (σ u),
   fun u v => A.2.2.1 (σ u) (σ v),
   fun u => by
     have hcard : (Finset.univ.filter (fun v : Fin n => A.1 (σ u) (σ v) = true)).card =
         (Finset.univ.filter (fun w : Fin n => A.1 (σ u) w = true)).card := by
       apply Finset.card_bij (fun v _ => σ v)
       · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
       · intro a _ b _ h; exact σ.injective h
       · intro w hw; exact ⟨σ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hw).2⟩, by simp⟩
     rw [hcard]; exact A.2.2.2 (σ u)⟩

/-- Right action of `Equiv.Perm (Fin n)` on `OrientedMatrix n` by vertex relabeling. -/
def actOriented {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : OrientedMatrix n) : OrientedMatrix n :=
  ⟨fun u v => M.1 (σ u) (σ v),
   fun u => M.2.1 (σ u),
   fun u v h => M.2.2 (σ u) (σ v) h⟩

theorem actEven_one {n : ℕ} (A : EvenMatrix n) : actEven 1 A = A := by
  apply Subtype.ext; funext u v; rfl

theorem actEven_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (A : EvenMatrix n) :
    actEven (σ * τ) A = actEven τ (actEven σ A) := by
  apply Subtype.ext; funext u v; rfl

theorem actOriented_one {n : ℕ} (M : OrientedMatrix n) : actOriented 1 M = M := by
  apply Subtype.ext; funext u v; rfl

theorem actOriented_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (M : OrientedMatrix n) :
    actOriented (σ * τ) M = actOriented τ (actOriented σ M) := by
  apply Subtype.ext; funext u v; rfl

/-- `actOriented σ M` is isomorphic to `M`. -/
def actOrientedIso {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : OrientedMatrix n) :
    (actOriented σ M).toOrientedGraph.Iso M.toOrientedGraph where
  toEquiv := σ
  map_adj' _ _ := Iff.rfl

theorem actOriented_orients_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : OrientedMatrix n) (A : EvenMatrix n) :
    (actOriented σ M).Orients (actEven σ A) ↔ M.Orients A := by
  constructor
  · intro h u v
    have h' := h (σ.symm u) (σ.symm v)
    simpa [actOriented, actEven] using h'
  · intro h u v; exact h (σ u) (σ v)

theorem OrientedGraph.Iso.isEulerian_iff {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {D₁ : OrientedGraph V} {D₂ : OrientedGraph W} [DecidableRel D₁.adj] [DecidableRel D₂.adj]
    (e : D₁.Iso D₂) : D₁.IsEulerian ↔ D₂.IsEulerian := by
  have hout : ∀ v, D₂.outDeg (e.toEquiv v) = D₁.outDeg v := fun v => by
    have h := congr_arg Finset.card (e.map_outNbr v); rw [Finset.card_map] at h; exact h
  have hin : ∀ v, D₂.inDeg (e.toEquiv v) = D₁.inDeg v := fun v => by
    unfold inDeg
    symm
    apply Finset.card_bij (fun u _ => e.toEquiv u)
    · intro u hu; exact D₂.mem_inNbr.mpr ((e.map_adj u v).mpr (D₁.mem_inNbr.mp hu))
    · intro a _ b _ h; exact e.toEquiv.injective h
    · intro w hw
      exact ⟨e.toEquiv.symm w, D₁.mem_inNbr.mpr ((e.map_adj (e.toEquiv.symm w) v).mp (by simpa using D₂.mem_inNbr.mp hw)), by simp⟩
  constructor
  · intro h w; have := h (e.toEquiv.symm w); rw [← hout, ← hin] at this; simpa using this
  · intro h v; have := h (e.toEquiv v); rw [hout, hin] at this; exact this

theorem OrientedGraph.Iso.isSeymourTight_iff {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {D₁ : OrientedGraph V} {D₂ : OrientedGraph W} [DecidableRel D₁.adj] [DecidableRel D₂.adj]
    (e : D₁.Iso D₂) : D₁.IsSeymourTight ↔ D₂.IsSeymourTight := by
  have hout : ∀ v, D₂.outDeg (e.toEquiv v) = D₁.outDeg v := fun v => by
    have h := congr_arg Finset.card (e.map_outNbr v); rw [Finset.card_map] at h; exact h
  have hsec : ∀ v, D₂.secondOutDeg (e.toEquiv v) = D₁.secondOutDeg v := fun v => by
    have h := congr_arg Finset.card (e.map_secondOutNbr v); rw [Finset.card_map] at h; exact h
  constructor
  · intro h w; unfold IsSeymourTightVertex
    have := h (e.toEquiv.symm w); unfold IsSeymourTightVertex at this
    rw [← hout, ← hsec] at this; simpa using this
  · intro h v; unfold IsSeymourTightVertex
    have := h (e.toEquiv v); unfold IsSeymourTightVertex at this
    rw [hout, hsec] at this; exact this

/-- Converse of a graph isomorphism. -/
def OrientedGraph.Iso.converse {V W : Type*} {D₁ : OrientedGraph V} {D₂ : OrientedGraph W}
    (e : D₁.Iso D₂) : D₁.converse.Iso D₂.converse where
  toEquiv := e.toEquiv
  map_adj' u v := e.map_adj' v u

/-- Inverse of a graph isomorphism. -/
def OrientedGraph.Iso.symm {V W : Type*} {D₁ : OrientedGraph V} {D₂ : OrientedGraph W}
    (e : D₁.Iso D₂) : D₂.Iso D₁ where
  toEquiv := e.toEquiv.symm
  map_adj' u v := by simpa using (e.map_adj' (e.toEquiv.symm u) (e.toEquiv.symm v)).symm

/-- Composition of graph isomorphisms. -/
def OrientedGraph.Iso.trans {U V W : Type*} {D₁ : OrientedGraph U} {D₂ : OrientedGraph V} {D₃ : OrientedGraph W}
    (e₁ : D₁.Iso D₂) (e₂ : D₂.Iso D₃) : D₁.Iso D₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_adj' u v := (e₁.map_adj' u v).trans (e₂.map_adj' _ _)

/-- Orbit of `A : EvenMatrix n` under `Equiv.Perm (Fin n)`. -/
def orbitEven {n : ℕ} (A : EvenMatrix n) : Finset (EvenMatrix n) :=
  Finset.univ.image (fun σ : Equiv.Perm (Fin n) => actEven σ A)

/-- Stabilizer of `A : EvenMatrix n` in `Equiv.Perm (Fin n)`. -/
def stabEven {n : ℕ} (A : EvenMatrix n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => actEven σ A = A)

theorem stabEven_card_pos {n : ℕ} (A : EvenMatrix n) : 0 < (stabEven A).card :=
  Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, actEven_one A⟩⟩

theorem orbitEven_mul_stabEven {n : ℕ} (A : EvenMatrix n) :
    (orbitEven A).card * (stabEven A).card = Nat.factorial n := by
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = Nat.factorial n := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (t := orbitEven A)
    (f := fun σ => actEven σ A)
    (fun σ _ => Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩)
  rw [hfib]
  have hconst : ∀ B ∈ orbitEven A,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => actEven σ A = B)).card =
      (stabEven A).card := by
    intro B hB
    rcases Finset.mem_image.mp hB with ⟨σ₀, _, rfl⟩
    symm
    apply Finset.card_bij (fun τ _ => τ * σ₀)
    · intro τ hτ
      have hτA : actEven τ A = A := (Finset.mem_filter.mp hτ).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [actEven_mul, hτA]⟩
    · intro τ₁ _ τ₂ _ h; exact mul_right_cancel h
    · intro σ hσ
      have hσeq : actEven σ A = actEven σ₀ A := (Finset.mem_filter.mp hσ).2
      refine ⟨σ * σ₀⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [actEven_mul, hσeq, ← actEven_mul, mul_inv_cancel, actEven_one]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

/-- **Orbit-Stabilizer Partition Theorem:**
If `reps : Fin k → EvenMatrix n` have pairwise disjoint orbits, exact stabilizer sizes `auts`,
and orbit sizes summing to `Fintype.card (EvenMatrix n)`, then:
1. Every `A : EvenMatrix n` lies in the orbit of some `reps i`.
2. For any permutation-invariant `f : EvenMatrix n → ℕ`,
   `∑ A, f A = ∑ i, (n! / auts i) * f (reps i)`. -/
theorem evenMatrix_orbit_partition {n k : ℕ}
    (reps : Fin k → EvenMatrix n) (auts : Fin k → ℕ)
    (haut : ∀ i : Fin k, (stabEven (reps i)).card = auts i)
    (hdisj : ∀ i j : Fin k, i ≠ j → ∀ σ : Equiv.Perm (Fin n), actEven σ (reps i) ≠ reps j)
    (hsum : ∑ i : Fin k, Nat.factorial n / auts i = Fintype.card (EvenMatrix n)) :
    (∀ A : EvenMatrix n, ∃ i : Fin k, ∃ σ : Equiv.Perm (Fin n), actEven σ (reps i) = A) ∧
    (∀ f : EvenMatrix n → ℕ, (∀ σ A, f (actEven σ A) = f A) →
      ∑ A : EvenMatrix n, f A = ∑ i : Fin k, (Nat.factorial n / auts i) * f (reps i)) := by
  have horb_card : ∀ i : Fin k, (orbitEven (reps i)).card = Nat.factorial n / auts i := by
    intro i
    have hmul := orbitEven_mul_stabEven (reps i)
    have hpos : 0 < auts i := haut i ▸ stabEven_card_pos (reps i)
    rw [haut i] at hmul
    exact Nat.eq_div_of_mul_eq_left hpos.ne' hmul
  have hpair_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) (fun i => orbitEven (reps i)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro B hBi hBj
    rcases Finset.mem_image.mp hBi with ⟨σ₁, _, rfl⟩
    rcases Finset.mem_image.mp hBj with ⟨σ₂, _, hEq⟩
    apply hdisj i j hij (σ₁ * σ₂⁻¹)
    rw [actEven_mul, ← hEq, ← actEven_mul, mul_inv_cancel, actEven_one]
  have hunion_card : (Finset.univ.biUnion (fun i : Fin k => orbitEven (reps i))).card =
      Fintype.card (EvenMatrix n) := by
    rw [Finset.card_biUnion hpair_disj]
    simp_rw [horb_card]
    exact hsum
  have hunion_eq : Finset.univ.biUnion (fun i : Fin k => orbitEven (reps i)) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hunion_card, Finset.card_univ])
  constructor
  · intro A
    have hA : A ∈ Finset.univ.biUnion (fun i : Fin k => orbitEven (reps i)) :=
      hunion_eq.symm ▸ Finset.mem_univ A
    rcases Finset.mem_biUnion.mp hA with ⟨i, _, hAi⟩
    rcases Finset.mem_image.mp hAi with ⟨σ, _, rfl⟩
    exact ⟨i, σ, rfl⟩
  · intro f hf
    rw [← hunion_eq, Finset.sum_biUnion hpair_disj]
    apply Finset.sum_congr rfl
    intro i _
    have hconst : ∀ B ∈ orbitEven (reps i), f B = f (reps i) := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨σ, _, rfl⟩
      exact hf σ (reps i)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, horb_card i]

/-! ## Section 4: `Masks8` Validation, Tightness Soundness, and Invariant Signatures -/

/-- Check that `g : Masks8` is a valid clean even graph on `n ≤ 8` vertices. -/
def isValidEven8 (n : Nat) (g : Masks8) : Bool :=
  Masks8.allLt 8 (fun u => if u < n then g.get u < 256 else g.get u == 0) &&
  Masks8.allLt n (fun u =>
    Masks8.allLt 8 (fun v => if v < n then true else !g.adj u v) &&
    !g.adj u u &&
    Masks8.allLt n (fun v => g.adj u v == g.adj v u) &&
    (Masks8.pop8 (g.get u) % 2 == 0))

theorem isValidEven8_spec {n : ℕ} (hn : n ≤ 8) {g : Masks8} (h : isValidEven8 n g = true) :
    Masks8.Clean n g ∧
    (∀ u : Fin n, g.adj u.val u.val = false) ∧
    (∀ u v : Fin n, g.adj u.val v.val = g.adj v.val u.val) ∧
    (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => g.adj u.val v.val = true)).card % 2 = 0) := by
  unfold isValidEven8 at h
  simp only [Bool.and_eq_true, Masks8.allLt_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  rcases h with ⟨hcleanRows, hall⟩
  have hrow0 : ∀ u, n ≤ u → g.get u = 0 := by
    intro u hu
    by_cases hu8 : u < 8
    · have := hcleanRows u hu8; simp [Nat.not_lt.mpr hu] at this; exact this
    · exact Masks8.get_ge8 g (by omega)
  have hadj0 : ∀ u v, n ≤ v → g.adj u v = false := by
    intro u v hv
    by_cases hu : u < n
    · by_cases hv8 : v < 8
      · have := (hall u hu).1.1.1 v hv8; simp [Nat.not_lt.mpr hv] at this; exact this
      · have hlt256 : g.get u < 2 ^ 8 := by
          have := hcleanRows u (by omega); simp [hu] at this; exact this
        rw [Masks8.adj_eq_testBit]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt256 (Nat.pow_le_pow_right (by omega) (by omega)))
    · unfold Masks8.adj; rw [hrow0 u (by omega)]; simp
  refine ⟨⟨hrow0, hadj0⟩, fun u => (hall u.val u.isLt).1.1.2,
    fun u v => (hall u.val u.isLt).1.2 v.val v.isLt, fun u => ?_⟩
  have hpop := Masks8.pop8_get_eq_card hn (g := g) (u := u.val) (fun j hj _ => hadj0 u.val j hj)
  rw [← hpop]; exact (hall u.val u.isLt).2

/-- Build an `EvenMatrix n` from a verified `Masks8`. -/
def evenOfMasks8 {n : ℕ} (hn : n ≤ 8) (g : Masks8) (h : isValidEven8 n g = true) : EvenMatrix n :=
  ⟨fun u v => g.adj u.val v.val, (isValidEven8_spec hn h).2⟩

/-- Check that `g : Masks8` is a valid clean oriented graph on `n ≤ 8` vertices. -/
def isValidOrient8 (n : Nat) (g : Masks8) : Bool :=
  Masks8.allLt 8 (fun u => if u < n then g.get u < 256 else g.get u == 0) &&
  Masks8.allLt n (fun u =>
    Masks8.allLt 8 (fun v => if v < n then true else !g.adj u v) &&
    !g.adj u u &&
    Masks8.allLt n (fun v => !(g.adj u v && g.adj v u)))

theorem isValidOrient8_spec {n : ℕ} (hn : n ≤ 8) {g : Masks8} (h : isValidOrient8 n g = true) :
    Masks8.Clean n g ∧
    (∀ u : Fin n, g.adj u.val u.val = false) ∧
    (∀ u v : Fin n, g.adj u.val v.val = true → g.adj v.val u.val = false) := by
  unfold isValidOrient8 at h
  simp only [Bool.and_eq_true, Masks8.allLt_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff] at h
  rcases h with ⟨hcleanRows, hall⟩
  have hrow0 : ∀ u, n ≤ u → g.get u = 0 := by
    intro u hu
    by_cases hu8 : u < 8
    · have := hcleanRows u hu8; simp [Nat.not_lt.mpr hu] at this; exact this
    · exact Masks8.get_ge8 g (by omega)
  have hadj0 : ∀ u v, n ≤ v → g.adj u v = false := by
    intro u v hv
    by_cases hu : u < n
    · by_cases hv8 : v < 8
      · have := (hall u hu).1.1 v hv8; simp [Nat.not_lt.mpr hv] at this; exact this
      · have hlt256 : g.get u < 2 ^ 8 := by
          have := hcleanRows u (by omega); simp [hu] at this; exact this
        rw [Masks8.adj_eq_testBit]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt256 (Nat.pow_le_pow_right (by omega) (by omega)))
    · unfold Masks8.adj; rw [hrow0 u (by omega)]; simp
  refine ⟨⟨hrow0, hadj0⟩, fun u => (hall u.val u.isLt).1.2, fun u v huv => ?_⟩
  rcases (hall u.val u.isLt).2 v.val v.isLt with h1 | h2
  · rw [huv] at h1; exact Bool.noConfusion h1
  · exact h2

/-- Build an `OrientedMatrix n` from a verified `Masks8`. -/
def orientOfMasks8 {n : ℕ} (hn : n ≤ 8) (g : Masks8) (h : isValidOrient8 n g = true) : OrientedMatrix n :=
  ⟨fun u v => g.adj u.val v.val, (isValidOrient8_spec hn h).2⟩

/-- Soundness of `isTight8` against `OrientedMatrix.toOrientedGraph.IsSeymourTight`. -/
theorem isTight8_iff {n : ℕ} (hn : n ≤ 8) {g : Masks8} (hg : Masks8.Clean n g)
    (M : OrientedMatrix n) (hM : ∀ u v : Fin n, M.1 u v = g.adj u.val v.val) :
    Masks8.isTight8 n g = true ↔ M.toOrientedGraph.IsSeymourTight := by
  unfold Masks8.isTight8
  rw [Masks8.allLt_eq_true]
  simp only [beq_iff_eq]
  have hout : ∀ v : Fin n, Masks8.pop8 (g.get v.val) = M.toOrientedGraph.outDeg v := by
    intro v
    rw [Masks8.pop8_get_eq_card hn (fun j hj _ => hg.2 v.val j hj)]
    unfold OrientedGraph.outDeg
    apply congr_arg Finset.card; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrientedGraph.mem_outNbr]
    change g.adj v.val w.val = true ↔ M.1 v w = true
    rw [hM]
  have hsec : ∀ v : Fin n, Masks8.pop8 (Masks8.secMask8 g v.val) = M.toOrientedGraph.secondOutDeg v := by
    intro v
    rw [Masks8.pop8_eq_card hn]
    · unfold OrientedGraph.secondOutDeg
      apply congr_arg Finset.card; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrientedGraph.mem_secondOutNbr]
      rw [Masks8.secMask8_testBit g (by omega)]
      change (w.val ≠ v.val ∧ g.adj v.val w.val = false ∧ ∃ u : Fin 8, g.adj v.val u.val = true ∧ g.adj u.val w.val = true) ↔
        (w ≠ v ∧ ¬ M.1 v w = true ∧ ∃ u : Fin n, M.1 v u = true ∧ M.1 u w = true)
      simp only [hM]
      constructor
      · rintro ⟨hne, hna, u, hvu, huw⟩
        have hun : u.val < n := by
          by_contra hge
          have := hg.2 v.val u.val (by omega)
          rw [this] at hvu; exact Bool.noConfusion hvu
        exact ⟨fun h => hne (congr_arg Fin.val h), by simp [hna], ⟨u.val, hun⟩, hvu, huw⟩
      · rintro ⟨hne, hna, u, hvu, huw⟩
        exact ⟨fun h => hne (Fin.ext h), Bool.eq_false_iff.mpr hna, ⟨u.val, by omega⟩, hvu, huw⟩
    · intro j hj hj8
      by_contra htrue
      have htb : (Masks8.secMask8 g v.val).testBit j = true := Bool.eq_true_of_not_eq_false htrue
      rcases (Masks8.secMask8_testBit g hj8).mp htb with ⟨_, _, u, _, huj⟩
      rw [hg.2 u.val j hj] at huj; exact Bool.noConfusion huj
  constructor
  · intro hall v
    unfold IsSeymourTightVertex
    rw [← hout v, ← hsec v]
    exact hall v.val v.isLt
  · intro hST v hv
    have hv' := hST ⟨v, hv⟩
    unfold IsSeymourTightVertex at hv'
    rw [hout ⟨v, hv⟩, hsec ⟨v, hv⟩]; exact hv'

/-- Soundness of `isConverseTight8` against `M.toOrientedGraph.converse.IsSeymourTight`. -/
theorem isConverseTight8_iff {n : ℕ} (hn : n ≤ 8) {g : Masks8} (hg : Masks8.Clean n g)
    (M : OrientedMatrix n) (hM : ∀ u v : Fin n, M.1 u v = g.adj u.val v.val) :
    Masks8.isConverseTight8 n g = true ↔ M.toOrientedGraph.converse.IsSeymourTight := by
  let Mc : OrientedMatrix n :=
    ⟨fun u v => M.1 v u, fun u => M.2.1 u, fun u v h => M.2.2 v u h⟩
  have hcleanC : Masks8.Clean n (Masks8.converse8 n g) := by
    constructor
    · intro u hu
      by_cases hu8 : u < 8
      · apply Nat.eq_of_testBit_eq; intro w
        rw [Nat.zero_testBit, ← Masks8.adj_eq_testBit]
        rw [Masks8.converse8_adj n g hu8]
        simp [hg.2 w u hu]
      · exact Masks8.get_ge8 _ (by omega)
    · intro u v hv
      by_cases hu8 : u < 8
      · rw [Masks8.converse8_adj n g hu8]; simp [Nat.not_lt.mpr hv]
      · unfold Masks8.adj; rw [Masks8.get_ge8 _ (by omega)]; simp
  have hMc_adj : ∀ u v : Fin n, Mc.1 u v = (Masks8.converse8 n g).adj u.val v.val := by
    intro u v
    rw [Masks8.converse8_adj n g (by omega)]
    have hv8 : v.val < 8 := by omega
    simp [Mc, hM, hv8, v.isLt]
  let eIso : Mc.toOrientedGraph.Iso M.toOrientedGraph.converse := ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩
  exact (isTight8_iff hn hcleanC Mc hMc_adj).trans eIso.isSeymourTight_iff

/-- Check that `g : Masks8` is Eulerian (`outDeg v = inDeg v` for all `v < n`). -/
def isEuler8 (n : Nat) (g : Masks8) : Bool :=
  let gc := Masks8.converse8 n g
  Masks8.allLt n (fun v => Masks8.pop8 (g.get v) == Masks8.pop8 (gc.get v))

theorem isEuler8_iff {n : ℕ} (hn : n ≤ 8) {g : Masks8} (hg : Masks8.Clean n g)
    (M : OrientedMatrix n) (hM : ∀ u v : Fin n, M.1 u v = g.adj u.val v.val) :
    isEuler8 n g = true ↔ M.toOrientedGraph.IsEulerian := by
  unfold isEuler8
  rw [Masks8.allLt_eq_true]
  simp only [beq_iff_eq]
  have hout : ∀ v : Fin n, Masks8.pop8 (g.get v.val) = M.toOrientedGraph.outDeg v := by
    intro v
    rw [Masks8.pop8_get_eq_card hn (fun j hj _ => hg.2 v.val j hj)]
    unfold OrientedGraph.outDeg
    apply congr_arg Finset.card; ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrientedGraph.mem_outNbr]
    change g.adj v.val w.val = true ↔ M.1 v w = true
    rw [hM]
  have hin : ∀ v : Fin n, Masks8.pop8 ((Masks8.converse8 n g).get v.val) = M.toOrientedGraph.inDeg v := by
    intro v
    rw [Masks8.pop8_get_eq_card hn]
    · unfold OrientedGraph.inDeg
      apply congr_arg Finset.card; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrientedGraph.mem_inNbr]
      change (Masks8.converse8 n g).adj v.val w.val = true ↔ M.1 w v = true
      rw [Masks8.converse8_adj n g (by omega), hM]
      have hw8 : w.val < 8 := by omega
      simp [hw8, w.isLt]
    · intro j hj _
      rw [Masks8.converse8_adj n g (by omega)]; simp [Nat.not_lt.mpr hj]
  constructor
  · intro hall v
    rw [← hout v, ← hin v]; exact hall v.val v.isLt
  · intro hE v hv
    have hv' := hE ⟨v, hv⟩
    change M.toOrientedGraph.outDeg ⟨v, hv⟩ = M.toOrientedGraph.inDeg ⟨v, hv⟩ at hv'
    rw [hout ⟨v, hv⟩, hin ⟨v, hv⟩]; exact hv'

/-! ### Single-Integer Isomorphism Signatures (`evenSig` and `dirSig`) -/

/-- Degree of vertex `u` in `A : EvenMatrix n`. -/
def evenDeg {n : ℕ} (A : EvenMatrix n) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => A.1 u v = true)).card

/-- Vertex degree/triangle key for `A : EvenMatrix n`. -/
def evenVKey {n : ℕ} (A : EvenMatrix n) (u : Fin n) : ℕ :=
  let d := evenDeg A u
  let s1 := ∑ v : Fin n, if A.1 u v = true then evenDeg A v else 0
  let tr := ∑ v : Fin n, if A.1 u v = true then
      (Finset.univ.filter (fun w : Fin n => A.1 u w = true ∧ A.1 v w = true)).card else 0
  let s2 := ∑ v : Fin n, if A.1 u v = true then evenDeg A v * evenDeg A v else 0
  d * 1000000 + s1 * 10000 + tr * 100 + s2

/-- Permutation-invariant single-integer signature of `A : EvenMatrix n`. -/
def evenSig {n : ℕ} (A : EvenMatrix n) : ℕ :=
  ∑ u : Fin n, (evenVKey A u + 1) ^ 3

theorem evenDeg_actEven {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : EvenMatrix n) (u : Fin n) :
    evenDeg (actEven σ A) u = evenDeg A (σ u) := by
  unfold evenDeg
  apply Finset.card_bij (fun v _ => σ v)
  · intro v hv; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
  · intro a _ b _ h; exact σ.injective h
  · intro w hw; exact ⟨σ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [actEven] using (Finset.mem_filter.mp hw).2⟩, by simp⟩

theorem evenVKey_actEven {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : EvenMatrix n) (u : Fin n) :
    evenVKey (actEven σ A) u = evenVKey A (σ u) := by
  unfold evenVKey
  have hd : evenDeg (actEven σ A) u = evenDeg A (σ u) := evenDeg_actEven σ A u
  have hs1 : (∑ v : Fin n, if (actEven σ A).1 u v = true then evenDeg (actEven σ A) v else 0) =
      ∑ w : Fin n, if A.1 (σ u) w = true then evenDeg A w else 0 := by
    apply Fintype.sum_equiv σ _ _ (fun v => by rw [evenDeg_actEven]; rfl)
  have hs2 : (∑ v : Fin n, if (actEven σ A).1 u v = true then evenDeg (actEven σ A) v * evenDeg (actEven σ A) v else 0) =
      ∑ w : Fin n, if A.1 (σ u) w = true then evenDeg A w * evenDeg A w else 0 := by
    apply Fintype.sum_equiv σ _ _ (fun v => by rw [evenDeg_actEven]; rfl)
  have htr : (∑ v : Fin n, if (actEven σ A).1 u v = true then
        (Finset.univ.filter (fun w : Fin n => (actEven σ A).1 u w = true ∧ (actEven σ A).1 v w = true)).card else 0) =
      ∑ v : Fin n, if A.1 (σ u) v = true then
        (Finset.univ.filter (fun w : Fin n => A.1 (σ u) w = true ∧ A.1 v w = true)).card else 0 := by
    apply Fintype.sum_equiv σ
    intro v
    change (if A.1 (σ u) (σ v) = true then
        (Finset.univ.filter (fun w : Fin n => A.1 (σ u) (σ w) = true ∧ A.1 (σ v) (σ w) = true)).card else 0) =
      if A.1 (σ u) (σ v) = true then
        (Finset.univ.filter (fun w : Fin n => A.1 (σ u) w = true ∧ A.1 (σ v) w = true)).card else 0
    by_cases h : A.1 (σ u) (σ v) = true
    · simp only [h, ↓reduceIte]
      apply Finset.card_bij (fun w _ => σ w)
      · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
      · intro a _ b _ h; exact σ.injective h
      · intro z hz; exact ⟨σ.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hz).2⟩, by simp⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
  rw [hd, hs1, htr, hs2]

theorem evenSig_actEven {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : EvenMatrix n) :
    evenSig (actEven σ A) = evenSig A := by
  unfold evenSig
  apply Fintype.sum_equiv σ _ _ (fun u => by rw [evenVKey_actEven])

/-- Fast `Masks8` computation of `evenSig`. -/
def evenSig8 (n : Nat) (g : Masks8) : Nat :=
  let dg := Masks8.degs8 g
  Masks8.sumLt n (fun u =>
    let d := dg.get u
    let s1 := Masks8.sumLt n (fun v => if g.adj u v then dg.get v else 0)
    let tr := Masks8.sumLt n (fun v => if g.adj u v then Masks8.popAnd8 (g.get u) (g.get v) else 0)
    let s2 := Masks8.sumLt n (fun v => if g.adj u v then dg.get v * dg.get v else 0)
    let k := d * 1000000 + s1 * 10000 + tr * 100 + s2
    (k + 1) ^ 3)

theorem evenSig8_eq {n : ℕ} (hn : n ≤ 8) {g : Masks8} (hg : isValidEven8 n g = true) :
    evenSig8 n g = evenSig (evenOfMasks8 hn g hg) := by
  have hclean := (isValidEven8_spec hn hg).1
  have hdeg : ∀ u : Fin n, (Masks8.degs8 g).get u.val = evenDeg (evenOfMasks8 hn g hg) u := by
    intro u
    rw [Masks8.degs8_get g (by omega), Masks8.pop8_get_eq_card hn (fun j hj _ => hclean.2 u.val j hj)]
    rfl
  unfold evenSig8 evenSig
  rw [Masks8.sumLt_eq_sum_fin]
  apply Finset.sum_congr rfl; intro u _
  unfold evenVKey
  rw [hdeg u]
  have hs1 : Masks8.sumLt n (fun v => if g.adj u.val v then (Masks8.degs8 g).get v else 0) =
      ∑ v : Fin n, if (evenOfMasks8 hn g hg).1 u v = true then evenDeg (evenOfMasks8 hn g hg) v else 0 := by
    rw [Masks8.sumLt_eq_sum_fin]
    apply Finset.sum_congr rfl; intro v _; rw [hdeg v]; rfl
  have hs2 : Masks8.sumLt n (fun v => if g.adj u.val v then (Masks8.degs8 g).get v * (Masks8.degs8 g).get v else 0) =
      ∑ v : Fin n, if (evenOfMasks8 hn g hg).1 u v = true then evenDeg (evenOfMasks8 hn g hg) v * evenDeg (evenOfMasks8 hn g hg) v else 0 := by
    rw [Masks8.sumLt_eq_sum_fin]
    apply Finset.sum_congr rfl; intro v _; rw [hdeg v]; rfl
  have htr : Masks8.sumLt n (fun v => if g.adj u.val v then Masks8.popAnd8 (g.get u.val) (g.get v) else 0) =
      ∑ v : Fin n, if (evenOfMasks8 hn g hg).1 u v = true then
        (Finset.univ.filter (fun w : Fin n => (evenOfMasks8 hn g hg).1 u w = true ∧ (evenOfMasks8 hn g hg).1 v w = true)).card else 0 := by
    rw [Masks8.sumLt_eq_sum_fin]
    apply Finset.sum_congr rfl; intro v _
    by_cases h : g.adj u.val v.val = true
    · have h' : (evenOfMasks8 hn g hg).1 u v = true := h
      simp only [h, h', ↓reduceIte]
      rw [Masks8.popAnd8_eq_pop8_and, Masks8.pop8_eq_card hn]
      · apply congr_arg Finset.card; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, Bool.and_eq_true, ← Masks8.adj_eq_testBit]
        rfl
      · intro j hj _
        rw [Nat.testBit_and, ← Masks8.adj_eq_testBit]
        simp [hclean.2 u.val j hj]
    · have h' : ¬ (evenOfMasks8 hn g hg).1 u v = true := h
      simp only [h, h', Bool.false_eq_true, ↓reduceIte]
  rw [hs1, htr, hs2]

/-- Vertex key for directed graphs `M : OrientedMatrix n`. -/
def dirVKey {n : ℕ} (M : OrientedMatrix n) (u : Fin n) : ℕ :=
  let od := M.toOrientedGraph.outDeg u
  let s1 := ∑ v : Fin n, if M.1 u v = true then M.toOrientedGraph.outDeg v else 0
  let tr := ∑ v : Fin n, if M.1 u v = true then
      (Finset.univ.filter (fun w : Fin n => M.1 u w = true ∧ M.1 v w = true)).card else 0
  let c3 := ∑ v : Fin n, if M.1 u v = true then
      (Finset.univ.filter (fun w : Fin n => M.1 v w = true ∧ M.1 w u = true)).card else 0
  od * 10000 + s1 * 100 + tr * 10 + c3

/-- Isomorphism-invariant single-integer signature of `M : OrientedMatrix n`. -/
def dirSig {n : ℕ} (M : OrientedMatrix n) : ℕ :=
  ∑ u : Fin n, (dirVKey M u + 1) ^ 3

theorem dirSig_iso {n : ℕ} {M₁ M₂ : OrientedMatrix n}
    (e : M₁.toOrientedGraph.Iso M₂.toOrientedGraph) :
    dirSig M₁ = dirSig M₂ := by
  have hadj : ∀ x y : Fin n, M₂.1 (e.toEquiv x) (e.toEquiv y) = true ↔ M₁.1 x y = true :=
    fun x y => e.map_adj x y
  have hod : ∀ x : Fin n, M₂.toOrientedGraph.outDeg (e.toEquiv x) = M₁.toOrientedGraph.outDeg x := by
    intro x
    have h := congr_arg Finset.card (e.map_outNbr x); rw [Finset.card_map] at h; exact h
  unfold dirSig
  apply Fintype.sum_equiv e.toEquiv
  intro x
  have hvk : dirVKey M₁ x = dirVKey M₂ (e.toEquiv x) := by
    unfold dirVKey
    rw [hod x]
    have hs1 : (∑ v : Fin n, if M₂.1 (e.toEquiv x) v = true then M₂.toOrientedGraph.outDeg v else 0) =
        ∑ v : Fin n, if M₁.1 x v = true then M₁.toOrientedGraph.outDeg v else 0 := by
      symm; apply Fintype.sum_equiv e.toEquiv _ _ (fun v => by simp [hadj, hod])
    have htr : (∑ v : Fin n, if M₂.1 (e.toEquiv x) v = true then
          (Finset.univ.filter (fun w : Fin n => M₂.1 (e.toEquiv x) w = true ∧ M₂.1 v w = true)).card else 0) =
        ∑ v : Fin n, if M₁.1 x v = true then
          (Finset.univ.filter (fun w : Fin n => M₁.1 x w = true ∧ M₁.1 v w = true)).card else 0 := by
      symm; apply Fintype.sum_equiv e.toEquiv; intro v
      by_cases hv : M₁.1 x v = true
      · have hv2 : M₂.1 (e.toEquiv x) (e.toEquiv v) = true := (hadj x v).mpr hv
        simp only [hv, hv2, ↓reduceIte]
        apply Finset.card_bij (fun w _ => e.toEquiv w)
        · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hw).2; exact ⟨(hadj x w).mpr h1, (hadj v w).mpr h2⟩⟩
        · intro a _ b _ h; exact e.toEquiv.injective h
        · intro z hz
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hz).2
          refine ⟨e.toEquiv.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
          · exact (hadj x (e.toEquiv.symm z)).mp (by simpa using h1)
          · exact (hadj v (e.toEquiv.symm z)).mp (by simpa using h2)
      · have hv2 : ¬ M₂.1 (e.toEquiv x) (e.toEquiv v) = true := fun h => hv ((hadj x v).mp h)
        simp only [hv, hv2, Bool.false_eq_true, ↓reduceIte]
    have hc3 : (∑ v : Fin n, if M₂.1 (e.toEquiv x) v = true then
          (Finset.univ.filter (fun w : Fin n => M₂.1 v w = true ∧ M₂.1 w (e.toEquiv x) = true)).card else 0) =
        ∑ v : Fin n, if M₁.1 x v = true then
          (Finset.univ.filter (fun w : Fin n => M₁.1 v w = true ∧ M₁.1 w x = true)).card else 0 := by
      symm; apply Fintype.sum_equiv e.toEquiv; intro v
      by_cases hv : M₁.1 x v = true
      · have hv2 : M₂.1 (e.toEquiv x) (e.toEquiv v) = true := (hadj x v).mpr hv
        simp only [hv, hv2, ↓reduceIte]
        apply Finset.card_bij (fun w _ => e.toEquiv w)
        · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hw).2; exact ⟨(hadj v w).mpr h1, (hadj w x).mpr h2⟩⟩
        · intro a _ b _ h; exact e.toEquiv.injective h
        · intro z hz
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hz).2
          refine ⟨e.toEquiv.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
          · exact (hadj v (e.toEquiv.symm z)).mp (by simpa using h1)
          · exact (hadj (e.toEquiv.symm z) x).mp (by simpa using h2)
      · have hv2 : ¬ M₂.1 (e.toEquiv x) (e.toEquiv v) = true := fun h => hv ((hadj x v).mp h)
        simp only [hv, hv2, Bool.false_eq_true, ↓reduceIte]
    rw [hs1, htr, hc3]
  rw [hvk]

/-- Fast `Masks8` computation of `dirSig`. -/
def dirSig8 (n : Nat) (g : Masks8) : Nat :=
  let od := Masks8.degs8 g
  let gc := Masks8.converse8 n g
  Masks8.sumLt n (fun u =>
    let d := od.get u
    let s1 := Masks8.sumLt n (fun v => if g.adj u v then od.get v else 0)
    let tr := Masks8.sumLt n (fun v => if g.adj u v then Masks8.popAnd8 (g.get u) (g.get v) else 0)
    let c3 := Masks8.sumLt n (fun v => if g.adj u v then Masks8.popAnd8 (g.get v) (gc.get u) else 0)
    let k := d * 10000 + s1 * 100 + tr * 10 + c3
    (k + 1) ^ 3)

theorem dirSig8_eq {n : ℕ} (hn : n ≤ 8) {g : Masks8} (hg : isValidOrient8 n g = true) :
    dirSig8 n g = dirSig (orientOfMasks8 hn g hg) := by
  have hclean := (isValidOrient8_spec hn hg).1
  have hod : ∀ u : Fin n, (Masks8.degs8 g).get u.val = (orientOfMasks8 hn g hg).toOrientedGraph.outDeg u := by
    intro u
    rw [Masks8.degs8_get g (by omega), Masks8.pop8_get_eq_card hn (fun j hj _ => hclean.2 u.val j hj)]
    rfl
  unfold dirSig8 dirSig
  rw [Masks8.sumLt_eq_sum_fin]
  apply Finset.sum_congr rfl; intro u _
  unfold dirVKey
  rw [hod u]
  have hs1 : Masks8.sumLt n (fun v => if g.adj u.val v then (Masks8.degs8 g).get v else 0) =
      ∑ v : Fin n, if (orientOfMasks8 hn g hg).1 u v = true then (orientOfMasks8 hn g hg).toOrientedGraph.outDeg v else 0 := by
    rw [Masks8.sumLt_eq_sum_fin]
    apply Finset.sum_congr rfl; intro v _; rw [hod v]; rfl
  have htr : Masks8.sumLt n (fun v => if g.adj u.val v then Masks8.popAnd8 (g.get u.val) (g.get v) else 0) =
      ∑ v : Fin n, if (orientOfMasks8 hn g hg).1 u v = true then
        (Finset.univ.filter (fun w : Fin n => (orientOfMasks8 hn g hg).1 u w = true ∧ (orientOfMasks8 hn g hg).1 v w = true)).card else 0 := by
    rw [Masks8.sumLt_eq_sum_fin]
    apply Finset.sum_congr rfl; intro v _
    by_cases h : g.adj u.val v.val = true
    · have h' : (orientOfMasks8 hn g hg).1 u v = true := h
      simp only [h, h', ↓reduceIte]
      rw [Masks8.popAnd8_eq_pop8_and, Masks8.pop8_eq_card hn]
      · apply congr_arg Finset.card; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, Bool.and_eq_true, ← Masks8.adj_eq_testBit]
        rfl
      · intro j hj _
        rw [Nat.testBit_and, ← Masks8.adj_eq_testBit]
        simp [hclean.2 u.val j hj]
    · have h' : ¬ (orientOfMasks8 hn g hg).1 u v = true := h
      simp only [h, h', Bool.false_eq_true, ↓reduceIte]
  have hc3 : Masks8.sumLt n (fun v => if g.adj u.val v then Masks8.popAnd8 (g.get v) ((Masks8.converse8 n g).get u.val) else 0) =
      ∑ v : Fin n, if (orientOfMasks8 hn g hg).1 u v = true then
        (Finset.univ.filter (fun w : Fin n => (orientOfMasks8 hn g hg).1 v w = true ∧ (orientOfMasks8 hn g hg).1 w u = true)).card else 0 := by
    rw [Masks8.sumLt_eq_sum_fin]
    apply Finset.sum_congr rfl; intro v _
    by_cases h : g.adj u.val v.val = true
    · have h' : (orientOfMasks8 hn g hg).1 u v = true := h
      simp only [h, h', ↓reduceIte]
      rw [Masks8.popAnd8_eq_pop8_and, Masks8.pop8_eq_card hn]
      · apply congr_arg Finset.card; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_and, Bool.and_eq_true, ← Masks8.adj_eq_testBit]
        change (g.adj v.val w.val = true ∧ (Masks8.converse8 n g).adj u.val w.val = true) ↔
          (g.adj v.val w.val = true ∧ g.adj w.val u.val = true)
        rw [Masks8.converse8_adj n g (by omega)]
        have hw8 : w.val < 8 := by omega
        simp [hw8, w.isLt]
      · intro j hj _
        rw [Nat.testBit_and, ← Masks8.adj_eq_testBit]
        simp [hclean.2 v.val j hj]
    · have h' : ¬ (orientOfMasks8 hn g hg).1 u v = true := h
      simp only [h, h', Bool.false_eq_true, ↓reduceIte]
  rw [hs1, htr, hc3]

/-! ## Section 5: Exact Backtracking Automorphism Counter (`countSymAut8`) -/

/-- Check whether `g.adj i j == g.adj v pj` for all `0 ≤ j < i`, where `p = [σ(i-1), ..., σ(0)]`. -/
def checkPrevAut (g : Masks8) (i v : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | j, pj :: rest => (g.adj i j == g.adj v pj) && checkPrevAut g i v (j - 1) rest

/-- Structurally recursive backtracking counter of automorphisms of `g` extending reverse partial map `p`. -/
def countSymAutLoop (n : Nat) (g dg : Masks8) : Nat → Nat → List Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 1
  | fuel + 1, i, p, used, m =>
      Masks8.sumLt m (fun v =>
        if !Masks8.bit8 used v && dg.get v == dg.get i &&
           checkPrevAut g i v (i - 1) p then
          countSymAutLoop n g dg fuel (i + 1) (v :: p) (used + Masks8.pow2_8 v) n
        else 0)

private theorem countSymAutLoop_succ_zero (n : Nat) (g dg : Masks8) (fuel i : Nat) (p : List Nat) (used : Nat) :
    countSymAutLoop n g dg (fuel + 1) i p used 0 = 0 := rfl

private theorem countSymAutLoop_succ_succ (n : Nat) (g dg : Masks8) (fuel i : Nat) (p : List Nat) (used v : Nat) :
    countSymAutLoop n g dg (fuel + 1) i p used (v + 1) =
      let rest := countSymAutLoop n g dg (fuel + 1) i p used v
      if !used.testBit v && dg.get v == dg.get i &&
         checkPrevAut g i v (i - 1) p then
        rest + countSymAutLoop n g dg fuel (i + 1) (v :: p) (used + Masks8.pow2_8 v) n
      else rest := by
  change countSymAutLoop n g dg (fuel + 1) i p used v +
    (if !Masks8.bit8 used v && dg.get v == dg.get i && checkPrevAut g i v (i - 1) p then
      countSymAutLoop n g dg fuel (i + 1) (v :: p) (used + Masks8.pow2_8 v) n else 0) = _
  rw [Masks8.bit8_eq_testBit]
  split_ifs <;> simp

/-- Total number of automorphisms of symmetric `g` on `n ≤ 8` vertices. -/
def countSymAut8 (n : Nat) (g : Masks8) : Nat :=
  countSymAutLoop n g (Masks8.degs8 g) n 0 [] 0 n

/-- Predicate saying `σ : Equiv.Perm (Fin n)` matches reverse prefix `p` of length `i`. -/
private def MatchesRevPrefix {n : ℕ} (i : ℕ) (p : List Nat) (σ : Equiv.Perm (Fin n)) : Prop :=
  p.length = i ∧ ∀ (k : Fin n), k.val < i → (σ k).val = p.getD (i - 1 - k.val) 0

private instance matchesRevPrefixDecidable {n : ℕ} (i : ℕ) (p : List Nat) (σ : Equiv.Perm (Fin n)) :
    Decidable (MatchesRevPrefix i p σ) :=
  inferInstanceAs (Decidable (p.length = i ∧ ∀ (k : Fin n), k.val < i → (σ k).val = p.getD (i - 1 - k.val) 0))

private theorem checkPrevAut_iff (g : Masks8) (row v : ℕ) :
    ∀ (k : ℕ) (p : List Nat), p.length = k →
      (checkPrevAut g row v (k - 1) p = true ↔
        ∀ (j : ℕ), j < k → g.adj row j = g.adj v (p.getD (k - 1 - j) 0)) := by
  intro k
  induction k with
  | zero =>
    intro p hp
    cases p with
    | nil => simp [checkPrevAut]
    | cons _ _ => simp at hp
  | succ k ih =>
    intro p hp
    cases p with
    | nil => simp at hp
    | cons a rest =>
      have hlen : rest.length = k := by simpa using hp
      simp only [Nat.add_sub_cancel, checkPrevAut, Bool.and_eq_true, beq_iff_eq]
      rw [ih rest hlen]
      constructor
      · rintro ⟨ha, hrest⟩ j hj
        by_cases hjk : j = k
        · subst hjk; simpa using ha
        · have hlt : j < k := by omega
          have hsub : k - j = (k - 1 - j) + 1 := by omega
          rw [hsub]
          simpa using hrest j hlt
      · intro hall
        refine ⟨by simpa using hall k (by omega), fun j hj => ?_⟩
        have hsub : k - j = (k - 1 - j) + 1 := by omega
        have := hall j (by omega)
        rw [hsub] at this
        simpa using this

private theorem matchesRevPrefix_cons {n : ℕ} {i : ℕ} (hi : i < n) {p : List Nat}
    {v : Fin n} {σ : Equiv.Perm (Fin n)} :
    MatchesRevPrefix (i + 1) (v.val :: p) σ ↔
      MatchesRevPrefix i p σ ∧ σ ⟨i, hi⟩ = v := by
  unfold MatchesRevPrefix
  constructor
  · rintro ⟨hlen, hall⟩
    have hpi : p.length = i := by simpa using hlen
    have hsi : σ ⟨i, hi⟩ = v := by
      apply Fin.ext
      have := hall ⟨i, hi⟩ (Nat.lt_succ_self i)
      simpa using this
    refine ⟨⟨hpi, fun k hk => ?_⟩, hsi⟩
    have := hall k (by omega)
    have hsub : i - k.val = (i - 1 - k.val) + 1 := by omega
    rw [Nat.add_sub_cancel, hsub] at this
    simpa using this
  · rintro ⟨⟨hpi, hall⟩, hsi⟩
    refine ⟨by simpa using hpi, fun k hk => ?_⟩
    by_cases hki : k.val = i
    · have hkeq : k = ⟨i, hi⟩ := Fin.ext hki
      subst hkeq; simp [hsi]
    · have hlt : k.val < i := by omega
      have hsub : i - k.val = (i - 1 - k.val) + 1 := by omega
      rw [Nat.add_sub_cancel, hsub]
      simpa using hall k hlt

private theorem countSymAutLoop_eq_card {n : ℕ} (hn : n ≤ 8) {g : Masks8} (hg : isValidEven8 n g = true) :
    ∀ (fuel i : ℕ), fuel + i = n →
      ∀ (p : List Nat) (used : Nat),
        p.length = i →
        (∀ k < i, p.getD (i - 1 - k) 0 < n) →
        (∀ u < n, used.testBit u = true ↔ ∃ k < i, p.getD (i - 1 - k) 0 = u) →
        (∀ k₁ k₂, k₁ < i → k₂ < i → g.adj k₁ k₂ = g.adj (p.getD (i - 1 - k₁) 0) (p.getD (i - 1 - k₂) 0)) →
        (∀ k₁ k₂, k₁ < i → k₂ < i → p.getD (i - 1 - k₁) 0 = p.getD (i - 1 - k₂) 0 → k₁ = k₂) →
        ∀ (m : ℕ), m ≤ n →
          countSymAutLoop n g (Masks8.degs8 g) fuel i p used m =
            (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
              actEven σ (evenOfMasks8 hn g hg) = evenOfMasks8 hn g hg ∧
              MatchesRevPrefix i p σ ∧
              (∀ k : Fin n, k.val = i → (σ k).val < m))).card := by
  have hspec := isValidEven8_spec hn hg
  have hdeg : ∀ u : Fin n, (Masks8.degs8 g).get u.val = evenDeg (evenOfMasks8 hn g hg) u := by
    intro u
    rw [Masks8.degs8_get g (by omega), Masks8.pop8_get_eq_card hn (fun j hj _ => hspec.1.2 u.val j hj)]
    rfl
  intro fuel
  induction fuel with
  | zero =>
    intro i hfi p used hplen hplt hused hadj hinj m hm
    have hin : i = n := by omega
    subst hin
    simp only [countSymAutLoop]
    -- Build the unique permutation σ : Equiv.Perm (Fin i) from p!
    let f : Fin i → Fin i := fun k => ⟨p.getD (i - 1 - k.val) 0, hplt k.val k.isLt⟩
    have hfinj : Function.Injective f := fun a b hab =>
      Fin.ext (hinj a.val b.val a.isLt b.isLt (congr_arg Fin.val hab))
    let σ₀ : Equiv.Perm (Fin i) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hσ₀_stab : actEven σ₀ (evenOfMasks8 hn g hg) = evenOfMasks8 hn g hg := by
      apply Subtype.ext; funext a b
      exact (hadj a.val b.val a.isLt b.isLt).symm
    have hσ₀_pref : MatchesRevPrefix i p σ₀ := ⟨hplen, fun k _ => rfl⟩
    have hset : Finset.univ.filter (fun σ : Equiv.Perm (Fin i) =>
        actEven σ (evenOfMasks8 hn g hg) = evenOfMasks8 hn g hg ∧
        MatchesRevPrefix i p σ ∧ (∀ k : Fin i, k.val = i → (σ k).val < m)) = {σ₀} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hpref, _⟩
        ext k; exact hpref.2 k k.isLt
      · rintro rfl
        exact ⟨hσ₀_stab, hσ₀_pref, fun k hk => absurd hk (ne_of_lt k.isLt)⟩
    rw [hset, Finset.card_singleton]
  | succ fuel ih =>
    intro i hfi p used hplen hplt hused hadj hinj m hm
    have hi : i < n := by omega
    induction m with
    | zero =>
      rw [countSymAutLoop_succ_zero]
      symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      have hlt0 := (Finset.mem_filter.mp hσ).2.2.2 ⟨i, hi⟩ rfl
      omega
    | succ v ihv =>
      have hv : v < n := by omega
      have hihv := ihv (by omega)
      rw [countSymAutLoop_succ_succ]
      -- Split the Finset filter into (σ i < v) ⊔ (σ i = v)
      let Slt := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        actEven σ (evenOfMasks8 hn g hg) = evenOfMasks8 hn g hg ∧
        MatchesRevPrefix i p σ ∧ (∀ k : Fin n, k.val = i → (σ k).val < v))
      let Seq := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        actEven σ (evenOfMasks8 hn g hg) = evenOfMasks8 hn g hg ∧
        MatchesRevPrefix i p σ ∧ σ ⟨i, hi⟩ = ⟨v, hv⟩)
      have hunion : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          actEven σ (evenOfMasks8 hn g hg) = evenOfMasks8 hn g hg ∧
          MatchesRevPrefix i p σ ∧ (∀ k : Fin n, k.val = i → (σ k).val < v + 1)) = Slt ∪ Seq := by
        ext σ
        simp only [Slt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2, h3⟩
          have hlt := h3 ⟨i, hi⟩ rfl
          by_cases hEq : (σ ⟨i, hi⟩).val = v
          · exact Or.inr ⟨h1, h2, Fin.ext hEq⟩
          · exact Or.inl ⟨h1, h2, fun k hk => by have : k = ⟨i, hi⟩ := Fin.ext hk; subst this; omega⟩
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · exact ⟨h1, h2, fun k hk => by have := h3 k hk; omega⟩
          · exact ⟨h1, h2, fun k hk => by have : k = ⟨i, hi⟩ := Fin.ext hk; subst this; rw [h3]; exact Nat.lt_succ_self v⟩
      have hdisj : Disjoint Slt Seq := by
        rw [Finset.disjoint_left]; intro σ h1 h2
        have hlt := (Finset.mem_filter.mp h1).2.2.2 ⟨i, hi⟩ rfl
        have heq := (Finset.mem_filter.mp h2).2.2.2
        rw [heq] at hlt; exact lt_irrefl v hlt
      rw [hunion, Finset.card_union_of_disjoint hdisj, hihv]
      -- Now match the branch on v!
      by_cases hcond : (!used.testBit v && (Masks8.degs8 g).get v == (Masks8.degs8 g).get i &&
          checkPrevAut g i v (i - 1) p) = true
      · simp only [hcond, ↓reduceIte]
        congr 1
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
        rcases hcond with ⟨⟨hnotused, hdegeq⟩, hprev⟩
        have hprev' := (checkPrevAut_iff g i v i p hplen).mp hprev
        have hv_fresh : ∀ k < i, p.getD (i - 1 - k) 0 ≠ v := by
          intro k hk hEq
          have := (hused v hv).mpr ⟨k, hk, hEq⟩
          rw [hnotused] at this; exact Bool.noConfusion this
        have hrec := ih (i + 1) (by omega) (v :: p) (used + Masks8.pow2_8 v)
          (by simpa using hplen)
          (fun k hk => by
            by_cases hki : k = i
            · subst hki; simpa using hv
            · have hsub : i - k = (i - 1 - k) + 1 := by omega
              rw [Nat.add_sub_cancel, hsub]; simpa using hplt k (by omega))
          (fun u hu => by
            rw [Masks8.pow2_8_eq, Masks8.testBit_add_pow2_of_false v used u hnotused,
                Bool.or_eq_true, decide_eq_true_eq, hused u hu]
            constructor
            · rintro (⟨k, hk, heq⟩ | rfl)
              · refine ⟨k, by omega, ?_⟩
                have hsub : i - k = (i - 1 - k) + 1 := by omega
                rw [Nat.add_sub_cancel, hsub]; simpa using heq
              · exact ⟨i, by omega, by simp⟩
            · rintro ⟨k, hk, heq⟩
              by_cases hki : k = i
              · subst hki; right; simpa using heq.symm
              · left; refine ⟨k, by omega, ?_⟩
                have hsub : i - k = (i - 1 - k) + 1 := by omega
                rw [Nat.add_sub_cancel, hsub] at heq; simpa using heq)
          (fun k₁ k₂ hk₁ hk₂ => by
            by_cases h1 : k₁ = i <;> by_cases h2 : k₂ = i
            · subst k₁; subst k₂
              simp [hspec.2.1 ⟨i, hi⟩, hspec.2.1 ⟨v, hv⟩]
            · subst k₁
              have hsub : i - k₂ = (i - 1 - k₂) + 1 := by omega
              rw [Nat.add_sub_cancel, hsub]; simpa using hprev' k₂ (by omega)
            · subst k₂
              have hsub : i - k₁ = (i - 1 - k₁) + 1 := by omega
              rw [Nat.add_sub_cancel, hsub]
              simp only [Nat.sub_self, List.getD_cons_zero, List.getD_cons_succ]
              have hsym1 := hspec.2.2.1 ⟨k₁, by omega⟩ ⟨i, hi⟩
              have hsym2 := hspec.2.2.1 ⟨p.getD (i - 1 - k₁) 0, hplt k₁ (by omega)⟩ ⟨v, hv⟩
              rw [hsym1, hsym2]; exact hprev' k₁ (by omega)
            · have hsub1 : i - k₁ = (i - 1 - k₁) + 1 := by omega
              have hsub2 : i - k₂ = (i - 1 - k₂) + 1 := by omega
              rw [Nat.add_sub_cancel, hsub1, hsub2]; simpa using hadj k₁ k₂ (by omega) (by omega))
          (fun k₁ k₂ hk₁ hk₂ heq => by
            by_cases h1 : k₁ = i <;> by_cases h2 : k₂ = i
            · exact h1.trans h2.symm
            · subst k₁
              have hsub2 : i - k₂ = (i - 1 - k₂) + 1 := by omega
              rw [Nat.add_sub_cancel, hsub2] at heq
              exact absurd (by simpa using heq.symm) (hv_fresh k₂ (by omega))
            · subst k₂
              have hsub1 : i - k₁ = (i - 1 - k₁) + 1 := by omega
              rw [Nat.add_sub_cancel, hsub1] at heq
              exact absurd (by simpa using heq) (hv_fresh k₁ (by omega))
            · have hsub1 : i - k₁ = (i - 1 - k₁) + 1 := by omega
              have hsub2 : i - k₂ = (i - 1 - k₂) + 1 := by omega
              rw [Nat.add_sub_cancel, hsub1, hsub2] at heq
              exact hinj k₁ k₂ (by omega) (by omega) (by simpa using heq))
          n le_rfl
        rw [hrec]
        apply congr_arg Finset.card; ext σ
        simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [matchesRevPrefix_cons (v := ⟨v, hv⟩) hi]
        constructor
        · rintro ⟨h1, ⟨h2, h3⟩, _⟩; exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨h1, ⟨h2, h3⟩, fun k _ => (σ k).isLt⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        -- Show Seq is empty!
        have hemp : Seq.card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro σ hσ
          rcases (Finset.mem_filter.mp hσ).2 with ⟨hstab, hpref, hσi⟩
          apply hcond
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · by_contra htrue
            have htb : used.testBit v = true := Bool.eq_true_of_not_eq_false htrue
            rcases (hused v hv).mp htb with ⟨k, hk, hEq⟩
            have hσk : (σ ⟨k, by omega⟩).val = v := (hpref.2 ⟨k, by omega⟩ hk).trans hEq
            have hinjσ := σ.injective (Fin.ext (hσk.trans (congr_arg Fin.val hσi).symm))
            have : k = i := congr_arg Fin.val hinjσ
            omega
          · rw [hdeg ⟨v, hv⟩, hdeg ⟨i, hi⟩]
            have h := evenDeg_actEven σ (evenOfMasks8 hn g hg) ⟨i, hi⟩
            rw [hstab, hσi] at h; exact h.symm
          · rw [checkPrevAut_iff g i v i p hplen]
            intro k hk
            have hmat := congr_fun (congr_fun (congr_arg Subtype.val hstab) ⟨i, hi⟩) ⟨k, by omega⟩
            dsimp only [actEven, evenOfMasks8] at hmat
            rw [hσi, hpref.2 ⟨k, by omega⟩ hk] at hmat
            exact hmat.symm
        rw [hemp, add_zero]

/-- Exact soundness of `countSymAut8` against `(stabEven (evenOfMasks8 hn g hg)).card`. -/
theorem countSymAut8_eq_card {n : ℕ} (hn : n ≤ 8) {g : Masks8} (hg : isValidEven8 n g = true) :
    countSymAut8 n g = (stabEven (evenOfMasks8 hn g hg)).card := by
  unfold countSymAut8 stabEven
  have h := countSymAutLoop_eq_card hn hg n 0 (by omega) [] 0 rfl
    (fun _ hk => absurd hk (Nat.not_lt_zero _))
    (fun u _ => by simp)
    (fun _ _ hk => absurd hk (Nat.not_lt_zero _))
    (fun _ _ hk => absurd hk (Nat.not_lt_zero _))
    n le_rfl
  rw [h]
  apply congr_arg Finset.card; ext σ
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, MatchesRevPrefix]
  constructor
  · rintro ⟨h1, _, _⟩; exact h1
  · intro h1; exact ⟨h1, ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩, fun k _ => (σ k).isLt⟩

/-- Stabilizer cardinality of empty or complete graph on `Fin n` is `n!`. -/
theorem stabEven_const_eq_factorial {n : ℕ} (A : EvenMatrix n)
    (hconst : ∀ σ : Equiv.Perm (Fin n), actEven σ A = A) :
    (stabEven A).card = Nat.factorial n := by
  unfold stabEven
  have : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => actEven σ A = A) = Finset.univ := by
    ext σ; simp [hconst σ]
  rw [this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-! ## Section 6: Exact Backtracking Eulerian Orientation Counter (`eulerCheck8`) & Directed Iso Checker -/

/-- Check whether `p : List Nat` defines a valid directed isomorphism from `g1` to `g2` on `n` vertices. -/
def checkDirIsoPerm (n : Nat) (g1 g2 : Masks8) (p : List Nat) : Bool :=
  (p.length == n) &&
  Masks8.allLt n (fun i => p.getD i n < n) &&
  Masks8.allLt n (fun i => Masks8.allLt n (fun j => (i == j) || (p.getD i n != p.getD j n))) &&
  Masks8.allLt n (fun i => Masks8.allLt n (fun j => g1.adj i j == g2.adj (p.getD i n) (p.getD j n)))

theorem checkDirIsoPerm_sound {n : ℕ} (_hn : n ≤ 8) {g1 g2 : Masks8} {p : List Nat}
    (M1 M2 : OrientedMatrix n)
    (hM1 : ∀ u v : Fin n, M1.1 u v = g1.adj u.val v.val)
    (hM2 : ∀ u v : Fin n, M2.1 u v = g2.adj u.val v.val)
    (hchk : checkDirIsoPerm n g1 g2 p = true) :
    Nonempty (M1.toOrientedGraph.Iso M2.toOrientedGraph) := by
  unfold checkDirIsoPerm at hchk
  simp only [Bool.and_eq_true, Masks8.allLt_eq_true, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨_, hlt⟩, hinj⟩, hadj⟩
  let f : Fin n → Fin n := fun i => ⟨p.getD i.val n, hlt i.val i.isLt⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    rcases hinj a.val a.isLt b.val b.isLt with hEq | hne
    · exact Fin.ext hEq
    · exact absurd (congr_arg Fin.val hab) hne
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨⟨e, fun u v => ?_⟩⟩
  change M1.1 u v = true ↔ M2.1 (e u) (e v) = true
  rw [hM1, hM2]
  have ha := hadj u.val u.isLt v.val v.isLt
  simp [e, f, ha]

/-- Structurally recursive check that vertex `i` in `g1` matches `v` in `g2` against mapped prefix `p`. -/
def checkPrevDir (g1 g2 : Masks8) (i v : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | j, pj :: rest =>
      (g1.adj i j == g2.adj v pj) && (g1.adj j i == g2.adj pj v) && checkPrevDir g1 g2 i v (j - 1) rest

/-- Structurally recursive first-`some` search over `0 ≤ v < m`. -/
def firstSomeLt {α : Type*} (f : Nat → Option α) : Nat → Option α
  | 0 => none
  | v + 1 =>
      match f v with
      | some res => some res
      | none => firstSomeLt f v

/-- Structurally recursive backtracking directed-isomorphism finder returning a witness permutation list. -/
def findDirIsoLoop (n : Nat) (g1 g2 d1 d2 : Masks8) : Nat → Nat → List Nat → Nat → Nat → Option (List Nat)
  | 0, _, p, _, _ => some p.reverse
  | fuel + 1, i, p, used, m =>
      firstSomeLt (fun v =>
        if !Masks8.bit8 used v && d2.get v == d1.get i && checkPrevDir g1 g2 i v (i - 1) p then
          findDirIsoLoop n g1 g2 d1 d2 fuel (i + 1) (v :: p) (used + Masks8.pow2_8 v) n
        else none) m

/-- Check whether `g` is isomorphic to some graph in `oreps` (sound via `checkDirIsoPerm`). -/
def matchesAnyRep8 (n : Nat) (oreps : List Masks8) (g : Masks8) : Bool :=
  let dg := Masks8.degs8 g
  oreps.any (fun r =>
    match findDirIsoLoop n g r dg (Masks8.degs8 r) n 0 [] 0 n with
    | some p => checkDirIsoPerm n g r p
    | none => false)

theorem matchesAnyRep8_sound {n : ℕ} (hn : n ≤ 8) (oreps : List Masks8)
    (hvalid : ∀ r ∈ oreps, isValidOrient8 n r = true)
    {g : Masks8} (M : OrientedMatrix n) (hM : ∀ u v : Fin n, M.1 u v = g.adj u.val v.val)
    (h : matchesAnyRep8 n oreps g = true) :
    ∃ r : Masks8, ∃ hr : r ∈ oreps,
      Nonempty (M.toOrientedGraph.Iso (orientOfMasks8 hn r (hvalid r hr)).toOrientedGraph) := by
  unfold matchesAnyRep8 at h
  rw [List.any_eq_true] at h
  rcases h with ⟨r, hr, hmatch⟩
  cases hfind : findDirIsoLoop n g r (Masks8.degs8 g) (Masks8.degs8 r) n 0 [] 0 n with
  | none => rw [hfind] at hmatch; exact Bool.noConfusion hmatch
  | some p =>
    rw [hfind] at hmatch
    exact ⟨r, hr, checkDirIsoPerm_sound hn M (orientOfMasks8 hn r (hvalid r hr)) hM (fun _ _ => rfl) hmatch⟩

/-- Exact backtracking enumerator of all Eulerian orientations of an undirected edge list `edges`,
returning `(tightCount, converseFailCount)`. -/
def eulerCheck8 (n : Nat) : List (Nat × Nat) → Masks8 → Masks8 → Masks8 → Nat × Nat
  | [], outM, _, _ =>
      if Masks8.isTight8 n outM then
        if Masks8.isConverseTight8 n outM then (1, 0) else (1, 1)
      else (0, 0)
  | (u, v) :: rest, outM, outRem, inRem =>
      let r1 :=
        if 0 < outRem.get u && 0 < inRem.get v then
          eulerCheck8 n rest (outM.setBit u v) (outRem.dec u) (inRem.dec v)
        else (0, 0)
      let r2 :=
        if 0 < outRem.get v && 0 < inRem.get u then
          eulerCheck8 n rest (outM.setBit v u) (outRem.dec v) (inRem.dec u)
        else (0, 0)
      (r1.1 + r2.1, r1.2 + r2.2)

/-- Variant of `eulerCheck8` that also verifies every tight Eulerian orientation matches one of `oreps`. -/
def eulerCovers8 (n : Nat) (oreps : List Masks8) : List (Nat × Nat) → Masks8 → Masks8 → Masks8 → Bool
  | [], outM, _, _ =>
      if Masks8.isTight8 n outM then matchesAnyRep8 n oreps outM else true
  | (u, v) :: rest, outM, outRem, inRem =>
      let b1 :=
        if 0 < outRem.get u && 0 < inRem.get v then
          eulerCovers8 n oreps rest (outM.setBit u v) (outRem.dec u) (inRem.dec v)
        else true
      let b2 :=
        if 0 < outRem.get v && 0 < inRem.get u then
          eulerCovers8 n oreps rest (outM.setBit v u) (outRem.dec v) (inRem.dec u)
        else true
      b1 && b2

/-- Undirected edge list of a symmetric `g : Masks8` on `n` vertices (`u < v`). -/
def edgesOf8 (n : Nat) (g : Masks8) : List (Nat × Nat) :=
  (List.range n).flatMap (fun u =>
    ((List.range n).filter (fun v => u < v && g.adj u v)).map (fun v => (u, v)))

/-- Partial-orientation state invariant linking `(edges, outM, outRem, inRem)` to `A : EvenMatrix n`. -/
def EulerStateInv {n : ℕ} (A : EvenMatrix n) (edges : List (Nat × Nat))
    (outM outRem inRem : Masks8) : Prop :=
  Masks8.Clean n outM ∧
  edges.Nodup ∧
  (∀ e ∈ edges, e.1 < e.2 ∧ e.2 < n ∧
    (∀ (h1 : e.1 < n) (h2 : e.2 < n), A.1 ⟨e.1, h1⟩ ⟨e.2, h2⟩ = true) ∧
    outM.adj e.1 e.2 = false ∧ outM.adj e.2 e.1 = false) ∧
  (∀ u v : Fin n, u < v → A.1 u v = true →
    ((u.val, v.val) ∈ edges ∧ outM.adj u.val v.val = false ∧ outM.adj v.val u.val = false) ∨
    ((u.val, v.val) ∉ edges ∧ ((outM.adj u.val v.val = true ∧ outM.adj v.val u.val = false) ∨
                                (outM.adj u.val v.val = false ∧ outM.adj v.val u.val = true)))) ∧
  (∀ u v : Fin n, A.1 u v = false → outM.adj u.val v.val = false) ∧
  (∀ u : Fin n, outRem.get u.val + Masks8.pop8 (outM.get u.val) = evenDeg A u / 2) ∧
  (∀ u : Fin n, inRem.get u.val + Masks8.pop8 ((Masks8.converse8 n outM).get u.val) = evenDeg A u / 2)

/-- Whether `M : OrientedMatrix n` extends the partial orientation `outM`. -/
def ExtendsMask {n : ℕ} (outM : Masks8) (M : OrientedMatrix n) : Prop :=
  ∀ u v : Fin n, outM.adj u.val v.val = true → M.1 u v = true

instance extendsMaskDecidable {n : ℕ} (outM : Masks8) (M : OrientedMatrix n) :
    Decidable (ExtendsMask outM M) :=
  inferInstanceAs (Decidable (∀ u v : Fin n, outM.adj u.val v.val = true → M.1 u v = true))

private theorem eulerStateInv_step {n : ℕ} (hn : n ≤ 8) {A : EvenMatrix n}
    {u v : Nat} {rest : List (Nat × Nat)} {outM outRem inRem : Masks8}
    (hinv : EulerStateInv A ((u, v) :: rest) outM outRem inRem)
    (a b : Nat) (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u))
    (hout : 0 < outRem.get a) (hin : 0 < inRem.get b) :
    EulerStateInv A rest (outM.setBit a b) (outRem.dec a) (inRem.dec b) := by
  rcases hinv with ⟨hclean, hnodup, he_in, he_all, he_zero, hout_eq, hin_eq⟩
  have huv_prop := he_in (u, v) (List.mem_cons_self ..)
  have hnodup' := (List.nodup_cons.mp hnodup)
  have ha_lt : a < n := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hb_lt : b < n := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hab_ne : a ≠ b := by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hab_false : outM.adj a b = false := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv_prop.2.2.2.1
    · exact huv_prop.2.2.2.2
  have hba_false : outM.adj b a = false := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv_prop.2.2.2.2
    · exact huv_prop.2.2.2.1
  have hclean' : Masks8.Clean n (outM.setBit a b) := Masks8.clean_setBit hn hclean ha_lt hb_lt
  refine ⟨hclean', hnodup'.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    have he' := he_in e (List.mem_cons_of_mem _ he)
    have hne_uv : e ≠ (u, v) := fun hEq => hnodup'.1 (hEq ▸ he)
    have hne_ab : ¬ (e.1 = a ∧ e.2 = b) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; exact hne_uv (Prod.ext h1 h2)
      · rintro ⟨h1, h2⟩; omega
    have hne_ba : ¬ (e.2 = a ∧ e.1 = b) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; omega
      · rintro ⟨h1, h2⟩; exact hne_uv (Prod.ext h2 h1)
    refine ⟨he'.1, he'.2.1, he'.2.2.1, ?_, ?_⟩
    · rw [Masks8.adj_setBit outM (by omega), he'.2.2.2.1]; simp; tauto
    · rw [Masks8.adj_setBit outM (by omega), he'.2.2.2.2]; simp; tauto
  · intro x y hxy hAxy
    by_cases hEq : (x.val, y.val) = (u, v)
    · have hx : x.val = u := congr_arg Prod.fst hEq
      have hy : y.val = v := congr_arg Prod.snd hEq
      right
      refine ⟨fun hmem => hnodup'.1 (hEq ▸ hmem), ?_⟩
      rw [Masks8.adj_setBit outM (by omega), Masks8.adj_setBit outM (by omega)]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; simp [hx, hy, hab_false, hba_false, Ne.symm hab_ne]
      · right; simp [hx, hy, hab_false, hba_false, hab_ne]
    · rcases he_all x y hxy hAxy with ⟨hmem, h1, h2⟩ | ⟨hnot, hor⟩
      · have hrest : (x.val, y.val) ∈ rest := by
          rcases List.mem_cons.mp hmem with h | h
          · exact absurd h hEq
          · exact h
        left
        have hne_ab : ¬ (x.val = a ∧ y.val = b) := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rintro ⟨h1', h2'⟩; exact hEq (Prod.ext h1' h2')
          · rintro ⟨h1', h2'⟩; omega
        have hne_ba : ¬ (y.val = a ∧ x.val = b) := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rintro ⟨h1', h2'⟩; omega
          · rintro ⟨h1', h2'⟩; exact hEq (Prod.ext h2' h1')
        refine ⟨hrest, ?_, ?_⟩
        · rw [Masks8.adj_setBit outM (by omega), h1]; simp; tauto
        · rw [Masks8.adj_setBit outM (by omega), h2]; simp; tauto
      · right
        have hnot' : (x.val, y.val) ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
        have hne_ab : ¬ (x.val = a ∧ y.val = b) := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rintro ⟨h1', h2'⟩; exact hEq (Prod.ext h1' h2')
          · rintro ⟨h1', h2'⟩; omega
        have hne_ba : ¬ (y.val = a ∧ x.val = b) := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rintro ⟨h1', h2'⟩; omega
          · rintro ⟨h1', h2'⟩; exact hEq (Prod.ext h2' h1')
        refine ⟨hnot', ?_⟩
        rw [Masks8.adj_setBit outM (by omega), Masks8.adj_setBit outM (by omega)]
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; simp [h1, h2]; tauto
        · right; simp [h1, h2]; tauto
  · intro x y hAxy
    rw [Masks8.adj_setBit outM (by omega), he_zero x y hAxy]
    have hne : ¬ (x.val = a ∧ y.val = b) := by
      rintro ⟨hx, hy⟩
      have hAab : A.1 ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ = true := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv_prop.2.2.1 ha_lt hb_lt
        · rw [A.2.2.1]; exact huv_prop.2.2.1 hb_lt ha_lt
      have hxe : x = ⟨a, ha_lt⟩ := Fin.ext hx
      have hye : y = ⟨b, hb_lt⟩ := Fin.ext hy
      have : A.1 x y = true := hxe ▸ hye ▸ hAab
      rw [hAxy] at this; exact Bool.noConfusion this
    simp; tauto
  · intro x
    unfold Masks8.dec
    rw [Masks8.get_set outRem (by omega)]
    rw [Masks8.pop8_get_eq_card hn (fun j hj _ => hclean'.2 x.val j hj)]
    have hpop_old := Masks8.pop8_get_eq_card hn (fun j hj _ => hclean.2 x.val j hj)
    have hx_eq := hout_eq x
    rw [hpop_old] at hx_eq
    by_cases hxa : x.val = a
    · simp only [hxa, ↓reduceIte]
      have hfilt : Finset.univ.filter (fun i : Fin n => (outM.setBit a b).adj x.val i.val = true) =
          insert ⟨b, hb_lt⟩ (Finset.univ.filter (fun i : Fin n => outM.adj x.val i.val = true)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [Masks8.adj_setBit outM (by omega), hxa]
        simp [Fin.ext_iff, or_comm]
      have hnot : (⟨b, hb_lt⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => outM.adj x.val i.val = true) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hxa, hab_false]; exact Bool.false_ne_true
      rw [hxa] at hfilt hnot hx_eq
      rw [hfilt, Finset.card_insert_of_notMem hnot]
      omega
    · simp only [hxa, ↓reduceIte]
      have hfilt : Finset.univ.filter (fun i : Fin n => (outM.setBit a b).adj x.val i.val = true) =
          Finset.univ.filter (fun i : Fin n => outM.adj x.val i.val = true) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Masks8.adj_setBit outM (by omega)]; simp [hxa]
      rw [hfilt]; exact hx_eq
  · intro x
    unfold Masks8.dec
    rw [Masks8.get_set inRem (by omega)]
    have hcleanC : ∀ (g : Masks8), Masks8.Clean n g →
        ∀ j, n ≤ j → j < 8 → (Masks8.converse8 n g).adj x.val j = false := by
      intro g _ j hj _
      rw [Masks8.converse8_adj n g (by omega)]; simp [Nat.not_lt.mpr hj]
    rw [Masks8.pop8_get_eq_card hn (hcleanC _ hclean')]
    have hpop_old := Masks8.pop8_get_eq_card hn (hcleanC _ hclean)
    have hx_eq := hin_eq x
    rw [hpop_old] at hx_eq
    by_cases hxb : x.val = b
    · simp only [hxb, ↓reduceIte]
      have hfilt : Finset.univ.filter (fun i : Fin n => (Masks8.converse8 n (outM.setBit a b)).adj x.val i.val = true) =
          insert ⟨a, ha_lt⟩ (Finset.univ.filter (fun i : Fin n => (Masks8.converse8 n outM).adj x.val i.val = true)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [Masks8.converse8_adj n _ (by omega), Masks8.converse8_adj n _ (by omega),
            Masks8.adj_setBit outM (by omega), hxb]
        have hi8 : i.val < 8 := by omega
        simp [hi8, i.isLt, Fin.ext_iff, or_comm]
      have hnot : (⟨a, ha_lt⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n => (Masks8.converse8 n outM).adj x.val i.val = true) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Masks8.converse8_adj n outM (by omega), hxb, hab_false]; simp
      rw [hxb] at hfilt hnot hx_eq
      rw [hfilt, Finset.card_insert_of_notMem hnot]
      omega
    · simp only [hxb, ↓reduceIte]
      have hfilt : Finset.univ.filter (fun i : Fin n => (Masks8.converse8 n (outM.setBit a b)).adj x.val i.val = true) =
          Finset.univ.filter (fun i : Fin n => (Masks8.converse8 n outM).adj x.val i.val = true) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Masks8.converse8_adj n _ (by omega), Masks8.converse8_adj n _ (by omega),
            Masks8.adj_setBit outM (by omega)]
        simp [hxb]
      rw [hfilt]; exact hx_eq

private theorem eulerCheck8_spec_aux {n : ℕ} (hn : n ≤ 8) (A : EvenMatrix n) :
    ∀ (edges : List (Nat × Nat)) (outM outRem inRem : Masks8),
      EulerStateInv A edges outM outRem inRem →
      (eulerCheck8 n edges outM outRem inRem).1 =
        (Finset.univ.filter (fun M : OrientedMatrix n =>
          ExtendsMask outM M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧
          M.toOrientedGraph.IsSeymourTight)).card ∧
      (eulerCheck8 n edges outM outRem inRem).2 =
        (Finset.univ.filter (fun M : OrientedMatrix n =>
          ExtendsMask outM M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧
          M.toOrientedGraph.IsSeymourTight ∧ ¬ M.toOrientedGraph.converse.IsSeymourTight)).card := by
  intro edges
  induction edges with
  | nil =>
    intro outM outRem inRem hinv
    rcases hinv with ⟨hclean, _, _, he_all, he_zero, hout_eq, hin_eq⟩
    -- Build the unique OrientedMatrix M₀ matching outM!
    have hlo : ∀ u : Fin n, outM.adj u.val u.val = false := fun u => he_zero u u (A.2.1 u)
    have hasymm : ∀ u v : Fin n, outM.adj u.val v.val = true → outM.adj v.val u.val = false := by
      intro u v huv
      by_cases hA : A.1 u v = true
      · rcases lt_trichotomy u v with hlt | rfl | hgt
        · rcases he_all u v hlt hA with ⟨hmem, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩
          · simp at hmem
          · exact h2
          · rw [huv] at h1; exact Bool.noConfusion h1
        · rw [hlo u] at huv; exact Bool.noConfusion huv
        · have hAvu : A.1 v u = true := by rw [A.2.2.1]; exact hA
          rcases he_all v u hgt hAvu with ⟨hmem, _⟩ | ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩⟩
          · simp at hmem
          · rw [huv] at h2; exact Bool.noConfusion h2
          · exact h1
      · have hF : A.1 u v = false := Bool.eq_false_iff.mpr hA
        rw [he_zero u v hF] at huv; exact Bool.noConfusion huv
    let M₀ : OrientedMatrix n := ⟨fun u v => outM.adj u.val v.val, hlo, hasymm⟩
    have hM₀_ori : M₀.Orients A := by
      intro u v
      by_cases hA : A.1 u v = true
      · rw [hA]
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · rcases he_all u v hlt hA with ⟨hmem, _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · simp at hmem
          · simp [M₀, h1, h2]
          · simp [M₀, h1, h2]
        · rw [A.2.1 u] at hA; exact Bool.noConfusion hA
        · have hAvu : A.1 v u = true := by rw [A.2.2.1]; exact hA
          rcases he_all v u hgt hAvu with ⟨hmem, _⟩ | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
          · simp at hmem
          · simp [M₀, h1, h2]
          · simp [M₀, h1, h2]
      · have hF : A.1 u v = false := Bool.eq_false_iff.mpr hA
        have hF' : A.1 v u = false := by rw [A.2.2.1]; exact hF
        simp [M₀, hF, he_zero u v hF, he_zero v u hF']
    have hM₀_eul : M₀.toOrientedGraph.IsEulerian := by
      intro u
      have hdisj : Disjoint (M₀.toOrientedGraph.outNbr u) (M₀.toOrientedGraph.inNbr u) :=
        M₀.toOrientedGraph.disjoint_outNbr_inNbr u
      have hunion : Finset.univ.filter (fun v : Fin n => A.1 u v = true) =
          M₀.toOrientedGraph.outNbr u ∪ M₀.toOrientedGraph.inNbr u := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          OrientedGraph.mem_outNbr, OrientedGraph.mem_inNbr, ← hM₀_ori u v, Bool.or_eq_true]
        rfl
      have hsum : M₀.toOrientedGraph.outDeg u + M₀.toOrientedGraph.inDeg u = evenDeg A u := by
        unfold evenDeg OrientedGraph.outDeg OrientedGraph.inDeg
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hout_le : M₀.toOrientedGraph.outDeg u ≤ evenDeg A u / 2 := by
        have hpop : Masks8.pop8 (outM.get u.val) = M₀.toOrientedGraph.outDeg u := by
          rw [Masks8.pop8_get_eq_card hn (fun j hj _ => hclean.2 u.val j hj)]; rfl
        have := hout_eq u; omega
      have hin_le : M₀.toOrientedGraph.inDeg u ≤ evenDeg A u / 2 := by
        have hpop : Masks8.pop8 ((Masks8.converse8 n outM).get u.val) = M₀.toOrientedGraph.inDeg u := by
          rw [Masks8.pop8_get_eq_card hn]
          · unfold OrientedGraph.inDeg
            apply congr_arg Finset.card; ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrientedGraph.mem_inNbr]
            change (Masks8.converse8 n outM).adj u.val w.val = true ↔ outM.adj w.val u.val = true
            rw [Masks8.converse8_adj n outM (by omega)]
            have hw8 : w.val < 8 := by omega
            simp [hw8, w.isLt]
          · intro j hj _
            rw [Masks8.converse8_adj n outM (by omega)]; simp [Nat.not_lt.mpr hj]
        have := hin_eq u; omega
      have hev := A.2.2.2 u
      change evenDeg A u % 2 = 0 at hev
      change M₀.toOrientedGraph.outDeg u = M₀.toOrientedGraph.inDeg u
      omega
    have huniq : ∀ M : OrientedMatrix n, ExtendsMask outM M → M.Orients A → M = M₀ := by
      intro M hExt hOri
      apply Subtype.ext; funext u v
      by_cases h1 : outM.adj u.val v.val = true
      · rw [hExt u v h1]; exact h1.symm
      · have h1f : outM.adj u.val v.val = false := Bool.eq_false_iff.mpr h1
        change M.1 u v = outM.adj u.val v.val
        rw [h1f]
        by_cases hA : A.1 u v = true
        · have h2t : outM.adj v.val u.val = true := by
            have := hM₀_ori u v; rw [hA] at this
            simp [M₀, h1f] at this; exact this
          exact M.2.2 v u (hExt v u h2t)
        · have hF : A.1 u v = false := Bool.eq_false_iff.mpr hA
          have := hOri u v; rw [hF] at this
          simp only [Bool.or_eq_false_iff] at this; exact this.1
    have ht_iff := isTight8_iff hn hclean M₀ (fun _ _ => rfl)
    have hc_iff := isConverseTight8_iff hn hclean M₀ (fun _ _ => rfl)
    simp only [eulerCheck8]
    by_cases hT : Masks8.isTight8 n outM = true
    · have hM₀_T : M₀.toOrientedGraph.IsSeymourTight := ht_iff.mp hT
      have hset1 : Finset.univ.filter (fun M : OrientedMatrix n =>
          ExtendsMask outM M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧
          M.toOrientedGraph.IsSeymourTight) = {M₀} := by
        ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2, _, _⟩; exact huniq M h1 h2
        · rintro rfl; exact ⟨fun _ _ h => h, hM₀_ori, hM₀_eul, hM₀_T⟩
      by_cases hC : Masks8.isConverseTight8 n outM = true
      · have hM₀_C : M₀.toOrientedGraph.converse.IsSeymourTight := hc_iff.mp hC
        have hset2 : Finset.univ.filter (fun M : OrientedMatrix n =>
            ExtendsMask outM M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧
            M.toOrientedGraph.IsSeymourTight ∧ ¬ M.toOrientedGraph.converse.IsSeymourTight) = ∅ := by
          ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨h1, h2, _, _, hnc⟩; rw [huniq M h1 h2] at hnc; exact hnc hM₀_C
        simp [hT, hC, hset1, hset2]
      · have hM₀_nC : ¬ M₀.toOrientedGraph.converse.IsSeymourTight := fun h => hC (hc_iff.mpr h)
        have hset2 : Finset.univ.filter (fun M : OrientedMatrix n =>
            ExtendsMask outM M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧
            M.toOrientedGraph.IsSeymourTight ∧ ¬ M.toOrientedGraph.converse.IsSeymourTight) = {M₀} := by
          ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2, _, _, _⟩; exact huniq M h1 h2
          · rintro rfl; exact ⟨fun _ _ h => h, hM₀_ori, hM₀_eul, hM₀_T, hM₀_nC⟩
        simp [hT, hC, hset1, hset2]
    · have hM₀_nT : ¬ M₀.toOrientedGraph.IsSeymourTight := fun h => hT (ht_iff.mpr h)
      have hset1 : Finset.univ.filter (fun M : OrientedMatrix n =>
          ExtendsMask outM M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧
          M.toOrientedGraph.IsSeymourTight) = ∅ := by
        ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2, _, hmt⟩; rw [huniq M h1 h2] at hmt; exact hM₀_nT hmt
      have hset2 : Finset.univ.filter (fun M : OrientedMatrix n =>
          ExtendsMask outM M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧
          M.toOrientedGraph.IsSeymourTight ∧ ¬ M.toOrientedGraph.converse.IsSeymourTight) = ∅ := by
        ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2, _, hmt, _⟩; rw [huniq M h1 h2] at hmt; exact hM₀_nT hmt
      simp [hT, hset1, hset2]
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    intro outM outRem inRem hinv
    have hclean := hinv.1
    have huv := hinv.2.2.1 (u, v) (List.mem_cons_self ..)
    have hu_lt : u < n := by omega
    have hv_lt : v < n := by omega
    let uf : Fin n := ⟨u, hu_lt⟩
    let vf : Fin n := ⟨v, hv_lt⟩
    -- Helper: any Eulerian orientation M extending outM with M.1 a b = true forces 0 < outRem a ∧ 0 < inRem b
    have hneed : ∀ (a b : Fin n), outM.adj a.val b.val = false →
        ∀ M : OrientedMatrix n, ExtendsMask outM M → M.Orients A → M.toOrientedGraph.IsEulerian →
          M.1 a b = true → 0 < outRem.get a.val ∧ 0 < inRem.get b.val := by
      intro a b habf M hExt hOri hEul hMab
      have hdegA : ∀ x : Fin n, M.toOrientedGraph.outDeg x = evenDeg A x / 2 ∧
          M.toOrientedGraph.inDeg x = evenDeg A x / 2 := by
        intro x
        have hdisj := M.toOrientedGraph.disjoint_outNbr_inNbr x
        have hunion : Finset.univ.filter (fun y : Fin n => A.1 x y = true) =
            M.toOrientedGraph.outNbr x ∪ M.toOrientedGraph.inNbr x := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            OrientedGraph.mem_outNbr, OrientedGraph.mem_inNbr, ← hOri x y, Bool.or_eq_true]
          rfl
        have hsum : M.toOrientedGraph.outDeg x + M.toOrientedGraph.inDeg x = evenDeg A x := by
          unfold evenDeg OrientedGraph.outDeg OrientedGraph.inDeg
          rw [hunion, Finset.card_union_of_disjoint hdisj]
        have heq := hEul x
        change M.toOrientedGraph.outDeg x = M.toOrientedGraph.inDeg x at heq
        omega
      have hout_lt : Masks8.pop8 (outM.get a.val) < M.toOrientedGraph.outDeg a := by
        rw [Masks8.pop8_get_eq_card hn (fun j hj _ => hclean.2 a.val j hj)]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => M.toOrientedGraph.mem_outNbr.mpr (hExt a w (Finset.mem_filter.mp hw).2), fun hEq => ?_⟩
        have hbmem : b ∈ M.toOrientedGraph.outNbr a := M.toOrientedGraph.mem_outNbr.mpr hMab
        rw [← hEq] at hbmem
        have : outM.adj a.val b.val = true := (Finset.mem_filter.mp hbmem).2
        rw [habf] at this; exact Bool.noConfusion this
      have hin_lt : Masks8.pop8 ((Masks8.converse8 n outM).get b.val) < M.toOrientedGraph.inDeg b := by
        rw [Masks8.pop8_get_eq_card hn]
        · apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => ?_, fun hEq => ?_⟩
          · have hcw : (Masks8.converse8 n outM).adj b.val w.val = true := (Finset.mem_filter.mp hw).2
            rw [Masks8.converse8_adj n outM (by omega)] at hcw
            have hw8 : w.val < 8 := by omega
            simp only [hw8, w.isLt, decide_true, Bool.true_and] at hcw
            exact M.toOrientedGraph.mem_inNbr.mpr (hExt w b hcw)
          · have hamem : a ∈ M.toOrientedGraph.inNbr b := M.toOrientedGraph.mem_inNbr.mpr hMab
            rw [← hEq] at hamem
            have hca : (Masks8.converse8 n outM).adj b.val a.val = true := (Finset.mem_filter.mp hamem).2
            rw [Masks8.converse8_adj n outM (by omega), habf] at hca; simp at hca
        · intro j hj _
          rw [Masks8.converse8_adj n outM (by omega)]; simp [Nat.not_lt.mpr hj]
      have ho_eq := hinv.2.2.2.2.2.1 a
      have hi_eq := hinv.2.2.2.2.2.2 b
      have hda := (hdegA a).1
      have hdb := (hdegA b).2
      omega
    -- Any M with M.Orients A has M.1 uf vf = true XOR M.1 vf uf = true
    have hsplit_ext : ∀ (a b : Fin n),
        (∀ M : OrientedMatrix n, ExtendsMask (outM.setBit a.val b.val) M ↔ ExtendsMask outM M ∧ M.1 a b = true) := by
      intro a b M
      constructor
      · intro h
        refine ⟨fun x y hxy => h x y (by rw [Masks8.adj_setBit outM (by omega)]; simp [hxy]),
          h a b (by rw [Masks8.adj_setBit outM (by omega)]; simp)⟩
      · rintro ⟨hExt, hMab⟩ x y hxy
        rw [Masks8.adj_setBit outM (by omega)] at hxy
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxy
        rcases hxy with h1 | ⟨hx, hy⟩
        · exact hExt x y h1
        · have hx' : x = a := Fin.ext hx
          have hy' : y = b := Fin.ext hy
          subst hx'; subst hy'; exact hMab
    -- Split any predicate P over M into (M.1 uf vf = true) ⊔ (M.1 vf uf = true)
    have hsplit_card : ∀ (P : OrientedMatrix n → Prop) [DecidablePred P],
        (Finset.univ.filter (fun M : OrientedMatrix n =>
          ExtendsMask outM M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ P M)).card =
        (Finset.univ.filter (fun M : OrientedMatrix n =>
          ExtendsMask (outM.setBit u v) M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ P M)).card +
        (Finset.univ.filter (fun M : OrientedMatrix n =>
          ExtendsMask (outM.setBit v u) M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ P M)).card := by
      intro P _
      rw [← Finset.card_union_of_disjoint]
      · apply congr_arg Finset.card; ext M
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have hs1 := hsplit_ext uf vf M
        have hs2 := hsplit_ext vf uf M
        dsimp only [uf, vf] at hs1 hs2
        rw [hs1, hs2]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩
          have hor := h2 uf vf
          rw [huv.2.2.1 hu_lt hv_lt] at hor
          rcases Bool.or_eq_true _ _ |>.mp hor with h | h
          · exact Or.inl ⟨⟨h1, h⟩, h2, h3, h4⟩
          · exact Or.inr ⟨⟨h1, h⟩, h2, h3, h4⟩
        · rintro (⟨⟨h1, _⟩, h2, h3, h4⟩ | ⟨⟨h1, _⟩, h2, h3, h4⟩) <;> exact ⟨h1, h2, h3, h4⟩
      · rw [Finset.disjoint_left]; intro M h1 h2
        have h1' := (hsplit_ext uf vf M).mp (Finset.mem_filter.mp h1).2.1
        have h2' := (hsplit_ext vf uf M).mp (Finset.mem_filter.mp h2).2.1
        have := M.2.2 uf vf h1'.2
        rw [h2'.2] at this; exact Bool.noConfusion this
    -- Evaluate branches r1 and r2
    have hr1 : (if 0 < outRem.get u && 0 < inRem.get v then
          eulerCheck8 n rest (outM.setBit u v) (outRem.dec u) (inRem.dec v) else (0, 0)).1 =
        (Finset.univ.filter (fun M : OrientedMatrix n =>
          ExtendsMask (outM.setBit u v) M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧
          M.toOrientedGraph.IsSeymourTight)).card ∧
        (if 0 < outRem.get u && 0 < inRem.get v then
          eulerCheck8 n rest (outM.setBit u v) (outRem.dec u) (inRem.dec v) else (0, 0)).2 =
        (Finset.univ.filter (fun M : OrientedMatrix n =>
          ExtendsMask (outM.setBit u v) M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧
          M.toOrientedGraph.IsSeymourTight ∧ ¬ M.toOrientedGraph.converse.IsSeymourTight)).card := by
      by_cases hc : (0 < outRem.get u && 0 < inRem.get v) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ih _ _ _ (eulerStateInv_step hn hinv u v (Or.inl ⟨rfl, rfl⟩) hc.1 hc.2)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        constructor
        · symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro M hM
          have hM' := (Finset.mem_filter.mp hM).2
          have ⟨hExt, hMuv⟩ := (hsplit_ext uf vf M).mp hM'.1
          have ⟨h1, h2⟩ := hneed uf vf huv.2.2.2.1 M hExt hM'.2.1 hM'.2.2.1 hMuv
          dsimp only [uf, vf] at h1 h2
          exact hc (by simp [h1, h2])
        · symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro M hM
          have hM' := (Finset.mem_filter.mp hM).2
          have ⟨hExt, hMuv⟩ := (hsplit_ext uf vf M).mp hM'.1
          have ⟨h1, h2⟩ := hneed uf vf huv.2.2.2.1 M hExt hM'.2.1 hM'.2.2.1 hMuv
          dsimp only [uf, vf] at h1 h2
          exact hc (by simp [h1, h2])
    have hr2 : (if 0 < outRem.get v && 0 < inRem.get u then
          eulerCheck8 n rest (outM.setBit v u) (outRem.dec v) (inRem.dec u) else (0, 0)).1 =
        (Finset.univ.filter (fun M : OrientedMatrix n =>
          ExtendsMask (outM.setBit v u) M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧
          M.toOrientedGraph.IsSeymourTight)).card ∧
        (if 0 < outRem.get v && 0 < inRem.get u then
          eulerCheck8 n rest (outM.setBit v u) (outRem.dec v) (inRem.dec u) else (0, 0)).2 =
        (Finset.univ.filter (fun M : OrientedMatrix n =>
          ExtendsMask (outM.setBit v u) M ∧ M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧
          M.toOrientedGraph.IsSeymourTight ∧ ¬ M.toOrientedGraph.converse.IsSeymourTight)).card := by
      by_cases hc : (0 < outRem.get v && 0 < inRem.get u) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ih _ _ _ (eulerStateInv_step hn hinv v u (Or.inr ⟨rfl, rfl⟩) hc.1 hc.2)
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        constructor
        · symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro M hM
          have hM' := (Finset.mem_filter.mp hM).2
          have ⟨hExt, hMvu⟩ := (hsplit_ext vf uf M).mp hM'.1
          have ⟨h1, h2⟩ := hneed vf uf huv.2.2.2.2 M hExt hM'.2.1 hM'.2.2.1 hMvu
          dsimp only [uf, vf] at h1 h2
          exact hc (by simp [h1, h2])
        · symm; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro M hM
          have hM' := (Finset.mem_filter.mp hM).2
          have ⟨hExt, hMvu⟩ := (hsplit_ext vf uf M).mp hM'.1
          have ⟨h1, h2⟩ := hneed vf uf huv.2.2.2.2 M hExt hM'.2.1 hM'.2.2.1 hMvu
          dsimp only [uf, vf] at h1 h2
          exact hc (by simp [h1, h2])
    simp only [eulerCheck8]
    constructor
    · rw [hr1.1, hr2.1, ← hsplit_card (fun M => M.toOrientedGraph.IsSeymourTight)]
    · rw [hr1.2, hr2.2, ← hsplit_card (fun M => M.toOrientedGraph.IsSeymourTight ∧ ¬ M.toOrientedGraph.converse.IsSeymourTight)]

/-- Soundness of `eulerCovers8`: if `eulerCovers8` returns `true`, every tight Eulerian orientation
extending `outM` is isomorphic to some graph in `oreps`. -/
private theorem eulerCovers8_spec_aux {n : ℕ} (hn : n ≤ 8) (A : EvenMatrix n)
    (oreps : List Masks8) (hvalid : ∀ r ∈ oreps, isValidOrient8 n r = true) :
    ∀ (edges : List (Nat × Nat)) (outM outRem inRem : Masks8),
      EulerStateInv A edges outM outRem inRem →
      eulerCovers8 n oreps edges outM outRem inRem = true →
      ∀ M : OrientedMatrix n, ExtendsMask outM M → M.Orients A →
        M.toOrientedGraph.IsEulerian → M.toOrientedGraph.IsSeymourTight →
        ∃ r : Masks8, ∃ hr : r ∈ oreps,
          Nonempty (M.toOrientedGraph.Iso (orientOfMasks8 hn r (hvalid r hr)).toOrientedGraph) := by
  intro edges
  induction edges with
  | nil =>
    intro outM outRem inRem hinv hcov M hExt hOri hEul hTight
    -- M must match outM completely!
    have hM_eq : ∀ u v : Fin n, M.1 u v = outM.adj u.val v.val := by
      intro u v
      by_cases h1 : outM.adj u.val v.val = true
      · rw [hExt u v h1, h1]
      · have h1f : outM.adj u.val v.val = false := Bool.eq_false_iff.mpr h1
        rw [h1f]
        by_cases hA : A.1 u v = true
        · rcases lt_trichotomy u v with hlt | rfl | hgt
          · rcases hinv.2.2.2.1 u v hlt hA with ⟨hmem, _⟩ | ⟨_, ⟨h1', _⟩ | ⟨_, h2'⟩⟩
            · simp at hmem
            · rw [h1f] at h1'; exact Bool.noConfusion h1'
            · exact M.2.2 v u (hExt v u h2')
          · rw [A.2.1 u] at hA; exact Bool.noConfusion hA
          · have hAvu : A.1 v u = true := by rw [A.2.2.1]; exact hA
            rcases hinv.2.2.2.1 v u hgt hAvu with ⟨hmem, _⟩ | ⟨_, ⟨h1', _⟩ | ⟨_, h2'⟩⟩
            · simp at hmem
            · exact M.2.2 v u (hExt v u h1')
            · rw [h1f] at h2'; exact Bool.noConfusion h2'
        · have hF : A.1 u v = false := Bool.eq_false_iff.mpr hA
          have := hOri u v; rw [hF] at this
          simp only [Bool.or_eq_false_iff] at this; exact this.1
    have hT8 : Masks8.isTight8 n outM = true := (isTight8_iff hn hinv.1 M hM_eq).mpr hTight
    simp only [eulerCovers8, hT8, ↓reduceIte] at hcov
    exact matchesAnyRep8_sound hn oreps hvalid M hM_eq hcov
  | cons e rest ih =>
    rcases e with ⟨u, v⟩
    intro outM outRem inRem hinv hcov M hExt hOri hEul hTight
    have hclean := hinv.1
    have huv := hinv.2.2.1 (u, v) (List.mem_cons_self ..)
    have hu_lt : u < n := by omega
    have hv_lt : v < n := by omega
    let uf : Fin n := ⟨u, hu_lt⟩
    let vf : Fin n := ⟨v, hv_lt⟩
    simp only [eulerCovers8, Bool.and_eq_true] at hcov
    have hneed : ∀ (a b : Fin n), outM.adj a.val b.val = false → M.1 a b = true →
        0 < outRem.get a.val ∧ 0 < inRem.get b.val := by
      intro a b habf hMab
      have hdegA : ∀ x : Fin n, M.toOrientedGraph.outDeg x = evenDeg A x / 2 ∧
          M.toOrientedGraph.inDeg x = evenDeg A x / 2 := by
        intro x
        have hdisj := M.toOrientedGraph.disjoint_outNbr_inNbr x
        have hunion : Finset.univ.filter (fun y : Fin n => A.1 x y = true) =
            M.toOrientedGraph.outNbr x ∪ M.toOrientedGraph.inNbr x := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            OrientedGraph.mem_outNbr, OrientedGraph.mem_inNbr, ← hOri x y, Bool.or_eq_true]
          rfl
        have hsum : M.toOrientedGraph.outDeg x + M.toOrientedGraph.inDeg x = evenDeg A x := by
          unfold evenDeg OrientedGraph.outDeg OrientedGraph.inDeg
          rw [hunion, Finset.card_union_of_disjoint hdisj]
        have heq := hEul x
        change M.toOrientedGraph.outDeg x = M.toOrientedGraph.inDeg x at heq
        omega
      have hout_lt : Masks8.pop8 (outM.get a.val) < M.toOrientedGraph.outDeg a := by
        rw [Masks8.pop8_get_eq_card hn (fun j hj _ => hclean.2 a.val j hj)]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun w hw => M.toOrientedGraph.mem_outNbr.mpr (hExt a w (Finset.mem_filter.mp hw).2), fun hEq => ?_⟩
        have hbmem : b ∈ M.toOrientedGraph.outNbr a := M.toOrientedGraph.mem_outNbr.mpr hMab
        rw [← hEq] at hbmem
        have : outM.adj a.val b.val = true := (Finset.mem_filter.mp hbmem).2
        rw [habf] at this; exact Bool.noConfusion this
      have hin_lt : Masks8.pop8 ((Masks8.converse8 n outM).get b.val) < M.toOrientedGraph.inDeg b := by
        rw [Masks8.pop8_get_eq_card hn]
        · apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun w hw => ?_, fun hEq => ?_⟩
          · have hcw : (Masks8.converse8 n outM).adj b.val w.val = true := (Finset.mem_filter.mp hw).2
            rw [Masks8.converse8_adj n outM (by omega)] at hcw
            have hw8 : w.val < 8 := by omega
            simp only [hw8, w.isLt, decide_true, Bool.true_and] at hcw
            exact M.toOrientedGraph.mem_inNbr.mpr (hExt w b hcw)
          · have hamem : a ∈ M.toOrientedGraph.inNbr b := M.toOrientedGraph.mem_inNbr.mpr hMab
            rw [← hEq] at hamem
            have hca : (Masks8.converse8 n outM).adj b.val a.val = true := (Finset.mem_filter.mp hamem).2
            rw [Masks8.converse8_adj n outM (by omega), habf] at hca; simp at hca
        · intro j hj _
          rw [Masks8.converse8_adj n outM (by omega)]; simp [Nat.not_lt.mpr hj]
      have ho_eq := hinv.2.2.2.2.2.1 a
      have hi_eq := hinv.2.2.2.2.2.2 b
      have hda := (hdegA a).1
      have hdb := (hdegA b).2
      omega
    have hor := hOri uf vf; rw [huv.2.2.1 hu_lt hv_lt] at hor
    rcases (Bool.or_eq_true _ _).mp hor with hMuv | hMvu
    · have ⟨h1, h2⟩ := hneed uf vf huv.2.2.2.1 hMuv
      dsimp only [uf, vf] at h1 h2
      have hcov1 : eulerCovers8 n oreps rest (outM.setBit u v) (outRem.dec u) (inRem.dec v) = true := by
        have := hcov.1
        have hc : decide (0 < outRem.get u) = true ∧ decide (0 < inRem.get v) = true :=
          ⟨decide_eq_true h1, decide_eq_true h2⟩
        simp only [hc] at this; exact this
      apply ih _ _ _ (eulerStateInv_step hn hinv u v (Or.inl ⟨rfl, rfl⟩) h1 h2) hcov1 M _ hOri hEul hTight
      intro x y hxy
      rw [Masks8.adj_setBit outM (by omega)] at hxy
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxy
      rcases hxy with h | ⟨hx, hy⟩
      · exact hExt x y h
      · have hx' : x = uf := Fin.ext hx; have hy' : y = vf := Fin.ext hy
        subst hx'; subst hy'; exact hMuv
    · have ⟨h1, h2⟩ := hneed vf uf huv.2.2.2.2 hMvu
      dsimp only [uf, vf] at h1 h2
      have hcov2 : eulerCovers8 n oreps rest (outM.setBit v u) (outRem.dec v) (inRem.dec u) = true := by
        have := hcov.2
        have hc : decide (0 < outRem.get v) = true ∧ decide (0 < inRem.get u) = true :=
          ⟨decide_eq_true h1, decide_eq_true h2⟩
        simp only [hc] at this; exact this
      apply ih _ _ _ (eulerStateInv_step hn hinv v u (Or.inr ⟨rfl, rfl⟩) h1 h2) hcov2 M _ hOri hEul hTight
      intro x y hxy
      rw [Masks8.adj_setBit outM (by omega)] at hxy
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hxy
      rcases hxy with h | ⟨hx, hy⟩
      · exact hExt x y h
      · have hx' : x = vf := Fin.ext hx; have hy' : y = uf := Fin.ext hy
        subst hx'; subst hy'; exact hMvu

/-- Initial state invariant for `edgesOf8 n g` with empty partial orientation `Masks8.zero`. -/
private theorem eulerStateInv_init {n : ℕ} (hn : n ≤ 8) {g : Masks8} (hg : isValidEven8 n g = true) :
    EulerStateInv (evenOfMasks8 hn g hg) (edgesOf8 n g) Masks8.zero (Masks8.halfDegs8 g) (Masks8.halfDegs8 g) := by
  have hspec := isValidEven8_spec hn hg
  have hmem : ∀ e : Nat × Nat, e ∈ edgesOf8 n g ↔ e.1 < e.2 ∧ e.2 < n ∧ g.adj e.1 e.2 = true := by
    intro ⟨u, v⟩
    unfold edgesOf8
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨a, ha, b, ⟨hb, hab, hadj⟩, rfl, rfl⟩; exact ⟨hab, hb, hadj⟩
    · rintro ⟨huv, hvn, hadj⟩; exact ⟨u, by omega, v, ⟨hvn, huv, hadj⟩, rfl, rfl⟩
  have hnodup : (edgesOf8 n g).Nodup := by
    unfold edgesOf8
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => ?_, ?_⟩
    · apply List.Nodup.map (fun a b h => congr_arg Prod.snd h)
      exact List.Nodup.filter _ List.nodup_range
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij x hx1 hx2
      simp only [List.mem_map, List.mem_filter, List.mem_range] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, hEq⟩
      have := congr_arg Prod.fst hEq
      simp only [List.getElem_range] at this
      omega
  have hzero_adj : ∀ u v : Nat, Masks8.zero.adj u v = false := fun u v => by
    unfold Masks8.adj
    have : Masks8.zero.get u = 0 := by
      by_cases hu : u < 8
      · have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · exact Masks8.get_ge8 _ (by omega)
    rw [this]; simp
  have hzero_get : ∀ u : Nat, Masks8.zero.get u = 0 := fun u => by
    by_cases hu : u < 8
    · have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact Masks8.get_ge8 _ (by omega)
  have hzero_conv : ∀ u : Fin n, (Masks8.converse8 n Masks8.zero).get u.val = 0 := fun u => by
    apply Nat.eq_of_testBit_eq; intro w
    rw [Nat.zero_testBit, ← Masks8.adj_eq_testBit]
    rw [Masks8.converse8_adj n Masks8.zero (by omega)]; simp [hzero_adj]
  refine ⟨Masks8.clean_zero n, hnodup,
    fun e he => by
      have ⟨h1, h2, h3⟩ := (hmem e).mp he
      exact ⟨h1, h2, fun _ _ => h3, hzero_adj e.1 e.2, hzero_adj e.2 e.1⟩,
    fun u v huv hA => Or.inl ⟨(hmem (u.val, v.val)).mpr ⟨huv, v.isLt, hA⟩, hzero_adj _ _, hzero_adj _ _⟩,
    fun u v _ => hzero_adj _ _,
    fun u => ?_, fun u => ?_⟩
  · rw [Masks8.halfDegs8_get g (by omega), hzero_get u.val, show Masks8.pop8 0 = 0 by rfl, add_zero]
    rw [Masks8.pop8_get_eq_card hn (fun j hj _ => hspec.1.2 u.val j hj)]; rfl
  · rw [Masks8.halfDegs8_get g (by omega), hzero_conv u, show Masks8.pop8 0 = 0 by rfl, add_zero]
    rw [Masks8.pop8_get_eq_card hn (fun j hj _ => hspec.1.2 u.val j hj)]; rfl

/-- Public soundness theorem of `eulerCheck8` starting from all edges of `g : Masks8`. -/
theorem eulerCheck8_full_spec {n : ℕ} (hn : n ≤ 8) {g : Masks8} (hg : isValidEven8 n g = true) :
    let A := evenOfMasks8 hn g hg
    let res := eulerCheck8 n (edgesOf8 n g) Masks8.zero (Masks8.halfDegs8 g) (Masks8.halfDegs8 g)
    res.1 = (Finset.univ.filter (fun M : OrientedMatrix n =>
      M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ M.toOrientedGraph.IsSeymourTight)).card ∧
    res.2 = (Finset.univ.filter (fun M : OrientedMatrix n =>
      M.Orients A ∧ M.toOrientedGraph.IsEulerian ∧ M.toOrientedGraph.IsSeymourTight ∧
      ¬ M.toOrientedGraph.converse.IsSeymourTight)).card := by
  intro A res
  have h := eulerCheck8_spec_aux hn A (edgesOf8 n g) Masks8.zero (Masks8.halfDegs8 g) (Masks8.halfDegs8 g)
    (eulerStateInv_init hn hg)
  have hext_true : ∀ M : OrientedMatrix n, ExtendsMask Masks8.zero M := fun M u v huv => by
    unfold Masks8.adj at huv
    have : Masks8.zero.get u.val = 0 := by
      have : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨ u.val = 5 ∨ u.val = 6 ∨ u.val = 7 := by omega
      rcases this with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> simp [h0, Masks8.get, Masks8.zero]
    rw [this] at huv; simp at huv
  constructor
  · rw [h.1]; apply congr_arg Finset.card; ext M; simp [hext_true M]
  · rw [h.2]; apply congr_arg Finset.card; ext M; simp [hext_true M]

/-- Public soundness theorem of `eulerCovers8` starting from all edges of `g : Masks8`. -/
theorem eulerCovers8_full_spec {n : ℕ} (hn : n ≤ 8) {g : Masks8} (hg : isValidEven8 n g = true)
    (oreps : List Masks8) (hvalid : ∀ r ∈ oreps, isValidOrient8 n r = true)
    (hcov : eulerCovers8 n oreps (edgesOf8 n g) Masks8.zero (Masks8.halfDegs8 g) (Masks8.halfDegs8 g) = true) :
    ∀ M : OrientedMatrix n, M.Orients (evenOfMasks8 hn g hg) →
      M.toOrientedGraph.IsEulerian → M.toOrientedGraph.IsSeymourTight →
      ∃ r : Masks8, ∃ hr : r ∈ oreps,
        Nonempty (M.toOrientedGraph.Iso (orientOfMasks8 hn r (hvalid r hr)).toOrientedGraph) := by
  intro M hOri hEul hTight
  have hext : ExtendsMask Masks8.zero M := fun u v huv => by
    unfold Masks8.adj at huv
    have : Masks8.zero.get u.val = 0 := by
      have : u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨ u.val = 5 ∨ u.val = 6 ∨ u.val = 7 := by omega
      rcases this with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 <;> simp [h0, Masks8.get, Masks8.zero]
    rw [this] at huv; simp at huv
  exact eulerCovers8_spec_aux hn (evenOfMasks8 hn g hg) oreps hvalid (edgesOf8 n g)
    Masks8.zero (Masks8.halfDegs8 g) (Masks8.halfDegs8 g) (eulerStateInv_init hn hg) hcov M hext hOri hEul hTight

/-- Public soundness theorem of `eulerCheck8` with pre-fixed arcs (used for `K_7` and `octa` symmetry). -/
theorem eulerCheck8_fixed_spec {n : ℕ} (hn : n ≤ 8) {g : Masks8} (hg : isValidEven8 n g = true)
    (_fixed : List (Nat × Nat))
    (edges : List (Nat × Nat)) (outM outRem inRem : Masks8)
    (hinv : EulerStateInv (evenOfMasks8 hn g hg) edges outM outRem inRem) :
    (eulerCheck8 n edges outM outRem inRem).1 =
      (Finset.univ.filter (fun M : OrientedMatrix n =>
        ExtendsMask outM M ∧ M.Orients (evenOfMasks8 hn g hg) ∧
        M.toOrientedGraph.IsEulerian ∧ M.toOrientedGraph.IsSeymourTight)).card ∧
    (eulerCheck8 n edges outM outRem inRem).2 =
      (Finset.univ.filter (fun M : OrientedMatrix n =>
        ExtendsMask outM M ∧ M.Orients (evenOfMasks8 hn g hg) ∧
        M.toOrientedGraph.IsEulerian ∧ M.toOrientedGraph.IsSeymourTight ∧
        ¬ M.toOrientedGraph.converse.IsSeymourTight)).card :=
  eulerCheck8_spec_aux hn (evenOfMasks8 hn g hg) edges outM outRem inRem hinv

/-- Apply a list of fixed directed arcs `(a, b)` starting from the initial state of `g`. -/
def applyFixed8 : List (Nat × Nat) → Masks8 × Masks8 × Masks8 → Masks8 × Masks8 × Masks8
  | [], st => st
  | (a, b) :: rest, (outM, outRem, inRem) =>
      applyFixed8 rest (outM.setBit a b, outRem.dec a, inRem.dec b)

/-- Public helper: step `EulerStateInv` cleanly across a single pre-fixed edge `(u, v)`. -/
theorem eulerStateInv_fixed_step {n : ℕ} (hn : n ≤ 8) {A : EvenMatrix n}
    {u v : Nat} {rest : List (Nat × Nat)} {outM outRem inRem : Masks8}
    (hinv : EulerStateInv A ((u, v) :: rest) outM outRem inRem)
    (a b : Nat) (hab : (a = u ∧ b = v) ∨ (a = v ∧ b = u))
    (hout : 0 < outRem.get a) (hin : 0 < inRem.get b) :
    EulerStateInv A rest (outM.setBit a b) (outRem.dec a) (inRem.dec b) :=
  eulerStateInv_step hn hinv a b hab hout hin

/-- Public helper: initial `EulerStateInv` for `g : Masks8`. -/
theorem eulerStateInv_of_valid {n : ℕ} (hn : n ≤ 8) {g : Masks8} (hg : isValidEven8 n g = true) :
    EulerStateInv (evenOfMasks8 hn g hg) (edgesOf8 n g) Masks8.zero (Masks8.halfDegs8 g) (Masks8.halfDegs8 g) :=
  eulerStateInv_init hn hg

end SeymourSNC
