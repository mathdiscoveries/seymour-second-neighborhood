/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Seymour's Second Neighborhood Problem — Palomar Challenge Specification

Standalone specification of all 42 compared theorems (all 38 paper claims—9/9 main,
10/10 abstract, 37/38 complete + partial universal census `prop_census_universal`—plus
the 4 polynomial root existence-and-uniqueness theorems defining `gammaHP`, `gamma3Star`,
`gamma4Star`, and `gamma5Star`) from *Seymour's Second Neighborhood Problem:
Huang–Peng above γ_HP, Small Blowups, and Two Seymour Vertices through Order Seven*.

Every `sorry` below is discharged unconditionally in `Solution.lean` (pure-kernel
Lean 4.35 + Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).
-/

@[expose] public section

namespace SeymourSNC

/-! ## Core Oriented Graph Definitions (`SeymourSNC.Basic`) -/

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

/-- The converse (arc-reversed) oriented graph $D^{\mathrm{rev}}$. -/
def converse (D : OrientedGraph V) : OrientedGraph V where
  adj u v := D.adj v u
  loopless v := D.loopless v
  asymm h := D.asymm h

instance converseDecidableRel (D : OrientedGraph V) [DecidableRel D.adj] :
    DecidableRel D.converse.adj :=
  fun u v => inferInstanceAs (Decidable (D.adj v u))

/-- An oriented graph is a tournament if every pair of distinct vertices is joined by an arc. -/
def IsTournament (D : OrientedGraph V) : Prop :=
  ∀ u v : V, u ≠ v → D.adj u v ∨ D.adj v u

/-- An oriented graph is strongly connected if every vertex reaches every other via a directed path. -/
def IsStronglyConnected (D : OrientedGraph V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen D.adj u v

/-- An isomorphism of oriented graphs. -/
structure Iso (D₁ : OrientedGraph V) (D₂ : OrientedGraph W) where
  toEquiv : V ≃ W
  map_adj' : ∀ u v, D₁.adj u v ↔ D₂.adj (toEquiv u) (toEquiv v)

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

/-- The set of vertices that cannot reach `w` within distance 2. -/
def missedTo (D : OrientedGraph V) [DecidableRel D.adj] (w : V) : Finset V :=
  Finset.univ \ insert w (D.inNbr w ∪ D.secondInNbr w)

/-- The trap of target `w`: `T(w) = V \ ({w} ∪ N^-(w))`. -/
def trap (D : OrientedGraph V) [DecidableRel D.adj] (w : V) : Finset V :=
  Finset.univ \ insert w (D.inNbr w)

variable (D : OrientedGraph V) [DecidableRel D.adj]

/-- Reciprocity identity: $\sum_v d^{--}(v) = \sum_v d^{++}(v)$. -/
theorem sum_secondInDeg_eq_sum_secondOutDeg :
    ∑ v : V, D.secondInDeg v = ∑ v : V, D.secondOutDeg v := by sorry

/-- Converse-tight characterization for Eulerian Seymour-tight oriented graphs. -/
theorem converse_seymourTight_iff_le
    (hE : D.IsEulerian) (hST : D.IsSeymourTight) :
    D.converse.IsSeymourTight ↔ ∀ v : V, D.secondInDeg v ≤ D.inDeg v := by sorry

/-- Dense regular converse-tightness for $|V| \le 2k + 2$. -/
theorem dense_regular_converse_seymourTight
    {k : ℕ} (hle : Fintype.card V ≤ 2 * k + 2)
    (hreg : D.IsRegular k) (hST : D.IsSeymourTight) :
    D.converse.IsSeymourTight := by sorry

/-- Converse-tightness for 3-regular Seymour-tight graphs on 9 vertices. -/
theorem regular_three_order_nine_converse_seymourTight
    (hcard : Fintype.card V = 9)
    (hreg : D.IsRegular 3) (hST : D.IsSeymourTight) :
    D.converse.IsSeymourTight := by sorry

end Finite

end OrientedGraph

/-! ## Lexicographic Products, Circulants, and Explicit Witnesses -/

/-- The 6-vertex 2-regular Seymour-tight circulant $D_6 = \mathrm{Circ}(\mathbb{Z}_6; \{1, 2\})$. -/
theorem D6_loopless (i : Fin 6) : ¬ (let d := (i.val + 6 - i.val) % 6; d = 1 ∨ d = 2) := by
  sorry

theorem D6_asymm {i j : Fin 6}
    (h1 : let d := (j.val + 6 - i.val) % 6; d = 1 ∨ d = 2)
    (h2 : let d := (i.val + 6 - j.val) % 6; d = 1 ∨ d = 2) : False := by
  sorry

def D6 : OrientedGraph (Fin 6) where
  adj i j := let d := (j.val + 6 - i.val) % 6; d = 1 ∨ d = 2
  loopless := D6_loopless
  asymm := D6_asymm

instance d6DecidableRel : DecidableRel D6.adj :=
  fun i j => inferInstanceAs (Decidable (let d := (j.val + 6 - i.val) % 6; d = 1 ∨ d = 2))

/-- Generalized lexicographic product $Q[G_0, \dots, G_{m-1}]$ on the sigma type $\Sigma_i F_i$. -/
theorem lexProd_asymm {I : Type*} {F : I → Type*} (Q : OrientedGraph I)
    (G : ∀ i : I, OrientedGraph (F i)) {a b : Σ i : I, F i}
    (h1 : Q.adj a.1 b.1 ∨ ∃ h : a.1 = b.1, (G a.1).adj a.2 (h ▸ b.2))
    (h2 : Q.adj b.1 a.1 ∨ ∃ h : b.1 = a.1, (G b.1).adj b.2 (h ▸ a.2)) : False := by
  sorry

def lexProd {I : Type*} {F : I → Type*} (Q : OrientedGraph I)
    (G : ∀ i : I, OrientedGraph (F i)) : OrientedGraph (Σ i : I, F i) where
  adj a b := Q.adj a.1 b.1 ∨ ∃ h : a.1 = b.1, (G a.1).adj a.2 (h ▸ b.2)
  loopless a h := Or.elim h (Q.loopless a.1) (fun h1 => Exists.elim h1 fun _ hG => (G a.1).loopless a.2 hG)
  asymm := lexProd_asymm Q G

instance lexProdDecidableRel {I : Type*} [DecidableEq I] {F : I → Type*}
    (Q : OrientedGraph I) [DecidableRel Q.adj]
    (G : ∀ i : I, OrientedGraph (F i)) [∀ i, DecidableRel (G i).adj] :
    DecidableRel (lexProd Q G).adj := fun a b =>
  if hQ : Q.adj a.1 b.1 then isTrue (Or.inl hQ)
  else if heq : a.1 = b.1 then
    if hG : (G a.1).adj a.2 (heq ▸ b.2) then isTrue (Or.inr ⟨heq, hG⟩)
    else isFalse (fun h => Or.elim h hQ (fun ⟨_, hG'⟩ => hG hG'))
  else isFalse (fun h => Or.elim h hQ (fun ⟨h', _⟩ => heq h'))

/-- Adjacency predicate for $R_{11}^*$. -/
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

/-- Explicit 55-arc 5-regular Seymour-tight tournament $R_{11}^*$ on `Fin 11`. -/
theorem R11Star_loopless (v : Fin 11) : ¬ (r11AdjBool v v = true) := by
  sorry

theorem R11Star_asymm {u v : Fin 11} (h1 : r11AdjBool u v = true)
    (h2 : r11AdjBool v u = true) : False := by
  sorry

def R11Star : OrientedGraph (Fin 11) where
  adj u v := r11AdjBool u v = true
  loopless := R11Star_loopless
  asymm := R11Star_asymm

instance r11StarDecidableRel : DecidableRel R11Star.adj :=
  fun u v => inferInstanceAs (Decidable (r11AdjBool u v = true))

/-- Vertex-weighted Seymour property at rational vertex weights `η : V → ℚ`. -/
def HasWeightedSNC {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (η : V → ℚ) : Prop :=
  ∃ v : V, ∑ u ∈ D.outNbr v, η u ≤ ∑ w ∈ D.secondOutNbr v, η w

/-- The $\{1, \frac{3}{2}\}$-perturbation weighting $\eta = \mathbf{1} + \frac{1}{2} e_{u_0}$. -/
def unitPerturbWeight {V : Type*} [DecidableEq V] (u₀ : V) (x : V) : ℚ :=
  if x = u₀ then (3 / 2 : ℚ) else 1

/-- Adjacency predicate for a 13-arc non-tight Halkiewicz Pisa graph on `Fin 6`. -/
def pisaNonTight6AdjBool (u v : Fin 6) : Bool :=
  let a := u.val
  let b := v.val
  (a == 0 && (b == 4 || b == 5)) ||
  (a == 1 && (b == 4 || b == 5)) ||
  (a == 2 && (b == 0 || b == 1)) ||
  (a == 3 && (b == 0 || b == 1)) ||
  (a == 4 && (b == 2 || b == 3)) ||
  (a == 5 && (b == 2 || b == 3 || b == 4))

/-- Concrete 13-arc non-tight Halkiewicz Pisa graph on `Fin 6`. -/
theorem PisaNonTight6_loopless (v : Fin 6) : ¬ (pisaNonTight6AdjBool v v = true) := by
  sorry

theorem PisaNonTight6_asymm {u v : Fin 6} (h1 : pisaNonTight6AdjBool u v = true)
    (h2 : pisaNonTight6AdjBool v u = true) : False := by
  sorry

def PisaNonTight6 : OrientedGraph (Fin 6) where
  adj u v := pisaNonTight6AdjBool u v = true
  loopless := PisaNonTight6_loopless
  asymm := PisaNonTight6_asymm

instance pisaNonTight6DecidableRel : DecidableRel PisaNonTight6.adj :=
  fun u v => inferInstanceAs (Decidable (pisaNonTight6AdjBool u v = true))

/-- Empty-fiber (independent-set) blowup $Q[\mathbf{n}]$ on $\Sigma_{i \in I} \mathrm{Fin}(n_i)$. -/
def emptyBlowup {I : Type*} (Q : OrientedGraph I) (n : I → ℕ) :
    OrientedGraph (Σ i : I, Fin (n i)) where
  adj a b := Q.adj a.1 b.1
  loopless a := Q.loopless a.1
  asymm h := Q.asymm h

instance emptyBlowupDecidableRel {I : Type*} (Q : OrientedGraph I) [DecidableRel Q.adj] (n : I → ℕ) :
    DecidableRel (emptyBlowup Q n).adj :=
  fun a b => inferInstanceAs (Decidable (Q.adj a.1 b.1))

section
variable {I : Type*}

theorem ttBlowup_asymm (Q : OrientedGraph I) (n : I → ℕ)
    {a b : Σ i : I, Fin (n i)}
    (h1 : Q.adj a.1 b.1 ∨ ∃ h : a.1 = b.1, a.2.val < (h ▸ b.2).val)
    (h2 : Q.adj b.1 a.1 ∨ ∃ h : b.1 = a.1, b.2.val < (h ▸ a.2).val) : False := by
  sorry

end

/-- Transitive-tournament blowup $Q[TT_{n_0}, \dots, TT_{n_{k-1}}]$ on $\Sigma_{i \in I} \mathrm{Fin}(n_i)$. -/
def ttBlowup {I : Type*} (Q : OrientedGraph I) (n : I → ℕ) :
    OrientedGraph (Σ i : I, Fin (n i)) where
  adj a b := Q.adj a.1 b.1 ∨ ∃ h : a.1 = b.1, a.2.val < (h ▸ b.2).val
  loopless a h := Or.elim h (Q.loopless a.1) (fun h1 => Exists.elim h1 fun _ hlt => Nat.lt_irrefl _ hlt)
  asymm := ttBlowup_asymm Q n

instance ttBlowupDecidableRel {I : Type*} [DecidableEq I] (Q : OrientedGraph I)
    [DecidableRel Q.adj] (n : I → ℕ) :
    DecidableRel (ttBlowup Q n).adj := fun a b =>
  if hQ : Q.adj a.1 b.1 then isTrue (Or.inl hQ)
  else if heq : a.1 = b.1 then
    if hlt : a.2.val < (heq ▸ b.2).val then isTrue (Or.inr ⟨heq, hlt⟩)
    else isFalse (fun h => Or.elim h hQ (fun ⟨_, h'⟩ => hlt h'))
  else isFalse (fun h => Or.elim h hQ (fun ⟨h', _⟩ => heq h'))

/-- Weighted blowup Hall violation predicate. -/
def HasBlowupHallViolation {I : Type*} [Fintype I] [DecidableEq I]
    (Q : OrientedGraph I) [DecidableRel Q.adj] (n : I → ℕ) (i : I) : Prop :=
  ∃ S : Finset I, S ⊆ Q.outNbr i ∧ S.Nonempty ∧
    ∑ w ∈ S.biUnion (fun u => Q.outNbr u ∩ Q.secondOutNbr i), n w < ∑ u ∈ S, n u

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
  sorry

theorem dzitsoevOutMask_tour :
    ∀ i j : Fin 6, i ≠ j → (dzitsoevOutMask i).testBit j.val = !(dzitsoevOutMask j).testBit i.val := by
  sorry

def dzitsoevTourMask : TourMask 6 :=
  tourMaskOfOutMasks dzitsoevOutMask dzitsoevOutMask_loop dzitsoevOutMask_tour

/-- Dzitsoev's 6-vertex tournament `DzitsoevQ : OrientedGraph (Fin 6)`. -/
def DzitsoevQ : OrientedGraph (Fin 6) := dzitsoevTourMask.toOrientedGraph

instance dzitsoevQDecidableRel : DecidableRel DzitsoevQ.adj := tourMaskGraphDecidableRel dzitsoevTourMask

/-- Delete a single directed arc `(u, v)` from an oriented graph `Q`. -/
def delOneArc {V : Type*} [DecidableEq V] (Q : OrientedGraph V) (u v : V) : OrientedGraph V where
  adj a b := Q.adj a b ∧ ¬ (a = u ∧ b = v)
  loopless a h := Q.loopless a h.1
  asymm h1 h2 := Q.asymm h1.1 h2.1

instance delOneArcDecidableRel {V : Type*} [DecidableEq V] (Q : OrientedGraph V) [DecidableRel Q.adj]
    (u v : V) : DecidableRel (delOneArc Q u v).adj :=
  fun a b => inferInstanceAs (Decidable (Q.adj a b ∧ ¬ (a = u ∧ b = v)))

/-- Delete two directed arcs `(u1, v1)` and `(u2, v2)` from an oriented graph `Q`. -/
def delTwoArcs {V : Type*} [DecidableEq V] (Q : OrientedGraph V) (u1 v1 u2 v2 : V) :
    OrientedGraph V where
  adj a b := Q.adj a b ∧ ¬ (a = u1 ∧ b = v1) ∧ ¬ (a = u2 ∧ b = v2)
  loopless a h := Q.loopless a h.1
  asymm h1 h2 := Q.asymm h1.1 h2.1

instance delTwoArcsDecidableRel {V : Type*} [DecidableEq V] (Q : OrientedGraph V) [DecidableRel Q.adj]
    (u1 v1 u2 v2 : V) : DecidableRel (delTwoArcs Q u1 v1 u2 v2).adj :=
  fun a b => inferInstanceAs (Decidable (Q.adj a b ∧ ¬ (a = u1 ∧ b = v1) ∧ ¬ (a = u2 ∧ b = v2)))

/-- Optimal 36-vertex blowup fiber sizes `(7, 3, 11, 3, 9, 3)` on `DzitsoevQ`. -/
def dzitsoev36Sizes (i : Fin 6) : ℕ :=
  if i.val = 0 then 7
  else if i.val = 1 then 3
  else if i.val = 2 then 11
  else if i.val = 3 then 3
  else if i.val = 4 then 9
  else 3

/-- Optimal 51-vertex blowup fiber sizes `(8, 7, 16, 3, 14, 3)` on `DzitsoevQ \ {(0, 5)}`. -/
def dzitsoevDel05Sizes (i : Fin 6) : ℕ :=
  if i.val = 0 then 8
  else if i.val = 1 then 7
  else if i.val = 2 then 16
  else if i.val = 3 then 3
  else if i.val = 4 then 14
  else 3

/-! ## Huang–Peng Barrier and $m$-Free Polynomial Definitions -/

/-- 11-variable vector for the Huang–Peng Lemma 2.2 CSP. -/
structure Lemma22Vec where
  x11 : ℝ
  x12 : ℝ
  x13 : ℝ
  x14 : ℝ
  x21 : ℝ
  x22 : ℝ
  x23 : ℝ
  x24 : ℝ
  x32 : ℝ
  x33 : ℝ
  x34 : ℝ

def Lemma22Vec.d1 (x : Lemma22Vec) : ℝ := x.x11 + x.x12 + x.x13 + x.x14
def Lemma22Vec.d2 (x : Lemma22Vec) : ℝ := x.x21 + x.x22 + x.x23 + x.x24
def Lemma22Vec.d3 (x : Lemma22Vec) : ℝ := x.x32 + x.x33 + x.x34

/-- Huang–Peng Lemma 2.2 quadratic form $F(x; w)$. -/
noncomputable def evalLemma22F (x : Lemma22Vec) (w : ℝ) : ℝ :=
  x.x21 * (x.x32 - x.x11 - x.x13) +
  x.x22 * (x.x32 + x.x23 + x.x33) +
  x.x23 * x.x12 -
  x.x14 * (x.x12 + x.x21 + x.x22) +
  1 / 2 * (x.x21 + x.x22) ^ 2 -
  1 / 2 * (w * x.x11 ^ 2 + x.x12 ^ 2) +
  (w - 1) * x.x11 * x.x12

/-- Strict feasibility predicate for the 11-variable Lemma 2.2 CSP. -/
def IsLemma22Feasible (x : Lemma22Vec) (μ w : ℝ) : Prop :=
  0 < x.x11 ∧
  0 ≤ x.x12 ∧ 0 ≤ x.x13 ∧ 0 ≤ x.x14 ∧
  0 ≤ x.x21 ∧ 0 ≤ x.x22 ∧ 0 ≤ x.x23 ∧ 0 ≤ x.x24 ∧
  0 ≤ x.x32 ∧ 0 ≤ x.x33 ∧ 0 ≤ x.x34 ∧
  x.d2 < μ * x.d1 ∧
  x.d3 < μ ^ 2 * x.d1 ∧
  x.x12 + x.x22 + x.x32 < μ * (x.x11 + x.x21) ∧
  x.x12 + x.x13 + x.x14 ≤ x.x21 ∧
  0 < evalLemma22F x w

/-- Polynomial-form $m$-free penalized quadratic form $F_m^{(\alpha)}(x; w)$. -/
noncomputable def evalMFreeF (K α : ℝ) (x : Lemma22Vec) (w : ℝ) : ℝ :=
  evalLemma22F x w -
  (w * K / 2 * (2 * α * x.x11 * (x.x11 - x.x12) - (α * x.x11) ^ 2) - K * α * x.x11 * x.x22)

/-- Optimal LP weight $w_K(\gamma)$. -/
noncomputable def wParam (K α γ : ℝ) : ℝ :=
  (2 * γ ^ 3 + γ ^ 2 + 2 * K * α * γ) / (1 + K * α * (2 - α))

/-- Optimal LP auxiliary parameter $\theta_K(\gamma)$. -/
noncomputable def thetaParam (K α γ : ℝ) : ℝ :=
  2 + 2 * K * α + 2 * γ + 2 * γ ^ 2 - 2 * (1 + K * α) * wParam K α γ

/-- The 4-variable Lemma 2.3 reduced parameterization `x(y_1, y_2, y_3, y_4)` with `gI = γ⁻¹`. -/
def hpReducedVec (γ gI th y1 y2 y3 y4 : ℝ) : Lemma22Vec where
  x11 := -y1 + (1 + γ) * y2 + y3 + y4
  x12 := -γ * y1 + γ * y3
  x13 := (1 + γ) * y1 - (1 + γ) * y2 + (th * gI - 1 - γ) * y3
  x14 := 0
  x21 := -γ * y2 + th * y3
  x22 := γ * y2 + γ * y4
  x23 := 0
  x24 := 0
  x32 := γ * th * y3
  x33 := γ ^ 2 * y4
  x34 := 0

/-- Rational 11-variable vector for the Lemma 2.2 primal barrier. -/
structure Lemma22VecQ where
  x11 : ℚ
  x12 : ℚ
  x13 : ℚ
  x14 : ℚ
  x21 : ℚ
  x22 : ℚ
  x23 : ℚ
  x24 : ℚ
  x32 : ℚ
  x33 : ℚ
  x34 : ℚ

def Lemma22VecQ.toReal (x : Lemma22VecQ) : Lemma22Vec where
  x11 := x.x11; x12 := x.x12; x13 := x.x13; x14 := x.x14
  x21 := x.x21; x22 := x.x22; x23 := x.x23; x24 := x.x24
  x32 := x.x32; x33 := x.x33; x34 := x.x34

def P_HP (x : ℝ) : ℝ := 8 * x ^ 5 + 4 * x ^ 4 - 12 * x ^ 3 - 7 * x ^ 2 + 2 * x + 4

theorem P_HP_existsUnique_root : ∃! γ : ℝ, γ ∈ Set.Icc (0 : ℝ) 1 ∧ P_HP γ = 0 := by sorry

noncomputable def gammaHP : ℝ := Classical.choose P_HP_existsUnique_root

noncomputable def hpInvPoly (γ : ℝ) : ℝ := (-1 / 2 : ℝ) + (7 / 4 : ℝ) * γ + (3 : ℝ) * γ ^ 2 + (-1 : ℝ) * γ ^ 3 + (-2 : ℝ) * γ ^ 4

def P3_star (x : ℝ) : ℝ := (-22378050 : ℝ) + (-24963735 : ℝ) * x + (28639207 : ℝ) * x ^ 2 + (125596310 : ℝ) * x ^ 3 + (42451990 : ℝ) * x ^ 4 + (-113347780 : ℝ) * x ^ 5 + (-134773912 : ℝ) * x ^ 6 + (30293760 : ℝ) * x ^ 7 + (69148800 : ℝ) * x ^ 8

theorem P3_star_existsUnique_root : ∃! γ : ℝ, γ ∈ Set.Icc (715 / 1000 : ℝ) (720 / 1000) ∧ P3_star γ = 0 := by sorry

noncomputable def gamma3Star : ℝ := Classical.choose P3_star_existsUnique_root

noncomputable def m3InvPoly (γ : ℝ) : ℝ := (-7463 / 6690 : ℝ) + (28639207 / 22378050 : ℝ) * γ + (12559631 / 2237805 : ℝ) * γ ^ 2 + (4245199 / 2237805 : ℝ) * γ ^ 3 + (-11334778 / 2237805 : ℝ) * γ ^ 4 + (-67386956 / 11189025 : ℝ) * γ ^ 5 + (1009792 / 745935 : ℝ) * γ ^ 6 + (153664 / 49729 : ℝ) * γ ^ 7

def P4_star (x : ℝ) : ℝ := (-169364196 : ℝ) + (-182104902 : ℝ) * x + (216077471 : ℝ) * x ^ 2 + (929837575 : ℝ) * x ^ 3 + (304289900 : ℝ) * x ^ 4 + (-831316250 : ℝ) * x ^ 5 + (-984860000 : ℝ) * x ^ 6 + (217125000 : ℝ) * x ^ 7 + (506250000 : ℝ) * x ^ 8

theorem P4_star_existsUnique_root : ∃! γ : ℝ, γ ∈ Set.Icc (715 / 1000 : ℝ) (720 / 1000) ∧ P4_star γ = 0 := by sorry

noncomputable def gamma4Star : ℝ := Classical.choose P4_star_existsUnique_root

noncomputable def m4InvPoly (γ : ℝ) : ℝ := (-13993 / 13014 : ℝ) + (216077471 / 169364196 : ℝ) * γ + (929837575 / 169364196 : ℝ) * γ ^ 2 + (76072475 / 42341049 : ℝ) * γ ^ 3 + (-415658125 / 84682098 : ℝ) * γ ^ 4 + (-246215000 / 42341049 : ℝ) * γ ^ 5 + (6031250 / 4704561 : ℝ) * γ ^ 6 + (1562500 / 522729 : ℝ) * γ ^ 7

def P5_star (x : ℝ) : ℝ := (-13743810756 : ℝ) + (-14781214422 : ℝ) * x + (17511669431 : ℝ) * x ^ 2 + (75410797375 : ℝ) * x ^ 3 + (24720972650 : ℝ) * x ^ 4 + (-67344533750 : ℝ) * x ^ 5 + (-79832960000 : ℝ) * x ^ 6 + (17546625000 : ℝ) * x ^ 7 + (41006250000 : ℝ) * x ^ 8

theorem P5_star_existsUnique_root : ∃! γ : ℝ, γ ∈ Set.Icc (715 / 1000 : ℝ) (720 / 1000) ∧ P5_star γ = 0 := by sorry

noncomputable def gamma5Star : ℝ := Classical.choose P5_star_existsUnique_root

noncomputable def m5InvPoly (γ : ℝ) : ℝ := (-126083 / 117234 : ℝ) + (17511669431 / 13743810756 : ℝ) * γ + (75410797375 / 13743810756 : ℝ) * γ ^ 2 + (12360486325 / 6871905378 : ℝ) * γ ^ 3 + (-2590174375 / 528608106 : ℝ) * γ ^ 4 + (-19958240000 / 3435952689 : ℝ) * γ ^ 5 + (54156250 / 42419169 : ℝ) * γ ^ 6 + (14062500 / 4713241 : ℝ) * γ ^ 7

/-! ## Circulants, $m$-Free Walks, and Census Quotient Definitions -/

/-- The consecutive-step oriented circulant $C_n(1, \dots, k)$ on `Fin n` for $2k + 1 \le n$. -/
theorem CirculantConsec_loopless (n k : ℕ) (i : Fin n) :
    ¬ (let d := (i.val + n - i.val) % n; 1 ≤ d ∧ d ≤ k) := by
  sorry

theorem CirculantConsec_asymm (n k : ℕ) (h : 2 * k + 1 ≤ n) {i j : Fin n}
    (h1 : let d := (j.val + n - i.val) % n; 1 ≤ d ∧ d ≤ k)
    (h2 : let d := (i.val + n - j.val) % n; 1 ≤ d ∧ d ≤ k) : False := by
  sorry

def CirculantConsec (n k : ℕ) (h : 2 * k + 1 ≤ n) : OrientedGraph (Fin n) where
  adj i j := let d := (j.val + n - i.val) % n; 1 ≤ d ∧ d ≤ k
  loopless := CirculantConsec_loopless n k
  asymm := CirculantConsec_asymm n k h

instance circulantConsecDecidableRel (n k : ℕ) (h : 2 * k + 1 ≤ n) :
    DecidableRel (CirculantConsec n k h).adj :=
  fun i j => inferInstanceAs (Decidable (let d := (j.val + n - i.val) % n; 1 ≤ d ∧ d ≤ k))

/-- General oriented circulant graph on `ZMod n` with connection set `S`. -/
def CirculantGraph {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    (h0 : (0 : ZMod n) ∉ S) (hasymm : ∀ s ∈ S, -s ∉ S) : OrientedGraph (ZMod n) where
  adj u v := v - u ∈ S
  loopless v h := h0 (sub_self v ▸ h)
  asymm {u v} h1 h2 := hasymm (v - u) h1 ((neg_sub v u).symm ▸ h2)

instance circulantGraphDecidableRel {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    (h0 : (0 : ZMod n) ∉ S) (hasymm : ∀ s ∈ S, -s ∉ S) :
    DecidableRel (CirculantGraph S h0 hasymm).adj :=
  fun u v => inferInstanceAs (Decidable (v - u ∈ S))

/-- Connection set of a circulant tournament on `ZMod n`. -/
abbrev IsCirculantTournamentConnSet (n : ℕ) [NeZero n] (S : Finset (ZMod n)) : Prop :=
  (0 : ZMod n) ∉ S ∧ (∀ s ∈ S, -s ∉ S) ∧ (∀ s : ZMod n, s ≠ 0 → s ∈ S ∨ -s ∈ S)

/-- Type of all circulant tournament connection sets on `ZMod n`. -/
abbrev CirculantTournamentConnSet (n : ℕ) [NeZero n] : Type :=
  {S : Finset (ZMod n) // IsCirculantTournamentConnSet n S}

/-- Existence of a directed walk of exact length `k` from `u` to `v` in `D`. -/
def OrientedGraph.HasPathLen {V : Type*} (D : OrientedGraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | k + 1, u, v => ∃ w : V, D.adj u w ∧ D.HasPathLen k w v

/-- An oriented graph `D` is `m`-free if it has no closed directed walk of length `1 ≤ k ≤ m`. -/
def OrientedGraph.IsMFree {V : Type*} (D : OrientedGraph V) (m : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ m → ∀ v : V, ¬ D.HasPathLen k v v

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

/-! ## Compared Paper Theorems (34 Top-Level + 4 `OrientedGraph.*` + 4 Root Uniqueness = 42 Total) -/

/-- Exact rational primal barrier for the Huang–Peng Lemma 2.2 CSP above $\gamma_{\mathrm{HP}}$. -/
theorem hp_primal_barrier_rational {μ w : ℚ}
    (hμ_gt : gammaHP < (μ : ℝ)) (hμ_le : μ ≤ 1) (_hw : 1 ≤ w) :
    ∃ x : Lemma22VecQ, IsLemma22Feasible x.toReal (μ : ℝ) (w : ℝ) := by sorry

/-- Exact SOS nonpositivity certificate at $\gamma_{\mathrm{HP}}$. -/
theorem hp_sos_nonpos (y1 y2 y3 y4 : ℝ)
    (hi4 : 0 ≤ (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x21 -
               (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x12 -
               (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x13)
    (hx21 : 0 ≤ (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x21)
    (hx22 : 0 ≤ (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x22)
    (hx32 : 0 ≤ (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x32)
    (hx33 : 0 ≤ (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x33) :
    evalMFreeF 0 0 (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4) (wParam 0 0 gammaHP) ≤ 0 := by sorry

/-- Internal out-degree concentration inside $X_{11}$. -/
theorem internal_outDeg_concentration_X11 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj] (u v : V)
    {w : ℝ} (hw : 0 < w)
    (hmin : ∀ y ∈ D.outNbr u,
      w * ((D.outNbr v ∩ D.outNbr u).card : ℝ) + ((D.outNbr v ∩ D.secondOutNbr u).card : ℝ) ≤
      w * ((D.outNbr y ∩ D.outNbr u).card : ℝ) + ((D.outNbr y ∩ D.secondOutNbr u).card : ℝ)) :
    let X1 := D.outNbr u
    let X2 := D.secondOutNbr u
    let X11 := X1 ∩ D.outNbr v
    let X12 := X1 ∩ D.secondOutNbr v
    let X22 := X2 ∩ D.secondOutNbr v
    ∀ y ∈ X11,
      w * ((X11.card : ℝ) - (X12.card : ℝ)) - (X22.card : ℝ) ≤
      w * ((D.outNbr y ∩ X11).card : ℝ) := by sorry

/-- Quadratic tangent lower bound for $\max(0, L)^2$. -/
theorem max_sq_ge_tangent {α x11 L : ℝ} (hα : 0 ≤ α) (hx : 0 < x11) :
    2 * (α * x11) * L - (α * x11) ^ 2 ≤ (max 0 L) ^ 2 := by sorry

/-- Exact SOS nonpositivity certificate for $m = 3$ at $\gamma_3^*$. -/
theorem m3_sos_nonpos (y1 y2 y3 y4 : ℝ)
    (hi4 : 0 ≤ (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4).x21 -
               (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4).x12 -
               (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4).x13)
    (hx21 : 0 ≤ (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4).x21)
    (hx22 : 0 ≤ (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4).x22)
    (hx32 : 0 ≤ (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4).x32)
    (hx33 : 0 ≤ (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4).x33) :
    evalMFreeF 1 (1 / 14 : ℝ) (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4) (wParam 1 (1 / 14 : ℝ) gamma3Star) ≤ 0 := by sorry

/-- Exact SOS nonpositivity certificate for $m = 4$ at $\gamma_4^*$. -/
theorem m4_sos_nonpos (y1 y2 y3 y4 : ℝ)
    (hi4 : 0 ≤ (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4).x21 -
               (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4).x12 -
               (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4).x13)
    (hx21 : 0 ≤ (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4).x21)
    (hx22 : 0 ≤ (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4).x22)
    (hx32 : 0 ≤ (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4).x32)
    (hx33 : 0 ≤ (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4).x33) :
    evalMFreeF 2 (1 / 25 : ℝ) (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4) (wParam 2 (1 / 25 : ℝ) gamma4Star) ≤ 0 := by sorry

/-- Exact SOS nonpositivity certificate for $m = 5$ at $\gamma_5^*$. -/
theorem m5_sos_nonpos (y1 y2 y3 y4 : ℝ)
    (hi4 : 0 ≤ (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4).x21 -
               (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4).x12 -
               (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4).x13)
    (hx21 : 0 ≤ (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4).x21)
    (hx22 : 0 ≤ (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4).x22)
    (hx32 : 0 ≤ (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4).x32)
    (hx33 : 0 ≤ (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4).x33) :
    evalMFreeF 3 (2 / 75 : ℝ) (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4) (wParam 3 (2 / 75 : ℝ) gamma5Star) ≤ 0 := by sorry

/-- Quantitative $m$-free second-neighborhood bounds for $m = 3, 4, 5, 6$. -/
theorem paper_thm_mfree :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj],
      Nonempty V → D.IsMFree 3 →
      ∃ v : V, (7203 / 10000 : ℝ) * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj],
      Nonempty V → D.IsMFree 4 →
      ∃ v : V, (361 / 500 : ℝ) * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj],
      Nonempty V → D.IsMFree 5 →
      ∃ v : V, (1807 / 2500 : ℝ) * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj],
      Nonempty V → D.IsMFree 6 →
      ∃ v : V, (3617 / 5000 : ℝ) * (D.outDeg v : ℝ) ≤ (D.secondOutDeg v : ℝ)) := by sorry

section TrapBound
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Trap bound at order $n = 2k + 3$ for $k$-regular oriented graphs. -/
theorem regular_trap_bound_order_two_mul_add_three
    (D : OrientedGraph V) [DecidableRel D.adj] {k : ℕ} (_hk : 1 ≤ k)
    (hcard : Fintype.card V = 2 * k + 3) (hreg : D.IsRegular k) (w : V) :
    (D.missedTo w).card ≤ 3 ∧
    ((D.missedTo w).card = 3 →
      (∃ a b c : V, D.missedTo w = {a, b, c} ∧
        a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ D.adj a b ∧ D.adj b c ∧ D.adj c a) ∧
      ∀ v ∈ D.missedTo w, ∀ r ∈ D.trap w \ D.missedTo w, D.adj v r) := by sorry
end TrapBound

/-- Period-$\gcd(n, k)$ classification of blowups of consecutive-step circulants $C_n(1,\dots,k)$. -/
theorem circulant_consec_blowup_period_gcd_iff {n k : ℕ} (hk : 1 ≤ k) (hnk : 2 * k + 1 ≤ n)
    {F : Fin n → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] [∀ i, Nonempty (F i)]
    (G : ∀ i : Fin n, OrientedGraph (F i)) [∀ i, DecidableRel (G i).adj] :
    let Q := CirculantConsec n k hnk
    let O := lexProd Q G
    let d := Nat.gcd n k
    let hn : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ (2 * k)) hnk
    let s : Fin n → ℕ := fun i => Fintype.card (F i)
    let hasPeriod : Prop := ∀ i : Fin n, s ⟨(i.val + d) % n, Nat.mod_lt _ hn⟩ = s i
    (hasPeriod →
      (O.IsSeymourTight ↔ ∀ i : Fin n, (G i).IsSeymourTight) ∧
      (O.IsEulerian ↔ ∀ i : Fin n, (G i).IsEulerian) ∧
      (O.converse.IsSeymourTight ↔ ∀ i : Fin n, (G i).converse.IsSeymourTight)) ∧
    ((∀ i : Fin n, ∃ x : F i, (G i).IsSeymourVertex x) → O.IsSeymourTight → hasPeriod) := by sorry

section LexProdD6
variable {F : Fin 6 → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] [∀ i, Nonempty (F i)]
variable (G : ∀ i : Fin 6, OrientedGraph (F i)) [∀ i, DecidableRel (G i).adj]
/-- Period-3 rigidity of $D_6$ lexicographic blowups. -/
theorem lexProd_D6_period3_rigidity
    (hper : ∀ i : Fin 6, Fintype.card (F (i + 3)) = Fintype.card (F i))
    (hSSNC0 : (∃ x : F 0, (G 0).IsSeymourVertex x) ∨ (∃ x : F 3, (G 3).IsSeymourVertex x))
    (hSSNC1 : (∃ x : F 1, (G 1).IsSeymourVertex x) ∨ (∃ x : F 4, (G 4).IsSeymourVertex x))
    (hSSNC2 : (∃ x : F 2, (G 2).IsSeymourVertex x) ∨ (∃ x : F 5, (G 5).IsSeymourVertex x)) :
    (((lexProd D6 G).IsEulerian ∧ (lexProd D6 G).IsSeymourTight) ↔
      ((∀ i j : Fin 6, Fintype.card (F i) = Fintype.card (F j)) ∧
       (∀ i : Fin 6, (G i).IsEulerian ∧ (G i).IsSeymourTight))) ∧
    ((∀ i j : Fin 6, Fintype.card (F i) = Fintype.card (F j)) →
      ((lexProd D6 G).converse.IsSeymourTight ↔ ∀ i : Fin 6, (G i).converse.IsSeymourTight)) := by sorry
end LexProdD6

section BlowupHall
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Complete converse-tight census for Eulerian Seymour-tight graphs ($n \le 7$) and 3-regular ($n = 8$). -/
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
    (Fintype.card (RegTightMatrix 8 3) = 5040) := by sorry

/-- Weighted Hall characterization for empty-fiber blowups. -/
theorem emptyBlowup_exists_strong_iff
    (Q : OrientedGraph I) [DecidableRel Q.adj]
    (n : I → ℕ) (hn : ∀ j, 1 ≤ n j) :
    (∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ↔ ∃ i : I, ¬ HasBlowupHallViolation Q n i := by sorry
end BlowupHall

section TTBlowupHall
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Weighted Hall characterization for transitive-tournament blowups. -/
theorem ttBlowup_exists_strong_iff
    (Q : OrientedGraph I) [DecidableRel Q.adj]
    (n : I → ℕ) (hn : ∀ j, 1 ≤ n j) :
    (∃ v, (ttBlowup Q n).IsStrongSeymourVertex v) ↔ ∃ i : I, ¬ HasBlowupHallViolation Q n i := by sorry
end TTBlowupHall

section RegTourMatch
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Regular tournament matching lower bound $\nu(v) \ge \min(k, \lfloor(2k+4)/3\rfloor)$. -/
theorem regular_tournament_matching_lower_bound
    (T : OrientedGraph V) [DecidableRel T.adj] {k : ℕ} (hk : 1 ≤ k)
    (hT : T.IsTournament) (hreg : T.IsRegular k) (v : V) :
    T.MaxMatchingAtLeast v (min k ((2 * k + 4) / 3)) := by sorry
end RegTourMatch

section RegTourStrong
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Every vertex of a $k$-regular tournament with $1 \le k \le 4$ is strong Seymour. -/
theorem regular_tournament_all_strong_of_le_four
    (T : OrientedGraph V) [DecidableRel T.adj] {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hT : T.IsTournament) (hreg : T.IsRegular k) (v : V) :
    T.IsStrongSeymourVertex v := by sorry
end RegTourStrong

/-- Sharpness witness $R_{11}^*$: vertex 0 has exact maximum matching size $\nu(0) = 4$. -/
theorem R11Star_vertex0_exact_matching : R11Star.HasExactMaxMatching 0 4 := by sorry

/-- Every non-zero vertex of $R_{11}^*$ is strong Seymour. -/
theorem R11Star_other_vertices_strong :
    ∀ v : Fin 11, v ≠ 0 → R11Star.IsStrongSeymourVertex v := by sorry

/-- No tournament quotient on $k \le 5$ vertices has a strong-Seymour-free blowup. -/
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
      ∀ n : Fin 5 → ℕ, (∀ i, 1 ≤ n i) → (∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∧ (∃ v, (ttBlowup Q n).IsStrongSeymourVertex v)) := by sorry

/-- Uniqueness of Dzitsoev's 6-vertex tournament quotient and minimum order 36. -/
theorem theorem25_k6_dzitsoev_uniqueness_and_min36 (Q : OrientedGraph (Fin 6)) [DecidableRel Q.adj]
    (hT : Q.IsTournament) (n : Fin 6 → ℕ) (hn : ∀ i, 1 ≤ n i)
    (hNoStrong : (¬ ∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ∨
                 (¬ ∃ v, (ttBlowup Q n).IsStrongSeymourVertex v)) :
    Nonempty (Q.Iso DzitsoevQ) ∧ 36 ≤ ∑ i : Fin 6, n i := by sorry

/-- Exact 36-vertex blowup witness on `DzitsoevQ`. -/
theorem dzitsoev_36_witness :
    (∑ i : Fin 6, dzitsoev36Sizes i = 36) ∧
    (emptyBlowup DzitsoevQ dzitsoev36Sizes).arcCount = 509 ∧
    (ttBlowup DzitsoevQ dzitsoev36Sizes).arcCount = 630 ∧
    (¬ ∃ v, (emptyBlowup DzitsoevQ dzitsoev36Sizes).IsStrongSeymourVertex v) ∧
    (¬ ∃ v, (ttBlowup DzitsoevQ dzitsoev36Sizes).IsStrongSeymourVertex v) := by sorry

/-- Single-arc deletion rigidity on `DzitsoevQ` and minimum order 51 for `Q_{14}`. -/
theorem theorem25_dzitsoev_del1_rigidity (u v : Fin 6) (harc : DzitsoevQ.adj u v)
    (n : Fin 6 → ℕ) (hn : ∀ i, 1 ≤ n i) :
    ((u ≠ 0 ∨ v ≠ 5) →
      (∃ x, (emptyBlowup (delOneArc DzitsoevQ u v) n).IsStrongSeymourVertex x) ∧
      (∃ x, (ttBlowup (delOneArc DzitsoevQ u v) n).IsStrongSeymourVertex x)) ∧
    ((u = 0 ∧ v = 5) →
      ((¬ ∃ x, (emptyBlowup (delOneArc DzitsoevQ u v) n).IsStrongSeymourVertex x) ∨
       (¬ ∃ x, (ttBlowup (delOneArc DzitsoevQ u v) n).IsStrongSeymourVertex x)) →
      51 ≤ ∑ i : Fin 6, n i) := by sorry

/-- Exact 51-vertex blowup witness on `DzitsoevQ \ {(0, 5)}`. -/
theorem dzitsoev_del05_51_witness :
    (∑ i : Fin 6, dzitsoevDel05Sizes i = 51) ∧
    (emptyBlowup (delOneArc DzitsoevQ 0 5) dzitsoevDel05Sizes).arcCount = 985 ∧
    (¬ ∃ v, (emptyBlowup (delOneArc DzitsoevQ 0 5) dzitsoevDel05Sizes).IsStrongSeymourVertex v) ∧
    (¬ ∃ v, (ttBlowup (delOneArc DzitsoevQ 0 5) dzitsoevDel05Sizes).IsStrongSeymourVertex v) := by sorry

/-- Double-arc deletion impossibility on `DzitsoevQ`. -/
theorem theorem25_dzitsoev_del2_rigidity (u1 v1 u2 v2 : Fin 6)
    (h1 : DzitsoevQ.adj u1 v1) (h2 : DzitsoevQ.adj u2 v2)
    (hne : (u1, v1) ≠ (u2, v2))
    (n : Fin 6 → ℕ) (hn : ∀ i, 1 ≤ n i) :
    (∃ x, (emptyBlowup (delTwoArcs DzitsoevQ u1 v1 u2 v2) n).IsStrongSeymourVertex x) ∧
    (∃ x, (ttBlowup (delTwoArcs DzitsoevQ u1 v1 u2 v2) n).IsStrongSeymourVertex x) := by sorry

/-- Complete classification of all oriented quotients of order $1 \le k \le 6$ with strong-Seymour-free blowups. -/
theorem thm_oriented6_classification {V : Type*} [Fintype V] [DecidableEq V]
    (Q : OrientedGraph V) [DecidableRel Q.adj]
    (h1 : 1 ≤ Fintype.card V) (h6 : Fintype.card V ≤ 6) :
    ((∃ n : V → ℕ, (∀ i, 1 ≤ n i) ∧ ¬ ∃ v, (emptyBlowup Q n).IsStrongSeymourVertex v) ↔
      (Nonempty (Q.Iso DzitsoevQ) ∨ Nonempty (Q.Iso (delOneArc DzitsoevQ 0 5)))) ∧
    ((∃ n : V → ℕ, (∀ i, 1 ≤ n i) ∧ ¬ ∃ v, (ttBlowup Q n).IsStrongSeymourVertex v) ↔
      (Nonempty (Q.Iso DzitsoevQ) ∨ Nonempty (Q.Iso (delOneArc DzitsoevQ 0 5)))) := by sorry

/-- Every vertex of every circulant tournament on `ZMod n` is strong Seymour. -/
theorem circulant_tournament_all_strong {n : ℕ} [NeZero n] (S : Finset (ZMod n))
    (h0 : (0 : ZMod n) ∉ S) (hasymm : ∀ s ∈ S, -s ∉ S)
    (hT : (CirculantGraph S h0 hasymm).IsTournament) (v : ZMod n) :
    (CirculantGraph S h0 hasymm).IsStrongSeymourVertex v := by sorry

/-- Exact count (2046) and strong-Seymour verification of all odd-order circulant tournaments ($3 \le n \le 21$). -/
theorem paper_prop_circcensus :
    (∑ k ∈ Finset.Icc 1 10, Fintype.card (CirculantTournamentConnSet (2 * k + 1)) = 2046) ∧
    (∀ (k : ℕ), 1 ≤ k → k ≤ 10 →
      ∀ (S : CirculantTournamentConnSet (2 * k + 1)),
        (CirculantGraph S.1 S.2.1 S.2.2.1).IsTournament ∧
        (CirculantGraph S.1 S.2.1 S.2.2.1).IsStrongSeymourVertex 0) := by sorry

section ZeroSlack
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Zero-slack multiplicity lemma under $\{1, 3/2\}$-perturbation. -/
theorem zero_slack_multiplicity_lemma
    (D : OrientedGraph V) [DecidableRel D.adj] {v₀ u₀ : V}
    (hu₀ : u₀ ∈ D.outNbr v₀)
    (hzero : D.secondOutDeg v₀ = D.outDeg v₀)
    (hWSNC : HasWeightedSNC D (unitPerturbWeight u₀)) :
    ∃ v₁ : V, v₁ ≠ v₀ ∧ D.IsSeymourVertex v₁ := by sorry
end ZeroSlack

section UniqueSeymour
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- A unique Seymour vertex under weighted SNC must be a sink or have strict positive slack. -/
theorem unique_seymourVertex_sink_or_strict_slack
    (D : OrientedGraph V) [DecidableRel D.adj] {v₀ : V}
    (hWSNC : ∀ u : V, HasWeightedSNC D (unitPerturbWeight u))
    (hSey : D.IsSeymourVertex v₀)
    (huniq : ∀ v : V, D.IsSeymourVertex v → v = v₀) :
    D.outDeg v₀ = 0 ∨ D.outDeg v₀ < D.secondOutDeg v₀ := by sorry
end UniqueSeymour

section ForcingDeg
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Separation of Halkiewicz Pisa graphs from strongly connected Seymour-tight graphs at $n = 6$. -/
theorem halkiewicz_pisa_ne_sc_seymourTight_at_six :
    (D6.IsPisaGraph ∧ D6.IsSeymourTight) ∧
    (PisaNonTight6.IsPisaGraph ∧ ¬ PisaNonTight6.IsSeymourTight) := by sorry

/-- Minimum out-degree forcing ($d^+(v) \ge 3$) for non-Seymour vertices in a unique-Seymour sinkless graph. -/
theorem forcing_outDeg_ge_three_of_unique_seymour
    (D : OrientedGraph V) [DecidableRel D.adj]
    (hsink : ∀ v : V, 0 < D.outDeg v) {v₀ : V}
    (huniq : ∀ v : V, D.IsSeymourVertex v → v = v₀) :
    (∀ v : V, v ≠ v₀ → 3 ≤ D.outDeg v) ∧
    (∀ u : V, D.outDeg v₀ = 1 → D.adj v₀ u → D.secondOutNbr v₀ = D.outNbr u ∧ 3 ≤ D.outDeg u) := by sorry
end ForcingDeg

section DualPerturb
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Dual weighted-perturbation bounds for a unique Seymour vertex under positive rational weighted SNC. -/
theorem dual_perturbations_of_unique_seymour
    (D : OrientedGraph V) [DecidableRel D.adj]
    (hsink : ∀ v : V, 0 < D.outDeg v) {v₀ : V}
    (hSey : D.IsSeymourVertex v₀)
    (huniq : ∀ v : V, D.IsSeymourVertex v → v = v₀)
    (hWSNC : ∀ η : V → ℚ, (∀ x : V, 0 < η x) → HasWeightedSNC D η) :
    let s : ℕ := D.secondOutDeg v₀ - D.outDeg v₀
    1 ≤ s ∧
    (∃ v₁ : V, v₁ ≠ v₀ ∧
      Int.ceil (((D.outDeg v₀ : ℚ) * ((D.outDeg v₁ : ℚ) - (D.secondOutDeg v₁ : ℚ))) / (s : ℚ)) ≤
        ((D.secondOutNbr v₁ ∩ D.outNbr v₀).card : ℤ) - ((D.outNbr v₁ ∩ D.outNbr v₀).card : ℤ)) ∧
    (∃ v₂ : V, v₂ ≠ v₀ ∧
      Int.ceil (((D.secondOutDeg v₀ : ℚ) * ((D.outDeg v₂ : ℚ) - (D.secondOutDeg v₂ : ℚ))) / (s : ℚ)) ≤
        ((D.outNbr v₂ ∩ D.secondOutNbr v₀).card : ℤ) - ((D.secondOutNbr v₂ ∩ D.secondOutNbr v₀).card : ℤ)) := by sorry
end DualPerturb

/-- Every sinkless oriented graph on at most 7 vertices has at least two Seymour vertices. -/
theorem two_seymour_vertices_card_le_seven {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedGraph V) [DecidableRel D.adj]
    (hne : Nonempty V) (hle : Fintype.card V ≤ 7)
    (hsink : ∀ v : V, 0 < D.outDeg v) :
    ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ D.IsSeymourVertex v₁ ∧ D.IsSeymourVertex v₂ := by sorry

/-- Universal analytical portion of `prop:census`: strong Seymour, Sullivan, and two-Seymour properties
for all oriented graphs on $n \le 6$ and all tournaments on $n \le 8$. -/
theorem prop_census_universal :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (D : OrientedGraph V) [DecidableRel D.adj],
      Nonempty V → Fintype.card V ≤ 6 →
      (∃ v : V, D.IsStrongSeymourVertex v) ∧
      (∃ v : V, D.IsSullivanVertex v) ∧
      ((∀ v : V, 0 < D.outDeg v) → ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ D.IsSeymourVertex v₁ ∧ D.IsSeymourVertex v₂)) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] (T : OrientedGraph V) [DecidableRel T.adj],
      Nonempty V → T.IsTournament → Fintype.card V ≤ 8 →
      (∃ v : V, T.IsStrongSeymourVertex v) ∧
      (∃ v : V, T.IsSullivanVertex v)) := by sorry

end SeymourSNC
