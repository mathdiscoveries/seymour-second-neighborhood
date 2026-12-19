/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import SeymourSNC.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Tactic

/-!
# Huang–Peng 10-Monomial Quotient SOS Barrier & Exact Certificates for the Fixed $m$-Free Degree-8 LP Ansatz

Formalizes Prong 1 (Theorems 1.1 & 1.2) of the companion paper (`seymour-second-neighborhood`):

- **Theorem 1.1(1) (`P_HP_existsUnique_root`, `hp_10monomial_sos_identity`, `hp_sos_signs`,
  `hp_sos_nonpos`):**
  Unique root $\gamma_{\mathrm{HP}} \in (0.715538861763, 0.715538861764)$ of
  $P_{\mathrm{HP}}(x) = 8x^5 + 4x^4 - 12x^3 - 7x^2 + 2x + 4$ on $[0, 1]$, exact 10-monomial
  quotient SOS identity modulo $P_{\mathrm{HP}}(\gamma) = 0$, strict positivity of
  $w - 1, \theta, \gamma^2 - (w - 1), m_1, m_2, m_3, m_4$, negative definiteness of
  $A(y_1, y_2)$, and non-positivity of $F(x(y); w)$ on the feasible cone.
- **Theorem 1.1(2) (`hp_primal_barrier_unconditional`, `hp_primal_barrier_rational`):**
  Unconditional two-regime primal barrier proving that for *every* $\mu \in (\gamma_{\mathrm{HP}}, 1]$
  and *every* $w \ge 1$, Huang & Peng's 11-variable Lemma 2.2 CSP (`arXiv:2412.20234`) is
  strictly satisfiable (with exact Regime II crossover polynomial $4\mu^3 + \mu^2 - \mu - 2$,
  root $\mu_\star \in (0.813299013956, 0.813299013957)$, Regime IIb polynomial
  $g(\mu) = 2\mu^4 + 9\mu^3 + 4\mu^2 - 3\mu - 4$, and $F(x^{(0)}; w) = (5 + w)/2$ at $\mu = 1$).
- **Theorem 1.2 (`internal_outDeg_concentration_X11`, `max_sq_ge_tangent`,
  `m3_10monomial_sos_identity`, `m4_10monomial_sos_identity`, `m5_10monomial_sos_identity`,
  `theorem12_m3_ordering`, `theorem12_m4_ordering`, `theorem12_m5_ordering`,
  `theorem12_m6_crossover`):**
  Combinatorial internal out-degree concentration in $D[X_{11}]$, global quadratic tangent bound,
  exact degree-8 primitive polynomials $P_3^*, P_4^*, P_5^*$ with unique roots
  $\gamma_3^* \in (0.717933012571, 0.717933012572)$,
  $\gamma_4^* \in (0.718322495443, 0.718322495444)$,
  $\gamma_5^* \in (0.718379069817, 0.718379069818)$, full 10-monomial SOS certificates with
  $\theta > 0$, strict ordering $\max(\lambda_m^{\mathrm{LX}}, \gamma_{\mathrm{HP}}) < \gamma_m^* < \lambda_m^{\mathrm{Sea}}$
  (explicitly fenced against Seacrest 2019 and OpenAI Manuscript 173), and exact $m = 6$
  Liang–Xu crossover $\gamma_5^* < \lambda_6^{\mathrm{LX}} \in (0.727162398269, 0.727162398270)$.
-/

@[expose] public section

noncomputable section

namespace SeymourSNC

open Finset OrientedGraph

/-! ## Section 1: Pure-Algebra Bernstein Positivity & Monotone Root Isolation -/

/-- Pure-algebra Bernstein positivity certificate: if $(b - a)^d \cdot \mathrm{val}$ expands as
$c_0 (b - x)^d + \mathrm{rest} + c_d (x - a)^d$ with $c_0, c_d > 0$ and $\mathrm{rest} \ge 0$
on $[a, b]$ ($a < b$), then $\mathrm{val} > 0$. -/
theorem pos_of_bernstein_sum {a b x val : ℝ} (d : ℕ) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (c0 cd rest : ℝ) (hc0 : 0 < c0) (hcd : 0 < cd) (hrest : 0 ≤ rest)
    (heq : (b - a) ^ d * val = c0 * (b - x) ^ d + rest + cd * (x - a) ^ d) :
    0 < val := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hu : 0 ≤ x - a := sub_nonneg.mpr hax
  have hv : 0 ≤ b - x := sub_nonneg.mpr hxb
  have hsum : 0 < c0 * (b - x) ^ d + rest + cd * (x - a) ^ d := by
    by_cases h : x = a
    · rw [h]
      have h1 : 0 < c0 * (b - a) ^ d := by positivity
      have h2 : 0 ≤ cd * (a - a) ^ d := by rw [sub_self]; positivity
      linarith
    · have hu' : 0 < x - a := lt_of_le_of_ne hu (Ne.symm (sub_ne_zero.mpr h))
      have h1 : 0 ≤ c0 * (b - x) ^ d := by positivity
      have h2 : 0 < cd * (x - a) ^ d := by positivity
      linarith
  rw [← heq] at hsum
  exact (mul_pos_iff_of_pos_left (pow_pos hba d)).mp hsum

/-- Unique root existence on `[a, b]` for a strictly increasing continuous function with
`f a < 0 < f b`. -/
theorem existsUnique_root_of_strictMono {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : Continuous f)
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hpos : ∀ x, a ≤ x → x ≤ b → 0 < f' x)
    (ha : f a < 0) (hb : 0 < f b) :
    ∃! r : ℝ, r ∈ Set.Icc a b ∧ f r = 0 := by
  have hmono : StrictMonoOn f (Set.Icc a b) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hcont.continuousOn
    · intro x _; exact (hderiv x).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hpos x hx.1.le hx.2.le
  have h0mem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨ha.le, hb.le⟩
  obtain ⟨r, hrIcc, hrf⟩ := intermediate_value_Icc hab.le hcont.continuousOn h0mem
  refine ⟨r, ⟨hrIcc, hrf⟩, ?_⟩
  rintro r' ⟨hr'Icc, hr'f⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono hr'Icc hrIcc hlt; linarith
  · have := hmono hrIcc hr'Icc hgt; linarith

/-- Unique root existence on `[a, b]` for a strictly decreasing continuous function with
`f b < 0 < f a`. -/
theorem existsUnique_root_of_strictAnti {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : Continuous f)
    (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hneg : ∀ x, a ≤ x → x ≤ b → f' x < 0)
    (ha : 0 < f a) (hb : f b < 0) :
    ∃! r : ℝ, r ∈ Set.Icc a b ∧ f r = 0 := by
  have hnegf : ∃! r : ℝ, r ∈ Set.Icc a b ∧ (-f r) = 0 := by
    apply existsUnique_root_of_strictMono (f := fun x => -f x) (f' := fun x => -f' x) hab
    · exact hcont.neg
    · intro x; exact (hderiv x).neg
    · intro x h1 h2; linarith [hneg x h1 h2]
    · linarith
    · linarith
  rcases hnegf with ⟨r, ⟨hrIcc, hrf⟩, huniq⟩
  refine ⟨r, ⟨hrIcc, by linarith⟩, ?_⟩
  rintro r' ⟨hr'Icc, hr'f⟩
  exact huniq r' ⟨hr'Icc, by linarith⟩

/-! ## Section 2: Huang–Peng Lemma 2.2 Relaxation & 10-Monomial SOS Framework -/

/-- The 11 nonnegative variables of Huang & Peng (`arXiv:2412.20234`, Lemma 2.2). -/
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

/-- First out-degree sum $d_1 = x_{11} + x_{12} + x_{13} + x_{14}$. -/
def Lemma22Vec.d1 (x : Lemma22Vec) : ℝ := x.x11 + x.x12 + x.x13 + x.x14

/-- Second out-degree sum $d_2 = x_{21} + x_{22} + x_{23} + x_{24}$. -/
def Lemma22Vec.d2 (x : Lemma22Vec) : ℝ := x.x21 + x.x22 + x.x23 + x.x24

/-- Third out-degree sum $d_3 = x_{32} + x_{33} + x_{34}$. -/
def Lemma22Vec.d3 (x : Lemma22Vec) : ℝ := x.x32 + x.x33 + x.x34

/-- Huang–Peng Lemma 2.2 quadratic form $F(x; w)$. -/
def evalLemma22F (x : Lemma22Vec) (w : ℝ) : ℝ :=
  x.x21 * (x.x32 - x.x11 - x.x13) +
  x.x22 * (x.x32 + x.x23 + x.x33) +
  x.x23 * x.x12 -
  x.x14 * (x.x12 + x.x21 + x.x22) +
  1 / 2 * (x.x21 + x.x22) ^ 2 -
  1 / 2 * (w * x.x11 ^ 2 + x.x12 ^ 2) +
  (w - 1) * x.x11 * x.x12

/-- Strict feasibility predicate for the 11-variable Lemma 2.2 CSP (`arXiv:2412.20234`). -/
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

/-- Exact critical weight $w^*(\mu) = 2\mu^3 + \mu^2$. -/
def wStar (μ : ℝ) : ℝ := 2 * μ ^ 3 + μ ^ 2

/-- Polynomial-form $m$-free penalized quadratic form $F_m^{(\alpha)}(x; w)$
(algebraically identical to $F(x; w) - \frac{w K}{2}(2\alpha x_{11}(x_{11} - x_{12} - x_{22}/w) - (\alpha x_{11})^2)$
for all $w \ne 0$). -/
def evalMFreeF (K α : ℝ) (x : Lemma22Vec) (w : ℝ) : ℝ :=
  evalLemma22F x w -
  (w * K / 2 * (2 * α * x.x11 * (x.x11 - x.x12) - (α * x.x11) ^ 2) - K * α * x.x11 * x.x22)

theorem evalMFreeF_eq_of_w_ne_zero (K α : ℝ) (x : Lemma22Vec) {w : ℝ} (hw : w ≠ 0) :
    evalMFreeF K α x w =
      evalLemma22F x w -
      w * K / 2 * (2 * α * x.x11 * (x.x11 - x.x12 - x.x22 / w) - (α * x.x11) ^ 2) := by
  unfold evalMFreeF
  field_simp [hw]
  ring

theorem evalMFreeF_zero (x : Lemma22Vec) (w : ℝ) :
    evalMFreeF 0 0 x w = evalLemma22F x w := by
  unfold evalMFreeF; ring

/-- LP weight of the fixed ansatz, $w_K(\gamma) = \frac{2\gamma^3 + \gamma^2 + 2 K \alpha \gamma}{1 + K \alpha (2 - \alpha)}$. -/
def wParam (K α γ : ℝ) : ℝ :=
  (2 * γ ^ 3 + γ ^ 2 + 2 * K * α * γ) / (1 + K * α * (2 - α))

/-- LP auxiliary parameter of the fixed ansatz, $\theta_K(\gamma) = 2 + 2 K \alpha + 2\gamma + 2\gamma^2 - 2(1 + K\alpha) w_K(\gamma)$. -/
def thetaParam (K α γ : ℝ) : ℝ :=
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

/-- All three Lemma 2.3 linear equations and constraint `(i4)` hold identically on `hpReducedVec`. -/
theorem hpReducedVec_linear_identities {γ gI : ℝ} (hinv : γ * gI = 1) (th y1 y2 y3 y4 : ℝ) :
    let x := hpReducedVec γ gI th y1 y2 y3 y4
    γ * x.d1 = x.d2 ∧
    γ ^ 2 * x.d1 = x.d3 ∧
    γ * (x.x11 + x.x21) = x.x12 + x.x22 + x.x32 ∧
    x.x21 - x.x12 - x.x13 = -y1 + y2 + (1 + th - th * gI) * y3 := by
  dsimp only [hpReducedVec, Lemma22Vec.d1, Lemma22Vec.d2, Lemma22Vec.d3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination th * y3 * hinv
  · linear_combination γ * th * y3 * hinv
  · ring
  · ring

/-- The four nonnegative SOS constraint products $P_1, P_2, P_3, P_4$ (in $y$-coordinates). -/
def sosP1 (gI th y1 y2 y3 y4 : ℝ) : ℝ := (-y1 + y2 + (1 + th - th * gI) * y3) * (y2 + y4)
def sosP2 (gI th y2 y3 y4 : ℝ) : ℝ := (-y2 + th * gI * y3) * y4
def sosP3 (y2 y3 y4 : ℝ) : ℝ := y3 * (y2 + y4)
def sosP4 (y3 y4 : ℝ) : ℝ := y3 * y4

/-- Connection between `sosP1..sosP4` and the nonnegative Lemma 2.2 variables `x_ij`. -/
theorem sosP_eq_scaled_products {γ gI th : ℝ} (hγ : γ ≠ 0) (hth : th ≠ 0)
    (hinv : γ * gI = 1) (y1 y2 y3 y4 : ℝ) :
    let x := hpReducedVec γ gI th y1 y2 y3 y4
    sosP1 gI th y1 y2 y3 y4 = γ⁻¹ * (x.x21 - x.x12 - x.x13) * x.x22 ∧
    sosP2 gI th y2 y3 y4 = (γ ^ 3)⁻¹ * x.x21 * x.x33 ∧
    sosP3 y2 y3 y4 = (γ ^ 2 * th)⁻¹ * x.x32 * x.x22 ∧
    sosP4 y3 y4 = (γ ^ 3 * th)⁻¹ * x.x32 * x.x33 := by
  have hgI : gI = γ⁻¹ := inv_eq_of_mul_eq_one_right hinv |>.symm
  subst hgI
  dsimp only [hpReducedVec, sosP1, sosP2, sosP3, sosP4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hγ]; ring
  · field_simp [hγ]
  · field_simp [hγ, hth]
  · field_simp [hγ, hth]

/-- Universal 10-monomial SOS non-positivity: if $F = A_{11} y_1^2 + A_{12} y_1 y_2 + A_{22} y_2^2
- \sum_{i=1}^4 m_i P_i$ with $A_{11} < 0$, $A_{12}^2 - 4 A_{11} A_{22} < 0$, $m_i > 0$,
$\gamma > 0$, $\theta > 0$, and feasible nonnegative $x_{ij}$, then $F \le 0$. -/
theorem sos_nonpos_of_decomp {γ gI th A11 A12 A22 m1 m2 m3 m4 Fval y1 y2 y3 y4 : ℝ}
    (hγ : 0 < γ) (hth : 0 < th) (hinv : γ * gI = 1)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3) (hm4 : 0 < m4)
    (hA11 : A11 < 0) (hdisc : A12 ^ 2 - 4 * A11 * A22 < 0)
    (hi4 : 0 ≤ (hpReducedVec γ gI th y1 y2 y3 y4).x21 -
               (hpReducedVec γ gI th y1 y2 y3 y4).x12 -
               (hpReducedVec γ gI th y1 y2 y3 y4).x13)
    (hx21 : 0 ≤ (hpReducedVec γ gI th y1 y2 y3 y4).x21)
    (hx22 : 0 ≤ (hpReducedVec γ gI th y1 y2 y3 y4).x22)
    (hx32 : 0 ≤ (hpReducedVec γ gI th y1 y2 y3 y4).x32)
    (hx33 : 0 ≤ (hpReducedVec γ gI th y1 y2 y3 y4).x33)
    (hdecomp : Fval = A11 * y1 ^ 2 + A12 * y1 * y2 + A22 * y2 ^ 2
      - m1 * sosP1 gI th y1 y2 y3 y4 - m2 * sosP2 gI th y2 y3 y4
      - m3 * sosP3 y2 y3 y4 - m4 * sosP4 y3 y4) :
    Fval ≤ 0 := by
  have ⟨hP1, hP2, hP3, hP4⟩ := sosP_eq_scaled_products hγ.ne' hth.ne' hinv y1 y2 y3 y4
  have h1 : 0 ≤ sosP1 gI th y1 y2 y3 y4 := by rw [hP1]; positivity
  have h2 : 0 ≤ sosP2 gI th y2 y3 y4 := by rw [hP2]; positivity
  have h3 : 0 ≤ sosP3 y2 y3 y4 := by rw [hP3]; positivity
  have h4 : 0 ≤ sosP4 y3 y4 := by rw [hP4]; positivity
  have hQ : A11 * y1 ^ 2 + A12 * y1 * y2 + A22 * y2 ^ 2 ≤ 0 := by
    have hid : 4 * A11 * (A11 * y1 ^ 2 + A12 * y1 * y2 + A22 * y2 ^ 2) =
        (2 * A11 * y1 + A12 * y2) ^ 2 + (4 * A11 * A22 - A12 ^ 2) * y2 ^ 2 := by ring
    have hnonneg : 0 ≤ 4 * A11 * (A11 * y1 ^ 2 + A12 * y1 * y2 + A22 * y2 ^ 2) := by
      rw [hid]
      have hd : 0 ≤ 4 * A11 * A22 - A12 ^ 2 := by linarith
      positivity
    nlinarith
  nlinarith

/-- Helper: Residual quadratic form `evalMFreeF - SOS_RHS` for abstract parameters. -/
def sosResidual (γ gI w th K α A11 A12 A22 m1 m2 m3 m4 y1 y2 y3 y4 : ℝ) : ℝ :=
  evalMFreeF K α (hpReducedVec γ gI th y1 y2 y3 y4) w -
  (A11 * y1 ^ 2 + A12 * y1 * y2 + A22 * y2 ^ 2
    - m1 * sosP1 gI th y1 y2 y3 y4
    - m2 * sosP2 gI th y2 y3 y4
    - m3 * sosP3 y2 y3 y4
    - m4 * sosP4 y3 y4)

/-- Homogeneous quadratic basis theorem: `sosResidual` vanishes identically for all
`(y1, y2, y3, y4)` iff it vanishes on the 10 basis & pairwise-sum points. -/
theorem sosResidual_eq_zero_of_ten_basis
    (γ gI w th K α A11 A12 A22 m1 m2 m3 m4 : ℝ)
    (h1000 : sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 1 0 0 0 = 0)
    (h0100 : sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 0 1 0 0 = 0)
    (h0010 : sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 0 0 1 0 = 0)
    (h0001 : sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 0 0 0 1 = 0)
    (h1100 : sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 1 1 0 0 = 0)
    (h1010 : sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 1 0 1 0 = 0)
    (h1001 : sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 1 0 0 1 = 0)
    (h0110 : sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 0 1 1 0 = 0)
    (h0101 : sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 0 1 0 1 = 0)
    (h0011 : sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 0 0 1 1 = 0)
    (y1 y2 y3 y4 : ℝ) :
    sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 y1 y2 y3 y4 = 0 := by
  have hid :
      sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 y1 y2 y3 y4 =
      sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 1 0 0 0 * (y1 ^ 2 - y1 * y2 - y1 * y3 - y1 * y4) +
      sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 0 1 0 0 * (y2 ^ 2 - y1 * y2 - y2 * y3 - y2 * y4) +
      sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 0 0 1 0 * (y3 ^ 2 - y1 * y3 - y2 * y3 - y3 * y4) +
      sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 0 0 0 1 * (y4 ^ 2 - y1 * y4 - y2 * y4 - y3 * y4) +
      sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 1 1 0 0 * (y1 * y2) +
      sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 1 0 1 0 * (y1 * y3) +
      sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 1 0 0 1 * (y1 * y4) +
      sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 0 1 1 0 * (y2 * y3) +
      sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 0 1 0 1 * (y2 * y4) +
      sosResidual γ gI w th K α A11 A12 A22 m1 m2 m3 m4 0 0 1 1 * (y3 * y4) := by
    unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
    ring
  rw [hid, h1000, h0100, h0010, h0001, h1100, h1010, h1001, h0110, h0101, h0011]
  ring

/-! ## Section 3: Theorem 1.1(1) — Huang–Peng Constant $\gamma_{\mathrm{HP}}$ & 10-Monomial SOS -/

/-- Huang–Peng quintic $P_{\mathrm{HP}}(x) = 8x^5 + 4x^4 - 12x^3 - 7x^2 + 2x + 4$. -/
def P_HP (x : ℝ) : ℝ := 8 * x ^ 5 + 4 * x ^ 4 - 12 * x ^ 3 - 7 * x ^ 2 + 2 * x + 4

private theorem P_HP_pos_on_left {x : ℝ} (h0 : 0 ≤ x) (hhi : x ≤ (1431 / 2000 : ℝ)) :
    0 < P_HP x := by
  unfold P_HP
  by_cases hmid : x ≤ (1 / 2 : ℝ)
  · have _hax : (0 : ℝ) ≤ x := by linarith
    have _hxb : x ≤ (1 / 2 : ℝ) := by linarith
    have _hu : 0 ≤ x - (0 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1 / 2 : ℝ) - x := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 5 (by norm_num) _hax _hxb
      (4 : ℝ) (9 / 4 : ℝ) ((21 : ℝ) * (x - (0 : ℝ)) * ((1 / 2 : ℝ) - x) ^ 4 + (169 / 4 : ℝ) * (x - (0 : ℝ)) ^ 2 * ((1 / 2 : ℝ) - x) ^ 3 + (157 / 4 : ℝ) * (x - (0 : ℝ)) ^ 3 * ((1 / 2 : ℝ) - x) ^ 2 + (16 : ℝ) * (x - (0 : ℝ)) ^ 4 * ((1 / 2 : ℝ) - x))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · have hge : (1 / 2 : ℝ) ≤ x := by linarith
    have _hax : (1 / 2 : ℝ) ≤ x := by linarith
    have _hxb : x ≤ (1431 / 2000 : ℝ) := by linarith
    have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1431 / 2000 : ℝ) - x := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 5 (by norm_num) _hax _hxb
      (9 / 4 : ℝ) (1570403997151 / 4000000000000000 : ℝ) ((36811 / 4000 : ℝ) * (x - (1 / 2 : ℝ)) * ((1431 / 2000 : ℝ) - x) ^ 4 + (55572151 / 4000000 : ℝ) * (x - (1 / 2 : ℝ)) ^ 2 * ((1431 / 2000 : ℝ) - x) ^ 3 + (285085601 / 31250000 : ℝ) * (x - (1 / 2 : ℝ)) ^ 3 * ((1431 / 2000 : ℝ) - x) ^ 2 + (4358251875363 / 2000000000000 : ℝ) * (x - (1 / 2 : ℝ)) ^ 4 * ((1431 / 2000 : ℝ) - x))
      (by norm_num) (by norm_num) (by positivity)
    ring

private theorem P_HP_neg_on_right {x : ℝ} (hlo : (1789 / 2500 : ℝ) ≤ x) (h1 : x ≤ 1) :
    P_HP x < 0 := by
  suffices h : 0 < -P_HP x by linarith
  unfold P_HP
  by_cases hmid : x ≤ (22 / 25 : ℝ)
  · have _hax : (1789 / 2500 : ℝ) ≤ x := by linarith
    have _hxb : x ≤ (22 / 25 : ℝ) := by linarith
    have _hu : 0 ≤ x - (1789 / 2500 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (22 / 25 : ℝ) - x := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 5 (by norm_num) _hax _hxb
      (7539002240801 / 12207031250000000 : ℝ) (11892844 / 9765625 : ℝ) ((81235594300891 / 48828125000000 : ℝ) * (x - (1789 / 2500 : ℝ)) * ((22 / 25 : ℝ) - x) ^ 4 + (782423088389 / 122070312500 : ℝ) * (x - (1789 / 2500 : ℝ)) ^ 2 * ((22 / 25 : ℝ) - x) ^ 3 + (177210828467 / 19531250000 : ℝ) * (x - (1789 / 2500 : ℝ)) ^ 3 * ((22 / 25 : ℝ) - x) ^ 2 + (541548809 / 97656250 : ℝ) * (x - (1789 / 2500 : ℝ)) ^ 4 * ((22 / 25 : ℝ) - x))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · have hge : (22 / 25 : ℝ) ≤ x := by linarith
    have _hax : (22 / 25 : ℝ) ≤ x := by linarith
    have _hxb : x ≤ (1 : ℝ) := by linarith
    have _hu : 0 ≤ x - (22 / 25 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 5 (by norm_num) _hax _hxb
      (11892844 / 9765625 : ℝ) (1 : ℝ) ((2533586 / 390625 : ℝ) * (x - (22 / 25 : ℝ)) * ((1 : ℝ) - x) ^ 4 + (207343 / 15625 : ℝ) * (x - (22 / 25 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 3 + (8101 / 625 : ℝ) * (x - (22 / 25 : ℝ)) ^ 3 * ((1 : ℝ) - x) ^ 2 + (149 / 25 : ℝ) * (x - (22 / 25 : ℝ)) ^ 4 * ((1 : ℝ) - x))
      (by norm_num) (by norm_num) (by positivity)
    ring

private theorem P_HP_deriv_neg_on_bracket {x : ℝ}
    (hlo : (1431 / 2000 : ℝ) ≤ x) (hhi : x ≤ (1789 / 2500 : ℝ)) :
    40 * x ^ 4 + 16 * x ^ 3 - 36 * x ^ 2 - 14 * x + 2 < 0 := by
  suffices h : 0 < -(40 * x ^ 4 + 16 * x ^ 3 - 36 * x ^ 2 - 14 * x + 2) by linarith
  have _hax : (1431 / 2000 : ℝ) ≤ x := by linarith
  have _hxb : x ≤ (1789 / 2500 : ℝ) := by linarith
  have _hu : 0 ≤ x - (1431 / 2000 : ℝ) := sub_nonneg.mpr _hax
  have _hv : 0 ≤ (1789 / 2500 : ℝ) - x := sub_nonneg.mpr _hxb
  apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
    (4041137694079 / 400000000000 : ℝ) (9864332634559 / 976562500000 : ℝ) ((5051201316951 / 125000000000 : ℝ) * (x - (1431 / 2000 : ℝ)) * ((1789 / 2500 : ℝ) - x) ^ 3 + (18941176557357 / 312500000000 : ℝ) * (x - (1431 / 2000 : ℝ)) ^ 2 * ((1789 / 2500 : ℝ) - x) ^ 2 + (7891811582211 / 195312500000 : ℝ) * (x - (1431 / 2000 : ℝ)) ^ 3 * ((1789 / 2500 : ℝ) - x))
    (by norm_num) (by norm_num) (by positivity)
  ring

/-- $P_{\mathrm{HP}}$ has a unique root in $[0, 1]$, lying in $(1431/2000, 1789/2500)$. -/
theorem P_HP_existsUnique_root : ∃! γ : ℝ, γ ∈ Set.Icc (0 : ℝ) 1 ∧ P_HP γ = 0 := by
  have hbr : ∃! γ : ℝ, γ ∈ Set.Icc (1431 / 2000 : ℝ) (1789 / 2500) ∧ P_HP γ = 0 := by
    apply existsUnique_root_of_strictAnti (f' := fun x => 40 * x ^ 4 + 16 * x ^ 3 - 36 * x ^ 2 - 14 * x + 2)
      (by norm_num) (by unfold P_HP; fun_prop)
    · intro x
      have h := ((((((hasDerivAt_const x (4 : ℝ)).add ((hasDerivAt_id x).const_mul (2 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-7 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-12 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (4 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (8 : ℝ)))
      convert h using 1
      · ext t; unfold P_HP; simp only [Pi.add_apply, id_eq]; ring
      · ring
    · intro x h1 h2; exact P_HP_deriv_neg_on_bracket h1 h2
    · unfold P_HP; norm_num
    · unfold P_HP; norm_num
  rcases hbr with ⟨γ, ⟨hγIcc, hγ0⟩, huniq⟩
  refine ⟨γ, ⟨⟨by linarith [hγIcc.1], by linarith [hγIcc.2]⟩, hγ0⟩, ?_⟩
  rintro x ⟨hxIcc, hx0⟩
  by_cases hL : x ≤ (1431 / 2000 : ℝ)
  · linarith [P_HP_pos_on_left hxIcc.1 hL]
  · by_cases hR : (1789 / 2500 : ℝ) ≤ x
    · linarith [P_HP_neg_on_right hR hxIcc.2]
    · exact huniq x ⟨⟨by linarith, by linarith⟩, hx0⟩

/-- The unique root $\gamma_{\mathrm{HP}} \in [0, 1]$ of $P_{\mathrm{HP}}(x) = 0$. -/
noncomputable def gammaHP : ℝ := Classical.choose P_HP_existsUnique_root

theorem gammaHP_spec : gammaHP ∈ Set.Icc (0 : ℝ) 1 ∧ P_HP gammaHP = 0 :=
  (Classical.choose_spec P_HP_existsUnique_root).1

theorem gammaHP_root : P_HP gammaHP = 0 := gammaHP_spec.2

theorem gammaHP_in_coarse_bracket :
    (1431 / 2000 : ℝ) ≤ gammaHP ∧ gammaHP ≤ (1789 / 2500 : ℝ) := by
  have hIcc := gammaHP_spec.1
  have h0 := gammaHP_root
  constructor
  · by_contra hlt; push Not at hlt
    linarith [P_HP_pos_on_left hIcc.1 hlt.le]
  · by_contra hgt; push Not at hgt
    linarith [P_HP_neg_on_right hgt.le hIcc.2]

/-- Exact 12-digit decimal root bracket: $\gamma_{\mathrm{HP}} = 0.715538861763\dots$. -/
theorem gammaHP_bounds_12 :
    (715538861763 / 1000000000000 : ℝ) < gammaHP ∧
    gammaHP < (715538861764 / 1000000000000 : ℝ) := by
  have hanti : StrictAntiOn P_HP (Set.Icc (1431 / 2000 : ℝ) (1789 / 2500)) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) (by unfold P_HP; fun_prop)
    · intro x _
      have h := ((((hasDerivAt_pow 5 x).const_mul (8 : ℝ)).add
        ((hasDerivAt_pow 4 x).const_mul (4 : ℝ))).add
        (((hasDerivAt_pow 3 x).const_mul (-12 : ℝ)).add
        (((hasDerivAt_pow 2 x).const_mul (-7 : ℝ)).add
        (((hasDerivAt_id x).const_mul (2 : ℝ)).add (hasDerivAt_const x (4 : ℝ))))))
      have h' : HasDerivAt P_HP (40 * x ^ 4 + 16 * x ^ 3 - 36 * x ^ 2 - 14 * x + 2) x := by
        convert h using 1
        · ext t; unfold P_HP; simp only [Pi.add_apply, id_eq]; ring
        · ring
      exact h'.hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx; exact P_HP_deriv_neg_on_bracket hx.1.le hx.2.le
  have hbr := gammaHP_in_coarse_bracket
  have hlo_pos : 0 < P_HP (715538861763 / 1000000000000 : ℝ) := by unfold P_HP; norm_num
  have hhi_neg : P_HP (715538861764 / 1000000000000 : ℝ) < 0 := by unfold P_HP; norm_num
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq] at hlo_pos; linarith [gammaHP_root]
    · have := hanti hbr ⟨by norm_num, by norm_num⟩ hlt
      linarith [gammaHP_root]
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt
    · rw [hEq] at hhi_neg; linarith [gammaHP_root]
    · have := hanti ⟨by norm_num, by norm_num⟩ hbr hlt
      linarith [gammaHP_root]

/-- For every $\mu \in (\gamma_{\mathrm{HP}}, 1]$, $P_{\mathrm{HP}}(\mu) < 0$. -/
theorem P_HP_neg_of_gt_gammaHP {μ : ℝ} (hgt : gammaHP < μ) (h1 : μ ≤ 1) : P_HP μ < 0 := by
  by_cases hR : (1789 / 2500 : ℝ) ≤ μ
  · exact P_HP_neg_on_right hR h1
  · have hanti : StrictAntiOn P_HP (Set.Icc (1431 / 2000 : ℝ) (1789 / 2500)) := by
      apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) (by unfold P_HP; fun_prop)
      · intro x _
        have h := ((((hasDerivAt_pow 5 x).const_mul (8 : ℝ)).add
          ((hasDerivAt_pow 4 x).const_mul (4 : ℝ))).add
          (((hasDerivAt_pow 3 x).const_mul (-12 : ℝ)).add
          (((hasDerivAt_pow 2 x).const_mul (-7 : ℝ)).add
          (((hasDerivAt_id x).const_mul (2 : ℝ)).add (hasDerivAt_const x (4 : ℝ))))))
        have h' : HasDerivAt P_HP (40 * x ^ 4 + 16 * x ^ 3 - 36 * x ^ 2 - 14 * x + 2) x := by
          convert h using 1
          · ext t; unfold P_HP; simp only [Pi.add_apply, id_eq]; ring
          · ring
        exact h'.hasDerivWithinAt
      · intro x hx; rw [interior_Icc] at hx; exact P_HP_deriv_neg_on_bracket hx.1.le hx.2.le
    have hbr := gammaHP_in_coarse_bracket
    have := hanti hbr ⟨by linarith [hbr.1], by linarith⟩ hgt
    linarith [gammaHP_root]

/-- Exact inverse polynomial of `γ` modulo `P_HP(γ) = 0`. -/
def hpInvPoly (γ : ℝ) : ℝ := (-1 / 2 : ℝ) + (7 / 4 : ℝ) * γ + (3 : ℝ) * γ ^ 2 + (-1 : ℝ) * γ ^ 3 + (-2 : ℝ) * γ ^ 4
theorem hp_inv_eq {γ : ℝ} (hP : P_HP γ = 0) :
    γ ≠ 0 ∧ γ * hpInvPoly γ = 1 ∧ γ⁻¹ = hpInvPoly γ := by
  have hne : γ ≠ 0 := by intro h0; subst h0; unfold P_HP at hP; norm_num at hP
  have hmul : γ * hpInvPoly γ - 1 = (-1 / 4 : ℝ) * P_HP γ := by
    unfold hpInvPoly P_HP; ring
  have h1 : γ * hpInvPoly γ = 1 := by linarith
  exact ⟨hne, h1, inv_eq_of_mul_eq_one_right h1⟩

def hp_A11 (γ : ℝ) : ℝ := (-1 : ℝ) * γ + (-1 : ℝ) * γ ^ 2 + (2 : ℝ) * γ ^ 4
def hp_A12 (γ : ℝ) : ℝ := (1 : ℝ) + (1 / 2 : ℝ) * γ + (1 / 4 : ℝ) * γ ^ 2 + (-2 : ℝ) * γ ^ 3 + (2 : ℝ) * γ ^ 4
def hp_A22 (γ : ℝ) : ℝ := (1 / 2 : ℝ) + (5 / 4 : ℝ) * γ + (-3 / 8 : ℝ) * γ ^ 2 + (-5 / 2 : ℝ) * γ ^ 3 + (-4 : ℝ) * γ ^ 4
def hp_m1 (γ : ℝ) : ℝ := (1 : ℝ) * γ + (1 : ℝ) * γ ^ 2 + (1 : ℝ) * γ ^ 3 + (-2 : ℝ) * γ ^ 4
def hp_m2 (γ : ℝ) : ℝ := (2 : ℝ) * γ + (-1 : ℝ) * γ ^ 3 + (-4 : ℝ) * γ ^ 4
def hp_m3 (γ : ℝ) : ℝ := (9 : ℝ) + (-7 / 2 : ℝ) * γ + (-55 / 4 : ℝ) * γ ^ 2 + (-16 : ℝ) * γ ^ 3 + (25 : ℝ) * γ ^ 4
def hp_m4 (γ : ℝ) : ℝ := (-5 : ℝ) + (7 / 2 : ℝ) * γ + (35 / 4 : ℝ) * γ ^ 2 + (8 : ℝ) * γ ^ 3 + (-18 : ℝ) * γ ^ 4

/-- Exact vanishing of the three critical monomial coefficients $c_{13}, c_{33}, c_{44} \equiv 0 \pmod{P_HP}$. -/
theorem hp_vanishing_c13_c33_c44 {γ : ℝ} (hP : P_HP γ = 0) :
    let gI := hpInvPoly γ
    let wV := wParam 0 0 γ
    let thV := thetaParam 0 0 γ
    evalMFreeF 0 0 (hpReducedVec γ gI thV 0 0 1 0) wV = 0 ∧
    evalMFreeF 0 0 (hpReducedVec γ gI thV 0 0 0 1) wV = 0 ∧
    (evalMFreeF 0 0 (hpReducedVec γ gI thV 1 0 1 0) wV -
     evalMFreeF 0 0 (hpReducedVec γ gI thV 1 0 0 0) wV -
     evalMFreeF 0 0 (hpReducedVec γ gI thV 0 0 1 0) wV) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · trans (((1 : ℝ) + (1 : ℝ) * γ + (-2 : ℝ) * γ ^ 2 + (-4 : ℝ) * γ ^ 3 + (4 : ℝ) * γ ^ 5) * P_HP γ)
    · unfold evalMFreeF evalLemma22F hpReducedVec thetaParam wParam hpInvPoly P_HP; ring
    · rw [hP, mul_zero]
  · trans (((0 : ℝ)) * P_HP γ)
    · unfold evalMFreeF evalLemma22F hpReducedVec thetaParam wParam hpInvPoly P_HP; ring
    · rw [hP, mul_zero]
  · trans (((0 : ℝ)) * P_HP γ)
    · unfold evalMFreeF evalLemma22F hpReducedVec thetaParam wParam hpInvPoly P_HP; ring
    · rw [hP, mul_zero]

/-- Exact 10-monomial quotient SOS identity for `hp`: holds identically for all
`y1, y2, y3, y4 : ℝ` whenever `P_HP γ = 0`. -/
theorem hp_10monomial_sos_identity {γ : ℝ} (hP : P_HP γ = 0) (y1 y2 y3 y4 : ℝ) :
    evalMFreeF 0 0 (hpReducedVec γ (hpInvPoly γ) (thetaParam 0 0 γ) y1 y2 y3 y4) (wParam 0 0 γ) =
      hp_A11 γ * y1 ^ 2 + hp_A12 γ * y1 * y2 + hp_A22 γ * y2 ^ 2
      - hp_m1 γ * sosP1 (hpInvPoly γ) (thetaParam 0 0 γ) y1 y2 y3 y4
      - hp_m2 γ * sosP2 (hpInvPoly γ) (thetaParam 0 0 γ) y2 y3 y4
      - hp_m3 γ * sosP3 y2 y3 y4
      - hp_m4 γ * sosP4 y3 y4 := by
  suffices hres : sosResidual γ (hpInvPoly γ) (wParam 0 0 γ) (thetaParam 0 0 γ) 0 0
      (hp_A11 γ) (hp_A12 γ) (hp_A22 γ)
      (hp_m1 γ) (hp_m2 γ) (hp_m3 γ) (hp_m4 γ) y1 y2 y3 y4 = 0 by
    unfold sosResidual at hres; linarith
  apply sosResidual_eq_zero_of_ten_basis
  · have hq : sosResidual γ (hpInvPoly γ) (wParam 0 0 γ) (thetaParam 0 0 γ) 0 0
        (hp_A11 γ) (hp_A12 γ) (hp_A22 γ)
        (hp_m1 γ) (hp_m2 γ) (hp_m3 γ) (hp_m4 γ) 1 0 0 0 = ((0 : ℝ)) * P_HP γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam hpInvPoly hp_A11 hp_A12 hp_A22
        hp_m1 hp_m2 hp_m3 hp_m4 P_HP; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (hpInvPoly γ) (wParam 0 0 γ) (thetaParam 0 0 γ) 0 0
        (hp_A11 γ) (hp_A12 γ) (hp_A22 γ)
        (hp_m1 γ) (hp_m2 γ) (hp_m3 γ) (hp_m4 γ) 0 1 0 0 = ((-1 / 8 : ℝ)) * P_HP γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam hpInvPoly hp_A11 hp_A12 hp_A22
        hp_m1 hp_m2 hp_m3 hp_m4 P_HP; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (hpInvPoly γ) (wParam 0 0 γ) (thetaParam 0 0 γ) 0 0
        (hp_A11 γ) (hp_A12 γ) (hp_A22 γ)
        (hp_m1 γ) (hp_m2 γ) (hp_m3 γ) (hp_m4 γ) 0 0 1 0 = ((1 : ℝ) + (1 : ℝ) * γ + (-2 : ℝ) * γ ^ 2 + (-4 : ℝ) * γ ^ 3 + (4 : ℝ) * γ ^ 5) * P_HP γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam hpInvPoly hp_A11 hp_A12 hp_A22
        hp_m1 hp_m2 hp_m3 hp_m4 P_HP; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (hpInvPoly γ) (wParam 0 0 γ) (thetaParam 0 0 γ) 0 0
        (hp_A11 γ) (hp_A12 γ) (hp_A22 γ)
        (hp_m1 γ) (hp_m2 γ) (hp_m3 γ) (hp_m4 γ) 0 0 0 1 = ((0 : ℝ)) * P_HP γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam hpInvPoly hp_A11 hp_A12 hp_A22
        hp_m1 hp_m2 hp_m3 hp_m4 P_HP; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (hpInvPoly γ) (wParam 0 0 γ) (thetaParam 0 0 γ) 0 0
        (hp_A11 γ) (hp_A12 γ) (hp_A22 γ)
        (hp_m1 γ) (hp_m2 γ) (hp_m3 γ) (hp_m4 γ) 1 1 0 0 = ((-3 / 8 : ℝ)) * P_HP γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam hpInvPoly hp_A11 hp_A12 hp_A22
        hp_m1 hp_m2 hp_m3 hp_m4 P_HP; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (hpInvPoly γ) (wParam 0 0 γ) (thetaParam 0 0 γ) 0 0
        (hp_A11 γ) (hp_A12 γ) (hp_A22 γ)
        (hp_m1 γ) (hp_m2 γ) (hp_m3 γ) (hp_m4 γ) 1 0 1 0 = ((1 : ℝ) + (1 : ℝ) * γ + (-2 : ℝ) * γ ^ 2 + (-4 : ℝ) * γ ^ 3 + (4 : ℝ) * γ ^ 5) * P_HP γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam hpInvPoly hp_A11 hp_A12 hp_A22
        hp_m1 hp_m2 hp_m3 hp_m4 P_HP; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (hpInvPoly γ) (wParam 0 0 γ) (thetaParam 0 0 γ) 0 0
        (hp_A11 γ) (hp_A12 γ) (hp_A22 γ)
        (hp_m1 γ) (hp_m2 γ) (hp_m3 γ) (hp_m4 γ) 1 0 0 1 = ((0 : ℝ)) * P_HP γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam hpInvPoly hp_A11 hp_A12 hp_A22
        hp_m1 hp_m2 hp_m3 hp_m4 P_HP; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (hpInvPoly γ) (wParam 0 0 γ) (thetaParam 0 0 γ) 0 0
        (hp_A11 γ) (hp_A12 γ) (hp_A22 γ)
        (hp_m1 γ) (hp_m2 γ) (hp_m3 γ) (hp_m4 γ) 0 1 1 0 = ((25 / 8 : ℝ) + (-1 / 2 : ℝ) * γ + (-9 / 2 : ℝ) * γ ^ 3 + (-2 : ℝ) * γ ^ 4 + (3 : ℝ) * γ ^ 5 + (2 : ℝ) * γ ^ 6) * P_HP γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam hpInvPoly hp_A11 hp_A12 hp_A22
        hp_m1 hp_m2 hp_m3 hp_m4 P_HP; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (hpInvPoly γ) (wParam 0 0 γ) (thetaParam 0 0 γ) 0 0
        (hp_A11 γ) (hp_A12 γ) (hp_A22 γ)
        (hp_m1 γ) (hp_m2 γ) (hp_m3 γ) (hp_m4 γ) 0 1 0 1 = ((-1 / 8 : ℝ)) * P_HP γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam hpInvPoly hp_A11 hp_A12 hp_A22
        hp_m1 hp_m2 hp_m3 hp_m4 P_HP; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (hpInvPoly γ) (wParam 0 0 γ) (thetaParam 0 0 γ) 0 0
        (hp_A11 γ) (hp_A12 γ) (hp_A22 γ)
        (hp_m1 γ) (hp_m2 γ) (hp_m3 γ) (hp_m4 γ) 0 0 1 1 = ((3 / 2 : ℝ) + (1 : ℝ) * γ + (1 / 2 : ℝ) * γ ^ 2 + (-1 : ℝ) * γ ^ 3 + (2 : ℝ) * γ ^ 5 + (-2 : ℝ) * γ ^ 6) * P_HP γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam hpInvPoly hp_A11 hp_A12 hp_A22
        hp_m1 hp_m2 hp_m3 hp_m4 P_HP; ring
    rw [hq, hP, mul_zero]

/-- Strict sign inequalities for `hp` certified over `[1431/2000, 1789/2500]` at `gammaHP`:
$w > 1$, $\theta > 0$, $(w - 1)(1 + K\alpha) < \gamma^2$, $m_1, m_2, m_3, m_4 > 0$, $A_{11} < 0$, $A_{12}^2 - 4 A_{11} A_{22} < 0$. -/
theorem hp_sos_signs :
    1 < wParam 0 0 gammaHP ∧
    0 < thetaParam 0 0 gammaHP ∧
    (wParam 0 0 gammaHP - 1) * (1 + 0 * 0) < gammaHP ^ 2 ∧
    0 < hp_m1 gammaHP ∧
    0 < hp_m2 gammaHP ∧
    0 < hp_m3 gammaHP ∧
    0 < hp_m4 gammaHP ∧
    hp_A11 gammaHP < 0 ∧
    hp_A12 gammaHP ^ 2 - 4 * hp_A11 gammaHP * hp_A22 gammaHP < 0 := by
  obtain ⟨hax, hxb⟩ := gammaHP_in_coarse_bracket
  have hP : P_HP gammaHP = 0 := gammaHP_root
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · suffices h : 0 < wParam 0 0 gammaHP - 1 by linarith
    unfold wParam
    have _hax : (1431 / 2000 : ℝ) ≤ gammaHP := by linarith
    have _hxb : gammaHP ≤ (1789 / 2500 : ℝ) := by linarith
    have _hu : 0 ≤ gammaHP - (1431 / 2000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1789 / 2500 : ℝ) - gammaHP := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
      (978106991 / 4000000000 : ℝ) (1913883319 / 7812500000 : ℝ) ((3670152537 / 5000000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) * ((1789 / 2500 : ℝ) - gammaHP) ^ 2 + (4590505153 / 6250000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) ^ 2 * ((1789 / 2500 : ℝ) - gammaHP))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold thetaParam wParam
    have _hax : (1431 / 2000 : ℝ) ≤ gammaHP := by linarith
    have _hxb : gammaHP ≤ (1789 / 2500 : ℝ) := by linarith
    have _hu : 0 ≤ gammaHP - (1431 / 2000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1789 / 2500 : ℝ) - gammaHP := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
      (3931654009 / 2000000000 : ℝ) (7677392931 / 3906250000 : ℝ) ((14742666713 / 2500000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) * ((1789 / 2500 : ℝ) - gammaHP) ^ 2 + (18427038347 / 3125000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) ^ 2 * ((1789 / 2500 : ℝ) - gammaHP))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · suffices h : 0 < gammaHP ^ 2 - (wParam 0 0 gammaHP - 1) * (1 + 0 * 0) by linarith
    unfold wParam
    have _hax : (1431 / 2000 : ℝ) ≤ gammaHP := by linarith
    have _hxb : gammaHP ≤ (1789 / 2500 : ℝ) := by linarith
    have _hu : 0 ≤ gammaHP - (1431 / 2000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1789 / 2500 : ℝ) - gammaHP := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
      (1069654009 / 4000000000 : ℝ) (2086767931 / 7812500000 : ℝ) ((4009666713 / 5000000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) * ((1789 / 2500 : ℝ) - gammaHP) ^ 2 + (5010163347 / 6250000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) ^ 2 * ((1789 / 2500 : ℝ) - gammaHP))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold hp_m1
    have _hax : (1431 / 2000 : ℝ) ≤ gammaHP := by linarith
    have _hxb : gammaHP ≤ (1789 / 2500 : ℝ) := by linarith
    have _hu : 0 ≤ gammaHP - (1431 / 2000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1789 / 2500 : ℝ) - gammaHP := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
      (8556542877879 / 8000000000000 : ℝ) (20892021039809 / 19531250000000 : ℝ) ((21391875432077 / 5000000000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) * ((1789 / 2500 : ℝ) - gammaHP) ^ 3 + (10027684485733 / 1562500000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) ^ 2 * ((1789 / 2500 : ℝ) - gammaHP) ^ 2 + (33426424386147 / 7812500000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) ^ 3 * ((1789 / 2500 : ℝ) - gammaHP))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold hp_m2
    have _hax : (1431 / 2000 : ℝ) ≤ gammaHP := by linarith
    have _hxb : gammaHP ≤ (1789 / 2500 : ℝ) := by linarith
    have _hu : 0 ≤ gammaHP - (1431 / 2000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1789 / 2500 : ℝ) - gammaHP := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
      (65501891379 / 4000000000000 : ℝ) (77322642717 / 4882812500000 : ℝ) ((324811200529 / 5000000000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) * ((1789 / 2500 : ℝ) - gammaHP) ^ 3 + (603960868239 / 6250000000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) ^ 2 * ((1789 / 2500 : ℝ) - gammaHP) ^ 2 + (499083194419 / 7812500000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) ^ 3 * ((1789 / 2500 : ℝ) - gammaHP))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold hp_m3
    have _hax : (1431 / 2000 : ℝ) ≤ gammaHP := by linarith
    have _hxb : gammaHP ≤ (1789 / 2500 : ℝ) := by linarith
    have _hu : 0 ≤ gammaHP - (1431 / 2000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1789 / 2500 : ℝ) - gammaHP := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
      (94688044641 / 640000000000 : ℝ) (229434923541 / 1562500000000 : ℝ) ((118137654659 / 200000000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) * ((1789 / 2500 : ℝ) - gammaHP) ^ 3 + (442182344173 / 500000000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) ^ 2 * ((1789 / 2500 : ℝ) - gammaHP) ^ 2 + (183895261209 / 312500000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) ^ 3 * ((1789 / 2500 : ℝ) - gammaHP))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold hp_m4
    have _hax : (1431 / 2000 : ℝ) ≤ gammaHP := by linarith
    have _hxb : gammaHP ≤ (1789 / 2500 : ℝ) := by linarith
    have _hu : 0 ≤ gammaHP - (1431 / 2000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1789 / 2500 : ℝ) - gammaHP := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
      (1572659409911 / 8000000000000 : ℝ) (3843273490781 / 19531250000000 : ℝ) ((1966307937909 / 2500000000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) * ((1789 / 2500 : ℝ) - gammaHP) ^ 3 + (921933339361 / 781250000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) ^ 2 * ((1789 / 2500 : ℝ) - gammaHP) ^ 2 + (1536932672237 / 1953125000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) ^ 3 * ((1789 / 2500 : ℝ) - gammaHP))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · suffices h : 0 < -hp_A11 gammaHP by linarith
    unfold hp_A11
    have _hax : (1431 / 2000 : ℝ) ≤ gammaHP := by linarith
    have _hxb : gammaHP ≤ (1789 / 2500 : ℝ) := by linarith
    have _hu : 0 ≤ gammaHP - (1431 / 2000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1789 / 2500 : ℝ) - gammaHP := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
      (5626196886879 / 8000000000000 : ℝ) (13734855953559 / 19531250000000 : ℝ) ((7032621272101 / 2500000000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) * ((1789 / 2500 : ℝ) - gammaHP) ^ 3 + (26371861312057 / 6250000000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) ^ 2 * ((1789 / 2500 : ℝ) - gammaHP) ^ 2 + (10988080221761 / 3906250000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) ^ 3 * ((1789 / 2500 : ℝ) - gammaHP))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · have hred : 4 * hp_A11 gammaHP * hp_A22 gammaHP - hp_A12 gammaHP ^ 2 =
        ((-39 / 2 : ℝ) + (49 / 4 : ℝ) * gammaHP + (271 / 8 : ℝ) * gammaHP ^ 2 + (235 / 8 : ℝ) * gammaHP ^ 3 + (-1029 / 16 : ℝ) * gammaHP ^ 4) + ((37 / 8 : ℝ) + (-49 / 8 : ℝ) * gammaHP + (3 / 4 : ℝ) * gammaHP ^ 2 + (-9 / 2 : ℝ) * gammaHP ^ 3) * P_HP gammaHP := by
      unfold hp_A11 hp_A12 hp_A22 P_HP; ring
    have hpos : 0 < (-39 / 2 : ℝ) + (49 / 4 : ℝ) * gammaHP + (271 / 8 : ℝ) * gammaHP ^ 2 + (235 / 8 : ℝ) * gammaHP ^ 3 + (-1029 / 16 : ℝ) * gammaHP ^ 4 := by
      have _hax : (1431 / 2000 : ℝ) ≤ gammaHP := by linarith
      have _hxb : gammaHP ≤ (1789 / 2500 : ℝ) := by linarith
      have _hu : 0 ≤ gammaHP - (1431 / 2000 : ℝ) := sub_nonneg.mpr _hax
      have _hv : 0 ≤ (1789 / 2500 : ℝ) - gammaHP := sub_nonneg.mpr _hxb
      apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
        (130947538138491 / 256000000000000 : ℝ) (320421191662211 / 625000000000000 : ℝ) ((163777310043179 / 80000000000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) * ((1789 / 2500 : ℝ) - gammaHP) ^ 3 + (614513039066653 / 200000000000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) ^ 2 * ((1789 / 2500 : ℝ) - gammaHP) ^ 2 + (256192068413319 / 125000000000000 : ℝ) * (gammaHP - (1431 / 2000 : ℝ)) ^ 3 * ((1789 / 2500 : ℝ) - gammaHP))
        (by norm_num) (by norm_num) (by positivity)
      ring
    rw [hP, mul_zero, add_zero] at hred; linarith

/-- Feasible cone non-positivity for `hp` at `gammaHP`. -/
theorem hp_sos_nonpos (y1 y2 y3 y4 : ℝ)
    (hi4 : 0 ≤ (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x21 -
               (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x12 -
               (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x13)
    (hx21 : 0 ≤ (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x21)
    (hx22 : 0 ≤ (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x22)
    (hx32 : 0 ≤ (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x32)
    (hx33 : 0 ≤ (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4).x33) :
    evalMFreeF 0 0 (hpReducedVec gammaHP (hpInvPoly gammaHP) (thetaParam 0 0 gammaHP) y1 y2 y3 y4) (wParam 0 0 gammaHP) ≤ 0 := by
  obtain ⟨_, hth, _, hm1, hm2, hm3, hm4, hA11, hdisc⟩ := hp_sos_signs
  obtain ⟨_, hinv, _⟩ := hp_inv_eq gammaHP_root
  have hγpos : 0 < gammaHP := by linarith [gammaHP_in_coarse_bracket.1]
  exact sos_nonpos_of_decomp hγpos hth hinv hm1 hm2 hm3 hm4 hA11 hdisc hi4 hx21 hx22 hx32 hx33
    (hp_10monomial_sos_identity gammaHP_root y1 y2 y3 y4)

/-! ## Section 4: Theorem 1.1(2) — Unconditional Two-Regime Primal Barrier for All $\mu > \gamma_{\mathrm{HP}}, w \ge 1$ -/

/-- Exact Regime II crossover cubic $Q_\star(\mu) = 4\mu^3 + \mu^2 - \mu - 2$. -/
def Q_star (μ : ℝ) : ℝ := 4 * μ ^ 3 + μ ^ 2 - μ - 2

/-- Exact Regime IIb polynomial $g(\mu) = 2\mu^4 + 9\mu^3 + 4\mu^2 - 3\mu - 4$. -/
def g_regime2 (μ : ℝ) : ℝ := 2 * μ ^ 4 + 9 * μ ^ 3 + 4 * μ ^ 2 - 3 * μ - 4

theorem q_star_at_796 :
    4 * (796 / 1000 : ℝ) ^ 3 + (796 / 1000) ^ 2 - (796 / 1000) = 14492573 / 7812500 ∧
    Q_star (796 / 1000) < 0 := by
  unfold Q_star; constructor <;> norm_num

theorem g_regime2_at_796 :
    g_regime2 (796 / 1000) = 363434447 / 244140625 ∧ 0 < g_regime2 (796 / 1000) := by
  unfold g_regime2; constructor <;> norm_num

private theorem Q_star_neg_on_left {μ : ℝ} (h0 : 0 ≤ μ) (hmid : μ ≤ (1 / 2 : ℝ)) :
    Q_star μ < 0 := by
  suffices h : 0 < -Q_star μ by linarith
  unfold Q_star
  have _hax : (0 : ℝ) ≤ μ := by linarith
  have _hxb : μ ≤ (1 / 2 : ℝ) := by linarith
  have _hu : 0 ≤ μ - (0 : ℝ) := sub_nonneg.mpr _hax
  have _hv : 0 ≤ (1 / 2 : ℝ) - μ := sub_nonneg.mpr _hxb
  apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
    (2 : ℝ) (7 / 4 : ℝ) ((13 / 2 : ℝ) * (μ - (0 : ℝ)) * ((1 / 2 : ℝ) - μ) ^ 2 + (27 / 4 : ℝ) * (μ - (0 : ℝ)) ^ 2 * ((1 / 2 : ℝ) - μ))
    (by norm_num) (by norm_num) (by positivity)
  ring

private theorem Q_star_deriv_pos {μ : ℝ} (hlo : (1 / 2 : ℝ) ≤ μ) (hhi : μ ≤ 1) :
    0 < 12 * μ ^ 2 + 2 * μ - 1 := by
  have _hax : (1 / 2 : ℝ) ≤ μ := by linarith
  have _hxb : μ ≤ (1 : ℝ) := by linarith
  have _hu : 0 ≤ μ - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
  have _hv : 0 ≤ (1 : ℝ) - μ := sub_nonneg.mpr _hxb
  apply pos_of_bernstein_sum 2 (by norm_num) _hax _hxb
    (3 : ℝ) (13 : ℝ) ((13 : ℝ) * (μ - (1 / 2 : ℝ)) * ((1 : ℝ) - μ))
    (by norm_num) (by norm_num) (by positivity)
  ring

/-- $Q_\star$ has a unique root $\mu_\star \in [0, 1]$. -/
theorem Q_star_existsUnique_root : ∃! μ : ℝ, μ ∈ Set.Icc (0 : ℝ) 1 ∧ Q_star μ = 0 := by
  have hbr : ∃! μ : ℝ, μ ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ Q_star μ = 0 := by
    apply existsUnique_root_of_strictMono (f' := fun x => 12 * x ^ 2 + 2 * x - 1)
      (by norm_num) (by unfold Q_star; fun_prop)
    · intro x
      have h := ((((hasDerivAt_const x (-2 : ℝ)).add ((hasDerivAt_id x).const_mul (-1 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (1 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (4 : ℝ)))
      convert h using 1
      · ext t; unfold Q_star; simp only [Pi.add_apply, id_eq]; ring
      · ring
    · intro x h1 h2; exact Q_star_deriv_pos h1 h2
    · unfold Q_star; norm_num
    · unfold Q_star; norm_num
  rcases hbr with ⟨μ, ⟨hμIcc, hμ0⟩, huniq⟩
  refine ⟨μ, ⟨⟨by linarith [hμIcc.1], hμIcc.2⟩, hμ0⟩, ?_⟩
  rintro x ⟨hxIcc, hx0⟩
  by_cases hL : x ≤ (1 / 2 : ℝ)
  · linarith [Q_star_neg_on_left hxIcc.1 hL]
  · exact huniq x ⟨⟨by linarith, hxIcc.2⟩, hx0⟩

/-- Exact Regime II crossover root $\mu_\star \approx 0.813299013956\dots$. -/
noncomputable def muStar : ℝ := Classical.choose Q_star_existsUnique_root

theorem muStar_spec : muStar ∈ Set.Icc (0 : ℝ) 1 ∧ Q_star muStar = 0 :=
  (Classical.choose_spec Q_star_existsUnique_root).1

/-- Exact 12-digit bracket for $\mu_\star = 0.813299013956\dots > 796/1000$. -/
theorem muStar_bounds_12 :
    (813299013956 / 1000000000000 : ℝ) < muStar ∧
    muStar < (813299013957 / 1000000000000 : ℝ) := by
  have hmono : StrictMonoOn Q_star (Set.Icc (1 / 2 : ℝ) 1) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by unfold Q_star; fun_prop)
    · intro x _
      have h := (((hasDerivAt_pow 3 x).const_mul (4 : ℝ)).add
        ((hasDerivAt_pow 2 x).const_mul (1 : ℝ))).add
        (((hasDerivAt_id x).const_mul (-1 : ℝ)).add (hasDerivAt_const x (-2 : ℝ)))
      have h' : HasDerivAt Q_star (12 * x ^ 2 + 2 * x - 1) x := by
        convert h using 1
        · ext t; unfold Q_star; simp only [Pi.add_apply, id_eq]; ring
        · ring
      exact h'.hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx; exact Q_star_deriv_pos hx.1.le hx.2.le
  have hgehalf : (1 / 2 : ℝ) ≤ muStar := by
    by_contra hlt; push Not at hlt
    linarith [Q_star_neg_on_left muStar_spec.1.1 hlt.le, muStar_spec.2]
  have hIcc : muStar ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨hgehalf, muStar_spec.1.2⟩
  have hlo : Q_star (813299013956 / 1000000000000 : ℝ) < 0 := by unfold Q_star; norm_num
  have hhi : 0 < Q_star (813299013957 / 1000000000000 : ℝ) := by unfold Q_star; norm_num
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq] at hlo; linarith [muStar_spec.2]
    · linarith [hmono hIcc ⟨by norm_num, by norm_num⟩ hlt, muStar_spec.2]
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt
    · rw [hEq] at hhi; linarith [muStar_spec.2]
    · linarith [hmono ⟨by norm_num, by norm_num⟩ hIcc hlt, muStar_spec.2]

/-- $g(\mu) > 0$ across $[796/1000, 1]$ (and strictly increasing on $[1/2, 1]$). -/
theorem g_regime2_pos_on_Icc {μ : ℝ} (hlo : (796 / 1000 : ℝ) ≤ μ) (hhi : μ ≤ 1) :
    0 < g_regime2 μ := by
  have hmono : StrictMonoOn g_regime2 (Set.Icc (1 / 2 : ℝ) 1) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by unfold g_regime2; fun_prop)
    · intro x _
      have h := (((hasDerivAt_pow 4 x).const_mul (2 : ℝ)).add
        ((hasDerivAt_pow 3 x).const_mul (9 : ℝ))).add
        (((hasDerivAt_pow 2 x).const_mul (4 : ℝ)).add
        (((hasDerivAt_id x).const_mul (-3 : ℝ)).add (hasDerivAt_const x (-4 : ℝ))))
      have h' : HasDerivAt g_regime2 (8 * x ^ 3 + 27 * x ^ 2 + 8 * x - 3) x := by
        convert h using 1
        · ext t; unfold g_regime2; simp only [Pi.add_apply, id_eq]; ring
        · ring
      exact h'.hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx
      have h1 : (1 / 2 : ℝ) ≤ x := hx.1.le
      have h2 : x ≤ 1 := hx.2.le
      have _hax : (1 / 2 : ℝ) ≤ x := by linarith
      have _hxb : x ≤ (1 : ℝ) := by linarith
      have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
      have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
      apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
        (35 / 4 : ℝ) (40 : ℝ) ((187 / 4 : ℝ) * (x - (1 / 2 : ℝ)) * ((1 : ℝ) - x) ^ 2 + (77 : ℝ) * (x - (1 / 2 : ℝ)) ^ 2 * ((1 : ℝ) - x))
        (by norm_num) (by norm_num) (by positivity)
      ring
  have h796 := g_regime2_at_796.2
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · exact h796
  · exact h796.trans (hmono ⟨by norm_num, by norm_num⟩ ⟨by linarith, hhi⟩ hlt)

/-- Strict positivity of the $(i_4)$ slack numerator $-4\mu^4 + 4\mu^3 + 2\mu^2 + \mu - 2 > 0$ on $[7/10, 1]$. -/
theorem delta4_num_pos {μ : ℝ} (hlo : (7 / 10 : ℝ) ≤ μ) (hhi : μ ≤ 1) :
    0 < -4 * μ ^ 4 + 4 * μ ^ 3 + 2 * μ ^ 2 + μ - 2 := by
  have _hax : (7 / 10 : ℝ) ≤ μ := by linarith
  have _hxb : μ ≤ (1 : ℝ) := by linarith
  have _hu : 0 ≤ μ - (7 / 10 : ℝ) := sub_nonneg.mpr _hax
  have _hv : 0 ≤ (1 : ℝ) - μ := sub_nonneg.mpr _hxb
  apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
    (229 / 2500 : ℝ) (1 : ℝ) ((203 / 125 : ℝ) * (μ - (7 / 10 : ℝ)) * ((1 : ℝ) - μ) ^ 3 + (21 / 5 : ℝ) * (μ - (7 / 10 : ℝ)) ^ 2 * ((1 : ℝ) - μ) ^ 2 + (37 / 10 : ℝ) * (μ - (7 / 10 : ℝ)) ^ 3 * ((1 : ℝ) - μ))
    (by norm_num) (by norm_num) (by positivity)
  ring

/-- Regime II limiting point $x^{(0)}(\mu, d_1)$. -/
def regimeIILimit (μ d1 : ℝ) : Lemma22Vec where
  x11 := 1
  x12 := μ
  x13 := d1 - 1 - μ
  x14 := 0
  x21 := μ * d1
  x22 := 0
  x23 := 0
  x24 := 0
  x32 := μ ^ 2 * d1
  x33 := 0
  x34 := 0

/-- Exact Regime IIa algebraic identity: $\mu F(x^{(0)}; w^*(\mu)) = (\mu - 1)(2\mu^2 + 2\mu + 1) P_{\mathrm{HP}}(\mu)$. -/
theorem regimeIIa_identity {μ : ℝ} (hμ : μ ≠ 0) :
    μ * evalLemma22F (regimeIILimit μ ((2 + 2 * μ - 4 * μ ^ 3) / μ)) (wStar μ) =
      (μ - 1) * (2 * μ ^ 2 + 2 * μ + 1) * P_HP μ := by
  unfold evalLemma22F regimeIILimit wStar P_HP
  field_simp [hμ]
  ring

/-- Exact Regime IIb algebraic identity: $2 F(x^{(0)}; w^*(\mu)) = \mu g(\mu)$. -/
theorem regimeIIb_identity (μ : ℝ) :
    2 * evalLemma22F (regimeIILimit μ (1 + μ)) (wStar μ) = μ * g_regime2 μ := by
  unfold evalLemma22F regimeIILimit wStar g_regime2
  ring

/-- Exact closed form at $\mu = 1$: $F(x^{(0)}; w) = (5 + w) / 2$ (and $= 4$ at $w^*(1) = 3$). -/
theorem regimeIIb_at_one (w : ℝ) :
    evalLemma22F (regimeIILimit 1 2) w = (5 + w) / 2 ∧
    evalLemma22F (regimeIILimit 1 2) (wStar 1) = 4 := by
  unfold evalLemma22F regimeIILimit wStar
  constructor <;> ring

/-- **Theorem 1.1(2) (Unconditional Two-Regime Primal Barrier at $\gamma_{\mathrm{HP}}$):**
For every $\mu \in (\gamma_{\mathrm{HP}}, 1]$ and every weight $w \ge 1$, the 11-variable
Lemma 2.2 CSP of Huang & Peng (`arXiv:2412.20234`) is strictly satisfiable. -/
theorem hp_primal_barrier_unconditional {μ w : ℝ}
    (hμ_gt : gammaHP < μ) (hμ_le : μ ≤ 1) (_hw : 1 ≤ w) :
    ∃ x : Lemma22Vec, IsLemma22Feasible x μ w := by
  have hμ715 : (715 / 1000 : ℝ) < μ := by
    have := gammaHP_in_coarse_bracket.1; linarith
  by_cases hreg : w < wStar μ
  · -- Regime I: 1 ≤ w < w*(μ) = 2μ³ + μ²
    set δ := min (μ / 4) ((wStar μ - w) / 20)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_le1 : δ ≤ μ / 4 := min_le_left _ _
    have hδ_le2 : δ ≤ (wStar μ - w) / 20 := min_le_right _ _
    refine ⟨⟨1, 0, 0, 0, δ, μ - 2 * δ, 0, 0, 0, μ ^ 2 - δ, 0⟩, ?_⟩
    unfold IsLemma22Feasible Lemma22Vec.d1 Lemma22Vec.d2 Lemma22Vec.d3 evalLemma22F
    refine ⟨by norm_num, le_rfl, le_rfl, le_rfl, hδ_pos.le, by linarith, le_rfl, le_rfl, le_rfl,
      by nlinarith, le_rfl, by nlinarith, by nlinarith, by nlinarith, by linarith, ?_⟩
    have hexp :
        δ * (0 - 1 - 0) + (μ - 2 * δ) * (0 + 0 + (μ ^ 2 - δ)) + 0 * 0 - 0 * (0 + δ + (μ - 2 * δ)) +
        1 / 2 * (δ + (μ - 2 * δ)) ^ 2 - 1 / 2 * (w * 1 ^ 2 + 0 ^ 2) + (w - 1) * 1 * 0 =
        1 / 2 * (wStar μ - w) - δ * (1 + 2 * μ + 2 * μ ^ 2) + 5 / 2 * δ ^ 2 := by
      unfold wStar; ring
    rw [hexp]
    have h5 : 1 + 2 * μ + 2 * μ ^ 2 ≤ 5 := by nlinarith
    have hsq : 0 ≤ 5 / 2 * δ ^ 2 := by positivity
    nlinarith
  · -- Regime II: w ≥ w*(μ)
    push Not at hreg
    set th := 2 + 2 * μ - 4 * μ ^ 3
    set d1 := max (th / μ) (1 + μ)
    have hμpos : 0 < μ := by linarith
    have hd1_ge : 1 + μ ≤ d1 := le_max_right _ _
    have hF0_pos : 0 < evalLemma22F (regimeIILimit μ d1) w := by
      -- Monotonicity in w: F(x^(0); w) - F(x^(0); w*(μ)) = (w - w*(μ)) * (μ - 1/2) ≥ 0
      have hw_mono : evalLemma22F (regimeIILimit μ d1) w - evalLemma22F (regimeIILimit μ d1) (wStar μ) =
          (w - wStar μ) * (μ - 1 / 2) := by
        unfold evalLemma22F regimeIILimit; ring
      suffices hFstar : 0 < evalLemma22F (regimeIILimit μ d1) (wStar μ) by nlinarith
      by_cases hsub : 1 + μ ≤ th / μ
      · -- Subregime IIa: d1 = th / μ
        have hd1_eq : d1 = th / μ := max_eq_left hsub
        rw [hd1_eq]
        have hPneg : P_HP μ < 0 := P_HP_neg_of_gt_gammaHP hμ_gt hμ_le
        have hμlt1 : μ < 1 := by
          rcases eq_or_lt_of_le hμ_le with rfl | hlt
          · exfalso; norm_num [th] at hsub
          · exact hlt
        have hid := regimeIIa_identity hμpos.ne'
        have hprod : 0 < (μ - 1) * (2 * μ ^ 2 + 2 * μ + 1) * P_HP μ := by
          have hq : 0 < 2 * μ ^ 2 + 2 * μ + 1 := by nlinarith
          have h1 : (μ - 1) * (2 * μ ^ 2 + 2 * μ + 1) < 0 := by nlinarith
          nlinarith
        have : 0 < μ * evalLemma22F (regimeIILimit μ (th / μ)) (wStar μ) := by linarith
        nlinarith
      · -- Subregime IIb: d1 = 1 + μ, and Q_star(μ) > 0 implies μ > 796/1000
        push Not at hsub
        have hd1_eq : d1 = 1 + μ := max_eq_right hsub.le
        rw [hd1_eq]
        have hQpos : 0 < Q_star μ := by
          have hmul : th < (1 + μ) * μ := (div_lt_iff₀ hμpos).mp hsub
          unfold Q_star; dsimp only [th] at hmul; nlinarith
        have h796 : (796 / 1000 : ℝ) < μ := by
          by_contra hle; push Not at hle
          have hmono : StrictMonoOn Q_star (Set.Icc (1 / 2 : ℝ) 1) := by
            apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by unfold Q_star; fun_prop)
            · intro x _
              have h := (((hasDerivAt_pow 3 x).const_mul (4 : ℝ)).add
                ((hasDerivAt_pow 2 x).const_mul (1 : ℝ))).add
                (((hasDerivAt_id x).const_mul (-1 : ℝ)).add (hasDerivAt_const x (-2 : ℝ)))
              have h' : HasDerivAt Q_star (12 * x ^ 2 + 2 * x - 1) x := by
                convert h using 1
                · ext t; unfold Q_star; simp only [Pi.add_apply, id_eq]; ring
                · ring
              exact h'.hasDerivWithinAt
            · intro x hx; rw [interior_Icc] at hx; exact Q_star_deriv_pos hx.1.le hx.2.le
          rcases eq_or_lt_of_le hle with rfl | hlt
          · linarith [q_star_at_796.2]
          · have := hmono ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hlt
            linarith [q_star_at_796.2]
        have hg := g_regime2_pos_on_Icc h796.le hμ_le
        have hid := regimeIIb_identity μ
        nlinarith
    -- Positivity of Δ4 = μ * d1 - (d1 - 1) > 0
    have hΔ4 : 0 < μ * d1 - (d1 - 1) := by
      by_cases hsub : 1 + μ ≤ th / μ
      · have hd1_eq : d1 = th / μ := max_eq_left hsub
        rw [hd1_eq]
        have hnum := delta4_num_pos (by linarith : (7 / 10 : ℝ) ≤ μ) hμ_le
        have hrew : μ * (th / μ) - (th / μ - 1) = (-4 * μ ^ 4 + 4 * μ ^ 3 + 2 * μ ^ 2 + μ - 2) / μ := by
          dsimp only [th]; field_simp [hμpos.ne']; ring
        rw [hrew]
        exact div_pos hnum hμpos
      · push Not at hsub
        have hd1_eq : d1 = 1 + μ := max_eq_right hsub.le
        rw [hd1_eq]
        have : μ * (1 + μ) - (1 + μ - 1) = μ ^ 2 := by ring
        rw [this]; positivity
    -- Explicit quadratic expansion of F(x'(ε); w) around ε = 0
    set F0 := evalLemma22F (regimeIILimit μ d1) w
    let c1 : ℝ :=
      (-3 / 2) * (μ ^ 2 * d1 - 1 - (d1 - 1 - μ)) + μ * d1 * (-3) +
      1 / 2 * (-3 * μ * d1) - 1 / 2 * (-2 * μ) + (w - 1) * (-1)
    let c2 : ℝ := (-3 / 2) * (-3) + 1 / 2 * (9 / 4) - 1 / 2
    set ε := min (min (1 / 10) (μ * d1 - (d1 - 1))) (F0 / (2 * (|c1| + |c2| + 1)))
    have hε_pos : 0 < ε := by
      have hden : 0 < 2 * (|c1| + |c2| + 1) := by positivity
      exact lt_min (lt_min (by norm_num) hΔ4) (div_pos hF0_pos hden)
    have hε_10 : ε ≤ 1 / 10 := (min_le_left _ _).trans (min_le_left _ _)
    have hε_Δ4 : ε ≤ μ * d1 - (d1 - 1) := (min_le_left _ _).trans (min_le_right _ _)
    have hε_F0 : ε ≤ F0 / (2 * (|c1| + |c2| + 1)) := min_le_right _ _
    refine ⟨⟨1, μ - ε, d1 - 1 - μ, 0, μ * d1 - 3 / 2 * ε, 0, 0, 0, μ ^ 2 * d1 - 3 * ε, 0, 0⟩, ?_⟩
    unfold IsLemma22Feasible Lemma22Vec.d1 Lemma22Vec.d2 Lemma22Vec.d3
    have hd1_pos : (17 / 10 : ℝ) < d1 := by linarith
    have hμ2_gt : (1 / 2 : ℝ) < μ ^ 2 := by nlinarith
    have hμ2_le : μ ^ 2 ≤ 1 := by nlinarith
    have hμd1 : (1 / 2 : ℝ) < μ * d1 := by nlinarith
    have hμ2d1 : (1 / 2 : ℝ) < μ ^ 2 * d1 := by nlinarith
    refine ⟨by norm_num, by linarith, by linarith, le_rfl,
      by nlinarith, le_rfl, le_rfl, le_rfl, by nlinarith, le_rfl, le_rfl,
      by nlinarith, by nlinarith, by nlinarith, by linarith, ?_⟩
    have hquad :
        evalLemma22F ⟨1, μ - ε, d1 - 1 - μ, 0, μ * d1 - 3 / 2 * ε, 0, 0, 0, μ ^ 2 * d1 - 3 * ε, 0, 0⟩ w =
        F0 + c1 * ε + c2 * ε ^ 2 := by
      dsimp only [F0, c1, c2]
      unfold evalLemma22F regimeIILimit
      ring
    rw [hquad]
    have hε_sq : ε ^ 2 ≤ ε := by nlinarith
    have h1 : -(|c1| * ε) ≤ c1 * ε := by
      have := neg_abs_le c1; nlinarith
    have h2 : -(|c2| * ε) ≤ c2 * ε ^ 2 := by
      have hle : -|c2| ≤ c2 := neg_abs_le c2
      have ha : 0 ≤ |c2| := abs_nonneg c2
      nlinarith
    have hden : 0 < 2 * (|c1| + |c2| + 1) := by positivity
    have hmul : ε * (2 * (|c1| + |c2| + 1)) ≤ F0 := (le_div_iff₀ hden).mp hε_F0
    linarith [h1, h2, hmul, hε_pos]


/-- Rational 11-variable vector for Theorem 1.1(2) exact $\mathbb{Q}_{\ge 0}^{11}$ feasibility. -/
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

/-- **Theorem 1.1(2) (Exact Rational Primal Feasibility in $\mathbb{Q}_{\ge 0}^{11}$):**
For every rational $\mu \in (\gamma_{\mathrm{HP}}, 1] \cap \mathbb{Q}$ and every rational
$w \ge 1$, the 11-variable Lemma 2.2 CSP is strictly satisfiable by an explicit rational vector
$x \in \mathbb{Q}_{\ge 0}^{11}$. -/
theorem hp_primal_barrier_rational {μ w : ℚ}
    (hμ_gt : gammaHP < (μ : ℝ)) (hμ_le : μ ≤ 1) (_hw : 1 ≤ w) :
    ∃ x : Lemma22VecQ, IsLemma22Feasible x.toReal (μ : ℝ) (w : ℝ) := by
  have hμ_leR : (μ : ℝ) ≤ 1 := by exact_mod_cast hμ_le
  have hμ715 : (715 / 1000 : ℝ) < (μ : ℝ) := by linarith [gammaHP_in_coarse_bracket.1]
  by_cases hreg : (w : ℝ) < wStar (μ : ℝ)
  · set δq : ℚ := min (μ / 4) ((2 * μ ^ 3 + μ ^ 2 - w) / 20)
    have hδ_cast : (δq : ℝ) = min ((μ : ℝ) / 4) ((wStar (μ : ℝ) - (w : ℝ)) / 20) := by
      dsimp only [δq]; unfold wStar; push_cast; rfl
    have hδ_pos : 0 < (δq : ℝ) := by rw [hδ_cast]; exact lt_min (by linarith) (by linarith)
    have hδ_le1 : (δq : ℝ) ≤ (μ : ℝ) / 4 := by rw [hδ_cast]; exact min_le_left _ _
    have hδ_le2 : (δq : ℝ) ≤ (wStar (μ : ℝ) - (w : ℝ)) / 20 := by rw [hδ_cast]; exact min_le_right _ _
    refine ⟨⟨1, 0, 0, 0, δq, μ - 2 * δq, 0, 0, 0, μ ^ 2 - δq, 0⟩, ?_⟩
    unfold Lemma22VecQ.toReal IsLemma22Feasible Lemma22Vec.d1 Lemma22Vec.d2 Lemma22Vec.d3 evalLemma22F
    push_cast
    refine ⟨by norm_num, le_rfl, le_rfl, le_rfl, hδ_pos.le, by linarith, le_rfl, le_rfl, le_rfl,
      by nlinarith, le_rfl, by linarith, by linarith, by nlinarith, by linarith, ?_⟩
    have hexp :
        (δq : ℝ) * (0 - 1 - 0) + ((μ : ℝ) - 2 * (δq : ℝ)) * (0 + 0 + ((μ : ℝ) ^ 2 - (δq : ℝ))) + 0 * 0
        - 0 * (0 + (δq : ℝ) + ((μ : ℝ) - 2 * (δq : ℝ)))
        + 1 / 2 * ((δq : ℝ) + ((μ : ℝ) - 2 * (δq : ℝ))) ^ 2
        - 1 / 2 * ((w : ℝ) * 1 ^ 2 + 0 ^ 2) + ((w : ℝ) - 1) * 1 * 0 =
        1 / 2 * (wStar (μ : ℝ) - (w : ℝ)) - (δq : ℝ) * (1 + 2 * (μ : ℝ) + 2 * (μ : ℝ) ^ 2) + 5 / 2 * (δq : ℝ) ^ 2 := by
      unfold wStar; ring
    rw [hexp]
    have h5 : 1 + 2 * (μ : ℝ) + 2 * (μ : ℝ) ^ 2 ≤ 5 := by nlinarith
    have hsq : 0 ≤ 5 / 2 * (δq : ℝ) ^ 2 := by positivity
    nlinarith
  · push Not at hreg
    set thq : ℚ := 2 + 2 * μ - 4 * μ ^ 3
    set d1q : ℚ := max (thq / μ) (1 + μ)
    have hth_cast : (thq : ℝ) = 2 + 2 * (μ : ℝ) - 4 * (μ : ℝ) ^ 3 := by dsimp only [thq]; push_cast; rfl
    have hd1_cast : (d1q : ℝ) = max ((thq : ℝ) / (μ : ℝ)) (1 + (μ : ℝ)) := by dsimp only [d1q]; push_cast; rfl
    have hμpos : (0 : ℝ) < (μ : ℝ) := by linarith
    have hd1_ge : 1 + (μ : ℝ) ≤ (d1q : ℝ) := by rw [hd1_cast]; exact le_max_right _ _
    have hF0_pos : 0 < evalLemma22F (regimeIILimit (μ : ℝ) (d1q : ℝ)) (w : ℝ) := by
      have hw_mono : evalLemma22F (regimeIILimit (μ : ℝ) (d1q : ℝ)) (w : ℝ) -
          evalLemma22F (regimeIILimit (μ : ℝ) (d1q : ℝ)) (wStar (μ : ℝ)) =
          ((w : ℝ) - wStar (μ : ℝ)) * ((μ : ℝ) - 1 / 2) := by
        unfold evalLemma22F regimeIILimit; ring
      suffices hFstar : 0 < evalLemma22F (regimeIILimit (μ : ℝ) (d1q : ℝ)) (wStar (μ : ℝ)) by nlinarith
      by_cases hsub : 1 + (μ : ℝ) ≤ (thq : ℝ) / (μ : ℝ)
      · have hd1_eq : (d1q : ℝ) = (thq : ℝ) / (μ : ℝ) := by rw [hd1_cast]; exact max_eq_left hsub
        rw [hd1_eq, hth_cast]
        have hPneg : P_HP (μ : ℝ) < 0 := P_HP_neg_of_gt_gammaHP hμ_gt hμ_leR
        have hμlt1 : (μ : ℝ) < 1 := by
          rcases eq_or_lt_of_le hμ_leR with h1 | hlt
          · exfalso; rw [hth_cast, h1] at hsub; norm_num at hsub
          · exact hlt
        have hid := regimeIIa_identity hμpos.ne'
        have hq : 0 < 2 * (μ : ℝ) ^ 2 + 2 * (μ : ℝ) + 1 := by nlinarith
        have h1 : ((μ : ℝ) - 1) * (2 * (μ : ℝ) ^ 2 + 2 * (μ : ℝ) + 1) < 0 := by nlinarith
        have hprod : 0 < ((μ : ℝ) - 1) * (2 * (μ : ℝ) ^ 2 + 2 * (μ : ℝ) + 1) * P_HP (μ : ℝ) := by nlinarith
        nlinarith
      · push Not at hsub
        have hd1_eq : (d1q : ℝ) = 1 + (μ : ℝ) := by rw [hd1_cast]; exact max_eq_right hsub.le
        rw [hd1_eq]
        have hQpos : 0 < Q_star (μ : ℝ) := by
          have hmul : (thq : ℝ) < (1 + (μ : ℝ)) * (μ : ℝ) := (div_lt_iff₀ hμpos).mp hsub
          rw [hth_cast] at hmul; unfold Q_star; nlinarith
        have h796 : (796 / 1000 : ℝ) < (μ : ℝ) := by
          by_contra hle; push Not at hle
          have hmono : StrictMonoOn Q_star (Set.Icc (1 / 2 : ℝ) 1) := by
            apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by unfold Q_star; fun_prop)
            · intro x _
              have h := (((hasDerivAt_pow 3 x).const_mul (4 : ℝ)).add
                ((hasDerivAt_pow 2 x).const_mul (1 : ℝ))).add
                (((hasDerivAt_id x).const_mul (-1 : ℝ)).add (hasDerivAt_const x (-2 : ℝ)))
              have h' : HasDerivAt Q_star (12 * x ^ 2 + 2 * x - 1) x := by
                convert h using 1
                · ext t; unfold Q_star; simp only [Pi.add_apply, id_eq]; ring
                · ring
              exact h'.hasDerivWithinAt
            · intro x hx; rw [interior_Icc] at hx; exact Q_star_deriv_pos hx.1.le hx.2.le
          rcases eq_or_lt_of_le hle with hEq | hlt
          · rw [hEq] at hQpos; linarith [q_star_at_796.2]
          · have := hmono ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ hlt
            linarith [q_star_at_796.2]
        have hg := g_regime2_pos_on_Icc h796.le hμ_leR
        have hid := regimeIIb_identity (μ : ℝ)
        nlinarith
    have hΔ4 : 0 < (μ : ℝ) * (d1q : ℝ) - ((d1q : ℝ) - 1) := by
      by_cases hsub : 1 + (μ : ℝ) ≤ (thq : ℝ) / (μ : ℝ)
      · have hd1_eq : (d1q : ℝ) = (thq : ℝ) / (μ : ℝ) := by rw [hd1_cast]; exact max_eq_left hsub
        rw [hd1_eq, hth_cast]
        have hnum := delta4_num_pos (by linarith : (7 / 10 : ℝ) ≤ (μ : ℝ)) hμ_leR
        have hrew : (μ : ℝ) * ((2 + 2 * (μ : ℝ) - 4 * (μ : ℝ) ^ 3) / (μ : ℝ)) -
            ((2 + 2 * (μ : ℝ) - 4 * (μ : ℝ) ^ 3) / (μ : ℝ) - 1) =
            (-4 * (μ : ℝ) ^ 4 + 4 * (μ : ℝ) ^ 3 + 2 * (μ : ℝ) ^ 2 + (μ : ℝ) - 2) / (μ : ℝ) := by
          field_simp [hμpos.ne']; ring
        rw [hrew]; exact div_pos hnum hμpos
      · push Not at hsub
        have hd1_eq : (d1q : ℝ) = 1 + (μ : ℝ) := by rw [hd1_cast]; exact max_eq_right hsub.le
        rw [hd1_eq]
        have : (μ : ℝ) * (1 + (μ : ℝ)) - (1 + (μ : ℝ) - 1) = (μ : ℝ) ^ 2 := by ring
        rw [this]; positivity
    let F0q : ℚ := (μ * d1q) * (μ ^ 2 * d1q - 1 - (d1q - 1 - μ)) + 1 / 2 * (μ * d1q) ^ 2 -
      1 / 2 * (w + μ ^ 2) + (w - 1) * μ
    have hF0_cast : (F0q : ℝ) = evalLemma22F (regimeIILimit (μ : ℝ) (d1q : ℝ)) (w : ℝ) := by
      dsimp only [F0q]; unfold evalLemma22F regimeIILimit; push_cast; ring
    let c1q : ℚ :=
      (-3 / 2) * (μ ^ 2 * d1q - 1 - (d1q - 1 - μ)) + μ * d1q * (-3) +
      1 / 2 * (-3 * μ * d1q) - 1 / 2 * (-2 * μ) + (w - 1) * (-1)
    let c2q : ℚ := (-3 / 2) * (-3) + 1 / 2 * (9 / 4) - 1 / 2
    set εq : ℚ := min (min (1 / 10) (μ * d1q - (d1q - 1))) (F0q / (2 * (|c1q| + |c2q| + 1)))
    have hε_cast : (εq : ℝ) =
        min (min (1 / 10 : ℝ) ((μ : ℝ) * (d1q : ℝ) - ((d1q : ℝ) - 1)))
            ((F0q : ℝ) / (2 * (|(c1q : ℝ)| + |(c2q : ℝ)| + 1))) := by
      dsimp only [εq]; push_cast; rfl
    have hε_pos : 0 < (εq : ℝ) := by
      rw [hε_cast, hF0_cast]
      have hden : 0 < 2 * (|(c1q : ℝ)| + |(c2q : ℝ)| + 1) := by positivity
      exact lt_min (lt_min (by norm_num) hΔ4) (div_pos hF0_pos hden)
    have hε_10 : (εq : ℝ) ≤ 1 / 10 := by rw [hε_cast]; exact (min_le_left _ _).trans (min_le_left _ _)
    have hε_Δ4 : (εq : ℝ) ≤ (μ : ℝ) * (d1q : ℝ) - ((d1q : ℝ) - 1) := by
      rw [hε_cast]; exact (min_le_left _ _).trans (min_le_right _ _)
    have hε_F0 : (εq : ℝ) ≤ (F0q : ℝ) / (2 * (|(c1q : ℝ)| + |(c2q : ℝ)| + 1)) := by
      rw [hε_cast]; exact min_le_right _ _
    refine ⟨⟨1, μ - εq, d1q - 1 - μ, 0, μ * d1q - 3 / 2 * εq, 0, 0, 0, μ ^ 2 * d1q - 3 * εq, 0, 0⟩, ?_⟩
    unfold Lemma22VecQ.toReal IsLemma22Feasible Lemma22Vec.d1 Lemma22Vec.d2 Lemma22Vec.d3
    push_cast
    have hd1_pos : (17 / 10 : ℝ) < (d1q : ℝ) := by linarith
    have hμ2_gt : (1 / 2 : ℝ) < (μ : ℝ) ^ 2 := by nlinarith
    have hμ2_le : (μ : ℝ) ^ 2 ≤ 1 := by nlinarith only [hμ_leR, hμpos]
    have hμd1 : (1 / 2 : ℝ) < (μ : ℝ) * (d1q : ℝ) := by nlinarith only [hμ715, hd1_pos]
    have hμ2d1 : (1 / 2 : ℝ) < (μ : ℝ) ^ 2 * (d1q : ℝ) := by nlinarith only [hμ2_gt, hd1_pos]
    refine ⟨by norm_num, by linarith only [hμ715, hε_10], by linarith only [hd1_ge], le_rfl,
      by linarith only [hμd1, hε_10], le_rfl, le_rfl, le_rfl, by linarith only [hμ2d1, hε_10], le_rfl, le_rfl,
      by nlinarith only [hμ_leR, hε_pos],
      by nlinarith only [hμ2_le, hε_pos],
      by nlinarith only [hμ_leR, hε_pos],
      by linarith only [hε_Δ4, hε_pos], ?_⟩
    have hquad :
        evalLemma22F ⟨1, (μ : ℝ) - (εq : ℝ), (d1q : ℝ) - 1 - (μ : ℝ), 0,
          (μ : ℝ) * (d1q : ℝ) - 3 / 2 * (εq : ℝ), 0, 0, 0,
          (μ : ℝ) ^ 2 * (d1q : ℝ) - 3 * (εq : ℝ), 0, 0⟩ (w : ℝ) =
        (F0q : ℝ) + (c1q : ℝ) * (εq : ℝ) + (c2q : ℝ) * (εq : ℝ) ^ 2 := by
      dsimp only [F0q, c1q, c2q]; unfold evalLemma22F; push_cast; ring
    rw [hquad]
    have hε_sq : (εq : ℝ) ^ 2 ≤ (εq : ℝ) := by nlinarith only [hε_pos, hε_10]
    have h1 : -(|(c1q : ℝ)| * (εq : ℝ)) ≤ (c1q : ℝ) * (εq : ℝ) := by
      have := neg_abs_le (c1q : ℝ); nlinarith only [this, hε_pos]
    have h2 : -(|(c2q : ℝ)| * (εq : ℝ)) ≤ (c2q : ℝ) * (εq : ℝ) ^ 2 := by
      have hle := neg_abs_le (c2q : ℝ)
      have ha : 0 ≤ |(c2q : ℝ)| := abs_nonneg (c2q : ℝ)
      nlinarith only [hle, ha, hε_sq, hε_pos]
    have hden : 0 < 2 * (|(c1q : ℝ)| + |(c2q : ℝ)| + 1) := by positivity
    have hmul : (εq : ℝ) * (2 * (|(c1q : ℝ)| + |(c2q : ℝ)| + 1)) ≤ (F0q : ℝ) :=
      (le_div_iff₀ hden).mp hε_F0
    have hexp_m : (εq : ℝ) * (2 * (|(c1q : ℝ)| + |(c2q : ℝ)| + 1)) =
        2 * (|(c1q : ℝ)| * (εq : ℝ)) + 2 * (|(c2q : ℝ)| * (εq : ℝ)) + 2 * (εq : ℝ) := by ring
    have ha1 : 0 ≤ |(c1q : ℝ)| * (εq : ℝ) := by positivity
    have ha2 : 0 ≤ |(c2q : ℝ)| * (εq : ℝ) := by positivity
    rw [hexp_m, hF0_cast] at hmul
    rw [hF0_cast]
    linarith only [h1, h2, hmul, ha1, ha2, hε_pos]

/-! ## Section 5: Theorem 1.2 — Exact Algebraic Certificates for the Fixed $m$-Free Degree-8 LP/SOS Ansatz & $m = 6$ Crossover

These certify unique algebraic roots and reduced-cone non-positivity at the specified parameter
choices; they do not prove optimality over the relaxation's admissible parameters
(`MaxLeanMFree.lean` certifies stronger numerical bounds with different parameter choices). -/

/-- **Theorem 1.2 Step 2 (Internal Out-Degree Concentration in $D[X_{11}]$):**
For any positive real weight $w > 0$ and vertices $u, v$, if
$w |N^+(v) \cap X_1| + |N^+(v) \cap X_2| \le w |N^+(y) \cap X_1| + |N^+(y) \cap X_2|$
for every $y \in X_1 = N^+(u)$ (where $X_2 = N^{++}(u)$),
then every $y \in X_{11} = X_1 \cap N^+(v)$ satisfies
$w \cdot |N^+(y) \cap X_{11}| \ge w(|X_{11}| - |X_{12}|) - |X_{22}|$. -/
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
      w * ((D.outNbr y ∩ X11).card : ℝ) := by
  intro X1 X2 X11 X12 X22 y hy
  have ⟨hyX1, hyv⟩ := Finset.mem_inter.mp hy
  have hvy : D.adj v y := D.mem_outNbr.mp hyv
  -- Every z ∈ N^+(y) ∩ X1 lies in X11 ∪ X12 (since dist^+(v, z) ≤ 2 via v → y → z)
  have hsub1 : D.outNbr y ∩ X1 ⊆ (D.outNbr y ∩ X11) ∪ X12 := by
    intro z hz
    have ⟨hyz, hzX1⟩ := Finset.mem_inter.mp hz
    by_cases hzv : z ∈ D.outNbr v
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyz, Finset.mem_inter.mpr ⟨hzX1, hzv⟩⟩)
    · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzX1, ?_⟩)
      rw [D.mem_secondOutNbr]
      have hne : z ≠ v := fun hEq => D.asymm hvy (hEq ▸ D.mem_outNbr.mp hyz)
      exact ⟨hne, fun h => hzv (D.mem_outNbr.mpr h), y, hvy, D.mem_outNbr.mp hyz⟩
  -- Every z ∈ N^+(y) ∩ X2 lies in (X2 ∩ N^+(v)) ∪ X22
  have hsub2 : D.outNbr y ∩ X2 ⊆ (D.outNbr v ∩ X2) ∪ X22 := by
    intro z hz
    have ⟨hyz, hzX2⟩ := Finset.mem_inter.mp hz
    by_cases hzv : z ∈ D.outNbr v
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzv, hzX2⟩)
    · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzX2, ?_⟩)
      rw [D.mem_secondOutNbr]
      have hne : z ≠ v := fun hEq => D.asymm hvy (hEq ▸ D.mem_outNbr.mp hyz)
      exact ⟨hne, fun h => hzv (D.mem_outNbr.mpr h), y, hvy, D.mem_outNbr.mp hyz⟩
  have hc1 : (D.outNbr y ∩ X1).card ≤ (D.outNbr y ∩ X11).card + X12.card :=
    (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
  have hc2 : (D.outNbr y ∩ X2).card ≤ (D.outNbr v ∩ X2).card + X22.card :=
    (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
  have hc1R : ((D.outNbr y ∩ X1).card : ℝ) ≤ ((D.outNbr y ∩ X11).card : ℝ) + (X12.card : ℝ) := by
    exact_mod_cast hc1
  have hc2R : ((D.outNbr y ∩ X2).card : ℝ) ≤ ((D.outNbr v ∩ X2).card : ℝ) + (X22.card : ℝ) := by
    exact_mod_cast hc2
  have hcomm : D.outNbr v ∩ X1 = X11 := Finset.inter_comm _ _
  have hm := hmin y hyX1
  rw [show D.outNbr v ∩ D.outNbr u = X11 from hcomm] at hm
  change w * (X11.card : ℝ) + ((D.outNbr v ∩ X2).card : ℝ) ≤
    w * ((D.outNbr y ∩ X1).card : ℝ) + ((D.outNbr y ∩ X2).card : ℝ) at hm
  nlinarith

/-- **Theorem 1.2 Step 4 (Globally Valid Homogeneous Quadratic Lower Bound):**
For every $\alpha \ge 0$, $x_{11} > 0$, and $L \in \mathbb{R}$,
$2(\alpha x_{11}) L - (\alpha x_{11})^2 \le \max(0, L)^2$. -/
theorem max_sq_ge_tangent {α x11 L : ℝ} (hα : 0 ≤ α) (hx : 0 < x11) :
    2 * (α * x11) * L - (α * x11) ^ 2 ≤ (max 0 L) ^ 2 := by
  by_cases hL : 0 ≤ L
  · rw [max_eq_right hL]
    nlinarith [sq_nonneg (L - α * x11)]
  · push Not at hL
    rw [max_eq_left hL.le]
    have h1 : 0 ≤ α * x11 := by positivity
    nlinarith [sq_nonneg (α * x11)]

/-- Primitive degree-8 polynomial $P_3^*(x)$ for 3-free oriented graphs ($\alpha = 1/14$). -/
def P3_star (x : ℝ) : ℝ := (-22378050 : ℝ) + (-24963735 : ℝ) * x + (28639207 : ℝ) * x ^ 2 + (125596310 : ℝ) * x ^ 3 + (42451990 : ℝ) * x ^ 4 + (-113347780 : ℝ) * x ^ 5 + (-134773912 : ℝ) * x ^ 6 + (30293760 : ℝ) * x ^ 7 + (69148800 : ℝ) * x ^ 8

private theorem P3_star_deriv_pos {x : ℝ} (hlo : (715 / 1000 : ℝ) ≤ x) (hhi : x ≤ (720 / 1000 : ℝ)) :
    0 < (-24963735 : ℝ) + (57278414 : ℝ) * x + (376788930 : ℝ) * x ^ 2 + (169807960 : ℝ) * x ^ 3 + (-566738900 : ℝ) * x ^ 4 + (-808643472 : ℝ) * x ^ 5 + (212056320 : ℝ) * x ^ 6 + (553190400 : ℝ) * x ^ 7 := by
  have _hax : (143 / 200 : ℝ) ≤ x := by linarith
  have _hxb : x ≤ (18 / 25 : ℝ) := by linarith
  have _hu : 0 ≤ x - (143 / 200 : ℝ) := sub_nonneg.mpr _hax
  have _hv : 0 ≤ (18 / 25 : ℝ) - x := sub_nonneg.mpr _hxb
  apply pos_of_bernstein_sum 7 (by norm_num) _hax _hxb
    (1644905813877762353 / 31250000000 : ℝ) (12510975554385117 / 244140625 : ℝ) ((91772629054457844859 / 250000000000 : ℝ) * (x - (143 / 200 : ℝ)) * ((18 / 25 : ℝ) - x) ^ 6 + (548571307414385365827 / 500000000000 : ℝ) * (x - (143 / 200 : ℝ)) ^ 2 * ((18 / 25 : ℝ) - x) ^ 5 + (91082498529591432471 / 50000000000 : ℝ) * (x - (143 / 200 : ℝ)) ^ 3 * ((18 / 25 : ℝ) - x) ^ 4 + (5670904844286529103 / 3125000000 : ℝ) * (x - (143 / 200 : ℝ)) ^ 4 * ((18 / 25 : ℝ) - x) ^ 3 + (8473546397883311721 / 7812500000 : ℝ) * (x - (143 / 200 : ℝ)) ^ 5 * ((18 / 25 : ℝ) - x) ^ 2 + (351689678286071177 / 976562500 : ℝ) * (x - (143 / 200 : ℝ)) ^ 6 * ((18 / 25 : ℝ) - x))
    (by norm_num) (by norm_num) (by positivity)
  ring

/-- $P_3^*$ has a unique root $\gamma_3^*$ in $[715/1000, 720/1000]$. -/
theorem P3_star_existsUnique_root : ∃! γ : ℝ, γ ∈ Set.Icc (715 / 1000 : ℝ) (720 / 1000) ∧ P3_star γ = 0 := by
  apply existsUnique_root_of_strictMono (f' := fun x => (-24963735 : ℝ) + (57278414 : ℝ) * x + (376788930 : ℝ) * x ^ 2 + (169807960 : ℝ) * x ^ 3 + (-566738900 : ℝ) * x ^ 4 + (-808643472 : ℝ) * x ^ 5 + (212056320 : ℝ) * x ^ 6 + (553190400 : ℝ) * x ^ 7)
    (by norm_num) (by unfold P3_star; fun_prop)
  · intro x
    have h := (((((((((hasDerivAt_const x (-22378050 : ℝ)).add ((hasDerivAt_id x).const_mul (-24963735 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (28639207 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (125596310 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (42451990 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-113347780 : ℝ))).add ((hasDerivAt_pow 6 x).const_mul (-134773912 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul (30293760 : ℝ))).add ((hasDerivAt_pow 8 x).const_mul (69148800 : ℝ)))
    convert h using 1
    · ext t; unfold P3_star; simp only [Pi.add_apply, id_eq]
    · ring
  · intro x h1 h2; exact P3_star_deriv_pos h1 h2
  · unfold P3_star; norm_num
  · unfold P3_star; norm_num

/-- Unique root $\gamma_3^* \in [715/1000, 720/1000]$ of $P_3^*(x) = 0$. -/
noncomputable def gamma3Star : ℝ := Classical.choose P3_star_existsUnique_root

theorem gamma3Star_spec : gamma3Star ∈ Set.Icc (715 / 1000 : ℝ) (720 / 1000) ∧ P3_star gamma3Star = 0 :=
  (Classical.choose_spec P3_star_existsUnique_root).1

theorem gamma3Star_root : P3_star gamma3Star = 0 := gamma3Star_spec.2

private theorem P3_star_strictMono : StrictMonoOn P3_star (Set.Icc (715 / 1000 : ℝ) (720 / 1000)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by unfold P3_star; fun_prop)
  · intro x _
    have hd : HasDerivAt P3_star ((-24963735 : ℝ) + (57278414 : ℝ) * x + (376788930 : ℝ) * x ^ 2 + (169807960 : ℝ) * x ^ 3 + (-566738900 : ℝ) * x ^ 4 + (-808643472 : ℝ) * x ^ 5 + (212056320 : ℝ) * x ^ 6 + (553190400 : ℝ) * x ^ 7) x := by
      have h := (((((((((hasDerivAt_const x (-22378050 : ℝ)).add ((hasDerivAt_id x).const_mul (-24963735 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (28639207 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (125596310 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (42451990 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-113347780 : ℝ))).add ((hasDerivAt_pow 6 x).const_mul (-134773912 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul (30293760 : ℝ))).add ((hasDerivAt_pow 8 x).const_mul (69148800 : ℝ)))
      convert h using 1
      · ext t; unfold P3_star; simp only [Pi.add_apply, id_eq]
      · ring
    exact hd.hasDerivWithinAt
  · intro x hx; rw [interior_Icc] at hx; exact P3_star_deriv_pos hx.1.le hx.2.le

theorem gamma3Star_in_coarse_bracket : (7179 / 10000 : ℝ) ≤ gamma3Star ∧ gamma3Star ≤ (359 / 500 : ℝ) := by
  have hlo : P3_star (7179 / 10000 : ℝ) < 0 := by unfold P3_star; norm_num
  have hhi : 0 < P3_star (359 / 500 : ℝ) := by unfold P3_star; norm_num
  constructor
  · by_contra hlt; push Not at hlt
    linarith [P3_star_strictMono gamma3Star_spec.1 ⟨by norm_num, by norm_num⟩ hlt, gamma3Star_root]
  · by_contra hgt; push Not at hgt
    linarith [P3_star_strictMono ⟨by norm_num, by norm_num⟩ gamma3Star_spec.1 hgt, gamma3Star_root]

/-- Exact 12-digit root bracket for $\gamma_3^* = 0.717933012571\dots$. -/
theorem gamma3Star_bounds_12 :
    (717933012571 / 1000000000000 : ℝ) < gamma3Star ∧ gamma3Star < (717933012572 / 1000000000000 : ℝ) := by
  have hlo : P3_star (717933012571 / 1000000000000 : ℝ) < 0 := by unfold P3_star; norm_num
  have hhi : 0 < P3_star (717933012572 / 1000000000000 : ℝ) := by unfold P3_star; norm_num
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq] at hlo; linarith [gamma3Star_root]
    · linarith [P3_star_strictMono gamma3Star_spec.1 ⟨by norm_num, by norm_num⟩ hlt, gamma3Star_root]
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt
    · rw [hEq] at hhi; linarith [gamma3Star_root]
    · linarith [P3_star_strictMono ⟨by norm_num, by norm_num⟩ gamma3Star_spec.1 hlt, gamma3Star_root]

/-- Exact inverse polynomial of `γ` modulo `P3_star(γ) = 0`. -/
def m3InvPoly (γ : ℝ) : ℝ := (-7463 / 6690 : ℝ) + (28639207 / 22378050 : ℝ) * γ + (12559631 / 2237805 : ℝ) * γ ^ 2 + (4245199 / 2237805 : ℝ) * γ ^ 3 + (-11334778 / 2237805 : ℝ) * γ ^ 4 + (-67386956 / 11189025 : ℝ) * γ ^ 5 + (1009792 / 745935 : ℝ) * γ ^ 6 + (153664 / 49729 : ℝ) * γ ^ 7
theorem m3_inv_eq {γ : ℝ} (hP : P3_star γ = 0) :
    γ ≠ 0 ∧ γ * m3InvPoly γ = 1 ∧ γ⁻¹ = m3InvPoly γ := by
  have hne : γ ≠ 0 := by intro h0; subst h0; unfold P3_star at hP; norm_num at hP
  have hmul : γ * m3InvPoly γ - 1 = (1 / 22378050 : ℝ) * P3_star γ := by
    unfold m3InvPoly P3_star; ring
  have h1 : γ * m3InvPoly γ = 1 := by linarith
  exact ⟨hne, h1, inv_eq_of_mul_eq_one_right h1⟩

def m3_A11 (γ : ℝ) : ℝ := (-15 / 14 : ℝ) * γ + (-193 / 223 : ℝ) * γ ^ 2 + (-13 / 223 : ℝ) * γ ^ 3 + (420 / 223 : ℝ) * γ ^ 4
def m3_A12 (γ : ℝ) : ℝ := (15 / 7 : ℝ) * γ ^ 2 + (193 / 223 : ℝ) * γ ^ 3 + (236 / 223 : ℝ) * γ ^ 4 + (-420 / 223 : ℝ) * γ ^ 5
def m3_A22 (γ : ℝ) : ℝ := (15 / 14 : ℝ) * γ + (459 / 1561 : ℝ) * γ ^ 2 + (-3163 / 3122 : ℝ) * γ ^ 3 + (-1955 / 446 : ℝ) * γ ^ 4 + (-1 : ℝ) * γ ^ 5
def m3_m1 (γ : ℝ) : ℝ := (15 / 14 : ℝ) * γ + (193 / 223 : ℝ) * γ ^ 2 + (236 / 223 : ℝ) * γ ^ 3 + (-420 / 223 : ℝ) * γ ^ 4
def m3_m2 (γ : ℝ) : ℝ := (29 / 14 : ℝ) * γ + (-643 / 3122 : ℝ) * γ ^ 2 + (-210 / 223 : ℝ) * γ ^ 3 + (-866 / 223 : ℝ) * γ ^ 4
def m3_m3 (γ : ℝ) : ℝ := (15 / 98 : ℝ) + (-6943 / 21854 : ℝ) * γ + (768570 / 348103 : ℝ) * γ ^ 2 + (-1878880 / 348103 : ℝ) * γ ^ 3 + (39810 / 49729 : ℝ) * γ ^ 4 + (15284 / 49729 : ℝ) * γ ^ 5 + (2520 / 223 : ℝ) * γ ^ 6 + (-352800 / 49729 : ℝ) * γ ^ 7
def m3_m4 (γ : ℝ) : ℝ := (-15 / 98 : ℝ) + (-39887 / 21854 : ℝ) * γ + (-181538 / 49729 : ℝ) * γ ^ 2 + (2621804 / 348103 : ℝ) * γ ^ 3 + (430050 / 49729 : ℝ) * γ ^ 4 + (127096 / 49729 : ℝ) * γ ^ 5 + (-727440 / 49729 : ℝ) * γ ^ 6

/-- Exact vanishing of the three critical monomial coefficients $c_{13}, c_{33}, c_{44} \equiv 0 \pmod{P3_star}$. -/
theorem m3_vanishing_c13_c33_c44 {γ : ℝ} (hP : P3_star γ = 0) :
    let gI := m3InvPoly γ
    let wV := wParam 1 (1 / 14 : ℝ) γ
    let thV := thetaParam 1 (1 / 14 : ℝ) γ
    evalMFreeF 1 (1 / 14 : ℝ) (hpReducedVec γ gI thV 0 0 1 0) wV = 0 ∧
    evalMFreeF 1 (1 / 14 : ℝ) (hpReducedVec γ gI thV 0 0 0 1) wV = 0 ∧
    (evalMFreeF 1 (1 / 14 : ℝ) (hpReducedVec γ gI thV 1 0 1 0) wV -
     evalMFreeF 1 (1 / 14 : ℝ) (hpReducedVec γ gI thV 1 0 0 0) wV -
     evalMFreeF 1 (1 / 14 : ℝ) (hpReducedVec γ gI thV 0 0 1 0) wV) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · trans (((-386 / 1164404535 : ℝ) + (-608456 / 3894933169575 : ℝ) * γ + (391364 / 556419024225 : ℝ) * γ ^ 2 + (323902 / 556419024225 : ℝ) * γ ^ 3 + (1456 / 37094601615 : ℝ) * γ ^ 4 + (-1568 / 2472973441 : ℝ) * γ ^ 5) * P3_star γ)
    · unfold evalMFreeF evalLemma22F hpReducedVec thetaParam wParam m3InvPoly P3_star; ring
    · rw [hP, mul_zero]
  · trans (((0 : ℝ)) * P3_star γ)
    · unfold evalMFreeF evalLemma22F hpReducedVec thetaParam wParam m3InvPoly P3_star; ring
    · rw [hP, mul_zero]
  · trans (((0 : ℝ)) * P3_star γ)
    · unfold evalMFreeF evalLemma22F hpReducedVec thetaParam wParam m3InvPoly P3_star; ring
    · rw [hP, mul_zero]

/-- Exact 10-monomial quotient SOS identity for `m3`: holds identically for all
`y1, y2, y3, y4 : ℝ` whenever `P3_star γ = 0`. -/
theorem m3_10monomial_sos_identity {γ : ℝ} (hP : P3_star γ = 0) (y1 y2 y3 y4 : ℝ) :
    evalMFreeF 1 (1 / 14 : ℝ) (hpReducedVec γ (m3InvPoly γ) (thetaParam 1 (1 / 14 : ℝ) γ) y1 y2 y3 y4) (wParam 1 (1 / 14 : ℝ) γ) =
      m3_A11 γ * y1 ^ 2 + m3_A12 γ * y1 * y2 + m3_A22 γ * y2 ^ 2
      - m3_m1 γ * sosP1 (m3InvPoly γ) (thetaParam 1 (1 / 14 : ℝ) γ) y1 y2 y3 y4
      - m3_m2 γ * sosP2 (m3InvPoly γ) (thetaParam 1 (1 / 14 : ℝ) γ) y2 y3 y4
      - m3_m3 γ * sosP3 y2 y3 y4
      - m3_m4 γ * sosP4 y3 y4 := by
  suffices hres : sosResidual γ (m3InvPoly γ) (wParam 1 (1 / 14 : ℝ) γ) (thetaParam 1 (1 / 14 : ℝ) γ) 1 (1 / 14 : ℝ)
      (m3_A11 γ) (m3_A12 γ) (m3_A22 γ)
      (m3_m1 γ) (m3_m2 γ) (m3_m3 γ) (m3_m4 γ) y1 y2 y3 y4 = 0 by
    unfold sosResidual at hres; linarith
  apply sosResidual_eq_zero_of_ten_basis
  · have hq : sosResidual γ (m3InvPoly γ) (wParam 1 (1 / 14 : ℝ) γ) (thetaParam 1 (1 / 14 : ℝ) γ) 1 (1 / 14 : ℝ)
        (m3_A11 γ) (m3_A12 γ) (m3_A22 γ)
        (m3_m1 γ) (m3_m2 γ) (m3_m3 γ) (m3_m4 γ) 1 0 0 0 = ((0 : ℝ)) * P3_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m3InvPoly m3_A11 m3_A12 m3_A22
        m3_m1 m3_m2 m3_m3 m3_m4 P3_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m3InvPoly γ) (wParam 1 (1 / 14 : ℝ) γ) (thetaParam 1 (1 / 14 : ℝ) γ) 1 (1 / 14 : ℝ)
        (m3_A11 γ) (m3_A12 γ) (m3_A22 γ)
        (m3_m1 γ) (m3_m2 γ) (m3_m3 γ) (m3_m4 γ) 0 1 0 0 = ((0 : ℝ)) * P3_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m3InvPoly m3_A11 m3_A12 m3_A22
        m3_m1 m3_m2 m3_m3 m3_m4 P3_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m3InvPoly γ) (wParam 1 (1 / 14 : ℝ) γ) (thetaParam 1 (1 / 14 : ℝ) γ) 1 (1 / 14 : ℝ)
        (m3_A11 γ) (m3_A12 γ) (m3_A22 γ)
        (m3_m1 γ) (m3_m2 γ) (m3_m3 γ) (m3_m4 γ) 0 0 1 0 = ((-386 / 1164404535 : ℝ) + (-608456 / 3894933169575 : ℝ) * γ + (391364 / 556419024225 : ℝ) * γ ^ 2 + (323902 / 556419024225 : ℝ) * γ ^ 3 + (1456 / 37094601615 : ℝ) * γ ^ 4 + (-1568 / 2472973441 : ℝ) * γ ^ 5) * P3_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m3InvPoly m3_A11 m3_A12 m3_A22
        m3_m1 m3_m2 m3_m3 m3_m4 P3_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m3InvPoly γ) (wParam 1 (1 / 14 : ℝ) γ) (thetaParam 1 (1 / 14 : ℝ) γ) 1 (1 / 14 : ℝ)
        (m3_A11 γ) (m3_A12 γ) (m3_A22 γ)
        (m3_m1 γ) (m3_m2 γ) (m3_m3 γ) (m3_m4 γ) 0 0 0 1 = ((0 : ℝ)) * P3_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m3InvPoly m3_A11 m3_A12 m3_A22
        m3_m1 m3_m2 m3_m3 m3_m4 P3_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m3InvPoly γ) (wParam 1 (1 / 14 : ℝ) γ) (thetaParam 1 (1 / 14 : ℝ) γ) 1 (1 / 14 : ℝ)
        (m3_A11 γ) (m3_A12 γ) (m3_A22 γ)
        (m3_m1 γ) (m3_m2 γ) (m3_m3 γ) (m3_m4 γ) 1 1 0 0 = ((0 : ℝ)) * P3_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m3InvPoly m3_A11 m3_A12 m3_A22
        m3_m1 m3_m2 m3_m3 m3_m4 P3_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m3InvPoly γ) (wParam 1 (1 / 14 : ℝ) γ) (thetaParam 1 (1 / 14 : ℝ) γ) 1 (1 / 14 : ℝ)
        (m3_A11 γ) (m3_A12 γ) (m3_A22 γ)
        (m3_m1 γ) (m3_m2 γ) (m3_m3 γ) (m3_m4 γ) 1 0 1 0 = ((-386 / 1164404535 : ℝ) + (-608456 / 3894933169575 : ℝ) * γ + (391364 / 556419024225 : ℝ) * γ ^ 2 + (323902 / 556419024225 : ℝ) * γ ^ 3 + (1456 / 37094601615 : ℝ) * γ ^ 4 + (-1568 / 2472973441 : ℝ) * γ ^ 5) * P3_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m3InvPoly m3_A11 m3_A12 m3_A22
        m3_m1 m3_m2 m3_m3 m3_m4 P3_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m3InvPoly γ) (wParam 1 (1 / 14 : ℝ) γ) (thetaParam 1 (1 / 14 : ℝ) γ) 1 (1 / 14 : ℝ)
        (m3_A11 γ) (m3_A12 γ) (m3_A22 γ)
        (m3_m1 γ) (m3_m2 γ) (m3_m3 γ) (m3_m4 γ) 1 0 0 1 = ((0 : ℝ)) * P3_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m3InvPoly m3_A11 m3_A12 m3_A22
        m3_m1 m3_m2 m3_m3 m3_m4 P3_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m3InvPoly γ) (wParam 1 (1 / 14 : ℝ) γ) (thetaParam 1 (1 / 14 : ℝ) γ) 1 (1 / 14 : ℝ)
        (m3_A11 γ) (m3_A12 γ) (m3_A22 γ)
        (m3_m1 γ) (m3_m2 γ) (m3_m3 γ) (m3_m4 γ) 0 1 1 0 = ((-3677 / 10867775660 : ℝ) + (-952768 / 3894933169575 : ℝ) * γ + (4165291 / 7789866339150 : ℝ) * γ ^ 2 + (76577 / 111283804845 : ℝ) * γ ^ 3 + (180892 / 556419024225 : ℝ) * γ ^ 4 + (-5516 / 12364867205 : ℝ) * γ ^ 5 + (-784 / 2472973441 : ℝ) * γ ^ 6) * P3_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m3InvPoly m3_A11 m3_A12 m3_A22
        m3_m1 m3_m2 m3_m3 m3_m4 P3_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m3InvPoly γ) (wParam 1 (1 / 14 : ℝ) γ) (thetaParam 1 (1 / 14 : ℝ) γ) 1 (1 / 14 : ℝ)
        (m3_A11 γ) (m3_A12 γ) (m3_A22 γ)
        (m3_m1 γ) (m3_m2 γ) (m3_m3 γ) (m3_m4 γ) 0 1 0 1 = ((0 : ℝ)) * P3_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m3InvPoly m3_A11 m3_A12 m3_A22
        m3_m1 m3_m2 m3_m3 m3_m4 P3_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m3InvPoly γ) (wParam 1 (1 / 14 : ℝ) γ) (thetaParam 1 (1 / 14 : ℝ) γ) 1 (1 / 14 : ℝ)
        (m3_A11 γ) (m3_A12 γ) (m3_A22 γ)
        (m3_m1 γ) (m3_m2 γ) (m3_m3 γ) (m3_m4 γ) 0 0 1 1 = ((-183 / 776269690 : ℝ) + (-19790149 / 109058128748100 : ℝ) * γ + (375803 / 865540704350 : ℝ) * γ ^ 2 + (482941 / 7789866339150 : ℝ) * γ ^ 3 + (30314 / 556419024225 : ℝ) * γ ^ 4 + (-171278 / 556419024225 : ℝ) * γ ^ 5 + (56 / 166343505 : ℝ) * γ ^ 6) * P3_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m3InvPoly m3_A11 m3_A12 m3_A22
        m3_m1 m3_m2 m3_m3 m3_m4 P3_star; ring
    rw [hq, hP, mul_zero]

/-- Strict sign inequalities for `m3` certified over `[7179/10000, 359/500]` at `gamma3Star`:
$w > 1$, $\theta > 0$, $(w - 1)(1 + K\alpha) < \gamma^2$, $m_1, m_2, m_3, m_4 > 0$, $A_{11} < 0$, $A_{12}^2 - 4 A_{11} A_{22} < 0$. -/
theorem m3_sos_signs :
    1 < wParam 1 (1 / 14 : ℝ) gamma3Star ∧
    0 < thetaParam 1 (1 / 14 : ℝ) gamma3Star ∧
    (wParam 1 (1 / 14 : ℝ) gamma3Star - 1) * (1 + 1 * (1 / 14 : ℝ)) < gamma3Star ^ 2 ∧
    0 < m3_m1 gamma3Star ∧
    0 < m3_m2 gamma3Star ∧
    0 < m3_m3 gamma3Star ∧
    0 < m3_m4 gamma3Star ∧
    m3_A11 gamma3Star < 0 ∧
    m3_A12 gamma3Star ^ 2 - 4 * m3_A11 gamma3Star * m3_A22 gamma3Star < 0 := by
  obtain ⟨hax, hxb⟩ := gamma3Star_in_coarse_bracket
  have hP : P3_star gamma3Star = 0 := gamma3Star_root
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · suffices h : 0 < wParam 1 (1 / 14 : ℝ) gamma3Star - 1 by linarith
    unfold wParam
    have _hax : (7179 / 10000 : ℝ) ≤ gamma3Star := by linarith
    have _hxb : gamma3Star ≤ (359 / 500 : ℝ) := by linarith
    have _hu : 0 ≤ gamma3Star - (7179 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (359 / 500 : ℝ) - gamma3Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
      (5394058265611 / 27875000000000 : ℝ) (675687921 / 3484375000 : ℝ) ((809680929943 / 1393750000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) * ((359 / 500 : ℝ) - gamma3Star) ^ 2 + (40512659253 / 69687500000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 2 * ((359 / 500 : ℝ) - gamma3Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold thetaParam wParam
    have _hax : (7179 / 10000 : ℝ) ≤ gamma3Star := by linarith
    have _hxb : gamma3Star ≤ (359 / 500 : ℝ) := by linarith
    have _hu : 0 ≤ gamma3Star - (7179 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (359 / 500 : ℝ) - gamma3Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
      (80075361203667 / 39025000000000 : ℝ) (5003752381 / 2439062500 : ℝ) ((3002634545299 / 487812500000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) * ((359 / 500 : ℝ) - gamma3Star) ^ 2 + (600488601291 / 97562500000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 2 * ((359 / 500 : ℝ) - gamma3Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · suffices h : 0 < gamma3Star ^ 2 - (wParam 1 (1 / 14 : ℝ) gamma3Star - 1) * (1 + 1 * (1 / 14 : ℝ)) by linarith
    unfold wParam
    have _hax : (7179 / 10000 : ℝ) ≤ gamma3Star := by linarith
    have _hxb : gamma3Star ≤ (359 / 500 : ℝ) := by linarith
    have _hu : 0 ≤ gamma3Star - (7179 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (359 / 500 : ℝ) - gamma3Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
      (24043266203667 / 78050000000000 : ℝ) (1501258631 / 4878125000 : ℝ) ((901333420299 / 975625000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) * ((359 / 500 : ℝ) - gamma3Star) ^ 2 + (180208863791 / 195125000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 2 * ((359 / 500 : ℝ) - gamma3Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold m3_m1
    have _hax : (7179 / 10000 : ℝ) ≤ gamma3Star := by linarith
    have _hxb : gamma3Star ≤ (359 / 500 : ℝ) := by linarith
    have _hu : 0 ≤ gamma3Star - (7179 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (359 / 500 : ℝ) - gamma3Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
      (863639459023714893 / 780500000000000000 : ℝ) (5398313797533 / 4878125000000 : ℝ) ((10795776892474407 / 2439062500000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) * ((359 / 500 : ℝ) - gamma3Star) ^ 3 + (6477636302151439 / 975625000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 2 * ((359 / 500 : ℝ) - gamma3Star) ^ 2 + (53981720355599 / 12195312500000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 3 * ((359 / 500 : ℝ) - gamma3Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold m3_m2
    have _hax : (7179 / 10000 : ℝ) ≤ gamma3Star := by linarith
    have _hxb : gamma3Star ≤ (359 / 500 : ℝ) := by linarith
    have _hu : 0 ≤ gamma3Star - (7179 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (359 / 500 : ℝ) - gamma3Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
      (1126533958094127 / 1115000000000000000 : ℝ) (22802370009 / 48781250000000 : ℝ) ((21333362545759 / 6097656250000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) * ((359 / 500 : ℝ) - gamma3Star) ^ 3 + (43255717866247 / 9756250000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 2 * ((359 / 500 : ℝ) - gamma3Star) ^ 2 + (21017842793 / 8710937500000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 3 * ((359 / 500 : ℝ) - gamma3Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold m3_m3
    have _hax : (7179 / 10000 : ℝ) ≤ gamma3Star := by linarith
    have _hxb : gamma3Star ≤ (359 / 500 : ℝ) := by linarith
    have _hu : 0 ≤ gamma3Star - (7179 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (359 / 500 : ℝ) - gamma3Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 7 (by norm_num) _hax _hxb
      (813038210083835838248843896767 / 4351287500000000000000000000000 : ℝ) (1112903432918959165901 / 5949025878906250000000 : ℝ) ((249035419417131629007860034371 / 190368828125000000000000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) * ((359 / 500 : ℝ) - gamma3Star) ^ 6 + (298893472627389072715718570409 / 76147531250000000000000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 2 * ((359 / 500 : ℝ) - gamma3Star) ^ 5 + (1245601875779337538534627147 / 190368828125000000000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 3 * ((359 / 500 : ℝ) - gamma3Star) ^ 4 + (249162863316876447891531823 / 38073765625000000000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 4 * ((359 / 500 : ℝ) - gamma3Star) ^ 3 + (4672600468871237789240503 / 1189805175781250000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 5 * ((359 / 500 : ℝ) - gamma3Star) ^ 2 + (623119650563127919898643 / 475922070312500000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 6 * ((359 / 500 : ℝ) - gamma3Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold m3_m4
    have _hax : (7179 / 10000 : ℝ) ≤ gamma3Star := by linarith
    have _hxb : gamma3Star ≤ (359 / 500 : ℝ) := by linarith
    have _hu : 0 ≤ gamma3Star - (7179 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (359 / 500 : ℝ) - gamma3Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 6 (by norm_num) _hax _hxb
      (139103758850807551922752347 / 621612500000000000000000000 : ℝ) (106693305786896892663 / 475922070312500000000 : ℝ) ((511359942356427368336277107 / 380737656250000000000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) * ((359 / 500 : ℝ) - gamma3Star) ^ 5 + (51151355644716393814389269 / 15229506250000000000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 2 * ((359 / 500 : ℝ) - gamma3Star) ^ 4 + (1912059626463994084073 / 426835937500000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 3 * ((359 / 500 : ℝ) - gamma3Star) ^ 3 + (127955185283266476984929 / 38073765625000000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 4 * ((359 / 500 : ℝ) - gamma3Star) ^ 2 + (3199839448211885397267 / 2379610351562500000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 5 * ((359 / 500 : ℝ) - gamma3Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · suffices h : 0 < -m3_A11 gamma3Star by linarith
    unfold m3_A11
    have _hax : (7179 / 10000 : ℝ) ≤ gamma3Star := by linarith
    have _hxb : gamma3Star ≤ (359 / 500 : ℝ) := by linarith
    have _hu : 0 ≤ gamma3Star - (7179 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (359 / 500 : ℝ) - gamma3Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
      (574861018081125393 / 780500000000000000 : ℝ) (1796347104779 / 2439062500000 : ℝ) ((114970708274922537 / 39025000000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) * ((359 / 500 : ℝ) - gamma3Star) ^ 3 + (8622690875717453 / 1951250000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 2 * ((359 / 500 : ℝ) - gamma3Star) ^ 2 + (287419284549867 / 97562500000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 3 * ((359 / 500 : ℝ) - gamma3Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · have hred : 4 * m3_A11 gamma3Star * m3_A22 gamma3Star - m3_A12 gamma3Star ^ 2 =
        ((-1824567 / 153664 : ℝ) + (-4759952107 / 342670720 : ℝ) * gamma3Star + (10014102161723 / 1146233558400 : ℝ) * gamma3Star ^ 2 + (1002409134341 / 16374765120 : ℝ) * gamma3Star ^ 3 + (427328201053 / 16374765120 : ℝ) * gamma3Star ^ 4 + (-30279410009 / 1169626080 : ℝ) * gamma3Star ^ 5 + (-54556068793 / 974688400 : ℝ) * gamma3Star ^ 6 + (98851741 / 10443090 : ℝ) * gamma3Star ^ 7) + ((-608189 / 1146233558400 : ℝ) + (-59 / 2046845640 : ℝ) * gamma3Star + (-1 / 19493768 : ℝ) * gamma3Star ^ 2) * P3_star gamma3Star := by
      unfold m3_A11 m3_A12 m3_A22 P3_star; ring
    have hpos : 0 < (-1824567 / 153664 : ℝ) + (-4759952107 / 342670720 : ℝ) * gamma3Star + (10014102161723 / 1146233558400 : ℝ) * gamma3Star ^ 2 + (1002409134341 / 16374765120 : ℝ) * gamma3Star ^ 3 + (427328201053 / 16374765120 : ℝ) * gamma3Star ^ 4 + (-30279410009 / 1169626080 : ℝ) * gamma3Star ^ 5 + (-54556068793 / 974688400 : ℝ) * gamma3Star ^ 6 + (98851741 / 10443090 : ℝ) * gamma3Star ^ 7 := by
      have _hax : (7179 / 10000 : ℝ) ≤ gamma3Star := by linarith
      have _hxb : gamma3Star ≤ (359 / 500 : ℝ) := by linarith
      have _hu : 0 ≤ gamma3Star - (7179 / 10000 : ℝ) := sub_nonneg.mpr _hax
      have _hv : 0 ≤ (359 / 500 : ℝ) - gamma3Star := sub_nonneg.mpr _hxb
      apply pos_of_bernstein_sum 7 (by norm_num) _hax _hxb
        (6800318926498640105369133709479679089 / 11939932900000000000000000000000000000 : ℝ) (10704915003023938444532288023 / 18656145156250000000000000000 : ℝ) ((4765306628236893809061365966659858641 / 1193993290000000000000000000000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) * ((359 / 500 : ℝ) - gamma3Star) ^ 6 + (1073337698401221801665450734440146587 / 89549496750000000000000000000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 2 * ((359 / 500 : ℝ) - gamma3Star) ^ 5 + (11938681689443540973363110631987881 / 596996645000000000000000000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 3 * ((359 / 500 : ℝ) - gamma3Star) ^ 4 + (128050589557382205545985052855727 / 6396392625000000000000000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 4 * ((359 / 500 : ℝ) - gamma3Star) ^ 3 + (269192124770028513703334786951489 / 22387374187500000000000000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 5 * ((359 / 500 : ℝ) - gamma3Star) ^ 2 + (2245649984222591630822832470549 / 559684354687500000000000000000 : ℝ) * (gamma3Star - (7179 / 10000 : ℝ)) ^ 6 * ((359 / 500 : ℝ) - gamma3Star))
        (by norm_num) (by norm_num) (by positivity)
      ring
    rw [hP, mul_zero, add_zero] at hred; linarith

/-- Feasible cone non-positivity for `m3` at `gamma3Star`. -/
theorem m3_sos_nonpos (y1 y2 y3 y4 : ℝ)
    (hi4 : 0 ≤ (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4).x21 -
               (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4).x12 -
               (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4).x13)
    (hx21 : 0 ≤ (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4).x21)
    (hx22 : 0 ≤ (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4).x22)
    (hx32 : 0 ≤ (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4).x32)
    (hx33 : 0 ≤ (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4).x33) :
    evalMFreeF 1 (1 / 14 : ℝ) (hpReducedVec gamma3Star (m3InvPoly gamma3Star) (thetaParam 1 (1 / 14 : ℝ) gamma3Star) y1 y2 y3 y4) (wParam 1 (1 / 14 : ℝ) gamma3Star) ≤ 0 := by
  obtain ⟨_, hth, _, hm1, hm2, hm3, hm4, hA11, hdisc⟩ := m3_sos_signs
  obtain ⟨_, hinv, _⟩ := m3_inv_eq gamma3Star_root
  have hγpos : 0 < gamma3Star := by linarith [gamma3Star_in_coarse_bracket.1]
  exact sos_nonpos_of_decomp hγpos hth hinv hm1 hm2 hm3 hm4 hA11 hdisc hi4 hx21 hx22 hx32 hx33
    (m3_10monomial_sos_identity gamma3Star_root y1 y2 y3 y4)

/-- Primitive degree-8 polynomial $P_4^*(x)$ for 4-free oriented graphs ($\alpha = 1/25$). -/
def P4_star (x : ℝ) : ℝ := (-169364196 : ℝ) + (-182104902 : ℝ) * x + (216077471 : ℝ) * x ^ 2 + (929837575 : ℝ) * x ^ 3 + (304289900 : ℝ) * x ^ 4 + (-831316250 : ℝ) * x ^ 5 + (-984860000 : ℝ) * x ^ 6 + (217125000 : ℝ) * x ^ 7 + (506250000 : ℝ) * x ^ 8

private theorem P4_star_deriv_pos {x : ℝ} (hlo : (715 / 1000 : ℝ) ≤ x) (hhi : x ≤ (720 / 1000 : ℝ)) :
    0 < (-182104902 : ℝ) + (432154942 : ℝ) * x + (2789512725 : ℝ) * x ^ 2 + (1217159600 : ℝ) * x ^ 3 + (-4156581250 : ℝ) * x ^ 4 + (-5909160000 : ℝ) * x ^ 5 + (1519875000 : ℝ) * x ^ 6 + (4050000000 : ℝ) * x ^ 7 := by
  have _hax : (143 / 200 : ℝ) ≤ x := by linarith
  have _hxb : x ≤ (18 / 25 : ℝ) := by linarith
  have _hu : 0 ≤ x - (143 / 200 : ℝ) := sub_nonneg.mpr _hax
  have _hv : 0 ≤ (18 / 25 : ℝ) - x := sub_nonneg.mpr _hxb
  apply pos_of_bernstein_sum 7 (by norm_num) _hax _hxb
    (203406471900007117 / 512000000 : ℝ) (6046949847546 / 15625 : ℝ) ((1418675655407199727 / 512000000 : ℝ) * (x - (143 / 200 : ℝ)) * ((18 / 25 : ℝ) - x) ^ 6 + (265026698316874191 / 32000000 : ℝ) * (x - (143 / 200 : ℝ)) ^ 2 * ((18 / 25 : ℝ) - x) ^ 5 + (88015350206526267 / 6400000 : ℝ) * (x - (143 / 200 : ℝ)) ^ 3 * ((18 / 25 : ℝ) - x) ^ 4 + (2740205835645289 / 200000 : ℝ) * (x - (143 / 200 : ℝ)) ^ 4 * ((18 / 25 : ℝ) - x) ^ 3 + (8189620172237853 / 1000000 : ℝ) * (x - (143 / 200 : ℝ)) ^ 5 * ((18 / 25 : ℝ) - x) ^ 2 + (169967659728703 / 62500 : ℝ) * (x - (143 / 200 : ℝ)) ^ 6 * ((18 / 25 : ℝ) - x))
    (by norm_num) (by norm_num) (by positivity)
  ring

/-- $P_4^*$ has a unique root $\gamma_4^*$ in $[715/1000, 720/1000]$. -/
theorem P4_star_existsUnique_root : ∃! γ : ℝ, γ ∈ Set.Icc (715 / 1000 : ℝ) (720 / 1000) ∧ P4_star γ = 0 := by
  apply existsUnique_root_of_strictMono (f' := fun x => (-182104902 : ℝ) + (432154942 : ℝ) * x + (2789512725 : ℝ) * x ^ 2 + (1217159600 : ℝ) * x ^ 3 + (-4156581250 : ℝ) * x ^ 4 + (-5909160000 : ℝ) * x ^ 5 + (1519875000 : ℝ) * x ^ 6 + (4050000000 : ℝ) * x ^ 7)
    (by norm_num) (by unfold P4_star; fun_prop)
  · intro x
    have h := (((((((((hasDerivAt_const x (-169364196 : ℝ)).add ((hasDerivAt_id x).const_mul (-182104902 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (216077471 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (929837575 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (304289900 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-831316250 : ℝ))).add ((hasDerivAt_pow 6 x).const_mul (-984860000 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul (217125000 : ℝ))).add ((hasDerivAt_pow 8 x).const_mul (506250000 : ℝ)))
    convert h using 1
    · ext t; unfold P4_star; simp only [Pi.add_apply, id_eq]
    · ring
  · intro x h1 h2; exact P4_star_deriv_pos h1 h2
  · unfold P4_star; norm_num
  · unfold P4_star; norm_num

/-- Unique root $\gamma_4^* \in [715/1000, 720/1000]$ of $P_4^*(x) = 0$. -/
noncomputable def gamma4Star : ℝ := Classical.choose P4_star_existsUnique_root

theorem gamma4Star_spec : gamma4Star ∈ Set.Icc (715 / 1000 : ℝ) (720 / 1000) ∧ P4_star gamma4Star = 0 :=
  (Classical.choose_spec P4_star_existsUnique_root).1

theorem gamma4Star_root : P4_star gamma4Star = 0 := gamma4Star_spec.2

private theorem P4_star_strictMono : StrictMonoOn P4_star (Set.Icc (715 / 1000 : ℝ) (720 / 1000)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by unfold P4_star; fun_prop)
  · intro x _
    have hd : HasDerivAt P4_star ((-182104902 : ℝ) + (432154942 : ℝ) * x + (2789512725 : ℝ) * x ^ 2 + (1217159600 : ℝ) * x ^ 3 + (-4156581250 : ℝ) * x ^ 4 + (-5909160000 : ℝ) * x ^ 5 + (1519875000 : ℝ) * x ^ 6 + (4050000000 : ℝ) * x ^ 7) x := by
      have h := (((((((((hasDerivAt_const x (-169364196 : ℝ)).add ((hasDerivAt_id x).const_mul (-182104902 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (216077471 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (929837575 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (304289900 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-831316250 : ℝ))).add ((hasDerivAt_pow 6 x).const_mul (-984860000 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul (217125000 : ℝ))).add ((hasDerivAt_pow 8 x).const_mul (506250000 : ℝ)))
      convert h using 1
      · ext t; unfold P4_star; simp only [Pi.add_apply, id_eq]
      · ring
    exact hd.hasDerivWithinAt
  · intro x hx; rw [interior_Icc] at hx; exact P4_star_deriv_pos hx.1.le hx.2.le

theorem gamma4Star_in_coarse_bracket : (8979 / 12500 : ℝ) ≤ gamma4Star ∧ gamma4Star ≤ (71833 / 100000 : ℝ) := by
  have hlo : P4_star (8979 / 12500 : ℝ) < 0 := by unfold P4_star; norm_num
  have hhi : 0 < P4_star (71833 / 100000 : ℝ) := by unfold P4_star; norm_num
  constructor
  · by_contra hlt; push Not at hlt
    linarith [P4_star_strictMono gamma4Star_spec.1 ⟨by norm_num, by norm_num⟩ hlt, gamma4Star_root]
  · by_contra hgt; push Not at hgt
    linarith [P4_star_strictMono ⟨by norm_num, by norm_num⟩ gamma4Star_spec.1 hgt, gamma4Star_root]

/-- Exact 12-digit root bracket for $\gamma_4^* = 0.718322495443\dots$. -/
theorem gamma4Star_bounds_12 :
    (718322495443 / 1000000000000 : ℝ) < gamma4Star ∧ gamma4Star < (718322495444 / 1000000000000 : ℝ) := by
  have hlo : P4_star (718322495443 / 1000000000000 : ℝ) < 0 := by unfold P4_star; norm_num
  have hhi : 0 < P4_star (718322495444 / 1000000000000 : ℝ) := by unfold P4_star; norm_num
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq] at hlo; linarith [gamma4Star_root]
    · linarith [P4_star_strictMono gamma4Star_spec.1 ⟨by norm_num, by norm_num⟩ hlt, gamma4Star_root]
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt
    · rw [hEq] at hhi; linarith [gamma4Star_root]
    · linarith [P4_star_strictMono ⟨by norm_num, by norm_num⟩ gamma4Star_spec.1 hlt, gamma4Star_root]

/-- Exact inverse polynomial of `γ` modulo `P4_star(γ) = 0`. -/
def m4InvPoly (γ : ℝ) : ℝ := (-13993 / 13014 : ℝ) + (216077471 / 169364196 : ℝ) * γ + (929837575 / 169364196 : ℝ) * γ ^ 2 + (76072475 / 42341049 : ℝ) * γ ^ 3 + (-415658125 / 84682098 : ℝ) * γ ^ 4 + (-246215000 / 42341049 : ℝ) * γ ^ 5 + (6031250 / 4704561 : ℝ) * γ ^ 6 + (1562500 / 522729 : ℝ) * γ ^ 7
theorem m4_inv_eq {γ : ℝ} (hP : P4_star γ = 0) :
    γ ≠ 0 ∧ γ * m4InvPoly γ = 1 ∧ γ⁻¹ = m4InvPoly γ := by
  have hne : γ ≠ 0 := by intro h0; subst h0; unfold P4_star at hP; norm_num at hP
  have hmul : γ * m4InvPoly γ - 1 = (1 / 169364196 : ℝ) * P4_star γ := by
    unfold m4InvPoly P4_star; ring
  have h1 : γ * m4InvPoly γ = 1 := by linarith
  exact ⟨hne, h1, inv_eq_of_mul_eq_one_right h1⟩

def m4_A11 (γ : ℝ) : ℝ := (-27 / 25 : ℝ) * γ + (-205 / 241 : ℝ) * γ ^ 2 + (-16 / 241 : ℝ) * γ ^ 3 + (450 / 241 : ℝ) * γ ^ 4
def m4_A12 (γ : ℝ) : ℝ := (54 / 25 : ℝ) * γ ^ 2 + (205 / 241 : ℝ) * γ ^ 3 + (257 / 241 : ℝ) * γ ^ 4 + (-450 / 241 : ℝ) * γ ^ 5
def m4_A22 (γ : ℝ) : ℝ := (27 / 25 : ℝ) * γ + (3261 / 12050 : ℝ) * γ ^ 2 + (-6107 / 6025 : ℝ) * γ ^ 3 + (-2105 / 482 : ℝ) * γ ^ 4 + (-1 : ℝ) * γ ^ 5
def m4_m1 (γ : ℝ) : ℝ := (27 / 25 : ℝ) * γ + (205 / 241 : ℝ) * γ ^ 2 + (257 / 241 : ℝ) * γ ^ 3 + (-450 / 241 : ℝ) * γ ^ 4
def m4_m2 (γ : ℝ) : ℝ := (52 / 25 : ℝ) * γ + (-1382 / 6025 : ℝ) * γ ^ 2 + (-225 / 241 : ℝ) * γ ^ 3 + (-932 / 241 : ℝ) * γ ^ 4
def m4_m3 (γ : ℝ) : ℝ := (108 / 625 : ℝ) + (-54128 / 150625 : ℝ) * γ + (3261906 / 1452025 : ℝ) * γ ^ 2 + (-7910797 / 1452025 : ℝ) * γ ^ 3 + (57735 / 58081 : ℝ) * γ ^ 4 + (6626 / 58081 : ℝ) * γ ^ 5 + (2700 / 241 : ℝ) * γ ^ 6 + (-405000 / 58081 : ℝ) * γ ^ 7
def m4_m4 (γ : ℝ) : ℝ := (-108 / 625 : ℝ) + (-271222 / 150625 : ℝ) * γ + (-5263652 / 1452025 : ℝ) * γ ^ 2 + (11015147 / 1452025 : ℝ) * γ ^ 3 + (486819 / 58081 : ℝ) * γ ^ 4 + (152674 / 58081 : ℝ) * γ ^ 5 + (-838800 / 58081 : ℝ) * γ ^ 6

/-- Exact vanishing of the three critical monomial coefficients $c_{13}, c_{33}, c_{44} \equiv 0 \pmod{P4_star}$. -/
theorem m4_vanishing_c13_c33_c44 {γ : ℝ} (hP : P4_star γ = 0) :
    let gI := m4InvPoly γ
    let wV := wParam 2 (1 / 25 : ℝ) γ
    let thV := thetaParam 2 (1 / 25 : ℝ) γ
    evalMFreeF 2 (1 / 25 : ℝ) (hpReducedVec γ gI thV 0 0 1 0) wV = 0 ∧
    evalMFreeF 2 (1 / 25 : ℝ) (hpReducedVec γ gI thV 0 0 0 1) wV = 0 ∧
    (evalMFreeF 2 (1 / 25 : ℝ) (hpReducedVec γ gI thV 1 0 1 0) wV -
     evalMFreeF 2 (1 / 25 : ℝ) (hpReducedVec γ gI thV 1 0 0 0) wV -
     evalMFreeF 2 (1 / 25 : ℝ) (hpReducedVec γ gI thV 0 0 1 0) wV) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · trans (((-82 / 1889665335 : ℝ) + (-1258849 / 61480261674225 : ℝ) * γ + (227692 / 2459210466969 : ℝ) * γ ^ 2 + (184244 / 2459210466969 : ℝ) * γ ^ 3 + (1600 / 273245607441 : ℝ) * γ ^ 4 + (-2500 / 30360623049 : ℝ) * γ ^ 5) * P4_star γ)
    · unfold evalMFreeF evalLemma22F hpReducedVec thetaParam wParam m4InvPoly P4_star; ring
    · rw [hP, mul_zero]
  · trans (((0 : ℝ)) * P4_star γ)
    · unfold evalMFreeF evalLemma22F hpReducedVec thetaParam wParam m4InvPoly P4_star; ring
    · rw [hP, mul_zero]
  · trans (((0 : ℝ)) * P4_star γ)
    · unfold evalMFreeF evalLemma22F hpReducedVec thetaParam wParam m4InvPoly P4_star; ring
    · rw [hP, mul_zero]

/-- Exact 10-monomial quotient SOS identity for `m4`: holds identically for all
`y1, y2, y3, y4 : ℝ` whenever `P4_star γ = 0`. -/
theorem m4_10monomial_sos_identity {γ : ℝ} (hP : P4_star γ = 0) (y1 y2 y3 y4 : ℝ) :
    evalMFreeF 2 (1 / 25 : ℝ) (hpReducedVec γ (m4InvPoly γ) (thetaParam 2 (1 / 25 : ℝ) γ) y1 y2 y3 y4) (wParam 2 (1 / 25 : ℝ) γ) =
      m4_A11 γ * y1 ^ 2 + m4_A12 γ * y1 * y2 + m4_A22 γ * y2 ^ 2
      - m4_m1 γ * sosP1 (m4InvPoly γ) (thetaParam 2 (1 / 25 : ℝ) γ) y1 y2 y3 y4
      - m4_m2 γ * sosP2 (m4InvPoly γ) (thetaParam 2 (1 / 25 : ℝ) γ) y2 y3 y4
      - m4_m3 γ * sosP3 y2 y3 y4
      - m4_m4 γ * sosP4 y3 y4 := by
  suffices hres : sosResidual γ (m4InvPoly γ) (wParam 2 (1 / 25 : ℝ) γ) (thetaParam 2 (1 / 25 : ℝ) γ) 2 (1 / 25 : ℝ)
      (m4_A11 γ) (m4_A12 γ) (m4_A22 γ)
      (m4_m1 γ) (m4_m2 γ) (m4_m3 γ) (m4_m4 γ) y1 y2 y3 y4 = 0 by
    unfold sosResidual at hres; linarith
  apply sosResidual_eq_zero_of_ten_basis
  · have hq : sosResidual γ (m4InvPoly γ) (wParam 2 (1 / 25 : ℝ) γ) (thetaParam 2 (1 / 25 : ℝ) γ) 2 (1 / 25 : ℝ)
        (m4_A11 γ) (m4_A12 γ) (m4_A22 γ)
        (m4_m1 γ) (m4_m2 γ) (m4_m3 γ) (m4_m4 γ) 1 0 0 0 = ((0 : ℝ)) * P4_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m4InvPoly m4_A11 m4_A12 m4_A22
        m4_m1 m4_m2 m4_m3 m4_m4 P4_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m4InvPoly γ) (wParam 2 (1 / 25 : ℝ) γ) (thetaParam 2 (1 / 25 : ℝ) γ) 2 (1 / 25 : ℝ)
        (m4_A11 γ) (m4_A12 γ) (m4_A22 γ)
        (m4_m1 γ) (m4_m2 γ) (m4_m3 γ) (m4_m4 γ) 0 1 0 0 = ((0 : ℝ)) * P4_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m4InvPoly m4_A11 m4_A12 m4_A22
        m4_m1 m4_m2 m4_m3 m4_m4 P4_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m4InvPoly γ) (wParam 2 (1 / 25 : ℝ) γ) (thetaParam 2 (1 / 25 : ℝ) γ) 2 (1 / 25 : ℝ)
        (m4_A11 γ) (m4_A12 γ) (m4_A22 γ)
        (m4_m1 γ) (m4_m2 γ) (m4_m3 γ) (m4_m4 γ) 0 0 1 0 = ((-82 / 1889665335 : ℝ) + (-1258849 / 61480261674225 : ℝ) * γ + (227692 / 2459210466969 : ℝ) * γ ^ 2 + (184244 / 2459210466969 : ℝ) * γ ^ 3 + (1600 / 273245607441 : ℝ) * γ ^ 4 + (-2500 / 30360623049 : ℝ) * γ ^ 5) * P4_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m4InvPoly m4_A11 m4_A12 m4_A22
        m4_m1 m4_m2 m4_m3 m4_m4 P4_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m4InvPoly γ) (wParam 2 (1 / 25 : ℝ) γ) (thetaParam 2 (1 / 25 : ℝ) γ) 2 (1 / 25 : ℝ)
        (m4_A11 γ) (m4_A12 γ) (m4_A22 γ)
        (m4_m1 γ) (m4_m2 γ) (m4_m3 γ) (m4_m4 γ) 0 0 0 1 = ((0 : ℝ)) * P4_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m4InvPoly m4_A11 m4_A12 m4_A22
        m4_m1 m4_m2 m4_m3 m4_m4 P4_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m4InvPoly γ) (wParam 2 (1 / 25 : ℝ) γ) (thetaParam 2 (1 / 25 : ℝ) γ) 2 (1 / 25 : ℝ)
        (m4_A11 γ) (m4_A12 γ) (m4_A22 γ)
        (m4_m1 γ) (m4_m2 γ) (m4_m3 γ) (m4_m4 γ) 1 1 0 0 = ((0 : ℝ)) * P4_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m4InvPoly m4_A11 m4_A12 m4_A22
        m4_m1 m4_m2 m4_m3 m4_m4 P4_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m4InvPoly γ) (wParam 2 (1 / 25 : ℝ) γ) (thetaParam 2 (1 / 25 : ℝ) γ) 2 (1 / 25 : ℝ)
        (m4_A11 γ) (m4_A12 γ) (m4_A22 γ)
        (m4_m1 γ) (m4_m2 γ) (m4_m3 γ) (m4_m4 γ) 1 0 1 0 = ((-82 / 1889665335 : ℝ) + (-1258849 / 61480261674225 : ℝ) * γ + (227692 / 2459210466969 : ℝ) * γ ^ 2 + (184244 / 2459210466969 : ℝ) * γ ^ 3 + (1600 / 273245607441 : ℝ) * γ ^ 4 + (-2500 / 30360623049 : ℝ) * γ ^ 5) * P4_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m4InvPoly m4_A11 m4_A12 m4_A22
        m4_m1 m4_m2 m4_m3 m4_m4 P4_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m4InvPoly γ) (wParam 2 (1 / 25 : ℝ) γ) (thetaParam 2 (1 / 25 : ℝ) γ) 2 (1 / 25 : ℝ)
        (m4_A11 γ) (m4_A12 γ) (m4_A22 γ)
        (m4_m1 γ) (m4_m2 γ) (m4_m3 γ) (m4_m4 γ) 1 0 0 1 = ((0 : ℝ)) * P4_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m4InvPoly m4_A11 m4_A12 m4_A22
        m4_m1 m4_m2 m4_m3 m4_m4 P4_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m4InvPoly γ) (wParam 2 (1 / 25 : ℝ) γ) (thetaParam 2 (1 / 25 : ℝ) γ) 2 (1 / 25 : ℝ)
        (m4_A11 γ) (m4_A12 γ) (m4_A22 γ)
        (m4_m1 γ) (m4_m2 γ) (m4_m3 γ) (m4_m4 γ) 0 1 1 0 = ((-3497 / 78736055625 : ℝ) + (-3950443 / 122960523348450 : ℝ) * γ + (4326982 / 61480261674225 : ℝ) * γ ^ 2 + (438325 / 4918420933938 : ℝ) * γ ^ 3 + (434 / 10204192809 : ℝ) * γ ^ 4 + (-5225 / 91081869147 : ℝ) * γ ^ 5 + (-1250 / 30360623049 : ℝ) * γ ^ 6) * P4_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m4InvPoly m4_A11 m4_A12 m4_A22
        m4_m1 m4_m2 m4_m3 m4_m4 P4_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m4InvPoly γ) (wParam 2 (1 / 25 : ℝ) γ) (thetaParam 2 (1 / 25 : ℝ) γ) 2 (1 / 25 : ℝ)
        (m4_A11 γ) (m4_A12 γ) (m4_A22 γ)
        (m4_m1 γ) (m4_m2 γ) (m4_m3 γ) (m4_m4 γ) 0 1 0 1 = ((0 : ℝ)) * P4_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m4InvPoly m4_A11 m4_A12 m4_A22
        m4_m1 m4_m2 m4_m3 m4_m4 P4_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m4InvPoly γ) (wParam 2 (1 / 25 : ℝ) γ) (thetaParam 2 (1 / 25 : ℝ) γ) 2 (1 / 25 : ℝ)
        (m4_A11 γ) (m4_A12 γ) (m4_A22 γ)
        (m4_m1 γ) (m4_m2 γ) (m4_m3 γ) (m4_m4 γ) 0 0 1 1 = ((-193 / 6298884450 : ℝ) + (-37202687 / 1537006541855625 : ℝ) * γ + (2336897 / 40986841116150 : ℝ) * γ ^ 2 + (395107 / 61480261674225 : ℝ) * γ ^ 3 + (19702 / 2459210466969 : ℝ) * γ ^ 4 + (-97906 / 2459210466969 : ℝ) * γ ^ 5 + (50 / 1133799201 : ℝ) * γ ^ 6) * P4_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m4InvPoly m4_A11 m4_A12 m4_A22
        m4_m1 m4_m2 m4_m3 m4_m4 P4_star; ring
    rw [hq, hP, mul_zero]

/-- Strict sign inequalities for `m4` certified over `[8979/12500, 71833/100000]` at `gamma4Star`:
$w > 1$, $\theta > 0$, $(w - 1)(1 + K\alpha) < \gamma^2$, $m_1, m_2, m_3, m_4 > 0$, $A_{11} < 0$, $A_{12}^2 - 4 A_{11} A_{22} < 0$. -/
theorem m4_sos_signs :
    1 < wParam 2 (1 / 25 : ℝ) gamma4Star ∧
    0 < thetaParam 2 (1 / 25 : ℝ) gamma4Star ∧
    (wParam 2 (1 / 25 : ℝ) gamma4Star - 1) * (1 + 2 * (1 / 25 : ℝ)) < gamma4Star ^ 2 ∧
    0 < m4_m1 gamma4Star ∧
    0 < m4_m2 gamma4Star ∧
    0 < m4_m3 gamma4Star ∧
    0 < m4_m4 gamma4Star ∧
    m4_A11 gamma4Star < 0 ∧
    m4_A12 gamma4Star ^ 2 - 4 * m4_A11 gamma4Star * m4_A22 gamma4Star < 0 := by
  obtain ⟨hax, hxb⟩ := gamma4Star_in_coarse_bracket
  have hP : P4_star gamma4Star = 0 := gamma4Star_root
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · suffices h : 0 < wParam 2 (1 / 25 : ℝ) gamma4Star - 1 by linarith
    unfold wParam
    have _hax : (8979 / 12500 : ℝ) ≤ gamma4Star := by linarith
    have _hxb : gamma4Star ≤ (71833 / 100000 : ℝ) := by linarith
    have _hu : 0 ≤ gamma4Star - (8979 / 12500 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (71833 / 100000 : ℝ) - gamma4Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
      (70116384663 / 376562500000 : ℝ) (107722229816537 / 578400000000000 : ℝ) ((5048746300559 / 9037500000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) * ((71833 / 100000 : ℝ) - gamma4Star) ^ 2 + (13464301092081 / 24100000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 2 * ((71833 / 100000 : ℝ) - gamma4Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold thetaParam wParam
    have _hax : (8979 / 12500 : ℝ) ≤ gamma4Star := by linarith
    have _hxb : gamma4Star ≤ (71833 / 100000 : ℝ) := by linarith
    have _hu : 0 ≤ gamma4Star - (8979 / 12500 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (71833 / 100000 : ℝ) - gamma4Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
      (9726669059349 / 4707031250000 : ℝ) (4979960838149167 / 2410000000000000 : ℝ) ((233438593075469 / 37656250000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) * ((71833 / 100000 : ℝ) - gamma4Star) ^ 2 + (1867497029574063 / 301250000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 2 * ((71833 / 100000 : ℝ) - gamma4Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · suffices h : 0 < gamma4Star ^ 2 - (wParam 2 (1 / 25 : ℝ) gamma4Star - 1) * (1 + 2 * (1 / 25 : ℝ)) by linarith
    unfold wParam
    have _hax : (8979 / 12500 : ℝ) ≤ gamma4Star := by linarith
    have _hxb : gamma4Star ≤ (71833 / 100000 : ℝ) := by linarith
    have _hu : 0 ≤ gamma4Star - (8979 / 12500 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (71833 / 100000 : ℝ) - gamma4Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
      (2964359684349 / 9414062500000 : ℝ) (1517610238149167 / 4820000000000000 : ℝ) ((71142414950469 / 75312500000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) * ((71833 / 100000 : ℝ) - gamma4Star) ^ 2 + (569121579574063 / 602500000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 2 * ((71833 / 100000 : ℝ) - gamma4Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold m4_m1
    have _hax : (8979 / 12500 : ℝ) ≤ gamma4Star := by linarith
    have _hxb : gamma4Star ≤ (71833 / 100000 : ℝ) := by linarith
    have _hu : 0 ≤ gamma4Star - (8979 / 12500 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (71833 / 100000 : ℝ) - gamma4Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
      (130951272572669421 / 117675781250000000 : ℝ) (536382121533439947111 / 482000000000000000000 : ℝ) ((2095225936555927809 / 470703125000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) * ((71833 / 100000 : ℝ) - gamma4Star) ^ 3 + (12571389071199298151 / 1882812500000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 2 * ((71833 / 100000 : ℝ) - gamma4Star) ^ 2 + (134095173574052759111 / 30125000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 3 * ((71833 / 100000 : ℝ) - gamma4Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold m4_m2
    have _hax : (8979 / 12500 : ℝ) ≤ gamma4Star := by linarith
    have _hxb : gamma4Star ≤ (71833 / 100000 : ℝ) := by linarith
    have _hu : 0 ≤ gamma4Star - (8979 / 12500 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (71833 / 100000 : ℝ) - gamma4Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
      (20393411980569 / 183868408203125000 : ℝ) (341198415351984207 / 6025000000000000000000 : ℝ) ((4581954981598541 / 11767578125000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) * ((71833 / 100000 : ℝ) - gamma4Star) ^ 3 + (47318224144431373 / 94140625000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 2 * ((71833 / 100000 : ℝ) - gamma4Star) ^ 2 + (211481891724553039 / 753125000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 3 * ((71833 / 100000 : ℝ) - gamma4Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold m4_m3
    have _hax : (8979 / 12500 : ℝ) ≤ gamma4Star := by linarith
    have _hxb : gamma4Star ≤ (71833 / 100000 : ℝ) := by linarith
    have _hu : 0 ≤ gamma4Star - (8979 / 12500 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (71833 / 100000 : ℝ) - gamma4Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 7 (by norm_num) _hax _hxb
      (106315602952320588380192608071 / 553903579711914062500000000000 : ℝ) (222985654829448909419472678680193463 / 1161620000000000000000000000000000000 : ℝ) ((5953771704702318687146996081369 / 4431228637695312500000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) * ((71833 / 100000 : ℝ) - gamma4Star) ^ 6 + (142892871495876403685169100695339 / 35449829101562500000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 2 * ((71833 / 100000 : ℝ) - gamma4Star) ^ 5 + (381053925645283941664477665325601 / 56719726562500000000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 3 * ((71833 / 100000 : ℝ) - gamma4Star) ^ 4 + (3048481552558319222791177001182577 / 453757812500000000000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 4 * ((71833 / 100000 : ℝ) - gamma4Star) ^ 3 + (73164760818404327309783608752080587 / 18150312500000000000000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 5 * ((71833 / 100000 : ℝ) - gamma4Star) ^ 2 + (195109238386423172449232057802809433 / 145202500000000000000000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 6 * ((71833 / 100000 : ℝ) - gamma4Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold m4_m4
    have _hax : (8979 / 12500 : ℝ) ≤ gamma4Star := by linarith
    have _hxb : gamma4Star ≤ (71833 / 100000 : ℝ) := by linarith
    have _hu : 0 ≤ gamma4Star - (8979 / 12500 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (71833 / 100000 : ℝ) - gamma4Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 6 (by norm_num) _hax _hxb
      (249596348570677206718803651 / 1107807159423828125000000000 : ℝ) (32721028888116776597254430362707 / 145202500000000000000000000000000 : ℝ) ((11980987061881724129166423437 / 8862457275390625000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) * ((71833 / 100000 : ℝ) - gamma4Star) ^ 5 + (11981349389088095647111449203 / 3544982910156250000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 2 * ((71833 / 100000 : ℝ) - gamma4Star) ^ 4 + (255609849877577730252979680041 / 56719726562500000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 3 * ((71833 / 100000 : ℝ) - gamma4Star) ^ 3 + (3067410952614820129432949658623 / 907515625000000000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 4 * ((71833 / 100000 : ℝ) - gamma4Star) ^ 2 + (49080059293730760067841926186617 / 36300625000000000000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 5 * ((71833 / 100000 : ℝ) - gamma4Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · suffices h : 0 < -m4_A11 gamma4Star by linarith
    unfold m4_A11
    have _hax : (8979 / 12500 : ℝ) ≤ gamma4Star := by linarith
    have _hxb : gamma4Star ≤ (71833 / 100000 : ℝ) := by linarith
    have _hu : 0 ≤ gamma4Star - (8979 / 12500 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (71833 / 100000 : ℝ) - gamma4Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
      (87335761483894671 / 117675781250000000 : ℝ) (357725526886769113111 / 482000000000000000000 : ℝ) ((698685236441213217 / 235351562500000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) * ((71833 / 100000 : ℝ) - gamma4Star) ^ 3 + (16768425142467838177 / 3765625000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 2 * ((71833 / 100000 : ℝ) - gamma4Star) ^ 2 + (44715745622783759493 / 15062500000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 3 * ((71833 / 100000 : ℝ) - gamma4Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · have hred : 4 * m4_A11 gamma4Star * m4_A22 gamma4Star - m4_A12 gamma4Star ^ 2 =
        ((-4736178 / 390625 : ℝ) + (-2579990527 / 188281250 : ℝ) * gamma4Star + (21857873467469 / 2450292187500 : ℝ) * gamma4Star ^ 2 + (480791310053 / 7840935000 : ℝ) * gamma4Star ^ 3 + (4985808727663 / 196023375000 : ℝ) * gamma4Star ^ 4 + (-99099710501 / 3920467500 : ℝ) * gamma4Star ^ 5 + (-217741943039 / 3920467500 : ℝ) * gamma4Star ^ 6 + (240162791 / 26136450 : ℝ) * gamma4Star ^ 7) + ((-87707 / 1225146093750 : ℝ) + (-257 / 65341125000 : ℝ) * gamma4Star + (-1 / 145202500 : ℝ) * gamma4Star ^ 2) * P4_star gamma4Star := by
      unfold m4_A11 m4_A12 m4_A22 P4_star; ring
    have hpos : 0 < (-4736178 / 390625 : ℝ) + (-2579990527 / 188281250 : ℝ) * gamma4Star + (21857873467469 / 2450292187500 : ℝ) * gamma4Star ^ 2 + (480791310053 / 7840935000 : ℝ) * gamma4Star ^ 3 + (4985808727663 / 196023375000 : ℝ) * gamma4Star ^ 4 + (-99099710501 / 3920467500 : ℝ) * gamma4Star ^ 5 + (-217741943039 / 3920467500 : ℝ) * gamma4Star ^ 6 + (240162791 / 26136450 : ℝ) * gamma4Star ^ 7 := by
      have _hax : (8979 / 12500 : ℝ) ≤ gamma4Star := by linarith
      have _hxb : gamma4Star ≤ (71833 / 100000 : ℝ) := by linarith
      have _hu : 0 ≤ gamma4Star - (8979 / 12500 : ℝ) := sub_nonneg.mpr _hax
      have _hv : 0 ≤ (71833 / 100000 : ℝ) - gamma4Star := sub_nonneg.mpr _hxb
      apply pos_of_bernstein_sum 7 (by norm_num) _hax _hxb
        (239583501006360628611455123508032273 / 415427684783935546875000000000000000 : ℝ) (4525374050097587432070651251729540158820621 / 7840935000000000000000000000000000000000000 : ℝ) ((40254334875143100718014051556860444341 / 9970264434814453125000000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) * ((71833 / 100000 : ℝ) - gamma4Star) ^ 6 + (2898622192440994120893814582190087738513 / 239286346435546875000000000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 2 * ((71833 / 100000 : ℝ) - gamma4Star) ^ 5 + (7730486059906572067340543570046202824467 / 382858154296875000000000000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 3 * ((71833 / 100000 : ℝ) - gamma4Star) ^ 4 + (61850503489752921988521855840465479547559 / 3062865234375000000000000000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 4 * ((71833 / 100000 : ℝ) - gamma4Star) ^ 3 + (494856947761930061255682740926033468376743 / 40838203125000000000000000000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 5 * ((71833 / 100000 : ℝ) - gamma4Star) ^ 2 + (3959278938925862203372112027583324680238611 / 980116875000000000000000000000000000000000 : ℝ) * (gamma4Star - (8979 / 12500 : ℝ)) ^ 6 * ((71833 / 100000 : ℝ) - gamma4Star))
        (by norm_num) (by norm_num) (by positivity)
      ring
    rw [hP, mul_zero, add_zero] at hred; linarith

/-- Feasible cone non-positivity for `m4` at `gamma4Star`. -/
theorem m4_sos_nonpos (y1 y2 y3 y4 : ℝ)
    (hi4 : 0 ≤ (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4).x21 -
               (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4).x12 -
               (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4).x13)
    (hx21 : 0 ≤ (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4).x21)
    (hx22 : 0 ≤ (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4).x22)
    (hx32 : 0 ≤ (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4).x32)
    (hx33 : 0 ≤ (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4).x33) :
    evalMFreeF 2 (1 / 25 : ℝ) (hpReducedVec gamma4Star (m4InvPoly gamma4Star) (thetaParam 2 (1 / 25 : ℝ) gamma4Star) y1 y2 y3 y4) (wParam 2 (1 / 25 : ℝ) gamma4Star) ≤ 0 := by
  obtain ⟨_, hth, _, hm1, hm2, hm3, hm4, hA11, hdisc⟩ := m4_sos_signs
  obtain ⟨_, hinv, _⟩ := m4_inv_eq gamma4Star_root
  have hγpos : 0 < gamma4Star := by linarith [gamma4Star_in_coarse_bracket.1]
  exact sos_nonpos_of_decomp hγpos hth hinv hm1 hm2 hm3 hm4 hA11 hdisc hi4 hx21 hx22 hx32 hx33
    (m4_10monomial_sos_identity gamma4Star_root y1 y2 y3 y4)

/-- Primitive degree-8 polynomial $P_5^*(x)$ for 5-free oriented graphs ($\alpha = 2/75$). -/
def P5_star (x : ℝ) : ℝ := (-13743810756 : ℝ) + (-14781214422 : ℝ) * x + (17511669431 : ℝ) * x ^ 2 + (75410797375 : ℝ) * x ^ 3 + (24720972650 : ℝ) * x ^ 4 + (-67344533750 : ℝ) * x ^ 5 + (-79832960000 : ℝ) * x ^ 6 + (17546625000 : ℝ) * x ^ 7 + (41006250000 : ℝ) * x ^ 8

private theorem P5_star_deriv_pos {x : ℝ} (hlo : (715 / 1000 : ℝ) ≤ x) (hhi : x ≤ (720 / 1000 : ℝ)) :
    0 < (-14781214422 : ℝ) + (35023338862 : ℝ) * x + (226232392125 : ℝ) * x ^ 2 + (98883890600 : ℝ) * x ^ 3 + (-336722668750 : ℝ) * x ^ 4 + (-478997760000 : ℝ) * x ^ 5 + (122826375000 : ℝ) * x ^ 6 + (328050000000 : ℝ) * x ^ 7 := by
  have _hax : (143 / 200 : ℝ) ≤ x := by linarith
  have _hxb : x ≤ (18 / 25 : ℝ) := by linarith
  have _hu : 0 ≤ x - (143 / 200 : ℝ) := sub_nonneg.mpr _hax
  have _hv : 0 ≤ (18 / 25 : ℝ) - x := sub_nonneg.mpr _hxb
  apply pos_of_bernstein_sum 7 (by norm_num) _hax _hxb
    (3307426846270382381 / 102400000 : ℝ) (98334555839586 / 3125 : ℝ) ((115341280087294863139 / 512000000 : ℝ) * (x - (143 / 200 : ℝ)) * ((18 / 25 : ℝ) - x) ^ 6 + (4309506026373302493 / 6400000 : ℝ) * (x - (143 / 200 : ℝ)) ^ 2 * ((18 / 25 : ℝ) - x) ^ 5 + (7156036810348766877 / 6400000 : ℝ) * (x - (143 / 200 : ℝ)) ^ 3 * ((18 / 25 : ℝ) - x) ^ 4 + (111397043525433749 / 100000 : ℝ) * (x - (143 / 200 : ℝ)) ^ 4 * ((18 / 25 : ℝ) - x) ^ 3 + (133174358686162161 / 200000 : ℝ) * (x - (143 / 200 : ℝ)) ^ 5 * ((18 / 25 : ℝ) - x) ^ 2 + (13819731151012231 / 62500 : ℝ) * (x - (143 / 200 : ℝ)) ^ 6 * ((18 / 25 : ℝ) - x))
    (by norm_num) (by norm_num) (by positivity)
  ring

/-- $P_5^*$ has a unique root $\gamma_5^*$ in $[715/1000, 720/1000]$. -/
theorem P5_star_existsUnique_root : ∃! γ : ℝ, γ ∈ Set.Icc (715 / 1000 : ℝ) (720 / 1000) ∧ P5_star γ = 0 := by
  apply existsUnique_root_of_strictMono (f' := fun x => (-14781214422 : ℝ) + (35023338862 : ℝ) * x + (226232392125 : ℝ) * x ^ 2 + (98883890600 : ℝ) * x ^ 3 + (-336722668750 : ℝ) * x ^ 4 + (-478997760000 : ℝ) * x ^ 5 + (122826375000 : ℝ) * x ^ 6 + (328050000000 : ℝ) * x ^ 7)
    (by norm_num) (by unfold P5_star; fun_prop)
  · intro x
    have h := (((((((((hasDerivAt_const x (-13743810756 : ℝ)).add ((hasDerivAt_id x).const_mul (-14781214422 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (17511669431 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (75410797375 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (24720972650 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-67344533750 : ℝ))).add ((hasDerivAt_pow 6 x).const_mul (-79832960000 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul (17546625000 : ℝ))).add ((hasDerivAt_pow 8 x).const_mul (41006250000 : ℝ)))
    convert h using 1
    · ext t; unfold P5_star; simp only [Pi.add_apply, id_eq]
    · ring
  · intro x h1 h2; exact P5_star_deriv_pos h1 h2
  · unfold P5_star; norm_num
  · unfold P5_star; norm_num

/-- Unique root $\gamma_5^* \in [715/1000, 720/1000]$ of $P_5^*(x) = 0$. -/
noncomputable def gamma5Star : ℝ := Classical.choose P5_star_existsUnique_root

theorem gamma5Star_spec : gamma5Star ∈ Set.Icc (715 / 1000 : ℝ) (720 / 1000) ∧ P5_star gamma5Star = 0 :=
  (Classical.choose_spec P5_star_existsUnique_root).1

theorem gamma5Star_root : P5_star gamma5Star = 0 := gamma5Star_spec.2

private theorem P5_star_strictMono : StrictMonoOn P5_star (Set.Icc (715 / 1000 : ℝ) (720 / 1000)) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by unfold P5_star; fun_prop)
  · intro x _
    have hd : HasDerivAt P5_star ((-14781214422 : ℝ) + (35023338862 : ℝ) * x + (226232392125 : ℝ) * x ^ 2 + (98883890600 : ℝ) * x ^ 3 + (-336722668750 : ℝ) * x ^ 4 + (-478997760000 : ℝ) * x ^ 5 + (122826375000 : ℝ) * x ^ 6 + (328050000000 : ℝ) * x ^ 7) x := by
      have h := (((((((((hasDerivAt_const x (-13743810756 : ℝ)).add ((hasDerivAt_id x).const_mul (-14781214422 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (17511669431 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (75410797375 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (24720972650 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-67344533750 : ℝ))).add ((hasDerivAt_pow 6 x).const_mul (-79832960000 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul (17546625000 : ℝ))).add ((hasDerivAt_pow 8 x).const_mul (41006250000 : ℝ)))
      convert h using 1
      · ext t; unfold P5_star; simp only [Pi.add_apply, id_eq]
      · ring
    exact hd.hasDerivWithinAt
  · intro x hx; rw [interior_Icc] at hx; exact P5_star_deriv_pos hx.1.le hx.2.le

theorem gamma5Star_in_coarse_bracket : (7183 / 10000 : ℝ) ≤ gamma5Star ∧ gamma5Star ≤ (449 / 625 : ℝ) := by
  have hlo : P5_star (7183 / 10000 : ℝ) < 0 := by unfold P5_star; norm_num
  have hhi : 0 < P5_star (449 / 625 : ℝ) := by unfold P5_star; norm_num
  constructor
  · by_contra hlt; push Not at hlt
    linarith [P5_star_strictMono gamma5Star_spec.1 ⟨by norm_num, by norm_num⟩ hlt, gamma5Star_root]
  · by_contra hgt; push Not at hgt
    linarith [P5_star_strictMono ⟨by norm_num, by norm_num⟩ gamma5Star_spec.1 hgt, gamma5Star_root]

/-- Exact 12-digit root bracket for $\gamma_5^* = 0.718379069817\dots$. -/
theorem gamma5Star_bounds_12 :
    (718379069817 / 1000000000000 : ℝ) < gamma5Star ∧ gamma5Star < (718379069818 / 1000000000000 : ℝ) := by
  have hlo : P5_star (718379069817 / 1000000000000 : ℝ) < 0 := by unfold P5_star; norm_num
  have hhi : 0 < P5_star (718379069818 / 1000000000000 : ℝ) := by unfold P5_star; norm_num
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq] at hlo; linarith [gamma5Star_root]
    · linarith [P5_star_strictMono gamma5Star_spec.1 ⟨by norm_num, by norm_num⟩ hlt, gamma5Star_root]
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt
    · rw [hEq] at hhi; linarith [gamma5Star_root]
    · linarith [P5_star_strictMono ⟨by norm_num, by norm_num⟩ gamma5Star_spec.1 hlt, gamma5Star_root]

/-- Exact inverse polynomial of `γ` modulo `P5_star(γ) = 0`. -/
def m5InvPoly (γ : ℝ) : ℝ := (-126083 / 117234 : ℝ) + (17511669431 / 13743810756 : ℝ) * γ + (75410797375 / 13743810756 : ℝ) * γ ^ 2 + (12360486325 / 6871905378 : ℝ) * γ ^ 3 + (-2590174375 / 528608106 : ℝ) * γ ^ 4 + (-19958240000 / 3435952689 : ℝ) * γ ^ 5 + (54156250 / 42419169 : ℝ) * γ ^ 6 + (14062500 / 4713241 : ℝ) * γ ^ 7
theorem m5_inv_eq {γ : ℝ} (hP : P5_star γ = 0) :
    γ ≠ 0 ∧ γ * m5InvPoly γ = 1 ∧ γ⁻¹ = m5InvPoly γ := by
  have hne : γ ≠ 0 := by intro h0; subst h0; unfold P5_star at hP; norm_num at hP
  have hmul : γ * m5InvPoly γ - 1 = (1 / 13743810756 : ℝ) * P5_star γ := by
    unfold m5InvPoly P5_star; ring
  have h1 : γ * m5InvPoly γ = 1 := by linarith
  exact ⟨hne, h1, inv_eq_of_mul_eq_one_right h1⟩

def m5_A11 (γ : ℝ) : ℝ := (-27 / 25 : ℝ) * γ + (-1847 / 2171 : ℝ) * γ ^ 2 + (-146 / 2171 : ℝ) * γ ^ 3 + (4050 / 2171 : ℝ) * γ ^ 4
def m5_A12 (γ : ℝ) : ℝ := (54 / 25 : ℝ) * γ ^ 2 + (1847 / 2171 : ℝ) * γ ^ 3 + (2317 / 2171 : ℝ) * γ ^ 4 + (-4050 / 2171 : ℝ) * γ ^ 5
def m5_A22 (γ : ℝ) : ℝ := (27 / 25 : ℝ) * γ + (29391 / 108550 : ℝ) * γ ^ 2 + (-54967 / 54275 : ℝ) * γ ^ 3 + (-18955 / 4342 : ℝ) * γ ^ 4 + (-1 : ℝ) * γ ^ 5
def m5_m1 (γ : ℝ) : ℝ := (27 / 25 : ℝ) * γ + (1847 / 2171 : ℝ) * γ ^ 2 + (2317 / 2171 : ℝ) * γ ^ 3 + (-4050 / 2171 : ℝ) * γ ^ 4
def m5_m2 (γ : ℝ) : ℝ := (52 / 25 : ℝ) * γ + (-12442 / 54275 : ℝ) * γ ^ 2 + (-2025 / 2171 : ℝ) * γ ^ 3 + (-8392 / 2171 : ℝ) * γ ^ 4
def m5_m3 (γ : ℝ) : ℝ := (108 / 625 : ℝ) + (-487168 / 1356875 : ℝ) * γ + (52984422 / 23566205 : ℝ) * γ ^ 2 + (-641581717 / 117831025 : ℝ) * γ ^ 3 + (4670865 / 4713241 : ℝ) * γ ^ 4 + (501986 / 4713241 : ℝ) * γ ^ 5 + (24300 / 2171 : ℝ) * γ ^ 6 + (-32805000 / 4713241 : ℝ) * γ ^ 7
def m5_m4 (γ : ℝ) : ℝ := (-108 / 625 : ℝ) + (-2443682 / 1356875 : ℝ) * γ + (-427430144 / 117831025 : ℝ) * γ ^ 2 + (893053667 / 117831025 : ℝ) * γ ^ 3 + (39481101 / 4713241 : ℝ) * γ ^ 4 + (12425614 / 4713241 : ℝ) * γ ^ 5 + (-67975200 / 4713241 : ℝ) * γ ^ 6

/-- Exact vanishing of the three critical monomial coefficients $c_{13}, c_{33}, c_{44} \equiv 0 \pmod{P5_star}$. -/
theorem m5_vanishing_c13_c33_c44 {γ : ℝ} (hP : P5_star γ = 0) :
    let gI := m5InvPoly γ
    let wV := wParam 3 (2 / 75 : ℝ) γ
    let thV := thetaParam 3 (2 / 75 : ℝ) γ
    evalMFreeF 3 (2 / 75 : ℝ) (hpReducedVec γ gI thV 0 0 1 0) wV = 0 ∧
    evalMFreeF 3 (2 / 75 : ℝ) (hpReducedVec γ gI thV 0 0 0 1) wV = 0 ∧
    (evalMFreeF 3 (2 / 75 : ℝ) (hpReducedVec γ gI thV 1 0 1 0) wV -
     evalMFreeF 3 (2 / 75 : ℝ) (hpReducedVec γ gI thV 1 0 0 0) wV -
     evalMFreeF 3 (2 / 75 : ℝ) (hpReducedVec γ gI thV 0 0 1 0) wV) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · trans (((-3694 / 6906901192425 : ℝ) + (-102401389 / 404861827196376225 : ℝ) * γ + (18452584 / 16194473087855049 : ℝ) * γ ^ 2 + (14939384 / 16194473087855049 : ℝ) * γ ^ 3 + (14600 / 199931766516729 : ℝ) * γ ^ 4 + (-22500 / 22214640724081 : ℝ) * γ ^ 5) * P5_star γ)
    · unfold evalMFreeF evalLemma22F hpReducedVec thetaParam wParam m5InvPoly P5_star; ring
    · rw [hP, mul_zero]
  · trans (((0 : ℝ)) * P5_star γ)
    · unfold evalMFreeF evalLemma22F hpReducedVec thetaParam wParam m5InvPoly P5_star; ring
    · rw [hP, mul_zero]
  · trans (((0 : ℝ)) * P5_star γ)
    · unfold evalMFreeF evalLemma22F hpReducedVec thetaParam wParam m5InvPoly P5_star; ring
    · rw [hP, mul_zero]

/-- Exact 10-monomial quotient SOS identity for `m5`: holds identically for all
`y1, y2, y3, y4 : ℝ` whenever `P5_star γ = 0`. -/
theorem m5_10monomial_sos_identity {γ : ℝ} (hP : P5_star γ = 0) (y1 y2 y3 y4 : ℝ) :
    evalMFreeF 3 (2 / 75 : ℝ) (hpReducedVec γ (m5InvPoly γ) (thetaParam 3 (2 / 75 : ℝ) γ) y1 y2 y3 y4) (wParam 3 (2 / 75 : ℝ) γ) =
      m5_A11 γ * y1 ^ 2 + m5_A12 γ * y1 * y2 + m5_A22 γ * y2 ^ 2
      - m5_m1 γ * sosP1 (m5InvPoly γ) (thetaParam 3 (2 / 75 : ℝ) γ) y1 y2 y3 y4
      - m5_m2 γ * sosP2 (m5InvPoly γ) (thetaParam 3 (2 / 75 : ℝ) γ) y2 y3 y4
      - m5_m3 γ * sosP3 y2 y3 y4
      - m5_m4 γ * sosP4 y3 y4 := by
  suffices hres : sosResidual γ (m5InvPoly γ) (wParam 3 (2 / 75 : ℝ) γ) (thetaParam 3 (2 / 75 : ℝ) γ) 3 (2 / 75 : ℝ)
      (m5_A11 γ) (m5_A12 γ) (m5_A22 γ)
      (m5_m1 γ) (m5_m2 γ) (m5_m3 γ) (m5_m4 γ) y1 y2 y3 y4 = 0 by
    unfold sosResidual at hres; linarith
  apply sosResidual_eq_zero_of_ten_basis
  · have hq : sosResidual γ (m5InvPoly γ) (wParam 3 (2 / 75 : ℝ) γ) (thetaParam 3 (2 / 75 : ℝ) γ) 3 (2 / 75 : ℝ)
        (m5_A11 γ) (m5_A12 γ) (m5_A22 γ)
        (m5_m1 γ) (m5_m2 γ) (m5_m3 γ) (m5_m4 γ) 1 0 0 0 = ((0 : ℝ)) * P5_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m5InvPoly m5_A11 m5_A12 m5_A22
        m5_m1 m5_m2 m5_m3 m5_m4 P5_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m5InvPoly γ) (wParam 3 (2 / 75 : ℝ) γ) (thetaParam 3 (2 / 75 : ℝ) γ) 3 (2 / 75 : ℝ)
        (m5_A11 γ) (m5_A12 γ) (m5_A22 γ)
        (m5_m1 γ) (m5_m2 γ) (m5_m3 γ) (m5_m4 γ) 0 1 0 0 = ((0 : ℝ)) * P5_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m5InvPoly m5_A11 m5_A12 m5_A22
        m5_m1 m5_m2 m5_m3 m5_m4 P5_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m5InvPoly γ) (wParam 3 (2 / 75 : ℝ) γ) (thetaParam 3 (2 / 75 : ℝ) γ) 3 (2 / 75 : ℝ)
        (m5_A11 γ) (m5_A12 γ) (m5_A22 γ)
        (m5_m1 γ) (m5_m2 γ) (m5_m3 γ) (m5_m4 γ) 0 0 1 0 = ((-3694 / 6906901192425 : ℝ) + (-102401389 / 404861827196376225 : ℝ) * γ + (18452584 / 16194473087855049 : ℝ) * γ ^ 2 + (14939384 / 16194473087855049 : ℝ) * γ ^ 3 + (14600 / 199931766516729 : ℝ) * γ ^ 4 + (-22500 / 22214640724081 : ℝ) * γ ^ 5) * P5_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m5InvPoly m5_A11 m5_A12 m5_A22
        m5_m1 m5_m2 m5_m3 m5_m4 P5_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m5InvPoly γ) (wParam 3 (2 / 75 : ℝ) γ) (thetaParam 3 (2 / 75 : ℝ) γ) 3 (2 / 75 : ℝ)
        (m5_A11 γ) (m5_A12 γ) (m5_A22 γ)
        (m5_m1 γ) (m5_m2 γ) (m5_m3 γ) (m5_m4 γ) 0 0 0 1 = ((0 : ℝ)) * P5_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m5InvPoly m5_A11 m5_A12 m5_A22
        m5_m1 m5_m2 m5_m3 m5_m4 P5_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m5InvPoly γ) (wParam 3 (2 / 75 : ℝ) γ) (thetaParam 3 (2 / 75 : ℝ) γ) 3 (2 / 75 : ℝ)
        (m5_A11 γ) (m5_A12 γ) (m5_A22 γ)
        (m5_m1 γ) (m5_m2 γ) (m5_m3 γ) (m5_m4 γ) 1 1 0 0 = ((0 : ℝ)) * P5_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m5InvPoly m5_A11 m5_A12 m5_A22
        m5_m1 m5_m2 m5_m3 m5_m4 P5_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m5InvPoly γ) (wParam 3 (2 / 75 : ℝ) γ) (thetaParam 3 (2 / 75 : ℝ) γ) 3 (2 / 75 : ℝ)
        (m5_A11 γ) (m5_A12 γ) (m5_A22 γ)
        (m5_m1 γ) (m5_m2 γ) (m5_m3 γ) (m5_m4 γ) 1 0 1 0 = ((-3694 / 6906901192425 : ℝ) + (-102401389 / 404861827196376225 : ℝ) * γ + (18452584 / 16194473087855049 : ℝ) * γ ^ 2 + (14939384 / 16194473087855049 : ℝ) * γ ^ 3 + (14600 / 199931766516729 : ℝ) * γ ^ 4 + (-22500 / 22214640724081 : ℝ) * γ ^ 5) * P5_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m5InvPoly m5_A11 m5_A12 m5_A22
        m5_m1 m5_m2 m5_m3 m5_m4 P5_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m5InvPoly γ) (wParam 3 (2 / 75 : ℝ) γ) (thetaParam 3 (2 / 75 : ℝ) γ) 3 (2 / 75 : ℝ)
        (m5_A11 γ) (m5_A12 γ) (m5_A22 γ)
        (m5_m1 γ) (m5_m2 γ) (m5_m3 γ) (m5_m4 γ) 1 0 0 1 = ((0 : ℝ)) * P5_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m5InvPoly m5_A11 m5_A12 m5_A22
        m5_m1 m5_m2 m5_m3 m5_m4 P5_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m5InvPoly γ) (wParam 3 (2 / 75 : ℝ) γ) (thetaParam 3 (2 / 75 : ℝ) γ) 3 (2 / 75 : ℝ)
        (m5_A11 γ) (m5_A12 γ) (m5_A22 γ)
        (m5_m1 γ) (m5_m2 γ) (m5_m3 γ) (m5_m4 γ) 0 1 1 0 = ((-31507 / 57557509936875 : ℝ) + (-321088051 / 809723654392752450 : ℝ) * γ + (26957479 / 31143217476644325 : ℝ) * γ ^ 2 + (35528965 / 32388946175710098 : ℝ) * γ ^ 3 + (8493809 / 16194473087855049 : ℝ) * γ ^ 4 + (-46975 / 66643922172243 : ℝ) * γ ^ 5 + (-11250 / 22214640724081 : ℝ) * γ ^ 6) * P5_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m5InvPoly m5_A11 m5_A12 m5_A22
        m5_m1 m5_m2 m5_m3 m5_m4 P5_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m5InvPoly γ) (wParam 3 (2 / 75 : ℝ) γ) (thetaParam 3 (2 / 75 : ℝ) γ) 3 (2 / 75 : ℝ)
        (m5_A11 γ) (m5_A12 γ) (m5_A22 γ)
        (m5_m1 γ) (m5_m2 γ) (m5_m3 γ) (m5_m4 γ) 0 1 0 1 = ((0 : ℝ)) * P5_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m5InvPoly m5_A11 m5_A12 m5_A22
        m5_m1 m5_m2 m5_m3 m5_m4 P5_star; ring
    rw [hq, hP, mul_zero]
  · have hq : sosResidual γ (m5InvPoly γ) (wParam 3 (2 / 75 : ℝ) γ) (thetaParam 3 (2 / 75 : ℝ) γ) 3 (2 / 75 : ℝ)
        (m5_A11 γ) (m5_A12 γ) (m5_A22 γ)
        (m5_m1 γ) (m5_m2 γ) (m5_m3 γ) (m5_m4 γ) 0 0 1 1 = ((-1739 / 4604600794950 : ℝ) + (-3024937007 / 10121545679909405625 : ℝ) * γ + (189257579 / 269907884797584150 : ℝ) * γ ^ 2 + (31795252 / 404861827196376225 : ℝ) * γ ^ 3 + (1603774 / 16194473087855049 : ℝ) * γ ^ 4 + (-7926916 / 16194473087855049 : ℝ) * γ ^ 5 + (50 / 92092015899 : ℝ) * γ ^ 6) * P5_star γ := by
      unfold sosResidual evalMFreeF evalLemma22F hpReducedVec sosP1 sosP2 sosP3 sosP4
        thetaParam wParam m5InvPoly m5_A11 m5_A12 m5_A22
        m5_m1 m5_m2 m5_m3 m5_m4 P5_star; ring
    rw [hq, hP, mul_zero]

/-- Strict sign inequalities for `m5` certified over `[7183/10000, 449/625]` at `gamma5Star`:
$w > 1$, $\theta > 0$, $(w - 1)(1 + K\alpha) < \gamma^2$, $m_1, m_2, m_3, m_4 > 0$, $A_{11} < 0$, $A_{12}^2 - 4 A_{11} A_{22} < 0$. -/
theorem m5_sos_signs :
    1 < wParam 3 (2 / 75 : ℝ) gamma5Star ∧
    0 < thetaParam 3 (2 / 75 : ℝ) gamma5Star ∧
    (wParam 3 (2 / 75 : ℝ) gamma5Star - 1) * (1 + 3 * (2 / 75 : ℝ)) < gamma5Star ^ 2 ∧
    0 < m5_m1 gamma5Star ∧
    0 < m5_m2 gamma5Star ∧
    0 < m5_m3 gamma5Star ∧
    0 < m5_m4 gamma5Star ∧
    m5_A11 gamma5Star < 0 ∧
    m5_A12 gamma5Star ^ 2 - 4 * m5_A11 gamma5Star * m5_A22 gamma5Star < 0 := by
  obtain ⟨hax, hxb⟩ := gamma5Star_in_coarse_bracket
  have hP : P5_star gamma5Star = 0 := gamma5Star_root
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · suffices h : 0 < wParam 3 (2 / 75 : ℝ) gamma5Star - 1 by linarith
    unfold wParam
    have _hax : (7183 / 10000 : ℝ) ≤ gamma5Star := by linarith
    have _hxb : gamma5Star ≤ (449 / 625 : ℝ) := by linarith
    have _hu : 0 ≤ gamma5Star - (7183 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (449 / 625 : ℝ) - gamma5Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
      (321355527461 / 1736800000000 : ℝ) (157255594 / 848046875 : ℝ) ((120596303973 / 217100000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) * ((449 / 625 : ℝ) - gamma5Star) ^ 2 + (1885692111 / 3392187500 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 2 * ((449 / 625 : ℝ) - gamma5Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold thetaParam wParam
    have _hax : (7183 / 10000 : ℝ) ≤ gamma5Star := by linarith
    have _hxb : gamma5Star ≤ (449 / 625 : ℝ) := by linarith
    have _hu : 0 ≤ gamma5Star - (7183 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (449 / 625 : ℝ) - gamma5Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
      (44914748082353 / 21710000000000 : ℝ) (43853830224 / 21201171875 : ℝ) ((4210494375951 / 678437500000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) * ((449 / 625 : ℝ) - gamma5Star) ^ 2 + (1052557766387 / 169609375000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 2 * ((449 / 625 : ℝ) - gamma5Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · suffices h : 0 < gamma5Star ^ 2 - (wParam 3 (2 / 75 : ℝ) gamma5Star - 1) * (1 + 3 * (2 / 75 : ℝ)) by linarith
    unfold wParam
    have _hax : (7183 / 10000 : ℝ) ≤ gamma5Star := by linarith
    have _hxb : gamma5Star ≤ (449 / 625 : ℝ) := by linarith
    have _hu : 0 ≤ gamma5Star - (7183 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (449 / 625 : ℝ) - gamma5Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
      (13726162082353 / 43420000000000 : ℝ) (6695993237 / 21201171875 : ℝ) ((1286428750951 / 1356875000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) * ((449 / 625 : ℝ) - gamma5Star) ^ 2 + (160753719131 / 169609375000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 2 * ((449 / 625 : ℝ) - gamma5Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold m5_m1
    have _hax : (7183 / 10000 : ℝ) ≤ gamma5Star := by linarith
    have _hxb : gamma5Star ≤ (449 / 625 : ℝ) := by linarith
    have _hu : 0 ≤ gamma5Star - (7183 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (449 / 625 : ℝ) - gamma5Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
      (483541670064396999 / 434200000000000000 : ℝ) (14758095414763 / 13250732421875 : ℝ) ((241777286517701251 / 54275000000000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) * ((449 / 625 : ℝ) - gamma5Star) ^ 3 + (11333612674386121 / 1696093750000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 2 * ((449 / 625 : ℝ) - gamma5Star) ^ 2 + (472246458280417 / 106005859375000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 3 * ((449 / 625 : ℝ) - gamma5Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold m5_m2
    have _hax : (7183 / 10000 : ℝ) ≤ gamma5Star := by linarith
    have _hxb : gamma5Star ≤ (449 / 625 : ℝ) := by linarith
    have _hu : 0 ≤ gamma5Star - (7183 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (449 / 625 : ℝ) - gamma5Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
      (2895959370603321 / 2713750000000000000 : ℝ) (173801082833 / 331268310546875 : ℝ) ((5056021061982041 / 1356875000000000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) * ((449 / 625 : ℝ) - gamma5Star) ^ 3 + (404999519979947 / 84804687500000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 2 * ((449 / 625 : ℝ) - gamma5Star) ^ 2 + (13999375696419 / 5300292968750000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 3 * ((449 / 625 : ℝ) - gamma5Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold m5_m3
    have _hax : (7183 / 10000 : ℝ) ≤ gamma5Star := by linarith
    have _hxb : gamma5Star ≤ (449 / 625 : ℝ) := by linarith
    have _hu : 0 ≤ gamma5Star - (7183 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (449 / 625 : ℝ) - gamma5Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 7 (by norm_num) _hax _hxb
      (1808574972229864299561349031353 / 9426482000000000000000000000000 : ℝ) (53961671426043734170588 / 280931055545806884765625 : ℝ) ((1582762757103817394626684443451 / 1178310250000000000000000000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) * ((449 / 625 : ℝ) - gamma5Star) ^ 6 + (593633420859762661700737325743 / 147288781250000000000000000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 2 * ((449 / 625 : ℝ) - gamma5Star) ^ 5 + (24738784316743228702574170611 / 3682219531250000000000000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 3 * ((449 / 625 : ℝ) - gamma5Star) ^ 4 + (1546427713910353733623189833 / 230138720703125000000000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 4 * ((449 / 625 : ℝ) - gamma5Star) ^ 3 + (290002771718944094372442997 / 71918350219726562500000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 5 * ((449 / 625 : ℝ) - gamma5Star) ^ 2 + (6042715724891380740559997 / 4494896888732910156250000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 6 * ((449 / 625 : ℝ) - gamma5Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold m5_m4
    have _hax : (7183 / 10000 : ℝ) ≤ gamma5Star := by linarith
    have _hxb : gamma5Star ≤ (449 / 625 : ℝ) := by linarith
    have _hu : 0 ≤ gamma5Star - (7183 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (449 / 625 : ℝ) - gamma5Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 6 (by norm_num) _hax _hxb
      (41237389230443227123631727 / 184110976562500000000000000 : ℝ) (2521536124980464543492 / 11237242221832275390625 : ℝ) ((7919993950137190930883265057 / 5891551250000000000000000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) * ((449 / 625 : ℝ) - gamma5Star) ^ 5 + (495150559476599118118347871 / 147288781250000000000000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 2 * ((449 / 625 : ℝ) - gamma5Star) ^ 4 + (41275123628131866114600409 / 9205548828125000000000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 3 * ((449 / 625 : ℝ) - gamma5Star) ^ 3 + (1935360914295751917414439 / 575346801757812500000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 4 * ((449 / 625 : ℝ) - gamma5Star) ^ 2 + (241993794451257939983059 / 179795875549316406250000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 5 * ((449 / 625 : ℝ) - gamma5Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · suffices h : 0 < -m5_A11 gamma5Star by linarith
    unfold m5_A11
    have _hax : (7183 / 10000 : ℝ) ≤ gamma5Star := by linarith
    have _hxb : gamma5Star ≤ (449 / 625 : ℝ) := by linarith
    have _hu : 0 ≤ gamma5Star - (7183 / 10000 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (449 / 625 : ℝ) - gamma5Star := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
      (322622635475541599 / 434200000000000000 : ℝ) (9845184885288 / 13250732421875 : ℝ) ((80654684093888563 / 27137500000000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) * ((449 / 625 : ℝ) - gamma5Star) ^ 3 + (15122570335165817 / 3392187500000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 2 * ((449 / 625 : ℝ) - gamma5Star) ^ 2 + (630099468357259 / 212011718750000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 3 * ((449 / 625 : ℝ) - gamma5Star))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · have hred : 4 * m5_A11 gamma5Star * m5_A22 gamma5Star - m5_A12 gamma5Star ^ 2 =
        ((-14216104 / 1171875 : ℝ) + (-1884084563207 / 137383593750 : ℝ) * gamma5Star + (143458632296355599 / 16106028229687500 : ℝ) * gamma5Star ^ 2 + (79000352333426789 / 1288482258375000 : ℝ) * gamma5Star ^ 3 + (32811520744796923 / 1288482258375000 : ℝ) * gamma5Star ^ 4 + (-162514616440616 / 6442411291875 : ℝ) * gamma5Star ^ 5 + (-1430276918114819 / 25769645167500 : ℝ) * gamma5Star ^ 6 + (174841427281 / 19088626050 : ℝ) * gamma5Star ^ 7) + ((-3554026 / 4026507057421875 : ℝ) + (-2317 / 47721565125000 : ℝ) * gamma5Star + (-1 / 11783102500 : ℝ) * gamma5Star ^ 2) * P5_star gamma5Star := by
      unfold m5_A11 m5_A12 m5_A22 P5_star; ring
    have hpos : 0 < (-14216104 / 1171875 : ℝ) + (-1884084563207 / 137383593750 : ℝ) * gamma5Star + (143458632296355599 / 16106028229687500 : ℝ) * gamma5Star ^ 2 + (79000352333426789 / 1288482258375000 : ℝ) * gamma5Star ^ 3 + (32811520744796923 / 1288482258375000 : ℝ) * gamma5Star ^ 4 + (-162514616440616 / 6442411291875 : ℝ) * gamma5Star ^ 5 + (-1430276918114819 / 25769645167500 : ℝ) * gamma5Star ^ 6 + (174841427281 / 19088626050 : ℝ) * gamma5Star ^ 7 := by
      have _hax : (7183 / 10000 : ℝ) ≤ gamma5Star := by linarith
      have _hxb : gamma5Star ≤ (449 / 625 : ℝ) := by linarith
      have _hu : 0 ≤ gamma5Star - (7183 / 10000 : ℝ) := sub_nonneg.mpr _hax
      have _hv : 0 ≤ (449 / 625 : ℝ) - gamma5Star := sub_nonneg.mpr _hxb
      apply pos_of_bernstein_sum 7 (by norm_num) _hax _hxb
        (2951715773690185368970882421741681779949 / 5153929033500000000000000000000000000000 : ℝ) (1846516528017693856193851831673 / 3199980304576456546783447265625 : ℝ) ((861846695615641348617669639988823009861 / 214747043062500000000000000000000000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) * ((449 / 625 : ℝ) - gamma5Star) ^ 6 + (40442636658491103289890472808764468481 / 3355422547851562500000000000000000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 2 * ((449 / 625 : ℝ) - gamma5Star) ^ 5 + (20243103748648264572921220153999133969 / 1006626764355468750000000000000000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 3 * ((449 / 625 : ℝ) - gamma5Star) ^ 4 + (1266555511648489717050357041153548807 / 62914172772216796875000000000000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 4 * ((449 / 625 : ℝ) - gamma5Star) ^ 3 + (237734433305910106477307806622370113 / 19660678991317749023437500000000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 5 * ((449 / 625 : ℝ) - gamma5Star) ^ 2 + (4958118680544378005908720250222213 / 1228792436957359313964843750000000 : ℝ) * (gamma5Star - (7183 / 10000 : ℝ)) ^ 6 * ((449 / 625 : ℝ) - gamma5Star))
        (by norm_num) (by norm_num) (by positivity)
      ring
    rw [hP, mul_zero, add_zero] at hred; linarith

/-- Feasible cone non-positivity for `m5` at `gamma5Star`. -/
theorem m5_sos_nonpos (y1 y2 y3 y4 : ℝ)
    (hi4 : 0 ≤ (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4).x21 -
               (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4).x12 -
               (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4).x13)
    (hx21 : 0 ≤ (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4).x21)
    (hx22 : 0 ≤ (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4).x22)
    (hx32 : 0 ≤ (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4).x32)
    (hx33 : 0 ≤ (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4).x33) :
    evalMFreeF 3 (2 / 75 : ℝ) (hpReducedVec gamma5Star (m5InvPoly gamma5Star) (thetaParam 3 (2 / 75 : ℝ) gamma5Star) y1 y2 y3 y4) (wParam 3 (2 / 75 : ℝ) gamma5Star) ≤ 0 := by
  obtain ⟨_, hth, _, hm1, hm2, hm3, hm4, hA11, hdisc⟩ := m5_sos_signs
  obtain ⟨_, hinv, _⟩ := m5_inv_eq gamma5Star_root
  have hγpos : 0 < gamma5Star := by linarith [gamma5Star_in_coarse_bracket.1]
  exact sos_nonpos_of_decomp hγpos hth hinv hm1 hm2 hm3 hm4 hA11 hdisc hi4 hx21 hx22 hx32 hx33
    (m5_10monomial_sos_identity gamma5Star_root y1 y2 y3 y4)

/-! ## Section 6: Liang–Xu Cubics, Seacrest Bounds, Strict Orderings, & $m = 6$ Crossover -/

/-- Liang–Xu cubic $g_3(x) = 2x^3 + (0)x^2 + (2)x + (-2)$. -/
def LX_poly3 (x : ℝ) : ℝ := (-2 : ℝ) + (2 : ℝ) * x + (2 : ℝ) * x ^ 3
theorem LX_poly3_existsUnique_root : ∃! r : ℝ, r ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ LX_poly3 r = 0 := by
  apply existsUnique_root_of_strictMono (f' := fun x => (2 : ℝ) + (6 : ℝ) * x ^ 2)
    (by norm_num) (by unfold LX_poly3; fun_prop)
  · intro x
    have h := (((hasDerivAt_const x (-2 : ℝ)).add ((hasDerivAt_id x).const_mul (2 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (2 : ℝ)))
    convert h using 1
    · ext t; unfold LX_poly3; simp only [Pi.add_apply, id_eq]
    · ring
  · intro x h1 h2
    have _hax : (1 / 2 : ℝ) ≤ x := by linarith
    have _hxb : x ≤ (1 : ℝ) := by linarith
    have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 2 (by norm_num) _hax _hxb
      (7 / 2 : ℝ) (8 : ℝ) ((10 : ℝ) * (x - (1 / 2 : ℝ)) * ((1 : ℝ) - x))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold LX_poly3; norm_num
  · unfold LX_poly3; norm_num
noncomputable def lambdaLX3 : ℝ := Classical.choose LX_poly3_existsUnique_root
theorem lambdaLX3_bounds_12 : (682327803828 / 1000000000000 : ℝ) < lambdaLX3 ∧ lambdaLX3 < (682327803829 / 1000000000000 : ℝ) := by
  have hspec : lambdaLX3 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ LX_poly3 lambdaLX3 = 0 := (Classical.choose_spec LX_poly3_existsUnique_root).1
  have hmono : StrictMonoOn LX_poly3 (Set.Icc (1 / 2 : ℝ) 1) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by unfold LX_poly3; fun_prop)
    · intro x _
      have hd : HasDerivAt LX_poly3 ((2 : ℝ) + (6 : ℝ) * x ^ 2) x := by
        have h := (((hasDerivAt_const x (-2 : ℝ)).add ((hasDerivAt_id x).const_mul (2 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (2 : ℝ)))
        convert h using 1
        · ext t; unfold LX_poly3; simp only [Pi.add_apply, id_eq]
        · ring
      exact hd.hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx; have h1 := hx.1.le; have h2 := hx.2.le
      have _hax : (1 / 2 : ℝ) ≤ x := by linarith
      have _hxb : x ≤ (1 : ℝ) := by linarith
      have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
      have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
      apply pos_of_bernstein_sum 2 (by norm_num) _hax _hxb
        (7 / 2 : ℝ) (8 : ℝ) ((10 : ℝ) * (x - (1 / 2 : ℝ)) * ((1 : ℝ) - x))
        (by norm_num) (by norm_num) (by positivity)
      ring
  have hlo : LX_poly3 (682327803828 / 1000000000000 : ℝ) < 0 := by unfold LX_poly3; norm_num
  have hhi : 0 < LX_poly3 (682327803829 / 1000000000000 : ℝ) := by unfold LX_poly3; norm_num
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq] at hlo; linarith [hspec.2]
    · linarith [hmono hspec.1 ⟨by norm_num, by norm_num⟩ hlt, hspec.2]
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt
    · rw [hEq] at hhi; linarith [hspec.2]
    · linarith [hmono ⟨by norm_num, by norm_num⟩ hspec.1 hlt, hspec.2]

/-- Liang–Xu cubic $g_4(x) = 2x^3 + (-1)x^2 + (4)x + (-3)$. -/
def LX_poly4 (x : ℝ) : ℝ := (-3 : ℝ) + (4 : ℝ) * x + (-1 : ℝ) * x ^ 2 + (2 : ℝ) * x ^ 3
theorem LX_poly4_existsUnique_root : ∃! r : ℝ, r ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ LX_poly4 r = 0 := by
  apply existsUnique_root_of_strictMono (f' := fun x => (4 : ℝ) + (-2 : ℝ) * x + (6 : ℝ) * x ^ 2)
    (by norm_num) (by unfold LX_poly4; fun_prop)
  · intro x
    have h := ((((hasDerivAt_const x (-3 : ℝ)).add ((hasDerivAt_id x).const_mul (4 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-1 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (2 : ℝ)))
    convert h using 1
    · ext t; unfold LX_poly4; simp only [Pi.add_apply, id_eq]
    · ring
  · intro x h1 h2
    have _hax : (1 / 2 : ℝ) ≤ x := by linarith
    have _hxb : x ≤ (1 : ℝ) := by linarith
    have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 2 (by norm_num) _hax _hxb
      (9 / 2 : ℝ) (8 : ℝ) ((11 : ℝ) * (x - (1 / 2 : ℝ)) * ((1 : ℝ) - x))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold LX_poly4; norm_num
  · unfold LX_poly4; norm_num
noncomputable def lambdaLX4 : ℝ := Classical.choose LX_poly4_existsUnique_root
theorem lambdaLX4_bounds_12 : (700721720655 / 1000000000000 : ℝ) < lambdaLX4 ∧ lambdaLX4 < (700721720656 / 1000000000000 : ℝ) := by
  have hspec : lambdaLX4 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ LX_poly4 lambdaLX4 = 0 := (Classical.choose_spec LX_poly4_existsUnique_root).1
  have hmono : StrictMonoOn LX_poly4 (Set.Icc (1 / 2 : ℝ) 1) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by unfold LX_poly4; fun_prop)
    · intro x _
      have hd : HasDerivAt LX_poly4 ((4 : ℝ) + (-2 : ℝ) * x + (6 : ℝ) * x ^ 2) x := by
        have h := ((((hasDerivAt_const x (-3 : ℝ)).add ((hasDerivAt_id x).const_mul (4 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-1 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (2 : ℝ)))
        convert h using 1
        · ext t; unfold LX_poly4; simp only [Pi.add_apply, id_eq]
        · ring
      exact hd.hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx; have h1 := hx.1.le; have h2 := hx.2.le
      have _hax : (1 / 2 : ℝ) ≤ x := by linarith
      have _hxb : x ≤ (1 : ℝ) := by linarith
      have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
      have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
      apply pos_of_bernstein_sum 2 (by norm_num) _hax _hxb
        (9 / 2 : ℝ) (8 : ℝ) ((11 : ℝ) * (x - (1 / 2 : ℝ)) * ((1 : ℝ) - x))
        (by norm_num) (by norm_num) (by positivity)
      ring
  have hlo : LX_poly4 (700721720655 / 1000000000000 : ℝ) < 0 := by unfold LX_poly4; norm_num
  have hhi : 0 < LX_poly4 (700721720656 / 1000000000000 : ℝ) := by unfold LX_poly4; norm_num
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq] at hlo; linarith [hspec.2]
    · linarith [hmono hspec.1 ⟨by norm_num, by norm_num⟩ hlt, hspec.2]
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt
    · rw [hEq] at hhi; linarith [hspec.2]
    · linarith [hmono ⟨by norm_num, by norm_num⟩ hspec.1 hlt, hspec.2]

/-- Liang–Xu cubic $g_5(x) = 2x^3 + (-2)x^2 + (6)x + (-4)$. -/
def LX_poly5 (x : ℝ) : ℝ := (-4 : ℝ) + (6 : ℝ) * x + (-2 : ℝ) * x ^ 2 + (2 : ℝ) * x ^ 3
theorem LX_poly5_existsUnique_root : ∃! r : ℝ, r ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ LX_poly5 r = 0 := by
  apply existsUnique_root_of_strictMono (f' := fun x => (6 : ℝ) + (-4 : ℝ) * x + (6 : ℝ) * x ^ 2)
    (by norm_num) (by unfold LX_poly5; fun_prop)
  · intro x
    have h := ((((hasDerivAt_const x (-4 : ℝ)).add ((hasDerivAt_id x).const_mul (6 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-2 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (2 : ℝ)))
    convert h using 1
    · ext t; unfold LX_poly5; simp only [Pi.add_apply, id_eq]
    · ring
  · intro x h1 h2
    have _hax : (1 / 2 : ℝ) ≤ x := by linarith
    have _hxb : x ≤ (1 : ℝ) := by linarith
    have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 2 (by norm_num) _hax _hxb
      (11 / 2 : ℝ) (8 : ℝ) ((12 : ℝ) * (x - (1 / 2 : ℝ)) * ((1 : ℝ) - x))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold LX_poly5; norm_num
  · unfold LX_poly5; norm_num
noncomputable def lambdaLX5 : ℝ := Classical.choose LX_poly5_existsUnique_root
theorem lambdaLX5_bounds_12 : (715225238435 / 1000000000000 : ℝ) < lambdaLX5 ∧ lambdaLX5 < (715225238436 / 1000000000000 : ℝ) := by
  have hspec : lambdaLX5 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ LX_poly5 lambdaLX5 = 0 := (Classical.choose_spec LX_poly5_existsUnique_root).1
  have hmono : StrictMonoOn LX_poly5 (Set.Icc (1 / 2 : ℝ) 1) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by unfold LX_poly5; fun_prop)
    · intro x _
      have hd : HasDerivAt LX_poly5 ((6 : ℝ) + (-4 : ℝ) * x + (6 : ℝ) * x ^ 2) x := by
        have h := ((((hasDerivAt_const x (-4 : ℝ)).add ((hasDerivAt_id x).const_mul (6 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-2 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (2 : ℝ)))
        convert h using 1
        · ext t; unfold LX_poly5; simp only [Pi.add_apply, id_eq]
        · ring
      exact hd.hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx; have h1 := hx.1.le; have h2 := hx.2.le
      have _hax : (1 / 2 : ℝ) ≤ x := by linarith
      have _hxb : x ≤ (1 : ℝ) := by linarith
      have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
      have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
      apply pos_of_bernstein_sum 2 (by norm_num) _hax _hxb
        (11 / 2 : ℝ) (8 : ℝ) ((12 : ℝ) * (x - (1 / 2 : ℝ)) * ((1 : ℝ) - x))
        (by norm_num) (by norm_num) (by positivity)
      ring
  have hlo : LX_poly5 (715225238435 / 1000000000000 : ℝ) < 0 := by unfold LX_poly5; norm_num
  have hhi : 0 < LX_poly5 (715225238436 / 1000000000000 : ℝ) := by unfold LX_poly5; norm_num
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq] at hlo; linarith [hspec.2]
    · linarith [hmono hspec.1 ⟨by norm_num, by norm_num⟩ hlt, hspec.2]
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt
    · rw [hEq] at hhi; linarith [hspec.2]
    · linarith [hmono ⟨by norm_num, by norm_num⟩ hspec.1 hlt, hspec.2]

/-- Liang–Xu cubic $g_6(x) = 2x^3 + (-3)x^2 + (8)x + (-5)$. -/
def LX_poly6 (x : ℝ) : ℝ := (-5 : ℝ) + (8 : ℝ) * x + (-3 : ℝ) * x ^ 2 + (2 : ℝ) * x ^ 3
theorem LX_poly6_existsUnique_root : ∃! r : ℝ, r ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ LX_poly6 r = 0 := by
  apply existsUnique_root_of_strictMono (f' := fun x => (8 : ℝ) + (-6 : ℝ) * x + (6 : ℝ) * x ^ 2)
    (by norm_num) (by unfold LX_poly6; fun_prop)
  · intro x
    have h := ((((hasDerivAt_const x (-5 : ℝ)).add ((hasDerivAt_id x).const_mul (8 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-3 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (2 : ℝ)))
    convert h using 1
    · ext t; unfold LX_poly6; simp only [Pi.add_apply, id_eq]
    · ring
  · intro x h1 h2
    have _hax : (1 / 2 : ℝ) ≤ x := by linarith
    have _hxb : x ≤ (1 : ℝ) := by linarith
    have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 2 (by norm_num) _hax _hxb
      (13 / 2 : ℝ) (8 : ℝ) ((13 : ℝ) * (x - (1 / 2 : ℝ)) * ((1 : ℝ) - x))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold LX_poly6; norm_num
  · unfold LX_poly6; norm_num
noncomputable def lambdaLX6 : ℝ := Classical.choose LX_poly6_existsUnique_root
theorem lambdaLX6_bounds_12 : (727162398269 / 1000000000000 : ℝ) < lambdaLX6 ∧ lambdaLX6 < (727162398270 / 1000000000000 : ℝ) := by
  have hspec : lambdaLX6 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ LX_poly6 lambdaLX6 = 0 := (Classical.choose_spec LX_poly6_existsUnique_root).1
  have hmono : StrictMonoOn LX_poly6 (Set.Icc (1 / 2 : ℝ) 1) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by unfold LX_poly6; fun_prop)
    · intro x _
      have hd : HasDerivAt LX_poly6 ((8 : ℝ) + (-6 : ℝ) * x + (6 : ℝ) * x ^ 2) x := by
        have h := ((((hasDerivAt_const x (-5 : ℝ)).add ((hasDerivAt_id x).const_mul (8 : ℝ))).add ((hasDerivAt_pow 2 x).const_mul (-3 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (2 : ℝ)))
        convert h using 1
        · ext t; unfold LX_poly6; simp only [Pi.add_apply, id_eq]
        · ring
      exact hd.hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx; have h1 := hx.1.le; have h2 := hx.2.le
      have _hax : (1 / 2 : ℝ) ≤ x := by linarith
      have _hxb : x ≤ (1 : ℝ) := by linarith
      have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
      have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
      apply pos_of_bernstein_sum 2 (by norm_num) _hax _hxb
        (13 / 2 : ℝ) (8 : ℝ) ((13 : ℝ) * (x - (1 / 2 : ℝ)) * ((1 : ℝ) - x))
        (by norm_num) (by norm_num) (by positivity)
      ring
  have hlo : LX_poly6 (727162398269 / 1000000000000 : ℝ) < 0 := by unfold LX_poly6; norm_num
  have hhi : 0 < LX_poly6 (727162398270 / 1000000000000 : ℝ) := by unfold LX_poly6; norm_num
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq] at hlo; linarith [hspec.2]
    · linarith [hmono hspec.1 ⟨by norm_num, by norm_num⟩ hlt, hspec.2]
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt
    · rw [hEq] at hhi; linarith [hspec.2]
    · linarith [hmono ⟨by norm_num, by norm_num⟩ hspec.1 hlt, hspec.2]

/-- Seacrest polynomial $S_3(x) = x^3 + x^2 - 1$ (`arXiv:1808.06293v3`). -/
def Seacrest_poly3 (x : ℝ) : ℝ := x ^ 3 + x ^ 2 - 1
theorem Seacrest_poly3_existsUnique_root : ∃! r : ℝ, r ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ Seacrest_poly3 r = 0 := by
  apply existsUnique_root_of_strictMono (f' := fun x => (2 : ℝ) * x + (3 : ℝ) * x ^ 2)
    (by norm_num) (by unfold Seacrest_poly3; fun_prop)
  · intro x
    have h := (((hasDerivAt_const x (-1 : ℝ)).add ((hasDerivAt_pow 2 x).const_mul (1 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (1 : ℝ)))
    convert h using 1
    · ext t; unfold Seacrest_poly3; simp only [Pi.add_apply]; ring
    · ring
  · intro x h1 h2
    have _hax : (1 / 2 : ℝ) ≤ x := by linarith
    have _hxb : x ≤ (1 : ℝ) := by linarith
    have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 2 (by norm_num) _hax _hxb
      (7 / 4 : ℝ) (5 : ℝ) ((6 : ℝ) * (x - (1 / 2 : ℝ)) * ((1 : ℝ) - x))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold Seacrest_poly3; norm_num
  · unfold Seacrest_poly3; norm_num
noncomputable def lambdaSea3 : ℝ := Classical.choose Seacrest_poly3_existsUnique_root
theorem lambdaSea3_bounds_12 : (754877666246 / 1000000000000 : ℝ) < lambdaSea3 ∧ lambdaSea3 < (754877666247 / 1000000000000 : ℝ) := by
  have hspec : lambdaSea3 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ Seacrest_poly3 lambdaSea3 = 0 := (Classical.choose_spec Seacrest_poly3_existsUnique_root).1
  have hmono : StrictMonoOn Seacrest_poly3 (Set.Icc (1 / 2 : ℝ) 1) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by unfold Seacrest_poly3; fun_prop)
    · intro x _
      have hd : HasDerivAt Seacrest_poly3 ((2 : ℝ) * x + (3 : ℝ) * x ^ 2) x := by
        have h := (((hasDerivAt_const x (-1 : ℝ)).add ((hasDerivAt_pow 2 x).const_mul (1 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (1 : ℝ)))
        convert h using 1
        · ext t; unfold Seacrest_poly3; simp only [Pi.add_apply]; ring
        · ring
      exact hd.hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx; have h1 := hx.1.le; have h2 := hx.2.le
      have _hax : (1 / 2 : ℝ) ≤ x := by linarith
      have _hxb : x ≤ (1 : ℝ) := by linarith
      have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
      have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
      apply pos_of_bernstein_sum 2 (by norm_num) _hax _hxb
        (7 / 4 : ℝ) (5 : ℝ) ((6 : ℝ) * (x - (1 / 2 : ℝ)) * ((1 : ℝ) - x))
        (by norm_num) (by norm_num) (by positivity)
      ring
  have hlo : Seacrest_poly3 (754877666246 / 1000000000000 : ℝ) < 0 := by unfold Seacrest_poly3; norm_num
  have hhi : 0 < Seacrest_poly3 (754877666247 / 1000000000000 : ℝ) := by unfold Seacrest_poly3; norm_num
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq] at hlo; linarith [hspec.2]
    · linarith [hmono hspec.1 ⟨by norm_num, by norm_num⟩ hlt, hspec.2]
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt
    · rw [hEq] at hhi; linarith [hspec.2]
    · linarith [hmono ⟨by norm_num, by norm_num⟩ hspec.1 hlt, hspec.2]

/-- Seacrest polynomial $S_4(x) = x^4 + x^3 - 1$ (`arXiv:1808.06293v3`). -/
def Seacrest_poly4 (x : ℝ) : ℝ := x ^ 4 + x ^ 3 - 1
theorem Seacrest_poly4_existsUnique_root : ∃! r : ℝ, r ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ Seacrest_poly4 r = 0 := by
  apply existsUnique_root_of_strictMono (f' := fun x => (3 : ℝ) * x ^ 2 + (4 : ℝ) * x ^ 3)
    (by norm_num) (by unfold Seacrest_poly4; fun_prop)
  · intro x
    have h := (((hasDerivAt_const x (-1 : ℝ)).add ((hasDerivAt_pow 3 x).const_mul (1 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (1 : ℝ)))
    convert h using 1
    · ext t; unfold Seacrest_poly4; simp only [Pi.add_apply]; ring
    · ring
  · intro x h1 h2
    have _hax : (1 / 2 : ℝ) ≤ x := by linarith
    have _hxb : x ≤ (1 : ℝ) := by linarith
    have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
      (5 / 4 : ℝ) (7 : ℝ) ((27 / 4 : ℝ) * (x - (1 / 2 : ℝ)) * ((1 : ℝ) - x) ^ 2 + (12 : ℝ) * (x - (1 / 2 : ℝ)) ^ 2 * ((1 : ℝ) - x))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold Seacrest_poly4; norm_num
  · unfold Seacrest_poly4; norm_num
noncomputable def lambdaSea4 : ℝ := Classical.choose Seacrest_poly4_existsUnique_root
theorem lambdaSea4_bounds_12 : (819172513396 / 1000000000000 : ℝ) < lambdaSea4 ∧ lambdaSea4 < (819172513397 / 1000000000000 : ℝ) := by
  have hspec : lambdaSea4 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ Seacrest_poly4 lambdaSea4 = 0 := (Classical.choose_spec Seacrest_poly4_existsUnique_root).1
  have hmono : StrictMonoOn Seacrest_poly4 (Set.Icc (1 / 2 : ℝ) 1) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by unfold Seacrest_poly4; fun_prop)
    · intro x _
      have hd : HasDerivAt Seacrest_poly4 ((3 : ℝ) * x ^ 2 + (4 : ℝ) * x ^ 3) x := by
        have h := (((hasDerivAt_const x (-1 : ℝ)).add ((hasDerivAt_pow 3 x).const_mul (1 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (1 : ℝ)))
        convert h using 1
        · ext t; unfold Seacrest_poly4; simp only [Pi.add_apply]; ring
        · ring
      exact hd.hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx; have h1 := hx.1.le; have h2 := hx.2.le
      have _hax : (1 / 2 : ℝ) ≤ x := by linarith
      have _hxb : x ≤ (1 : ℝ) := by linarith
      have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
      have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
      apply pos_of_bernstein_sum 3 (by norm_num) _hax _hxb
        (5 / 4 : ℝ) (7 : ℝ) ((27 / 4 : ℝ) * (x - (1 / 2 : ℝ)) * ((1 : ℝ) - x) ^ 2 + (12 : ℝ) * (x - (1 / 2 : ℝ)) ^ 2 * ((1 : ℝ) - x))
        (by norm_num) (by norm_num) (by positivity)
      ring
  have hlo : Seacrest_poly4 (819172513396 / 1000000000000 : ℝ) < 0 := by unfold Seacrest_poly4; norm_num
  have hhi : 0 < Seacrest_poly4 (819172513397 / 1000000000000 : ℝ) := by unfold Seacrest_poly4; norm_num
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq] at hlo; linarith [hspec.2]
    · linarith [hmono hspec.1 ⟨by norm_num, by norm_num⟩ hlt, hspec.2]
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt
    · rw [hEq] at hhi; linarith [hspec.2]
    · linarith [hmono ⟨by norm_num, by norm_num⟩ hspec.1 hlt, hspec.2]

/-- Seacrest polynomial $S_5(x) = x^5 + x^4 - 1$ (`arXiv:1808.06293v3`). -/
def Seacrest_poly5 (x : ℝ) : ℝ := x ^ 5 + x ^ 4 - 1
theorem Seacrest_poly5_existsUnique_root : ∃! r : ℝ, r ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ Seacrest_poly5 r = 0 := by
  apply existsUnique_root_of_strictMono (f' := fun x => (4 : ℝ) * x ^ 3 + (5 : ℝ) * x ^ 4)
    (by norm_num) (by unfold Seacrest_poly5; fun_prop)
  · intro x
    have h := (((hasDerivAt_const x (-1 : ℝ)).add ((hasDerivAt_pow 4 x).const_mul (1 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (1 : ℝ)))
    convert h using 1
    · ext t; unfold Seacrest_poly5; simp only [Pi.add_apply]; ring
    · ring
  · intro x h1 h2
    have _hax : (1 / 2 : ℝ) ≤ x := by linarith
    have _hxb : x ≤ (1 : ℝ) := by linarith
    have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
    have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
    apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
      (13 / 16 : ℝ) (9 : ℝ) ((6 : ℝ) * (x - (1 / 2 : ℝ)) * ((1 : ℝ) - x) ^ 3 + (33 / 2 : ℝ) * (x - (1 / 2 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 2 + (20 : ℝ) * (x - (1 / 2 : ℝ)) ^ 3 * ((1 : ℝ) - x))
      (by norm_num) (by norm_num) (by positivity)
    ring
  · unfold Seacrest_poly5; norm_num
  · unfold Seacrest_poly5; norm_num
noncomputable def lambdaSea5 : ℝ := Classical.choose Seacrest_poly5_existsUnique_root
theorem lambdaSea5_bounds_12 : (856674883854 / 1000000000000 : ℝ) < lambdaSea5 ∧ lambdaSea5 < (856674883855 / 1000000000000 : ℝ) := by
  have hspec : lambdaSea5 ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ Seacrest_poly5 lambdaSea5 = 0 := (Classical.choose_spec Seacrest_poly5_existsUnique_root).1
  have hmono : StrictMonoOn Seacrest_poly5 (Set.Icc (1 / 2 : ℝ) 1) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) (by unfold Seacrest_poly5; fun_prop)
    · intro x _
      have hd : HasDerivAt Seacrest_poly5 ((4 : ℝ) * x ^ 3 + (5 : ℝ) * x ^ 4) x := by
        have h := (((hasDerivAt_const x (-1 : ℝ)).add ((hasDerivAt_pow 4 x).const_mul (1 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (1 : ℝ)))
        convert h using 1
        · ext t; unfold Seacrest_poly5; simp only [Pi.add_apply]; ring
        · ring
      exact hd.hasDerivWithinAt
    · intro x hx; rw [interior_Icc] at hx; have h1 := hx.1.le; have h2 := hx.2.le
      have _hax : (1 / 2 : ℝ) ≤ x := by linarith
      have _hxb : x ≤ (1 : ℝ) := by linarith
      have _hu : 0 ≤ x - (1 / 2 : ℝ) := sub_nonneg.mpr _hax
      have _hv : 0 ≤ (1 : ℝ) - x := sub_nonneg.mpr _hxb
      apply pos_of_bernstein_sum 4 (by norm_num) _hax _hxb
        (13 / 16 : ℝ) (9 : ℝ) ((6 : ℝ) * (x - (1 / 2 : ℝ)) * ((1 : ℝ) - x) ^ 3 + (33 / 2 : ℝ) * (x - (1 / 2 : ℝ)) ^ 2 * ((1 : ℝ) - x) ^ 2 + (20 : ℝ) * (x - (1 / 2 : ℝ)) ^ 3 * ((1 : ℝ) - x))
        (by norm_num) (by norm_num) (by positivity)
      ring
  have hlo : Seacrest_poly5 (856674883854 / 1000000000000 : ℝ) < 0 := by unfold Seacrest_poly5; norm_num
  have hhi : 0 < Seacrest_poly5 (856674883855 / 1000000000000 : ℝ) := by unfold Seacrest_poly5; norm_num
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [← hEq] at hlo; linarith [hspec.2]
    · linarith [hmono hspec.1 ⟨by norm_num, by norm_num⟩ hlt, hspec.2]
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hlt
    · rw [hEq] at hhi; linarith [hspec.2]
    · linarith [hmono ⟨by norm_num, by norm_num⟩ hspec.1 hlt, hspec.2]

/-- **Theorem 1.2 ($m = 3$ ordering):** $\max(\lambda_3^{\mathrm{LX}}, \gamma_{\mathrm{HP}}) < \gamma_3^* < \lambda_3^{\mathrm{Sea}}$. -/
theorem theorem12_m3_ordering :
    max lambdaLX3 gammaHP < gamma3Star ∧ gamma3Star < lambdaSea3 := by
  have hhp := gammaHP_bounds_12
  have hg3 := gamma3Star_bounds_12
  have hlx := lambdaLX3_bounds_12
  have hsea := lambdaSea3_bounds_12
  exact ⟨max_lt (by linarith) (by linarith), by linarith⟩

/-- **Theorem 1.2 ($m = 4$ ordering):** $\max(\lambda_4^{\mathrm{LX}}, \gamma_{\mathrm{HP}}) < \gamma_4^* < \lambda_4^{\mathrm{Sea}}$. -/
theorem theorem12_m4_ordering :
    max lambdaLX4 gammaHP < gamma4Star ∧ gamma4Star < lambdaSea4 := by
  have hhp := gammaHP_bounds_12
  have hg4 := gamma4Star_bounds_12
  have hlx := lambdaLX4_bounds_12
  have hsea := lambdaSea4_bounds_12
  exact ⟨max_lt (by linarith) (by linarith), by linarith⟩

/-- **Theorem 1.2 ($m = 5$ ordering):** $\max(\lambda_5^{\mathrm{LX}}, \gamma_{\mathrm{HP}}) < \gamma_5^* < \lambda_5^{\mathrm{Sea}}$. -/
theorem theorem12_m5_ordering :
    max lambdaLX5 gammaHP < gamma5Star ∧ gamma5Star < lambdaSea5 := by
  have hhp := gammaHP_bounds_12
  have hg5 := gamma5Star_bounds_12
  have hlx := lambdaLX5_bounds_12
  have hsea := lambdaSea5_bounds_12
  exact ⟨max_lt (by linarith) (by linarith), by linarith⟩

/-- **Theorem 1.2 ($m = 6$ Crossover):** Liang–Xu's cubic bound $\lambda_6^{\mathrm{LX}} = 0.727162398269\dots$
crosses strictly above $\gamma_5^* = 0.718379069817\dots$ (and $\gamma_3^*, \gamma_4^*$). -/
theorem theorem12_m6_crossover :
    gamma3Star < gamma4Star ∧ gamma4Star < gamma5Star ∧ gamma5Star < lambdaLX6 := by
  have hg3 := gamma3Star_bounds_12
  have hg4 := gamma4Star_bounds_12
  have hg5 := gamma5Star_bounds_12
  have hlx6 := lambdaLX6_bounds_12
  exact ⟨by linarith, by linarith, by linarith⟩

end SeymourSNC

end
