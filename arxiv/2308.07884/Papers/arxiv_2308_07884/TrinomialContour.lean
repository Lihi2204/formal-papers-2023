module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Grand Motzkin paths and
   $\{0,1,2\}$-trees -- a simple bijection", arXiv:2308.07884, https://arxiv.org/abs/2308.07884.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Papers.arxiv_2308_07884.TrinomialResidue
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.Contour.Cycle.HomologyCauchy

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Contour.Winding.Proximity

/-!
# Complex Analytic Generating Functions and Contour-Integral Extraction

This module formalizes the complex analytic generating functions $M(z)$, $Q(z)$, and $G(z)$ on
$\{z \in \mathbb{C} : \|z\| < 1/3\}$, Prodinger's substitution $z = v / (1 + v + v^2)$, the
Rouché winding-number theorem showing that $v = Q(r e^{i\theta})$ runs once around the origin on
a deformed closed curve for $0 < r < 1/6$, homology Cauchy deformation to $C(0, r)$, and both
complex contour-integral extraction chains from Section 3 of Helmut Prodinger, *"Grand Motzkin
paths and $\{0,1,2\}$-trees -- a simple bijection"* (`arXiv:2308.07884v1`), in Lean with standard
axioms.

## Main declarations

- `Papers.«arxiv-2308.07884».complexMotzkin`, `Papers.«arxiv-2308.07884».complexUnaryBinary`,
  `Papers.«arxiv-2308.07884».complexGrandMotzkin`, `Papers.«arxiv-2308.07884».complexSubst`,
  `Papers.«arxiv-2308.07884».deformedCircleCurve`: complex generating functions, rational
  substitution, and deformed $v$-contour $\gamma_v(\theta) = Q(r e^{i\theta})$.
- `Papers.«arxiv-2308.07884».windingNumber_deformedCircle_eq_one`,
  `Papers.«arxiv-2308.07884».integral_deformedCircle_eq_circleIntegral`: Rouché proximity
  proof that $\gamma_v$ winds once around $0$, and Cauchy contour invariance between $\gamma_v$
  and $C(0, r)$.
- `Papers.«arxiv-2308.07884».contour_chain_grandMotzkin`,
  `Papers.«arxiv-2308.07884».cauchy_integral_complexGrandMotzkin`,
  `Papers.«arxiv-2308.07884».contour_chain_unaryBinary_pow`: complete complex contour-integral
  extraction chains yielding $\binom{n, 3}{n}$ and
  $\binom{n - 1, 3}{n - j} - \binom{n - 1, 3}{n - j - 2}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.07884v1`):

- Section 3, lines 279--295: analytic identities $Q(z) = v$ and
  $(1 - 2z - 3z^2)^{-1/2} = (1 + v + v^2)/(1 - v^2)$, winding number $1$ of the deformed
  $v$-circle, and the two complex contour-integral extractions.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal PowerSeries Real Topology

namespace Papers.arxiv_2308_07884

/-! ### Complex analytic generating functions and contour-integral extraction -/

section ComplexContour

/-- Complex Motzkin generating function $M(z) = \sum_{n=0}^{\infty} M_n z^n$, convergent on the open
disk $\{z \in \mathbb{C} : \|z\| < 1/3\}$. -/
noncomputable def complexMotzkin (z : ℂ) : ℂ :=
  ∑' n : ℕ, (Nat.motzkin n : ℂ) * z ^ n

/-- Complex $\{0, 1, 2\}$-tree generating function $Q(z) = \sum_{n=0}^{\infty} M_n z^{n+1}$. -/
noncomputable def complexUnaryBinary (z : ℂ) : ℂ :=
  ∑' n : ℕ, (PowerSeries.coeff n (unaryBinaryTreeSeries ℂ)) * z ^ n

/-- Complex Grand Motzkin generating function $G(z) = \sum_{n=0}^{\infty} [X^n] G_{\mathbb{C}}(X)
\, z^n$, satisfying $G(z) = (1 - 2z - 3z^2)^{-1/2}$ on $\{z \in \mathbb{C} : \|z\| < 1/3\}$. -/
noncomputable def complexGrandMotzkin (z : ℂ) : ℂ :=
  ∑' n : ℕ, (PowerSeries.coeff n (grandMotzkinSeries ℂ)) * z ^ n

/-- Prodinger's complex rational substitution $z(v) = \frac{v}{1 + v + v^2}$. -/
noncomputable def complexSubst (v : ℂ) : ℂ :=
  v / (1 + v + v ^ 2)

/-- Deformed complex contour $\gamma_v(\theta) = Q(r e^{i\theta})$ traversed as $z = r e^{i\theta}$
runs counterclockwise once around the origin. -/
noncomputable def deformedCircleCurve (r : ℝ) (θ : ℝ) : ℂ :=
  complexUnaryBinary (circleMap 0 r θ)

/-- Canonical `FormalMultilinearSeries` associated to a complex formal power series `F : ℂ⟦X⟧`.
-/
noncomputable def powerSeriesMultilinear (F : ℂ⟦X⟧) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n F)

private theorem le_radius_powerSeriesMultilinear_three {F : ℂ⟦X⟧} {C : ℝ}
    (hC : ∀ n : ℕ, ‖PowerSeries.coeff n F‖ ≤ C * (3 : ℝ) ^ n) :
    ((1 / 3 : ℝ≥0) : ℝ≥0∞) ≤ (powerSeriesMultilinear F).radius := by
  refine (powerSeriesMultilinear F).le_radius_of_bound C fun n ↦ ?_
  rw [powerSeriesMultilinear, FormalMultilinearSeries.ofScalars_norm]
  have h13 : ((1 / 3 : ℝ≥0) : ℝ) = (1 / 3 : ℝ) := by norm_num
  rw [h13]
  calc
    ‖PowerSeries.coeff n F‖ * (1 / 3 : ℝ) ^ n
      ≤ (C * (3 : ℝ) ^ n) * (1 / 3 : ℝ) ^ n := by
        exact mul_le_mul_of_nonneg_right (hC n) (by positivity)
    _ = C * ((3 : ℝ) * (1 / 3 : ℝ)) ^ n := by rw [mul_assoc, ← mul_pow]
    _ = C := by norm_num

private theorem hasFPowerSeriesOnBall_tsum_of_bound {F : ℂ⟦X⟧} {C : ℝ}
    (hC : ∀ n : ℕ, ‖PowerSeries.coeff n F‖ ≤ C * (3 : ℝ) ^ n) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' n : ℕ, PowerSeries.coeff n F * z ^ n)
      (powerSeriesMultilinear F) 0 ((1 / 3 : ℝ≥0) : ℝ≥0∞) where
  r_le := le_radius_powerSeriesMultilinear_three hC
  r_pos := by norm_num
  hasSum {z} hz := by
    have hsum := (powerSeriesMultilinear F).hasSum
      (Metric.eball_subset_eball (le_radius_powerSeriesMultilinear_three hC) hz)
    have hsum_eq : (powerSeriesMultilinear F).sum z =
        ∑' n : ℕ, PowerSeries.coeff n F * z ^ n := by
      simp only [powerSeriesMultilinear, FormalMultilinearSeries.sum]
      refine tsum_congr fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
    simpa [zero_add, hsum_eq] using hsum

private theorem summable_norm_coeff_mul_pow {F : ℂ⟦X⟧} {C : ℝ}
    (hC : ∀ n : ℕ, ‖PowerSeries.coeff n F‖ ≤ C * (3 : ℝ) ^ n) {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n F * z ^ n‖) := by
  have h3z : 3 * ‖z‖ < 1 := by linarith
  have h3z0 : 0 ≤ 3 * ‖z‖ := by positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one h3z0 h3z).mul_left C)
  rw [norm_mul, norm_pow]
  calc
    ‖PowerSeries.coeff n F‖ * ‖z‖ ^ n ≤ (C * (3 : ℝ) ^ n) * ‖z‖ ^ n :=
      mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (norm_nonneg z) n)
    _ = C * (3 * ‖z‖) ^ n := by rw [mul_assoc, ← mul_pow]

private theorem tsum_powerSeries_mul {F G : ℂ⟦X⟧} {CF CG : ℝ}
    (hCF : ∀ n : ℕ, ‖PowerSeries.coeff n F‖ ≤ CF * (3 : ℝ) ^ n)
    (hCG : ∀ n : ℕ, ‖PowerSeries.coeff n G‖ ≤ CG * (3 : ℝ) ^ n) {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    (∑' n : ℕ, PowerSeries.coeff n (F * G) * z ^ n) =
      (∑' n : ℕ, PowerSeries.coeff n F * z ^ n) *
        (∑' n : ℕ, PowerSeries.coeff n G * z ^ n) := by
  have hsF := summable_norm_coeff_mul_pow hCF hz
  have hsG := summable_norm_coeff_mul_pow hCG hz
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsF hsG]
  refine tsum_congr fun n ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  have hsum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
  rw [← hsum, pow_add]
  ring

private theorem norm_coeff_motzkinSeries_le (n : ℕ) :
    ‖PowerSeries.coeff n (PowerSeries.motzkinSeries ℂ)‖ ≤ 1 * (3 : ℝ) ^ n := by
  rw [PowerSeries.coeff_motzkinSeries, Complex.norm_natCast, one_mul]
  exact_mod_cast Nat.motzkin_le_three_pow n

private theorem norm_coeff_unaryBinary_le (n : ℕ) :
    ‖PowerSeries.coeff n (unaryBinaryTreeSeries ℂ)‖ ≤ 1 * (3 : ℝ) ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_unaryBinaryTreeSeries, Complex.norm_natCast, one_mul, pow_succ]
    calc
      (Nat.motzkin m : ℝ) ≤ (3 : ℝ) ^ m := by exact_mod_cast Nat.motzkin_le_three_pow m
      _ ≤ (3 : ℝ) ^ m * 3 := by linarith [pow_pos (by norm_num : (0 : ℝ) < 3) m]

private theorem norm_coeff_grandMotzkin_le (n : ℕ) :
    ‖PowerSeries.coeff n (grandMotzkinSeries ℂ)‖ ≤ 1 * (3 : ℝ) ^ n := by
  rw [coeff_grandMotzkinSeries_eq_centralTrinomial, Complex.norm_natCast, one_mul]
  exact_mod_cast Nat.centralTrinomial_le_three_pow n

private theorem eball_one_third_eq :
    Metric.eball (0 : ℂ) ((1 / 3 : ℝ≥0) : ℝ≥0∞) = Metric.ball (0 : ℂ) (1 / 3) := by
  ext z
  simp only [Metric.mem_eball, Metric.mem_ball, edist_zero_right, dist_zero_right, ← coe_nnNorm]
  constructor
  · intro h
    have h' : (‖z‖₊ : ℝ) < ((1 / 3 : ℝ≥0) : ℝ) := by
      exact_mod_cast (ENNReal.coe_lt_coe.mp h)
    simpa [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using h'
  · intro h
    have h' : (‖z‖₊ : ℝ≥0) < (1 / 3 : ℝ≥0) := by
      rw [← NNReal.coe_lt_coe]
      simpa using h
    exact ENNReal.coe_lt_coe.mpr h'

/-- `complexMotzkin` admits its canonical formal power series on the open ball of radius $1/3$. -/
theorem hasFPowerSeriesOnBall_complexMotzkin :
    HasFPowerSeriesOnBall complexMotzkin (powerSeriesMultilinear (PowerSeries.motzkinSeries ℂ)) 0
      ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
  convert hasFPowerSeriesOnBall_tsum_of_bound norm_coeff_motzkinSeries_le using 1
  ext z
  simp [complexMotzkin]

/-- `complexUnaryBinary` admits its canonical formal power series on the open ball of radius
$1/3$. -/
theorem hasFPowerSeriesOnBall_complexUnaryBinary :
    HasFPowerSeriesOnBall complexUnaryBinary (powerSeriesMultilinear (unaryBinaryTreeSeries ℂ)) 0
      ((1 / 3 : ℝ≥0) : ℝ≥0∞) :=
  hasFPowerSeriesOnBall_tsum_of_bound norm_coeff_unaryBinary_le

/-- `complexGrandMotzkin` admits its canonical formal power series on the open ball of radius
$1/3$. -/
theorem hasFPowerSeriesOnBall_complexGrandMotzkin :
    HasFPowerSeriesOnBall complexGrandMotzkin (powerSeriesMultilinear (grandMotzkinSeries ℂ)) 0
      ((1 / 3 : ℝ≥0) : ℝ≥0∞) :=
  hasFPowerSeriesOnBall_tsum_of_bound norm_coeff_grandMotzkin_le

/-- `complexMotzkin` is complex-differentiable on $\{z \in \mathbb{C} : \|z\| < 1/3\}$. -/
theorem differentiableOn_complexMotzkin :
    DifferentiableOn ℂ complexMotzkin (Metric.ball 0 (1 / 3)) := by
  rw [← eball_one_third_eq]
  exact hasFPowerSeriesOnBall_complexMotzkin.analyticOnNhd.differentiableOn

/-- `complexUnaryBinary` is complex-differentiable on $\{z \in \mathbb{C} : \|z\| < 1/3\}$. -/
theorem differentiableOn_complexUnaryBinary :
    DifferentiableOn ℂ complexUnaryBinary (Metric.ball 0 (1 / 3)) := by
  rw [← eball_one_third_eq]
  exact hasFPowerSeriesOnBall_complexUnaryBinary.analyticOnNhd.differentiableOn

/-- `complexGrandMotzkin` is complex-differentiable on $\{z \in \mathbb{C} : \|z\| < 1/3\}$. -/
theorem differentiableOn_complexGrandMotzkin :
    DifferentiableOn ℂ complexGrandMotzkin (Metric.ball 0 (1 / 3)) := by
  rw [← eball_one_third_eq]
  exact hasFPowerSeriesOnBall_complexGrandMotzkin.analyticOnNhd.differentiableOn

/-- At $z = 0$, $Q(0) = 0$. -/
@[simp]
theorem complexUnaryBinary_zero : complexUnaryBinary 0 = 0 := by
  rw [complexUnaryBinary, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- At $z = 0$, $G(0) = 1$. -/
@[simp]
theorem complexGrandMotzkin_zero : complexGrandMotzkin 0 = 1 := by
  rw [complexGrandMotzkin, tsum_eq_single 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · intro n hn
    simp [zero_pow hn]

/-- For every $z \in \mathbb{C}$, $Q(z) = z M(z)$. -/
theorem complexUnaryBinary_eq_mul_complexMotzkin (z : ℂ) :
    complexUnaryBinary z = z * complexMotzkin z := by
  rw [complexUnaryBinary, complexMotzkin, ← tsum_mul_left]
  by_cases hs : Summable (fun n : ℕ ↦ PowerSeries.coeff n (unaryBinaryTreeSeries ℂ) * z ^ n)
  · rw [hs.tsum_eq_zero_add, coeff_zero_unaryBinaryTreeSeries, zero_mul, zero_add]
    refine tsum_congr fun n ↦ ?_
    rw [coeff_succ_unaryBinaryTreeSeries, pow_succ']
    ring
  · have hs' : ¬Summable (fun n : ℕ ↦ z * ((Nat.motzkin n : ℂ) * z ^ n)) := by
      intro h
      apply hs
      rw [← summable_nat_add_iff 1]
      refine h.congr fun n ↦ ?_
      rw [coeff_succ_unaryBinaryTreeSeries, pow_succ']
      ring
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs']

/-- On $\{z \in \mathbb{C} : \|z\| < 1/3\}$, $1 + Q(z) + Q(z)^2 = M(z)$. -/
theorem one_add_complexUnaryBinary_add_sq {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    1 + complexUnaryBinary z + complexUnaryBinary z ^ 2 = complexMotzkin z := by
  have hsQ := (summable_norm_coeff_mul_pow norm_coeff_unaryBinary_le hz).of_norm
  have hQ2 : complexUnaryBinary z ^ 2 =
      ∑' n : ℕ, PowerSeries.coeff n (unaryBinaryTreeSeries ℂ ^ 2) * z ^ n := by
    rw [sq, complexUnaryBinary, ← tsum_powerSeries_mul
      norm_coeff_unaryBinary_le norm_coeff_unaryBinary_le hz, ← sq]
  have h1 : (1 : ℂ) = ∑' n : ℕ, PowerSeries.coeff n (1 : ℂ⟦X⟧) * z ^ n := by
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [PowerSeries.coeff_one, hn]
  have hs1 : Summable (fun n : ℕ ↦ PowerSeries.coeff n (1 : ℂ⟦X⟧) * z ^ n) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn
      simp [PowerSeries.coeff_one, hn]
  have hsQ2 : Summable (fun n : ℕ ↦
      PowerSeries.coeff n (unaryBinaryTreeSeries ℂ ^ 2) * z ^ n) := by
    have hnormQ2 : ∀ n : ℕ, ‖PowerSeries.coeff n (unaryBinaryTreeSeries ℂ ^ 2)‖ ≤
        1 * (3 : ℝ) ^ n := by
      intro n
      have heq := congrArg (PowerSeries.coeff n) (one_add_unaryBinaryTreeSeries_add_sq ℂ)
      have hsub : PowerSeries.coeff n (unaryBinaryTreeSeries ℂ ^ 2) =
          PowerSeries.coeff n (PowerSeries.motzkinSeries ℂ) -
            PowerSeries.coeff n (1 : ℂ⟦X⟧) -
            PowerSeries.coeff n (unaryBinaryTreeSeries ℂ) := by
        simp only [map_add] at heq
        rw [← heq]
        ring
      cases n with
      | zero => simp [hsub]
      | succ m =>
        have hm1 : PowerSeries.coeff (m + 1) (PowerSeries.motzkinSeries ℂ) -
            PowerSeries.coeff (m + 1) (1 : ℂ⟦X⟧) -
            PowerSeries.coeff (m + 1) (unaryBinaryTreeSeries ℂ) =
            ((Nat.motzkin (m + 1) : ℂ) - (Nat.motzkin m : ℂ)) := by
          simp [PowerSeries.coeff_one]
        have hle_m : Nat.motzkin m ≤ Nat.motzkin (m + 1) := Nat.motzkin_le_succ m
        have hcast : ((Nat.motzkin (m + 1) : ℂ) - (Nat.motzkin m : ℂ)) =
            ((Nat.motzkin (m + 1) - Nat.motzkin m : ℕ) : ℂ) := by
          rw [Nat.cast_sub hle_m]
        rw [hsub, hm1, hcast, Complex.norm_natCast, one_mul]
        calc
          ((Nat.motzkin (m + 1) - Nat.motzkin m : ℕ) : ℝ)
            ≤ (Nat.motzkin (m + 1) : ℝ) := by exact_mod_cast Nat.sub_le _ _
          _ ≤ (3 : ℝ) ^ (m + 1) := by exact_mod_cast Nat.motzkin_le_three_pow (m + 1)
    exact (summable_norm_coeff_mul_pow hnormQ2 hz).of_norm
  rw [hQ2]
  conv_lhs =>
    arg 1
    arg 1
    rw [h1]
  conv_lhs =>
    arg 1
    arg 2
    rw [complexUnaryBinary]
  rw [← hs1.tsum_add hsQ, ← (hs1.add hsQ).tsum_add hsQ2]
  calc
    (∑' n : ℕ, (PowerSeries.coeff n (1 : ℂ⟦X⟧) * z ^ n +
        PowerSeries.coeff n (unaryBinaryTreeSeries ℂ) * z ^ n +
        PowerSeries.coeff n (unaryBinaryTreeSeries ℂ ^ 2) * z ^ n))
      = ∑' n : ℕ, PowerSeries.coeff n
          (1 + unaryBinaryTreeSeries ℂ + unaryBinaryTreeSeries ℂ ^ 2) * z ^ n := by
        refine tsum_congr fun n ↦ ?_
        simp only [map_add]
        ring
    _ = complexMotzkin z := by
        rw [one_add_unaryBinaryTreeSeries_add_sq]
        simp [complexMotzkin]

/-- Complex functional equation $Q(z) = z + z Q(z) + z Q(z)^2$ on $\{z \in \mathbb{C} :
\|z\| < 1/3\}$. -/
theorem complexUnaryBinary_eq {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    complexUnaryBinary z = z + z * complexUnaryBinary z + z * complexUnaryBinary z ^ 2 := by
  have h1 := complexUnaryBinary_eq_mul_complexMotzkin z
  have h2 := one_add_complexUnaryBinary_add_sq hz
  calc
    complexUnaryBinary z = z * complexMotzkin z := h1
    _ = z * (1 + complexUnaryBinary z + complexUnaryBinary z ^ 2) := by rw [← h2]
    _ = z + z * complexUnaryBinary z + z * complexUnaryBinary z ^ 2 := by ring

/-- On $\{z \in \mathbb{C} : \|z\| < 1/3\}$, $1 + Q(z) + Q(z)^2 \ne 0$. -/
theorem one_add_complexUnaryBinary_add_sq_ne_zero {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    1 + complexUnaryBinary z + complexUnaryBinary z ^ 2 ≠ 0 := by
  intro h0
  have hv : complexUnaryBinary z = 0 := by
    have hQ := complexUnaryBinary_eq hz
    calc
      complexUnaryBinary z = z + z * complexUnaryBinary z + z * complexUnaryBinary z ^ 2 := hQ
      _ = z * (1 + complexUnaryBinary z + complexUnaryBinary z ^ 2) := by ring
      _ = 0 := by rw [h0, mul_zero]
  rw [hv] at h0
  norm_num at h0

/-- On $\{z \in \mathbb{C} : \|z\| < 1/3\}$, Prodinger's rational map $z(v) = v / (1 + v + v^2)$
inverts $Q(z)$: `complexSubst (complexUnaryBinary z) = z`. -/
theorem complexSubst_complexUnaryBinary {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    complexSubst (complexUnaryBinary z) = z := by
  have hne := one_add_complexUnaryBinary_add_sq_ne_zero hz
  rw [complexSubst, div_eq_iff hne]
  have hQ := complexUnaryBinary_eq hz
  calc
    complexUnaryBinary z = z + z * complexUnaryBinary z + z * complexUnaryBinary z ^ 2 := hQ
    _ = z * (1 + complexUnaryBinary z + complexUnaryBinary z ^ 2) := by ring

/-- Complex discriminant relation $(1 - 2z - 3z^2) G(z)^2 = 1$ on $\{z \in \mathbb{C} :
\|z\| < 1/3\}$. -/
theorem complexGrandMotzkin_sq_mul_discriminant {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    (1 - 2 * z - 3 * z ^ 2) * complexGrandMotzkin z ^ 2 = 1 := by
  have hsG : Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (grandMotzkinSeries ℂ) * z ^ n‖) :=
    summable_norm_coeff_mul_pow norm_coeff_grandMotzkin_le hz
  have hG2_sum : Summable (fun n : ℕ ↦
      ‖PowerSeries.coeff n (grandMotzkinSeries ℂ ^ 2) * z ^ n‖) := by
    have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm hsG hsG
    refine h1.congr fun n ↦ ?_
    congr 1
    rw [sq, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hkl
    rw [← hsum, pow_add]
    ring
  have hG2_eq : complexGrandMotzkin z ^ 2 =
      ∑' n : ℕ, PowerSeries.coeff n (grandMotzkinSeries ℂ ^ 2) * z ^ n := by
    rw [complexGrandMotzkin, sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsG hsG]
    refine tsum_congr fun n ↦ ?_
    rw [sq, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hkl
    rw [← hsum, pow_add]
    ring
  have hD_sum : Summable (fun n : ℕ ↦
      ‖PowerSeries.coeff n (PowerSeries.motzkinDiscriminant ℂ) * z ^ n‖) :=
    summable_of_ne_finset_zero (s := {0, 1, 2}) fun n hn ↦ by
      rcases n with _ | _ | _ | m
      · simp at hn
      · simp at hn
      · simp at hn
      · simp
  have hD_eq : (1 - 2 * z - 3 * z ^ 2) =
      ∑' n : ℕ, PowerSeries.coeff n (PowerSeries.motzkinDiscriminant ℂ) * z ^ n := by
    rw [tsum_eq_sum (s := ({0, 1, 2} : Finset ℕ))]
    · simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
      have hc0 : PowerSeries.coeff 0 (PowerSeries.motzkinDiscriminant ℂ) = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_motzkinDiscriminant]
      rw [hc0, PowerSeries.coeff_one_motzkinDiscriminant, PowerSeries.coeff_two_motzkinDiscriminant]
      ring
    · intro n hn
      rcases n with _ | _ | _ | m
      · simp at hn
      · simp at hn
      · simp at hn
      · simp
  rw [hD_eq, hG2_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hD_sum hG2_sum]
  calc
    (∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n,
        (PowerSeries.coeff kl.1 (PowerSeries.motzkinDiscriminant ℂ) * z ^ kl.1) *
          (PowerSeries.coeff kl.2 (grandMotzkinSeries ℂ ^ 2) * z ^ kl.2))
      = ∑' n : ℕ, PowerSeries.coeff n
          (PowerSeries.motzkinDiscriminant ℂ * grandMotzkinSeries ℂ ^ 2) * z ^ n := by
        refine tsum_congr fun n ↦ ?_
        rw [PowerSeries.coeff_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun kl hkl ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hkl
        rw [← hsum, pow_add]
        ring
    _ = ∑' n : ℕ, PowerSeries.coeff n (1 : ℂ⟦X⟧) * z ^ n := by
        rw [motzkinDiscriminant_mul_grandMotzkinSeries_sq]
    _ = 1 := by
        rw [tsum_eq_single 0]
        · simp
        · intro n hn
          simp [PowerSeries.coeff_one, hn]

/-- On $\{z \in \mathbb{C} : \|z\| < 1/3\}$, $(1 - Q(z)^2) G(z) = M(z)$. -/
theorem one_sub_sq_mul_complexGrandMotzkin {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    (1 - complexUnaryBinary z ^ 2) * complexGrandMotzkin z = complexMotzkin z := by
  have hsQ := summable_norm_coeff_mul_pow norm_coeff_unaryBinary_le hz
  have hsG := summable_norm_coeff_mul_pow norm_coeff_grandMotzkin_le hz
  have hQ2_sum : Summable (fun n : ℕ ↦
      ‖PowerSeries.coeff n (unaryBinaryTreeSeries ℂ ^ 2) * z ^ n‖) := by
    have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm hsQ hsQ
    refine h1.congr fun n ↦ ?_
    congr 1
    rw [sq, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hkl
    rw [← hsum, pow_add]
    ring
  have h1_sum : Summable (fun n : ℕ ↦ ‖PowerSeries.coeff n (1 : ℂ⟦X⟧) * z ^ n‖) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn
      simp [PowerSeries.coeff_one, hn]
  have hU_sum : Summable (fun n : ℕ ↦
      ‖PowerSeries.coeff n (1 - unaryBinaryTreeSeries ℂ ^ 2) * z ^ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (h1_sum.add hQ2_sum)
    rw [map_sub, sub_mul]
    exact norm_sub_le _ _
  have hU_eq : 1 - complexUnaryBinary z ^ 2 =
      ∑' n : ℕ, PowerSeries.coeff n (1 - unaryBinaryTreeSeries ℂ ^ 2) * z ^ n := by
    have hQ2_eq : complexUnaryBinary z ^ 2 =
        ∑' n : ℕ, PowerSeries.coeff n (unaryBinaryTreeSeries ℂ ^ 2) * z ^ n := by
      rw [sq, complexUnaryBinary, ← tsum_powerSeries_mul
        norm_coeff_unaryBinary_le norm_coeff_unaryBinary_le hz]
      simp_rw [sq]
    have h1_eq : (1 : ℂ) = ∑' n : ℕ, PowerSeries.coeff n (1 : ℂ⟦X⟧) * z ^ n := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        simp [PowerSeries.coeff_one, hn]
    rw [h1_eq, hQ2_eq, ← h1_sum.of_norm.tsum_sub hQ2_sum.of_norm]
    refine tsum_congr fun n ↦ ?_
    rw [map_sub, sub_mul]
  rw [hU_eq, complexGrandMotzkin,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hU_sum hsG]
  calc
    (∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n,
        (PowerSeries.coeff kl.1 (1 - unaryBinaryTreeSeries ℂ ^ 2) * z ^ kl.1) *
          (PowerSeries.coeff kl.2 (grandMotzkinSeries ℂ) * z ^ kl.2))
      = ∑' n : ℕ, PowerSeries.coeff n
          ((1 - unaryBinaryTreeSeries ℂ ^ 2) * grandMotzkinSeries ℂ) * z ^ n := by
        refine tsum_congr fun n ↦ ?_
        rw [PowerSeries.coeff_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun kl hkl ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hkl
        rw [← hsum, pow_add]
        ring
    _ = complexMotzkin z := by
        rw [one_sub_sq_mul_grandMotzkinSeries]
        simp [complexMotzkin]

/-- On $\{z \in \mathbb{C} : \|z\| < 1/6\}$, $\|Q(z) - z\| \le \frac{3 \|z\|^2}{1 - 3 \|z\|}$. -/
theorem norm_complexUnaryBinary_sub_self_le {z : ℂ} (hz : ‖z‖ < 1 / 6) :
    ‖complexUnaryBinary z - z‖ ≤ 3 * ‖z‖ ^ 2 / (1 - 3 * ‖z‖) := by
  have hz3 : ‖z‖ < 1 / 3 := by linarith
  have hs := (summable_norm_coeff_mul_pow norm_coeff_unaryBinary_le hz3).of_norm
  have hsplit : complexUnaryBinary z - z =
      ∑' n : ℕ, (Nat.motzkin (n + 1) : ℂ) * z ^ (n + 2) := by
    have hs1 := (summable_nat_add_iff 1).mpr hs
    have h0 := hs.tsum_eq_zero_add
    have h1 := hs1.tsum_eq_zero_add
    rw [complexUnaryBinary, h0, h1]
    simp only [coeff_zero_unaryBinaryTreeSeries, zero_mul, zero_add,
      coeff_succ_unaryBinaryTreeSeries, Nat.motzkin_zero, Nat.cast_one, pow_one, one_mul,
      add_sub_cancel_left]
  have h3z : 3 * ‖z‖ < 1 := by linarith
  have h3z0 : 0 ≤ 3 * ‖z‖ := by positivity
  have hgeom : HasSum (fun n : ℕ ↦ (3 * ‖z‖ ^ 2) * (3 * ‖z‖) ^ n)
      (3 * ‖z‖ ^ 2 / (1 - 3 * ‖z‖)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one h3z0 h3z).mul_left (3 * ‖z‖ ^ 2)
  have hsum_tail : HasSum (fun n : ℕ ↦ (Nat.motzkin (n + 1) : ℂ) * z ^ (n + 2))
      (complexUnaryBinary z - z) := by
    rw [hsplit]
    have h2s : Summable (fun n : ℕ ↦ (Nat.motzkin (n + 1) : ℂ) * z ^ (n + 2)) := by
      refine ((summable_nat_add_iff 2).mpr hs).congr fun n ↦ ?_
      rw [show n + 2 = n + 1 + 1 from rfl, coeff_succ_unaryBinaryTreeSeries]
    exact h2s.hasSum
  refine hsum_tail.norm_le_of_bounded hgeom fun n ↦ ?_
  rw [norm_mul, Complex.norm_natCast, norm_pow]
  calc
    (Nat.motzkin (n + 1) : ℝ) * ‖z‖ ^ (n + 2)
      ≤ (3 : ℝ) ^ (n + 1) * ‖z‖ ^ (n + 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.motzkin_le_three_pow (n + 1))
          (pow_nonneg (norm_nonneg z) _)
    _ = 3 * ‖z‖ ^ 2 * (3 * ‖z‖) ^ n := by
        rw [pow_succ, pow_succ, pow_succ, mul_pow]
        ring

/-- Rouché proximity inequality: for every nonzero $z \in \mathbb{C}$ with $\|z\| < 1/6$,
$\|Q(z) - z\| < \|z\|$, and hence $Q(z) \ne 0$ and $\|Q(z)\| < 2 \|z\| < 1/3$. -/
theorem norm_complexUnaryBinary_sub_lt_norm {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1 / 6) :
    ‖complexUnaryBinary z - z‖ < ‖z‖ := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hden : 0 < 1 - 3 * ‖z‖ := by linarith
  calc
    ‖complexUnaryBinary z - z‖ ≤ 3 * ‖z‖ ^ 2 / (1 - 3 * ‖z‖) :=
      norm_complexUnaryBinary_sub_self_le hz
    _ < ‖z‖ := by
      rw [div_lt_iff₀ hden]
      nlinarith

/-- On $0 < \|z\| < 1/6$, $Q(z) \ne 0$. -/
theorem complexUnaryBinary_ne_zero {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1 / 6) :
    complexUnaryBinary z ≠ 0 := by
  intro hQ
  have hlt := norm_complexUnaryBinary_sub_lt_norm hz0 hz
  rw [hQ, zero_sub, norm_neg] at hlt
  exact lt_irrefl _ hlt

/-- On $\|z\| < 1/6$, $\|Q(z)\| < 1$, so $1 - Q(z)^2 \ne 0$. -/
theorem one_sub_complexUnaryBinary_sq_ne_zero {z : ℂ} (hz : ‖z‖ < 1 / 6) :
    1 - complexUnaryBinary z ^ 2 ≠ 0 := by
  have hlt1 : ‖complexUnaryBinary z‖ < 1 := by
    by_cases hz0 : z = 0
    · subst hz0
      simp
    · have hlt := norm_complexUnaryBinary_sub_lt_norm hz0 hz
      have htri : ‖complexUnaryBinary z‖ ≤ ‖complexUnaryBinary z - z‖ + ‖z‖ := by
        simpa using norm_add_le (complexUnaryBinary z - z) z
      linarith
  intro h0
  have hsq : complexUnaryBinary z ^ 2 = 1 := (sub_eq_zero.mp h0).symm
  have hnorm : ‖complexUnaryBinary z ^ 2‖ = 1 := by rw [hsq, norm_one]
  rw [norm_pow] at hnorm
  nlinarith [norm_nonneg (complexUnaryBinary z)]

/-- Analytic Prodinger transformation on $\{z \in \mathbb{C} : \|z\| < 1/6\}$:
$G(z) = \frac{1 + Q(z) + Q(z)^2}{1 - Q(z)^2}$. -/
theorem complexGrandMotzkin_eq_div_unaryBinary {z : ℂ} (hz : ‖z‖ < 1 / 6) :
    complexGrandMotzkin z =
      (1 + complexUnaryBinary z + complexUnaryBinary z ^ 2) /
        (1 - complexUnaryBinary z ^ 2) := by
  have hz3 : ‖z‖ < 1 / 3 := by linarith
  have hne := one_sub_complexUnaryBinary_sq_ne_zero hz
  rw [eq_div_iff hne, mul_comm, one_sub_sq_mul_complexGrandMotzkin hz3,
    one_add_complexUnaryBinary_add_sq hz3]

/-- Complex derivative of `complexSubst` away from the roots of $1 + v + v^2$:
$\mathrm{HasDerivAt}\; z(v) = \frac{1 - v^2}{(1 + v + v^2)^2}$. -/
theorem hasDerivAt_complexSubst {v : ℂ} (hv : 1 + v + v ^ 2 ≠ 0) :
    HasDerivAt complexSubst ((1 - v ^ 2) / (1 + v + v ^ 2) ^ 2) v := by
  have hnum : HasDerivAt (fun w : ℂ ↦ w) 1 v := hasDerivAt_id v
  have hden : HasDerivAt (fun w : ℂ ↦ 1 + w + w ^ 2) (1 + 2 * v) v := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) + w) (0 + 1) v :=
      (hasDerivAt_const v (1 : ℂ)).add (hasDerivAt_id v)
    have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (((2 : ℕ) : ℂ) * v ^ (2 - 1)) v :=
      hasDerivAt_pow 2 v
    have h3 : HasDerivAt (fun w : ℂ ↦ 1 + w + w ^ 2) ((0 + 1) + ((2 : ℕ) : ℂ) * v ^ (2 - 1)) v :=
      h1.add h2
    convert h3 using 1
    simp [pow_one]
  exact (hnum.div hden hv).congr_deriv (by ring)

/-- Inverse derivative relation on $\{z \in \mathbb{C} : \|z\| < 1/3\}$:
$Q'(z) \cdot \frac{1 - Q(z)^2}{(1 + Q(z) + Q(z)^2)^2} = 1$. -/
theorem deriv_complexUnaryBinary_mul_subst_deriv {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    deriv complexUnaryBinary z *
        ((1 - complexUnaryBinary z ^ 2) /
          (1 + complexUnaryBinary z + complexUnaryBinary z ^ 2) ^ 2) = 1 := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) (1 / 3) := by simpa using hz
  have hdiffQ : DifferentiableAt ℂ complexUnaryBinary z :=
    differentiableOn_complexUnaryBinary.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)
  have hQderiv : HasDerivAt complexUnaryBinary (deriv complexUnaryBinary z) z :=
    hdiffQ.hasDerivAt
  have hv_ne := one_add_complexUnaryBinary_add_sq_ne_zero hz
  have hcomp : HasDerivAt (complexSubst ∘ complexUnaryBinary)
      (((1 - complexUnaryBinary z ^ 2) /
          (1 + complexUnaryBinary z + complexUnaryBinary z ^ 2) ^ 2) *
        deriv complexUnaryBinary z) z :=
    (hasDerivAt_complexSubst hv_ne).comp z hQderiv
  have hev : (complexSubst ∘ complexUnaryBinary) =ᶠ[𝓝 z] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with w hw
    exact complexSubst_complexUnaryBinary (by simpa using hw)
  have hid : HasDerivAt (complexSubst ∘ complexUnaryBinary) 1 z :=
    (hasDerivAt_id z).congr_of_eventuallyEq hev
  rw [mul_comm]
  exact hcomp.unique hid

/-- For $0 < r < 1/3$, `deformedCircleCurve r` is closed on $[0, 2\pi]$. -/
theorem deformedCircleCurve_closed (r : ℝ) :
    deformedCircleCurve r 0 = deformedCircleCurve r (2 * Real.pi) := by
  have hcirc : circleMap (0 : ℂ) r 0 = circleMap 0 r (2 * Real.pi) := by
    simp [circleMap]
  rw [deformedCircleCurve, deformedCircleCurve, hcirc]

/-- For $0 < r < 1/3$, `deformedCircleCurve r` is smooth (hence piecewise $C^1$) on $[0, 2\pi]$. -/
theorem isPiecewiseC1On_deformedCircleCurve {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 3) :
    TauCeti.IsPiecewiseC1On (deformedCircleCurve r) 0 (2 * Real.pi) := by
  apply TauCeti.IsPiecewiseC1On.of_contDiffOn
  have hQ_smooth : ContDiffOn ℝ 1 complexUnaryBinary (Metric.ball 0 (1 / 3)) :=
    ((differentiableOn_complexUnaryBinary.contDiffOn
      Metric.isOpen_ball).restrict_scalars ℝ).of_le le_top
  have hcirc_smooth : ContDiffOn ℝ 1 (circleMap 0 r) (uIcc 0 (2 * Real.pi)) :=
    ((contDiff_circleMap 0 r).contDiffOn).of_le le_top
  refine hQ_smooth.comp hcirc_smooth fun θ _ ↦ ?_
  simpa [abs_of_pos hr0] using hr

/-- Derivative chain rule along the deformed circle: for $0 < r < 1/3$ and $\theta \in \mathbb{R}$,
$\gamma_v'(\theta) = Q'(r e^{i\theta}) \cdot (r e^{i\theta})'$. -/
theorem deriv_deformedCircleCurve {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 3) (θ : ℝ) :
    deriv (deformedCircleCurve r) θ =
      deriv complexUnaryBinary (circleMap 0 r θ) * deriv (circleMap 0 r) θ := by
  have hz_ball : circleMap 0 r θ ∈ Metric.ball (0 : ℂ) (1 / 3) := by
    simpa [abs_of_pos hr0] using hr
  have hdiffQ : DifferentiableAt ℂ complexUnaryBinary (circleMap 0 r θ) :=
    differentiableOn_complexUnaryBinary.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)
  exact (hdiffQ.hasDerivAt.scomp θ (differentiable_circleMap 0 r θ).hasDerivAt).deriv.trans
    (mul_comm _ _)

/-- **Winding-number theorem for the deformed $v$-circle.** When $z = r e^{i\theta}$ runs once
around the origin on a small circle ($0 < r < 1/6$), $v = Q(z)$ runs once around the origin on a
deformed closed curve: `windingNumber (deformedCircleCurve r) 0 (2 * π) 0 = 1`. -/
theorem windingNumber_deformedCircle_eq_one {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 6) :
    TauCeti.Contour.windingNumber (deformedCircleCurve r) 0 (2 * Real.pi) 0 = 1 := by
  have hr3 : r < 1 / 3 := by linarith
  have hpc0 : TauCeti.IsPiecewiseC1On (circleMap 0 r) 0 (2 * Real.pi) :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_circleMap 0 r).contDiffOn
  have hpc1 : TauCeti.IsPiecewiseC1On (deformedCircleCurve r) 0 (2 * Real.pi) :=
    isPiecewiseC1On_deformedCircleCurve hr0 hr3
  have hclosed0 : circleMap (0 : ℂ) r 0 = circleMap 0 r (2 * Real.pi) := by
    simp [circleMap]
  have hclosed1 : deformedCircleCurve r 0 = deformedCircleCurve r (2 * Real.pi) :=
    deformedCircleCurve_closed r
  have hprox : ∀ θ ∈ uIcc 0 (2 * Real.pi),
      dist (deformedCircleCurve r θ) (circleMap 0 r θ) < dist (circleMap 0 r θ) 0 := by
    intro θ _
    rw [dist_eq_norm, dist_zero_right, deformedCircleCurve]
    have hz0 : circleMap (0 : ℂ) r θ ≠ 0 := circleMap_ne_center hr0.ne'
    have hzr : ‖circleMap (0 : ℂ) r θ‖ < 1 / 6 := by simpa [abs_of_pos hr0] using hr
    exact norm_complexUnaryBinary_sub_lt_norm hz0 hzr
  rw [hpc0.windingNumber_eq_of_dist_lt_dist hpc1 hclosed0 hclosed1 hprox]
  exact TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt (by simpa using hr0)

/-- Contour invariance between the deformed $v$-circle and the round circle $C(0, r)$: for any
function $g : \mathbb{C} \to \mathbb{C}$ holomorphic on $\mathbb{C} \setminus \{0\}$ and any
$0 < r < 1/6$, integrating $g$ along $\gamma_v(\theta) = Q(r e^{i\theta})$ equals the circle
integral $\oint_{|v| = r} g(v)\, dv$. -/
theorem integral_deformedCircle_eq_circleIntegral {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g ({0}ᶜ)) {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 6) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deformedCircleCurve r) θ * g (deformedCircleCurve r θ)) =
      ∮ v in C(0, r), g v := by
  have hr3 : r < 1 / 3 := by linarith
  have hpc1 := isPiecewiseC1On_deformedCircleCurve hr0 hr3
  have hclosed := deformedCircleCurve_closed r
  let C_def : TauCeti.Contour.Cycle :=
    FreeAbelianGroup.of (TauCeti.Contour.PiecewiseC1ClosedCurve.of (deformedCircleCurve r)
      hpc1 hclosed)
  let C_cir : TauCeti.Contour.Cycle := TauCeti.Contour.circleCycle 0 r
  have hg' : DifferentiableOn ℂ g (Set.univ \ ({0} : Set ℂ)) := by
    simpa [Set.compl_eq_univ_sdiff] using hg
  have hC_def_in : TauCeti.Contour.Cycle.IsIn C_def (Set.univ \ ({0} : Set ℂ)) := by
    rw [TauCeti.Contour.Cycle.isIn_of_raw_iff]
    intro θ _
    refine ⟨trivial, ?_⟩
    rw [Set.mem_singleton_iff, deformedCircleCurve]
    exact complexUnaryBinary_ne_zero (circleMap_ne_center hr0.ne')
      (by simpa [abs_of_pos hr0] using hr)
  have hC_cir_in : TauCeti.Contour.Cycle.IsIn C_cir (Set.univ \ ({0} : Set ℂ)) := by
    rw [TauCeti.Contour.Cycle.isIn_iff, TauCeti.Contour.Cycle.trace_circleCycle]
    intro z hz
    refine ⟨trivial, ?_⟩
    rw [Set.mem_singleton_iff]
    rintro rfl
    simp only [Metric.mem_sphere, dist_zero_right, norm_zero] at hz
    linarith [abs_pos.mpr hr0.ne']
  have hwind_eq : ∀ z ∈ ({0} : Set ℂ),
      TauCeti.Contour.Cycle.windingNumber z C_def =
        TauCeti.Contour.Cycle.windingNumber z C_cir := by
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rw [TauCeti.Contour.Cycle.windingNumber_of_raw, windingNumber_deformedCircle_eq_one hr0 hr,
      TauCeti.Contour.Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hr0)]
  have heq := TauCeti.Contour.Cycle.integral_eq_of_windingNumber_eq isOpen_univ isClosed_singleton
    hg' hC_def_in hC_cir_in (TauCeti.Contour.Cycle.isNullHomologous_univ C_def)
    (TauCeti.Contour.Cycle.isNullHomologous_univ C_cir) hwind_eq
  rw [TauCeti.Contour.Cycle.integral_of_raw, TauCeti.Contour.Cycle.integral_circleCycle] at heq
  simpa only [smul_eq_mul] using heq

/-- Cauchy integral coefficient extraction for an analytic series $f(z) = \sum_{m \ge 0} c_m z^m$
with $|c_m| \le C \cdot 3^m$ on $C(0, r)$ ($0 < r < 1/3$):
$\frac{1}{2\pi i} \oint_{|z| = r} \frac{f(z)}{z^{n+1}}\, dz = c_n$. -/
theorem cauchy_extract_powerSeries {F : ℂ⟦X⟧} {C : ℝ}
    (hC : ∀ m : ℕ, ‖PowerSeries.coeff m F‖ ≤ C * (3 : ℝ) ^ m) {r : ℝ} (hr0 : 0 < r)
    (hr : r < 1 / 3) (n : ℕ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ z in C(0, r), (∑' m : ℕ, PowerSeries.coeff m F * z ^ m) / z ^ (n + 1)) =
      PowerSeries.coeff n F := by
  let f : ℂ → ℂ := fun z ↦ ∑' m : ℕ, PowerSeries.coeff m F * z ^ m
  have hf_fps : HasFPowerSeriesOnBall f (powerSeriesMultilinear F) 0 ((1 / 3 : ℝ≥0) : ℝ≥0∞) :=
    hasFPowerSeriesOnBall_tsum_of_bound hC
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 (1 / 3)) := by
    rw [← eball_one_third_eq]
    exact hf_fps.analyticOnNhd.differentiableOn
  have hclosed_sub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) (1 / 3) :=
    Metric.closedBall_subset_ball hr
  have hcauchy := (hf_diff.mono hclosed_sub).circleIntegral_one_div_sub_center_pow_smul hr0 n
  simp only [sub_zero, one_div, smul_eq_mul] at hcauchy
  have hint_eq : (∮ z in C(0, r), f z / z ^ (n + 1)) =
      ∮ z in C(0, r), (z ^ (n + 1))⁻¹ * f z := by
    refine circleIntegral.integral_congr hr0.le fun z _ ↦ ?_
    rw [div_eq_mul_inv, mul_comm]
  have hfact := hf_fps.factorial_smul (1 : ℂ) n
  simp only [powerSeriesMultilinear, FormalMultilinearSeries.ofScalars_apply_eq, one_pow,
    smul_eq_mul, nsmul_eq_mul, mul_one, ← iteratedDeriv_eq_iteratedFDeriv] at hfact
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfact_ne : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [show (∮ z in C(0, r), (∑' m : ℕ, PowerSeries.coeff m F * z ^ m) / z ^ (n + 1)) =
      ∮ z in C(0, r), (z ^ (n + 1))⁻¹ * f z from hint_eq, hcauchy, ← hfact]
  field_simp [h2pi, hfact_ne]

/-- Polynomial residue evaluation on $C(0, r)$ ($r > 0$): for any polynomial $P \in \mathbb{C}[X]$
and any $m \in \mathbb{N}$, $\frac{1}{2\pi i} \oint_{|v| = r} P(v) v^{-(m+1)}\, dv = [X^m] P$, and
for $k \ge 0$, $\frac{1}{2\pi i} \oint_{|v| = r} P(v) v^k\, dv = 0$. -/
private theorem circleIntegral_eval_poly_zpow (P : Polynomial ℂ) {r : ℝ} (hr0 : 0 < r) (s : ℤ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ v in C(0, r), P.eval v * v ^ s) =
      if s < 0 then P.coeff ((-s - 1).toNat) else 0 := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hint_m : ∀ q' : Polynomial ℂ, CircleIntegrable (fun v : ℂ ↦ q'.eval v * v ^ s) 0 r := by
      intro q'
      refine ContinuousOn.circleIntegrable (by positivity) ?_
      refine ContinuousOn.mul ?_ (ContinuousOn.zpow₀ continuousOn_id s fun v hv ↦ ?_)
      · rw [show (fun v : ℂ ↦ q'.eval v) = fun v ↦ ∑ i ∈ q'.support, q'.coeff i * v ^ i by
            ext v; exact Polynomial.eval_eq_sum]
        exact (continuous_finsetSum _ fun i _ ↦
          continuous_const.mul (continuous_pow i)).continuousOn
      · left
        rintro rfl
        simp only [Metric.mem_sphere, dist_zero_right, norm_zero] at hv
        linarith [abs_pos.mpr hr0.ne']
    have hcongr : (∮ v in C(0, r), (p + q).eval v * v ^ s) =
        (∮ v in C(0, r), p.eval v * v ^ s + q.eval v * v ^ s) := by
      refine circleIntegral.integral_congr hr0.le fun v _ ↦ ?_
      rw [Polynomial.eval_add, add_mul]
    rw [hcongr, circleIntegral.integral_add (hint_m p) (hint_m q), mul_add, ihp, ihq]
    split_ifs
    · rw [Polynomial.coeff_add]
    · simp
  | monomial k a =>
    have hcongr : (∮ v in C(0, r), (Polynomial.monomial k a).eval v * v ^ s) =
        a * ∮ v in C(0, r), (v - 0) ^ ((k : ℤ) + s) := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hr0.le fun v hv ↦ ?_
      have hv0 : v ≠ 0 := by
        rintro rfl
        simp only [Metric.mem_sphere, dist_zero_right, norm_zero] at hv
        linarith [abs_pos.mpr hr0.ne']
      rw [Polynomial.eval_monomial, sub_zero, mul_assoc, ← zpow_natCast v k, ← zpow_add₀ hv0]
    rw [hcongr]
    by_cases hres : (k : ℤ) + s = -1
    · have hs_neg : s < 0 := by omega
      have hk_eq : (-s - 1).toNat = k := by omega
      rw [hres]
      change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (a * ∮ v in C(0, r), (v - 0) ^ (-1 : ℤ)) = _
      have hzinv : (∮ v in C(0, r), (v - 0) ^ (-1 : ℤ)) =
          ∮ v in C(0, r), (v - 0)⁻¹ := by
        refine circleIntegral.integral_congr hr0.le fun v _ ↦ zpow_neg_one (v - 0)
      rw [hzinv, circleIntegral.integral_sub_center_inv 0 hr0.ne', ite_eq_left hs_neg,
        hk_eq, Polynomial.coeff_monomial_same]
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      field_simp [h2pi]
    · rw [circleIntegral.integral_sub_zpow_of_ne hres, mul_zero, mul_zero]
      split_ifs with hs_neg
      · rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs <;> [omega; rfl]
      · rfl

/-- **First complex contour-integral extraction chain.** For $0 < r < 1/6$ and every $n \in
\mathbb{N}$,
1. $[z^n] G(z) = \frac{1}{2\pi i} \oint_{|z|=r} \frac{G(z)}{z^{n+1}}\, dz$,
2. changing variables $z = \frac{v}{1 + v + v^2}$ along $v = \gamma_v(\theta) = Q(r e^{i\theta})$
   yields $\frac{1}{2\pi i} \oint_{\gamma_v} dv\, \frac{1 - v^2}{(1 + v + v^2)^2}
   \frac{(1 + v + v^2)^{n+1}}{v^{n+1}} \frac{1 + v + v^2}{1 - v^2}
   = \frac{1}{2\pi i} \oint_{\gamma_v} \frac{(1 + v + v^2)^n}{v^{n+1}}\, dv$,
3. deforming $\gamma_v$ to $C(0, r)$ via homology Cauchy invariance yields
   $\frac{1}{2\pi i} \oint_{|v|=r} \frac{(1 + v + v^2)^n}{v^{n+1}}\, dv = \binom{n, 3}{n}$. -/
theorem contour_chain_grandMotzkin {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 6) (n : ℕ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ z in C(0, r), complexGrandMotzkin z / z ^ (n + 1)) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (deformedCircleCurve r) θ *
            ((1 - deformedCircleCurve r θ ^ 2) /
              (1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) ^ 2 *
              ((1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) ^ (n + 1) /
                deformedCircleCurve r θ ^ (n + 1)) *
              ((1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) /
                (1 - deformedCircleCurve r θ ^ 2)))) ∧
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (deformedCircleCurve r) θ *
            ((1 - deformedCircleCurve r θ ^ 2) /
              (1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) ^ 2 *
              ((1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) ^ (n + 1) /
                deformedCircleCurve r θ ^ (n + 1)) *
              ((1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) /
                (1 - deformedCircleCurve r θ ^ 2)))) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ v in C(0, r), (1 + v + v ^ 2) ^ n / v ^ (n + 1)) ∧
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ v in C(0, r), (1 + v + v ^ 2) ^ n / v ^ (n + 1)) =
      (trinomialCoeff n n : ℂ) := by
  have hr3 : r < 1 / 3 := by linarith
  have hstep1 :
      (∮ z in C(0, r), complexGrandMotzkin z / z ^ (n + 1)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (deformedCircleCurve r) θ *
            ((1 - deformedCircleCurve r θ ^ 2) /
              (1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) ^ 2 *
              ((1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) ^ (n + 1) /
                deformedCircleCurve r θ ^ (n + 1)) *
              ((1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) /
                (1 - deformedCircleCurve r θ ^ 2))) := by
    rw [circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    let z : ℂ := circleMap 0 r θ
    let v : ℂ := deformedCircleCurve r θ
    have hz_lt6 : ‖z‖ < 1 / 6 := by simpa [z, abs_of_pos hr0] using hr
    have hz_lt3 : ‖z‖ < 1 / 3 := by linarith
    have hzv : z = v / (1 + v + v ^ 2) := (complexSubst_complexUnaryBinary hz_lt3).symm
    have hzpow : (1 + v + v ^ 2) ^ (n + 1) / v ^ (n + 1) = (z ^ (n + 1))⁻¹ := by
      rw [hzv, div_pow, inv_div]
    have hG : complexGrandMotzkin z = (1 + v + v ^ 2) / (1 - v ^ 2) :=
      complexGrandMotzkin_eq_div_unaryBinary hz_lt6
    have hder : deriv (deformedCircleCurve r) θ =
        deriv complexUnaryBinary z * deriv (circleMap 0 r) θ :=
      deriv_deformedCircleCurve hr0 hr3 θ
    have hinv_der := deriv_complexUnaryBinary_mul_subst_deriv hz_lt3
    change deriv (circleMap 0 r) θ • (complexGrandMotzkin z / z ^ (n + 1)) =
      deriv (deformedCircleCurve r) θ *
        ((1 - v ^ 2) / (1 + v + v ^ 2) ^ 2 * ((1 + v + v ^ 2) ^ (n + 1) / v ^ (n + 1)) *
          ((1 + v + v ^ 2) / (1 - v ^ 2)))
    rw [smul_eq_mul, hder, hzpow, hG]
    calc
      deriv (circleMap 0 r) θ * ((1 + v + v ^ 2) / (1 - v ^ 2) / z ^ (n + 1))
        = (deriv complexUnaryBinary z * ((1 - complexUnaryBinary z ^ 2) /
              (1 + complexUnaryBinary z + complexUnaryBinary z ^ 2) ^ 2)) *
            deriv (circleMap 0 r) θ *
            ((z ^ (n + 1))⁻¹ * ((1 + v + v ^ 2) / (1 - v ^ 2))) := by
          rw [hinv_der, one_mul, div_eq_mul_inv, mul_comm ((z ^ (n + 1))⁻¹)]
      _ = (deriv complexUnaryBinary z * deriv (circleMap 0 r) θ) *
            ((1 - v ^ 2) / (1 + v + v ^ 2) ^ 2 * (z ^ (n + 1))⁻¹ *
              ((1 + v + v ^ 2) / (1 - v ^ 2))) := by
          change (deriv complexUnaryBinary z * ((1 - v ^ 2) / (1 + v + v ^ 2) ^ 2)) *
              deriv (circleMap 0 r) θ *
              ((z ^ (n + 1))⁻¹ * ((1 + v + v ^ 2) / (1 - v ^ 2))) = _
          ring
  have hstep2 :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (deformedCircleCurve r) θ *
            ((1 - deformedCircleCurve r θ ^ 2) /
              (1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) ^ 2 *
              ((1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) ^ (n + 1) /
                deformedCircleCurve r θ ^ (n + 1)) *
              ((1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) /
                (1 - deformedCircleCurve r θ ^ 2)))) =
        ∮ v in C(0, r), (1 + v + v ^ 2) ^ n / v ^ (n + 1) := by
    have hcancel :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (deformedCircleCurve r) θ *
              ((1 - deformedCircleCurve r θ ^ 2) /
                (1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) ^ 2 *
                ((1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) ^ (n + 1) /
                  deformedCircleCurve r θ ^ (n + 1)) *
                ((1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) /
                  (1 - deformedCircleCurve r θ ^ 2)))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (deformedCircleCurve r) θ *
              ((1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) ^ n /
                deformedCircleCurve r θ ^ (n + 1)) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      let v : ℂ := deformedCircleCurve r θ
      have hz_lt6 : ‖circleMap (0 : ℂ) r θ‖ < 1 / 6 := by simpa [abs_of_pos hr0] using hr
      have hz_lt3 : ‖circleMap (0 : ℂ) r θ‖ < 1 / 3 := by linarith
      have hv_quad_ne : 1 + v + v ^ 2 ≠ 0 := one_add_complexUnaryBinary_add_sq_ne_zero hz_lt3
      have hv_sq_ne : 1 - v ^ 2 ≠ 0 := one_sub_complexUnaryBinary_sq_ne_zero hz_lt6
      congr 1
      change (1 - v ^ 2) / (1 + v + v ^ 2) ^ 2 * ((1 + v + v ^ 2) ^ (n + 1) / v ^ (n + 1)) *
        ((1 + v + v ^ 2) / (1 - v ^ 2)) = (1 + v + v ^ 2) ^ n / v ^ (n + 1)
      rw [pow_succ (1 + v + v ^ 2) n]
      field_simp [hv_quad_ne, hv_sq_ne]
    have hg_holo : DifferentiableOn ℂ (fun v : ℂ ↦ (1 + v + v ^ 2) ^ n / v ^ (n + 1)) ({0}ᶜ) := by
      refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun v hv ↦ ?_
      exact pow_ne_zero _ hv
    rw [hcancel, integral_deformedCircle_eq_circleIntegral hg_holo hr0 hr]
  have hstep3 :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∮ v in C(0, r), (1 + v + v ^ 2) ^ n / v ^ (n + 1)) =
        (trinomialCoeff n n : ℂ) := by
    let P : Polynomial ℂ := (1 + Polynomial.X + Polynomial.X ^ 2) ^ n
    have hcongr : (∮ v in C(0, r), (1 + v + v ^ 2) ^ n / v ^ (n + 1)) =
        ∮ v in C(0, r), P.eval v * v ^ (-((n + 1 : ℕ) : ℤ)) := by
      refine circleIntegral.integral_congr hr0.le fun v _ ↦ ?_
      simp only [P, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_X, zpow_neg, zpow_natCast, div_eq_mul_inv]
    have hpoly_coeff : P.coeff n = (trinomialCoeff n n : ℂ) := by
      have hmap : (((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ n).map
          (Nat.castRingHom ℂ)) = P := by
        simp [P]
      rw [← hmap, Polynomial.coeff_map, trinomialCoeff_def]
      rfl
    rw [hcongr, circleIntegral_eval_poly_zpow P hr0, ite_eq_left (by omega)]
    have hidx : (- -((n + 1 : ℕ) : ℤ) - 1).toNat = n := by omega
    rw [hidx, hpoly_coeff]
  exact ⟨congrArg ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ·) hstep1,
    congrArg ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ·) hstep2, hstep3⟩

/-- Direct Cauchy extraction on the $z$-circle agrees with `contour_chain_grandMotzkin`. -/
theorem cauchy_integral_complexGrandMotzkin {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 3) (n : ℕ) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ z in C(0, r), complexGrandMotzkin z / z ^ (n + 1)) =
      (trinomialCoeff n n : ℂ) := by
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ z in C(0, r),
        (∑' m : ℕ, PowerSeries.coeff m (grandMotzkinSeries ℂ) * z ^ m) / z ^ (n + 1)) =
    (trinomialCoeff n n : ℂ)
  rw [cauchy_extract_powerSeries norm_coeff_grandMotzkin_le hr0 hr n,
    coeff_grandMotzkinSeries]

/-- **Second complex contour-integral extraction chain.** For $n \ge 1$, $j \in \mathbb{N}$, and
$0 < r < 1/6$:
1. $\frac{1}{2\pi i} \oint_{|z|=r} \frac{Q(z)^j}{z^{n+1}}\, dz
   = \frac{1}{2\pi i} \oint_{\gamma_v} dv\, (1 - v^2) (1 + v + v^2)^{n-1} v^{j - (n + 1)}$,
2. deforming $\gamma_v$ to $C(0, r)$ via homology Cauchy invariance gives
   $\frac{1}{2\pi i} \oint_{|v|=r} (1 - v^2) (1 + v + v^2)^{n-1} v^{j - (n + 1)}\, dv$,
3. residue extraction evaluates this to $\binom{n - 1, 3}{n - j} - \binom{n - 1, 3}{n - j - 2}$. -/
theorem contour_chain_unaryBinary_pow {n : ℕ} (hn : 1 ≤ n) (j : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hr : r < 1 / 6) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ z in C(0, r), complexUnaryBinary z ^ j / z ^ (n + 1)) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (deformedCircleCurve r) θ *
            ((1 - deformedCircleCurve r θ ^ 2) *
              (1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) ^ (n - 1) *
              deformedCircleCurve r θ ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)))) ∧
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (deformedCircleCurve r) θ *
            ((1 - deformedCircleCurve r θ ^ 2) *
              (1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) ^ (n - 1) *
              deformedCircleCurve r θ ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)))) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ v in C(0, r), (1 - v ^ 2) * (1 + v + v ^ 2) ^ (n - 1) *
          v ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) ∧
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (∮ v in C(0, r), (1 - v ^ 2) * (1 + v + v ^ 2) ^ (n - 1) *
          v ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) =
      (intTrinomialCoeff (n - 1) ((n : ℤ) - j) -
        intTrinomialCoeff (n - 1) ((n : ℤ) - j - 2) : ℂ) := by
  have hr3 : r < 1 / 3 := by linarith
  have hstep1 :
      (∮ z in C(0, r), complexUnaryBinary z ^ j / z ^ (n + 1)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (deformedCircleCurve r) θ *
            ((1 - deformedCircleCurve r θ ^ 2) *
              (1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) ^ (n - 1) *
              deformedCircleCurve r θ ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) := by
    rw [circleIntegral]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    let z : ℂ := circleMap 0 r θ
    let v : ℂ := deformedCircleCurve r θ
    have hz_ne : z ≠ 0 := circleMap_ne_center hr0.ne'
    have hz_lt6 : ‖z‖ < 1 / 6 := by simpa [z, abs_of_pos hr0] using hr
    have hz_lt3 : ‖z‖ < 1 / 3 := by linarith
    have hv_ne : v ≠ 0 := complexUnaryBinary_ne_zero hz_ne hz_lt6
    have hv_quad_ne : 1 + v + v ^ 2 ≠ 0 := one_add_complexUnaryBinary_add_sq_ne_zero hz_lt3
    have hzv : z = v / (1 + v + v ^ 2) := (complexSubst_complexUnaryBinary hz_lt3).symm
    have hder : deriv (deformedCircleCurve r) θ =
        deriv complexUnaryBinary z * deriv (circleMap 0 r) θ :=
      deriv_deformedCircleCurve hr0 hr3 θ
    have hinv_der := deriv_complexUnaryBinary_mul_subst_deriv hz_lt3
    have hn_split : (1 + v + v ^ 2) ^ (n + 1) =
        (1 + v + v ^ 2) ^ 2 * (1 + v + v ^ 2) ^ (n - 1) := by
      rw [← pow_add, show 2 + (n - 1) = n + 1 by omega]
    have hv_zpow : v ^ j / v ^ (n + 1) = v ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)) := by
      rw [zpow_sub₀ hv_ne, zpow_natCast, zpow_natCast]
    have hquot : v ^ j / z ^ (n + 1) =
        (1 + v + v ^ 2) ^ (n + 1) * v ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)) := by
      rw [hzv, div_pow, div_div_eq_mul_div, mul_comm (v ^ j), mul_div_assoc, hv_zpow]
    change deriv (circleMap 0 r) θ • (v ^ j / z ^ (n + 1)) =
      deriv (deformedCircleCurve r) θ *
        ((1 - v ^ 2) * (1 + v + v ^ 2) ^ (n - 1) * v ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)))
    rw [smul_eq_mul, hder, hquot, hn_split]
    calc
      deriv (circleMap 0 r) θ *
          ((1 + v + v ^ 2) ^ 2 * (1 + v + v ^ 2) ^ (n - 1) *
            v ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)))
        = (deriv complexUnaryBinary z * ((1 - complexUnaryBinary z ^ 2) /
              (1 + complexUnaryBinary z + complexUnaryBinary z ^ 2) ^ 2)) *
            deriv (circleMap 0 r) θ *
            ((1 + v + v ^ 2) ^ 2 * (1 + v + v ^ 2) ^ (n - 1) *
              v ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) := by
          rw [hinv_der, one_mul]
      _ = (deriv complexUnaryBinary z * deriv (circleMap 0 r) θ) *
            (((1 - v ^ 2) / (1 + v + v ^ 2) ^ 2 * (1 + v + v ^ 2) ^ 2) *
              (1 + v + v ^ 2) ^ (n - 1) * v ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) := by
          change (deriv complexUnaryBinary z * ((1 - v ^ 2) / (1 + v + v ^ 2) ^ 2)) *
              deriv (circleMap 0 r) θ *
              ((1 + v + v ^ 2) ^ 2 * (1 + v + v ^ 2) ^ (n - 1) *
                v ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) = _
          ring
      _ = (deriv complexUnaryBinary z * deriv (circleMap 0 r) θ) *
            ((1 - v ^ 2) * (1 + v + v ^ 2) ^ (n - 1) *
              v ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hv_quad_ne)]
  have hstep2 :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (deformedCircleCurve r) θ *
            ((1 - deformedCircleCurve r θ ^ 2) *
              (1 + deformedCircleCurve r θ + deformedCircleCurve r θ ^ 2) ^ (n - 1) *
              deformedCircleCurve r θ ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)))) =
        ∮ v in C(0, r), (1 - v ^ 2) * (1 + v + v ^ 2) ^ (n - 1) *
          v ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)) := by
    have hg_holo : DifferentiableOn ℂ
        (fun v : ℂ ↦ (1 - v ^ 2) * (1 + v + v ^ 2) ^ (n - 1) *
          v ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) ({0}ᶜ) := by
      refine DifferentiableOn.mul (by fun_prop) ?_
      exact DifferentiableOn.zpow differentiableOn_id (Or.inl fun v hv ↦ by simpa using hv)
    exact integral_deformedCircle_eq_circleIntegral hg_holo hr0 hr
  have hstep3 :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          (∮ v in C(0, r), (1 - v ^ 2) * (1 + v + v ^ 2) ^ (n - 1) *
            v ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) =
        (intTrinomialCoeff (n - 1) ((n : ℤ) - j) -
          intTrinomialCoeff (n - 1) ((n : ℤ) - j - 2) : ℂ) := by
    let Qp : Polynomial ℂ := (1 + Polynomial.X + Polynomial.X ^ 2) ^ (n - 1)
    let P : Polynomial ℂ := (1 - Polynomial.X ^ 2) * Qp
    have hQp_coeff : ∀ k : ℕ, Qp.coeff k = (trinomialCoeff (n - 1) k : ℂ) := by
      intro k
      have hmap : (((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℕ) ^ (n - 1)).map
          (Nat.castRingHom ℂ)) = Qp := by
        simp [Qp]
      rw [← hmap, Polynomial.coeff_map, trinomialCoeff_def]
      rfl
    have hcongr :
        (∮ v in C(0, r), (1 - v ^ 2) * (1 + v + v ^ 2) ^ (n - 1) *
          v ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) =
          ∮ v in C(0, r), P.eval v * v ^ ((j : ℤ) - ((n + 1 : ℕ) : ℤ)) := by
      refine circleIntegral.integral_congr hr0.le fun v _ ↦ ?_
      simp [P, Qp]
    rw [hcongr, circleIntegral_eval_poly_zpow P hr0]
    split_ifs with hs_neg
    · let m : ℕ := (-((j : ℤ) - ((n + 1 : ℕ) : ℤ)) - 1).toNat
      have hm_eq : (m : ℤ) = (n : ℤ) - (j : ℤ) := by omega
      have hP_exp : P = Qp - Qp * Polynomial.X ^ 2 := by dsimp [P]; ring
      change P.coeff m = _
      rw [hP_exp, Polynomial.coeff_sub, hQp_coeff m, ← hm_eq, intTrinomialCoeff_natCast,
        Polynomial.coeff_mul_X_pow']
      split_ifs with hm2
      · rw [hQp_coeff (m - 2)]
        have hm2_eq : ((m : ℤ) - 2) = ((m - 2 : ℕ) : ℤ) := by omega
        rw [hm2_eq, intTrinomialCoeff_natCast]
        push_cast
        rfl
      · rw [intTrinomialCoeff_of_neg _ (by omega)]
        simp
    · rw [intTrinomialCoeff_of_neg _ (by omega), intTrinomialCoeff_of_neg _ (by omega)]
      simp
  exact ⟨congrArg ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ·) hstep1,
    congrArg ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ·) hstep2, hstep3⟩

end ComplexContour

end Papers.arxiv_2308_07884
