module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Huybrechs, Lloyd N. Trefethen,
   "Sigmoid functions and multiscale resolution of singularities", arXiv:2303.01967,
   https://arxiv.org/abs/2303.01967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2303_01967.SigmoidRational

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Tapered Pole Density, Discrete $hp$ DOFs, and DeVore–Scherer Scaling

This module formalizes the local mesh-grading and degree-tapering analysis of Section 2
("Rational approximation $\leftrightarrow$ $hp$ mesh refinement") of Daan Huybrechs and
Lloyd N. Trefethen, *Sigmoid functions and multiscale resolution of singularities*
(`arXiv:2303.01967`), under standard Lean axioms.

In logarithmic coordinates $s = \log x$ on $[s_{\min}, 0]$ ($s_{\min} < 0$), linear tapering of
pole density halves the integral of uniform pole density, matching the asymptotic factor-of-$2$
degree-of-freedom (DOF) speedup of 1D $hp$ finite-element refinement with linearly decreasing
degrees $\dots, 3, 2, 1, 0$. Using Bernstein-ellipse polynomial estimates on dyadic and
geometric layers, all five steps of the DeVore--Scherer scaling argument and the optimal
geometric grading factor $(\sqrt{2} - 1)^2 = 3 - 2\sqrt{2} \approx 0.172$ are proved.

## Main declarations

* `Papers.arxiv_2303_01967.uniformPoleDensity`, `Papers.arxiv_2303_01967.taperedPoleDensity`,
  `Papers.arxiv_2303_01967.intervalIntegral_taperedPoleDensity_eq_half_uniform`: continuous
  log-scale pole densities and exact factor-of-$2$ integral identity.
* `Papers.arxiv_2303_01967.sum_linearTaperedDegree`, `Papers.arxiv_2303_01967.taperedMeshDOF`,
  `Papers.arxiv_2303_01967.uniformMeshDOF`,
  `Papers.arxiv_2303_01967.tendsto_taperedMeshDOF_div_uniformMeshDOF`: discrete 1D $hp$ DOFs and
  asymptotic $1 / 2$ DOF ratio.
* `Papers.arxiv_2303_01967.sqrtOnIcc`, `Papers.arxiv_2303_01967.sqrtTwoMulOnQuarterHalf`,
  `Papers.arxiv_2303_01967.rpowOnIcc`, `Papers.arxiv_2303_01967.optimalSqrtBernsteinRho`,
  `Papers.arxiv_2303_01967.optimalGradingFactor`,
  `Papers.arxiv_2303_01967.bernsteinSemiMajor_optimalSqrtBernsteinRho`,
  `Papers.arxiv_2303_01967.optimalGradingFactor_bounds`: optimal grading factor
  $(\sqrt{2} - 1)^2 \approx 0.172$ and Bernstein-ellipse semi-major axis $3$.
* `Papers.arxiv_2303_01967.bestUniformError_sqrtTwoMul_quarter_half_eq`,
  `Papers.arxiv_2303_01967.bestUniformError_sqrt_quarter_half_eq`,
  `Papers.arxiv_2303_01967.exists_exp_poly_approx_sqrt_half_one`,
  `Papers.arxiv_2303_01967.exists_exp_poly_approx_rpow_sigma_one`,
  `Papers.arxiv_2303_01967.bestUniformError_sqrt_dyadic_layer_le_of_linear_taper`,
  `Papers.arxiv_2303_01967.bestUniformError_sqrt_dyadic_layer`,
  `Papers.arxiv_2303_01967.bestUniformError_rpow_geom_layer`: DeVore--Scherer Steps 1--5.

## Source correspondence

From Section 2 (`p.tex:165-243`) of `arXiv:2303.01967`:
* Linearly tapered log-scale pole density and factor-of-$2$ speedup (`p.tex:179-201, 237-243`):
  `uniformPoleDensity`, `taperedPoleDensity`,
  `intervalIntegral_taperedPoleDensity_eq_half_uniform`, `sum_linearTaperedDegree`,
  `taperedMeshDOF`, `uniformMeshDOF`, `tendsto_taperedMeshDOF_div_uniformMeshDOF`.
* Optimal grading ratio $(\sqrt{2} - 1)^2 \approx 0.172$ (`p.tex:207-208`):
  `optimalSqrtBernsteinRho`, `optimalGradingFactor`,
  `optimalSqrtBernsteinRho_mul_optimalGradingFactor`,
  `bernsteinSemiMajor_optimalSqrtBernsteinRho`, `optimalGradingFactor_bounds`.
* Five-step DeVore--Scherer argument (`p.tex:216-235`):
  - Step 1: `bestUniformError_sqrtTwoMul_quarter_half_eq`.
  - Step 2: `bestUniformError_sqrt_quarter_half_eq`.
  - Step 3: `exists_exp_poly_approx_sqrt_half_one`, `exists_exp_poly_approx_rpow_sigma_one`.
  - Step 4: `bestUniformError_sqrt_dyadic_layer_le_of_linear_taper`.
  - Step 5: `bestUniformError_sqrt_dyadic_layer`, `bestUniformError_rpow_geom_layer`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Polynomial Topology

namespace Papers.arxiv_2303_01967

/-! ### 1. Tapered vs Uniform Log-Scale Pole Density and Discrete DOF Speedup -/

section TaperedDensityAndDOF

/-- Uniform log-scale pole density $s \mapsto \rho_0$ on $[s_{\min}, 0]$. -/
noncomputable def uniformPoleDensity (ρ₀ _s : ℝ) : ℝ := ρ₀

theorem uniformPoleDensity_def (ρ₀ s : ℝ) : uniformPoleDensity ρ₀ s = ρ₀ := by rfl

/-- Linearly tapered log-scale pole density $s \mapsto \rho_0 (1 - s / s_{\min})$ on
$[s_{\min}, 0]$. -/
noncomputable def taperedPoleDensity (ρ₀ sMin s : ℝ) : ℝ := ρ₀ * (1 - s / sMin)

theorem taperedPoleDensity_def (ρ₀ sMin s : ℝ) :
    taperedPoleDensity ρ₀ sMin s = ρ₀ * (1 - s / sMin) := by rfl

/-- Nonnegativity of `taperedPoleDensity` on $[s_{\min}, 0]$ for $\rho_0 \ge 0$, $s_{\min} < 0$. -/
theorem taperedPoleDensity_nonneg {ρ₀ sMin s : ℝ} (hρ₀ : 0 ≤ ρ₀) (hsMin : sMin < 0)
    (hs : s ∈ Set.Icc sMin 0) : 0 ≤ taperedPoleDensity ρ₀ sMin s := by
  rw [taperedPoleDensity_def,
    show 1 - s / sMin = (s - sMin) / (-sMin) by field_simp [hsMin.ne]; ring]
  exact mul_nonneg hρ₀ (div_nonneg (sub_nonneg.mpr hs.1) (neg_pos.mpr hsMin).le)

/-- Right-endpoint value of `taperedPoleDensity` at $s = 0$. -/
theorem taperedPoleDensity_zero (ρ₀ sMin : ℝ) : taperedPoleDensity ρ₀ sMin 0 = ρ₀ := by
  rw [taperedPoleDensity_def, zero_div, sub_zero, mul_one]

/-- Left-endpoint vanishing of `taperedPoleDensity` at $s = s_{\min} \ne 0$. -/
theorem taperedPoleDensity_left (ρ₀ : ℝ) {sMin : ℝ} (hsMin : sMin ≠ 0) :
    taperedPoleDensity ρ₀ sMin sMin = 0 := by
  rw [taperedPoleDensity_def, div_self hsMin, sub_self, mul_zero]

/-- Strict monotonicity of `taperedPoleDensity` on $\mathbb{R}$ for $\rho_0 > 0$, $s_{\min} < 0$. -/
theorem strictMono_taperedPoleDensity {ρ₀ sMin : ℝ} (hρ₀ : 0 < ρ₀) (hsMin : sMin < 0) :
    StrictMono (taperedPoleDensity ρ₀ sMin) := fun a b hab ↦ by
  rw [taperedPoleDensity_def, taperedPoleDensity_def, ← sub_pos,
    show ρ₀ * (1 - b / sMin) - ρ₀ * (1 - a / sMin) = ρ₀ * ((b - a) / (-sMin)) by
      field_simp [hsMin.ne]; ring]
  exact mul_pos hρ₀ (div_pos (sub_pos.mpr hab) (neg_pos.mpr hsMin))

/-- Strict monotonicity of `taperedPoleDensity` on $[s_{\min}, 0]$. -/
theorem strictMonoOn_taperedPoleDensity {ρ₀ sMin : ℝ} (hρ₀ : 0 < ρ₀) (hsMin : sMin < 0) :
    StrictMonoOn (taperedPoleDensity ρ₀ sMin) (Set.Icc sMin 0) :=
  (strictMono_taperedPoleDensity hρ₀ hsMin).strictMonoOn _

/-- Exact integral of `uniformPoleDensity` over $[s_{\min}, 0]$. -/
theorem intervalIntegral_uniformPoleDensity_eq (ρ₀ sMin : ℝ) :
    ∫ s in sMin..0, uniformPoleDensity ρ₀ s = ρ₀ * (-sMin) := by
  simp_rw [uniformPoleDensity_def]
  rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub, mul_comm]

/-- Exact integral of `taperedPoleDensity` over $[s_{\min}, 0]$ for $s_{\min} < 0$. -/
theorem intervalIntegral_taperedPoleDensity_eq (ρ₀ : ℝ) {sMin : ℝ} (hsMin : sMin < 0) :
    ∫ s in sMin..0, taperedPoleDensity ρ₀ sMin s = (1 / 2) * ρ₀ * (-sMin) := by
  let F : ℝ → ℝ := fun s ↦ ρ₀ * (s - s ^ 2 / (2 * sMin))
  have hderiv : ∀ s ∈ uIcc sMin 0, HasDerivAt F (taperedPoleDensity ρ₀ sMin s) s := fun s _ ↦ by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    refine (((hasDerivAt_id s).sub (hpow.div_const (2 * sMin))).const_mul ρ₀).congr_deriv ?_
    rw [taperedPoleDensity_def]; congr 1; field_simp [hsMin.ne]
  have hcont : Continuous (taperedPoleDensity ρ₀ sMin) := by
    simp_rw [funext (taperedPoleDensity_def ρ₀ sMin)]
    exact continuous_const.mul (continuous_const.sub (continuous_id.div_const sMin))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  dsimp [F]; field_simp [hsMin.ne]; ring

/-- **Exact factor-of-$2$ mass identity** in logarithmic coordinates. -/
theorem intervalIntegral_taperedPoleDensity_eq_half_uniform (ρ₀ : ℝ) {sMin : ℝ}
    (hsMin : sMin < 0) :
    ∫ s in sMin..0, taperedPoleDensity ρ₀ sMin s =
      (1 / 2) * ∫ s in sMin..0, uniformPoleDensity ρ₀ s := by
  rw [intervalIntegral_taperedPoleDensity_eq ρ₀ hsMin, intervalIntegral_uniformPoleDensity_eq,
    mul_assoc]

/-- Triangular-number identity $2 \sum_{j=0}^{M-1} (M - j) = M (M + 1)$. -/
theorem two_mul_sum_linearTaperedDegree (M : ℕ) :
    2 * (∑ j : Fin M, (M - j.1)) = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]; linarith

/-- Triangular sum $\sum_{j=0}^{M-1} (M - j) = M (M + 1) / 2$. -/
theorem sum_linearTaperedDegree (M : ℕ) :
    (∑ j : Fin M, (M - j.1)) = M * (M + 1) / 2 := by
  have h := two_mul_sum_linearTaperedDegree M; omega

/-- Total polynomial DOFs for an $M$-layer geometric mesh with tapered degrees
$\lceil \mu (M - j) \rceil$. -/
noncomputable def taperedMeshDOF (μ : ℝ) (M : ℕ) : ℕ :=
  1 + ∑ j : Fin M, Nat.ceil (μ * ((M - j.1 : ℕ) : ℝ))

theorem taperedMeshDOF_def (μ : ℝ) (M : ℕ) :
    taperedMeshDOF μ M = 1 + ∑ j : Fin M, Nat.ceil (μ * ((M - j.1 : ℕ) : ℝ)) := by rfl

/-- At $M = 0$ layers, `taperedMeshDOF μ 0 = 1`. -/
theorem taperedMeshDOF_zero (μ : ℝ) : taperedMeshDOF μ 0 = 1 := by simp [taperedMeshDOF_def]

/-- Recurrence relating `taperedMeshDOF μ (M + 1)` to `taperedMeshDOF μ M`. -/
theorem taperedMeshDOF_succ (μ : ℝ) (M : ℕ) :
    taperedMeshDOF μ (M + 1) = taperedMeshDOF μ M + Nat.ceil (μ * ((M + 1 : ℕ) : ℝ)) := by
  rw [taperedMeshDOF_def, taperedMeshDOF_def, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]; omega

/-- For slope $\mu > 0$, `taperedMeshDOF μ` is strictly increasing in $M$. -/
theorem strictMono_taperedMeshDOF {μ : ℝ} (hμ : 0 < μ) : StrictMono (taperedMeshDOF μ) := by
  refine strictMono_nat_of_lt_succ fun M ↦ ?_; rw [taperedMeshDOF_succ]
  have := Nat.one_le_ceil_iff.mpr (mul_pos hμ (by positivity : (0 : ℝ) < (M + 1 : ℕ))); omega

/-- Linear lower bound `M + 1 ≤ taperedMeshDOF μ M` for $\mu > 0$. -/
theorem add_one_le_taperedMeshDOF {μ : ℝ} (hμ : 0 < μ) (M : ℕ) :
    M + 1 ≤ taperedMeshDOF μ M := by
  induction M with
  | zero => simp [taperedMeshDOF_zero]
  | succ M ih =>
    rw [taperedMeshDOF_succ]
    have := Nat.one_le_ceil_iff.mpr (mul_pos hμ (by positivity : (0 : ℝ) < (M + 1 : ℕ))); omega

/-- Total polynomial DOFs for an $M$-layer geometric mesh with uniform layer degree
$\lceil \mu M \rceil$. -/
noncomputable def uniformMeshDOF (μ : ℝ) (M : ℕ) : ℕ := 1 + M * Nat.ceil (μ * (M : ℝ))

theorem uniformMeshDOF_def (μ : ℝ) (M : ℕ) :
    uniformMeshDOF μ M = 1 + M * Nat.ceil (μ * (M : ℝ)) := by rfl

private lemma sum_sub_fin_cast (M : ℕ) :
    (∑ j : Fin M, ((M - j.1 : ℕ) : ℝ)) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
  have h2 : (2 : ℝ) * ∑ j : Fin M, ((M - j.1 : ℕ) : ℝ) = (M : ℝ) * ((M : ℝ) + 1) := by
    exact_mod_cast two_mul_sum_linearTaperedDegree M
  linarith

/-- Quadratic lower bound $(1 / 2) \mu M^2 \le \mathrm{taperedMeshDOF}(\mu, M)$ for $\mu \ge 0$. -/
theorem taperedMeshDOF_lower_bound {μ : ℝ} (hμ : 0 ≤ μ) (M : ℕ) :
    (1 / 2) * μ * (M : ℝ) ^ 2 ≤ (taperedMeshDOF μ M : ℝ) := by
  rw [taperedMeshDOF_def]
  have hle_sum : (∑ j : Fin M, μ * ((M - j.1 : ℕ) : ℝ)) ≤
      ∑ j : Fin M, (Nat.ceil (μ * ((M - j.1 : ℕ) : ℝ)) : ℝ) :=
    Finset.sum_le_sum fun _ _ ↦ Nat.le_ceil _
  rw [← Finset.mul_sum, sum_sub_fin_cast] at hle_sum; push_cast
  have hnn : 0 ≤ μ * (M : ℝ) := mul_nonneg hμ (Nat.cast_nonneg M); nlinarith

/-- Quadratic upper bound $\mathrm{taperedMeshDOF}(\mu, M) \le (1 / 2) \mu M (M + 1) + M + 1$. -/
theorem taperedMeshDOF_upper_bound {μ : ℝ} (hμ : 0 ≤ μ) (M : ℕ) :
    (taperedMeshDOF μ M : ℝ) ≤ (1 / 2) * μ * (M : ℝ) * ((M : ℝ) + 1) + (M : ℝ) + 1 := by
  rw [taperedMeshDOF_def]
  have hle_sum : (∑ j : Fin M, (Nat.ceil (μ * ((M - j.1 : ℕ) : ℝ)) : ℝ)) ≤
      ∑ j : Fin M, (μ * ((M - j.1 : ℕ) : ℝ) + 1) := Finset.sum_le_sum fun j _ ↦ by
    have hnn := mul_nonneg hμ (Nat.cast_nonneg (M - j.1))
    rcases eq_or_lt_of_le hnn with h0 | _
    · rw [← h0, Nat.ceil_zero]; norm_num
    · exact (Nat.ceil_lt_add_one hnn).le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sub_fin_cast, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, mul_one] at hle_sum
  push_cast; linarith

/-- Quadratic lower bound $\mu M^2 \le \mathrm{uniformMeshDOF}(\mu, M)$ for $\mu \ge 0$. -/
theorem uniformMeshDOF_lower_bound {μ : ℝ} (_hμ : 0 ≤ μ) (M : ℕ) :
    μ * (M : ℝ) ^ 2 ≤ (uniformMeshDOF μ M : ℝ) := by
  rw [uniformMeshDOF_def]; push_cast
  nlinarith [Nat.le_ceil (μ * (M : ℝ)), Nat.cast_nonneg (α := ℝ) M]

/-- Quadratic upper bound $\mathrm{uniformMeshDOF}(\mu, M) \le \mu M^2 + M + 1$ for $\mu \ge 0$. -/
theorem uniformMeshDOF_upper_bound {μ : ℝ} (hμ : 0 ≤ μ) (M : ℕ) :
    (uniformMeshDOF μ M : ℝ) ≤ μ * (M : ℝ) ^ 2 + (M : ℝ) + 1 := by
  rw [uniformMeshDOF_def]; push_cast
  have := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (mul_nonneg hμ (Nat.cast_nonneg M))).le
    (Nat.cast_nonneg M)
  linarith

/-- **Asymptotic factor-of-$2$ DOF ratio**: tapered 1D $hp$ meshes use half the DOFs of uniform
geometric meshes. -/
theorem tendsto_taperedMeshDOF_div_uniformMeshDOF {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun M : ℕ ↦ (taperedMeshDOF μ M : ℝ) / (uniformMeshDOF μ M : ℝ))
      Filter.atTop (𝓝 (1 / 2)) := by
  have h_inv_nat : Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h_inv_sq : Tendsto (fun M : ℕ ↦ ((M : ℝ) ^ 2)⁻¹) Filter.atTop (𝓝 0) := by
    simpa [inv_pow] using h_inv_nat.pow 2
  have hlim_quad : ∀ (seq : ℕ → ℕ) (a b : ℝ),
      (∀ M : ℕ, a * (μ * (M : ℝ) ^ 2) ≤ (seq M : ℝ)) →
      (∀ M : ℕ, (seq M : ℝ) ≤ a * (μ * (M : ℝ) ^ 2) + b * (M : ℝ) + 1) →
      Tendsto (fun M : ℕ ↦ (seq M : ℝ) / (μ * (M : ℝ) ^ 2)) Filter.atTop (𝓝 a) := by
    intro seq a b hlo hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (f := fun M : ℕ ↦ (seq M : ℝ) / (μ * (M : ℝ) ^ 2)) (g := fun _ ↦ a)
      (h := fun M ↦ a + (b / μ) * (M : ℝ)⁻¹ + μ⁻¹ * ((M : ℝ) ^ 2)⁻¹) tendsto_const_nhds ?_ ?_ ?_
    · simpa using ((tendsto_const_nhds (x := a)).add
        (tendsto_const_nhds.mul h_inv_nat)).add (tendsto_const_nhds.mul h_inv_sq)
    · filter_upwards [eventually_ge_atTop 1] with M hM
      exact (le_div_iff₀ (mul_pos hμ (sq_pos_of_pos (Nat.cast_pos.mpr hM)))).mpr (hlo M)
    · filter_upwards [eventually_ge_atTop 1] with M hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      rw [div_le_iff₀ (mul_pos hμ (sq_pos_of_pos hM_pos))]
      exact (hhi M).trans_eq (by field_simp [hμ.ne', hM_pos.ne'])
  have h_num := hlim_quad (taperedMeshDOF μ) (1 / 2) ((1 / 2) * μ + 1)
    (fun M ↦ (taperedMeshDOF_lower_bound hμ.le M).trans_eq' (by ring))
    (fun M ↦ (taperedMeshDOF_upper_bound hμ.le M).trans_eq (by ring))
  have h_den := hlim_quad (uniformMeshDOF μ) 1 1
    (fun M ↦ (uniformMeshDOF_lower_bound hμ.le M).trans_eq' (by ring))
    (fun M ↦ (uniformMeshDOF_upper_bound hμ.le M).trans_eq (by ring))
  have hq := h_num.div h_den one_ne_zero; rw [div_one] at hq
  refine hq.congr' (eventually_ge_atTop 1 |>.mono fun M hM ↦ ?_)
  have hden_ne : μ * (M : ℝ) ^ 2 ≠ 0 := (mul_pos hμ (sq_pos_of_pos (Nat.cast_pos.mpr hM))).ne'
  change ((taperedMeshDOF μ M : ℝ) / (μ * (M : ℝ) ^ 2)) /
      ((uniformMeshDOF μ M : ℝ) / (μ * (M : ℝ) ^ 2)) = _
  field_simp [hden_ne]

end TaperedDensityAndDOF

/-! ### 2. Interval Power Functions, Affine Scaling, and DeVore–Scherer Steps 1–5 -/

section DeVoreScherer

/-- Continuous restriction of $x \mapsto \sqrt{x}$ to `[a, b]` ($0 \le a$). -/
noncomputable def sqrtOnIcc (a b : ℝ) (_ha : 0 ≤ a) : C(Set.Icc a b, ℝ) :=
  ⟨fun x ↦ Real.sqrt x.1, Real.continuous_sqrt.comp continuous_subtype_val⟩

theorem sqrtOnIcc_def (a b : ℝ) (ha : 0 ≤ a) :
    sqrtOnIcc a b ha = ⟨fun x ↦ Real.sqrt x.1, Real.continuous_sqrt.comp continuous_subtype_val⟩ :=
  by rfl

@[simp, grind =]
theorem sqrtOnIcc_apply (a b : ℝ) (ha : 0 ≤ a) (x : Set.Icc a b) :
    sqrtOnIcc a b ha x = Real.sqrt x.1 := by rfl

/-- On `[0, 1]`, `sqrtOnIcc 0 1 le_rfl` coincides with `modelSqrt`. -/
theorem sqrtOnIcc_zero_one_eq_modelSqrt : sqrtOnIcc 0 1 le_rfl = modelSqrt := by
  ext x; rw [sqrtOnIcc_apply, modelSqrt_apply]

/-- Continuous restriction of $x \mapsto \sqrt{2x}$ to `[1 / 4, 1 / 2]`. -/
noncomputable def sqrtTwoMulOnQuarterHalf : C(Set.Icc (1 / 4 : ℝ) (1 / 2), ℝ) :=
  ⟨fun x ↦ Real.sqrt (2 * x.1),
    Real.continuous_sqrt.comp (continuous_const.mul continuous_subtype_val)⟩

theorem sqrtTwoMulOnQuarterHalf_def :
    sqrtTwoMulOnQuarterHalf = ⟨fun x ↦ Real.sqrt (2 * x.1),
      Real.continuous_sqrt.comp (continuous_const.mul continuous_subtype_val)⟩ := by rfl

@[simp, grind =]
theorem sqrtTwoMulOnQuarterHalf_apply (x : Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    sqrtTwoMulOnQuarterHalf x = Real.sqrt (2 * x.1) := by rfl

/-- Continuous restriction of $x \mapsto x^\alpha$ ($\alpha > 0$) to `[a, b]` ($0 \le a$). -/
noncomputable def rpowOnIcc (α a b : ℝ) (hα : 0 < α) (_ha : 0 ≤ a) : C(Set.Icc a b, ℝ) :=
  ⟨fun x ↦ x.1 ^ α, continuous_subtype_val.rpow_const fun _ ↦ Or.inr hα.le⟩

theorem rpowOnIcc_def (α a b : ℝ) (hα : 0 < α) (ha : 0 ≤ a) :
    rpowOnIcc α a b hα ha =
      ⟨fun x ↦ x.1 ^ α, continuous_subtype_val.rpow_const fun _ ↦ Or.inr hα.le⟩ := by rfl

@[simp, grind =]
theorem rpowOnIcc_apply (α a b : ℝ) (hα : 0 < α) (ha : 0 ≤ a) (x : Set.Icc a b) :
    rpowOnIcc α a b hα ha x = x.1 ^ α := by rfl

/-- At $\alpha = 1 / 2$, `rpowOnIcc` agrees with `sqrtOnIcc`. -/
theorem rpowOnIcc_one_half (a b : ℝ) (ha : 0 ≤ a) :
    rpowOnIcc (1 / 2) a b (by norm_num) ha = sqrtOnIcc a b ha := by
  ext x; rw [rpowOnIcc_apply, sqrtOnIcc_apply, Real.sqrt_eq_rpow]

/-- Positive dilation map `Set.Icc a b → Set.Icc (c * a) (c * b)` sending $x \mapsto c x$. -/
noncomputable def dilationIccMap (c a b : ℝ) (hc : 0 ≤ c) :
    C(Set.Icc a b, Set.Icc (c * a) (c * b)) :=
  ⟨fun x ↦ ⟨c * x.1, mul_le_mul_of_nonneg_left x.2.1 hc, mul_le_mul_of_nonneg_left x.2.2 hc⟩,
    Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _⟩

@[simp, grind =]
theorem coe_dilationIccMap_apply (c a b : ℝ) (hc : 0 ≤ c) (x : Set.Icc a b) :
    (dilationIccMap c a b hc x : ℝ) = c * x.1 := by rfl

/-- Canonical affine map `Set.Icc (-1) 1 → Set.Icc a b` for $a \le b$. -/
noncomputable def unitToIccMap (a b : ℝ) (hab : a ≤ b) : C(Set.Icc (-1 : ℝ) 1, Set.Icc a b) :=
  ⟨fun t ↦ ⟨(a + b) / 2 + ((b - a) / 2) * t.1,
      by nlinarith [t.2.1, t.2.2, sub_nonneg.mpr hab],
      by nlinarith [t.2.1, t.2.2, sub_nonneg.mpr hab]⟩,
    Continuous.subtype_mk (continuous_const.add (continuous_const.mul continuous_subtype_val)) _⟩

@[simp, grind =]
theorem coe_unitToIccMap_apply (a b : ℝ) (hab : a ≤ b) (t : Set.Icc (-1 : ℝ) 1) :
    (unitToIccMap a b hab t : ℝ) = (a + b) / 2 + ((b - a) / 2) * t.1 := by rfl

private lemma comp_degreeLE_linear {c b₀ : ℝ} {d : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ d) :
    p.comp (Polynomial.C c * Polynomial.X + Polynomial.C b₀) ∈ Polynomial.degreeLE ℝ d := by
  have hq : (Polynomial.C c * Polynomial.X + Polynomial.C b₀).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X (R := ℝ)).le)
      (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
  rw [Polynomial.mem_degreeLE, ← Polynomial.natDegree_le_iff_degree_le] at hp ⊢
  exact Polynomial.natDegree_comp_le.trans (by nlinarith)

private lemma bestUniformError_comp_affine_eq {c b₀ a b a' b' : ℝ} (hc : 0 < c)
    (ha' : a' = c * a + b₀) (hb' : b' = c * b + b₀) (d : ℕ)
    (φ : C(Set.Icc a b, Set.Icc a' b')) (hφ : ∀ x : Set.Icc a b, (φ x : ℝ) = c * x.1 + b₀)
    (g : C(Set.Icc a' b', ℝ)) :
    Polynomial.bestUniformError a b d (g.comp φ) = Polynomial.bestUniformError a' b' d g := by
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    have hy_lo : c * a + b₀ ≤ y.1 := by rw [← ha']; exact y.2.1
    have hy_hi : y.1 ≤ c * b + b₀ := by rw [← hb']; exact y.2.2
    refine ⟨⟨(y.1 - b₀) / c, (le_div_iff₀ hc).mpr (by linarith),
      (div_le_iff₀ hc).mpr (by linarith)⟩, Subtype.ext ?_⟩
    rw [hφ]; field_simp [hc.ne']; ring
  have hnorm_comp : ∀ h : C(Set.Icc a' b', ℝ), ‖h.comp φ‖ = ‖h‖ := fun h ↦
    le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg h)).mpr fun x ↦ h.norm_coe_le_norm (φ x))
      ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y ↦ by
        obtain ⟨x, rfl⟩ := hφ_surj y; exact (h.comp φ).norm_coe_le_norm x)
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hp_err⟩ := Polynomial.exists_bestUniformApproximant a' b' d g
    have hcomp_eq : (p.comp (Polynomial.C c * Polynomial.X + Polynomial.C b₀)).toContinuousMapOn
        (Set.Icc a b) = (p.toContinuousMapOn (Set.Icc a' b')).comp φ := by ext x; simp [hφ x]
    calc Polynomial.bestUniformError a b d (g.comp φ)
        ≤ ‖g.comp φ - (p.comp _).toContinuousMapOn (Set.Icc a b)‖ :=
          Polynomial.bestUniformError_le_of_mem_degreeLE _ (comp_degreeLE_linear hp)
      _ = Polynomial.bestUniformError a' b' d g := by
          rw [hcomp_eq]; change ‖(g - p.toContinuousMapOn (Set.Icc a' b')).comp φ‖ = _
          rw [hnorm_comp, hp_err]
  · obtain ⟨r, hr, hr_err⟩ := Polynomial.exists_bestUniformApproximant a b d (g.comp φ)
    let qInv : ℝ[X] := Polynomial.C c⁻¹ * Polynomial.X + Polynomial.C (-b₀ / c)
    have hcomp_eq : ((r.comp qInv).toContinuousMapOn (Set.Icc a' b')).comp φ =
        r.toContinuousMapOn (Set.Icc a b) := by
      ext x; simp only [ContinuousMap.comp_apply, Polynomial.toContinuousMapOn_apply,
        Polynomial.toContinuousMap_apply, Polynomial.eval_comp, hφ x]
      congr 1; dsimp [qInv]; simp; field_simp [hc.ne']; ring
    calc Polynomial.bestUniformError a' b' d g
        ≤ ‖g - (r.comp qInv).toContinuousMapOn (Set.Icc a' b')‖ :=
          Polynomial.bestUniformError_le_of_mem_degreeLE _ (comp_degreeLE_linear hr)
      _ = ‖(g - (r.comp qInv).toContinuousMapOn (Set.Icc a' b')).comp φ‖ := (hnorm_comp _).symm
      _ = Polynomial.bestUniformError a b d (g.comp φ) := by
          change ‖g.comp φ - ((r.comp qInv).toContinuousMapOn (Set.Icc a' b')).comp φ‖ = _
          rw [hcomp_eq]; exact hr_err

/-- **Positive dilation invariance** of `Polynomial.bestUniformError`. -/
theorem bestUniformError_comp_dilationIccMap {c a b : ℝ} (hc : 0 < c) (d : ℕ)
    (g : C(Set.Icc (c * a) (c * b), ℝ)) :
    Polynomial.bestUniformError a b d (g.comp (dilationIccMap c a b hc.le)) =
      Polynomial.bestUniformError (c * a) (c * b) d g :=
  bestUniformError_comp_affine_eq hc (add_zero _).symm (add_zero _).symm d
    (dilationIccMap c a b hc.le) (fun x ↦ by simp) g

/-- **Affine pullback invariance** from `[a, b]` ($a < b$) to `[-1, 1]` via `unitToIccMap`. -/
theorem bestUniformError_comp_unitToIccMap {a b : ℝ} (hab : a < b) (d : ℕ)
    (g : C(Set.Icc a b, ℝ)) :
    Polynomial.bestUniformError (-1) 1 d (g.comp (unitToIccMap a b hab.le)) =
      Polynomial.bestUniformError a b d g :=
  bestUniformError_comp_affine_eq (c := (b - a) / 2) (b₀ := (a + b) / 2)
    (div_pos (sub_pos.mpr hab) zero_lt_two) (by ring) (by ring) d
    (unitToIccMap a b hab.le) (fun t ↦ by simp [add_comm]) g

private lemma bestUniformError_smul_le (a b : ℝ) (d : ℕ) (κ : ℝ) (f : C(Set.Icc a b, ℝ)) :
    Polynomial.bestUniformError a b d (κ • f) ≤ |κ| * Polynomial.bestUniformError a b d f := by
  obtain ⟨p, hp, hp_err⟩ := Polynomial.exists_bestUniformApproximant a b d f
  have hsmul : (κ • p).toContinuousMapOn (Set.Icc a b) =
      κ • (p.toContinuousMapOn (Set.Icc a b)) := by ext x; simp [smul_eq_mul]
  calc Polynomial.bestUniformError a b d (κ • f)
      ≤ ‖κ • f - (κ • p).toContinuousMapOn (Set.Icc a b)‖ :=
        Polynomial.bestUniformError_le_of_mem_degreeLE _ (Submodule.smul_mem _ _ hp)
    _ = |κ| * Polynomial.bestUniformError a b d f := by
        rw [hsmul, ← smul_sub, norm_smul, Real.norm_eq_abs, hp_err]

/-- **Homogeneous scaling** of `Polynomial.bestUniformError`. -/
theorem bestUniformError_smul (a b : ℝ) (d : ℕ) (κ : ℝ) (f : C(Set.Icc a b, ℝ)) :
    Polynomial.bestUniformError a b d (κ • f) = |κ| * Polynomial.bestUniformError a b d f := by
  rcases eq_or_ne κ 0 with rfl | hκ
  · simp
  · refine le_antisymm (bestUniformError_smul_le a b d κ f) ?_
    have hinv := bestUniformError_smul_le a b d κ⁻¹ (κ • f)
    rw [inv_smul_smul₀ hκ, abs_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (abs_nonneg κ)
    rwa [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hκ), one_mul] at hmul

/-- **DeVore–Scherer Step 1**: best degree-$d$ approximation of $\sqrt{2x}$ on $[1/4, 1/2]$ equals
that of $\sqrt{x}$ on $[1/2, 1]$. -/
theorem bestUniformError_sqrtTwoMul_quarter_half_eq (d : ℕ) :
    Polynomial.bestUniformError (1 / 4) (1 / 2) d sqrtTwoMulOnQuarterHalf =
      Polynomial.bestUniformError (1 / 2) 1 d (sqrtOnIcc (1 / 2) 1 (by norm_num)) := by
  let φ : C(Set.Icc (1 / 4 : ℝ) (1 / 2), Set.Icc (1 / 2 : ℝ) 1) :=
    ⟨fun x ↦ ⟨2 * x.1, by linarith [x.2.1], by linarith [x.2.2]⟩,
      Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _⟩
  rw [show sqrtTwoMulOnQuarterHalf = (sqrtOnIcc (1 / 2) 1 (by norm_num)).comp φ by ext x; simp [φ]]
  exact bestUniformError_comp_affine_eq (b₀ := 0) two_pos (by norm_num) (by norm_num) d φ
    (fun _ ↦ by simp [φ]) _

/-- **DeVore–Scherer Step 2**: best degree-$d$ error of $\sqrt{x}$ on $[1/4, 1/2]$ is
$(\sqrt{2})^{-1}$ times that on $[1/2, 1]$. -/
theorem bestUniformError_sqrt_quarter_half_eq (d : ℕ) :
    Polynomial.bestUniformError (1 / 4) (1 / 2) d (sqrtOnIcc (1 / 4) (1 / 2) (by norm_num)) =
      (Real.sqrt 2)⁻¹ *
        Polynomial.bestUniformError (1 / 2) 1 d (sqrtOnIcc (1 / 2) 1 (by norm_num)) := by
  have hsmul : sqrtOnIcc (1 / 4) (1 / 2) (by norm_num) =
      (Real.sqrt 2)⁻¹ • sqrtTwoMulOnQuarterHalf := by
    ext x; rw [sqrtOnIcc_apply, ContinuousMap.smul_apply, smul_eq_mul,
      sqrtTwoMulOnQuarterHalf_apply, Real.sqrt_mul zero_le_two, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', one_mul]
  rw [hsmul, bestUniformError_smul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
    bestUniformError_sqrtTwoMul_quarter_half_eq]

/-- **DeVore–Scherer Step 5 (general geometric mesh)** on $[\sigma^{j+1}, \sigma^j]$
($\sigma > 0$). -/
theorem bestUniformError_rpow_geom_layer {α σ : ℝ} (hα : 0 < α) (hσ0 : 0 < σ) (j d : ℕ) :
    Polynomial.bestUniformError (σ ^ (j + 1)) (σ ^ j) d
        (rpowOnIcc α (σ ^ (j + 1)) (σ ^ j) hα (by positivity)) =
      (σ ^ α) ^ j * Polynomial.bestUniformError σ 1 d (rpowOnIcc α σ 1 hα hσ0.le) := by
  let c : ℝ := (σ ^ j)⁻¹; have hc_pos : 0 < c := inv_pos.mpr (pow_pos hσ0 j)
  have hσ_mul : c * σ ^ (j + 1) = σ := by
    dsimp [c]; rw [pow_succ]; field_simp [(pow_pos hσ0 j).ne']
  have h1_mul : c * σ ^ j = 1 := inv_mul_cancel₀ (pow_pos hσ0 j).ne'
  let φ : C(Set.Icc (σ ^ (j + 1)) (σ ^ j), Set.Icc σ 1) :=
    ⟨fun x ↦ ⟨c * x.1, by have := mul_le_mul_of_nonneg_left x.2.1 hc_pos.le; linarith,
        by have := mul_le_mul_of_nonneg_left x.2.2 hc_pos.le; linarith⟩,
      Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _⟩
  have hlayer : rpowOnIcc α (σ ^ (j + 1)) (σ ^ j) hα (by positivity) =
      ((σ ^ α) ^ j) • ((rpowOnIcc α σ 1 hα hσ0.le).comp φ) := by
    ext x; simp only [rpowOnIcc_apply, ContinuousMap.smul_apply, smul_eq_mul,
      ContinuousMap.comp_apply]
    have hpow_eq : (σ ^ j) ^ α = (σ ^ α) ^ j := by
      rw [← Real.rpow_natCast σ j, ← Real.rpow_mul hσ0.le, mul_comm, Real.rpow_mul hσ0.le,
        Real.rpow_natCast]
    conv_lhs => rw [show x.1 = σ ^ j * (c * x.1) by dsimp [c]; field_simp [(pow_pos hσ0 j).ne']]
    rw [Real.mul_rpow (pow_pos hσ0 j).le (mul_nonneg hc_pos.le (le_trans (by positivity) x.2.1)),
      hpow_eq]; rfl
  rw [hlayer, bestUniformError_smul, abs_of_nonneg (pow_nonneg (Real.rpow_nonneg hσ0.le α) j),
    bestUniformError_comp_affine_eq (b₀ := 0) hc_pos (by linarith [hσ_mul]) (by linarith [h1_mul])
      d φ (fun _ ↦ by simp [φ]) _]

/-- **DeVore–Scherer Step 5 (dyadic mesh)** for $\sqrt{x}$ on $[2^{-(j+1)}, 2^{-j}]$. -/
theorem bestUniformError_sqrt_dyadic_layer (j d : ℕ) :
    Polynomial.bestUniformError ((1 / 2 : ℝ) ^ (j + 1)) ((1 / 2 : ℝ) ^ j) d
        (sqrtOnIcc ((1 / 2 : ℝ) ^ (j + 1)) ((1 / 2 : ℝ) ^ j) (by positivity)) =
      ((Real.sqrt 2)⁻¹) ^ j *
        Polynomial.bestUniformError (1 / 2) 1 d (sqrtOnIcc (1 / 2) 1 (by norm_num)) := by
  have h := bestUniformError_rpow_geom_layer (α := 1 / 2) (σ := 1 / 2) (by norm_num) (by norm_num)
    j d
  have hrpow : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
  simpa only [rpowOnIcc_one_half, hrpow] using h

/-- Optimal Bernstein ellipse parameter $(\sqrt{2} + 1)^2 = 3 + 2\sqrt{2}$. -/
noncomputable def optimalSqrtBernsteinRho : ℝ := (Real.sqrt 2 + 1) ^ 2

theorem optimalSqrtBernsteinRho_def : optimalSqrtBernsteinRho = (Real.sqrt 2 + 1) ^ 2 := by rfl

/-- Optimal geometric mesh grading ratio $(\sqrt{2} - 1)^2 = 3 - 2\sqrt{2} \approx 0.172$. -/
noncomputable def optimalGradingFactor : ℝ := (Real.sqrt 2 - 1) ^ 2

theorem optimalGradingFactor_def : optimalGradingFactor = (Real.sqrt 2 - 1) ^ 2 := by rfl

/-- Reciprocal identity $(\sqrt{2} + 1)^2 (\sqrt{2} - 1)^2 = 1$. -/
theorem optimalSqrtBernsteinRho_mul_optimalGradingFactor :
    optimalSqrtBernsteinRho * optimalGradingFactor = 1 := by
  rw [optimalSqrtBernsteinRho_def, optimalGradingFactor_def, ← mul_pow]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two; nlinarith

/-- Lower bound `1 < optimalSqrtBernsteinRho`. -/
theorem one_lt_optimalSqrtBernsteinRho : 1 < optimalSqrtBernsteinRho := by
  rw [optimalSqrtBernsteinRho_def]; nlinarith [Real.sqrt_pos.mpr two_pos]

/-- Lower bound `5 < optimalSqrtBernsteinRho` ($3 + 2\sqrt{2} > 5$). -/
theorem five_lt_optimalSqrtBernsteinRho : 5 < optimalSqrtBernsteinRho := by
  rw [optimalSqrtBernsteinRho_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num); nlinarith

/-- Semi-major axis identity: `(optimalSqrtBernsteinRho + optimalSqrtBernsteinRho⁻¹) / 2 = 3`. -/
theorem bernsteinSemiMajor_optimalSqrtBernsteinRho :
    Complex.bernsteinSemiMajor optimalSqrtBernsteinRho = 3 ∧
      (optimalSqrtBernsteinRho + optimalSqrtBernsteinRho⁻¹) / 2 = 3 := by
  have hinv := inv_eq_of_mul_eq_one_right optimalSqrtBernsteinRho_mul_optimalGradingFactor
  have hsum : (optimalSqrtBernsteinRho + optimalSqrtBernsteinRho⁻¹) / 2 = 3 := by
    rw [hinv, optimalSqrtBernsteinRho_def, optimalGradingFactor_def]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two; linarith
  exact ⟨by rw [Complex.bernsteinSemiMajor_def, hsum], hsum⟩

/-- Quantitative numerical bounds $0.171 < (\sqrt{2} - 1)^2 < 0.172$. -/
theorem optimalGradingFactor_bounds :
    0.171 < optimalGradingFactor ∧ optimalGradingFactor < 0.172 := by
  rw [optimalGradingFactor_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hlo : (1.414 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt 2 < (1.4145 : ℝ) := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  constructor <;> nlinarith

/-- Maximal Bernstein-ellipse parameter $(1 + \sqrt{\sigma}) / (1 - \sqrt{\sigma})$ on
$[\sigma, 1]$. -/
noncomputable def maxGeomBernsteinRho (σ : ℝ) : ℝ := (1 + Real.sqrt σ) / (1 - Real.sqrt σ)

theorem maxGeomBernsteinRho_def (σ : ℝ) :
    maxGeomBernsteinRho σ = (1 + Real.sqrt σ) / (1 - Real.sqrt σ) := by rfl

/-- At $\sigma = 1 / 2$, `maxGeomBernsteinRho (1 / 2)` equals `optimalSqrtBernsteinRho`. -/
theorem maxGeomBernsteinRho_one_half : maxGeomBernsteinRho (1 / 2) = optimalSqrtBernsteinRho := by
  rw [maxGeomBernsteinRho_def, optimalSqrtBernsteinRho_def]
  have hsqrt : Real.sqrt (1 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsub_ne : Real.sqrt 2 - 1 ≠ 0 := by
    linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)]
  rw [hsqrt]; field_simp [(Real.sqrt_pos.mpr two_pos).ne', hsub_ne]; nlinarith

private lemma bernsteinSemiMajor_lt_of_lt {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    Complex.bernsteinSemiMajor x < Complex.bernsteinSemiMajor y := by
  have hx0 : 0 < x := zero_lt_one.trans hx; have hy0 : 0 < y := hx0.trans hxy
  have hdiff : Complex.bernsteinSemiMajor y - Complex.bernsteinSemiMajor x =
      (y - x) * (x * y - 1) / (2 * x * y) := by
    rw [Complex.bernsteinSemiMajor_def, Complex.bernsteinSemiMajor_def]; field_simp; ring
  have hpos : 0 < (y - x) * (x * y - 1) / (2 * x * y) :=
    div_pos (mul_pos (sub_pos.mpr hxy) (by nlinarith : 0 < x * y - 1))
      (mul_pos (mul_pos two_pos hx0) hy0)
  linarith

private lemma bernsteinSemiMajor_maxGeomBernsteinRho {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    Complex.bernsteinSemiMajor (maxGeomBernsteinRho σ) = (1 + σ) / (1 - σ) := by
  rw [Complex.bernsteinSemiMajor_def, maxGeomBernsteinRho_def]
  have hu_lt : Real.sqrt σ < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using hσ1)
  have hu_sq : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ0.le
  field_simp [(by linarith : 1 - Real.sqrt σ ≠ 0), (by linarith [Real.sqrt_pos.mpr hσ0] :
    1 + Real.sqrt σ ≠ 0), (by linarith : 1 - σ ≠ 0)]
  nlinarith

private lemma abs_re_lt_and_norm_le_of_mem_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) {z : ℂ}
    (hz : z ∈ Complex.bernsteinEllipse ρ) :
    |z.re| < Complex.bernsteinSemiMajor ρ ∧ ‖z‖ ≤ ρ := by
  rw [Complex.mem_bernsteinEllipse_iff hρ] at hz
  have ha := Complex.bernsteinSemiMajor_pos (zero_lt_one.trans hρ)
  have hb := Complex.bernsteinSemiMinor_pos hρ
  have hre : |z.re| < Complex.bernsteinSemiMajor ρ := by
    simpa [abs_of_pos ha] using sq_lt_sq.mp ((div_lt_one (sq_pos_of_pos ha)).mp (by
      rw [← div_pow]; nlinarith [sq_nonneg (z.im / Complex.bernsteinSemiMinor ρ)]))
  have him : |z.im| < Complex.bernsteinSemiMinor ρ := by
    simpa [abs_of_pos hb] using sq_lt_sq.mp ((div_lt_one (sq_pos_of_pos hb)).mp (by
      rw [← div_pow]; nlinarith [sq_nonneg (z.re / Complex.bernsteinSemiMajor ρ)]))
  have hsum : Complex.bernsteinSemiMajor ρ + Complex.bernsteinSemiMinor ρ = ρ := by
    rw [Complex.bernsteinSemiMajor_def, Complex.bernsteinSemiMinor_def]; ring
  exact ⟨hre, (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)⟩

private lemma bestUniformError_rpow_sigma_one_bound {α σ ρ M : ℝ} (hα : 0 < α) (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (hρ1 : 1 < ρ) (ha_lt : Complex.bernsteinSemiMajor ρ < (1 + σ) / (1 - σ))
    (hM_bound : ((σ + 1) / 2 + (1 - σ) / 2 * ρ) ^ α ≤ M) (d : ℕ) :
    Polynomial.bestUniformError σ 1 d (rpowOnIcc α σ 1 hα hσ0.le) ≤
      2 * M * ρ ^ (-(d : ℤ)) / (ρ - 1) := by
  let a₀ : ℝ := (σ + 1) / 2; let b₀ : ℝ := (1 - σ) / 2
  have hb₀_pos : 0 < b₀ := by dsimp [b₀]; linarith
  let w : ℂ → ℂ := fun z ↦ (a₀ : ℂ) + (b₀ : ℂ) * z
  let F : ℂ → ℂ := fun z ↦ Complex.exp ((α : ℂ) * Complex.log (w z))
  have hw_slit : ∀ z ∈ Complex.bernsteinEllipse ρ, w z ∈ Complex.slitPlane := fun z hz ↦ by
    have hre_gt : -((1 + σ) / (1 - σ)) < z.re := by
      linarith [neg_lt_of_abs_lt (abs_re_lt_and_norm_le_of_mem_bernsteinEllipse hρ1 hz).1]
    have hsum : a₀ + b₀ * (-((1 + σ) / (1 - σ))) = 0 := by
      dsimp [a₀, b₀]; field_simp [(sub_pos.mpr hσ1).ne']; ring
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (by
      simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
        sub_zero]; linarith [mul_lt_mul_of_pos_left hre_gt hb₀_pos]))
  have hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ) := fun z hz ↦
    (Complex.differentiableAt_exp.comp z ((differentiableAt_const (α : ℂ)).mul
      ((Complex.differentiableAt_log (hw_slit z hz)).comp z ((differentiableAt_const _).add
        ((differentiableAt_const _).mul differentiableAt_id))))).differentiableWithinAt
  let fPull : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    (rpowOnIcc α σ 1 hα hσ0.le).comp (unitToIccMap σ 1 hσ1.le)
  have hF_ext : ∀ t : Set.Icc (-1 : ℝ) 1, F (t.1 : ℂ) = (fPull t : ℂ) := fun t ↦ by
    let u : ℝ := a₀ + b₀ * t.1
    have hu_pos : 0 < u := by dsimp [u, a₀, b₀]; nlinarith [t.2.1, t.2.2]
    change Complex.exp ((α : ℂ) * Complex.log (w (t.1 : ℂ))) = ((u ^ α : ℝ) : ℂ)
    rw [show w (t.1 : ℂ) = (u : ℂ) by simp [w, u], (Complex.ofReal_log hu_pos.le).symm,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos hu_pos]
  have hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M := fun z hz ↦ by
    have hnorm_z := (abs_re_lt_and_norm_le_of_mem_bernsteinEllipse hρ1 hz).2
    have hw_norm_pos : 0 < ‖w z‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero (hw_slit z hz))
    have hw_norm_le : ‖w z‖ ≤ a₀ + b₀ * ρ :=
      (norm_add_le _ _).trans (by
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by dsimp [a₀]; positivity), Real.norm_of_nonneg hb₀_pos.le]; gcongr)
    rw [show ‖F z‖ = ‖w z‖ ^ α by dsimp [F]; rw [Complex.norm_exp, Complex.re_ofReal_mul,
      Complex.log_re, mul_comm, ← Real.rpow_def_of_pos hw_norm_pos]]
    exact (Real.rpow_le_rpow hw_norm_pos.le hw_norm_le hα.le).trans hM_bound
  have herr := Polynomial.Chebyshev.bestUniformError_le_of_differentiableOn_bernsteinEllipse
    hρ1 fPull hF_diff hF_ext hF_bound d
  rwa [bestUniformError_comp_unitToIccMap hσ1 d] at herr

/-- **DeVore–Scherer Step 3 (general interval $[\sigma, 1]$)**. -/
theorem exists_exp_poly_approx_rpow_sigma_one {α σ ρ : ℝ} (hα : 0 < α) (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (hρ1 : 1 < ρ) (hρ2 : ρ < maxGeomBernsteinRho σ) :
    ∃ K > 0, ∀ d : ℕ,
      Polynomial.bestUniformError σ 1 d (rpowOnIcc α σ 1 hα hσ0.le) ≤ K * ρ ^ (-(d : ℤ)) := by
  have ha_lt : Complex.bernsteinSemiMajor ρ < (1 + σ) / (1 - σ) := by
    rw [← bernsteinSemiMajor_maxGeomBernsteinRho hσ0 hσ1]; exact bernsteinSemiMajor_lt_of_lt hρ1 hρ2
  let M : ℝ := max 1 (((σ + 1) / 2 + (1 - σ) / 2 * ρ) ^ α)
  exact ⟨2 * M / (ρ - 1), div_pos (mul_pos two_pos (lt_max_of_lt_left one_pos)) (sub_pos.mpr hρ1),
    fun d ↦ (bestUniformError_rpow_sigma_one_bound hα hσ0 hσ1 hρ1 ha_lt (le_max_right _ _) d
      ).trans_eq (by ring)⟩

/-- Explicit Bernstein-ellipse constant bound for $\sqrt{x}$ on $[1 / 2, 1]$. -/
theorem bestUniformError_sqrt_half_one_le {ρ : ℝ} (hρ1 : 1 < ρ)
    (hρ2 : ρ < optimalSqrtBernsteinRho) (d : ℕ) :
    Polynomial.bestUniformError (1 / 2) 1 d (sqrtOnIcc (1 / 2) 1 (by norm_num)) ≤
      (4 / (ρ - 1)) * ρ ^ (-(d : ℤ)) := by
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2_lt : Real.sqrt 2 < 1.42 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hρ_lt6 : ρ < 6 := hρ2.trans (by rw [optimalSqrtBernsteinRho_def]; nlinarith)
  have ha_lt3 : Complex.bernsteinSemiMajor ρ < (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) := by
    rw [show (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 by norm_num,
      ← bernsteinSemiMajor_optimalSqrtBernsteinRho.1]
    exact bernsteinSemiMajor_lt_of_lt hρ1 hρ2
  have hM : (((1 / 2 : ℝ) + 1) / 2 + (1 - 1 / 2) / 2 * ρ) ^ (1 / 2 : ℝ) ≤ 2 := by
    rw [← Real.sqrt_eq_rpow]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    exact (Real.sqrt_le_sqrt (by linarith)).trans_eq h4
  have herr := bestUniformError_rpow_sigma_one_bound (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hρ1 ha_lt3 hM d
  rw [rpowOnIcc_one_half] at herr; exact herr.trans_eq (by ring)

/-- **DeVore–Scherer Step 3 ($\sqrt{x}$ on $[1 / 2, 1]$)**. -/
theorem exists_exp_poly_approx_sqrt_half_one {ρ : ℝ} (hρ1 : 1 < ρ)
    (hρ2 : ρ < optimalSqrtBernsteinRho) :
    ∃ K > 0, ∀ d : ℕ,
      Polynomial.bestUniformError (1 / 2) 1 d (sqrtOnIcc (1 / 2) 1 (by norm_num)) ≤
        K * ρ ^ (-(d : ℤ)) :=
  ⟨4 / (ρ - 1), div_pos (by norm_num) (sub_pos.mpr hρ1),
    bestUniformError_sqrt_half_one_le hρ1 hρ2⟩

/-- Linear degree-tapering slope $\mu = \frac{\log 2}{2 \log \rho}$ for dyadic $hp$ meshes. -/
noncomputable def sqrtLayerSlope (ρ : ℝ) : ℝ := Real.log 2 / (2 * Real.log ρ)

theorem sqrtLayerSlope_def (ρ : ℝ) : sqrtLayerSlope ρ = Real.log 2 / (2 * Real.log ρ) := by rfl

/-- Positivity of `sqrtLayerSlope ρ` for $\rho > 1$. -/
theorem sqrtLayerSlope_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < sqrtLayerSlope ρ :=
  div_pos (Real.log_pos one_lt_two) (mul_pos two_pos (Real.log_pos hρ))

private lemma inv_sqrt_two_pow_eq_exp (m : ℕ) :
    ((Real.sqrt 2)⁻¹) ^ m = Real.exp (-(Real.log 2 / 2) * (m : ℝ)) := by
  have hbase : (Real.sqrt 2)⁻¹ = Real.exp (-(Real.log 2 / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg zero_le_two, Real.rpow_def_of_pos two_pos]; congr 1; ring
  rw [hbase, ← Real.exp_nat_mul]; congr 1; ring

private lemma rho_neg_zpow_le_of_ceil_slope {ρ : ℝ} (hρ : 1 < ρ) (m : ℕ) :
    ρ ^ (-(Nat.ceil (sqrtLayerSlope ρ * (m : ℝ)) : ℤ)) ≤ ((Real.sqrt 2)⁻¹) ^ m := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ; have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  let d : ℕ := Nat.ceil (sqrtLayerSlope ρ * (m : ℝ))
  rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast ρ d, Real.rpow_def_of_pos hρ0, ← Real.exp_neg,
    show -(Real.log ρ * (d : ℝ)) = -(d : ℝ) * Real.log ρ by ring, inv_sqrt_two_pow_eq_exp,
    Real.exp_le_exp]
  have hmul := mul_le_mul_of_nonneg_right (Nat.le_ceil (sqrtLayerSlope ρ * (m : ℝ))) hlogρ.le
  have hcancel : sqrtLayerSlope ρ * (m : ℝ) * Real.log ρ = (Real.log 2 / 2) * (m : ℝ) := by
    rw [sqrtLayerSlope_def]; field_simp [hlogρ.ne']
  linarith

/-- Explicit constant form of DeVore–Scherer Step 4 on dyadic layer $j < M$. -/
theorem bestUniformError_sqrt_dyadic_layer_le_of_linear_taper_explicit {ρ : ℝ} (hρ1 : 1 < ρ)
    (hρ2 : ρ < optimalSqrtBernsteinRho) (M : ℕ) (j : Fin M) :
    Polynomial.bestUniformError ((1 / 2 : ℝ) ^ (j.1 + 1)) ((1 / 2 : ℝ) ^ j.1)
        (Nat.ceil (sqrtLayerSlope ρ * ((M - j.1 : ℕ) : ℝ)))
        (sqrtOnIcc ((1 / 2 : ℝ) ^ (j.1 + 1)) ((1 / 2 : ℝ) ^ j.1) (by positivity)) ≤
      (4 / (ρ - 1)) * ((Real.sqrt 2)⁻¹) ^ M := by
  let d : ℕ := Nat.ceil (sqrtLayerSlope ρ * ((M - j.1 : ℕ) : ℝ))
  have hpow_add : ((Real.sqrt 2)⁻¹) ^ j.1 * ((Real.sqrt 2)⁻¹) ^ (M - j.1) =
      ((Real.sqrt 2)⁻¹) ^ M := by rw [← pow_add, Nat.add_sub_of_le j.isLt.le]
  calc Polynomial.bestUniformError ((1 / 2 : ℝ) ^ (j.1 + 1)) ((1 / 2 : ℝ) ^ j.1) d
        (sqrtOnIcc ((1 / 2 : ℝ) ^ (j.1 + 1)) ((1 / 2 : ℝ) ^ j.1) (by positivity))
      = ((Real.sqrt 2)⁻¹) ^ j.1 *
          Polynomial.bestUniformError (1 / 2) 1 d (sqrtOnIcc (1 / 2) 1 (by norm_num)) :=
        bestUniformError_sqrt_dyadic_layer j.1 d
    _ ≤ ((Real.sqrt 2)⁻¹) ^ j.1 * ((4 / (ρ - 1)) * ρ ^ (-(d : ℤ))) := by
        gcongr; exact bestUniformError_sqrt_half_one_le hρ1 hρ2 d
    _ ≤ ((Real.sqrt 2)⁻¹) ^ j.1 * ((4 / (ρ - 1)) * ((Real.sqrt 2)⁻¹) ^ (M - j.1)) := by
        gcongr; exact rho_neg_zpow_le_of_ceil_slope hρ1 (M - j.1)
    _ = (4 / (ρ - 1)) * (((Real.sqrt 2)⁻¹) ^ j.1 * ((Real.sqrt 2)⁻¹) ^ (M - j.1)) := by ring
    _ = (4 / (ρ - 1)) * ((Real.sqrt 2)⁻¹) ^ M := by rw [hpow_add]

/-- **DeVore–Scherer Step 4 (constant degree decrement preserves layer accuracy)**. -/
theorem bestUniformError_sqrt_dyadic_layer_le_of_linear_taper {ρ : ℝ} (hρ1 : 1 < ρ)
    (hρ2 : ρ < optimalSqrtBernsteinRho) :
    ∃ K > 0, ∀ (M : ℕ) (j : Fin M),
      Polynomial.bestUniformError ((1 / 2 : ℝ) ^ (j.1 + 1)) ((1 / 2 : ℝ) ^ j.1)
          (Nat.ceil ((Real.log 2 / (2 * Real.log ρ)) * ((M - j.1 : ℕ) : ℝ)))
          (sqrtOnIcc ((1 / 2 : ℝ) ^ (j.1 + 1)) ((1 / 2 : ℝ) ^ j.1) (by positivity)) ≤
        K * ((Real.sqrt 2)⁻¹) ^ M :=
  ⟨4 / (ρ - 1), div_pos (by norm_num) (sub_pos.mpr hρ1), fun M j ↦ by
    simpa [sqrtLayerSlope_def] using
      bestUniformError_sqrt_dyadic_layer_le_of_linear_taper_explicit hρ1 hρ2 M j⟩

end DeVoreScherer

end Papers.arxiv_2303_01967
