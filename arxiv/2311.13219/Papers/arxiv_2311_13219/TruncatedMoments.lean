module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gao Huang, Song Li, Hang Xu, "Robust
   Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers",
   arXiv:2311.13219 (v1), https://arxiv.org/abs/2311.13219v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2311_13219.Defs
import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Papers.arxiv_2311_13219.GaussianProduct
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Truncated Gaussian Moments, Dual-Certificate Algebra, and Leading-Eigenvector Perturbation

Analytic and deterministic matrix-perturbation foundations for the Robust-PhaseLift dual
certificate and signal estimation from rank-one lifted recovery:

1. Exact Gaussian tail integration-by-parts identities and sharp rational bounds for the truncated
   standard normal moments `alpha0 = E[X² 1_{|X| ≤ 3}]`, `beta0 = E[X⁴ 1_{|X| ≤ 3}]`, and
   `eta0 = E[X⁶ 1_{|X| ≤ 3}]`, odd-moment vanishing, the variance identity
   `E[(beta0 X - X³ 1_{|X| ≤ 3})²] = eta0 - beta0²`, and the parameter inequalities
   `5 / 4 < (1 - s) (beta0 - alpha0)` and `(1 - s) (eta0 - beta0²) + s (9 - beta0)² ≤ 10` for
   `s ∈ [0, 3 / 20]`.
2. Normalized direction `unitDir`, dual-certificate weights `dualCertWeights` and matrix
   decomposition `dualCertMatrix = dualCertY0 - dualCertY1 + dualCertY2`, one-dimensional
   sub-exponential `ψ₁` / sub-Gaussian `ψ₂` bounds on `gaussianReal 0 1` and
   `(gaussianReal 0 1).prod rademacherMeasure`, and the deterministic sphere-continuity transfer
   lemma `dualCert_transfer_of_close_unit`.
3. Top-eigenpair rank-one extraction `leadingEigenvectorEstimate` on positive-semidefinite
   estimates, rank-one Frobenius error `≤ 2 √2 ‖X_hat - x₀ x₀ᵀ‖_F`, vector phase-ambiguous error
   bounds (unconditional `O(√F)` and signal-normalized `O(F / ‖x₀‖₂)`), and the high-SNR corollary
   matching `min(‖x₀‖₂, noise / ‖x₀‖₂)`.

## Main declarations

* **Truncated moments & numerical bounds**: `Papers.arxiv_2311_13219.alpha0`,
  `Papers.arxiv_2311_13219.beta0`, `Papers.arxiv_2311_13219.eta0`,
  `Papers.arxiv_2311_13219.integral_mul_indicator_abs_le_three`,
  `Papers.arxiv_2311_13219.integral_pow_three_mul_indicator_abs_le_three`,
  `Papers.arxiv_2311_13219.integral_sq_beta0_mul_sub_cube_indicator`,
  `Papers.arxiv_2311_13219.alpha0_bounds`, `Papers.arxiv_2311_13219.beta0_bounds`,
  `Papers.arxiv_2311_13219.eta0_bounds`,
  `Papers.arxiv_2311_13219.five_quarters_lt_mul_beta0_sub_alpha0`,
  `Papers.arxiv_2311_13219.tau0_le_ten`.
* **Dual-certificate structure, Orlicz bounds & continuity**:
  `Papers.arxiv_2311_13219.unitDir`, `Papers.arxiv_2311_13219.dualCertWeights`,
  `Papers.arxiv_2311_13219.dualCertMatrix`, `Papers.arxiv_2311_13219.dualCertY0`,
  `Papers.arxiv_2311_13219.dualCertY1`, `Papers.arxiv_2311_13219.dualCertY2`,
  `Papers.arxiv_2311_13219.dualCertMatrix_eq`,
  `Papers.arxiv_2311_13219.abs_dualCertWeights_le`,
  `Papers.arxiv_2311_13219.dualCertWeights_mul_eq_neg`,
  `Papers.arxiv_2311_13219.memOrliczPsi_one_of_ae_abs_le`,
  `Papers.arxiv_2311_13219.memOrliczPsi_two_of_ae_abs_le`,
  `Papers.arxiv_2311_13219.centered_and_psiOrliczNorm_beta0_sq_sub_pow_four`,
  `Papers.arxiv_2311_13219.centered_and_psiOrliczNorm_sq_beta0_sub_cube`,
  `Papers.arxiv_2311_13219.centered_and_psiOrliczNorm_rademacher_mul_sq`,
  `Papers.arxiv_2311_13219.centered_and_psiOrliczNorm_sq_rademacher_mul`,
  `Papers.arxiv_2311_13219.frobeniusNorm_projTangent_sq_eq_vecNorm`,
  `Papers.arxiv_2311_13219.dualCert_transfer_of_close_unit`.
* **Leading-eigenvector perturbation**:
  `Papers.arxiv_2311_13219.leadingEigenvectorEstimate`,
  `Papers.arxiv_2311_13219.frobeniusNorm_rankOneLift_leadingEigenvectorEstimate_sub_le`,
  `Papers.arxiv_2311_13219.min_vecNorm_sub_or_add_le_of_rankOneLift_sub`,
  `Papers.arxiv_2311_13219.leadingEigenvectorEstimate_error_le_min`.

## Source correspondence

Corresponds to `Adversarial_PhaseLift.tex`, Section 2
(`Theorem 2`, `Adversarial_PhaseLift.tex:249` eigenvector error), Section 4, Sections 4.1–4.3, and
Section 5.2 of `arXiv:2311.13219v1`.

## Formalization Notes

In `arXiv:2311.13219v1` Section 2, the eigenvector recovery bound is written
with factor `\min(\|x_0\|_2, \|\omega\|_1 / (m \|x_0\|_2))` without restricting to the bounded
noise-to-signal regime `\|\omega\|_1 / m \lesssim \|x_0\|_2^2`. When
`\|\omega\|_1 / m \gg \|x_0\|_2^2`, any global Robust-PhaseLift minimizer scales as
`\|X_hat\| \asymp \|\omega\|_1 / m`, so its top eigenvector has norm
`\asymp \sqrt{\|\omega\|_1 / m} \gg \|x_0\|_2`; here we prove both the exact two-regime
bound `O(\min(\sqrt{F}, F / \|x_0\|_2))` and the high-SNR corollary
`leadingEigenvectorEstimate_error_le_min` (see `MainResults.lean` for the full-ensemble
refutation `not_unconditional_eigenvector_min_bound`).
-/

public section
noncomputable section

open Matrix Finset MeasureTheory ProbabilityTheory Filter Set Real
open scoped BigOperators Matrix InnerProductSpace ENNReal NNReal Topology

namespace Papers.arxiv_2311_13219

variable {n m : ℕ}

/-! ### 1. Truncated Standard Gaussian Moments `alpha0`, `beta0`, `eta0` and Sharp Bounds -/

/-- Truncated second standard normal moment `α₀ = E[X² 1_{[-3, 3]}(X)]` for `X ~ N(0, 1)`. -/
def alpha0 : ℝ :=
  ∫ x : ℝ, x ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 x ∂(gaussianReal 0 1)

theorem alpha0_def :
    alpha0 = ∫ x : ℝ, x ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 x ∂(gaussianReal 0 1) := by rfl

/-- Truncated fourth standard normal moment `β₀ = E[X⁴ 1_{[-3, 3]}(X)]` for `X ~ N(0, 1)`. -/
def beta0 : ℝ :=
  ∫ x : ℝ, x ^ 4 * (Set.Icc (-3 : ℝ) 3).indicator 1 x ∂(gaussianReal 0 1)

theorem beta0_def :
    beta0 = ∫ x : ℝ, x ^ 4 * (Set.Icc (-3 : ℝ) 3).indicator 1 x ∂(gaussianReal 0 1) := by rfl

/-- Truncated sixth standard normal moment `η₀ = E[X⁶ 1_{[-3, 3]}(X)]` for `X ~ N(0, 1)`. -/
def eta0 : ℝ :=
  ∫ x : ℝ, x ^ 6 * (Set.Icc (-3 : ℝ) 3).indicator 1 x ∂(gaussianReal 0 1)

theorem eta0_def :
    eta0 = ∫ x : ℝ, x ^ 6 * (Set.Icc (-3 : ℝ) 3).indicator 1 x ∂(gaussianReal 0 1) := by rfl

private lemma p_abs_le_three_eq_Icc : {x : ℝ | |x| ≤ 3} = Set.Icc (-3 : ℝ) 3 := by
  ext x; simp [abs_le]

/-- Equivalence of `alpha0` with the `{z | |z| ≤ 3}` indicator expectation. -/
theorem alpha0_eq_abs_indicator :
    alpha0 = ∫ x : ℝ, x ^ 2 * ({z : ℝ | |z| ≤ 3}).indicator 1 x ∂(gaussianReal 0 1) := by
  rw [p_abs_le_three_eq_Icc, alpha0_def]

/-- Equivalence of `beta0` with the `{z | |z| ≤ 3}` indicator expectation. -/
theorem beta0_eq_abs_indicator :
    beta0 = ∫ x : ℝ, x ^ 4 * ({z : ℝ | |z| ≤ 3}).indicator 1 x ∂(gaussianReal 0 1) := by
  rw [p_abs_le_three_eq_Icc, beta0_def]

/-- Equivalence of `eta0` with the `{z | |z| ≤ 3}` indicator expectation. -/
theorem eta0_eq_abs_indicator :
    eta0 = ∫ x : ℝ, x ^ 6 * ({z : ℝ | |z| ≤ 3}).indicator 1 x ∂(gaussianReal 0 1) := by
  rw [p_abs_le_three_eq_Icc, eta0_def]

private lemma p_gaussianPDFReal_even (x : ℝ) :
    gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  simp [gaussianPDFReal_def]

private lemma p_integral_gaussianReal_eq_lebesgue (f : ℝ → ℝ) :
    ∫ x : ℝ, f x ∂(gaussianReal 0 1) = ∫ x : ℝ, gaussianPDFReal 0 1 x * f x := by
  rw [integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero]; simp_rw [smul_eq_mul]

private lemma p_integral_Icc_odd_zero {f : ℝ → ℝ} (hf_odd : ∀ x : ℝ, f (-x) = -f x) :
    ∫ x : ℝ, f x * (Set.Icc (-3 : ℝ) 3).indicator 1 x ∂(gaussianReal 0 1) = 0 := by
  rw [p_integral_gaussianReal_eq_lebesgue]
  have hfn : (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (f x * (Set.Icc (-3 : ℝ) 3).indicator 1 x)) =
      (Set.Icc (-3 : ℝ) 3).indicator (fun x : ℝ ↦ gaussianPDFReal 0 1 x * f x) := by
    ext x; by_cases hx : x ∈ Set.Icc (-3 : ℝ) 3 <;> simp [Set.indicator, hx]
  rw [hfn, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3)]
  set g : ℝ → ℝ := fun x ↦ gaussianPDFReal 0 1 x * f x
  have hcomp := intervalIntegral.integral_comp_neg (a := (-3 : ℝ)) (b := 3) g
  simp only [neg_neg] at hcomp
  have hneg : (∫ x in (-3 : ℝ)..3, g (-x)) = -(∫ x in (-3 : ℝ)..3, g x) := by
    have hgn : (fun x : ℝ ↦ g (-x)) = fun x : ℝ ↦ -g x := by
      ext x; simp [g, p_gaussianPDFReal_even, hf_odd]
    rw [hgn, intervalIntegral.integral_neg]
  linarith

/-- Odd-moment symmetry: `E[X 1_{[-3, 3]}(X)] = 0` under `gaussianReal 0 1`. -/
theorem integral_mul_indicator_abs_le_three :
    ∫ x : ℝ, x * (Set.Icc (-3 : ℝ) 3).indicator 1 x ∂(gaussianReal 0 1) = 0 :=
  p_integral_Icc_odd_zero fun _ ↦ rfl

/-- Odd-moment symmetry: `E[X³ 1_{[-3, 3]}(X)] = 0` under `gaussianReal 0 1`. -/
theorem integral_pow_three_mul_indicator_abs_le_three :
    ∫ x : ℝ, x ^ 3 * (Set.Icc (-3 : ℝ) 3).indicator 1 x ∂(gaussianReal 0 1) = 0 :=
  p_integral_Icc_odd_zero fun x ↦ by ring

private lemma p_integrable_pow_mul_indicator (k : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (fun x : ℝ ↦ x ^ k * s.indicator 1 x) (gaussianReal 0 1) := by
  refine (TauCeti.integrable_pow_gaussianReal 0 1 k).mono
    ((continuous_pow k).measurable.mul (measurable_const.indicator hs)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

private lemma p_integral_sq_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

/-- Exact second moment of `β₀ X - X³ 1_{[-3, 3]}(X)`:
`E[(β₀ X - X³ 1_{[-3, 3]}(X))²] = η₀ - β₀²` under `gaussianReal 0 1`. -/
theorem integral_sq_beta0_mul_sub_cube_indicator :
    ∫ x : ℝ, (beta0 * x - x ^ 3 * (Set.Icc (-3 : ℝ) 3).indicator 1 x) ^ 2
      ∂(gaussianReal 0 1) = eta0 - beta0 ^ 2 := by
  have hpt : (fun x : ℝ ↦ (beta0 * x - x ^ 3 * (Set.Icc (-3 : ℝ) 3).indicator 1 x) ^ 2) =
      fun x : ℝ ↦ (beta0 ^ 2 * x ^ 2 -
        2 * beta0 * (x ^ 4 * (Set.Icc (-3 : ℝ) 3).indicator 1 x)) +
        x ^ 6 * (Set.Icc (-3 : ℝ) 3).indicator 1 x := by
    ext x; by_cases hx : x ∈ Set.Icc (-3 : ℝ) 3 <;> simp [Set.indicator, hx] <;> ring
  have hi2 := (TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul (beta0 ^ 2)
  have hi4 := (p_integrable_pow_mul_indicator 4
    (s := Set.Icc (-3 : ℝ) 3) measurableSet_Icc).const_mul (2 * beta0)
  have hi24 : Integrable (fun x : ℝ ↦ beta0 ^ 2 * x ^ 2 -
      2 * beta0 * (x ^ 4 * (Set.Icc (-3 : ℝ) 3).indicator 1 x)) (gaussianReal 0 1) := hi2.sub hi4
  have hi6 := p_integrable_pow_mul_indicator 6 (s := Set.Icc (-3 : ℝ) 3) measurableSet_Icc
  rw [hpt, integral_add hi24 hi6, integral_sub hi2 hi4, integral_const_mul,
    integral_const_mul, p_integral_sq_gaussianReal_zero_one, ← beta0_def, ← eta0_def]
  ring

private lemma p_hasDerivAt_gaussianPDFReal (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have heq : gaussianPDFReal 0 1 =
      fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := by
    ext u; simp [gaussianPDFReal_def, neg_div]
  rw [heq]
  have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-x) x := by
    simpa [show -(2 * x) / 2 = -x by ring] using (((hasDerivAt_id x).pow 2).neg).div_const 2
  exact (h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)

private lemma p_tendsto_pow_mul_gaussianPDFReal (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto
      (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ k * Real.exp (-x))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  have hpdf : gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
    simp [gaussianPDFReal_def, neg_div]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx0 k) (gaussianPDFReal_nonneg 0 1 x)), hpdf,
    show x ^ k * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ k * Real.exp (-x ^ 2 / 2)) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hx])) (pow_nonneg hx0 k))
    (by positivity)

private lemma p_even_moment_split (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) ∂(gaussianReal 0 1) =
      (∫ x : ℝ, x ^ (2 * k) * (Set.Icc (-3 : ℝ) 3).indicator 1 x ∂(gaussianReal 0 1)) +
        2 * ∫ x in Set.Ioi (3 : ℝ), x ^ (2 * k) * gaussianPDFReal 0 1 x := by
  set s : Set ℝ := Set.Icc (-3 : ℝ) 3
  have hs : MeasurableSet s := measurableSet_Icc
  have hsum_pt : (fun x : ℝ ↦ x ^ (2 * k)) =
      fun x : ℝ ↦ x ^ (2 * k) * s.indicator 1 x + x ^ (2 * k) * sᶜ.indicator 1 x := by
    ext x; by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
  rw [hsum_pt, integral_add (p_integrable_pow_mul_indicator (2 * k) hs)
    (p_integrable_pow_mul_indicator (2 * k) hs.compl)]
  congr 1; rw [p_integral_gaussianReal_eq_lebesgue]
  have hfn : (fun x : ℝ ↦ gaussianPDFReal 0 1 x * (x ^ (2 * k) * sᶜ.indicator 1 x)) =
      sᶜ.indicator (fun x : ℝ ↦ x ^ (2 * k) * gaussianPDFReal 0 1 x) := by
    ext x; by_cases hx : x ∈ sᶜ <;> simp [Set.indicator, hx, mul_comm]
  rw [hfn, MeasureTheory.integral_indicator hs.compl]
  have hint_all : Integrable (fun x : ℝ ↦ x ^ (2 * k) * gaussianPDFReal 0 1 x) := by
    have hwd := TauCeti.integrable_pow_gaussianReal 0 1 (2 * k)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at hwd
    exact hwd.congr (Eventually.of_forall fun x ↦ by dsimp only; rw [toReal_gaussianPDF])
  have hcompl : sᶜ = Set.Iio (-3 : ℝ) ∪ Set.Ioi (3 : ℝ) := by
    ext x; simp only [s, Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  have hdisj : Disjoint (Set.Iio (-3 : ℝ)) (Set.Ioi (3 : ℝ)) :=
    Set.disjoint_left.mpr fun _ (hx1 : _ < -3) (hx2 : 3 < _) ↦ by linarith
  rw [hcompl, setIntegral_union hdisj measurableSet_Ioi hint_all.integrableOn hint_all.integrableOn]
  have hleft : (∫ x in Set.Iio (-3 : ℝ), x ^ (2 * k) * gaussianPDFReal 0 1 x) =
      ∫ x in Set.Ioi (3 : ℝ), x ^ (2 * k) * gaussianPDFReal 0 1 x := by
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio]
    conv_rhs => rw [show (3 : ℝ) = -(-3 : ℝ) by norm_num,
      ← integral_comp_neg_Iic (-3 : ℝ) (fun x : ℝ ↦ x ^ (2 * k) * gaussianPDFReal 0 1 x)]
    exact setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by
      rw [(even_two_mul k).neg_pow, p_gaussianPDFReal_even]
  rw [hleft, ← two_mul]

private lemma p_integral_gaussianPDFReal_Ioi_three :
    IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi 3) ∧
      (∫ x in Set.Ioi (3 : ℝ), gaussianPDFReal 0 1 x) =
        millsRatio 3 * gaussianPDFReal 0 1 3 := by
  refine ⟨?_, (gaussianQ_eq_integral_gaussianPDFReal 3).symm.trans
    (gaussianQ_eq_millsRatio_mul_gaussianPDFReal 3)⟩
  by_contra hnot
  have h0 : ∫ x in Set.Ioi (3 : ℝ), gaussianPDFReal 0 1 x = 0 := integral_undef hnot
  have hpos : 0 < millsRatio 3 * gaussianPDFReal 0 1 3 :=
    mul_pos (millsRatio_pos 3) (gaussianPDFReal_pos 0 1 3 one_ne_zero)
  linarith [(gaussianQ_eq_integral_gaussianPDFReal 3).symm.trans
    (gaussianQ_eq_millsRatio_mul_gaussianPDFReal 3)]

private lemma p_tail_pow_two :
    (∫ x in Set.Ioi (3 : ℝ), x ^ 2 * gaussianPDFReal 0 1 x) =
      (3 + millsRatio 3) * gaussianPDFReal 0 1 3 := by
  let F : ℝ → ℝ := fun x ↦ -(x * gaussianPDFReal 0 1 x)
  let f : ℝ → ℝ := fun x ↦ (x ^ 2 - 1) * gaussianPDFReal 0 1 x
  have hderiv : ∀ x ∈ Set.Ici (3 : ℝ), HasDerivAt F (f x) x := fun x _ ↦
    (((hasDerivAt_id x).mul (p_hasDerivAt_gaussianPDFReal x)).neg).congr_deriv (by dsimp [f]; ring)
  have htop : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (p_tendsto_pow_mul_gaussianPDFReal 1).neg
  have hpos : ∀ x ∈ Set.Ioi (3 : ℝ), 0 ≤ f x := fun x (hx : 3 < x) ↦
    mul_nonneg (by nlinarith only [hx]) (gaussianPDFReal_nonneg 0 1 x)
  obtain ⟨hint_φ, heval_φ⟩ := p_integral_gaussianPDFReal_Ioi_three
  have hsplit : (fun x : ℝ ↦ x ^ 2 * gaussianPDFReal 0 1 x) =
      fun x : ℝ ↦ f x + gaussianPDFReal 0 1 x := by ext x; dsimp [f]; ring
  rw [hsplit, integral_add (integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htop) hint_φ,
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htop, heval_φ]
  dsimp [F]; ring

private lemma p_tail_pow_four :
    (∫ x in Set.Ioi (3 : ℝ), x ^ 4 * gaussianPDFReal 0 1 x) =
      (36 + 3 * millsRatio 3) * gaussianPDFReal 0 1 3 := by
  let F : ℝ → ℝ := fun x ↦ -((x ^ 3 + 3 * x) * gaussianPDFReal 0 1 x)
  let f : ℝ → ℝ := fun x ↦ (x ^ 4 - 3) * gaussianPDFReal 0 1 x
  have hderiv : ∀ x ∈ Set.Ici (3 : ℝ), HasDerivAt F (f x) x := fun x _ ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 3 + 3 * u) (3 * x ^ 2 + 3) x :=
      ((hasDerivAt_pow 3 x).add ((hasDerivAt_id x).const_mul 3)).congr_deriv (by ring)
    exact ((hp.mul (p_hasDerivAt_gaussianPDFReal x)).neg).congr_deriv (by dsimp [f]; ring)
  have htop : Tendsto F atTop (𝓝 0) := by
    have hsum : Tendsto (fun x : ℝ ↦ -(x ^ 3 * gaussianPDFReal 0 1 x +
        3 * (x ^ 1 * gaussianPDFReal 0 1 x))) atTop (𝓝 0) := by
      simpa using ((p_tendsto_pow_mul_gaussianPDFReal 3).add
        ((p_tendsto_pow_mul_gaussianPDFReal 1).const_mul 3)).neg
    exact hsum.congr fun x ↦ by dsimp [F]; ring
  have hpos : ∀ x ∈ Set.Ioi (3 : ℝ), 0 ≤ f x := fun x (hx : 3 < x) ↦ by
    have hx2 : 9 < x ^ 2 := by nlinarith only [hx]
    exact mul_nonneg (by nlinarith only [hx2]) (gaussianPDFReal_nonneg 0 1 x)
  obtain ⟨hint_φ, heval_φ⟩ := p_integral_gaussianPDFReal_Ioi_three
  have hsplit : (fun x : ℝ ↦ x ^ 4 * gaussianPDFReal 0 1 x) =
      fun x : ℝ ↦ f x + 3 * gaussianPDFReal 0 1 x := by ext x; dsimp [f]; ring
  rw [hsplit, integral_add (integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htop)
    (hint_φ.const_mul 3), integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htop,
    integral_const_mul, heval_φ]
  dsimp [F]; ring

private lemma p_tail_pow_six :
    (∫ x in Set.Ioi (3 : ℝ), x ^ 6 * gaussianPDFReal 0 1 x) =
      (423 + 15 * millsRatio 3) * gaussianPDFReal 0 1 3 := by
  let F : ℝ → ℝ := fun x ↦ -((x ^ 5 + 5 * x ^ 3 + 15 * x) * gaussianPDFReal 0 1 x)
  let f : ℝ → ℝ := fun x ↦ (x ^ 6 - 15) * gaussianPDFReal 0 1 x
  have hderiv : ∀ x ∈ Set.Ici (3 : ℝ), HasDerivAt F (f x) x := fun x _ ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 5 + 5 * u ^ 3 + 15 * u)
        (5 * x ^ 4 + 15 * x ^ 2 + 15) x :=
      (((hasDerivAt_pow 5 x).add ((hasDerivAt_pow 3 x).const_mul 5)).add
        ((hasDerivAt_id x).const_mul 15)).congr_deriv (by ring)
    exact ((hp.mul (p_hasDerivAt_gaussianPDFReal x)).neg).congr_deriv (by dsimp [f]; ring)
  have htop : Tendsto F atTop (𝓝 0) := by
    have hsum : Tendsto (fun x : ℝ ↦ -((x ^ 5 * gaussianPDFReal 0 1 x +
        5 * (x ^ 3 * gaussianPDFReal 0 1 x)) +
          15 * (x ^ 1 * gaussianPDFReal 0 1 x))) atTop (𝓝 0) := by
      simpa using (((p_tendsto_pow_mul_gaussianPDFReal 5).add
        ((p_tendsto_pow_mul_gaussianPDFReal 3).const_mul 5)).add
        ((p_tendsto_pow_mul_gaussianPDFReal 1).const_mul 15)).neg
    exact hsum.congr fun x ↦ by dsimp [F]; ring
  have hpos : ∀ x ∈ Set.Ioi (3 : ℝ), 0 ≤ f x := fun x (hx : 3 < x) ↦ by
    have hx2 : 9 < x ^ 2 := by nlinarith only [hx]
    exact mul_nonneg (by nlinarith only [hx2, sq_nonneg (x ^ 2)]) (gaussianPDFReal_nonneg 0 1 x)
  obtain ⟨hint_φ, heval_φ⟩ := p_integral_gaussianPDFReal_Ioi_three
  have hsplit : (fun x : ℝ ↦ x ^ 6 * gaussianPDFReal 0 1 x) =
      fun x : ℝ ↦ f x + 15 * gaussianPDFReal 0 1 x := by ext x; dsimp [f]; ring
  rw [hsplit, integral_add (integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htop)
    (hint_φ.const_mul 15), integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htop,
    integral_const_mul, heval_φ]
  dsimp [F]; ring

private lemma p_alpha0_eq_mills :
    alpha0 = 1 - 2 * (3 + millsRatio 3) * gaussianPDFReal 0 1 3 := by
  have h := p_even_moment_split 1; simp only [Nat.mul_one] at h
  rw [p_integral_sq_gaussianReal_zero_one, ← alpha0_def, p_tail_pow_two] at h; linarith

private lemma p_beta0_eq_mills :
    beta0 = 3 - 2 * (36 + 3 * millsRatio 3) * gaussianPDFReal 0 1 3 := by
  have h := p_even_moment_split 2
  have hm4 : ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  rw [show 2 * 2 = 4 from rfl, hm4, ← beta0_def, p_tail_pow_four] at h; linarith

private lemma p_eta0_eq_mills :
    eta0 = 15 - 2 * (423 + 15 * millsRatio 3) * gaussianPDFReal 0 1 3 := by
  have h := p_even_moment_split 3
  have hm6 : ∫ x : ℝ, x ^ 6 ∂(gaussianReal 0 1) = 15 := by
    have h6 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 3
    simp only [sub_zero, NNReal.coe_one, one_pow, one_mul] at h6
    rw [show 2 * 3 = 6 from rfl] at h6; rw [h6]; norm_num [Nat.doubleFactorial]
  rw [show 2 * 3 = 6 from rfl, hm6, ← eta0_def, p_tail_pow_six] at h; linarith

private lemma p_gaussianPDFReal_three_bounds :
    (1 : ℝ) / 227 < gaussianPDFReal 0 1 3 ∧ gaussianPDFReal 0 1 3 < (1 : ℝ) / 224 := by
  have he_sq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add, add_halves]
  have he_lo : (1648 : ℝ) / 1000 < Real.exp (1 / 2) := by
    by_contra hle; push Not at hle
    have hsq := pow_le_pow_left₀ (Real.exp_nonneg _) hle 2; rw [he_sq] at hsq
    linarith [Real.exp_one_gt_d9, show ((1648 : ℝ) / 1000) ^ 2 < 2.7182818283 by norm_num]
  have he_hi : Real.exp (1 / 2) < (1649 : ℝ) / 1000 := by
    by_contra hge; push Not at hge
    have hsq := pow_le_pow_left₀ (by norm_num) hge 2; rw [he_sq] at hsq
    linarith [Real.exp_one_lt_d9, show (2.7182818286 : ℝ) < ((1649 : ℝ) / 1000) ^ 2 by norm_num]
  have hexp92 : Real.exp (9 / 2) = (Real.exp (1 / 2)) ^ 9 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hexp_lo : (896 : ℝ) / 10 < Real.exp (9 / 2) := by
    rw [hexp92]
    linarith [pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num : 9 ≠ 0),
      show (896 : ℝ) / 10 < ((1648 : ℝ) / 1000) ^ 9 by norm_num]
  have hexp_hi : Real.exp (9 / 2) < (902 : ℝ) / 10 := by
    rw [hexp92]
    linarith [pow_lt_pow_left₀ he_hi (Real.exp_nonneg _) (by norm_num : 9 ≠ 0),
      show ((1649 : ℝ) / 1000) ^ 9 < (902 : ℝ) / 10 by norm_num]
  have hpi_lo : (2506 : ℝ) / 1000 < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_d4, show ((2506 : ℝ) / 1000) ^ 2 < 2 * 3.1415 by norm_num]
  have hpi_hi : Real.sqrt (2 * Real.pi) < (2507 : ℝ) / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d4, show 2 * 3.1416 < ((2507 : ℝ) / 1000) ^ 2 by norm_num]
  have hpdf3 : gaussianPDFReal 0 1 3 = (Real.sqrt (2 * Real.pi) * Real.exp (9 / 2))⁻¹ := by
    rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
    rw [show (-3 ^ 2 / 2 : ℝ) = -(9 / 2 : ℝ) by norm_num, Real.exp_neg, mul_inv]
  rw [hpdf3, one_div, one_div]
  exact ⟨inv_strictAnti₀ (by positivity) (by nlinarith only [hexp_lo, hexp_hi, hpi_lo, hpi_hi]),
    inv_strictAnti₀ (by norm_num) (by nlinarith only [hexp_lo, hexp_hi, hpi_lo, hpi_hi])⟩

private lemma p_millsRatio_three_bounds :
    (3 : ℝ) / 10 < millsRatio 3 ∧ millsRatio 3 < (1 : ℝ) / 3 :=
  ⟨by have h := div_add_one_lt_millsRatio 3; norm_num at h; exact h,
    by simpa [one_div] using millsRatio_lt_inv (x := 3) (by norm_num)⟩

/-- Sharp rational bounds on `alpha0`: `96 / 100 < alpha0` and `alpha0 < 1`. -/
theorem alpha0_bounds : 96 / 100 < alpha0 ∧ alpha0 < 1 := by
  obtain ⟨hφ_lo, hφ_hi⟩ := p_gaussianPDFReal_three_bounds
  obtain ⟨hm_lo, hm_hi⟩ := p_millsRatio_three_bounds
  rw [p_alpha0_eq_mills]
  exact ⟨by nlinarith only [hφ_lo, hφ_hi, hm_lo, hm_hi],
    by nlinarith only [hφ_lo, hφ_hi, hm_lo, hm_hi]⟩

/-- Sharp rational bounds on `beta0`: `262 / 100 < beta0` and `beta0 < 270 / 100`. -/
theorem beta0_bounds : 262 / 100 < beta0 ∧ beta0 < 270 / 100 := by
  obtain ⟨hφ_lo, hφ_hi⟩ := p_gaussianPDFReal_three_bounds
  obtain ⟨hm_lo, hm_hi⟩ := p_millsRatio_three_bounds
  rw [p_beta0_eq_mills]
  exact ⟨by nlinarith only [hφ_lo, hφ_hi, hm_lo, hm_hi],
    by nlinarith only [hφ_lo, hφ_hi, hm_lo, hm_hi]⟩

/-- Sharp rational bounds on `eta0`: `0 < eta0` and `eta0 < 1131 / 100`. -/
theorem eta0_bounds : 0 < eta0 ∧ eta0 < 1131 / 100 := by
  obtain ⟨hφ_lo, hφ_hi⟩ := p_gaussianPDFReal_three_bounds
  obtain ⟨hm_lo, hm_hi⟩ := p_millsRatio_three_bounds
  rw [p_eta0_eq_mills]
  exact ⟨by nlinarith only [hφ_lo, hφ_hi, hm_lo, hm_hi],
    by nlinarith only [hφ_lo, hφ_hi, hm_lo, hm_hi]⟩

/-- Strict spectral-margin bound: `(17 / 20) (beta0 - alpha0) - 5 / 4 > 1 / 10`, and hence
`5 / 4 < (1 - s) (beta0 - alpha0)` for every `s ≤ 3 / 20`. -/
theorem five_quarters_lt_mul_beta0_sub_alpha0 {s : ℝ} (hs : s ≤ 3 / 20) :
    5 / 4 < (1 - s) * (beta0 - alpha0) ∧
      1 / 10 < (17 / 20 : ℝ) * (beta0 - alpha0) - 5 / 4 := by
  obtain ⟨_, hα_hi⟩ := alpha0_bounds
  obtain ⟨hβ_lo, _⟩ := beta0_bounds
  exact ⟨by nlinarith only [hs, hα_hi, hβ_lo], by linarith⟩

/-- Variance envelope bound: `(1 - s) (eta0 - beta0²) + s (9 - beta0)² ≤ 10` for all
`s ∈ [0, 3 / 20]`. -/
theorem tau0_le_ten {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (3 / 20)) :
    (1 - s) * (eta0 - beta0 ^ 2) + s * (9 - beta0) ^ 2 ≤ 10 := by
  obtain ⟨hβ_lo, hβ_hi⟩ := beta0_bounds
  obtain ⟨_, hη_hi⟩ := eta0_bounds
  obtain ⟨hs0, hs1⟩ := hs
  have hβ2 : (262 / 100 : ℝ) ^ 2 < beta0 ^ 2 := by nlinarith only [hβ_lo]
  have h9β : (9 - beta0) ^ 2 < (9 - 262 / 100 : ℝ) ^ 2 := by nlinarith only [hβ_lo, hβ_hi]
  nlinarith only [hs0, hs1, hη_hi, hβ2, h9β]

/-! ### 2. Normalized Direction `unitDir`, Dual-Certificate Decomposition, and Orlicz Bounds -/

private theorem p_vecNorm_nonneg (x : Fin n → ℝ) : 0 ≤ vecNorm x := by
  rw [vecNorm_def]; exact Real.sqrt_nonneg _

private theorem p_vecNorm_eq_zero_iff {x : Fin n → ℝ} : vecNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [vecNorm_def]⟩
  have hsq : dotProduct x x = 0 := by rw [← vecNorm_sq, h, sq, mul_zero]
  rw [dotProduct_self_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsq
  ext i; exact sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))

private theorem p_vecNorm_pos_of_ne_zero {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < vecNorm x :=
  lt_of_le_of_ne (p_vecNorm_nonneg x) (Ne.symm (p_vecNorm_eq_zero_iff.not.mpr hx))

private theorem p_vecNorm_eq_one_of_unit {x : Fin n → ℝ} (hx : dotProduct x x = 1) :
    vecNorm x = 1 := by
  rw [vecNorm_def, hx, Real.sqrt_one]

private theorem p_abs_dotProduct_le_vecNorm_mul (x y : Fin n → ℝ) :
    |dotProduct x y| ≤ vecNorm x * vecNorm y := by
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let yE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have hinner : dotProduct x y = ⟪xE, yE⟫_ℝ := by
    rw [PiLp.inner_apply]; simp [xE, yE, dotProduct, mul_comm]
  have hxE : ‖xE‖ = vecNorm x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (p_vecNorm_nonneg x)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, vecNorm_sq, dotProduct_self_eq_sum_sq]
    simp [xE, Real.norm_eq_abs, sq_abs]
  have hyE : ‖yE‖ = vecNorm y := by
    refine (sq_eq_sq₀ (norm_nonneg _) (p_vecNorm_nonneg y)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, vecNorm_sq, dotProduct_self_eq_sum_sq]
    simp [yE, Real.norm_eq_abs, sq_abs]
  rw [hinner, ← hxE, ← hyE]
  exact abs_real_inner_le_norm xE yE

/-- Unit-direction normalization `x₀ / ‖x₀‖₂` (returning `0` when `x₀ = 0`). -/
def unitDir (x₀ : Fin n → ℝ) : Fin n → ℝ :=
  if vecNorm x₀ = 0 then 0 else (vecNorm x₀)⁻¹ • x₀

theorem unitDir_def (x₀ : Fin n → ℝ) :
    unitDir x₀ = if vecNorm x₀ = 0 then 0 else (vecNorm x₀)⁻¹ • x₀ := by rfl

@[simp, grind =] theorem unitDir_zero : unitDir (0 : Fin n → ℝ) = 0 := by
  simp [unitDir_def, p_vecNorm_eq_zero_iff.mpr rfl]

/-- For nonzero `x₀`, `unitDir x₀ = (vecNorm x₀)⁻¹ • x₀`. -/
theorem unitDir_of_ne_zero {x₀ : Fin n → ℝ} (hx₀ : x₀ ≠ 0) :
    unitDir x₀ = (vecNorm x₀)⁻¹ • x₀ := by
  have hn : ¬ vecNorm x₀ = 0 := p_vecNorm_eq_zero_iff.not.mpr hx₀
  simp [unitDir_def, hn]

/-- For nonzero `x₀`, `unitDir x₀` has unit Euclidean norm
(`dotProduct (unitDir x₀) (unitDir x₀) = 1`). -/
theorem dotProduct_unitDir_self {x₀ : Fin n → ℝ} (hx₀ : x₀ ≠ 0) :
    dotProduct (unitDir x₀) (unitDir x₀) = 1 := by
  have hpos := p_vecNorm_pos_of_ne_zero hx₀
  simp only [unitDir_of_ne_zero hx₀, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← vecNorm_sq]
  field_simp [hpos.ne']

/-- Scaling invariance of the tangent space: `tangentSpace (unitDir x₀) = tangentSpace x₀`. -/
@[simp, grind =] theorem tangentSpace_unitDir (x₀ : Fin n → ℝ) :
    tangentSpace (unitDir x₀) = tangentSpace x₀ := by
  by_cases hx₀ : x₀ = 0
  · subst hx₀; simp
  · have hpos := p_vecNorm_pos_of_ne_zero hx₀
    ext X; simp only [mem_tangentSpace_iff, unitDir_of_ne_zero hx₀]; refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩; exact ⟨(vecNorm x₀)⁻¹ • y, by
        rw [symOuter_comm, symOuter_smul_left, symOuter_comm, ← symOuter_smul_left]⟩
    · rintro ⟨y, rfl⟩; refine ⟨vecNorm x₀ • y, ?_⟩
      conv_rhs => rw [symOuter_smul_left, symOuter_comm y, symOuter_smul_left, symOuter_comm x₀ y,
        smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Equivalence of `HasTangentROBC` at `unitDir x₀` and at `x₀`. -/
theorem hasTangentROBC_unitDir_iff {a : Fin m → Fin n → ℝ}
    {x₀ : Fin n → ℝ} {s c : ℝ} :
    HasTangentROBC a (unitDir x₀) s c ↔ HasTangentROBC a x₀ s c := by
  rw [hasTangentROBC_def, hasTangentROBC_def, tangentSpace_unitDir]

/-- Dual-certificate scalar weights `y : Fin m → ℝ` for sensing vectors `a`, outlier support `S`,
outlier signs `ε`, and unit reference direction `u₀`. -/
def dualCertWeights (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (ε : Fin m → ℝ)
    (u₀ : Fin n → ℝ) : Fin m → ℝ := fun i ↦
  if i ∈ S then -((9 - beta0) / (m : ℝ)) * ε i
  else (1 / (m : ℝ)) *
    (beta0 - (dotProduct (a i) u₀) ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 (dotProduct (a i) u₀))

theorem dualCertWeights_def (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (ε : Fin m → ℝ)
    (u₀ : Fin n → ℝ) :
    dualCertWeights a S ε u₀ = fun i ↦
      if i ∈ S then -((9 - beta0) / (m : ℝ)) * ε i
      else (1 / (m : ℝ)) * (beta0 -
        (dotProduct (a i) u₀) ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 (dotProduct (a i) u₀)) := by
  rfl

@[simp, grind =] theorem dualCertWeights_apply (a : Fin m → Fin n → ℝ) (S : Finset (Fin m))
    (ε : Fin m → ℝ) (u₀ : Fin n → ℝ) (i : Fin m) :
    dualCertWeights a S ε u₀ i =
      if i ∈ S then -((9 - beta0) / (m : ℝ)) * ε i
      else (1 / (m : ℝ)) * (beta0 -
        (dotProduct (a i) u₀) ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 (dotProduct (a i) u₀)) := by
  rfl

/-- Full dual-certificate matrix `Y = \mathcal{A}^*(y) = ∑ᵢ yᵢ aᵢ aᵢᵀ`. -/
def dualCertMatrix (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (ε : Fin m → ℝ)
    (u₀ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  measureAdjoint a (dualCertWeights a S ε u₀)

theorem dualCertMatrix_def (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (ε : Fin m → ℝ)
    (u₀ : Fin n → ℝ) :
    dualCertMatrix a S ε u₀ = measureAdjoint a (dualCertWeights a S ε u₀) := by rfl

/-- First clean-sample component `Y^{(0)} = \frac{1}{m} ∑_{i ∈ S^c} β₀ aᵢ aᵢᵀ`. -/
def dualCertY0 (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i ∈ Sᶜ, ((1 / (m : ℝ)) * beta0) • rankOneLift (a i)

theorem dualCertY0_def (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) :
    dualCertY0 a S = ∑ i ∈ Sᶜ, ((1 / (m : ℝ)) * beta0) • rankOneLift (a i) := by rfl

/-- Second clean-sample component
`Y^{(1)} = \frac{1}{m} ∑_{i ∈ S^c} ⟨aᵢ, u₀⟩² 1_{[-3, 3]}(⟨aᵢ, u₀⟩) aᵢ aᵢᵀ`. -/
def dualCertY1 (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (u₀ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i ∈ Sᶜ, ((1 / (m : ℝ)) * ((dotProduct (a i) u₀) ^ 2 *
    (Set.Icc (-3 : ℝ) 3).indicator 1 (dotProduct (a i) u₀))) • rankOneLift (a i)

theorem dualCertY1_def (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (u₀ : Fin n → ℝ) :
    dualCertY1 a S u₀ = ∑ i ∈ Sᶜ, ((1 / (m : ℝ)) * ((dotProduct (a i) u₀) ^ 2 *
      (Set.Icc (-3 : ℝ) 3).indicator 1 (dotProduct (a i) u₀))) • rankOneLift (a i) := by rfl

/-- Outlier-sample Rademacher component `Y^{(2)} = ∑_{i ∈ S} -\frac{9 - β₀}{m} εᵢ aᵢ aᵢᵀ`. -/
def dualCertY2 (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (ε : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i ∈ S, (-((9 - beta0) / (m : ℝ)) * ε i) • rankOneLift (a i)

theorem dualCertY2_def (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (ε : Fin m → ℝ) :
    dualCertY2 a S ε = ∑ i ∈ S, (-((9 - beta0) / (m : ℝ)) * ε i) • rankOneLift (a i) := by rfl

/-- Three-term decomposition `Y = Y^{(0)} - Y^{(1)} + Y^{(2)}`. -/
theorem dualCertMatrix_eq (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (ε : Fin m → ℝ)
    (u₀ : Fin n → ℝ) :
    dualCertMatrix a S ε u₀ = dualCertY0 a S - dualCertY1 a S u₀ + dualCertY2 a S ε := by
  rw [dualCertMatrix_def, measureAdjoint_def, ← Finset.sum_add_sum_compl S]
  have hS : (∑ i ∈ S, dualCertWeights a S ε u₀ i • rankOneLift (a i)) = dualCertY2 a S ε := by
    rw [dualCertY2_def]; exact Finset.sum_congr rfl fun i hi ↦ by simp [dualCertWeights_apply, hi]
  have hSc : (∑ i ∈ Sᶜ, dualCertWeights a S ε u₀ i • rankOneLift (a i)) =
      dualCertY0 a S - dualCertY1 a S u₀ := by
    rw [dualCertY0_def, dualCertY1_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hnot : i ∉ S := Finset.mem_compl.mp hi
    simp only [dualCertWeights_apply, hnot, ↓reduceIte, ← sub_smul]; congr 1; ring
  rw [hS, hSc]; abel

/-- Symmetry of `dualCertMatrix`. -/
theorem isSymm_dualCertMatrix (a : Fin m → Fin n → ℝ) (S : Finset (Fin m)) (ε : Fin m → ℝ)
    (u₀ : Fin n → ℝ) : (dualCertMatrix a S ε u₀).IsSymm :=
  isSymm_measureAdjoint a (dualCertWeights a S ε u₀)

private lemma p_abs_beta0_sub_sq_indicator_le (t : ℝ) :
    |beta0 - t ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 t| ≤ 9 - beta0 := by
  obtain ⟨hβ_lo, hβ_hi⟩ := beta0_bounds
  by_cases ht : t ∈ Set.Icc (-3 : ℝ) 3
  · simp only [Set.indicator_of_mem ht, Pi.one_apply, mul_one]
    obtain ⟨ht1, ht2⟩ := ht
    have hsq0 : 0 ≤ t ^ 2 := sq_nonneg t
    have hsq9 : t ^ 2 ≤ 9 := by nlinarith only [ht1, ht2]
    rw [abs_le]; constructor <;> linarith
  · simp only [Set.indicator_of_notMem ht, mul_zero, sub_zero]
    rw [abs_le]; constructor <;> linarith

/-- Subgradient `\ell_\infty` bound: if `|ε i| ≤ 1` for all `i ∈ S`, then every coordinate of
`dualCertWeights a S ε u₀` satisfies `|y i| ≤ (9 - beta0) / m`. -/
theorem abs_dualCertWeights_le (a : Fin m → Fin n → ℝ) (S : Finset (Fin m))
    {ε : Fin m → ℝ} (hε : ∀ i ∈ S, |ε i| ≤ 1) (u₀ : Fin n → ℝ) (i : Fin m) :
    |dualCertWeights a S ε u₀ i| ≤ (9 - beta0) / (m : ℝ) := by
  obtain ⟨_, hβ_hi⟩ := beta0_bounds
  have h9β : 0 ≤ 9 - beta0 := by linarith
  have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [dualCertWeights_apply]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, abs_mul, abs_neg, abs_div, abs_of_nonneg h9β, abs_of_nonneg hm_nn]
    exact mul_le_of_le_one_right (div_nonneg h9β hm_nn) (hε i hi)
  · simp only [hi, ↓reduceIte, one_div, inv_mul_eq_div, abs_div, abs_of_nonneg hm_nn]
    exact div_le_div_of_nonneg_right (p_abs_beta0_sub_sq_indicator_le _) hm_nn

/-- Subgradient alignment on the outlier support `S`: when `ε i * η i = |η i|` for `i ∈ S`,
`dualCertWeights a S ε u₀ i * η i = -((9 - beta0) / m) * |η i|`. -/
theorem dualCertWeights_mul_eq_neg (a : Fin m → Fin n → ℝ) (S : Finset (Fin m))
    (ε η : Fin m → ℝ) (u₀ : Fin n → ℝ) {i : Fin m} (hi : i ∈ S)
    (halign : ε i * η i = |η i|) :
    dualCertWeights a S ε u₀ i * η i = -((9 - beta0) / (m : ℝ)) * |η i| := by
  simp only [dualCertWeights_apply, hi, ↓reduceIte, mul_assoc, halign]

/-- Almost-everywhere bounded random variables on a probability space belong to `MemOrliczPsi α`
for every `α > 0` with `psiOrliczNorm α Z μ ≤ M / (log 2)^(1 / α)`. -/
theorem memOrliczPsi_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M) {Z : Ω → ℝ}
    (hZ : ∀ᵐ ω ∂μ, |Z ω| ≤ M) :
    MemOrliczPsi α Z μ ∧ psiOrliczNorm α Z μ ≤ M / (Real.log 2) ^ (1 / α) := by
  have hpt : ∀ᵐ ω ∂μ, |Z ω| ≤ |(fun _ : Ω ↦ M) ω| := hZ.mono fun _ hω ↦ hω.trans (le_abs_self M)
  have he := (eOrliczPsiNorm_mono_ae hα hpt).trans_eq (eOrliczPsiNorm_const hα M μ)
  rw [abs_of_nonneg hM] at he
  have hnn : 0 ≤ M / (Real.log 2) ^ (1 / α) :=
    div_nonneg hM (Real.rpow_nonneg (Real.log_nonneg one_le_two) _)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top he, ENNReal.toReal_le_of_le_ofReal hnn he⟩

/-- Bounded random variable sub-exponential `ψ₁` bound: `|Z| ≤ M` a.e. implies `MemOrliczPsi 1 Z μ`
and `psiOrliczNorm 1 Z μ ≤ M / log 2`. -/
theorem memOrliczPsi_one_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M) {Z : Ω → ℝ} (hZ : ∀ᵐ ω ∂μ, |Z ω| ≤ M) :
    MemOrliczPsi 1 Z μ ∧ psiOrliczNorm 1 Z μ ≤ M / Real.log 2 := by
  simpa using memOrliczPsi_of_ae_abs_le zero_lt_one hM hZ

/-- Bounded random variable sub-Gaussian `ψ₂` bound: `|Z| ≤ M` a.e. implies `MemOrliczPsi 2 Z μ`
and `psiOrliczNorm 2 Z μ ≤ M / √(log 2)`. -/
theorem memOrliczPsi_two_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 ≤ M) {Z : Ω → ℝ} (hZ : ∀ᵐ ω ∂μ, |Z ω| ≤ M) :
    MemOrliczPsi 2 Z μ ∧ psiOrliczNorm 2 Z μ ≤ M / Real.sqrt (Real.log 2) := by
  have h := memOrliczPsi_of_ae_abs_le two_pos hM hZ
  rwa [← Real.sqrt_eq_rpow] at h

private lemma p_psiOrliczNorm_one_sq_gaussianReal_le :
    MemOrliczPsi 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) ∧
      psiOrliczNorm 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) ≤ 8 / 3 :=
  ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top eOrliczPsiNorm_one_sq_gaussianReal_le,
    ENNReal.toReal_le_of_le_ofReal (by norm_num) eOrliczPsiNorm_one_sq_gaussianReal_le⟩

/-- Centeredness and `ψ₁` Orlicz bound (`≤ 30`) of `x ↦ beta0 * x² - x⁴ 1_{[-3, 3]}(x)` under
`gaussianReal 0 1`. -/
theorem centered_and_psiOrliczNorm_beta0_sq_sub_pow_four :
    let ξ : ℝ → ℝ := fun x ↦ beta0 * x ^ 2 - x ^ 4 * (Set.Icc (-3 : ℝ) 3).indicator 1 x
    ∫ x, ξ x ∂(gaussianReal 0 1) = 0 ∧
      MemOrliczPsi 1 ξ (gaussianReal 0 1) ∧
      psiOrliczNorm 1 ξ (gaussianReal 0 1) ≤ 30 := by
  intro ξ
  have hint : ∫ x, ξ x ∂(gaussianReal 0 1) = 0 := by
    dsimp [ξ]
    rw [integral_sub ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul beta0)
      (p_integrable_pow_mul_indicator 4 (s := Set.Icc (-3 : ℝ) 3) measurableSet_Icc),
      integral_const_mul, p_integral_sq_gaussianReal_zero_one, ← beta0_def, mul_one, sub_self]
  obtain ⟨hmem_sq, hnorm_sq⟩ := p_psiOrliczNorm_one_sq_gaussianReal_le
  obtain ⟨hβ_lo, hβ_hi⟩ := beta0_bounds
  have h9β : 0 ≤ 9 - beta0 := by linarith
  have hdom : ∀ᵐ x ∂(gaussianReal 0 1), |ξ x| ≤ |(9 - beta0) * x ^ 2| :=
    Eventually.of_forall fun x ↦ by
      have hfac : ξ x = x ^ 2 * (beta0 - x ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 x) := by
        dsimp [ξ]; ring
      rw [hfac, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_nonneg h9β,
        mul_comm (9 - beta0)]
      exact mul_le_mul_of_nonneg_left (p_abs_beta0_sub_sq_indicator_le x) (sq_nonneg x)
  have hmem_rhs : MemOrliczPsi 1 (fun x : ℝ ↦ (9 - beta0) * x ^ 2) (gaussianReal 0 1) := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const_mul zero_lt_one]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem_sq
  have hmem_ξ : MemOrliczPsi 1 ξ (gaussianReal 0 1) :=
    ne_top_of_le_ne_top hmem_rhs (eOrliczPsiNorm_mono_ae zero_lt_one hdom)
  have hle := (psiOrliczNorm_mono_ae zero_lt_one hmem_rhs hdom).trans_eq
    (psiOrliczNorm_const_mul zero_lt_one (9 - beta0) (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1))
  rw [abs_of_nonneg h9β] at hle
  exact ⟨hint, hmem_ξ, by nlinarith only [hle, hnorm_sq, hβ_lo, h9β]⟩

/-- Centeredness and `ψ₁` Orlicz bound (`≤ 200`) of
`x ↦ (beta0 * x - x³ 1_{[-3, 3]}(x))² - (eta0 - beta0²)` under `gaussianReal 0 1`. -/
theorem centered_and_psiOrliczNorm_sq_beta0_sub_cube :
    let ζ : ℝ → ℝ := fun x ↦
      (beta0 * x - x ^ 3 * (Set.Icc (-3 : ℝ) 3).indicator 1 x) ^ 2 - (eta0 - beta0 ^ 2)
    ∫ x, ζ x ∂(gaussianReal 0 1) = 0 ∧
      MemOrliczPsi 1 ζ (gaussianReal 0 1) ∧
      psiOrliczNorm 1 ζ (gaussianReal 0 1) ≤ 200 := by
  intro ζ
  let W : ℝ → ℝ := fun x ↦ (beta0 * x - x ^ 3 * (Set.Icc (-3 : ℝ) 3).indicator 1 x) ^ 2
  obtain ⟨hmem_sq, hnorm_sq⟩ := p_psiOrliczNorm_one_sq_gaussianReal_le
  obtain ⟨hβ_lo, hβ_hi⟩ := beta0_bounds
  obtain ⟨_, hη_hi⟩ := eta0_bounds
  have h9β2 : 0 ≤ (9 - beta0) ^ 2 := sq_nonneg _
  have hdom : ∀ᵐ x ∂(gaussianReal 0 1), |W x| ≤ |(9 - beta0) ^ 2 * x ^ 2| :=
    Eventually.of_forall fun x ↦ by
      have hfac : W x = x ^ 2 * (beta0 - x ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 x) ^ 2 := by
        dsimp [W]; ring
      have hle_sq : (beta0 - x ^ 2 * (Set.Icc (-3 : ℝ) 3).indicator 1 x) ^ 2 ≤ (9 - beta0) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (p_abs_beta0_sub_sq_indicator_le x) 2
      rw [hfac, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        mul_comm ((9 - beta0) ^ 2)]
      exact mul_le_mul_of_nonneg_left hle_sq (sq_nonneg x)
  have hmem_rhs : MemOrliczPsi 1 (fun x : ℝ ↦ (9 - beta0) ^ 2 * x ^ 2) (gaussianReal 0 1) := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const_mul zero_lt_one]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem_sq
  have hmem_W : MemOrliczPsi 1 W (gaussianReal 0 1) :=
    ne_top_of_le_ne_top hmem_rhs (eOrliczPsiNorm_mono_ae zero_lt_one hdom)
  have hle_W : psiOrliczNorm 1 W (gaussianReal 0 1) ≤ (9 - beta0) ^ 2 * (8 / 3) := by
    have h1 := (psiOrliczNorm_mono_ae zero_lt_one hmem_rhs hdom).trans_eq
      (psiOrliczNorm_const_mul zero_lt_one ((9 - beta0) ^ 2) (fun x : ℝ ↦ x ^ 2)
        (gaussianReal 0 1))
    rw [abs_of_nonneg h9β2] at h1
    nlinarith only [h1, hnorm_sq, h9β2]
  have hmeas_W : AEStronglyMeasurable W (gaussianReal 0 1) :=
    (((continuous_id.const_mul beta0).measurable.sub
      ((continuous_pow 3).measurable.mul
        (measurable_const.indicator measurableSet_Icc))).pow_const 2).aestronglyMeasurable
  have hint_W : Integrable W (gaussianReal 0 1) := hmem_W.integrable zero_lt_one hmeas_W
  have hint_ζ : ∫ x, ζ x ∂(gaussianReal 0 1) = 0 := by
    change ∫ x, (W x - (eta0 - beta0 ^ 2)) ∂(gaussianReal 0 1) = 0
    rw [integral_sub hint_W (integrable_const _), integral_sq_beta0_mul_sub_cube_indicator,
      integral_const, probReal_univ, one_smul, sub_self]
  let Cfun : ℝ → ℝ := fun _ ↦ -(eta0 - beta0 ^ 2)
  have hmem_C : MemOrliczPsi 1 Cfun (gaussianReal 0 1) := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const zero_lt_one]; exact ENNReal.ofReal_ne_top
  have hζ_eq : ζ = W + Cfun := by ext x; dsimp [ζ, W, Cfun]; ring
  have hmem_ζ : MemOrliczPsi 1 ζ (gaussianReal 0 1) := by
    rw [hζ_eq, memOrliczPsi_iff]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hmem_W, hmem_C⟩))
      (eOrliczPsiNorm_add_le zero_lt_one le_rfl hmeas_W aestronglyMeasurable_const)
  have hadd := psiOrliczNorm_add_le zero_lt_one le_rfl hmeas_W aestronglyMeasurable_const
    hmem_W hmem_C
  rw [← hζ_eq, div_one, sub_self, Real.rpow_zero, one_mul,
    psiOrliczNorm_const zero_lt_one, div_one, Real.rpow_one, abs_neg] at hadd
  have hdiff_nn : 0 ≤ eta0 - beta0 ^ 2 := by
    rw [← integral_sq_beta0_mul_sub_cube_indicator]
    exact integral_nonneg fun x ↦ sq_nonneg _
  rw [abs_of_nonneg hdiff_nn] at hadd
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hβ2 : (262 / 100 : ℝ) ^ 2 < beta0 ^ 2 := by nlinarith only [hβ_lo]
  have h9β_hi : (9 - beta0) ^ 2 < (9 - 262 / 100 : ℝ) ^ 2 := by nlinarith only [hβ_lo, hβ_hi]
  have hC_bound : (eta0 - beta0 ^ 2) / Real.log 2 ≤ 10 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  exact ⟨hint_ζ, hmem_ζ, by linarith⟩

private lemma p_ae_abs_rademacher :
    ∀ᵐ ε ∂TauCeti.Probability.rademacherMeasure, |ε| = 1 ∧ ε ^ 2 = 1 := by
  have hae := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
    (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id
  filter_upwards [hae] with ε hε
  rcases hε with h1 | h1 <;> rw [id_eq] at h1 <;> rw [h1] <;> norm_num

private lemma p_eOrlicz_fst_sq :
    eOrliczPsiNorm 1 (fun p : ℝ × ℝ ↦ p.1 ^ 2)
        ((gaussianReal 0 1).prod TauCeti.Probability.rademacherMeasure) =
      eOrliczPsiNorm 1 (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
  have hmp : MeasurePreserving Prod.fst
      ((gaussianReal 0 1).prod TauCeti.Probability.rademacherMeasure) (gaussianReal 0 1) :=
    measurePreserving_fst
  simp only [eOrliczPsiNorm_def]
  congr 1; ext c; congr 1; ext _
  conv_rhs => rw [← hmp.map_eq]
  rw [lintegral_map _ hmp.measurable]
  simp only [psiOrlicz_def]; fun_prop

/-- Centeredness and `ψ₁` Orlicz bound (`≤ (9 - beta0) (8 / 3) ≤ 20`) of
`(x, ε) ↦ (9 - beta0) ε x²` under `(gaussianReal 0 1).prod rademacherMeasure`. -/
theorem centered_and_psiOrliczNorm_rademacher_mul_sq :
    let μ := (gaussianReal 0 1).prod TauCeti.Probability.rademacherMeasure
    let g : ℝ × ℝ → ℝ := fun p ↦ (9 - beta0) * p.2 * p.1 ^ 2
    ∫ p, g p ∂μ = 0 ∧
      MemOrliczPsi 1 g μ ∧
      psiOrliczNorm 1 g μ ≤ (9 - beta0) * (8 / 3) ∧
      psiOrliczNorm 1 g μ ≤ 20 := by
  intro μ g
  obtain ⟨hβ_lo, hβ_hi⟩ := beta0_bounds
  have h9β : 0 ≤ 9 - beta0 := by linarith
  have hg_prod : g = fun p : ℝ × ℝ ↦ (p.1 ^ 2) * ((9 - beta0) * p.2) := by ext p; dsimp [g]; ring
  have hint_g : ∫ p, g p ∂μ = 0 := by
    rw [hg_prod, integral_prod_mul (f := fun x : ℝ ↦ x ^ 2)
      (g := fun ε : ℝ ↦ (9 - beta0) * ε), integral_const_mul,
      TauCeti.Probability.integral_id_rademacherMeasure, mul_zero, mul_zero]
  have hcongr : ∀ᵐ p ∂μ, |g p| ≤ |(9 - beta0) * p.1 ^ 2| := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae p_ae_abs_rademacher] with p hp
    dsimp [g]; rw [abs_mul, abs_mul, hp.1, mul_one, abs_mul]
  have he : eOrliczPsiNorm 1 g μ ≤ ENNReal.ofReal ((9 - beta0) * (8 / 3)) := by
    refine (eOrliczPsiNorm_mono_ae zero_lt_one hcongr).trans ?_
    rw [eOrliczPsiNorm_const_mul zero_lt_one, abs_of_nonneg h9β, p_eOrlicz_fst_sq]
    exact (mul_le_mul_of_nonneg_left eOrliczPsiNorm_one_sq_gaussianReal_le zero_le).trans_eq
      (ENNReal.ofReal_mul h9β).symm
  have hnorm : psiOrliczNorm 1 g μ ≤ (9 - beta0) * (8 / 3) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) he
  exact ⟨hint_g, ne_top_of_le_ne_top ENNReal.ofReal_ne_top he, hnorm, by linarith⟩

/-- Centeredness and `ψ₁` Orlicz bound (`≤ (9 - beta0)² (8 / 3 + 2) ≤ 250`) of
`(x, ε) ↦ ((9 - beta0) ε x)² - (9 - beta0)²` under `(gaussianReal 0 1).prod rademacherMeasure`. -/
theorem centered_and_psiOrliczNorm_sq_rademacher_mul :
    let μ := (gaussianReal 0 1).prod TauCeti.Probability.rademacherMeasure
    let h : ℝ × ℝ → ℝ := fun p ↦ ((9 - beta0) * p.2 * p.1) ^ 2 - (9 - beta0) ^ 2
    ∫ p, h p ∂μ = 0 ∧
      MemOrliczPsi 1 h μ ∧
      psiOrliczNorm 1 h μ ≤ (9 - beta0) ^ 2 * (8 / 3 + 2) ∧
      psiOrliczNorm 1 h μ ≤ 250 := by
  intro μ h
  obtain ⟨hβ_lo, hβ_hi⟩ := beta0_bounds
  have h9β2 : 0 ≤ (9 - beta0) ^ 2 := sq_nonneg _
  let h0 : ℝ × ℝ → ℝ := fun p ↦ (9 - beta0) ^ 2 * p.1 ^ 2 + (-(9 - beta0) ^ 2)
  have hae_eq : h =ᵐ[μ] h0 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae p_ae_abs_rademacher] with p hp
    dsimp [h, h0]; linear_combination (9 - beta0) ^ 2 * p.1 ^ 2 * hp.2
  have hint_h : ∫ p, h p ∂μ = 0 := by
    rw [integral_congr_ae hae_eq]
    have hp1 : (fun p : ℝ × ℝ ↦ (9 - beta0) ^ 2 * p.1 ^ 2) =
        fun p : ℝ × ℝ ↦ (p.1 ^ 2) * (9 - beta0) ^ 2 := by ext p; ring
    have hi1 : Integrable (fun p : ℝ × ℝ ↦ (9 - beta0) ^ 2 * p.1 ^ 2) μ := by
      rw [hp1]; exact Integrable.mul_prod (TauCeti.integrable_pow_gaussianReal 0 1 2)
        (integrable_const _)
    rw [integral_add hi1 (integrable_const _), hp1,
      integral_prod_mul (f := fun x : ℝ ↦ x ^ 2) (g := fun _ : ℝ ↦ (9 - beta0) ^ 2),
      p_integral_sq_gaussianReal_zero_one, integral_const, probReal_univ, one_smul, one_mul,
      integral_const, probReal_univ, one_smul, add_neg_cancel]
  have he1 : eOrliczPsiNorm 1 (fun p : ℝ × ℝ ↦ (9 - beta0) ^ 2 * p.1 ^ 2) μ ≤
      ENNReal.ofReal ((9 - beta0) ^ 2 * (8 / 3)) := by
    rw [eOrliczPsiNorm_const_mul zero_lt_one, abs_of_nonneg h9β2, p_eOrlicz_fst_sq]
    exact (mul_le_mul_of_nonneg_left eOrliczPsiNorm_one_sq_gaussianReal_le zero_le).trans_eq
      (ENNReal.ofReal_mul h9β2).symm
  have hmem1 : MemOrliczPsi 1 (fun p : ℝ × ℝ ↦ (9 - beta0) ^ 2 * p.1 ^ 2) μ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top he1
  have hmem2 : MemOrliczPsi 1 (fun _ : ℝ × ℝ ↦ -(9 - beta0) ^ 2) μ := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_const zero_lt_one]; exact ENNReal.ofReal_ne_top
  have hmeas1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (9 - beta0) ^ 2 * p.1 ^ 2) μ :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (9 - beta0) ^ 2 * p.1 ^ 2).aestronglyMeasurable
  have hmem_h0 : MemOrliczPsi 1 h0 μ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hmem1, hmem2⟩))
      (eOrliczPsiNorm_add_le zero_lt_one le_rfl hmeas1 aestronglyMeasurable_const)
  have hmem_h : MemOrliczPsi 1 h μ := by
    rw [memOrliczPsi_iff, eOrliczPsiNorm_congr_ae hae_eq]; exact hmem_h0
  have hadd := psiOrliczNorm_add_le zero_lt_one le_rfl hmeas1 aestronglyMeasurable_const
    hmem1 hmem2
  rw [div_one, sub_self, Real.rpow_zero, one_mul, psiOrliczNorm_const zero_lt_one,
    div_one, Real.rpow_one, abs_neg, abs_of_nonneg h9β2] at hadd
  change psiOrliczNorm 1 h0 μ ≤ _ at hadd
  have hle1 : psiOrliczNorm 1 (fun p : ℝ × ℝ ↦ (9 - beta0) ^ 2 * p.1 ^ 2) μ ≤
      (9 - beta0) ^ 2 * (8 / 3) := ENNReal.toReal_le_of_le_ofReal (by positivity) he1
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hle2 : (9 - beta0) ^ 2 / Real.log 2 ≤ (9 - beta0) ^ 2 * 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [hlog2, h9β2]
  have h9β_hi : (9 - beta0) ^ 2 < (9 - 262 / 100 : ℝ) ^ 2 := by nlinarith only [hβ_lo, hβ_hi]
  have hnorm_h0 : psiOrliczNorm 1 h0 μ ≤ (9 - beta0) ^ 2 * (8 / 3 + 2) := by linarith
  rw [psiOrliczNorm_congr_ae hae_eq]
  exact ⟨hint_h, hmem_h, hnorm_h0, by linarith⟩

/-- Tangent Frobenius norm identity written in terms of `vecNorm`: for unit `u₀` and symmetric `Y`,
`‖Y_T‖_F² = (u₀ᵀ Y u₀)² + 2 ‖(I - u₀ u₀ᵀ) Y u₀‖₂²`. -/
theorem frobeniusNorm_projTangent_sq_eq_vecNorm {u₀ : Fin n → ℝ} (hu₀ : dotProduct u₀ u₀ = 1)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.IsSymm) :
    (frobeniusNorm (projTangent u₀ Y)) ^ 2 =
      (dotProduct u₀ (Y.mulVec u₀)) ^ 2 +
        2 * (vecNorm ((1 - rankOneLift u₀).mulVec (Y.mulVec u₀))) ^ 2 := by
  rw [frobeniusNorm_projTangent_sq_eq hu₀ hY, vecNorm_sq]

/-! ### 2b. Section 4.3 Continuity Perturbation (`dualCert_transfer_of_close_unit`) -/

private lemma p_frobeniusNorm_mul_le_mul_spectralNorm (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * spectralNorm B := by
  rw [frobeniusNorm_def, frobeniusNorm_def, spectralNorm_eq_matrix_spectralNorm]
  exact Matrix.frobenius_norm_mul_le_mul_spectralNorm A B

private lemma p_frobeniusNorm_mul_le_spectralNorm_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm (A * B) ≤ spectralNorm A * frobeniusNorm B := by
  rw [frobeniusNorm_def, frobeniusNorm_def, spectralNorm_eq_matrix_spectralNorm]
  exact Matrix.frobenius_norm_mul_le_spectralNorm_mul A B

private lemma p_frobeniusNorm_rankOneLift_sub_le {u u₀ : Fin n → ℝ}
    (hu : dotProduct u u = 1) (hu₀ : dotProduct u₀ u₀ = 1) :
    frobeniusNorm (rankOneLift u - rankOneLift u₀) ≤ 2 * vecNorm (u - u₀) := by
  have hid : rankOneLift u - rankOneLift u₀ = vecOuter (u - u₀) u + vecOuter u₀ (u - u₀) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, rankOneLift_apply, vecOuter_apply, Pi.sub_apply]
    ring
  rw [hid]
  refine (frobeniusNorm_add_le _ _).trans ?_
  rw [frobeniusNorm_vecOuter, frobeniusNorm_vecOuter, p_vecNorm_eq_one_of_unit hu,
    p_vecNorm_eq_one_of_unit hu₀, mul_one, one_mul, two_mul]

/-- **Section 4.3 Dual-Certificate Continuity Transfer**: if `u, u₀` are unit vectors with
`‖u - u₀‖₂ ≤ η_net`, `‖projTangentPerp u₀ Y‖ ≤ B_perp ≤ 4`, `‖projTangent u₀ Y‖_F ≤ 2 Δ / 3`
(`Δ ≤ 1`), and `η_net ≤ min Δ lam / 200`, then `‖projTangent u Y‖_F ≤ Δ` and
`(c_lo - lam / 2) ‖w‖₂² ≤ wᵀ Y w` for all `w ⊥ u`. -/
theorem dualCert_transfer_of_close_unit {Y : Matrix (Fin n) (Fin n) ℝ}
    {u u₀ : Fin n → ℝ} (hu : dotProduct u u = 1) (hu₀ : dotProduct u₀ u₀ = 1)
    {η_net B_perp c_lo Δ lam : ℝ} (hclose : vecNorm (u - u₀) ≤ η_net)
    (hperp_norm : spectralNorm (projTangentPerp u₀ Y) ≤ B_perp) (hB : B_perp ≤ 4)
    (hperp_lo : ∀ w : Fin n → ℝ, dotProduct w u₀ = 0 →
      c_lo * dotProduct w w ≤ dotProduct w (Y.mulVec w))
    (hT_norm : frobeniusNorm (projTangent u₀ Y) ≤ 2 * Δ / 3) (hΔ_le : Δ ≤ 1)
    (hη_le : η_net ≤ min Δ lam / 200) :
    frobeniusNorm (projTangent u Y) ≤ Δ ∧
      ∀ w : Fin n → ℝ, dotProduct w u = 0 →
        (c_lo - lam / 2) * dotProduct w w ≤ dotProduct w (Y.mulVec w) := by
  have hη_nn : 0 ≤ η_net := (p_vecNorm_nonneg (u - u₀)).trans hclose
  have hη_Δ : η_net ≤ Δ / 200 :=
    hη_le.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hη_lam : η_net ≤ lam / 200 :=
    hη_le.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hη_small : η_net ≤ 1 / 200 := by linarith
  set P₀ : Matrix (Fin n) (Fin n) ℝ := 1 - rankOneLift u₀
  set Λ : Matrix (Fin n) (Fin n) ℝ := rankOneLift u - rankOneLift u₀
  set R : Matrix (Fin n) (Fin n) ℝ := Λ * Y * P₀ + P₀ * Y * Λ - Λ * Y * Λ
  have hΛ_frob : frobeniusNorm Λ ≤ 2 * η_net :=
    (p_frobeniusNorm_rankOneLift_sub_le hu hu₀).trans (by linarith)
  have hΛ_spec : spectralNorm Λ ≤ 2 * η_net := (spectralNorm_le_frobeniusNorm Λ).trans hΛ_frob
  have hP₀_spec : spectralNorm P₀ ≤ 1 := spectralNorm_one_sub_rankOneLift_le_one hu₀
  have hY_spec : spectralNorm Y ≤ 14 / 3 := by
    have h1 : spectralNorm Y ≤
        spectralNorm (projTangent u₀ Y) + spectralNorm (projTangentPerp u₀ Y) := by
      conv_lhs => rw [← add_projTangent_projTangentPerp u₀ Y]
      exact spectralNorm_add_le _ _
    linarith [spectralNorm_le_frobeniusNorm (projTangent u₀ Y)]
  have hPerp_eq : projTangentPerp u Y = projTangentPerp u₀ Y - R := by
    have hPu : 1 - rankOneLift u = P₀ - Λ := by simp only [P₀, Λ]; abel
    rw [projTangentPerp_def, projTangentPerp_def, hPu]; dsimp only [P₀, R]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hT_eq : projTangent u Y = projTangent u₀ Y + R := by
    have h1 := add_projTangent_projTangentPerp u Y
    have h2 := add_projTangent_projTangentPerp u₀ Y
    rw [hPerp_eq] at h1
    calc projTangent u Y = (projTangent u Y + (projTangentPerp u₀ Y - R)) -
          projTangentPerp u₀ Y + R := by abel
      _ = (projTangent u₀ Y + projTangentPerp u₀ Y) - projTangentPerp u₀ Y + R := by rw [h1, h2]
      _ = projTangent u₀ Y + R := by abel
  have hR_frob : frobeniusNorm R ≤ 20 * η_net := by
    have hYP₀ : spectralNorm (Y * P₀) ≤ 14 / 3 := (spectralNorm_mul_le Y P₀).trans
      ((mul_le_mul hY_spec hP₀_spec (spectralNorm_nonneg _) (by norm_num)).trans (by norm_num))
    have hP₀Y : spectralNorm (P₀ * Y) ≤ 14 / 3 := (spectralNorm_mul_le P₀ Y).trans
      ((mul_le_mul hP₀_spec hY_spec (spectralNorm_nonneg _) zero_le_one).trans (by norm_num))
    have hYΛ : spectralNorm (Y * Λ) ≤ (14 / 3) * (2 * η_net) := (spectralNorm_mul_le Y Λ).trans
      (mul_le_mul hY_spec hΛ_spec (spectralNorm_nonneg _) (by norm_num))
    have ht1 : frobeniusNorm (Λ * Y * P₀) ≤ (2 * η_net) * (14 / 3) := by
      rw [Matrix.mul_assoc]; exact (p_frobeniusNorm_mul_le_mul_spectralNorm Λ (Y * P₀)).trans
        (mul_le_mul hΛ_frob hYP₀ (spectralNorm_nonneg _) (by positivity))
    have ht2 : frobeniusNorm (P₀ * Y * Λ) ≤ (14 / 3) * (2 * η_net) :=
      (p_frobeniusNorm_mul_le_spectralNorm_mul (P₀ * Y) Λ).trans
        (mul_le_mul hP₀Y hΛ_frob (frobeniusNorm_nonneg _) (by norm_num))
    have ht3 : frobeniusNorm (Λ * Y * Λ) ≤ (2 * η_net) * ((14 / 3) * (2 * η_net)) := by
      rw [Matrix.mul_assoc]; exact (p_frobeniusNorm_mul_le_mul_spectralNorm Λ (Y * Λ)).trans
        (mul_le_mul hΛ_frob hYΛ (spectralNorm_nonneg _) (by positivity))
    have hsub := frobeniusNorm_sub_le (Λ * Y * P₀ + P₀ * Y * Λ) (Λ * Y * Λ)
    have hadd := frobeniusNorm_add_le (Λ * Y * P₀) (P₀ * Y * Λ)
    have hquad : η_net ^ 2 ≤ (1 / 200 : ℝ) * η_net := by nlinarith only [hη_nn, hη_small]
    dsimp only [R]; linarith
  refine ⟨by rw [hT_eq]; exact (frobeniusNorm_add_le _ _).trans (by linarith), fun w hwu ↦ ?_⟩
  by_cases hw0 : w = 0
  · subst hw0; simp
  have hPmul : ∀ (u' z : Fin n → ℝ),
      (1 - rankOneLift u').mulVec z = z - (dotProduct u' z) • u' := fun u' z ↦ by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, rankOneLift_def, vecOuter_mulVec]
  have hPu_w : (1 - rankOneLift u).mulVec w = w := by
    rw [hPmul, dotProduct_comm u w, hwu, zero_smul, sub_zero]
  have hYu : dotProduct w (Y.mulVec w) = dotProduct w ((projTangentPerp u Y).mulVec w) := by
    rw [projTangentPerp_def, ← Matrix.mulVec_mulVec, hPu_w, ← Matrix.mulVec_mulVec, hPmul,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hwu, mul_zero, sub_zero]
  set w₀ : Fin n → ℝ := P₀.mulVec w
  have hexp : w₀ = w - (dotProduct u₀ w) • u₀ := hPmul u₀ w
  have hw₀_orth : dotProduct w₀ u₀ = 0 := by
    rw [hexp, sub_dotProduct, smul_dotProduct, smul_eq_mul, hu₀, mul_one, dotProduct_comm u₀ w,
      sub_self]
  have hPerp₀_w :
      dotProduct w ((projTangentPerp u₀ Y).mulVec w) = dotProduct w₀ (Y.mulVec w₀) := by
    have h1 : dotProduct w ((projTangentPerp u₀ Y).mulVec w) =
        dotProduct w (Y.mulVec w₀ - (dotProduct u₀ (Y.mulVec w₀)) • u₀) := by
      rw [projTangentPerp_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congrArg (dotProduct w) (hPmul u₀ (Y.mulVec w₀))
    rw [h1, show dotProduct w₀ (Y.mulVec w₀) =
      dotProduct (w - (dotProduct u₀ w) • u₀) (Y.mulVec w₀) by rw [← hexp]]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm w u₀]; ring
  have hw₀_norm : dotProduct w₀ w₀ = dotProduct w w - (dotProduct w u₀) ^ 2 := by
    rw [hexp]; simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hu₀, dotProduct_comm u₀ w]; ring
  have hwu₀_sq : (dotProduct w u₀) ^ 2 ≤ η_net ^ 2 * dotProduct w w := by
    have hdiff : dotProduct w u₀ = dotProduct w (u₀ - u) := by rw [dotProduct_sub, hwu, sub_zero]
    have hsymm : vecNorm (u₀ - u) = vecNorm (u - u₀) := by
      rw [vecNorm_def, show u₀ - u = -(u - u₀) by abel, neg_dotProduct_neg, ← vecNorm_def]
    have hcs := p_abs_dotProduct_le_vecNorm_mul w (u₀ - u); rw [hsymm] at hcs
    have hle : |dotProduct w u₀| ≤ vecNorm w * η_net := by
      rw [hdiff]; exact hcs.trans (mul_le_mul_of_nonneg_left hclose (p_vecNorm_nonneg w))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs, mul_pow, vecNorm_sq] at hsq; linarith
  have hR_quad : |dotProduct w (R.mulVec w)| ≤ 20 * η_net * dotProduct w w :=
    (abs_dotProduct_mulVec_le_spectralNorm R w).trans
      (mul_le_mul_of_nonneg_right ((spectralNorm_le_frobeniusNorm R).trans hR_frob)
        (dotProduct_self_nonneg w))
  have hlo_w₀ : (c_lo - 4 * η_net ^ 2) * dotProduct w w ≤ dotProduct w₀ (Y.mulVec w₀) := by
    have hbase := hperp_lo w₀ hw₀_orth
    by_cases hclo : c_lo ≤ 0
    · have hw₀_le : dotProduct w₀ w₀ ≤ dotProduct w w := by
        rw [hw₀_norm]; linarith [sq_nonneg (dotProduct w u₀)]
      have h1 := mul_le_mul_of_nonpos_left hw₀_le hclo
      have h2 := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg η_net] : c_lo - 4 * η_net ^ 2 ≤
        c_lo) (dotProduct_self_nonneg w)
      linarith
    · push Not at hclo
      by_cases hw₀_z : dotProduct w₀ w₀ = 0
      · have hw_pos : 0 < dotProduct w w := by
          rw [← vecNorm_sq]; exact sq_pos_of_pos (p_vecNorm_pos_of_ne_zero hw0)
        have heq_sq : dotProduct w w = (dotProduct w u₀) ^ 2 := by linarith
        have hη_ge1 : 1 ≤ η_net ^ 2 := by nlinarith only [hw_pos, heq_sq, hwu₀_sq]
        nlinarith only [hη_nn, hη_small, hη_ge1]
      · have hw₀_pos : 0 < dotProduct w₀ w₀ :=
          lt_of_le_of_ne (dotProduct_self_nonneg w₀) (Ne.symm hw₀_z)
        have hP₀w₀ : P₀.mulVec w₀ = w₀ := by
          dsimp only [P₀]; rw [hPmul, dotProduct_comm u₀ w₀, hw₀_orth, zero_smul, sub_zero]
        have hup : dotProduct w₀ (Y.mulVec w₀) ≤ 4 * dotProduct w₀ w₀ := by
          have hYw₀ : dotProduct w₀ (Y.mulVec w₀) =
              dotProduct w₀ ((projTangentPerp u₀ Y).mulVec w₀) := by
            rw [projTangentPerp_def, show 1 - rankOneLift u₀ = P₀ from rfl,
              ← Matrix.mulVec_mulVec, hP₀w₀, ← Matrix.mulVec_mulVec,
              show P₀.mulVec (Y.mulVec w₀) = (1 - rankOneLift u₀).mulVec (Y.mulVec w₀) from rfl,
              hPmul, dotProduct_sub, dotProduct_smul, smul_eq_mul, hw₀_orth, mul_zero, sub_zero]
          rw [hYw₀]
          exact (le_abs_self _).trans <| (abs_dotProduct_mulVec_le_spectralNorm _ w₀).trans
            (mul_le_mul_of_nonneg_right (hperp_norm.trans hB) hw₀_pos.le)
        have hclo_le_4 : c_lo ≤ 4 := by nlinarith only [hbase, hup, hw₀_pos]
        have hw₀_ge : (1 - η_net ^ 2) * dotProduct w w ≤ dotProduct w₀ w₀ := by linarith
        have h1 := mul_le_mul_of_nonneg_left hw₀_ge hclo.le
        have h3 : c_lo - 4 * η_net ^ 2 ≤ c_lo * (1 - η_net ^ 2) := by
          nlinarith only [hclo_le_4, sq_nonneg η_net]
        have h2 : (c_lo - 4 * η_net ^ 2) * dotProduct w w ≤
            c_lo * ((1 - η_net ^ 2) * dotProduct w w) := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right h3 (dotProduct_self_nonneg w)
        linarith
  have hloss : 20 * η_net + 4 * η_net ^ 2 ≤ lam / 2 := by nlinarith only [hη_nn, hη_small, hη_lam]
  rw [hYu, hPerp_eq, Matrix.sub_mulVec, dotProduct_sub, hPerp₀_w]
  linarith [mul_le_mul_of_nonneg_right hloss (dotProduct_self_nonneg w),
    le_abs_self (dotProduct w (R.mulVec w))]

/-! ### 3. Leading Eigenvector Estimate, Perturbation Bounds, and Theorem 2 Counterexample -/

/-- Symmetric part `\frac{1}{2}(X_hat + X_hatᵀ)` of a real `n × n` matrix `X_hat`. -/
def symPart (X_hat : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (X_hat + X_hatᵀ)

theorem symPart_def (X_hat : Matrix (Fin n) (Fin n) ℝ) :
    symPart X_hat = (1 / 2 : ℝ) • (X_hat + X_hatᵀ) := by rfl

/-- The symmetric part `symPart X_hat` of any real square matrix `X_hat` is Hermitian. -/
theorem isHermitian_symPart (X_hat : Matrix (Fin n) (Fin n) ℝ) : (symPart X_hat).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, symPart_def,
    transpose_smul, transpose_add, transpose_transpose, add_comm]

/-- Canonical index in `Fin n` corresponding to sorted eigenvalue index `0` when `0 < n`. -/
def topEigenIndex (hn : 0 < n) : Fin n :=
  Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    ⟨0, by rw [Fintype.card_fin]; exact hn⟩

theorem topEigenIndex_def (hn : 0 < n) :
    topEigenIndex hn = Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      ⟨0, by rw [Fintype.card_fin]; exact hn⟩ := by rfl

/-- Leading-eigenvector signal estimate `√(max(λ_max, 0)) v_max` extracted from `symPart X_hat`
(agreeing with `X_hat`'s top eigenpair whenever `X_hat ⪰ 0`). -/
def leadingEigenvectorEstimate (X_hat : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  if hn : 0 < n then
    let hS := isHermitian_symPart X_hat
    let idx0 := topEigenIndex hn
    Real.sqrt (max (hS.eigenvalues idx0) 0) • ⇑(hS.eigenvectorBasis idx0)
  else 0

theorem leadingEigenvectorEstimate_def (X_hat : Matrix (Fin n) (Fin n) ℝ) :
    leadingEigenvectorEstimate X_hat =
      if hn : 0 < n then
        let hS := isHermitian_symPart X_hat
        let idx0 := topEigenIndex hn
        Real.sqrt (max (hS.eigenvalues idx0) 0) • ⇑(hS.eigenvectorBasis idx0)
      else 0 := by rfl

private theorem p_rank_rankOneLift_le_one (x : Fin n → ℝ) : (rankOneLift x).rank ≤ 1 := by
  let M : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ x i
  let N : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ x j
  have hMN : rankOneLift x = M * N := by ext i j; simp [rankOneLift_apply, M, N, Matrix.mul_apply]
  rw [hMN]
  exact (Matrix.rank_mul_le_left M N).trans ((Matrix.rank_le_width M).trans_eq (Fintype.card_fin 1))

private theorem p_spectralNorm_leading_residual_le {X_hat : Matrix (Fin n) (Fin n) ℝ}
    (hX : X_hat.PosSemidef) (x₀ : Fin n → ℝ) :
    spectralNorm (X_hat - rankOneLift (leadingEigenvectorEstimate X_hat)) ≤
      spectralNorm (X_hat - rankOneLift x₀) := by
  by_cases hn : 0 < n
  · have hsymEq : symPart X_hat = X_hat := by
      have hs : X_hatᵀ = X_hat := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          hX.isHermitian
      ext i j; simp [symPart_def, hs]; ring
    have hHerm : (symPart X_hat).IsHermitian := isHermitian_symPart X_hat
    set idx0 := topEigenIndex hn; set b := hHerm.eigenvectorBasis
    have hlead : leadingEigenvectorEstimate X_hat =
        Real.sqrt (max (hHerm.eigenvalues idx0) 0) • ⇑(b idx0) := by
      simp only [leadingEigenvectorEstimate_def, hn, ↓reduceDIte]; rfl
    have hlam0_nn : 0 ≤ hHerm.eigenvalues idx0 := (hsymEq.symm ▸ hX).eigenvalues_nonneg idx0
    have hlift : rankOneLift (leadingEigenvectorEstimate X_hat) =
        (hHerm.eigenvalues idx0) • rankOneLift ⇑(b idx0) := by
      rw [hlead, max_eq_left hlam0_nn, rankOneLift_def, vecOuter_smul_left, vecOuter_smul_right,
        smul_smul, Real.mul_self_sqrt hlam0_nn, ← rankOneLift_def]
    set R := X_hat - rankOneLift (leadingEigenvectorEstimate X_hat)
    set E := spectralNorm (X_hat - rankOneLift x₀)
    have hE_nn : 0 ≤ E := spectralNorm_nonneg _
    have heig_le_E : ∀ j : Fin n, j ≠ idx0 → |hHerm.eigenvalues j| ≤ E := fun j hj ↦ by
      let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      set k : Fin (Fintype.card (Fin n)) := eqv.symm j
      have hk_ne : k ≠ ⟨0, by rw [Fintype.card_fin]; exact hn⟩ := fun hk0 ↦
        hj (by dsimp only [idx0]; rw [topEigenIndex_def, ← hk0, eqv.apply_symm_apply])
      have hk1 : 1 ≤ (k : ℕ) := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hk_ne (Fin.ext h0)
      have hB := posSemidef_rankOneLift x₀
      have hB0 : hB.isHermitian.eigenvalues₀ k = 0 :=
        hB.eigenvalues₀_eq_zero_of_rank_le (p_rank_rankOneLift_le_one x₀) k hk1
      have hweyl : |hHerm.eigenvalues₀ k - hB.isHermitian.eigenvalues₀ k| ≤ E := by
        open scoped Matrix.Norms.L2Operator in
        exact (hHerm.abs_eigenvalues₀_sub_le_norm hB.isHermitian k).trans_eq
          (by rw [hsymEq, ← spectralNorm_def])
      have hkj : hHerm.eigenvalues j = hHerm.eigenvalues₀ k := by
        rw [← eqv.apply_symm_apply j]; exact hHerm.eigenvalues_apply_equivOfCardEq k
      rwa [hkj, ← sub_zero (hHerm.eigenvalues₀ k), ← hB0]
    rw [spectralNorm_eq_matrix_spectralNorm, Matrix.spectralNorm_le_iff hE_nn]; intro u
    have hb_inner : ∀ x y : Fin n, ⟪b x, b y⟫_ℝ = if x = y then 1 else 0 := fun x y ↦ by
      by_cases hxy : x = y
      · subst hxy; simp [b.orthonormal.1 x]
      · simp [hxy, b.orthonormal.2 hxy]
    have hR_b : ∀ j : Fin n, R.toEuclideanLin (b j) =
        (if j = idx0 then (0 : ℝ) else hHerm.eigenvalues j) • b j := fun j ↦ by
      ext i
      change (R *ᵥ ⇑(b j)) i = ((if j = idx0 then (0 : ℝ) else hHerm.eigenvalues j) • b j).ofLp i
      have hmul_X : X_hat *ᵥ ⇑(b j) = (hHerm.eigenvalues j) • ⇑(b j) :=
        (congrArg (· *ᵥ ⇑(b j)) hsymEq.symm).trans (hHerm.mulVec_eigenvectorBasis j)
      have horth : dotProduct ⇑(b idx0) ⇑(b j) = if j = idx0 then 1 else 0 := by
        rw [← hb_inner j idx0, PiLp.inner_apply, dotProduct]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [RCLike.inner_apply, conj_trivial]
      simp only [R, Matrix.sub_mulVec, hmul_X, hlift, Matrix.smul_mulVec, rankOneLift_def,
        vecOuter_mulVec, horth]
      by_cases hj : j = idx0 <;> simp [hj]
    have hRu : R.toEuclideanLin u =
        ∑ j : Fin n, ((if j = idx0 then (0 : ℝ) else hHerm.eigenvalues j) * ⟪b j, u⟫_ℝ) • b j := by
      conv_lhs => rw [← b.sum_repr' u]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, hR_b j, smul_smul, mul_comm]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hE_nn (norm_nonneg u))).mp ?_
    have hnorm_Ru : ‖R.toEuclideanLin u‖ ^ 2 =
        ∑ j : Fin n, ((if j = idx0 then (0 : ℝ) else hHerm.eigenvalues j) * ⟪b j, u⟫_ℝ) ^ 2 := by
      rw [← b.repr.norm_map (R.toEuclideanLin u), EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [OrthonormalBasis.repr_apply_apply, hRu, inner_sum, Real.norm_eq_abs, sq_abs]; congr 1
      simp only [real_inner_smul_right, hb_inner, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hnorm_u : ‖u‖ ^ 2 = ∑ j : Fin n, ⟪b j, u⟫_ℝ ^ 2 := by
      rw [← b.repr.norm_map u, EuclideanSpace.norm_sq_eq]
      simp [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm_Ru, mul_pow, hnorm_u, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_pow]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hj : j = idx0
    · simp [hj, sq_nonneg E]
    · simp only [hj, ↓reduceIte]
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (heig_le_E j hj) 2
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    rw [Subsingleton.elim (X_hat - rankOneLift (leadingEigenvectorEstimate X_hat)) 0,
      Subsingleton.elim (X_hat - rankOneLift x₀) 0]

/-- **Best rank-one Frobenius perturbation bound** for `leadingEigenvectorEstimate`: for any
`X_hat ⪰ 0` and any `x₀ : Fin n → ℝ`,
`‖x_hat x_hatᵀ - x₀ x₀ᵀ‖_F ≤ 2 √2 ‖X_hat - x₀ x₀ᵀ‖_F`. -/
theorem frobeniusNorm_rankOneLift_leadingEigenvectorEstimate_sub_le
    {X_hat : Matrix (Fin n) (Fin n) ℝ} (hX : X_hat.PosSemidef) (x₀ : Fin n → ℝ) :
    frobeniusNorm (rankOneLift (leadingEigenvectorEstimate X_hat) - rankOneLift x₀) ≤
      2 * Real.sqrt 2 * frobeniusNorm (X_hat - rankOneLift x₀) := by
  set x_hat := leadingEigenvectorEstimate X_hat
  set D := rankOneLift x_hat - rankOneLift x₀
  have hD_symm : D.IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, (isSymm_rankOneLift x_hat).eq, (isSymm_rankOneLift x₀).eq]
  have hD_rank : D.rank ≤ 2 := by
    dsimp [D]; rw [sub_eq_add_neg]; exact (Matrix.rank_add_le _ _).trans <| by
      rw [Matrix.rank_neg]
      exact Nat.add_le_add (p_rank_rankOneLift_le_one x_hat) (p_rank_rankOneLift_le_one x₀)
  have hD_spec : spectralNorm D ≤ 2 * frobeniusNorm (X_hat - rankOneLift x₀) := by
    have hsplit : D = (X_hat - rankOneLift x₀) - (X_hat - rankOneLift x_hat) := by dsimp [D]; abel
    have h1 : spectralNorm D ≤
        spectralNorm (X_hat - rankOneLift x₀) + spectralNorm (X_hat - rankOneLift x_hat) := by
      rw [hsplit]; exact spectralNorm_sub_le _ _
    linarith [p_spectralNorm_leading_residual_le hX x₀,
      spectralNorm_le_frobeniusNorm (X_hat - rankOneLift x₀)]
  have hfrob := frobeniusNorm_le_sqrt_rank_mul_spectralNorm hD_symm hD_rank
  rw [Nat.cast_ofNat] at hfrob
  have hmul := mul_le_mul_of_nonneg_left hD_spec (Real.sqrt_nonneg 2)
  linarith [show Real.sqrt 2 * (2 * frobeniusNorm (X_hat - rankOneLift x₀)) =
    2 * Real.sqrt 2 * frobeniusNorm (X_hat - rankOneLift x₀) by ring]

/-- **Phase-ambiguous vector perturbation bounds from rank-one lift error**: if
`‖u uᵀ - v vᵀ‖_F ≤ F`, then unconditionally `min(‖u - v‖₂, ‖u + v‖₂) ≤ 2 √F`, and whenever
`v ≠ 0`, `min(‖u - v‖₂, ‖u + v‖₂) ≤ √2 F / ‖v‖₂`. -/
theorem min_vecNorm_sub_or_add_le_of_rankOneLift_sub {u v : Fin n → ℝ} {F : ℝ}
    (hF : frobeniusNorm (rankOneLift u - rankOneLift v) ≤ F) :
    min (vecNorm (u - v)) (vecNorm (u + v)) ≤ 2 * Real.sqrt F ∧
      (v ≠ 0 → min (vecNorm (u - v)) (vecNorm (u + v)) ≤ Real.sqrt 2 * F / vecNorm v) := by
  have hF_nn : 0 ≤ F := (frobeniusNorm_nonneg _).trans hF
  set a := vecNorm u; set b := vecNorm v; set d := dotProduct u v
  set G := frobeniusNorm (rankOneLift u - rankOneLift v)
  set m_err := min (vecNorm (u - v)) (vecNorm (u + v))
  have hm_nn : 0 ≤ m_err := le_min (p_vecNorm_nonneg _) (p_vecNorm_nonneg _)
  have hG_sq : G ^ 2 = a ^ 4 + b ^ 4 - 2 * d ^ 2 := by
    dsimp only [G, a, b, d]
    simp only [← matInner_self_eq_frobeniusNorm_sq, matInner_sub_right, rankOneLift_def,
      matInner_vecOuter, Matrix.sub_mulVec, vecOuter_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, ← vecNorm_sq, dotProduct_comm v u]; ring
  have hsub_sq : (vecNorm (u - v)) ^ 2 = a ^ 2 + b ^ 2 - 2 * d := by
    rw [vecNorm_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, ← vecNorm_sq, ← vecNorm_sq,
      dotProduct_comm v u]; dsimp [a, b, d]; ring
  have hadd_sq : (vecNorm (u + v)) ^ 2 = a ^ 2 + b ^ 2 + 2 * d := by
    rw [vecNorm_sq, add_dotProduct, dotProduct_add, dotProduct_add, ← vecNorm_sq, ← vecNorm_sq,
      dotProduct_comm v u]; dsimp [a, b, d]; ring
  have hm_sq : m_err ^ 2 ≤ a ^ 2 + b ^ 2 - 2 * |d| := by
    rcases le_or_gt 0 d with hd | hd
    · rw [abs_of_nonneg hd, ← hsub_sq]; exact pow_le_pow_left₀ hm_nn (min_le_left _ _) 2
    · rw [abs_of_neg hd, show a ^ 2 + b ^ 2 - 2 * -d = a ^ 2 + b ^ 2 + 2 * d by ring, ← hadd_sq]
      exact pow_le_pow_left₀ hm_nn (min_le_right _ _) 2
  have hkey : (a ^ 2 + b ^ 2 - 2 * |d|) * (a ^ 2 + b ^ 2 + 2 * |d|) ≤ 2 * F ^ 2 := by
    have hid : (a ^ 2 + b ^ 2 - 2 * |d|) * (a ^ 2 + b ^ 2 + 2 * |d|) + (a ^ 2 - b ^ 2) ^ 2 =
        2 * G ^ 2 := by rw [hG_sq]; linear_combination -4 * sq_abs d
    linarith [pow_le_pow_left₀ (frobeniusNorm_nonneg _) hF 2, sq_nonneg (a ^ 2 - b ^ 2)]
  have hfac_nn : 0 ≤ a ^ 2 + b ^ 2 - 2 * |d| := (sq_nonneg m_err).trans hm_sq
  refine ⟨?_, fun hv ↦ ?_⟩
  · have hm4 : m_err ^ 4 ≤ (2 * Real.sqrt F) ^ 4 := by
      have hplus_ge : m_err ^ 2 ≤ a ^ 2 + b ^ 2 + 2 * |d| :=
        hm_sq.trans (by linarith [abs_nonneg d])
      have hprod := mul_le_mul hm_sq hplus_ge (sq_nonneg m_err) hfac_nn
      have hF4 : (2 * Real.sqrt F) ^ 4 = 16 * F ^ 2 := by
        rw [mul_pow, show (Real.sqrt F) ^ 4 = ((Real.sqrt F) ^ 2) ^ 2 by ring,
          Real.sq_sqrt hF_nn]; ring
      rw [hF4]; linarith [show m_err ^ 4 = m_err ^ 2 * m_err ^ 2 by ring, sq_nonneg F]
    by_contra hgt; push Not at hgt
    linarith [pow_lt_pow_left₀ hgt (by positivity : 0 ≤ 2 * Real.sqrt F) (by norm_num : 4 ≠ 0)]
  · have hb_pos : 0 < b := p_vecNorm_pos_of_ne_zero hv
    have hmb : (m_err * b) ^ 2 ≤ (Real.sqrt 2 * F) ^ 2 := by
      have hplus_b : b ^ 2 ≤ a ^ 2 + b ^ 2 + 2 * |d| := by linarith [sq_nonneg a, abs_nonneg d]
      have hprod := mul_le_mul hm_sq hplus_b (sq_nonneg b) hfac_nn
      rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; linarith
    exact (le_div_iff₀ hb_pos).mpr
      ((sq_le_sq₀ (mul_nonneg hm_nn hb_pos.le) (by positivity)).mp hmb)

/-- **Bounded-SNR leading-eigenvector recovery bound**: if `X_hat ⪰ 0`, `x₀ ≠ 0`,
`0 ≤ noise_ratio ≤ max K_err 1 * ‖x₀‖₂²`, and `‖X_hat - x₀ x₀ᵀ‖_F ≤ K_err * noise_ratio`, then
`min(‖x_hat - x₀‖₂, ‖x_hat + x₀‖₂) ≤ 4 max(K_err, 1) min(‖x₀‖₂, noise_ratio / ‖x₀‖₂)`. -/
theorem leadingEigenvectorEstimate_error_le_min {X_hat : Matrix (Fin n) (Fin n) ℝ}
    (hX : X_hat.PosSemidef) {x₀ : Fin n → ℝ} (hx₀ : x₀ ≠ 0)
    {noise_ratio K_err : ℝ} (hnoise_nn : 0 ≤ noise_ratio)
    (hSNR : noise_ratio ≤ max K_err 1 * (vecNorm x₀) ^ 2)
    (hE : frobeniusNorm (X_hat - rankOneLift x₀) ≤ K_err * noise_ratio) :
    min (vecNorm (leadingEigenvectorEstimate X_hat - x₀))
        (vecNorm (leadingEigenvectorEstimate X_hat + x₀)) ≤
      4 * max K_err 1 * min (vecNorm x₀) (noise_ratio / vecNorm x₀) := by
  have hx₀_pos : 0 < vecNorm x₀ := p_vecNorm_pos_of_ne_zero hx₀
  have hrank1 := (frobeniusNorm_rankOneLift_leadingEigenvectorEstimate_sub_le hX x₀).trans
    (mul_le_mul_of_nonneg_left hE (by positivity))
  have hvec := min_vecNorm_sub_or_add_le_of_rankOneLift_sub hrank1
  by_cases hn0 : noise_ratio = 0
  · subst hn0
    simp only [mul_zero, Real.sqrt_zero] at hvec
    rw [zero_div, min_eq_right hx₀_pos.le, mul_zero]
    exact hvec.1
  have hpn : 0 < noise_ratio := lt_of_le_of_ne hnoise_nn (Ne.symm hn0)
  have hK_nn : 0 ≤ K_err := nonneg_of_mul_nonneg_left ((frobeniusNorm_nonneg _).trans hE) hpn
  rcases le_or_gt noise_ratio ((vecNorm x₀) ^ 2) with hlo | hhi
  · have hlin := hvec.2 hx₀
    have hsimp : Real.sqrt 2 * (2 * Real.sqrt 2 * (K_err * noise_ratio)) / vecNorm x₀ =
        4 * K_err * (noise_ratio / vecNorm x₀) := by
      calc Real.sqrt 2 * (2 * Real.sqrt 2 * (K_err * noise_ratio)) / vecNorm x₀
          = 2 * (Real.sqrt 2 * Real.sqrt 2) * K_err * (noise_ratio / vecNorm x₀) := by ring
        _ = 4 * K_err * (noise_ratio / vecNorm x₀) := by
            rw [Real.mul_self_sqrt zero_le_two]; ring
    rw [hsimp] at hlin
    rw [min_eq_right ((div_le_iff₀ hx₀_pos).mpr (by rwa [sq] at hlo))]
    exact hlin.trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left K_err 1) (by norm_num))
      (div_nonneg hnoise_nn hx₀_pos.le)
  · rw [min_eq_left ((le_div_iff₀ hx₀_pos).mpr (by rw [← sq]; exact hhi.le))]
    have hsq_bound : Real.sqrt (2 * Real.sqrt 2 * (K_err * noise_ratio)) ≤
        2 * max K_err 1 * vecNorm x₀ := by
      have hK_max : K_err ≤ max K_err 1 := le_max_left K_err 1
      have hK_pos : 0 < max K_err 1 := lt_of_lt_of_le zero_lt_one (le_max_right K_err 1)
      have hs2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have hprod : 2 * Real.sqrt 2 * (K_err * noise_ratio) ≤
          (2 * max K_err 1 * vecNorm x₀) ^ 2 := by
        calc 2 * Real.sqrt 2 * (K_err * noise_ratio)
            ≤ 2 * 2 * (max K_err 1 * (max K_err 1 * (vecNorm x₀) ^ 2)) := by
              refine mul_le_mul (by linarith) (mul_le_mul hK_max hSNR hnoise_nn hK_pos.le)
                (mul_nonneg hK_nn hnoise_nn) (by norm_num)
          _ = (2 * max K_err 1 * vecNorm x₀) ^ 2 := by ring
      exact (Real.sqrt_le_iff.mpr ⟨by positivity, hprod⟩)
    calc min (vecNorm (leadingEigenvectorEstimate X_hat - x₀))
          (vecNorm (leadingEigenvectorEstimate X_hat + x₀))
        ≤ 2 * Real.sqrt (2 * Real.sqrt 2 * (K_err * noise_ratio)) := hvec.1
      _ ≤ 2 * (2 * max K_err 1 * vecNorm x₀) := by linarith
      _ = 4 * max K_err 1 * vecNorm x₀ := by ring

end Papers.arxiv_2311_13219
end
