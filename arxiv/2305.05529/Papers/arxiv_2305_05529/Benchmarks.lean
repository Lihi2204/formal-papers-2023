module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lezhi Tan, Jianfeng Lu, "Accelerate
   Langevin Sampling with Birth-Death Process and Exploration Component", arXiv:2305.05529 (v2),
   https://arxiv.org/abs/2305.05529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05529.Algorithm
public import TauCeti.Probability.Distributions.SkewNormal.Basic

import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

/-!
# Numerical Benchmark Target Distributions (Examples 1, 2, and 3)

This module formalizes under standard Lean axioms the three benchmark target distributions and
initial parameters from Section 4 of `BDEC.tex`
(`arXiv:2305.05529v1`) using canonical `TauCeti` Gaussian mixture and skew-normal densities:

1. **Example 1 (`\label{setting1}`, Section 4.1)**: 2D 4-component heterogeneous Gaussian mixture
   `example1TargetDensity` expressed via `TauCeti.Probability.weightedGaussianMixtureReal`, with
   positivity, smoothness, and unit total integral (`integral_example1TargetDensity_eq_one`).
2. **Example 2 (Section 4.2)**: 2D Seemingly-Unrelated Regression (SUR) matrix
   `example2SurMatrix` and domain-guarded potential `example2SurPotential`, proving symmetry,
   everywhere strict diagonal positivity, positive definiteness at the origin
   (`example2SurMatrix_zero_posDef`), and strictly negative determinant / indefiniteness of the
   printed matrix (`BDEC.tex:788` / `main.tex:890`) at `example2Mode1`, `example2Mode2`, and
   `example2Init` (see `README.md`, `## Formalization Notes` Section 5).
3. **Example 3 (`\label{subsection:Example3}`, Section 4.3)**: 20D 4-component skew-normal product
   mixture `example3TargetDensity` built directly on `TauCeti.Probability.skewNormalPDFReal`, with
   antipodal mode symmetries, everywhere strict positivity, integrability, and exact total integral
   `integral_example3TargetDensity_eq_four`.

## Source correspondence

Corresponds to Section 4 (`\label{setting1}`, lines 722–840) of
`BDEC.tex` (`arXiv:2305.05529v1`).
-/

public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability WithLp
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_05529

/-! ### 1. Example 1: 2D Four-Component Gaussian Mixture -/

section Example1

/-- Equal mixture weight $w_i = 1 / 4$ for Example 1 ($i \in \{1, 2, 3, 4\}$). -/
def example1Weight (_i : Fin 4) : ℝ := 1 / 4

/-- Strict positivity of `example1Weight`. -/
theorem example1Weight_pos (i : Fin 4) : 0 < example1Weight i := by
  dsimp [example1Weight]; norm_num

/-- The mixture weights of Example 1 sum to $1$. -/
theorem sum_example1Weight_eq_one : ∑ i : Fin 4, example1Weight i = 1 := by
  simp [example1Weight]

/-- Mode centers $\mu_1 = (0, 8)^T$, $\mu_2 = (0, 2)^T$, $\mu_3 = (-3, 5)^T$,
$\mu_4 = (3, 5)^T$ of Example 1 in `EuclideanSpace ℝ (Fin 2)`. -/
def example1Mode : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![toLp 2 ![0, 8], toLp 2 ![0, 2], toLp 2 ![-3, 5], toLp 2 ![3, 5]]

/-- Diagonal covariance matrices $\Sigma_1 = \Sigma_2 = \mathrm{diag}(1.2, 0.01)$ and
$\Sigma_3 = \Sigma_4 = \mathrm{diag}(0.01, 2)$ of Example 1. -/
def example1Cov : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.diagonal ![6 / 5, 1 / 100], Matrix.diagonal ![6 / 5, 1 / 100],
    Matrix.diagonal ![1 / 100, 2], Matrix.diagonal ![1 / 100, 2]]

/-- Initial Gaussian covariance $\Sigma_0 = \mathrm{diag}(0.3, 0.01)$ of Example 1. -/
def example1InitCov : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3 / 10, 1 / 100]

/-- Every component covariance matrix $\Sigma_i$ in Example 1 is positive definite. -/
theorem example1Cov_posDef (i : Fin 4) : (example1Cov i).PosDef := by
  fin_cases i <;> exact Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num

/-- Every component covariance matrix $\Sigma_i$ in Example 1 has strictly positive determinant. -/
theorem example1Cov_det_pos (i : Fin 4) : 0 < (example1Cov i).det := (example1Cov_posDef i).det_pos

/-- Target probability density $\pi(x) = \sum_{i=1}^4 \frac{1}{4} \mathcal{N}(x; \mu_i, \Sigma_i)$
of the 2D 4-component Gaussian mixture in Example 1, built on
`TauCeti.Probability.weightedGaussianMixtureReal`. -/
def example1TargetDensity (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.Probability.weightedGaussianMixtureReal example1Weight example1Mode example1Cov x

/-- Definitional unfolding of `example1TargetDensity`. -/
theorem example1TargetDensity_def :
    example1TargetDensity =
      TauCeti.Probability.weightedGaussianMixtureReal example1Weight example1Mode example1Cov := by
  rfl

/-- Pointwise evaluation of `example1TargetDensity`. -/
@[simp, grind =]
theorem example1TargetDensity_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example1TargetDensity x =
      ∑ i : Fin 4, example1Weight i *
        TauCeti.Probability.multivariateGaussianPDFReal (example1Mode i) (example1Cov i) x := by
  rw [example1TargetDensity_def,
    ← gaussianMixtureProposal_def ⟨example1Mode, example1Cov, example1Weight⟩]
  exact gaussianMixtureProposal_apply ⟨example1Mode, example1Cov, example1Weight⟩ x

/-- Smoothness of `example1TargetDensity`. -/
theorem contDiff_example1TargetDensity {n : WithTop ℕ∞} :
    ContDiff ℝ n example1TargetDensity := by
  rw [example1TargetDensity_def,
    ← gaussianMixtureProposal_def ⟨example1Mode, example1Cov, example1Weight⟩]
  exact contDiff_gaussianMixtureProposal ⟨example1Mode, example1Cov, example1Weight⟩

/-- The target density of Example 1 is strictly positive everywhere on $\mathbb{R}^2$. -/
theorem example1TargetDensity_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < example1TargetDensity x := by
  rw [example1TargetDensity_def,
    ← gaussianMixtureProposal_def ⟨example1Mode, example1Cov, example1Weight⟩]
  exact gaussianMixtureProposal_pos (I := ⟨example1Mode, example1Cov, example1Weight⟩)
    example1Weight_pos example1Cov_det_pos x

/-- Normalization and integrability of `example1TargetDensity`:
$\int_{\mathbb{R}^2} \pi(x)\,dx = 1$. -/
theorem integral_example1TargetDensity_eq_one :
    Integrable example1TargetDensity volume ∧ ∫ x, example1TargetDensity x ∂volume = 1 := by
  let p : StdSimplex ℝ≥0 (Fin 4) :=
    ⟨Finsupp.equivFunOnFinite.symm (fun _ ↦ 1 / 4), by
      intro i; simp, by simp [Finsupp.sum_fintype]⟩
  have hS : ∀ i : Fin 4, 0 < p.weights i → (example1Cov i).PosDef :=
    fun i _ ↦ example1Cov_posDef i
  have hpdf_eq : example1TargetDensity =
      TauCeti.Probability.multivariateGaussianMixturePDFReal p example1Mode example1Cov := by
    ext x
    rw [TauCeti.Probability.multivariateGaussianMixturePDFReal_eq_sum_of_posDef hS x,
      example1TargetDensity_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [p, example1Weight]
  have hmeas_eq :
      TauCeti.Probability.multivariateGaussianMixtureMeasure p example1Mode example1Cov =
        volume.withDensity
          (TauCeti.Probability.multivariateGaussianMixturePDF p example1Mode example1Cov) :=
    TauCeti.Probability.multivariateGaussianMixtureMeasure_eq_withDensity hS
  have hlint :
      ∫⁻ x, TauCeti.Probability.multivariateGaussianMixturePDF
        p example1Mode example1Cov x ∂volume = 1 := by
    have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ Set.univ) hmeas_eq
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1.symm
  have hmeas_f : Measurable example1TargetDensity := by
    rw [hpdf_eq]; exact TauCeti.Probability.measurable_multivariateGaussianMixturePDFReal _ _ _
  have hnonneg : ∀ x, 0 ≤ example1TargetDensity x :=
    fun x ↦ (example1TargetDensity_pos x).le
  have hofReal : (fun x ↦ ENNReal.ofReal (example1TargetDensity x)) =
      TauCeti.Probability.multivariateGaussianMixturePDF p example1Mode example1Cov := by
    ext x
    rw [hpdf_eq, ← TauCeti.Probability.multivariateGaussianMixturePDF_eq_ofReal]
  have hlint_f : ∫⁻ x, ENNReal.ofReal (example1TargetDensity x) ∂volume = 1 := by
    rwa [hofReal]
  have hint_f : Integrable example1TargetDensity volume :=
    ⟨hmeas_f.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnonneg), hlint_f]
      exact ENNReal.one_lt_top⟩
  refine ⟨hint_f, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg)
    hmeas_f.aestronglyMeasurable, hlint_f, ENNReal.toReal_one]

end Example1

/-! ### 2. Example 2: 2D Seemingly-Unrelated Regression Model -/

section Example2

/-- The $2 \times 2$ covariance matrix $\mathbf{\Sigma}(x_1, x_2)$ of the 2D Seemingly-Unrelated
Regression (SUR) benchmark model in Example 2. -/
def example2SurMatrix (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (770 / 100) * (x 0) ^ 2 - (1927 / 100) * (x 0) + (2109 / 100)
    else if i = 1 ∧ j = 1 then (2731 / 100) * (x 1) ^ 2 - (9740 / 100) * (x 1) + (11419 / 100)
    else (511 / 100) * (x 0) * (x 1) - (342 / 100) * (x 0) - (351 / 100) * (x 1) + (2352 / 100)

/-- The SUR matrix $\mathbf{\Sigma}(x)$ in Example 2 is symmetric for every $x \in \mathbb{R}^2$.
-/
theorem example2SurMatrix_isSymm (x : EuclideanSpace ℝ (Fin 2)) :
    (example2SurMatrix x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Both diagonal entries of $\mathbf{\Sigma}(x)$ in Example 2 are strictly positive for every
$x \in \mathbb{R}^2$. -/
theorem example2SurMatrix_diag_pos (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    0 < example2SurMatrix x i i := by
  fin_cases i
  · dsimp [example2SurMatrix]; have hsq : 0 ≤ ((x 0) - 1927 / 1540) ^ 2 := sq_nonneg _; nlinarith
  · dsimp [example2SurMatrix]; have hsq : 0 ≤ ((x 1) - 4870 / 2731) ^ 2 := sq_nonneg _; nlinarith

/-- At the origin $x = 0$, the SUR matrix $\mathbf{\Sigma}(0)$ has strictly positive determinant. -/
theorem example2SurMatrix_zero_det_pos : 0 < (example2SurMatrix 0).det := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
  have h1 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  rw [Matrix.det_fin_two]; simp only [example2SurMatrix, Matrix.of_apply, h0, h1]; norm_num

/-- At the origin $x = 0$, the SUR matrix $\mathbf{\Sigma}(0)$ is positive definite. -/
theorem example2SurMatrix_zero_posDef : (example2SurMatrix 0).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨example2SurMatrix_isSymm 0, fun v hv ↦ ?_⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
  have h1 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  have hquad : star v ⬝ᵥ (example2SurMatrix 0).mulVec v =
      (2109 / 100) * (v 0 + (2352 / 2109) * v 1) ^ 2 +
        (11419 / 100 - 2352 ^ 2 / (2109 * 100)) * (v 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
      example2SurMatrix, Matrix.of_apply, h0, h1]
    norm_num; ring
  rw [hquad]
  have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv; ext i; fin_cases i <;> [exact h.1; exact h.2]
  rcases hv_ne with h0ne | h1ne
  · by_cases h1zero : v 1 = 0
    · have hterm : 0 < (2109 / 100 : ℝ) * (v 0 + (2352 / 2109) * v 1) ^ 2 := by
        rw [h1zero, mul_zero, add_zero]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero h0ne)
      nlinarith [sq_nonneg (v 1)]
    · have hterm2 : 0 < (11419 / 100 - 2352 ^ 2 / (2109 * 100) : ℝ) * (v 1) ^ 2 :=
        mul_pos (by norm_num) (sq_pos_of_ne_zero h1zero)
      nlinarith [sq_nonneg (v 0 + (2352 / 2109) * v 1)]
  · have hterm2 : 0 < (11419 / 100 - 2352 ^ 2 / (2109 * 100) : ℝ) * (v 1) ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_ne_zero h1ne)
    nlinarith [sq_nonneg (v 0 + (2352 / 2109) * v 1)]

/-- Domain-guarded potential function
$V(x) = N \log(2\pi) + \frac{N}{2}\log(\det \mathbf{\Sigma}(x)) + N$ of the 2D SUR model in
Example 2 on $\{x \mid \det \mathbf{\Sigma}(x) > 0\}$, returning $0$ outside the
positive-determinant locus to avoid `Real.log` totalization on indefinite matrices. -/
def example2SurPotential (N : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 0 < (example2SurMatrix x).det then
    N * Real.log (2 * Real.pi) + (N / 2) * Real.log (example2SurMatrix x).det + N
  else 0

/-- Definitional unfolding of `example2SurPotential`. -/
theorem example2SurPotential_def (N : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example2SurPotential N x =
      if 0 < (example2SurMatrix x).det then
        N * Real.log (2 * Real.pi) + (N / 2) * Real.log (example2SurMatrix x).det + N
      else 0 := by rfl

/-- Evaluation of `example2SurPotential` on the positive-determinant locus
$\{x \mid \det \mathbf{\Sigma}(x) > 0\}$. -/
theorem example2SurPotential_eq_of_det_pos {N : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : 0 < (example2SurMatrix x).det) :
    example2SurPotential N x =
      N * Real.log (2 * Real.pi) + (N / 2) * Real.log (example2SurMatrix x).det + N := by
  rw [example2SurPotential_def, ite_eq_left hx]

/-- Outside $\{x \mid \det \mathbf{\Sigma}(x) > 0\}$, the guarded potential `example2SurPotential`
returns $0$ without invoking `Real.log` on a nonpositive determinant. -/
theorem example2SurPotential_eq_zero_of_det_nonpos {N : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : (example2SurMatrix x).det ≤ 0) :
    example2SurPotential N x = 0 := by
  rw [example2SurPotential_def, ite_eq_right (not_lt_of_ge hx)]

/-- Exact evaluation of `example2SurPotential` at the origin $x = 0$, where $\mathbf{\Sigma}(0)$
is positive definite with determinant $18550767 / 10000$. -/
theorem example2SurPotential_zero_eq (N : ℝ) :
    example2SurPotential N 0 =
      N * Real.log (2 * Real.pi) + (N / 2) * Real.log (18550767 / 10000) + N := by
  have hdet : (example2SurMatrix 0).det = 18550767 / 10000 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have h1 : (0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
    rw [Matrix.det_fin_two]; simp only [example2SurMatrix, Matrix.of_apply, h0, h1]; norm_num
  rw [example2SurPotential_eq_of_det_pos example2SurMatrix_zero_det_pos, hdet]

/-- First reported mode location $\mu_1 = (0.78, 1.54)^T$ of the 2D SUR model in Example 2. -/
def example2Mode1 : EuclideanSpace ℝ (Fin 2) := toLp 2 ![78 / 100, 154 / 100]

/-- Second reported mode location $\mu_2 = (2.76, 2.50)^T$ of the 2D SUR model in Example 2. -/
def example2Mode2 : EuclideanSpace ℝ (Fin 2) := toLp 2 ![276 / 100, 250 / 100]

/-- Reported initial sampler center $\mu_0 = (1.25, 1.78)^T$ of the 2D SUR model in Example 2. -/
def example2Init : EuclideanSpace ℝ (Fin 2) := toLp 2 ![125 / 100, 178 / 100]

/-- For the literal matrix `example2SurMatrix` printed in `BDEC.tex:788`, the determinant at
$\mu_1 = (0.78, 1.54)^T$ equals $-9671476490109 / 62500000000 < 0$. -/
theorem example2SurMatrix_mode1_det_eq :
    (example2SurMatrix example2Mode1).det = -9671476490109 / 62500000000 := by
  have h0 : example2Mode1 0 = 78 / 100 := rfl
  have h1 : example2Mode1 1 = 154 / 100 := rfl
  rw [Matrix.det_fin_two]; simp only [example2SurMatrix, Matrix.of_apply, h0, h1]; norm_num

/-- The literal printed SUR matrix in `BDEC.tex:788` has strictly negative determinant at
$\mu_1 = (0.78, 1.54)^T$ and is therefore neither positive definite nor positive semidefinite at
`example2Mode1`. -/
theorem example2SurMatrix_mode1_det_neg :
    (example2SurMatrix example2Mode1).det < 0 ∧
      ¬ (example2SurMatrix example2Mode1).PosSemidef ∧
      ¬ (example2SurMatrix example2Mode1).PosDef := by
  have hneg : (example2SurMatrix example2Mode1).det < 0 := by
    rw [example2SurMatrix_mode1_det_eq]; norm_num
  have hnpsd : ¬ (example2SurMatrix example2Mode1).PosSemidef :=
    fun h ↦ absurd h.det_nonneg (not_le_of_gt hneg)
  exact ⟨hneg, hnpsd, fun h ↦ hnpsd h.posSemidef⟩

/-- For the literal matrix `example2SurMatrix` printed in `BDEC.tex:788`, the determinant at
$\mu_2 = (2.76, 2.50)^T$ equals $-3415645989 / 6250000 < 0$. -/
theorem example2SurMatrix_mode2_det_eq :
    (example2SurMatrix example2Mode2).det = -3415645989 / 6250000 := by
  have h0 : example2Mode2 0 = 276 / 100 := rfl
  have h1 : example2Mode2 1 = 250 / 100 := rfl
  rw [Matrix.det_fin_two]; simp only [example2SurMatrix, Matrix.of_apply, h0, h1]; norm_num

/-- The literal printed SUR matrix in `BDEC.tex:788` has strictly negative determinant at
$\mu_2 = (2.76, 2.50)^T$ and is therefore neither positive definite nor positive semidefinite at
`example2Mode2`. -/
theorem example2SurMatrix_mode2_det_neg :
    (example2SurMatrix example2Mode2).det < 0 ∧
      ¬ (example2SurMatrix example2Mode2).PosSemidef ∧
      ¬ (example2SurMatrix example2Mode2).PosDef := by
  have hneg : (example2SurMatrix example2Mode2).det < 0 := by
    rw [example2SurMatrix_mode2_det_eq]; norm_num
  have hnpsd : ¬ (example2SurMatrix example2Mode2).PosSemidef :=
    fun h ↦ absurd h.det_nonneg (not_le_of_gt hneg)
  exact ⟨hneg, hnpsd, fun h ↦ hnpsd h.posSemidef⟩

/-- For the literal matrix `example2SurMatrix` printed in `BDEC.tex:788`, the determinant at
$\mu_0 = (1.25, 1.78)^T$ equals $-138680901967 / 400000000 < 0$. -/
theorem example2SurMatrix_init_det_eq :
    (example2SurMatrix example2Init).det = -138680901967 / 400000000 := by
  have h0 : example2Init 0 = 125 / 100 := rfl
  have h1 : example2Init 1 = 178 / 100 := rfl
  rw [Matrix.det_fin_two]; simp only [example2SurMatrix, Matrix.of_apply, h0, h1]; norm_num

/-- The literal printed SUR matrix in `BDEC.tex:788` has strictly negative determinant at
$\mu_0 = (1.25, 1.78)^T$ and is therefore neither positive definite nor positive semidefinite at
`example2Init`. -/
theorem example2SurMatrix_init_det_neg :
    (example2SurMatrix example2Init).det < 0 ∧
      ¬ (example2SurMatrix example2Init).PosSemidef ∧
      ¬ (example2SurMatrix example2Init).PosDef := by
  have hneg : (example2SurMatrix example2Init).det < 0 := by
    rw [example2SurMatrix_init_det_eq]; norm_num
  have hnpsd : ¬ (example2SurMatrix example2Init).PosSemidef :=
    fun h ↦ absurd h.det_nonneg (not_le_of_gt hneg)
  exact ⟨hneg, hnpsd, fun h ↦ hnpsd h.posSemidef⟩

end Example2

/-! ### 3. Example 3: 20D Four-Component Skew-Normal Product Mixture -/

section Example3

/-- Skewness parameter $\alpha = 10$ of the 20D benchmark distribution in Example 3. -/
def example3SkewParam : ℝ := 10

/-- Component scale parameters $w_1 = w_2 = 1$ and $w_3 = w_4 = 2$ of Example 3. -/
def example3Scale : Fin 4 → ℝ := ![1, 1, 2, 2]

/-- Strict positivity of the scale parameters $w_k$ in Example 3. -/
theorem example3Scale_pos (k : Fin 4) : 0 < example3Scale k := by
  fin_cases k <;> norm_num [example3Scale]

/-- Mode location vectors $\mu_1, \mu_2, \mu_3, \mu_4 \in \mathbb{R}^{20}$ of Example 3:
$\mu_1 = (20, \dots, 20) = -\mu_2$ and
$\mu_3 = (-10, \dots, -10, 10, \dots, 10) = -\mu_4$. -/
def example3Mode : Fin 4 → EuclideanSpace ℝ (Fin 20)
  | 0 => toLp 2 fun _ : Fin 20 ↦ (20 : ℝ)
  | 1 => toLp 2 fun _ : Fin 20 ↦ (-20 : ℝ)
  | 2 => toLp 2 fun j : Fin 20 ↦ if j.val < 10 then (-10 : ℝ) else (10 : ℝ)
  | 3 => toLp 2 fun j : Fin 20 ↦ if j.val < 10 then (10 : ℝ) else (-10 : ℝ)

/-- Antipodal symmetry $\mu_2 = -\mu_1$ of the first two modes in Example 3. -/
theorem example3Mode_one_eq_neg_zero : example3Mode 1 = -example3Mode 0 := by
  ext j; simp [example3Mode]

/-- Antipodal symmetry $\mu_4 = -\mu_3$ of the last two modes in Example 3. -/
theorem example3Mode_three_eq_neg_two : example3Mode 3 = -example3Mode 2 := by
  ext j; simp only [example3Mode, PiLp.neg_apply, ofLp_toLp]; split_ifs <;> ring

/-- Unnormalized 20D 4-component skew-normal product mixture density
$\pi(x) = \sum_{k=1}^4 \prod_{j=1}^{20} (2 / w_k) \phi((x_j - (\mu_k)_j) / w_k)
\Phi(\alpha (x_j - (\mu_k)_j) / w_k)$ of Example 3 on `EuclideanSpace ℝ (Fin 20)`, expressed
directly using canonical `TauCeti.Probability.skewNormalPDFReal`. -/
def example3TargetDensity (x : EuclideanSpace ℝ (Fin 20)) : ℝ :=
  ∑ k : Fin 4, ∏ j : Fin 20,
    TauCeti.Probability.skewNormalPDFReal (example3Mode k j) (example3Scale k)
      example3SkewParam (x j)

/-- Definitional unfolding of `example3TargetDensity`. -/
theorem example3TargetDensity_def (x : EuclideanSpace ℝ (Fin 20)) :
    example3TargetDensity x =
      ∑ k : Fin 4, ∏ j : Fin 20,
        TauCeti.Probability.skewNormalPDFReal (example3Mode k j) (example3Scale k)
          example3SkewParam (x j) := by rfl

/-- Coordinatewise formula expanding `TauCeti.Probability.skewNormalPDFReal` in Example 3 into
$(2 / w_k) \phi((x_j - (\mu_k)_j)/w_k) \Phi(\alpha (x_j - (\mu_k)_j)/w_k)$. -/
theorem example3_coord_eq (k : Fin 4) (j : Fin 20) (u : ℝ) :
    TauCeti.Probability.skewNormalPDFReal (example3Mode k j) (example3Scale k)
        example3SkewParam u =
      (2 / example3Scale k) *
        ProbabilityTheory.gaussianPDFReal 0 1 ((u - example3Mode k j) / example3Scale k) *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (example3SkewParam * ((u - example3Mode k j) / example3Scale k)) :=
  TauCeti.Probability.skewNormalPDFReal_of_pos (example3Scale_pos k) _ _ _

/-- The 20D skew-normal mixture density of Example 3 is strictly positive everywhere on
$\mathbb{R}^{20}$. -/
theorem example3TargetDensity_pos (x : EuclideanSpace ℝ (Fin 20)) :
    0 < example3TargetDensity x := by
  rw [example3TargetDensity_def]
  refine Finset.sum_pos (fun k _ ↦ Finset.prod_pos fun j _ ↦
    TauCeti.Probability.skewNormalPDFReal_pos (example3Scale_pos k) (example3Mode k j)
      example3SkewParam (x j)) Finset.univ_nonempty

/-- Each 20D skew-normal product component in Example 3 is integrable with unit integral. -/
theorem example3Component_integrable_and_integral_eq_one (k : Fin 4) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 20) ↦ ∏ j : Fin 20,
        TauCeti.Probability.skewNormalPDFReal (example3Mode k j) (example3Scale k)
          example3SkewParam (x j)) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin 20), (∏ j : Fin 20,
        TauCeti.Probability.skewNormalPDFReal (example3Mode k j) (example3Scale k)
          example3SkewParam (x j)) ∂volume = 1 := by
  let g : Fin 20 → ℝ → ℝ := fun j u ↦
    TauCeti.Probability.skewNormalPDFReal (example3Mode k j) (example3Scale k) example3SkewParam u
  have hg_int (j : Fin 20) : Integrable (g j) volume :=
    TauCeti.Probability.integrable_skewNormalPDFReal _ _ _
  have hpi_int : Integrable (fun y : Fin 20 → ℝ ↦ ∏ j : Fin 20, g j (y j)) volume :=
    Integrable.fintype_prod hg_int
  let e : EuclideanSpace ℝ (Fin 20) ≃ᵐ (Fin 20 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 20 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 20)
  have hint_comp : Integrable (fun x : EuclideanSpace ℝ (Fin 20) ↦ ∏ j : Fin 20, g j (x j))
      volume :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hpi_int
  have hint_eq : ∫ x : EuclideanSpace ℝ (Fin 20), (∏ j : Fin 20, g j (x j)) ∂volume =
      ∫ y : Fin 20 → ℝ, (∏ j : Fin 20, g j (y j)) ∂volume := by
    simpa [Function.comp_def, e] using
      hmp.integral_comp' (fun y : Fin 20 → ℝ ↦ ∏ j : Fin 20, g j (y j))
  rw [hint_eq, integral_fintype_prod_volume_eq_prod g]
  have hprod : ∏ j : Fin 20, ∫ u : ℝ, g j u ∂volume = 1 := by
    refine Finset.prod_eq_one fun j _ ↦ ?_
    exact TauCeti.Probability.integral_skewNormalPDFReal (example3Scale_pos k) _ _
  exact ⟨hint_comp, hprod⟩

/-- Integrability and exact normalizing constant $4$ for the unnormalized 20D skew-normal
mixture density `example3TargetDensity`. -/
theorem integral_example3TargetDensity_eq_four :
    Integrable example3TargetDensity volume ∧ ∫ x, example3TargetDensity x ∂volume = 4 := by
  have hcomp := example3Component_integrable_and_integral_eq_one
  refine ⟨integrable_finsetSum Finset.univ fun k _ ↦ (hcomp k).1, ?_⟩
  simp_rw [example3TargetDensity_def]
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hcomp k).1]
  simp_rw [fun k ↦ (hcomp k).2]
  norm_num

end Example3

end Papers.arxiv_2305_05529
