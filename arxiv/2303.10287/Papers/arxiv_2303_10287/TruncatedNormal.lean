module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Levine, Donald Richards, Jianxi Su,
   "Non-Steepness and Maximum Likelihood Estimation Properties of the Truncated Multivariate
   Normal Distributions", arXiv:2303.10287 (v3), https://arxiv.org/abs/2303.10287. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2303_10287.Basic

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Truncated Multivariate Normal Distribution: Density, Moments, and Normalizing Constant

Core definitions and elementary Gaussian domination lemmas for the one-sided truncated
multivariate normal distribution $N_d(\boldsymbol{\mu}, \boldsymbol{\Sigma}; \mathbf{0})$ on
$\mathbb{R}_+^d$ (`arXiv:2303.10287v3`, Sections 2 and 4).

## Main declarations

- `Papers.arxiv_2303_10287.outerProd`: rank-one outer product $\mathbf{u}\mathbf{v}'$.
- `Papers.arxiv_2303_10287.truncNormNormConst`,
  `Papers.arxiv_2303_10287.truncNormNormConstPsi`:
  normalizing constant $C(\boldsymbol{\mu}, \boldsymbol{\Sigma})$
  and its precision-matrix parameterization.
- `Papers.arxiv_2303_10287.truncNormPDF`,
  `Papers.arxiv_2303_10287.nefDensity_eq_truncNormPDF`:
  truncated normal density $f(\mathbf{x}; \boldsymbol{\mu}, \boldsymbol{\Sigma})$ and its
  natural exponential-family parameterization
  $\boldsymbol{\theta} = \boldsymbol{\Sigma}^{-1}\boldsymbol{\mu}$,
  $\boldsymbol{\Theta} = \frac{1}{2}\boldsymbol{\Sigma}^{-1}$.
- `Papers.arxiv_2303_10287.truncNormMean`, `Papers.arxiv_2303_10287.truncNormCov`,
  `Papers.arxiv_2303_10287.truncNormMGF`, `Papers.arxiv_2303_10287.truncNormCGF`:
  mean $\boldsymbol{\nu}$, covariance $\boldsymbol{\Lambda}$, MGF, and CGF $K(\mathbf{t})$.
- `Papers.arxiv_2303_10287.gradNormConst`, `Papers.arxiv_2303_10287.hessNormConst`:
  gradient $(\nabla C)(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ and Hessian
  $(\nabla\nabla' C)(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ with respect to $\boldsymbol{\mu}$.

## Source correspondence

- `truncated_multivariate_normal_TEST_v6.tex` (`arXiv:2303.10287v3`):
  - Section 2 (`truncated_multivariate_normal_TEST_v6.tex:330,372-375`):
    `nefDensity_eq_truncNormPDF`.
  - `\label{eq_trunc_normal_pdf}`, `\label{eq_normaliz_const}`: `truncNormPDF`,
    `truncNormNormConst`.
  - Section 4 (`truncated_multivariate_normal_TEST_v6.tex:510-528`): `truncNormMean`,
    `truncNormCov`, `gradNormConst`, `hessNormConst`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Papers.arxiv_2303_10287

/-! ### Elementary Gaussian Domination and Positive-Orthant Integrability -/

private lemma inner_toEuclideanLin_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = ∑ i, ∑ j, A i j * u i * v j := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_toEuclideanLin_symm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪v, A.toEuclideanLin u⟫ := by
  rw [inner_toEuclideanLin_sum, inner_toEuclideanLin_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [← hA.apply i j]; ring

private lemma abs_coord_le_norm {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |w i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i

private lemma abs_inner_toEuclideanLin_le_of_entry_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) (hentry : ∀ i j, |A i j| ≤ ε) (u : EuclideanSpace ℝ (Fin d)) :
    |⟪u, A.toEuclideanLin u⟫| ≤ ε * (d : ℝ) ^ 2 * ‖u‖ ^ 2 := by
  rw [inner_toEuclideanLin_sum]
  have h1 :
      |∑ i, ∑ j, A i j * u i * u j| ≤ ε * ((∑ i : Fin d, |u i|) * (∑ j : Fin d, |u j|)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_mul, mul_assoc]
        exact (mul_le_mul_of_nonneg_right (hentry i j)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)))
  have hsum : ∑ i : Fin d, |u i| ≤ (d : ℝ) * ‖u‖ :=
    (Finset.sum_le_sum fun i _ ↦ abs_coord_le_norm u i).trans_eq (by simp)
  have hsq := mul_self_le_mul_self (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hsum
  exact h1.trans ((mul_le_mul_of_nonneg_left hsq hε).trans_eq (by ring))

private lemma norm_pow_mul_exp_neg_sq_le {k : ℕ} {a : ℝ} (ha : 0 < a) (r : ℝ) :
    |r| ^ k * Real.exp (-a * r ^ 2) ≤
      (1 + (k.factorial : ℝ) / (a / 2) ^ k) * Real.exp (-(a / 2) * r ^ 2) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hpow : |r| ^ k ≤ 1 + (r ^ 2) ^ k := by
    by_cases h1 : |r| ≤ 1
    · exact le_add_of_le_of_nonneg (pow_le_one₀ (abs_nonneg r) h1) (pow_nonneg (sq_nonneg r) k)
    · push Not at h1
      exact ((pow_le_pow_right₀ h1.le (by omega : k ≤ 2 * k)).trans_eq
        (by rw [pow_mul, sq_abs])).trans (le_add_of_nonneg_left zero_le_one)
  have hexp : (r ^ 2) ^ k ≤ ((k.factorial : ℝ) / (a / 2) ^ k) * Real.exp ((a / 2) * r ^ 2) := by
    have hy : 0 ≤ (a / 2) * r ^ 2 := mul_nonneg ha2.le (sq_nonneg r)
    have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
      ((Finset.single_le_sum (f := fun i ↦ ((a / 2) * r ^ 2) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ div_nonneg (pow_nonneg hy i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
        (Real.sum_le_exp_of_nonneg hy (k + 1)))
    rw [mul_pow] at h1; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha2 k)]
    linarith [mul_comm (Real.exp ((a / 2) * r ^ 2)) (k.factorial : ℝ)]
  have h1le : (1 : ℝ) ≤ Real.exp ((a / 2) * r ^ 2) :=
    Real.one_le_exp (mul_nonneg ha2.le (sq_nonneg r))
  have hcomb : |r| ^ k ≤ (1 + (k.factorial : ℝ) / (a / 2) ^ k) * Real.exp ((a / 2) * r ^ 2) := by
    nlinarith
  exact (mul_le_mul_of_nonneg_right hcomb (Real.exp_nonneg _)).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)

private lemma integrable_exp_neg_mul_norm_sq {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-a * ‖w‖ ^ 2)) volume := by
  let covMat : Matrix (Fin d) (Fin d) ℝ := (2 * a)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hcov : covMat.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr (by positivity))
  have hcov_inv : covMat⁻¹ = (2 * a) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.inv_eq_right_inv (by
      dsimp only [covMat]
      rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ (by positivity), one_smul])
  have huniv : (volume.withDensity (multivariateGaussianPDF 0 covMat)) univ = 1 := by
    rw [← multivariateGaussian_eq_withDensity hcov 0]; exact measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  have hgauss : Integrable (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin d)) covMat)
      volume :=
    ⟨(measurable_multivariateGaussianPDFReal 0 covMat).aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_congr fun x ↦
        Real.eNorm_eq_ofReal (multivariateGaussianPDFReal_nonneg 0 covMat x)]
      simp_rw [← multivariateGaussianPDF_def]
      rw [huniv]; exact ENNReal.one_lt_top⟩
  refine (hgauss.const_mul (((2 * Real.pi) ^ (-(d : ℝ) / 2) * covMat.det ^ (-(1 : ℝ) / 2))⁻¹)).congr
    (ae_of_all _ fun w ↦ ?_)
  rw [multivariateGaussianPDFReal_def]; simp only [Fintype.card_fin, sub_zero, hcov_inv]
  have hquad : ⟪w, ((2 * a) • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin w⟫ =
      (2 * a) * ‖w‖ ^ 2 := by
    rw [inner_toEuclideanLin_sum, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
      Finset.mul_sum, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad, ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero
    (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.rpow_pos_of_pos hcov.det_pos _).ne'),
    one_mul]; congr 1; ring

/-- Power-norm Gaussian tails $w \mapsto \|w\|^k \exp(-a \|w\|^2)$ are integrable on
$\mathbb{R}^d$ for $a > 0$. -/
theorem integrable_norm_pow_mul_exp_neg_mul_norm_sq {d k : ℕ} {a : ℝ} (ha : 0 < a) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ k * Real.exp (-a * ‖w‖ ^ 2)) volume := by
  refine Integrable.mono' ((integrable_exp_neg_mul_norm_sq (half_pos ha)).const_mul
      (1 + (k.factorial : ℝ) / (a / 2) ^ k))
    ((continuous_norm.pow k).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg w) k) (Real.exp_nonneg _))]
  simpa [abs_of_nonneg (norm_nonneg w)] using norm_pow_mul_exp_neg_sq_le (k := k) ha ‖w‖

private lemma exists_pos_quadForm_lower_bound {d : ℕ} {Psi : Matrix (Fin d) (Fin d) ℝ}
    (hPsi : Psi.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : EuclideanSpace ℝ (Fin d), c * ‖w‖ ^ 2 ≤ ⟪w, Psi.toEuclideanLin w⟫ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, zero_lt_one, fun w ↦ by simp [Subsingleton.elim w 0]⟩
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact ⟨hPsi.isHermitian.minEigenvalue, hPsi.minEigenvalue_pos, fun w ↦ by
      simpa using hPsi.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner w⟩

/-- Local uniform Gaussian dominator for $(\boldsymbol{\mu}, \boldsymbol{\Psi})$ near
$(\boldsymbol{\mu}_0, \boldsymbol{\Psi}_0)$ with $\boldsymbol{\Psi}_0 > 0$. -/
theorem exists_local_gauss_dominator {d : ℕ} (μ₀ : EuclideanSpace ℝ (Fin d))
    {Psi₀ : Matrix (Fin d) (Fin d) ℝ} (hPsi₀ : Psi₀.PosDef) :
    ∃ (δ c₀ M₀ : ℝ), 0 < δ ∧ 0 < c₀ ∧ 0 < M₀ ∧
      ∀ (μ : EuclideanSpace ℝ (Fin d)) (Psi : Matrix (Fin d) (Fin d) ℝ),
        ‖μ - μ₀‖ < δ → (∀ i j, |Psi i j - Psi₀ i j| < δ) →
        ∀ w : EuclideanSpace ℝ (Fin d),
          Real.exp (-(1 / 2 : ℝ) * ⟪w - μ, Psi.toEuclideanLin (w - μ)⟫) ≤
            M₀ * Real.exp (-c₀ * ‖w‖ ^ 2) := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_pos_quadForm_lower_bound hPsi₀
  let ε : ℝ := c / (2 * ((d : ℝ) ^ 2 + 1))
  have hε_pos : 0 < ε := by positivity
  refine ⟨min 1 ε, c / 8, Real.exp ((c / 2) * (‖μ₀‖ + 1) ^ 2),
    lt_min zero_lt_one hε_pos, by positivity, Real.exp_pos _, fun μ Psi hμ hPsi w ↦ ?_⟩
  have hδ1 : ‖μ - μ₀‖ < 1 := lt_of_lt_of_le hμ (min_le_left _ _)
  have hεd : ε * (d : ℝ) ^ 2 ≤ c / 2 := by
    dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hquad_diff : |⟪w - μ, (Psi - Psi₀).toEuclideanLin (w - μ)⟫| ≤ (c / 2) * ‖w - μ‖ ^ 2 :=
    (abs_inner_toEuclideanLin_le_of_entry_le hε_pos.le
      (fun i j ↦ (lt_of_lt_of_le (hPsi i j) (min_le_right _ _)).le) (w - μ)).trans
      (mul_le_mul_of_nonneg_right hεd (sq_nonneg _))
  have hsplit : ⟪w - μ, Psi.toEuclideanLin (w - μ)⟫ =
      ⟪w - μ, Psi₀.toEuclideanLin (w - μ)⟫ + ⟪w - μ, (Psi - Psi₀).toEuclideanLin (w - μ)⟫ := by
    rw [← inner_add_right, ← LinearMap.add_apply, ← map_add, add_sub_cancel]
  have hquad_low : (c / 2) * ‖w - μ‖ ^ 2 ≤ ⟪w - μ, Psi.toEuclideanLin (w - μ)⟫ := by
    linarith [hc_bound (w - μ), neg_abs_le ⟪w - μ, (Psi - Psi₀).toEuclideanLin (w - μ)⟫]
  have hμ_norm : ‖μ‖ ≤ ‖μ₀‖ + 1 := by
    simpa [sub_add_cancel] using (norm_add_le (μ - μ₀) μ₀).trans (by linarith)
  have htri : ‖w‖ ≤ ‖w - μ‖ + (‖μ₀‖ + 1) := by
    simpa [sub_add_cancel] using (norm_add_le (w - μ) μ).trans (by linarith)
  have hw_sq : ‖w‖ ^ 2 ≤ 2 * ‖w - μ‖ ^ 2 + 2 * (‖μ₀‖ + 1) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg w) htri 2
    nlinarith [sq_nonneg (‖w - μ‖ - (‖μ₀‖ + 1))]
  exact (Real.exp_le_exp.mpr (by nlinarith)).trans_eq (Real.exp_add _ _)

private lemma continuous_gaussKernel {d : ℕ} (PsiMat : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪w - μ, PsiMat.toEuclideanLin (w - μ)⟫)) :=
  Real.continuous_exp.comp (continuous_const.mul ((continuous_id.sub continuous_const).inner
    ((LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.sub continuous_const))))

/-- Quadratic-norm Gaussian tail functions are integrable on $\mathbb{R}_+^d$. -/
theorem integrable_poly_mul_exp_neg_mul_norm_sq {d : ℕ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (a₂ a₁ a₀ : ℝ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (a₂ * ‖w‖ ^ 2 + a₁ * ‖w‖ + a₀) * Real.exp (-c₀ * ‖w‖ ^ 2)) (orthantLebesgue d) := by
  rw [orthantLebesgue_def]
  refine (((integrable_norm_pow_mul_exp_neg_mul_norm_sq (d := d) (k := 2) hc₀).const_mul a₂).add
    ((integrable_norm_pow_mul_exp_neg_mul_norm_sq (d := d) (k := 1) hc₀).const_mul a₁) |>.add
    ((integrable_norm_pow_mul_exp_neg_mul_norm_sq (d := d) (k := 0) hc₀).const_mul
      a₀)).integrableOn.congr (ae_of_all _ fun w ↦ by
        simp only [Pi.add_apply, pow_zero, pow_one, one_mul]; ring)

/-- Continuous functions with at most quadratic growth are integrable against positive-definite
Gaussian kernels on $\mathbb{R}_+^d$. -/
theorem integrable_poly_mul_gaussKernel {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {Psi : Matrix (Fin d) (Fin d) ℝ} (hPsi : Psi.PosDef)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous f)
    {a₂ a₁ a₀ : ℝ} (hf_bound : ∀ w, |f w| ≤ a₂ * ‖w‖ ^ 2 + a₁ * ‖w‖ + a₀) :
    Integrable (fun w ↦ f w *
      Real.exp (-(1 / 2 : ℝ) * ⟪w - μ, Psi.toEuclideanLin (w - μ)⟫)) (orthantLebesgue d) := by
  obtain ⟨δ, c₀, M₀, hδ, hc₀, _, hdom⟩ := exists_local_gauss_dominator μ hPsi
  refine (integrable_poly_mul_exp_neg_mul_norm_sq hc₀ (M₀ * a₂) (M₀ * a₁) (M₀ * a₀)).mono'
    (hf_cont.mul (continuous_gaussKernel Psi μ)).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul (hf_bound w)
    (hdom μ Psi (by simpa using hδ) (fun _ _ ↦ by simpa using hδ) w) (Real.exp_nonneg _)
    ((abs_nonneg (f w)).trans (hf_bound w))).trans_eq (by ring)

/-- Dominated differentiation under the positive-orthant integral sign for Gaussian-tailed
families. -/
theorem integrable_and_hasFDerivAt_orthant_integral_poly_exp {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)}
    {μ₀ : EuclideanSpace ℝ (Fin d)} {δ c₀ a₂ a₁ a₀ : ℝ}
    (hδ : 0 < δ) (hc₀ : 0 < c₀)
    (hF_cont : ∀ m, Continuous (F m)) (hF'_cont : Continuous (F' μ₀))
    (hF0_int : Integrable (F μ₀) (orthantLebesgue d))
    (hderiv : ∀ w, ∀ m ∈ Metric.ball μ₀ δ, HasFDerivAt (fun x ↦ F x w) (F' m w) m)
    (hbound : ∀ m ∈ Metric.ball μ₀ δ, ∀ w,
      ‖F' m w‖ ≤ (a₂ * ‖w‖ ^ 2 + a₁ * ‖w‖ + a₀) * Real.exp (-c₀ * ‖w‖ ^ 2)) :
    Integrable (F' μ₀) (orthantLebesgue d) ∧
      HasFDerivAt (fun m ↦ ∫ w, F m w ∂(orthantLebesgue d))
        (∫ w, F' μ₀ w ∂(orthantLebesgue d)) μ₀ :=
  ⟨(integrable_poly_mul_exp_neg_mul_norm_sq hc₀ a₂ a₁ a₀).mono' hF'_cont.aestronglyMeasurable
      (ae_of_all _ fun w ↦ hbound μ₀ (Metric.mem_ball_self hδ) w),
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds μ₀ hδ)
      (Eventually.of_forall fun m ↦ (hF_cont m).aestronglyMeasurable) hF0_int
      hF'_cont.aestronglyMeasurable (ae_of_all _ fun w m hm ↦ hbound m hm w)
      (integrable_poly_mul_exp_neg_mul_norm_sq hc₀ a₂ a₁ a₀) (ae_of_all _ hderiv)⟩

/-! ### Outer Product, Truncated Normal Density, Moments, and Normalizing Constant -/

/-- The rank-one outer product $\mathbf{u}\mathbf{v}' \in \mathbb{R}^{d \times d}$. -/
def outerProd {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ u i * v j

theorem outerProd_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    outerProd u v = Matrix.of fun i j ↦ u i * v j := by rw [outerProd]

@[simp]
theorem outerProd_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    outerProd u v i j = u i * v j := by rw [outerProd, Matrix.of_apply]

theorem outerProd_isSymm {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (outerProd u u).IsSymm := by ext; simp [mul_comm]

theorem inner_outerProd_toEuclideanLin {d : ℕ} (u v x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (outerProd u v).toEuclideanLin y⟫ = ⟪x, u⟫ * ⟪v, y⟫ := by
  rw [inner_toEuclideanLin_sum, PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [outerProd_apply, RCLike.inner_apply, conj_trivial]; ring

/-- Normalizing constant $C(\boldsymbol{\mu}, \boldsymbol{\Sigma})$. -/
noncomputable def truncNormNormConst (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) : ℝ :=
  ∫ w, Real.exp (-(1 / 2 : ℝ) *
    ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫) ∂(orthantLebesgue d)

theorem truncNormNormConst_def (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    truncNormNormConst d μ S = ∫ w, Real.exp (-(1 / 2 : ℝ) *
      ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫) ∂(orthantLebesgue d) := by
  rw [truncNormNormConst]

/-- Normalizing constant parametrized by precision matrix $\boldsymbol{\Psi}$. -/
noncomputable def truncNormNormConstPsi (d : ℕ) (μ : EuclideanSpace ℝ (Fin d))
    (Psi : SymMat d) : ℝ :=
  ∫ w, Real.exp (-(1 / 2 : ℝ) *
    ⟪w - μ, (Psi : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (w - μ)⟫) ∂(orthantLebesgue d)

theorem truncNormNormConstPsi_def (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (Psi : SymMat d) :
    truncNormNormConstPsi d μ Psi = ∫ w, Real.exp (-(1 / 2 : ℝ) *
      ⟪w - μ, (Psi : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (w - μ)⟫) ∂(orthantLebesgue d) := by
  rw [truncNormNormConstPsi]

theorem truncNormNormConst_eq_truncNormNormConstPsi {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (S Psi : SymMat d)
    (hPsi : (Psi : Matrix (Fin d) (Fin d) ℝ) = (S : Matrix (Fin d) (Fin d) ℝ)⁻¹) :
    truncNormNormConst d μ S = truncNormNormConstPsi d μ Psi := by
  rw [truncNormNormConst_def, truncNormNormConstPsi_def, hPsi]

theorem truncNormNormConstPsi_pos {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {Psi : SymMat d}
    (hPsi : (Psi : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    0 < truncNormNormConstPsi d μ Psi := by
  rw [truncNormNormConstPsi_def]
  have hint := (integrable_poly_mul_gaussKernel μ hPsi (f := fun _ ↦ 1) continuous_const
    (a₂ := 0) (a₁ := 0) (a₀ := 1) fun _ ↦ by norm_num).congr (ae_of_all _ fun _ ↦ one_mul _)
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ Real.exp_nonneg _) (Ne.symm fun h0 ↦ ?_)
  obtain ⟨w, hw⟩ :=
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.exp_nonneg _) hint).mp h0).exists
  exact (Real.exp_pos _).ne' hw

theorem truncNormNormConst_pos {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) : 0 < truncNormNormConst d μ S := by
  let Psi : SymMat d := mkSymMat (S : Matrix (Fin d) (Fin d) ℝ)⁻¹ hS.inv.1
  rw [truncNormNormConst_eq_truncNormNormConstPsi μ S Psi (coe_mkSymMat _ _)]
  exact truncNormNormConstPsi_pos μ ((coe_mkSymMat _ _).symm ▸ hS.inv)

/-- Probability density $f(\mathbf{x}; \boldsymbol{\mu}, \boldsymbol{\Sigma})$. -/
noncomputable def truncNormPDF (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (posOrthant d).indicator (fun w ↦ (truncNormNormConst d μ S)⁻¹ *
    Real.exp (-(1 / 2 : ℝ) *
      ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫)) x

theorem truncNormPDF_def (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    truncNormPDF d μ S = (posOrthant d).indicator (fun w ↦ (truncNormNormConst d μ S)⁻¹ *
      Real.exp (-(1 / 2 : ℝ) *
        ⟪w - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (w - μ)⟫)) := by
  funext; rw [truncNormPDF]

@[simp]
theorem truncNormPDF_of_mem {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ posOrthant d) :
    truncNormPDF d μ S x = (truncNormNormConst d μ S)⁻¹ *
      Real.exp (-(1 / 2 : ℝ) *
        ⟪x - μ, (S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (x - μ)⟫) := by
  rw [truncNormPDF_def]; exact indicator_of_mem hx _

@[simp]
theorem truncNormPDF_of_notMem {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ posOrthant d) :
    truncNormPDF d μ S x = 0 := by rw [truncNormPDF_def]; exact indicator_of_notMem hx _

theorem truncNormPDF_nonneg {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ truncNormPDF d μ S x := by
  by_cases hx : x ∈ posOrthant d
  · rw [truncNormPDF_of_mem μ S hx]
    exact mul_nonneg (inv_nonneg.mpr (truncNormNormConst_pos μ hS).le) (Real.exp_nonneg _)
  · rw [truncNormPDF_of_notMem μ S hx]

theorem integral_truncNormPDF {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) : ∫ x, truncNormPDF d μ S x = 1 := by
  rw [truncNormPDF_def, integral_indicator (measurableSet_posOrthant d),
    ← orthantLebesgue_def, integral_const_mul, ← truncNormNormConst_def]
  exact inv_mul_cancel₀ (truncNormNormConst_pos μ hS).ne'

/-- Exponential-family canonical parameterization
(`truncated_multivariate_normal_TEST_v6.tex:330,372-375`): for
$\boldsymbol{\theta} = \boldsymbol{\Sigma}^{-1}\boldsymbol{\mu}$ and
$\boldsymbol{\Theta} = \frac{1}{2}\boldsymbol{\Sigma}^{-1}$, the natural exponential-family
density $p(\mathbf{x}; \boldsymbol{\theta}, \boldsymbol{\Theta})$ equals
$f(\mathbf{x}; \boldsymbol{\mu}, \boldsymbol{\Sigma})$. -/
theorem nefDensity_eq_truncNormPDF {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) {S : SymMat d}
    (hS : (S : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    nefDensity d ((S : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin μ)
        ((1 / 2 : ℝ) • mkSymMat (S : Matrix (Fin d) (Fin d) ℝ)⁻¹ hS.inv.1) =
      truncNormPDF d μ S := by
  let SMat := (S : Matrix (Fin d) (Fin d) ℝ)
  let PsiMat := SMat⁻¹
  have hPsi : PsiMat.PosDef := hS.inv
  let θ := PsiMat.toEuclideanLin μ
  let M : SymMat d := (1 / 2 : ℝ) • mkSymMat PsiMat hPsi.1
  have hPsi_inv : PsiMat⁻¹ = SMat :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit)
  have hPsi_inv_θ : PsiMat⁻¹.toEuclideanLin θ = μ := by
    ext i
    simp only [θ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec, hPsi_inv]
    dsimp only [PsiMat]
    rw [Matrix.mul_nonsing_inv SMat ((Matrix.isUnit_iff_isUnit_det SMat).mp hS.isUnit),
      Matrix.one_mulVec]
  have hquad : ∀ w : EuclideanSpace ℝ (Fin d),
      natLinearForm d θ M w =
        (1 / 2 : ℝ) * ⟪μ, PsiMat.toEuclideanLin μ⟫ -
          (1 / 2 : ℝ) * ⟪w - μ, PsiMat.toEuclideanLin (w - μ)⟫ := fun w ↦ by
    have hsq := complete_square_posDef hPsi θ w
    rw [hPsi_inv_θ] at hsq
    have hM_eq : (M : Matrix (Fin d) (Fin d) ℝ) = (1 / 2 : ℝ) • PsiMat :=
      congrArg ((1 / 2 : ℝ) • ·) (coe_mkSymMat PsiMat hPsi.1)
    rw [natLinearForm_def, hM_eq]
    have hsmul : ⟪w, ((1 / 2 : ℝ) • PsiMat).toEuclideanLin w⟫ =
        (1 / 2 : ℝ) * ⟪w, PsiMat.toEuclideanLin w⟫ := by
      rw [inner_toEuclideanLin_sum, inner_toEuclideanLin_sum]
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsmul]
    exact hsq
  let c : ℝ := Real.exp ((1 / 2 : ℝ) * ⟪μ, PsiMat.toEuclideanLin μ⟫)
  have hc_pos : 0 < c := Real.exp_pos _
  have hL : laplaceTransform d θ M = c * truncNormNormConst d μ S := by
    rw [laplaceTransform_def, truncNormNormConst_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    rw [hquad w, sub_eq_add_neg, Real.exp_add, ← neg_mul]
  have hC_pos : 0 < truncNormNormConst d μ S := truncNormNormConst_pos μ hS
  ext x
  by_cases hx : x ∈ posOrthant d
  · rw [nefDensity_of_mem _ _ hx, truncNormPDF_of_mem _ _ hx, Real.exp_sub, cgf_def, hL,
      Real.exp_log (mul_pos hc_pos hC_pos), hquad x, sub_eq_add_neg, Real.exp_add, ← neg_mul]
    change (c * Real.exp (-(1 / 2 : ℝ) * ⟪x - μ, PsiMat.toEuclideanLin (x - μ)⟫)) /
        (c * truncNormNormConst d μ S) =
      (truncNormNormConst d μ S)⁻¹ *
        Real.exp (-(1 / 2 : ℝ) * ⟪x - μ, PsiMat.toEuclideanLin (x - μ)⟫)
    rw [mul_div_mul_left _ _ hc_pos.ne', div_eq_inv_mul]
  · rw [nefDensity_of_notMem _ _ hx, truncNormPDF_of_notMem _ _ hx]

/-- Mean vector $\boldsymbol{\nu} = \mathbb{E}(\mathbf{X})$. -/
noncomputable def truncNormMean (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ∫ x, x i * truncNormPDF d μ S x

theorem truncNormMean_def (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    truncNormMean d μ S = WithLp.toLp 2 fun i ↦ ∫ x, x i * truncNormPDF d μ S x := by
  rw [truncNormMean]

@[simp]
theorem truncNormMean_apply (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) (i : Fin d) :
    truncNormMean d μ S i = ∫ x, x i * truncNormPDF d μ S x := by rw [truncNormMean]

/-- Covariance matrix $\boldsymbol{\Lambda} = \mathrm{Cov}(\mathbf{X})$. -/
noncomputable def truncNormCov (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ x, (x i - truncNormMean d μ S i) * (x j - truncNormMean d μ S j) * truncNormPDF d μ S x

theorem truncNormCov_def (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    truncNormCov d μ S = Matrix.of fun i j ↦ ∫ x,
      (x i - truncNormMean d μ S i) * (x j - truncNormMean d μ S j) * truncNormPDF d μ S x := by
  rw [truncNormCov]

@[simp]
theorem truncNormCov_apply (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) (i j : Fin d) :
    truncNormCov d μ S i j = ∫ x,
      (x i - truncNormMean d μ S i) * (x j - truncNormMean d μ S j) * truncNormPDF d μ S x := by
  rw [truncNormCov, Matrix.of_apply]

theorem truncNormCov_isSymm (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    (truncNormCov d μ S).IsSymm := by
  ext; simp only [Matrix.transpose_apply, truncNormCov_apply]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Moment-generating function $\mathbb{E}(e^{\mathbf{t}'\mathbf{X}})$. -/
noncomputable def truncNormMGF (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d)
    (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, Real.exp ⟪t, x⟫ * truncNormPDF d μ S x

theorem truncNormMGF_def (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d)
    (t : EuclideanSpace ℝ (Fin d)) :
    truncNormMGF d μ S t = ∫ x, Real.exp ⟪t, x⟫ * truncNormPDF d μ S x := by rw [truncNormMGF]

/-- Cumulant-generating function $K(\mathbf{t}) = \log \mathbb{E}(e^{\mathbf{t}'\mathbf{X}})$. -/
noncomputable def truncNormCGF (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d)
    (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (truncNormMGF d μ S t)

theorem truncNormCGF_def (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d)
    (t : EuclideanSpace ℝ (Fin d)) :
    truncNormCGF d μ S t = Real.log (truncNormMGF d μ S t) := by rw [truncNormCGF]

/-- Gradient $(\nabla C)(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ with respect to
$\boldsymbol{\mu}$. -/
noncomputable def gradNormConst (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    fderiv ℝ (fun m ↦ truncNormNormConst d m S) μ (EuclideanSpace.single i 1)

theorem gradNormConst_def (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    gradNormConst d μ S = WithLp.toLp 2 fun i ↦
      fderiv ℝ (fun m ↦ truncNormNormConst d m S) μ (EuclideanSpace.single i 1) := by
  rw [gradNormConst]

/-- Hessian $(\nabla\nabla' C)(\boldsymbol{\mu}, \boldsymbol{\Sigma})$ with respect to
$\boldsymbol{\mu}$. -/
noncomputable def hessNormConst (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun m ↦ gradNormConst d m S) μ (EuclideanSpace.single i 1) j

theorem hessNormConst_def (d : ℕ) (μ : EuclideanSpace ℝ (Fin d)) (S : SymMat d) :
    hessNormConst d μ S = Matrix.of fun i j ↦
      fderiv ℝ (fun m ↦ gradNormConst d m S) μ (EuclideanSpace.single i 1) j := by
  rw [hessNormConst]

end Papers.arxiv_2303_10287
