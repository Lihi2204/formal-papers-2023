module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian-Qian Zhou, Han Zhao, Ze-Chun Hu,
   Renming Song, "Some new results on Gaussian product inequalities", arXiv:2308.13740,
   https://arxiv.org/abs/2308.13740, DOI: https://doi.org/10.1016/j.jmaa.2023.127907. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2308_13740.BlockMatrix
public import TauCeti.Probability.Moments.Covariance
import PaperLib.Probability.Moments.GaussianProductBivariate
import PaperLib.Probability.Moments.GaussianProductFrenkel
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2308_13740.GaussianTilt
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Shared Gaussian Regularization and Tonelli Infrastructure (`arXiv:2308.13740`)

This module factors out the shared Gaussian measure transformations, null-set and variance
identities, polynomial-growth domination bounds, diagonal covariance regularizations, and Tonelli
negative-exponent comparison principles reused across the main theorems and low-dimensional
propositions of Qian-Qian Zhou, Han Zhao, Ze-Chun Hu, and Renming Song,
*Some new results on Gaussian product inequalities* (`arXiv:2308.13740`).

## Main declarations

* Pushforward and marginal identities:
  `Papers.arxiv_2308_13740.map_mulVec_multivariateGaussian`,
  `Papers.arxiv_2308_13740.map_diagonal_multivariateGaussian`,
  `Papers.arxiv_2308_13740.map_smul_multivariateGaussian`,
  `Papers.arxiv_2308_13740.map_submatrix_multivariateGaussian`,
  `Papers.arxiv_2308_13740.covMatrix_posSemidef`,
  `Papers.arxiv_2308_13740.measurePreserving_mk_multivariateGaussian`,
  `Papers.arxiv_2308_13740.integral_multivariateGaussian_eq_of_hasGaussianLaw`,
  `Papers.arxiv_2308_13740.lintegral_multivariateGaussian_eq_of_hasGaussianLaw`,
  `Papers.arxiv_2308_13740.continuous_eval_abs_rpow`,
  `Papers.arxiv_2308_13740.measurable_abs_eval_rpow`,
  `Papers.arxiv_2308_13740.continuous_submatrix_toLp`.
* Moment, correlation, and null-set identities:
  `Papers.arxiv_2308_13740.integral_eval_multivariateGaussian_zero`,
  `Papers.arxiv_2308_13740.integral_sq_eval_multivariateGaussian`,
  `Papers.arxiv_2308_13740.integral_eval_abs_rpow_multivariateGaussian_of_pos`,
  `Papers.arxiv_2308_13740.integral_eval_abs_rpow_multivariateGaussian_unit`,
  `Papers.arxiv_2308_13740.sq_entry_le_one_of_unit_diag`,
  `Papers.arxiv_2308_13740.one_sub_sq_nonneg_of_posSemidef_unit`,
  `Papers.arxiv_2308_13740.ae_eval_ne_zero_of_diag_pos`,
  `Papers.arxiv_2308_13740.ae_eval_eq_zero_of_diag_zero`,
  `Papers.arxiv_2308_13740.var_coord_eq_covMatrix`,
  `Papers.arxiv_2308_13740.ae_coord_eq_zero_of_var_zero`,
  `Papers.arxiv_2308_13740.ae_coord_ne_zero_of_var_pos`,
  `Papers.arxiv_2308_13740.integral_abs_rpow_stdCoord`,
  `Papers.arxiv_2308_13740.integral_abs_rpow_coord_stdCoord`,
  `Papers.arxiv_2308_13740.integral_abs_rpow_prod_stdCoord`,
  `Papers.arxiv_2308_13740.integral_prod_eq_zero_of_ae_coord_zero`.
* Polynomial domination and integrability:
  `Papers.arxiv_2308_13740.integrable_one_add_norm_pow_gaussian`,
  `Papers.arxiv_2308_13740.abs_rpow_le_one_add_norm`,
  `Papers.arxiv_2308_13740.abs_rpow_le_one_add_norm_ceil`,
  `Papers.arxiv_2308_13740.prod_sq_le_one_add_norm_pow`,
  `Papers.arxiv_2308_13740.poly_growth_of_rpow_bound`,
  `Papers.arxiv_2308_13740.integrable_of_poly_growth`,
  `Papers.arxiv_2308_13740.integrable_abs_rpow_pos_of_gaussian`,
  `Papers.arxiv_2308_13740.abs_sqrt_mul_rpow`.
* Regularization, Tonelli comparison, and Cholesky positive definiteness:
  `Papers.arxiv_2308_13740.posDef_add_smul_one`,
  `Papers.arxiv_2308_13740.regScale`, `Papers.arxiv_2308_13740.regScale_def`,
  `Papers.arxiv_2308_13740.regScale_pos`, `Papers.arxiv_2308_13740.tendsto_regScale`,
  `Papers.arxiv_2308_13740.tendsto_regScale_inv`,
  `Papers.arxiv_2308_13740.tendsto_regScale_rpow`,
  `Papers.arxiv_2308_13740.tendsto_one_add_two_regScale_rpow_neg_half`,
  `Papers.arxiv_2308_13740.tendsto_one_sub_regScale_inv_sq_rpow`,
  `Papers.arxiv_2308_13740.regCov`, `Papers.arxiv_2308_13740.regCov_def`,
  `Papers.arxiv_2308_13740.regCov_posDef`, `Papers.arxiv_2308_13740.regCov_diag`,
  `Papers.arxiv_2308_13740.regCov_off_diag`,
  `Papers.arxiv_2308_13740.integral_exp_neg_quad_mul_reg_scale`,
  `Papers.arxiv_2308_13740.tendsto_reg_scale_integral`,
  `Papers.arxiv_2308_13740.tendsto_integral_exp_neg_quad_mul_regCov`,
  `Papers.arxiv_2308_13740.lintegral_abs_rpow_neg_mul_eq`,
  `Papers.arxiv_2308_13740.lintegral_abs_rpow_neg_gaussianReal_eq_eval`,
  `Papers.arxiv_2308_13740.tonelli_single_neg_lower`,
  `Papers.arxiv_2308_13740.tonelli_single_neg_upper`,
  `Papers.arxiv_2308_13740.posDef_mul_transpose_of_lowerTriangular`.

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

@[expose] public section

open scoped NNReal ENNReal Real RealInnerProductSpace Matrix
open MeasureTheory Filter Topology ProbabilityTheory

namespace Papers.arxiv_2308_13740

/-! ### Section 1: Pushforward, Projection, and Covariance Identities -/

/-- Linear pushforward of a centered multivariate Gaussian measure by `x ↦ A *ᵥ x`. -/
theorem map_mulVec_multivariateGaussian {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map
        (fun x : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)) =
      multivariateGaussian 0 (A * S * Aᵀ) := by
  have hASA : (A * S * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A
  refine Measure.ext_of_charFun ?_; ext t
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (A *ᵥ x.ofLp)) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
      ((Matrix.mulVecLin A).continuous_of_finiteDimensional.comp
        (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ)))).measurable
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin k),
      ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), t⟫ = ⟪x, WithLp.toLp 2 (Aᵀ *ᵥ t.ofLp)⟫ from fun x ↦ by
    change t.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = (Aᵀ *ᵥ t.ofLp) ⬝ᵥ x.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]]
  rw [← charFun_apply, charFun_multivariateGaussian hS, charFun_multivariateGaussian hASA]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 4; symm
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]

/-- Coordinatewise diagonal rescaling of a centered multivariate Gaussian measure. -/
theorem map_diagonal_multivariateGaussian {k : ℕ} (w : Fin k → ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map
        (fun x : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (fun i : Fin k ↦ w i * x i)) =
      multivariateGaussian 0 (Matrix.diagonal w * S * Matrix.diagonal w) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (fun i : Fin k ↦ w i * x i)) =
      fun x ↦ WithLp.toLp 2 (Matrix.diagonal w *ᵥ x.ofLp) by ext x i; simp [Matrix.mulVec_diagonal],
    map_mulVec_multivariateGaussian (Matrix.diagonal w) hS, Matrix.diagonal_transpose]

/-- Scalar dilation of a centered multivariate Gaussian measure scales covariance by `c ^ 2`. -/
theorem map_smul_multivariateGaussian {k : ℕ} (c : ℝ)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ (Fin k) ↦ c • x) =
      multivariateGaussian 0 ((c ^ 2) • S) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin k) ↦ c • x) =
      fun x ↦ WithLp.toLp 2 (fun i : Fin k ↦ c * x i) from rfl,
    map_diagonal_multivariateGaussian (fun _ ↦ c) hS,
    show Matrix.diagonal (fun _ : Fin k ↦ c) * S * Matrix.diagonal (fun _ : Fin k ↦ c) =
      (c ^ 2) • S by ext i j; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring]

/-- Coordinate projection/submatrix pushforward of a centered multivariate Gaussian measure. -/
theorem map_submatrix_multivariateGaussian {m k : ℕ} (f : Fin m → Fin k)
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map
        (fun x : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (fun i : Fin m ↦ x (f i))) =
      multivariateGaussian 0 (S.submatrix f f) := by
  let A : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun i j ↦ if j = f i then 1 else 0
  rw [show (fun x : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (fun i : Fin m ↦ x (f i))) =
      fun x ↦ WithLp.toLp 2 (A *ᵥ x.ofLp) by ext x i; simp [A, Matrix.mulVec, dotProduct],
    map_mulVec_multivariateGaussian A hS,
    show A * S * Aᵀ = S.submatrix f f by
      ext i j; simp [A, Matrix.mul_apply]]

/-- Positive semidefiniteness of `TauCeti.covMatrix (P.map X)` for any `HasGaussianLaw` vector. -/
theorem covMatrix_posSemidef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} (hX : HasGaussianLaw X P) :
    (TauCeti.covMatrix (P.map X)).PosSemidef :=
  have := hX.isGaussian_map
  TauCeti.posSemidef_covMatrix (P.map X) (IsGaussian.memLp_id (P.map X) 2 (by simp))

/-- Measurable proxy `hX.aemeasurable.mk X` is measure-preserving into `multivariateGaussian`. -/
theorem measurePreserving_mk_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) :
    MeasurePreserving (hX.aemeasurable.mk X) P
      (multivariateGaussian 0 (TauCeti.covMatrix (P.map X))) := by
  have := hX.isProbabilityMeasure
  exact ⟨hX.aemeasurable.measurable_mk,
    (Measure.map_congr hX.aemeasurable.ae_eq_mk.symm).trans
      (PaperLib.ProbabilityTheory.HasGaussianLaw.map_eq_multivariateGaussian_zero hX hmean)⟩

/-- Bochner expectation transfer from `X` under `P` to `multivariateGaussian 0 (covMatrix)`. -/
theorem integral_multivariateGaussian_eq_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {f : EuclideanSpace ℝ (Fin k) → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂multivariateGaussian 0 (TauCeti.covMatrix (P.map X)) = ∫ ω, f (X ω) ∂P := by
  have hmp := measurePreserving_mk_multivariateGaussian hX hmean
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae (hX.aemeasurable.ae_eq_mk.symm.mono fun ω hω ↦ congrArg f hω)

/-- Extended-nonnegative Lebesgue expectation transfer from `X` to `multivariateGaussian`. -/
theorem lintegral_multivariateGaussian_eq_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {f : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (X ω) ∂P = ∫⁻ y, f y ∂multivariateGaussian 0 (TauCeti.covMatrix (P.map X)) := by
  have := hX.isProbabilityMeasure
  rw [← PaperLib.ProbabilityTheory.HasGaussianLaw.map_eq_multivariateGaussian_zero hX hmean,
    lintegral_map' hf.aemeasurable hX.aemeasurable]

/-- Continuity of `x ↦ |x i| ^ α` on `EuclideanSpace ℝ (Fin k)` for `0 ≤ α`. -/
theorem continuous_eval_abs_rpow {k : ℕ} (i : Fin k) {α : ℝ} (hα : 0 ≤ α) :
    Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦ |x i| ^ α) :=
  (continuous_abs.comp (EuclideanSpace.proj i).continuous).rpow_const fun _ ↦ Or.inr hα

/-- Measurability of `x ↦ |x i| ^ r` on `EuclideanSpace ℝ (Fin k)` for any real exponent `r`. -/
theorem measurable_abs_eval_rpow {k : ℕ} (i : Fin k) (r : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ |x i| ^ r) :=
  (continuous_abs.measurable.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable).pow_const r

/-- Continuity of submatrix coordinate projection `x ↦ WithLp.toLp 2 (fun i ↦ x (f i))`. -/
theorem continuous_submatrix_toLp {m k : ℕ} (f : Fin m → Fin k) :
    Continuous (fun x : EuclideanSpace ℝ (Fin k) ↦ WithLp.toLp 2 (fun i : Fin m ↦ x (f i))) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
    (continuous_pi fun i ↦ (EuclideanSpace.proj (f i)).continuous)

/-! ### Section 2: Moment, Correlation, and Null-Set Identities -/

/-- Each coordinate of `multivariateGaussian 0 S` has mean `0`. -/
theorem integral_eval_multivariateGaussian_zero {k : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) (i : Fin k) :
    ∫ x : EuclideanSpace ℝ (Fin k), x i ∂multivariateGaussian 0 S = 0 := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin k))) hS (i := i)
  rw [show (0 : EuclideanSpace ℝ (Fin k)) i = 0 from rfl] at hmp
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) :=
    (EuclideanSpace.proj i).continuous.measurable
  have h1 := integral_map (μ := multivariateGaussian 0 S) hmeas.aemeasurable
    (f := fun y : ℝ ↦ y) continuous_id.aestronglyMeasurable
  rw [hmp.map_eq] at h1
  change ∫ y : ℝ, y ∂gaussianReal 0 (S i i).toNNReal = _ at h1
  rw [integral_id_gaussianReal] at h1
  exact h1.symm

/-- Second moment of coordinate `i` under `multivariateGaussian 0 S` equals `S i i`. -/
theorem integral_sq_eval_multivariateGaussian {k : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) (i : Fin k) :
    ∫ x : EuclideanSpace ℝ (Fin k), (x i) ^ 2 ∂multivariateGaussian 0 S = S i i := by
  have hvar := variance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin k))) hS i
  rw [variance_eq_integral (by fun_prop),
    TauCeti.Probability.integral_eval_multivariateGaussian] at hvar
  simpa using hvar

/-- Coordinate `α`-th absolute moment under `multivariateGaussian 0 S` for `0 < α`. -/
theorem integral_eval_abs_rpow_multivariateGaussian_of_pos {k : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) (i : Fin k) {α : ℝ} (hα : 0 < α) :
    ∫ x : EuclideanSpace ℝ (Fin k), |x i| ^ α ∂multivariateGaussian 0 S =
      (S i i) ^ (α / 2) * ∫ u : ℝ, |u| ^ α ∂gaussianReal 0 1 := by
  have hG : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) (multivariateGaussian 0 S) :=
    IsGaussian.hasGaussianLaw_id.map (EuclideanSpace.proj i)
  rw [hG.integral_abs_rpow_eq_var_rpow_mul_of_pos (integral_eval_multivariateGaussian_zero hS i) hα,
    variance_eval_multivariateGaussian hS]

/-- Coordinate `α`-th absolute moment under `multivariateGaussian 0 S` when `S i i = 1`. -/
theorem integral_eval_abs_rpow_multivariateGaussian_unit {k : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) {i : Fin k} (hii : S i i = 1)
    {α : ℝ} (hα : -1 < α) :
    ∫ x : EuclideanSpace ℝ (Fin k), |x i| ^ α ∂multivariateGaussian 0 S =
      ∫ u : ℝ, |u| ^ α ∂gaussianReal 0 1 := by
  have hG : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) (multivariateGaussian 0 S) :=
    IsGaussian.hasGaussianLaw_id.map (EuclideanSpace.proj i)
  have hvar : 0 < Var[fun x : EuclideanSpace ℝ (Fin k) ↦ x i; multivariateGaussian 0 S] := by
    rw [variance_eval_multivariateGaussian hS, hii]; norm_num
  rw [hG.integral_abs_rpow_eq_var_rpow_mul (integral_eval_multivariateGaussian_zero hS i) hvar hα,
    variance_eval_multivariateGaussian hS, hii, Real.one_rpow, one_mul]

/-- Off-diagonal squared entry bound `(S i j) ^ 2 ≤ 1` when `S` is PSD with unit diagonals. -/
theorem sq_entry_le_one_of_unit_diag {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) {i j : Fin k} (hi : S i i = 1) (hj : S j j = 1) : (S i j) ^ 2 ≤ 1 := by
  have hcorr := sq_pearsonCorr_le_one_of_hasGaussianLaw
    (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian 0 S)) i j
  dsimp only [id] at hcorr
  rw [pearsonCorr_coord_multivariateGaussian hS, hi, hj] at hcorr
  simpa using hcorr

/-- Nonnegativity `0 ≤ 1 - (S i j) ^ 2` when `S` is PSD with unit diagonals. -/
theorem one_sub_sq_nonneg_of_posSemidef_unit {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) (i j : Fin k) (hi : S i i = 1) (hj : S j j = 1) :
    0 ≤ 1 - (S i j) ^ 2 :=
  sub_nonneg.mpr (sq_entry_le_one_of_unit_diag hS hi hj)

/-- Almost-everywhere nonvanishing of coordinate `x i` when `0 < S i i`. -/
theorem ae_eval_ne_zero_of_diag_pos {k : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) {i : Fin k} (hSi : 0 < S i i) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin k) ∂multivariateGaussian 0 S, x i ≠ 0 := by
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin k) ↦ x i)
      (multivariateGaussian 0 S) (gaussianReal 0 (S i i).toNNReal) :=
    measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin k))) hS (i := i)
  have : NullSingletonClass (gaussianReal 0 (S i i).toNNReal) :=
    nullSingletonClass_gaussianReal fun h0 ↦ absurd (Real.toNNReal_eq_zero.mp h0) (not_le.mpr hSi)
  rw [ae_iff, show {x : EuclideanSpace ℝ (Fin k) | ¬ x i ≠ 0} =
      (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) ⁻¹' {0} by ext; simp,
    hmp.measure_preimage (MeasurableSet.singleton 0).nullMeasurableSet, measure_singleton 0]

/-- Almost-everywhere vanishing of coordinate `x i` when `S i i = 0`. -/
theorem ae_eval_eq_zero_of_diag_zero {k : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) {i : Fin k} (hSi : S i i = 0) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin k) ∂multivariateGaussian 0 S, x i = 0 := by
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin k) ↦ x i)
      (multivariateGaussian 0 S) (gaussianReal 0 (S i i).toNNReal) :=
    measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin k))) hS (i := i)
  rw [hSi, Real.toNNReal_zero, gaussianReal_zero_var] at hmp
  rw [ae_iff, show {x : EuclideanSpace ℝ (Fin k) | ¬ x i = 0} =
      (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) ⁻¹' {0}ᶜ by ext; simp,
    hmp.measure_preimage (MeasurableSet.singleton 0).compl.nullMeasurableSet]; simp

/-- Coordinate variance equals the diagonal entry of `TauCeti.covMatrix (P.map X)`. -/
theorem var_coord_eq_covMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} (hX : HasGaussianLaw X P) (i : Fin k) :
    Var[fun ω ↦ X ω i; P] = TauCeti.covMatrix (P.map X) i i := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) := by fun_prop
  rw [TauCeti.covMatrix_apply,
    covariance_map_fun hm.aestronglyMeasurable hm.aestronglyMeasurable hX.aemeasurable]
  exact (covariance_self (hm.comp_aemeasurable hX.aemeasurable)).symm

/-- Centered Gaussian coordinate with zero variance vanishes almost surely. -/
theorem ae_coord_eq_zero_of_var_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {i : Fin k} (hvar : Var[fun ω ↦ X ω i; P] = 0) :
    ∀ᵐ ω ∂P, X ω i = 0 := by
  have hpre := (measurePreserving_mk_multivariateGaussian hX hmean).quasiMeasurePreserving.ae
    (ae_eval_eq_zero_of_diag_zero (covMatrix_posSemidef hX) (var_coord_eq_covMatrix hX i ▸ hvar))
  filter_upwards [hpre, hX.aemeasurable.ae_eq_mk] with ω hω hmk; simpa [hmk] using hω

/-- Centered Gaussian coordinate with positive variance is nonzero almost surely. -/
theorem ae_coord_ne_zero_of_var_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} (hX : HasGaussianLaw X P)
    (hmean : ∫ ω, X ω ∂P = 0) {i : Fin k} (hvar : 0 < Var[fun ω ↦ X ω i; P]) :
    ∀ᵐ ω ∂P, X ω i ≠ 0 := by
  have hpre := (measurePreserving_mk_multivariateGaussian hX hmean).quasiMeasurePreserving.ae
    (ae_eval_ne_zero_of_diag_pos (covMatrix_posSemidef hX)
      (var_coord_eq_covMatrix hX i ▸ hvar))
  filter_upwards [hpre, hX.aemeasurable.ae_eq_mk] with ω hω hmk; simpa [hmk] using hω

/-- Marginal moment scaling identity relating `X ω i` and `stdCoord X P ω i`. -/
theorem integral_abs_rpow_stdCoord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {X : Ω → EuclideanSpace ℝ (Fin k)} {i : Fin k}
    (hvi : 0 < Var[fun ω ↦ X ω i; P])
    (hXeq : ∀ ω, X ω i = Real.sqrt Var[fun ω' ↦ X ω' i; P] * stdCoord X P ω i) (r : ℝ) :
    ∫ ω, |X ω i| ^ r ∂P =
      (Real.sqrt Var[fun ω ↦ X ω i; P]) ^ r * ∫ ω, |stdCoord X P ω i| ^ r ∂P := by
  have hσ : 0 < Real.sqrt Var[fun ω ↦ X ω i; P] := Real.sqrt_pos.mpr hvi
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ω ↦ by
    dsimp only; rw [hXeq ω, abs_mul, abs_of_pos hσ, Real.mul_rpow hσ.le (abs_nonneg _)])

/-- Marginal moment scaling identity relating `X ω i` to coordinate `i` under
`multivariateGaussian 0 (TauCeti.covMatrix (P.map (stdCoord X P)))`. -/
theorem integral_abs_rpow_coord_stdCoord {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin k)}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    (hvar : ∀ i : Fin k, 0 < Var[fun ω ↦ X ω i; P]) (i : Fin k) (β : ℝ) :
    ∫ ω, |X ω i| ^ β ∂P = (√Var[fun ω ↦ X ω i; P]) ^ β *
      ∫ x : EuclideanSpace ℝ (Fin k), |x i| ^ β
        ∂multivariateGaussian 0 (TauCeti.covMatrix (P.map (stdCoord X P))) := by
  obtain ⟨hZ, hZ_mean, _, _, hZ_eq⟩ := standardizeGaussian hX hmean hvar
  have hσ : 0 < √Var[fun ω ↦ X ω i; P] := Real.sqrt_pos.mpr (hvar i)
  rw [show (fun ω ↦ |X ω i| ^ β) = fun ω ↦ (√Var[fun ω ↦ X ω i; P]) ^ β * |stdCoord X P ω i| ^ β
      from funext fun ω ↦ by rw [hZ_eq ω i, abs_mul, abs_of_pos hσ,
        Real.mul_rpow hσ.le (abs_nonneg _)],
    integral_const_mul,
    ← PaperLib.ProbabilityTheory.HasGaussianLaw.map_eq_multivariateGaussian_zero hZ hZ_mean,
    integral_map hZ.aemeasurable (measurable_abs_eval_rpow i β).aestronglyMeasurable]

/-- Joint product moment scaling identity relating `X` to `stdCoord X P` under `HasGaussianLaw`. -/
theorem integral_abs_rpow_prod_stdCoord {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin k)}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0)
    (hvar : ∀ i : Fin k, 0 < Var[fun ω ↦ X ω i; P]) (β : Fin k → ℝ) :
    ∫ ω, ∏ i : Fin k, |X ω i| ^ β i ∂P = (∏ i : Fin k, (√Var[fun ω ↦ X ω i; P]) ^ β i) *
      ∫ x : EuclideanSpace ℝ (Fin k), ∏ i : Fin k, |x i| ^ β i
        ∂multivariateGaussian 0 (TauCeti.covMatrix (P.map (stdCoord X P))) := by
  obtain ⟨hZ, hZ_mean, _, _, hZ_eq⟩ := standardizeGaussian hX hmean hvar
  have hpt : (fun ω ↦ ∏ i : Fin k, |X ω i| ^ β i) = fun ω ↦
      (∏ i : Fin k, (√Var[fun ω ↦ X ω i; P]) ^ β i) * ∏ i : Fin k, |stdCoord X P ω i| ^ β i :=
    funext fun ω ↦ by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hσ : 0 < √Var[fun ω ↦ X ω i; P] := Real.sqrt_pos.mpr (hvar i)
      rw [hZ_eq ω i, abs_mul, abs_of_pos hσ, Real.mul_rpow hσ.le (abs_nonneg _)]
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ ∏ i : Fin k, |x i| ^ β i) :=
    Finset.measurable_prod _ fun i _ ↦ measurable_abs_eval_rpow i (β i)
  rw [hpt, integral_const_mul,
    ← PaperLib.ProbabilityTheory.HasGaussianLaw.map_eq_multivariateGaussian_zero hZ hZ_mean,
    integral_map hZ.aemeasurable hmeas.aestronglyMeasurable]

/-- Vanishing of a product expectation when one coordinate vanishes almost surely with nonzero
exponent. -/
theorem integral_prod_eq_zero_of_ae_coord_zero {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin k)} {i : Fin k}
    (hae : ∀ᵐ ω ∂P, X ω i = 0) {β : Fin k → ℝ} (hβi : β i ≠ 0) :
    ∫ ω, ∏ j : Fin k, |X ω j| ^ β j ∂P = 0 := by
  rw [integral_congr_ae (hae.mono fun ω hω ↦ Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [hω, abs_zero, Real.zero_rpow hβi])), integral_zero]

/-! ### Section 3: Polynomial Growth and Gaussian Integrability -/

/-- Integrability of `(1 + ‖x‖) ^ K` under any centered multivariate Gaussian measure. -/
theorem integrable_one_add_norm_pow_gaussian {k : ℕ}
    (S : Matrix (Fin k) (Fin k) ℝ) (K : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ (1 + ‖x‖) ^ K) (multivariateGaussian 0 S) := by
  have hk := (IsGaussian.memLp_id (multivariateGaussian 0 S) K (by simp)).integrable_norm_pow'
  refine (((integrable_const (1 : ℝ)).add hk).const_mul ((2 : ℝ) ^ K)).mono' (by fun_prop)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hmax : (max (1 : ℝ) ‖x‖) ^ K ≤ 1 + ‖x‖ ^ K := by
    rcases le_total (1 : ℝ) ‖x‖ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg x) K]
  calc (1 + ‖x‖) ^ K ≤ (2 * max 1 ‖x‖) ^ K := pow_le_pow_left₀ (by positivity)
        (by linarith [le_max_left (1 : ℝ) ‖x‖, le_max_right (1 : ℝ) ‖x‖]) K
    _ = 2 ^ K * (max 1 ‖x‖) ^ K := mul_pow _ _ _
    _ ≤ 2 ^ K * (1 + ‖x‖ ^ K) := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- Pointwise bound `|x i| ^ β ≤ (1 + ‖x‖) ^ β` for `0 ≤ β`. -/
theorem abs_rpow_le_one_add_norm {k : ℕ} (x : EuclideanSpace ℝ (Fin k)) (i : Fin k)
    {β : ℝ} (hβ : 0 ≤ β) : |x i| ^ β ≤ (1 + ‖x‖) ^ β :=
  Real.rpow_le_rpow (abs_nonneg _)
    (by have : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        linarith) hβ

/-- Polynomial ceiling bound `|x i| ^ β ≤ (1 + ‖x‖) ^ ⌈β⌉₊` for `0 < β`. -/
theorem abs_rpow_le_one_add_norm_ceil {k : ℕ} (x : EuclideanSpace ℝ (Fin k))
    (i : Fin k) {β : ℝ} (hβ : 0 < β) : |x i| ^ β ≤ (1 + ‖x‖) ^ ⌈β⌉₊ := by
  have hci : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  calc |x i| ^ β ≤ (1 + ‖x‖) ^ β := Real.rpow_le_rpow (abs_nonneg _) (by linarith) hβ.le
    _ ≤ (1 + ‖x‖) ^ ((⌈β⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (Nat.le_ceil β)
    _ = (1 + ‖x‖) ^ ⌈β⌉₊ := Real.rpow_natCast _ _

/-- Polynomial bound for `∏ i : Fin n, (x i.succ) ^ 2`. -/
theorem prod_sq_le_one_add_norm_pow {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ∏ i : Fin n, (x i.succ) ^ 2 ≤ (1 + ‖x‖) ^ (2 * n) := by
  calc ∏ i : Fin n, (x i.succ) ^ 2 ≤ ∏ _i : Fin n, (1 + ‖x‖) ^ 2 :=
        Finset.prod_le_prod₀ (fun i _ ↦ sq_nonneg _) fun i _ ↦ by
          have hci : |x i.succ| ≤ ‖x‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i.succ
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    _ = (1 + ‖x‖) ^ (2 * n) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-- Conversion from a fractional-exponent norm bound `g x ≤ (1 + ‖x‖) ^ β` to an integer
polynomial growth bound. -/
theorem poly_growth_of_rpow_bound {k : ℕ} {g : EuclideanSpace ℝ (Fin k) → ℝ} {β : ℝ}
    (hnn : ∀ x, 0 ≤ g x) (hle : ∀ x, g x ≤ (1 + ‖x‖) ^ β) :
    ∃ (C : ℝ) (N : ℕ), ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ N :=
  ⟨1, ⌈β⌉₊, fun x ↦ by
    rw [one_mul, abs_of_nonneg (hnn x), ← Real.rpow_natCast]
    exact (hle x).trans (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x])
      (Nat.le_ceil β))⟩

/-- Integrability of any continuous function of polynomial growth under any Gaussian measure. -/
theorem integrable_of_poly_growth {k : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin k))) [IsGaussian μ]
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_cont : Continuous g)
    (hg_poly : ∃ (C : ℝ) (N : ℕ), ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ N) : Integrable g μ := by
  rcases hg_poly with ⟨C, N, hC⟩
  have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦
      |C| * (2 : ℝ) ^ N * (1 + ‖x‖ ^ N)) μ :=
    ((integrable_const (1 : ℝ)).add
      ((IsGaussian.memLp_id μ N (by simp)).integrable_norm_pow')).const_mul _
  refine hdom.mono' hg_cont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have hm : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
    linarith [le_max_left (1 : ℝ) ‖x‖, le_max_right (1 : ℝ) ‖x‖]
  have hmax : (max (1 : ℝ) ‖x‖) ^ N ≤ 1 + ‖x‖ ^ N := by
    rcases le_total (1 : ℝ) ‖x‖ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg x) N]
  calc |g x| ≤ C * (1 + ‖x‖) ^ N := hC x
    _ ≤ |C| * (2 * max 1 ‖x‖) ^ N := mul_le_mul (le_abs_self C)
        (pow_le_pow_left₀ (by positivity) hm N) (by positivity) (abs_nonneg C)
    _ = |C| * 2 ^ N * (max 1 ‖x‖) ^ N := by rw [mul_pow, mul_assoc]
    _ ≤ |C| * 2 ^ N * (1 + ‖x‖ ^ N) := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- Integrability of `x ↦ |x i| ^ β` under `multivariateGaussian 0 S` for `0 < β`. -/
theorem integrable_abs_rpow_pos_of_gaussian {k : ℕ}
    (S : Matrix (Fin k) (Fin k) ℝ) (i : Fin k) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : EuclideanSpace ℝ (Fin k) ↦ |x i| ^ β) (multivariateGaussian 0 S) :=
  (integrable_one_add_norm_pow_gaussian S ⌈β⌉₊).mono'
    (((continuous_abs.comp (PiLp.continuous_apply 2 _ i)).rpow_const
      fun _ ↦ Or.inr hβ.le).aestronglyMeasurable) (.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact abs_rpow_le_one_add_norm_ceil x i hβ)

/-- Homogeneity identity `|√c * y| ^ β = c ^ (β / 2) * |y| ^ β` for `0 < c`. -/
theorem abs_sqrt_mul_rpow {c : ℝ} (hc : 0 < c) (y β : ℝ) :
    |√c * y| ^ β = c ^ (β / 2) * |y| ^ β := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg c),
    Real.mul_rpow (Real.sqrt_nonneg c) (abs_nonneg y), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hc.le]
  congr 2; ring

/-! ### Section 4: Diagonal Regularization, Tonelli Comparison, and Cholesky PD -/

/-- Adding `ε • 1` (`0 < ε`) to a positive-semidefinite matrix yields a positive-definite matrix. -/
theorem posDef_add_smul_one {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (S + ε • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := by
  rw [add_comm S]; exact (Matrix.PosDef.one.smul hε).add_posSemidef hS

/-- Diagonal regularization scale factor `1 + ((m : ℝ) + 1)⁻¹` used to approximate positive
semidefinite correlation matrices by unit-diagonal positive definite matrices. -/
noncomputable def regScale (m : ℕ) : ℝ := 1 + ((m : ℝ) + 1)⁻¹

/-- Definitional unfolding of `regScale`. -/
theorem regScale_def (m : ℕ) : regScale m = 1 + ((m : ℝ) + 1)⁻¹ := rfl

/-- Positivity `0 < regScale m` for all `m : ℕ`. -/
theorem regScale_pos (m : ℕ) : 0 < regScale m := by dsimp only [regScale]; positivity

/-- Convergence `regScale m → 1` as `m → ∞`. -/
theorem tendsto_regScale : Tendsto regScale atTop (𝓝 (1 : ℝ)) := by
  have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  change Tendsto (fun m : ℕ ↦ 1 + ((m : ℝ) + 1)⁻¹) atTop (𝓝 1)
  simpa using tendsto_const_nhds.add hinv

/-- Convergence `(regScale m)⁻¹ → 1` as `m → ∞`. -/
theorem tendsto_regScale_inv : Tendsto (fun m : ℕ ↦ (regScale m)⁻¹) atTop (𝓝 (1 : ℝ)) := by
  simpa using tendsto_regScale.inv₀ one_ne_zero

/-- Convergence `(regScale m) ^ r → 1` as `m → ∞` for any real exponent `r`. -/
theorem tendsto_regScale_rpow (r : ℝ) :
    Tendsto (fun m : ℕ ↦ (regScale m) ^ r) atTop (𝓝 1) := by
  have h := (ContinuousAt.rpow_const (p := r) continuousAt_id (Or.inl one_ne_zero)).tendsto.comp
    tendsto_regScale
  simpa only [Function.comp_def, id_eq, Real.one_rpow] using h

/-- Convergence `(1 + 2 * (regScale m * a)) ^ (-1 / 2) → (1 + 2 * a) ^ (-1 / 2)` for `0 ≤ a`. -/
theorem tendsto_one_add_two_regScale_rpow_neg_half {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun m : ℕ ↦ (1 + 2 * (regScale m * a)) ^ (-(1 : ℝ) / 2)) atTop
      (𝓝 ((1 + 2 * a) ^ (-(1 : ℝ) / 2))) :=
  (ContinuousAt.rpow_const continuousAt_id
      (Or.inl (by change (1 + 2 * a : ℝ) ≠ 0; linarith))).tendsto.comp
    (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_regScale.mul_const a)))

/-- Convergence `(1 - ((regScale m)⁻¹ * x) ^ 2) ^ β → (1 - x ^ 2) ^ β` for `0 ≤ β`. -/
theorem tendsto_one_sub_regScale_inv_sq_rpow (x : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun m : ℕ ↦ (1 - ((regScale m)⁻¹ * x) ^ 2) ^ β) atTop (𝓝 ((1 - x ^ 2) ^ β)) :=
  ((Real.continuous_rpow_const hβ).tendsto _).comp
    (by simpa using tendsto_const_nhds.sub ((tendsto_regScale_inv.mul_const x).pow 2))

/-- Unit-diagonal positive-definite regularization `(regScale m)⁻¹ • (S + ((m : ℝ) + 1)⁻¹ • 1)`. -/
noncomputable def regCov {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (m : ℕ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (regScale m)⁻¹ • (S + ((m : ℝ) + 1)⁻¹ • 1)

/-- Definitional unfolding of `regCov`. -/
theorem regCov_def {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (m : ℕ) :
    regCov S m = (regScale m)⁻¹ • (S + ((m : ℝ) + 1)⁻¹ • 1) := rfl

/-- `regCov S m` is positive definite whenever `S` is positive semidefinite. -/
theorem regCov_posDef {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) (m : ℕ) :
    (regCov S m).PosDef :=
  (posDef_add_smul_one hS (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)).smul
    (inv_pos.mpr (regScale_pos m))

/-- Diagonal entries of `regCov S m` equal `1` whenever `S i i = 1`. -/
theorem regCov_diag {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} {i : Fin k} (hi : S i i = 1)
    (m : ℕ) : regCov S m i i = 1 := by
  simp only [regCov, regScale, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
    smul_eq_mul, hi, mul_one]
  exact inv_mul_cancel₀ (by positivity)

/-- Off-diagonal entries of `regCov S m` equal `(regScale m)⁻¹ * S i j`. -/
theorem regCov_off_diag {k : ℕ} (S : Matrix (Fin k) (Fin k) ℝ) (m : ℕ)
    {i j : Fin k} (hij : i ≠ j) : regCov S m i j = (regScale m)⁻¹ * S i j := by
  simp only [regCov, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hij, smul_eq_mul,
    mul_zero, add_zero]

private lemma map_inv_sqrt_reg {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    (multivariateGaussian 0 (S + ε • 1)).map
        (fun x : EuclideanSpace ℝ (Fin k) ↦ (√(1 + ε))⁻¹ • x) =
      multivariateGaussian 0 ((1 + ε)⁻¹ • (S + ε • 1)) := by
  rw [map_smul_multivariateGaussian _ (posDef_add_smul_one hS hε).posSemidef, inv_pow,
    Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + ε)]

/-- Change-of-variables identity relating a tilted homogeneous integral under
`multivariateGaussian 0 ((1 + ε)⁻¹ • (S + ε • 1))` to `multivariateGaussian 0 (S + ε • 1)`. -/
theorem integral_exp_neg_quad_mul_reg_scale {k : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) (d : Fin k → ℝ)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_meas : Measurable g)
    {p : ℝ} (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x, g (t • x) = t ^ p * g x)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin k),
        Real.exp (-∑ i, ((1 + ε) * d i) * (x i) ^ 2) * g x
        ∂multivariateGaussian 0 ((1 + ε)⁻¹ • (S + ε • 1)) =
      (1 + ε) ^ (-p / 2) * ∫ x : EuclideanSpace ℝ (Fin k),
        Real.exp (-∑ i, d i * (x i) ^ 2) * g x
        ∂multivariateGaussian 0 (S + ε • 1) := by
  have hc : 0 < 1 + ε := by linarith
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦
      Real.exp (-∑ i, ((1 + ε) * d i) * (x i) ^ 2) * g x) :=
    (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin k) ↦
      Real.exp (-∑ i, ((1 + ε) * d i) * (x i) ^ 2)).mul hg_meas
  rw [← map_inv_sqrt_reg hS hε, integral_map (by fun_prop) hmeas.aestronglyMeasurable]
  have hrew : ∀ x : EuclideanSpace ℝ (Fin k),
      Real.exp (-∑ i, ((1 + ε) * d i) * (((√(1 + ε))⁻¹ • x) i) ^ 2) * g ((√(1 + ε))⁻¹ • x) =
        (1 + ε) ^ (-p / 2) * (Real.exp (-∑ i, d i * (x i) ^ 2) * g x) := fun x ↦ by
    have hsq : ((√(1 + ε))⁻¹) ^ 2 = (1 + ε)⁻¹ := by rw [inv_pow, Real.sq_sqrt hc.le]
    have hsum : ∑ i, ((1 + ε) * d i) * ((√(1 + ε))⁻¹ * x i) ^ 2 = ∑ i, d i * (x i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, hsq]; field_simp [hc.ne']
    have hg' : g ((√(1 + ε))⁻¹ • x) = (1 + ε) ^ (-p / 2) * g x := by
      rw [hg_hom (inv_pos.mpr (Real.sqrt_pos.mpr hc)), Real.sqrt_eq_rpow, ← Real.rpow_neg hc.le,
        ← Real.rpow_mul hc.le]; congr 2; ring
    change Real.exp (-∑ i, ((1 + ε) * d i) * ((√(1 + ε))⁻¹ * x i) ^ 2) *
        g ((√(1 + ε))⁻¹ • x) = _
    rw [hsum, hg']; ring
  simp_rw [hrew, integral_const_mul]

/-- Convergence of the rescaled regularized Gaussian expectation to the unregularized one. -/
theorem tendsto_reg_scale_integral {k : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef)
    {d : Fin k → ℝ} (hd : ∀ i, 0 ≤ d i)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_cont : Continuous g)
    (hg_poly : ∃ C : ℝ, ∃ N : ℕ, ∀ x : EuclideanSpace ℝ (Fin k), |g x| ≤ C * (1 + ‖x‖) ^ N)
    (p : ℝ) :
    Tendsto (fun m : ℕ ↦ (1 + ((m : ℝ) + 1)⁻¹) ^ (-p / 2) *
        ∫ x : EuclideanSpace ℝ (Fin k), Real.exp (-∑ i, d i * (x i) ^ 2) * g x
          ∂multivariateGaussian 0 (S + (((m : ℝ) + 1)⁻¹) • 1))
      atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin k),
        Real.exp (-∑ i, d i * (x i) ^ 2) * g x ∂multivariateGaussian 0 S)) := by
  simpa only [regScale_def, one_mul] using (tendsto_regScale_rpow (-p / 2)).mul
    (tendsto_integral_exp_neg_quad_mul_reg hS hd hg_cont hg_poly)

/-- Convergence of the tilted integral under `multivariateGaussian 0 (regCov S m)` to
`multivariateGaussian 0 S` for homogeneous continuous `g` of polynomial growth. -/
theorem tendsto_integral_exp_neg_quad_mul_regCov {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.PosSemidef) {d : Fin k → ℝ} (hd : ∀ i, 0 ≤ d i)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_cont : Continuous g)
    (hg_poly : ∃ (C : ℝ) (N : ℕ), ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ N)
    {p : ℝ} (hg_hom : ∀ {t : ℝ}, 0 < t → ∀ x, g (t • x) = t ^ p * g x) :
    Tendsto (fun m : ℕ ↦
        ∫ y : EuclideanSpace ℝ (Fin k),
          Real.exp (-(∑ i : Fin k, (regScale m * d i) * (y i) ^ 2)) * g y
          ∂multivariateGaussian 0 (regCov S m))
      atTop
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin k),
        Real.exp (-(∑ i : Fin k, d i * (x i) ^ 2)) * g x ∂multivariateGaussian 0 S)) := by
  refine (tendsto_reg_scale_integral hS hd hg_cont hg_poly p).congr fun m ↦ ?_
  have hε : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
  exact (integral_exp_neg_quad_mul_reg_scale hS d hg_cont.measurable hg_hom hε).symm

/-- Tonelli representation of `ENNReal.ofReal (∫ x, |x 0| ^ (-α₁) * g x ∂N(0, S))` in terms of
tilted Gaussian expectations over `(0, ∞)`. -/
theorem lintegral_abs_rpow_neg_mul_eq {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef) (hS0 : S 0 0 = 1)
    {α₁ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g (multivariateGaussian 0 S))
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ |x 0| ^ (-α₁) * g x)
      (multivariateGaussian 0 S)) :
    ENNReal.ofReal (∫ x, |x 0| ^ (-α₁) * g x ∂multivariateGaussian 0 S) =
      ENNReal.ofReal ((Real.Gamma (1 + α₁ / 2))⁻¹) *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (∫ x, Real.exp (-(t ^ (2 / α₁) * (x 0) ^ 2)) * g x
            ∂multivariateGaussian 0 S) := by
  let μ := multivariateGaussian 0 S
  have hlhs : ENNReal.ofReal (∫ x, |x 0| ^ (-α₁) * g x ∂μ) =
      ∫⁻ x, (ENNReal.ofReal |x 0|) ^ (-α₁) * ENNReal.ofReal (g x) ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hg_nn x))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_eval_ne_zero_of_diag_pos hS (by rw [hS0]; norm_num)] with x hx
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hx)]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      (ENNReal.ofReal |x 0|) ^ (-α₁) * ENNReal.ofReal (g x) =
        ENNReal.ofReal ((Real.Gamma (1 + α₁ / 2))⁻¹) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-(t ^ (2 / α₁) * (x 0) ^ 2)) * g x) := fun x ↦ by
    rw [ennreal_rpow_neg_eq_lintegral_exp_neg_rpow hα₁.1, mul_assoc,
      ← lintegral_mul_const _ (by fun_prop)]
    exact congrArg _ (setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      (ENNReal.ofReal_mul (Real.exp_pos _).le).symm)
  have hmeas_un : Measurable (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
      ENNReal.ofReal (Real.exp (-(p.2 ^ (2 / α₁) * (p.1 0) ^ 2)) * g p.1)) :=
    ENNReal.measurable_ofReal.comp
      ((by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
        Real.exp (-(p.2 ^ (2 / α₁) * (p.1 0) ^ 2))).mul (hg_meas.comp measurable_fst))
  have hm_int : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(t ^ (2 / α₁) * (x 0) ^ 2)) * g x)) :=
    hmeas_un.lintegral_prod_right'
  rw [hlhs]; simp_rw [hpt]
  rw [lintegral_const_mul _ hm_int, lintegral_lintegral_swap hmeas_un.aemeasurable]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_int : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      Real.exp (-(t ^ (2 / α₁) * (x 0) ^ 2)) * g x) μ := by
    refine hg_int.mono' ((by fun_prop : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      Real.exp (-(t ^ (2 / α₁) * (x 0) ^ 2)))).mul hg_meas).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg_nn x))]
    exact mul_le_of_le_one_left (hg_nn x) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (sq_nonneg _))))
  exact (ofReal_integral_eq_lintegral_ofReal ht_int
    (.of_forall fun x ↦ mul_nonneg (Real.exp_pos _).le (hg_nn x))).symm

/-- `ENNReal.ofReal` identity identifying the `(-α₁)`-th moment of `gaussianReal 0 1` with the
`0`-th coordinate moment of `multivariateGaussian 0 S` when `S 0 0 = 1`. -/
theorem lintegral_abs_rpow_neg_gaussianReal_eq_eval {k : ℕ}
    {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosSemidef) {i : Fin k} (hi : S i i = 1)
    {β : ℝ} (hβ : β < 1) :
    ∫⁻ u : ℝ, (ENNReal.ofReal |u|) ^ (-β) ∂gaussianReal 0 1 =
      ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin k), |x i| ^ (-β) ∂multivariateGaussian 0 S) := by
  rw [integral_eval_abs_rpow_multivariateGaussian_unit hS hi (by linarith),
    ofReal_integral_eq_lintegral_ofReal
      (integrable_abs_rpow_gaussianReal_of_neg_one_lt one_ne_zero (α := -β) (by linarith))
      (.of_forall fun u ↦ Real.rpow_nonneg (abs_nonneg u) _)]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine lintegral_congr_ae ?_
  filter_upwards [show ∀ᵐ u : ℝ ∂gaussianReal 0 1, u ≠ 0 by rw [ae_iff]; simp] with u hu
  exact ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hu)

/-- Tonelli lower bound comparison: a pointwise lower bound on tilted expectations `𝔼[e^{-a x₀²} g]`
for `0 < a` integrates to `L * 𝔼[|x₀| ^ (-α₁)] ≤ 𝔼[|x₀| ^ (-α₁) g]`. -/
theorem tonelli_single_neg_lower {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef) (hS0 : S 0 0 = 1)
    {α₁ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g (multivariateGaussian 0 S))
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ |x 0| ^ (-α₁) * g x)
      (multivariateGaussian 0 S))
    {L : ℝ} (hL_nn : 0 ≤ L) (hbound : ∀ {a : ℝ}, 0 < a →
      L * (1 + 2 * a) ^ (-(1 : ℝ) / 2) ≤
        ∫ x, Real.exp (-(a * (x 0) ^ 2)) * g x ∂multivariateGaussian 0 S) :
    L * (∫ x, |x 0| ^ (-α₁) ∂multivariateGaussian 0 S) ≤
      ∫ x, |x 0| ^ (-α₁) * g x ∂multivariateGaussian 0 S := by
  have hmono : ENNReal.ofReal L * (ENNReal.ofReal ((Real.Gamma (1 + α₁ / 2))⁻¹) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + 2 * t ^ (2 / α₁)) ^ (-(1 : ℝ) / 2))) ≤
      ENNReal.ofReal (∫ x, |x 0| ^ (-α₁) * g x ∂multivariateGaussian 0 S) := by
    rw [lintegral_abs_rpow_neg_mul_eq hS hS0 hα₁ hg_meas hg_nn hg_int hint,
      mul_left_comm (ENNReal.ofReal L),
      ← lintegral_const_mul' (ENNReal.ofReal L) _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_) _
    rw [← ENNReal.ofReal_mul hL_nn]
    exact ENNReal.ofReal_le_ofReal (hbound (Real.rpow_pos_of_pos ht _))
  rw [lintegral_one_add_two_rpow_neg_half hα₁,
    lintegral_abs_rpow_neg_gaussianReal_eq_eval hS hS0 hα₁.2, ← ENNReal.ofReal_mul hL_nn] at hmono
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hg_nn x))).mp hmono

/-- Tonelli upper bound comparison: a pointwise upper bound on tilted expectations `𝔼[e^{-a x₀²} g]`
for `0 < a` integrates to `𝔼[|x₀| ^ (-α₁) g] ≤ U * 𝔼[|x₀| ^ (-α₁)]`. -/
theorem tonelli_single_neg_upper {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef) (hS0 : S 0 0 = 1)
    {α₁ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1)
    {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g (multivariateGaussian 0 S))
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ |x 0| ^ (-α₁) * g x)
      (multivariateGaussian 0 S))
    {U : ℝ} (hU_nn : 0 ≤ U) (hbound : ∀ {a : ℝ}, 0 < a →
      ∫ x, Real.exp (-(a * (x 0) ^ 2)) * g x ∂multivariateGaussian 0 S ≤
        U * (1 + 2 * a) ^ (-(1 : ℝ) / 2)) :
    ∫ x, |x 0| ^ (-α₁) * g x ∂multivariateGaussian 0 S ≤
      U * (∫ x, |x 0| ^ (-α₁) ∂multivariateGaussian 0 S) := by
  have hmono : ENNReal.ofReal (∫ x, |x 0| ^ (-α₁) * g x ∂multivariateGaussian 0 S) ≤
      ENNReal.ofReal U * (ENNReal.ofReal ((Real.Gamma (1 + α₁ / 2))⁻¹) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + 2 * t ^ (2 / α₁)) ^ (-(1 : ℝ) / 2))) := by
    rw [lintegral_abs_rpow_neg_mul_eq hS hS0 hα₁ hg_meas hg_nn hg_int hint,
      mul_left_comm (ENNReal.ofReal U),
      ← lintegral_const_mul' (ENNReal.ofReal U) _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_) _
    rw [← ENNReal.ofReal_mul hU_nn]
    exact ENNReal.ofReal_le_ofReal (hbound (Real.rpow_pos_of_pos ht _))
  rw [lintegral_one_add_two_rpow_neg_half hα₁,
    lintegral_abs_rpow_neg_gaussianReal_eq_eval hS hS0 hα₁.2, ← ENNReal.ofReal_mul hU_nn] at hmono
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hU_nn
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))).mp hmono

/-- Positive definiteness of `M * Mᵀ` for any lower-triangular matrix `M` with strictly positive
diagonal entries. -/
theorem posDef_mul_transpose_of_lowerTriangular {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ i j : Fin k, i < j → M i j = 0) (hdiag : ∀ i : Fin k, 0 < M i i) :
    (M * Mᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose], fun x hx ↦ ?_⟩
  rw [show star x ⬝ᵥ (M * Mᵀ) *ᵥ x = ∑ j : Fin k, ((Mᵀ *ᵥ x) j) ^ 2 by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ (sq _).symm]
  have hne : ∃ j : Fin k, (Mᵀ *ᵥ x) j ≠ 0 := by
    by_contra hall; push Not at hall
    let s : Finset (Fin k) := Finset.univ.filter fun i ↦ x i ≠ 0
    have hs : s.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hx; ext i; by_contra hi
      exact Finset.notMem_empty i (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    let i₀ : Fin k := s.max' hs
    have hsum : (Mᵀ *ᵥ x) i₀ = M i₀ i₀ * x i₀ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_eq_single i₀]
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [hM j i₀ hlt, zero_mul]
        · by_contra hmul
          have hxj : x j ≠ 0 := fun hx0 ↦ hmul (by rw [hx0, mul_zero])
          exact not_lt.mpr
            (Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩)) hgt
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    exact mul_ne_zero (hdiag i₀).ne' (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
      (hsum ▸ hall i₀)
  rcases hne with ⟨j₀, hj₀⟩
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩

end Papers.arxiv_2308_13740
