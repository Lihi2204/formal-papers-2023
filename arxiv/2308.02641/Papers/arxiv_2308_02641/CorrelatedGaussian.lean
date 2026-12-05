module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. B. Kologrivova, E. A. Pchelintsev,
   "Improved parameter estimation for a family of exponential distributions", arXiv:2308.02641,
   https://arxiv.org/abs/2308.02641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.HudsonIdentity.GaussianCovariance

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Correlated Multivariate Gaussian Shrinkage (Corollary 3.3)

This module formalizes the correlated multivariate Gaussian shrinkage estimator and the sharp
spectral-gap repair of Corollary 3.3 (`main.tex:263–280`) of S. B. Kologrivova and
E. A. Pchelintsev, *Improved parameter estimation for a family of exponential distributions*
(`arXiv:2308.02641`, `v1`), replacing `d - 1` by `\mathrm{tr}(V) - \lambda_{\max}`. (See
`Papers.arxiv_2308_02641.CorrelatedGaussianCounterexamples` for the anisotropic covariance risk,
dominance, and bounded-ball minimaxity counterexamples.)

## Main declarations

- **Definitions & repaired Corollary 3.3 (`Papers.arxiv_2308_02641`)**:
  `multivariateGaussianShrinkageEstimator`, `multivariateGaussianShrinkageEstimator_def`,
  `multivariateGaussianShrinkageEstimator_apply`, `corollary_3_3_repaired`.

## Source correspondence

- `main.tex` (`arXiv:2308.02641`, `v1`, lines 263–280):
  - `Corollary 3.3`: `multivariateGaussianShrinkageEstimator`, `corollary_3_3_repaired`.

## Formalization Notes

- In Corollary 3.3 (`main.tex:276–278`), the isotropic factor $d - 1$ is retained for an
  anisotropic covariance matrix $V$; replacing $d - 1$ by $\mathrm{tr}(V) - \lambda_{\max}$
  restores parts (a)–(c) (`corollary_3_3_repaired`). See `CorrelatedGaussianCounterexamples` for
  explicit refutations of parts (a), (b), and minimaxity.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory Set TauCeti
  TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2308_02641
/-! ### Section 3: Correlated Multivariate Gaussian Shrinkage (Corollary 3.3) -/

/-- Radial unit-vector shrinkage estimator `δ*_1(y) = y + (-(c / ‖y‖) • y)` on
`EuclideanSpace ℝ ι`. -/
@[expose] def multivariateGaussianShrinkageEstimator {ι : Type*} [Fintype ι] (c : ℝ)
    (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  y + (-(c / ‖y‖) • y)

/-- Unfolding formula for `multivariateGaussianShrinkageEstimator`. -/
theorem multivariateGaussianShrinkageEstimator_def {ι : Type*} [Fintype ι] (c : ℝ)
    (y : EuclideanSpace ℝ ι) :
    multivariateGaussianShrinkageEstimator c y = y + (-(c / ‖y‖) • y) := rfl

/-- Coordinatewise evaluation of `multivariateGaussianShrinkageEstimator`. -/
@[simp, grind =] theorem multivariateGaussianShrinkageEstimator_apply {ι : Type*} [Fintype ι]
    (c : ℝ) (y : EuclideanSpace ℝ ι) (i : ι) :
    multivariateGaussianShrinkageEstimator c y i = y i + -(c / ‖y‖) * y i := rfl

private lemma multivariateGaussian_eq_map_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosSemidef) :
    multivariateGaussian μ V = (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map
        (fun z ↦ (CFC.sqrt V).toEuclideanLin z + μ) := by
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one (CFC.sqrt V) μ
  rw [map_zero, zero_add, Matrix.mul_one, hV.sqrt_mul_transpose_sqrt] at hmap; exact hmap.symm

private lemma det_cfcSqrt_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) : (CFC.sqrt V).det ≠ 0 := by
  intro hdet; have hpos := hV.det_pos
  rw [← CFC.sqrt_mul_sqrt_self V hV.posSemidef.nonneg, Matrix.det_mul, hdet, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma toEuclideanLin_mul_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hAB : A * B = 1) (x : EuclideanSpace ℝ ι) :
    A.toEuclideanLin (B.toEuclideanLin x) = x := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hAB]; simp [Matrix.toLpLin_one]

private lemma ae_eval_pi {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) {p : ℝ → Prop} (hp : ∀ᵐ t ∂(μ i), p t) :
    ∀ᵐ x : ι → ℝ ∂(Measure.pi μ), p (x i) := by
  classical
  have heq : (Measure.pi μ).map (Function.eval i) = μ i := by simp [Measure.pi_map_eval μ i]
  rw [← heq] at hp
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hp

private lemma ae_ne_const_multivariateGaussian_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (v₀ : EuclideanSpace ℝ ι) :
    ∀ᵐ z ∂(multivariateGaussian 0 (1 : Matrix ι ι ℝ)), z ≠ v₀ := by
  rw [multivariateGaussian_one_eq_map_pi]; simp only [PiLp.zero_apply]
  refine (ae_map_iff (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).measurable.aemeasurable
    (measurableSet_singleton v₀).compl).mpr ?_
  inhabit ι
  have hsing : ∀ᵐ t ∂(gaussianReal 0 1), t ≠ v₀ default := by
    rw [ae_iff, show {t : ℝ | ¬t ≠ v₀ default} = {v₀ default} by ext t; simp]
    let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton _
  filter_upwards [ae_eval_pi (fun _ : ι ↦ gaussianReal 0 1) default hsing] with x hx heq
  exact hx (congrFun (congrArg WithLp.ofLp heq) default)

private lemma ae_ne_zero_multivariateGaussian_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    ∀ᵐ y ∂(multivariateGaussian μ V), y ≠ 0 := by
  rw [multivariateGaussian_eq_map_sqrt μ hV.posSemidef]
  refine (ae_map_iff (by fun_prop : Measurable _).aemeasurable
    (measurableSet_singleton (0 : EuclideanSpace ℝ ι)).compl).mpr ?_
  let A : Matrix ι ι ℝ := CFC.sqrt V
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (det_cfcSqrt_ne_zero hV).isUnit
  filter_upwards [ae_ne_const_multivariateGaussian_one (-(A⁻¹.toEuclideanLin μ))] with z hz hzero
  apply hz
  calc z = A⁻¹.toEuclideanLin (A.toEuclideanLin z) := (toEuclideanLin_mul_cancel hinvA z).symm
    _ = A⁻¹.toEuclideanLin (-μ) := by rw [eq_neg_of_add_eq_zero_left hzero]
    _ = -(A⁻¹.toEuclideanLin μ) := map_neg _ _

private lemma integral_sum_add_perturbation_sub_sq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] (X θ : α → ι → ℝ) (g : α → ι → ℝ)
    {c : ℝ} (hgnorm : ∀ᵐ x ∂μ, ∑ i : ι, g x i ^ 2 = c ^ 2)
    (hX : Integrable (fun x ↦ ∑ i : ι, (X x i - θ x i) ^ 2) μ)
    (hcross : Integrable (fun x ↦ ∑ i : ι, (X x i - θ x i) * g x i) μ) :
    ∫ x, ∑ i : ι, (X x i + g x i - θ x i) ^ 2 ∂μ =
      (∫ x, ∑ i : ι, (X x i - θ x i) ^ 2 ∂μ) + c ^ 2 +
        2 * ∫ x, ∑ i : ι, (X x i - θ x i) * g x i ∂μ := by
  have hexp : ∀ᵐ x ∂μ, ∑ i : ι, (X x i + g x i - θ x i) ^ 2 =
      ((∑ i : ι, (X x i - θ x i) ^ 2) + 2 * (∑ i : ι, (X x i - θ x i) * g x i)) + c ^ 2 := by
    filter_upwards [hgnorm] with x hx
    calc ∑ i : ι, (X x i + g x i - θ x i) ^ 2
        = ∑ i : ι, ((X x i - θ x i) ^ 2 + 2 * ((X x i - θ x i) * g x i) + g x i ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((∑ i : ι, (X x i - θ x i) ^ 2) + 2 * (∑ i : ι, (X x i - θ x i) * g x i)) +
            ∑ i : ι, g x i ^ 2 := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hx]
  have h12 : Integrable (fun x ↦ (∑ i : ι, (X x i - θ x i) ^ 2) +
      2 * (∑ i : ι, (X x i - θ x i) * g x i)) μ := hX.add (hcross.const_mul 2)
  rw [integral_congr_ae hexp, integral_add h12 (integrable_const (c ^ 2)),
    integral_add hX (hcross.const_mul 2), integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]; ring

private lemma tendsto_integral_div_sqrt_sq_add_inv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f R : α → ℝ} (hf_meas : ∀ n : ℕ, AEStronglyMeasurable
      (fun x ↦ f x / Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹)) μ)
    (hR_nonneg : ∀ x, 0 ≤ R x) (hR_pos : ∀ᵐ x ∂μ, 0 < R x)
    {dom : α → ℝ} (hdom_int : Integrable dom μ)
    (hdom_bound : ∀ᵐ x ∂μ, |f x| ≤ dom x * R x) :
    Tendsto (fun n : ℕ ↦ ∫ x, f x / Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹) ∂μ) atTop
      (𝓝 (∫ x, f x / R x ∂μ)) := by
  have heps : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine tendsto_integral_of_dominated_convergence dom hf_meas hdom_int (fun n ↦ ?_) ?_
  · filter_upwards [hR_pos, hdom_bound] with x hRp hfb
    have hs_pos : 0 < Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹) := Real.sqrt_pos.mpr (by positivity)
    have hden : R x ≤ Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹) :=
      (Real.sqrt_sq (hR_nonneg x)).symm.le.trans
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs_pos]
    exact ((div_le_div_of_nonneg_right hfb hs_pos.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hfb) hRp hden)).trans_eq
      (by field_simp [hRp.ne'])
  · filter_upwards [hR_pos] with x hRp
    have hden : Tendsto (fun n : ℕ ↦ Real.sqrt (R x ^ 2 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (R x)) := by
      simpa [Real.sqrt_sq (hR_nonneg x)] using
        (tendsto_const_nhds.add heps : Tendsto (fun n : ℕ ↦ R x ^ 2 + ((n : ℝ) + 1)⁻¹) _ _).sqrt
    exact tendsto_const_nhds.div hden hRp.ne'

private lemma fderiv_coord_div_sqrt_norm_sq_add_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) {ε : ℝ} (hε : 0 < ε) (y : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ z i / Real.sqrt (‖z‖ ^ 2 + ε)) y
        (EuclideanSpace.single j 1) =
      (if i = j then (1 : ℝ) else 0) / Real.sqrt (‖y‖ ^ 2 + ε) -
        y i * y j / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3 := by
  have hd_pos : 0 < ‖y‖ ^ 2 + ε := by positivity
  have hs_pos : 0 < Real.sqrt (‖y‖ ^ 2 + ε) := Real.sqrt_pos.mpr hd_pos
  have hsqrt : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ Real.sqrt (‖z‖ ^ 2 + ε))
      ((2 * Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ • (2 • innerSL ℝ y)) y :=
    (by simpa [one_div] using Real.hasDerivAt_sqrt hd_pos.ne' :
      HasDerivAt Real.sqrt (2 * Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ (‖y‖ ^ 2 + ε)).comp_hasFDerivAt y
        ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const ε)
  have hf : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ z i / Real.sqrt (‖z‖ ^ 2 + ε))
      (EuclideanSpace.proj (𝕜 := ℝ) i y • (-((Real.sqrt (‖y‖ ^ 2 + ε)) ^ 2)⁻¹ •
            ((2 * Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ • (2 • innerSL ℝ y))) +
        (Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) y := by
    rw [show (fun z : EuclideanSpace ℝ ι ↦ z i / Real.sqrt (‖z‖ ^ 2 + ε)) =
        fun z ↦ EuclideanSpace.proj (𝕜 := ℝ) i z * (Real.sqrt (‖z‖ ^ 2 + ε))⁻¹ from
      funext fun z ↦ by simp [div_eq_mul_inv]]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.mul
      ((hasDerivAt_inv hs_pos.ne').comp_hasFDerivAt y hsqrt)
  rw [hf.fderiv]; simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, PiLp.single_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  split_ifs with hij <;> field_simp [hs_pos.ne'] <;> ring

private lemma abs_coord_div_sqrt_norm_sq_add_le {ι : Type*} [Fintype ι] (i : ι) {ε : ℝ}
    (hε : 0 < ε) (y : EuclideanSpace ℝ ι) :
    |y i / Real.sqrt (‖y‖ ^ 2 + ε)| ≤ 1 := by
  have hs_pos : 0 < Real.sqrt (‖y‖ ^ 2 + ε) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hs_pos, div_le_one hs_pos]
  calc |y i| ≤ ‖y‖ := PiLp.norm_apply_le y i
    _ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y)).symm
    _ ≤ Real.sqrt (‖y‖ ^ 2 + ε) := Real.sqrt_le_sqrt (le_add_of_nonneg_right hε.le)

private lemma abs_fderiv_coord_div_sqrt_norm_sq_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) {ε : ℝ} (hε : 0 < ε) (y : EuclideanSpace ℝ ι) :
    |fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ z i / Real.sqrt (‖z‖ ^ 2 + ε)) y
        (EuclideanSpace.single j 1)| ≤ 2 / Real.sqrt ε := by
  rw [fderiv_coord_div_sqrt_norm_sq_add_single i j hε y]
  have hs_pos : 0 < Real.sqrt (‖y‖ ^ 2 + ε) := Real.sqrt_pos.mpr (by positivity)
  have hs_ge : Real.sqrt ε ≤ Real.sqrt (‖y‖ ^ 2 + ε) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hyi : |y i| ≤ Real.sqrt (‖y‖ ^ 2 + ε) := by
    have h := abs_coord_div_sqrt_norm_sq_add_le i hε y
    rwa [abs_div, abs_of_pos hs_pos, div_le_one hs_pos] at h
  have hyj : |y j| ≤ Real.sqrt (‖y‖ ^ 2 + ε) := by
    have h := abs_coord_div_sqrt_norm_sq_add_le j hε y
    rwa [abs_div, abs_of_pos hs_pos, div_le_one hs_pos] at h
  have h1 : |(if i = j then (1 : ℝ) else 0) / Real.sqrt (‖y‖ ^ 2 + ε)| ≤ (Real.sqrt ε)⁻¹ := by
    rw [abs_div, abs_of_pos hs_pos]
    exact (div_le_div_of_nonneg_right (by split_ifs <;> norm_num) hs_pos.le).trans
      ((one_div _).le.trans (inv_anti₀ (Real.sqrt_pos.mpr hε) hs_ge))
  have h2 : |y i * y j / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3| ≤ (Real.sqrt ε)⁻¹ := by
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hs_pos 3)]
    have hnum : |y i| * |y j| ≤ (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 2 := by
      rw [sq]; exact mul_le_mul hyi hyj (abs_nonneg _) hs_pos.le
    calc |y i| * |y j| / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3
        ≤ (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 2 / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3 :=
          div_le_div_of_nonneg_right hnum (pow_nonneg hs_pos.le 3)
      _ = (Real.sqrt (‖y‖ ^ 2 + ε))⁻¹ := by field_simp [hs_pos.ne']
      _ ≤ (Real.sqrt ε)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hε) hs_ge
  calc |(if i = j then (1 : ℝ) else 0) / Real.sqrt (‖y‖ ^ 2 + ε) -
        y i * y j / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3|
      ≤ (Real.sqrt ε)⁻¹ + (Real.sqrt ε)⁻¹ := (abs_sub _ _).trans (add_le_add h1 h2)
    _ = 2 / Real.sqrt ε := by ring

private lemma integral_norm_add_radial_sub_sq_le_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι) (μ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ}
    (hV : V.PosDef) {c lmax : ℝ} (hc : 0 ≤ c)
    (hlmax : ∀ y : EuclideanSpace ℝ ι, inner ℝ y (V.toEuclideanLin y) ≤ lmax * ‖y‖ ^ 2) :
    ∫ y, ‖y + (-(c / ‖y‖) • y) - μ‖ ^ 2 ∂(multivariateGaussian μ V) ≤ V.trace + c ^ 2 -
        2 * c * (V.trace - lmax) * ∫ y, ‖y‖⁻¹ ∂(multivariateGaussian μ V) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let γ := multivariateGaussian μ V
  let Vop := V.toEuclideanLin.toContinuousLinearMap
  have heq_n (n : ℕ) :
      (∫ y, ∑ i : ι, (y i - μ i) * (y i / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ∂γ) =
      ∫ y, (V.trace / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) -
        inner ℝ y (V.toEuclideanLin y) / (Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ^ 3) ∂γ := by
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε : 0 < ε := by positivity
    let g_ε : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ (Real.sqrt (‖z‖ ^ 2 + ε))⁻¹ • z
    have hsq_diff : Differentiable ℝ (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2 + ε) :=
      fun z ↦ ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const ε).differentiableAt
    have hg_ε : Differentiable ℝ g_ε := ((hsq_diff.sqrt (fun _ ↦ by positivity)).inv
        (fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')).smul differentiable_id
    have hfn (i : ι) : (fun z : EuclideanSpace ℝ ι ↦ g_ε z i) =
        fun z ↦ z i / Real.sqrt (‖z‖ ^ 2 + ε) := funext fun z ↦ by simp [g_ε, div_eq_inv_mul]
    have hFi (i : ι) : Integrable
        (fun y : EuclideanSpace ℝ ι ↦ (y i - μ i) * (y i / Real.sqrt (‖y‖ ^ 2 + ε))) γ := by
      refine ((((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp IsGaussian.integrable_id).sub
          (integrable_const (μ i))).abs.mul_const 1).mono'
        ((by fun_prop (disch := intro _; positivity) : Continuous _).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_coord_div_sqrt_norm_sq_add_le i hε y) (abs_nonneg _)
    have hGi (i : ι) : Integrable (fun y : EuclideanSpace ℝ ι ↦ ∑ j, V i j *
        ((if i = j then (1 : ℝ) else 0) / Real.sqrt (‖y‖ ^ 2 + ε) -
          y i * y j / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3)) γ :=
      integrable_finsetSum Finset.univ fun j _ ↦ (Integrable.of_bound
          ((by fun_prop (disch := intro _; positivity) : Continuous _).aestronglyMeasurable)
          (2 / Real.sqrt ε) (ae_of_all _ fun z ↦ by
            simpa [Real.norm_eq_abs, fderiv_coord_div_sqrt_norm_sq_add_single i j hε z] using
              abs_fderiv_coord_div_sqrt_norm_sq_add_le i j hε z)).const_mul (V i j)
    calc (∫ y, ∑ i : ι, (y i - μ i) * (y i / Real.sqrt (‖y‖ ^ 2 + ε)) ∂γ)
        = ∑ i : ι, ∫ y, (y i - μ i) * (y i / Real.sqrt (‖y‖ ^ 2 + ε)) ∂γ :=
          integral_finsetSum Finset.univ (fun i _ ↦ hFi i)
      _ = ∑ i : ι, ∫ y, ∑ j, V i j *
            ((if i = j then (1 : ℝ) else 0) / Real.sqrt (‖y‖ ^ 2 + ε) -
              y i * y j / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3) ∂γ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hibp := integral_sub_mul_eq_integral_fderiv_multivariateGaussian_cov_of_bound
            μ hV.posSemidef g_ε i i hg_ε (A := 1) (B := 2 / Real.sqrt ε)
            (fun y ↦ by simpa [g_ε, div_eq_inv_mul] using abs_coord_div_sqrt_norm_sq_add_le i hε y)
            (fun j y ↦ by rw [hfn]; exact abs_fderiv_coord_div_sqrt_norm_sq_add_le i j hε y)
          refine (by simpa [γ, g_ε, div_eq_inv_mul] using hibp :
              ∫ y, (y i - μ i) * (y i / Real.sqrt (‖y‖ ^ 2 + ε)) ∂γ =
                ∫ y, ∑ j, V i j * fderiv ℝ (fun z ↦ g_ε z i) y (EuclideanSpace.single j 1) ∂γ).trans
            (integral_congr_ae (ae_of_all _ fun y ↦ Finset.sum_congr rfl fun j _ ↦ ?_))
          rw [hfn, fderiv_coord_div_sqrt_norm_sq_add_single i j hε y]
      _ = ∫ y, ∑ i : ι, ∑ j, V i j *
            ((if i = j then (1 : ℝ) else 0) / Real.sqrt (‖y‖ ^ 2 + ε) -
              y i * y j / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3) ∂γ :=
          (integral_finsetSum Finset.univ (fun i _ ↦ hGi i)).symm
      _ = ∫ y, (V.trace / Real.sqrt (‖y‖ ^ 2 + ε) -
            inner ℝ y (V.toEuclideanLin y) / (Real.sqrt (‖y‖ ^ 2 + ε)) ^ 3) ∂γ := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only [ε]
          have htr : (∑ i : ι, ∑ j : ι, V i j *
              ((if i = j then (1 : ℝ) else 0) / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹))) =
              V.trace / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) := by
            simp only [ite_div, zero_div, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte, Matrix.trace, Matrix.diag, mul_one_div, ← Finset.sum_div]
          have hquad : (∑ i : ι, ∑ j : ι, V i j *
              (y i * y j / (Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ^ 3)) =
              inner ℝ y (V.toEuclideanLin y) / (Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ^ 3 := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
              Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_mul, Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [htr, hquad]
  have hdiff_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y - μ‖) γ :=
    (IsGaussian.memLp_two_id.sub (memLp_const μ)).norm.integrable one_le_two
  have hinv_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖⁻¹) γ :=
    integrable_inv_norm_multivariateGaussian hcard μ hV
  have hinner_div (y : EuclideanSpace ℝ ι) (r : ℝ) :
      ∑ i : ι, (y i - μ i) * (y i / r) = inner ℝ (y - μ) y / r := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hquad_bound (y : EuclideanSpace ℝ ι) : |inner ℝ y (V.toEuclideanLin y)| ≤ ‖Vop‖ * ‖y‖ ^ 2 :=
    (abs_real_inner_le_norm y (Vop y)).trans
      ((mul_le_mul_of_nonneg_left (Vop.le_opNorm y) (norm_nonneg y)).trans_eq (by ring))
  have hae_nz : ∀ᵐ y ∂γ, 0 < ‖y‖ := by
    filter_upwards [ae_ne_zero_multivariateGaussian_posDef μ hV] with y hy; exact
      norm_pos_iff.mpr hy
  have hquad_dom {r : ℝ} (y : EuclideanSpace ℝ ι) (hyn : 0 < ‖y‖) (hr : ‖y‖ ≤ r) :
      |inner ℝ y (V.toEuclideanLin y)| / r ^ 3 ≤ ‖Vop‖ * ‖y‖⁻¹ := by
    calc |inner ℝ y (V.toEuclideanLin y)| / r ^ 3 ≤ (‖Vop‖ * ‖y‖ ^ 2) / ‖y‖ ^ 3 :=
          (div_le_div_of_nonneg_right (hquad_bound y) (pow_nonneg (hyn.trans_le hr).le 3)).trans
            (div_le_div_of_nonneg_left (by positivity) (pow_pos hyn 3) (pow_le_pow_left₀ hyn.le
              hr 3))
      _ = ‖Vop‖ * ‖y‖⁻¹ := by field_simp [hyn.ne']
  have hrhs_int : Integrable (fun y : EuclideanSpace ℝ ι ↦
      V.trace / ‖y‖ - inner ℝ y (V.toEuclideanLin y) / ‖y‖ ^ 3) γ := by
    refine (by simpa [div_eq_mul_inv] using hinv_int.const_mul V.trace :
      Integrable (fun y ↦ V.trace / ‖y‖) γ).sub
      ((hinv_int.const_mul ‖Vop‖).mono' (by measurability : Measurable _).aestronglyMeasurable ?_)
    filter_upwards [hae_nz] with y hyn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hyn 3)]; exact hquad_dom y hyn le_rfl
  have htendF : Tendsto (fun n : ℕ ↦
      ∫ y, ∑ i : ι, (y i - μ i) * (y i / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ∂γ) atTop
      (𝓝 (∫ y, ∑ i : ι, (y i - μ i) * (y i / ‖y‖) ∂γ)) := by
    simpa [hinner_div] using tendsto_integral_div_sqrt_sq_add_inv γ
      (f := fun y ↦ inner ℝ (y - μ) y) (R := fun y ↦ ‖y‖)
      (fun n ↦ (by fun_prop (disch := intro _; positivity) : Continuous _).aestronglyMeasurable)
      (fun _ ↦ norm_nonneg _) hae_nz hdiff_int
      (ae_of_all _ fun y ↦ abs_real_inner_le_norm (y - μ) y)
  have htendG : Tendsto (fun n : ℕ ↦ ∫ y, (V.trace / Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) -
        inner ℝ y (V.toEuclideanLin y) / (Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ^ 3) ∂γ) atTop
      (𝓝 (∫ y, (V.trace / ‖y‖ - inner ℝ y (V.toEuclideanLin y) / ‖y‖ ^ 3) ∂γ)) := by
    have heps : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_integral_of_dominated_convergence (fun y ↦ (|V.trace| + ‖Vop‖) * ‖y‖⁻¹)
      (fun n ↦ (by fun_prop (disch := intro _; positivity) : Continuous _).aestronglyMeasurable)
      (hinv_int.const_mul _) (fun n ↦ ?_) ?_
    · filter_upwards [hae_nz] with y hyn
      have hden : ‖y‖ ≤ Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) :=
        (Real.sqrt_sq (norm_nonneg y)).symm.le.trans
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity)))
      rw [Real.norm_eq_abs]; refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity)), abs_div,
        abs_of_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3), div_eq_mul_inv, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ hyn hden) (abs_nonneg _))
        (hquad_dom y hyn hden)
    · filter_upwards [hae_nz] with y hyn
      have hden : Tendsto (fun n : ℕ ↦ Real.sqrt (‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 ‖y‖) := by
        simpa [Real.sqrt_sq (norm_nonneg y)] using
          (tendsto_const_nhds.add heps : Tendsto (fun n : ℕ ↦ ‖y‖ ^ 2 + ((n : ℝ) + 1)⁻¹) _ _).sqrt
      exact (tendsto_const_nhds.div hden hyn.ne').sub
        (tendsto_const_nhds.div (hden.pow 3) (pow_ne_zero 3 hyn.ne'))
  have hcross_eq := tendsto_nhds_unique htendF (htendG.congr fun n ↦ (heq_n n).symm)
  have hml_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, (y i - μ i) ^ 2) γ := by
    simpa [EuclideanSpace.real_norm_sq_eq] using (memLp_two_iff_integrable_sq_norm
        (IsGaussian.memLp_two_id.sub (memLp_const μ)).aestronglyMeasurable).1
        (IsGaussian.memLp_two_id.sub (memLp_const μ))
  have hcross_int :
      Integrable (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, (y i - μ i) * (-(c / ‖y‖) * y i)) γ := by
    refine (hdiff_int.const_mul |c|).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]; by_cases hy : y = 0
    · simp only [hy, PiLp.zero_apply, norm_zero, div_zero, mul_zero, Finset.sum_const_zero,
        abs_zero]; exact mul_nonneg (abs_nonneg c) (norm_nonneg _)
    · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hrew : ∑ i : ι, (y i - μ i) * (-(c / ‖y‖) * y i) =
          (-c) * (inner ℝ (y - μ) y / ‖y‖) := by
        rw [← hinner_div y ‖y‖, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hrew, abs_mul, abs_neg, abs_div, abs_of_pos hyn, mul_div_assoc', div_le_iff₀ hyn]
      exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (y - μ) y) (abs_nonneg c)).trans_eq
        (by ring)
  have hexp := integral_sum_add_perturbation_sub_sq γ
    (fun y i ↦ y i) (fun _ i ↦ μ i) (fun y i ↦ -(c / ‖y‖) * y i) (c := c)
    (by
      filter_upwards [hae_nz] with y hyn
      simp_rw [mul_pow, neg_sq, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq y, div_pow]
      field_simp [hyn.ne'])
    hml_int hcross_int
  have hnorm_sum : (fun y : EuclideanSpace ℝ ι ↦ ‖y + (-(c / ‖y‖) • y) - μ‖ ^ 2) =
      fun y ↦ ∑ i : ι, (y i + -(c / ‖y‖) * y i - μ i) ^ 2 := by
    funext y; simp [EuclideanSpace.real_norm_sq_eq]
  have hml_sum : ∫ y, ∑ i : ι, (y i - μ i) ^ 2 ∂γ = V.trace := by
    simpa [EuclideanSpace.real_norm_sq_eq] using
      integral_norm_sub_sq_multivariateGaussian μ hV.posSemidef
  have hcross_neg : (∫ y, ∑ i : ι, (y i - μ i) * (-(c / ‖y‖) * y i) ∂γ) =
        -c * ∫ y, ∑ i : ι, (y i - μ i) * (y i / ‖y‖) ∂γ := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have hspec_ge : (V.trace - lmax) * ∫ y, ‖y‖⁻¹ ∂γ ≤
        ∫ y, (V.trace / ‖y‖ - inner ℝ y (V.toEuclideanLin y) / ‖y‖ ^ 3) ∂γ := by
    rw [← integral_const_mul]; refine integral_mono_ae (hinv_int.const_mul _) hrhs_int ?_
    filter_upwards [hae_nz] with y hyn
    have hquad : inner ℝ y (V.toEuclideanLin y) / ‖y‖ ^ 3 ≤ lmax * ‖y‖⁻¹ :=
      (div_le_div_of_nonneg_right (hlmax y) (pow_nonneg hyn.le 3)).trans_eq
        (by field_simp [hyn.ne'])
    have hdiv1 : V.trace / ‖y‖ = V.trace * ‖y‖⁻¹ := div_eq_mul_inv _ _; linarith
  have hrisk_eq : ∫ y, ‖y + (-(c / ‖y‖) • y) - μ‖ ^ 2 ∂γ = V.trace + c ^ 2 -
          2 * c * ∫ y, (V.trace / ‖y‖ - inner ℝ y (V.toEuclideanLin y) / ‖y‖ ^ 3) ∂γ := by
    rw [hnorm_sum, hexp, hml_sum, hcross_neg, hcross_eq]; ring
  rw [hrisk_eq]; nlinarith

/-- **Repaired Corollary 3.3**: for `X ~ N_d(θ, V)` with `2 ≤ Fintype.card ι`, positive-definite
`V`, and spectral upper bound `∀ y, inner ℝ y (V.toEuclideanLin y) ≤ lmax * ‖y‖ ^ 2`:
(a) for `0 ≤ c`,
    `E[‖δ*_1(X) - θ‖^2] ≤ tr V + c^2 - 2 c (tr V - lmax) E[‖X‖⁻¹]`;
(b) when `lmax < tr V` and `‖θ‖ ≤ τ` (`0 ≤ τ`), for every
    `0 < c < 2 * (tr V - lmax) * (τ + √(d * lmax))⁻¹`,
    `E[‖δ*_1(X) - θ‖^2] < tr V = E[‖X - θ‖^2]`;
(c) when `lmax < tr V` and `‖θ‖ ≤ τ` (`0 ≤ τ`), with
    `a_* = (τ + √(d * lmax))⁻¹` and `c_opt = (tr V - lmax) * a_*`, `c_opt` uniquely minimizes
    `c ↦ c^2 - 2 c (tr V - lmax) a_*` and achieves
    `E[‖δ*_1(X) - θ‖^2] ≤ tr V - ((tr V - lmax) * a_*)^2`. -/
theorem corollary_3_3_repaired {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (θ : EuclideanSpace ℝ ι) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    {lmax : ℝ} (hlmax : ∀ y : EuclideanSpace ℝ ι, inner ℝ y (V.toEuclideanLin y) ≤ lmax * ‖y‖ ^ 2) :
    (∀ {c : ℝ}, 0 ≤ c →
      ∫ y, ‖multivariateGaussianShrinkageEstimator c y - θ‖ ^ 2 ∂(multivariateGaussian θ V) ≤
        V.trace + c ^ 2 - 2 * c * (V.trace - lmax) *
          ∫ y, ‖y‖⁻¹ ∂(multivariateGaussian θ V)) ∧
    (∀ {τ c : ℝ}, lmax < V.trace → 0 ≤ τ → ‖θ‖ ≤ τ → 0 < c →
      c < 2 * (V.trace - lmax) * (τ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹ →
      ∫ y, ‖multivariateGaussianShrinkageEstimator c y - θ‖ ^ 2 ∂(multivariateGaussian θ V) <
        ∫ y, ‖y - θ‖ ^ 2 ∂(multivariateGaussian θ V)) ∧
    (∀ {τ : ℝ}, lmax < V.trace → 0 ≤ τ → ‖θ‖ ≤ τ →
      let a_star : ℝ := (τ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹
      let c_opt : ℝ := (V.trace - lmax) * a_star
      (∀ c : ℝ, c ≠ c_opt → c_opt ^ 2 - 2 * c_opt * (V.trace - lmax) * a_star <
        c ^ 2 - 2 * c * (V.trace - lmax) * a_star) ∧
      ∫ y, ‖multivariateGaussianShrinkageEstimator c_opt y - θ‖ ^ 2
        ∂(multivariateGaussian θ V) ≤ V.trace - c_opt ^ 2) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have htr_le : V.trace ≤ (Fintype.card ι : ℝ) * lmax := by
    have hdiag (i : ι) : V i i ≤ lmax := by
      have h1 := hlmax (EuclideanSpace.single i 1)
      have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      have hquad : inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (V.toEuclideanLin (EuclideanSpace.single i 1)) = V i i := by
        simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.single_apply]
      rw [hquad, hnorm, one_pow, mul_one] at h1; exact h1
    calc V.trace = ∑ i : ι, V i i := rfl
      _ ≤ ∑ _ : ι, lmax := Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = (Fintype.card ι : ℝ) * lmax := by simp
  have hd_pos : (0 : ℝ) < Fintype.card ι := by
    have : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard; linarith
  have hlmax_pos : 0 < lmax := by nlinarith [hV.trace_pos]
  have ha_bound {τ : ℝ} (hτ : 0 ≤ τ) (hθτ : ‖θ‖ ≤ τ) :
      0 < (τ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹ ∧
      (τ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹ ≤
        ∫ y : EuclideanSpace ℝ ι, ‖y‖⁻¹ ∂(multivariateGaussian θ V) := by
    have hsqrt_pos : 0 < Real.sqrt ((Fintype.card ι : ℝ) * lmax) :=
      Real.sqrt_pos.mpr (mul_pos hd_pos hlmax_pos)
    refine ⟨inv_pos.mpr (by linarith), ?_⟩
    exact (inv_anti₀ (by linarith [norm_nonneg θ]) (add_le_add_left hθτ _)).trans
      (integral_inv_norm_ge_inv_norm_add_sqrt_card_mul hcard θ hV htr_le)
  refine ⟨fun hc ↦ integral_norm_add_radial_sub_sq_le_multivariateGaussian hcard θ hV hc hlmax,
    fun {τ c} hgap hτ hθτ hc_pos hc_hi ↦ ?_, fun {τ} hgap hτ hθτ ↦ ?_⟩
  · obtain ⟨_, ha_le⟩ := ha_bound hτ hθτ
    have h1 := integral_norm_add_radial_sub_sq_le_multivariateGaussian hcard θ hV hc_pos.le hlmax
    simp_rw [multivariateGaussianShrinkageEstimator_def]
    rw [integral_norm_sub_sq_multivariateGaussian θ hV.posSemidef]
    have hgap_pos : 0 < V.trace - lmax := sub_pos.mpr hgap
    have hprod1 : c ^ 2 < 2 * c * (V.trace - lmax) *
        (τ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹ := by
      have := mul_lt_mul_of_pos_left hc_hi hc_pos
      nlinarith
    have hprod2 : 2 * c * (V.trace - lmax) *
        (τ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹ ≤
        2 * c * (V.trace - lmax) * ∫ y, ‖y‖⁻¹ ∂(multivariateGaussian θ V) :=
      mul_le_mul_of_nonneg_left ha_le (by positivity)
    linarith
  · dsimp only
    obtain ⟨ha_pos, ha_le⟩ := ha_bound hτ hθτ
    have hgap_pos : 0 < V.trace - lmax := sub_pos.mpr hgap
    have hc_nonneg : 0 ≤ (V.trace - lmax) * (τ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹ :=
      mul_nonneg hgap_pos.le ha_pos.le
    refine ⟨fun c hc ↦ ?_, ?_⟩
    · have hne_c : c - (V.trace - lmax) * (τ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹ ≠ 0 :=
        sub_ne_zero.mpr hc
      have hsq : 0 < (c - (V.trace - lmax) * (τ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹) ^ 2 :=
        sq_pos_of_ne_zero hne_c
      linarith [show c ^ 2 - 2 * c * (V.trace - lmax) *
          (τ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹ -
          (((V.trace - lmax) * (τ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹) ^ 2 -
            2 * ((V.trace - lmax) * (τ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹) *
              (V.trace - lmax) * (τ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹) =
          (c - (V.trace - lmax) * (τ + Real.sqrt ((Fintype.card ι : ℝ) * lmax))⁻¹) ^ 2 by ring]
    · have h1 := integral_norm_add_radial_sub_sq_le_multivariateGaussian hcard θ hV hc_nonneg hlmax
      simp_rw [multivariateGaussianShrinkageEstimator_def]
      nlinarith

end Papers.arxiv_2308_02641
