/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk A Lorenz, Felix Schneppe, Lionel
   Tondji, "Linearly convergent adjoint free solution of least squares problems by random
   descent", arXiv:2306.01946v2, https://arxiv.org/abs/2306.01946, DOI:
   https://doi.org/10.1088/1361-6420/ad08ed. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_01946/README.md.
-/

public import Papers.arxiv_2306_01946.RandomDescent.CoreConvergence
public import Papers.arxiv_2306_01946.Sampling.ContinuousLaws

import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Isotropic Preconditioner Sandwiches and Simultaneous Orthogonal Diagonalization

Formalization of Proposition `\label{prop:expectation-M-AMA}` and the spherical-normal
equivalence and simultaneous diagonalization steps of Lemma
`\label{lem:ev-estimates-M-normal-dist}` in Section 3.2 of `arXiv:2306.01946v2`:

1. **General unit-direction isotropic bounds (`\label{prop:expectation-M-AMA}`, Erratum 1)**:
   integrability of `rdPrecondMatrix` under finite measures and injectivity of `A.toEuclideanLin`,
   two-sided Loewner sandwich `(d * ‖A‖²)⁻¹ • I_d ≤ M ≤ (d * σ_min(A)²)⁻¹ • I_d`, and the
   congruence bounds on `A * M * Aᵀ` up to `d⁻¹ * κ • I_m` and `d⁻¹ * κ² • I_m` under
   `[IsUnitDirectionIsotropic μ]`, `[NeZero d]`, and `Function.Injective A.toEuclideanLin`.
2. **Spherical-vs-Gaussian zero-homogeneity and simultaneous diagonalization**:
   equality of expectations of positive `0`-homogeneous observables and of `rdPrecondMatrix` under
   `scaledSphereMeasure d` and `stdGaussian (EuclideanSpace ℝ (Fin d))`, and simultaneous
   diagonalization `M = U * diagonal mu * Uᵀ` whenever `Aᵀ * A = U * diagonal lam * Uᵀ` with
   `∀ j, 0 < lam j`.

## Main declarations

- **Isotropic Loewner sandwiches**: `integrable_rdPrecondMatrix_of_injective`,
  `rdPrecondMatrix_sandwich_of_isUnitDirectionIsotropic`,
  `mul_rdPrecondMatrix_transpose_sandwich_of_isUnitDirectionIsotropic`.
- **Zero-homogeneity & simultaneous diagonalization**:
  `integral_scaledSphereMeasure_eq_stdGaussian`,
  `rdPrecondMatrix_scaledSphereMeasure_eq_stdGaussian`,
  `integral_inner_sq_div_sum_scaledSphereMeasure_eq_stdGaussian`,
  `injective_of_diagonal_gram`, `rayleigh_stdGaussian_eq_pi`,
  `rdPrecondMatrix_stdGaussian_simultaneous_diag`.

## Source correspondence (`ip_article.tex`)

- `\label{prop:expectation-M-AMA}` (lines 774–784): `integrable_rdPrecondMatrix_of_injective`,
  `rdPrecondMatrix_sandwich_of_isUnitDirectionIsotropic`,
  `mul_rdPrecondMatrix_transpose_sandwich_of_isUnitDirectionIsotropic`.
- `\label{lem:ev-estimates-M-normal-dist}` (lines 798–849):
  `integral_scaledSphereMeasure_eq_stdGaussian`,
  `rdPrecondMatrix_scaledSphereMeasure_eq_stdGaussian`,
  `integral_inner_sq_div_sum_scaledSphereMeasure_eq_stdGaussian`,
  `rdPrecondMatrix_stdGaussian_simultaneous_diag`.

## Formalization Notes

- **Erratum 1** (`\label{prop:expectation-M-AMA}`, lines 774–784): requires
  `[IsUnitDirectionIsotropic μ]`, `[NeZero d]`, and `Function.Injective A.toEuclideanLin`, and
  repairs the dimension typo `I_d` to `(1 : Matrix (Fin m) (Fin m) ℝ)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Filter MeasureTheory Matrix Metric ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

section UnitDirectionIsotropicSandwich

private lemma div_toEuclideanLin_norm_sq_bound {m d : ℕ} [NeZero d]
    {A : Matrix (Fin m) (Fin d) ℝ} (hinj : Function.Injective A.toEuclideanLin)
    (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    |x i * x j / ‖A.toEuclideanLin x‖ ^ 2| ≤ (A.minSingularValue ^ 2)⁻¹ := by
  have hσ_pos : 0 < A.minSingularValue := A.minSingularValue_pos_iff.mpr ⟨inferInstance, hinj⟩
  have hσ_sq_pos : 0 < A.minSingularValue ^ 2 := sq_pos_of_pos hσ_pos
  by_cases hx : x = 0
  · simp [hx, hσ_sq_pos.le]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hAx_sq_ge : A.minSingularValue ^ 2 * ‖x‖ ^ 2 ≤ ‖A.toEuclideanLin x‖ ^ 2 :=
      A.sq_minSingularValue_mul_norm_sq_le x
    have hAx_pos : 0 < ‖A.toEuclideanLin x‖ ^ 2 :=
      lt_of_lt_of_le (mul_pos hσ_sq_pos (sq_pos_of_pos hx_pos)) hAx_sq_ge
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖A.toEuclideanLin x‖), div_le_iff₀ hAx_pos]
    calc |x i| * |x j|
        ≤ ‖x‖ * ‖x‖ := mul_le_mul
          (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
          (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j)
          (abs_nonneg _) hx_pos.le
      _ = (A.minSingularValue ^ 2)⁻¹ * (A.minSingularValue ^ 2 * ‖x‖ ^ 2) := by
          rw [← sq ‖x‖, ← mul_assoc, inv_mul_cancel₀ hσ_sq_pos.ne', one_mul]
      _ ≤ (A.minSingularValue ^ 2)⁻¹ * ‖A.toEuclideanLin x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hAx_sq_ge (inv_nonneg.mpr hσ_sq_pos.le)

/-- Under any finite measure `μ`, injectivity of `A.toEuclideanLin` guarantees integrability of
every entry `x i * x j / ‖A x‖²` of `rdPrecondMatrix A μ`. -/
theorem integrable_rdPrecondMatrix_of_injective {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hinj : Function.Injective A.toEuclideanLin) (i j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2) μ := by
  by_cases hd : d = 0
  · subst hd; exact Fin.elim0 i
  · let _ : NeZero d := ⟨hd⟩
    have hlin := A.toEuclideanLin.continuous_of_finiteDimensional
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        x i * x j / ‖A.toEuclideanLin x‖ ^ 2) := by fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable (A.minSingularValue ^ 2)⁻¹
      (Eventually.of_forall fun x ↦ ?_)
    simpa only [Real.norm_eq_abs] using div_toEuclideanLin_norm_sq_bound hinj i j x

/-- Unit-direction isotropic preconditioner Loewner sandwich: under `[NeZero d]`,
`[IsUnitDirectionIsotropic μ]`, and `hinj : Function.Injective A.toEuclideanLin`, `(d * ‖A‖²)⁻¹
• I_d ≤ rdPrecondMatrix A μ ≤ (d * σ_min(A)²)⁻¹ • I_d`. -/
theorem rdPrecondMatrix_sandwich_of_isUnitDirectionIsotropic {m d : ℕ} [NeZero d]
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsUnitDirectionIsotropic μ] (hinj : Function.Injective A.toEuclideanLin) :
    ((d : ℝ) * ‖A‖ ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ rdPrecondMatrix A μ ∧
      rdPrecondMatrix A μ ≤
        ((d : ℝ) * A.minSingularValue ^ 2)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hM_int := integrable_rdPrecondMatrix_of_injective A μ hinj
  have hM_sym : (rdPrecondMatrix A μ).IsSymm := isSymm_rdPrecondMatrix A μ
  have hσ_pos : 0 < A.minSingularValue := A.minSingularValue_pos_iff.mpr ⟨inferInstance, hinj⟩
  have hσ_sq_pos : 0 < A.minSingularValue ^ 2 := sq_pos_of_pos hσ_pos
  have hpt_lo (z x : EuclideanSpace ℝ (Fin d)) :
      (‖A‖ ^ 2)⁻¹ * (⟪z, x⟫_ℝ * ⟪z, x⟫_ℝ / ‖x‖ ^ 2) ≤
        ⟪z, x⟫_ℝ * ⟪z, x⟫_ℝ / ‖A.toEuclideanLin x‖ ^ 2 := by
    by_cases hx : x = 0
    · simp [hx]
    · have hAx_le : ‖A.toEuclideanLin x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec x) 2
      have hAx_pos : 0 < ‖A.toEuclideanLin x‖ ^ 2 :=
        lt_of_lt_of_le (mul_pos hσ_sq_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)))
          (A.sq_minSingularValue_mul_norm_sq_le x)
      have hmul := mul_le_mul_of_nonneg_left (inv_anti₀ hAx_pos hAx_le) (mul_self_nonneg ⟪z, x⟫_ℝ)
      exact (le_of_eq (by rw [mul_inv, div_eq_mul_inv]; ring)).trans
        (hmul.trans_eq (div_eq_mul_inv _ _).symm)
  have hpt_hi (z x : EuclideanSpace ℝ (Fin d)) :
      ⟪z, x⟫_ℝ * ⟪z, x⟫_ℝ / ‖A.toEuclideanLin x‖ ^ 2 ≤
        (A.minSingularValue ^ 2)⁻¹ * (⟪z, x⟫_ℝ * ⟪z, x⟫_ℝ / ‖x‖ ^ 2) := by
    by_cases hx : x = 0
    · simp [hx]
    · have hmul := mul_le_mul_of_nonneg_left
        (inv_anti₀ (mul_pos hσ_sq_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)))
          (A.sq_minSingularValue_mul_norm_sq_le x))
        (mul_self_nonneg ⟪z, x⟫_ℝ)
      exact (div_eq_mul_inv _ _).trans_le
        (hmul.trans_eq (by rw [mul_inv, div_eq_mul_inv]; ring))
  rw [smul_one_le_iff_le_inner hM_sym, le_smul_one_iff_inner_le hM_sym]
  refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · have hmono := integral_mono ((integrable_inner_mul_inner_div_norm_sq μ z z).const_mul _)
      (integrable_inner_mul_inner_div_toEuclideanLin_norm_sq A μ hM_int z z) (hpt_lo z)
    rw [integral_const_mul, integral_inner_mul_inner_div_norm_sq_eq μ z z,
      real_inner_self_eq_norm_sq, ← inner_rdPrecondMatrix_eq A μ hM_int z z] at hmono
    exact le_trans (le_of_eq (by rw [mul_inv]; ring)) hmono
  · have hmono := integral_mono
      (integrable_inner_mul_inner_div_toEuclideanLin_norm_sq A μ hM_int z z)
      ((integrable_inner_mul_inner_div_norm_sq μ z z).const_mul _) (hpt_hi z)
    rw [integral_const_mul, integral_inner_mul_inner_div_norm_sq_eq μ z z,
      real_inner_self_eq_norm_sq, ← inner_rdPrecondMatrix_eq A μ hM_int z z] at hmono
    exact hmono.trans_eq (by rw [mul_inv]; ring)

/-- Transformed preconditioner `A * M * Aᵀ` Loewner sandwich: congruence Loewner bounds for the `m ×
m` matrix `A * rdPrecondMatrix A μ * Aᵀ` (replacing `I_d` in the source with `I_m` and supplying
both the sharp `d⁻¹ * κ • I_m` bound and the source's `d⁻¹ * κ² • I_m` bound). -/
theorem mul_rdPrecondMatrix_transpose_sandwich_of_isUnitDirectionIsotropic {m d : ℕ} [NeZero d]
    (A : Matrix (Fin m) (Fin d) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsUnitDirectionIsotropic μ] (hinj : Function.Injective A.toEuclideanLin) :
    ((d : ℝ) * ‖A‖ ^ 2)⁻¹ • (A * Aᵀ) ≤ A * rdPrecondMatrix A μ * Aᵀ ∧
      A * rdPrecondMatrix A μ * Aᵀ ≤ ((d : ℝ) * A.minSingularValue ^ 2)⁻¹ • (A * Aᵀ) ∧
      A * rdPrecondMatrix A μ * Aᵀ ≤
        ((d : ℝ)⁻¹ * (‖A‖ ^ 2 / A.minSingularValue ^ 2)) • (1 : Matrix (Fin m) (Fin m) ℝ) ∧
      A * rdPrecondMatrix A μ * Aᵀ ≤
        ((d : ℝ)⁻¹ * (‖A‖ ^ 2 / A.minSingularValue ^ 2) ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  obtain ⟨hlo, hhi⟩ := rdPrecondMatrix_sandwich_of_isUnitDirectionIsotropic A μ hinj
  obtain ⟨h1, h2, h3⟩ := mul_transpose_sandwich_of_smul_one_le A hlo hhi (by positivity)
  rw [show ((d : ℝ) * A.minSingularValue ^ 2)⁻¹ * ‖A‖ ^ 2 =
      (d : ℝ)⁻¹ * (‖A‖ ^ 2 / A.minSingularValue ^ 2) from by rw [mul_inv, div_eq_mul_inv]; ring]
    at h3
  have hσ_pos : 0 < A.minSingularValue := A.minSingularValue_pos_iff.mpr ⟨inferInstance, hinj⟩
  have hκ_ge_one : 1 ≤ ‖A‖ ^ 2 / A.minSingularValue ^ 2 :=
    (one_le_div (sq_pos_of_pos hσ_pos)).mpr
      (pow_le_pow_left₀ A.minSingularValue_nonneg A.minSingularValue_le_opNorm 2)
  have hκ_sq : (d : ℝ)⁻¹ * (‖A‖ ^ 2 / A.minSingularValue ^ 2) ≤
      (d : ℝ)⁻¹ * (‖A‖ ^ 2 / A.minSingularValue ^ 2) ^ 2 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hκ_ge_one (by norm_num)) (by positivity)
  have h4 : ((d : ℝ)⁻¹ * (‖A‖ ^ 2 / A.minSingularValue ^ 2)) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤
      ((d : ℝ)⁻¹ * (‖A‖ ^ 2 / A.minSingularValue ^ 2) ^ 2) •
        (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact PosSemidef.one.smul (sub_nonneg.mpr hκ_sq)
  exact ⟨h1, h2, h3, h3.trans h4⟩

end UnitDirectionIsotropicSandwich

section NormalAndSphereDiag

private lemma ae_ne_zero_stdGaussian (d : ℕ) [NeZero d] :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin d)), x ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hzero : stdGaussian (EuclideanSpace ℝ (Fin d)) {0} = 0 := by
    rw [stdGaussian_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0)]
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))) {0} = 0 := by simp
    simp [hvol]
  rw [ae_iff]
  simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using hzero

private lemma ae_ne_zero_scaledSphereMeasure (d : ℕ) [NeZero d] :
    ∀ᵐ x ∂scaledSphereMeasure d, x ≠ 0 := by
  filter_upwards [ae_norm_sq_scaledSphereMeasure d] with x hx h0
  simp [h0] at hx
  exact (Nat.cast_ne_zero.mpr (NeZero.ne d)) hx.symm

private lemma integral_eq_uniformSphere_of_hom {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hae : ∀ᵐ x ∂ν, x ≠ 0)
    (e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hmap : ν.map (sphereDirection e) = uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_hom : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin d)), 0 < c → f (c • x) = f x) :
    (Integrable f ν ↔
      Integrable
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ f (u : EuclideanSpace ℝ (Fin d)))
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))) ∧
    ∫ x, f x ∂ν =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f (u : EuclideanSpace ℝ (Fin d))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have hcongr : f =ᵐ[ν] fun x ↦ f (sphereDirection e x : EuclideanSpace ℝ (Fin d)) := by
    filter_upwards [hae] with x hx
    rw [coe_sphereDirection_of_ne_zero e hx, NormedSpace.normalize]
    exact (hf_hom ‖x‖⁻¹ x (inv_pos.mpr (norm_pos_iff.mpr hx))).symm
  have hg : AEStronglyMeasurable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ f (u : EuclideanSpace ℝ (Fin d)))
      (ν.map (sphereDirection e)) :=
    (hf_meas.comp continuous_subtype_val.measurable).aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · rw [integrable_congr hcongr, ← hmap]
    exact (integrable_map_measure hg (measurable_sphereDirection e).aemeasurable).symm
  · rw [integral_congr_ae hcongr,
      ← integral_map (f := fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        f (u : EuclideanSpace ℝ (Fin d))) (measurable_sphereDirection e).aemeasurable hg, hmap]

/-- Any measurable `0`-homogeneous observable `f : EuclideanSpace ℝ (Fin d) → ℝ` integrable under
`stdGaussian (EuclideanSpace ℝ (Fin d))` is integrable under `scaledSphereMeasure d` with the same
expectation. -/
theorem integral_scaledSphereMeasure_eq_stdGaussian {d : ℕ} [NeZero d]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_hom : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin d)), 0 < c → f (c • x) = f x)
    (hf_int : Integrable f (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    Integrable f (scaledSphereMeasure d) ∧
      ∫ x, f x ∂scaledSphereMeasure d =
        ∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  let e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single (⟨0, NeZero.pos d⟩ : Fin d) (1 : ℝ),
      mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have h1 := integral_eq_uniformSphere_of_hom (ae_ne_zero_scaledSphereMeasure d) e
    (scaledSphereMeasure_map_sphereDirection d e) hf_meas hf_hom
  have h2 := integral_eq_uniformSphere_of_hom (ae_ne_zero_stdGaussian d) e
    (stdGaussian_map_sphereDirection e) hf_meas hf_hom
  exact ⟨h1.1.mpr (h2.1.mp hf_int), h1.2.trans h2.2.symm⟩

/-- For `[NeZero d]`, when `rdPrecondMatrix A (stdGaussian _)` exists entrywise (`hM_int`),
`rdPrecondMatrix A (scaledSphereMeasure d)` also exists entrywise and equals it. -/
theorem rdPrecondMatrix_scaledSphereMeasure_eq_stdGaussian {m d : ℕ} [NeZero d]
    (A : Matrix (Fin m) (Fin d) ℝ)
    (hM_int : ∀ i j : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    (∀ i j : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        x i * x j / ‖A.toEuclideanLin x‖ ^ 2) (scaledSphereMeasure d)) ∧
      rdPrecondMatrix A (scaledSphereMeasure d) =
        rdPrecondMatrix A (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hlin := A.toEuclideanLin.continuous_of_finiteDimensional
  have hm (i j : Fin d) : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      x i * x j / ‖A.toEuclideanLin x‖ ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).measurable.div (hlin.norm.pow 2).measurable
  have hres (i j : Fin d) := integral_scaledSphereMeasure_eq_stdGaussian
    (d := d) (f := fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖A.toEuclideanLin x‖ ^ 2)
    (hm i j) (fun c x hc ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, map_smul, norm_smul,
        Real.norm_of_nonneg hc.le, mul_pow]
      rw [show c * x i * (c * x j) = c ^ 2 * (x i * x j) by ring,
        mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]) (hM_int i j)
  exact ⟨fun i j ↦ (hres i j).1, by
    ext i j; rw [rdPrecondMatrix_apply, rdPrecondMatrix_apply]; exact (hres i j).2⟩

/-- For `[NeZero d]`, when the directional Rayleigh ratio is integrable under `stdGaussian`, it is
integrable under `scaledSphereMeasure d` with the exact same expectation. -/
theorem integral_inner_sq_div_sum_scaledSphereMeasure_eq_stdGaussian {d : ℕ} [NeZero d]
    (u : Fin d → EuclideanSpace ℝ (Fin d)) (lam : Fin d → ℝ) (i : Fin d)
    (h_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ⟪u i, x⟫_ℝ ^ 2 / (∑ j : Fin d, lam j * ⟪u j, x⟫_ℝ ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ⟪u i, x⟫_ℝ ^ 2 / (∑ j : Fin d, lam j * ⟪u j, x⟫_ℝ ^ 2)) (scaledSphereMeasure d) ∧
      ∫ x : EuclideanSpace ℝ (Fin d),
          ⟪u i, x⟫_ℝ ^ 2 / (∑ j : Fin d, lam j * ⟪u j, x⟫_ℝ ^ 2) ∂scaledSphereMeasure d =
        ∫ x : EuclideanSpace ℝ (Fin d),
          ⟪u i, x⟫_ℝ ^ 2 / (∑ j : Fin d, lam j * ⟪u j, x⟫_ℝ ^ 2)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ⟪u i, x⟫_ℝ ^ 2 / (∑ j : Fin d, lam j * ⟪u j, x⟫_ℝ ^ 2)) :=
    (((continuous_const.inner continuous_id).pow 2).measurable).div
      (Finset.measurable_sum _ fun j _ ↦
        ((continuous_const.inner continuous_id).pow 2).measurable.const_mul _)
  refine integral_scaledSphereMeasure_eq_stdGaussian hm (fun c x hc ↦ ?_) h_int
  simp only [inner_smul_right, mul_pow]
  have hsum : ∑ j : Fin d, lam j * (c ^ 2 * ⟪u j, x⟫_ℝ ^ 2) =
      c ^ 2 * ∑ j : Fin d, lam j * ⟪u j, x⟫_ℝ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne')]

private def orthogonalColIsometryEquiv {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := Uᵀ.toEuclideanLin
  invFun := U.toEuclideanLin
  left_inv x := WithLp.ofLp_injective 2 <| by
    change U *ᵥ (Uᵀ *ᵥ x.ofLp) = x.ofLp
    rw [mulVec_mulVec, (mem_orthogonalGroup_iff (Fin d) ℝ).mp hU, one_mulVec]
  right_inv x := WithLp.ofLp_injective 2 <| by
    change Uᵀ *ᵥ (U *ᵥ x.ofLp) = x.ofLp
    rw [mulVec_mulVec, (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU, one_mulVec]
  map_add' x y := map_add _ x y
  map_smul' c x := map_smul _ c x
  norm_map' x := by
    have hUUT : U * Uᵀ = 1 := (mem_orthogonalGroup_iff (Fin d) ℝ).mp hU
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hdot (v : EuclideanSpace ℝ (Fin d)) : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hdot, hdot]
    change (Uᵀ *ᵥ x.ofLp) ⬝ᵥ (Uᵀ *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp
    nth_rw 1 [mulVec_transpose]
    rw [← dotProduct_mulVec, mulVec_mulVec, hUUT, one_mulVec]

private lemma orthogonalColIsometryEquiv_apply_eq_inner {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (orthogonalColIsometryEquiv hU x) i = ⟪WithLp.toLp 2 (U.col i), x⟫_ℝ := by
  change (Uᵀ *ᵥ x.ofLp) i = _
  rw [mulVec_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]

private lemma norm_toEuclideanLin_sq_of_diagonal_gram {m d : ℕ}
    {A : Matrix (Fin m) (Fin d) ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ orthogonalGroup (Fin d) ℝ) {lam : Fin d → ℝ}
    (hATA : Aᵀ * A = U * diagonal lam * Uᵀ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖A.toEuclideanLin x‖ ^ 2 = ∑ j : Fin d, lam j * ⟪WithLp.toLp 2 (U.col j), x⟫_ℝ ^ 2 := by
  have hnorm_sq : ∀ {n : ℕ} (v : EuclideanSpace ℝ (Fin n)),
      ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hnorm_sq (A.toEuclideanLin x)]
  change (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) = _
  have h1 : (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (Aᵀ * A) *ᵥ x.ofLp := by
    nth_rw 1 [← vecMul_transpose]
    rw [← dotProduct_mulVec, mulVec_mulVec]
  rw [h1, hATA, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (Uᵀ *ᵥ x.ofLp) j = (orthogonalColIsometryEquiv hU x) j from rfl,
    orthogonalColIsometryEquiv_apply_eq_inner hU x j]
  ring

/-- If `Aᵀ * A = U * diagonal lam * Uᵀ` with `U` orthogonal and `∀ j, 0 < lam j`, then
`A.toEuclideanLin` is injective. -/
theorem injective_of_diagonal_gram {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ orthogonalGroup (Fin d) ℝ)
    {lam : Fin d → ℝ} (hlam : ∀ j : Fin d, 0 < lam j)
    (hATA : Aᵀ * A = U * diagonal lam * Uᵀ) :
    Function.Injective A.toEuclideanLin := by
  rw [← posDef_transpose_mul_self_iff_injective, hATA]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [isHermitian_iff_isSymm, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
      diagonal_transpose, Matrix.mul_assoc]
  · have hUx : Uᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      have hmul := congrArg (fun v ↦ U *ᵥ v) h0
      rwa [mulVec_mulVec, (mem_orthogonalGroup_iff (Fin d) ℝ).mp hU, one_mulVec,
        mulVec_zero] at hmul
    have hquad : x ⬝ᵥ (U * diagonal lam * Uᵀ) *ᵥ x =
        (Uᵀ *ᵥ x) ⬝ᵥ diagonal lam *ᵥ (Uᵀ *ᵥ x) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    rw [star_trivial, hquad]
    simpa only [star_trivial] using (posDef_diagonal_iff.mpr hlam).dotProduct_mulVec_pos hUx

private lemma integral_comp_orthogonalCol_stdGaussian {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U ∈ orthogonalGroup (Fin d) ℝ)
    {g : (Fin d → ℝ) → ℝ} (hg : Measurable g) :
    ∫ x : EuclideanSpace ℝ (Fin d), g (fun i ↦ ⟪WithLp.toLp 2 (U.col i), x⟫_ℝ)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ z : Fin d → ℝ, g z ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let Φ := orthogonalColIsometryEquiv hU
  have hcoord (x : EuclideanSpace ℝ (Fin d)) :
      (fun i ↦ ⟪WithLp.toLp 2 (U.col i), x⟫_ℝ) = (Φ x).ofLp := by
    ext i; exact (orthogonalColIsometryEquiv_apply_eq_inner hU x i).symm
  simp_rw [hcoord]
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (Φ x).ofLp) =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := by
    change (stdGaussian (EuclideanSpace ℝ (Fin d))).map (WithLp.ofLp ∘ Φ) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map Φ,
      ← map_pi_eq_stdGaussian (ι := Fin d), Measure.map_map (by fun_prop) (by fun_prop)]
    have hid : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin d → ℝ) → (Fin d → ℝ)) = id := rfl
    rw [hid, Measure.map_id]
  rw [← integral_map (by fun_prop) hg.aestronglyMeasurable, hmap]

/-- Orthogonal change-of-variables reduction of the standard-Gaussian directional Rayleigh ratio to
product `gaussianReal 0 1` coordinates. -/
theorem rayleigh_stdGaussian_eq_pi {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ orthogonalGroup (Fin d) ℝ) (lam : Fin d → ℝ) (i k : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d),
        ⟪WithLp.toLp 2 (U.col i), x⟫_ℝ * ⟪WithLp.toLp 2 (U.col k), x⟫_ℝ /
          (∑ j : Fin d, lam j * ⟪WithLp.toLp 2 (U.col j), x⟫_ℝ ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ z : Fin d → ℝ, z i * z k / (∑ j : Fin d, lam j * z j ^ 2)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
  integral_comp_orthogonalCol_stdGaussian hU
    (g := fun z : Fin d → ℝ ↦ z i * z k / (∑ j : Fin d, lam j * z j ^ 2)) (by fun_prop)

private lemma measurePreserving_flip_coord_pi_gaussian {d : ℕ} (i : Fin d) :
    MeasurePreserving (fun z : Fin d → ℝ ↦ fun k ↦ if k = i then -z k else z k)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let f : Fin d → ℝ → ℝ := fun k t ↦ if k = i then -t else t
  refine measurePreserving_pi _ _ (f := f) fun k ↦ ?_
  by_cases hk : k = i
  · rw [show f k = fun t ↦ -t from funext fun t ↦ by simp [f, hk]]
    exact ⟨by fun_prop, by simpa using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  · rw [show f k = id from funext fun t ↦ by simp [f, hk]]
    exact MeasurePreserving.id _

/-- Simultaneous orthogonal diagonalization of `rdPrecondMatrix A (stdGaussian _)` whenever
`Aᵀ * A = U * diagonal lam * Uᵀ` with `U ∈ orthogonalGroup (Fin d) ℝ` and `∀ j, 0 < lam j`. -/
theorem rdPrecondMatrix_stdGaussian_simultaneous_diag {m d : ℕ}
    (A : Matrix (Fin m) (Fin d) ℝ) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ orthogonalGroup (Fin d) ℝ) {lam : Fin d → ℝ}
    (hlam : ∀ j : Fin d, 0 < lam j) (hATA : Aᵀ * A = U * diagonal lam * Uᵀ) :
    let u : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (U.col i)
    let mu : Fin d → ℝ := fun i ↦
      ∫ x, ⟪u i, x⟫_ℝ ^ 2 / (∑ j : Fin d, lam j * ⟪u j, x⟫_ℝ ^ 2)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))
    rdPrecondMatrix A (stdGaussian (EuclideanSpace ℝ (Fin d))) = U * diagonal mu * Uᵀ ∧
      (∀ i : Fin d,
        (rdPrecondMatrix A (stdGaussian (EuclideanSpace ℝ (Fin d)))).toEuclideanLin (u i) =
          mu i • u i) := by
  dsimp only
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let u : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (U.col i)
  let mu : Fin d → ℝ := fun i ↦
    ∫ x, ⟪u i, x⟫_ℝ ^ 2 / (∑ j : Fin d, lam j * ⟪u j, x⟫_ℝ ^ 2) ∂μ
  have hM_int := integrable_rdPrecondMatrix_of_injective A μ
    (injective_of_diagonal_gram hU hlam hATA)
  have hM_entry (i k : Fin d) :
      U.col i ⬝ᵥ rdPrecondMatrix A μ *ᵥ U.col k =
        ∫ z : Fin d → ℝ, z i * z k / (∑ j : Fin d, lam j * z j ^ 2)
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
    have h1 : U.col i ⬝ᵥ rdPrecondMatrix A μ *ᵥ U.col k =
        ⟪u i, (rdPrecondMatrix A μ).toEuclideanLin (u k)⟫_ℝ := by
      simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun r _ ↦ by
        change _ = ((rdPrecondMatrix A μ) *ᵥ U.col k) r * (U.col i) r; ring
    rw [h1, inner_rdPrecondMatrix_eq A μ hM_int (u i) (u k)]
    simp_rw [norm_toEuclideanLin_sq_of_diagonal_gram hU hATA]
    exact rayleigh_stdGaussian_eq_pi hU lam i k
  have hoff (i k : Fin d) (hik : i ≠ k) : (Uᵀ * rdPrecondMatrix A μ * U) i k = 0 := by
    have hmul : (Uᵀ * rdPrecondMatrix A μ * U) i k =
        U.col i ⬝ᵥ rdPrecondMatrix A μ *ᵥ U.col k := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec, col_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hmul, hM_entry i k]
    let g : (Fin d → ℝ) → ℝ := fun z ↦ z i * z k / (∑ j : Fin d, lam j * z j ^ 2)
    have hg_meas : Measurable g := by fun_prop
    have hmp := measurePreserving_flip_coord_pi_gaussian (d := d) i
    have hneg : ∫ z, g z ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
        -(∫ z, g z ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) := by
      conv_lhs =>
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable]
      rw [← integral_neg g]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      have hsum : (∑ j : Fin d, lam j * (if j = i then -z j else z j) ^ 2) =
          ∑ j : Fin d, lam j * z j ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = i <;> simp [hj]
      simp only [g, ↓reduceIte, hik.symm, hsum]; ring
    linarith
  obtain ⟨hdiag, _, heig, _⟩ := eq_mul_diagonal_transpose_of_offDiag_eq_zero hU hoff
  have hmu_eq : (fun i ↦ U.col i ⬝ᵥ rdPrecondMatrix A μ *ᵥ U.col i) = mu := funext fun i ↦ by
    dsimp only [mu]
    rw [hM_entry i i]
    simpa only [sq] using (rayleigh_stdGaussian_eq_pi hU lam i i).symm
  rw [hmu_eq] at hdiag heig
  exact ⟨hdiag, fun i ↦ WithLp.ofLp_injective 2 (heig i)⟩

end NormalAndSphereDiag

end Papers.arxiv_2306_01946

end

end
