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

public import Papers.arxiv_2306_01946.Sampling.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Continuous Isotropic Sampling Distributions: Scaled Sphere and Standard Gaussian

Formalization of the two continuous sampling laws from Section 3 (Example following
`\label{ass:distribution}`, `ip_article.tex:299–316`) and
Section 3.2 of `arXiv:2306.01946v2`:

1. **Uniform on the sphere of radius `√d`**: `scaledSphereMeasure d` satisfies
   `IsIsotropicSampling (scaledSphereMeasure d) d` (`d ≥ 1`), projects along `sphereDirection e` to
   `uniformSphereMeasure (EuclideanSpace ℝ (Fin d))`, and satisfies `IsUnitDirectionIsotropic`.
2. **Standard Gaussian `N(0, I_d)`**: `stdGaussian (EuclideanSpace ℝ (Fin d))` satisfies
   `IsIsotropicSampling _ (d + 2)` and `IsUnitDirectionIsotropic` (`d ≥ 1`).

## Main declarations

- `Papers.arxiv_2306_01946.scaledSphereMeasure`,
  `Papers.arxiv_2306_01946.scaledSphereMeasure_def`,
  `Papers.arxiv_2306_01946.ae_norm_sq_scaledSphereMeasure`,
  `Papers.arxiv_2306_01946.scaledSphereMeasure_map_sphereDirection`,
  `Papers.arxiv_2306_01946.isIsotropicSampling_scaledSphereMeasure`,
  `Papers.arxiv_2306_01946.isUnitDirectionIsotropic_scaledSphereMeasure`.
- `Papers.arxiv_2306_01946.isIsotropicSampling_stdGaussian`,
  `Papers.arxiv_2306_01946.isUnitDirectionIsotropic_stdGaussian`.

## Source correspondence

- `ip_article.tex`:
  - Section 3, Example following `\label{ass:distribution}` (`ip_article.tex:299–316`):
    `scaledSphereMeasure`, `isIsotropicSampling_scaledSphereMeasure`,
    `isIsotropicSampling_stdGaussian`.
  - Section 3.2:
    `isUnitDirectionIsotropic_scaledSphereMeasure`, `isUnitDirectionIsotropic_stdGaussian`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01946

open Filter MeasureTheory Matrix Metric ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

section SphereSampling

/-- The uniform distribution on the sphere of radius `√d` in `ℝ^d`, obtained as the pushforward
of `uniformSphereMeasure (EuclideanSpace ℝ (Fin d))` along `u ↦ √d • u`. -/
def scaledSphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
    fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      Real.sqrt d • (u : EuclideanSpace ℝ (Fin d))

/-- Definitional expansion of `scaledSphereMeasure`. -/
theorem scaledSphereMeasure_def (d : ℕ) :
    scaledSphereMeasure d =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).map
        fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          Real.sqrt d • (u : EuclideanSpace ℝ (Fin d)) := by rfl

/-- In positive dimension, `scaledSphereMeasure d` is a probability measure. -/
instance isProbabilityMeasure_scaledSphereMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (scaledSphereMeasure d) := by
  rw [scaledSphereMeasure_def]
  have hmeas : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      Real.sqrt d • (u : EuclideanSpace ℝ (Fin d))) := by fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance

/-- A random vector sampled from `scaledSphereMeasure d` satisfies `‖x‖² = d` almost surely. -/
theorem ae_norm_sq_scaledSphereMeasure (d : ℕ) :
    ∀ᵐ x ∂scaledSphereMeasure d, ‖x‖ ^ 2 = (d : ℝ) := by
  rw [scaledSphereMeasure_def]
  have hmeas : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      Real.sqrt d • (u : EuclideanSpace ℝ (Fin d))) := by fun_prop
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ^ 2 = (d : ℝ)} :=
    (isClosed_eq (continuous_norm.pow 2) continuous_const).measurableSet
  refine (ae_map_iff hmeas.aemeasurable hset).2 (Eventually.of_forall fun u ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_eq_of_mem_sphere u, mul_one,
    Real.sq_sqrt (Nat.cast_nonneg d)]

/-- Pushing `scaledSphereMeasure d` forward along `sphereDirection e` recovers
`uniformSphereMeasure (EuclideanSpace ℝ (Fin d))`. -/
theorem scaledSphereMeasure_map_sphereDirection (d : ℕ) [NeZero d]
    (e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (scaledSphereMeasure d).map (sphereDirection e) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  rw [scaledSphereMeasure_def]
  have hmeas : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      Real.sqrt d • (u : EuclideanSpace ℝ (Fin d))) := by fun_prop
  rw [Measure.map_map (measurable_sphereDirection e) hmeas]
  have hcomp :
      (sphereDirection e ∘ fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          Real.sqrt d • (u : EuclideanSpace ℝ (Fin d))) = id :=
    funext fun u ↦
      sphereDirection_smul_of_pos e (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))) u
  rw [hcomp, Measure.map_id]

private lemma memLp_four_of_ae_norm_sq_eq {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hnorm : ∀ᵐ x ∂μ, ‖x‖ ^ 2 = (d : ℝ)) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 4 μ := by
  refine MemLp.of_bound aestronglyMeasurable_id (Real.sqrt d) ?_
  filter_upwards [hnorm] with x hx
  rw [id_eq, ← Real.sqrt_sq (norm_nonneg x), hx]

private lemma secondMoment_scaledSphereMeasure {d : ℕ} [NeZero d] (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j ∂scaledSphereMeasure d =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  rw [scaledSphereMeasure_def]
  have hmeas : Measurable (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      Real.sqrt d • (u : EuclideanSpace ℝ (Fin d))) := by fun_prop
  rw [integral_map hmeas.aemeasurable (by fun_prop)]
  have hpt (u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      (Real.sqrt d • (u : EuclideanSpace ℝ (Fin d))) i *
          (Real.sqrt d • (u : EuclideanSpace ℝ (Fin d))) j =
        (d : ℝ) * (⟪EuclideanSpace.single i (1 : ℝ), (u : EuclideanSpace ℝ (Fin d))⟫ *
          ⟪EuclideanSpace.single j (1 : ℝ), (u : EuclideanSpace ℝ (Fin d))⟫) := by
    simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_left, starRingEnd_apply,
      star_one, one_mul]
    rw [show Real.sqrt d * u.1 i * (Real.sqrt d * u.1 j) =
        (Real.sqrt d) ^ 2 * (u.1 i * u.1 j) by ring, Real.sq_sqrt (Nat.cast_nonneg d)]
  simp_rw [hpt, integral_const_mul, integral_inner_mul_inner_uniformSphereMeasure,
    finrank_euclideanSpace_fin]
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [mul_div_cancel₀ _ hd, EuclideanSpace.inner_single_left, PiLp.single_apply,
    Matrix.one_apply]
  simp only [starRingEnd_apply, star_one, one_mul]

/-- In positive dimension, `scaledSphereMeasure d` satisfies `IsIsotropicSampling _ d`. -/
instance isIsotropicSampling_scaledSphereMeasure (d : ℕ) [NeZero d] :
    IsIsotropicSampling (scaledSphereMeasure d) d where
  memLp_four := memLp_four_of_ae_norm_sq_eq (ae_norm_sq_scaledSphereMeasure d)
  secondMomentMatrix_id := by
    ext i j
    exact secondMoment_scaledSphereMeasure i j
  fourthMoment_eq i j := by
    have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * ‖x‖ ^ 2) =ᵐ[scaledSphereMeasure d]
        fun x ↦ (d : ℝ) * (x i * x j) := by
      filter_upwards [ae_norm_sq_scaledSphereMeasure d] with x hx
      rw [hx, mul_comm]
    rw [integral_congr_ae hcongr, integral_const_mul, secondMoment_scaledSphereMeasure]

/-- In positive dimension, `scaledSphereMeasure d` is unit-direction isotropic. -/
instance isUnitDirectionIsotropic_scaledSphereMeasure (d : ℕ) [NeZero d] :
    IsUnitDirectionIsotropic (scaledSphereMeasure d) where
  unitDirSecondMomentMatrix_eq := by
    ext i j
    have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖x‖ ^ 2) =ᵐ[scaledSphereMeasure d]
        fun x ↦ (d : ℝ)⁻¹ * (x i * x j) := by
      filter_upwards [ae_norm_sq_scaledSphereMeasure d] with x hx
      rw [hx, div_eq_inv_mul]
    rw [unitDirSecondMomentMatrix_apply, integral_congr_ae hcongr, integral_const_mul,
      secondMoment_scaledSphereMeasure, Matrix.smul_apply, smul_eq_mul]

end SphereSampling

section GaussianSampling

private lemma secondMomentMatrix_stdGaussian (d : ℕ) :
    secondMomentMatrix (stdGaussian (EuclideanSpace ℝ (Fin d))) id = 1 := by
  rw [secondMomentMatrix_eq_covMatrix_add_outer IsGaussian.memLp_two_id, Measure.map_id]
  simp only [id_eq, integral_id_stdGaussian]
  have hcov : covMatrix (stdGaussian (EuclideanSpace ℝ (Fin d))) = 1 := by
    rw [← multivariateGaussian_zero_one]
    exact covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one
  rw [hcov]
  ext i j
  simp

private lemma fourthMoment_stdGaussian (d : ℕ) (i j : Fin d) :
    ∫ x : EuclideanSpace ℝ (Fin d), x i * x j * ‖x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ((d : ℝ) + 2) * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
  have hint (k : Fin d) :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j * x k * x k)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hp (a b : Fin d) : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x a * x b) 2
        (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
      have ha : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x a) 4
          (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
        simpa only [EuclideanSpace.coe_proj] using
          IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d)))
            (EuclideanSpace.proj (𝕜 := ℝ) a) 4 (by simp)
      have hb : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x b) 4
          (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
        simpa only [EuclideanSpace.coe_proj] using
          IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d)))
            (EuclideanSpace.proj (𝕜 := ℝ) b) 4 (by simp)
      have h4 : ENNReal.HolderTriple 4 4 2 := by
        refine ⟨?_⟩
        rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl,
          show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
          ← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
          ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
        congr 1; norm_num
      exact ha.mul hb
    exact ((hp i j).integrable_mul (hp k k)).congr
      (Eventually.of_forall fun x ↦ by simp only [Pi.mul_apply]; ring)
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      x i * x j * ‖x‖ ^ 2 = ∑ k : Fin d, x i * x j * x k * x k := by
    have hnorm : ‖x‖ ^ 2 = ∑ k : Fin d, x k * x k := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hnorm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hisserlis (k : Fin d) :
      ∫ x : EuclideanSpace ℝ (Fin d),
          x i * x j * x k * x k ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
        (1 : Matrix (Fin d) (Fin d) ℝ) i j +
          2 * ((1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) j k) := by
    rw [← multivariateGaussian_zero_one,
      integral_mul_mul_mul_multivariateGaussian Matrix.PosSemidef.one i j k k]
    simp only [Matrix.one_apply_eq, mul_one]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  simp_rw [hisserlis, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiag : (∑ k : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i k *
      (1 : Matrix (Fin d) (Fin d) ℝ) j k) = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    simp [Matrix.one_apply]
  rw [hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

/-- The standard Gaussian `stdGaussian (EuclideanSpace ℝ (Fin d))` satisfies
`IsIsotropicSampling _ (d + 2)`. -/
instance isIsotropicSampling_stdGaussian (d : ℕ) :
    IsIsotropicSampling (stdGaussian (EuclideanSpace ℝ (Fin d))) ((d : ℝ) + 2) where
  memLp_four := IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin d))) 4 (by simp)
  secondMomentMatrix_id := secondMomentMatrix_stdGaussian d
  fourthMoment_eq := fourthMoment_stdGaussian d

/-- In positive dimension, the standard Gaussian `stdGaussian (EuclideanSpace ℝ (Fin d))` is
unit-direction isotropic. -/
instance isUnitDirectionIsotropic_stdGaussian (d : ℕ) [NeZero d] :
    IsUnitDirectionIsotropic (stdGaussian (EuclideanSpace ℝ (Fin d))) where
  unitDirSecondMomentMatrix_eq := by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
    let e : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨EuclideanSpace.single (0 : Fin d) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
    have hzero : stdGaussian (EuclideanSpace ℝ (Fin d)) {0} = 0 := by
      rw [stdGaussian_eq_withDensity, withDensity_apply _ (measurableSet_singleton 0)]
      have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))) {0} = 0 := by simp
      simp [hvol]
    have hae : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin d)), x ≠ 0 := by
      rw [ae_iff]
      simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using hzero
    ext i j
    rw [unitDirSecondMomentMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j / ‖x‖ ^ 2) =ᵐ[
        stdGaussian (EuclideanSpace ℝ (Fin d))]
        fun x ↦ (sphereDirection e x : EuclideanSpace ℝ (Fin d)) i *
          (sphereDirection e x : EuclideanSpace ℝ (Fin d)) j := by
      filter_upwards [hae] with x hx
      rw [coe_sphereDirection_of_ne_zero e hx, NormedSpace.normalize]
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [show (‖x‖⁻¹ * x i) * (‖x‖⁻¹ * x j) = x i * x j / ‖x‖ ^ 2 by ring]
    rw [integral_congr_ae hcongr]
    have hcont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        (u : EuclideanSpace ℝ (Fin d)) i * (u : EuclideanSpace ℝ (Fin d)) j) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val)
    have hmap :
        (∫ x : EuclideanSpace ℝ (Fin d),
            (sphereDirection e x : EuclideanSpace ℝ (Fin d)) i *
              (sphereDirection e x : EuclideanSpace ℝ (Fin d)) j
            ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (u : EuclideanSpace ℝ (Fin d)) i * (u : EuclideanSpace ℝ (Fin d)) j
            ∂((stdGaussian (EuclideanSpace ℝ (Fin d))).map (sphereDirection e)) :=
      (integral_map (measurable_sphereDirection e).aemeasurable hcont.aestronglyMeasurable).symm
    rw [hmap, stdGaussian_map_sphereDirection e]
    have h := integral_inner_mul_inner_uniformSphereMeasure
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul,
      finrank_euclideanSpace_fin, PiLp.single_apply] at h
    rw [h]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply, div_eq_inv_mul]

end GaussianSampling

end Papers.arxiv_2306_01946

end

end
