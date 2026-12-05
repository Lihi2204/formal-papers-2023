module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Hoan Nguyen, Werner Zellinger, Sergei
   V. Pereverzyev, "On regularized Radon-Nikodym differentiation", arXiv:2308.07887,
   https://arxiv.org/abs/2308.07887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2308_07887.Defs
public import Papers.arxiv_2308_07887.Errata
public import Papers.arxiv_2308_07887.SpectralFilters

import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Analytical Identities, Gram-Matrix Recurrence, and Domain Witness for Section 6

This module formalizes the mathematical identities, iterative Gram-matrix recurrence, and a
complete intended-domain joint non-vacuity witness for `arXiv:2308.07887v1` (*On regularized
Radon-Nikodym differentiation*, Nguyen, Zellinger, and Pereverzyev):

1. **Gaussian Radon-Nikodym density (`sec_6_experiment.tex:5`)**:
   `gaussianDensityRatio`, `gaussianDensityRatio_nonneg`, and
   `gaussianReal_eq_withDensity_gaussianDensityRatio` proving
   `N(μ_q, 1/2) = N(2, 5).withDensity (ENNReal.ofReal ∘ gaussianDensityRatio μ_q)`.
2. **Shifted Gaussian kernel (`sec_6_experiment.tex:11`)**:
   `shiftedGaussianKernel`, `posSemidef_shiftedGaussianKernel`, `shiftedGaussianKernel_diag`,
   and `shiftedGaussianKernel_abs_le` for `K(x, x') = 1 + exp(-(x - x')^2 / 2)`.
3. **Iterated Lavrentiev operator recursion and finite-sample Gram system (`eq6.1.1`, `eq6.1.2`,
   `sec_6_experiment.tex:21-33`)**:
   `iteratedLavrentievStep`, `iteratedLavrentievStep_eq_genRegEstimator`, and
   `iteratedLavrentievStep_gram_system`.
4. **Intended-domain joint non-vacuity witness**:
   `exists_joint_regularized_rn_domain_witness` instantiating the population covariance identity
   `T_p β = T_q 1`, regularization filter axioms, qualification `s = 2` (and `s = 3` for
   `ClassFIndexFun`), index-function covering, `ClassFIndexFun`, and `KernelSourceCondition`
   simultaneously on the non-degenerate 2-point RKHS.

## Main declarations

* `Papers.arxiv_2308_07887.gaussianDensityRatio`
* `Papers.arxiv_2308_07887.gaussianDensityRatio_nonneg`
* `Papers.arxiv_2308_07887.gaussianReal_eq_withDensity_gaussianDensityRatio`
* `Papers.arxiv_2308_07887.shiftedGaussianKernel`
* `Papers.arxiv_2308_07887.posSemidef_shiftedGaussianKernel`
* `Papers.arxiv_2308_07887.shiftedGaussianKernel_diag`
* `Papers.arxiv_2308_07887.shiftedGaussianKernel_abs_le`
* `Papers.arxiv_2308_07887.iteratedLavrentievStep`
* `Papers.arxiv_2308_07887.iteratedLavrentievStep_eq_genRegEstimator`
* `Papers.arxiv_2308_07887.iteratedLavrentievStep_gram_system`
* `Papers.arxiv_2308_07887.exists_joint_regularized_rn_domain_witness`

## Source correspondence

`sec_6_experiment.tex` (`arXiv:2308.07887v1`):
* Line 5: `gaussianDensityRatio`, `gaussianDensityRatio_nonneg`,
  `gaussianReal_eq_withDensity_gaussianDensityRatio`.
* Line 11: `shiftedGaussianKernel`, `posSemidef_shiftedGaussianKernel`,
  `shiftedGaussianKernel_diag`, `shiftedGaussianKernel_abs_le`.
* Lines 21–33: `iteratedLavrentievStep`,
  `iteratedLavrentievStep_eq_genRegEstimator`, `iteratedLavrentievStep_gram_system`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2308_07887

/-! ### 1. Gaussian Radon-Nikodym Density (`sec_6_experiment.tex:5`) -/

section GaussianRatio

/-- Exact Radon-Nikodym density `β(x) = √10 exp(((x - 2)^2 - 10 (x - μ_q)^2) / 10)` of
`N(μ_q, 1/2)` with respect to `N(2, 5)` (`sec_6_experiment.tex:5`). -/
def gaussianDensityRatio (μ_q x : ℝ) : ℝ :=
  Real.sqrt 10 * Real.exp (((x - 2) ^ 2 - 10 * (x - μ_q) ^ 2) / 10)

/-- Unfolding formula for `gaussianDensityRatio`. -/
theorem gaussianDensityRatio_def (μ_q x : ℝ) :
    gaussianDensityRatio μ_q x =
      Real.sqrt 10 * Real.exp (((x - 2) ^ 2 - 10 * (x - μ_q) ^ 2) / 10) := by rfl

/-- Nonnegativity of `gaussianDensityRatio μ_q x`. -/
theorem gaussianDensityRatio_nonneg (μ_q x : ℝ) :
    0 ≤ gaussianDensityRatio μ_q x :=
  mul_nonneg (Real.sqrt_nonneg 10) (Real.exp_nonneg _)

private lemma gaussianPDFReal_half_eq_mul_ratio (μ_q x : ℝ) :
    gaussianPDFReal μ_q (1 / 2 : ℝ≥0) x =
      gaussianPDFReal 2 5 x * gaussianDensityRatio μ_q x := by
  rw [gaussianPDFReal_def, gaussianPDFReal_def, gaussianDensityRatio_def]
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt10_ne : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hnorm_const :
      (Real.sqrt (2 * Real.pi * (1 / 2 : ℝ)))⁻¹ =
        (Real.sqrt (2 * Real.pi * 5))⁻¹ * Real.sqrt 10 := by
    have h1 : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    have h2 : 2 * Real.pi * (5 : ℝ) = Real.pi * 10 := by ring
    rw [h1, h2, Real.sqrt_mul hpi.le, mul_inv, mul_assoc, inv_mul_cancel₀ hsqrt10_ne, mul_one]
  have hexp :
      Real.exp (-(x - μ_q) ^ 2 / (2 * (1 / 2 : ℝ))) =
        Real.exp (-(x - 2) ^ 2 / (2 * (5 : ℝ))) *
          Real.exp (((x - 2) ^ 2 - 10 * (x - μ_q) ^ 2) / 10) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (Real.sqrt (2 * Real.pi * (1 / 2 : ℝ)))⁻¹ *
          Real.exp (-(x - μ_q) ^ 2 / (2 * (1 / 2 : ℝ)))
      = ((Real.sqrt (2 * Real.pi * 5))⁻¹ * Real.sqrt 10) *
          (Real.exp (-(x - 2) ^ 2 / (2 * (5 : ℝ))) *
            Real.exp (((x - 2) ^ 2 - 10 * (x - μ_q) ^ 2) / 10)) := by rw [hnorm_const, hexp]
    _ = ((Real.sqrt (2 * Real.pi * 5))⁻¹ * Real.exp (-(x - 2) ^ 2 / (2 * (5 : ℝ)))) *
          (Real.sqrt 10 * Real.exp (((x - 2) ^ 2 - 10 * (x - μ_q) ^ 2) / 10)) := by ring

/-- Exact density-ratio identity `N(μ_q, 1/2) = N(2, 5).withDensity (ENNReal.ofReal ∘ β)`
(`sec_6_experiment.tex:5`). -/
theorem gaussianReal_eq_withDensity_gaussianDensityRatio (μ_q : ℝ) :
    gaussianReal μ_q (1 / 2 : ℝ≥0) =
      (gaussianReal 2 5).withDensity (fun x ↦ ENNReal.ofReal (gaussianDensityRatio μ_q x)) := by
  have hv1 : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hv2 : (5 : ℝ≥0) ≠ 0 := by norm_num
  have hmeas_ratio : Measurable (fun x : ℝ ↦ ENNReal.ofReal (gaussianDensityRatio μ_q x)) := by
    unfold gaussianDensityRatio
    fun_prop
  rw [gaussianReal_of_var_ne_zero μ_q hv1, gaussianReal_of_var_ne_zero 2 hv2,
    ← MeasureTheory.withDensity_mul volume (measurable_gaussianPDF 2 5) hmeas_ratio]
  congr 1
  ext x
  simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 2 5 x), gaussianPDFReal_half_eq_mul_ratio]

end GaussianRatio

/-! ### 2. Shifted Gaussian Kernel (`sec_6_experiment.tex:11`) -/

section ShiftedGaussian

/-- Shifted Gaussian kernel `K(x, x') = 1 + exp(-(x - x')^2 / 2)` on `ℝ`
(`sec_6_experiment.tex:11`). -/
def shiftedGaussianKernel (x x' : ℝ) : ℝ :=
  1 + Real.exp (-((x - x') ^ 2) / 2)

/-- Unfolding formula for `shiftedGaussianKernel`. -/
theorem shiftedGaussianKernel_def (x x' : ℝ) :
    shiftedGaussianKernel x x' = 1 + Real.exp (-((x - x') ^ 2) / 2) := by rfl

/-- Evaluation formula for `shiftedGaussianKernel`. -/
@[simp, grind =]
theorem shiftedGaussianKernel_apply (x x' : ℝ) :
    shiftedGaussianKernel x x' = 1 + Real.exp (-((x - x') ^ 2) / 2) := by rfl

private lemma posSemidef_gaussianKernelHalf :
    Matrix.PosSemidef (fun x x' : ℝ ↦ Real.exp (-((x - x') ^ 2) / 2)) := by
  let hc := TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := ℝ) (c := 1 / 2) (by norm_num)
  refine ⟨?_, fun c ↦ ?_⟩
  · ext a b
    change Real.exp (-((b - a) ^ 2) / 2) = Real.exp (-((a - b) ^ 2) / 2)
    congr 1
    ring
  · let cc : ℝ →₀ ℂ := c.mapRange Complex.ofReal Complex.ofReal_zero
    have hquad := hc.2 cc
    have hcast :
        (cc.sum fun a z₁ ↦ cc.sum fun b z₂ ↦
          star z₁ * Complex.exp (-((1 / 2 : ℝ) * ‖a - b‖ ^ 2 : ℝ)) * z₂) =
          ((c.sum fun a r₁ ↦ c.sum fun b r₂ ↦
            star r₁ * Real.exp (-((a - b) ^ 2) / 2) * r₂ : ℝ) : ℂ) := by
      have hsupp : cc.support ⊆ c.support := Finsupp.support_mapRange
      rw [Finsupp.sum_of_support_subset cc hsupp _ (fun _ _ ↦ by simp),
        Finsupp.sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finsupp.sum_of_support_subset cc hsupp _ (fun _ _ ↦ by simp),
        Finsupp.sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hexp : Complex.exp (-((1 / 2 : ℝ) * ‖a - b‖ ^ 2 : ℝ)) =
          ((Real.exp (-((a - b) ^ 2) / 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
        congr 2
        rw [Real.norm_eq_abs, sq_abs]
        ring
      simp only [cc, Finsupp.mapRange_apply, hexp, star_trivial]
      push_cast
      simp
    rw [hcast] at hquad
    exact (Complex.nonneg_iff.mp hquad).1

/-- Positive semidefiniteness of `shiftedGaussianKernel` (`sec_6_experiment.tex:11`). -/
theorem posSemidef_shiftedGaussianKernel :
    Matrix.PosSemidef shiftedGaussianKernel := by
  have hsum : shiftedGaussianKernel =
      (fun _ _ : ℝ ↦ (1 : ℝ)) + (fun x x' : ℝ ↦ Real.exp (-((x - x') ^ 2) / 2)) := rfl
  rw [hsum]
  exact (TauCeti.posSemidef_const_one (α := ℝ) (R := ℝ)).add posSemidef_gaussianKernelHalf

/-- Diagonal value `shiftedGaussianKernel x x = 2`. -/
theorem shiftedGaussianKernel_diag (x : ℝ) :
    shiftedGaussianKernel x x = 2 := by
  simp only [shiftedGaussianKernel_def, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_div, Real.exp_zero]
  norm_num

/-- Uniform bound `|shiftedGaussianKernel x x'| ≤ 2`. -/
theorem shiftedGaussianKernel_abs_le (x x' : ℝ) :
    |shiftedGaussianKernel x x'| ≤ 2 := by
  have hexp_nn : 0 ≤ Real.exp (-((x - x') ^ 2) / 2) := Real.exp_nonneg _
  have hexp_le : Real.exp (-((x - x') ^ 2) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - x')])
  rw [shiftedGaussianKernel_def, abs_of_nonneg (by linarith)]
  linarith

end ShiftedGaussian

/-! ### 3. Iterated Lavrentiev Recursion and Gram-Matrix System (`eq6.1.1`, `eq6.1.2`) -/

section IteratedLavrentievSystem

variable {X : Type*}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Iterative RKHS realization of `k`-times iterated Lavrentiev regularization (`eq6.1.2`):
`β_0 = 0` and `β_{l+1} = (λ I + S_{X_p}^* S_{X_p})⁻¹ (S_{X_q}^* S_{X_q} 1 + λ β_l)`. -/
def iteratedLavrentievStep {n m : ℕ} (x : Fin n → X) (y : Fin m → X)
    {lam : ℝ} (hlam : 0 < lam) : ℕ → H
  | 0 => 0
  | l + 1 =>
    (RKHS.empiricalResolvent H x hlam).symm
      (empRHS H y + lam • iteratedLavrentievStep x y hlam l)

/-- Base-case unfolding for `iteratedLavrentievStep`. -/
@[simp]
theorem iteratedLavrentievStep_zero {n m : ℕ} (x : Fin n → X) (y : Fin m → X)
    {lam : ℝ} (hlam : 0 < lam) :
    iteratedLavrentievStep H x y hlam 0 = 0 := by
  rw [iteratedLavrentievStep]

/-- Step-case unfolding for `iteratedLavrentievStep`. -/
@[simp]
theorem iteratedLavrentievStep_succ {n m : ℕ} (x : Fin n → X) (y : Fin m → X)
    {lam : ℝ} (hlam : 0 < lam) (l : ℕ) :
    iteratedLavrentievStep H x y hlam (l + 1) =
      (RKHS.empiricalResolvent H x hlam).symm
        (empRHS H y + lam • iteratedLavrentievStep H x y hlam l) := by
  rw [iteratedLavrentievStep]

private lemma iteratedLavrentievFilter_zero_eq (lam t : ℝ) :
    iteratedLavrentievFilter 0 lam t = 0 := by
  by_cases ht : t = 0 <;> simp [iteratedLavrentievFilter_def, ht]

private lemma iteratedLavrentievFilter_succ_mul (k : ℕ) {lam t : ℝ} (hlam : 0 < lam)
    (hlt : lam + t ≠ 0) :
    (t + lam) * iteratedLavrentievFilter (k + 1) lam t =
      1 + lam * iteratedLavrentievFilter k lam t := by
  rw [iteratedLavrentievFilter_eq_geomSum (k + 1) hlam hlt,
    iteratedLavrentievFilter_eq_geomSum k hlam hlt, Finset.sum_range_succ']
  simp only [pow_zero, pow_succ', ← Finset.mul_sum]
  have htl : t + lam ≠ 0 := by rwa [add_comm]
  field_simp [hlt, htl]
  ring

/-- Equivalence between `k`-step iterated Lavrentiev recursion (`eq6.1.2`) and the general
spectral-filter estimator `genRegEstimator` with `iteratedLavrentievFilter k` (`eq6.1.1`). -/
theorem iteratedLavrentievStep_eq_genRegEstimator {n m : ℕ} (x : Fin n → X) (y : Fin m → X)
    {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    iteratedLavrentievStep H x y hlam k =
      genRegEstimator H x y (iteratedLavrentievFilter k) lam := by
  set T : H →L[ℝ] H := empCovOp H x
  set b : H := empRHS H y
  have hT_sa : IsSelfAdjoint T := isSelfAdjoint_empCovOp H x
  have hT0 : 0 ≤ T := nonneg_empCovOp H x
  have hspec : spectrum ℝ T ⊆ Set.Icc 0 ‖T‖ := spectrum_subset_Icc_norm_of_nonneg hT0
  induction k with
  | zero =>
    rw [iteratedLavrentievStep_zero, genRegEstimator_def]
    have hcongr : cfc (iteratedLavrentievFilter 0 lam) T = cfc (fun _ : ℝ ↦ (0 : ℝ)) T :=
      cfc_congr fun t _ ↦ iteratedLavrentievFilter_zero_eq lam t
    rw [hcongr, cfc_const (0 : ℝ) T hT_sa, map_zero, zero_apply]
  | succ l ih =>
    rw [iteratedLavrentievStep_succ, ih, genRegEstimator_def, genRegEstimator_def]
    apply (RKHS.empiricalResolvent H x hlam).injective
    rw [(RKHS.empiricalResolvent H x hlam).apply_symm_apply]
    have hres_eq :
        (RKHS.empiricalResolvent H x hlam : H →L[ℝ] H) = cfc (fun t : ℝ ↦ t + lam) T := by
      have h1 : lam • (1 : H →L[ℝ] H) = cfc (fun _ : ℝ ↦ lam) T := by
        rw [← Algebra.algebraMap_eq_smul_one, ← cfc_const lam T hT_sa]
      refine ContinuousLinearMap.ext fun f ↦ ?_
      rw [ContinuousLinearEquiv.coe_apply, RKHS.empiricalResolvent_apply, ← empCovOp_def,
        cfc_add T (fun t : ℝ ↦ t) (fun _ : ℝ ↦ lam), cfc_id' ℝ T, ← h1]
      rfl
    have hcont_lin : ContinuousOn (fun t : ℝ ↦ t + lam) (spectrum ℝ T) :=
      (continuousOn_id.add continuousOn_const).mono hspec
    have hcont_next : ContinuousOn (iteratedLavrentievFilter (l + 1) lam) (spectrum ℝ T) :=
      (continuousOn_iteratedLavrentievFilter (l + 1) hlam).mono hspec
    have hcont_cur : ContinuousOn (iteratedLavrentievFilter l lam) (spectrum ℝ T) :=
      (continuousOn_iteratedLavrentievFilter l hlam).mono hspec
    have hmul_op :
        (RKHS.empiricalResolvent H x hlam) (cfc (iteratedLavrentievFilter (l + 1) lam) T b) =
          cfc (fun t : ℝ ↦ (t + lam) * iteratedLavrentievFilter (l + 1) lam t) T b := by
      change ((RKHS.empiricalResolvent H x hlam : H →L[ℝ] H) *
        cfc (iteratedLavrentievFilter (l + 1) lam) T) b = _
      rw [hres_eq, ← cfc_mul (fun t : ℝ ↦ t + lam) (iteratedLavrentievFilter (l + 1) lam) T
        hcont_lin hcont_next]
    have hcongr :
        cfc (fun t : ℝ ↦ (t + lam) * iteratedLavrentievFilter (l + 1) lam t) T =
          cfc (fun t : ℝ ↦ 1 + lam * iteratedLavrentievFilter l lam t) T := by
      refine cfc_congr fun t ht ↦ ?_
      have ht_nn : 0 ≤ t := (hspec ht).1
      exact iteratedLavrentievFilter_succ_mul l hlam (by linarith)
    have hrhs_op :
        cfc (fun t : ℝ ↦ 1 + lam * iteratedLavrentievFilter l lam t) T =
          (1 : H →L[ℝ] H) + lam • cfc (iteratedLavrentievFilter l lam) T := by
      rw [cfc_add T (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ lam * iteratedLavrentievFilter l lam t)
        continuousOn_const (continuousOn_const.mul hcont_cur),
        cfc_const (1 : ℝ) T hT_sa, map_one]
      simp only [← smul_eq_mul]
      rw [cfc_smul lam (iteratedLavrentievFilter l lam) T hcont_cur]
    rw [hmul_op, hcongr, hrhs_op, add_apply, one_apply_eq_self, smul_apply]

/-- Finite-sample Gram-matrix linear system (`eq6.1.2`, `sec_6_experiment.tex:28-33`):
for a separable scalar kernel `K` (`RKHS.IsScalarIdKernel H K`), the sample evaluations
`u l i = iteratedLavrentievStep H x y hlam l (x i)` satisfy
`n λ u_{l+1, i} + ∑_j K(x_i, x_j) u_{l+1, j} = n λ u_{l, i} + (n / m) ∑_j K(x_i, y_j)`. -/
theorem iteratedLavrentievStep_gram_system {n m : ℕ} {K : X → X → ℝ}
    (hK : RKHS.IsScalarIdKernel H K) (x : Fin n → X) (y : Fin m → X)
    {lam : ℝ} (hlam : 0 < lam) (l : ℕ) (i : Fin n) :
    let u : ℕ → Fin n → ℝ := fun r idx ↦ iteratedLavrentievStep H x y hlam r (x idx)
    let F_bar : Fin n → ℝ := fun idx ↦ ((n : ℝ) / (m : ℝ)) * ∑ j : Fin m, K (x idx) (y j)
    (n : ℝ) * lam * u (l + 1) i + ∑ j : Fin n, K (x i) (x j) * u (l + 1) j =
      (n : ℝ) * lam * u l i + F_bar i := by
  intro u F_bar
  have hn : n ≠ 0 := Fin.pos i |>.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnorm :
      empCovOp H x (iteratedLavrentievStep H x y hlam (l + 1)) +
        lam • iteratedLavrentievStep H x y hlam (l + 1) =
      empRHS H y + lam • iteratedLavrentievStep H x y hlam l := by
    have h := (RKHS.empiricalResolvent H x hlam).apply_symm_apply
      (empRHS H y + lam • iteratedLavrentievStep H x y hlam l)
    rw [RKHS.empiricalResolvent_apply, ← empCovOp_def] at h
    exact h
  have heval := congrArg (fun f : H ↦ f (x i)) hnorm
  simp only [RKHS.coe_add, RKHS.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    empCovOp_apply, empRHS_def] at heval
  have hsum_cov :
      (⇑(∑ j : Fin n, RKHS.kerFun H (x j) (iteratedLavrentievStep H x y hlam (l + 1) (x j))))
        (x i) =
      ∑ j : Fin n, RKHS.kerFun H (x j) (iteratedLavrentievStep H x y hlam (l + 1) (x j)) (x i) := by
    rw [← RKHS.eval_apply (H := H) (x i), map_sum]
    simp only [RKHS.eval_apply]
  have hsum_rhs :
      (⇑(∑ j : Fin m, RKHS.kerFun H (y j) (1 : ℝ))) (x i) =
      ∑ j : Fin m, RKHS.kerFun H (y j) (1 : ℝ) (x i) := by
    rw [← RKHS.eval_apply (H := H) (x i), map_sum]
    simp only [RKHS.eval_apply]
  rw [hsum_cov, hsum_rhs] at heval
  have hker_eval (z w : X) (c : ℝ) : RKHS.kerFun H z c w = K w z * c := by
    rw [RKHS.kerFun_apply, (RKHS.isScalarIdKernel_iff H K).mp hK w z, smul_apply, id_apply,
      smul_eq_mul]
  simp_rw [hker_eval] at heval
  have hcov_symm :
      ∑ j : Fin n, K (x i) (x j) * u (l + 1) j =
        ∑ j : Fin n, K (x i) (x j) * iteratedLavrentievStep H x y hlam (l + 1) (x j) := rfl
  have hrhs_simpl :
      ∑ j : Fin m, K (x i) (y j) * (1 : ℝ) = ∑ j : Fin m, K (x i) (y j) :=
    Finset.sum_congr rfl fun j _ ↦ mul_one _
  rw [hrhs_simpl] at heval
  have hmul := congrArg (fun r : ℝ ↦ (n : ℝ) * r) heval
  rw [mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, hcov_symm] at hmul
  have hF : (n : ℝ) * ((m : ℝ)⁻¹ * ∑ j : Fin m, K (x i) (y j)) = F_bar i := by
    dsimp only [F_bar]
    rw [div_eq_mul_inv, mul_assoc]
  rw [hF] at hmul
  calc (n : ℝ) * lam * u (l + 1) i + ∑ j : Fin n, K (x i) (x j) * u (l + 1) j
      = ∑ j : Fin n, K (x i) (x j) * u (l + 1) j + (n : ℝ) * (lam * u (l + 1) i) := by ring
    _ = F_bar i + (n : ℝ) * (lam * u l i) := hmul
    _ = (n : ℝ) * lam * u l i + F_bar i := by ring

end IteratedLavrentievSystem

/-! ### 4. Intended-Domain Joint Non-Vacuity Witness -/

section DomainWitness

private abbrev H2 := EuclideanSpace ℝ (Fin 2)

private lemma isOperatorConcaveOn_rpow_half (c : ℝ) :
    IsOperatorConcaveOn.{0} c (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) := by
  rw [isOperatorConcaveOn_iff]
  refine ⟨continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num), ?_⟩
  intro H _ _ _ U V hU_sa hV_sa hU_spec hV_spec θ hθ
  have hU0 : 0 ≤ U := by
    rw [← cfc_id' ℝ U]
    exact cfc_nonneg fun t ht ↦ (hU_spec ht).1
  have hV0 : 0 ≤ V := by
    rw [← cfc_id' ℝ V]
    exact cfc_nonneg fun t ht ↦ (hV_spec ht).1
  rw [← CFC.rpow_eq_cfc_real hU0, ← CFC.rpow_eq_cfc_real hV0]
  set X : H →L[ℝ] H := (1 - θ) • U + θ • V
  have hX0 : 0 ≤ X :=
    add_nonneg (smul_nonneg (sub_nonneg.mpr hθ.2) hU0) (smul_nonneg hθ.1 hV0)
  rw [← CFC.rpow_eq_cfc_real hX0]
  set A : H →L[ℝ] H := U ^ (1 / 2 : ℝ)
  set B : H →L[ℝ] H := V ^ (1 / 2 : ℝ)
  set Y : H →L[ℝ] H := (1 - θ) • A + θ • B
  have hA0 : 0 ≤ A := CFC.rpow_nonneg
  have hB0 : 0 ≤ B := CFC.rpow_nonneg
  have hY0 : 0 ≤ Y :=
    add_nonneg (smul_nonneg (sub_nonneg.mpr hθ.2) hA0) (smul_nonneg hθ.1 hB0)
  have hA2 : A * A = U := by
    have hsq : A * A = (U ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := (pow_two A).symm
    rw [hsq, ← CFC.rpow_natCast (U ^ (1 / 2 : ℝ)) 2 hA0,
      CFC.rpow_rpow_of_exponent_nonneg U (1 / 2 : ℝ) ((2 : ℕ) : ℝ) (by norm_num) (by norm_num) hU0]
    norm_num [CFC.rpow_one U hU0]
  have hB2 : B * B = V := by
    have hsq : B * B = (V ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := (pow_two B).symm
    rw [hsq, ← CFC.rpow_natCast (V ^ (1 / 2 : ℝ)) 2 hB0,
      CFC.rpow_rpow_of_exponent_nonneg V (1 / 2 : ℝ) ((2 : ℕ) : ℝ) (by norm_num) (by norm_num) hV0]
    norm_num [CFC.rpow_one V hV0]
  have hY2_nn : 0 ≤ Y ^ (2 : ℕ) := by
    rw [pow_two]
    simpa only [hY0.isSelfAdjoint.star_eq] using star_mul_self_nonneg Y
  have hY2_le : Y ^ (2 : ℕ) ≤ X := by
    rw [← sub_nonneg, pow_two]
    have hid : X - Y * Y = (θ * (1 - θ)) • (star (A - B) * (A - B)) := by
      rw [star_sub, hA0.isSelfAdjoint.star_eq, hB0.isSelfAdjoint.star_eq]
      dsimp only [X, Y]
      rw [← hA2, ← hB2]
      have hA_coeff : (1 - θ) • (A * A) - ((1 - θ) * (1 - θ)) • (A * A) =
          (θ * (1 - θ)) • (A * A) := by
        rw [← sub_smul]
        congr 1
        ring
      have hB_coeff : θ • (B * B) - (θ * θ) • (B * B) = (θ * (1 - θ)) • (B * B) := by
        rw [← sub_smul]
        congr 1
        ring
      calc (1 - θ) • (A * A) + θ • (B * B) - ((1 - θ) • A + θ • B) * ((1 - θ) • A + θ • B)
          = ((1 - θ) • (A * A) - ((1 - θ) * (1 - θ)) • (A * A)) +
              (θ • (B * B) - (θ * θ) • (B * B)) -
              (θ * (1 - θ)) • (A * B) - (θ * (1 - θ)) • (B * A) := by
            rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm,
              smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
              smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul, smul_smul,
              mul_comm (1 - θ) θ]
            abel
        _ = (θ * (1 - θ)) • ((A - B) * (A - B)) := by
            rw [hA_coeff, hB_coeff]
            simp only [sub_mul, mul_sub, smul_sub]
            abel
    rw [hid]
    exact smul_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)) (star_mul_self_nonneg (A - B))
  have hrpow := rpow_le_rpow_real hY2_nn hY2_le
    (p := (1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩
  have hY_id : (Y ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = Y := by
    rw [← CFC.rpow_natCast Y 2 hY0,
      CFC.rpow_rpow_of_exponent_nonneg Y ((2 : ℕ) : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) hY0]
    norm_num [CFC.rpow_one Y hY0]
  rwa [hY_id] at hrpow

private lemma finTwo_measure_integral_rankOne {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) :
    popCovOp H2 ((ENNReal.ofReal w₀) • Measure.dirac (0 : Fin 2) +
      (ENNReal.ofReal w₁) • Measure.dirac (1 : Fin 2)) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          if i = 0 then w₀ • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
          else w₁ • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1) := by
  let μ₀ : Measure (Fin 2) := (ENNReal.ofReal w₀) • Measure.dirac (0 : Fin 2)
  let μ₁ : Measure (Fin 2) := (ENNReal.ofReal w₁) • Measure.dirac (1 : Fin 2)
  let μ : Measure (Fin 2) := μ₀ + μ₁
  have hμ₀ : IsFiniteMeasure μ₀ := by
    refine ⟨?_⟩
    simp [μ₀]
  have hμ₁ : IsFiniteMeasure μ₁ := by
    refine ⟨?_⟩
    simp [μ₁]
  have hμ : IsFiniteMeasure μ := by
    dsimp only [μ]
    infer_instance
  have hint : Integrable (fun i : Fin 2 ↦ (RKHS.kerFun H2 i).comp (RKHS.eval H2 i)) μ :=
    Integrable.of_finite
  ext f j
  have happ : (popCovOp H2 μ) f j =
      (∫ i, ((RKHS.kerFun H2 i).comp (RKHS.eval H2 i)) f ∂μ) j := by
    rw [popCovOp_def, RKHS.covOp_def, ContinuousLinearMap.integral_apply hint f]
  rw [happ]
  let projJ : H2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j
  have hcoord : (∫ i, ((RKHS.kerFun H2 i).comp (RKHS.eval H2 i)) f ∂μ) j =
      ∫ i, (((RKHS.kerFun H2 i).comp (RKHS.eval H2 i)) f j) ∂μ := by
    have h := projJ.integral_comp_comm
      ((ContinuousLinearMap.apply ℝ H2 f).integrable_comp hint)
    exact h.symm
  rw [hcoord, integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_ofReal hw₀, ENNReal.toReal_ofReal hw₁, smul_eq_mul,
    comp_apply, RKHS.eval_apply]
  have hker_coord (i k : Fin 2) (c : ℝ) :
      ((RKHS.kerFun H2 i) c).ofLp k = if k = i then c else 0 := by
    have h1 : RKHS.kerFun H2 i (c • (1 : ℝ)) = c • RKHS.kerFun H2 i (1 : ℝ) :=
      map_smul _ c (1 : ℝ)
    rw [smul_eq_mul, mul_one, twoPointRKHS_kerFun_one] at h1
    rw [h1]
    fin_cases i <;> fin_cases k <;> simp
  fin_cases j
  · simp only [Fin.isValue, Fin.zero_eta, hker_coord, ↓reduceIte, zero_ne_one, mul_zero,
      add_zero, coe_pi', ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
      smul_apply, PiLp.proj_apply, smul_eq_mul]
    rfl
  · simp only [Fin.isValue, Fin.mk_one, hker_coord, one_ne_zero, ↓reduceIte, mul_zero,
      zero_add, coe_pi', ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
      smul_apply, PiLp.proj_apply, smul_eq_mul]
    rfl

/-- **Intended-domain joint non-vacuity witness**: on the non-degenerate 2-point RKHS
`H = EuclideanSpace ℝ (Fin 2)` with `p = (1/2) δ_0 + (1/2) δ_1`, `q = (3/4) δ_0 + (1/4) δ_1`,
Radon-Nikodym derivative `β = (3/2, 1/2)`, constant function `oneH = (1, 1)`, bounds `b₀ = 3/2`,
`κ₀ = 1`, operator-monotone index function `φ(t) = t`, split index function
`φ_F(t) = t * √t ∈ F(0, κ_0^2)` (`ϑ = id`, `ψ = Real.sqrt`, `L_ϑ = 1`), kernel-source index
function `ξ(t) = t^{1/2}`, and iterated Lavrentiev filters `iteratedLavrentievFilter 2` / `3`,
the population covariance identity `T_p β = T_q 1`, `IsRegularizationFilter`, `HasQualification`,
`CoversIndexFun`, `ClassFIndexFun`, and `KernelSourceCondition` all hold jointly. -/
theorem exists_joint_regularized_rn_domain_witness :
    let H := EuclideanSpace ℝ (Fin 2)
    let p : Measure (Fin 2) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    let q : Measure (Fin 2) :=
      (3 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 4 : ℝ≥0∞) • Measure.dirac 1
    let β : H := !₂[3 / 2, 1 / 2]
    let oneH : H := !₂[1, 1]
    let b₀ : ℝ := 3 / 2
    let κ₀ : ℝ := 1
    let φ : ℝ → ℝ := fun t ↦ t
    let ξ : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
    let g : ℝ → ℝ → ℝ := iteratedLavrentievFilter 2
    let φ_F : ℝ → ℝ := fun t ↦ t * Real.sqrt t
    let g_F : ℝ → ℝ → ℝ := iteratedLavrentievFilter 3
    IsProbabilityMeasure p ∧
    IsProbabilityMeasure q ∧
    (∀ i : Fin 2, ‖RKHS.kerFun H i 1‖ ≤ κ₀) ∧
    (∀ i : Fin 2, oneH i = 1) ∧
    (∀ i : Fin 2, 0 ≤ β i ∧ |β i| ≤ b₀) ∧
    popCovOp H p β = popCovOp H q oneH ∧
    (popCovOp H p).IsPositive ∧
    ‖popCovOp H p‖ = 1 / 2 ∧
    IsRegularizationFilter ‖popCovOp H p‖ 1 (Real.sqrt 2) 2 g ∧
    HasQualification ‖popCovOp H p‖ 2 1 g ∧
    CoversIndexFun ‖popCovOp H p‖ 2 φ ∧
    β = cfc φ (popCovOp H p) !₂[3, 1] ∧
    KernelSourceCondition H p (Real.sqrt 2) ξ ∧
    ClassFIndexFun.{0} (κ₀ ^ 2) 1 φ_F id Real.sqrt ∧
    IsRegularizationFilter (κ₀ ^ 2) 1 (Real.sqrt 3) 3 g_F ∧
    HasQualification (κ₀ ^ 2) 3 1 g_F ∧
    CoversIndexFun (κ₀ ^ 2) 3 (fun t ↦ id t * t ^ (3 / 2 : ℝ)) ∧
    CoversIndexFun (κ₀ ^ 2) 1 Real.sqrt ∧
    β = cfc φ_F (popCovOp H p) !₂[3 * Real.sqrt 2, Real.sqrt 2] := by
  intro H p q β oneH b₀ κ₀ φ ξ g φ_F g_F
  have hp_eq : p = (ENNReal.ofReal (1 / 2)) • Measure.dirac (0 : Fin 2) +
      (ENNReal.ofReal (1 / 2)) • Measure.dirac (1 : Fin 2) := by
    dsimp only [p]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hq_eq : q = (ENNReal.ofReal (3 / 4)) • Measure.dirac (0 : Fin 2) +
      (ENNReal.ofReal (1 / 4)) • Measure.dirac (1 : Fin 2) := by
    dsimp only [q]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hp_prob : IsProbabilityMeasure p := by
    refine ⟨?_⟩
    simp only [p, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Pi.one_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
      Set.indicator_of_mem, smul_eq_mul, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  have hq_prob : IsProbabilityMeasure q := by
    refine ⟨?_⟩
    simp only [q, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Pi.one_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
      Set.indicator_of_mem, smul_eq_mul, mul_one, div_eq_mul_inv]
    rw [← add_mul]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hTp_eq : popCovOp H p = (1 / 2 : ℝ) • (1 : H →L[ℝ] H) := by
    rw [hp_eq, finTwo_measure_integral_rankOne (by norm_num) (by norm_num)]
    ext f j
    fin_cases j <;> simp
  have hTq_eq : popCovOp H q =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 2 ↦
          if i = 0 then (3 / 4 : ℝ) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
          else (1 / 4 : ℝ) • PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1) := by
    rw [hq_eq, finTwo_measure_integral_rankOne (by norm_num) (by norm_num)]
  have hcov_id : popCovOp H p β = popCovOp H q oneH := by
    rw [hTp_eq, hTq_eq]
    dsimp only [H] at *
    ext j
    fin_cases j
    · change (1 / 2 : ℝ) * (3 / 2 : ℝ) = (3 / 4 : ℝ) * 1
      norm_num
    · change (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 4 : ℝ) * 1
      norm_num
  have hTp_pos : (popCovOp H p).IsPositive := by
    rw [hTp_eq, isPositive_iff']
    refine ⟨?_, fun f ↦ ?_⟩
    · rw [isSelfAdjoint_iff_isSymmetric]
      intro u v
      simp [real_inner_smul_right, real_inner_comm]
    · simp only [smul_apply, one_apply_eq_self, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      positivity
  have hTp_norm : ‖popCovOp H p‖ = 1 / 2 := by
    rw [hTp_eq, norm_smul, norm_one, Real.norm_of_nonneg (by norm_num), mul_one]
  refine ⟨hp_prob, hq_prob, ?_, ?_, ?_, hcov_id, hTp_pos, hTp_norm, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [twoPointRKHS_kerFun_one, PiLp.norm_single]
    norm_num [κ₀]
  · intro i
    fin_cases i <;> simp [oneH]
  · intro i
    fin_cases i <;> simp [β, b₀] <;> norm_num
  · exact isRegularizationFilter_iteratedLavrentievFilter (k := 2) (by decide)
  · exact hasQualification_iteratedLavrentievFilter (k := 2) (by decide)
  · rw [coversIndexFun_iff, hTp_norm]
    refine ⟨fun t ht ↦ ht.1, fun a ha b hb hab ↦ ?_⟩
    have ha_ne : a ≠ 0 := ha.1.ne'
    have hb_ne : b ≠ 0 := hb.1.ne'
    dsimp only [φ]
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
      sq, mul_div_cancel_right₀ a ha_ne, sq, mul_div_cancel_right₀ b hb_ne]
    exact hab
  · rw [cfc_id' ℝ (popCovOp H p), hTp_eq]
    dsimp only [H] at *
    ext j
    fin_cases j
    · change (3 / 2 : ℝ) = (1 / 2 : ℝ) * (3 : ℝ)
      norm_num
    · change (1 / 2 : ℝ) = (1 / 2 : ℝ) * (1 : ℝ)
      norm_num
  · refine
      { c_nonneg := Real.sqrt_nonneg 2
        xi_opConcave := isOperatorConcaveOn_rpow_half ‖popCovOp H p‖
        xi_zero := Real.zero_rpow (by norm_num)
        xi_nonneg := fun t ht ↦ Real.rpow_nonneg ht.1 _
        xi_sq_covered := ?_
        section_source := ?_ }
    · rw [coversIndexFun_iff, hTp_norm]
      refine ⟨fun t ht ↦ by
        dsimp only [ξ]
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt ht.1.le]
        exact ht.1, fun a ha b hb _ ↦ ?_⟩
      dsimp only [ξ]
      have ha_sq : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt ha.1.le]
      have hb_sq : (b ^ (1 / 2 : ℝ)) ^ 2 = b := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hb.1.le]
      rw [ha_sq, hb_sq, Real.rpow_one, Real.rpow_one, div_self ha.1.ne', div_self hb.1.ne']
    · intro i
      refine ⟨Real.sqrt 2 • RKHS.kerFun H i 1, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), twoPointRKHS_kerFun_one,
          PiLp.norm_single]
        norm_num
      · have hcfc_eq : cfc ξ (popCovOp H p) =
            (Real.sqrt (1 / 2 : ℝ)) • (1 : H →L[ℝ] H) := by
          have halg : popCovOp H p = algebraMap ℝ (H →L[ℝ] H) (1 / 2 : ℝ) := by
            rw [hTp_eq, Algebra.algebraMap_eq_smul_one]
          rw [halg, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
          dsimp only [ξ]
          rw [← Real.sqrt_eq_rpow]
        rw [hcfc_eq, smul_apply, one_apply_eq_self, smul_smul,
          ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num
  · refine ⟨fun t ↦ rfl, rfl, fun _ _ _ _ hab ↦ hab, ?_, Real.sqrt_zero,
      isOperatorMonotoneOn_sqrt.{0} (κ₀ ^ 2)⟩
    rw [isOperatorLipschitzOn_iff.{0}]
    refine ⟨one_pos.le, continuous_id.continuousOn, fun K _ _ _ U V _ _ _ _ ↦ ?_⟩
    rw [show cfc id U = cfc (fun t : ℝ ↦ t) U from rfl,
      show cfc id V = cfc (fun t : ℝ ↦ t) V from rfl, cfc_id' ℝ U, cfc_id' ℝ V, one_mul]
  · simpa only [Nat.cast_ofNat] using
      isRegularizationFilter_iteratedLavrentievFilter (k := 3) (by decide)
  · simpa only [Nat.cast_ofNat] using
      hasQualification_iteratedLavrentievFilter (k := 3) (by decide)
  · rw [coversIndexFun_iff]
    refine ⟨fun t ht ↦ mul_pos ht.1 (Real.rpow_pos_of_pos ht.1 _), fun a ha b hb hab ↦ ?_⟩
    have hrew : ∀ t : ℝ, 0 < t → t ^ (3 : ℝ) / (id t * t ^ (3 / 2 : ℝ)) = Real.sqrt t :=
      fun t ht ↦ by
        rw [show id t = t ^ (1 : ℝ) by rw [id_eq, Real.rpow_one], ← Real.rpow_add ht,
          ← Real.rpow_sub ht, Real.sqrt_eq_rpow]
        norm_num
    dsimp only
    rw [hrew a ha.1, hrew b hb.1]
    exact Real.sqrt_le_sqrt hab
  · rw [coversIndexFun_iff]
    refine ⟨fun t ht ↦ Real.sqrt_pos.mpr ht.1, fun a ha b hb hab ↦ ?_⟩
    have hrew : ∀ t : ℝ, 0 < t → t ^ (1 : ℝ) / Real.sqrt t = Real.sqrt t := fun t ht ↦ by
      rw [Real.rpow_one]
      exact div_eq_iff (Real.sqrt_pos.mpr ht).ne' |>.mpr (Real.mul_self_sqrt ht.le).symm
    dsimp only
    rw [hrew a ha.1, hrew b hb.1]
    exact Real.sqrt_le_sqrt hab
  · have hcfc_eq : cfc φ_F (popCovOp H p) =
        ((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) • (1 : H →L[ℝ] H) := by
      have halg : popCovOp H p = algebraMap ℝ (H →L[ℝ] H) (1 / 2 : ℝ) := by
        rw [hTp_eq, Algebra.algebraMap_eq_smul_one]
      rw [halg, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
    have hs2 : Real.sqrt (1 / 2 : ℝ) * Real.sqrt 2 = 1 := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    rw [hcfc_eq, smul_apply, one_apply_eq_self]
    dsimp only [H] at *
    ext j
    fin_cases j
    · change (3 / 2 : ℝ) = ((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) * (3 * Real.sqrt 2)
      calc (3 / 2 : ℝ) = (3 / 2 : ℝ) * (Real.sqrt (1 / 2 : ℝ) * Real.sqrt 2) := by
            rw [hs2, mul_one]
        _ = ((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) * (3 * Real.sqrt 2) := by ring
    · change (1 / 2 : ℝ) = ((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) * Real.sqrt 2
      calc (1 / 2 : ℝ) = (1 / 2 : ℝ) * (Real.sqrt (1 / 2 : ℝ) * Real.sqrt 2) := by
            rw [hs2, mul_one]
        _ = ((1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ)) * Real.sqrt 2 := by ring

end DomainWitness

end Papers.arxiv_2308_07887

end
