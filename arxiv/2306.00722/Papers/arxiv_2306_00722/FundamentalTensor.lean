module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjors Heefer, Christian Pfeifer, Antonio
   Reggio, Andrea Fuster, "A Cosmological Unicorn Solution to Finsler Gravity", arXiv:2306.00722
   (v2), https://arxiv.org/abs/2306.00722v2, DOI: https://doi.org/10.1103/PhysRevD.108.064051.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00722.Defs
public import Papers.arxiv_2306_00722.UnicornMetrics
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.QuadraticForm.Radical

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Fundamental Tensor, Geodesic Spray, and Nonlinear Connection of Modified Unicorn Metrics

Explicit fiber calculus of the fundamental tensor $g_{\mu\nu}$, its inverse $g^{\mu\nu}$, the
geodesic spray $G^\mu$ (Eqs. (24)--(26)), and the Cartan nonlinear connection coefficients
$N^\mu_\nu$ for the modified unicorn spacetime metrics $F(x, y)$ from Heefer, Pfeifer, Reggio,
and Fuster, *A Cosmological Unicorn Solution to Finsler Gravity* (`arXiv:2306.00722v2`),
Sec. 4.2.2--4.3 and Appendix A, proved under standard Lean axioms.

## Main declarations

- **Spatial quadratic matrix and fiber gradients**: `spatialQuadMatrix`,
  `quad_eq_dotProduct_spatialQuadMatrix`, `hasFDerivAt_quadraticForm_fin3`,
  `isUnit_spatialQuadMatrix_iff`, `unicornSignedRoot`, `unicornSpatialGrad`,
  `hasFDerivAt_unicornSignedRoot`, `hasFDerivAt_unicornSpatialGrad`,
  `sum_sign_inv_spatialQuadMatrix_mul_unicornSpatialGrad`,
  `sum_inv_spatialQuadMatrix_unicornSpatialGrad_quad`.
- **Fundamental tensor and inverse**: `unicornHalfSqKernel`, `unicornReducedMetric`,
  `velDerivHalfSq_modifiedUnicornMetric_zero`, `velDerivHalfSq_modifiedUnicornMetric_succ`,
  `loweredVel_modifiedUnicornMetric_zero`, `loweredVel_modifiedUnicornMetric_succ`,
  `fundamentalMatrix_modifiedUnicornMetric`, `contDiffAt_halfSq_modifiedUnicornMetric`,
  `unicornReducedMetricInv`, `unicornReducedMetric_mul_inv`, `unicornReducedMetric_inv`,
  `isUnit_fundamentalMatrix_modifiedUnicornMetric`, `fundamentalMatrix_modifiedUnicornMetric_inv`.
- **Geodesic spray and nonlinear connection**: `sprayRHS_modifiedUnicornMetric_zero`,
  `sprayRHS_modifiedUnicornMetric_succ`, `geodesicSpray_modifiedUnicornMetric_zero`,
  `geodesicSpray_modifiedUnicornMetric_succ`, `differentiableAt_sprayCoeff_modifiedUnicornMetric`,
  `nonlinearConnCoeff_modifiedUnicornMetric_zero_zero`,
  `nonlinearConnCoeff_modifiedUnicornMetric_zero_succ`,
  `nonlinearConnCoeff_modifiedUnicornMetric_succ_zero`,
  `nonlinearConnCoeff_modifiedUnicornMetric_succ_succ`.

## Source correspondence

- `Revision4__journal_proofs_corrections_.tex` (`arXiv:2306.00722v2`), Sec. 4.2.2--4.3, Eqs.
  (24)--(26), Proposition 5 proof & Appendix A: `spatialQuadMatrix`, `unicornReducedMetric`,
  `fundamentalMatrix_modifiedUnicornMetric`, `unicornReducedMetricInv`,
  `fundamentalMatrix_modifiedUnicornMetric_inv`, `geodesicSpray_modifiedUnicornMetric_zero`,
  `geodesicSpray_modifiedUnicornMetric_succ`, `nonlinearConnCoeff_modifiedUnicornMetric_*`.

## Formalization Notes

None.
-/

public section

open Filter Set Matrix
open scoped Topology ContDiff

namespace Papers.arxiv_2306_00722

/-! ### 1. Spatial Matrix `spatialQuadMatrix` and Gradient Vector `unicornSpatialGrad` -/

section SpatialCalculus

private lemma hasFDerivAt_congr_fun_deriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₁ f₂ : E → F} {L₁ L₂ : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f₁ L₁ x) (hf : ∀ z, f₂ z = f₁ z) (hL : ∀ v, L₂ v = L₁ v) :
    HasFDerivAt f₂ L₂ x := by
  rwa [show f₂ = f₁ from funext hf, show L₂ = L₁ from ContinuousLinearMap.ext hL]

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} {du dv : E →L[ℝ] ℝ} {x : E}
    (hu : HasFDerivAt u du x) (hv : HasFDerivAt v dv x) (hv0 : v x ≠ 0) :
    HasFDerivAt (fun z ↦ u z / v z) ((v x ^ 2)⁻¹ • (v x • du - u x • dv)) x := by
  refine hasFDerivAt_congr_fun_deriv (hu.mul ((hasDerivAt_inv hv0).comp_hasFDerivAt x hv))
    (fun z ↦ div_eq_mul_inv (u z) (v z)) fun w ↦ ?_
  simp only [Function.comp_apply, FunLike.coe_smul, Pi.smul_apply, sub_apply, add_apply,
    smul_eq_mul]
  field_simp [hv0]; ring

private lemma single_zero_zero :
    (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) 0 = 1 := by simp

private lemma single_zero_succ (j : Fin 3) :
    (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) j.succ = 0 := by simp

private lemma single_succ_zero (i : Fin 3) :
    (EuclideanSpace.single i.succ (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
  simp [Fin.succ_ne_zero]

private lemma single_succ_succ (i j : Fin 3) :
    (EuclideanSpace.single i.succ (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) j.succ =
      if j = i then 1 else 0 := by simp [Fin.succ_inj]

/-- Symmetric `3 × 3` matrix `ϕ_{ij}` associated to the spatial quadratic form `ϕ` so that
`ϕ(v) = ϕ_{ij} v^i v^j` (Sec. 4.3, line 510). -/
noncomputable def spatialQuadMatrix (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • LinearMap.BilinForm.toMatrix' ϕ.polarBilin

/-- Definitional formula for `spatialQuadMatrix`. -/
theorem spatialQuadMatrix_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    spatialQuadMatrix ϕ = (1 / 2 : ℝ) • LinearMap.BilinForm.toMatrix' ϕ.polarBilin := by rfl

/-- Entrywise evaluation of `spatialQuadMatrix`. -/
@[simp, grind =]
theorem spatialQuadMatrix_apply (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (i j : Fin 3) :
    spatialQuadMatrix ϕ i j = (1 / 2 : ℝ) * ϕ.polarBilin (Pi.single i 1) (Pi.single j 1) := by
  simp [spatialQuadMatrix_def, LinearMap.BilinForm.toMatrix'_apply]

/-- `spatialQuadMatrix ϕ` is symmetric. -/
theorem isSymm_spatialQuadMatrix (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    (spatialQuadMatrix ϕ).IsSymm := by
  ext i j
  simp only [transpose_apply, spatialQuadMatrix_apply, QuadraticMap.polarBilin_apply_apply]
  rw [QuadraticMap.polar_comm]

/-- Representation `ϕ(v) = v ⬝ᵥ (spatialQuadMatrix ϕ *ᵥ v)` of the spatial quadratic form. -/
theorem quad_eq_dotProduct_spatialQuadMatrix (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
    ϕ v = v ⬝ᵥ (spatialQuadMatrix ϕ *ᵥ v) := by
  have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
  have hpolar : ϕ.polarBilin v v = 2 * ϕ v := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self]; ring
  have hexp : ϕ.polarBilin v v =
      ∑ i : Fin 3, ∑ j : Fin 3, v i * (ϕ.polarBilin (Pi.single i 1) (Pi.single j 1) * v j) := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar_comm]; ring
  have hdot : v ⬝ᵥ (spatialQuadMatrix ϕ *ᵥ v) = (1 / 2 : ℝ) * ϕ.polarBilin v v := by
    rw [hexp, Finset.mul_sum]
    simp only [dotProduct, mulVec, spatialQuadMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Double-sum expansion `ϕ(v) = ∑ i, ∑ j, spatialQuadMatrix ϕ i j * v i * v j`. -/
theorem quad_eq_sum_spatialQuadMatrix (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
    ϕ v = ∑ i : Fin 3, ∑ j : Fin 3, spatialQuadMatrix ϕ i j * v i * v j := by
  rw [quad_eq_dotProduct_spatialQuadMatrix]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fréchet derivative of a quadratic form `ϕ` on `Fin 3 → ℝ`: `Dϕ(v)(w) = 2 ϕ_{ij} v^j w^i`. -/
theorem hasFDerivAt_quadraticForm_fin3 (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
    HasFDerivAt ϕ
      (∑ i : Fin 3, (2 * ∑ j : Fin 3, spatialQuadMatrix ϕ i j * v j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) v := by
  let pL : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  have hterm : ∀ i j : Fin 3,
      HasFDerivAt (fun w : Fin 3 → ℝ ↦ spatialQuadMatrix ϕ i j * w i * w j)
        (spatialQuadMatrix ϕ i j • (v j • pL i + v i • pL j)) v := fun i j ↦ by
    refine hasFDerivAt_congr_fun_deriv
      ((((pL i).hasFDerivAt (x := v)).mul ((pL j).hasFDerivAt (x := v))).const_smul
        (spatialQuadMatrix ϕ i j))
      (fun w ↦ by
        simp only [pL, Pi.smul_apply, Pi.mul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        ring)
      fun u ↦ ?_
    simp only [pL, add_apply, ContinuousLinearMap.proj_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]; ring
  refine hasFDerivAt_congr_fun_deriv
    (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hterm i j)
    (fun w ↦ quad_eq_sum_spatialQuadMatrix ϕ w) fun u ↦ ?_
  have hsymm : ∀ i j : Fin 3, spatialQuadMatrix ϕ j i = spatialQuadMatrix ϕ i j :=
    fun i j ↦ Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) i j
  simp only [add_apply, ContinuousLinearMap.proj_apply, FunLike.coe_smul, Pi.smul_apply, pL,
    smul_eq_mul, Fin.sum_univ_three]
  rw [hsymm 0 1, hsymm 0 2, hsymm 1 2]; ring

/-- `spatialQuadMatrix ϕ` is invertible (`IsUnit`) if and only if `ϕ` is nondegenerate. -/
theorem isUnit_spatialQuadMatrix_iff (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    IsUnit (spatialQuadMatrix ϕ) ↔ ϕ.Nondegenerate := by
  have htoBilin :
      Matrix.toLinearMap₂' ℝ (LinearMap.BilinForm.toMatrix' ϕ.polarBilin) = ϕ.polarBilin :=
    LinearMap.BilinForm.toMatrix'.symm_apply_apply ϕ.polarBilin
  rw [← QuadraticMap.nondegenerate_polar_iff, ← htoBilin, Matrix.nondegenerate_toLinearMap₂'_iff,
    ← Matrix.Nondegenerate.smul_iff (t := (1 / 2 : ℝ)) (by norm_num), ← spatialQuadMatrix_def,
    Matrix.nondegenerate_iff_det_ne_zero, ← isUnit_iff_ne_zero, Matrix.isUnit_iff_isUnit_det]

/-- Signed spatial square root `s(y) = sgn(ϕ(ŷ)) √|ϕ(ŷ)|` so that
`unicornDenom ϕ y = |y^0| + unicornSignedRoot ϕ y` and `s(y)² = |ϕ(ŷ)|`. -/
noncomputable def unicornSignedRoot (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.sign (ϕ (spatialVec y)) * Real.sqrt |ϕ (spatialVec y)|

/-- Definitional formula for `unicornSignedRoot`. -/
theorem unicornSignedRoot_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    unicornSignedRoot ϕ y =
      Real.sign (ϕ (spatialVec y)) * Real.sqrt |ϕ (spatialVec y)| := by rfl

/-- Decomposition `unicornDenom ϕ y = |y^0| + unicornSignedRoot ϕ y`. -/
theorem unicornDenom_eq_abs_add_unicornSignedRoot (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    unicornDenom ϕ y = |y 0| + unicornSignedRoot ϕ y := by
  rw [unicornDenom_def, unicornSignedRoot_def]

private lemma sign_sq_of_ne_zero {r : ℝ} (hr : r ≠ 0) : Real.sign r ^ 2 = 1 := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg]; norm_num
  · exact absurd rfl hr
  · rw [Real.sign_of_pos hpos]; norm_num

private lemma sign_ne_zero_of_ne_zero {r : ℝ} (hr : r ≠ 0) : Real.sign r ≠ 0 := by
  intro h0; have h1 := sign_sq_of_ne_zero hr; rw [h0] at h1; norm_num at h1

private lemma sign_mul_abs_eq (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
  · simp
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring

private lemma sign_mul_self_eq_abs (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
  · simp
  · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring

/-- Squaring `unicornSignedRoot ϕ y` recovers `|ϕ(spatialVec y)|`. -/
@[simp, grind =]
theorem unicornSignedRoot_sq (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    unicornSignedRoot ϕ y ^ 2 = |ϕ (spatialVec y)| := by
  rw [unicornSignedRoot_def, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  by_cases h0 : ϕ (spatialVec y) = 0
  · simp [h0]
  · rw [sign_sq_of_ne_zero h0, one_mul]

/-- `unicornSignedRoot ϕ y` is nonzero whenever `ϕ(spatialVec y) ≠ 0`. -/
theorem unicornSignedRoot_ne_zero {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) :
    unicornSignedRoot ϕ y ≠ 0 := by
  intro hs
  have hsq : unicornSignedRoot ϕ y ^ 2 = 0 := by rw [hs]; ring
  rw [unicornSignedRoot_sq, abs_eq_zero] at hsq
  exact hϕy hsq

/-- Multiplying `unicornSignedRoot ϕ y` by `sgn(ϕ(ŷ))` recovers `√|ϕ(ŷ)|`. -/
theorem sign_mul_unicornSignedRoot (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    Real.sign (ϕ (spatialVec y)) * unicornSignedRoot ϕ y = Real.sqrt |ϕ (spatialVec y)| := by
  rw [unicornSignedRoot_def, ← mul_assoc]
  by_cases h0 : ϕ (spatialVec y) = 0
  · simp [h0]
  · rw [show Real.sign (ϕ (spatialVec y)) * Real.sign (ϕ (spatialVec y)) = 1 by
      simpa [sq] using sign_sq_of_ne_zero h0, one_mul]

/-- Normalized spatial gradient `u_i(y) = (ϕ_{ik} y^{k+1}) / √|ϕ(ŷ)| = ∂̄_{i+1} s(y)`. -/
noncomputable def unicornSpatialGrad (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) : ℝ :=
  (∑ k : Fin 3, spatialQuadMatrix ϕ i k * y k.succ) / Real.sqrt |ϕ (spatialVec y)|

/-- Definitional formula for `unicornSpatialGrad`. -/
theorem unicornSpatialGrad_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    unicornSpatialGrad ϕ y i =
      (∑ k : Fin 3, spatialQuadMatrix ϕ i k * y k.succ) / Real.sqrt |ϕ (spatialVec y)| := by rfl

private lemma sum_sign_spatialQuadMatrix_mul_spatial {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (i : Fin 3) :
    ∑ k : Fin 3, Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i k * y k.succ =
      unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y i := by
  have hsqrt_ne : Real.sqrt |ϕ (spatialVec y)| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hϕy)).ne'
  have h1 : ∑ k : Fin 3, spatialQuadMatrix ϕ i k * y k.succ =
      Real.sqrt |ϕ (spatialVec y)| * unicornSpatialGrad ϕ y i := by
    rw [unicornSpatialGrad_def, mul_div_cancel₀ _ hsqrt_ne]
  calc
    ∑ k : Fin 3, Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i k * y k.succ
      = Real.sign (ϕ (spatialVec y)) * ∑ k : Fin 3, spatialQuadMatrix ϕ i k * y k.succ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y i := by
        rw [h1, ← sign_mul_unicornSignedRoot ϕ y]
        linear_combination unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y i *
          sign_sq_of_ne_zero hϕy

private lemma hasFDerivAt_quad_spatialVec (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) ↦ ϕ (spatialVec w))
      (∑ i : Fin 3, (2 * ∑ k : Fin 3, spatialQuadMatrix ϕ i k * y k.succ) •
        EuclideanSpace.proj (𝕜 := ℝ) i.succ) y := by
  have hsp : HasFDerivAt spatialVec spatialVecCLM y := by
    rw [show spatialVec = ⇑spatialVecCLM from funext fun w ↦ (spatialVecCLM_apply w).symm]
    exact spatialVecCLM.hasFDerivAt (x := y)
  refine hasFDerivAt_congr_fun_deriv
    ((hasFDerivAt_quadraticForm_fin3 ϕ (spatialVec y)).comp y hsp) (fun _ ↦ rfl) fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, spatialVecCLM_apply,
    spatialVec_apply, PiLp.proj_apply, smul_eq_mul]

private lemma eventually_sign_quad_eq {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) :
    ∀ᶠ w in 𝓝 y, Real.sign (ϕ (spatialVec w)) = Real.sign (ϕ (spatialVec y)) := by
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin 4) ↦ ϕ (spatialVec w)) :=
    (continuous_quadraticForm_fin3 ϕ).comp continuous_spatialVec
  rcases lt_trichotomy (ϕ (spatialVec y)) 0 with hneg | hzero | hpos
  · filter_upwards [(isOpen_gt' (0 : ℝ)).preimage hcont |>.mem_nhds hneg] with w hw
    rw [Real.sign_of_neg hw, Real.sign_of_neg hneg]
  · exact absurd hzero hϕy
  · filter_upwards [(isOpen_lt' (0 : ℝ)).preimage hcont |>.mem_nhds hpos] with w hw
    rw [Real.sign_of_pos hw, Real.sign_of_pos hpos]

/-- Fréchet derivative of `unicornSignedRoot ϕ` at `y` when `ϕ(spatialVec y) ≠ 0`:
`D(unicornSignedRoot ϕ)(y)(v) = ∑ i : Fin 3, unicornSpatialGrad ϕ y i * v i.succ`. -/
theorem hasFDerivAt_unicornSignedRoot {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) :
    HasFDerivAt (unicornSignedRoot ϕ)
      (∑ i : Fin 3, unicornSpatialGrad ϕ y i • EuclideanSpace.proj (𝕜 := ℝ) i.succ) y := by
  set ε := Real.sign (ϕ (spatialVec y))
  have hε2 : ε * ε = 1 := by simpa [ε, sq] using sign_sq_of_ne_zero hϕy
  have hsqrt_ne : Real.sqrt |ϕ (spatialVec y)| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hϕy)).ne'
  have hεϕ_eq : ε * ϕ (spatialVec y) = |ϕ (spatialVec y)| := sign_mul_self_eq_abs _
  have hεϕ_ne : ε * ϕ (spatialVec y) ≠ 0 := by rw [hεϕ_eq]; exact abs_ne_zero.mpr hϕy
  have heq : unicornSignedRoot ϕ =ᶠ[𝓝 y] fun w ↦ ε * Real.sqrt (ε * ϕ (spatialVec w)) := by
    filter_upwards [eventually_sign_quad_eq hϕy] with w hw
    rw [unicornSignedRoot_def, ← sign_mul_self_eq_abs (ϕ (spatialVec w)), hw]
  have hd_inner : HasFDerivAt (fun w ↦ ε * ϕ (spatialVec w))
      (ε • ∑ i : Fin 3, (2 * ∑ k : Fin 3, spatialQuadMatrix ϕ i k * y k.succ) •
        EuclideanSpace.proj (𝕜 := ℝ) i.succ) y :=
    hasFDerivAt_congr_fun_deriv ((hasFDerivAt_quad_spatialVec ϕ y).const_smul ε)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [heq.hasFDerivAt_iff]
  refine hasFDerivAt_congr_fun_deriv
    (((Real.hasDerivAt_sqrt hεϕ_ne).comp_hasFDerivAt y hd_inner).const_smul ε)
    (fun _ ↦ rfl) fun v ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply,
    unicornSpatialGrad_def, hεϕ_eq, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hsqrt_ne]
  rw [show ε ^ 2 = 1 from sign_sq_of_ne_zero hϕy]
  simp only [Fin.sum_univ_three]; ring

/-- Contraction `∑ i : Fin 3, unicornSpatialGrad ϕ y i * y i.succ = unicornSignedRoot ϕ y`. -/
theorem sum_unicornSpatialGrad_mul_spatial {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) :
    ∑ i : Fin 3, unicornSpatialGrad ϕ y i * y i.succ = unicornSignedRoot ϕ y := by
  have hsqrt_ne : Real.sqrt |ϕ (spatialVec y)| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hϕy)).ne'
  have hnum : ∑ i : Fin 3, (∑ k : Fin 3, spatialQuadMatrix ϕ i k * y k.succ) * y i.succ =
      ϕ (spatialVec y) := by
    rw [quad_eq_sum_spatialQuadMatrix]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [spatialVec_apply]; ring
  calc
    ∑ i : Fin 3, unicornSpatialGrad ϕ y i * y i.succ
      = (∑ i : Fin 3, (∑ k : Fin 3, spatialQuadMatrix ϕ i k * y k.succ) * y i.succ) /
          Real.sqrt |ϕ (spatialVec y)| := by
        simp only [unicornSpatialGrad_def, div_mul_eq_mul_div, ← Finset.sum_div]
    _ = (Real.sign (ϕ (spatialVec y)) * (Real.sqrt |ϕ (spatialVec y)| ^ 2)) /
          Real.sqrt |ϕ (spatialVec y)| := by
        rw [hnum, Real.sq_sqrt (abs_nonneg _), sign_mul_abs_eq]
    _ = unicornSignedRoot ϕ y := by rw [unicornSignedRoot_def]; field_simp [hsqrt_ne]

/-- Fréchet derivative of `unicornSpatialGrad ϕ · i` at `y` when `ϕ(spatialVec y) ≠ 0`. -/
theorem hasFDerivAt_unicornSpatialGrad {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (i : Fin 3) :
    HasFDerivAt (fun w ↦ unicornSpatialGrad ϕ w i)
      ((unicornSignedRoot ϕ y)⁻¹ •
        ∑ j : Fin 3, (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i j -
          unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y j) •
          EuclideanSpace.proj (𝕜 := ℝ) j.succ) y := by
  set ε := Real.sign (ϕ (spatialVec y))
  have hε2 : ε * ε = 1 := by simpa [ε, sq] using sign_sq_of_ne_zero hϕy
  have hε_ne : ε ≠ 0 := sign_ne_zero_of_ne_zero hϕy
  have hsqrt_eq : (fun w ↦ Real.sqrt |ϕ (spatialVec w)|) =ᶠ[𝓝 y]
      fun w ↦ ε * unicornSignedRoot ϕ w := by
    filter_upwards [eventually_sign_quad_eq hϕy] with w hw
    rw [← sign_mul_unicornSignedRoot ϕ w, hw]
  have hd_sqrt : HasFDerivAt (fun w ↦ Real.sqrt |ϕ (spatialVec w)|)
      (ε • ∑ j : Fin 3, unicornSpatialGrad ϕ y j • EuclideanSpace.proj (𝕜 := ℝ) j.succ) y :=
    hsqrt_eq.hasFDerivAt_iff.mpr ((hasFDerivAt_unicornSignedRoot hϕy).const_smul ε)
  have hd_num : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 4) ↦ ∑ k : Fin 3, spatialQuadMatrix ϕ i k * w k.succ)
      (∑ j : Fin 3, spatialQuadMatrix ϕ i j • EuclideanSpace.proj (𝕜 := ℝ) j.succ) y :=
    HasFDerivAt.fun_sum fun j _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) j.succ).hasFDerivAt (x := y)).const_smul
        (spatialQuadMatrix ϕ i j)
  have hsqrt_ne : Real.sqrt |ϕ (spatialVec y)| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hϕy)).ne'
  have hs_ne : unicornSignedRoot ϕ y ≠ 0 := unicornSignedRoot_ne_zero hϕy
  refine hasFDerivAt_congr_fun_deriv (hasFDerivAt_div_real hd_num hd_sqrt hsqrt_ne)
    (fun _ ↦ rfl) fun v ↦ ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, sub_apply, FunLike.coe_smul, Pi.smul_apply,
    PiLp.proj_apply, smul_eq_mul]
  have hnum_val : ∑ k : Fin 3, spatialQuadMatrix ϕ i k * y k.succ =
      Real.sqrt |ϕ (spatialVec y)| * unicornSpatialGrad ϕ y i := by
    rw [unicornSpatialGrad_def, mul_div_cancel₀ _ hsqrt_ne]
  rw [hnum_val, show Real.sqrt |ϕ (spatialVec y)| = ε * unicornSignedRoot ϕ y from
    (sign_mul_unicornSignedRoot ϕ y).symm]
  field_simp [hs_ne, hε_ne]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    linear_combination spatialQuadMatrix ϕ i j * v j.succ * hε2

/-- Contracting `(spatialQuadMatrix ϕ)⁻¹` with `unicornSpatialGrad ϕ y` recovers
`y i.succ / √|ϕ(ŷ)|` when `ϕ(ŷ) ≠ 0`. -/
theorem sum_inv_spatialQuadMatrix_mul_unicornSpatialGrad {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕ : ϕ.Nondegenerate) (hϕy : ϕ (spatialVec y) ≠ 0)
    (i : Fin 3) :
    ∑ k : Fin 3, (spatialQuadMatrix ϕ)⁻¹ i k * unicornSpatialGrad ϕ y k =
      y i.succ / Real.sqrt |ϕ (spatialVec y)| := by
  have hsqrt_ne : Real.sqrt |ϕ (spatialVec y)| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hϕy)).ne'
  have hu : IsUnit (spatialQuadMatrix ϕ).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp ((isUnit_spatialQuadMatrix_iff ϕ).mpr hϕ)
  refine (eq_div_iff hsqrt_ne).mpr ?_
  calc
    (∑ k : Fin 3, (spatialQuadMatrix ϕ)⁻¹ i k * unicornSpatialGrad ϕ y k) *
        Real.sqrt |ϕ (spatialVec y)|
      = ∑ k : Fin 3, (spatialQuadMatrix ϕ)⁻¹ i k *
          (unicornSpatialGrad ϕ y k * Real.sqrt |ϕ (spatialVec y)|) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin 3, (spatialQuadMatrix ϕ)⁻¹ i k *
          ∑ l : Fin 3, spatialQuadMatrix ϕ k l * y l.succ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [unicornSpatialGrad_def, div_mul_cancel₀ _ hsqrt_ne]
    _ = ∑ l : Fin 3, ((spatialQuadMatrix ϕ)⁻¹ * spatialQuadMatrix ϕ) i l * y l.succ := by
        simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = y i.succ := by
        rw [Matrix.nonsing_inv_mul _ hu]; simp [Matrix.one_apply]

/-- Signed inverse-matrix contraction
`∑ k, sgn(ϕ(ŷ)) (spatialQuadMatrix ϕ)⁻¹_{ik} u_k = y^{i+1} / s(y)`. -/
theorem sum_sign_inv_spatialQuadMatrix_mul_unicornSpatialGrad {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕ : ϕ.Nondegenerate) (hϕy : ϕ (spatialVec y) ≠ 0)
    (i : Fin 3) :
    ∑ k : Fin 3, Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ i k *
        unicornSpatialGrad ϕ y k =
      y i.succ / unicornSignedRoot ϕ y := by
  have hs_ne : unicornSignedRoot ϕ y ≠ 0 := unicornSignedRoot_ne_zero hϕy
  have hsqrt_ne : Real.sqrt |ϕ (spatialVec y)| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hϕy)).ne'
  have hε_ne : Real.sign (ϕ (spatialVec y)) ≠ 0 := sign_ne_zero_of_ne_zero hϕy
  have hsum : ∑ k : Fin 3, Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ i k *
        unicornSpatialGrad ϕ y k =
      Real.sign (ϕ (spatialVec y)) *
        ∑ k : Fin 3, (spatialQuadMatrix ϕ)⁻¹ i k * unicornSpatialGrad ϕ y k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, sum_inv_spatialQuadMatrix_mul_unicornSpatialGrad hϕ hϕy i,
    ← sign_mul_unicornSignedRoot ϕ y]
  field_simp [hs_ne, hsqrt_ne, hε_ne]

/-- Quadratic unit normalization
`∑ i, ∑ j, sgn(ϕ(ŷ)) (spatialQuadMatrix ϕ)⁻¹_{ij} u_i u_j = 1`. -/
theorem sum_inv_spatialQuadMatrix_unicornSpatialGrad_quad {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕ : ϕ.Nondegenerate) (hϕy : ϕ (spatialVec y) ≠ 0) :
    ∑ i : Fin 3, ∑ j : Fin 3,
      Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ i j *
        unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y j = 1 := by
  have hs_ne : unicornSignedRoot ϕ y ≠ 0 := unicornSignedRoot_ne_zero hϕy
  calc
    ∑ i : Fin 3, ∑ j : Fin 3,
        Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ i j *
          unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y j
      = ∑ i : Fin 3, unicornSpatialGrad ϕ y i *
          ∑ j : Fin 3, Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ i j *
            unicornSpatialGrad ϕ y j :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i : Fin 3, unicornSpatialGrad ϕ y i * (y i.succ / unicornSignedRoot ϕ y) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [sum_sign_inv_spatialQuadMatrix_mul_unicornSpatialGrad hϕ hϕy i]
    _ = (∑ i : Fin 3, unicornSpatialGrad ϕ y i * y i.succ) / unicornSignedRoot ϕ y := by
        simp only [← mul_div_assoc, ← Finset.sum_div]
    _ = 1 := by rw [sum_unicornSpatialGrad_mul_spatial hϕy, div_self hs_ne]

end SpatialCalculus

/-! ### 2. Velocity Derivatives and Fundamental Tensor `unicornReducedMetric` -/

section FundamentalTensor

/-- Two-variable energy kernel `H(t, s) = (1 / 2) (t + s)² exp(2 t / (t + s))` governing
`halfSq (modifiedUnicornMetric f ϕ x)` off the light cone. -/
noncomputable def unicornHalfSqKernel (t s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (t + s) ^ 2 * Real.exp (2 * t / (t + s))

/-- Definitional formula for `unicornHalfSqKernel`. -/
theorem unicornHalfSqKernel_def (t s : ℝ) :
    unicornHalfSqKernel t s = (1 / 2 : ℝ) * (t + s) ^ 2 * Real.exp (2 * t / (t + s)) := by rfl

private lemma hasFDerivAt_exp_ratio {t s : ℝ} (hD : t + s ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ Real.exp (2 * p.1 / (p.1 + p.2)))
      (Real.exp (2 * t / (t + s)) •
        (((2 * s / (t + s) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) -
         ((2 * t / (t + s) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) (t, s) := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hnum : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * p.1) ((2 : ℝ) • fstL) (t, s) :=
    hasFDerivAt_congr_fun_deriv ((fstL.hasFDerivAt (x := (t, s))).const_smul (2 : ℝ))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hden : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 + p.2) (fstL + sndL) (t, s) :=
    (fstL.hasFDerivAt (x := (t, s))).add (sndL.hasFDerivAt (x := (t, s)))
  have hexp := (Real.hasDerivAt_exp (2 * t / (t + s))).comp_hasFDerivAt (t, s)
    (hasFDerivAt_div_real hnum hden hD)
  refine hasFDerivAt_congr_fun_deriv hexp (fun _ ↦ rfl) fun v ↦ ?_
  simp only [fstL, sndL, FunLike.coe_smul, Pi.smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hD]; ring

/-- First Fréchet derivative of `unicornHalfSqKernel`:
`∂_t H = (t + 2 s) exp(2 t / (t + s))` and `∂_s H = s exp(2 t / (t + s))`. -/
theorem hasFDerivAt_unicornHalfSqKernel {t s : ℝ} (hD : t + s ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ unicornHalfSqKernel p.1 p.2)
      (((t + 2 * s) * Real.exp (2 * t / (t + s))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (s * Real.exp (2 * t / (t + s))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, s) := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hsum : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 + p.2) (fstL + sndL) (t, s) :=
    (fstL.hasFDerivAt (x := (t, s))).add (sndL.hasFDerivAt (x := (t, s)))
  have hsq : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (p.1 + p.2) ^ 2)
      ((t + s) • (fstL + sndL)) (t, s) :=
    hasFDerivAt_congr_fun_deriv ((hsum.mul hsum).const_smul (1 / 2 : ℝ))
      (fun p ↦ by simp [Pi.smul_apply, smul_eq_mul, sq]) fun v ↦ by
        simp only [fstL, sndL, FunLike.coe_smul, Pi.smul_apply, add_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  refine hasFDerivAt_congr_fun_deriv (hsq.mul (hasFDerivAt_exp_ratio hD))
    (fun _ ↦ rfl) fun v ↦ ?_
  simp only [fstL, sndL, FunLike.coe_smul, Pi.smul_apply, add_apply, sub_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hD]; ring

/-- Fréchet derivative of `∂_t H(t, s) = (t + 2 s) exp(2 t / (t + s))`:
`∂_t² H = ((t² + 4 t s + 5 s²) / (t + s)²) E` and `∂_s ∂_t H = (2 s² / (t + s)²) E`. -/
theorem hasFDerivAt_unicornHalfSqKernel_dt {t s : ℝ} (hD : t + s ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 + 2 * p.2) * Real.exp (2 * p.1 / (p.1 + p.2)))
      ((((t ^ 2 + 4 * t * s + 5 * s ^ 2) / (t + s) ^ 2) * Real.exp (2 * t / (t + s))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
       ((2 * s ^ 2 / (t + s) ^ 2) * Real.exp (2 * t / (t + s))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (t, s) := by
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h2snd : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * p.2) ((2 : ℝ) • sndL) (t, s) :=
    hasFDerivAt_congr_fun_deriv ((sndL.hasFDerivAt (x := (t, s))).const_smul (2 : ℝ))
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine hasFDerivAt_congr_fun_deriv
    (((fstL.hasFDerivAt (x := (t, s))).add h2snd).mul (hasFDerivAt_exp_ratio hD))
    (fun _ ↦ rfl) fun v ↦ ?_
  simp only [fstL, sndL, FunLike.coe_smul, Pi.smul_apply, Pi.add_apply, add_apply, sub_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hD]; ring

/-- Fréchet derivative of `∂_s H(t, s) = s exp(2 t / (t + s))`:
`∂_t ∂_s H = (2 s² / (t + s)²) E` and `∂_s² H = ((t² + s²) / (t + s)²) E`. -/
theorem hasFDerivAt_unicornHalfSqKernel_ds {t s : ℝ} (hD : t + s ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 * Real.exp (2 * p.1 / (p.1 + p.2)))
      (((2 * s ^ 2 / (t + s) ^ 2) * Real.exp (2 * t / (t + s))) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
       (((t ^ 2 + s ^ 2) / (t + s) ^ 2) * Real.exp (2 * t / (t + s))) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (t, s) := by
  let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  refine hasFDerivAt_congr_fun_deriv
    ((sndL.hasFDerivAt (x := (t, s))).mul (hasFDerivAt_exp_ratio hD))
    (fun _ ↦ rfl) fun v ↦ ?_
  simp only [sndL, FunLike.coe_smul, Pi.smul_apply, add_apply, sub_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hD]; ring

private lemma eventually_sign_coord0_eq {y : EuclideanSpace ℝ (Fin 4)} (hy0 : y 0 ≠ 0) :
    ∀ᶠ w in 𝓝 y, Real.sign (w 0) = Real.sign (y 0) := by
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  rcases lt_trichotomy (y 0) 0 with hneg | hzero | hpos
  · filter_upwards [(isOpen_gt' (0 : ℝ)).preimage hcont |>.mem_nhds hneg] with w hw
    rw [Real.sign_of_neg hw, Real.sign_of_neg hneg]
  · exact absurd hzero hy0
  · filter_upwards [(isOpen_lt' (0 : ℝ)).preimage hcont |>.mem_nhds hpos] with w hw
    rw [Real.sign_of_pos hw, Real.sign_of_pos hpos]

private lemma hasFDerivAt_abs_coord0 {y : EuclideanSpace ℝ (Fin 4)} (hy0 : y 0 ≠ 0) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) ↦ |w 0|)
      (Real.sign (y 0) • EuclideanSpace.proj (𝕜 := ℝ) 0) y := by
  have heq : (fun w : EuclideanSpace ℝ (Fin 4) ↦ |w 0|) =ᶠ[𝓝 y]
      fun w ↦ Real.sign (y 0) * w 0 := by
    filter_upwards [eventually_sign_coord0_eq hy0] with w hw
    rw [← sign_mul_self_eq_abs (w 0), hw]
  rw [heq.hasFDerivAt_iff]
  exact hasFDerivAt_congr_fun_deriv
    (((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := y)).const_smul (Real.sign (y 0)))
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma halfSq_modifiedUnicornMetric_eq_kernel (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hden : unicornDenom ϕ y ≠ 0) :
    FinslerGeometry.halfSq (modifiedUnicornMetric f ϕ x) y =
      f (x 0) ^ 2 * unicornHalfSqKernel |y 0| (unicornSignedRoot ϕ y) := by
  rw [FinslerGeometry.halfSq_apply, modifiedUnicornMetric_of_denom_ne_zero f ϕ x y hden,
    modifiedUnicornPreMetric_def, unicornHalfSqKernel_def,
    ← unicornDenom_eq_abs_add_unicornSignedRoot, mul_pow, mul_pow, ← Real.exp_nat_mul]
  have hexp : ((2 : ℕ) : ℝ) * (|y 0| / unicornDenom ϕ y) = 2 * |y 0| / unicornDenom ϕ y := by
    norm_num [mul_div_assoc]
  rw [hexp]; ring

private noncomputable def unicornVelGradBase (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (Real.exp (2 * |y 0| / unicornDenom ϕ y) *
      Real.sign (y 0) * (|y 0| + 2 * unicornSignedRoot ϕ y)) •
      EuclideanSpace.proj (𝕜 := ℝ) 0 +
    ∑ j : Fin 3,
      (Real.exp (2 * |y 0| / unicornDenom ϕ y) *
        unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y j) •
        EuclideanSpace.proj (𝕜 := ℝ) j.succ

private lemma hasFDerivAt_halfSq_modifiedUnicornMetric (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) :
    HasFDerivAt (FinslerGeometry.halfSq (modifiedUnicornMetric f ϕ x))
      (f (x 0) ^ 2 • unicornVelGradBase ϕ y) y := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, hden⟩
  have heq : FinslerGeometry.halfSq (modifiedUnicornMetric f ϕ x) =ᶠ[𝓝 y]
      fun w ↦ f (x 0) ^ 2 * unicornHalfSqKernel |w 0| (unicornSignedRoot ϕ w) := by
    filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy] with w hw
    exact halfSq_modifiedUnicornMetric_eq_kernel f ϕ x (mem_unicornSmoothDomain_iff.mp hw).2.2
  have hD : |y 0| + unicornSignedRoot ϕ y ≠ 0 := by
    rwa [← unicornDenom_eq_abs_add_unicornSignedRoot]
  have hpair := (hasFDerivAt_abs_coord0 hy0).prodMk (hasFDerivAt_unicornSignedRoot hϕy)
  have hcomp := ((hasFDerivAt_unicornHalfSqKernel hD).comp y hpair).const_smul (f (x 0) ^ 2)
  rw [heq.hasFDerivAt_iff]
  refine hasFDerivAt_congr_fun_deriv hcomp (fun _ ↦ rfl) fun v ↦ ?_
  simp only [unicornVelGradBase, ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', PiLp.proj_apply, ← unicornDenom_eq_abs_add_unicornSignedRoot,
    smul_eq_mul, Fin.sum_univ_three]; ring

/-- Time component (`μ = 0`) of `velDerivHalfSq (modifiedUnicornMetric f ϕ) x y`. -/
theorem velDerivHalfSq_modifiedUnicornMetric_zero (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) :
    FinslerGeometry.velDerivHalfSq (modifiedUnicornMetric f ϕ) x y (EuclideanSpace.single 0 1) =
      f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y) *
        Real.sign (y 0) * (|y 0| + 2 * unicornSignedRoot ϕ y) := by
  rw [FinslerGeometry.velDerivHalfSq_apply,
    (hasFDerivAt_halfSq_modifiedUnicornMetric f ϕ x hy).fderiv]
  simp only [unicornVelGradBase, FunLike.coe_smul, Pi.smul_apply, add_apply, FunLike.coe_sum,
    Finset.sum_apply, PiLp.proj_apply, single_zero_zero, single_zero_succ, mul_one, mul_zero,
    Finset.sum_const_zero, add_zero, smul_eq_mul]; ring

/-- Spatial component (`μ = i.succ`) of `velDerivHalfSq (modifiedUnicornMetric f ϕ) x y`. -/
theorem velDerivHalfSq_modifiedUnicornMetric_succ (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) (i : Fin 3) :
    FinslerGeometry.velDerivHalfSq (modifiedUnicornMetric f ϕ) x y
        (EuclideanSpace.single i.succ 1) =
      f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y) *
        unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y i := by
  rw [FinslerGeometry.velDerivHalfSq_apply,
    (hasFDerivAt_halfSq_modifiedUnicornMetric f ϕ x hy).fderiv]
  simp only [unicornVelGradBase, FunLike.coe_smul, Pi.smul_apply, add_apply, FunLike.coe_sum,
    Finset.sum_apply, PiLp.proj_apply, single_succ_zero, single_succ_succ, smul_eq_mul, mul_zero,
    zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

/-- Reduced `4 × 4` fundamental tensor matrix `g̃_{μν}(y)` such that
`g_{μν}(x, y) = f(x^0)² exp(2 |y^0| / D) g̃_{μν}(y)` on `unicornSmoothDomain ϕ`. -/
noncomputable def unicornReducedMetric (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν ↦
    let s := unicornSignedRoot ϕ y
    let D := unicornDenom ϕ y
    Fin.cases
      (Fin.cases ((|y 0| ^ 2 + 4 * |y 0| * s + 5 * s ^ 2) / D ^ 2)
        (fun j ↦ (2 * s ^ 2 * Real.sign (y 0) / D ^ 2) * unicornSpatialGrad ϕ y j) ν)
      (fun i ↦ Fin.cases ((2 * s ^ 2 * Real.sign (y 0) / D ^ 2) * unicornSpatialGrad ϕ y i)
        (fun j ↦ Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i j -
          (2 * |y 0| * s / D ^ 2) * unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y j) ν) μ

/-- Definitional formula for `unicornReducedMetric`. -/
theorem unicornReducedMetric_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    unicornReducedMetric ϕ y = Matrix.of fun μ ν ↦
      let s := unicornSignedRoot ϕ y
      let D := unicornDenom ϕ y
      Fin.cases
        (Fin.cases ((|y 0| ^ 2 + 4 * |y 0| * s + 5 * s ^ 2) / D ^ 2)
          (fun j ↦ (2 * s ^ 2 * Real.sign (y 0) / D ^ 2) * unicornSpatialGrad ϕ y j) ν)
        (fun i ↦ Fin.cases ((2 * s ^ 2 * Real.sign (y 0) / D ^ 2) * unicornSpatialGrad ϕ y i)
          (fun j ↦ Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i j -
            (2 * |y 0| * s / D ^ 2) * unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y j) ν)
        μ := by rfl

/-- `(0, 0)`-entry of `unicornReducedMetric`. -/
@[simp, grind =] theorem unicornReducedMetric_zero_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    unicornReducedMetric ϕ y 0 0 =
      (|y 0| ^ 2 + 4 * |y 0| * unicornSignedRoot ϕ y + 5 * unicornSignedRoot ϕ y ^ 2) /
        unicornDenom ϕ y ^ 2 := by simp [unicornReducedMetric_def]

/-- `(0, j.succ)`-entry of `unicornReducedMetric`. -/
@[simp, grind =] theorem unicornReducedMetric_zero_succ (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (j : Fin 3) :
    unicornReducedMetric ϕ y 0 j.succ =
      (2 * unicornSignedRoot ϕ y ^ 2 * Real.sign (y 0) / unicornDenom ϕ y ^ 2) *
        unicornSpatialGrad ϕ y j := by simp [unicornReducedMetric_def]

/-- `(i.succ, 0)`-entry of `unicornReducedMetric`. -/
@[simp, grind =] theorem unicornReducedMetric_succ_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    unicornReducedMetric ϕ y i.succ 0 =
      (2 * unicornSignedRoot ϕ y ^ 2 * Real.sign (y 0) / unicornDenom ϕ y ^ 2) *
        unicornSpatialGrad ϕ y i := by simp [unicornReducedMetric_def]

/-- `(i.succ, j.succ)`-entry of `unicornReducedMetric`. -/
@[simp, grind =] theorem unicornReducedMetric_succ_succ (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (i j : Fin 3) :
    unicornReducedMetric ϕ y i.succ j.succ =
      Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i j -
        (2 * |y 0| * unicornSignedRoot ϕ y / unicornDenom ϕ y ^ 2) *
          unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y j := by
  simp [unicornReducedMetric_def]

/-- `unicornReducedMetric ϕ y` is symmetric. -/
theorem isSymm_unicornReducedMetric (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    (unicornReducedMetric ϕ y).IsSymm := by
  ext μ ν
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν <;> try (simp; done)
  simp only [transpose_apply, unicornReducedMetric_succ_succ]
  rw [Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) i j]; ring

private lemma hasFDerivAt_velGradCoeff_zero {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) :
    HasFDerivAt
      (fun w ↦ Real.sign (y 0) * ((|w 0| + 2 * unicornSignedRoot ϕ w) *
        Real.exp (2 * |w 0| / (|w 0| + unicornSignedRoot ϕ w))))
      (Real.exp (2 * |y 0| / unicornDenom ϕ y) •
        (unicornReducedMetric ϕ y 0 0 • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          ∑ i : Fin 3, unicornReducedMetric ϕ y i.succ 0 • EuclideanSpace.proj (𝕜 := ℝ) i.succ))
      y := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, hden⟩
  have hD : |y 0| + unicornSignedRoot ϕ y ≠ 0 := by
    rwa [← unicornDenom_eq_abs_add_unicornSignedRoot]
  have hpair := (hasFDerivAt_abs_coord0 hy0).prodMk (hasFDerivAt_unicornSignedRoot hϕy)
  have hd := ((hasFDerivAt_unicornHalfSqKernel_dt hD).comp y hpair).const_smul (Real.sign (y 0))
  refine hasFDerivAt_congr_fun_deriv hd (fun _ ↦ rfl) fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', FunLike.coe_sum,
    Finset.sum_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply,
    unicornReducedMetric_zero_zero, unicornReducedMetric_succ_zero,
    ← unicornDenom_eq_abs_add_unicornSignedRoot, smul_eq_mul, Finset.mul_sum]
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · linear_combination -Real.exp (2 * |y 0| / unicornDenom ϕ y) *
      ((|y 0| ^ 2 + 4 * |y 0| * unicornSignedRoot ϕ y + 5 * unicornSignedRoot ϕ y ^ 2) /
        unicornDenom ϕ y ^ 2) * v 0 * sign_sq_of_ne_zero hy0
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasFDerivAt_velGradCoeff_succ {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) (j : Fin 3) :
    HasFDerivAt
      (fun w ↦ (unicornSignedRoot ϕ w *
        Real.exp (2 * |w 0| / (|w 0| + unicornSignedRoot ϕ w))) * unicornSpatialGrad ϕ w j)
      (Real.exp (2 * |y 0| / unicornDenom ϕ y) •
        (unicornReducedMetric ϕ y 0 j.succ • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          ∑ i : Fin 3,
            unicornReducedMetric ϕ y i.succ j.succ • EuclideanSpace.proj (𝕜 := ℝ) i.succ))
      y := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, hden⟩
  have hD : |y 0| + unicornSignedRoot ϕ y ≠ 0 := by
    rwa [← unicornDenom_eq_abs_add_unicornSignedRoot]
  have hs_ne : unicornSignedRoot ϕ y ≠ 0 := unicornSignedRoot_ne_zero hϕy
  have hpair := (hasFDerivAt_abs_coord0 hy0).prodMk (hasFDerivAt_unicornSignedRoot hϕy)
  have hd := ((hasFDerivAt_unicornHalfSqKernel_ds hD).comp y hpair).mul
    (hasFDerivAt_unicornSpatialGrad hϕy j)
  refine hasFDerivAt_congr_fun_deriv hd (fun _ ↦ rfl) fun v ↦ ?_
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', FunLike.coe_sum,
    Finset.sum_apply, add_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply,
    unicornReducedMetric_zero_succ, unicornReducedMetric_succ_succ,
    unicornDenom_eq_abs_add_unicornSignedRoot, smul_eq_mul]
  have hsymm : ∀ i : Fin 3, spatialQuadMatrix ϕ j i = spatialQuadMatrix ϕ i j :=
    fun i ↦ Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) i j
  simp_rw [hsymm, mul_add, Finset.mul_sum]
  rw [add_comm (∑ i : Fin 3, _), add_assoc, ← Finset.sum_add_distrib]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hD, hs_ne]; ring

/-- Explicit formula for `FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y` on
`unicornSmoothDomain ϕ`:
`g_{μν}(x, y) = f(x^0)² exp(2 |y^0| / D) g̃_{μν}(y)`. -/
theorem fundamentalMatrix_modifiedUnicornMetric (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) :
    FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y =
      (f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y)) • unicornReducedMetric ϕ y := by
  have hy0 := (mem_unicornSmoothDomain_iff.mp hy).1
  let ψ₀ : EuclideanSpace ℝ (Fin 4) → ℝ := fun w ↦
    Real.sign (y 0) * ((|w 0| + 2 * unicornSignedRoot ϕ w) *
      Real.exp (2 * |w 0| / (|w 0| + unicornSignedRoot ϕ w)))
  let ψs : Fin 3 → EuclideanSpace ℝ (Fin 4) → ℝ := fun j w ↦
    (unicornSignedRoot ϕ w * Real.exp (2 * |w 0| / (|w 0| + unicornSignedRoot ϕ w))) *
      unicornSpatialGrad ϕ w j
  have heq : fderiv ℝ (FinslerGeometry.halfSq (modifiedUnicornMetric f ϕ x)) =ᶠ[𝓝 y]
      fun w ↦ f (x 0) ^ 2 • (ψ₀ w • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        ∑ j : Fin 3, ψs j w • EuclideanSpace.proj (𝕜 := ℝ) j.succ) := by
    filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy, eventually_sign_coord0_eq hy0]
      with w hw hsign0
    rw [(hasFDerivAt_halfSq_modifiedUnicornMetric f ϕ x hw).fderiv]
    ext v
    simp only [unicornVelGradBase, ψ₀, ψs, FunLike.coe_smul, Pi.smul_apply, add_apply,
      PiLp.proj_apply, ← unicornDenom_eq_abs_add_unicornSignedRoot, hsign0, smul_eq_mul,
      Fin.sum_univ_three]; ring
  let d₀ := Real.exp (2 * |y 0| / unicornDenom ϕ y) •
    (unicornReducedMetric ϕ y 0 0 • EuclideanSpace.proj (𝕜 := ℝ) 0 +
      ∑ i : Fin 3, unicornReducedMetric ϕ y i.succ 0 • EuclideanSpace.proj (𝕜 := ℝ) i.succ)
  let ds : Fin 3 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun j ↦
    Real.exp (2 * |y 0| / unicornDenom ϕ y) •
      (unicornReducedMetric ϕ y 0 j.succ • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        ∑ i : Fin 3,
          unicornReducedMetric ϕ y i.succ j.succ • EuclideanSpace.proj (𝕜 := ℝ) i.succ)
  have hd_inner : HasFDerivAt
      (fun w ↦ ψ₀ w • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        ∑ j : Fin 3, ψs j w • EuclideanSpace.proj (𝕜 := ℝ) j.succ)
      (d₀.smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) +
        ∑ j : Fin 3, (ds j).smulRight (EuclideanSpace.proj (𝕜 := ℝ) j.succ)) y :=
    ((hasFDerivAt_velGradCoeff_zero hy).smul_const
      (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)).add
      (HasFDerivAt.fun_sum fun j _ ↦
        (hasFDerivAt_velGradCoeff_succ hy j).smul_const
          (EuclideanSpace.proj (𝕜 := ℝ) j.succ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
  have hd_all := heq.hasFDerivAt_iff.mpr (hd_inner.const_smul (f (x 0) ^ 2))
  ext μ ν
  rw [FinslerGeometry.fundamentalMatrix_apply, FinslerGeometry.fundamentalTensor_apply,
    hd_all.fderiv, Matrix.smul_apply, smul_eq_mul]
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν <;>
    simp [d₀, ds, mul_assoc, Finset.sum_ite_eq']

/-- `halfSq (modifiedUnicornMetric f ϕ x)` is `C²` at every `y ∈ unicornSmoothDomain ϕ`. -/
theorem contDiffAt_halfSq_modifiedUnicornMetric (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) :
    ContDiffAt ℝ 2 (FinslerGeometry.halfSq (modifiedUnicornMetric f ϕ x)) y := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, hden⟩
  have hproj_cd : ∀ α : Fin 4, ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 4) ↦ w α) y :=
    fun α ↦ ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff (𝕜 := ℝ)).contDiffAt
  have hquad_cd : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 4) ↦ ϕ (spatialVec w)) y := by
    have hrep : (fun w : EuclideanSpace ℝ (Fin 4) ↦ ϕ (spatialVec w)) = fun w ↦
        ∑ i : Fin 3, ∑ j : Fin 3, spatialQuadMatrix ϕ i j * w i.succ * w j.succ := by
      ext w; simpa [spatialVec_apply] using quad_eq_sum_spatialQuadMatrix ϕ (spatialVec w)
    rw [hrep]
    exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      ((contDiffAt_const.mul (hproj_cd i.succ)).mul (hproj_cd j.succ))
  have hs_cd : ContDiffAt ℝ 2 (unicornSignedRoot ϕ) y := by
    set ε := Real.sign (ϕ (spatialVec y))
    have hεϕ : ε * ϕ (spatialVec y) ≠ 0 := by
      rw [sign_mul_self_eq_abs]; exact abs_ne_zero.mpr hϕy
    have heqs : unicornSignedRoot ϕ =ᶠ[𝓝 y] fun w ↦ ε * Real.sqrt (ε * ϕ (spatialVec w)) := by
      filter_upwards [eventually_sign_quad_eq hϕy] with w hw
      rw [unicornSignedRoot_def, ← sign_mul_self_eq_abs (ϕ (spatialVec w)), hw]
    exact (contDiffAt_const.mul ((Real.contDiffAt_sqrt hεϕ).comp y
      (contDiffAt_const.mul hquad_cd))).congr_of_eventuallyEq heqs
  have ht_cd : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin 4) ↦ |w 0|) y := by
    have heq0 : (fun w : EuclideanSpace ℝ (Fin 4) ↦ |w 0|) =ᶠ[𝓝 y]
        fun w ↦ Real.sign (y 0) * w 0 := by
      filter_upwards [eventually_sign_coord0_eq hy0] with w hw
      rw [← sign_mul_self_eq_abs (w 0), hw]
    exact (contDiffAt_const.mul (hproj_cd 0)).congr_of_eventuallyEq heq0
  have hden_cd : ContDiffAt ℝ 2 (unicornDenom ϕ) y := by
    rw [show unicornDenom ϕ = fun w ↦ |w 0| + unicornSignedRoot ϕ w from
      funext (unicornDenom_eq_abs_add_unicornSignedRoot ϕ)]
    exact ht_cd.add hs_cd
  have hexp_cd : ContDiffAt ℝ 2 (fun w ↦ Real.exp (2 * |w 0| / unicornDenom ϕ w)) y :=
    Real.contDiff_exp.contDiffAt.comp y (((contDiffAt_const.mul ht_cd).div hden_cd hden))
  have heq : FinslerGeometry.halfSq (modifiedUnicornMetric f ϕ x) =ᶠ[𝓝 y]
      fun w ↦ f (x 0) ^ 2 * ((1 / 2 : ℝ) * unicornDenom ϕ w ^ 2 *
        Real.exp (2 * |w 0| / unicornDenom ϕ w)) := by
    filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy] with w hw
    rw [halfSq_modifiedUnicornMetric_eq_kernel f ϕ x (mem_unicornSmoothDomain_iff.mp hw).2.2,
      unicornHalfSqKernel_def, ← unicornDenom_eq_abs_add_unicornSignedRoot]
  exact (contDiffAt_const.mul ((contDiffAt_const.mul (hden_cd.pow 2)).mul
    hexp_cd)).congr_of_eventuallyEq heq

/-- Time component (`μ = 0`) of `loweredVel (modifiedUnicornMetric f ϕ) x y`. -/
theorem loweredVel_modifiedUnicornMetric_zero (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) :
    loweredVel (modifiedUnicornMetric f ϕ) x y 0 =
      f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y) *
        Real.sign (y 0) * (|y 0| + 2 * unicornSignedRoot ϕ y) := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨_, hϕy, hden⟩
  have hD : |y 0| + unicornSignedRoot ϕ y ≠ 0 := by
    rwa [← unicornDenom_eq_abs_add_unicornSignedRoot]
  have hy0_eq : y 0 = Real.sign (y 0) * |y 0| := (sign_mul_abs_eq (y 0)).symm
  have hC1 := sum_unicornSpatialGrad_mul_spatial hϕy
  rw [loweredVel_def, fundamentalMatrix_modifiedUnicornMetric f ϕ x hy, Fin.sum_univ_succ]
  simp only [Matrix.smul_apply, smul_eq_mul, unicornReducedMetric_zero_zero,
    unicornReducedMetric_zero_succ]
  let c := f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y) *
    (2 * unicornSignedRoot ϕ y ^ 2 * Real.sign (y 0) / unicornDenom ϕ y ^ 2)
  have hsum : ∑ j : Fin 3, f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y) *
        ((2 * unicornSignedRoot ϕ y ^ 2 * Real.sign (y 0) / unicornDenom ϕ y ^ 2) *
          unicornSpatialGrad ϕ y j) * y j.succ =
      c * unicornSignedRoot ϕ y := by
    simp only [Fin.sum_univ_three] at hC1 ⊢
    linear_combination c * hC1
  dsimp only [c] at hsum
  rw [hsum, unicornDenom_eq_abs_add_unicornSignedRoot]
  conv_lhs => enter [1, 2]; rw [hy0_eq]
  field_simp [hD]; ring

/-- Spatial component (`μ = i.succ`) of `loweredVel (modifiedUnicornMetric f ϕ) x y`. -/
theorem loweredVel_modifiedUnicornMetric_succ (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) (i : Fin 3) :
    loweredVel (modifiedUnicornMetric f ϕ) x y i.succ =
      f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y) *
        unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y i := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, hden⟩
  have hC1 := sum_unicornSpatialGrad_mul_spatial hϕy
  have h5 := sum_sign_spatialQuadMatrix_mul_spatial hϕy i
  rw [loweredVel_def, fundamentalMatrix_modifiedUnicornMetric f ϕ x hy, Fin.sum_univ_succ]
  simp only [Matrix.smul_apply, smul_eq_mul, unicornReducedMetric_succ_zero,
    unicornReducedMetric_succ_succ]
  let c := f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y)
  let α := 2 * |y 0| * unicornSignedRoot ϕ y / unicornDenom ϕ y ^ 2
  have hsum : ∑ j : Fin 3, c * (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i j -
        α * unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y j) * y j.succ =
      c * (unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y i -
        α * unicornSpatialGrad ϕ y i * unicornSignedRoot ϕ y) := by
    simp only [Fin.sum_univ_three] at hC1 h5 ⊢
    linear_combination c * h5 - c * α * unicornSpatialGrad ϕ y i * hC1
  dsimp only [c, α] at hsum
  rw [hsum]
  have hy0_eq : y 0 = Real.sign (y 0) * |y 0| := (sign_mul_abs_eq (y 0)).symm
  conv_lhs => enter [1, 2]; rw [hy0_eq]
  field_simp [hden]
  rw [sign_sq_of_ne_zero hy0]; ring

/-- Euler identity `loweredVel = velDerivHalfSq · (e_μ)` for `modifiedUnicornMetric` on
`unicornSmoothDomain ϕ`. -/
theorem loweredVel_modifiedUnicornMetric_eq_velDerivHalfSq (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) (μ : Fin 4) :
    loweredVel (modifiedUnicornMetric f ϕ) x y μ =
      FinslerGeometry.velDerivHalfSq (modifiedUnicornMetric f ϕ) x y
        (EuclideanSpace.single μ 1) := by
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · rw [loweredVel_modifiedUnicornMetric_zero f ϕ x hy,
      velDerivHalfSq_modifiedUnicornMetric_zero f ϕ x hy]
  · rw [loweredVel_modifiedUnicornMetric_succ f ϕ x hy i,
      velDerivHalfSq_modifiedUnicornMetric_succ f ϕ x hy i]

end FundamentalTensor

/-! ### 3. Explicit Inverse Matrix `unicornReducedMetricInv` -/

section InverseFundamentalTensor

/-- Explicit inverse `g̃^{μν}(y)` of `unicornReducedMetric ϕ y` when `ϕ` is nondegenerate. -/
noncomputable def unicornReducedMetricInv (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν ↦
    let s := unicornSignedRoot ϕ y
    let D := unicornDenom ϕ y
    Fin.cases
      (Fin.cases ((|y 0| ^ 2 + s ^ 2) / D ^ 2)
        (fun j ↦ -(2 * s * Real.sign (y 0) / D ^ 2) * y j.succ) ν)
      (fun i ↦ Fin.cases (-(2 * s * Real.sign (y 0) / D ^ 2) * y i.succ)
        (fun j ↦ Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ i j +
          (2 * (|y 0| + 2 * s) / (s * D ^ 2)) * y i.succ * y j.succ) ν) μ

/-- Definitional formula for `unicornReducedMetricInv`. -/
theorem unicornReducedMetricInv_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    unicornReducedMetricInv ϕ y = Matrix.of fun μ ν ↦
      let s := unicornSignedRoot ϕ y
      let D := unicornDenom ϕ y
      Fin.cases
        (Fin.cases ((|y 0| ^ 2 + s ^ 2) / D ^ 2)
          (fun j ↦ -(2 * s * Real.sign (y 0) / D ^ 2) * y j.succ) ν)
        (fun i ↦ Fin.cases (-(2 * s * Real.sign (y 0) / D ^ 2) * y i.succ)
          (fun j ↦ Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ i j +
            (2 * (|y 0| + 2 * s) / (s * D ^ 2)) * y i.succ * y j.succ) ν) μ := by rfl

/-- `(0, 0)`-entry of `unicornReducedMetricInv`. -/
@[simp, grind =] theorem unicornReducedMetricInv_zero_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    unicornReducedMetricInv ϕ y 0 0 =
      (|y 0| ^ 2 + unicornSignedRoot ϕ y ^ 2) / unicornDenom ϕ y ^ 2 := by
  simp [unicornReducedMetricInv_def]

/-- `(0, j.succ)`-entry of `unicornReducedMetricInv`. -/
@[simp, grind =] theorem unicornReducedMetricInv_zero_succ (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (j : Fin 3) :
    unicornReducedMetricInv ϕ y 0 j.succ =
      -(2 * unicornSignedRoot ϕ y * Real.sign (y 0) / unicornDenom ϕ y ^ 2) * y j.succ := by
  simp [unicornReducedMetricInv_def]

/-- `(i.succ, 0)`-entry of `unicornReducedMetricInv`. -/
@[simp, grind =] theorem unicornReducedMetricInv_succ_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    unicornReducedMetricInv ϕ y i.succ 0 =
      -(2 * unicornSignedRoot ϕ y * Real.sign (y 0) / unicornDenom ϕ y ^ 2) * y i.succ := by
  simp [unicornReducedMetricInv_def]

/-- `(i.succ, j.succ)`-entry of `unicornReducedMetricInv`. -/
@[simp, grind =] theorem unicornReducedMetricInv_succ_succ (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (i j : Fin 3) :
    unicornReducedMetricInv ϕ y i.succ j.succ =
      Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ i j +
        (2 * (|y 0| + 2 * unicornSignedRoot ϕ y) /
          (unicornSignedRoot ϕ y * unicornDenom ϕ y ^ 2)) * y i.succ * y j.succ := by
  simp [unicornReducedMetricInv_def]

private lemma isSymm_inv_spatialQuadMatrix (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    (spatialQuadMatrix ϕ)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_spatialQuadMatrix ϕ).eq]

/-- Block-matrix identity `unicornReducedMetric ϕ y * unicornReducedMetricInv ϕ y = 1`. -/
theorem unicornReducedMetric_mul_inv {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    unicornReducedMetric ϕ y * unicornReducedMetricInv ϕ y = 1 := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, hden⟩
  have hD : |y 0| + unicornSignedRoot ϕ y ≠ 0 := by
    rwa [← unicornDenom_eq_abs_add_unicornSignedRoot]
  have hs_ne : unicornSignedRoot ϕ y ≠ 0 := unicornSignedRoot_ne_zero hϕy
  have hσ2 : Real.sign (y 0) ^ 2 = 1 := sign_sq_of_ne_zero hy0
  have hε2 : Real.sign (ϕ (spatialVec y)) ^ 2 = 1 := sign_sq_of_ne_zero hϕy
  have hu_det : IsUnit (spatialQuadMatrix ϕ).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp ((isUnit_spatialQuadMatrix_iff ϕ).mpr hϕ)
  have hMM_inv : spatialQuadMatrix ϕ * (spatialQuadMatrix ϕ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hu_det
  have hC1 := sum_unicornSpatialGrad_mul_spatial hϕy
  have hC2_right : ∀ j : Fin 3,
      ∑ k : Fin 3, unicornSpatialGrad ϕ y k *
        (Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ k j) =
        y j.succ / unicornSignedRoot ϕ y := fun j ↦ by
    rw [← sum_sign_inv_spatialQuadMatrix_mul_unicornSpatialGrad hϕ hϕy j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.IsSymm.apply (isSymm_inv_spatialQuadMatrix ϕ) j k]; ring
  let α := 2 * |y 0| * unicornSignedRoot ϕ y / unicornDenom ϕ y ^ 2
  let β := 2 * (|y 0| + 2 * unicornSignedRoot ϕ y) /
    (unicornSignedRoot ϕ y * unicornDenom ϕ y ^ 2)
  ext μ ν
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν
  · simp only [unicornReducedMetric_zero_zero, unicornReducedMetric_zero_succ,
      unicornReducedMetricInv_zero_zero, unicornReducedMetricInv_succ_zero, Matrix.one_apply_eq]
    have hsum : ∑ k : Fin 3,
          (2 * unicornSignedRoot ϕ y ^ 2 * Real.sign (y 0) / unicornDenom ϕ y ^ 2) *
            unicornSpatialGrad ϕ y k *
          (-(2 * unicornSignedRoot ϕ y * Real.sign (y 0) / unicornDenom ϕ y ^ 2) * y k.succ) =
        -(4 * unicornSignedRoot ϕ y ^ 4 * Real.sign (y 0) ^ 2 / unicornDenom ϕ y ^ 4) := by
      simp only [Fin.sum_univ_three] at hC1 ⊢
      linear_combination -(4 * unicornSignedRoot ϕ y ^ 3 * Real.sign (y 0) ^ 2 /
        unicornDenom ϕ y ^ 4) * hC1
    rw [hsum, hσ2, unicornDenom_eq_abs_add_unicornSignedRoot]
    field_simp [hD]; ring
  · simp only [unicornReducedMetric_zero_zero, unicornReducedMetric_zero_succ,
      unicornReducedMetricInv_zero_succ, unicornReducedMetricInv_succ_succ,
      Matrix.one_apply_ne (Fin.succ_ne_zero j).symm]
    let a := 2 * unicornSignedRoot ϕ y ^ 2 * Real.sign (y 0) / unicornDenom ϕ y ^ 2
    have h2 := hC2_right j
    have hsum : ∑ k : Fin 3, a * unicornSpatialGrad ϕ y k *
          (Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ k j +
            β * y k.succ * y j.succ) =
        a * (y j.succ / unicornSignedRoot ϕ y + β * unicornSignedRoot ϕ y * y j.succ) := by
      simp only [Fin.sum_univ_three] at hC1 h2 ⊢
      linear_combination a * h2 + a * β * y j.succ * hC1
    dsimp only [a, β] at hsum
    rw [hsum, unicornDenom_eq_abs_add_unicornSignedRoot]
    field_simp [hD, hs_ne]; ring
  · simp only [unicornReducedMetric_succ_zero, unicornReducedMetric_succ_succ,
      unicornReducedMetricInv_zero_zero, unicornReducedMetricInv_succ_zero,
      Matrix.one_apply_ne (Fin.succ_ne_zero i)]
    let b := -(2 * unicornSignedRoot ϕ y * Real.sign (y 0) / unicornDenom ϕ y ^ 2)
    have h5 := sum_sign_spatialQuadMatrix_mul_spatial hϕy i
    have hsum : ∑ k : Fin 3, (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i k -
          α * unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y k) * (b * y k.succ) =
        b * (unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y i -
          α * unicornSpatialGrad ϕ y i * unicornSignedRoot ϕ y) := by
      simp only [Fin.sum_univ_three] at hC1 h5 ⊢
      linear_combination b * h5 - b * α * unicornSpatialGrad ϕ y i * hC1
    dsimp only [α, b] at hsum
    rw [hsum, unicornDenom_eq_abs_add_unicornSignedRoot]
    field_simp [hD]; ring
  · simp only [unicornReducedMetric_succ_zero, unicornReducedMetric_succ_succ,
      unicornReducedMetricInv_zero_succ, unicornReducedMetricInv_succ_succ, Matrix.one_apply,
      Fin.succ_inj]
    have hC4 : ∑ k : Fin 3,
          (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i k) *
          (Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ k j) =
        if i = j then 1 else 0 := by
      have h1 : ∑ k : Fin 3,
            (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i k) *
            (Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ k j) =
          Real.sign (ϕ (spatialVec y)) ^ 2 *
            (spatialQuadMatrix ϕ * (spatialQuadMatrix ϕ)⁻¹) i j := by
        rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, hε2, one_mul, hMM_inv, Matrix.one_apply]
    have h2 := hC2_right j
    have h5 := sum_sign_spatialQuadMatrix_mul_spatial hϕy i
    have hsum : ∑ k : Fin 3, (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i k -
          α * unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y k) *
          (Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ k j +
            β * y k.succ * y j.succ) =
        (if i = j then 1 else 0) +
          β * (unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y i) * y j.succ -
          α * unicornSpatialGrad ϕ y i * (y j.succ / unicornSignedRoot ϕ y) -
          α * β * unicornSpatialGrad ϕ y i * unicornSignedRoot ϕ y * y j.succ := by
      simp only [Fin.sum_univ_three] at hC1 hC4 h2 h5 ⊢
      linear_combination hC4 + β * y j.succ * h5 - α * unicornSpatialGrad ϕ y i * h2 -
        α * β * unicornSpatialGrad ϕ y i * y j.succ * hC1
    dsimp only [α, β] at hsum
    rw [hsum, unicornDenom_eq_abs_add_unicornSignedRoot]
    field_simp [hD, hs_ne]
    rw [hσ2]; ring

/-- Left-inverse companion `unicornReducedMetricInv ϕ y * unicornReducedMetric ϕ y = 1`. -/
theorem unicornReducedMetricInv_mul {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    unicornReducedMetricInv ϕ y * unicornReducedMetric ϕ y = 1 :=
  mul_eq_one_comm.mp (unicornReducedMetric_mul_inv hϕ hy)

/-- `unicornReducedMetric ϕ y` is invertible on `unicornSmoothDomain ϕ` when `ϕ` is
nondegenerate. -/
theorem isUnit_unicornReducedMetric {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    IsUnit (unicornReducedMetric ϕ y) :=
  ⟨⟨unicornReducedMetric ϕ y, unicornReducedMetricInv ϕ y,
    unicornReducedMetric_mul_inv hϕ hy, unicornReducedMetricInv_mul hϕ hy⟩, rfl⟩

/-- Matrix inverse `(unicornReducedMetric ϕ y)⁻¹ = unicornReducedMetricInv ϕ y`. -/
theorem unicornReducedMetric_inv {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    (unicornReducedMetric ϕ y)⁻¹ = unicornReducedMetricInv ϕ y :=
  Matrix.inv_eq_right_inv (unicornReducedMetric_mul_inv hϕ hy)

/-- `FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y` is invertible whenever
`f(x^0) ≠ 0`, `ϕ` is nondegenerate, and `y ∈ unicornSmoothDomain ϕ`. -/
theorem isUnit_fundamentalMatrix_modifiedUnicornMetric {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    IsUnit (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y) := by
  let c := f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y)
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hf) (Real.exp_ne_zero _)
  have hmul : (c • unicornReducedMetric ϕ y) * (c⁻¹ • unicornReducedMetricInv ϕ y) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, unicornReducedMetric_mul_inv hϕ hy, one_smul]
  rw [fundamentalMatrix_modifiedUnicornMetric f ϕ x hy]
  exact ⟨⟨c • unicornReducedMetric ϕ y, c⁻¹ • unicornReducedMetricInv ϕ y,
    hmul, mul_eq_one_comm.mp hmul⟩, rfl⟩

/-- Explicit inverse `(FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y)⁻¹`. -/
theorem fundamentalMatrix_modifiedUnicornMetric_inv {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y)⁻¹ =
      (f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y))⁻¹ •
        unicornReducedMetricInv ϕ y := by
  let c := f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y)
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hf) (Real.exp_ne_zero _)
  rw [fundamentalMatrix_modifiedUnicornMetric f ϕ x hy]
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, unicornReducedMetric_mul_inv hϕ hy, one_smul]

end InverseFundamentalTensor

/-! ### 4. Geodesic Spray (Eqs. (24)--(26)) and Nonlinear Connection `N^μ_ν` -/

section GeodesicSprayAndConnection

private lemma hasFDerivAt_scaleSq {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ f (z 0) ^ 2)
      ((2 * f (x 0) * deriv f (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
  have hf0 := hf_diff.hasDerivAt.comp_hasFDerivAt x
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := x))
  refine hasFDerivAt_congr_fun_deriv (hf0.mul hf0) (fun z ↦ sq (f (z 0))) fun v ↦ ?_
  simp only [Function.comp_apply, FunLike.coe_smul, Pi.smul_apply, add_apply, PiLp.proj_apply,
    smul_eq_mul]; ring

private lemma hasFDerivAt_posHalfSq {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0))
    (hy : y ∈ unicornSmoothDomain ϕ) :
    HasFDerivAt (fun z ↦ FinslerGeometry.halfSq (modifiedUnicornMetric f ϕ z) y)
      (unicornHalfSqKernel |y 0| (unicornSignedRoot ϕ y) •
        ((2 * f (x 0) * deriv f (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0)) x :=
  hasFDerivAt_congr_fun_deriv
    ((hasFDerivAt_scaleSq hf_diff).const_smul (unicornHalfSqKernel |y 0| (unicornSignedRoot ϕ y)))
    (fun z ↦ by
      rw [halfSq_modifiedUnicornMetric_eq_kernel f ϕ z (mem_unicornSmoothDomain_iff.mp hy).2.2]
      simp [Pi.smul_apply, smul_eq_mul, mul_comm]) (fun _ ↦ rfl)

private lemma hasFDerivAt_velDerivHalfSq_pos {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0))
    (hy : y ∈ unicornSmoothDomain ϕ) :
    HasFDerivAt (fun z ↦ FinslerGeometry.velDerivHalfSq (modifiedUnicornMetric f ϕ) z y)
      (((2 * f (x 0) * deriv f (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight
        (unicornVelGradBase ϕ y)) x := by
  rw [show (fun z ↦ FinslerGeometry.velDerivHalfSq (modifiedUnicornMetric f ϕ) z y) =
      fun z ↦ f (z 0) ^ 2 • unicornVelGradBase ϕ y by
    ext z v; rw [FinslerGeometry.velDerivHalfSq_apply,
      (hasFDerivAt_halfSq_modifiedUnicornMetric f ϕ z hy).fderiv]]
  exact (hasFDerivAt_scaleSq hf_diff).smul_const (unicornVelGradBase ϕ y)

/-- Time component (`ρ = 0`) of `posDerivHalfSq (modifiedUnicornMetric f ϕ) x y`. -/
theorem posDerivHalfSq_modifiedUnicornMetric_zero {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hy : y ∈ unicornSmoothDomain ϕ) :
    FinslerGeometry.posDerivHalfSq (modifiedUnicornMetric f ϕ) x y (EuclideanSpace.single 0 1) =
      f (x 0) * deriv f (x 0) * Real.exp (2 * |y 0| / unicornDenom ϕ y) *
        unicornDenom ϕ y ^ 2 := by
  rw [FinslerGeometry.posDerivHalfSq_apply, (hasFDerivAt_posHalfSq hf_diff hy).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, single_zero_zero,
    unicornHalfSqKernel_def, ← unicornDenom_eq_abs_add_unicornSignedRoot, smul_eq_mul]; ring

/-- Spatial component (`ρ = j.succ`) of `posDerivHalfSq (modifiedUnicornMetric f ϕ) x y`. -/
theorem posDerivHalfSq_modifiedUnicornMetric_succ {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hy : y ∈ unicornSmoothDomain ϕ) (j : Fin 3) :
    FinslerGeometry.posDerivHalfSq (modifiedUnicornMetric f ϕ) x y
        (EuclideanSpace.single j.succ 1) = 0 := by
  rw [FinslerGeometry.posDerivHalfSq_apply, (hasFDerivAt_posHalfSq hf_diff hy).fderiv]; simp

/-- Time component (`ρ = 0`) of `FinslerGeometry.sprayRHS (modifiedUnicornMetric f ϕ) x y`. -/
theorem sprayRHS_modifiedUnicornMetric_zero {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hy : y ∈ unicornSmoothDomain ϕ) :
    FinslerGeometry.sprayRHS (modifiedUnicornMetric f ϕ) x y (EuclideanSpace.single 0 1) =
      2 * f (x 0) * deriv f (x 0) * Real.exp (2 * |y 0| / unicornDenom ϕ y) * ((1 / 2 : ℝ) *
        (|y 0| ^ 2 + 2 * |y 0| * unicornSignedRoot ϕ y - unicornSignedRoot ϕ y ^ 2)) := by
  rw [FinslerGeometry.sprayRHS_apply, (hasFDerivAt_velDerivHalfSq_pos hf_diff hy).fderiv,
    posDerivHalfSq_modifiedUnicornMetric_zero hf_diff hy]
  simp only [ContinuousLinearMap.smulRight_apply, unicornVelGradBase, FunLike.coe_smul,
    Pi.smul_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply,
    single_zero_zero, single_zero_succ, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
    unicornDenom_eq_abs_add_unicornSignedRoot, smul_eq_mul]
  linear_combination 2 * f (x 0) * deriv f (x 0) *
    Real.exp (2 * |y 0| / (|y 0| + unicornSignedRoot ϕ y)) *
    (|y 0| + 2 * unicornSignedRoot ϕ y) * sign_mul_self_eq_abs (y 0)

/-- Spatial component (`ρ = j.succ`) of `FinslerGeometry.sprayRHS` for `modifiedUnicornMetric`. -/
theorem sprayRHS_modifiedUnicornMetric_succ {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hy : y ∈ unicornSmoothDomain ϕ) (j : Fin 3) :
    FinslerGeometry.sprayRHS (modifiedUnicornMetric f ϕ) x y (EuclideanSpace.single j.succ 1) =
      2 * f (x 0) * deriv f (x 0) * Real.exp (2 * |y 0| / unicornDenom ϕ y) *
        (y 0 * unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y j) := by
  rw [FinslerGeometry.sprayRHS_apply, (hasFDerivAt_velDerivHalfSq_pos hf_diff hy).fderiv,
    posDerivHalfSq_modifiedUnicornMetric_succ hf_diff hy j, sub_zero]
  simp only [ContinuousLinearMap.smulRight_apply, unicornVelGradBase, FunLike.coe_smul,
    Pi.smul_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply,
    single_succ_zero, single_succ_succ, smul_eq_mul, mul_zero, zero_add, mul_ite, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

/-- **Geodesic spray time component (Eq. (24))**:
`G^0(x, y) = ((y^0)² - |ϕ(ŷ)|) f'(x^0) / f(x^0)`. -/
theorem geodesicSpray_modifiedUnicornMetric_zero {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    geodesicSpray (modifiedUnicornMetric f ϕ) x y 0 =
      (y 0 ^ 2 - |ϕ (spatialVec y)|) * (deriv f (x 0) / f (x 0)) := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨_, hϕy, hden⟩
  have hD : |y 0| + unicornSignedRoot ϕ y ≠ 0 := by
    rwa [← unicornDenom_eq_abs_add_unicornSignedRoot]
  have hexp_ne : Real.exp (2 * |y 0| / unicornDenom ϕ y) ≠ 0 := Real.exp_ne_zero _
  have hC1 := sum_unicornSpatialGrad_mul_spatial hϕy
  rw [geodesicSpray_apply, fundamentalMatrix_modifiedUnicornMetric_inv hf hϕ hy,
    Fin.sum_univ_succ, sprayRHS_modifiedUnicornMetric_zero hf_diff hy]
  simp only [Matrix.smul_apply, smul_eq_mul, unicornReducedMetricInv_zero_zero,
    unicornReducedMetricInv_zero_succ, sprayRHS_modifiedUnicornMetric_succ hf_diff hy]
  let c₁ := (f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y))⁻¹
  let c₂ := 2 * f (x 0) * deriv f (x 0) * Real.exp (2 * |y 0| / unicornDenom ϕ y)
  let a := -(2 * unicornSignedRoot ϕ y * Real.sign (y 0) / unicornDenom ϕ y ^ 2)
  have hsum : ∑ j : Fin 3, c₁ * (a * y j.succ) *
        (c₂ * (y 0 * unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y j)) =
      c₁ * a * c₂ * (y 0 * unicornSignedRoot ϕ y ^ 2) := by
    simp only [Fin.sum_univ_three] at hC1 ⊢
    linear_combination c₁ * a * c₂ * y 0 * unicornSignedRoot ϕ y * hC1
  dsimp only [c₁, c₂, a] at hsum
  rw [hsum, ← unicornSignedRoot_sq ϕ y, ← sq_abs (y 0)]
  rw [unicornDenom_eq_abs_add_unicornSignedRoot] at hexp_ne ⊢
  field_simp [hf, hexp_ne, hD]
  linear_combination -4 * unicornSignedRoot ϕ y ^ 3 * deriv f (x 0) * sign_mul_self_eq_abs (y 0)

/-- **Geodesic spray spatial components (Eqs. (25)--(26))**:
`G^{i+1}(x, y) = 2 (|y^0| + sgn(ϕ(ŷ)) √|ϕ(ŷ)|) sgn(y^0) (f'(x^0) / f(x^0)) y^{i+1}`. -/
theorem geodesicSpray_modifiedUnicornMetric_succ {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (i : Fin 3) :
    geodesicSpray (modifiedUnicornMetric f ϕ) x y i.succ =
      2 * unicornDenom ϕ y * Real.sign (y 0) * (deriv f (x 0) / f (x 0)) * y i.succ := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨_, hϕy, hden⟩
  have hD : |y 0| + unicornSignedRoot ϕ y ≠ 0 := by
    rwa [← unicornDenom_eq_abs_add_unicornSignedRoot]
  have hs_ne : unicornSignedRoot ϕ y ≠ 0 := unicornSignedRoot_ne_zero hϕy
  have hexp_ne : Real.exp (2 * |y 0| / unicornDenom ϕ y) ≠ 0 := Real.exp_ne_zero _
  have hy0_eq : y 0 = Real.sign (y 0) * |y 0| := (sign_mul_abs_eq (y 0)).symm
  have hC1 := sum_unicornSpatialGrad_mul_spatial hϕy
  have hC2 := sum_sign_inv_spatialQuadMatrix_mul_unicornSpatialGrad hϕ hϕy i
  rw [geodesicSpray_apply, fundamentalMatrix_modifiedUnicornMetric_inv hf hϕ hy,
    Fin.sum_univ_succ, sprayRHS_modifiedUnicornMetric_zero hf_diff hy]
  simp only [Matrix.smul_apply, smul_eq_mul, unicornReducedMetricInv_succ_zero,
    unicornReducedMetricInv_succ_succ, sprayRHS_modifiedUnicornMetric_succ hf_diff hy]
  let c₁ := (f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y))⁻¹
  let c₂ := 2 * f (x 0) * deriv f (x 0) * Real.exp (2 * |y 0| / unicornDenom ϕ y)
  let β := 2 * (|y 0| + 2 * unicornSignedRoot ϕ y) /
    (unicornSignedRoot ϕ y * unicornDenom ϕ y ^ 2)
  have hsum : ∑ j : Fin 3, c₁ * (Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ i j +
        β * y i.succ * y j.succ) *
        (c₂ * (y 0 * unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y j)) =
      c₁ * c₂ * (Real.sign (y 0) * |y 0| * unicornSignedRoot ϕ y) *
        (y i.succ / unicornSignedRoot ϕ y + β * y i.succ * unicornSignedRoot ϕ y) := by
    simp only [Fin.sum_univ_three] at hC1 hC2 ⊢
    linear_combination c₁ * c₂ * (y 0 * unicornSignedRoot ϕ y) * hC2 +
      c₁ * c₂ * (y 0 * unicornSignedRoot ϕ y) * β * y i.succ * hC1 +
      c₁ * c₂ * unicornSignedRoot ϕ y *
        (y i.succ / unicornSignedRoot ϕ y + β * y i.succ * unicornSignedRoot ϕ y) * hy0_eq
  dsimp only [c₁, c₂, β] at hsum; rw [hsum]
  rw [unicornDenom_eq_abs_add_unicornSignedRoot] at hexp_ne ⊢
  field_simp [hf, hexp_ne, hD, hs_ne]; ring

private lemma hasFDerivAt_geodesicSpray_zero {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    HasFDerivAt (fun w ↦ geodesicSpray (modifiedUnicornMetric f ϕ) x w 0)
      ((deriv f (x 0) / f (x 0)) • ((2 * y 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 -
        (2 * unicornSignedRoot ϕ y) •
          ∑ j : Fin 3, unicornSpatialGrad ϕ y j • EuclideanSpace.proj (𝕜 := ℝ) j.succ)) y := by
  have hϕy := (mem_unicornSmoothDomain_iff.mp hy).2.1
  have heq : (fun w ↦ geodesicSpray (modifiedUnicornMetric f ϕ) x w 0) =ᶠ[𝓝 y]
      fun w ↦ (deriv f (x 0) / f (x 0)) * (w 0 ^ 2 - unicornSignedRoot ϕ w ^ 2) := by
    filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy] with w hw
    rw [geodesicSpray_modifiedUnicornMetric_zero hf_diff hf hϕ hw, unicornSignedRoot_sq]; ring
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := y)
  have hd_w0sq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0 ^ 2)
      ((2 * y 0) • EuclideanSpace.proj (𝕜 := ℝ) 0) y :=
    hasFDerivAt_congr_fun_deriv (hp0.mul hp0) (fun w ↦ sq (w 0)) fun v ↦ by
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul]; ring
  have hds := hasFDerivAt_unicornSignedRoot hϕy
  have hd_ssq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 4) ↦ unicornSignedRoot ϕ w ^ 2)
      ((2 * unicornSignedRoot ϕ y) •
        ∑ j : Fin 3, unicornSpatialGrad ϕ y j • EuclideanSpace.proj (𝕜 := ℝ) j.succ) y :=
    hasFDerivAt_congr_fun_deriv (hds.mul hds) (fun w ↦ sq (unicornSignedRoot ϕ w)) fun v ↦ by
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
        PiLp.proj_apply, smul_eq_mul]; ring
  rw [heq.hasFDerivAt_iff]
  exact hasFDerivAt_congr_fun_deriv
    ((hd_w0sq.sub hd_ssq).const_smul (deriv f (x 0) / f (x 0))) (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma hasFDerivAt_geodesicSpray_succ {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (i : Fin 3) :
    HasFDerivAt (fun w ↦ geodesicSpray (modifiedUnicornMetric f ϕ) x w i.succ)
      ((2 * (deriv f (x 0) / f (x 0))) • (y i.succ • (EuclideanSpace.proj (𝕜 := ℝ) 0 +
        Real.sign (y 0) •
          ∑ j : Fin 3, unicornSpatialGrad ϕ y j • EuclideanSpace.proj (𝕜 := ℝ) j.succ) +
        (y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) •
          EuclideanSpace.proj (𝕜 := ℝ) i.succ)) y := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, _⟩
  have heq : (fun w ↦ geodesicSpray (modifiedUnicornMetric f ϕ) x w i.succ) =ᶠ[𝓝 y]
      fun w ↦ (2 * (deriv f (x 0) / f (x 0))) *
        ((w 0 + Real.sign (y 0) * unicornSignedRoot ϕ w) * w i.succ) := by
    filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy, eventually_sign_coord0_eq hy0]
      with w hw hsign0
    have hw0_eq : |w 0| * Real.sign (w 0) = w 0 := by rw [mul_comm]; exact sign_mul_abs_eq (w 0)
    rw [geodesicSpray_modifiedUnicornMetric_succ hf_diff hf hϕ hw i,
      unicornDenom_eq_abs_add_unicornSignedRoot]
    change 2 * (|w 0| + unicornSignedRoot ϕ w) * Real.sign (w 0) * (deriv f (x 0) / f (x 0)) *
        w i.succ = 2 * (deriv f (x 0) / f (x 0)) *
        ((w 0 + Real.sign (y 0) * unicornSignedRoot ϕ w) * w i.succ)
    rw [← hsign0]; linear_combination 2 * (deriv f (x 0) / f (x 0)) * w i.succ * hw0_eq
  have hd_left : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0 + Real.sign (y 0) * unicornSignedRoot ϕ w)
      (EuclideanSpace.proj (𝕜 := ℝ) 0 + Real.sign (y 0) •
        ∑ j : Fin 3, unicornSpatialGrad ϕ y j • EuclideanSpace.proj (𝕜 := ℝ) j.succ) y :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := y)).add
      (hasFDerivAt_congr_fun_deriv
        ((hasFDerivAt_unicornSignedRoot hϕy).const_smul (Real.sign (y 0)))
        (fun _ ↦ rfl) (fun _ ↦ rfl))
  rw [heq.hasFDerivAt_iff]
  refine hasFDerivAt_congr_fun_deriv
    ((hd_left.mul ((EuclideanSpace.proj (𝕜 := ℝ) i.succ).hasFDerivAt (x := y))).const_smul
      (2 * (deriv f (x 0) / f (x 0)))) (fun _ ↦ rfl) fun v ↦ ?_
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    PiLp.proj_apply, smul_eq_mul]; ring

/-- `FinslerGeometry.sprayCoeff (modifiedUnicornMetric f ϕ) x` is differentiable in velocity at
every `y ∈ unicornSmoothDomain ϕ`. -/
theorem differentiableAt_sprayCoeff_modifiedUnicornMetric {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    DifferentiableAt ℝ (FinslerGeometry.sprayCoeff (modifiedUnicornMetric f ϕ) x) y := by
  have hspray_coord : ∀ μ : Fin 4,
      DifferentiableAt ℝ (fun w ↦ geodesicSpray (modifiedUnicornMetric f ϕ) x w μ) y :=
    Fin.cases (hasFDerivAt_geodesicSpray_zero hf_diff hf hϕ hy).differentiableAt
      fun i ↦ (hasFDerivAt_geodesicSpray_succ hf_diff hf hϕ hy i).differentiableAt
  have hspray_vec : DifferentiableAt ℝ (geodesicSpray (modifiedUnicornMetric f ϕ) x) y := by
    rw [show geodesicSpray (modifiedUnicornMetric f ϕ) x = fun w ↦ ∑ μ : Fin 4,
        geodesicSpray (modifiedUnicornMetric f ϕ) x w μ • EuclideanSpace.single μ (1 : ℝ) by
      ext w ν; simp [Pi.single_apply]]
    exact DifferentiableAt.fun_sum fun μ _ ↦
      (hspray_coord μ).smul_const (EuclideanSpace.single μ (1 : ℝ))
  rw [show FinslerGeometry.sprayCoeff (modifiedUnicornMetric f ϕ) x =
      fun w ↦ (1 / 2 : ℝ) • geodesicSpray (modifiedUnicornMetric f ϕ) x w by
    ext w μ
    rw [WithLp.ofLp_smul, Pi.smul_apply, geodesicSpray_def, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]; ring]
  exact hspray_vec.const_smul (1 / 2 : ℝ)

/-- `(0, 0)`-component `N^0_0 = (f'(x^0) / f(x^0)) y^0` of the Cartan nonlinear connection. -/
theorem nonlinearConnCoeff_modifiedUnicornMetric_zero_zero {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    nonlinearConnCoeff (modifiedUnicornMetric f ϕ) x y 0 0 = (deriv f (x 0) / f (x 0)) * y 0 := by
  rw [nonlinearConnCoeff_eq_half_coordDerivY_geodesicSpray _ x y
      (differentiableAt_sprayCoeff_modifiedUnicornMetric hf_diff hf hϕ hy),
    coordDerivY_def, (hasFDerivAt_geodesicSpray_zero hf_diff hf hϕ hy).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
    PiLp.proj_apply, single_zero_zero, single_zero_succ, mul_one, mul_zero,
    Finset.sum_const_zero, sub_zero, smul_eq_mul]; ring

/-- `(0, j.succ)`-component `N^0_{j+1} = -(f'(x^0) / f(x^0)) s(y) u_j(y)` of the Cartan
nonlinear connection. -/
theorem nonlinearConnCoeff_modifiedUnicornMetric_zero_succ {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (j : Fin 3) :
    nonlinearConnCoeff (modifiedUnicornMetric f ϕ) x y 0 j.succ =
      -(deriv f (x 0) / f (x 0)) * unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y j := by
  rw [nonlinearConnCoeff_eq_half_coordDerivY_geodesicSpray _ x y
      (differentiableAt_sprayCoeff_modifiedUnicornMetric hf_diff hf hϕ hy),
    coordDerivY_def, (hasFDerivAt_geodesicSpray_zero hf_diff hf hϕ hy).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
    PiLp.proj_apply, single_succ_zero, single_succ_succ, smul_eq_mul, mul_zero, zero_sub,
    mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

/-- `(i.succ, 0)`-component `N^{i+1}_0 = (f'(x^0) / f(x^0)) y^{i+1}` of the Cartan nonlinear
connection. -/
theorem nonlinearConnCoeff_modifiedUnicornMetric_succ_zero {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (i : Fin 3) :
    nonlinearConnCoeff (modifiedUnicornMetric f ϕ) x y i.succ 0 =
      (deriv f (x 0) / f (x 0)) * y i.succ := by
  rw [nonlinearConnCoeff_eq_half_coordDerivY_geodesicSpray _ x y
      (differentiableAt_sprayCoeff_modifiedUnicornMetric hf_diff hf hϕ hy),
    coordDerivY_def, (hasFDerivAt_geodesicSpray_succ hf_diff hf hϕ hy i).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
    PiLp.proj_apply, single_zero_zero, single_zero_succ, mul_one, mul_zero,
    Finset.sum_const_zero, add_zero, smul_eq_mul]; ring

/-- `(i.succ, j.succ)`-component
`N^{i+1}_{j+1} = (f'(x^0) / f(x^0)) ((y^0 + sgn(y^0) s) δ_{ij} + sgn(y^0) y^{i+1} u_j)` of the
Cartan nonlinear connection. -/
theorem nonlinearConnCoeff_modifiedUnicornMetric_succ_succ {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (i j : Fin 3) :
    nonlinearConnCoeff (modifiedUnicornMetric f ϕ) x y i.succ j.succ =
      (deriv f (x 0) / f (x 0)) *
        ((y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) * (if i = j then 1 else 0) +
          Real.sign (y 0) * y i.succ * unicornSpatialGrad ϕ y j) := by
  rw [nonlinearConnCoeff_eq_half_coordDerivY_geodesicSpray _ x y
      (differentiableAt_sprayCoeff_modifiedUnicornMetric hf_diff hf hϕ hy),
    coordDerivY_def, (hasFDerivAt_geodesicSpray_succ hf_diff hf hϕ hy i).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
    PiLp.proj_apply, single_succ_zero, single_succ_succ, smul_eq_mul, zero_add, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hij : i = j <;> simp [hij] <;> ring

end GeodesicSprayAndConnection

end Papers.arxiv_2306_00722
