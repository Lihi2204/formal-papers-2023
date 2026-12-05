module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin,
Shing-Tung Yau, "A Robust Hessian-based Trust Region Algorithm for Spherical Conformal
Parameterizations", arXiv:2311.18474 (v1), https://arxiv.org/abs/2311.18474. Original paper
copyright (c) 2023 Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2311_18474.SubspaceProcrustes

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Surface Registration: Landmark Loss, Spherical Derivatives, and Optimal Alignment

This module formalizes landmark-based spherical conformal surface registration under standard Lean
axioms: the landmark registration loss and its unit-sphere inner-product representation, the exact
spherical gradient and vertex-diagonal Hessian with their Fréchet derivative characterizations,
optimal $\mathrm{SO}(3)$ landmark alignment preserving discrete conformal energy, spherical
coordinate lifting of rotated unit-sphere maps, and bijective surface registration composition via
the unit sphere.

## Main declarations

* `landmarkRegLoss`, `landmarkRegLoss_nonneg`, `landmarkRegLoss_eq_zero_iff`,
  `landmarkRegLoss_eq_sum_one_sub_inner`, `sphericalLandmarkRegLoss`,
  `sphericalLandmarkRegLoss_eq_zero_iff`, `sphericalLandmarkRegLoss_add_two_pi`: landmark
  registration loss in Cartesian and spherical coordinates, guarded vanishing characterization,
  unit-sphere inner-product form, and $2\pi$-periodicity.
* `sphericalLandmarkGradTheta`, `sphericalLandmarkGradPhi`, `sphericalLandmarkGrad`,
  `sphericalLandmarkGradTheta_eq_neg_inner`, `sphericalLandmarkGradPhi_eq_neg_inner`,
  `sphericalLandmarkHessian`, `sphericalLandmarkHessian_isSymm`,
  `sphericalLandmarkHessian_eq_zero_of_ne`, `sphericalLandmarkHessian_eq_zero_of_notMem`,
  `sphericalLandmarkGradCLM`, `sphericalLandmarkHessianCLM`,
  `hasFDerivAt_sphericalLandmarkRegLoss`, `hasFDerivAt_sphericalLandmarkGrad`,
  `sphericalLandmarkHessian_aligned_quadratic_form`: spherical gradient, symmetric vertex-diagonal
  Hessian, exact first and second Fréchet derivatives, and aligned quadratic form.
* `exists_optimal_so3_landmarkRegLoss`, `exists_sphCoordMap_rotateMap`,
  `exists_optimal_so3_sphericalLandmarkRegLoss`: global $\mathrm{SO}(3)$ landmark alignment
  minimizer preserving the unit-sphere constraint and discrete conformal energy, together with
  canonical $[0, 2\pi] \times [0, \pi]$ spherical coordinate lifting.
* `composeSurfaceRegistration`, `apply_composeSurfaceRegistration`,
  `composeSurfaceRegistration_eq_iff`, `bijective_composeSurfaceRegistration`,
  `composeSurfaceRegistration_landmarks_of_eq`,
  `composeSurfaceRegistration_eq_of_landmarkRegLoss_eq_zero`: bijective registration map
  composition $\tilde{f}_{\mathrm{reg}, t} = f_0^{-1} \circ f_{\mathrm{reg}, t}$ and landmark
  correspondence transfer.

## Source correspondence

Corresponds to `arXiv:2311.18474v1`, Section 6 (`\label{sec:registration}`, lines 1403–1445):
* `\label{eq:landmarkbase}`, lines 1411–1414: `landmarkRegLoss`, `landmarkRegLoss_eq_zero_iff`,
  `landmarkRegLoss_eq_sum_one_sub_inner`, `sphericalLandmarkRegLoss`.
* `\label{opt:reg}`, lines 1407, 1416, and Algorithm 3 (`\label{alg:TRREG}`) line 1430:
  `sphericalLandmarkGradTheta`, `sphericalLandmarkGradPhi`, `sphericalLandmarkGrad`,
  `sphericalLandmarkHessian`, `hasFDerivAt_sphericalLandmarkRegLoss`,
  `hasFDerivAt_sphericalLandmarkGrad`, `sphericalLandmarkHessian_aligned_quadratic_form`.
* Algorithm 3 (`\label{alg:TRREG}`), lines 1427 and 1433: `exists_optimal_so3_landmarkRegLoss`,
  `exists_sphCoordMap_rotateMap`, `exists_optimal_so3_sphericalLandmarkRegLoss`.
* Section 6, line 1405, and Algorithm 3, lines 1441–1443: `composeSurfaceRegistration`,
  `apply_composeSurfaceRegistration`, `composeSurfaceRegistration_eq_iff`,
  `bijective_composeSurfaceRegistration`, `composeSurfaceRegistration_landmarks_of_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2311_18474

open Matrix
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Landmark Registration Loss in Cartesian and Spherical Coordinates -/

section LandmarkLoss

/-- Landmark-based surface registration loss
$\frac{1}{2|S_L|} \sum_{i \in S_L} \|\mathbf{f}_i - \mathbf{f}_{0,i}\|_2^2$ over `S_L`. -/
noncomputable def landmarkRegLoss {V : Type*} (S_L : Finset V)
    (f₀ f : V → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / (2 * (S_L.card : ℝ))) * ∑ i ∈ S_L, ‖f i - f₀ i‖ ^ 2

/-- Definitional unfolding of `landmarkRegLoss`. -/
theorem landmarkRegLoss_def {V : Type*} (S_L : Finset V) (f₀ f : V → EuclideanSpace ℝ (Fin 3)) :
    landmarkRegLoss S_L f₀ f = (1 / (2 * (S_L.card : ℝ))) * ∑ i ∈ S_L, ‖f i - f₀ i‖ ^ 2 := by rfl

/-- `landmarkRegLoss` on an empty landmark set vanishes. -/
@[simp, grind =] theorem landmarkRegLoss_empty {V : Type*} (f₀ f : V → EuclideanSpace ℝ (Fin 3)) :
    landmarkRegLoss ∅ f₀ f = 0 := by simp [landmarkRegLoss_def]

/-- `landmarkRegLoss` vanishes when `f` coincides with `f₀`. -/
@[simp, grind =] theorem landmarkRegLoss_self {V : Type*} (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) :
    landmarkRegLoss S_L f₀ f₀ = 0 := by simp [landmarkRegLoss_def]

/-- Symmetry of `landmarkRegLoss` in the reference and moving landmark maps. -/
theorem landmarkRegLoss_symm {V : Type*} (S_L : Finset V) (f₀ f : V → EuclideanSpace ℝ (Fin 3)) :
    landmarkRegLoss S_L f₀ f = landmarkRegLoss S_L f f₀ := by
  rw [landmarkRegLoss_def, landmarkRegLoss_def]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [norm_sub_rev])

/-- `landmarkRegLoss` is non-negative for all landmark sets and vertex maps. -/
theorem landmarkRegLoss_nonneg {V : Type*} (S_L : Finset V)
    (f₀ f : V → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ landmarkRegLoss S_L f₀ f := by
  rw [landmarkRegLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On a nonempty landmark set `S_L`, `landmarkRegLoss` vanishes iff `f` agrees with `f₀` on
`S_L`. -/
theorem landmarkRegLoss_eq_zero_iff {V : Type*} {S_L : Finset V} (hSL : S_L.Nonempty)
    {f₀ f : V → EuclideanSpace ℝ (Fin 3)} :
    landmarkRegLoss S_L f₀ f = 0 ↔ ∀ i ∈ S_L, f i = f₀ i := by
  have hcard : (0 : ℝ) < (S_L.card : ℝ) := Nat.cast_pos.mpr hSL.card_pos
  have hcoef : (1 / (2 * (S_L.card : ℝ))) ≠ 0 := by positivity
  rw [landmarkRegLoss_def, mul_eq_zero, or_iff_right hcoef,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact forall₂_congr fun _ _ ↦ by rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Unit-sphere inner-product representation
$\frac{1}{|S_L|} \sum_{i \in S_L} (1 - \langle \mathbf{f}_{0,i}, \mathbf{f}_i \rangle)$ of
`landmarkRegLoss`. -/
theorem landmarkRegLoss_eq_sum_one_sub_inner {V : Type*} (S_L : Finset V)
    {f₀ f : V → EuclideanSpace ℝ (Fin 3)} (hf₀ : ∀ i ∈ S_L, ‖f₀ i‖ = 1)
    (hf : ∀ i ∈ S_L, ‖f i‖ = 1) :
    landmarkRegLoss S_L f₀ f = (1 / (S_L.card : ℝ)) * ∑ i ∈ S_L, (1 - ⟪f₀ i, f i⟫_ℝ) := by
  rw [landmarkRegLoss_def]
  have hsum : (∑ i ∈ S_L, ‖f i - f₀ i‖ ^ 2) = 2 * ∑ i ∈ S_L, (1 - ⟪f₀ i, f i⟫_ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [norm_sub_sq_real, hf i hi, hf₀ i hi, real_inner_comm (f i) (f₀ i)]; ring
  rw [hsum]; by_cases h0 : (S_L.card : ℝ) = 0 <;> [simp [h0]; field_simp [h0]]

/-- Spherical landmark registration loss $E_{\mathrm{reg}}(\boldsymbol{\theta}, \boldsymbol{\phi})
= E_{\mathrm{reg}}(\mathbf{f}(\boldsymbol{\theta}, \boldsymbol{\phi}))$. -/
noncomputable def sphericalLandmarkRegLoss {V : Type*} (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) : ℝ :=
  landmarkRegLoss S_L f₀ (sphCoordMap θ φ)

/-- Definitional unfolding of `sphericalLandmarkRegLoss`. -/
theorem sphericalLandmarkRegLoss_def {V : Type*} (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphericalLandmarkRegLoss S_L f₀ θ φ = landmarkRegLoss S_L f₀ (sphCoordMap θ φ) := by rfl

/-- `sphericalLandmarkRegLoss` on an empty landmark set vanishes. -/
@[simp, grind =] theorem sphericalLandmarkRegLoss_empty {V : Type*}
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphericalLandmarkRegLoss ∅ f₀ θ φ = 0 := by simp [sphericalLandmarkRegLoss_def]

/-- `sphericalLandmarkRegLoss` is always non-negative. -/
theorem sphericalLandmarkRegLoss_nonneg {V : Type*} (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    0 ≤ sphericalLandmarkRegLoss S_L f₀ θ φ :=
  landmarkRegLoss_nonneg S_L f₀ (sphCoordMap θ φ)

/-- Guarded vanishing characterization of `sphericalLandmarkRegLoss` on nonempty `S_L`. -/
theorem sphericalLandmarkRegLoss_eq_zero_iff {V : Type*} {S_L : Finset V} (hSL : S_L.Nonempty)
    {f₀ : V → EuclideanSpace ℝ (Fin 3)} {θ φ : V → ℝ} :
    sphericalLandmarkRegLoss S_L f₀ θ φ = 0 ↔ ∀ i ∈ S_L, sphCoordMap θ φ i = f₀ i := by
  rw [sphericalLandmarkRegLoss_def, landmarkRegLoss_eq_zero_iff hSL]

/-- Unit-sphere inner-product form of `sphericalLandmarkRegLoss` for unit-norm landmarks. -/
theorem sphericalLandmarkRegLoss_eq_sum_one_sub_inner {V : Type*} (S_L : Finset V)
    {f₀ : V → EuclideanSpace ℝ (Fin 3)} (hf₀ : ∀ i ∈ S_L, ‖f₀ i‖ = 1) (θ φ : V → ℝ) :
    sphericalLandmarkRegLoss S_L f₀ θ φ =
      (1 / (S_L.card : ℝ)) * ∑ i ∈ S_L, (1 - ⟪f₀ i, sphCoordPoint (θ i) (φ i)⟫_ℝ) :=
  landmarkRegLoss_eq_sum_one_sub_inner S_L hf₀ fun i _ ↦ norm_sphCoordPoint (θ i) (φ i)

/-- Vertex-wise integer-$2\pi$ periodicity of `sphericalLandmarkRegLoss` in both spherical angles.
-/
theorem sphericalLandmarkRegLoss_add_two_pi {V : Type*} (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (k m : V → ℤ) :
    sphericalLandmarkRegLoss S_L f₀ (fun i ↦ θ i + (k i : ℝ) * (2 * Real.pi))
        (fun i ↦ φ i + (m i : ℝ) * (2 * Real.pi)) =
      sphericalLandmarkRegLoss S_L f₀ θ φ := by
  rw [sphericalLandmarkRegLoss_def, sphericalLandmarkRegLoss_def]
  have hmap : sphCoordMap (fun i ↦ θ i + (k i : ℝ) * (2 * Real.pi))
      (fun i ↦ φ i + (m i : ℝ) * (2 * Real.pi)) = sphCoordMap θ φ := by
    ext i c; fin_cases c <;>
      simp [sphCoordMap_apply, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  rw [hmap]

end LandmarkLoss

/-! ### Exact Spherical Gradient and Vertex-Diagonal Hessian -/

section SphericalDerivatives

/-- Azimuthal partial derivative $(\nabla_{\boldsymbol{\theta}} E_{\mathrm{reg}})_i$ of
`sphericalLandmarkRegLoss` at vertex `i`. -/
noncomputable def sphericalLandmarkGradTheta {V : Type*} [DecidableEq V] (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) : ℝ :=
  if i ∈ S_L then
    (1 / (S_L.card : ℝ)) * ⟪sphCoordPoint (θ i) (φ i) - f₀ i, sphTangentThetaPoint (θ i) (φ i)⟫_ℝ
  else 0

/-- Definitional unfolding of `sphericalLandmarkGradTheta`. -/
theorem sphericalLandmarkGradTheta_def {V : Type*} [DecidableEq V] (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphericalLandmarkGradTheta S_L f₀ θ φ = fun i ↦ if i ∈ S_L then
      (1 / (S_L.card : ℝ)) *
        ⟪sphCoordPoint (θ i) (φ i) - f₀ i, sphTangentThetaPoint (θ i) (φ i)⟫_ℝ
      else 0 := by rfl

/-- Pointwise evaluation of `sphericalLandmarkGradTheta`. -/
@[simp, grind =] theorem sphericalLandmarkGradTheta_apply {V : Type*} [DecidableEq V]
    (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) :
    sphericalLandmarkGradTheta S_L f₀ θ φ i = if i ∈ S_L then
      (1 / (S_L.card : ℝ)) *
        ⟪sphCoordPoint (θ i) (φ i) - f₀ i, sphTangentThetaPoint (θ i) (φ i)⟫_ℝ
      else 0 := by rfl

/-- Tangential orthogonality simplifies the azimuthal inner product against `sphCoordPoint - f₀`
to $-\langle \mathbf{f}_{0,i}, \partial_\theta \mathbf{f}_i \rangle = f_{0,i,0} y_i -
f_{0,i,1} x_i$. -/
theorem sphericalLandmarkGradTheta_eq_neg_inner {V : Type*} [DecidableEq V] (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) :
    ⟪sphCoordPoint (θ i) (φ i) - f₀ i, sphTangentThetaPoint (θ i) (φ i)⟫_ℝ =
        -⟪f₀ i, sphTangentThetaPoint (θ i) (φ i)⟫_ℝ ∧
      -⟪f₀ i, sphTangentThetaPoint (θ i) (φ i)⟫_ℝ =
        f₀ i 0 * sphY θ φ i - f₀ i 1 * sphX θ φ i ∧
      sphericalLandmarkGradTheta S_L f₀ θ φ i =
        if i ∈ S_L then (1 / (S_L.card : ℝ)) * (f₀ i 0 * sphY θ φ i - f₀ i 1 * sphX θ φ i)
        else 0 := by
  have h1 : ⟪sphCoordPoint (θ i) (φ i) - f₀ i, sphTangentThetaPoint (θ i) (φ i)⟫_ℝ =
      -⟪f₀ i, sphTangentThetaPoint (θ i) (φ i)⟫_ℝ := by
    rw [inner_sub_left, inner_sphCoordPoint_sphTangentThetaPoint, zero_sub]
  have h2 : -⟪f₀ i, sphTangentThetaPoint (θ i) (φ i)⟫_ℝ =
      f₀ i 0 * sphY θ φ i - f₀ i 1 * sphX θ φ i := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [sphTangentThetaPoint_zero, sphTangentThetaPoint_one, sphTangentThetaPoint_two,
      RCLike.inner_apply, conj_trivial, sphX_apply, sphY_apply]; ring
  exact ⟨h1, h2, by rw [sphericalLandmarkGradTheta_apply, h1, h2]⟩

/-- Polar partial derivative $(\nabla_{\boldsymbol{\phi}} E_{\mathrm{reg}})_i$ of
`sphericalLandmarkRegLoss` at vertex `i`. -/
noncomputable def sphericalLandmarkGradPhi {V : Type*} [DecidableEq V] (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) : ℝ :=
  if i ∈ S_L then
    (1 / (S_L.card : ℝ)) * ⟪sphCoordPoint (θ i) (φ i) - f₀ i, sphTangentPhiPoint (θ i) (φ i)⟫_ℝ
  else 0

/-- Definitional unfolding of `sphericalLandmarkGradPhi`. -/
theorem sphericalLandmarkGradPhi_def {V : Type*} [DecidableEq V] (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphericalLandmarkGradPhi S_L f₀ θ φ = fun i ↦ if i ∈ S_L then
      (1 / (S_L.card : ℝ)) * ⟪sphCoordPoint (θ i) (φ i) - f₀ i, sphTangentPhiPoint (θ i) (φ i)⟫_ℝ
      else 0 := by rfl

/-- Pointwise evaluation of `sphericalLandmarkGradPhi`. -/
@[simp, grind =] theorem sphericalLandmarkGradPhi_apply {V : Type*} [DecidableEq V]
    (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) :
    sphericalLandmarkGradPhi S_L f₀ θ φ i = if i ∈ S_L then
      (1 / (S_L.card : ℝ)) * ⟪sphCoordPoint (θ i) (φ i) - f₀ i, sphTangentPhiPoint (θ i) (φ i)⟫_ℝ
      else 0 := by rfl

/-- Tangential orthogonality simplifies the polar inner product against `sphCoordPoint - f₀` to
$-\langle \mathbf{f}_{0,i}, \partial_\phi \mathbf{f}_i \rangle =
-(f_{0,i,0} u_i + f_{0,i,1} v_i - f_{0,i,2} w_i)$. -/
theorem sphericalLandmarkGradPhi_eq_neg_inner {V : Type*} [DecidableEq V] (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) :
    ⟪sphCoordPoint (θ i) (φ i) - f₀ i, sphTangentPhiPoint (θ i) (φ i)⟫_ℝ =
        -⟪f₀ i, sphTangentPhiPoint (θ i) (φ i)⟫_ℝ ∧
      -⟪f₀ i, sphTangentPhiPoint (θ i) (φ i)⟫_ℝ =
        -(f₀ i 0 * sphU θ φ i + f₀ i 1 * sphV θ φ i - f₀ i 2 * sphW φ i) ∧
      sphericalLandmarkGradPhi S_L f₀ θ φ i =
        if i ∈ S_L then
          (1 / (S_L.card : ℝ)) * -(f₀ i 0 * sphU θ φ i + f₀ i 1 * sphV θ φ i - f₀ i 2 * sphW φ i)
        else 0 := by
  have h1 : ⟪sphCoordPoint (θ i) (φ i) - f₀ i, sphTangentPhiPoint (θ i) (φ i)⟫_ℝ =
      -⟪f₀ i, sphTangentPhiPoint (θ i) (φ i)⟫_ℝ := by
    rw [inner_sub_left, inner_sphCoordPoint_sphTangentPhiPoint, zero_sub]
  have h2 : -⟪f₀ i, sphTangentPhiPoint (θ i) (φ i)⟫_ℝ =
      -(f₀ i 0 * sphU θ φ i + f₀ i 1 * sphV θ φ i - f₀ i 2 * sphW φ i) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [sphTangentPhiPoint_zero, sphTangentPhiPoint_one, sphTangentPhiPoint_two,
      RCLike.inner_apply, conj_trivial, sphU_apply, sphV_apply, sphW_apply]; ring
  exact ⟨h1, h2, by rw [sphericalLandmarkGradPhi_apply, h1, h2]⟩

/-- Stacked $2|V|$-dimensional spherical landmark gradient vector indexed by `Fin 2 × V`. -/
noncomputable def sphericalLandmarkGrad {V : Type*} [DecidableEq V] (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (p : Fin 2 × V) : ℝ :=
  if p.1 = 0 then sphericalLandmarkGradTheta S_L f₀ θ φ p.2
  else sphericalLandmarkGradPhi S_L f₀ θ φ p.2

/-- Definitional unfolding of `sphericalLandmarkGrad`. -/
theorem sphericalLandmarkGrad_def {V : Type*} [DecidableEq V] (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphericalLandmarkGrad S_L f₀ θ φ = fun p ↦
      if p.1 = 0 then sphericalLandmarkGradTheta S_L f₀ θ φ p.2
      else sphericalLandmarkGradPhi S_L f₀ θ φ p.2 := by rfl

/-- Pointwise evaluation of `sphericalLandmarkGrad`. -/
@[simp, grind =] theorem sphericalLandmarkGrad_apply {V : Type*} [DecidableEq V] (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (p : Fin 2 × V) :
    sphericalLandmarkGrad S_L f₀ θ φ p =
      if p.1 = 0 then sphericalLandmarkGradTheta S_L f₀ θ φ p.2
      else sphericalLandmarkGradPhi S_L f₀ θ φ p.2 := by rfl

/-- `sphericalLandmarkGrad` vanishes at every non-landmark vertex `p.2 ∉ S_L`. -/
theorem sphericalLandmarkGrad_eq_zero_of_notMem {V : Type*} [DecidableEq V] (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) {p : Fin 2 × V} (hp : p.2 ∉ S_L) :
    sphericalLandmarkGrad S_L f₀ θ φ p = 0 := by simp [sphericalLandmarkGrad_apply, hp]

/-- Vertex-diagonal $2|V| \times 2|V|$ spherical Hessian matrix of `sphericalLandmarkRegLoss`. -/
noncomputable def sphericalLandmarkHessian {V : Type*} [DecidableEq V] (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) : Matrix (Fin 2 × V) (Fin 2 × V) ℝ :=
  Matrix.of fun p q ↦
    if p.2 = q.2 ∧ p.2 ∈ S_L then
      let i := p.2
      (1 / (S_L.card : ℝ)) *
        if p.1 = 0 then
          if q.1 = 0 then f₀ i 0 * sphX θ φ i + f₀ i 1 * sphY θ φ i
          else f₀ i 0 * sphV θ φ i - f₀ i 1 * sphU θ φ i
        else
          if q.1 = 0 then f₀ i 0 * sphV θ φ i - f₀ i 1 * sphU θ φ i
          else f₀ i 0 * sphX θ φ i + f₀ i 1 * sphY θ φ i + f₀ i 2 * sphZ φ i
    else 0

/-- Definitional unfolding of `sphericalLandmarkHessian`. -/
theorem sphericalLandmarkHessian_def {V : Type*} [DecidableEq V] (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphericalLandmarkHessian S_L f₀ θ φ = Matrix.of fun p q ↦
      if p.2 = q.2 ∧ p.2 ∈ S_L then
        let i := p.2
        (1 / (S_L.card : ℝ)) *
          if p.1 = 0 then
            if q.1 = 0 then f₀ i 0 * sphX θ φ i + f₀ i 1 * sphY θ φ i
            else f₀ i 0 * sphV θ φ i - f₀ i 1 * sphU θ φ i
          else
            if q.1 = 0 then f₀ i 0 * sphV θ φ i - f₀ i 1 * sphU θ φ i
            else f₀ i 0 * sphX θ φ i + f₀ i 1 * sphY θ φ i + f₀ i 2 * sphZ φ i
      else 0 := by rfl

/-- Entrywise evaluation of `sphericalLandmarkHessian`. -/
@[simp, grind =] theorem sphericalLandmarkHessian_apply {V : Type*} [DecidableEq V]
    (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (p q : Fin 2 × V) :
    sphericalLandmarkHessian S_L f₀ θ φ p q =
      if p.2 = q.2 ∧ p.2 ∈ S_L then
        let i := p.2
        (1 / (S_L.card : ℝ)) *
          if p.1 = 0 then
            if q.1 = 0 then f₀ i 0 * sphX θ φ i + f₀ i 1 * sphY θ φ i
            else f₀ i 0 * sphV θ φ i - f₀ i 1 * sphU θ φ i
          else
            if q.1 = 0 then f₀ i 0 * sphV θ φ i - f₀ i 1 * sphU θ φ i
            else f₀ i 0 * sphX θ φ i + f₀ i 1 * sphY θ φ i + f₀ i 2 * sphZ φ i
      else 0 := by rfl

/-- `sphericalLandmarkHessian` is a symmetric matrix. -/
theorem sphericalLandmarkHessian_isSymm {V : Type*} [DecidableEq V] (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    (sphericalLandmarkHessian S_L f₀ θ φ).IsSymm := by
  ext ⟨a, i⟩ ⟨b, j⟩; simp only [Matrix.transpose_apply, sphericalLandmarkHessian_apply]
  by_cases hij : i = j
  · subst hij; fin_cases a <;> fin_cases b <;> simp
  · simp [hij, Ne.symm hij]

/-- Vertex-diagonality of `sphericalLandmarkHessian`: entries between distinct vertices vanish. -/
theorem sphericalLandmarkHessian_eq_zero_of_ne {V : Type*} [DecidableEq V] (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) {p q : Fin 2 × V} (hne : p.2 ≠ q.2) :
    sphericalLandmarkHessian S_L f₀ θ φ p q = 0 := by simp [sphericalLandmarkHessian_apply, hne]

/-- Non-landmark row vanishing: `sphericalLandmarkHessian` vanishes when `p.2 ∉ S_L`. -/
theorem sphericalLandmarkHessian_eq_zero_of_notMem {V : Type*} [DecidableEq V] (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) {p : Fin 2 × V} (hp : p.2 ∉ S_L)
    (q : Fin 2 × V) :
    sphericalLandmarkHessian S_L f₀ θ φ p q = 0 := by simp [sphericalLandmarkHessian_apply, hp]

/-- Non-landmark column vanishing: `sphericalLandmarkHessian` vanishes when `q.2 ∉ S_L`. -/
theorem sphericalLandmarkHessian_eq_zero_of_notMem_right {V : Type*} [DecidableEq V]
    (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (p : Fin 2 × V)
    {q : Fin 2 × V} (hq : q.2 ∉ S_L) :
    sphericalLandmarkHessian S_L f₀ θ φ p q = 0 := by
  rw [← (sphericalLandmarkHessian_isSymm S_L f₀ θ φ).apply,
    sphericalLandmarkHessian_eq_zero_of_notMem S_L f₀ θ φ hq p]

private noncomputable def evalSphAngleCLM {V : Type*} (p : Fin 2 × V) :
    (Fin 2 × V → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × V ↦ ℝ) p

@[simp] private lemma evalSphAngleCLM_apply {V : Type*} (p : Fin 2 × V)
    (dω : Fin 2 × V → ℝ) : evalSphAngleCLM p dω = dω p := by rfl

/-- Continuous linear functional `dω ↦ sphericalLandmarkGrad S_L f₀ θ φ ⬝ᵥ dω`. -/
noncomputable def sphericalLandmarkGradCLM {V : Type*} [Fintype V] [DecidableEq V]
    (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    (Fin 2 × V → ℝ) →L[ℝ] ℝ :=
  ∑ p : Fin 2 × V, sphericalLandmarkGrad S_L f₀ θ φ p • evalSphAngleCLM p

/-- Definitional unfolding of `sphericalLandmarkGradCLM`. -/
theorem sphericalLandmarkGradCLM_def {V : Type*} [Fintype V] [DecidableEq V]
    (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphericalLandmarkGradCLM S_L f₀ θ φ =
      ∑ p : Fin 2 × V, sphericalLandmarkGrad S_L f₀ θ φ p •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × V ↦ ℝ) p := by rfl

/-- Evaluation of `sphericalLandmarkGradCLM` as a dot product with `sphericalLandmarkGrad`. -/
@[simp, grind =] theorem sphericalLandmarkGradCLM_apply {V : Type*} [Fintype V] [DecidableEq V]
    (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (dω : Fin 2 × V → ℝ) :
    sphericalLandmarkGradCLM S_L f₀ θ φ dω = sphericalLandmarkGrad S_L f₀ θ φ ⬝ᵥ dω := by
  simp only [sphericalLandmarkGradCLM_def, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]

/-- Continuous linear map `dω ↦ sphericalLandmarkHessian S_L f₀ θ φ *ᵥ dω`. -/
noncomputable def sphericalLandmarkHessianCLM {V : Type*} [Fintype V] [DecidableEq V]
    (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    (Fin 2 × V → ℝ) →L[ℝ] (Fin 2 × V → ℝ) :=
  ContinuousLinearMap.pi fun p ↦
    ∑ q : Fin 2 × V, sphericalLandmarkHessian S_L f₀ θ φ p q • evalSphAngleCLM q

/-- Definitional unfolding of `sphericalLandmarkHessianCLM`. -/
theorem sphericalLandmarkHessianCLM_def {V : Type*} [Fintype V] [DecidableEq V]
    (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphericalLandmarkHessianCLM S_L f₀ θ φ = ContinuousLinearMap.pi fun p ↦
      ∑ q : Fin 2 × V, sphericalLandmarkHessian S_L f₀ θ φ p q •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × V ↦ ℝ) q := by rfl

/-- Evaluation of `sphericalLandmarkHessianCLM` as matrix-vector multiplication. -/
@[simp, grind =] theorem sphericalLandmarkHessianCLM_apply {V : Type*} [Fintype V] [DecidableEq V]
    (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (dω : Fin 2 × V → ℝ) :
    sphericalLandmarkHessianCLM S_L f₀ θ φ dω = sphericalLandmarkHessian S_L f₀ θ φ *ᵥ dω := by
  ext p; simp only [sphericalLandmarkHessianCLM_def, ContinuousLinearMap.pi_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.mulVec, dotProduct]

private lemma half_norm_sphCoordPoint_sub_sq (a b : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    (1 / 2 : ℝ) * ‖sphCoordPoint a b - y‖ ^ 2 =
      (1 + ‖y‖ ^ 2) / 2 - (y 0 * (Real.cos a * Real.sin b) + y 1 * (Real.sin a * Real.sin b) +
        y 2 * Real.cos b) := by
  have h1 : ‖sphCoordPoint a b‖ ^ 2 = 1 := by rw [norm_sphCoordPoint, one_pow]
  have hinn : ⟪sphCoordPoint a b, y⟫_ℝ =
      y 0 * (Real.cos a * Real.sin b) + y 1 * (Real.sin a * Real.sin b) + y 2 * Real.cos b := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [sphCoordPoint_zero, sphCoordPoint_one, sphCoordPoint_two,
      RCLike.inner_apply, conj_trivial]
  rw [norm_sub_sq_real, h1, hinn]; ring

private lemma hasFDerivAt_angle_pair {V : Type*} [Finite V] (θ φ : V → ℝ) (i : V) :
    let ω₀ : Fin 2 × V → ℝ := fun p ↦ if p.1 = 0 then θ p.2 else φ p.2
    HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ Real.cos (ω (0, i)))
        (-Real.sin (θ i) • evalSphAngleCLM (0, i)) ω₀ ∧
      HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ Real.sin (ω (0, i)))
        (Real.cos (θ i) • evalSphAngleCLM (0, i)) ω₀ ∧
      HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ Real.cos (ω (1, i)))
        (-Real.sin (φ i) • evalSphAngleCLM (1, i)) ω₀ ∧
      HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ Real.sin (ω (1, i)))
        (Real.cos (φ i) • evalSphAngleCLM (1, i)) ω₀ := by
  cases nonempty_fintype V
  dsimp only; set ω₀ : Fin 2 × V → ℝ := fun p ↦ if p.1 = 0 then θ p.2 else φ p.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((Real.hasDerivAt_cos (θ i)).comp_hasFDerivAt ω₀
      (evalSphAngleCLM (0, i)).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  · exact ((Real.hasDerivAt_sin (θ i)).comp_hasFDerivAt ω₀
      (evalSphAngleCLM (0, i)).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  · exact ((Real.hasDerivAt_cos (φ i)).comp_hasFDerivAt ω₀
      (evalSphAngleCLM (1, i)).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  · exact ((Real.hasDerivAt_sin (φ i)).comp_hasFDerivAt ω₀
      (evalSphAngleCLM (1, i)).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Exact first Fréchet derivative of `sphericalLandmarkRegLoss` with respect to stacked spherical
coordinates $\omega = (\boldsymbol{\theta}, \boldsymbol{\phi})$. -/
theorem hasFDerivAt_sphericalLandmarkRegLoss {V : Type*} [Fintype V] [DecidableEq V]
    (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    HasFDerivAt
      (fun ω : Fin 2 × V → ℝ ↦
        sphericalLandmarkRegLoss S_L f₀ (fun i ↦ ω (0, i)) (fun i ↦ ω (1, i)))
      (sphericalLandmarkGradCLM S_L f₀ θ φ)
      (fun p ↦ if p.1 = 0 then θ p.2 else φ p.2) := by
  set ω₀ : Fin 2 × V → ℝ := fun p ↦ if p.1 = 0 then θ p.2 else φ p.2
  have hterm : ∀ i ∈ S_L,
      HasFDerivAt
        (fun ω : Fin 2 × V → ℝ ↦ (1 / 2 : ℝ) * ‖sphCoordPoint (ω (0, i)) (ω (1, i)) - f₀ i‖ ^ 2)
        ((f₀ i 0 * sphY θ φ i - f₀ i 1 * sphX θ φ i) • evalSphAngleCLM (0, i) +
          (-(f₀ i 0 * sphU θ φ i + f₀ i 1 * sphV θ φ i - f₀ i 2 * sphW φ i)) •
            evalSphAngleCLM (1, i)) ω₀ := fun i _ ↦ by
    obtain ⟨hc0, hs0, hc1, hs1⟩ := hasFDerivAt_angle_pair θ φ i
    have hraw := (hasFDerivAt_const ((1 + ‖f₀ i‖ ^ 2) / 2) ω₀).fun_sub
      ((((hc0.fun_mul hs1).const_mul (f₀ i 0)).fun_add
        ((hs0.fun_mul hs1).const_mul (f₀ i 1))).fun_add
        (hc1.const_mul (f₀ i 2)))
    refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ω ↦
      half_norm_sphCoordPoint_sub_sq (ω (0, i)) (ω (1, i)) (f₀ i))).congr_fderiv ?_
    ext dω
    simp only [sub_apply, FunLike.coe_zero, Pi.zero_apply, add_apply, FunLike.coe_smul,
      Pi.smul_apply, evalSphAngleCLM_apply, Fin.isValue, ↓reduceIte, one_ne_zero, smul_eq_mul,
      sphX_apply, sphY_apply, sphU_apply, sphV_apply, sphW_apply]
    ring
  have hmain : HasFDerivAt
      (fun ω : Fin 2 × V → ℝ ↦ (1 / (S_L.card : ℝ)) *
        ∑ i ∈ S_L, ((1 / 2 : ℝ) * ‖sphCoordPoint (ω (0, i)) (ω (1, i)) - f₀ i‖ ^ 2))
      (sphericalLandmarkGradCLM S_L f₀ θ φ) ω₀ := by
    refine ((HasFDerivAt.fun_sum hterm).const_mul (1 / (S_L.card : ℝ))).congr_fderiv ?_
    ext dω
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, add_apply,
      evalSphAngleCLM_apply, smul_eq_mul, sphericalLandmarkGradCLM_apply, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, sphericalLandmarkGrad_apply,
      ↓reduceIte, one_ne_zero]
    simp_rw [(sphericalLandmarkGradTheta_eq_neg_inner S_L f₀ θ φ _).2.2,
      (sphericalLandmarkGradPhi_eq_neg_inner S_L f₀ θ φ _).2.2]
    have hsum0 : (∑ i : V,
          (if i ∈ S_L then (1 / (S_L.card : ℝ)) * (f₀ i 0 * sphY θ φ i - f₀ i 1 * sphX θ φ i)
            else 0) * dω (0, i)) =
        ∑ i ∈ S_L,
          (1 / (S_L.card : ℝ)) * (f₀ i 0 * sphY θ φ i - f₀ i 1 * sphX θ φ i) * dω (0, i) := by
      rw [← Finset.sum_subset (Finset.subset_univ S_L) fun i _ hi ↦ by simp [hi]]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    have hsum1 : (∑ i : V,
          (if i ∈ S_L then (1 / (S_L.card : ℝ)) *
            -(f₀ i 0 * sphU θ φ i + f₀ i 1 * sphV θ φ i - f₀ i 2 * sphW φ i) else 0) *
            dω (1, i)) =
        ∑ i ∈ S_L, (1 / (S_L.card : ℝ)) *
          -(f₀ i 0 * sphU θ φ i + f₀ i 1 * sphV θ φ i - f₀ i 2 * sphW φ i) * dω (1, i) := by
      rw [← Finset.sum_subset (Finset.subset_univ S_L) fun i _ hi ↦ by simp [hi]]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    rw [hsum0, hsum1, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine hmain.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [sphericalLandmarkRegLoss_def, landmarkRegLoss_def, ← Finset.mul_sum]
  have hinv : (1 / (2 * (S_L.card : ℝ))) = (1 / (S_L.card : ℝ)) * (1 / 2 : ℝ) := by
    rw [one_div, one_div, one_div, mul_inv, mul_comm]
  rw [hinv, mul_assoc]; rfl

/-- Exact Fréchet derivative of `sphericalLandmarkGrad` with respect to stacked spherical
coordinates $\omega = (\boldsymbol{\theta}, \boldsymbol{\phi})$, realized by
`sphericalLandmarkHessianCLM`. -/
theorem hasFDerivAt_sphericalLandmarkGrad {V : Type*} [Fintype V] [DecidableEq V]
    (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    HasFDerivAt
      (fun ω : Fin 2 × V → ℝ ↦
        sphericalLandmarkGrad S_L f₀ (fun i ↦ ω (0, i)) (fun i ↦ ω (1, i)))
      (sphericalLandmarkHessianCLM S_L f₀ θ φ)
      (fun p ↦ if p.1 = 0 then θ p.2 else φ p.2) := by
  set ω₀ : Fin 2 × V → ℝ := fun p ↦ if p.1 = 0 then θ p.2 else φ p.2
  refine hasFDerivAt_pi.mpr fun ⟨a, i⟩ ↦ ?_
  by_cases hi : i ∈ S_L
  · obtain ⟨hc0, hs0, hc1, hs1⟩ := hasFDerivAt_angle_pair θ φ i
    have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
    rcases ha with rfl | rfl
    · have hraw := ((((hs0.fun_mul hs1).const_mul (f₀ i 0)).fun_sub
        ((hc0.fun_mul hs1).const_mul (f₀ i 1))).const_mul (1 / (S_L.card : ℝ)))
      refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ω ↦ ?_)).congr_fderiv ?_
      · simp only [sphericalLandmarkGrad_apply, Fin.isValue, ↓reduceIte,
          (sphericalLandmarkGradTheta_eq_neg_inner S_L f₀ _ _ i).2.2, hi, sphX_apply, sphY_apply]
      · ext dω
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, sub_apply,
          add_apply, evalSphAngleCLM_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
          ↓reduceIte, one_ne_zero, smul_eq_mul]
        rw [Finset.sum_eq_single i
            (fun j _ hji ↦ by simp [sphericalLandmarkHessian_apply, hji.symm])
            (fun h ↦ absurd (Finset.mem_univ i) h),
          Finset.sum_eq_single i
            (fun j _ hji ↦ by simp [sphericalLandmarkHessian_apply, hji.symm])
            (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp only [sphericalLandmarkHessian_apply, Fin.isValue, true_and, hi, ↓reduceIte,
          one_ne_zero, sphX_apply, sphY_apply, sphU_apply, sphV_apply]; ring
    · have hraw := ((((((hc0.fun_mul hc1).const_mul (f₀ i 0)).fun_add
        ((hs0.fun_mul hc1).const_mul (f₀ i 1))).fun_sub
        (hs1.const_mul (f₀ i 2))).fun_neg).const_mul (1 / (S_L.card : ℝ)))
      refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ω ↦ ?_)).congr_fderiv ?_
      · simp only [sphericalLandmarkGrad_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
          (sphericalLandmarkGradPhi_eq_neg_inner S_L f₀ _ _ i).2.2, hi, sphU_apply, sphV_apply,
          sphW_apply]
      · ext dω
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, neg_apply,
          sub_apply, add_apply, evalSphAngleCLM_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          Fin.isValue, ↓reduceIte, one_ne_zero, smul_eq_mul]
        rw [Finset.sum_eq_single i
            (fun j _ hji ↦ by simp [sphericalLandmarkHessian_apply, hji.symm])
            (fun h ↦ absurd (Finset.mem_univ i) h),
          Finset.sum_eq_single i
            (fun j _ hji ↦ by simp [sphericalLandmarkHessian_apply, hji.symm])
            (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp only [sphericalLandmarkHessian_apply, Fin.isValue, true_and, hi, ↓reduceIte,
          one_ne_zero, sphX_apply, sphY_apply, sphZ_apply, sphU_apply, sphV_apply]; ring
  · refine ((hasFDerivAt_const (0 : ℝ) ω₀).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ω ↦ ?_)).congr_fderiv ?_
    · exact sphericalLandmarkGrad_eq_zero_of_notMem S_L f₀ (fun j ↦ ω (0, j))
        (fun j ↦ ω (1, j)) (p := (a, i)) hi
    · ext dω
      simp only [FunLike.coe_zero, Pi.zero_apply, FunLike.coe_sum, Finset.sum_apply,
        FunLike.coe_smul, Pi.smul_apply, evalSphAngleCLM_apply, smul_eq_mul]
      exact (Finset.sum_eq_zero fun q _ ↦ by
        rw [sphericalLandmarkHessian_eq_zero_of_notMem S_L f₀ θ φ (p := (a, i)) hi q,
          zero_mul]).symm

/-- At exact landmark alignment $\mathbf{f}_{0,i} = \mathbf{f}(\theta_i, \phi_i)$ on `S_L`, the
quadratic form of `sphericalLandmarkHessian` equals
$\frac{1}{|S_L|} \sum_{i \in S_L} (\sin^2\phi_i \, d\theta_i^2 + d\phi_i^2) \ge 0$. -/
theorem sphericalLandmarkHessian_aligned_quadratic_form {V : Type*} [Fintype V] [DecidableEq V]
    (S_L : Finset V) {f₀ : V → EuclideanSpace ℝ (Fin 3)} {θ φ : V → ℝ}
    (hAlign : ∀ i ∈ S_L, f₀ i = sphCoordPoint (θ i) (φ i)) (dω : Fin 2 × V → ℝ) :
    dω ⬝ᵥ (sphericalLandmarkHessian S_L f₀ θ φ *ᵥ dω) =
      (1 / (S_L.card : ℝ)) *
        ∑ i ∈ S_L, (Real.sin (φ i) ^ 2 * dω (0, i) ^ 2 + dω (1, i) ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
  have hrow0 : ∀ i : V,
      dω (0, i) * (∑ j : V, sphericalLandmarkHessian S_L f₀ θ φ (0, i) (0, j) * dω (0, j) +
          ∑ j : V, sphericalLandmarkHessian S_L f₀ θ φ (0, i) (1, j) * dω (1, j)) =
        if i ∈ S_L then (1 / (S_L.card : ℝ)) * (Real.sin (φ i) ^ 2 * dω (0, i) ^ 2) else 0 := by
    intro i
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [sphericalLandmarkHessian_apply, hji.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single i (fun j _ hji ↦ by simp [sphericalLandmarkHessian_apply, hji.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
    by_cases hi : i ∈ S_L
    · simp only [sphericalLandmarkHessian_apply, Fin.isValue, true_and, hi, ↓reduceIte,
        one_ne_zero, hAlign i hi, sphCoordPoint_zero, sphCoordPoint_one, sphX_apply, sphY_apply,
        sphU_apply, sphV_apply]
      have hscθ := Real.sin_sq_add_cos_sq (θ i)
      calc dω (0, i) * ((1 / (S_L.card : ℝ)) *
              (Real.cos (θ i) * Real.sin (φ i) * (Real.cos (θ i) * Real.sin (φ i)) +
                Real.sin (θ i) * Real.sin (φ i) * (Real.sin (θ i) * Real.sin (φ i))) * dω (0, i) +
            (1 / (S_L.card : ℝ)) *
              (Real.cos (θ i) * Real.sin (φ i) * (Real.sin (θ i) * Real.cos (φ i)) -
                Real.sin (θ i) * Real.sin (φ i) * (Real.cos (θ i) * Real.cos (φ i))) * dω (1, i))
          = (1 / (S_L.card : ℝ)) * ((Real.sin (θ i) ^ 2 + Real.cos (θ i) ^ 2) *
              Real.sin (φ i) ^ 2 * dω (0, i) ^ 2) := by ring
        _ = (1 / (S_L.card : ℝ)) * (Real.sin (φ i) ^ 2 * dω (0, i) ^ 2) := by rw [hscθ, one_mul]
    · simp [sphericalLandmarkHessian_apply, hi]
  have hrow1 : ∀ i : V,
      dω (1, i) * (∑ j : V, sphericalLandmarkHessian S_L f₀ θ φ (1, i) (0, j) * dω (0, j) +
          ∑ j : V, sphericalLandmarkHessian S_L f₀ θ φ (1, i) (1, j) * dω (1, j)) =
        if i ∈ S_L then (1 / (S_L.card : ℝ)) * dω (1, i) ^ 2 else 0 := by
    intro i
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [sphericalLandmarkHessian_apply, hji.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h),
      Finset.sum_eq_single i (fun j _ hji ↦ by simp [sphericalLandmarkHessian_apply, hji.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
    by_cases hi : i ∈ S_L
    · simp only [sphericalLandmarkHessian_apply, Fin.isValue, true_and, hi, ↓reduceIte,
        one_ne_zero, hAlign i hi, sphCoordPoint_zero, sphCoordPoint_one, sphCoordPoint_two,
        sphX_apply, sphY_apply, sphZ_apply, sphU_apply, sphV_apply]
      have hscθ := Real.sin_sq_add_cos_sq (θ i)
      have hscφ := Real.sin_sq_add_cos_sq (φ i)
      calc dω (1, i) * ((1 / (S_L.card : ℝ)) *
              (Real.cos (θ i) * Real.sin (φ i) * (Real.sin (θ i) * Real.cos (φ i)) -
                Real.sin (θ i) * Real.sin (φ i) * (Real.cos (θ i) * Real.cos (φ i))) * dω (0, i) +
            (1 / (S_L.card : ℝ)) *
              (Real.cos (θ i) * Real.sin (φ i) * (Real.cos (θ i) * Real.sin (φ i)) +
                Real.sin (θ i) * Real.sin (φ i) * (Real.sin (θ i) * Real.sin (φ i)) +
                Real.cos (φ i) * Real.cos (φ i)) * dω (1, i))
          = (1 / (S_L.card : ℝ)) *
              (((Real.sin (θ i) ^ 2 + Real.cos (θ i) ^ 2) * Real.sin (φ i) ^ 2 +
                Real.cos (φ i) ^ 2) * dω (1, i) ^ 2) := by ring
        _ = (1 / (S_L.card : ℝ)) * dω (1, i) ^ 2 := by rw [hscθ, one_mul, hscφ, one_mul]
    · simp [sphericalLandmarkHessian_apply, hi]
  simp_rw [hrow0, hrow1]
  rw [← Finset.sum_subset (Finset.subset_univ S_L) fun i _ hi ↦ by simp [hi],
    ← Finset.sum_subset (Finset.subset_univ S_L) fun i _ hi ↦ by simp [hi],
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]; ring

end SphericalDerivatives

/-! ### Optimal $\mathrm{SO}(3)$ Landmark Alignment and Spherical Coordinate Lifting -/

section OptimalRotation

private lemma rotateMap_so3_one_id {V : Type*} (f : V → EuclideanSpace ℝ (Fin 3)) :
    rotateMap (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 f = f := by ext i c; simp

/-- Simultaneous $\mathrm{SO}(3)$ rotation of both landmark maps preserves `landmarkRegLoss`. -/
theorem landmarkRegLoss_rotateMap {V : Type*} (S_L : Finset V)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (f₀ f : V → EuclideanSpace ℝ (Fin 3)) :
    landmarkRegLoss S_L (rotateMap R.1 f₀) (rotateMap R.1 f) = landmarkRegLoss S_L f₀ f := by
  rw [landmarkRegLoss_def, landmarkRegLoss_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let U := orthogonalLinearIsometry R.1 R.2.1
  have hsub : rotateMap R.1 f i - rotateMap R.1 f₀ i = U (f i - f₀ i) := by simp [U, map_sub]
  rw [hsub, U.norm_map]

/-- Existence of an optimal rotation $R \in \mathrm{SO}(3)$ minimizing `landmarkRegLoss` over
$\mathrm{SO}(3)$ while preserving the unit-sphere constraint and discrete conformal energy, and
monotonically decreasing the combined registration objective for $\lambda \ge 0$. -/
theorem exists_optimal_so3_landmarkRegLoss {V : Type*} (S_L : Finset V)
    (f₀ f : V → EuclideanSpace ℝ (Fin 3)) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      (∀ Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        landmarkRegLoss S_L f₀ (rotateMap R.1 f) ≤ landmarkRegLoss S_L f₀ (rotateMap Q.1 f)) ∧
      landmarkRegLoss S_L f₀ (rotateMap R.1 f) ≤ landmarkRegLoss S_L f₀ f ∧
      (IsUnitSphereMap f → IsUnitSphereMap (rotateMap R.1 f)) ∧
      ∀ [Fintype V] [DecidableEq V] (T : DiscreteConformal.TriangulatedSurface V)
        (v : V → EuclideanSpace ℝ (Fin 3)),
        discreteConformalEnergy T v (rotateMap R.1 f) = discreteConformalEnergy T v f ∧
        ∀ {lam : ℝ}, 0 ≤ lam →
          discreteConformalEnergy T v (rotateMap R.1 f) +
              lam * landmarkRegLoss S_L f₀ (rotateMap R.1 f) ≤
            discreteConformalEnergy T v f + lam * landmarkRegLoss S_L f₀ f := by
  obtain ⟨R₀, hR₀, hmin⟩ := exists_min_so3_weighted_dist_sq S_L f₀ f
  let R : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨R₀, hR₀⟩
  have hopt : ∀ Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      landmarkRegLoss S_L f₀ (rotateMap R.1 f) ≤ landmarkRegLoss S_L f₀ (rotateMap Q.1 f) := by
    intro Q; rw [landmarkRegLoss_def, landmarkRegLoss_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hR_sum : (∑ i ∈ S_L, ‖rotateMap R.1 f i - f₀ i‖ ^ 2) =
        ∑ i ∈ S_L, ‖f₀ i - Matrix.toEuclideanLin R₀ (f i)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]; rfl
    have hQ_sum : (∑ i ∈ S_L, ‖rotateMap Q.1 f i - f₀ i‖ ^ 2) =
        ∑ i ∈ S_L, ‖f₀ i - Matrix.toEuclideanLin Q.1 (f i)‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]; rfl
    rw [hR_sum, hQ_sum]; exact isMinOn_iff.mp hmin Q.1 Q.2
  have hle_self : landmarkRegLoss S_L f₀ (rotateMap R.1 f) ≤ landmarkRegLoss S_L f₀ f :=
    (hopt 1).trans_eq (by rw [rotateMap_so3_one_id])
  refine ⟨R, hopt, hle_self, fun hf ↦ hf.specialOrthogonalGroup R, fun T v ↦ ?_⟩
  have hCE := discreteConformalEnergy_specialOrthogonalGroup T R v f
  exact ⟨hCE, fun hlam ↦ by
    rw [hCE]; exact add_le_add_right (mul_le_mul_of_nonneg_left hle_self hlam) _⟩

/-- Every rotated spherical coordinate map `rotateMap R.1 (sphCoordMap θ φ)` lifts to canonical
angles $(\boldsymbol{\theta}', \boldsymbol{\phi}') \in [0, 2\pi]^V \times [0, \pi]^V$. -/
theorem exists_sphCoordMap_rotateMap {V : Type*} (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (θ φ : V → ℝ) :
    ∃ θ' φ' : V → ℝ,
      (∀ i : V, θ' i ∈ Set.Icc 0 (2 * Real.pi) ∧ φ' i ∈ Set.Icc 0 Real.pi) ∧
      sphCoordMap θ' φ' = rotateMap R.1 (sphCoordMap θ φ) := by
  have hunit : IsUnitSphereMap (rotateMap R.1 (sphCoordMap θ φ)) :=
    (isUnitSphereMap_sphCoordMap θ φ).specialOrthogonalGroup R
  have hex : ∀ i : V, ∃ p : ℝ × ℝ,
      (p.1 ∈ Set.Icc 0 (2 * Real.pi) ∧ p.2 ∈ Set.Icc 0 Real.pi) ∧
      sphCoordPoint p.1 p.2 = rotateMap R.1 (sphCoordMap θ φ) i := fun i ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := exists_sphCoordPoint_of_norm_eq_one (hunit i)
    exact ⟨(a, b), ⟨ha, hb⟩, hab⟩
  choose p hp using hex
  exact ⟨fun i ↦ (p i).1, fun i ↦ (p i).2, fun i ↦ (hp i).1, funext fun i ↦ (hp i).2⟩

/-- Spherical coordinate realization of optimal $\mathrm{SO}(3)$ landmark alignment: canonical
angles $(\boldsymbol{\theta}', \boldsymbol{\phi}') \in [0, 2\pi]^V \times [0, \pi]^V$ realize an
$\mathrm{SO}(3)$-optimal rotation of `sphCoordMap θ φ` preserving `sphericalConformalEnergy`. -/
theorem exists_optimal_so3_sphericalLandmarkRegLoss {V : Type*} (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    ∃ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (θ' φ' : V → ℝ),
      (∀ i : V, θ' i ∈ Set.Icc 0 (2 * Real.pi) ∧ φ' i ∈ Set.Icc 0 Real.pi) ∧
      sphCoordMap θ' φ' = rotateMap R.1 (sphCoordMap θ φ) ∧
      (∀ Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        sphericalLandmarkRegLoss S_L f₀ θ' φ' ≤
          landmarkRegLoss S_L f₀ (rotateMap Q.1 (sphCoordMap θ φ))) ∧
      sphericalLandmarkRegLoss S_L f₀ θ' φ' ≤ sphericalLandmarkRegLoss S_L f₀ θ φ ∧
      ∀ [Fintype V] [DecidableEq V] (T : DiscreteConformal.TriangulatedSurface V)
        (v : V → EuclideanSpace ℝ (Fin 3)),
        sphericalConformalEnergy T v θ' φ' = sphericalConformalEnergy T v θ φ ∧
        ∀ {lam : ℝ}, 0 ≤ lam →
          sphericalConformalEnergy T v θ' φ' + lam * sphericalLandmarkRegLoss S_L f₀ θ' φ' ≤
            sphericalConformalEnergy T v θ φ + lam * sphericalLandmarkRegLoss S_L f₀ θ φ := by
  obtain ⟨R, hopt, hle, -, hCE⟩ := exists_optimal_so3_landmarkRegLoss S_L f₀ (sphCoordMap θ φ)
  obtain ⟨θ', φ', hmem, heq⟩ := exists_sphCoordMap_rotateMap R θ φ
  refine ⟨R, θ', φ', hmem, heq, fun Q ↦ ?_, ?_, fun T v ↦ ?_⟩
  · rw [sphericalLandmarkRegLoss_def, heq]; exact hopt Q
  · rw [sphericalLandmarkRegLoss_def, sphericalLandmarkRegLoss_def, heq]; exact hle
  · rw [sphericalConformalEnergy_def, sphericalConformalEnergy_def,
      sphericalLandmarkRegLoss_def, sphericalLandmarkRegLoss_def, heq]
    exact hCE T v

end OptimalRotation

/-! ### Bijective Surface Registration Map Composition -/

section RegistrationComposition

/-- Composite surface registration map
$\tilde{f}_{\mathrm{reg}, t} = f_0^{-1} \circ f_{\mathrm{reg}}$ from a moving surface `M_t` to a
fixed reference surface `M₀` parameterized onto `S` by a bijection `f₀`. -/
noncomputable def composeSurfaceRegistration {M₀ M_t S : Type*} (f₀ : M₀ → S)
    (hf₀ : Function.Bijective f₀) (fReg : M_t → S) : M_t → M₀ :=
  (Equiv.ofBijective f₀ hf₀).symm ∘ fReg

/-- Definitional unfolding of `composeSurfaceRegistration`. -/
theorem composeSurfaceRegistration_def {M₀ M_t S : Type*} (f₀ : M₀ → S)
    (hf₀ : Function.Bijective f₀) (fReg : M_t → S) :
    composeSurfaceRegistration f₀ hf₀ fReg = (Equiv.ofBijective f₀ hf₀).symm ∘ fReg := by rfl

/-- Pointwise evaluation of `composeSurfaceRegistration`. -/
@[simp, grind =] theorem composeSurfaceRegistration_apply {M₀ M_t S : Type*} (f₀ : M₀ → S)
    (hf₀ : Function.Bijective f₀) (fReg : M_t → S) (x : M_t) :
    composeSurfaceRegistration f₀ hf₀ fReg x = (Equiv.ofBijective f₀ hf₀).symm (fReg x) := by rfl

/-- Applying the reference parameterization `f₀` after `composeSurfaceRegistration` recovers
`fReg`. -/
theorem apply_composeSurfaceRegistration {M₀ M_t S : Type*} (f₀ : M₀ → S)
    (hf₀ : Function.Bijective f₀) (fReg : M_t → S) (x : M_t) :
    f₀ (composeSurfaceRegistration f₀ hf₀ fReg x) = fReg x :=
  (Equiv.ofBijective f₀ hf₀).apply_symm_apply (fReg x)

/-- Functional identity `f₀ ∘ composeSurfaceRegistration f₀ hf₀ fReg = fReg`. -/
theorem comp_composeSurfaceRegistration {M₀ M_t S : Type*} (f₀ : M₀ → S)
    (hf₀ : Function.Bijective f₀) (fReg : M_t → S) :
    f₀ ∘ composeSurfaceRegistration f₀ hf₀ fReg = fReg :=
  funext (apply_composeSurfaceRegistration f₀ hf₀ fReg)

/-- `composeSurfaceRegistration` maps `x` to `y` iff `fReg x = f₀ y` in `S`. -/
theorem composeSurfaceRegistration_eq_iff {M₀ M_t S : Type*} (f₀ : M₀ → S)
    (hf₀ : Function.Bijective f₀) (fReg : M_t → S) (x : M_t) (y : M₀) :
    composeSurfaceRegistration f₀ hf₀ fReg x = y ↔ fReg x = f₀ y := by
  refine ⟨fun h ↦ by subst h; exact (apply_composeSurfaceRegistration f₀ hf₀ fReg x).symm,
    fun h ↦ ?_⟩
  rw [composeSurfaceRegistration_apply, h]
  exact (Equiv.ofBijective f₀ hf₀).symm_apply_apply y

/-- Registering the fixed surface `M₀` against its own parameterization `f₀` yields `id`. -/
@[simp] theorem composeSurfaceRegistration_self {M₀ S : Type*} (f₀ : M₀ → S)
    (hf₀ : Function.Bijective f₀) : composeSurfaceRegistration f₀ hf₀ f₀ = id :=
  funext fun x ↦ (composeSurfaceRegistration_eq_iff f₀ hf₀ f₀ x x).mpr rfl

/-- When `fReg : M_t → S` is bijective, `composeSurfaceRegistration f₀ hf₀ fReg` is bijective. -/
theorem bijective_composeSurfaceRegistration {M₀ M_t S : Type*} {f₀ : M₀ → S}
    (hf₀ : Function.Bijective f₀) {fReg : M_t → S} (hfReg : Function.Bijective fReg) :
    Function.Bijective (composeSurfaceRegistration f₀ hf₀ fReg) := by
  rw [composeSurfaceRegistration_def]; exact (Equiv.ofBijective f₀ hf₀).symm.bijective.comp hfReg

/-- Exact landmark alignment transfer: if `fReg (x k) = f₀ (y k)` on `S_L`, then
`composeSurfaceRegistration` maps each `x k` to `y k`. -/
theorem composeSurfaceRegistration_landmarks_of_eq {L M₀ M_t S : Type*} (f₀ : M₀ → S)
    (hf₀ : Function.Bijective f₀) (fReg : M_t → S) {S_L : Finset L} {x : L → M_t} {y : L → M₀}
    (hAlign : ∀ k ∈ S_L, fReg (x k) = f₀ (y k)) :
    ∀ k ∈ S_L, composeSurfaceRegistration f₀ hf₀ fReg (x k) = y k := fun k hk ↦
  (composeSurfaceRegistration_eq_iff f₀ hf₀ fReg (x k) (y k)).mpr (hAlign k hk)

/-- Zero `landmarkRegLoss` on a nonempty paired landmark set implies exact landmark correspondence
under `composeSurfaceRegistration`. -/
theorem composeSurfaceRegistration_eq_of_landmarkRegLoss_eq_zero {L M₀ M_t : Type*}
    (f₀ : M₀ → EuclideanSpace ℝ (Fin 3)) (hf₀ : Function.Bijective f₀)
    (fReg : M_t → EuclideanSpace ℝ (Fin 3)) {S_L : Finset L} (hSL : S_L.Nonempty)
    {x : L → M_t} {y : L → M₀} (hZero : landmarkRegLoss S_L (f₀ ∘ y) (fReg ∘ x) = 0) :
    ∀ k ∈ S_L, composeSurfaceRegistration f₀ hf₀ fReg (x k) = y k :=
  composeSurfaceRegistration_landmarks_of_eq f₀ hf₀ fReg
    ((landmarkRegLoss_eq_zero_iff hSL).mp hZero)

end RegistrationComposition

end Papers.arxiv_2311_18474
