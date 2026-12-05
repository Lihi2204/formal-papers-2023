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

public import Papers.arxiv_2311_18474.CartesianHessian
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical Coordinate Calculus, Kronecker Sparsity, and Azimuthal Invariance

This module establishes the Fréchet calculus of the discrete conformal energy in spherical
coordinates $(\boldsymbol{\theta}, \boldsymbol{\phi})$, proves symmetry and Kronecker-product
sparsity of the spherical Hessian $H = H_1 - H_2 - K$, formalizes the block-rearrangement
permutation between $L \otimes \mathbf{1}_{2 \times 2}$ and $\mathbf{1}_{2 \times 2} \otimes L$,
and proves global azimuthal ($z$-axis rotation) invariance of the energy, gradient, and Hessian
under standard Lean axioms.

## Main declarations

* `sphThetaOf`, `sphPhiOf`, `sphAnglesPack`: coordinate-slice projections and $2|V|$-dimensional
  packing on `Fin 2 × V → ℝ`.
* `sphericalConformalEnergy_eq_pqr`, `sphericalGrad_eq_jacobian_transpose_mulVec`,
  `sphericalGrad_eq_gradSph_pqr`: algebraic representations of $E_C(\boldsymbol{\theta},
  \boldsymbol{\phi})$ and $\mathbf{g} = \nabla E_C$ via $\mathbf{p}, \mathbf{q}, \mathbf{r}$ and
  the stacked Jacobian $J(\boldsymbol{\theta}, \boldsymbol{\phi})$.
* `matrixMulVecCLM`, `sphericalJacobianCLM`, `hasFDerivAt_sphCoordMap_angles`,
  `hasFDerivAt_sphX`, `hasFDerivAt_sphY`, `hasFDerivAt_sphZ`, `hasFDerivAt_sphU`,
  `hasFDerivAt_sphV`, `hasFDerivAt_sphW`: Fréchet derivatives of `sphCoordMap` and the six
  coordinate/tangent vectors $\mathbf{x}, \mathbf{y}, \mathbf{z}, \mathbf{u}, \mathbf{v},
  \mathbf{w}$.
* `sphericalGradCLM`, `hasFDerivAt_sphericalConformalEnergy`, `sphericalHessianCLM`,
  `hasFDerivAt_sphericalGrad`: exact first and second Fréchet derivatives of
  `sphericalConformalEnergy` in spherical coordinates.
* `sphericalHessianH1_isSymm`, `sphericalHessianH2_isSymm`, `sphericalHessianK_isSymm`,
  `sphericalHessian_isSymm`: symmetry of $H_1$, $H_2$, $K$, and $H = H_1 - H_2 - K$.
* `allOnes2`, `kronecker_allOnes2_cotLaplacian_eq_zero_of_not_adj`,
  `sphericalHessian_eq_zero_of_not_adj`, `octahedronSurface_non_adj_sphericalHessian_zero`,
  `rotTetTheta`, `rotTetPhi`, `exists_adj_kronecker_ne_zero_sphericalHessian_eq_zero`,
  `reindex_prodComm_kronecker_cotLaplacian`, `vertexMajorSphericalHessian`,
  `vertexMajorSphericalHessian_eq_zero_of_not_adj`: Kronecker-product sparsity pattern
  $\mathbf{1}_{2 \times 2} \otimes L$, non-vacuity and reverse-implication witnesses, and
  vertex-major block permutation.
* `sphericalConformalEnergy_add_const_theta`, `sum_sphericalGradTheta_eq_zero`,
  `sphericalGrad_add_const_theta`, `sphericalHessian_add_const_theta`: global azimuthal shift
  invariance and vanishing sum of azimuthal gradient entries.

## Source correspondence

Corresponds to `arXiv:2311.18474v1`, Section 3 (`\label{sec:Hessian}`, lines 275–446) and
Section 4 (`\label{sec:algorithm}`, lines 877–879, 914–916):
* `\label{eq:nablaxyzuvw}`, lines 275–283: `sphericalJacobianCLM`,
  `hasFDerivAt_sphCoordMap_angles`, `hasFDerivAt_sphX`..`hasFDerivAt_sphW`.
* `\label{eq:pqr}`, `\label{eq:gradientE}`, lines 288–303: `sphericalConformalEnergy_eq_pqr`,
  `sphericalGrad_eq_jacobian_transpose_mulVec`, `sphericalGrad_eq_gradSph_pqr`,
  `hasFDerivAt_sphericalConformalEnergy`.
* `\label{eq:HessianE0}`, `\label{eq:chain}`, `\label{eq:HessianE}`, `\label{eq:HessianE=2}`,
  lines 305–374: `hasFDerivAt_sphericalGrad`, `sphericalHessian_isSymm`.
* Theorem 1 (`\label{thm:sparsity}`), lines 435–446: `allOnes2`,
  `kronecker_allOnes2_cotLaplacian_eq_zero_of_not_adj`, `sphericalHessian_eq_zero_of_not_adj`,
  `octahedronSurface_non_adj_sphericalHessian_zero`,
  `exists_adj_kronecker_ne_zero_sphericalHessian_eq_zero`.
* Remark 2 (`\label{remark:rotation}`), lines 877–879 & 912:
  `sphericalConformalEnergy_add_const_theta`, `sum_sphericalGradTheta_eq_zero`,
  `sphericalGrad_add_const_theta`, `sphericalHessian_add_const_theta`.
* Remark 3, lines 914–916: `reindex_prodComm_kronecker_cotLaplacian`,
  `vertexMajorSphericalHessian`, `vertexMajorSphericalHessian_eq_zero_of_not_adj`.

## Formalization notes

* Theorem 1 (`\label{thm:sparsity}`, lines 435–446): non-adjacent off-diagonal entries of $H$
  vanish identically (`sphericalHessian_eq_zero_of_not_adj`), whereas an entry corresponding to
  an adjacent vertex pair with nonzero entry in $\mathbf{1}_{2 \times 2} \otimes L$ can vanish
  numerically (`exists_adj_kronecker_ne_zero_sphericalHessian_eq_zero`).
-/

public section

namespace Papers.arxiv_2311_18474

open DiscreteConformal
open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### Angle-Vector Packing on `Fin 2 × V → ℝ` -/

section AnglePacking

/-- Azimuthal coordinate slice $\boldsymbol{\theta}(\boldsymbol{\omega})_i = \omega_{(0, i)}$ of a
stacked spherical angle vector `ω : Fin 2 × V → ℝ`. -/
@[expose] def sphThetaOf {V : Type*} (ω : Fin 2 × V → ℝ) : V → ℝ := fun i ↦ ω (0, i)
lemma sphThetaOf_def {V : Type*} (ω : Fin 2 × V → ℝ) : sphThetaOf ω = fun i ↦ ω (0, i) := rfl
@[simp, grind =] lemma sphThetaOf_apply {V : Type*} (ω : Fin 2 × V → ℝ) (i : V) :
    sphThetaOf ω i = ω (0, i) := rfl

/-- Polar/colatitude coordinate slice $\boldsymbol{\phi}(\boldsymbol{\omega})_i = \omega_{(1, i)}$
of a stacked spherical angle vector `ω : Fin 2 × V → ℝ`. -/
@[expose] def sphPhiOf {V : Type*} (ω : Fin 2 × V → ℝ) : V → ℝ := fun i ↦ ω (1, i)
lemma sphPhiOf_def {V : Type*} (ω : Fin 2 × V → ℝ) : sphPhiOf ω = fun i ↦ ω (1, i) := rfl
@[simp, grind =] lemma sphPhiOf_apply {V : Type*} (ω : Fin 2 × V → ℝ) (i : V) :
    sphPhiOf ω i = ω (1, i) := rfl

/-- Stacked $2|V|$-dimensional spherical angle vector
$[\boldsymbol{\theta}^\top, \boldsymbol{\phi}^\top]^\top$ indexed by `Fin 2 × V`. -/
@[expose] def sphAnglesPack {V : Type*} (θ φ : V → ℝ) : Fin 2 × V → ℝ :=
  fun p ↦ if p.1 = 0 then θ p.2 else φ p.2
lemma sphAnglesPack_def {V : Type*} (θ φ : V → ℝ) :
    sphAnglesPack θ φ = fun p ↦ if p.1 = 0 then θ p.2 else φ p.2 := rfl
@[simp, grind =] lemma sphAnglesPack_apply {V : Type*} (θ φ : V → ℝ) (p : Fin 2 × V) :
    sphAnglesPack θ φ p = if p.1 = 0 then θ p.2 else φ p.2 := rfl

@[simp] lemma sphThetaOf_sphAnglesPack {V : Type*} (θ φ : V → ℝ) :
    sphThetaOf (sphAnglesPack θ φ) = θ := by ext i; simp

@[simp] lemma sphPhiOf_sphAnglesPack {V : Type*} (θ φ : V → ℝ) :
    sphPhiOf (sphAnglesPack θ φ) = φ := by ext i; simp

@[simp] lemma sphAnglesPack_sphThetaOf_sphPhiOf {V : Type*} (ω : Fin 2 × V → ℝ) :
    sphAnglesPack (sphThetaOf ω) (sphPhiOf ω) = ω := by ext ⟨a, i⟩; fin_cases a <;> simp

end AnglePacking

/-! ### Algebraic Energy and Gradient Representations -/

section AlgebraicRepresentations
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Algebraic dot-product representation
$E_C(\boldsymbol{\theta}, \boldsymbol{\phi}) = \frac{1}{2}(\mathbf{x}^\top \mathbf{p} +
\mathbf{y}^\top \mathbf{q} + \mathbf{z}^\top \mathbf{r})$ at any non-degenerate spherical map. -/
theorem sphericalConformalEnergy_eq_pqr (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) :
    sphericalConformalEnergy T v θ φ =
      (1 / 2 : ℝ) * (sphX θ φ ⬝ᵥ sphP T v θ φ + sphY θ φ ⬝ᵥ sphQ T v θ φ +
        sphZ φ ⬝ᵥ sphR T v θ φ) := by
  rw [sphericalConformalEnergy_def, discreteConformalEnergy_eq_diffLaplacian T v hf]; congr 1
  simp only [dotProduct, sphP_apply, sphQ_apply, sphR_apply, Matrix.mulVec, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [sphCoordMap_apply, sphCoordPoint_zero, sphCoordPoint_one, sphCoordPoint_two,
    sphX_apply, sphY_apply, sphZ_apply, RCLike.inner_apply, conj_trivial]; ring

private lemma cartesianGradVec_sphCoord_zero (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) :
    cartesianGradVec T v (sphCoordMap θ φ) (0, i) = sphP T v θ φ i := by
  simp [cartesianGradVec_apply, sphP_apply, ← sphX_apply]

private lemma cartesianGradVec_sphCoord_one (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) :
    cartesianGradVec T v (sphCoordMap θ φ) (1, i) = sphQ T v θ φ i := by
  simp [cartesianGradVec_apply, sphQ_apply, ← sphY_apply]

private lemma cartesianGradVec_sphCoord_two (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) :
    cartesianGradVec T v (sphCoordMap θ φ) (2, i) = sphR T v θ φ i := by
  simp [cartesianGradVec_apply, sphR_apply, ← sphZ_apply]

/-- Chain-rule factorization $\mathbf{g} = J(\boldsymbol{\theta}, \boldsymbol{\phi})^\top
\nabla_{\mathrm{vec}(\mathbf{f})} E_C(f)$ of the spherical gradient vector. -/
theorem sphericalGrad_eq_jacobian_transpose_mulVec (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphericalGrad T v θ φ =
      (sphericalJacobian θ φ)ᵀ *ᵥ cartesianGradVec T v (sphCoordMap θ φ) := by
  ext ⟨a, i⟩; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type]
  have hcol (c : Fin 3) :
      (∑ j : V, sphericalJacobian θ φ (c, j) (a, i) *
          cartesianGradVec T v (sphCoordMap θ φ) (c, j)) =
        sphericalJacobian θ φ (c, i) (a, i) * cartesianGradVec T v (sphCoordMap θ φ) (c, i) :=
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ by
      simp [sphericalJacobian_apply, hji]
  simp_rw [hcol]
  rw [Fin.sum_univ_three, cartesianGradVec_sphCoord_zero, cartesianGradVec_sphCoord_one,
    cartesianGradVec_sphCoord_two]
  fin_cases a <;>
    simp [sphericalGrad_apply, sphericalGradTheta_apply, sphericalGradPhi_apply,
      sphericalJacobian_apply, sphX_apply, sphY_apply, sphU_apply, sphV_apply, sphW_apply,
      sub_eq_add_neg]

/-- Coordinate-Jacobian sum $\mathbf{g} = \nabla\mathbf{x}^\top \mathbf{p} +
\nabla\mathbf{y}^\top \mathbf{q} + \nabla\mathbf{z}^\top \mathbf{r}$ of the spherical gradient. -/
theorem sphericalGrad_eq_gradSph_pqr (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphericalGrad T v θ φ =
      (gradSphX θ φ)ᵀ *ᵥ sphP T v θ φ + (gradSphY θ φ)ᵀ *ᵥ sphQ T v θ φ +
        (gradSphZ φ)ᵀ *ᵥ sphR T v θ φ := by
  rw [sphericalGrad_eq_jacobian_transpose_mulVec]; ext p
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type,
    Fin.sum_univ_three, Pi.add_apply, sphericalJacobian_zero_row, sphericalJacobian_one_row,
    sphericalJacobian_two_row, cartesianGradVec_sphCoord_zero, cartesianGradVec_sphCoord_one,
    cartesianGradVec_sphCoord_two]

end AlgebraicRepresentations

/-! ### Coordinate Jacobian Fréchet Derivatives -/

section CoordinateJacobians

/-- Continuous linear map realizing matrix-vector multiplication `x ↦ M *ᵥ x`. -/
noncomputable def matrixMulVecCLM {m n : Type*} [Fintype n] (M : Matrix m n ℝ) :
    (n → ℝ) →L[ℝ] (m → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : n, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j

@[simp] lemma matrixMulVecCLM_apply {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (x : n → ℝ) :
    matrixMulVecCLM M x = M *ᵥ x := by
  ext i; simp [matrixMulVecCLM, sum_apply, smul_apply, Matrix.mulVec, dotProduct]

private def evalAngleCLM {V : Type*} (p : Fin 2 × V) : (Fin 2 × V → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × V ↦ ℝ) p
@[simp] private lemma evalAngleCLM_apply {V : Type*} (p : Fin 2 × V) (dω : Fin 2 × V → ℝ) :
    evalAngleCLM p dω = dω p := rfl

private def evalVertCLM {V : Type*} (i : V) : (V → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i
@[simp] private lemma evalVertCLM_apply {V : Type*} (i : V) (x : V → ℝ) :
    evalVertCLM i x = x i := rfl

private lemma hasFDerivAt_cos_theta {V : Type*} [Finite V] (θ φ : V → ℝ) (i : V) :
    HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ Real.cos (ω (0, i)))
      ((-Real.sin (θ i)) • evalAngleCLM (0, i)) (sphAnglesPack θ φ) := by
  cases nonempty_fintype V
  have hc : HasDerivAt Real.cos (-Real.sin (evalAngleCLM (0, i) (sphAnglesPack θ φ)))
      (evalAngleCLM (0, i) (sphAnglesPack θ φ)) := by simpa using Real.hasDerivAt_cos (θ i)
  exact hc.comp_hasFDerivAt (sphAnglesPack θ φ) (evalAngleCLM (0, i)).hasFDerivAt

private lemma hasFDerivAt_sin_theta {V : Type*} [Finite V] (θ φ : V → ℝ) (i : V) :
    HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ Real.sin (ω (0, i)))
      (Real.cos (θ i) • evalAngleCLM (0, i)) (sphAnglesPack θ φ) := by
  cases nonempty_fintype V
  have hs : HasDerivAt Real.sin (Real.cos (evalAngleCLM (0, i) (sphAnglesPack θ φ)))
      (evalAngleCLM (0, i) (sphAnglesPack θ φ)) := by simpa using Real.hasDerivAt_sin (θ i)
  exact hs.comp_hasFDerivAt (sphAnglesPack θ φ) (evalAngleCLM (0, i)).hasFDerivAt

private lemma hasFDerivAt_cos_phi {V : Type*} [Finite V] (θ φ : V → ℝ) (i : V) :
    HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ Real.cos (ω (1, i)))
      ((-Real.sin (φ i)) • evalAngleCLM (1, i)) (sphAnglesPack θ φ) := by
  cases nonempty_fintype V
  have hc : HasDerivAt Real.cos (-Real.sin (evalAngleCLM (1, i) (sphAnglesPack θ φ)))
      (evalAngleCLM (1, i) (sphAnglesPack θ φ)) := by simpa using Real.hasDerivAt_cos (φ i)
  exact hc.comp_hasFDerivAt (sphAnglesPack θ φ) (evalAngleCLM (1, i)).hasFDerivAt

private lemma hasFDerivAt_sin_phi {V : Type*} [Finite V] (θ φ : V → ℝ) (i : V) :
    HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ Real.sin (ω (1, i)))
      (Real.cos (φ i) • evalAngleCLM (1, i)) (sphAnglesPack θ φ) := by
  cases nonempty_fintype V
  have hs : HasDerivAt Real.sin (Real.cos (evalAngleCLM (1, i) (sphAnglesPack θ φ)))
      (evalAngleCLM (1, i) (sphAnglesPack θ φ)) := by simpa using Real.hasDerivAt_sin (φ i)
  exact hs.comp_hasFDerivAt (sphAnglesPack θ φ) (evalAngleCLM (1, i)).hasFDerivAt

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_prod_diag_apply (f0 f1 : ℝ) (i : V) (dω : Fin 2 × V → ℝ) :
    (∑ p : Fin 2 × V, (if i = p.2 then (if p.1 = 0 then f0 else f1) else 0) * dω p) =
      f0 * dω (0, i) + f1 * dω (1, i) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]; simp

/-- Continuous linear map realizing the Fréchet derivative of
`ω ↦ sphCoordMap (sphThetaOf ω) (sphPhiOf ω)` via `sphericalJacobian θ φ`. -/
noncomputable def sphericalJacobianCLM (θ φ : V → ℝ) :
    (Fin 2 × V → ℝ) →L[ℝ] (V → EuclideanSpace ℝ (Fin 3)) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ c : Fin 3, (∑ p : Fin 2 × V,
      sphericalJacobian θ φ (c, i) p • evalAngleCLM p).smulRight (EuclideanSpace.single c (1 : ℝ))

@[simp] lemma sphericalJacobianCLM_apply_coord (θ φ : V → ℝ) (dω : Fin 2 × V → ℝ) (i : V)
    (c : Fin 3) : sphericalJacobianCLM θ φ dω i c = (sphericalJacobian θ φ *ᵥ dω) (c, i) := by
  rw [sphericalJacobianCLM, ContinuousLinearMap.pi_apply]
  fin_cases c <;>
    simp only [Fin.sum_univ_three, add_apply, ContinuousLinearMap.smulRight_apply, sum_apply,
      smul_apply, evalAngleCLM_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
      Matrix.mulVec, dotProduct] <;> simp

/-- Fréchet derivative of `ω ↦ sphCoordMap (sphThetaOf ω) (sphPhiOf ω)` at `sphAnglesPack θ φ`. -/
theorem hasFDerivAt_sphCoordMap_angles (θ φ : V → ℝ) :
    HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ sphCoordMap (sphThetaOf ω) (sphPhiOf ω))
      (sphericalJacobianCLM θ φ) (sphAnglesPack θ φ) := by
  refine hasFDerivAt_pi.mpr fun i ↦ (hasFDerivAt_sphCoordPoint_comp
    (evalAngleCLM (0, i)).hasFDerivAt (evalAngleCLM (1, i)).hasFDerivAt).congr_fderiv ?_
  ext dω c; change _ = sphericalJacobianCLM θ φ dω i c
  rw [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    sphericalJacobianCLM_apply_coord, Matrix.mulVec, dotProduct]
  simp only [evalAngleCLM_apply, sphAnglesPack_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sphericalJacobian_apply]
  rw [sum_prod_diag_apply]; ring

/-- Fréchet derivative of $\mathbf{x}(\boldsymbol{\theta}, \boldsymbol{\phi}) =
\cos\boldsymbol{\theta} \odot \sin\boldsymbol{\phi}$ equals `gradSphX θ φ`. -/
theorem hasFDerivAt_sphX (θ φ : V → ℝ) :
    HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ sphX (sphThetaOf ω) (sphPhiOf ω))
      (matrixMulVecCLM (gradSphX θ φ)) (sphAnglesPack θ φ) := by
  refine hasFDerivAt_pi.mpr fun i ↦
    ((hasFDerivAt_cos_theta θ φ i).mul (hasFDerivAt_sin_phi θ φ i)).congr_fderiv ?_
  ext dω; change _ = (matrixMulVecCLM (gradSphX θ φ) dω) i
  simp only [add_apply, smul_apply, evalAngleCLM_apply, matrixMulVecCLM_apply, Matrix.mulVec,
    dotProduct, sphAnglesPack_apply, Fin.isValue, ↓reduceIte, one_ne_zero, smul_eq_mul,
    gradSphX_apply, sum_prod_diag_apply, sphY_apply, sphU_apply]; ring

/-- Fréchet derivative of $\mathbf{y}(\boldsymbol{\theta}, \boldsymbol{\phi}) =
\sin\boldsymbol{\theta} \odot \sin\boldsymbol{\phi}$ equals `gradSphY θ φ`. -/
theorem hasFDerivAt_sphY (θ φ : V → ℝ) :
    HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ sphY (sphThetaOf ω) (sphPhiOf ω))
      (matrixMulVecCLM (gradSphY θ φ)) (sphAnglesPack θ φ) := by
  refine hasFDerivAt_pi.mpr fun i ↦
    ((hasFDerivAt_sin_theta θ φ i).mul (hasFDerivAt_sin_phi θ φ i)).congr_fderiv ?_
  ext dω; change _ = (matrixMulVecCLM (gradSphY θ φ) dω) i
  simp only [add_apply, smul_apply, evalAngleCLM_apply, matrixMulVecCLM_apply, Matrix.mulVec,
    dotProduct, sphAnglesPack_apply, Fin.isValue, ↓reduceIte, one_ne_zero, smul_eq_mul,
    gradSphY_apply, sum_prod_diag_apply, sphX_apply, sphV_apply]; ring

/-- Fréchet derivative of $\mathbf{z}(\boldsymbol{\phi}) = \cos\boldsymbol{\phi}$ equals
`gradSphZ φ`. -/
theorem hasFDerivAt_sphZ (θ φ : V → ℝ) :
    HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ sphZ (sphPhiOf ω))
      (matrixMulVecCLM (gradSphZ φ)) (sphAnglesPack θ φ) := by
  refine hasFDerivAt_pi.mpr fun i ↦ (hasFDerivAt_cos_phi θ φ i).congr_fderiv ?_
  ext dω; change _ = (matrixMulVecCLM (gradSphZ φ) dω) i
  simp only [smul_apply, evalAngleCLM_apply, matrixMulVecCLM_apply, Matrix.mulVec, dotProduct,
    smul_eq_mul, gradSphZ_apply, sum_prod_diag_apply, sphW_apply]; ring

/-- Fréchet derivative of $\mathbf{u}(\boldsymbol{\theta}, \boldsymbol{\phi}) =
\cos\boldsymbol{\theta} \odot \cos\boldsymbol{\phi}$ equals `gradSphU θ φ`. -/
theorem hasFDerivAt_sphU (θ φ : V → ℝ) :
    HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ sphU (sphThetaOf ω) (sphPhiOf ω))
      (matrixMulVecCLM (gradSphU θ φ)) (sphAnglesPack θ φ) := by
  refine hasFDerivAt_pi.mpr fun i ↦
    ((hasFDerivAt_cos_theta θ φ i).mul (hasFDerivAt_cos_phi θ φ i)).congr_fderiv ?_
  ext dω; change _ = (matrixMulVecCLM (gradSphU θ φ) dω) i
  simp only [add_apply, smul_apply, evalAngleCLM_apply, matrixMulVecCLM_apply, Matrix.mulVec,
    dotProduct, sphAnglesPack_apply, Fin.isValue, ↓reduceIte, one_ne_zero, smul_eq_mul,
    gradSphU_apply, sum_prod_diag_apply, sphV_apply, sphX_apply]; ring

/-- Fréchet derivative of $\mathbf{v}(\boldsymbol{\theta}, \boldsymbol{\phi}) =
\sin\boldsymbol{\theta} \odot \cos\boldsymbol{\phi}$ equals `gradSphV θ φ`. -/
theorem hasFDerivAt_sphV (θ φ : V → ℝ) :
    HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ sphV (sphThetaOf ω) (sphPhiOf ω))
      (matrixMulVecCLM (gradSphV θ φ)) (sphAnglesPack θ φ) := by
  refine hasFDerivAt_pi.mpr fun i ↦
    ((hasFDerivAt_sin_theta θ φ i).mul (hasFDerivAt_cos_phi θ φ i)).congr_fderiv ?_
  ext dω; change _ = (matrixMulVecCLM (gradSphV θ φ) dω) i
  simp only [add_apply, smul_apply, evalAngleCLM_apply, matrixMulVecCLM_apply, Matrix.mulVec,
    dotProduct, sphAnglesPack_apply, Fin.isValue, ↓reduceIte, one_ne_zero, smul_eq_mul,
    gradSphV_apply, sum_prod_diag_apply, sphU_apply, sphY_apply]; ring

/-- Fréchet derivative of $\mathbf{w}(\boldsymbol{\phi}) = \sin\boldsymbol{\phi}$ equals
`gradSphW φ`. -/
theorem hasFDerivAt_sphW (θ φ : V → ℝ) :
    HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ sphW (sphPhiOf ω))
      (matrixMulVecCLM (gradSphW φ)) (sphAnglesPack θ φ) := by
  refine hasFDerivAt_pi.mpr fun i ↦ (hasFDerivAt_sin_phi θ φ i).congr_fderiv ?_
  ext dω; change _ = (matrixMulVecCLM (gradSphW φ) dω) i
  simp only [smul_apply, evalAngleCLM_apply, matrixMulVecCLM_apply, Matrix.mulVec, dotProduct,
    smul_eq_mul, gradSphW_apply, sum_prod_diag_apply, sphZ_apply]; ring

end CoordinateJacobians

/-! ### Exact Spherical First and Second Fréchet Derivatives -/

section SphericalDerivatives

private def evalCartGradCLM {V : Type*} (p : Fin 3 × V) : (Fin 3 × V → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 × V ↦ ℝ) p

@[simp]
private lemma evalCartGradCLM_apply {V : Type*} (p : Fin 3 × V) (g : Fin 3 × V → ℝ) :
    evalCartGradCLM p g = g p := rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Continuous linear functional realizing `dω ↦ sphericalGrad T v θ φ ⬝ᵥ dω`. -/
noncomputable def sphericalGradCLM (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) : (Fin 2 × V → ℝ) →L[ℝ] ℝ :=
  ∑ p : Fin 2 × V, sphericalGrad T v θ φ p • evalAngleCLM p

@[simp]
lemma sphericalGradCLM_apply (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (θ φ : V → ℝ) (dω : Fin 2 × V → ℝ) :
    sphericalGradCLM T v θ φ dω = sphericalGrad T v θ φ ⬝ᵥ dω := by
  simp only [sphericalGradCLM, sum_apply, smul_apply, evalAngleCLM_apply, smul_eq_mul,
    dotProduct]

/-- Exact Fréchet derivative of `sphericalConformalEnergy` at any non-degenerate spherical map. -/
theorem hasFDerivAt_sphericalConformalEnergy (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) :
    HasFDerivAt
      (fun ω : Fin 2 × V → ℝ ↦ sphericalConformalEnergy T v (sphThetaOf ω) (sphPhiOf ω))
      (sphericalGradCLM T v θ φ) (sphAnglesPack θ φ) := by
  have hf' : IsNonDegenerateEmbedding T
      (sphCoordMap (sphThetaOf (sphAnglesPack θ φ)) (sphPhiOf (sphAnglesPack θ φ))) := by
    simpa using hf
  have hcomp := (hasFDerivAt_discreteConformalEnergy T v hf').comp
    (sphAnglesPack θ φ) (hasFDerivAt_sphCoordMap_angles θ φ)
  refine hcomp.congr_fderiv ?_
  ext dω
  simp only [ContinuousLinearMap.comp_apply, sphThetaOf_sphAnglesPack, sphPhiOf_sphAnglesPack,
    sphericalGradCLM_apply, ← sum_cartesianGradVec_mul_eq_vertexGradCLM,
    sphericalJacobianCLM_apply_coord, sphericalGrad_eq_jacobian_transpose_mulVec]
  change (∑ q : Fin 3 × V,
      cartesianGradVec T v (sphCoordMap θ φ) q * (sphericalJacobian θ φ *ᵥ dω) q) =
    ((sphericalJacobian θ φ)ᵀ *ᵥ cartesianGradVec T v (sphCoordMap θ φ)) ⬝ᵥ dω
  rw [← dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Continuous linear map realizing `dω ↦ sphericalHessian T v θ φ *ᵥ dω`. -/
noncomputable def sphericalHessianCLM (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    (Fin 2 × V → ℝ) →L[ℝ] (Fin 2 × V → ℝ) :=
  matrixMulVecCLM (sphericalHessian T v θ φ)

@[simp]
lemma sphericalHessianCLM_apply (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (θ φ : V → ℝ) (dω : Fin 2 × V → ℝ) :
    sphericalHessianCLM T v θ φ dω = sphericalHessian T v θ φ *ᵥ dω := by
  simp [sphericalHessianCLM]

private lemma jtj_mulVec_apply (M : Matrix (Fin 3 × V) (Fin 3 × V) ℝ) (θ φ : V → ℝ)
    (dω : Fin 2 × V → ℝ) (a : Fin 2) (i : V) :
    (((sphericalJacobian θ φ)ᵀ * M * sphericalJacobian θ φ) *ᵥ dω) (a, i) =
      ∑ c : Fin 3, sphericalJacobian θ φ (c, i) (a, i) *
        (M *ᵥ (sphericalJacobian θ φ *ᵥ dω)) (c, i) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ ?_
  simp [sphericalJacobian_apply, hji]

/-- Exact Fréchet derivative of `sphericalGrad` at any non-degenerate spherical map, establishing
$H = H_1 - H_2 - K$ as the second Fréchet derivative of `sphericalConformalEnergy`. -/
theorem hasFDerivAt_sphericalGrad (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) :
    HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ sphericalGrad T v (sphThetaOf ω) (sphPhiOf ω))
      (sphericalHessianCLM T v θ φ) (sphAnglesPack θ φ) := by
  have hf' : IsNonDegenerateEmbedding T
      (sphCoordMap (sphThetaOf (sphAnglesPack θ φ)) (sphPhiOf (sphAnglesPack θ φ))) := by
    simpa using hf
  have hCart := (hasFDerivAt_cartesianGradVec T v hf').comp
    (sphAnglesPack θ φ) (hasFDerivAt_sphCoordMap_angles θ φ)
  simp only [sphThetaOf_sphAnglesPack, sphPhiOf_sphAnglesPack] at hCart
  have hdP (i : V) : HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ sphP T v (sphThetaOf ω) (sphPhiOf ω) i)
      ((evalCartGradCLM (0, i)).comp
        ((cartesianHessianCLM T v (sphCoordMap θ φ)).comp (sphericalJacobianCLM θ φ)))
      (sphAnglesPack θ φ) :=
    ((evalCartGradCLM (0, i)).hasFDerivAt.comp (sphAnglesPack θ φ) hCart).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ω ↦
        (cartesianGradVec_sphCoord_zero T v (sphThetaOf ω) (sphPhiOf ω) i).symm)
  have hdQ (i : V) : HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ sphQ T v (sphThetaOf ω) (sphPhiOf ω) i)
      ((evalCartGradCLM (1, i)).comp
        ((cartesianHessianCLM T v (sphCoordMap θ φ)).comp (sphericalJacobianCLM θ φ)))
      (sphAnglesPack θ φ) :=
    ((evalCartGradCLM (1, i)).hasFDerivAt.comp (sphAnglesPack θ φ) hCart).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ω ↦
        (cartesianGradVec_sphCoord_one T v (sphThetaOf ω) (sphPhiOf ω) i).symm)
  have hdR (i : V) : HasFDerivAt (fun ω : Fin 2 × V → ℝ ↦ sphR T v (sphThetaOf ω) (sphPhiOf ω) i)
      ((evalCartGradCLM (2, i)).comp
        ((cartesianHessianCLM T v (sphCoordMap θ φ)).comp (sphericalJacobianCLM θ φ)))
      (sphAnglesPack θ φ) :=
    ((evalCartGradCLM (2, i)).hasFDerivAt.comp (sphAnglesPack θ φ) hCart).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ω ↦
        (cartesianGradVec_sphCoord_two T v (sphThetaOf ω) (sphPhiOf ω) i).symm)
  have hdX (i : V) := (evalVertCLM i).hasFDerivAt.comp _ (hasFDerivAt_sphX θ φ)
  have hdY (i : V) := (evalVertCLM i).hasFDerivAt.comp _ (hasFDerivAt_sphY θ φ)
  have hdU (i : V) := (evalVertCLM i).hasFDerivAt.comp _ (hasFDerivAt_sphU θ φ)
  have hdV (i : V) := (evalVertCLM i).hasFDerivAt.comp _ (hasFDerivAt_sphV θ φ)
  have hdW (i : V) := (evalVertCLM i).hasFDerivAt.comp _ (hasFDerivAt_sphW θ φ)
  have hsub : sphericalHessianH1 T v θ φ - sphericalHessianH2 T θ φ =
      (sphericalJacobian θ φ)ᵀ * cartesianHessian T v (sphCoordMap θ φ) *
        sphericalJacobian θ φ := by
    rw [sphericalHessianH1_def, sphericalHessianH2_def, cartesianHessian_def, Matrix.mul_sub,
      Matrix.sub_mul]
  refine hasFDerivAt_pi.mpr fun ⟨a, i⟩ ↦ ?_
  fin_cases a
  · refine ((((hdY i).neg.mul (hdP i)).add ((hdX i).mul (hdQ i))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ω ↦ by
        simp [sphericalGrad_apply, sphericalGradTheta_apply])).congr_fderiv ?_
    ext dω; change _ = (sphericalHessianCLM T v θ φ dω) (0, i)
    simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
      evalCartGradCLM_apply, evalVertCLM_apply, Function.comp_apply, Pi.neg_apply,
      sphThetaOf_sphAnglesPack, sphPhiOf_sphAnglesPack, matrixMulVecCLM_apply,
      cartesianHessianCLM_apply, sphericalJacobianCLM_apply_coord, sphericalHessianCLM_apply,
      smul_eq_mul]
    have hH : (sphericalHessian T v θ φ *ᵥ dω) (0, i) =
        (((sphericalJacobian θ φ)ᵀ * cartesianHessian T v (sphCoordMap θ φ) *
            sphericalJacobian θ φ) *ᵥ dω) (0, i) -
          (sphericalHessianK T v θ φ *ᵥ dω) (0, i) := by
      simp [sphericalHessian_def, hsub, Matrix.sub_mulVec]
    have hK : (sphericalHessianK T v θ φ *ᵥ dω) (0, i) =
        (sphP T v θ φ i * sphX θ φ i + sphQ T v θ φ i * sphY θ φ i) * dω (0, i) +
          (sphP T v θ φ i * sphV θ φ i - sphQ T v θ φ i * sphU θ φ i) * dω (1, i) := by
      simp only [Matrix.mulVec, dotProduct, sphericalHessianK_apply, Fin.isValue, ↓reduceIte]
      exact sum_prod_diag_apply _ _ i dω
    rw [hH, jtj_mulVec_apply, Fin.sum_univ_three, hK]
    simp only [Matrix.mulVec, dotProduct, gradSphX_apply, gradSphY_apply, sum_prod_diag_apply,
      sphericalJacobian_apply, Fin.isValue, ↓reduceIte, sphTangentThetaPoint_zero,
      sphTangentThetaPoint_one, sphTangentThetaPoint_two, sphX_apply, sphY_apply]; ring
  · refine (((((hdU i).mul (hdP i)).add ((hdV i).mul (hdQ i))).sub
      ((hdW i).mul (hdR i))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun ω ↦ by
        simp [sphericalGrad_apply, sphericalGradPhi_apply])).congr_fderiv ?_
    ext dω; change _ = (sphericalHessianCLM T v θ φ dω) (1, i)
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      evalCartGradCLM_apply, evalVertCLM_apply, Function.comp_apply, sphThetaOf_sphAnglesPack,
      sphPhiOf_sphAnglesPack, matrixMulVecCLM_apply, cartesianHessianCLM_apply,
      sphericalJacobianCLM_apply_coord, sphericalHessianCLM_apply, smul_eq_mul]
    have hH : (sphericalHessian T v θ φ *ᵥ dω) (1, i) =
        (((sphericalJacobian θ φ)ᵀ * cartesianHessian T v (sphCoordMap θ φ) *
            sphericalJacobian θ φ) *ᵥ dω) (1, i) -
          (sphericalHessianK T v θ φ *ᵥ dω) (1, i) := by
      simp [sphericalHessian_def, hsub, Matrix.sub_mulVec]
    have hK : (sphericalHessianK T v θ φ *ᵥ dω) (1, i) =
        (sphP T v θ φ i * sphV θ φ i - sphQ T v θ φ i * sphU θ φ i) * dω (0, i) +
          (sphP T v θ φ i * sphX θ φ i + sphQ T v θ φ i * sphY θ φ i +
            sphR T v θ φ i * sphZ φ i) * dω (1, i) := by
      simp only [Matrix.mulVec, dotProduct, sphericalHessianK_apply, Fin.isValue, one_ne_zero,
        ↓reduceIte]
      exact sum_prod_diag_apply _ _ i dω
    rw [hH, jtj_mulVec_apply, Fin.sum_univ_three, hK]
    simp only [Matrix.mulVec, dotProduct, gradSphU_apply, gradSphV_apply, gradSphW_apply,
      sum_prod_diag_apply, sphericalJacobian_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
      sphTangentPhiPoint_zero, sphTangentPhiPoint_one, sphTangentPhiPoint_two,
      sphU_apply, sphV_apply, sphW_apply]; ring

end SphericalDerivatives

/-! ### Symmetry of $H_1$, $H_2$, $K$, and $H$ -/

section Symmetry

private lemma isSymm_conj_transpose {m n : Type*} [Fintype m] {M : Matrix m m ℝ}
    (hM : M.IsSymm) (J : Matrix m n ℝ) : (Jᵀ * M * J).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM.eq, Matrix.mul_assoc]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetry of the first quadratic spherical Hessian term $H_1 = J^\top L_1 J$. -/
theorem sphericalHessianH1_isSymm (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    (sphericalHessianH1 T v θ φ).IsSymm := by
  refine isSymm_conj_transpose ?_ (sphericalJacobian θ φ)
  ext ⟨a, i⟩ ⟨b, j⟩; simp only [Matrix.transpose_apply, cartesianHessianL1_apply]
  by_cases hab : b = a
  · subst hab
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (diffLaplacian_isSymm T v (sphCoordMap θ φ)).eq i) j
  · simp [hab, Ne.symm hab]

/-- Symmetry of the second quadratic spherical Hessian term $H_2 = J^\top L_2 J$ at any
non-degenerate spherical map. -/
theorem sphericalHessianH2_isSymm (T : TriangulatedSurface V) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) :
    (sphericalHessianH2 T θ φ).IsSymm :=
  isSymm_conj_transpose (cartesianHessianL2_isSymm T hf) (sphericalJacobian θ φ)

/-- Symmetry of the diagonal-block curvature correction matrix $K$. -/
theorem sphericalHessianK_isSymm (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    (sphericalHessianK T v θ φ).IsSymm := by
  ext ⟨a, i⟩ ⟨b, j⟩; simp only [Matrix.transpose_apply, sphericalHessianK_apply]
  by_cases hij : j = i
  · subst hij; fin_cases a <;> fin_cases b <;> simp
  · simp [hij, Ne.symm hij]

/-- Symmetry of the full spherical Hessian matrix $H = H_1 - H_2 - K$ at any non-degenerate
spherical map. -/
theorem sphericalHessian_isSymm (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) :
    (sphericalHessian T v θ φ).IsSymm := by
  rw [sphericalHessian_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_sub,
    (sphericalHessianH1_isSymm T v θ φ).eq, (sphericalHessianH2_isSymm T hf).eq,
    (sphericalHessianK_isSymm T v θ φ).eq]

end Symmetry

/-! ### Kronecker Sparsity Pattern, Witnesses, and Vertex-Major Permutation -/

section KroneckerSparsity

/-- All-ones $2 \times 2$ matrix $\mathbf{1}_{2 \times 2}$. -/
def allOnes2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
lemma allOnes2_def : allOnes2 = Matrix.of fun _ _ ↦ 1 := by rfl
@[simp, grind =] lemma allOnes2_apply (a b : Fin 2) : allOnes2 a b = 1 := by rfl

private lemma jtj_entry_eq {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix (Fin 3 × V) (Fin 3 × V) ℝ) (θ φ : V → ℝ) (a b : Fin 2) (i j : V) :
    ((sphericalJacobian θ φ)ᵀ * M * sphericalJacobian θ φ) (a, i) (b, j) =
      ∑ c : Fin 3, ∑ d : Fin 3,
        sphericalJacobian θ φ (c, i) (a, i) * M (c, i) (d, j) *
          sphericalJacobian θ φ (d, j) (b, j) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have houter (d : Fin 3) :
      (∑ ℓ : V, ((sphericalJacobian θ φ)ᵀ * M) (a, i) (d, ℓ) *
          sphericalJacobian θ φ (d, ℓ) (b, j)) =
        ((sphericalJacobian θ φ)ᵀ * M) (a, i) (d, j) * sphericalJacobian θ φ (d, j) (b, j) :=
    Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun ℓ _ hℓj ↦ by
      simp [sphericalJacobian_apply, hℓj]
  have hinner (d : Fin 3) :
      ((sphericalJacobian θ φ)ᵀ * M) (a, i) (d, j) =
        ∑ c : Fin 3, sphericalJacobian θ φ (c, i) (a, i) * M (c, i) (d, j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ ↦
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hki ↦ ?_
    simp [Matrix.transpose_apply, sphericalJacobian_apply, hki]
  simp_rw [houter, hinner, Finset.sum_mul]; exact Finset.sum_comm

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Non-adjacent off-diagonal entries of $\mathbf{1}_{2 \times 2} \otimes L(v)$ vanish. -/
theorem kronecker_allOnes2_cotLaplacian_eq_zero_of_not_adj (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (a b : Fin 2) {i j : V}
    (hij : i ≠ j) (hnadj : s(i, j) ∉ T.edges) :
    Matrix.kroneckerMap (· * ·) allOnes2 (cotLaplacian T v) (a, i) (b, j) = 0 := by
  simp [cotLaplacian_apply_not_edge T v hij hnadj]

/-- Non-adjacent off-diagonal entries of $H_1$ vanish. -/
theorem sphericalHessianH1_eq_zero_of_not_adj (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (a b : Fin 2) {i j : V}
    (hij : i ≠ j) (hnadj : s(i, j) ∉ T.edges) :
    sphericalHessianH1 T v θ φ (a, i) (b, j) = 0 := by
  rw [sphericalHessianH1_def, jtj_entry_eq]
  refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
  have h0 : cartesianHessianL1 T v (sphCoordMap θ φ) (c, i) (d, j) = 0 := by
    rw [cartesianHessianL1_apply]; split_ifs
    · exact diffLaplacian_apply_not_edge T v (sphCoordMap θ φ) hij hnadj
    · rfl
  rw [h0]; ring

/-- Non-adjacent off-diagonal entries of $H_2$ vanish. -/
theorem sphericalHessianH2_eq_zero_of_not_adj (T : TriangulatedSurface V)
    (θ φ : V → ℝ) (a b : Fin 2) {i j : V} (hij : i ≠ j) (hnadj : s(i, j) ∉ T.edges) :
    sphericalHessianH2 T θ φ (a, i) (b, j) = 0 := by
  rw [sphericalHessianH2_def, jtj_entry_eq]
  refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
  rw [cartesianHessianL2_eq_zero_of_not_adj T (sphCoordMap θ φ) c d hij hnadj]; ring

/-- Off-diagonal vertex entries (`i ≠ j`) of $K$ vanish. -/
theorem sphericalHessianK_eq_zero_of_ne (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (a b : Fin 2) {i j : V} (hij : i ≠ j) :
    sphericalHessianK T v θ φ (a, i) (b, j) = 0 := by
  simp [sphericalHessianK_apply, hij]

/-- Structural sparsity of the spherical Hessian $H$: if `i ≠ j` and `s(i, j) ∉ T.edges`, then
every $(a, b)$ block entry $H_{(a, i), (b, j)}$ vanishes. -/
theorem sphericalHessian_eq_zero_of_not_adj (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (a b : Fin 2) {i j : V}
    (hij : i ≠ j) (hnadj : s(i, j) ∉ T.edges) :
    sphericalHessian T v θ φ (a, i) (b, j) = 0 := by
  rw [sphericalHessian_apply, sphericalHessianH1_eq_zero_of_not_adj T v θ φ a b hij hnadj,
    sphericalHessianH2_eq_zero_of_not_adj T θ φ a b hij hnadj,
    sphericalHessianK_eq_zero_of_ne T v θ φ a b hij]; ring

/-- Block-permutation identity: conjugating $L(v) \otimes \mathbf{1}_{2 \times 2}$ by
`Equiv.prodComm` yields $\mathbf{1}_{2 \times 2} \otimes L(v)$. -/
theorem reindex_prodComm_kronecker_cotLaplacian (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) :
    Matrix.reindex (Equiv.prodComm V (Fin 2)) (Equiv.prodComm V (Fin 2))
      (Matrix.kroneckerMap (· * ·) (cotLaplacian T v) allOnes2) =
      Matrix.kroneckerMap (· * ·) allOnes2 (cotLaplacian T v) := by
  ext ⟨a, i⟩ ⟨b, j⟩; simp [mul_comm]

/-- Vertex-major $2 \times 2$-block rearrangement of `sphericalHessian` indexed by `V × Fin 2`. -/
noncomputable def vertexMajorSphericalHessian (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) : Matrix (V × Fin 2) (V × Fin 2) ℝ :=
  Matrix.reindex (Equiv.prodComm (Fin 2) V) (Equiv.prodComm (Fin 2) V) (sphericalHessian T v θ φ)
lemma vertexMajorSphericalHessian_def (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    vertexMajorSphericalHessian T v θ φ =
      Matrix.reindex (Equiv.prodComm (Fin 2) V) (Equiv.prodComm (Fin 2) V)
        (sphericalHessian T v θ φ) := by rfl
@[simp] lemma vertexMajorSphericalHessian_apply (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (p q : V × Fin 2) :
    vertexMajorSphericalHessian T v θ φ p q = sphericalHessian T v θ φ (p.2, p.1) (q.2, q.1) := by
  rfl

/-- Non-adjacent $2 \times 2$ blocks of `vertexMajorSphericalHessian` vanish. -/
theorem vertexMajorSphericalHessian_eq_zero_of_not_adj (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (a b : Fin 2) {i j : V}
    (hij : i ≠ j) (hnadj : s(i, j) ∉ T.edges) :
    vertexMajorSphericalHessian T v θ φ (i, a) (j, b) = 0 :=
  sphericalHessian_eq_zero_of_not_adj T v θ φ a b hij hnadj

end KroneckerSparsity

/-! ### Genuine-Carrier Non-Vacuity and Reverse-Implication Witnesses -/

section SparsityWitnesses

/-- Non-vacuity of Kronecker sparsity on `octahedronSurface`: there exist spherical coordinates
`(θ, φ)` in `[0, 2π] × [0, π]` realizing `regularSphericalOctahedron` such that antipodal vertices
`0 ≠ 1` are non-adjacent, the spherical map is non-degenerate, and all $(a, b)$ entries of both
$\mathbf{1}_{2 \times 2} \otimes L$ and `sphericalHessian` at `(0, 1)` vanish. -/
theorem octahedronSurface_non_adj_sphericalHessian_zero (a b : Fin 2) :
    ∃ θ φ : Fin 6 → ℝ,
      (∀ i, θ i ∈ Set.Icc 0 (2 * Real.pi) ∧ φ i ∈ Set.Icc 0 Real.pi) ∧
      sphCoordMap θ φ = regularSphericalOctahedron ∧
      IsNonDegenerateEmbedding octahedronSurface (sphCoordMap θ φ) ∧
      (0 : Fin 6) ≠ 1 ∧ s((0 : Fin 6), (1 : Fin 6)) ∉ octahedronSurface.edges ∧
      Matrix.kroneckerMap (· * ·) allOnes2
        (cotLaplacian octahedronSurface regularSphericalOctahedron) (a, 0) (b, 1) = 0 ∧
      sphericalHessian octahedronSurface regularSphericalOctahedron θ φ (a, 0) (b, 1) = 0 := by
  have hex : ∀ i : Fin 6, ∃ θᵢ ∈ Set.Icc 0 (2 * Real.pi), ∃ φᵢ ∈ Set.Icc 0 Real.pi,
      sphCoordPoint θᵢ φᵢ = regularSphericalOctahedron i :=
    fun i ↦ exists_sphCoordPoint_of_norm_eq_one (isUnitSphereMap_regularSphericalOctahedron i)
  choose θ hθ hexφ using hex; choose φ hφ hpt using hexφ
  have hmap : sphCoordMap θ φ = regularSphericalOctahedron := funext hpt
  have hnadj := (octahedronSurface_non_adj_hessian_zero 0 0).2.1
  exact ⟨θ, φ, fun i ↦ ⟨hθ i, hφ i⟩, hmap,
    hmap ▸ isNonDegenerateEmbedding_regularSphericalOctahedron, by decide, hnadj,
    kronecker_allOnes2_cotLaplacian_eq_zero_of_not_adj _ _ a b (by decide) hnadj,
    sphericalHessian_eq_zero_of_not_adj _ _ _ _ a b (by decide) hnadj⟩

/-- Azimuthal spherical coordinates in $[0, 2\pi)$ for the $\pi/4$-rotated regular spherical
tetrahedron. -/
noncomputable def rotTetTheta : Fin 4 → ℝ := ![Real.pi / 2, 0, Real.pi, 3 * Real.pi / 2]

/-- Polar/colatitude spherical coordinates in $(0, \pi)$ for the $\pi/4$-rotated regular spherical
tetrahedron. -/
noncomputable def rotTetPhi : Fin 4 → ℝ :=
  ![Real.arccos (1 / Real.sqrt 3), Real.arccos (-1 / Real.sqrt 3),
    Real.arccos (-1 / Real.sqrt 3), Real.arccos (1 / Real.sqrt 3)]

private lemma tet_eq : regularSphericalTetrahedron =
    let s := 1 / Real.sqrt 3
    ![WithLp.toLp 2 ![s, s, s], WithLp.toLp 2 ![s, -s, -s],
      WithLp.toLp 2 ![-s, s, -s], WithLp.toLp 2 ![-s, -s, s]] := rfl

private lemma rotZSO3_coe (c : ℝ) : (rotZSO3 c).1 =
    Matrix.of ![![Real.cos c, -Real.sin c, 0], ![Real.sin c, Real.cos c, 0], ![0, 0, 1]] := rfl

/-- `sphCoordMap rotTetTheta rotTetPhi` coincides with the $\pi / 4$ $z$-rotation of
`regularSphericalTetrahedron`. -/
theorem sphCoordMap_rotTet_eq :
    sphCoordMap rotTetTheta rotTetPhi =
      rotateMap (rotZSO3 (Real.pi / 4)).1 regularSphericalTetrahedron := by
  have hs_sq : ((Real.sqrt 3)⁻¹ : ℝ) ^ 2 = 1 / 3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hs_pos : (0 : ℝ) ≤ (Real.sqrt 3)⁻¹ := by positivity
  have hs_le : ((Real.sqrt 3)⁻¹ : ℝ) ≤ 1 := by nlinarith [hs_sq, hs_pos]
  have hc_pos : Real.cos (Real.arccos (Real.sqrt 3)⁻¹) = (Real.sqrt 3)⁻¹ :=
    Real.cos_arccos (by linarith) hs_le
  have hc_neg : Real.cos (Real.arccos (-1 / Real.sqrt 3)) = -1 / Real.sqrt 3 := by
    rw [neg_div, one_div]; exact Real.cos_arccos (by linarith) (by linarith)
  have hsin_eq : Real.sqrt (1 - ((Real.sqrt 3)⁻¹ : ℝ) ^ 2) = Real.sqrt 2 * (Real.sqrt 3)⁻¹ := by
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
    rw [Real.sq_sqrt (by linarith), mul_pow, Real.sq_sqrt (by norm_num), hs_sq]; norm_num
  have hs_sin_pos : Real.sin (Real.arccos (Real.sqrt 3)⁻¹) = Real.sqrt 2 * (Real.sqrt 3)⁻¹ := by
    rw [Real.sin_arccos, hsin_eq]
  have hs_sin_neg :
      Real.sin (Real.arccos (-1 / Real.sqrt 3)) = Real.sqrt 2 * (Real.sqrt 3)⁻¹ := by
    rw [Real.sin_arccos, show (-1 / Real.sqrt 3 : ℝ) ^ 2 = ((Real.sqrt 3)⁻¹ : ℝ) ^ 2 by
      rw [neg_div, one_div]; ring, hsin_eq]
  have h3p2 : (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 := by ring
  ext i c; fin_cases i <;> fin_cases c <;>
    simp [rotTetTheta, rotTetPhi, rotZSO3_coe, tet_eq, Matrix.toLpLin_apply,
      Real.cos_pi_div_four, Real.sin_pi_div_four, h3p2, Real.cos_add, Real.sin_add,
      hc_pos, hc_neg, hs_sin_pos, hs_sin_neg] <;> ring

private lemma cartesianL2Block_rotTet_zero_eq_zero {b : Fin 3} (hb : b = 1 ∨ b = 2) :
    cartesianL2Block tetrahedronSurface (sphCoordMap rotTetTheta rotTetPhi) 0 b 0 3 = 0 := by
  have hnd : IsNonDegenerateEmbedding tetrahedronSurface (sphCoordMap rotTetTheta rotTetPhi) := by
    rw [sphCoordMap_rotTet_eq]
    exact isNonDegenerateEmbedding_regularSphericalTetrahedron.specialOrthogonalGroup
      (rotZSO3 (Real.pi / 4))
  rw [cartesianL2Block_offDiag_eq _ hnd 0 b (by decide),
    show tetrahedronSurface.oppositeVerts 0 3 = {1, 2} by decide, Finset.sum_pair (by decide)]
  set f' := sphCoordMap rotTetTheta rotTetPhi
  have h3p2 : (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 := by ring
  have hf : f' 0 0 = 0 ∧ f' 3 0 = 0 ∧ f' 2 0 = -f' 1 0 ∧ f' 2 1 = f' 1 1 ∧ f' 2 2 = f' 1 2 := by
    simp [f', rotTetTheta, rotTetPhi, h3p2, Real.cos_add]
  have hfb : f' 2 b = f' 1 b := by rcases hb with rfl | rfl; exacts [hf.2.2.2.1, hf.2.2.2.2]
  let R : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    orthogonalLinearIsometry (Matrix.diagonal ![-1, 1, 1]) (by
      rw [Matrix.mem_orthogonalGroup_iff', Matrix.diagonal_transpose,
        Matrix.diagonal_mul_diagonal]; ext p q; fin_cases p <;> fin_cases q <;> simp)
  have hR0 : R (f' 0) = f' 0 := by
    ext c; fin_cases c <;> simp [R, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, hf.1]
  have hR3 : R (f' 3) = f' 3 := by
    ext c; fin_cases c <;> simp [R, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, hf.2.1]
  have hR1 : R (f' 1) = f' 2 := by
    ext c; fin_cases c <;>
      simp [R, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2]
  have hcotR {u v w u' v' w'} (hu : R u = u') (hv : R v = v') (hw : R w = w') :
      triCotOpp u' v' w' = triCotOpp u v w := by rw [← hu, ← hv, ← hw, triCotOpp_linearIsometry]
  have harea : triArea (f' 0) (f' 3) (f' 2) = triArea (f' 0) (f' 3) (f' 1) :=
    (by rw [hR0, hR3, hR1] : triArea (R (f' 0)) (R (f' 3)) (R (f' 1)) =
      triArea (f' 0) (f' 3) (f' 2)).symm.trans (triArea_linearIsometry R _ _ _)
  have hA0 : triAreaGradI (f' 0) (f' 3) (f' 2) 0 = -triAreaGradI (f' 0) (f' 3) (f' 1) 0 := by
    simp only [triAreaGradI_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      hcotR hR0 hR3 hR1, hcotR hR1 hR0 hR3, hf.1, hf.2.1, hf.2.2.1]; ring
  have hA3 : triAreaGradI (f' 3) (f' 2) (f' 0) b = triAreaGradI (f' 3) (f' 1) (f' 0) b := by
    simp only [triAreaGradI_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      hcotR hR0 hR3 hR1, hcotR hR3 hR1 hR0, hfb]
  rw [harea, hA0, hA3, hf.1, hf.2.1, hf.2.2.1, hfb]; ring

/-- Reverse-implication sparsity counterexample on `tetrahedronSurface`: at the non-degenerate
unit-sphere configuration `(rotTetTheta, rotTetPhi)` with polar angles strictly inside $(0, \pi)$,
adjacent vertices `0 ≠ 3` satisfy `s(0, 3) ∈ tetrahedronSurface.edges` and
$(\mathbf{1}_{2 \times 2} \otimes L)_{(0, 0), (1, 3)} \neq 0$, yet
$H_{(0, 0), (1, 3)} = 0$. -/
theorem exists_adj_kronecker_ne_zero_sphericalHessian_eq_zero :
    ∃ (θ φ : Fin 4 → ℝ) (a b : Fin 2) (i j : Fin 4),
      sphCoordMap θ φ = rotateMap (rotZSO3 (Real.pi / 4)).1 regularSphericalTetrahedron ∧
      (∀ k, θ k ∈ Set.Icc 0 (2 * Real.pi)) ∧
      (∀ k, φ k ∈ Set.Ioo 0 Real.pi) ∧
      IsNonDegenerateEmbedding tetrahedronSurface (sphCoordMap θ φ) ∧
      i ≠ j ∧ s(i, j) ∈ tetrahedronSurface.edges ∧
      Matrix.kroneckerMap (· * ·) allOnes2
        (cotLaplacian tetrahedronSurface (sphCoordMap θ φ)) (a, i) (b, j) ≠ 0 ∧
      sphericalHessian tetrahedronSurface (sphCoordMap θ φ) θ φ (a, i) (b, j) = 0 := by
  have hnd : IsNonDegenerateEmbedding tetrahedronSurface (sphCoordMap rotTetTheta rotTetPhi) := by
    rw [sphCoordMap_rotTet_eq]
    exact isNonDegenerateEmbedding_regularSphericalTetrahedron.specialOrthogonalGroup
      (rotZSO3 (Real.pi / 4))
  refine ⟨rotTetTheta, rotTetPhi, 0, 1, 0, 3, sphCoordMap_rotTet_eq, ?_, ?_, hnd,
    by decide, by decide, ?_, ?_⟩
  · intro k; rw [Set.mem_Icc]
    fin_cases k <;> (simp only [rotTetTheta]; dsimp; constructor <;> linarith [Real.pi_pos])
  · have hs_pos : (0 : ℝ) < (Real.sqrt 3)⁻¹ := by positivity
    have hs_lt : ((Real.sqrt 3)⁻¹ : ℝ) < 1 := by
      have hsq : ((Real.sqrt 3)⁻¹ : ℝ) ^ 2 = 1 / 3 := by
        rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
      nlinarith
    intro k; rw [Set.mem_Ioo]
    fin_cases k <;>
      (simp only [rotTetPhi]; dsimp; rw [Real.arccos_pos, Real.arccos_lt_pi]
       try rw [neg_div, one_div]
       try rw [one_div]
       constructor <;> linarith)
  · simp only [Matrix.kroneckerMap_apply, allOnes2_apply, one_mul]
    rw [sphCoordMap_rotTet_eq, cotLaplacian_specialOrthogonalGroup,
      cotLaplacian_apply_offDiag _ _ (by decide), neg_ne_zero, cotWeight_def,
      ite_eq_left (by decide), show tetrahedronSurface.oppositeVerts 0 3 = {1, 2} by decide,
      Finset.sum_pair (by decide)]
    have hsq : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have hpos : ∀ k : Fin 4, k = 1 ∨ k = 2 → 0 < triCotOpp (regularSphericalTetrahedron 0)
        (regularSphericalTetrahedron 3) (regularSphericalTetrahedron k) := fun k hk ↦ by
      rw [triCotOpp_eq_inner_div]; rcases hk with rfl | rfl <;>
        (refine div_pos ?_ (mul_pos two_pos
           (isNonDegenerateEmbedding_regularSphericalTetrahedron.tri
             (by decide) (by decide) (by decide) (by decide)))
         simp only [tet_eq, PiLp.inner_apply, Fin.sum_univ_three,
           PiLp.sub_apply, RCLike.inner_apply, conj_trivial]; dsimp; ring_nf; rw [hsq]; norm_num)
    linarith [hpos 1 (Or.inl rfl), hpos 2 (Or.inr rfl)]
  · have hH1 : sphericalHessianH1 tetrahedronSurface (sphCoordMap rotTetTheta rotTetPhi)
        rotTetTheta rotTetPhi (0, 0) (1, 3) = 0 := by
      rw [sphericalHessianH1_def, jtj_entry_eq]
      refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
      simp [cartesianHessianL1_apply, diffLaplacian_def]
    have hH2 : sphericalHessianH2 tetrahedronSurface rotTetTheta rotTetPhi (0, 0) (1, 3) = 0 := by
      rw [sphericalHessianH2_def, jtj_entry_eq, Fin.sum_univ_three]
      have h3p2 : (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 := by ring
      have hc0 : sphericalJacobian rotTetTheta rotTetPhi (1, 0) (0, 0) = 0 := by
        simp [sphericalJacobian_apply, rotTetTheta]
      have hc2 : sphericalJacobian rotTetTheta rotTetPhi (2, 0) (0, 0) = 0 := by
        simp [sphericalJacobian_apply]
      have hd0 : sphericalJacobian rotTetTheta rotTetPhi (0, 3) (1, 3) = 0 := by
        simp [sphericalJacobian_apply, rotTetTheta, h3p2, Real.cos_add]
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [hc0, hc2, hd0, zero_mul, mul_zero, add_zero, cartesianHessianL2_apply,
        cartesianL2Block_rotTet_zero_eq_zero (Or.inl rfl),
        cartesianL2Block_rotTet_zero_eq_zero (Or.inr rfl)]
    rw [sphericalHessian_apply, hH1, hH2,
      sphericalHessianK_eq_zero_of_ne _ _ _ _ 0 1 (by decide : (0 : Fin 4) ≠ 3)]; ring

end SparsityWitnesses

/-! ### Global Azimuthal ($z$-Rotation) Invariance -/

section AzimuthalInvariance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Uniform azimuthal shift $\boldsymbol{\theta} \mapsto \boldsymbol{\theta} + c\mathbf{1}$ leaves
`sphericalConformalEnergy` invariant. -/
theorem sphericalConformalEnergy_add_const_theta (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (c : ℝ) :
    sphericalConformalEnergy T v (fun i ↦ θ i + c) φ = sphericalConformalEnergy T v θ φ := by
  rw [sphericalConformalEnergy_def, sphericalConformalEnergy_def, sphCoordMap_add_const_theta,
    discreteConformalEnergy_specialOrthogonalGroup]

/-- The entries of the azimuthal gradient $\nabla_{\boldsymbol{\theta}} E_C$ sum to zero. -/
theorem sum_sphericalGradTheta_eq_zero (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    ∑ i : V, sphericalGradTheta T v θ φ i = 0 := by
  set D := diffLaplacian T v (sphCoordMap θ φ)
  have hsym : sphY θ φ ⬝ᵥ (D *ᵥ sphX θ φ) = sphX θ φ ⬝ᵥ (D *ᵥ sphY θ φ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (diffLaplacian_isSymm T v (sphCoordMap θ φ)).eq, dotProduct_comm]
  have hexp : (∑ i : V, sphericalGradTheta T v θ φ i) =
      -(sphY θ φ ⬝ᵥ (D *ᵥ sphX θ φ)) + sphX θ φ ⬝ᵥ (D *ᵥ sphY θ φ) := by
    simp only [sphericalGradTheta_apply, sphP_apply, sphQ_apply, dotProduct, neg_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rfl
  rw [hexp, hsym, neg_add_cancel]

/-- Uniform azimuthal shift $\boldsymbol{\theta} \mapsto \boldsymbol{\theta} + c\mathbf{1}$ leaves
the spherical gradient vector $\mathbf{g}$ invariant. -/
theorem sphericalGrad_add_const_theta (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (c : ℝ) :
    sphericalGrad T v (fun i ↦ θ i + c) φ = sphericalGrad T v θ φ := by
  have hD : diffLaplacian T v (sphCoordMap (fun i ↦ θ i + c) φ) =
      diffLaplacian T v (sphCoordMap θ φ) := by
    rw [diffLaplacian_def, diffLaplacian_def, sphCoordMap_add_const_theta,
      cotLaplacian_specialOrthogonalGroup]
  have hX : sphX (fun i ↦ θ i + c) φ = Real.cos c • sphX θ φ - Real.sin c • sphY θ φ := by
    ext j; simp [sphX_apply, sphY_apply, Real.cos_add]; ring
  have hY : sphY (fun i ↦ θ i + c) φ = Real.sin c • sphX θ φ + Real.cos c • sphY θ φ := by
    ext j; simp [sphX_apply, sphY_apply, Real.sin_add]; ring
  have hP : sphP T v (fun i ↦ θ i + c) φ =
      Real.cos c • sphP T v θ φ - Real.sin c • sphQ T v θ φ := by
    rw [sphP_def, hD, hX, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ← sphP_def, ← sphQ_def]
  have hQ : sphQ T v (fun i ↦ θ i + c) φ =
      Real.sin c • sphP T v θ φ + Real.cos c • sphQ T v θ φ := by
    rw [sphQ_def, hD, hY, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      ← sphP_def, ← sphQ_def]
  have hR : sphR T v (fun i ↦ θ i + c) φ = sphR T v θ φ := by
    rw [sphR_def, hD, ← sphR_def]
  ext ⟨a, i⟩
  fin_cases a
  · simp only [Fin.zero_eta, sphericalGrad_apply, Fin.isValue, ↓reduceIte,
      sphericalGradTheta_apply, hP, hQ, hX, hY, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    calc -(Real.sin c * sphX θ φ i + Real.cos c * sphY θ φ i) *
            (Real.cos c * sphP T v θ φ i - Real.sin c * sphQ T v θ φ i) +
          (Real.cos c * sphX θ φ i - Real.sin c * sphY θ φ i) *
            (Real.sin c * sphP T v θ φ i + Real.cos c * sphQ T v θ φ i)
        = (Real.sin c ^ 2 + Real.cos c ^ 2) *
            (-sphY θ φ i * sphP T v θ φ i + sphX θ φ i * sphQ T v θ φ i) := by ring
      _ = -sphY θ φ i * sphP T v θ φ i + sphX θ φ i * sphQ T v θ φ i := by
          rw [Real.sin_sq_add_cos_sq, one_mul]
  · simp only [Fin.mk_one, sphericalGrad_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
      sphericalGradPhi_apply, hP, hQ, hR, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      sphU_apply, sphV_apply, Real.cos_add, Real.sin_add]
    calc ((Real.cos (θ i) * Real.cos c - Real.sin (θ i) * Real.sin c) * Real.cos (φ i)) *
            (Real.cos c * sphP T v θ φ i - Real.sin c * sphQ T v θ φ i) +
          ((Real.sin (θ i) * Real.cos c + Real.cos (θ i) * Real.sin c) * Real.cos (φ i)) *
            (Real.sin c * sphP T v θ φ i + Real.cos c * sphQ T v θ φ i) -
          sphW φ i * sphR T v θ φ i
        = (Real.sin c ^ 2 + Real.cos c ^ 2) *
            (Real.cos (θ i) * Real.cos (φ i) * sphP T v θ φ i +
              Real.sin (θ i) * Real.cos (φ i) * sphQ T v θ φ i) -
            sphW φ i * sphR T v θ φ i := by ring
      _ = Real.cos (θ i) * Real.cos (φ i) * sphP T v θ φ i +
            Real.sin (θ i) * Real.cos (φ i) * sphQ T v θ φ i -
            sphW φ i * sphR T v θ φ i := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- Uniform azimuthal shift $\boldsymbol{\theta} \mapsto \boldsymbol{\theta} + c\mathbf{1}$ leaves
the spherical Hessian matrix $H$ invariant at any non-degenerate spherical map. -/
theorem sphericalHessian_add_const_theta (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) (c : ℝ) :
    sphericalHessian T v (fun i ↦ θ i + c) φ = sphericalHessian T v θ φ := by
  have hf' : IsNonDegenerateEmbedding T (sphCoordMap (fun i ↦ θ i + c) φ) := by
    rw [sphCoordMap_add_const_theta]
    exact hf.specialOrthogonalGroup (rotZSO3 c)
  let shift : (Fin 2 × V → ℝ) → (Fin 2 × V → ℝ) :=
    fun ω ↦ ω + fun p ↦ if p.1 = 0 then c else 0
  have hshift_pt : shift (sphAnglesPack θ φ) = sphAnglesPack (fun i ↦ θ i + c) φ := by
    ext ⟨a, i⟩; fin_cases a <;> simp [shift]
  have hshift : HasFDerivAt shift (ContinuousLinearMap.id ℝ (Fin 2 × V → ℝ))
      (sphAnglesPack θ φ) := by
    simpa [shift] using
      (hasFDerivAt_id (𝕜 := ℝ) (sphAnglesPack θ φ)).add_const
        (fun p : Fin 2 × V ↦ if p.1 = 0 then c else 0)
  have hcomp := (hshift_pt ▸ hasFDerivAt_sphericalGrad T v hf').comp (sphAnglesPack θ φ) hshift
  have hclm := (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ω ↦ by
    have hθ : sphThetaOf (shift ω) = fun i ↦ sphThetaOf ω i + c := rfl
    have hφ : sphPhiOf (shift ω) = sphPhiOf ω := by ext i; simp [shift]
    dsimp only [Function.comp_def]
    rw [hθ, hφ, sphericalGrad_add_const_theta])).unique (hasFDerivAt_sphericalGrad T v hf)
  ext p q
  have hq := congrFun (DFunLike.congr_fun hclm (Pi.single q 1)) p
  simpa [ContinuousLinearMap.comp_apply, sphericalHessianCLM_apply, Matrix.mulVec_single,
    mul_one] using hq

end AzimuthalInvariance

end Papers.arxiv_2311_18474
