module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liam Burke, Stefan Güttel, "Krylov Subspace
   Recycling with Randomized Sketching for Matrix Functions", arXiv:2308.02290v2,
   https://arxiv.org/abs/2308.02290v2, DOI: https://doi.org/10.1137/23m1595904. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2308_02290.Defs

import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Generalized Subspace Extraction, Recycled FOM, and GMRES-Type Identities

This module formalizes Section 2, Section 2.1, Remark 2.1, Algorithm 1 (`rFOM`), and Section 2.3
of Burke and Güttel (2024), *Krylov Subspace Recycling with Randomized Sketching for Matrix
Functions* (`arXiv:2308.02290`).

## Main declarations

- **Bubnov--Galerkin shifted linear system**:
  `bubnovGalerkinShiftedSol_mem_range`, `bubnovGalerkinShiftedRes_orthog`,
  `bubnovGalerkinShiftedSol_unique_of_orthog`, `conjTranspose_mul_shifted_mul_self_of_orthonormal`,
  `gmres_orthog_iff_normal_eq`, `gmres_normal_eq_iff_isMin_norm_sq`,
  `bubnovGalerkinShiftedSol_eq_resolvent`, `bubnovGalerkinShiftedSol_eq_reduced_resolvent`.
- **Closed-form Bubnov--Galerkin approximant and oblique projectors**:
  `bubnovGalerkinApprox_eq_integral`, `bubnovGalerkinApprox_eq_integral_of_union`,
  `obliqueProjector_mul_self`, `obliqueProjector_mul_left`, `obliqueProjector_apply_of_mem_range`,
  `range_obliqueProjector_toEuclideanLin`, `conjTranspose_mul_obliqueProjector`,
  `ker_obliqueProjector_toEuclideanLin`, `bubnovGalerkinApprox_exact_of_invariant`,
  `bubnovGalerkinApprox_basis_change`.
- **Closed-form augmented FOM, thin QR, block Arnoldi, and Algorithm 1**:
  `bubnovGalerkinApprox_self_eq_augmentedFOMApprox`, `augmentedFOMApprox_right_mul_unit`,
  `augmentedFOMApprox_eq_orthonormal`, `exists_thin_qr_of_mulVec_injective`,
  `conjTranspose_fromCols_mul_self_of_arnoldi`,
  `conjTranspose_fromCols_mul_mul_fromCols_of_arnoldi`, `fixedMatrix_arnoldi_update`,
  `fixedMatrix_arnoldi_update_literal_hcat_counterexample`,
  `rFOMCycleApprox`, `rFOMCycleApprox_eq_augmentedFOMApprox`.
- **Closed-form GMRES-type Arnoldi identity**:
  `Matrix.IsArnoldiDecomp.conjTranspose_mul_conjTranspose_mul`,
  `Matrix.IsArnoldiDecomp.conjTranspose_mul_self_of_mul_unit`,
  `Matrix.IsArnoldiDecomp.gmresType_reduced_eq`,
  `Matrix.IsArnoldiDecomp.bubnovGalerkinApprox_gmresType_eq`.
- **Non-vacuity witness**: `subspaceExtraction_nonvacuity_witness`.

## Source correspondence

- `main.tex` (`arXiv:2308.02290`):
  - Section 2 (`\label{sec:subs}`), `\label{eq:afom}` (`main.tex:218`--`235`),
    `\label{eq:second_solution_approximation}` (`main.tex:239`--`248`),
    `\label{eq:fm}` (`main.tex:250`--`262`).
  - Section 2.1 (`\label{eq:afom2}`, `main.tex:267`--`282`), Remark 2.1 (`\label{eq:arn}`,
    `\label{eq:VAV}`, `main.tex:284`--`316`), Algorithm 1 (`\label{alg:rFOM}`,
    `main.tex:318`--`335`).
  - Section 2.3 (`main.tex:396`--`405`).

## Formalization notes

- In `main.tex:312` (Remark 2.1), the fixed-$A$ update for $U^{(i+1)} = [V_m^{(i)}, U^{(i)}] X$
  writes $[V_m^{(i)} (H_m^{(i)} X) + h_{m+1,m}^{(i)} \mathbf{v}_{m+1}^{(i)} \mathbf{e}_m^T X,\,
  Y^{(i)} X]$ as a horizontal block pair (which would have $2k$ columns and conformal
  multiplication only if $X$ were not block-partitioned), rather than summing the two block
  contributions $V_m^{(i)} (H_m^{(i)} X_1) + h_{m+1,m}^{(i)} \mathbf{v}_{m+1}^{(i)}
  \mathbf{e}_m^T X_1 + Y^{(i)} X_2$ for $X = \begin{bmatrix} X_1 \\ X_2 \end{bmatrix}$. Both
  the corrected identity and a concrete counterexample to the literal horizontal concatenation
  are formalized in Section 3 below; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_02290

open Complex Matrix TauCeti TauCeti.Contour TauCeti.HolomorphicFunctions TopologicalSpace
open scoped Matrix Real ComplexOrder InnerProductSpace

section LinearAlgebraHelpers

private lemma toEuclideanLin_mul_apply {m n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k]
    (M₁ : Matrix m n ℂ) (M₂ : Matrix n k ℂ) (x : EuclideanSpace ℂ k) :
    (M₁ * M₂).toEuclideanLin x = M₁.toEuclideanLin (M₂.toEuclideanLin x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {d : Type*} [Fintype d] [DecidableEq d]
    (x : EuclideanSpace ℂ d) :
    (1 : Matrix d d ℂ).toEuclideanLin x = x := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_add_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (M₁ M₂ : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    (M₁ + M₂).toEuclideanLin x = M₁.toEuclideanLin x + M₂.toEuclideanLin x := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private lemma inner_toEuclideanLin_left {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (x : EuclideanSpace ℂ n) (y : EuclideanSpace ℂ m) :
    ⟪M.toEuclideanLin x, y⟫_ℂ = ⟪x, Mᴴ.toEuclideanLin y⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private lemma inner_toEuclideanLin_right {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (y : EuclideanSpace ℂ m) (x : EuclideanSpace ℂ n) :
    ⟪y, M.toEuclideanLin x⟫_ℂ = ⟪Mᴴ.toEuclideanLin y, x⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

private lemma isUnit_conjTranspose_of_isUnit {d : Type*} [Fintype d] [DecidableEq d]
    {R : Matrix d d ℂ} (hR : IsUnit R) : IsUnit Rᴴ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose]
  exact IsUnit.star (R.isUnit_iff_isUnit_det.mp hR)

private lemma mul_nonsing_inv_of_isUnit {d : Type*} [Fintype d] [DecidableEq d]
    {R : Matrix d d ℂ} (hR : IsUnit R) : R * R⁻¹ = 1 :=
  Matrix.mul_nonsing_inv R (R.isUnit_iff_isUnit_det.mp hR)

private lemma nonsing_inv_mul_of_isUnit {d : Type*} [Fintype d] [DecidableEq d]
    {R : Matrix d d ℂ} (hR : IsUnit R) : R⁻¹ * R = 1 :=
  Matrix.nonsing_inv_mul R (R.isUnit_iff_isUnit_det.mp hR)

private lemma mul_inv_of_isUnit_right {d : Type*} [Fintype d] [DecidableEq d]
    (X : Matrix d d ℂ) {Y : Matrix d d ℂ} (hY : IsUnit Y) :
    (X * Y)⁻¹ = Y⁻¹ * X⁻¹ := by
  by_cases hX : IsUnit X
  · have hXY : IsUnit (X * Y) := hX.mul hY
    calc (X * Y)⁻¹
        = (X * Y)⁻¹ * ((X * Y) * (Y⁻¹ * X⁻¹)) := by
            rw [Matrix.mul_assoc X Y (Y⁻¹ * X⁻¹), ← Matrix.mul_assoc Y Y⁻¹ X⁻¹,
              mul_nonsing_inv_of_isUnit hY, Matrix.one_mul,
              mul_nonsing_inv_of_isUnit hX, Matrix.mul_one]
      _ = ((X * Y)⁻¹ * (X * Y)) * (Y⁻¹ * X⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Y⁻¹ * X⁻¹ := by rw [nonsing_inv_mul_of_isUnit hXY, Matrix.one_mul]
  · have hXdet : X.det = 0 := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff] at hX
      exact hX
    have hXYdet : (X * Y).det = 0 := by rw [Matrix.det_mul, hXdet, zero_mul]
    rw [Matrix.inv_def (X * Y), Matrix.inv_def X, hXdet, hXYdet, Ring.inverse_zero, zero_smul,
      zero_smul, Matrix.mul_zero]

private lemma mul_inv_of_isUnit_left {d : Type*} [Fintype d] [DecidableEq d]
    {X : Matrix d d ℂ} (hX : IsUnit X) (Y : Matrix d d ℂ) :
    (X * Y)⁻¹ = Y⁻¹ * X⁻¹ := by
  by_cases hY : IsUnit Y
  · have hXY : IsUnit (X * Y) := hX.mul hY
    calc (X * Y)⁻¹
        = (X * Y)⁻¹ * ((X * Y) * (Y⁻¹ * X⁻¹)) := by
            rw [Matrix.mul_assoc X Y (Y⁻¹ * X⁻¹), ← Matrix.mul_assoc Y Y⁻¹ X⁻¹,
              mul_nonsing_inv_of_isUnit hY, Matrix.one_mul,
              mul_nonsing_inv_of_isUnit hX, Matrix.mul_one]
      _ = ((X * Y)⁻¹ * (X * Y)) * (Y⁻¹ * X⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Y⁻¹ * X⁻¹ := by rw [nonsing_inv_mul_of_isUnit hXY, Matrix.one_mul]
  · have hYdet : Y.det = 0 := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff] at hY
      exact hY
    have hXYdet : (X * Y).det = 0 := by rw [Matrix.det_mul, hYdet, mul_zero]
    rw [Matrix.inv_def (X * Y), Matrix.inv_def Y, hYdet, hXYdet, Ring.inverse_zero, zero_smul,
      zero_smul, Matrix.zero_mul]

private lemma resolvent_matrix_eq_inv_of_notMem_spectrum {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) {z : ℂ} (hz : z ∉ spectrum ℂ M) :
    resolvent M z = (z • (1 : Matrix d d ℂ) - M)⁻¹ := by
  have hres : z ∈ resolventSet ℂ M := spectrum.notMem_iff.mp hz
  have hu : IsUnit (z • (1 : Matrix d d ℂ) - M) := by
    simpa [resolventSet, Algebra.algebraMap_eq_smul_one] using hres
  have hmul' : (algebraMap ℂ (Matrix d d ℂ) z - M) * resolvent M z = 1 :=
    Ring.mul_inverse_cancel _ hres
  rw [Algebra.algebraMap_eq_smul_one] at hmul'
  calc resolvent M z
      = 1 * resolvent M z := (Matrix.one_mul _).symm
    _ = ((z • (1 : Matrix d d ℂ) - M)⁻¹ * (z • (1 : Matrix d d ℂ) - M)) * resolvent M z := by
          rw [nonsing_inv_mul_of_isUnit hu]
    _ = (z • (1 : Matrix d d ℂ) - M)⁻¹ * ((z • (1 : Matrix d d ℂ) - M) * resolvent M z) := by
          rw [Matrix.mul_assoc]
    _ = (z • (1 : Matrix d d ℂ) - M)⁻¹ := by rw [hmul', Matrix.mul_one]

end LinearAlgebraHelpers

section ShiftedSystem

/-- The Bubnov--Galerkin shifted linear system approximant $\mathbf{x}_m(\sigma)$ always lies in
the search space $\mathrm{span}(\mathbf{V}_m)$ (`main.tex:220`). -/
theorem bubnovGalerkinShiftedSol_mem_range {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (b : EuclideanSpace ℂ N) (σ : ℂ) :
    bubnovGalerkinShiftedSol A V W b σ ∈ LinearMap.range V.toEuclideanLin := by
  rw [bubnovGalerkinShiftedSol_def, Matrix.mul_assoc, toEuclideanLin_mul_apply]
  exact LinearMap.mem_range_self _ _

/-- When $\mathbf{W}_m^* (\sigma I - A) \mathbf{V}_m$ is nonsingular, the residual
$\mathbf{r}_m(\sigma) = \mathbf{b} - (\sigma I - A)\mathbf{x}_m(\sigma)$ satisfies
$\mathbf{W}_m^* \mathbf{r}_m(\sigma) = \mathbf{0}$ (`main.tex:225`--`230`). -/
theorem conjTranspose_toEuclideanLin_bubnovGalerkinShiftedRes {N d : Type*}
    [Fintype N] [DecidableEq N] [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (b : EuclideanSpace ℂ N) (σ : ℂ)
    (hM : IsUnit (Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V)) :
    Wᴴ.toEuclideanLin (bubnovGalerkinShiftedRes A V W b σ) = 0 := by
  rw [bubnovGalerkinShiftedRes_def, bubnovGalerkinShiftedSol_def, map_sub,
    ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
  have hassoc : Wᴴ * (σ • (1 : Matrix N N ℂ) - A) *
      (V * (Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V)⁻¹ * Wᴴ) =
      ((Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V) *
        (Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V)⁻¹) * Wᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, mul_nonsing_inv_of_isUnit hM, Matrix.one_mul, sub_self]

/-- Bubnov--Galerkin Petrov--Galerkin orthogonality: when $\mathbf{W}_m^* (\sigma I - A)
\mathbf{V}_m$ is nonsingular, $\mathbf{r}_m(\sigma) \perp \mathrm{span}(\mathbf{W}_m)$
(`main.tex:224`). -/
theorem bubnovGalerkinShiftedRes_orthog {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (b : EuclideanSpace ℂ N) (σ : ℂ)
    (hM : IsUnit (Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V))
    {w : EuclideanSpace ℂ N} (hw : w ∈ LinearMap.range W.toEuclideanLin) :
    ⟪w, bubnovGalerkinShiftedRes A V W b σ⟫_ℂ = 0 := by
  rcases hw with ⟨y, rfl⟩
  rw [inner_toEuclideanLin_left,
    conjTranspose_toEuclideanLin_bubnovGalerkinShiftedRes A V W b σ hM, inner_zero_right]

/-- Uniqueness of the Bubnov--Galerkin shifted linear system approximant: when
$\mathbf{W}_m^* (\sigma I - A) \mathbf{V}_m$ is nonsingular, $\mathbf{x}_m(\sigma)$ is the
unique vector in $\mathrm{span}(\mathbf{V}_m)$ whose residual is orthogonal to
$\mathrm{span}(\mathbf{W}_m)$. -/
theorem bubnovGalerkinShiftedSol_unique_of_orthog {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (b : EuclideanSpace ℂ N) (σ : ℂ)
    (hM : IsUnit (Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V))
    {x : EuclideanSpace ℂ N} (hx : x ∈ LinearMap.range V.toEuclideanLin)
    (horth : ∀ w ∈ LinearMap.range W.toEuclideanLin,
      ⟪w, b - (σ • (1 : Matrix N N ℂ) - A).toEuclideanLin x⟫_ℂ = 0) :
    x = bubnovGalerkinShiftedSol A V W b σ := by
  rcases hx with ⟨y, rfl⟩
  set r := b - (σ • (1 : Matrix N N ℂ) - A).toEuclideanLin (V.toEuclideanLin y)
  have hWr : Wᴴ.toEuclideanLin r = 0 := by
    have hinner : ⟪Wᴴ.toEuclideanLin r, Wᴴ.toEuclideanLin r⟫_ℂ = 0 := by
      rw [← inner_toEuclideanLin_left]
      exact horth _ (LinearMap.mem_range_self _ _)
    exact inner_self_eq_zero.mp hinner
  have hMy : (Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V).toEuclideanLin y = Wᴴ.toEuclideanLin b := by
    have hsub : Wᴴ.toEuclideanLin b -
        (Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V).toEuclideanLin y = 0 := by
      have hr : Wᴴ.toEuclideanLin r = Wᴴ.toEuclideanLin b -
          (Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V).toEuclideanLin y := by
        dsimp [r]
        rw [map_sub, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc]
      rwa [hr] at hWr
    exact (sub_eq_zero.mp hsub).symm
  have hy : y = ((Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V)⁻¹ * Wᴴ).toEuclideanLin b := by
    calc y
        = ((Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V)⁻¹ *
            (Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V)).toEuclideanLin y := by
            rw [nonsing_inv_mul_of_isUnit hM, toEuclideanLin_one_apply]
      _ = (Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V)⁻¹.toEuclideanLin
            ((Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V).toEuclideanLin y) :=
            toEuclideanLin_mul_apply _ _ y
      _ = (Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V)⁻¹.toEuclideanLin (Wᴴ.toEuclideanLin b) := by
            rw [hMy]
      _ = ((Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V)⁻¹ * Wᴴ).toEuclideanLin b :=
            (toEuclideanLin_mul_apply _ _ b).symm
  rw [hy, ← toEuclideanLin_mul_apply, ← Matrix.mul_assoc, bubnovGalerkinShiftedSol_def]

/-- FOM specialization (`main.tex:234`): when $\mathbf{W}_m = \mathbf{V}_m$ has orthonormal
columns ($\mathbf{V}_m^* \mathbf{V}_m = I$), the projected shifted operator simplifies to
$\mathbf{V}_m^* (\sigma I - A) \mathbf{V}_m = \sigma I - \mathbf{V}_m^* A \mathbf{V}_m$. -/
theorem conjTranspose_mul_shifted_mul_self_of_orthonormal {N d : Type*}
    [Fintype N] [DecidableEq N] [DecidableEq d]
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (hV : Vᴴ * V = 1) (σ : ℂ) :
    Vᴴ * (σ • (1 : Matrix N N ℂ) - A) * V = σ • (1 : Matrix d d ℂ) - Vᴴ * A * V := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV]

/-- GMRES specialization (`main.tex:234`--`235`): for $\mathbf{W}_m = (\sigma I - A)\mathbf{V}_m$
and $\mathbf{x}_m(\sigma) = \mathbf{V}_m \mathbf{y}_m(\sigma)$, orthogonality
$\mathbf{W}_m^* (\mathbf{b} - (\sigma I - A)\mathbf{V}_m \mathbf{y}) = \mathbf{0}$ is
equivalent to the normal equations $\mathbf{W}_m^* \mathbf{W}_m \mathbf{y} =
\mathbf{W}_m^* \mathbf{b}$. -/
theorem gmres_orthog_iff_normal_eq {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (b : EuclideanSpace ℂ N) (σ : ℂ)
    (y : EuclideanSpace ℂ d) :
    let W := (σ • (1 : Matrix N N ℂ) - A) * V
    Wᴴ.toEuclideanLin (b - (σ • (1 : Matrix N N ℂ) - A).toEuclideanLin (V.toEuclideanLin y)) =
        0 ↔
      (Wᴴ * W).toEuclideanLin y = Wᴴ.toEuclideanLin b := by
  intro W
  rw [← toEuclideanLin_mul_apply]
  change Wᴴ.toEuclideanLin (b - W.toEuclideanLin y) = 0 ↔
    (Wᴴ * W).toEuclideanLin y = Wᴴ.toEuclideanLin b
  rw [map_sub, ← toEuclideanLin_mul_apply, sub_eq_zero, eq_comm]

/-- GMRES least-squares characterization (`main.tex:234`--`235`): for $\mathbf{W}_m =
(\sigma I - A)\mathbf{V}_m$, the normal equations $\mathbf{W}_m^* \mathbf{W}_m \mathbf{y} =
\mathbf{W}_m^* \mathbf{b}$ hold if and only if $\mathbf{y}$ minimizes
$\|\mathbf{b} - (\sigma I - A)\mathbf{V}_m \mathbf{y}\|_2^2$ over all $\mathbf{y}$. -/
theorem gmres_normal_eq_iff_isMin_norm_sq {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V : Matrix N d ℂ) (b : EuclideanSpace ℂ N) (σ : ℂ)
    (y : EuclideanSpace ℂ d) :
    let W := (σ • (1 : Matrix N N ℂ) - A) * V
    (Wᴴ * W).toEuclideanLin y = Wᴴ.toEuclideanLin b ↔
      ∀ z : EuclideanSpace ℂ d,
        ‖b - (σ • (1 : Matrix N N ℂ) - A).toEuclideanLin (V.toEuclideanLin y)‖ ^ 2 ≤
          ‖b - (σ • (1 : Matrix N N ℂ) - A).toEuclideanLin (V.toEuclideanLin z)‖ ^ 2 := by
  intro W
  have hrew : ∀ z : EuclideanSpace ℂ d,
      b - (σ • (1 : Matrix N N ℂ) - A).toEuclideanLin (V.toEuclideanLin z) =
        b - W.toEuclideanLin z := fun z ↦ by
    rw [← toEuclideanLin_mul_apply]
  simp_rw [hrew]
  set r := b - W.toEuclideanLin y
  constructor
  · intro hnorm z
    have hWr : Wᴴ.toEuclideanLin r = 0 := by
      dsimp [r]
      rw [map_sub, ← toEuclideanLin_mul_apply, hnorm, sub_self]
    have hsplit : b - W.toEuclideanLin z = r + W.toEuclideanLin (y - z) := by
      dsimp [r]
      rw [map_sub]
      abel
    have horth : ⟪r, W.toEuclideanLin (y - z)⟫_ℂ = 0 := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hWr, inner_zero_left]
    rw [hsplit, norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro hmin
    set w := Wᴴ.toEuclideanLin r
    have hw_zero : ∀ t : ℝ, 0 ≤ -2 * t * ‖w‖ ^ 2 + t ^ 2 * ‖W.toEuclideanLin w‖ ^ 2 := by
      intro t
      have hle := hmin (y + (t : ℂ) • w)
      have hsplit : b - W.toEuclideanLin (y + (t : ℂ) • w) =
          r + (-(t : ℂ)) • W.toEuclideanLin w := by
        dsimp [r]
        rw [map_add, W.toEuclideanLin.map_smul_of_tower, neg_smul]
        abel
      have hinner : RCLike.re ⟪r, (-(t : ℂ)) • W.toEuclideanLin w⟫_ℂ = -t * ‖w‖ ^ 2 := by
        rw [inner_smul_right, inner_toEuclideanLin_right, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal]
        have hcast : -(t : ℂ) * (‖Wᴴ.toEuclideanLin r‖ : ℂ) ^ 2 = ((-t * ‖w‖ ^ 2 : ℝ) : ℂ) := by
          dsimp [w]
          push_cast
          ring
        rw [hcast, RCLike.re_to_complex, Complex.ofReal_re]
      rw [hsplit, norm_add_sq (𝕜 := ℂ), hinner, norm_smul, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs] at hle
      linarith
    have hw : w = 0 := by
      by_cases hWw : ‖W.toEuclideanLin w‖ = 0
      · have h1 := hw_zero 1
        rw [hWw] at h1
        norm_num at h1
        exact norm_le_zero_iff.mp (by nlinarith [sq_nonneg ‖w‖])
      · have hpos : 0 < ‖W.toEuclideanLin w‖ ^ 2 := sq_pos_of_ne_zero hWw
        have ht := hw_zero (‖w‖ ^ 2 / ‖W.toEuclideanLin w‖ ^ 2)
        have hcalc : -2 * (‖w‖ ^ 2 / ‖W.toEuclideanLin w‖ ^ 2) * ‖w‖ ^ 2 +
            (‖w‖ ^ 2 / ‖W.toEuclideanLin w‖ ^ 2) ^ 2 * ‖W.toEuclideanLin w‖ ^ 2 =
            -(‖w‖ ^ 4 / ‖W.toEuclideanLin w‖ ^ 2) := by
          field_simp [hpos.ne']
          ring
        rw [hcalc] at ht
        have h4 : ‖w‖ ^ 4 ≤ 0 := (div_nonpos_iff.mp (by linarith)).resolve_left
          (fun h ↦ by linarith) |>.1
        have hsq : ‖w‖ ^ 2 = 0 := by nlinarith [sq_nonneg (‖w‖ ^ 2)]
        exact norm_le_zero_iff.mp (by nlinarith [sq_nonneg ‖w‖])
    have hWr : Wᴴ.toEuclideanLin r = 0 := hw
    dsimp [r] at hWr
    rw [map_sub, ← toEuclideanLin_mul_apply, sub_eq_zero, eq_comm] at hWr
    exact hWr

/-- First resolvent rewriting of the Bubnov--Galerkin shifted approximant (`main.tex:243`):
when $\mathbf{W}_m^* \mathbf{V}_m$ is nonsingular,
$\mathbf{x}_m(\sigma) = \mathbf{V}_m (\mathbf{W}_m^* \mathbf{V}_m)^{-1}
[\sigma I - \mathbf{W}_m^* A \mathbf{V}_m (\mathbf{W}_m^* \mathbf{V}_m)^{-1}]^{-1}
\mathbf{W}_m^* \mathbf{b}$. -/
theorem bubnovGalerkinShiftedSol_eq_resolvent {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (b : EuclideanSpace ℂ N) (σ : ℂ)
    (hWV : IsUnit (Wᴴ * V)) :
    bubnovGalerkinShiftedSol A V W b σ =
      (V * (Wᴴ * V)⁻¹ * (σ • (1 : Matrix d d ℂ) - Wᴴ * A * V * (Wᴴ * V)⁻¹)⁻¹ *
        Wᴴ).toEuclideanLin b := by
  have hfac : Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V =
      (σ • (1 : Matrix d d ℂ) - Wᴴ * A * V * (Wᴴ * V)⁻¹) * (Wᴴ * V) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc (Wᴴ * A * V),
      nonsing_inv_mul_of_isUnit hWV, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.mul_one, ← Matrix.smul_mul]
  rw [bubnovGalerkinShiftedSol_def, hfac, mul_inv_of_isUnit_right _ hWV]
  simp only [Matrix.mul_assoc]

/-- Second resolvent rewriting of the Bubnov--Galerkin shifted approximant
(`eq:second_solution_approximation`, `main.tex:246`--`248`): when $\mathbf{W}_m^* \mathbf{V}_m$
is nonsingular,
$\mathbf{x}_m(\sigma) = \mathbf{V}_m [\sigma I - (\mathbf{W}_m^* \mathbf{V}_m)^{-1}
\mathbf{W}_m^* A \mathbf{V}_m]^{-1} (\mathbf{W}_m^* \mathbf{V}_m)^{-1}
\mathbf{W}_m^* \mathbf{b}$. -/
theorem bubnovGalerkinShiftedSol_eq_reduced_resolvent {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (b : EuclideanSpace ℂ N) (σ : ℂ)
    (hWV : IsUnit (Wᴴ * V)) :
    bubnovGalerkinShiftedSol A V W b σ =
      (V * (σ • (1 : Matrix d d ℂ) - bubnovGalerkinReduced A V W)⁻¹ * (Wᴴ * V)⁻¹ *
        Wᴴ).toEuclideanLin b := by
  have hfac : Wᴴ * (σ • (1 : Matrix N N ℂ) - A) * V =
      (Wᴴ * V) * (σ • (1 : Matrix d d ℂ) - bubnovGalerkinReduced A V W) := by
    rw [bubnovGalerkinReduced_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    simp only [← Matrix.mul_assoc]
    rw [mul_nonsing_inv_of_isUnit hWV, Matrix.one_mul]
  rw [bubnovGalerkinShiftedSol_def, hfac, mul_inv_of_isUnit_left hWV]
  simp only [Matrix.mul_assoc]

end ShiftedSystem

section ClosedFormAndProjector

/-- Cauchy contour integral representation of the closed-form Bubnov--Galerkin approximant
(`eq:fm`, `main.tex:250`--`256`): integrating $\mathbf{x}_m(\sigma)$ against $f(\sigma)$ along
any admissible cycle $\Gamma$ around the spectrum of the reduced matrix yields
$\mathbf{f}_m$. -/
theorem bubnovGalerkinApprox_eq_integral {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (b : EuclideanSpace ℂ N)
    (hWV : IsUnit (Wᴴ * V))
    (hspec : spectrum ℂ (bubnovGalerkinReduced A V W) ⊆ U)
    (Γ : Cycle) (hΓ : Γ.IsIn ((U : Set ℂ) \ spectrum ℂ (bubnovGalerkinReduced A V W)))
    (hn : Γ.IsNullHomologous (U : Set ℂ))
    (hw : ∀ z ∈ spectrum ℂ (bubnovGalerkinReduced A V W), Cycle.windingNumber z Γ = 1) :
    bubnovGalerkinApprox U f A V W b hspec =
      (2 * π * I)⁻¹ •
        Cycle.integral (fun σ ↦ extend f σ • bubnovGalerkinShiftedSol A V W b σ) Γ := by
  open scoped Matrix.Norms.L2Operator in
  set M := bubnovGalerkinReduced A V W
  let L : Matrix d d ℂ →L[ℂ] EuclideanSpace ℂ N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ (V * X * (Wᴴ * V)⁻¹ * Wᴴ).toEuclideanLin b
        map_add' := fun X Y ↦ by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, map_add, LinearMap.add_apply]
        map_smul' := fun c X ↦ by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, map_smul, LinearMap.smul_apply,
            RingHom.id_apply] }
  have hcont : ContinuousOn (fun σ ↦ extend f σ • resolvent M σ) (Cycle.trace Γ) :=
    ((differentiableOn_extend f).continuousOn.mono
      (fun _ hz ↦ (Cycle.isIn_iff.mp hΓ hz).1)).smul
      (Cycle.continuousOn_resolvent
        (Cycle.isIn_iff.mpr fun _ hz ↦ spectrum.notMem_iff.mp (Cycle.isIn_iff.mp hΓ hz).2))
  have hcomm : L (Cycle.integral (fun σ ↦ extend f σ • resolvent M σ) Γ) =
      Cycle.integral (fun σ ↦ L (extend f σ • resolvent M σ)) Γ :=
    (Cycle.integral_comp_comm
      (fun γ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ) L).symm
  have hcongr : Cycle.integral (fun σ ↦ L (extend f σ • resolvent M σ)) Γ =
      Cycle.integral (fun σ ↦ extend f σ • bubnovGalerkinShiftedSol A V W b σ) Γ := by
    apply Cycle.integral_congr
    intro σ hσ
    dsimp only
    have hnotmem : σ ∉ spectrum ℂ M := (Cycle.isIn_iff.mp hΓ hσ).2
    rw [map_smul]
    congr 1
    change (V * resolvent M σ * (Wᴴ * V)⁻¹ * Wᴴ).toEuclideanLin b =
      bubnovGalerkinShiftedSol A V W b σ
    rw [resolvent_matrix_eq_inv_of_notMem_spectrum M hnotmem,
      bubnovGalerkinShiftedSol_eq_reduced_resolvent A V W b σ hWV]
  rw [bubnovGalerkinApprox_def]
  change L (holoMatrixFun U f M hspec) =
    (2 * π * I)⁻¹ • Cycle.integral (fun σ ↦ extend f σ • bubnovGalerkinShiftedSol A V W b σ) Γ
  rw [holoMatrixFun_eq_integral U f M hspec Γ hΓ hn hw, map_smul, hcomm, hcongr]

/-- Contour integral equivalence along a cycle $\Gamma$ encircling both $\mathrm{spec}(A)$ and
$\mathrm{spec}((\mathbf{W}_m^* \mathbf{V}_m)^{-1} \mathbf{W}_m^* A \mathbf{V}_m)$
(`main.tex:250`--`256`). -/
theorem bubnovGalerkinApprox_eq_integral_of_union {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (b : EuclideanSpace ℂ N)
    (hWV : IsUnit (Wᴴ * V))
    (hspec : spectrum ℂ (bubnovGalerkinReduced A V W) ⊆ U)
    (Γ : Cycle)
    (hΓ : Γ.IsIn ((U : Set ℂ) \ (spectrum ℂ A ∪ spectrum ℂ (bubnovGalerkinReduced A V W))))
    (hn : Γ.IsNullHomologous (U : Set ℂ))
    (hw : ∀ z ∈ spectrum ℂ A ∪ spectrum ℂ (bubnovGalerkinReduced A V W),
      Cycle.windingNumber z Γ = 1) :
    bubnovGalerkinApprox U f A V W b hspec =
      (2 * π * I)⁻¹ •
        Cycle.integral (fun σ ↦ extend f σ • bubnovGalerkinShiftedSol A V W b σ) Γ := by
  have hΓ' : Γ.IsIn ((U : Set ℂ) \ spectrum ℂ (bubnovGalerkinReduced A V W)) :=
    Cycle.isIn_iff.mpr fun z hz ↦
      ⟨(Cycle.isIn_iff.mp hΓ hz).1, fun h ↦ (Cycle.isIn_iff.mp hΓ hz).2 (Or.inr h)⟩
  exact bubnovGalerkinApprox_eq_integral U f A V W b hWV hspec Γ hΓ' hn
    (fun z hz ↦ hw z (Or.inr hz))

/-- Idempotence $P^2 = P$ of the oblique projector
$P = \mathbf{V}_m (\mathbf{W}_m^* \mathbf{V}_m)^{-1} \mathbf{W}_m^*$ (`main.tex:257`). -/
theorem obliqueProjector_mul_self {N d : Type*} [Fintype N] [Fintype d] [DecidableEq d]
    (V W : Matrix N d ℂ) (hWV : IsUnit (Wᴴ * V)) :
    obliqueProjector V W * obliqueProjector V W = obliqueProjector V W := by
  rw [obliqueProjector_def]
  calc (V * (Wᴴ * V)⁻¹ * Wᴴ) * (V * (Wᴴ * V)⁻¹ * Wᴴ)
      = V * ((Wᴴ * V)⁻¹ * (Wᴴ * V)) * (Wᴴ * V)⁻¹ * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = V * (Wᴴ * V)⁻¹ * Wᴴ := by rw [nonsing_inv_mul_of_isUnit hWV, Matrix.mul_one]

/-- Right action $P \mathbf{V}_m = \mathbf{V}_m$ of the oblique projector (`main.tex:257`). -/
theorem obliqueProjector_mul_left {N d : Type*} [Fintype N] [Fintype d] [DecidableEq d]
    (V W : Matrix N d ℂ) (hWV : IsUnit (Wᴴ * V)) :
    obliqueProjector V W * V = V := by
  rw [obliqueProjector_def]
  calc V * (Wᴴ * V)⁻¹ * Wᴴ * V
      = V * ((Wᴴ * V)⁻¹ * (Wᴴ * V)) := by simp only [Matrix.mul_assoc]
    _ = V := by rw [nonsing_inv_mul_of_isUnit hWV, Matrix.mul_one]

/-- The oblique projector fixes every vector in $\mathrm{span}(\mathbf{V}_m)$ (`main.tex:257`). -/
theorem obliqueProjector_apply_of_mem_range {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (V W : Matrix N d ℂ) (hWV : IsUnit (Wᴴ * V))
    {v : EuclideanSpace ℂ N} (hv : v ∈ LinearMap.range V.toEuclideanLin) :
    (obliqueProjector V W).toEuclideanLin v = v := by
  rcases hv with ⟨y, rfl⟩
  rw [← toEuclideanLin_mul_apply, obliqueProjector_mul_left V W hWV]

/-- The range of the oblique projector equals $\mathrm{span}(\mathbf{V}_m)$ (`main.tex:257`). -/
theorem range_obliqueProjector_toEuclideanLin {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (V W : Matrix N d ℂ) (hWV : IsUnit (Wᴴ * V)) :
    LinearMap.range (obliqueProjector V W).toEuclideanLin = LinearMap.range V.toEuclideanLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [obliqueProjector_def, Matrix.mul_assoc, toEuclideanLin_mul_apply]
    exact LinearMap.mem_range_self _ _
  · intro v hv
    exact ⟨v, obliqueProjector_apply_of_mem_range V W hWV hv⟩

/-- Left action $\mathbf{W}_m^* P = \mathbf{W}_m^*$ of the oblique projector (`main.tex:257`). -/
theorem conjTranspose_mul_obliqueProjector {N d : Type*} [Fintype N] [Fintype d] [DecidableEq d]
    (V W : Matrix N d ℂ) (hWV : IsUnit (Wᴴ * V)) :
    Wᴴ * obliqueProjector V W = Wᴴ := by
  rw [obliqueProjector_def]
  calc Wᴴ * (V * (Wᴴ * V)⁻¹ * Wᴴ)
      = ((Wᴴ * V) * (Wᴴ * V)⁻¹) * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = Wᴴ := by rw [mul_nonsing_inv_of_isUnit hWV, Matrix.one_mul]

/-- Kernel characterization $P \mathbf{x} = \mathbf{0} \iff \mathbf{W}_m^* \mathbf{x} =
\mathbf{0}$ (`main.tex:257`). -/
theorem obliqueProjector_toEuclideanLin_eq_zero_iff {N d : Type*}
    [Fintype N] [DecidableEq N] [Fintype d] [DecidableEq d]
    (V W : Matrix N d ℂ) (hWV : IsUnit (Wᴴ * V)) (x : EuclideanSpace ℂ N) :
    (obliqueProjector V W).toEuclideanLin x = 0 ↔ Wᴴ.toEuclideanLin x = 0 := by
  constructor
  · intro hx
    calc Wᴴ.toEuclideanLin x
        = (Wᴴ * obliqueProjector V W).toEuclideanLin x := by
            rw [conjTranspose_mul_obliqueProjector V W hWV]
      _ = Wᴴ.toEuclideanLin ((obliqueProjector V W).toEuclideanLin x) :=
            toEuclideanLin_mul_apply _ _ x
      _ = 0 := by rw [hx, map_zero]
  · intro hx
    rw [obliqueProjector_def, toEuclideanLin_mul_apply, hx, map_zero]

/-- The kernel of the oblique projector equals $\mathrm{span}(\mathbf{W}_m)^{\perp}$
(`main.tex:257`). -/
theorem ker_obliqueProjector_toEuclideanLin {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (V W : Matrix N d ℂ) (hWV : IsUnit (Wᴴ * V)) :
    LinearMap.ker (obliqueProjector V W).toEuclideanLin = LinearMap.ker Wᴴ.toEuclideanLin := by
  ext x
  simp only [LinearMap.mem_ker]
  exact obliqueProjector_toEuclideanLin_eq_zero_iff V W hWV x

/-- If $\mathrm{span}(\mathbf{V}_m)$ is $A$-invariant ($A \mathbf{V}_m = \mathbf{V}_m B$) and
$\mathbf{W}_m^* \mathbf{V}_m$ is nonsingular, the Bubnov--Galerkin reduced matrix equals $B$. -/
theorem bubnovGalerkinReduced_eq_of_mul_eq {N d : Type*} [Fintype N] [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (B : Matrix d d ℂ)
    (hWV : IsUnit (Wᴴ * V)) (hinv : A * V = V * B) :
    bubnovGalerkinReduced A V W = B := by
  rw [bubnovGalerkinReduced_def]
  calc (Wᴴ * V)⁻¹ * Wᴴ * A * V
      = (Wᴴ * V)⁻¹ * Wᴴ * (A * V) := by simp only [Matrix.mul_assoc]
    _ = ((Wᴴ * V)⁻¹ * (Wᴴ * V)) * B := by rw [hinv]; simp only [Matrix.mul_assoc]
    _ = B := by rw [nonsing_inv_mul_of_isUnit hWV, Matrix.one_mul]

/-- Exactness on $A$-invariant subspaces: if $A \mathbf{V}_m = \mathbf{V}_m B$ and
$\mathbf{b} \in \mathrm{span}(\mathbf{V}_m)$, then the Bubnov--Galerkin approximant recovers
$f(A)\mathbf{b}$ identically. -/
theorem bubnovGalerkinApprox_exact_of_invariant {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) (B : Matrix d d ℂ) (b : EuclideanSpace ℂ N)
    (hWV : IsUnit (Wᴴ * V)) (hinv : A * V = V * B)
    (hb : b ∈ LinearMap.range V.toEuclideanLin)
    (hA : spectrum ℂ A ⊆ U)
    (hspec : spectrum ℂ (bubnovGalerkinReduced A V W) ⊆ U) :
    bubnovGalerkinApprox U f A V W b hspec = (holoMatrixFun U f A hA).toEuclideanLin b := by
  have hred : bubnovGalerkinReduced A V W = B :=
    bubnovGalerkinReduced_eq_of_mul_eq A V W B hWV hinv
  have hB : spectrum ℂ B ⊆ U := by rwa [← hred]
  have hint : holoMatrixFun U f A hA * V = V * holoMatrixFun U f B hB :=
    holoMatrixFun_intertwine U f hA hB hinv
  rcases hb with ⟨y, rfl⟩
  rw [bubnovGalerkinApprox_def]
  have hcongr : holoMatrixFun U f (bubnovGalerkinReduced A V W) hspec = holoMatrixFun U f B hB :=
    holoMatrixFun_congr_matrix U f hred hspec hB
  rw [hcongr]
  calc (V * holoMatrixFun U f B hB * (Wᴴ * V)⁻¹ * Wᴴ).toEuclideanLin (V.toEuclideanLin y)
      = (V * holoMatrixFun U f B hB * ((Wᴴ * V)⁻¹ * (Wᴴ * V))).toEuclideanLin y := by
          rw [← toEuclideanLin_mul_apply]; simp only [Matrix.mul_assoc]
    _ = (V * holoMatrixFun U f B hB).toEuclideanLin y := by
          rw [nonsing_inv_mul_of_isUnit hWV, Matrix.mul_one]
    _ = (holoMatrixFun U f A hA * V).toEuclideanLin y := by rw [hint]
    _ = (holoMatrixFun U f A hA).toEuclideanLin (V.toEuclideanLin y) :=
          toEuclideanLin_mul_apply _ _ y

/-- Basis-change invariance of the oblique projector under invertible right multiplications
$\mathbf{V}_m \mapsto \mathbf{V}_m T_V$ and $\mathbf{W}_m \mapsto \mathbf{W}_m T_W$. -/
theorem obliqueProjector_basis_change {N d : Type*} [Fintype N] [Fintype d] [DecidableEq d]
    (V W : Matrix N d ℂ) {T_V T_W : Matrix d d ℂ}
    (hTV : IsUnit T_V) (hTW : IsUnit T_W) :
    obliqueProjector (V * T_V) (W * T_W) = obliqueProjector V W := by
  have hTW' : IsUnit T_Wᴴ := isUnit_conjTranspose_of_isUnit hTW
  have hG : (W * T_W)ᴴ * (V * T_V) = T_Wᴴ * (Wᴴ * V) * T_V := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [obliqueProjector_def, obliqueProjector_def, hG,
    mul_inv_of_isUnit_right _ hTV, mul_inv_of_isUnit_left hTW', Matrix.conjTranspose_mul]
  calc V * T_V * (T_V⁻¹ * ((Wᴴ * V)⁻¹ * T_Wᴴ⁻¹)) * (T_Wᴴ * Wᴴ)
      = V * (T_V * T_V⁻¹) * (Wᴴ * V)⁻¹ * (T_Wᴴ⁻¹ * T_Wᴴ) * Wᴴ := by
          simp only [Matrix.mul_assoc]
    _ = V * (Wᴴ * V)⁻¹ * Wᴴ := by
          rw [mul_nonsing_inv_of_isUnit hTV, nonsing_inv_mul_of_isUnit hTW',
            Matrix.mul_one, Matrix.mul_one]

/-- Basis-change similarity of the Bubnov--Galerkin reduced matrix under invertible right
multiplications $\mathbf{V}_m \mapsto \mathbf{V}_m T_V$ and
$\mathbf{W}_m \mapsto \mathbf{W}_m T_W$. -/
theorem bubnovGalerkinReduced_basis_change {N d : Type*} [Fintype N] [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) {T_V T_W : Matrix d d ℂ}
    (hTV : IsUnit T_V) (hTW : IsUnit T_W) :
    bubnovGalerkinReduced A (V * T_V) (W * T_W) = T_V⁻¹ * bubnovGalerkinReduced A V W * T_V := by
  have hTW' : IsUnit T_Wᴴ := isUnit_conjTranspose_of_isUnit hTW
  have hG : (W * T_W)ᴴ * (V * T_V) = T_Wᴴ * (Wᴴ * V) * T_V := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [bubnovGalerkinReduced_def, bubnovGalerkinReduced_def, hG,
    mul_inv_of_isUnit_right _ hTV, mul_inv_of_isUnit_left hTW', Matrix.conjTranspose_mul]
  calc T_V⁻¹ * ((Wᴴ * V)⁻¹ * T_Wᴴ⁻¹) * (T_Wᴴ * Wᴴ) * A * (V * T_V)
      = T_V⁻¹ * (Wᴴ * V)⁻¹ * (T_Wᴴ⁻¹ * T_Wᴴ) * Wᴴ * A * V * T_V := by
          simp only [Matrix.mul_assoc]
    _ = T_V⁻¹ * (Wᴴ * V)⁻¹ * Wᴴ * A * V * T_V := by
          rw [nonsing_inv_mul_of_isUnit hTW', Matrix.mul_one]
    _ = T_V⁻¹ * ((Wᴴ * V)⁻¹ * Wᴴ * A * V) * T_V := by
          simp only [Matrix.mul_assoc]

/-- Basis-change invariance of `bubnovGalerkinApprox` (`main.tex:254`): replacing
$(\mathbf{V}_m, \mathbf{W}_m)$ by $(\mathbf{V}_m T_V, \mathbf{W}_m T_W)$ with invertible
$T_V, T_W$ leaves $\mathbf{f}_m$ unchanged. -/
theorem bubnovGalerkinApprox_basis_change {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V W : Matrix N d ℂ) {T_V T_W : Matrix d d ℂ}
    (b : EuclideanSpace ℂ N)
    (hTV : IsUnit T_V) (hTW : IsUnit T_W)
    (hspec : spectrum ℂ (bubnovGalerkinReduced A V W) ⊆ U) :
    have hred := bubnovGalerkinReduced_basis_change A V W hTV hTW
    have hspec' : spectrum ℂ (bubnovGalerkinReduced A (V * T_V) (W * T_W)) ⊆ U := by
      rwa [hred, spectrum_inv_mul_mul_eq _ hTV]
    bubnovGalerkinApprox U f A (V * T_V) (W * T_W) b hspec' =
      bubnovGalerkinApprox U f A V W b hspec := by
  intro hred hspec'
  have hTW' : IsUnit T_Wᴴ := isUnit_conjTranspose_of_isUnit hTW
  have hG : (W * T_W)ᴴ * (V * T_V) = T_Wᴴ * (Wᴴ * V) * T_V := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hspec_conj : spectrum ℂ (T_V⁻¹ * bubnovGalerkinReduced A V W * T_V) ⊆ U := by
    rwa [spectrum_inv_mul_mul_eq _ hTV]
  have hholo : holoMatrixFun U f (bubnovGalerkinReduced A (V * T_V) (W * T_W)) hspec' =
      T_V⁻¹ * holoMatrixFun U f (bubnovGalerkinReduced A V W) hspec * T_V := by
    rw [holoMatrixFun_congr_matrix U f hred hspec' hspec_conj,
      holoMatrixFun_conj U f (bubnovGalerkinReduced A V W) hTV hspec hspec_conj]
  rw [bubnovGalerkinApprox_def, bubnovGalerkinApprox_def, hholo, hG,
    mul_inv_of_isUnit_right _ hTV, mul_inv_of_isUnit_left hTW', Matrix.conjTranspose_mul]
  congr 2
  calc V * T_V * (T_V⁻¹ * holoMatrixFun U f (bubnovGalerkinReduced A V W) hspec * T_V) *
        (T_V⁻¹ * ((Wᴴ * V)⁻¹ * T_Wᴴ⁻¹)) * (T_Wᴴ * Wᴴ)
      = V * (T_V * T_V⁻¹) * holoMatrixFun U f (bubnovGalerkinReduced A V W) hspec *
          (T_V * T_V⁻¹) * (Wᴴ * V)⁻¹ * (T_Wᴴ⁻¹ * T_Wᴴ) * Wᴴ := by
          simp only [Matrix.mul_assoc]
    _ = V * holoMatrixFun U f (bubnovGalerkinReduced A V W) hspec * (Wᴴ * V)⁻¹ * Wᴴ := by
          rw [mul_nonsing_inv_of_isUnit hTV, nonsing_inv_mul_of_isUnit hTW',
            Matrix.mul_one, Matrix.mul_one, Matrix.mul_one]

end ClosedFormAndProjector

section AugmentedFOMAndBlockArnoldi

/-- When $\mathbf{V}_m$ has linearly independent columns (`Function.Injective V.mulVec`), the
Bubnov--Galerkin reduced matrix with $\mathbf{W}_m = \mathbf{V}_m$ equals
$\mathbf{V}_m^\dagger A \mathbf{V}_m$ (`main.tex:271`). -/
theorem bubnovGalerkinReduced_self_eq_pinv_mul {N d : Type*} [Fintype N]
    [Fintype d] [DecidableEq d]
    (A : Matrix N N ℂ) {V : Matrix N d ℂ} (hV : Function.Injective V.mulVec) :
    bubnovGalerkinReduced A V V = V.pinv * A * V := by
  rw [bubnovGalerkinReduced_def, Matrix.pinv_eq_of_mulVec_injective hV]

/-- Closed-form augmented FOM equivalence (`eq:afom2`, `main.tex:271`--`276`): when
$\mathbf{V}_m = \mathbf{W}_m$ has linearly independent columns, `bubnovGalerkinApprox` reduces to
`augmentedFOMApprox`. -/
theorem bubnovGalerkinApprox_self_eq_augmentedFOMApprox {N d : Type*}
    [Fintype N] [DecidableEq N] [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) {V : Matrix N d ℂ} (hV : Function.Injective V.mulVec)
    (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ (bubnovGalerkinReduced A V V) ⊆ U) :
    have hspec' : spectrum ℂ (V.pinv * A * V) ⊆ U := by
      rwa [← bubnovGalerkinReduced_self_eq_pinv_mul A hV]
    bubnovGalerkinApprox U f A V V b hspec = augmentedFOMApprox U f A V b hspec' := by
  intro hspec'
  have hred := bubnovGalerkinReduced_self_eq_pinv_mul A hV
  rw [bubnovGalerkinApprox_def, augmentedFOMApprox_def,
    holoMatrixFun_congr_matrix U f hred hspec hspec',
    Matrix.mul_assoc (V * holoMatrixFun U f (V.pinv * A * V) hspec') (Vᴴ * V)⁻¹ Vᴴ,
    ← Matrix.pinv_eq_of_mulVec_injective hV]

/-- Basis-change invariance of `augmentedFOMApprox`: if $\mathbf{V}_m$ has linearly independent
columns and $T$ is invertible, replacing $\mathbf{V}_m$ by $\mathbf{V}_m T$ leaves
`augmentedFOMApprox` invariant. -/
theorem augmentedFOMApprox_right_mul_unit {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) {V : Matrix N d ℂ} (hV : Function.Injective V.mulVec)
    {T : Matrix d d ℂ} (hT : IsUnit T) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ (V.pinv * A * V) ⊆ U) :
    have hVT : Function.Injective (V * T).mulVec := by
      intro x y hxy
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
      exact (Matrix.mulVec_injective_iff_isUnit.mpr hT) (hV hxy)
    have hspec' : spectrum ℂ ((V * T).pinv * A * (V * T)) ⊆ U := by
      rw [← bubnovGalerkinReduced_self_eq_pinv_mul A hVT,
        bubnovGalerkinReduced_basis_change A V V hT hT,
        spectrum_inv_mul_mul_eq _ hT, bubnovGalerkinReduced_self_eq_pinv_mul A hV]
      exact hspec
    augmentedFOMApprox U f A (V * T) b hspec' = augmentedFOMApprox U f A V b hspec := by
  intro hVT hspec'
  have hspec_bg : spectrum ℂ (bubnovGalerkinReduced A V V) ⊆ U := by
    rwa [bubnovGalerkinReduced_self_eq_pinv_mul A hV]
  have hspec'_bg : spectrum ℂ (bubnovGalerkinReduced A (V * T) (V * T)) ⊆ U := by
    rwa [bubnovGalerkinReduced_self_eq_pinv_mul A hVT]
  rw [← bubnovGalerkinApprox_self_eq_augmentedFOMApprox U f A hVT b hspec'_bg,
    ← bubnovGalerkinApprox_self_eq_augmentedFOMApprox U f A hV b hspec_bg]
  exact bubnovGalerkinApprox_basis_change U f A V V b hT hT hspec_bg

/-- Orthonormalization evaluation of `augmentedFOMApprox` (`main.tex:280`): if
$\mathbf{V}_m = Q R$ with $Q^* Q = I$ and $R$ nonsingular (`qr_econ`), then
$\mathbf{f}_m = Q f(Q^* A Q) Q^* \mathbf{b}$. -/
theorem augmentedFOMApprox_eq_orthonormal {N d : Type*} [Fintype N] [DecidableEq N]
    [Fintype d] [DecidableEq d]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    (A : Matrix N N ℂ) (V Q : Matrix N d ℂ) (R : Matrix d d ℂ) (b : EuclideanSpace ℂ N)
    (hQR : V = Q * R) (hQ : Qᴴ * Q = 1) (hR : IsUnit R)
    (hspec : spectrum ℂ (V.pinv * A * V) ⊆ U) :
    have hQspec : spectrum ℂ (Qᴴ * A * Q) ⊆ U := by
      have hQinj : Function.Injective Q.mulVec := by
        intro x y hxy
        have h := congr_arg (Qᴴ *ᵥ ·) hxy
        simpa only [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] using h
      have hQpinv : Q.pinv = Qᴴ := by
        rw [Matrix.pinv_eq_of_mulVec_injective hQinj, hQ, inv_one, Matrix.one_mul]
      have hVinj : Function.Injective V.mulVec := by
        rw [hQR]
        intro x y hxy
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
        exact (Matrix.mulVec_injective_iff_isUnit.mpr hR) (hQinj hxy)
      have hred : bubnovGalerkinReduced A V V = R⁻¹ * (Qᴴ * A * Q) * R := by
        rw [hQR, bubnovGalerkinReduced_basis_change A Q Q hR hR,
          bubnovGalerkinReduced_self_eq_pinv_mul A hQinj, hQpinv]
      have hspec1 : spectrum ℂ (bubnovGalerkinReduced A V V) ⊆ U := by
        rwa [bubnovGalerkinReduced_self_eq_pinv_mul A hVinj]
      rwa [hred, spectrum_inv_mul_mul_eq _ hR] at hspec1
    augmentedFOMApprox U f A V b hspec =
      (Q * holoMatrixFun U f (Qᴴ * A * Q) hQspec * Qᴴ).toEuclideanLin b := by
  intro hQspec
  have hQinj : Function.Injective Q.mulVec := by
    intro x y hxy
    have h := congr_arg (Qᴴ *ᵥ ·) hxy
    simpa only [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] using h
  have hQpinv : Q.pinv = Qᴴ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hQinj, hQ, inv_one, Matrix.one_mul]
  have hQspec_pinv : spectrum ℂ (Q.pinv * A * Q) ⊆ U := by rwa [hQpinv]
  subst hQR
  have h1 : augmentedFOMApprox U f A (Q * R) b hspec =
      augmentedFOMApprox U f A Q b hQspec_pinv :=
    augmentedFOMApprox_right_mul_unit U f A hQinj hR b hQspec_pinv
  have hfun : holoMatrixFun U f (Q.pinv * A * Q) hQspec_pinv =
      holoMatrixFun U f (Qᴴ * A * Q) hQspec :=
    holoMatrixFun_congr_matrix U f (by rw [hQpinv]) hQspec_pinv hQspec
  rw [h1, augmentedFOMApprox_def, hfun, hQpinv]

/-- Existence of a thin QR factorization (`qr_econ`, `main.tex:280`): any complex matrix
$V \in \mathbb{C}^{N \times d}$ with linearly independent columns factors as $V = Q R$ with
$Q^* Q = I_d$ and invertible $R \in \mathbb{C}^{d \times d}$. -/
theorem exists_thin_qr_of_mulVec_injective {N d : Type*} [Fintype N]
    [Fintype d] [DecidableEq d]
    (V : Matrix N d ℂ) (hV : Function.Injective V.mulVec) :
    ∃ (Q : Matrix N d ℂ) (R : Matrix d d ℂ),
      V = Q * R ∧ Qᴴ * Q = 1 ∧ IsUnit R := by
  let E := LinearMap.range V.toEuclideanLin
  have hVlin : Function.Injective V.toEuclideanLin := by
    intro x y hxy
    apply WithLp.ofLp_injective 2
    exact hV (congr_arg (WithLp.ofLp (p := 2)) hxy)
  let eEquiv : EuclideanSpace ℂ d ≃ₗ[ℂ] E := LinearEquiv.ofInjective V.toEuclideanLin hVlin
  have hfinrank : Module.finrank ℂ E = Fintype.card d := by
    rw [← eEquiv.finrank_eq, finrank_euclideanSpace]
  let eIdx : d ≃ Fin (Fintype.card d) := Fintype.equivFin d
  have hfinrank' : Module.finrank ℂ E = Fintype.card (Fin (Fintype.card d)) := by
    rw [hfinrank, Fintype.card_fin]
  let cols : d → E := fun j ↦
    ⟨V.toEuclideanLin (EuclideanSpace.single j 1), LinearMap.mem_range_self _ _⟩
  let ob0 : OrthonormalBasis (Fin (Fintype.card d)) ℂ E :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hfinrank' (cols ∘ eIdx.symm)
  let ob : OrthonormalBasis d ℂ E := ob0.reindex eIdx.symm
  let Q : Matrix N d ℂ := Matrix.of fun i j ↦ (ob j : EuclideanSpace ℂ N) i
  let R : Matrix d d ℂ := Matrix.of fun i j ↦ ob.repr (cols j) i
  have hQ : Qᴴ * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have horth := orthonormal_iff_ite.mp ob.orthonormal i j
    have hinner : ⟪(ob i : EuclideanSpace ℂ N), (ob j : EuclideanSpace ℂ N)⟫_ℂ =
        ∑ k : N, Qᴴ i k * Q k j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [Q, Matrix.conjTranspose_apply, Matrix.of_apply]
      exact mul_comm _ _
    rw [← hinner]
    exact horth
  have hQR : V = Q * R := by
    ext k j
    have hrepr : cols j = ∑ i : d, ob.repr (cols j) i • ob i := (ob.sum_repr (cols j)).symm
    have hval := congr_arg (fun z : E ↦ (z : EuclideanSpace ℂ N) k) hrepr
    have hcol_k : (cols j : EuclideanSpace ℂ N) k = V k j := by
      simp [cols, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
    rw [hcol_k] at hval
    have hsum_ofLp : ∀ (s : Finset d) (g : d → EuclideanSpace ℂ N),
        (∑ i ∈ s, g i).ofLp k = ∑ i ∈ s, (g i).ofLp k := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hval, Matrix.mul_apply, Submodule.coe_sum, hsum_ofLp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (ob.repr (cols j) i • (ob i : EuclideanSpace ℂ N)) k = Q k i * R i j
    dsimp only [Q, R, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  have hRunit : IsUnit R := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    apply hV
    rw [hQR, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  exact ⟨Q, R, hQR, hQ, hRunit⟩

/-- Gram product $[V_1, U_1]^* [V_2, U_2]$ as a $2 \times 2$ block matrix (`main.tex:291`). -/
theorem conjTranspose_fromCols_mul_fromCols {N d₁ d₂ e₁ e₂ : Type*} [Fintype N]
    (V₁ : Matrix N d₁ ℂ) (U₁ : Matrix N d₂ ℂ) (V₂ : Matrix N e₁ ℂ) (U₂ : Matrix N e₂ ℂ) :
    (Matrix.fromCols V₁ U₁)ᴴ * Matrix.fromCols V₂ U₂ =
      Matrix.fromBlocks (V₁ᴴ * V₂) (V₁ᴴ * U₂) (U₁ᴴ * V₂) (U₁ᴴ * U₂) := by
  ext (i | i) (j | j) <;>
    simp [Matrix.mul_apply, Matrix.fromBlocks, Matrix.conjTranspose_apply]

/-- Right multiplication of a horizontal block matrix $[V, U]$ by a $2 \times 2$ block matrix
(`main.tex:308`). -/
theorem fromCols_mul_fromBlocks {N d₁ d₂ e₁ e₂ : Type*} [Fintype d₁] [Fintype d₂]
    (V : Matrix N d₁ ℂ) (U : Matrix N d₂ ℂ)
    (B₁₁ : Matrix d₁ e₁ ℂ) (B₁₂ : Matrix d₁ e₂ ℂ)
    (B₂₁ : Matrix d₂ e₁ ℂ) (B₂₂ : Matrix d₂ e₂ ℂ) :
    Matrix.fromCols V U * Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      Matrix.fromCols (V * B₁₁ + U * B₂₁) (V * B₁₂ + U * B₂₂) := by
  ext i (j | j) <;>
    simp [Matrix.mul_apply, Matrix.fromBlocks, Fintype.sum_sum_type]

/-- Orthonormality of $[V_m, U]$ when $V_m$ comes from an Arnoldi decomposition and $U$ has
orthonormal columns orthogonal to $V_m$ (`main.tex:289`). -/
theorem conjTranspose_fromCols_mul_self_of_arnoldi {N d₂ : Type*} [Fintype N] [DecidableEq N]
    [DecidableEq d₂] {m : ℕ}
    {A : Matrix N N ℂ} {V_m : Matrix N (Fin m) ℂ} {H_m : Matrix (Fin m) (Fin m) ℂ}
    {h_sub : ℂ} {v_next : EuclideanSpace ℂ N}
    (hArn : A.IsArnoldiDecomp V_m H_m h_sub v_next)
    {U : Matrix N d₂ ℂ} (hVU : V_mᴴ * U = 0) (hUU : Uᴴ * U = 1) :
    (Matrix.fromCols V_m U)ᴴ * Matrix.fromCols V_m U = 1 := by
  rcases Matrix.isArnoldiDecomp_iff.mp hArn with ⟨hVV, -, -, -, -⟩
  have hUV : Uᴴ * V_m = 0 := by
    calc Uᴴ * V_m = (V_mᴴ * U)ᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = 0 := by rw [hVU, Matrix.conjTranspose_zero]
  rw [conjTranspose_fromCols_mul_fromCols, hVV, hVU, hUV, hUU, Matrix.fromBlocks_one]

/-- Block Rayleigh quotient identity (`eq:VAV`, Remark 2.1, `main.tex:291`--`301`): when $V_m$
satisfies an Arnoldi decomposition $A V_m = V_m H_m + h_{m+1,m} \mathbf{v}_{m+1} \mathbf{e}_m^T$
and $V_m^* U = 0$,
$[V_m, U]^* A [V_m, U] = \begin{bmatrix} H_m & V_m^* A U \\
h_{m+1,m} (U^* \mathbf{v}_{m+1}) \mathbf{e}_m^T & U^* A U \end{bmatrix}$. -/
theorem conjTranspose_fromCols_mul_mul_fromCols_of_arnoldi {N d₂ : Type*}
    [Fintype N] [DecidableEq N] {m : ℕ}
    {A : Matrix N N ℂ} {V_m : Matrix N (Fin m) ℂ} {H_m : Matrix (Fin m) (Fin m) ℂ}
    {h_sub : ℂ} {v_next : EuclideanSpace ℂ N}
    (hArn : A.IsArnoldiDecomp V_m H_m h_sub v_next)
    {U : Matrix N d₂ ℂ} (hVU : V_mᴴ * U = 0) :
    (Matrix.fromCols V_m U)ᴴ * A * Matrix.fromCols V_m U =
      Matrix.fromBlocks H_m (V_mᴴ * A * U)
        (Matrix.of fun i (j : Fin m) ↦
          if (j : ℕ) + 1 = m then h_sub * (Uᴴ *ᵥ v_next.ofLp) i else 0)
        (Uᴴ * A * U) := by
  have hgal : V_mᴴ * A * V_m = H_m := hArn.conjTranspose_mul_mul
  rcases Matrix.isArnoldiDecomp_iff.mp hArn with ⟨-, -, -, -, hAV⟩
  have hUV : Uᴴ * V_m = 0 := by
    calc Uᴴ * V_m = (V_mᴴ * U)ᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = 0 := by rw [hVU, Matrix.conjTranspose_zero]
  have hUAV : Uᴴ * (A * V_m) = Matrix.of fun i (j : Fin m) ↦
      if (j : ℕ) + 1 = m then h_sub * (Uᴴ *ᵥ v_next.ofLp) i else 0 := by
    rw [hAV, Matrix.mul_add, ← Matrix.mul_assoc, hUV, Matrix.zero_mul, zero_add]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]
    split_ifs with hj
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · simp
  rw [Matrix.mul_assoc, Matrix.mul_fromCols, conjTranspose_fromCols_mul_fromCols,
    ← Matrix.mul_assoc V_mᴴ, hgal, ← Matrix.mul_assoc V_mᴴ, hUAV, ← Matrix.mul_assoc Uᴴ]

/-- Fixed-$A$ Arnoldi-like update (Remark 2.1, `main.tex:306`--`314`): if
$U_{\mathrm{next}} = [V_m, U] \begin{bmatrix} X_1 \\ X_2 \end{bmatrix} = V_m X_1 + U X_2$ and
$Y = A U$, then $A U_{\mathrm{next}}$ is computed without additional products with $A$ as
$V_m (H_m X_1) + (h_{m+1,m} \mathbf{v}_{m+1} \mathbf{e}_m^T) X_1 + Y X_2$. -/
theorem fixedMatrix_arnoldi_update {N d₂ k : Type*} [Fintype N] [DecidableEq N] [Fintype d₂]
    {m : ℕ}
    {A : Matrix N N ℂ} {V_m : Matrix N (Fin m) ℂ} {H_m : Matrix (Fin m) (Fin m) ℂ}
    {h_sub : ℂ} {v_next : EuclideanSpace ℂ N}
    (hArn : A.IsArnoldiDecomp V_m H_m h_sub v_next)
    (U : Matrix N d₂ ℂ) (Y : Matrix N d₂ ℂ) (hY : Y = A * U)
    (X₁ : Matrix (Fin m) k ℂ) (X₂ : Matrix d₂ k ℂ) :
    A * (V_m * X₁ + U * X₂) =
      V_m * (H_m * X₁) +
        (Matrix.of fun i (j : Fin m) ↦
          if (j : ℕ) + 1 = m then h_sub * v_next.ofLp i else 0) * X₁ +
        Y * X₂ := by
  rcases Matrix.isArnoldiDecomp_iff.mp hArn with ⟨-, -, -, -, hAV⟩
  rw [Matrix.mul_add, ← Matrix.mul_assoc A V_m, hAV, Matrix.add_mul,
    Matrix.mul_assoc V_m H_m, ← Matrix.mul_assoc A U, ← hY]

/-- Concrete counterexample to the literal horizontal concatenation notation in `main.tex:312`
(Remark 2.1): pairing the two update terms horizontally as `[M₁, M₂]` produces $2k$ columns
(`Fin 1 ⊕ Fin 1`, cardinality $2 \ne 1$) rather than $k$ columns, and even when padded with
zeros to `Fin 1 ⊕ Fin 1`, disagrees with `[A * (V_m * X₁ + U * X₂), 0]`. -/
theorem fixedMatrix_arnoldi_update_literal_hcat_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let V_m : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    let H_m : Matrix (Fin 1) (Fin 1) ℂ := 1
    let U : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![0], ![1]]
    let Y : Matrix (Fin 2) (Fin 1) ℂ := A * U
    let X₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let X₂ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let E : Matrix (Fin 2) (Fin 1) ℂ := 0
    Fintype.card (Fin 1 ⊕ Fin 1) ≠ Fintype.card (Fin 1) ∧
      Matrix.fromCols (V_m * (H_m * X₁) + E * X₁) (Y * X₂) ≠
        Matrix.fromCols (A * (V_m * X₁ + U * X₂)) (0 : Matrix (Fin 2) (Fin 1) ℂ) := by
  dsimp only
  refine ⟨by decide, fun h ↦ ?_⟩
  have h1 := congr_fun (congr_fun h 1) (Sum.inr 0)
  simp [Matrix.fromCols] at h1

/-- One cycle approximation of Algorithm 1 (`alg:rFOM`, `main.tex:318`--`335`): given an
orthonormal basis $Q_m$ of $\mathrm{span}([U, V_m])$, the recycled FOM iterate is
$\widehat{\mathbf{f}}_m = Q_m f(Q_m^* A Q_m) Q_m^* \mathbf{b}$. -/
noncomputable def rFOMCycleApprox {N d₁ d₂ : Type*} [Fintype N] [DecidableEq N]
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (U_open : Opens ℂ) (f : holomorphicFunctions U_open)
    (A : Matrix N N ℂ) (Q : Matrix N (d₁ ⊕ d₂) ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ (Qᴴ * A * Q) ⊆ U_open) : EuclideanSpace ℂ N :=
  (Q * holoMatrixFun U_open f (Qᴴ * A * Q) hspec * Qᴴ).toEuclideanLin b

/-- Definitional expansion of `rFOMCycleApprox`. -/
theorem rFOMCycleApprox_def {N d₁ d₂ : Type*} [Fintype N] [DecidableEq N]
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (U_open : Opens ℂ) (f : holomorphicFunctions U_open)
    (A : Matrix N N ℂ) (Q : Matrix N (d₁ ⊕ d₂) ℂ) (b : EuclideanSpace ℂ N)
    (hspec : spectrum ℂ (Qᴴ * A * Q) ⊆ U_open) :
    rFOMCycleApprox U_open f A Q b hspec =
      (Q * holoMatrixFun U_open f (Qᴴ * A * Q) hspec * Qᴴ).toEuclideanLin b := by rfl

/-- Algorithm 1 (`alg:rFOM`, `main.tex:326`--`328`) computes the exact closed-form augmented FOM
approximant (`eq:afom2`) on $\mathbf{V}_m = [U, V_m]$ whenever $Q_m$ is an orthonormal factor of
$[U, V_m] = Q_m R_m$. -/
theorem rFOMCycleApprox_eq_augmentedFOMApprox {N d₁ d₂ : Type*} [Fintype N] [DecidableEq N]
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (U_open : Opens ℂ) (f : holomorphicFunctions U_open)
    (A : Matrix N N ℂ) (U : Matrix N d₁ ℂ) (V_m : Matrix N d₂ ℂ)
    (Q : Matrix N (d₁ ⊕ d₂) ℂ) (R : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℂ)
    (b : EuclideanSpace ℂ N)
    (hQR : Matrix.fromCols U V_m = Q * R) (hQ : Qᴴ * Q = 1) (hR : IsUnit R)
    (hspec : spectrum ℂ ((Matrix.fromCols U V_m).pinv * A * Matrix.fromCols U V_m) ⊆ U_open) :
    have hQspec : spectrum ℂ (Qᴴ * A * Q) ⊆ U_open := by
      intro z hz
      have hQinj : Function.Injective Q.mulVec := by
        intro x y hxy
        have h' := congr_arg (Qᴴ *ᵥ ·) hxy
        simpa only [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] using h'
      have hQpinv : Q.pinv = Qᴴ := by
        rw [Matrix.pinv_eq_of_mulVec_injective hQinj, hQ, inv_one, Matrix.one_mul]
      have hVinj : Function.Injective (Matrix.fromCols U V_m).mulVec := by
        rw [hQR]
        intro x y hxy
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
        exact (Matrix.mulVec_injective_iff_isUnit.mpr hR) (hQinj hxy)
      have hred : bubnovGalerkinReduced A (Matrix.fromCols U V_m) (Matrix.fromCols U V_m) =
          R⁻¹ * (Qᴴ * A * Q) * R := by
        rw [hQR, bubnovGalerkinReduced_basis_change A Q Q hR hR,
          bubnovGalerkinReduced_self_eq_pinv_mul A hQinj, hQpinv]
      apply hspec
      rw [← bubnovGalerkinReduced_self_eq_pinv_mul A hVinj, hred,
        spectrum_inv_mul_mul_eq _ hR]
      exact hz
    rFOMCycleApprox U_open f A Q b hQspec =
      augmentedFOMApprox U_open f A (Matrix.fromCols U V_m) b hspec := by
  intro hQspec
  rw [rFOMCycleApprox_def,
    augmentedFOMApprox_eq_orthonormal U_open f A (Matrix.fromCols U V_m) Q R b hQR hQ hR hspec]

/-- Existence of an orthonormal cycle basis $Q_m$ realizing Algorithm 1 (`alg:rFOM`) whenever
$[U, V_m]$ has linearly independent columns. -/
theorem exists_rFOMCycleApprox_eq_augmentedFOMApprox {N d₁ d₂ : Type*}
    [Fintype N] [DecidableEq N] [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (U_open : Opens ℂ) (f : holomorphicFunctions U_open)
    (A : Matrix N N ℂ) (U : Matrix N d₁ ℂ) (V_m : Matrix N d₂ ℂ)
    (b : EuclideanSpace ℂ N)
    (hlin : Function.Injective (Matrix.fromCols U V_m).mulVec)
    (hspec : spectrum ℂ ((Matrix.fromCols U V_m).pinv * A * Matrix.fromCols U V_m) ⊆ U_open) :
    ∃ (Q : Matrix N (d₁ ⊕ d₂) ℂ) (hQspec : spectrum ℂ (Qᴴ * A * Q) ⊆ U_open),
      Qᴴ * Q = 1 ∧
      LinearMap.range Q.toEuclideanLin = LinearMap.range (Matrix.fromCols U V_m).toEuclideanLin ∧
      rFOMCycleApprox U_open f A Q b hQspec =
        augmentedFOMApprox U_open f A (Matrix.fromCols U V_m) b hspec := by
  obtain ⟨Q, R, hQR, hQ, hR⟩ := exists_thin_qr_of_mulVec_injective (Matrix.fromCols U V_m) hlin
  have hQinj : Function.Injective Q.mulVec := by
    intro x y hxy
    have h' := congr_arg (Qᴴ *ᵥ ·) hxy
    simpa only [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] using h'
  have hQpinv : Q.pinv = Qᴴ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hQinj, hQ, inv_one, Matrix.one_mul]
  have hred : bubnovGalerkinReduced A (Matrix.fromCols U V_m) (Matrix.fromCols U V_m) =
      R⁻¹ * (Qᴴ * A * Q) * R := by
    rw [hQR, bubnovGalerkinReduced_basis_change A Q Q hR hR,
      bubnovGalerkinReduced_self_eq_pinv_mul A hQinj, hQpinv]
  have hQspec : spectrum ℂ (Qᴴ * A * Q) ⊆ U_open := by
    intro z hz
    apply hspec
    rw [← bubnovGalerkinReduced_self_eq_pinv_mul A hlin, hred, spectrum_inv_mul_mul_eq _ hR]
    exact hz
  have hrange : LinearMap.range Q.toEuclideanLin =
      LinearMap.range (Matrix.fromCols U V_m).toEuclideanLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      refine ⟨(R⁻¹).toEuclideanLin y, ?_⟩
      rw [hQR, toEuclideanLin_mul_apply]
      congr 1
      rw [← toEuclideanLin_mul_apply, mul_nonsing_inv_of_isUnit hR, toEuclideanLin_one_apply]
    · rintro _ ⟨y, rfl⟩
      rw [hQR, toEuclideanLin_mul_apply]
      exact LinearMap.mem_range_self _ _
  exact ⟨Q, hQspec, hQ, hrange,
    rFOMCycleApprox_eq_augmentedFOMApprox U_open f A U V_m Q R b hQR hQ hR hspec⟩

end AugmentedFOMAndBlockArnoldi

section GMRESTypeArnoldi

/-- Conjugate Galerkin compression identity (`main.tex:400`): in any $m$-step Arnoldi
decomposition, $V_m^* A^* V_m = H_m^*$. -/
theorem arnoldiDecomp_conjTranspose_mul_conjTranspose_mul {N : Type*}
    [Fintype N] [DecidableEq N] {m : ℕ}
    {A : Matrix N N ℂ} {V_m : Matrix N (Fin m) ℂ} {H_m : Matrix (Fin m) (Fin m) ℂ}
    {h_sub : ℂ} {v_next : EuclideanSpace ℂ N}
    (hArn : A.IsArnoldiDecomp V_m H_m h_sub v_next) :
    V_mᴴ * Aᴴ * V_m = H_mᴴ := by
  have h1 := congr_arg Matrix.conjTranspose hArn.conjTranspose_mul_mul
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc] using h1

/-- Normal-matrix product $(A V_m)^* (A V_m)$ for an $m$-step Arnoldi decomposition
(`main.tex:400`--`401`). -/
theorem arnoldiDecomp_conjTranspose_mul_self_of_mul {N : Type*}
    [Fintype N] [DecidableEq N] {m : ℕ}
    {A : Matrix N N ℂ} {V_m : Matrix N (Fin m) ℂ} {H_m : Matrix (Fin m) (Fin m) ℂ}
    {h_sub : ℂ} {v_next : EuclideanSpace ℂ N}
    (hArn : A.IsArnoldiDecomp V_m H_m h_sub v_next) :
    (A * V_m)ᴴ * (A * V_m) =
      H_mᴴ * H_m + (star h_sub * h_sub) •
        Matrix.of fun (i j : Fin m) ↦
          if (i : ℕ) + 1 = m ∧ (j : ℕ) + 1 = m then (‖v_next‖ ^ 2 : ℂ) else 0 := by
  rcases Matrix.isArnoldiDecomp_iff.mp hArn with ⟨hVV, hVv, -, -, hAV⟩
  set E : Matrix N (Fin m) ℂ :=
    Matrix.of fun i (j : Fin m) ↦ if (j : ℕ) + 1 = m then h_sub * v_next.ofLp i else 0
  have hmul : V_mᴴ *ᵥ v_next.ofLp = 0 := by
    simpa [Matrix.toLpLin_apply] using congr_arg (WithLp.ofLp (p := 2)) hVv
  have hVE : V_mᴴ * E = 0 := by
    ext r j
    simp only [E, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    split_ifs with hj
    · have hr := congr_fun hmul r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hr
      rw [show (∑ i : N, V_mᴴ r i * (h_sub * v_next.ofLp i)) =
          h_sub * ∑ i : N, V_mᴴ r i * v_next.ofLp i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hr, mul_zero]
    · simp
  have hEV : Eᴴ * V_m = 0 := by
    calc Eᴴ * V_m = (V_mᴴ * E)ᴴ := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = 0 := by rw [hVE, Matrix.conjTranspose_zero]
  have hEE : Eᴴ * E = (star h_sub * h_sub) •
      Matrix.of fun (i j : Fin m) ↦
        if (i : ℕ) + 1 = m ∧ (j : ℕ) + 1 = m then (‖v_next‖ ^ 2 : ℂ) else 0 := by
    ext i j
    simp only [E, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hi : (i : ℕ) + 1 = m <;> by_cases hj : (j : ℕ) + 1 = m
    · simp only [hi, hj, and_self, ↓reduceIte, star_mul']
      have hnorm : ∑ k : N, star (v_next.ofLp k) * v_next.ofLp k = (‖v_next‖ ^ 2 : ℂ) := by
        have hnorm2 : ⟪v_next, v_next⟫_ℂ = (‖v_next‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K v_next
        rw [← hnorm2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [← hnorm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]
  rw [hAV, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.mul_assoc H_mᴴ V_mᴴ (V_m * H_m), ← Matrix.mul_assoc V_mᴴ V_m H_m, hVV, Matrix.one_mul,
    Matrix.mul_assoc H_mᴴ V_mᴴ E, hVE, Matrix.mul_zero, add_zero,
    ← Matrix.mul_assoc Eᴴ V_m H_m, hEV, Matrix.zero_mul, zero_add, hEE]

/-- Unit-vector specialization of $(A V_m)^* (A V_m) = H_m^* H_m + |h_{m+1,m}|^2
\mathbf{e}_m \mathbf{e}_m^T$ (`main.tex:401`). -/
theorem arnoldiDecomp_conjTranspose_mul_self_of_mul_unit {N : Type*}
    [Fintype N] [DecidableEq N] {m : ℕ} [NeZero m]
    {A : Matrix N N ℂ} {V_m : Matrix N (Fin m) ℂ} {H_m : Matrix (Fin m) (Fin m) ℂ}
    {h_sub : ℂ} {v_next : EuclideanSpace ℂ N}
    (hArn : A.IsArnoldiDecomp V_m H_m h_sub v_next) (hv : ‖v_next‖ = 1) :
    let last : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩
    (A * V_m)ᴴ * (A * V_m) =
      H_mᴴ * H_m + (‖h_sub‖ ^ 2 : ℂ) • Matrix.single last last 1 := by
  intro last
  rw [arnoldiDecomp_conjTranspose_mul_self_of_mul hArn, hv]
  congr 1
  have hstar : star h_sub * h_sub = (‖h_sub‖ ^ 2 : ℂ) := by
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [hstar]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.single_apply, one_pow, Complex.ofReal_one]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    apply h2
    rcases h1 with ⟨hi, hj⟩
    constructor <;> ext <;> dsimp [last] <;> omega
  · exfalso
    apply h1
    rcases h3 with ⟨rfl, rfl⟩
    dsimp [last]
    have hm := NeZero.pos m
    omega
  · rfl

/-- Reduced matrix identity for GMRES-type extraction (`main.tex:401`):
$[(A V_m)^* V_m]^{-1} (A V_m)^* A V_m = H_m + |h_{m+1,m}|^2 H_m^{-*} \mathbf{e}_m
\mathbf{e}_m^T$. -/
theorem arnoldiDecomp_gmresType_reduced_eq {N : Type*}
    [Fintype N] [DecidableEq N] {m : ℕ} [NeZero m]
    {A : Matrix N N ℂ} {V_m : Matrix N (Fin m) ℂ} {H_m : Matrix (Fin m) (Fin m) ℂ}
    {h_sub : ℂ} {v_next : EuclideanSpace ℂ N}
    (hArn : A.IsArnoldiDecomp V_m H_m h_sub v_next)
    (hv : ‖v_next‖ = 1) (hH : IsUnit H_m) :
    let last : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩
    bubnovGalerkinReduced A V_m (A * V_m) =
      H_m + (‖h_sub‖ ^ 2 : ℂ) • ((H_mᴴ)⁻¹ * Matrix.single last last 1) := by
  intro last
  have hH' : IsUnit H_mᴴ := isUnit_conjTranspose_of_isUnit hH
  have hWV : (A * V_m)ᴴ * V_m = H_mᴴ := by
    rw [Matrix.conjTranspose_mul, arnoldiDecomp_conjTranspose_mul_conjTranspose_mul hArn]
  rw [bubnovGalerkinReduced_def, hWV,
    Matrix.mul_assoc ((H_mᴴ)⁻¹ * (A * V_m)ᴴ) A V_m,
    Matrix.mul_assoc (H_mᴴ)⁻¹ (A * V_m)ᴴ (A * V_m),
    arnoldiDecomp_conjTranspose_mul_self_of_mul_unit hArn hv, Matrix.mul_add, Matrix.mul_smul,
    ← Matrix.mul_assoc (H_mᴴ)⁻¹ H_mᴴ H_m, nonsing_inv_mul_of_isUnit hH', Matrix.one_mul]

/-- Right-hand side projection simplification for GMRES-type extraction (`main.tex:400`--`401`):
when $\langle \mathbf{v}_{m+1}, \mathbf{b} \rangle = 0$ and $H_m$ is nonsingular,
$[(A V_m)^* V_m]^{-1} (A V_m)^* \mathbf{b} = V_m^* \mathbf{b}$. -/
theorem arnoldiDecomp_gmresType_rhs_eq {N : Type*}
    [Fintype N] [DecidableEq N] {m : ℕ}
    {A : Matrix N N ℂ} {V_m : Matrix N (Fin m) ℂ} {H_m : Matrix (Fin m) (Fin m) ℂ}
    {h_sub : ℂ} {v_next : EuclideanSpace ℂ N}
    (hArn : A.IsArnoldiDecomp V_m H_m h_sub v_next)
    (hH : IsUnit H_m) (b : EuclideanSpace ℂ N) (hvb : ⟪v_next, b⟫_ℂ = 0) :
    (((A * V_m)ᴴ * V_m)⁻¹ * (A * V_m)ᴴ).toEuclideanLin b = V_mᴴ.toEuclideanLin b := by
  have hH' : IsUnit H_mᴴ := isUnit_conjTranspose_of_isUnit hH
  have hWV : (A * V_m)ᴴ * V_m = H_mᴴ := by
    rw [Matrix.conjTranspose_mul, arnoldiDecomp_conjTranspose_mul_conjTranspose_mul hArn]
  rcases Matrix.isArnoldiDecomp_iff.mp hArn with ⟨-, -, -, -, hAV⟩
  set E : Matrix N (Fin m) ℂ :=
    Matrix.of fun i (j : Fin m) ↦ if (j : ℕ) + 1 = m then h_sub * v_next.ofLp i else 0
  have hEb : Eᴴ.toEuclideanLin b = 0 := by
    ext j
    simp only [E, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, Matrix.of_apply, PiLp.zero_apply]
    split_ifs with hj
    · have hinner : ∑ i : N, star (v_next.ofLp i) * b.ofLp i = 0 := by
        have h1 : ⟪v_next, b⟫_ℂ = ∑ i : N, star (v_next.ofLp i) * b.ofLp i := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rwa [← h1]
      rw [show (∑ i : N, star (h_sub * v_next.ofLp i) * b.ofLp i) =
          star h_sub * ∑ i : N, star (v_next.ofLp i) * b.ofLp i by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [star_mul']
        ring, hinner, mul_zero]
    · simp
  have hAVb : (A * V_m)ᴴ.toEuclideanLin b = H_mᴴ.toEuclideanLin (V_mᴴ.toEuclideanLin b) := by
    rw [hAV, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      toEuclideanLin_add_apply, hEb, add_zero, toEuclideanLin_mul_apply]
  rw [hWV, toEuclideanLin_mul_apply, hAVb, ← toEuclideanLin_mul_apply,
    nonsing_inv_mul_of_isUnit hH', toEuclideanLin_one_apply]

/-- Closed-form GMRES-type approximant identity (Section 2.3, `main.tex:400`--`401`): for an
orthonormal Arnoldi basis $V_m$ with invertible $H_m$, $\|\mathbf{v}_{m+1}\| = 1$, and
$\langle \mathbf{v}_{m+1}, \mathbf{b} \rangle = 0$,
$\widetilde{\mathbf{f}}_m = V_m f\big(H_m + |h_{m+1,m}|^2 H_m^{-*} \mathbf{e}_m \mathbf{e}_m^T\big)
V_m^* \mathbf{b}$. -/
theorem arnoldiDecomp_bubnovGalerkinApprox_gmresType_eq {N : Type*}
    [Fintype N] [DecidableEq N] {m : ℕ} [NeZero m]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    {A : Matrix N N ℂ} {V_m : Matrix N (Fin m) ℂ} {H_m : Matrix (Fin m) (Fin m) ℂ}
    {h_sub : ℂ} {v_next : EuclideanSpace ℂ N}
    (hArn : A.IsArnoldiDecomp V_m H_m h_sub v_next)
    (hv : ‖v_next‖ = 1) (hH : IsUnit H_m)
    (b : EuclideanSpace ℂ N) (hvb : ⟪v_next, b⟫_ℂ = 0)
    (hspec : spectrum ℂ (bubnovGalerkinReduced A V_m (A * V_m)) ⊆ U) :
    let last : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩
    have hspec' :
        spectrum ℂ (H_m + (‖h_sub‖ ^ 2 : ℂ) • ((H_mᴴ)⁻¹ * Matrix.single last last 1)) ⊆ U := by
      rwa [← arnoldiDecomp_gmresType_reduced_eq hArn hv hH]
    bubnovGalerkinApprox U f A V_m (A * V_m) b hspec =
      (V_m * holoMatrixFun U f
        (H_m + (‖h_sub‖ ^ 2 : ℂ) • ((H_mᴴ)⁻¹ * Matrix.single last last 1)) hspec' *
        V_mᴴ).toEuclideanLin b := by
  intro last hspec'
  have hred := arnoldiDecomp_gmresType_reduced_eq hArn hv hH
  rw [bubnovGalerkinApprox_def, holoMatrixFun_congr_matrix U f hred hspec hspec',
    Matrix.mul_assoc (V_m * _), toEuclideanLin_mul_apply,
    arnoldiDecomp_gmresType_rhs_eq hArn hH b hvb, ← toEuclideanLin_mul_apply]

/-- Corollary of `arnoldiDecomp_bubnovGalerkinApprox_gmresType_eq` when
$\mathbf{b} \in \mathrm{span}(V_m)$, where $\langle \mathbf{v}_{m+1}, \mathbf{b} \rangle = 0$
holds automatically from $V_m^* \mathbf{v}_{m+1} = \mathbf{0}$. -/
theorem arnoldiDecomp_bubnovGalerkinApprox_gmresType_eq_of_mem_range {N : Type*}
    [Fintype N] [DecidableEq N] {m : ℕ} [NeZero m]
    (U : Opens ℂ) (f : holomorphicFunctions U)
    {A : Matrix N N ℂ} {V_m : Matrix N (Fin m) ℂ} {H_m : Matrix (Fin m) (Fin m) ℂ}
    {h_sub : ℂ} {v_next : EuclideanSpace ℂ N}
    (hArn : A.IsArnoldiDecomp V_m H_m h_sub v_next)
    (hv : ‖v_next‖ = 1) (hH : IsUnit H_m)
    {b : EuclideanSpace ℂ N} (hb : b ∈ LinearMap.range V_m.toEuclideanLin)
    (hspec : spectrum ℂ (bubnovGalerkinReduced A V_m (A * V_m)) ⊆ U) :
    let last : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) zero_lt_one⟩
    have hspec' :
        spectrum ℂ (H_m + (‖h_sub‖ ^ 2 : ℂ) • ((H_mᴴ)⁻¹ * Matrix.single last last 1)) ⊆ U := by
      rwa [← arnoldiDecomp_gmresType_reduced_eq hArn hv hH]
    bubnovGalerkinApprox U f A V_m (A * V_m) b hspec =
      (V_m * holoMatrixFun U f
        (H_m + (‖h_sub‖ ^ 2 : ℂ) • ((H_mᴴ)⁻¹ * Matrix.single last last 1)) hspec' *
        V_mᴴ).toEuclideanLin b := by
  intro last hspec'
  have hVv : V_mᴴ.toEuclideanLin v_next = 0 := (Matrix.isArnoldiDecomp_iff.mp hArn).2.1
  have hvb : ⟪v_next, b⟫_ℂ = 0 := by
    rcases hb with ⟨y, rfl⟩
    rw [← inner_conj_symm, inner_toEuclideanLin_left, hVv, inner_zero_right, map_zero]
  exact arnoldiDecomp_bubnovGalerkinApprox_gmresType_eq U f hArn hv hH b hvb hspec

end GMRESTypeArnoldi

section NonVacuityWitness

/-- Concrete `Fin 3` / `Fin 2` non-vacuity witness simultaneously instantiating the
Bubnov--Galerkin shifted system, oblique projector, thin-QR augmented FOM equivalence, and
closed-form GMRES-type Arnoldi identity on non-trivial matrices. -/
theorem subspaceExtraction_nonvacuity_witness :
    let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![2, 0, 1], ![1, 2, 0], ![0, 1, 2]]
    let V_m : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let H_m : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 0], ![1, 2]]
    let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 2]]
    let V_nonorth : Matrix (Fin 3) (Fin 2) ℂ := V_m * R
    let v_next : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
    let b : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
    let f : holomorphicFunctions (⊤ : Opens ℂ) := of ⊤ id differentiableOn_id
    A.IsArnoldiDecomp V_m H_m 1 v_next ∧
      bubnovGalerkinShiftedSol A V_m V_m b 0 ∈ LinearMap.range V_m.toEuclideanLin ∧
      (∀ w ∈ LinearMap.range V_m.toEuclideanLin,
        ⟪w, bubnovGalerkinShiftedRes A V_m V_m b 0⟫_ℂ = 0) ∧
      obliqueProjector V_m V_m * obliqueProjector V_m V_m = obliqueProjector V_m V_m ∧
      augmentedFOMApprox ⊤ f A V_nonorth b (Set.subset_univ _) =
        (V_m * holoMatrixFun ⊤ f (V_mᴴ * A * V_m) (Set.subset_univ _) * V_mᴴ).toEuclideanLin b ∧
      bubnovGalerkinApprox ⊤ f A V_m (A * V_m) b (Set.subset_univ _) =
        (V_m * holoMatrixFun ⊤ f
          (H_m + ((‖(1 : ℂ)‖ ^ 2 : ℂ) • ((H_mᴴ)⁻¹ * Matrix.single 1 1 1)))
          (Set.subset_univ _) * V_mᴴ).toEuclideanLin b := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![2, 0, 1], ![1, 2, 0], ![0, 1, 2]]
  set V_m : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  set H_m : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 0], ![1, 2]]
  set R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, 2]]
  set V_nonorth : Matrix (Fin 3) (Fin 2) ℂ := V_m * R
  set v_next : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  set b : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  set f : holomorphicFunctions (⊤ : Opens ℂ) := of ⊤ id differentiableOn_id
  have hVV : V_mᴴ * V_m = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V_m, Matrix.mul_apply, Fin.sum_univ_three]
  have hArn : A.IsArnoldiDecomp V_m H_m 1 v_next := by
    rw [Matrix.isArnoldiDecomp_iff]
    refine ⟨hVV, ?_, Or.inr (by simp [v_next]), ?_, ?_⟩
    · apply WithLp.ofLp_injective 2
      ext j; fin_cases j <;>
        simp [V_m, v_next, Matrix.toLpLin_apply, EuclideanSpace.single]
    · rw [Matrix.isUpperHessenberg_fin_iff]
      intro i j hij; fin_cases i <;> fin_cases j <;> omega
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, V_m, H_m, v_next, Matrix.mul_apply, Fin.sum_univ_three, EuclideanSpace.single]
  have hHunit : IsUnit H_m := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [H_m]
  have hRunit : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [R]
  have hMunit : IsUnit (V_mᴴ * ((0 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A) * V_m) := by
    have heq : V_mᴴ * ((0 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - A) * V_m = -H_m := by
      rw [conjTranspose_mul_shifted_mul_self_of_orthonormal A V_m hVV 0, hArn.conjTranspose_mul_mul,
        zero_smul, zero_sub]
    rw [heq]
    exact hHunit.neg
  have hb : b ∈ LinearMap.range V_m.toEuclideanLin := by
    refine ⟨EuclideanSpace.single 0 1, ?_⟩
    ext i; fin_cases i <;>
      simp [V_m, b, Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
  refine ⟨hArn,
    bubnovGalerkinShiftedSol_mem_range A V_m V_m b 0,
    fun w hw ↦ bubnovGalerkinShiftedRes_orthog A V_m V_m b 0 hMunit hw,
    obliqueProjector_mul_self V_m V_m (by rw [hVV]; exact isUnit_one),
    augmentedFOMApprox_eq_orthonormal ⊤ f A V_nonorth V_m R b rfl hVV hRunit (Set.subset_univ _),
    arnoldiDecomp_bubnovGalerkinApprox_gmresType_eq_of_mem_range ⊤ f hArn (by simp [v_next]) hHunit
      hb (Set.subset_univ _)⟩

end NonVacuityWitness

end Papers.arxiv_2308_02290
