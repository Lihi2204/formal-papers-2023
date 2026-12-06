module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph M. Coale, Dmitriy Y. Anistratov, "A
   Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment Equations and
   POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation",
   arXiv:2308.15375, https://arxiv.org/abs/2308.15375, DOI:
   https://doi.org/10.1016/j.jcp.2024.113044. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.ReducedBasisProjection
public import Papers.arxiv_2308_15375.CornerBalance
public import Papers.arxiv_2308_15375.WeightedPod

import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Least-Squares POD–Petrov–Galerkin Projection of the Normalized Boltzmann Transport Equation

This module formalizes in Lean with standard Lean axioms the discrete normalized Boltzmann transport
equation (NBTE) residual, least-squares Petrov–Galerkin test basis construction, projected NBTE
dynamical system and initial condition projection, variational residual-minimization optimality, and
concrete 2D simple corner balance (SCB) phase-space well-posedness from Joseph M. Coale and Dmitriy
Y. Anistratov, *A Reduced-Order Model for Nonlinear Radiative Transfer Problems Based on Moment
Equations and POD-Petrov-Galerkin Projection of the Normalized Boltzmann Transport Equation*
(`arXiv:2308.15375v1`, Section 6, Section 8, and Appendix A).

## Main declarations

- **Discrete NBTE residual, SCB bridge, and least-squares test basis**:
  `Papers.arxiv_2308_15375.nbteResidual`, `Papers.arxiv_2308_15375.nbteResidual_eq_affine`,
  `Papers.arxiv_2308_15375.nbteResidual_eq_zero_iff`,
  `Papers.arxiv_2308_15375.nbteResidual_scb_eq_zero_iff`,
  `Papers.arxiv_2308_15375.nbteResidual_scb_normCornerIntensity_eq_zero_iff`,
  `Papers.arxiv_2308_15375.pgTestMatrix`, `Papers.arxiv_2308_15375.pgTestCol`,
  `Papers.arxiv_2308_15375.hasDerivAt_nbteResidual_mode`,
  `Papers.arxiv_2308_15375.deriv_nbteResidual_mode`,
  `Papers.arxiv_2308_15375.hasDerivAt_nbteResidual_pod_coord`,
  `Papers.arxiv_2308_15375.pgTestCLM`,
  `Papers.arxiv_2308_15375.hasFDerivAt_nbteResidual_pod`,
  `Papers.arxiv_2308_15375.qNormSqResidualPodFDeriv`,
  `Papers.arxiv_2308_15375.hasFDerivAt_qNormSq_nbteResidual_pod`,
  `Papers.arxiv_2308_15375.fderiv_qNormSq_nbteResidual_pod_eq_zero_iff`.
- **Projected NBTE system, reduced $k \times k$ operator, and initial condition projection**:
  `Papers.arxiv_2308_15375.SatisfiesProjectedNBTE`, `Papers.arxiv_2308_15375.pgReducedMatrix`,
  `Papers.arxiv_2308_15375.pgReducedRHS`,
  `Papers.arxiv_2308_15375.satisfiesProjectedNBTE_iff_pgReducedMatrix_mulVec`,
  `Papers.arxiv_2308_15375.pgReducedMatrix_one_pgTestMatrix`,
  `Papers.arxiv_2308_15375.pgReducedRHS_one_pgTestMatrix`,
  `Papers.arxiv_2308_15375.satisfiesProjectedNBTE_one_iff_isPetrovGalerkinReducedSol`,
  `Papers.arxiv_2308_15375.satisfiesProjectedNBTE_iff_isPetrovGalerkinReducedSol_factor`,
  `Papers.arxiv_2308_15375.satisfiesProjectedNBTE_pgTestMatrix_iff_fderiv_eq_zero`,
  `Papers.arxiv_2308_15375.SatisfiesProjectedNBTEIC`,
  `Papers.arxiv_2308_15375.satisfiesProjectedNBTEIC_self_of_isQOrthonormal`,
  `Papers.arxiv_2308_15375.podExpansion_ic_eq_qOrthProj_of_isQOrthonormal`,
  `Papers.arxiv_2308_15375.podExpansion_ic_eq_obliqueProj`.
- **Least-squares Petrov–Galerkin optimality, existence, Pythagorean splitting, and uniqueness**:
  `Papers.arxiv_2308_15375.qNormSq_nbteResidual_pod_expansion`,
  `Papers.arxiv_2308_15375.pythagorean_qNormSq_nbteResidual`,
  `Papers.arxiv_2308_15375.satisfiesProjectedNBTE_iff_forall_qNormSq_le_of_posSemidef`,
  `Papers.arxiv_2308_15375.satisfiesProjectedNBTE_iff_forall_qNormSq_le`,
  `Papers.arxiv_2308_15375.satisfiesProjectedNBTE_iff_isMinOn_qNormSq`,
  `Papers.arxiv_2308_15375.satisfiesProjectedNBTE_iff_forall_qNorm_le`,
  `Papers.arxiv_2308_15375.satisfiesProjectedNBTE_one_iff_forall_norm_sq_le`,
  `Papers.arxiv_2308_15375.exists_satisfiesProjectedNBTE_of_posSemidef`,
  `Papers.arxiv_2308_15375.exists_satisfiesProjectedNBTE`,
  `Papers.arxiv_2308_15375.nbteResidual_eq_of_satisfiesProjectedNBTE`,
  `Papers.arxiv_2308_15375.existsUnique_optimal_nbteResidual_in_podRange`,
  `Papers.arxiv_2308_15375.posDef_pgReducedMatrix_pgTestMatrix_iff`,
  `Papers.arxiv_2308_15375.posDef_pgReducedMatrix_of_isUnit_of_isQOrthonormal`,
  `Papers.arxiv_2308_15375.isUnit_pgReducedMatrix_of_isUnit_of_isQOrthonormal`,
  `Papers.arxiv_2308_15375.pgOptimalCoords`,
  `Papers.arxiv_2308_15375.existsUnique_satisfiesProjectedNBTE`,
  `Papers.arxiv_2308_15375.existsUnique_qNormSq_nbteResidual_minimizer`.
- **Concrete SCB phase-space instantiation**:
  `Papers.arxiv_2308_15375.isQOrthonormal_submatrix_equiv`,
  `Papers.arxiv_2308_15375.scbPodBasisMatrix`,
  `Papers.arxiv_2308_15375.isQOrthonormal_scbPodBasisMatrix_trunc`,
  `Papers.arxiv_2308_15375.existsUnique_projectedNBTE_singleCell`,
  `Papers.arxiv_2308_15375.existsUnique_projectedNBTE_rectSingleCell`,
  `Papers.arxiv_2308_15375.existsUnique_projectedNBTE_rectSingleCell_fromSnapshots`,
  `Papers.arxiv_2308_15375.exists_nontrivial_projectedNBTE_rectSingleCell`.

## Source correspondence

- `jmc-dya-nbte-podpg-Arxiv.tex` (`arXiv:2308.15375v1`):
  - Section 6: Eq. (88) (`nbteResidual`,
    `nbteResidual_eq_affine`, `nbteResidual_eq_zero_iff`, `nbteResidual_scb_eq_zero_iff`,
    `nbteResidual_scb_pod_eq_zero_iff`), Eq. (90) (`SatisfiesProjectedNBTE`,
    `pgReducedMatrix`, `pgReducedRHS`, `satisfiesProjectedNBTE_iff_pgReducedMatrix_mulVec`,
    `SatisfiesProjectedNBTEIC`, `podExpansion_ic_eq_qOrthProj_of_isQOrthonormal`,
    `podExpansion_ic_eq_obliqueProj`), Eq. (92)
    (`satisfiesProjectedNBTE_iff_forall_qNormSq_le`,
    `satisfiesProjectedNBTE_one_iff_forall_norm_sq_le`), Eq. (93) (`pgTestMatrix`,
    `pgTestCol`, `hasDerivAt_nbteResidual_mode`, `deriv_nbteResidual_mode`).
  - Section 8: `SatisfiesProjectedNBTE`,
    `SatisfiesProjectedNBTEIC`, `existsUnique_projectedNBTE_singleCell`,
    `existsUnique_projectedNBTE_rectSingleCell`,
    `existsUnique_projectedNBTE_rectSingleCell_fromSnapshots`.
  - Appendix A: Theorem 1 and Eq. (111)
    (`satisfiesProjectedNBTE_iff_forall_qNormSq_le`, `satisfiesProjectedNBTE_iff_isMinOn_qNormSq`,
    `satisfiesProjectedNBTE_iff_forall_qNorm_le`, `exists_satisfiesProjectedNBTE`,
    `pythagorean_qNormSq_nbteResidual`, `nbteResidual_eq_of_satisfiesProjectedNBTE`,
    `existsUnique_satisfiesProjectedNBTE`), Eq. (114) (`pgTestCLM`,
    `hasFDerivAt_nbteResidual_pod`, `qNormSqResidualPodFDeriv`,
    `hasFDerivAt_qNormSq_nbteResidual_pod`, `fderiv_qNormSq_nbteResidual_pod_eq_zero_iff`,
    `satisfiesProjectedNBTE_pgTestMatrix_iff_fderiv_eq_zero`).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2308_15375

open PaperLib
open scoped InnerProductSpace Matrix

private lemma isSymm_of_posSemidef_aux {ι : Type*} {W : Matrix ι ι ℝ} (hW : W.PosSemidef) :
    W.IsSymm := by
  change Wᵀ = W
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hW.1

private lemma dotProduct_self_eq_zero_iff {ι : Type*} [Fintype ι] {v : ι → ℝ} :
    dotProduct v v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp h
  exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

/-! ### 1. Discrete NBTE Residual, SCB Bridge, and Least-Squares Test Basis -/

section ResidualAndTestBasis

variable {ι : Type*} [Fintype ι]

/-- Discrete NBTE residual $\mathcal{R}_h^n(v) = (\mathcal{T}_h^n v - \bar{\mathcal{T}}_h^n
v_{\mathrm{prev}}) + \bar{\mathcal{L}}_h v - \bar{\mathbf{Q}}_h^n$ over finite index `ι`. -/
def nbteResidual (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev v : ι → ℝ) : ι → ℝ :=
  (T_h *ᵥ v - Tbar_h *ᵥ prev) + Lbar_h *ᵥ v - Qbar_h
/-- Definitional expansion of `Papers.arxiv_2308_15375.nbteResidual`. -/
theorem nbteResidual_def (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev v : ι → ℝ) :
    nbteResidual T_h Tbar_h Lbar_h Qbar_h prev v =
      (T_h *ᵥ v - Tbar_h *ᵥ prev) + Lbar_h *ᵥ v - Qbar_h := by rfl
@[simp, grind =] theorem nbteResidual_apply (T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev v : ι → ℝ) (i : ι) :
    nbteResidual T_h Tbar_h Lbar_h Qbar_h prev v i =
      ((T_h *ᵥ v) i - (Tbar_h *ᵥ prev) i) + (Lbar_h *ᵥ v) i - Qbar_h i := by rfl

/-- Affine operator-source decomposition $\mathcal{R}_h^n(v) = (\mathcal{T}_h^n +
\bar{\mathcal{L}}_h) v - (\bar{\mathcal{T}}_h^n v_{\mathrm{prev}} + \bar{\mathbf{Q}}_h^n)$. -/
theorem nbteResidual_eq_affine (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev v : ι → ℝ) :
    nbteResidual T_h Tbar_h Lbar_h Qbar_h prev v =
      (T_h + Lbar_h) *ᵥ v - (Tbar_h *ᵥ prev + Qbar_h) := by
  ext i; simp only [nbteResidual_apply, Matrix.add_mulVec, Pi.add_apply, Pi.sub_apply]; ring

/-- Difference of discrete NBTE residuals at two candidate states `v` and `w`. -/
theorem nbteResidual_sub (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev v w : ι → ℝ) :
    nbteResidual T_h Tbar_h Lbar_h Qbar_h prev v -
      nbteResidual T_h Tbar_h Lbar_h Qbar_h prev w = (T_h + Lbar_h) *ᵥ (v - w) := by
  rw [nbteResidual_eq_affine, nbteResidual_eq_affine, sub_sub_sub_cancel_right, ← Matrix.mulVec_sub]

/-- Perturbation identity for `nbteResidual` under state increment `v + δ`. -/
theorem nbteResidual_add_right (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev v δ : ι → ℝ) :
    nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (v + δ) =
      nbteResidual T_h Tbar_h Lbar_h Qbar_h prev v + (T_h + Lbar_h) *ᵥ δ := by
  rw [nbteResidual_eq_affine, nbteResidual_eq_affine, Matrix.mulVec_add]; abel

@[simp, grind =] theorem nbteResidual_zero (T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) :
    nbteResidual T_h Tbar_h Lbar_h Qbar_h prev 0 = -(Tbar_h *ᵥ prev + Qbar_h) := by
  rw [nbteResidual_eq_affine, Matrix.mulVec_zero, zero_sub]

/-- Vanishing of `nbteResidual` is equivalent to the discrete NBTE operator balance. -/
theorem nbteResidual_eq_zero_iff (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev v : ι → ℝ) :
    nbteResidual T_h Tbar_h Lbar_h Qbar_h prev v = 0 ↔
      (T_h *ᵥ v - Tbar_h *ᵥ prev) + Lbar_h *ᵥ v = Qbar_h := sub_eq_zero

/-- Vanishing of `nbteResidual` is equivalent to `(T_h + Lbar_h) *ᵥ v = Tbar_h *ᵥ prev + Qbar_h`. -/
theorem nbteResidual_eq_zero_iff_affine (T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev v : ι → ℝ) :
    nbteResidual T_h Tbar_h Lbar_h Qbar_h prev v = 0 ↔
      (T_h + Lbar_h) *ᵥ v = Tbar_h *ᵥ prev + Qbar_h := by
  rw [nbteResidual_eq_affine, sub_eq_zero]

/-- Equivariance of `nbteResidual` under reindexing along an equivalence `e : ι₁ ≃ ι`. -/
theorem nbteResidual_submatrix {ι₁ : Type*} [Fintype ι₁] (e : ι₁ ≃ ι)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev v : ι → ℝ) :
    nbteResidual (T_h.submatrix e e) (Tbar_h.submatrix e e) (Lbar_h.submatrix e e)
        (Qbar_h ∘ e) (prev ∘ e) (v ∘ e) = nbteResidual T_h Tbar_h Lbar_h Qbar_h prev v ∘ e := by
  have hmv : ∀ (M : Matrix ι ι ℝ) (u : ι → ℝ) (i : ι₁),
      (M.submatrix e e *ᵥ (u ∘ e)) i = (M *ᵥ u) (e i) := fun M u i ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    exact Equiv.sum_comp e fun j ↦ M (e i) j * u j
  ext i; simp only [nbteResidual_apply, Function.comp_apply, hmv]

/-- Least-squares Petrov–Galerkin test basis matrix $\mathbf{\Psi} = (\mathcal{T}_h^n +
\bar{\mathcal{L}}_h) \mathbf{U}_k$ associated with trial basis `U_k : Matrix ι (Fin k) ℝ`. -/
def pgTestMatrix {k : ℕ} (T_h Lbar_h : Matrix ι ι ℝ) (U_k : Matrix ι (Fin k) ℝ) :
    Matrix ι (Fin k) ℝ := (T_h + Lbar_h) * U_k
/-- Definitional expansion of `Papers.arxiv_2308_15375.pgTestMatrix`. -/
theorem pgTestMatrix_def {k : ℕ} (T_h Lbar_h : Matrix ι ι ℝ) (U_k : Matrix ι (Fin k) ℝ) :
    pgTestMatrix T_h Lbar_h U_k = (T_h + Lbar_h) * U_k := by rfl
@[simp, grind =] theorem pgTestMatrix_apply {k : ℕ} (T_h Lbar_h : Matrix ι ι ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (i : ι) (l : Fin k) :
    pgTestMatrix T_h Lbar_h U_k i l = ∑ j : ι, (T_h i j + Lbar_h i j) * U_k j l := by
  simp [pgTestMatrix_def, Matrix.mul_apply]
@[simp, grind =] theorem pgTestMatrix_mulVec {k : ℕ} (T_h Lbar_h : Matrix ι ι ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (δ : Fin k → ℝ) :
    pgTestMatrix T_h Lbar_h U_k *ᵥ δ = (T_h + Lbar_h) *ᵥ (U_k *ᵥ δ) := by
  rw [pgTestMatrix_def, Matrix.mulVec_mulVec]

/-- Reindexing compatibility of `pgTestMatrix` along an equivalence `e : ι₁ ≃ ι`. -/
theorem pgTestMatrix_submatrix {ι₁ : Type*} [Fintype ι₁] {k : ℕ} (e : ι₁ ≃ ι)
    (T_h Lbar_h : Matrix ι ι ℝ) (U_k : Matrix ι (Fin k) ℝ) :
    pgTestMatrix (T_h.submatrix e e) (Lbar_h.submatrix e e) (U_k.submatrix e id) =
      (pgTestMatrix T_h Lbar_h U_k).submatrix e id := by
  ext i l; simp only [pgTestMatrix_apply, Matrix.submatrix_apply, id_eq]
  exact Equiv.sum_comp e fun j ↦ (T_h (e i) j + Lbar_h (e i) j) * U_k j l

/-- The `l`-th Petrov–Galerkin test basis vector $\boldsymbol{\psi}_\ell$ (column `l` of
`pgTestMatrix T_h Lbar_h U_k`). -/
def pgTestCol {k : ℕ} (T_h Lbar_h : Matrix ι ι ℝ) (U_k : Matrix ι (Fin k) ℝ) (l : Fin k) :
    ι → ℝ := fun i ↦ pgTestMatrix T_h Lbar_h U_k i l
/-- Definitional expansion of `Papers.arxiv_2308_15375.pgTestCol`. -/
theorem pgTestCol_def {k : ℕ} (T_h Lbar_h : Matrix ι ι ℝ) (U_k : Matrix ι (Fin k) ℝ)
    (l : Fin k) : pgTestCol T_h Lbar_h U_k l = fun i ↦ pgTestMatrix T_h Lbar_h U_k i l := by rfl
@[simp, grind =] theorem pgTestCol_apply {k : ℕ} (T_h Lbar_h : Matrix ι ι ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (l : Fin k) (i : ι) :
    pgTestCol T_h Lbar_h U_k l i = pgTestMatrix T_h Lbar_h U_k i l := by rfl

/-- Column representation $\boldsymbol{\psi}_\ell = (\mathcal{T}_h^n + \bar{\mathcal{L}}_h)
\boldsymbol{u}_\ell$ of `pgTestCol`. -/
theorem pgTestCol_eq_mulVec {k : ℕ} (T_h Lbar_h : Matrix ι ι ℝ) (U_k : Matrix ι (Fin k) ℝ)
    (l : Fin k) : pgTestCol T_h Lbar_h U_k l = (T_h + Lbar_h) *ᵥ (fun i ↦ U_k i l) := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- Multiplying `pgTestMatrix` by the `l`-th standard basis vector extracts `pgTestCol`. -/
@[grind =] theorem pgTestMatrix_mulVec_single {k : ℕ} (T_h Lbar_h : Matrix ι ι ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (l : Fin k) :
    pgTestMatrix T_h Lbar_h U_k *ᵥ Pi.single l (1 : ℝ) = pgTestCol T_h Lbar_h U_k l := by
  ext i; simp [Matrix.mulVec_single]

/-- Difference of POD-subspace residuals equals `pgTestMatrix` applied to `ζ - Λ`. -/
theorem nbteResidual_pod_sub {k : ℕ} (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (ζ Λ : Fin k → ℝ) :
    nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ) -
      nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ) =
      pgTestMatrix T_h Lbar_h U_k *ᵥ (ζ - Λ) := by
  rw [nbteResidual_sub, ← Matrix.mulVec_sub, pgTestMatrix_mulVec]

/-- Increment identity for `nbteResidual` on the POD trial subspace `U_k *ᵥ (Λ + δ)`. -/
theorem nbteResidual_pod_add {k : ℕ} (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ δ : Fin k → ℝ) :
    nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ (Λ + δ)) =
      nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ) +
        pgTestMatrix T_h Lbar_h U_k *ᵥ δ := by
  rw [Matrix.mulVec_add, nbteResidual_add_right, pgTestMatrix_mulVec]

/-- **Mode-wise scalar derivative of the discrete NBTE residual**: differentiating
`s ↦ nbteResidual ... (s • u_l)` at `lam` yields `pgTestCol T_h Lbar_h U_k l`. -/
theorem hasDerivAt_nbteResidual_mode {k : ℕ} (T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) (l : Fin k) (lam : ℝ) :
    HasDerivAt (fun s : ℝ ↦ nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (s • fun i ↦ U_k i l))
      (pgTestCol T_h Lbar_h U_k l) lam := by
  have hfun : (fun s : ℝ ↦ nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (s • fun i ↦ U_k i l)) =
      fun s : ℝ ↦ id s • pgTestCol T_h Lbar_h U_k l - (Tbar_h *ᵥ prev + Qbar_h) := by
    funext s; rw [id_eq, nbteResidual_eq_affine, Matrix.mulVec_smul, ← pgTestCol_eq_mulVec]
  rw [hfun]
  have hd := ((hasDerivAt_id lam).smul_const (pgTestCol T_h Lbar_h U_k l)).sub_const
    (Tbar_h *ᵥ prev + Qbar_h)
  rwa [one_smul] at hd

/-- Scalar `deriv` form of $\frac{d \mathcal{R}_h^n(\lambda_\ell \boldsymbol{u}_\ell)}{d
\lambda_\ell} = \boldsymbol{\psi}_\ell$. -/
theorem deriv_nbteResidual_mode {k : ℕ} (T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) (l : Fin k) (lam : ℝ) :
    deriv (fun s : ℝ ↦ nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (s • fun i ↦ U_k i l)) lam =
      pgTestCol T_h Lbar_h U_k l :=
  (hasDerivAt_nbteResidual_mode T_h Tbar_h Lbar_h Qbar_h prev U_k l lam).deriv

/-- Coordinate directional derivative of `nbteResidual` along `s ↦ U_k *ᵥ (Λ + s • e_l)`. -/
theorem hasDerivAt_nbteResidual_pod_coord {k : ℕ} (T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) (l : Fin k) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦
        nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ (Λ + s • Pi.single l (1 : ℝ))))
      (pgTestCol T_h Lbar_h U_k l) s₀ := by
  have hfun : (fun s : ℝ ↦
      nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ (Λ + s • Pi.single l (1 : ℝ)))) =
      fun s : ℝ ↦ nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ) +
        id s • pgTestCol T_h Lbar_h U_k l := by
    funext s; rw [id_eq, nbteResidual_pod_add, Matrix.mulVec_smul, pgTestMatrix_mulVec_single]
  rw [hfun]
  have hd := ((hasDerivAt_id s₀).smul_const (pgTestCol T_h Lbar_h U_k l)).const_add
    (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ))
  rwa [one_smul] at hd

/-- Scalar `deriv` form of the coordinate partial derivative along `Λ + s • e_l`. -/
theorem deriv_nbteResidual_pod_coord {k : ℕ} (T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) (l : Fin k) (s₀ : ℝ) :
    deriv (fun s : ℝ ↦
        nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ (Λ + s • Pi.single l (1 : ℝ)))) s₀ =
      pgTestCol T_h Lbar_h U_k l :=
  (hasDerivAt_nbteResidual_pod_coord T_h Tbar_h Lbar_h Qbar_h prev U_k Λ l s₀).deriv

/-- Continuous linear map `δ ↦ pgTestMatrix T_h Lbar_h U_k *ᵥ δ` representing the Fréchet
Jacobian $\frac{d\mathcal{R}_h^n(\mathbf{U}_k \boldsymbol{\Lambda})}{d\boldsymbol{\Lambda}} =
\mathbf{\Psi}$. -/
def pgTestCLM {k : ℕ} (T_h Lbar_h : Matrix ι ι ℝ) (U_k : Matrix ι (Fin k) ℝ) :
    (Fin k → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ l : Fin k, pgTestMatrix T_h Lbar_h U_k i l • ContinuousLinearMap.proj (R := ℝ) l
/-- Definitional expansion of `Papers.arxiv_2308_15375.pgTestCLM`. -/
theorem pgTestCLM_def {k : ℕ} (T_h Lbar_h : Matrix ι ι ℝ) (U_k : Matrix ι (Fin k) ℝ) :
    pgTestCLM T_h Lbar_h U_k = ContinuousLinearMap.pi fun i ↦
      ∑ l : Fin k, pgTestMatrix T_h Lbar_h U_k i l • ContinuousLinearMap.proj (R := ℝ) l := by rfl
@[simp, grind =] theorem pgTestCLM_apply {k : ℕ} (T_h Lbar_h : Matrix ι ι ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (δ : Fin k → ℝ) :
    pgTestCLM T_h Lbar_h U_k δ = pgTestMatrix T_h Lbar_h U_k *ᵥ δ := by
  ext i; simp [pgTestCLM_def, Matrix.mulVec, dotProduct]

/-- **Full Jacobian Fréchet derivative of the POD residual map**: the Fréchet derivative of
`Λ ↦ nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)` is `pgTestCLM T_h Lbar_h U_k`. -/
theorem hasFDerivAt_nbteResidual_pod {k : ℕ} (T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    HasFDerivAt (fun ζ : Fin k → ℝ ↦ nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ))
      (pgTestCLM T_h Lbar_h U_k) Λ := by
  have hfun : (fun ζ : Fin k → ℝ ↦ nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ)) =
      fun ζ : Fin k → ℝ ↦ pgTestCLM T_h Lbar_h U_k ζ - (Tbar_h *ᵥ prev + Qbar_h) := by
    funext ζ; rw [nbteResidual_eq_affine, pgTestCLM_apply, pgTestMatrix_mulVec]
  rw [hfun]; exact (pgTestCLM T_h Lbar_h U_k).hasFDerivAt.sub_const (Tbar_h *ᵥ prev + Qbar_h)

/-- `fderiv` formula for `ζ ↦ nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ)`. -/
theorem fderiv_nbteResidual_pod {k : ℕ} (T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    fderiv ℝ (fun ζ : Fin k → ℝ ↦ nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ)) Λ =
      pgTestCLM T_h Lbar_h U_k :=
  (hasFDerivAt_nbteResidual_pod T_h Tbar_h Lbar_h Qbar_h prev U_k Λ).fderiv

/-- Composite Fréchet derivative functional of the squared $\mathbf{W}$-norm POD residual
objective at `Λ : Fin k → ℝ`. -/
noncomputable def qNormSqResidualPodFDeriv {k : ℕ} (W T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] ℝ :=
  (qNormSqFDeriv W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ))).comp
    (pgTestCLM T_h Lbar_h U_k)
/-- Definitional expansion of `Papers.arxiv_2308_15375.qNormSqResidualPodFDeriv`. -/
theorem qNormSqResidualPodFDeriv_def {k : ℕ} (W T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    qNormSqResidualPodFDeriv W T_h Tbar_h Lbar_h Qbar_h prev U_k Λ =
      (qNormSqFDeriv W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ))).comp
        (pgTestCLM T_h Lbar_h U_k) := by rfl
@[simp, grind =] theorem qNormSqResidualPodFDeriv_apply {k : ℕ} (W T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) (Λ δ : Fin k → ℝ) :
    qNormSqResidualPodFDeriv W T_h Tbar_h Lbar_h Qbar_h prev U_k Λ δ =
      2 * dotProduct (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ))
        (W *ᵥ (pgTestMatrix T_h Lbar_h U_k *ᵥ δ)) := by
  simp [qNormSqResidualPodFDeriv_def]

private lemma dotProduct_mulVec_transpose_mul {k : ℕ} {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (Ψ : Matrix ι (Fin k) ℝ) (r : ι → ℝ) (δ : Fin k → ℝ) :
    dotProduct r (W *ᵥ (Ψ *ᵥ δ)) = dotProduct δ ((Ψᵀ * W) *ᵥ r) := by
  rw [← Matrix.qInner_def, Matrix.qInner_symm hW, Matrix.qInner_def,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec δ Ψᵀ (W *ᵥ r), Matrix.vecMul_transpose]

/-- Normal-gradient form $2 \boldsymbol{\delta}^\top (\mathbf{\Psi}^\top \mathbf{W}
\mathcal{R}_h^n(\mathbf{U}_k \boldsymbol{\Lambda}))$ of `qNormSqResidualPodFDeriv` for symmetric
`W`. -/
theorem qNormSqResidualPodFDeriv_eq_two_dotProduct {k : ℕ} {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ δ : Fin k → ℝ) :
    qNormSqResidualPodFDeriv W T_h Tbar_h Lbar_h Qbar_h prev U_k Λ δ =
      2 * dotProduct δ (((pgTestMatrix T_h Lbar_h U_k)ᵀ * W) *ᵥ
        nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)) := by
  rw [qNormSqResidualPodFDeriv_apply, dotProduct_mulVec_transpose_mul hW]

/-- **Chain-rule Fréchet derivative of the squared $\mathbf{W}$-norm POD residual** for symmetric
`W`. -/
theorem hasFDerivAt_qNormSq_nbteResidual_pod {k : ℕ} {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    HasFDerivAt (fun ζ : Fin k → ℝ ↦
        Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ)))
      (qNormSqResidualPodFDeriv W T_h Tbar_h Lbar_h Qbar_h prev U_k Λ) Λ :=
  (hasFDerivAt_qNormSq hW (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ))).comp Λ
    (hasFDerivAt_nbteResidual_pod T_h Tbar_h Lbar_h Qbar_h prev U_k Λ)

/-- `fderiv` formula for `ζ ↦ Matrix.qNormSq W (nbteResidual ... (U_k *ᵥ ζ))` when `W` is
symmetric. -/
theorem fderiv_qNormSq_nbteResidual_pod {k : ℕ} {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    fderiv ℝ (fun ζ : Fin k → ℝ ↦
        Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ))) Λ =
      qNormSqResidualPodFDeriv W T_h Tbar_h Lbar_h Qbar_h prev U_k Λ :=
  (hasFDerivAt_qNormSq_nbteResidual_pod hW T_h Tbar_h Lbar_h Qbar_h prev U_k Λ).fderiv

/-- **Stationary-gradient equivalence**: for symmetric `W`, the Fréchet derivative of
`ζ ↦ Matrix.qNormSq W (nbteResidual ... (U_k *ᵥ ζ))` at `Λ` vanishes iff `Ψᵀ W R(U_k Λ) = 0`. -/
theorem fderiv_qNormSq_nbteResidual_pod_eq_zero_iff {k : ℕ} {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    fderiv ℝ (fun ζ : Fin k → ℝ ↦
        Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ))) Λ = 0 ↔
      ((pgTestMatrix T_h Lbar_h U_k)ᵀ * W) *ᵥ
        nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ) = 0 := by
  rw [fderiv_qNormSq_nbteResidual_pod hW]
  set g := ((pgTestMatrix T_h Lbar_h U_k)ᵀ * W) *ᵥ
    nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)
  refine ⟨fun hf ↦ ?_, fun hg ↦ ?_⟩
  · have heval : qNormSqResidualPodFDeriv W T_h Tbar_h Lbar_h Qbar_h prev U_k Λ g = 0 := by
      rw [hf]; rfl
    rw [qNormSqResidualPodFDeriv_eq_two_dotProduct hW] at heval
    exact dotProduct_self_eq_zero_iff.mp (by linarith)
  · ext δ
    rw [zero_apply, qNormSqResidualPodFDeriv_eq_two_dotProduct hW,
      show (((pgTestMatrix T_h Lbar_h U_k)ᵀ * W) *ᵥ
        nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)) = g from rfl,
      hg, dotProduct_zero, mul_zero]

end ResidualAndTestBasis

section SCBResidualBridge

variable {G M X C : ℕ}

/-- Exact zero-residual bridge between `nbteResidual` on `Fin G × Fin M × Fin X × Fin C` and
`SatisfiesDiscreteNBTEOp` for the simple corner balance (SCB) discretization. -/
theorem nbteResidual_scb_eq_zero_iff (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev Ibar_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ) :
    nbteResidual (scbTimeMatrix mesh c dt) (nbteTimePrevMatrix mesh c dt φ_cell_prev φ_cell_curr)
        (nbteTransportMatrix mesh Ω₂ κ φ_cell_curr)
        (nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus) Ibar_prev Ibar_curr = 0 ↔
      SatisfiesDiscreteNBTEOp mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr I_inPlus I_inMinus
        Ibar_prev Ibar_curr := by
  rw [nbteResidual_eq_zero_iff, satisfiesDiscreteNBTEOp_iff mesh]

/-- POD-expanded SCB zero-residual equation $\mathcal{R}_h^n(\mathbf{U}_k \boldsymbol{\Lambda}^n)
= 0$ in terms of `SatisfiesDiscreteNBTEOp`. -/
theorem nbteResidual_scb_pod_eq_zero_iff {k : ℕ} (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (U_k : Matrix (Fin G × Fin M × Fin X × Fin C) (Fin k) ℝ) (Λ_prev Λ_curr : Fin k → ℝ) :
    nbteResidual (scbTimeMatrix mesh c dt) (nbteTimePrevMatrix mesh c dt φ_cell_prev φ_cell_curr)
        (nbteTransportMatrix mesh Ω₂ κ φ_cell_curr)
        (nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus)
        (U_k *ᵥ Λ_prev) (U_k *ᵥ Λ_curr) = 0 ↔
      SatisfiesDiscreteNBTEOp mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr I_inPlus I_inMinus
        (U_k *ᵥ Λ_prev) (U_k *ᵥ Λ_curr) :=
  nbteResidual_scb_eq_zero_iff mesh c dt Ω₂ κ B_bar φ_cell_prev φ_cell_curr I_inPlus I_inMinus
    (U_k *ᵥ Λ_prev) (U_k *ᵥ Λ_curr)

/-- When cell zeroth moments are everywhere nonzero, the normalized SCB intensities have zero
`nbteResidual` iff the unnormalized intensities satisfy `SatisfiesSCBScheme`. -/
theorem nbteResidual_scb_normCornerIntensity_eq_zero_iff (mesh : CornerCellMesh X C) (c dt : ℝ)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ B φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (I_prev I_curr : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    (hφc : ∀ g i, φ_cell_curr g i ≠ 0) (hφp : ∀ g i, φ_cell_prev g i ≠ 0) :
    nbteResidual (scbTimeMatrix mesh c dt) (nbteTimePrevMatrix mesh c dt φ_cell_prev φ_cell_curr)
        (nbteTransportMatrix mesh Ω₂ κ φ_cell_curr)
        (nbteSourceVec mesh Ω₂ κ (normCellPlanck φ_cell_curr B) φ_cell_curr I_inPlus I_inMinus)
        (normCornerIntensity φ_cell_prev I_prev) (normCornerIntensity φ_cell_curr I_curr) = 0 ↔
      SatisfiesSCBScheme mesh c dt Ω₂ κ B I_inPlus I_inMinus I_prev I_curr := by
  rw [nbteResidual_scb_eq_zero_iff,
    satisfiesDiscreteNBTEOp_normCornerIntensity_iff_satisfiesSCBScheme mesh c dt Ω₂ κ B
      φ_cell_prev φ_cell_curr I_inPlus I_inMinus I_prev I_curr hφc hφp]

end SCBResidualBridge

/-! ### 2. Projected NBTE System, Reduced Operator, and Initial Condition Projection -/

section ProjectedSystem

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- Petrov–Galerkin projected discrete NBTE condition $\mathbf{\Psi}^\top \mathbf{W}
\mathcal{R}_h^n(\mathbf{U}_k \boldsymbol{\Lambda}^n) = 0$ in generalized coordinates `Λ`. -/
def SatisfiesProjectedNBTE (W : Matrix ι ι ℝ) (Ψ : Matrix ι (Fin k) ℝ)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) : Prop :=
  (Ψᵀ * W) *ᵥ nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ) = 0
/-- Definitional expansion of `Papers.arxiv_2308_15375.SatisfiesProjectedNBTE`. -/
theorem satisfiesProjectedNBTE_def (W : Matrix ι ι ℝ) (Ψ : Matrix ι (Fin k) ℝ)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    SatisfiesProjectedNBTE W Ψ T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ↔
      (Ψᵀ * W) *ᵥ nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ) = 0 := Iff.rfl
@[simp, grind =] theorem satisfiesProjectedNBTE_iff {W : Matrix ι ι ℝ} {Ψ : Matrix ι (Fin k) ℝ}
    {T_h Tbar_h Lbar_h : Matrix ι ι ℝ} {Qbar_h prev : ι → ℝ}
    {U_k : Matrix ι (Fin k) ℝ} {Λ : Fin k → ℝ} :
    SatisfiesProjectedNBTE W Ψ T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ↔
      (Ψᵀ * W) *ᵥ nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ) = 0 := Iff.rfl

private lemma transpose_mul_mulVec_apply (W : Matrix ι ι ℝ) (Ψ : Matrix ι (Fin k) ℝ)
    (r : ι → ℝ) (l : Fin k) : ((Ψᵀ * W) *ᵥ r) l = Matrix.qInner W (fun i ↦ Ψ i l) r := by
  rw [← Matrix.mulVec_mulVec, Matrix.qInner_def]; simp [Matrix.mulVec, dotProduct]

/-- Columnwise $\mathbf{W}$-orthogonality characterization of `SatisfiesProjectedNBTE`. -/
theorem satisfiesProjectedNBTE_iff_forall_qInner_col (W : Matrix ι ι ℝ) (Ψ : Matrix ι (Fin k) ℝ)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    SatisfiesProjectedNBTE W Ψ T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ↔
      ∀ l : Fin k, Matrix.qInner W (fun i ↦ Ψ i l)
        (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)) = 0 := by
  rw [satisfiesProjectedNBTE_iff, funext_iff]
  exact forall_congr' fun l ↦ by rw [Pi.zero_apply, transpose_mul_mulVec_apply]

/-- Subspace $\mathbf{W}$-orthogonality characterization of `SatisfiesProjectedNBTE` against all
test combinations `Ψ *ᵥ δ`. -/
theorem satisfiesProjectedNBTE_iff_forall_qInner_mulVec (W : Matrix ι ι ℝ)
    (Ψ : Matrix ι (Fin k) ℝ) (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    SatisfiesProjectedNBTE W Ψ T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ↔
      ∀ δ : Fin k → ℝ, Matrix.qInner W (Ψ *ᵥ δ)
        (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)) = 0 := by
  rw [satisfiesProjectedNBTE_iff]
  set r := nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)
  have hpair : ∀ δ : Fin k → ℝ, Matrix.qInner W (Ψ *ᵥ δ) r = dotProduct δ ((Ψᵀ * W) *ᵥ r) :=
    fun δ ↦ by rw [Matrix.qInner_def, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec δ Ψᵀ (W *ᵥ r), Matrix.vecMul_transpose]
  simp_rw [hpair]
  exact ⟨fun h δ ↦ by rw [h, dotProduct_zero],
    fun h ↦ dotProduct_self_eq_zero_iff.mp (h ((Ψᵀ * W) *ᵥ r))⟩

/-- For symmetric `W` and `Ψ = pgTestMatrix T_h Lbar_h U_k`, `SatisfiesProjectedNBTE` holds at `Λ`
iff the Fréchet derivative of the squared $\mathbf{W}$-norm residual vanishes at `Λ`. -/
theorem satisfiesProjectedNBTE_pgTestMatrix_iff_fderiv_eq_zero {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k) T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ↔
      fderiv ℝ (fun ζ : Fin k → ℝ ↦
        Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ))) Λ = 0 :=
  (fderiv_qNormSq_nbteResidual_pod_eq_zero_iff hW T_h Tbar_h Lbar_h Qbar_h prev U_k Λ).symm

/-- Reindexing invariance of `SatisfiesProjectedNBTE` along an equivalence `e : ι₁ ≃ ι`. -/
theorem satisfiesProjectedNBTE_submatrix_iff {ι₁ : Type*} [Fintype ι₁] (e : ι₁ ≃ ι)
    (W : Matrix ι ι ℝ) (Ψ : Matrix ι (Fin k) ℝ) (T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    SatisfiesProjectedNBTE (W.submatrix e e) (Ψ.submatrix e id) (T_h.submatrix e e)
        (Tbar_h.submatrix e e) (Lbar_h.submatrix e e) (Qbar_h ∘ e) (prev ∘ e)
        (U_k.submatrix e id) Λ ↔
      SatisfiesProjectedNBTE W Ψ T_h Tbar_h Lbar_h Qbar_h prev U_k Λ := by
  have hUk : U_k.submatrix e id *ᵥ Λ = (U_k *ᵥ Λ) ∘ e := by ext i; simp [Matrix.mulVec, dotProduct]
  rw [satisfiesProjectedNBTE_iff_forall_qInner_col, satisfiesProjectedNBTE_iff_forall_qInner_col]
  refine forall_congr' fun l ↦ ?_
  rw [hUk, nbteResidual_submatrix]
  have hq : Matrix.qInner (W.submatrix e e) (fun i ↦ Ψ (e i) l)
      (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ) ∘ e) =
      Matrix.qInner W (fun i ↦ Ψ i l)
        (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)) := by
    rw [Matrix.qInner_def, Matrix.qInner_def]
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
    refine (Finset.sum_congr rfl fun i _ ↦ congrArg (Ψ (e i) l * ·)
      (Equiv.sum_comp e fun j ↦
        W (e i) j * nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ) j)).trans ?_
    exact Equiv.sum_comp e fun i ↦ Ψ i l * ∑ j,
      W i j * nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ) j
  simp only [Matrix.submatrix_apply, id_eq, hq]

/-- Equivalence between `SatisfiesProjectedNBTE` on `Fin G × Fin M × Fin X × Fin C`
(`scbWeightMatrix`) and on `Fin (G * M * X * C)` (`scbWeightMatrixFlat`) via `phaseFinEquiv`. -/
theorem satisfiesProjectedNBTE_scbFlat_iff {G M X C : ℕ} (w : Fin M → ℝ) (S : Fin X → Fin C → ℝ)
    (Ψ : Matrix (Fin (G * M * X * C)) (Fin k) ℝ)
    (T_h Tbar_h Lbar_h : Matrix (Fin (G * M * X * C)) (Fin (G * M * X * C)) ℝ)
    (Qbar_h prev : Fin (G * M * X * C) → ℝ)
    (U_k : Matrix (Fin (G * M * X * C)) (Fin k) ℝ) (Λ : Fin k → ℝ) :
    (let e := phaseFinEquiv G M X C;
      SatisfiesProjectedNBTE (scbWeightMatrix G w S) (Ψ.submatrix e id)
        (T_h.submatrix e e) (Tbar_h.submatrix e e) (Lbar_h.submatrix e e)
        (Qbar_h ∘ e) (prev ∘ e) (U_k.submatrix e id) Λ ↔
      SatisfiesProjectedNBTE (scbWeightMatrixFlat G w S) Ψ
        T_h Tbar_h Lbar_h Qbar_h prev U_k Λ) := by
  intro e; rw [← scbWeightMatrixFlat_submatrix_phaseFinEquiv G w S]
  exact satisfiesProjectedNBTE_submatrix_iff e (scbWeightMatrixFlat G w S) Ψ
    T_h Tbar_h Lbar_h Qbar_h prev U_k Λ

/-- Reduced $k \times k$ Petrov–Galerkin operator matrix
$\mathbf{\Psi}^\top \mathbf{W} (\mathcal{T}_h^n + \bar{\mathcal{L}}_h) \mathbf{U}_k$. -/
def pgReducedMatrix (W : Matrix ι ι ℝ) (Ψ : Matrix ι (Fin k) ℝ)
    (T_h Lbar_h : Matrix ι ι ℝ) (U_k : Matrix ι (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Ψᵀ * W * (T_h + Lbar_h) * U_k
/-- Definitional expansion of `Papers.arxiv_2308_15375.pgReducedMatrix`. -/
theorem pgReducedMatrix_def (W : Matrix ι ι ℝ) (Ψ : Matrix ι (Fin k) ℝ)
    (T_h Lbar_h : Matrix ι ι ℝ) (U_k : Matrix ι (Fin k) ℝ) :
    pgReducedMatrix W Ψ T_h Lbar_h U_k = Ψᵀ * W * (T_h + Lbar_h) * U_k := by rfl
@[simp, grind =] theorem pgReducedMatrix_apply (W : Matrix ι ι ℝ) (Ψ : Matrix ι (Fin k) ℝ)
    (T_h Lbar_h : Matrix ι ι ℝ) (U_k : Matrix ι (Fin k) ℝ) (a b : Fin k) :
    pgReducedMatrix W Ψ T_h Lbar_h U_k a b = ((Ψᵀ * W * (T_h + Lbar_h)) * U_k) a b := by rfl

/-- When `Ψ = pgTestMatrix T_h Lbar_h U_k`, `pgReducedMatrix` equals $\mathbf{\Psi}^\top \mathbf{W}
\mathbf{\Psi}$. -/
theorem pgReducedMatrix_pgTestMatrix (W T_h Lbar_h : Matrix ι ι ℝ) (U_k : Matrix ι (Fin k) ℝ) :
    pgReducedMatrix W (pgTestMatrix T_h Lbar_h U_k) T_h Lbar_h U_k =
      (pgTestMatrix T_h Lbar_h U_k)ᵀ * W * pgTestMatrix T_h Lbar_h U_k :=
  Matrix.mul_assoc _ _ U_k

/-- Symmetry of `pgReducedMatrix W (pgTestMatrix T_h Lbar_h U_k) T_h Lbar_h U_k` for symmetric
`W`. -/
theorem isSymm_pgReducedMatrix_pgTestMatrix {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (T_h Lbar_h : Matrix ι ι ℝ) (U_k : Matrix ι (Fin k) ℝ) :
    (pgReducedMatrix W (pgTestMatrix T_h Lbar_h U_k) T_h Lbar_h U_k).IsSymm := by
  rw [pgReducedMatrix_pgTestMatrix]
  change ((pgTestMatrix T_h Lbar_h U_k)ᵀ * W * pgTestMatrix T_h Lbar_h U_k)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hW.eq,
    Matrix.mul_assoc]

/-- Positive semidefiniteness of `pgReducedMatrix W (pgTestMatrix ...) ...` when `W.PosSemidef`. -/
theorem posSemidef_pgReducedMatrix_pgTestMatrix {W : Matrix ι ι ℝ} (hW : W.PosSemidef)
    (T_h Lbar_h : Matrix ι ι ℝ) (U_k : Matrix ι (Fin k) ℝ) :
    (pgReducedMatrix W (pgTestMatrix T_h Lbar_h U_k) T_h Lbar_h U_k).PosSemidef := by
  rw [pgReducedMatrix_pgTestMatrix]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hW.conjTranspose_mul_mul_same (pgTestMatrix T_h Lbar_h U_k)

/-- Reduced $k$-dimensional right-hand side vector $\mathbf{\Psi}^\top \mathbf{W}
(\bar{\mathcal{T}}_h^n v_{\mathrm{prev}} + \bar{\mathbf{Q}}_h^n)$. -/
def pgReducedRHS (W : Matrix ι ι ℝ) (Ψ : Matrix ι (Fin k) ℝ)
    (Tbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ) : Fin k → ℝ :=
  (Ψᵀ * W) *ᵥ (Tbar_h *ᵥ prev + Qbar_h)
/-- Definitional expansion of `Papers.arxiv_2308_15375.pgReducedRHS`. -/
theorem pgReducedRHS_def (W : Matrix ι ι ℝ) (Ψ : Matrix ι (Fin k) ℝ)
    (Tbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ) :
    pgReducedRHS W Ψ Tbar_h Qbar_h prev = (Ψᵀ * W) *ᵥ (Tbar_h *ᵥ prev + Qbar_h) := by rfl
@[simp, grind =] theorem pgReducedRHS_apply (W : Matrix ι ι ℝ) (Ψ : Matrix ι (Fin k) ℝ)
    (Tbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ) (l : Fin k) :
    pgReducedRHS W Ψ Tbar_h Qbar_h prev l = ((Ψᵀ * W) *ᵥ (Tbar_h *ᵥ prev + Qbar_h)) l := by rfl

/-- Equivalent $k \times k$ linear-system formulation of `SatisfiesProjectedNBTE`. -/
theorem satisfiesProjectedNBTE_iff_pgReducedMatrix_mulVec (W : Matrix ι ι ℝ)
    (Ψ : Matrix ι (Fin k) ℝ) (T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    SatisfiesProjectedNBTE W Ψ T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ↔
      pgReducedMatrix W Ψ T_h Lbar_h U_k *ᵥ Λ = pgReducedRHS W Ψ Tbar_h Qbar_h prev := by
  rw [satisfiesProjectedNBTE_iff, nbteResidual_eq_affine, Matrix.mulVec_sub, sub_eq_zero,
    pgReducedRHS_def, pgReducedMatrix_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Bridge identifying `pgReducedMatrix 1 (pgTestMatrix T_h Lbar_h U_k) T_h Lbar_h U_k` with
`ReducedBasis.petrovGalerkinMatrix (T_h + Lbar_h) U_k`. -/
theorem pgReducedMatrix_one_pgTestMatrix [DecidableEq ι] (T_h Lbar_h : Matrix ι ι ℝ)
    (U_k : Matrix ι (Fin k) ℝ) :
    pgReducedMatrix (1 : Matrix ι ι ℝ) (pgTestMatrix T_h Lbar_h U_k) T_h Lbar_h U_k =
      ReducedBasis.petrovGalerkinMatrix (T_h + Lbar_h) U_k := by
  rw [pgReducedMatrix_def, pgTestMatrix_def, Matrix.mul_one, Matrix.mul_assoc,
    ReducedBasis.petrovGalerkinMatrix_def]

/-- Bridge identifying `pgReducedRHS 1 (pgTestMatrix T_h Lbar_h U_k) Tbar_h Qbar_h prev` with
`ReducedBasis.petrovGalerkinRhs (T_h + Lbar_h) (Tbar_h *ᵥ prev + Qbar_h) U_k`. -/
theorem pgReducedRHS_one_pgTestMatrix [DecidableEq ι] (T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) :
    pgReducedRHS (1 : Matrix ι ι ℝ) (pgTestMatrix T_h Lbar_h U_k) Tbar_h Qbar_h prev =
      ReducedBasis.petrovGalerkinRhs (T_h + Lbar_h) (Tbar_h *ᵥ prev + Qbar_h) U_k := by
  rw [pgReducedRHS_def, pgTestMatrix_def, Matrix.mul_one, ReducedBasis.petrovGalerkinRhs_def]

/-- Bridge identifying `SatisfiesProjectedNBTE` with Euclidean weight `W = 1` and
`pgTestMatrix T_h Lbar_h U_k` with `ReducedBasis.IsPetrovGalerkinReducedSol`. -/
theorem satisfiesProjectedNBTE_one_iff_isPetrovGalerkinReducedSol [DecidableEq ι]
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    SatisfiesProjectedNBTE (1 : Matrix ι ι ℝ) (pgTestMatrix T_h Lbar_h U_k)
        T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ↔
      ReducedBasis.IsPetrovGalerkinReducedSol (T_h + Lbar_h) (Tbar_h *ᵥ prev + Qbar_h) U_k Λ := by
  rw [satisfiesProjectedNBTE_iff_pgReducedMatrix_mulVec, pgReducedMatrix_one_pgTestMatrix,
    pgReducedRHS_one_pgTestMatrix, ReducedBasis.isPetrovGalerkinReducedSol_iff]

/-- Factored-weight bridge identifying `SatisfiesProjectedNBTE (W_halfᵀ * W_half)` with
`ReducedBasis.IsPetrovGalerkinReducedSol` for the preconditioned system
`(W_half * (T_h + Lbar_h), W_half *ᵥ (Tbar_h *ᵥ prev + Qbar_h))`. -/
theorem satisfiesProjectedNBTE_iff_isPetrovGalerkinReducedSol_factor
    (W_half T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    SatisfiesProjectedNBTE (W_halfᵀ * W_half) (pgTestMatrix T_h Lbar_h U_k)
        T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ↔
      ReducedBasis.IsPetrovGalerkinReducedSol
        (W_half * (T_h + Lbar_h)) (W_half *ᵥ (Tbar_h *ᵥ prev + Qbar_h)) U_k Λ := by
  have hmat :
      pgReducedMatrix (W_halfᵀ * W_half) (pgTestMatrix T_h Lbar_h U_k) T_h Lbar_h U_k =
        ReducedBasis.petrovGalerkinMatrix (W_half * (T_h + Lbar_h)) U_k := by
    rw [pgReducedMatrix_pgTestMatrix, ReducedBasis.petrovGalerkinMatrix_def,
      Matrix.mul_assoc W_half (T_h + Lbar_h) U_k, ← pgTestMatrix_def,
      Matrix.transpose_mul W_half (pgTestMatrix T_h Lbar_h U_k)]
    simp only [Matrix.mul_assoc]
  have hrhs :
      pgReducedRHS (W_halfᵀ * W_half) (pgTestMatrix T_h Lbar_h U_k) Tbar_h Qbar_h prev =
        ReducedBasis.petrovGalerkinRhs (W_half * (T_h + Lbar_h))
          (W_half *ᵥ (Tbar_h *ᵥ prev + Qbar_h)) U_k := by
    set Ψ := pgTestMatrix T_h Lbar_h U_k
    rw [pgReducedRHS_def, ReducedBasis.petrovGalerkinRhs_def,
      Matrix.mul_assoc W_half (T_h + Lbar_h) U_k, ← pgTestMatrix_def,
      Matrix.transpose_mul W_half Ψ, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [satisfiesProjectedNBTE_iff_pgReducedMatrix_mulVec, hmat, hrhs,
    ReducedBasis.isPetrovGalerkinReducedSol_iff]

/-- Projected initial condition equation $\mathbf{\Psi}^\top \mathbf{W} \mathbf{U}_k
\boldsymbol{\Lambda}^0 = \mathbf{\Psi}^\top \mathbf{W} \bar{\boldsymbol{I}}_h^0$. -/
def SatisfiesProjectedNBTEIC (W : Matrix ι ι ℝ) (Ψ U_k : Matrix ι (Fin k) ℝ)
    (Ibar₀ : ι → ℝ) (Λ₀ : Fin k → ℝ) : Prop := (Ψᵀ * W) *ᵥ (U_k *ᵥ Λ₀) = (Ψᵀ * W) *ᵥ Ibar₀
/-- Definitional expansion of `Papers.arxiv_2308_15375.SatisfiesProjectedNBTEIC`. -/
theorem satisfiesProjectedNBTEIC_def (W : Matrix ι ι ℝ) (Ψ U_k : Matrix ι (Fin k) ℝ)
    (Ibar₀ : ι → ℝ) (Λ₀ : Fin k → ℝ) :
    SatisfiesProjectedNBTEIC W Ψ U_k Ibar₀ Λ₀ ↔
      (Ψᵀ * W) *ᵥ (U_k *ᵥ Λ₀) = (Ψᵀ * W) *ᵥ Ibar₀ := Iff.rfl
@[simp, grind =] theorem satisfiesProjectedNBTEIC_iff {W : Matrix ι ι ℝ}
    {Ψ U_k : Matrix ι (Fin k) ℝ} {Ibar₀ : ι → ℝ} {Λ₀ : Fin k → ℝ} :
    SatisfiesProjectedNBTEIC W Ψ U_k Ibar₀ Λ₀ ↔
      (Ψᵀ * W) *ᵥ (U_k *ᵥ Λ₀) = (Ψᵀ * W) *ᵥ Ibar₀ := Iff.rfl

/-- Matrix-product form `(Ψᵀ * W * U_k) *ᵥ Λ₀ = (Ψᵀ * W) *ᵥ Ibar₀` of
`SatisfiesProjectedNBTEIC`. -/
theorem satisfiesProjectedNBTEIC_iff_mul_mulVec (W : Matrix ι ι ℝ) (Ψ U_k : Matrix ι (Fin k) ℝ)
    (Ibar₀ : ι → ℝ) (Λ₀ : Fin k → ℝ) :
    SatisfiesProjectedNBTEIC W Ψ U_k Ibar₀ Λ₀ ↔ (Ψᵀ * W * U_k) *ᵥ Λ₀ = (Ψᵀ * W) *ᵥ Ibar₀ := by
  rw [satisfiesProjectedNBTEIC_iff, Matrix.mulVec_mulVec]

/-- **Galerkin initial condition projection**: when `Ψ = U_k` and `Matrix.IsQOrthonormal W U_k`,
`SatisfiesProjectedNBTEIC W U_k U_k Ibar₀ Λ₀` holds iff `Λ₀ = (U_kᵀ * W) *ᵥ Ibar₀`. -/
theorem satisfiesProjectedNBTEIC_self_of_isQOrthonormal {W : Matrix ι ι ℝ}
    {U_k : Matrix ι (Fin k) ℝ} (hU : Matrix.IsQOrthonormal W U_k)
    (Ibar₀ : ι → ℝ) (Λ₀ : Fin k → ℝ) :
    SatisfiesProjectedNBTEIC W U_k U_k Ibar₀ Λ₀ ↔ Λ₀ = (U_kᵀ * W) *ᵥ Ibar₀ := by
  rw [satisfiesProjectedNBTEIC_iff_mul_mulVec, (Matrix.isQOrthonormal_def W U_k).mp hU,
    Matrix.one_mulVec]

/-- Under Galerkin initial condition projection with a $\mathbf{W}$-orthonormal POD basis `U_k`,
`U_k *ᵥ Λ₀` equals `Matrix.qOrthProj W U_k *ᵥ Ibar₀` and minimizes the $\mathbf{W}$-norm error. -/
theorem podExpansion_ic_eq_qOrthProj_of_isQOrthonormal {W : Matrix ι ι ℝ} (hW : W.PosSemidef)
    {U_k : Matrix ι (Fin k) ℝ} (hU : Matrix.IsQOrthonormal W U_k)
    {Ibar₀ : ι → ℝ} {Λ₀ : Fin k → ℝ} (hic : SatisfiesProjectedNBTEIC W U_k U_k Ibar₀ Λ₀) :
    U_k *ᵥ Λ₀ = Matrix.qOrthProj W U_k *ᵥ Ibar₀ ∧
      ∀ ζ : Fin k → ℝ, Matrix.qNorm W (Ibar₀ - U_k *ᵥ Λ₀) ≤ Matrix.qNorm W (Ibar₀ - U_k *ᵥ ζ) := by
  have hΛ := (satisfiesProjectedNBTEIC_self_of_isQOrthonormal hU Ibar₀ Λ₀).mp hic
  have hproj : U_k *ᵥ Λ₀ = Matrix.qOrthProj W U_k *ᵥ Ibar₀ := by
    rw [hΛ, Matrix.qOrthProj_def, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  exact ⟨hproj, fun ζ ↦ by rw [hproj]; exact hU.qNorm_sub_qOrthProj_le hW Ibar₀ ζ⟩

/-- **Oblique Petrov–Galerkin initial condition projection**: whenever `IsUnit (Ψᵀ * W * U_k)`,
`SatisfiesProjectedNBTEIC W Ψ U_k Ibar₀ Λ₀` has unique solution `(Ψᵀ * W * U_k)⁻¹ *ᵥ ((Ψᵀ * W) *ᵥ
Ibar₀)` and reconstructs `Matrix.obliqueProj U_k W_dual *ᵥ Ibar₀`. -/
theorem podExpansion_ic_eq_obliqueProj {W : Matrix ι ι ℝ} {Ψ U_k : Matrix ι (Fin k) ℝ}
    (hG : IsUnit (Ψᵀ * W * U_k)) (Ibar₀ : ι → ℝ) (Λ₀ : Fin k → ℝ) :
    (let W_dual : Matrix ι (Fin k) ℝ := Wᵀ * Ψ * ((Ψᵀ * W * U_k)⁻¹)ᵀ;
      Matrix.IsBiorthogonalPair U_k W_dual ∧
        (SatisfiesProjectedNBTEIC W Ψ U_k Ibar₀ Λ₀ ↔
          Λ₀ = (Ψᵀ * W * U_k)⁻¹ *ᵥ ((Ψᵀ * W) *ᵥ Ibar₀)) ∧
        (SatisfiesProjectedNBTEIC W Ψ U_k Ibar₀ Λ₀ →
          U_k *ᵥ Λ₀ = Matrix.obliqueProj U_k W_dual *ᵥ Ibar₀)) := by
  intro W_dual
  have hdet : IsUnit (Ψᵀ * W * U_k).det := (Matrix.isUnit_iff_isUnit_det _).mp hG
  have hW_dual_T : W_dualᵀ = (Ψᵀ * W * U_k)⁻¹ * (Ψᵀ * W) := by
    dsimp only [W_dual]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
  have hbio : Matrix.IsBiorthogonalPair U_k W_dual := by
    rw [Matrix.isBiorthogonalPair_real_iff, hW_dual_T, Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul _ hdet
  have hiff : SatisfiesProjectedNBTEIC W Ψ U_k Ibar₀ Λ₀ ↔
      Λ₀ = (Ψᵀ * W * U_k)⁻¹ *ᵥ ((Ψᵀ * W) *ᵥ Ibar₀) := by
    rw [satisfiesProjectedNBTEIC_iff_mul_mulVec]
    exact ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec],
      fun h ↦ by rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩
  refine ⟨hbio, hiff, fun hic ↦ ?_⟩
  rw [hiff.mp hic, Matrix.obliqueProj_def, hW_dual_T, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

end ProjectedSystem

/-! ### 3. Least-Squares Petrov–Galerkin Optimality, Existence, Pythagorean Splitting, Uniqueness -/

section OptimalityAndExistence

variable {ι : Type*} [Fintype ι] {k : ℕ}

/-- Exact second-order quadratic identity for the squared $\mathbf{W}$-norm of the discrete NBTE
residual over the POD subspace when `W` is symmetric. -/
theorem qNormSq_nbteResidual_pod_expansion {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ ζ : Fin k → ℝ) :
    Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ)) =
      Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)) +
        2 * dotProduct (ζ - Λ) (((pgTestMatrix T_h Lbar_h U_k)ᵀ * W) *ᵥ
          nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)) +
        Matrix.qNormSq W (pgTestMatrix T_h Lbar_h U_k *ᵥ (ζ - Λ)) := by
  have hsplit : nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ) =
      nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ) +
        pgTestMatrix T_h Lbar_h U_k *ᵥ (ζ - Λ) := by rw [← nbteResidual_pod_sub, add_sub_cancel]
  rw [hsplit, Matrix.qNormSq_add hW, Matrix.qInner_def, dotProduct_mulVec_transpose_mul hW]

/-- **Pythagorean residual decomposition**: when `W` is symmetric and `Λ` satisfies
`SatisfiesProjectedNBTE` with `pgTestMatrix T_h Lbar_h U_k`, $\|\mathcal{R}_h^n(\mathbf{U}_k
\boldsymbol{\zeta})\|_W^2 = \|\mathcal{R}_h^n(\mathbf{U}_k \boldsymbol{\Lambda})\|_W^2 +
\|\mathbf{\Psi}(\boldsymbol{\zeta} - \boldsymbol{\Lambda})\|_W^2$. -/
theorem pythagorean_qNormSq_nbteResidual {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    {T_h Tbar_h Lbar_h : Matrix ι ι ℝ} {Qbar_h prev : ι → ℝ}
    {U_k : Matrix ι (Fin k) ℝ} {Λ : Fin k → ℝ}
    (hproj : SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k)
      T_h Tbar_h Lbar_h Qbar_h prev U_k Λ) (ζ : Fin k → ℝ) :
    Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ)) =
      Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)) +
        Matrix.qNormSq W (pgTestMatrix T_h Lbar_h U_k *ᵥ (ζ - Λ)) := by
  rw [qNormSq_nbteResidual_pod_expansion hW T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ζ,
    satisfiesProjectedNBTE_iff.mp hproj, dotProduct_zero, mul_zero, add_zero]

/-- **Positive-semidefinite least-squares Petrov–Galerkin optimality**: for `W.PosSemidef`, `Λ`
solves `SatisfiesProjectedNBTE` with `pgTestMatrix T_h Lbar_h U_k` iff `Λ` globally minimizes the
squared $\mathbf{W}$-norm residual over `Fin k → ℝ`. -/
theorem satisfiesProjectedNBTE_iff_forall_qNormSq_le_of_posSemidef
    {W : Matrix ι ι ℝ} (hW : W.PosSemidef) (T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k) T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ↔
      ∀ ζ : Fin k → ℝ,
        Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)) ≤
          Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ)) := by
  have hsymm : W.IsSymm := isSymm_of_posSemidef_aux hW
  refine ⟨fun hproj ζ ↦ ?_, fun hmin ↦ ?_⟩
  · rw [pythagorean_qNormSq_nbteResidual hsymm hproj ζ]
    linarith [Matrix.qNormSq_nonneg hW (pgTestMatrix T_h Lbar_h U_k *ᵥ (ζ - Λ))]
  · rw [satisfiesProjectedNBTE_iff]
    set g := ((pgTestMatrix T_h Lbar_h U_k)ᵀ * W) *ᵥ
      nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)
    set a := dotProduct g g
    set b := Matrix.qNormSq W (pgTestMatrix T_h Lbar_h U_k *ᵥ g)
    have hb1 : 0 < b + 1 := by
      linarith [Matrix.qNormSq_nonneg hW (pgTestMatrix T_h Lbar_h U_k *ᵥ g)]
    let t : ℝ := a / (b + 1)
    have hle := hmin (Λ - t • g)
    rw [qNormSq_nbteResidual_pod_expansion hsymm T_h Tbar_h Lbar_h Qbar_h prev U_k Λ (Λ - t • g)]
      at hle
    have hdiff : Λ - t • g - Λ = -(t • g) := by abel
    have hlin : dotProduct (Λ - t • g - Λ) g = -t * a := by
      rw [hdiff, neg_dotProduct, smul_dotProduct, smul_eq_mul, neg_mul]
    have hquad : Matrix.qNormSq W (pgTestMatrix T_h Lbar_h U_k *ᵥ (Λ - t • g - Λ)) = t ^ 2 * b := by
      rw [hdiff, Matrix.mulVec_neg, Matrix.qNormSq_neg, Matrix.mulVec_smul, Matrix.qNormSq_smul]
    rw [hlin, hquad] at hle
    have hmul := mul_nonneg (show 0 ≤ -2 * t * a + t ^ 2 * b by linarith) (sq_nonneg (b + 1))
    have hsimp : (-2 * t * a + t ^ 2 * b) * (b + 1) ^ 2 = -(a ^ 2 * (b + 2)) := by
      dsimp only [t]; field_simp [hb1.ne']; ring
    rw [hsimp] at hmul
    exact dotProduct_self_eq_zero_iff.mp
      (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg a)))

/-- **Least-squares Petrov–Galerkin residual-minimization optimality**: for `W.PosDef`, `Λ`
satisfies $\mathbf{\Psi}^\top \mathbf{W} \mathcal{R}_h^n(\mathbf{U}_k \boldsymbol{\Lambda}) = 0$
with $\mathbf{\Psi} = (\mathcal{T}_h^n + \bar{\mathcal{L}}_h) \mathbf{U}_k$ iff `Λ` globally
minimizes $\|\mathcal{R}_h^n(\mathbf{U}_k \boldsymbol{\zeta})\|_W^2$ over all `ζ : Fin k → ℝ`. -/
theorem satisfiesProjectedNBTE_iff_forall_qNormSq_le {W : Matrix ι ι ℝ} (hW : W.PosDef)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k) T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ↔
      ∀ ζ : Fin k → ℝ,
        Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)) ≤
          Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ)) :=
  satisfiesProjectedNBTE_iff_forall_qNormSq_le_of_posSemidef hW.posSemidef
    T_h Tbar_h Lbar_h Qbar_h prev U_k Λ

/-- `IsMinOn` formulation on `Set.univ` of least-squares Petrov–Galerkin optimality for
`W.PosDef`. -/
theorem satisfiesProjectedNBTE_iff_isMinOn_qNormSq {W : Matrix ι ι ℝ} (hW : W.PosDef)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k) T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ↔
      IsMinOn (fun ζ : Fin k → ℝ ↦
        Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ))) Set.univ Λ := by
  rw [satisfiesProjectedNBTE_iff_forall_qNormSq_le hW, isMinOn_univ_iff]

/-- Unsquared `Matrix.qNorm W` residual-minimization equivalence for `W.PosSemidef`. -/
theorem satisfiesProjectedNBTE_iff_forall_qNorm_le_of_posSemidef
    {W : Matrix ι ι ℝ} (hW : W.PosSemidef) (T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k) T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ↔
      ∀ ζ : Fin k → ℝ,
        Matrix.qNorm W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)) ≤
          Matrix.qNorm W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ)) := by
  rw [satisfiesProjectedNBTE_iff_forall_qNormSq_le_of_posSemidef hW]
  refine forall_congr' fun ζ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Matrix.qNorm_def, Matrix.qNorm_def]; exact Real.sqrt_le_sqrt h
  · rw [← Matrix.qNorm_sq hW, ← Matrix.qNorm_sq hW]
    exact pow_le_pow_left₀ (Matrix.qNorm_nonneg W _) h 2

/-- Unsquared `Matrix.qNorm W` residual-minimization equivalence for `W.PosDef`. -/
theorem satisfiesProjectedNBTE_iff_forall_qNorm_le {W : Matrix ι ι ℝ} (hW : W.PosDef)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k) T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ↔
      ∀ ζ : Fin k → ℝ,
        Matrix.qNorm W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)) ≤
          Matrix.qNorm W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ)) :=
  satisfiesProjectedNBTE_iff_forall_qNorm_le_of_posSemidef hW.posSemidef
    T_h Tbar_h Lbar_h Qbar_h prev U_k Λ

/-- **Euclidean 2-norm least-squares specialization** (`W = 1`): projecting onto
`pgTestMatrix T_h Lbar_h U_k` with `W = 1` minimizes `‖WithLp.toLp 2 (nbteResidual ...)‖ ^ 2`. -/
theorem satisfiesProjectedNBTE_one_iff_forall_norm_sq_le [DecidableEq ι]
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    (U_k : Matrix ι (Fin k) ℝ) (Λ : Fin k → ℝ) :
    SatisfiesProjectedNBTE (1 : Matrix ι ι ℝ) (pgTestMatrix T_h Lbar_h U_k)
        T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ↔
      ∀ ζ : Fin k → ℝ,
        ‖WithLp.toLp 2 (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ))‖ ^ 2 ≤
          ‖WithLp.toLp 2 (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ))‖ ^ 2 := by
  have heucl : ∀ r : ι → ℝ, Matrix.qNormSq (1 : Matrix ι ι ℝ) r = ‖WithLp.toLp 2 r‖ ^ 2 :=
    fun r ↦ by
      rw [Matrix.qNormSq_one, EuclideanSpace.norm_sq_eq, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, sq]
  rw [satisfiesProjectedNBTE_iff_forall_qNormSq_le Matrix.PosDef.one]; simp_rw [heucl]

/-- **Unconditional existence of a projected NBTE solution** (`W.PosSemidef`): for any positive
semidefinite `W`, there exists `Λ` solving `SatisfiesProjectedNBTE` with `pgTestMatrix`. -/
theorem exists_satisfiesProjectedNBTE_of_posSemidef {W : Matrix ι ι ℝ} (hW : W.PosSemidef)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) :
    ∃ Λ : Fin k → ℝ, SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k)
      T_h Tbar_h Lbar_h Qbar_h prev U_k Λ := by
  classical
  obtain ⟨R, hR⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hW
  have hRT : Rᵀ * R = W := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.symm
  set Ψ := pgTestMatrix T_h Lbar_h U_k
  let A : Matrix ι (Fin k) ℝ := R * Ψ
  let b : EuclideanSpace ℝ ι := WithLp.toLp 2 (R *ᵥ (Tbar_h *ᵥ prev + Qbar_h))
  have hnorm := Matrix.isLeastSquaresSol_iff_normal_mulVec.mp
    (Matrix.isLeastSquaresSol_pinv A b)
  refine ⟨(A.pinv.toEuclideanLin b).ofLp, ?_⟩
  rw [satisfiesProjectedNBTE_iff_pgReducedMatrix_mulVec, pgReducedMatrix_pgTestMatrix,
    pgReducedRHS_def]
  have hATA : Aᴴ * A = Ψᵀ * W * Ψ := by
    dsimp only [A]; rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
    calc Ψᵀ * Rᵀ * (R * Ψ) = Ψᵀ * (Rᵀ * R) * Ψ := by simp only [Matrix.mul_assoc]
      _ = Ψᵀ * W * Ψ := by rw [hRT]
  have hATb : Aᴴ *ᵥ b.ofLp = (Ψᵀ * W) *ᵥ (Tbar_h *ᵥ prev + Qbar_h) := by
    dsimp only [A, b]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, hRT]
  rwa [← hATA, ← hATb]

/-- **Unconditional existence of a least-squares Petrov–Galerkin minimizer** (`W.PosDef`). -/
theorem exists_satisfiesProjectedNBTE {W : Matrix ι ι ℝ} (hW : W.PosDef)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) :
    ∃ Λ : Fin k → ℝ,
      SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k) T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ∧
      ∀ ζ : Fin k → ℝ,
        Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)) ≤
          Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ)) := by
  obtain ⟨Λ, hΛ⟩ :=
    exists_satisfiesProjectedNBTE_of_posSemidef hW.posSemidef T_h Tbar_h Lbar_h Qbar_h prev U_k
  exact ⟨Λ, hΛ, (satisfiesProjectedNBTE_iff_forall_qNormSq_le hW
    T_h Tbar_h Lbar_h Qbar_h prev U_k Λ).mp hΛ⟩

/-- **Uniqueness of the optimal NBTE residual vector**: when `W.PosDef`, any two projected NBTE
solutions `Λ₁, Λ₂` yield the exact same optimal residual vector. -/
theorem nbteResidual_eq_of_satisfiesProjectedNBTE {W : Matrix ι ι ℝ} (hW : W.PosDef)
    {T_h Tbar_h Lbar_h : Matrix ι ι ℝ} {Qbar_h prev : ι → ℝ}
    {U_k : Matrix ι (Fin k) ℝ} {Λ₁ Λ₂ : Fin k → ℝ}
    (h₁ : SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k)
      T_h Tbar_h Lbar_h Qbar_h prev U_k Λ₁)
    (h₂ : SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k)
      T_h Tbar_h Lbar_h Qbar_h prev U_k Λ₂) :
    nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ₁) =
      nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ₂) := by
  have hsymm : W.IsSymm := isSymm_of_posSemidef_aux hW.posSemidef
  have hp₁ := pythagorean_qNormSq_nbteResidual hsymm h₁ Λ₂
  have hp₂ := pythagorean_qNormSq_nbteResidual hsymm h₂ Λ₁
  have hnn := Matrix.qNormSq_nonneg hW.posSemidef (pgTestMatrix T_h Lbar_h U_k *ᵥ (Λ₁ - Λ₂))
  have hzero : Matrix.qNormSq W (pgTestMatrix T_h Lbar_h U_k *ᵥ (Λ₂ - Λ₁)) = 0 :=
    le_antisymm (by linarith) (Matrix.qNormSq_nonneg hW.posSemidef _)
  exact (sub_eq_zero.mp
    (by rw [nbteResidual_pod_sub, (Matrix.qNormSq_eq_zero_iff hW).mp hzero])).symm

/-- **Unique optimal residual vector in the affine POD residual manifold** for `W.PosDef`. -/
theorem existsUnique_optimal_nbteResidual_in_podRange {W : Matrix ι ι ℝ} (hW : W.PosDef)
    (T_h Tbar_h Lbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) :
    ∃! r_opt : ι → ℝ,
      (∃ Λ : Fin k → ℝ, r_opt = nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)) ∧
      ∀ ζ : Fin k → ℝ, Matrix.qNormSq W r_opt ≤
        Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ)) := by
  obtain ⟨Λ₀, hΛ₀, hmin₀⟩ := exists_satisfiesProjectedNBTE hW T_h Tbar_h Lbar_h Qbar_h prev U_k
  refine ⟨nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ₀), ⟨⟨Λ₀, rfl⟩, hmin₀⟩, ?_⟩
  rintro r ⟨⟨Λ, rfl⟩, hmin⟩
  exact nbteResidual_eq_of_satisfiesProjectedNBTE hW
    ((satisfiesProjectedNBTE_iff_forall_qNormSq_le hW _ _ _ _ _ U_k Λ).mpr hmin) hΛ₀

/-- **Positive-definiteness criterion for weighted Gram matrices**: for `W.PosDef`,
`(Ψᵀ * W * Ψ).PosDef` holds iff `Ψ.mulVec` is injective. -/
theorem posDef_transpose_mul_mul_iff_mulVec_injective {W : Matrix ι ι ℝ} (hW : W.PosDef)
    (Ψ : Matrix ι (Fin k) ℝ) : (Ψᵀ * W * Ψ).PosDef ↔ Function.Injective Ψ.mulVec := by
  refine ⟨fun hpd a b hab ↦ ?_, fun hinj ↦ ?_⟩
  · by_contra hne
    have hpos : 0 < dotProduct (a - b) ((Ψᵀ * W * Ψ) *ᵥ (a - b)) := by
      simpa only [star_trivial] using hpd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    have hquad : dotProduct (a - b) ((Ψᵀ * W * Ψ) *ᵥ (a - b)) =
        Matrix.qNormSq W (Ψ *ᵥ (a - b)) := by
      rw [Matrix.qNormSq_def, Matrix.qInner_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad, Matrix.mulVec_sub, hab, sub_self, Matrix.qNormSq_zero] at hpos
    exact lt_irrefl 0 hpos
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hW.conjTranspose_mul_mul_same hinj

/-- **Positive-definiteness characterization of the reduced Petrov–Galerkin matrix** for
`W.PosDef`. -/
theorem posDef_pgReducedMatrix_pgTestMatrix_iff {W : Matrix ι ι ℝ} (hW : W.PosDef)
    (T_h Lbar_h : Matrix ι ι ℝ) (U_k : Matrix ι (Fin k) ℝ) :
    (pgReducedMatrix W (pgTestMatrix T_h Lbar_h U_k) T_h Lbar_h U_k).PosDef ↔
      Function.Injective (pgTestMatrix T_h Lbar_h U_k).mulVec := by
  rw [pgReducedMatrix_pgTestMatrix]; exact posDef_transpose_mul_mul_iff_mulVec_injective hW _

/-- Closed-form optimal generalized coordinate vector
$(\mathbf{\Psi}^\top \mathbf{W} \mathbf{\Psi})^{-1} \mathbf{\Psi}^\top \mathbf{W}
(\bar{\mathcal{T}}_h^n v_{\mathrm{prev}} + \bar{\mathbf{Q}}_h^n)$. -/
noncomputable def pgOptimalCoords (W T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) : Fin k → ℝ :=
  (pgReducedMatrix W (pgTestMatrix T_h Lbar_h U_k) T_h Lbar_h U_k)⁻¹ *ᵥ
    pgReducedRHS W (pgTestMatrix T_h Lbar_h U_k) Tbar_h Qbar_h prev
/-- Definitional expansion of `Papers.arxiv_2308_15375.pgOptimalCoords`. -/
theorem pgOptimalCoords_def (W T_h Tbar_h Lbar_h : Matrix ι ι ℝ)
    (Qbar_h prev : ι → ℝ) (U_k : Matrix ι (Fin k) ℝ) :
    pgOptimalCoords W T_h Tbar_h Lbar_h Qbar_h prev U_k =
      (pgReducedMatrix W (pgTestMatrix T_h Lbar_h U_k) T_h Lbar_h U_k)⁻¹ *ᵥ
        pgReducedRHS W (pgTestMatrix T_h Lbar_h U_k) Tbar_h Qbar_h prev := by rfl

/-- When the reduced Petrov–Galerkin matrix is invertible (`IsUnit`), `SatisfiesProjectedNBTE`
holds at `Λ` iff `Λ = pgOptimalCoords W T_h Tbar_h Lbar_h Qbar_h prev U_k`. -/
theorem satisfiesProjectedNBTE_iff_eq_pgOptimalCoords
    {W T_h Lbar_h : Matrix ι ι ℝ} (Tbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    {U_k : Matrix ι (Fin k) ℝ}
    (hG : IsUnit (pgReducedMatrix W (pgTestMatrix T_h Lbar_h U_k) T_h Lbar_h U_k))
    (Λ : Fin k → ℝ) :
    SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k) T_h Tbar_h Lbar_h Qbar_h prev U_k Λ ↔
      Λ = pgOptimalCoords W T_h Tbar_h Lbar_h Qbar_h prev U_k := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hG
  rw [satisfiesProjectedNBTE_iff_pgReducedMatrix_mulVec, pgOptimalCoords_def]
  exact ⟨fun h ↦ by rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec],
    fun h ↦ by rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩

end OptimalityAndExistence

section ReducedSPDAndUniqueness

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- Injectivity of `(pgTestMatrix T_h Lbar_h U_k).mulVec` whenever `IsUnit (T_h + Lbar_h)` and
`Matrix.IsQOrthonormal W U_k`. -/
theorem mulVec_pgTestMatrix_injective_of_isUnit_of_isQOrthonormal
    {W T_h Lbar_h : Matrix ι ι ℝ} {U_k : Matrix ι (Fin k) ℝ}
    (hTL : IsUnit (T_h + Lbar_h)) (hU : Matrix.IsQOrthonormal W U_k) :
    Function.Injective (pgTestMatrix T_h Lbar_h U_k).mulVec := fun a b hab ↦ by
  change pgTestMatrix T_h Lbar_h U_k *ᵥ a = pgTestMatrix T_h Lbar_h U_k *ᵥ b at hab
  rw [pgTestMatrix_mulVec, pgTestMatrix_mulVec] at hab
  exact hU.mulVec_injective ((Matrix.mulVec_injective_iff_isUnit.mpr hTL) hab)

/-- **Reduced Petrov–Galerkin symmetric positive definiteness**: when `W.PosDef`,
`IsUnit (T_h + Lbar_h)`, and `Matrix.IsQOrthonormal W U_k`, the reduced $k \times k$ operator is
symmetric positive definite. -/
theorem posDef_pgReducedMatrix_of_isUnit_of_isQOrthonormal
    {W T_h Lbar_h : Matrix ι ι ℝ} {U_k : Matrix ι (Fin k) ℝ}
    (hW : W.PosDef) (hTL : IsUnit (T_h + Lbar_h)) (hU : Matrix.IsQOrthonormal W U_k) :
    (pgReducedMatrix W (pgTestMatrix T_h Lbar_h U_k) T_h Lbar_h U_k).PosDef :=
  (posDef_pgReducedMatrix_pgTestMatrix_iff hW T_h Lbar_h U_k).mpr
    (mulVec_pgTestMatrix_injective_of_isUnit_of_isQOrthonormal hTL hU)

/-- Nonsingularity (`IsUnit`) of the $k \times k$ reduced Petrov–Galerkin matrix when `W.PosDef`,
`IsUnit (T_h + Lbar_h)`, and `Matrix.IsQOrthonormal W U_k`. -/
theorem isUnit_pgReducedMatrix_of_isUnit_of_isQOrthonormal
    {W T_h Lbar_h : Matrix ι ι ℝ} {U_k : Matrix ι (Fin k) ℝ}
    (hW : W.PosDef) (hTL : IsUnit (T_h + Lbar_h)) (hU : Matrix.IsQOrthonormal W U_k) :
    IsUnit (pgReducedMatrix W (pgTestMatrix T_h Lbar_h U_k) T_h Lbar_h U_k) :=
  (posDef_pgReducedMatrix_of_isUnit_of_isQOrthonormal hW hTL hU).isUnit

/-- Under `W.PosDef`, `IsUnit (T_h + Lbar_h)`, and `Matrix.IsQOrthonormal W U_k`,
`pgOptimalCoords` strictly minimizes `Matrix.qNormSq W` against every `ζ ≠ pgOptimalCoords ...`. -/
theorem qNormSq_nbteResidual_pgOptimalCoords_lt
    {W T_h Lbar_h : Matrix ι ι ℝ} (Tbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    {U_k : Matrix ι (Fin k) ℝ}
    (hW : W.PosDef) (hTL : IsUnit (T_h + Lbar_h)) (hU : Matrix.IsQOrthonormal W U_k)
    {ζ : Fin k → ℝ} (hζ : ζ ≠ pgOptimalCoords W T_h Tbar_h Lbar_h Qbar_h prev U_k) :
    Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev
        (U_k *ᵥ pgOptimalCoords W T_h Tbar_h Lbar_h Qbar_h prev U_k)) <
      Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ)) := by
  have hG := isUnit_pgReducedMatrix_of_isUnit_of_isQOrthonormal hW hTL hU
  have hproj := (satisfiesProjectedNBTE_iff_eq_pgOptimalCoords Tbar_h Qbar_h prev hG _).mpr rfl
  rw [pythagorean_qNormSq_nbteResidual (isSymm_of_posSemidef_aux hW.posSemidef) hproj ζ]
  have hinj := mulVec_pgTestMatrix_injective_of_isUnit_of_isQOrthonormal hTL hU
  have hne : pgTestMatrix T_h Lbar_h U_k *ᵥ
      (ζ - pgOptimalCoords W T_h Tbar_h Lbar_h Qbar_h prev U_k) ≠ 0 := fun h ↦
    sub_ne_zero.mpr hζ (hinj (h.trans (Matrix.mulVec_zero _).symm))
  linarith [Matrix.qNormSq_pos hW hne]

/-- **Unique solvability of the projected NBTE system**: when `W.PosDef`, `IsUnit (T_h + Lbar_h)`,
and `Matrix.IsQOrthonormal W U_k`, `pgOptimalCoords` is the unique solution of
`SatisfiesProjectedNBTE`. -/
theorem existsUnique_satisfiesProjectedNBTE
    {W T_h Lbar_h : Matrix ι ι ℝ} (Tbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    {U_k : Matrix ι (Fin k) ℝ}
    (hW : W.PosDef) (hTL : IsUnit (T_h + Lbar_h)) (hU : Matrix.IsQOrthonormal W U_k) :
    ∃! Λ : Fin k → ℝ,
      SatisfiesProjectedNBTE W (pgTestMatrix T_h Lbar_h U_k)
        T_h Tbar_h Lbar_h Qbar_h prev U_k Λ := by
  have hG := isUnit_pgReducedMatrix_of_isUnit_of_isQOrthonormal hW hTL hU
  exact ⟨pgOptimalCoords W T_h Tbar_h Lbar_h Qbar_h prev U_k,
    (satisfiesProjectedNBTE_iff_eq_pgOptimalCoords Tbar_h Qbar_h prev hG _).mpr rfl,
    fun Λ hΛ ↦ (satisfiesProjectedNBTE_iff_eq_pgOptimalCoords Tbar_h Qbar_h prev hG Λ).mp hΛ⟩

/-- **Unique global $\mathbf{W}$-norm residual minimizer** under `W.PosDef`,
`IsUnit (T_h + Lbar_h)`, and `Matrix.IsQOrthonormal W U_k`. -/
theorem existsUnique_qNormSq_nbteResidual_minimizer
    {W T_h Lbar_h : Matrix ι ι ℝ} (Tbar_h : Matrix ι ι ℝ) (Qbar_h prev : ι → ℝ)
    {U_k : Matrix ι (Fin k) ℝ}
    (hW : W.PosDef) (hTL : IsUnit (T_h + Lbar_h)) (hU : Matrix.IsQOrthonormal W U_k) :
    ∃! Λ : Fin k → ℝ, ∀ ζ : Fin k → ℝ,
      Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ Λ)) ≤
        Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h prev (U_k *ᵥ ζ)) := by
  simp_rw [← satisfiesProjectedNBTE_iff_forall_qNormSq_le hW T_h Tbar_h Lbar_h Qbar_h prev U_k]
  exact existsUnique_satisfiesProjectedNBTE Tbar_h Qbar_h prev hW hTL hU

end ReducedSPDAndUniqueness

/-! ### 4. Concrete SCB Phase-Space Instantiation -/

section SCBPhaseSpaceInstantiation

/-- Row-reindexing preservation of `Matrix.IsQOrthonormal` along any equivalence `e : ι₁ ≃ ι₂`. -/
theorem isQOrthonormal_submatrix_equiv {ι₁ ι₂ r : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq r] (e : ι₁ ≃ ι₂) (Q : Matrix ι₂ ι₂ ℝ) (V : Matrix ι₂ r ℝ) :
    Matrix.IsQOrthonormal (Q.submatrix e e) (V.submatrix e id) ↔ Matrix.IsQOrthonormal Q V := by
  rw [Matrix.isQOrthonormal_def, Matrix.isQOrthonormal_def]
  have hprod : (V.submatrix e id)ᵀ * Q.submatrix e e * V.submatrix e id = Vᵀ * Q * V := by
    ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    refine (Equiv.sum_comp e fun i₂ ↦ (∑ j₁ : ι₁, V (e j₁) a * Q (e j₁) i₂) * V i₂ b).trans ?_
    exact Finset.sum_congr rfl fun i₂ _ ↦ congrArg (· * V i₂ b)
      (Equiv.sum_comp e fun j₂ ↦ V j₂ a * Q j₂ i₂)
  rw [hprod]

/-- Phase-space POD basis matrix on `Fin G × Fin M × Fin X × Fin C`, pulling back
`podBasisMatrix (scbWeightDiagFlat G w S) Uhat` along `phaseFinEquiv G M X C`. -/
noncomputable def scbPodBasisMatrix (G : ℕ) {M X C r : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin C → ℝ) (Uhat : Matrix (Fin (G * M * X * C)) (Fin r) ℝ) :
    Matrix (Fin G × Fin M × Fin X × Fin C) (Fin r) ℝ :=
  (podBasisMatrix (scbWeightDiagFlat G w S) Uhat).submatrix (phaseFinEquiv G M X C) id
/-- Definitional expansion of `Papers.arxiv_2308_15375.scbPodBasisMatrix`. -/
theorem scbPodBasisMatrix_def (G : ℕ) {M X C r : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin C → ℝ) (Uhat : Matrix (Fin (G * M * X * C)) (Fin r) ℝ) :
    scbPodBasisMatrix G w S Uhat =
      (podBasisMatrix (scbWeightDiagFlat G w S) Uhat).submatrix (phaseFinEquiv G M X C) id := by rfl
@[simp, grind =] theorem scbPodBasisMatrix_apply (G : ℕ) {M X C r : ℕ} (w : Fin M → ℝ)
    (S : Fin X → Fin C → ℝ) (Uhat : Matrix (Fin (G * M * X * C)) (Fin r) ℝ)
    (idx : Fin G × Fin M × Fin X × Fin C) (l : Fin r) :
    scbPodBasisMatrix G w S Uhat idx l =
      (Real.sqrt (w idx.2.1 * S idx.2.2.1 idx.2.2.2))⁻¹ * Uhat (phaseFinEquiv G M X C idx) l := by
  simp [scbPodBasisMatrix_def]

/-- `(scbWeightMatrix G w S)`-orthonormality of `scbPodBasisMatrix G w S D.U` for positive `w` and
`S`. -/
theorem isQOrthonormal_scbPodBasisMatrix {G M X C N r : ℕ} {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    {S : Fin X → Fin C → ℝ} (hS : ∀ i α, 0 < S i α)
    {Ahat : Matrix (Fin (G * M * X * C)) (Fin N) ℝ}
    {D : Matrix.CompactSVD (G * M * X * C) N r} (hD : D.IsCompactSVD Ahat) :
    Matrix.IsQOrthonormal (scbWeightMatrix G w S) (scbPodBasisMatrix G w S D.U) := by
  have hdx : ∀ p : Fin (G * M * X * C), 0 < scbWeightDiagFlat G w S p := fun p ↦ by
    rw [scbWeightDiagFlat_apply, scbWeightDiag_apply]; exact mul_pos (hw _) (hS _ _)
  rw [← scbWeightMatrixFlat_submatrix_phaseFinEquiv G w S, scbPodBasisMatrix_def,
    isQOrthonormal_submatrix_equiv, scbWeightMatrixFlat_def]
  exact isQOrthonormal_podBasisMatrix hdx hD

/-- `(scbWeightMatrix G w S)`-orthonormality of the rank-`k` truncated phase-space POD basis
(`hk : k ≤ r`). -/
theorem isQOrthonormal_scbPodBasisMatrix_trunc {G M X C N r k : ℕ} {w : Fin M → ℝ}
    (hw : ∀ m, 0 < w m) {S : Fin X → Fin C → ℝ} (hS : ∀ i α, 0 < S i α)
    {Ahat : Matrix (Fin (G * M * X * C)) (Fin N) ℝ}
    {D : Matrix.CompactSVD (G * M * X * C) N r} (hD : D.IsCompactSVD Ahat) (hk : k ≤ r) :
    Matrix.IsQOrthonormal (scbWeightMatrix G w S)
      (scbPodBasisMatrix G w S (D.U.submatrix id (Fin.castLE hk))) := by
  have hdx : ∀ p : Fin (G * M * X * C), 0 < scbWeightDiagFlat G w S p := fun p ↦ by
    rw [scbWeightDiagFlat_apply, scbWeightDiag_apply]; exact mul_pos (hw _) (hS _ _)
  rw [← scbWeightMatrixFlat_submatrix_phaseFinEquiv G w S, scbPodBasisMatrix_def,
    isQOrthonormal_submatrix_equiv, scbWeightMatrixFlat_def]
  exact isQOrthonormal_podBasisMatrix_trunc hdx hD hk

/-- **Unconditional Petrov–Galerkin NBTE well-posedness on any single-cell polygonal SCB mesh**. -/
theorem existsUnique_projectedNBTE_singleCell {G M X C N r k : ℕ}
    (mesh : CornerCellMesh X C) (hw_mesh : mesh.IsWellFormed)
    (hnp : ∀ i α, mesh.neighborPlus i α = none) (hnm : ∀ i α, mesh.neighborMinus i α = none)
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) {c dt : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin X → ℝ) (hκ : ∀ g i, 0 ≤ κ g i)
    (B_bar φ_cell_prev φ_cell_curr : Fin G → Fin X → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin X → Fin C → ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin X × Fin C) → ℝ)
    {Ahat : Matrix (Fin (G * M * X * C)) (Fin N) ℝ}
    {D : Matrix.CompactSVD (G * M * X * C) N r} (hD : D.IsCompactSVD Ahat) (hk : k ≤ r) :
    (let W := scbWeightMatrix G w mesh.area;
      let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
      let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_cell_prev φ_cell_curr
      let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_cell_curr
      let Qbar_h := nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus
      let U_k := scbPodBasisMatrix G w mesh.area (D.U.submatrix id (Fin.castLE hk))
      let Ψ := pgTestMatrix T_h Lbar_h U_k
      W.PosDef ∧ Matrix.IsQOrthonormal W U_k ∧ (pgReducedMatrix W Ψ T_h Lbar_h U_k).PosDef ∧
        IsUnit (pgReducedMatrix W Ψ T_h Lbar_h U_k) ∧
        ∃! Λ : Fin k → ℝ, SatisfiesProjectedNBTE W Ψ T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ ∧
          ∀ ζ : Fin k → ℝ,
            Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ)) ≤
              Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ ζ))) := by
  intro W T_h Tbar_h Lbar_h Qbar_h U_k Ψ
  have hW : W.PosDef := posDef_scbWeightMatrix G hw hw_mesh.area_pos
  have hU : Matrix.IsQOrthonormal W U_k :=
    isQOrthonormal_scbPodBasisMatrix_trunc hw hw_mesh.area_pos hD hk
  have hTL : IsUnit (T_h + Lbar_h) :=
    isUnit_scbTimeMatrix_add_nbteTransportMatrix_singleCell mesh hw_mesh hc hdt Ω₂ κ hκ
      φ_cell_curr hnp hnm
  have hGpd := posDef_pgReducedMatrix_of_isUnit_of_isQOrthonormal hW hTL hU
  obtain ⟨Λ₀, hΛ₀, huniq⟩ := existsUnique_satisfiesProjectedNBTE Tbar_h Qbar_h Ibar_prev hW hTL hU
  exact ⟨hW, hU, hGpd, hGpd.isUnit, Λ₀, ⟨hΛ₀, (satisfiesProjectedNBTE_iff_forall_qNormSq_le hW
    T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ₀).mp hΛ₀⟩, fun Λ hΛ ↦ huniq Λ hΛ.1⟩

/-- **Concrete 2D rectangular SCB phase-space Petrov–Galerkin well-posedness and optimality**:
on `rectCornerCellMesh 1 1 dx dy` (`Fin G × Fin M × Fin 1 × Fin 4`), the reduced $k \times k$
Petrov–Galerkin operator is SPD and admits a unique global `W`-norm residual minimizer `Λ`. -/
theorem existsUnique_projectedNBTE_rectSingleCell {G M N r k : ℕ}
    {dx dy c dt : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (hc : 0 < c) (hdt : 0 < dt)
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin 1 → ℝ) (hκ : ∀ g i, 0 ≤ κ g i)
    (B_bar φ_cell_prev φ_cell_curr : Fin G → Fin 1 → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin 1 → Fin 4 → ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin 1 × Fin 4) → ℝ)
    {Ahat : Matrix (Fin (G * M * 1 * 4)) (Fin N) ℝ}
    {D : Matrix.CompactSVD (G * M * 1 * 4) N r} (hD : D.IsCompactSVD Ahat) (hk : k ≤ r) :
    (let mesh : CornerCellMesh 1 4 := rectCornerCellMesh 1 1 dx dy;
      let W := scbWeightMatrix G w mesh.area
      let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
      let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_cell_prev φ_cell_curr
      let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_cell_curr
      let Qbar_h := nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus
      let U_k := scbPodBasisMatrix G w mesh.area (D.U.submatrix id (Fin.castLE hk))
      let Ψ := pgTestMatrix T_h Lbar_h U_k
      W.PosDef ∧ Matrix.IsQOrthonormal W U_k ∧ (pgReducedMatrix W Ψ T_h Lbar_h U_k).PosDef ∧
        IsUnit (pgReducedMatrix W Ψ T_h Lbar_h U_k) ∧
        ∃! Λ : Fin k → ℝ, SatisfiesProjectedNBTE W Ψ T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ ∧
          ∀ ζ : Fin k → ℝ,
            Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ)) ≤
              Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ ζ))) :=
  existsUnique_projectedNBTE_singleCell (rectCornerCellMesh 1 1 dx dy)
    (isWellFormed_rectCornerCellMesh 1 1 hdx hdy)
    (rectCornerCellMesh_neighborPlus_singleCell dx dy)
    (rectCornerCellMesh_neighborMinus_singleCell dx dy)
    hw hc hdt Ω₂ κ hκ B_bar φ_cell_prev φ_cell_curr I_inPlus I_inMinus Ibar_prev hD hk

/-- **End-to-end snapshot-to-ROM well-posedness on `rectCornerCellMesh 1 1 dx dy`** via
`Matrix.canonicalThinSVD` of `weightedSnapshotMatrix`, including weighted snapshot optimality. -/
theorem existsUnique_projectedNBTE_rectSingleCell_fromSnapshots {G M N k : ℕ}
    {dx dy c dt : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (hc : 0 < c) (hdt : 0 < dt)
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (Ω₂ : Fin M → EuclideanSpace ℝ (Fin 2)) (κ : Fin G → Fin 1 → ℝ) (hκ : ∀ g i, 0 ≤ κ g i)
    (B_bar φ_cell_prev φ_cell_curr : Fin G → Fin 1 → ℝ)
    (I_inPlus I_inMinus : Fin G → Fin M → Fin 1 → Fin 4 → ℝ)
    (Ibar_prev : (Fin G × Fin M × Fin 1 × Fin 4) → ℝ)
    (dt_snap : Fin N → ℝ) (hdt_snap : ∀ n, 0 < dt_snap n)
    (A : Matrix (Fin (G * M * 1 * 4)) (Fin N) ℝ)
    (hk : k ≤ min (G * M * 1 * 4) N) :
    (let mesh : CornerCellMesh 1 4 := rectCornerCellMesh 1 1 dx dy;
      let W := scbWeightMatrix G w mesh.area
      let W_flat := scbWeightMatrixFlat G w mesh.area
      let Ahat := weightedSnapshotMatrix (scbWeightDiagFlat G w mesh.area) dt_snap A
      let D := Matrix.canonicalThinSVD Ahat
      let T_h := scbTimeMatrix (G := G) (M := M) mesh c dt
      let Tbar_h := nbteTimePrevMatrix (G := G) (M := M) mesh c dt φ_cell_prev φ_cell_curr
      let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_cell_curr
      let Qbar_h := nbteSourceVec mesh Ω₂ κ B_bar φ_cell_curr I_inPlus I_inMinus
      let Uk_flat := podBasisMatrix (scbWeightDiagFlat G w mesh.area)
        (D.U.submatrix id (Fin.castLE hk))
      let U_k := scbPodBasisMatrix G w mesh.area (D.U.submatrix id (Fin.castLE hk))
      let Ψ := pgTestMatrix T_h Lbar_h U_k
      D.IsOrderedThinSVD Ahat ∧ W.PosDef ∧ Matrix.IsQOrthonormal W U_k ∧
        ((∑ n : Fin N, dt_snap n * Matrix.qNormSq W_flat
            ((fun p ↦ A p n) - Matrix.qOrthProj W_flat Uk_flat *ᵥ (fun p ↦ A p n))) =
          (∑ l : Fin (min (G * M * 1 * 4) N) with k ≤ l.1, D.s l ^ 2) ∧
          ∀ (B_cand : Matrix (Fin (G * M * 1 * 4)) (Fin k) ℝ) (Λ_cand : Fin N → Fin k → ℝ),
            (∑ l : Fin (min (G * M * 1 * 4) N) with k ≤ l.1, D.s l ^ 2) ≤
              ∑ n : Fin N, dt_snap n * Matrix.qNormSq W_flat
                ((fun p ↦ A p n) - B_cand *ᵥ Λ_cand n)) ∧
        (pgReducedMatrix W Ψ T_h Lbar_h U_k).PosDef ∧
        ∃! Λ : Fin k → ℝ, SatisfiesProjectedNBTE W Ψ T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ ∧
          ∀ ζ : Fin k → ℝ,
            Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ)) ≤
              Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ ζ))) := by
  intro mesh W W_flat Ahat D T_h Tbar_h Lbar_h Qbar_h Uk_flat U_k Ψ
  have hw_mesh := isWellFormed_rectCornerCellMesh 1 1 hdx hdy
  have hdx_flat : ∀ p, 0 < scbWeightDiagFlat G w mesh.area p := fun p ↦ by
    rw [scbWeightDiagFlat_apply, scbWeightDiag_apply]; exact mul_pos (hw _) (hw_mesh.area_pos _ _)
  have hthin : D.IsOrderedThinSVD Ahat := Matrix.isOrderedThinSVD_canonicalThinSVD Ahat
  have hopt := podSnapshotOptimality hdx_flat hdt_snap A hthin hk
  rw [← scbWeightMatrixFlat_def] at hopt
  obtain ⟨hW, hU, hGpd, _, hex⟩ := existsUnique_projectedNBTE_rectSingleCell
    hdx hdy hc hdt hw Ω₂ κ hκ B_bar φ_cell_prev φ_cell_curr I_inPlus I_inMinus Ibar_prev
    ((Matrix.CompactSVD.isOrderedThinSVD_iff D Ahat).mp hthin).1 hk
  exact ⟨hthin, hW, hU, hopt, hGpd, hex⟩

/-- **Non-vacuity witness on the 2D rectangular SCB phase space**: `16` phase-space unknowns
reduced to rank `k = 2` with unit-norm 2D directions `Ω₂`, quadrature weights summing to `4π`,
positive zeroth moments and temporal snapshot weights, angle-normalized positive snapshots, and
unique nonzero solution `Λ ≠ 0` achieving zero residual. -/
theorem exists_nontrivial_projectedNBTE_rectSingleCell :
    ∃ (w : Fin 4 → ℝ) (Ω₂ : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (κ B_bar φ_prev φ_curr : Fin 1 → Fin 1 → ℝ)
      (I_inPlus I_inMinus : Fin 1 → Fin 4 → Fin 1 → Fin 4 → ℝ)
      (Ibar_prev : (Fin 1 × Fin 4 × Fin 1 × Fin 4) → ℝ)
      (dt_snap : Fin 2 → ℝ) (A : Matrix (Fin (1 * 4 * 1 * 4)) (Fin 2) ℝ) (Λ : Fin 2 → ℝ),
      (let mesh : CornerCellMesh 1 4 := rectCornerCellMesh 1 1 1 1;
        let W := scbWeightMatrix 1 w mesh.area
        let Ahat := weightedSnapshotMatrix (scbWeightDiagFlat 1 w mesh.area) dt_snap A
        let D := Matrix.canonicalThinSVD Ahat
        let hk : 2 ≤ min (1 * 4 * 1 * 4) 2 := le_rfl
        let T_h := scbTimeMatrix (G := 1) (M := 4) mesh 1 1
        let Tbar_h := nbteTimePrevMatrix (G := 1) (M := 4) mesh 1 1 φ_prev φ_curr
        let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_curr
        let Qbar_h := nbteSourceVec mesh Ω₂ κ B_bar φ_curr I_inPlus I_inMinus
        let U_k := scbPodBasisMatrix 1 w mesh.area (D.U.submatrix id (Fin.castLE hk))
        let Ψ := pgTestMatrix T_h Lbar_h U_k
        (∀ m, 0 < w m) ∧ (∑ m, w m = 4 * Real.pi) ∧ (∀ m, ‖Ω₂ m‖ = 1) ∧
        (∀ g i, 0 < κ g i) ∧ (∀ g i, 0 < φ_prev g i) ∧ (∀ g i, 0 < φ_curr g i) ∧
        (∀ n, 0 < dt_snap n) ∧ (∀ p n, 0 < A p n) ∧
        (∀ g i α n, ∑ m : Fin 4, w m * A (phaseFinEquiv 1 4 1 4 (g, m, i, α)) n = 1) ∧
        W.PosDef ∧ Matrix.IsQOrthonormal W U_k ∧ (pgReducedMatrix W Ψ T_h Lbar_h U_k).PosDef ∧
        Λ ≠ 0 ∧ SatisfiesProjectedNBTE W Ψ T_h Tbar_h Lbar_h Qbar_h Ibar_prev U_k Λ ∧
        nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ) = 0 ∧
        Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev (U_k *ᵥ Λ)) <
          Matrix.qNormSq W (nbteResidual T_h Tbar_h Lbar_h Qbar_h Ibar_prev 0)) := by
  let c₀ : ℝ := (4 * Real.pi)⁻¹
  have hpi4 : 0 < 4 * Real.pi := by positivity
  have hc₀_pos : 0 < c₀ := inv_pos.mpr hpi4
  let w : Fin 4 → ℝ := fun _ ↦ Real.pi
  let Ω₂ : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![unitVecX, -unitVecX, unitVecY, -unitVecY]
  let κ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let B_bar : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ c₀
  let φ_prev : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let φ_curr : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  let I_inPlus : Fin 1 → Fin 4 → Fin 1 → Fin 4 → ℝ := fun _ _ _ _ ↦ c₀
  let I_inMinus : Fin 1 → Fin 4 → Fin 1 → Fin 4 → ℝ := fun _ _ _ _ ↦ c₀
  let v_eq : (Fin 1 × Fin 4 × Fin 1 × Fin 4) → ℝ := fun _ ↦ c₀
  let dt_snap : Fin 2 → ℝ := fun _ ↦ 1
  let A : Matrix (Fin (1 * 4 * 1 * 4)) (Fin 2) ℝ := fun _ _ ↦ c₀
  have hw : ∀ m : Fin 4, 0 < w m := fun _ ↦ Real.pi_pos
  have hw_sum : ∑ m : Fin 4, w m = 4 * Real.pi := by simp [w]
  have hΩ_norm : ∀ m : Fin 4, ‖Ω₂ m‖ = 1 := fun m ↦ by
    fin_cases m <;> simp [Ω₂, norm_unitVecX, norm_unitVecY]
  have hκ_pos : ∀ (g : Fin 1) (i : Fin 1), 0 < κ g i := fun _ _ ↦ zero_lt_one
  have hκ_nn : ∀ (g : Fin 1) (i : Fin 1), 0 ≤ κ g i := fun _ _ ↦ zero_le_one
  have hA_pos : ∀ (p : Fin (1 * 4 * 1 * 4)) (n : Fin 2), 0 < A p n := fun _ _ ↦ hc₀_pos
  have hA_norm : ∀ (g : Fin 1) (i : Fin 1) (α : Fin 4) (n : Fin 2),
      ∑ m : Fin 4, w m * A (phaseFinEquiv 1 4 1 4 (g, m, i, α)) n = 1 := fun _ _ _ _ ↦ by
    simp only [A, ← Finset.sum_mul, hw_sum, c₀, mul_inv_cancel₀ hpi4.ne']
  let hk : 2 ≤ min (1 * 4 * 1 * 4) 2 := le_rfl
  let mesh : CornerCellMesh 1 4 := rectCornerCellMesh 1 1 1 1
  have hw_mesh : mesh.IsWellFormed := isWellFormed_rectCornerCellMesh 1 1 zero_lt_one zero_lt_one
  let W := scbWeightMatrix 1 w mesh.area
  let Ahat := weightedSnapshotMatrix (scbWeightDiagFlat 1 w mesh.area) dt_snap A
  let D := Matrix.canonicalThinSVD Ahat
  let T_h := scbTimeMatrix (G := 1) (M := 4) mesh 1 1
  let Tbar_h := nbteTimePrevMatrix (G := 1) (M := 4) mesh 1 1 φ_prev φ_curr
  let Lbar_h := nbteTransportMatrix mesh Ω₂ κ φ_curr
  let Qbar_h := nbteSourceVec mesh Ω₂ κ B_bar φ_curr I_inPlus I_inMinus
  let U_k := scbPodBasisMatrix 1 w mesh.area (D.U.submatrix id (Fin.castLE hk))
  let Ψ := pgTestMatrix T_h Lbar_h U_k
  obtain ⟨hthin, hW, hU, _, hGpd, ⟨Λ, ⟨hproj, hmin⟩, _⟩⟩ :=
    existsUnique_projectedNBTE_rectSingleCell_fromSnapshots
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one hw Ω₂ κ hκ_nn
      B_bar φ_prev φ_curr I_inPlus I_inMinus v_eq dt_snap (fun _ ↦ zero_lt_one) A hk
  have hveq_res : nbteResidual T_h Tbar_h Lbar_h Qbar_h v_eq v_eq = 0 := by
    have hnorm_vc : normCornerIntensity φ_curr v_eq = v_eq := by ext ⟨g, m, i, α⟩; simp [φ_curr]
    have hnorm_vp : normCornerIntensity φ_prev v_eq = v_eq := by ext ⟨g, m, i, α⟩; simp [φ_prev]
    have hnorm_B : normCellPlanck φ_curr B_bar = B_bar := by
      ext g i; change c₀ / 1 = c₀; exact div_one c₀
    have hscb : SatisfiesSCBScheme mesh 1 1 Ω₂ κ B_bar I_inPlus I_inMinus v_eq v_eq := by
      rw [satisfiesSCBScheme_iff]; intro g m i α
      rw [satisfiesSCBCornerEq_iff, scbUpstreamPlus_def, scbUpstreamMinus_def,
        scbInternalHalfPlus_def, scbInternalHalfMinus_def,
        rectCornerCellMesh_neighborPlus_singleCell 1 1 i α,
        rectCornerCellMesh_neighborMinus_singleCell 1 1 i α]
      simp only [v_eq, I_inPlus, I_inMinus, sub_self, mul_zero, zero_add, ite_self]
      have hsum0 : ⟪Ω₂ m, mesh.edgeVecPlus i α + mesh.edgeVecMinus i α +
          mesh.edgeVecHalfPlus i α + mesh.edgeVecHalfMinus i α⟫_ℝ = 0 := by
        rw [hw_mesh.edgeVec_sum_zero i α, inner_zero_right]
      simp only [inner_add_right] at hsum0; linarith [congrArg (· * c₀) hsum0]
    have hbridge := (nbteResidual_scb_normCornerIntensity_eq_zero_iff mesh 1 1 Ω₂ κ B_bar
      φ_prev φ_curr I_inPlus I_inMinus v_eq v_eq (fun _ _ ↦ one_ne_zero)
      (fun _ _ ↦ one_ne_zero)).mpr hscb
    simpa only [hnorm_vc, hnorm_vp, hnorm_B] using hbridge
  have hex_veq : ∃ ζ₀ : Fin 2 → ℝ, U_k *ᵥ ζ₀ = v_eq := by
    have hAhat_eq : Ahat = D.eval := ((Matrix.CompactSVD.isCompactSVD_def D Ahat).mp
      ((Matrix.CompactSVD.isOrderedThinSVD_iff D Ahat).mp hthin).1).2.2.2
    let ζ₀ : Fin 2 → ℝ := fun l ↦ (Matrix.diagonal D.s * D.Vᵀ) (Fin.castLE hk l) 0
    refine ⟨ζ₀, ?_⟩
    ext idx
    let p := phaseFinEquiv 1 4 1 4 idx
    have hdx_pos : 0 < w idx.2.1 * mesh.area idx.2.2.1 idx.2.2.2 :=
      mul_pos (hw idx.2.1) (hw_mesh.area_pos idx.2.2.1 idx.2.2.2)
    have hDU : ∑ l : Fin 2, D.U p (Fin.castLE hk l) * ζ₀ l = Ahat p 0 := by
      have hcol : Ahat p 0 = ∑ q, D.U p q * (Matrix.diagonal D.s * D.Vᵀ) q 0 := by
        rw [hAhat_eq, Matrix.CompactSVD.eval_def, Matrix.mul_assoc, Matrix.mul_apply]
      rw [hcol]
      exact Finset.sum_bij (fun l _ ↦ Fin.castLE hk l) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)
        (fun q _ ↦ ⟨⟨q.1, q.2⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
    have hAhat_p : Ahat p 0 = Real.sqrt (w idx.2.1 * mesh.area idx.2.2.1 idx.2.2.2) * c₀ := by
      change weightedSnapshotMatrix (scbWeightDiagFlat 1 w mesh.area) dt_snap A p 0 = _
      rw [weightedSnapshotMatrix_apply, scbWeightDiagFlat_phaseFinEquiv, scbWeightDiag_apply]
      simp [A, dt_snap]
    change (U_k *ᵥ ζ₀) idx = c₀
    simp only [U_k, Matrix.mulVec, dotProduct, scbPodBasisMatrix_apply, Matrix.submatrix_apply,
      id_eq]
    have hassoc : (∑ x : Fin 2, (Real.sqrt (w idx.2.1 * mesh.area idx.2.2.1 idx.2.2.2))⁻¹ *
        D.U (phaseFinEquiv 1 4 1 4 idx) (Fin.castLE hk x) * ζ₀ x) =
        (Real.sqrt (w idx.2.1 * mesh.area idx.2.2.1 idx.2.2.2))⁻¹ *
          ∑ x : Fin 2, D.U p (Fin.castLE hk x) * ζ₀ x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ mul_assoc _ _ _
    rw [hassoc, hDU, hAhat_p, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hdx_pos).ne']
  obtain ⟨ζ₀, hζ₀⟩ := hex_veq
  have hres_Λ : nbteResidual T_h Tbar_h Lbar_h Qbar_h v_eq (U_k *ᵥ Λ) = 0 := by
    have hle := hmin ζ₀; rw [hζ₀, hveq_res, Matrix.qNormSq_zero] at hle
    exact (Matrix.qNormSq_eq_zero_iff hW).mp
      (le_antisymm hle (Matrix.qNormSq_nonneg hW.posSemidef _))
  have hTL : IsUnit (T_h + Lbar_h) :=
    isUnit_scbTimeMatrix_add_nbteTransportMatrix_rectSingleCell
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one Ω₂ κ hκ_nn φ_curr
  have hres0_ne : nbteResidual T_h Tbar_h Lbar_h Qbar_h v_eq 0 ≠ 0 := fun hres0 ↦ by
    have hdiff := nbteResidual_sub T_h Tbar_h Lbar_h Qbar_h v_eq v_eq 0
    rw [hveq_res, hres0, sub_self, sub_zero] at hdiff
    have hv0 : v_eq = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hTL)
      (hdiff.symm.trans (Matrix.mulVec_zero (T_h + Lbar_h)).symm)
    exact hc₀_pos.ne' (congrFun hv0 (0, 0, 0, 0))
  have hΛ_ne : Λ ≠ 0 := fun h0 ↦ hres0_ne (by simpa only [h0, Matrix.mulVec_zero] using hres_Λ)
  refine ⟨w, Ω₂, κ, B_bar, φ_prev, φ_curr, I_inPlus, I_inMinus, v_eq, dt_snap, A, Λ,
    hw, hw_sum, hΩ_norm, hκ_pos, (fun _ _ ↦ zero_lt_one), (fun _ _ ↦ zero_lt_one),
    (fun _ ↦ zero_lt_one), hA_pos, hA_norm, hW, hU, hGpd, hΛ_ne, hproj, hres_Λ, ?_⟩
  rw [hres_Λ, Matrix.qNormSq_zero]; exact Matrix.qNormSq_pos hW hres0_ne

end SCBPhaseSpaceInstantiation

attribute [nolint defsWithUnderscore] nbteResidual pgTestMatrix pgTestCol pgTestCLM
  qNormSqResidualPodFDeriv SatisfiesProjectedNBTE pgReducedMatrix pgReducedRHS
  SatisfiesProjectedNBTEIC pgOptimalCoords scbPodBasisMatrix

end Papers.arxiv_2308_15375
