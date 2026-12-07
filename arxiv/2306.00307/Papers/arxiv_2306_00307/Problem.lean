module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianjin Yang, Houman Owhadi, "A Mini-Batch
   Method for Solving Nonlinear PDEs with Gaussian Processes", arXiv:2306.00307v3,
   https://arxiv.org/abs/2306.00307, DOI: https://doi.org/10.1137/23m1576372. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Problem Formulation, Covariance Operators, and PDE Collocation Reduction (`arXiv:2306.00307v3`)

This module formalizes the mathematical setting and Section 2 problem formulations of
Xianjin Yang and Houman Owhadi, *A Mini-Batch Method for Solving Nonlinear PDEs with Gaussian
Processes* (`arXiv:2306.00307v3`, `MinibatchGP.tex`):

1. **Covariance operator and RKHS bridge (`Notations`, `MinibatchGP.tex:293-301`)**:
   Canonical Riesz covariance operator `covOp U : StrongDual ℝ U ≃ₗᵢ[ℝ] U` on an
   arbitrary real Hilbert space `U`, satisfying symmetry, strict positivity, and the quadratic
   norm identity `‖u‖ ^ 2 = (covOp U).symm u u`, together with the identification
   `covOp U (RKHS.eval U x) = RKHS.kerFun U x 1` when `U` is a scalar-valued RKHS.
2. **Latent space, product constraints, and observation functionals (Section 2.2,
   `MinibatchGP.tex:352-399`)**:
   Finite-dimensional `L²`-product space `LatentSpace n`, product constraints
   `Optimization.productSet X`, vector evaluation `evalVec`, and L2 dual vector norm
   `dualVecNorm`.
3. **GP, relaxed, mini-batch, and PDE collocation objectives (Sections 2.1–2.2,
   `MinibatchGP.tex:303-399`)**:
   `gpObj`, `relaxedObj`, `sampleObj`, `miniBatchObj`, `miniBatchTupleObj`, `pdeCollocationObj`,
   the reduction from Section 2.1's nonlinear PDE collocation problem to `gpObj`, and
   Remark 2.1 on sublevel norm bounds and the full equivalence between
   unconstrained and constrained minimization of `relaxedObj` for sufficiently large `X`.

## Main declarations

- `covOp`, `covOp_inner`, `inner_covOp`, `covOp_symm_pair`, `covOp_pos`,
  `norm_sq_eq_covOp_symm`, `covOp_eval_eq_kerFun`, `covOp_eval_apply`.
- `LatentSpace`, `isCompact_productSet`, `zero_mem_productSet`.
- `evalVec`, `evalVecCLM`, `dualVecNorm`, `dualVecNorm_sq`, `norm_evalVec_le`.
- `gpObj`, `relaxedObj`, `sampleObj`, `miniBatchObj`, `miniBatchTupleObj`,
  `miniBatchObj_eq_avg_sampleObj`, `miniBatchTupleObj_eq_avg_sampleObj`,
  `relaxedObj_eq_avg_sampleObj`.
- `pdeCollocationFunctional`, `pdeCollocationMap`, `pdeCollocationObj`,
  `pdeCollocationObj_eq_gpObj`.
- `relaxedObj_le_zero`, `norm_sq_le_of_relaxedObj_le_zero`, `norm_sq_le_of_isMinOn_relaxedObj`,
  `latent_norm_sq_le_of_relaxedObj_le_zero`, `latent_norm_sq_le_of_isMinOn_relaxedObj`,
  `isMinOn_productSet_iff_isMinOn_univ`.

## Source correspondence

- `Notations` (`MinibatchGP.tex:293-301`): `covOp`, `covOp_symm_pair`, `covOp_pos`,
  `norm_sq_eq_covOp_symm`, `evalVec`, `dualVecNorm`, `norm_evalVec_le`.
- Subsection 2.1 (`MinibatchGP.tex:306-350`, Eq. (2.4)):
  `pdeCollocationFunctional`, `pdeCollocationMap`, `pdeCollocationObj`,
  `pdeCollocationObj_eq_gpObj`.
- Subsection 2.2 (`MinibatchGP.tex:352-399`, Eqs. (2.5)–(2.9)):
  `LatentSpace`, `isCompact_productSet`, `zero_mem_productSet`, `gpObj`, `relaxedObj`,
  `sampleObj`, `miniBatchObj`, `miniBatchTupleObj`.
- Remark 2.1 (`MinibatchGP.tex:376-389`, Eq. (2.8)):
  `relaxedObj_le_zero`, `norm_sq_le_of_relaxedObj_le_zero`, `norm_sq_le_of_isMinOn_relaxedObj`,
  `latent_norm_sq_le_of_relaxedObj_le_zero`, `latent_norm_sq_le_of_isMinOn_relaxedObj`,
  `isMinOn_productSet_iff_isMinOn_univ`.

## Formalization Notes

None in the definitions and Section 2 reductions formalized in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00307

open InnerProductSpace Set
open scoped BigOperators RealInnerProductSpace

/-! ### Covariance operator and RKHS correspondence -/

section CovarianceOperator

variable (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The canonical Riesz covariance operator
$\mathcal{K}_{\mathcal{U}} : \mathcal{U}^* \simeq \mathcal{U}$ on a real Hilbert space `U`,
realizing the duality pairing via the inner product of `U`. -/
def covOp : StrongDual ℝ U ≃ₗᵢ[ℝ] U :=
  (InnerProductSpace.toDual ℝ U).symm

/-- Definitional unfolding of `covOp`. -/
theorem covOp_def : covOp U = (InnerProductSpace.toDual ℝ U).symm := by rfl

variable {U}

/-- Duality-inner-product identity (left): `⟪covOp U ϕ, u⟫_ℝ = ϕ u`. -/
@[simp, grind =]
theorem covOp_inner (ϕ : StrongDual ℝ U) (u : U) : ⟪covOp U ϕ, u⟫_ℝ = ϕ u := by
  rw [covOp_def]
  exact InnerProductSpace.toDual_symm_apply

/-- Duality-inner-product identity (right): `⟪u, covOp U ϕ⟫_ℝ = ϕ u`. -/
@[simp, grind =]
theorem inner_covOp (u : U) (ϕ : StrongDual ℝ U) : ⟪u, covOp U ϕ⟫_ℝ = ϕ u := by
  rw [real_inner_comm, covOp_inner]

/-- Symmetry of the covariance operator: `ψ (covOp U ϕ) = ϕ (covOp U ψ)`. -/
theorem covOp_symm_pair (ϕ ψ : StrongDual ℝ U) : ψ (covOp U ϕ) = ϕ (covOp U ψ) := by
  calc ψ (covOp U ϕ) = ⟪covOp U ψ, covOp U ϕ⟫_ℝ := (covOp_inner ψ (covOp U ϕ)).symm
    _ = ⟪covOp U ϕ, covOp U ψ⟫_ℝ := real_inner_comm _ _
    _ = ϕ (covOp U ψ) := covOp_inner ϕ (covOp U ψ)

/-- Strict positivity of the covariance operator: `0 < ϕ (covOp U ϕ)` whenever `ϕ ≠ 0`. -/
theorem covOp_pos {ϕ : StrongDual ℝ U} (hϕ : ϕ ≠ 0) : 0 < ϕ (covOp U ϕ) := by
  rw [← covOp_inner ϕ (covOp U ϕ), real_inner_self_eq_norm_sq]
  have hne : covOp U ϕ ≠ 0 := by
    intro hzero
    exact hϕ ((covOp U).injective (hzero.trans (map_zero (covOp U)).symm))
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- Quadratic norm identity `‖u‖ ^ 2 = (covOp U).symm u u`. -/
theorem norm_sq_eq_covOp_symm (u : U) : ‖u‖ ^ 2 = (covOp U).symm u u := by
  rw [← real_inner_self_eq_norm_sq, covOp_def, LinearIsometryEquiv.symm_symm]
  rfl

section RKHSBridge

variable {X : Type*} [RKHS ℝ U X ℝ]

/-- On a scalar-valued reproducing kernel Hilbert space `U` over `X`, `covOp U (RKHS.eval U x)`
equals the reproducing kernel function `RKHS.kerFun U x 1`. -/
theorem covOp_eval_eq_kerFun (x : X) : covOp U (RKHS.eval U x) = RKHS.kerFun U x 1 := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [covOp_inner, RKHS.eval_apply, RKHS.kerFun_inner, real_inner_comm, RCLike.inner_apply,
    conj_trivial, one_mul]

/-- For a scalar-times-identity RKHS with scalar kernel `k`, `(covOp U (RKHS.eval U y)) x = k x y`.
-/
theorem covOp_eval_apply {k : X → X → ℝ} (hk : RKHS.IsScalarIdKernel U k) (x y : X) :
    (covOp U (RKHS.eval U y)) x = k x y := by
  rw [RKHS.isScalarIdKernel_iff] at hk
  rw [covOp_eval_eq_kerFun, RKHS.kerFun_apply, hk x y, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]

end RKHSBridge

end CovarianceOperator

/-! ### Latent product space, box constraints, and observation functionals -/

section LatentAndEval

/-- The product Euclidean latent space $\mathbb{R}^{\sum_{i=1}^N N_i}$ realized as an $L^2$ direct
sum `PiLp 2` of block Euclidean spaces `EuclideanSpace ℝ (Fin (n i))`. -/
abbrev LatentSpace {N : ℕ} (n : Fin N → ℕ) : Type _ :=
  PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (n i)))

/-- Product of compact sets is compact in `LatentSpace n`. -/
theorem isCompact_productSet {N : ℕ} {n : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} (hX : ∀ i, IsCompact (X i)) :
    IsCompact (Optimization.productSet X) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (n i))))
  have heq : Optimization.productSet X = e.symm '' Set.pi Set.univ X := by
    ext z
    constructor
    · intro hz
      refine ⟨e z, fun i _ ↦ hz i, e.symm_apply_apply z⟩
    · rintro ⟨w, hw, rfl⟩ i
      exact hw i (Set.mem_univ i)
  rw [heq]
  exact (isCompact_univ_pi hX).image e.symm.continuous

/-- If `0 ∈ X i` for every `i`, then `0 ∈ Optimization.productSet X`. -/
theorem zero_mem_productSet {N : ℕ} {n : Fin N → ℕ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} (h0 : ∀ i, 0 ∈ X i) :
    (0 : LatentSpace n) ∈ Optimization.productSet X :=
  fun i ↦ h0 i

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Vector evaluation `[ϕ, u] = (ϕ₁ u, ..., ϕₘ u) ∈ EuclideanSpace ℝ (Fin m)`. -/
def evalVec {m : ℕ} (ϕ : Fin m → StrongDual ℝ U) (u : U) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ ϕ j u)

/-- Definitional unfolding of `evalVec`. -/
theorem evalVec_def {m : ℕ} (ϕ : Fin m → StrongDual ℝ U) (u : U) :
    evalVec ϕ u = WithLp.toLp 2 (fun j ↦ ϕ j u) := by rfl

/-- Coordinate evaluation of `evalVec`. -/
@[simp, grind =]
theorem evalVec_apply {m : ℕ} (ϕ : Fin m → StrongDual ℝ U) (u : U) (j : Fin m) :
    evalVec ϕ u j = ϕ j u := by rfl

/-- Additivity of `evalVec` in `u`. -/
@[simp]
theorem evalVec_add {m : ℕ} (ϕ : Fin m → StrongDual ℝ U) (u v : U) :
    evalVec ϕ (u + v) = evalVec ϕ u + evalVec ϕ v := by
  ext j; simp

/-- Subtractivity of `evalVec` in `u`. -/
@[simp]
theorem evalVec_sub {m : ℕ} (ϕ : Fin m → StrongDual ℝ U) (u v : U) :
    evalVec ϕ (u - v) = evalVec ϕ u - evalVec ϕ v := by
  ext j; simp

/-- Scalar homogeneity of `evalVec` in `u`. -/
@[simp]
theorem evalVec_smul {m : ℕ} (ϕ : Fin m → StrongDual ℝ U) (c : ℝ) (u : U) :
    evalVec ϕ (c • u) = c • evalVec ϕ u := by
  ext j; simp

/-- Evaluating `evalVec` at `0` yields `0`. -/
@[simp]
theorem evalVec_zero {m : ℕ} (ϕ : Fin m → StrongDual ℝ U) :
    evalVec ϕ 0 = 0 := by
  ext j; simp

/-- Continuous linear map version `u ↦ [ϕ, u]` of `evalVec`. -/
def evalVecCLM {m : ℕ} (ϕ : Fin m → StrongDual ℝ U) : U →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ϕ)

/-- Definitional unfolding of `evalVecCLM`. -/
theorem evalVecCLM_def {m : ℕ} (ϕ : Fin m → StrongDual ℝ U) :
    evalVecCLM ϕ =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ϕ) := by rfl

/-- Application formula for `evalVecCLM`. -/
@[simp, grind =]
theorem evalVecCLM_apply {m : ℕ} (ϕ : Fin m → StrongDual ℝ U) (u : U) :
    evalVecCLM ϕ u = evalVec ϕ u := by rfl

/-- L2 dual vector norm `‖ϕ‖_* = √(∑ j, ‖ϕ j‖²)` matching `‖ϕ‖_{U*}^2 = ∑ j, ‖ϕ_j‖_{U*}^2`
(`MinibatchGP.tex`, Notations, line 298). -/
def dualVecNorm {m : ℕ} (ϕ : Fin m → StrongDual ℝ U) : ℝ :=
  Real.sqrt (∑ j : Fin m, ‖ϕ j‖ ^ 2)

/-- Definitional unfolding of `dualVecNorm`. -/
theorem dualVecNorm_def {m : ℕ} (ϕ : Fin m → StrongDual ℝ U) :
    dualVecNorm ϕ = Real.sqrt (∑ j : Fin m, ‖ϕ j‖ ^ 2) := by rfl

/-- Nonnegativity of `dualVecNorm`. -/
theorem dualVecNorm_nonneg {m : ℕ} (ϕ : Fin m → StrongDual ℝ U) : 0 ≤ dualVecNorm ϕ :=
  Real.sqrt_nonneg _

/-- Squared identity `(dualVecNorm ϕ) ^ 2 = ∑ j, ‖ϕ j‖ ^ 2`. -/
theorem dualVecNorm_sq {m : ℕ} (ϕ : Fin m → StrongDual ℝ U) :
    dualVecNorm ϕ ^ 2 = ∑ j : Fin m, ‖ϕ j‖ ^ 2 := by
  rw [dualVecNorm_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Euclidean evaluation bound: `‖evalVec ϕ u‖ ≤ dualVecNorm ϕ * ‖u‖`. -/
theorem norm_evalVec_le {m : ℕ} (ϕ : Fin m → StrongDual ℝ U) (u : U) :
    ‖evalVec ϕ u‖ ≤ dualVecNorm ϕ * ‖u‖ := by
  have hsq : ‖evalVec ϕ u‖ ^ 2 ≤ (dualVecNorm ϕ * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ j : Fin m, ‖evalVec ϕ u j‖ ^ 2
        ≤ ∑ j : Fin m, (‖ϕ j‖ * ‖u‖) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [evalVec_apply]
          exact pow_le_pow_left₀ (norm_nonneg _) ((ϕ j).le_opNorm u) 2
      _ = (∑ j : Fin m, ‖ϕ j‖ ^ 2) * ‖u‖ ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (dualVecNorm ϕ * ‖u‖) ^ 2 := by rw [mul_pow, dualVecNorm_sq]
  have hrhs : 0 ≤ dualVecNorm ϕ * ‖u‖ := mul_nonneg (dualVecNorm_nonneg ϕ) (norm_nonneg u)
  exact (abs_le_of_sq_le_sq' hsq hrhs).2

end LatentAndEval

/-! ### GP, relaxed, and mini-batch optimization objectives -/

section Objectives

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {N : ℕ} {n : Fin N → ℕ}

/-- Full-sample nonlinear GP optimization objective (`MinibatchGP.tex:355`, Eq. (2.5)):
`J(u) = (λ / 2) ‖u‖² + (2N)⁻¹ ∑ i, (fᵢ([ϕᵢ, u]) - yᵢ)²`. -/
def gpObj (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam : ℝ) (u : U) : ℝ :=
  (lam / 2) * ‖u‖ ^ 2 + (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i (evalVec (phi i) u) - y i) ^ 2

/-- Definitional unfolding of `gpObj`. -/
theorem gpObj_def (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam : ℝ) (u : U) :
    gpObj phi f y lam u =
      (lam / 2) * ‖u‖ ^ 2 +
        (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i (evalVec (phi i) u) - y i) ^ 2 := by rfl

/-- Relaxed GP objective with slack variables `z` (`MinibatchGP.tex:371`, Eq. (2.7)):
`φ(u, z) = (λ / 2) ‖u‖² + (β / (2N)) ∑ i, ‖[ϕᵢ, u] - zᵢ‖² + (2N)⁻¹ ∑ i, (fᵢ(zᵢ) - yᵢ)²`. -/
def relaxedObj (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (u : U) (z : LatentSpace n) : ℝ :=
  (lam / 2) * ‖u‖ ^ 2 +
    (beta / (2 * (N : ℝ))) * ∑ i : Fin N, ‖evalVec (phi i) u - z i‖ ^ 2 +
    (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i (z i) - y i) ^ 2

/-- Definitional unfolding of `relaxedObj`. -/
theorem relaxedObj_def (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (u : U) (z : LatentSpace n) :
    relaxedObj phi f y lam beta u z =
      (lam / 2) * ‖u‖ ^ 2 +
        (beta / (2 * (N : ℝ))) * ∑ i : Fin N, ‖evalVec (phi i) u - z i‖ ^ 2 +
        (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i (z i) - y i) ^ 2 := by rfl

/-- Single-sample stochastic objective `φ(u, z; ξ)` (`MinibatchGP.tex:395`). -/
def sampleObj (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (u : U) (z : LatentSpace n) (ξ : Fin N) : ℝ :=
  (lam / 2) * ‖u‖ ^ 2 + (beta / 2) * ‖evalVec (phi ξ) u - z ξ‖ ^ 2 +
    (1 / 2 : ℝ) * (f ξ (z ξ) - y ξ) ^ 2

/-- Definitional unfolding of `sampleObj`. -/
theorem sampleObj_def (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (u : U) (z : LatentSpace n) (ξ : Fin N) :
    sampleObj phi f y lam beta u z ξ =
      (lam / 2) * ‖u‖ ^ 2 + (beta / 2) * ‖evalVec (phi ξ) u - z ξ‖ ^ 2 +
        (1 / 2 : ℝ) * (f ξ (z ξ) - y ξ) ^ 2 := by rfl

/-- Subset mini-batch objective `φ(u, z; I)` (`MinibatchGP.tex:392`, Eq. (2.9)) for
`I : Finset (Fin N)`. -/
def miniBatchObj (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (I : Finset (Fin N)) (u : U) (z : LatentSpace n) : ℝ :=
  (lam / 2) * ‖u‖ ^ 2 +
    (beta / (2 * (I.card : ℝ))) * ∑ i ∈ I, ‖evalVec (phi i) u - z i‖ ^ 2 +
    (2 * (I.card : ℝ))⁻¹ * ∑ i ∈ I, (f i (z i) - y i) ^ 2

/-- Definitional unfolding of `miniBatchObj`. -/
theorem miniBatchObj_def (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (I : Finset (Fin N)) (u : U) (z : LatentSpace n) :
    miniBatchObj phi f y lam beta I u z =
      (lam / 2) * ‖u‖ ^ 2 +
        (beta / (2 * (I.card : ℝ))) * ∑ i ∈ I, ‖evalVec (phi i) u - z i‖ ^ 2 +
        (2 * (I.card : ℝ))⁻¹ * ∑ i ∈ I, (f i (z i) - y i) ^ 2 := by rfl

/-- Tuple mini-batch objective `φ(u, z; batch)` for an i.i.d. mini-batch tuple
`batch : Fin M → Fin N` (`MinibatchGP.tex:552–553`), averaging `sampleObj` over `j : Fin M`. -/
def miniBatchTupleObj (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) {M : ℕ} (batch : Fin M → Fin N)
    (u : U) (z : LatentSpace n) : ℝ :=
  (lam / 2) * ‖u‖ ^ 2 +
    (beta / (2 * (M : ℝ))) * ∑ j : Fin M, ‖evalVec (phi (batch j)) u - z (batch j)‖ ^ 2 +
    (2 * (M : ℝ))⁻¹ * ∑ j : Fin M, (f (batch j) (z (batch j)) - y (batch j)) ^ 2

/-- Definitional unfolding of `miniBatchTupleObj`. -/
theorem miniBatchTupleObj_def (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) {M : ℕ} (batch : Fin M → Fin N)
    (u : U) (z : LatentSpace n) :
    miniBatchTupleObj phi f y lam beta batch u z =
      (lam / 2) * ‖u‖ ^ 2 +
        (beta / (2 * (M : ℝ))) * ∑ j : Fin M, ‖evalVec (phi (batch j)) u - z (batch j)‖ ^ 2 +
        (2 * (M : ℝ))⁻¹ * ∑ j : Fin M, (f (batch j) (z (batch j)) - y (batch j)) ^ 2 := by rfl

/-- Over `Finset.univ`, `miniBatchObj` coincides with `relaxedObj`. -/
@[simp, grind =]
theorem miniBatchObj_univ (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (u : U) (z : LatentSpace n) :
    miniBatchObj phi f y lam beta Finset.univ u z = relaxedObj phi f y lam beta u z := by
  simp [miniBatchObj_def, relaxedObj_def]

/-- Over a singleton `{ξ}`, `miniBatchObj` coincides with `sampleObj`. -/
@[simp, grind =]
theorem miniBatchObj_singleton (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (ξ : Fin N) (u : U) (z : LatentSpace n) :
    miniBatchObj phi f y lam beta {ξ} u z = sampleObj phi f y lam beta u z ξ := by
  simp [miniBatchObj_def, sampleObj_def, div_eq_mul_inv]

/-- For a nonempty subset `I`, `miniBatchObj` equals the average of `sampleObj` over `I`. -/
theorem miniBatchObj_eq_avg_sampleObj (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) {I : Finset (Fin N)} (hI : I.Nonempty)
    (u : U) (z : LatentSpace n) :
    miniBatchObj phi f y lam beta I u z =
      (I.card : ℝ)⁻¹ * ∑ i ∈ I, sampleObj phi f y lam beta u z i := by
  have hcard : (I.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.card_ne_zero
  simp only [miniBatchObj_def, sampleObj_def, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hcard]

/-- For `M ≠ 0`, `miniBatchTupleObj` equals the average of `sampleObj` over `j : Fin M`. -/
theorem miniBatchTupleObj_eq_avg_sampleObj (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) {M : ℕ} (hM : 0 < M) (batch : Fin M → Fin N)
    (u : U) (z : LatentSpace n) :
    miniBatchTupleObj phi f y lam beta batch u z =
      (M : ℝ)⁻¹ * ∑ j : Fin M, sampleObj phi f y lam beta u z (batch j) := by
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [miniBatchTupleObj_def, sampleObj_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hMne]

/-- For `0 < N`, `relaxedObj` equals the uniform average of `sampleObj` over `Fin N`. -/
theorem relaxedObj_eq_avg_sampleObj (hN : 0 < N) (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) (u : U) (z : LatentSpace n) :
    relaxedObj phi f y lam beta u z =
      (N : ℝ)⁻¹ * ∑ i : Fin N, sampleObj phi f y lam beta u z i := by
  rw [← miniBatchObj_univ, miniBatchObj_eq_avg_sampleObj phi f y lam beta
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)]
  simp

/-- Nonnegativity of `relaxedObj` when `0 ≤ lam` and `0 ≤ beta`. -/
theorem relaxedObj_nonneg (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {lam beta : ℝ} (hlam : 0 ≤ lam) (hbeta : 0 ≤ beta)
    (u : U) (z : LatentSpace n) :
    0 ≤ relaxedObj phi f y lam beta u z := by
  rw [relaxedObj_def]
  positivity

/-- Nonnegativity of `sampleObj` when `0 ≤ lam` and `0 ≤ beta`. -/
theorem sampleObj_nonneg (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {lam beta : ℝ} (hlam : 0 ≤ lam) (hbeta : 0 ≤ beta)
    (u : U) (z : LatentSpace n) (ξ : Fin N) :
    0 ≤ sampleObj phi f y lam beta u z ξ := by
  rw [sampleObj_def]
  positivity

/-- Nonnegativity of `miniBatchObj` when `0 ≤ lam` and `0 ≤ beta`. -/
theorem miniBatchObj_nonneg (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) {lam beta : ℝ} (hlam : 0 ≤ lam) (hbeta : 0 ≤ beta)
    (I : Finset (Fin N)) (u : U) (z : LatentSpace n) :
    0 ≤ miniBatchObj phi f y lam beta I u z := by
  rw [miniBatchObj_def]
  positivity

end Objectives

/-! ### Section 2.1: PDE collocation reduction (`subsecRevisit`) -/

section PDECollocation

variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [TopologicalSpace E]

/-- Collocation dual functionals `δ_{x_j} ∘ L_i` assembled from `N_Ω` interior points and `N_b`
boundary points, with `D_b` boundary operators and `D_Ω` interior differential operators. -/
def pdeCollocationFunctional {N_Ω N_b D_b D_Ω : ℕ}
    (L_bdry : Fin D_b → U →L[ℝ] BoundedContinuousFunction E ℝ)
    (L_int : Fin D_Ω → U →L[ℝ] BoundedContinuousFunction E ℝ)
    (x_int : Fin N_Ω → E) (x_bdry : Fin N_b → E) :
    ∀ s : Fin N_Ω ⊕ Fin N_b,
      Fin (match s with | Sum.inl _ => D_Ω | Sum.inr _ => D_b) → StrongDual ℝ U
  | Sum.inl i, j => (BoundedContinuousFunction.evalCLM ℝ (x_int i)).comp (L_int j)
  | Sum.inr i, j => (BoundedContinuousFunction.evalCLM ℝ (x_bdry i)).comp (L_bdry j)

/-- Definitional unfolding of `pdeCollocationFunctional`. -/
theorem pdeCollocationFunctional_def {N_Ω N_b D_b D_Ω : ℕ}
    (L_bdry : Fin D_b → U →L[ℝ] BoundedContinuousFunction E ℝ)
    (L_int : Fin D_Ω → U →L[ℝ] BoundedContinuousFunction E ℝ)
    (x_int : Fin N_Ω → E) (x_bdry : Fin N_b → E) :
    (∀ i j u, pdeCollocationFunctional L_bdry L_int x_int x_bdry (Sum.inl i) j u =
        L_int j u (x_int i)) ∧
      (∀ i j u, pdeCollocationFunctional L_bdry L_int x_int x_bdry (Sum.inr i) j u =
        L_bdry j u (x_bdry i)) := by
  exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Nonlinear PDE/boundary residual map `F` per collocation sample (`MinibatchGP.tex:336–341`). -/
def pdeCollocationMap {N_Ω N_b D_b D_Ω : ℕ}
    (P : EuclideanSpace ℝ (Fin D_Ω) → ℝ) (B : EuclideanSpace ℝ (Fin D_b) → ℝ) :
    ∀ s : Fin N_Ω ⊕ Fin N_b,
      EuclideanSpace ℝ (Fin (match s with | Sum.inl _ => D_Ω | Sum.inr _ => D_b)) → ℝ
  | Sum.inl _ => P
  | Sum.inr _ => B

/-- Definitional unfolding of `pdeCollocationMap`. -/
theorem pdeCollocationMap_def {N_Ω N_b D_b D_Ω : ℕ}
    (P : EuclideanSpace ℝ (Fin D_Ω) → ℝ) (B : EuclideanSpace ℝ (Fin D_b) → ℝ) :
    (∀ i, pdeCollocationMap (N_Ω := N_Ω) (N_b := N_b) P B (Sum.inl i) = P) ∧
      (∀ i, pdeCollocationMap (N_Ω := N_Ω) (N_b := N_b) P B (Sum.inr i) = B) := by
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The GP PDE collocation objective (`MinibatchGP.tex:346`, Eq. (2.4)) for interior PDE
`P(L_{D_b+1} u, ..., L_D u) = f` on `N_Ω` interior points and boundary condition
`B(L_1 u, ..., L_{D_b} u) = g` on `N_b` boundary points. -/
def pdeCollocationObj {N_Ω N_b D_b D_Ω : ℕ}
    (L_bdry : Fin D_b → U →L[ℝ] BoundedContinuousFunction E ℝ)
    (L_int : Fin D_Ω → U →L[ℝ] BoundedContinuousFunction E ℝ)
    (P : EuclideanSpace ℝ (Fin D_Ω) → ℝ) (B : EuclideanSpace ℝ (Fin D_b) → ℝ)
    (x_int : Fin N_Ω → E) (x_bdry : Fin N_b → E)
    (f : E → ℝ) (g : E → ℝ) (lam : ℝ) (u : U) : ℝ :=
  (lam / 2) * ‖u‖ ^ 2 +
    (2 * ((N_Ω + N_b : ℕ) : ℝ))⁻¹ *
      (∑ i : Fin N_Ω,
          (P (WithLp.toLp 2 (fun j ↦ L_int j u (x_int i))) - f (x_int i)) ^ 2 +
        ∑ i : Fin N_b,
          (B (WithLp.toLp 2 (fun j ↦ L_bdry j u (x_bdry i))) - g (x_bdry i)) ^ 2)

/-- Definitional unfolding of `pdeCollocationObj`. -/
theorem pdeCollocationObj_def {N_Ω N_b D_b D_Ω : ℕ}
    (L_bdry : Fin D_b → U →L[ℝ] BoundedContinuousFunction E ℝ)
    (L_int : Fin D_Ω → U →L[ℝ] BoundedContinuousFunction E ℝ)
    (P : EuclideanSpace ℝ (Fin D_Ω) → ℝ) (B : EuclideanSpace ℝ (Fin D_b) → ℝ)
    (x_int : Fin N_Ω → E) (x_bdry : Fin N_b → E)
    (f : E → ℝ) (g : E → ℝ) (lam : ℝ) (u : U) :
    pdeCollocationObj L_bdry L_int P B x_int x_bdry f g lam u =
      (lam / 2) * ‖u‖ ^ 2 +
        (2 * ((N_Ω + N_b : ℕ) : ℝ))⁻¹ *
          (∑ i : Fin N_Ω,
              (P (WithLp.toLp 2 (fun j ↦ L_int j u (x_int i))) - f (x_int i)) ^ 2 +
            ∑ i : Fin N_b,
              (B (WithLp.toLp 2 (fun j ↦ L_bdry j u (x_bdry i))) - g (x_bdry i)) ^ 2) := by rfl

/-- Reduction from Section 2.1's nonlinear PDE collocation problem to
Section 2.2's general nonlinear-measurement GP objective `gpObj`
under `finSumFinEquiv : Fin N_Ω ⊕ Fin N_b ≃ Fin (N_Ω + N_b)`. -/
theorem pdeCollocationObj_eq_gpObj {N_Ω N_b D_b D_Ω : ℕ}
    (L_bdry : Fin D_b → U →L[ℝ] BoundedContinuousFunction E ℝ)
    (L_int : Fin D_Ω → U →L[ℝ] BoundedContinuousFunction E ℝ)
    (P : EuclideanSpace ℝ (Fin D_Ω) → ℝ) (B : EuclideanSpace ℝ (Fin D_b) → ℝ)
    (x_int : Fin N_Ω → E) (x_bdry : Fin N_b → E)
    (f : E → ℝ) (g : E → ℝ) (lam : ℝ) (u : U) :
    let e := finSumFinEquiv (m := N_Ω) (n := N_b)
    let n := fun k : Fin (N_Ω + N_b) ↦
      match e.symm k with | Sum.inl _ => D_Ω | Sum.inr _ => D_b
    let phi : ∀ k : Fin (N_Ω + N_b), Fin (n k) → StrongDual ℝ U :=
      fun k ↦ pdeCollocationFunctional L_bdry L_int x_int x_bdry (e.symm k)
    let fMap : ∀ k : Fin (N_Ω + N_b), EuclideanSpace ℝ (Fin (n k)) → ℝ :=
      fun k ↦ pdeCollocationMap P B (e.symm k)
    let y : Fin (N_Ω + N_b) → ℝ :=
      fun k ↦ Sum.elim (fun i ↦ f (x_int i)) (fun i ↦ g (x_bdry i)) (e.symm k)
    pdeCollocationObj L_bdry L_int P B x_int x_bdry f g lam u = gpObj phi fMap y lam u := by
  intro e n phi fMap y
  rw [pdeCollocationObj_def, gpObj_def]
  congr 2
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have haux : ∀ t : Fin N_Ω ⊕ Fin N_b, t = Sum.inl i →
        (P (WithLp.toLp 2 (fun j ↦ L_int j u (x_int i))) - f (x_int i)) ^ 2 =
          (pdeCollocationMap P B t
            (evalVec (pdeCollocationFunctional L_bdry L_int x_int x_bdry t) u) -
              Sum.elim (fun i ↦ f (x_int i)) (fun i ↦ g (x_bdry i)) t) ^ 2 := by
      rintro _ rfl
      rfl
    dsimp only [phi, fMap, y]
    exact haux _ (e.symm_apply_apply (Sum.inl i))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have haux : ∀ t : Fin N_Ω ⊕ Fin N_b, t = Sum.inr i →
        (B (WithLp.toLp 2 (fun j ↦ L_bdry j u (x_bdry i))) - g (x_bdry i)) ^ 2 =
          (pdeCollocationMap P B t
            (evalVec (pdeCollocationFunctional L_bdry L_int x_int x_bdry t) u) -
              Sum.elim (fun i ↦ f (x_int i)) (fun i ↦ g (x_bdry i)) t) ^ 2 := by
      rintro _ rfl
      rfl
    dsimp only [phi, fMap, y]
    exact haux _ (e.symm_apply_apply (Sum.inr i))

end PDECollocation

/-! ### Remark 1: Boundedness and constrained equivalence -/

section UnconstrainedReduction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable {N : ℕ} {n : Fin N → ℕ}

/-- Value of `relaxedObj` at `(0, 0)`:
`φ(0, 0) = (2N)⁻¹ ∑ i, (fᵢ(0) - yᵢ)²`. -/
@[simp, grind =]
theorem relaxedObj_zero (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) :
    relaxedObj phi f y lam beta (0 : U) (0 : LatentSpace n) =
      (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2 := by
  simp [relaxedObj_def]

/-- Any unconstrained minimizer `(u_β, z_β)` of `relaxedObj` satisfies
`relaxedObj ... u_β z_β ≤ (2N)⁻¹ ∑ i, (fᵢ(0) - yᵢ)²`. -/
theorem relaxedObj_le_zero {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {lam beta : ℝ} {u_β : U} {z_β : LatentSpace n}
    (hmin : ∀ u z, relaxedObj phi f y lam beta u_β z_β ≤ relaxedObj phi f y lam beta u z) :
    relaxedObj phi f y lam beta u_β z_β ≤
      (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2 := by
  simpa using hmin 0 0

/-- Sublevel norm bound on `u` whenever `relaxedObj ... u z ≤ relaxedObj ... 0 0`:
when `0 < lam` and `0 ≤ beta`, `‖u‖² ≤ (λ N)⁻¹ ∑ i, (fᵢ(0) - yᵢ)²`. -/
theorem norm_sq_le_of_relaxedObj_le_zero {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 ≤ beta)
    {u : U} {z : LatentSpace n}
    (hle0 : relaxedObj phi f y lam beta u z ≤ relaxedObj phi f y lam beta 0 0) :
    ‖u‖ ^ 2 ≤ (lam * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2 := by
  have hle : relaxedObj phi f y lam beta u z ≤
      (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2 := by
    simpa using hle0
  rw [relaxedObj_def] at hle
  have ht2 : 0 ≤ (beta / (2 * (N : ℝ))) * ∑ i : Fin N, ‖evalVec (phi i) u - z i‖ ^ 2 := by
    positivity
  have ht3 : 0 ≤ (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i (z i) - y i) ^ 2 := by positivity
  have h1 : (lam / 2) * ‖u‖ ^ 2 ≤ (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / lam)
  calc ‖u‖ ^ 2 = (2 / lam) * ((lam / 2) * ‖u‖ ^ 2) := by field_simp [hlam.ne']
    _ ≤ (2 / lam) * ((2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2) := hmul
    _ = (lam * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2 := by
        rw [← mul_assoc]; congr 1; field_simp [hlam.ne']

/-- Norm bound on `u_β` for an unconstrained minimizer of `relaxedObj`:
when `0 < lam` and `0 ≤ beta`, `‖u_β‖² ≤ (λ N)⁻¹ ∑ i, (fᵢ(0) - yᵢ)²`. -/
theorem norm_sq_le_of_isMinOn_relaxedObj {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 ≤ beta)
    {u_β : U} {z_β : LatentSpace n}
    (hmin : ∀ u z, relaxedObj phi f y lam beta u_β z_β ≤ relaxedObj phi f y lam beta u z) :
    ‖u_β‖ ^ 2 ≤ (lam * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2 :=
  norm_sq_le_of_relaxedObj_le_zero hlam hbeta (hmin 0 0)

/-- Sublevel norm bound on `z` whenever `relaxedObj ... u z ≤ relaxedObj ... 0 0`:
for `0 < lam`, `0 < beta`, `0 < N`, and `L_max ≥ ‖phi i‖_*`,
`‖z‖²` is explicitly bounded in terms of `lam, beta, N, L_max`, and `∑ i, (fᵢ(0) - yᵢ)²`. -/
theorem latent_norm_sq_le_of_relaxedObj_le_zero {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {lam beta L_max : ℝ} (hN : 0 < N) (hlam : 0 < lam) (hbeta : 0 < beta)
    (hL : ∀ i, dualVecNorm (phi i) ≤ L_max)
    {u : U} {z : LatentSpace n}
    (hle0 : relaxedObj phi f y lam beta u z ≤ relaxedObj phi f y lam beta 0 0) :
    ‖z‖ ^ 2 ≤
      2 * (N * (beta⁻¹ + L_max ^ 2 * lam⁻¹)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hLnn : 0 ≤ L_max := (dualVecNorm_nonneg (phi ⟨0, hN⟩)).trans (hL ⟨0, hN⟩)
  have hle : relaxedObj phi f y lam beta u z ≤
      (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2 := by
    simpa using hle0
  rw [relaxedObj_def] at hle
  have ht1 : 0 ≤ (lam / 2) * ‖u‖ ^ 2 := by positivity
  have ht3 : 0 ≤ (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i (z i) - y i) ^ 2 := by positivity
  have h2 : (beta / (2 * (N : ℝ))) * ∑ i : Fin N, ‖evalVec (phi i) u - z i‖ ^ 2 ≤
      (2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2 := by linarith
  have hres_sq : ∑ i : Fin N, ‖evalVec (phi i) u - z i‖ ^ 2 ≤
      beta⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2 := by
    have hc : 0 < beta / (2 * (N : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * (N : ℝ) / beta)
    calc ∑ i : Fin N, ‖evalVec (phi i) u - z i‖ ^ 2
        = (2 * (N : ℝ) / beta) *
            ((beta / (2 * (N : ℝ))) * ∑ i : Fin N, ‖evalVec (phi i) u - z i‖ ^ 2) := by
          field_simp [hbeta.ne', hNpos.ne']
      _ ≤ (2 * (N : ℝ) / beta) * ((2 * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2) := hmul
      _ = beta⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2 := by
          rw [← mul_assoc]; congr 1; field_simp [hbeta.ne', hNpos.ne']
  have hu := norm_sq_le_of_relaxedObj_le_zero hlam hbeta.le hle0
  have heval_sum : ∑ i : Fin N, ‖evalVec (phi i) u‖ ^ 2 ≤
      (N : ℝ) * L_max ^ 2 * ((lam * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2) := by
    calc ∑ i : Fin N, ‖evalVec (phi i) u‖ ^ 2
        ≤ ∑ _i : Fin N, (L_max * ‖u‖) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 := (norm_evalVec_le (phi i) u).trans
            (mul_le_mul_of_nonneg_right (hL i) (norm_nonneg u))
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (N : ℝ) * L_max ^ 2 * ‖u‖ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (N : ℝ) * L_max ^ 2 * ((lam * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  have hz_split : ∑ i : Fin N, ‖z i‖ ^ 2 ≤
      2 * ∑ i : Fin N, ‖evalVec (phi i) u - z i‖ ^ 2 +
        2 * ∑ i : Fin N, ‖evalVec (phi i) u‖ ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have htri : ‖z i‖ ≤ ‖evalVec (phi i) u - z i‖ + ‖evalVec (phi i) u‖ := by
      calc ‖z i‖ = ‖evalVec (phi i) u - (evalVec (phi i) u - z i)‖ := by
            simp only [sub_sub_cancel]
        _ ≤ ‖evalVec (phi i) u‖ + ‖evalVec (phi i) u - z i‖ := norm_sub_le _ _
        _ = ‖evalVec (phi i) u - z i‖ + ‖evalVec (phi i) u‖ := add_comm _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖evalVec (phi i) u - z i‖ - ‖evalVec (phi i) u‖)]
  calc ∑ i : Fin N, ‖z i‖ ^ 2
      ≤ 2 * (beta⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2) +
          2 * ((N : ℝ) * L_max ^ 2 * ((lam * (N : ℝ))⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2)) := by
        linarith
    _ = 2 * (N * (beta⁻¹ + L_max ^ 2 * lam⁻¹)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2) := by
        field_simp [hNpos.ne', hlam.ne', hbeta.ne']

/-- Norm bound on `z_β` for an unconstrained minimizer `(u_β, z_β)` of `relaxedObj`:
for `0 < lam`, `0 < beta`, `0 < N`, and `L_max ≥ ‖phi i‖_*`,
`‖z_β‖²` is explicitly bounded in terms of `lam, beta, N, L_max`, and `∑ i, (fᵢ(0) - yᵢ)²`. -/
theorem latent_norm_sq_le_of_isMinOn_relaxedObj {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {lam beta L_max : ℝ} (hN : 0 < N) (hlam : 0 < lam) (hbeta : 0 < beta)
    (hL : ∀ i, dualVecNorm (phi i) ≤ L_max)
    {u_β : U} {z_β : LatentSpace n}
    (hmin : ∀ u z, relaxedObj phi f y lam beta u_β z_β ≤ relaxedObj phi f y lam beta u z) :
    ‖z_β‖ ^ 2 ≤
      2 * (N * (beta⁻¹ + L_max ^ 2 * lam⁻¹)) * ((N : ℝ)⁻¹ * ∑ i : Fin N, (f i 0 - y i) ^ 2) :=
  latent_norm_sq_le_of_relaxedObj_le_zero hN hlam hbeta hL (hmin 0 0)

/-- Full equivalence between unconstrained minimization of `relaxedObj` over `U × LatentSpace n`
and constrained minimization over `Set.univ ×ˢ Optimization.productSet X` whenever each `X i`
contains the closed ball of the a priori sublevel radius around `0`. -/
theorem isMinOn_productSet_iff_isMinOn_univ {phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U}
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ}
    {y : Fin N → ℝ} {lam beta L_max : ℝ} (hN : 0 < N) (hlam : 0 < lam) (hbeta : 0 < beta)
    (hL : ∀ i, dualVecNorm (phi i) ≤ L_max)
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    (hball : ∀ i : Fin N,
      Metric.closedBall 0
        (Real.sqrt (2 * (N * (beta⁻¹ + L_max ^ 2 * lam⁻¹)) *
          ((N : ℝ)⁻¹ * ∑ j : Fin N, (f j 0 - y j) ^ 2))) ⊆ X i)
    {u_β : U} {z_β : LatentSpace n} :
    (∀ u z, relaxedObj phi f y lam beta u_β z_β ≤ relaxedObj phi f y lam beta u z) ↔
      z_β ∈ Optimization.productSet X ∧
        ∀ u, ∀ z ∈ Optimization.productSet X,
          relaxedObj phi f y lam beta u_β z_β ≤ relaxedObj phi f y lam beta u z := by
  let S := 2 * (N * (beta⁻¹ + L_max ^ 2 * lam⁻¹)) *
    ((N : ℝ)⁻¹ * ∑ j : Fin N, (f j 0 - y j) ^ 2)
  have hS_nn : 0 ≤ S := by
    dsimp only [S]
    have hsum_nn : 0 ≤ ∑ j : Fin N, (f j 0 - y j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    positivity
  have hmem_of_le : ∀ {u : U} {z : LatentSpace n},
      relaxedObj phi f y lam beta u z ≤ relaxedObj phi f y lam beta 0 0 →
      z ∈ Optimization.productSet X := by
    intro u z hle0 i
    have hz_sq : ‖z‖ ^ 2 ≤ S := latent_norm_sq_le_of_relaxedObj_le_zero hN hlam hbeta hL hle0
    have hcoord_sq : ‖z i‖ ^ 2 ≤ (Real.sqrt S) ^ 2 := by
      rw [Real.sq_sqrt hS_nn]
      have hsum : ‖z i‖ ^ 2 ≤ ∑ j : Fin N, ‖z j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (Finset.mem_univ i)
      have hnorm : ∑ j : Fin N, ‖z j‖ ^ 2 = ‖z‖ ^ 2 :=
        (PiLp.norm_sq_eq_of_L2 (x := z)).symm
      linarith
    have hcoord : ‖z i‖ ≤ Real.sqrt S := by
      rw [← abs_of_nonneg (norm_nonneg (z i)), ← abs_of_nonneg (Real.sqrt_nonneg S), ← sq_le_sq]
      exact hcoord_sq
    refine hball i ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hcoord
  constructor
  · intro hmin
    exact ⟨hmem_of_le (hmin 0 0), fun u z _ ↦ hmin u z⟩
  · rintro ⟨_, hminX⟩ u z
    by_cases hle0 : relaxedObj phi f y lam beta u z ≤ relaxedObj phi f y lam beta 0 0
    · exact hminX u z (hmem_of_le hle0)
    · push Not at hle0
      have h0_mem : (0 : LatentSpace n) ∈ Optimization.productSet X := fun i ↦ by
        refine hball i ?_
        rw [Metric.mem_closedBall, PiLp.zero_apply, dist_self]
        exact Real.sqrt_nonneg S
      exact (hminX 0 0 h0_mem).trans hle0.le

end UnconstrainedReduction

end Papers.arxiv_2306_00307
