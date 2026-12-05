module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Lu, Daniel M. Tartakovsky, "Learning
   Nonautonomous Systems via Dynamic Mode Decomposition", arXiv:2306.15618 (v1),
   https://arxiv.org/abs/2306.15618. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Offline Dynamic Mode Decomposition and Koopman Surrogates on Observable Space

This module formalizes the Koopman operator framework, finite-dimensional Koopman-invariant
observable dictionaries, reduced-order model (ROM) Galerkin projections, the offline Dynamic Mode
Decomposition (DMD) algorithm on observable space, its Moore–Penrose pseudoinverse and Frobenius
matrix least-squares characterizations, and the offline output storage count in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2306_15618.koopmanContinuousOp`,
  `Papers.arxiv_2306_15618.koopmanContinuousAlgHom`,
  `Papers.arxiv_2306_15618.koopmanContinuousOpComplex`: continuous-time input-parameterized
  Koopman composition operators and algebra homomorphisms on scalar observables.
- `Papers.arxiv_2306_15618.koopmanDiscreteOp`,
  `Papers.arxiv_2306_15618.koopmanDiscreteAlgHom`,
  `Papers.arxiv_2306_15618.koopmanDiscreteOpComplex`,
  `Papers.arxiv_2306_15618.IsKoopmanEigenfunction`: discrete-time local-parameter Koopman
  composition operators, trajectory advancement, star-commutation, and Koopman eigenfunctions.
- `Papers.arxiv_2306_15618.evalObservables`,
  `Papers.arxiv_2306_15618.IsKoopmanInvariantDict`,
  `Papers.arxiv_2306_15618.exists_koopmanMatrix_of_isKoopmanInvariantDict`,
  `Papers.arxiv_2306_15618.existsUnique_koopmanMatrix_of_linearIndependent`: finite-dimensional
  Koopman-invariant observable dictionaries, eigenfunction-span sufficiency, and existence and
  uniqueness of finite-dimensional linear Koopman surrogate matrices.
- `Papers.arxiv_2306_15618.reducedKoopmanOp`,
  `Papers.arxiv_2306_15618.reducedKoopmanOp_real`,
  `Papers.arxiv_2306_15618.reducedKoopmanOp_exact_step`,
  `Papers.arxiv_2306_15618.reducedKoopmanOp_lift_of_invariant`: reduced-order Koopman operators
  via orthonormal bases and invariant-subspace projection exactness.
- `Papers.arxiv_2306_15618.dmdSnapshotMatrix`,
  `Papers.arxiv_2306_15618.IsTruncatedSVDFactor`,
  `Papers.arxiv_2306_15618.IsExactRankRSVD`,
  `Papers.arxiv_2306_15618.exists_isExactRankRSVD_diagonal_of_linearIndependent_col`,
  `Papers.arxiv_2306_15618.dmdReducedOp`,
  `Papers.arxiv_2306_15618.robCrossGramian`: DMD observable snapshot matrices, truncated and
  exact rank-`r` SVD factorizations, thin-SVD existence for full-column-rank snapshot matrices,
  DMD reduced operators, and reduced-order basis cross-Gramians.
- `Papers.arxiv_2306_15618.dmdReducedOp_eq_reducedKoopmanOp_of_mul_eq`,
  `Papers.arxiv_2306_15618.IsExactRankRSVD.pinv_eq`,
  `Papers.arxiv_2306_15618.dmdOperator_isMatrixLeastSquaresSol_conjTranspose`,
  `Papers.arxiv_2306_15618.IsExactRankRSVD.reducedKoopmanOp_mul_pinv_eq_dmdReducedOp`:
  exact Galerkin recovery of `reducedKoopmanOp` by `dmdReducedOp` and equivalence with the
  Galerkin projection of the minimum-norm Frobenius least-squares operator `Y₂ * Y₁.pinv`.
- `Papers.arxiv_2306_15618.OfflineDMDStorageIndex`,
  `Papers.arxiv_2306_15618.card_offlineDMDStorageIndex`,
  `Papers.arxiv_2306_15618.reconstructCrossGramian_eq_robCrossGramian`: offline output scalar
  index set, exact storage count, and upper-triangular transpose reconstruction of cross-Gramians.
- `Papers.arxiv_2306_15618.benchmarkNonlinearFlow`,
  `Papers.arxiv_2306_15618.benchmarkDict`,
  `Papers.arxiv_2306_15618.benchmark_dmdReducedOp_recovery`: concrete non-degenerate nonlinear
  planar system with a `3`-observable Koopman-invariant dictionary and exact `3 × 2` DMD recovery.

## Source correspondence

- Section 3.2.2 (`\label{sec:offline}`, `DMD_nonautonomous.tex`,
  lines 278–362):
  - Definition 3.1: `koopmanContinuousOp`,
    `koopmanContinuousAlgHom`, `koopmanContinuousOpComplex`, `koopmanDiscreteOp`,
    `koopmanDiscreteAlgHom`, `koopmanDiscreteOpComplex`, `koopmanDiscreteOp_trajectory_step`,
    `koopmanDiscreteOpComplex_trajectory_step`, `IsKoopmanEigenfunction`,
    `IsKoopmanEigenfunction.apply_step`, `IsKoopmanEigenfunction.trajectory_pow`.
  - Assumption 3.1 and Eq. (3.19):
    `evalObservables`, `IsKoopmanInvariantDict`, `isKoopmanInvariantDict_of_smul`,
    `isKoopmanInvariantDict_of_eigenfunctions`, `evalObservables_step_of_smul`,
    `isKoopmanInvariantDict_of_span_eq_smul`,
    `isKoopmanInvariantDict_of_span_eq_eigenfunctions`,
    `exists_koopmanMatrix_of_isKoopmanInvariantDict`,
    `existsUnique_koopmanMatrix_of_linearIndependent`, `evalObservables_trajectory_step`.
  - Eqs. (3.20)–(3.21): `reducedKoopmanOp`, `reducedKoopmanOp_real`,
    `reducedKoopmanOp_exact_step`, `reducedKoopmanOp_lift_of_invariant`,
    `invariant_range_iff_orthProj_mul_eq_zero`, `reducedKoopmanOp_trajectory_exact`.
  - Algorithm 1: `dmdSnapshotMatrix`, `dmdSnapshotMatrix_eq_mul_of_step`,
    `IsTruncatedSVDFactor`, `IsExactRankRSVD`, `IsExactRankRSVD.isTruncatedSVDFactor`,
    `exists_isExactRankRSVD_diagonal_of_linearIndependent_col`, `dmdReducedOp`,
    `robCrossGramian`, `robCrossGramian_transpose`, `robCrossGramian_self_eq_one`,
    `dmdReducedOp_eq_reducedKoopmanOp_of_mul_eq`,
    `IsExactRankRSVD.dmdReducedOp_eq_reducedKoopmanOp`, `IsExactRankRSVD.pinv_eq`,
    `dmdOperator_isMatrixLeastSquaresSol_conjTranspose`,
    `frobenius_norm_dmdOperator_mul_sub_le`,
    `IsExactRankRSVD.reducedKoopmanOp_mul_pinv_eq_dmdReducedOp`.
  - Remark 3.1 (lines 354–356): `OfflineDMDStorageIndex`, `card_upperTriangularPairs`,
    `card_offlineDMDStorageIndex`, `card_offlineDMDStorageIndex_real`,
    `reconstructCrossGramian`, `reconstructCrossGramian_eq_robCrossGramian`.

## Formalization Notes

None.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2306_15618

/-! ### 1. Koopman composition operators and Koopman eigenfunctions -/

section KoopmanOperators

variable {M U P : Type*}

/-- The continuous-time input-parameterized Koopman composition operator acting on scalar-valued
observables `g : M → 𝕜` by `(koopmanContinuousOp 𝕜 Φ u g) x = g (Φ x u)`. -/
def koopmanContinuousOp (𝕜 : Type*) [CommSemiring 𝕜] (Φ : M → U → M) (u : U) :
    (M → 𝕜) →ₗ[𝕜] (M → 𝕜) where
  toFun g x := g (Φ x u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Definitional formula for `koopmanContinuousOp`. -/
theorem koopmanContinuousOp_def (𝕜 : Type*) [CommSemiring 𝕜] (Φ : M → U → M) (u : U)
    (g : M → 𝕜) : koopmanContinuousOp 𝕜 Φ u g = fun x ↦ g (Φ x u) := by rfl
/-- Pointwise evaluation of `koopmanContinuousOp` at a state `x : M`. -/
@[simp, grind =]
theorem koopmanContinuousOp_apply (𝕜 : Type*) [CommSemiring 𝕜] (Φ : M → U → M) (u : U)
    (g : M → 𝕜) (x : M) : koopmanContinuousOp 𝕜 Φ u g x = g (Φ x u) := by rfl

/-- The continuous-time Koopman operator promoted to a unital `𝕜`-algebra endomorphism of
`M → 𝕜`, witnessing preservation of pointwise products and constant unit observables. -/
def koopmanContinuousAlgHom (𝕜 : Type*) [CommSemiring 𝕜] (Φ : M → U → M) (u : U) :
    (M → 𝕜) →ₐ[𝕜] (M → 𝕜) where
  toFun g x := g (Φ x u)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
/-- Definitional formula for `koopmanContinuousAlgHom`. -/
theorem koopmanContinuousAlgHom_def (𝕜 : Type*) [CommSemiring 𝕜] (Φ : M → U → M) (u : U)
    (g : M → 𝕜) : koopmanContinuousAlgHom 𝕜 Φ u g = fun x ↦ g (Φ x u) := by rfl
/-- Pointwise evaluation of `koopmanContinuousAlgHom` at a state `x : M`. -/
@[simp, grind =]
theorem koopmanContinuousAlgHom_apply (𝕜 : Type*) [CommSemiring 𝕜] (Φ : M → U → M) (u : U)
    (g : M → 𝕜) (x : M) : koopmanContinuousAlgHom 𝕜 Φ u g x = g (Φ x u) := by rfl
/-- Underlying linear map of `koopmanContinuousAlgHom` agrees with `koopmanContinuousOp`. -/
@[simp]
theorem koopmanContinuousAlgHom_toLinearMap (𝕜 : Type*) [CommSemiring 𝕜] (Φ : M → U → M)
    (u : U) : (koopmanContinuousAlgHom 𝕜 Φ u).toLinearMap = koopmanContinuousOp 𝕜 Φ u := by rfl
/-- Multiplicativity of `koopmanContinuousOp` under pointwise multiplication of observables. -/
theorem koopmanContinuousOp_mul {𝕜 : Type*} [CommSemiring 𝕜] (Φ : M → U → M) (u : U)
    (g₁ g₂ : M → 𝕜) :
    koopmanContinuousOp 𝕜 Φ u (g₁ * g₂) =
      koopmanContinuousOp 𝕜 Φ u g₁ * koopmanContinuousOp 𝕜 Φ u g₂ := by rfl
/-- Preservation of the constant unit observable `1 : M → 𝕜` by `koopmanContinuousOp`. -/
@[simp]
theorem koopmanContinuousOp_one {𝕜 : Type*} [CommSemiring 𝕜] (Φ : M → U → M) (u : U) :
    koopmanContinuousOp 𝕜 Φ u 1 = 1 := by rfl

/-- Complex-valued specialization of `koopmanContinuousOp` acting on `M → ℂ`. -/
def koopmanContinuousOpComplex (Φ : M → U → M) (u : U) : (M → ℂ) →ₗ[ℂ] (M → ℂ) :=
  koopmanContinuousOp ℂ Φ u
/-- Definitional unfolding of `koopmanContinuousOpComplex`. -/
theorem koopmanContinuousOpComplex_def (Φ : M → U → M) (u : U) :
    koopmanContinuousOpComplex Φ u = koopmanContinuousOp ℂ Φ u := by rfl
/-- Pointwise evaluation of `koopmanContinuousOpComplex` on `M → ℂ`. -/
@[simp, grind =]
theorem koopmanContinuousOpComplex_apply (Φ : M → U → M) (u : U) (g : M → ℂ) (x : M) :
    koopmanContinuousOpComplex Φ u g x = g (Φ x u) := by rfl

/-- The discrete-time parameter-dependent Koopman composition operator acting on scalar-valued
observables `g : M → 𝕜` by `(koopmanDiscreteOp 𝕜 Φ_dt p g) x = g (Φ_dt x p)`. -/
def koopmanDiscreteOp (𝕜 : Type*) [CommSemiring 𝕜] (Φ_dt : M → P → M) (p : P) :
    (M → 𝕜) →ₗ[𝕜] (M → 𝕜) where
  toFun g x := g (Φ_dt x p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Definitional formula for `koopmanDiscreteOp`. -/
theorem koopmanDiscreteOp_def (𝕜 : Type*) [CommSemiring 𝕜] (Φ_dt : M → P → M) (p : P)
    (g : M → 𝕜) : koopmanDiscreteOp 𝕜 Φ_dt p g = fun x ↦ g (Φ_dt x p) := by rfl
/-- Pointwise evaluation of `koopmanDiscreteOp` at a state `x : M`. -/
@[simp, grind =]
theorem koopmanDiscreteOp_apply (𝕜 : Type*) [CommSemiring 𝕜] (Φ_dt : M → P → M) (p : P)
    (g : M → 𝕜) (x : M) : koopmanDiscreteOp 𝕜 Φ_dt p g x = g (Φ_dt x p) := by rfl

/-- The discrete-time Koopman composition operator promoted to a unital `𝕜`-algebra endomorphism
of `M → 𝕜`. -/
def koopmanDiscreteAlgHom (𝕜 : Type*) [CommSemiring 𝕜] (Φ_dt : M → P → M) (p : P) :
    (M → 𝕜) →ₐ[𝕜] (M → 𝕜) where
  toFun g x := g (Φ_dt x p)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
/-- Definitional formula for `koopmanDiscreteAlgHom`. -/
theorem koopmanDiscreteAlgHom_def (𝕜 : Type*) [CommSemiring 𝕜] (Φ_dt : M → P → M) (p : P)
    (g : M → 𝕜) : koopmanDiscreteAlgHom 𝕜 Φ_dt p g = fun x ↦ g (Φ_dt x p) := by rfl
/-- Pointwise evaluation of `koopmanDiscreteAlgHom` at a state `x : M`. -/
@[simp, grind =]
theorem koopmanDiscreteAlgHom_apply (𝕜 : Type*) [CommSemiring 𝕜] (Φ_dt : M → P → M) (p : P)
    (g : M → 𝕜) (x : M) : koopmanDiscreteAlgHom 𝕜 Φ_dt p g x = g (Φ_dt x p) := by rfl
/-- Underlying linear map of `koopmanDiscreteAlgHom` agrees with `koopmanDiscreteOp`. -/
@[simp]
theorem koopmanDiscreteAlgHom_toLinearMap (𝕜 : Type*) [CommSemiring 𝕜] (Φ_dt : M → P → M)
    (p : P) : (koopmanDiscreteAlgHom 𝕜 Φ_dt p).toLinearMap = koopmanDiscreteOp 𝕜 Φ_dt p := by rfl
/-- Multiplicativity of `koopmanDiscreteOp` under pointwise multiplication of observables. -/
theorem koopmanDiscreteOp_mul {𝕜 : Type*} [CommSemiring 𝕜] (Φ_dt : M → P → M) (p : P)
    (g₁ g₂ : M → 𝕜) :
    koopmanDiscreteOp 𝕜 Φ_dt p (g₁ * g₂) =
      koopmanDiscreteOp 𝕜 Φ_dt p g₁ * koopmanDiscreteOp 𝕜 Φ_dt p g₂ := by rfl
/-- Preservation of the constant unit observable `1 : M → 𝕜` by `koopmanDiscreteOp`. -/
@[simp]
theorem koopmanDiscreteOp_one {𝕜 : Type*} [CommSemiring 𝕜] (Φ_dt : M → P → M) (p : P) :
    koopmanDiscreteOp 𝕜 Φ_dt p 1 = 1 := by rfl
/-- Over `[RCLike 𝕜]`, the discrete-time Koopman composition operator commutes with pointwise
conjugation (`star`) on `M → 𝕜`. -/
theorem koopmanDiscreteOp_star {𝕜 : Type*} [RCLike 𝕜] (Φ_dt : M → P → M) (p : P) (g : M → 𝕜) :
    koopmanDiscreteOp 𝕜 Φ_dt p (star g) = star (koopmanDiscreteOp 𝕜 Φ_dt p g) := by rfl

/-- Complex-valued specialization of `koopmanDiscreteOp` acting on `M → ℂ`. -/
def koopmanDiscreteOpComplex (Φ_dt : M → P → M) (p : P) : (M → ℂ) →ₗ[ℂ] (M → ℂ) :=
  koopmanDiscreteOp ℂ Φ_dt p
/-- Definitional unfolding of `koopmanDiscreteOpComplex`. -/
theorem koopmanDiscreteOpComplex_def (Φ_dt : M → P → M) (p : P) :
    koopmanDiscreteOpComplex Φ_dt p = koopmanDiscreteOp ℂ Φ_dt p := by rfl
/-- Pointwise evaluation of `koopmanDiscreteOpComplex` on `M → ℂ`. -/
@[simp, grind =]
theorem koopmanDiscreteOpComplex_apply (Φ_dt : M → P → M) (p : P) (g : M → ℂ) (x : M) :
    koopmanDiscreteOpComplex Φ_dt p g x = g (Φ_dt x p) := by rfl

/-- Contravariant two-step composition law for `koopmanDiscreteOp` across parameters `p₁, p₂`. -/
theorem koopmanDiscreteOp_comp_apply {𝕜 : Type*} [CommSemiring 𝕜] (Φ_dt : M → P → M)
    (p₁ p₂ : P) (g : M → 𝕜) (x : M) :
    koopmanDiscreteOp 𝕜 Φ_dt p₁ (koopmanDiscreteOp 𝕜 Φ_dt p₂ g) x =
      g (Φ_dt (Φ_dt x p₁) p₂) := by rfl

/-- One-step trajectory advancement identity for `koopmanDiscreteOp`: along any trajectory
satisfying `S (k + 1) = Φ_dt (S k) (p k)`, evaluating `koopmanDiscreteOp 𝕜 Φ_dt (p k) g` at
`S k` yields `g (S (k + 1))`. -/
theorem koopmanDiscreteOp_trajectory_step {𝕜 : Type*} [CommSemiring 𝕜] (Φ_dt : M → P → M)
    {S : ℕ → M} {p : ℕ → P} {k : ℕ} (hS : S (k + 1) = Φ_dt (S k) (p k)) (g : M → 𝕜) :
    koopmanDiscreteOp 𝕜 Φ_dt (p k) g (S k) = g (S (k + 1)) := by
  rw [koopmanDiscreteOp_apply, hS]

/-- Complex-valued one-step trajectory advancement identity for `koopmanDiscreteOpComplex`. -/
theorem koopmanDiscreteOpComplex_trajectory_step (Φ_dt : M → P → M) {S : ℕ → M} {p : ℕ → P}
    {k : ℕ} (hS : S (k + 1) = Φ_dt (S k) (p k)) (g : M → ℂ) :
    koopmanDiscreteOpComplex Φ_dt (p k) g (S k) = g (S (k + 1)) := by
  exact koopmanDiscreteOp_trajectory_step Φ_dt hS g

/-- An observable `g : M → 𝕜` is a *Koopman eigenfunction* of the discrete-time map `Φ_dt` at
parameter `p` with eigenvalue `lam : 𝕜` if `g` is nonzero and
`koopmanDiscreteOp 𝕜 Φ_dt p g = lam • g`. -/
def IsKoopmanEigenfunction {𝕜 : Type*} [CommSemiring 𝕜] (Φ_dt : M → P → M) (p : P)
    (g : M → 𝕜) (lam : 𝕜) : Prop :=
  g ≠ 0 ∧ koopmanDiscreteOp 𝕜 Φ_dt p g = lam • g
/-- Definitional equivalence for `IsKoopmanEigenfunction`. -/
theorem isKoopmanEigenfunction_def {𝕜 : Type*} [CommSemiring 𝕜] (Φ_dt : M → P → M) (p : P)
    (g : M → 𝕜) (lam : 𝕜) :
    IsKoopmanEigenfunction Φ_dt p g lam ↔
      g ≠ 0 ∧ koopmanDiscreteOp 𝕜 Φ_dt p g = lam • g := by rfl
/-- Simplification characterization of `IsKoopmanEigenfunction`. -/
@[simp, grind =]
theorem isKoopmanEigenfunction_iff {𝕜 : Type*} [CommSemiring 𝕜] {Φ_dt : M → P → M} {p : P}
    {g : M → 𝕜} {lam : 𝕜} :
    IsKoopmanEigenfunction Φ_dt p g lam ↔
      g ≠ 0 ∧ koopmanDiscreteOp 𝕜 Φ_dt p g = lam • g := by rfl
/-- Every Koopman eigenfunction is nonzero. -/
theorem IsKoopmanEigenfunction.ne_zero {𝕜 : Type*} [CommSemiring 𝕜] {Φ_dt : M → P → M}
    {p : P} {g : M → 𝕜} {lam : 𝕜} (hg : IsKoopmanEigenfunction Φ_dt p g lam) : g ≠ 0 := by
  exact hg.1
/-- Every Koopman eigenfunction is nonzero at some state `x : M`. -/
theorem IsKoopmanEigenfunction.exists_ne_zero {𝕜 : Type*} [CommSemiring 𝕜] {Φ_dt : M → P → M}
    {p : P} {g : M → 𝕜} {lam : 𝕜} (hg : IsKoopmanEigenfunction Φ_dt p g lam) :
    ∃ x : M, g x ≠ 0 := by
  exact Function.ne_iff.mp hg.1
/-- Operator-level eigenfunction equation for `IsKoopmanEigenfunction`. -/
theorem IsKoopmanEigenfunction.op_eq_smul {𝕜 : Type*} [CommSemiring 𝕜] {Φ_dt : M → P → M}
    {p : P} {g : M → 𝕜} {lam : 𝕜} (hg : IsKoopmanEigenfunction Φ_dt p g lam) :
    koopmanDiscreteOp 𝕜 Φ_dt p g = lam • g := by
  exact hg.2

/-- Pointwise one-step scaling law `g (Φ_dt x p) = lam * g x` for a Koopman eigenfunction. -/
theorem IsKoopmanEigenfunction.apply_step {𝕜 : Type*} [CommSemiring 𝕜] {Φ_dt : M → P → M}
    {p : P} {g : M → 𝕜} {lam : 𝕜} (hg : IsKoopmanEigenfunction Φ_dt p g lam) (x : M) :
    g (Φ_dt x p) = lam * g x := by
  simpa only [koopmanDiscreteOp_apply, Pi.smul_apply, smul_eq_mul] using
    congrFun hg.op_eq_smul x

/-- Iterated operator power law `((koopmanDiscreteOp 𝕜 Φ_dt p) ^ k) g = (lam ^ k) • g` for a
Koopman eigenfunction. -/
theorem IsKoopmanEigenfunction.pow_op {𝕜 : Type*} [CommSemiring 𝕜] {Φ_dt : M → P → M}
    {p : P} {g : M → 𝕜} {lam : 𝕜} (hg : IsKoopmanEigenfunction Φ_dt p g lam) (k : ℕ) :
    ((koopmanDiscreteOp 𝕜 Φ_dt p) ^ k) g = (lam ^ k) • g := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hg.op_eq_smul, smul_smul, pow_succ]

/-- Multi-step exponential scaling along `k` steps with fixed local parameter `p`: if
`S (j + 1) = Φ_dt (S j) p` for all `j < k`, then `g (S k) = lam ^ k * g (S 0)`. -/
theorem IsKoopmanEigenfunction.trajectory_pow {𝕜 : Type*} [CommSemiring 𝕜] {Φ_dt : M → P → M}
    {p : P} {g : M → 𝕜} {lam : 𝕜} (hg : IsKoopmanEigenfunction Φ_dt p g lam)
    {S : ℕ → M} {k : ℕ} (hS : ∀ j < k, S (j + 1) = Φ_dt (S j) p) :
    g (S k) = lam ^ k * g (S 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [hS k (Nat.lt_succ_self k), hg.apply_step, ih (fun j hj ↦ hS j (Nat.lt_succ_of_lt hj)),
        ← mul_assoc, mul_comm lam (lam ^ k), ← pow_succ]

/-- Over an integral domain, the eigenvalue associated with a Koopman eigenfunction `g` is
uniquely determined because `g ≠ 0`. -/
theorem IsKoopmanEigenfunction.eigenvalue_unique {𝕜 : Type*} [CommRing 𝕜] [IsDomain 𝕜]
    {Φ_dt : M → P → M} {p : P} {g : M → 𝕜} {lam₁ lam₂ : 𝕜}
    (h₁ : IsKoopmanEigenfunction Φ_dt p g lam₁)
    (h₂ : IsKoopmanEigenfunction Φ_dt p g lam₂) :
    lam₁ = lam₂ := by
  obtain ⟨x, hx⟩ := h₁.exists_ne_zero
  have heq : lam₁ * g x = lam₂ * g x := by rw [← h₁.apply_step x, h₂.apply_step x]
  exact mul_right_cancel₀ hx heq

/-- Multiplicative closure of Koopman eigenfunctions when the pointwise product `g₁ * g₂` does
not vanish identically. -/
theorem IsKoopmanEigenfunction.mul {𝕜 : Type*} [CommSemiring 𝕜] {Φ_dt : M → P → M} {p : P}
    {g₁ g₂ : M → 𝕜} {lam₁ lam₂ : 𝕜}
    (h₁ : IsKoopmanEigenfunction Φ_dt p g₁ lam₁)
    (h₂ : IsKoopmanEigenfunction Φ_dt p g₂ lam₂) (hne : g₁ * g₂ ≠ 0) :
    IsKoopmanEigenfunction Φ_dt p (g₁ * g₂) (lam₁ * lam₂) := by
  refine ⟨hne, ?_⟩
  ext x
  simp [h₁.apply_step x, h₂.apply_step x, mul_mul_mul_comm]

end KoopmanOperators

/-! ### 2. Finite-dimensional Koopman-invariant observable dictionaries and ROM projection -/

section InvariantDictionariesAndROM

variable {M P : Type*}

/-- Evaluates a finite tuple of scalar observables `g : Fin N → M → 𝕜` at a state `x : M` to
produce the observable vector `y = g(x) ∈ 𝕜^N`. -/
def evalObservables {𝕜 : Type*} {N : ℕ} (g : Fin N → M → 𝕜) (x : M) : Fin N → 𝕜 :=
  fun i ↦ g i x
/-- Definitional formula for `evalObservables`. -/
theorem evalObservables_def {𝕜 : Type*} {N : ℕ} (g : Fin N → M → 𝕜) (x : M) :
    evalObservables g x = fun i ↦ g i x := by rfl
/-- Coordinatewise evaluation of `evalObservables`. -/
@[simp, grind =]
theorem evalObservables_apply {𝕜 : Type*} {N : ℕ} (g : Fin N → M → 𝕜) (x : M) (i : Fin N) :
    evalObservables g x i = g i x := by rfl

/-- A finite dictionary of observables `g : Fin N → M → 𝕜` is *Koopman-invariant* for `(Φ_dt, p)`
if each composed observable `koopmanDiscreteOp 𝕜 Φ_dt p (g i)` lies in the `𝕜`-linear span of
`{g 0, ..., g (N - 1)}`. -/
def IsKoopmanInvariantDict {𝕜 : Type*} [CommRing 𝕜] {N : ℕ}
    (Φ_dt : M → P → M) (p : P) (g : Fin N → M → 𝕜) : Prop :=
  ∀ i : Fin N, koopmanDiscreteOp 𝕜 Φ_dt p (g i) ∈ Submodule.span 𝕜 (Set.range g)
/-- Definitional equivalence for `IsKoopmanInvariantDict`. -/
theorem isKoopmanInvariantDict_def {𝕜 : Type*} [CommRing 𝕜] {N : ℕ}
    (Φ_dt : M → P → M) (p : P) (g : Fin N → M → 𝕜) :
    IsKoopmanInvariantDict Φ_dt p g ↔
      ∀ i : Fin N, koopmanDiscreteOp 𝕜 Φ_dt p (g i) ∈ Submodule.span 𝕜 (Set.range g) := by rfl
/-- Simplification characterization of `IsKoopmanInvariantDict`. -/
@[simp, grind =]
theorem isKoopmanInvariantDict_iff {𝕜 : Type*} [CommRing 𝕜] {N : ℕ}
    {Φ_dt : M → P → M} {p : P} {g : Fin N → M → 𝕜} :
    IsKoopmanInvariantDict Φ_dt p g ↔
      ∀ i : Fin N, koopmanDiscreteOp 𝕜 Φ_dt p (g i) ∈ Submodule.span 𝕜 (Set.range g) := by rfl

/-- If `g` is a Koopman-invariant dictionary, then the entire subspace
`Submodule.span 𝕜 (Set.range g)` is invariant under `koopmanDiscreteOp 𝕜 Φ_dt p`. -/
theorem IsKoopmanInvariantDict.mem_span_of_mem_span {𝕜 : Type*} [CommRing 𝕜] {N : ℕ}
    {Φ_dt : M → P → M} {p : P} {g : Fin N → M → 𝕜}
    (hdict : IsKoopmanInvariantDict Φ_dt p g) {f : M → 𝕜}
    (hf : f ∈ Submodule.span 𝕜 (Set.range g)) :
    koopmanDiscreteOp 𝕜 Φ_dt p f ∈ Submodule.span 𝕜 (Set.range g) := by
  induction hf using Submodule.span_induction with
  | mem y hy => rcases hy with ⟨i, rfl⟩; exact hdict i
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- Any dictionary of observables scaled coordinatewise by `koopmanDiscreteOp 𝕜 Φ_dt p`
(`koopmanDiscreteOp 𝕜 Φ_dt p (g i) = lam i • g i`) forms a Koopman-invariant dictionary. -/
theorem isKoopmanInvariantDict_of_smul {𝕜 : Type*} [CommRing 𝕜] {N : ℕ}
    {Φ_dt : M → P → M} {p : P} {g : Fin N → M → 𝕜} {lam : Fin N → 𝕜}
    (hlam : ∀ i : Fin N, koopmanDiscreteOp 𝕜 Φ_dt p (g i) = lam i • g i) :
    IsKoopmanInvariantDict Φ_dt p g := fun i ↦ by
  rw [hlam i]
  exact Submodule.smul_mem _ (lam i) (Submodule.subset_span ⟨i, rfl⟩)

/-- Any finite tuple of Koopman eigenfunctions forms a Koopman-invariant dictionary. -/
theorem isKoopmanInvariantDict_of_eigenfunctions {𝕜 : Type*} [CommRing 𝕜] {N : ℕ}
    {Φ_dt : M → P → M} {p : P} {g : Fin N → M → 𝕜} {lam : Fin N → 𝕜}
    (heig : ∀ i : Fin N, IsKoopmanEigenfunction Φ_dt p (g i) (lam i)) :
    IsKoopmanInvariantDict Φ_dt p g :=
  isKoopmanInvariantDict_of_smul fun i ↦ (heig i).op_eq_smul

/-- When each observable `g i` satisfies `koopmanDiscreteOp 𝕜 Φ_dt p (g i) = lam i • g i`, the
observable vector advances exactly via the diagonal matrix `Matrix.diagonal lam`. -/
theorem evalObservables_step_of_smul {𝕜 : Type*} [CommSemiring 𝕜] {N : ℕ}
    {Φ_dt : M → P → M} {p : P} {g : Fin N → M → 𝕜} {lam : Fin N → 𝕜}
    (hlam : ∀ i : Fin N, koopmanDiscreteOp 𝕜 Φ_dt p (g i) = lam i • g i) (x : M) :
    evalObservables g (Φ_dt x p) = Matrix.diagonal lam *ᵥ evalObservables g x := by
  ext i
  have hi := congrFun (hlam i) x
  simp only [koopmanDiscreteOp_apply, Pi.smul_apply, smul_eq_mul] at hi
  simpa [Matrix.mulVec_diagonal] using hi

/-- More generally, if `g` spans the same `𝕜`-subspace as a family `φ : ι → M → 𝕜` satisfying
`koopmanDiscreteOp 𝕜 Φ_dt p (φ j) = lam j • φ j`, then `g` is a Koopman-invariant dictionary. -/
theorem isKoopmanInvariantDict_of_span_eq_smul {𝕜 ι : Type*} [CommRing 𝕜] {N : ℕ}
    {Φ_dt : M → P → M} {p : P} {g : Fin N → M → 𝕜} {φ : ι → M → 𝕜} {lam : ι → 𝕜}
    (hspan : Submodule.span 𝕜 (Set.range g) = Submodule.span 𝕜 (Set.range φ))
    (hφ : ∀ j : ι, koopmanDiscreteOp 𝕜 Φ_dt p (φ j) = lam j • φ j) :
    IsKoopmanInvariantDict Φ_dt p g := by
  have hclosed : ∀ f ∈ Submodule.span 𝕜 (Set.range φ),
      koopmanDiscreteOp 𝕜 Φ_dt p f ∈ Submodule.span 𝕜 (Set.range φ) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem y hy =>
        rcases hy with ⟨j, rfl⟩
        rw [hφ j]
        exact Submodule.smul_mem _ (lam j) (Submodule.subset_span ⟨j, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
  intro i
  rw [hspan]
  exact hclosed (g i) (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)

/-- Any finite dictionary `g` whose `𝕜`-span coincides with the span of a family of Koopman
eigenfunctions `φ` is Koopman-invariant. -/
theorem isKoopmanInvariantDict_of_span_eq_eigenfunctions {𝕜 ι : Type*} [CommRing 𝕜] {N : ℕ}
    {Φ_dt : M → P → M} {p : P} {g : Fin N → M → 𝕜} {φ : ι → M → 𝕜} {lam : ι → 𝕜}
    (hspan : Submodule.span 𝕜 (Set.range g) = Submodule.span 𝕜 (Set.range φ))
    (heig : ∀ j : ι, IsKoopmanEigenfunction Φ_dt p (φ j) (lam j)) :
    IsKoopmanInvariantDict Φ_dt p g :=
  isKoopmanInvariantDict_of_span_eq_smul hspan fun j ↦ (heig j).op_eq_smul

private lemma exists_linear_comb_of_mem_span_fin {𝕜 : Type*} [CommRing 𝕜] {N : ℕ}
    {g : Fin N → M → 𝕜} {f : M → 𝕜} (hf : f ∈ Submodule.span 𝕜 (Set.range g)) :
    ∃ c : Fin N → 𝕜, ∑ j : Fin N, c j • g j = f := by
  induction hf using Submodule.span_induction with
  | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      simp [Pi.single_apply]
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, rfl⟩
      rcases ih₂ with ⟨c₂, rfl⟩
      exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul a _ _ ih =>
      rcases ih with ⟨c, rfl⟩
      exact ⟨a • c, by simp [mul_smul, Finset.smul_sum]⟩

/-- **Finite-dimensional linear Koopman surrogate theorem**: a finite dictionary
`g : Fin N → M → 𝕜` is Koopman-invariant for `(Φ_dt, p)` if and only if there exists a matrix
`K : Matrix (Fin N) (Fin N) 𝕜` advancing `evalObservables g` linearly across all states `x : M`. -/
theorem exists_koopmanMatrix_of_isKoopmanInvariantDict {𝕜 : Type*} [CommRing 𝕜] {N : ℕ}
    (Φ_dt : M → P → M) (p : P) (g : Fin N → M → 𝕜) :
    IsKoopmanInvariantDict Φ_dt p g ↔
      ∃ K : Matrix (Fin N) (Fin N) 𝕜,
        ∀ x : M, evalObservables g (Φ_dt x p) = K *ᵥ evalObservables g x := by
  constructor
  · intro hdict
    have hex : ∀ i : Fin N, ∃ c : Fin N → 𝕜,
        ∑ j : Fin N, c j • g j = koopmanDiscreteOp 𝕜 Φ_dt p (g i) :=
      fun i ↦ exists_linear_comb_of_mem_span_fin (hdict i)
    choose c hc using hex
    refine ⟨Matrix.of fun i j ↦ c i j, fun x ↦ ?_⟩
    ext i
    have hci := congrFun (hc i) x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, koopmanDiscreteOp_apply] at hci
    simpa [Matrix.mulVec, dotProduct] using hci.symm
  · rintro ⟨K, hK⟩ i
    have hsum : koopmanDiscreteOp 𝕜 Φ_dt p (g i) = ∑ j : Fin N, K i j • g j := by
      ext x
      have hx := congrFun (hK x) i
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (K i j) (Submodule.subset_span ⟨j, rfl⟩)

/-- **Uniqueness of the finite-dimensional Koopman matrix**: when `g : Fin N → M → 𝕜` is
Koopman-invariant and linearly independent over `𝕜`, there exists a unique `N × N` matrix `K`
such that `evalObservables g (Φ_dt x p) = K *ᵥ evalObservables g x` for every `x : M`. -/
theorem existsUnique_koopmanMatrix_of_linearIndependent {𝕜 : Type*} [CommRing 𝕜] {N : ℕ}
    {Φ_dt : M → P → M} {p : P} {g : Fin N → M → 𝕜}
    (hdict : IsKoopmanInvariantDict Φ_dt p g) (hli : LinearIndependent 𝕜 g) :
    ∃! K : Matrix (Fin N) (Fin N) 𝕜,
      ∀ x : M, evalObservables g (Φ_dt x p) = K *ᵥ evalObservables g x := by
  obtain ⟨K, hK⟩ := (exists_koopmanMatrix_of_isKoopmanInvariantDict Φ_dt p g).mp hdict
  refine ⟨K, hK, fun K' hK' ↦ ?_⟩
  ext i j
  have hrel : ∑ l : Fin N, (K' i l - K i l) • g l = 0 := by
    ext x
    have hx₁ := congrFun (hK' x) i
    have hx₂ := congrFun (hK x) i
    simp only [evalObservables_apply, Matrix.mulVec, dotProduct] at hx₁ hx₂
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, ← hx₁, ← hx₂, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (fun l ↦ K' i l - K i l) hrel j)

/-- Trajectory corollary for finite-dimensional Koopman surrogates: along any state step
`S (k + 1) = Φ_dt (S k) p`, the observable vector satisfies
`evalObservables g (S (k + 1)) = K *ᵥ evalObservables g (S k)`. -/
theorem evalObservables_trajectory_step {𝕜 : Type*} [CommSemiring 𝕜] {N : ℕ}
    {Φ_dt : M → P → M} {p : P} {g : Fin N → M → 𝕜} {K : Matrix (Fin N) (Fin N) 𝕜}
    (hK : ∀ x : M, evalObservables g (Φ_dt x p) = K *ᵥ evalObservables g x)
    {S : ℕ → M} {k : ℕ} (hS : S (k + 1) = Φ_dt (S k) p) :
    evalObservables g (S (k + 1)) = K *ᵥ evalObservables g (S k) := by
  rw [hS, hK]

/-- Multi-step trajectory power formula on observable space for fixed parameter `p`. -/
theorem evalObservables_trajectory_pow {𝕜 : Type*} [CommSemiring 𝕜] {N : ℕ}
    {Φ_dt : M → P → M} {p : P} {g : Fin N → M → 𝕜} {K : Matrix (Fin N) (Fin N) 𝕜}
    (hK : ∀ x : M, evalObservables g (Φ_dt x p) = K *ᵥ evalObservables g x)
    {S : ℕ → M} {k : ℕ} (hS : ∀ j < k, S (j + 1) = Φ_dt (S j) p) :
    evalObservables g (S k) = (K ^ k) *ᵥ evalObservables g (S 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [evalObservables_trajectory_step hK (hS k (Nat.lt_succ_self k)),
        ih (fun j hj ↦ hS j (Nat.lt_succ_of_lt hj)), Matrix.mulVec_mulVec, ← pow_succ']

/-- The Galerkin reduced-order Koopman matrix `K_r = Vᴴ * K * V` associated with a reduced-order
basis matrix `V : Matrix (Fin N) (Fin r) 𝕜` and full-order operator `K : Matrix (Fin N) (Fin N) 𝕜`.
-/
def reducedKoopmanOp {𝕜 : Type*} {N r : ℕ} [Semiring 𝕜] [StarRing 𝕜]
    (V : Matrix (Fin N) (Fin r) 𝕜) (K : Matrix (Fin N) (Fin N) 𝕜) :
    Matrix (Fin r) (Fin r) 𝕜 :=
  Vᴴ * K * V
/-- Definitional formula for `reducedKoopmanOp`. -/
theorem reducedKoopmanOp_def {𝕜 : Type*} {N r : ℕ} [Semiring 𝕜] [StarRing 𝕜]
    (V : Matrix (Fin N) (Fin r) 𝕜) (K : Matrix (Fin N) (Fin N) 𝕜) :
    reducedKoopmanOp V K = Vᴴ * K * V := by rfl

/-- Over `ℝ` (where `StarRing ℝ` is trivial), `reducedKoopmanOp V K` coincides with the real
transpose Galerkin projection `Vᵀ * K * V`. -/
theorem reducedKoopmanOp_real {N r : ℕ}
    (V : Matrix (Fin N) (Fin r) ℝ) (K : Matrix (Fin N) (Fin N) ℝ) :
    reducedKoopmanOp V K = Vᵀ * K * V := by
  simp [reducedKoopmanOp_def]

/-- Exact reduced-order step relation: if `V` has orthonormal columns (`Vᴴ * V = 1`) and both
`y = V *ᵥ y_r` and `y_next = V *ᵥ y_r_next` lie in the column space of `V` with `y_next = K *ᵥ y`,
then `y_r_next = reducedKoopmanOp V K *ᵥ y_r`. -/
theorem reducedKoopmanOp_exact_step {𝕜 : Type*} {N r : ℕ} [CommRing 𝕜] [StarRing 𝕜]
    {V : Matrix (Fin N) (Fin r) 𝕜} {K : Matrix (Fin N) (Fin N) 𝕜}
    {y y_next : Fin N → 𝕜} {y_r y_r_next : Fin r → 𝕜}
    (hV : Vᴴ * V = 1) (hy_step : y_next = K *ᵥ y) (hy : y = V *ᵥ y_r)
    (hy_next : y_next = V *ᵥ y_r_next) :
    y_r_next = reducedKoopmanOp V K *ᵥ y_r := by
  calc y_r_next = (Vᴴ * V) *ᵥ y_r_next := by rw [hV, Matrix.one_mulVec]
    _ = Vᴴ *ᵥ (V *ᵥ y_r_next) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = Vᴴ *ᵥ (K *ᵥ (V *ᵥ y_r)) := by rw [← hy_next, hy_step, hy]
    _ = reducedKoopmanOp V K *ᵥ y_r := by
        simp only [reducedKoopmanOp_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **`K`-invariant subspace lifting identity**: if `Vᴴ * V = 1` and the column space of `V` is
`K`-invariant (`∀ z, ∃ w, K *ᵥ (V *ᵥ z) = V *ᵥ w`), then `K *ᵥ (V *ᵥ y_r)` equals
`V *ᵥ (reducedKoopmanOp V K *ᵥ y_r)` for every reduced vector `y_r`. -/
theorem reducedKoopmanOp_lift_of_invariant {𝕜 : Type*} {N r : ℕ} [CommRing 𝕜] [StarRing 𝕜]
    {V : Matrix (Fin N) (Fin r) 𝕜} {K : Matrix (Fin N) (Fin N) 𝕜}
    (hV : Vᴴ * V = 1) (hinv : ∀ z : Fin r → 𝕜, ∃ w : Fin r → 𝕜, K *ᵥ (V *ᵥ z) = V *ᵥ w)
    (y_r : Fin r → 𝕜) :
    K *ᵥ (V *ᵥ y_r) = V *ᵥ (reducedKoopmanOp V K *ᵥ y_r) := by
  obtain ⟨w, hw⟩ := hinv y_r
  have hw_eq : w = reducedKoopmanOp V K *ᵥ y_r := reducedKoopmanOp_exact_step hV rfl rfl hw
  rw [hw, hw_eq]

/-- For a matrix `V` with orthonormal columns (`Vᴴ * V = 1`), `K`-invariance of the column space
of `V` is equivalent to the orthogonal-complement residual identity `(1 - V * Vᴴ) * K * V = 0`. -/
theorem invariant_range_iff_orthProj_mul_eq_zero {𝕜 : Type*} {N r : ℕ} [CommRing 𝕜] [StarRing 𝕜]
    {V : Matrix (Fin N) (Fin r) 𝕜} {K : Matrix (Fin N) (Fin N) 𝕜} (hV : Vᴴ * V = 1) :
    (∀ z : Fin r → 𝕜, ∃ w : Fin r → 𝕜, K *ᵥ (V *ᵥ z) = V *ᵥ w) ↔
      (1 - V * Vᴴ) * K * V = 0 := by
  constructor
  · intro hinv
    have hKV : K * V = V * reducedKoopmanOp V K := by
      ext i j
      have hcol := reducedKoopmanOp_lift_of_invariant hV hinv (Pi.single j 1)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
        Matrix.mulVec_single_one] at hcol
      exact congrFun hcol i
    calc (1 - V * Vᴴ) * K * V
        = K * V - V * (Vᴴ * K * V) := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [← reducedKoopmanOp_def, ← hKV, sub_self]
  · intro hproj z
    have hKV : K * V = V * reducedKoopmanOp V K := by
      have hexp : K * V - V * reducedKoopmanOp V K = 0 := by
        simpa only [reducedKoopmanOp_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
          using hproj
      exact sub_eq_zero.mp hexp
    refine ⟨reducedKoopmanOp V K *ᵥ z, ?_⟩
    rw [Matrix.mulVec_mulVec, hKV, ← Matrix.mulVec_mulVec]

/-- Multi-step ROM trajectory exactness when `(1 - V * Vᴴ) * K * V = 0`: iterating
`y_r (k + 1) = reducedKoopmanOp V K *ᵥ y_r k` from `y 0 = V *ᵥ y_r 0` reproduces the exact
full-order trajectory `y k = V *ᵥ y_r k` at every step `k`. -/
theorem reducedKoopmanOp_trajectory_exact {𝕜 : Type*} {N r : ℕ} [CommRing 𝕜] [StarRing 𝕜]
    {V : Matrix (Fin N) (Fin r) 𝕜} {K : Matrix (Fin N) (Fin N) 𝕜}
    (hV : Vᴴ * V = 1) (hproj : (1 - V * Vᴴ) * K * V = 0)
    {y : ℕ → Fin N → 𝕜} {y_r : ℕ → Fin r → 𝕜}
    (hy0 : y 0 = V *ᵥ y_r 0)
    (hy_step : ∀ k : ℕ, y (k + 1) = K *ᵥ y k)
    (hyr_step : ∀ k : ℕ, y_r (k + 1) = reducedKoopmanOp V K *ᵥ y_r k) :
    ∀ k : ℕ, y k = V *ᵥ y_r k := by
  have hinv := (invariant_range_iff_orthProj_mul_eq_zero hV).mpr hproj
  intro k
  induction k with
  | zero => exact hy0
  | succ k ih =>
      rw [hy_step k, ih, reducedKoopmanOp_lift_of_invariant hV hinv (y_r k), hyr_step k]

end InvariantDictionariesAndROM

/-! ### 3. Offline DMD algorithm, Galerkin/least-squares recovery, and storage complexity -/

section OfflineDMDAlgorithm

variable {M : Type*}

/-- Assembles the `N × nSnap` DMD observable data matrix whose `(i, j)` entry is the `i`-th
observable `g i` evaluated at the `j`-th state snapshot `S j`. -/
def dmdSnapshotMatrix {𝕜 : Type*} {N nSnap : ℕ} (g : Fin N → M → 𝕜) (S : Fin nSnap → M) :
    Matrix (Fin N) (Fin nSnap) 𝕜 :=
  Matrix.of fun i j ↦ g i (S j)
/-- Definitional formula for `dmdSnapshotMatrix`. -/
theorem dmdSnapshotMatrix_def {𝕜 : Type*} {N nSnap : ℕ} (g : Fin N → M → 𝕜)
    (S : Fin nSnap → M) : dmdSnapshotMatrix g S = Matrix.of fun i j ↦ g i (S j) := by rfl
/-- Entrywise evaluation of `dmdSnapshotMatrix`. -/
@[simp, grind =]
theorem dmdSnapshotMatrix_apply {𝕜 : Type*} {N nSnap : ℕ} (g : Fin N → M → 𝕜)
    (S : Fin nSnap → M) (i : Fin N) (j : Fin nSnap) :
    dmdSnapshotMatrix g S i j = g i (S j) := by rfl
/-- Column `j` of `dmdSnapshotMatrix g S` is the observable vector `evalObservables g (S j)`. -/
@[simp]
theorem dmdSnapshotMatrix_col {𝕜 : Type*} {N nSnap : ℕ} (g : Fin N → M → 𝕜)
    (S : Fin nSnap → M) (j : Fin nSnap) :
    (dmdSnapshotMatrix g S).col j = evalObservables g (S j) := by rfl

/-- Linear snapshot matrix relation: if every snapshot pair `(S_init j, S_next j)` satisfies
`evalObservables g (S_next j) = K *ᵥ evalObservables g (S_init j)`, then the shifted data matrix
satisfies `dmdSnapshotMatrix g S_next = K * dmdSnapshotMatrix g S_init`. -/
theorem dmdSnapshotMatrix_eq_mul_of_step {𝕜 : Type*} [CommSemiring 𝕜] {N nSnap : ℕ}
    (g : Fin N → M → 𝕜) (S_init S_next : Fin nSnap → M) (K : Matrix (Fin N) (Fin N) 𝕜)
    (hstep : ∀ j : Fin nSnap,
      evalObservables g (S_next j) = K *ᵥ evalObservables g (S_init j)) :
    dmdSnapshotMatrix g S_next = K * dmdSnapshotMatrix g S_init := by
  ext i j
  have hj := congrFun (hstep j) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hj

/-- Predicate witnessing that `(V, Sigma, Z)` forms an orthonormal rank-`r` SVD factor triple for
`Y₁`, meaning `V` and `Z` have orthonormal columns (`Vᴴ * V = 1`, `Zᴴ * Z = 1`), `Sigma` is
invertible (`IsUnit Sigma`), and `Vᴴ * Y₁ * Z = Sigma`. -/
def IsTruncatedSVDFactor {𝕜 : Type*} {N nSnap r : ℕ} [RCLike 𝕜]
    (Y₁ : Matrix (Fin N) (Fin nSnap) 𝕜) (V : Matrix (Fin N) (Fin r) 𝕜)
    (Sigma : Matrix (Fin r) (Fin r) 𝕜) (Z : Matrix (Fin nSnap) (Fin r) 𝕜) : Prop :=
  Vᴴ * V = 1 ∧ Zᴴ * Z = 1 ∧ IsUnit Sigma ∧ Vᴴ * Y₁ * Z = Sigma
/-- Definitional equivalence for `IsTruncatedSVDFactor`. -/
theorem isTruncatedSVDFactor_def {𝕜 : Type*} {N nSnap r : ℕ} [RCLike 𝕜]
    (Y₁ : Matrix (Fin N) (Fin nSnap) 𝕜) (V : Matrix (Fin N) (Fin r) 𝕜)
    (Sigma : Matrix (Fin r) (Fin r) 𝕜) (Z : Matrix (Fin nSnap) (Fin r) 𝕜) :
    IsTruncatedSVDFactor Y₁ V Sigma Z ↔
      Vᴴ * V = 1 ∧ Zᴴ * Z = 1 ∧ IsUnit Sigma ∧ Vᴴ * Y₁ * Z = Sigma := by rfl
/-- Simplification characterization of `IsTruncatedSVDFactor`. -/
@[simp, grind =]
theorem isTruncatedSVDFactor_iff {𝕜 : Type*} {N nSnap r : ℕ} [RCLike 𝕜]
    {Y₁ : Matrix (Fin N) (Fin nSnap) 𝕜} {V : Matrix (Fin N) (Fin r) 𝕜}
    {Sigma : Matrix (Fin r) (Fin r) 𝕜} {Z : Matrix (Fin nSnap) (Fin r) 𝕜} :
    IsTruncatedSVDFactor Y₁ V Sigma Z ↔
      Vᴴ * V = 1 ∧ Zᴴ * Z = 1 ∧ IsUnit Sigma ∧ Vᴴ * Y₁ * Z = Sigma := by rfl

/-- Predicate witnessing an exact rank-`r` SVD factorization `Y₁ = V * Sigma * Zᴴ` with
orthonormal columns `Vᴴ * V = 1`, `Zᴴ * Z = 1` and invertible core `IsUnit Sigma`. -/
def IsExactRankRSVD {𝕜 : Type*} {N nSnap r : ℕ} [RCLike 𝕜]
    (Y₁ : Matrix (Fin N) (Fin nSnap) 𝕜) (V : Matrix (Fin N) (Fin r) 𝕜)
    (Sigma : Matrix (Fin r) (Fin r) 𝕜) (Z : Matrix (Fin nSnap) (Fin r) 𝕜) : Prop :=
  Vᴴ * V = 1 ∧ Zᴴ * Z = 1 ∧ IsUnit Sigma ∧ Y₁ = V * Sigma * Zᴴ
/-- Definitional equivalence for `IsExactRankRSVD`. -/
theorem isExactRankRSVD_def {𝕜 : Type*} {N nSnap r : ℕ} [RCLike 𝕜]
    (Y₁ : Matrix (Fin N) (Fin nSnap) 𝕜) (V : Matrix (Fin N) (Fin r) 𝕜)
    (Sigma : Matrix (Fin r) (Fin r) 𝕜) (Z : Matrix (Fin nSnap) (Fin r) 𝕜) :
    IsExactRankRSVD Y₁ V Sigma Z ↔
      Vᴴ * V = 1 ∧ Zᴴ * Z = 1 ∧ IsUnit Sigma ∧ Y₁ = V * Sigma * Zᴴ := by rfl
/-- Simplification characterization of `IsExactRankRSVD`. -/
@[simp, grind =]
theorem isExactRankRSVD_iff {𝕜 : Type*} {N nSnap r : ℕ} [RCLike 𝕜]
    {Y₁ : Matrix (Fin N) (Fin nSnap) 𝕜} {V : Matrix (Fin N) (Fin r) 𝕜}
    {Sigma : Matrix (Fin r) (Fin r) 𝕜} {Z : Matrix (Fin nSnap) (Fin r) 𝕜} :
    IsExactRankRSVD Y₁ V Sigma Z ↔
      Vᴴ * V = 1 ∧ Zᴴ * Z = 1 ∧ IsUnit Sigma ∧ Y₁ = V * Sigma * Zᴴ := by rfl

/-- Right singular action of an exact rank-`r` SVD: `Y₁ * Z = V * Sigma`. -/
theorem IsExactRankRSVD.mul_right_eq {𝕜 : Type*} {N nSnap r : ℕ} [RCLike 𝕜]
    {Y₁ : Matrix (Fin N) (Fin nSnap) 𝕜} {V : Matrix (Fin N) (Fin r) 𝕜}
    {Sigma : Matrix (Fin r) (Fin r) 𝕜} {Z : Matrix (Fin nSnap) (Fin r) 𝕜}
    (hSVD : IsExactRankRSVD Y₁ V Sigma Z) :
    Y₁ * Z = V * Sigma := by
  rcases hSVD with ⟨_, hZ, _, hY⟩
  calc Y₁ * Z = (V * Sigma) * (Zᴴ * Z) := by rw [hY, Matrix.mul_assoc]
    _ = V * Sigma := by rw [hZ, Matrix.mul_one]

/-- Every exact rank-`r` SVD factorization satisfies `IsTruncatedSVDFactor`. -/
theorem IsExactRankRSVD.isTruncatedSVDFactor {𝕜 : Type*} {N nSnap r : ℕ} [RCLike 𝕜]
    {Y₁ : Matrix (Fin N) (Fin nSnap) 𝕜} {V : Matrix (Fin N) (Fin r) 𝕜}
    {Sigma : Matrix (Fin r) (Fin r) 𝕜} {Z : Matrix (Fin nSnap) (Fin r) 𝕜}
    (hSVD : IsExactRankRSVD Y₁ V Sigma Z) :
    IsTruncatedSVDFactor Y₁ V Sigma Z := by
  refine ⟨hSVD.1, hSVD.2.1, hSVD.2.2.1, ?_⟩
  calc Vᴴ * Y₁ * Z = Vᴴ * (Y₁ * Z) := by rw [Matrix.mul_assoc]
    _ = (Vᴴ * V) * Sigma := by rw [hSVD.mul_right_eq, Matrix.mul_assoc]
    _ = Sigma := by rw [hSVD.1, Matrix.one_mul]

private lemma mulVec_injective_of_linearIndependent_col {𝕜 : Type*} [CommRing 𝕜] {N nSnap : ℕ}
    {Y₁ : Matrix (Fin N) (Fin nSnap) 𝕜} (hli : LinearIndependent 𝕜 Y₁.col) :
    Function.Injective Y₁.mulVec := by
  intro x y hxy
  have hsum : ∑ j : Fin nSnap, (x j - y j) • Y₁.col j = 0 := by
    ext i
    have hi := congrFun hxy i
    simp only [Matrix.mulVec, dotProduct] at hi
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply,
      sub_mul, Finset.sum_sub_distrib, mul_comm (x _) (Y₁ i _), mul_comm (y _) (Y₁ i _), hi,
      sub_self]
  ext j
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (fun l ↦ x l - y l) hsum j)

/-- **Unconditional existence of an exact thin diagonal SVD for full-column-rank snapshot
matrices**: whenever `Y₁ : Matrix (Fin N) (Fin nSnap) 𝕜` has linearly independent columns over
`𝕜` (which forces `nSnap ≤ N`), `Y₁` admits an exact thin SVD
`IsExactRankRSVD Y₁ V (Matrix.diagonal (RCLike.ofReal ∘ σ)) Z` with strictly positive singular
values `0 < σ i` for all `i : Fin nSnap`. -/
theorem exists_isExactRankRSVD_diagonal_of_linearIndependent_col {𝕜 : Type*} [RCLike 𝕜]
    {N nSnap : ℕ} {Y₁ : Matrix (Fin N) (Fin nSnap) 𝕜}
    (hli : LinearIndependent 𝕜 Y₁.col) :
    ∃ (V : Matrix (Fin N) (Fin nSnap) 𝕜) (σ : Fin nSnap → ℝ)
      (Z : Matrix (Fin nSnap) (Fin nSnap) 𝕜),
      (∀ i : Fin nSnap, 0 < σ i) ∧
        IsExactRankRSVD Y₁ V (Matrix.diagonal fun i ↦ (σ i : 𝕜)) Z := by
  have hinj : Function.Injective Y₁.mulVec := mulVec_injective_of_linearIndependent_col hli
  obtain ⟨U, H, hU, hH_pd, _, hUH⟩ := Matrix.exists_thin_polar_of_mulVec_injective hinj
  have hH_herm : H.IsHermitian := hH_pd.isHermitian
  let Q : Matrix (Fin nSnap) (Fin nSnap) 𝕜 := (hH_herm.eigenvectorUnitary : _)
  have hQ_star_mul : Qᴴ * Q = 1 := Unitary.coe_star_mul_self hH_herm.eigenvectorUnitary
  let σ : Fin nSnap → ℝ := hH_herm.eigenvalues
  have hσ_pos : ∀ i : Fin nSnap, 0 < σ i := fun i ↦ hH_pd.eigenvalues_pos i
  let D : Matrix (Fin nSnap) (Fin nSnap) 𝕜 := Matrix.diagonal fun i ↦ (σ i : 𝕜)
  have hD_unit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      RCLike.ofReal_ne_zero.mpr (hσ_pos i).ne')
  have hH_diag : H = Q * D * Qᴴ := by
    simpa [Q, D, σ, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hH_herm.spectral_theorem
  let V : Matrix (Fin N) (Fin nSnap) 𝕜 := U * Q
  have hV_unit : Vᴴ * V = 1 := by
    calc Vᴴ * V = Qᴴ * (Uᴴ * U) * Q := by
          simp only [V, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.isUnitaryCols_iff.mp hU, Matrix.mul_one, hQ_star_mul]
  refine ⟨V, σ, Q, hσ_pos, hV_unit, hQ_star_mul, hD_unit, ?_⟩
  calc Y₁ = U * (Q * D * Qᴴ) := by rw [hUH, hH_diag]
    _ = V * D * Qᴴ := by simp only [V, Matrix.mul_assoc]

/-- The DMD reduced-order operator `K_r = Vᴴ * Y₂ * Z * Sigma⁻¹` constructed from a shifted
observable snapshot matrix `Y₂` and rank-`r` SVD factors `(V, Sigma, Z)` of `Y₁`. -/
noncomputable def dmdReducedOp {𝕜 : Type*} {N nSnap r : ℕ} [RCLike 𝕜]
    (V : Matrix (Fin N) (Fin r) 𝕜) (Y₂ : Matrix (Fin N) (Fin nSnap) 𝕜)
    (Z : Matrix (Fin nSnap) (Fin r) 𝕜) (Sigma : Matrix (Fin r) (Fin r) 𝕜) :
    Matrix (Fin r) (Fin r) 𝕜 :=
  Vᴴ * Y₂ * Z * Sigma⁻¹
/-- Definitional formula for `dmdReducedOp`. -/
theorem dmdReducedOp_def {𝕜 : Type*} {N nSnap r : ℕ} [RCLike 𝕜]
    (V : Matrix (Fin N) (Fin r) 𝕜) (Y₂ : Matrix (Fin N) (Fin nSnap) 𝕜)
    (Z : Matrix (Fin nSnap) (Fin r) 𝕜) (Sigma : Matrix (Fin r) (Fin r) 𝕜) :
    dmdReducedOp V Y₂ Z Sigma = Vᴴ * Y₂ * Z * Sigma⁻¹ := by rfl

/-- The `r × r` cross-Gramian matrix `P^{(m₁, m₂)} = V₁ᵀ * V₂` between two real reduced-order
bases `V₁, V₂ : Matrix (Fin N) (Fin r) ℝ` precomputed during the offline DMD step. -/
def robCrossGramian {N r : ℕ} (V₁ V₂ : Matrix (Fin N) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  V₁ᵀ * V₂
/-- Definitional formula for `robCrossGramian`. -/
theorem robCrossGramian_def {N r : ℕ} (V₁ V₂ : Matrix (Fin N) (Fin r) ℝ) :
    robCrossGramian V₁ V₂ = V₁ᵀ * V₂ := by rfl
/-- Entrywise evaluation of `robCrossGramian`. -/
@[simp, grind =]
theorem robCrossGramian_apply {N r : ℕ} (V₁ V₂ : Matrix (Fin N) (Fin r) ℝ) (i j : Fin r) :
    robCrossGramian V₁ V₂ i j = (V₁ᵀ * V₂) i j := by rfl
/-- Transpose symmetry of reduced-order basis cross-Gramians:
`(robCrossGramian V₁ V₂)ᵀ = robCrossGramian V₂ V₁`. -/
@[simp]
theorem robCrossGramian_transpose {N r : ℕ} (V₁ V₂ : Matrix (Fin N) (Fin r) ℝ) :
    (robCrossGramian V₁ V₂)ᵀ = robCrossGramian V₂ V₁ := by
  simp [robCrossGramian_def, Matrix.transpose_mul]
/-- The self-cross-Gramian of an orthonormal real reduced-order basis `V` (`Vᵀ * V = 1`) is the
identity matrix. -/
theorem robCrossGramian_self_eq_one {N r : ℕ} {V : Matrix (Fin N) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) : robCrossGramian V V = 1 := by
  rwa [robCrossGramian_def]

/-- **Exact DMD Galerkin recovery theorem**: if `Y₂ = K * Y₁` and `Y₁ * Z = V * Sigma` with
invertible `Sigma` (`IsUnit Sigma`), then `dmdReducedOp V Y₂ Z Sigma` recovers the exact Galerkin
projection `reducedKoopmanOp V K = Vᴴ * K * V`. -/
theorem dmdReducedOp_eq_reducedKoopmanOp_of_mul_eq {𝕜 : Type*} {N nSnap r : ℕ} [RCLike 𝕜]
    {Y₁ Y₂ : Matrix (Fin N) (Fin nSnap) 𝕜} {V : Matrix (Fin N) (Fin r) 𝕜}
    {Z : Matrix (Fin nSnap) (Fin r) 𝕜} {Sigma : Matrix (Fin r) (Fin r) 𝕜}
    {K : Matrix (Fin N) (Fin N) 𝕜}
    (hY₂ : Y₂ = K * Y₁) (hYZ : Y₁ * Z = V * Sigma) (hSigma : IsUnit Sigma) :
    dmdReducedOp V Y₂ Z Sigma = reducedKoopmanOp V K := by
  have hdet : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma
  calc dmdReducedOp V Y₂ Z Sigma
      = Vᴴ * K * (Y₁ * Z) * Sigma⁻¹ := by simp only [dmdReducedOp_def, hY₂, Matrix.mul_assoc]
    _ = (Vᴴ * K * V) * (Sigma * Sigma⁻¹) := by rw [hYZ]; simp only [Matrix.mul_assoc]
    _ = reducedKoopmanOp V K := by
          rw [Sigma.mul_nonsing_inv hdet, Matrix.mul_one, reducedKoopmanOp_def]

/-- Exact DMD Galerkin recovery under an exact rank-`r` SVD `IsExactRankRSVD Y₁ V Sigma Z`. -/
theorem IsExactRankRSVD.dmdReducedOp_eq_reducedKoopmanOp {𝕜 : Type*} {N nSnap r : ℕ}
    [RCLike 𝕜] {Y₁ Y₂ : Matrix (Fin N) (Fin nSnap) 𝕜} {V : Matrix (Fin N) (Fin r) 𝕜}
    {Sigma : Matrix (Fin r) (Fin r) 𝕜} {Z : Matrix (Fin nSnap) (Fin r) 𝕜}
    {K : Matrix (Fin N) (Fin N) 𝕜}
    (hSVD : IsExactRankRSVD Y₁ V Sigma Z) (hY₂ : Y₂ = K * Y₁) :
    dmdReducedOp V Y₂ Z Sigma = reducedKoopmanOp V K :=
  dmdReducedOp_eq_reducedKoopmanOp_of_mul_eq hY₂ hSVD.mul_right_eq hSVD.2.2.1

/-- **Moore–Penrose pseudoinverse formula for an exact rank-`r` SVD**: if
`IsExactRankRSVD Y₁ V Sigma Z`, then `Z * Sigma⁻¹ * Vᴴ` satisfies all four Penrose equations for
`Y₁`, hence `Y₁.pinv = Z * Sigma⁻¹ * Vᴴ`. -/
theorem IsExactRankRSVD.pinv_eq {𝕜 : Type*} {N nSnap r : ℕ} [RCLike 𝕜]
    {Y₁ : Matrix (Fin N) (Fin nSnap) 𝕜} {V : Matrix (Fin N) (Fin r) 𝕜}
    {Sigma : Matrix (Fin r) (Fin r) 𝕜} {Z : Matrix (Fin nSnap) (Fin r) 𝕜}
    (hSVD : IsExactRankRSVD Y₁ V Sigma Z) :
    Y₁.pinv = Z * Sigma⁻¹ * Vᴴ := by
  rcases hSVD with ⟨hV, hZ, hSigma, hY⟩
  have hdet : IsUnit Sigma.det := (Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma
  have hSS' : Sigma * Sigma⁻¹ = 1 := Sigma.mul_nonsing_inv hdet
  have hS'S : Sigma⁻¹ * Sigma = 1 := Sigma.nonsing_inv_mul hdet
  let G : Matrix (Fin nSnap) (Fin N) 𝕜 := Z * Sigma⁻¹ * Vᴴ
  have hYG : Y₁ * G = V * Vᴴ := by
    calc Y₁ * G = V * Sigma * (Zᴴ * Z) * Sigma⁻¹ * Vᴴ := by simp only [hY, G, Matrix.mul_assoc]
      _ = V * (Sigma * Sigma⁻¹) * Vᴴ := by rw [hZ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hSS', Matrix.mul_one]
  have hGY : G * Y₁ = Z * Zᴴ := by
    calc G * Y₁ = Z * Sigma⁻¹ * (Vᴴ * V) * Sigma * Zᴴ := by simp only [hY, G, Matrix.mul_assoc]
      _ = Z * (Sigma⁻¹ * Sigma) * Zᴴ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Z * Zᴴ := by rw [hS'S, Matrix.mul_one]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc Y₁ * G * Y₁ = V * (Vᴴ * V) * Sigma * Zᴴ := by rw [hYG, hY]; simp only [Matrix.mul_assoc]
      _ = Y₁ := by rw [hV, Matrix.mul_one, ← hY]
  · calc G * Y₁ * G = Z * (Zᴴ * Z) * Sigma⁻¹ * Vᴴ := by rw [hGY]; simp only [G, Matrix.mul_assoc]
      _ = G := by rw [hZ, Matrix.mul_one]
  · rw [hYG]; exact Matrix.isHermitian_mul_conjTranspose_self V
  · rw [hGY]; exact Matrix.isHermitian_mul_conjTranspose_self Z

/-- **Adjoint Frobenius least-squares optimality of the full-order DMD operator `Y₂ * Y₁.pinv`**:
`(Y₂ * Y₁.pinv)ᴴ` is a Frobenius matrix least-squares minimizer for `(Y₁ᴴ, Y₂ᴴ)`. -/
theorem dmdOperator_isMatrixLeastSquaresSol_conjTranspose {𝕜 : Type*} {N nSnap : ℕ} [RCLike 𝕜]
    (Y₁ Y₂ : Matrix (Fin N) (Fin nSnap) 𝕜) :
    (Y₁ᴴ).IsMatrixLeastSquaresSol (Y₂ᴴ) (Y₂ * Y₁.pinv)ᴴ := by
  rw [Matrix.conjTranspose_mul, ← Matrix.pinv_conjTranspose]
  exact Matrix.isMatrixLeastSquaresSol_pinv_mul (Y₁ᴴ) (Y₂ᴴ)

open scoped Matrix.Norms.Frobenius in
/-- **Direct Frobenius least-squares optimality of `Y₂ * Y₁.pinv`**: among all operators
`A : Matrix (Fin N) (Fin N) 𝕜`, `Y₂ * Y₁.pinv` minimizes the Frobenius residual `‖A * Y₁ - Y₂‖_F`.
-/
theorem frobenius_norm_dmdOperator_mul_sub_le {𝕜 : Type*} {N nSnap : ℕ} [RCLike 𝕜]
    (Y₁ Y₂ : Matrix (Fin N) (Fin nSnap) 𝕜) (A : Matrix (Fin N) (Fin N) 𝕜) :
    ‖(Y₂ * Y₁.pinv) * Y₁ - Y₂‖ ≤ ‖A * Y₁ - Y₂‖ := by
  have hls := dmdOperator_isMatrixLeastSquaresSol_conjTranspose Y₁ Y₂ (Aᴴ)
  rw [← Matrix.frobenius_norm_conjTranspose ((Y₂ * Y₁.pinv) * Y₁ - Y₂),
    ← Matrix.frobenius_norm_conjTranspose (A * Y₁ - Y₂)]
  simpa only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul] using hls

/-- **Galerkin–pseudoinverse equivalence for DMD**: under an exact rank-`r` SVD
`IsExactRankRSVD Y₁ V Sigma Z`, projecting the minimum-norm Frobenius least-squares DMD operator
`Y₂ * Y₁.pinv` onto `V` yields `dmdReducedOp V Y₂ Z Sigma` identically. -/
theorem IsExactRankRSVD.reducedKoopmanOp_mul_pinv_eq_dmdReducedOp {𝕜 : Type*} {N nSnap r : ℕ}
    [RCLike 𝕜] {Y₁ : Matrix (Fin N) (Fin nSnap) 𝕜} (Y₂ : Matrix (Fin N) (Fin nSnap) 𝕜)
    {V : Matrix (Fin N) (Fin r) 𝕜} {Sigma : Matrix (Fin r) (Fin r) 𝕜}
    {Z : Matrix (Fin nSnap) (Fin r) 𝕜} (hSVD : IsExactRankRSVD Y₁ V Sigma Z) :
    reducedKoopmanOp V (Y₂ * Y₁.pinv) = dmdReducedOp V Y₂ Z Sigma := by
  rw [reducedKoopmanOp_def, hSVD.pinv_eq]
  calc Vᴴ * (Y₂ * (Z * Sigma⁻¹ * Vᴴ)) * V
      = Vᴴ * Y₂ * Z * Sigma⁻¹ * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
    _ = dmdReducedOp V Y₂ Z Sigma := by rw [hSVD.1, Matrix.mul_one, dmdReducedOp_def]

/-! ### 4. Offline DMD output storage index and cross-Gramian reconstruction -/

/-- Exact index type of all scalar entries stored in the offline DMD step across `nMC` parameter
points: `nMC` reduced-order bases of size `N × r`, `nMC` reduced Koopman matrices of size `r × r`,
and the upper-triangular cross-Gramians `P^{(m₁, m₂)}` (`m₁ ≤ m₂`) of size `r × r`. -/
abbrev OfflineDMDStorageIndex (N r nMC : ℕ) : Type :=
  (Fin nMC × Fin N × Fin r) ⊕
    (Fin nMC × Fin r × Fin r) ⊕
    ({p : Fin nMC × Fin nMC // p.1 ≤ p.2} × Fin r × Fin r)

/-- Reconstructs every `r × r` cross-Gramian `P^{(m₁, m₂)}` for arbitrary `(m₁, m₂)` solely from
the upper-triangular entries `{P^{(i, j)} | i ≤ j}` using matrix transposition when `m₂ < m₁`. -/
def reconstructCrossGramian {r nMC : ℕ}
    (P_upper : {p : Fin nMC × Fin nMC // p.1 ≤ p.2} → Matrix (Fin r) (Fin r) ℝ)
    (m₁ m₂ : Fin nMC) : Matrix (Fin r) (Fin r) ℝ :=
  if h : m₁ ≤ m₂ then P_upper ⟨(m₁, m₂), h⟩ else (P_upper ⟨(m₂, m₁), le_of_not_ge h⟩)ᵀ

/-- Every cross-Gramian `robCrossGramian (V m₁) (V m₂)` is algebraically determined by the
upper-triangular cross-Gramian table `{robCrossGramian (V i) (V j) | i ≤ j}` via transpose. -/
@[simp]
theorem reconstructCrossGramian_eq_robCrossGramian {N r nMC : ℕ}
    (V : Fin nMC → Matrix (Fin N) (Fin r) ℝ) (m₁ m₂ : Fin nMC) :
    reconstructCrossGramian (fun p ↦ robCrossGramian (V p.1.1) (V p.1.2)) m₁ m₂ =
      robCrossGramian (V m₁) (V m₂) := by
  unfold reconstructCrossGramian
  split_ifs with h
  · rfl
  · exact robCrossGramian_transpose (V m₂) (V m₁)

private lemma two_mul_card_upperTriangularPairs (nMC : ℕ) :
    2 * Fintype.card {p : Fin nMC × Fin nMC // p.1 ≤ p.2} = nMC * (nMC + 1) := by
  let S₁ : Finset (Fin nMC × Fin nMC) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let S₂ : Finset (Fin nMC × Fin nMC) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hcard₁ : Fintype.card {p : Fin nMC × Fin nMC // p.1 ≤ p.2} = S₁.card :=
    Fintype.card_of_subtype S₁ fun _ ↦ Finset.mem_filter_univ _
  have hswap : S₁.card = S₂.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h) fun p hp ↦ ⟨p.swap, ?_, Prod.swap_swap p⟩
    · simpa [S₁, S₂] using hp
    · simpa [S₁, S₂] using hp
  have hunion : S₁ ∪ S₂ = Finset.univ := by ext p; simp [S₁, S₂, le_total]
  have hinter : S₁ ∩ S₂ = Finset.univ.image fun m : Fin nMC ↦ (m, m) := by
    ext ⟨m₁, m₂⟩
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨m₁, rfl, le_antisymm h₁ h₂⟩,
      by rintro ⟨m, rfl, rfl⟩; exact ⟨le_rfl, le_rfl⟩⟩
  have hinter_card : (S₁ ∩ S₂).card = nMC := by
    rw [hinter, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_fin]
  have hunion_card : (S₁ ∪ S₂).card = nMC * nMC := by
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hsum := Finset.card_union_add_card_inter S₁ S₂
  rw [hunion_card, hinter_card, ← hswap] at hsum
  rw [hcard₁]
  linarith

/-- The number of upper-triangular pairs `{p : Fin nMC × Fin nMC // p.1 ≤ p.2}` equals
`nMC * (nMC + 1) / 2`. -/
theorem card_upperTriangularPairs (nMC : ℕ) :
    Fintype.card {p : Fin nMC × Fin nMC // p.1 ≤ p.2} = nMC * (nMC + 1) / 2 := by
  have h2 := two_mul_card_upperTriangularPairs nMC
  omega

/-- **Offline DMD output storage count**: the exact number of scalar entries stored across `nMC`
reduced-order bases (`N × r`), `nMC` reduced operators (`r × r`), and upper-triangular
cross-Gramians (`r × r` for `m₁ ≤ m₂`) is
`N * r * nMC + r * r * nMC + r * r * (nMC * (nMC + 1) / 2)`. -/
theorem card_offlineDMDStorageIndex (N r nMC : ℕ) :
    Fintype.card (OfflineDMDStorageIndex N r nMC) =
      N * r * nMC + r * r * nMC + r * r * (nMC * (nMC + 1) / 2) := by
  dsimp only [OfflineDMDStorageIndex]
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, card_upperTriangularPairs]
  ring

/-- Real-valued factored form of the offline DMD output storage count:
`(N * r + r * r + r * r * (nMC + 1) / 2) * nMC`. -/
theorem card_offlineDMDStorageIndex_real (N r nMC : ℕ) :
    (Fintype.card (OfflineDMDStorageIndex N r nMC) : ℝ) =
      ((N : ℝ) * r + r * r + r * r * (nMC + 1) / 2) * nMC := by
  have h2 : (2 : ℝ) * (Fintype.card {p : Fin nMC × Fin nMC // p.1 ≤ p.2} : ℝ) =
      (nMC : ℝ) * (nMC + 1) := by
    exact_mod_cast two_mul_card_upperTriangularPairs nMC
  dsimp only [OfflineDMDStorageIndex]
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]
  push_cast
  linarith [congrArg (fun t : ℝ ↦ (r : ℝ) * r * t) h2]

end OfflineDMDAlgorithm

/-! ### 5. Concrete non-degenerate `3 × 2` nonlinear Koopman-DMD benchmark -/

section NonlinearBenchmark

/-- Concrete genuinely nonlinear discrete-time planar flow `(x₁, x₂) ↦ (2 x₁, 3 x₂ + p x₁²)`
parameterized by `p : ℝ`. -/
def benchmarkNonlinearFlow (x : ℝ × ℝ) (p : ℝ) : ℝ × ℝ :=
  (2 * x.1, 3 * x.2 + p * x.1 ^ 2)

/-- Three-observable lifting dictionary `g = (x₁, x₂, x₁²)` on `ℝ × ℝ` (`N = 3`). -/
def benchmarkDict : Fin 3 → (ℝ × ℝ) → ℝ :=
  ![fun x ↦ x.1, fun x ↦ x.2, fun x ↦ x.1 ^ 2]

/-- Exact `3 × 3` finite-dimensional Koopman matrix advancing `benchmarkDict` under
`benchmarkNonlinearFlow` at parameter `p : ℝ`. -/
def benchmarkKoopmanMatrix (p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, 0, 0], ![0, 3, p], ![0, 0, 4]]

/-- Two-snapshot initial state ensemble `S_init = ((3/4, 0), (0, 2))` on `ℝ × ℝ` (`nSnap = 2`). -/
noncomputable def benchmarkInitSnaps : Fin 2 → ℝ × ℝ :=
  ![(3 / 4, 0), (0, 2)]

/-- Shifted two-snapshot state ensemble `S_next j = benchmarkNonlinearFlow (S_init j) p`. -/
noncomputable def benchmarkNextSnaps (p : ℝ) : Fin 2 → ℝ × ℝ :=
  fun j ↦ benchmarkNonlinearFlow (benchmarkInitSnaps j) p

/-- Orthonormal `3 × 2` reduced-order basis `V` for the `benchmarkInitSnaps` observable matrix. -/
noncomputable def benchmarkROB : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![4 / 5, 0], ![0, 1], ![3 / 5, 0]]

/-- Invertible `2 × 2` diagonal singular-value matrix `Sigma = diag(15/16, 2)` for the benchmark.
-/
noncomputable def benchmarkSigma : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![15 / 16, 0], ![0, 2]]

/-- Exact linear advancement of `benchmarkDict` by `benchmarkKoopmanMatrix p` across all planar
states `x : ℝ × ℝ`. -/
theorem benchmarkDict_eval_step (p : ℝ) (x : ℝ × ℝ) :
    evalObservables benchmarkDict (benchmarkNonlinearFlow x p) =
      benchmarkKoopmanMatrix p *ᵥ evalObservables benchmarkDict x := by
  ext i
  fin_cases i <;>
    simp [benchmarkDict, benchmarkNonlinearFlow, benchmarkKoopmanMatrix,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- For every parameter `p : ℝ`, `benchmarkDict` is a linearly independent Koopman-invariant
dictionary for the nonlinear flow `benchmarkNonlinearFlow`. -/
theorem benchmarkDict_isKoopmanInvariantDict_and_linearIndependent (p : ℝ) :
    IsKoopmanInvariantDict benchmarkNonlinearFlow p benchmarkDict ∧
      LinearIndependent ℝ benchmarkDict := by
  refine ⟨(exists_koopmanMatrix_of_isKoopmanInvariantDict _ _ _).mpr
    ⟨benchmarkKoopmanMatrix p, benchmarkDict_eval_step p⟩, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrFun hc (0, 1)
  have h1 := congrFun hc (1, 0)
  have h2 := congrFun hc (-1, 0)
  simp [Fin.sum_univ_three, benchmarkDict] at h0 h1 h2
  fin_cases i <;> (dsimp; linarith)

/-- Exact rank-`2` (`3 × 2`) SVD verification for the observable snapshot matrix
`dmdSnapshotMatrix benchmarkDict benchmarkInitSnaps`. -/
theorem benchmark_isExactRankRSVD :
    IsExactRankRSVD (dmdSnapshotMatrix benchmarkDict benchmarkInitSnaps)
      benchmarkROB benchmarkSigma (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨?_, by simp, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [benchmarkROB, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  · rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : benchmarkSigma.det = 15 / 8 := by
      simp [benchmarkSigma, Matrix.det_fin_two]
      norm_num
    rw [hdet]
    norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [benchmarkDict, benchmarkInitSnaps, benchmarkROB, benchmarkSigma,
        Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **Benchmark DMD recovery**: for every parameter `p : ℝ`, `dmdReducedOp` applied to the
nonlinear snapshot matrices recovers `reducedKoopmanOp benchmarkROB (benchmarkKoopmanMatrix p)`
with explicit `2 × 2` entries `![![68 / 25, 0], ![(3 / 5) * p, 3]]`. -/
theorem benchmark_dmdReducedOp_recovery (p : ℝ) :
    dmdReducedOp benchmarkROB (dmdSnapshotMatrix benchmarkDict (benchmarkNextSnaps p))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) benchmarkSigma =
      reducedKoopmanOp benchmarkROB (benchmarkKoopmanMatrix p) ∧
    reducedKoopmanOp benchmarkROB (benchmarkKoopmanMatrix p) =
      Matrix.of ![![68 / 25, 0], ![(3 / 5) * p, 3]] := by
  have hY₂ : dmdSnapshotMatrix benchmarkDict (benchmarkNextSnaps p) =
      benchmarkKoopmanMatrix p * dmdSnapshotMatrix benchmarkDict benchmarkInitSnaps :=
    dmdSnapshotMatrix_eq_mul_of_step benchmarkDict benchmarkInitSnaps (benchmarkNextSnaps p)
      (benchmarkKoopmanMatrix p) fun j ↦ benchmarkDict_eval_step p (benchmarkInitSnaps j)
  refine ⟨benchmark_isExactRankRSVD.dmdReducedOp_eq_reducedKoopmanOp hY₂, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reducedKoopmanOp_def, benchmarkROB, benchmarkKoopmanMatrix, Matrix.mul_apply,
      Fin.sum_univ_three]
  all_goals ring

end NonlinearBenchmark

end Papers.arxiv_2306_15618
