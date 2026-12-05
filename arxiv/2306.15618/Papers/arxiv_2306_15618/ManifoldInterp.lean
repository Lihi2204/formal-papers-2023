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

public import PaperLib.Topology.Grassmannian.ChordalMetric
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Manifold Interpolation of Reduced-Order Bases and Parametric Reduced-Order Models

This module formalizes the differential-geometric manifold interpolation procedures for
reduced-order bases (ROBs) and parametric reduced-order models (PROMs) in Lean with standard
axioms. Given precomputed orthonormal basis matrices on the orthogonal Stiefel manifold spanning
subspaces on the Grassmann manifold, ROB interpolation maps neighboring subspaces to the horizontal
tangent space at a reference subspace via the Grassmann logarithm, performs entrywise linear
interpolation in the tangent vector space, and maps back to the Grassmannian via the Grassmann
exponential. For reduced-order operators, two-step PROM interpolation aligns coordinate frames via
orthogonal Procrustes congruence transformations and then interpolates aligned operators in the
tangent space of the matrix Lie group via the matrix logarithm and exponential.

## Main declarations

* `Papers.arxiv_2306_15618.GrassmannManifold`, `Papers.arxiv_2306_15618.StiefelManifold`,
  `Papers.arxiv_2306_15618.stiefelHomeomorphOrthonormalFrame`,
  `Papers.arxiv_2306_15618.stiefelToGrassmann`, `Papers.arxiv_2306_15618.grassmannHorizTangent`:
  Grassmann and orthogonal Stiefel manifolds, compactness, column rank, surjectivity and right
  $O(r)$-gauge characterization of the projection, and horizontal tangent space of dimension
  $(N - r) r$.
* `Papers.arxiv_2306_15618.IsThinSVD`, `Papers.arxiv_2306_15618.exists_isThinSVD`,
  `Papers.arxiv_2306_15618.grassmannProjSlope`, `Papers.arxiv_2306_15618.grassmannLog`,
  `Papers.arxiv_2306_15618.entrywiseMatrixInterp`,
  `Papers.arxiv_2306_15618.lagrangeInterpWeights`,
  `Papers.arxiv_2306_15618.grassmannExpFormula`, `Papers.arxiv_2306_15618.grassmannExpSubspace`,
  `Papers.arxiv_2306_15618.grassmannExpSubspace_grassmannLog`: thin SVD existence, SVD-choice
  invariance of the Grassmann logarithm and exponential subspace, unconditional Stiefel membership
  of the Grassmann exponential for all $r \le N$, entrywise/Lagrange tangent-space interpolation,
  and exact inversion $\exp_{\mathcal{S}_{m_0}}(\log_{\mathcal{S}_{m_0}}(\mathcal{S}_m)) =
  \mathcal{S}_m$ with nodal exactness at training parameters.
* `Papers.arxiv_2306_15618.frobeniusNorm`,
  `Papers.arxiv_2306_15618.procrustes_minimizes_frobenius`,
  `Papers.arxiv_2306_15618.procrustesTransformROM`: orthogonal Procrustes alignment minimizing
  $\|\mathbf{V}_m \mathbf{S} - \mathbf{V}_0\|_F$ over $O(r)$ and coordinate-consistent congruence
  transformation preserving nonsingularity, orthogonality, and characteristic polynomial.
* `Papers.arxiv_2306_15618.promLog`, `Papers.arxiv_2306_15618.promExp`,
  `Papers.arxiv_2306_15618.eventually_promExp_promLog`: Lie-group logarithm and exponential around
  a reference operator, preserving nonsingularity and orthogonality and locally inverting each other
  with nodal exactness at training parameters.

## Source correspondence

* `\label{sec:interpROB}`: `GrassmannManifold`, `StiefelManifold`,
  `stiefelHomeomorphOrthonormalFrame`, `stiefelToGrassmann`, `rank_stiefelManifold`,
  `stiefelToGrassmann_surjective`, `stiefelToGrassmann_eq_iff`, `grassmannHorizTangent`,
  `finrank_grassmannHorizTangent`.
* `\label{alg:ROB}`, `\label{eq:entry-by-entry}`: `IsThinSVD`, `exists_isThinSVD`,
  `grassmannProjSlope`, `grassmannLog`, `grassmannLog_eq_of_isThinSVD`,
  `grassmannLog_mem_horizTangent`, `grassmannLog_self`, `grassmannLog_mul_orthogonal`,
  `entrywiseMatrixInterp`, `lagrangeInterpWeights`, `grassmannExpFormula`,
  `grassmannExpFormula_mem_stiefel`, `grassmannExpSubspace`,
  `grassmannExpSubspace_grassmannLog`, `grassmannExpSubspace_nodal_exact`,
  `grassmannExp_printed_arctan_discrepancy`, `grassmannExp_printed_arctan_no_decomp`.
* `\label{alg:stepA}`: `frobeniusNormSq`, `frobeniusNorm`, `exists_orthogonal_svd`,
  `procrustes_minimizes_frobenius`, `procrustesTransformROM`,
  `procrustesTransformROM_coord_consistent`, `isUnit_procrustesTransformROM_iff`,
  `procrustesTransformROM_mem_orthogonalGroup`, `charpoly_procrustesTransformROM`,
  `procrustes_printed_objective_discrepancy`.
* `\label{alg:stepB}`: `promLog`, `promExp`, `promLog_self`, `promExp_zero`, `isUnit_promExp`,
  `promExp_mem_orthogonalGroup`, `transpose_entrywiseMatrixInterp_of_skew`,
  `eventually_transpose_promLog_eq_neg`, `eventually_promExp_promLog`, `promInterp_nodal_exact`.

## Formalization Notes

* In Step 4 of the ROB interpolation procedure (`\label{alg:ROB}`, first line of the exponential
  display), the thin SVD of the interpolated tangent matrix is printed as
  $\mathbf{M}^{k,*} = \mathbf{U}_{k,*} \tan^{-1}(\boldsymbol{\Omega}_{k,*}) \mathbf{W}_{k,*}^\top$
  rather than $\mathbf{M}^{k,*} = \mathbf{U}_{k,*} \boldsymbol{\Omega}_{k,*} \mathbf{W}_{k,*}^\top$
  (compare Amsallem & Farhat 2008, Eq. 15). Writing $\tan^{-1}(\boldsymbol{\Omega}_{k,*})$ both
  restricts singular values to $[0, \pi/2)$ and replaces $\boldsymbol{\Omega}$ by
  $\tan(\boldsymbol{\Omega})$ inside $\cos(\cdot)$ and $\sin(\cdot)$, failing to invert the Step 2
  logarithm even at a training node (`grassmannExp_printed_arctan_discrepancy`,
  `grassmannExp_printed_arctan_no_decomp`). `grassmannExpFormula` and `grassmannExpSubspace`
  formalize the standard thin-SVD exponential $\mathbf{M}^{k,*} = \mathbf{U}_{k,*}
  \boldsymbol{\Omega}_{k,*} \mathbf{W}_{k,*}^\top$.
* In the Step A Procrustes display preceding `\label{alg:stepA}`, the objective is printed as
  $\|\mathbf{V}(\mathbf{p}^{(m)})^\top \mathbf{S}_m - \mathbf{V}(\mathbf{p}^{(m_0)})\|_F$, which is
  ill-typed whenever $r \ne N$ and, even for $r = N = 2$, is not minimized by the closed-form SVD
  solution $\mathbf{S}_m = \mathbf{U}_{m,m_0} \mathbf{Z}_{m,m_0}^\top$ of
  $\mathbf{P}^{(m,m_0)} = \mathbf{V}(\mathbf{p}^{(m)})^\top \mathbf{V}(\mathbf{p}^{(m_0)})$
  (`procrustes_printed_objective_discrepancy`). The intended right-alignment objective minimized by
  `\label{alg:stepA}` is $\|\mathbf{V}(\mathbf{p}^{(m)}) \mathbf{S}_m -
  \mathbf{V}(\mathbf{p}^{(m_0)})\|_F$ (`procrustes_minimizes_frobenius`).
-/

@[expose] public section

open Module Set Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2306_15618

/-! ### 1. Grassmann and Orthogonal Stiefel Manifolds -/

/-- The Grassmann manifold $\mathcal{G}(r, N)$ of $r$-dimensional linear subspaces of
$\mathbb{R}^N$, represented canonically via `TauCeti.finiteGrassmannian ℝ r N`. -/
abbrev GrassmannManifold (r N : ℕ) : Type :=
  TauCeti.finiteGrassmannian ℝ r N

/-- The orthogonal Stiefel manifold $\mathcal{ST}(r, N)$ of $N \times r$ real matrices with
orthonormal columns ($\mathbf{V}^\top \mathbf{V} = \mathbf{I}_r$), carrying the subspace topology
inherited from `Matrix (Fin N) (Fin r) ℝ`. -/
abbrev StiefelManifold (r N : ℕ) : Type :=
  {V : Matrix (Fin N) (Fin r) ℝ // Vᵀ * V = 1}

/-- Definitional characterization of membership in `StiefelManifold r N`. -/
@[simp, grind =] theorem stiefelManifold_transpose_mul_self {r N : ℕ} (V : StiefelManifold r N) :
    V.1ᵀ * V.1 = 1 :=
  V.2

/-- Extensionality for elements of `StiefelManifold r N`. -/
theorem StiefelManifold.ext {r N : ℕ} {V₁ V₂ : StiefelManifold r N} (h : V₁.1 = V₂.1) :
    V₁ = V₂ :=
  Subtype.ext h

private theorem transpose_mem_orthonormal {r N : ℕ} {V : Matrix (Fin N) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) :
    Orthonormal ℝ fun j : Fin r ↦ (WithLp.toLp 2 (fun i ↦ V i j) : EuclideanSpace ℝ (Fin N)) :=
  TauCeti.finiteGrassmannian.orthonormal_col_of_conjTranspose_mul_self (by simpa using hV)

private theorem ofOrthonormalFrame_transpose_mul_self {r N : ℕ}
    (f : TauCeti.finiteOrthonormalFrame ℝ r N) :
    (Matrix.of fun (i : Fin N) (j : Fin r) ↦ f.1 j i)ᵀ *
      (Matrix.of fun (i : Fin N) (j : Fin r) ↦ f.1 j i) = 1 := by
  ext j₁ j₂
  have h := orthonormal_iff_ite.mp f.2 j₁ j₂
  rw [PiLp.inner_apply] at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
    RCLike.inner_apply, conj_trivial] at h ⊢
  convert h using 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Canonical homeomorphism between `StiefelManifold r N` (column-wise $N \times r$ orthonormal
matrices) and `TauCeti.finiteOrthonormalFrame ℝ r N` (row-wise $r$-tuples of orthonormal vectors in
$\mathbb{R}^N$) given by matrix transposition. -/
def stiefelHomeomorphOrthonormalFrame (r N : ℕ) :
    StiefelManifold r N ≃ₜ TauCeti.finiteOrthonormalFrame ℝ r N where
  toFun V := ⟨fun j i ↦ V.1 i j, by exact transpose_mem_orthonormal V.2⟩
  invFun f := ⟨Matrix.of fun i j ↦ f.1 j i, by exact ofOrthonormalFrame_transpose_mul_self f⟩
  left_inv V := by exact Subtype.ext <| Matrix.ext fun _ _ ↦ rfl
  right_inv f := by exact Subtype.ext <| funext fun _ ↦ funext fun _ ↦ rfl
  continuous_toFun := by
    exact Continuous.subtype_mk
      (continuous_pi fun j ↦ continuous_pi fun i ↦ continuous_subtype_val.matrix_elem i j) _
  continuous_invFun := by
    exact Continuous.subtype_mk (continuous_matrix fun i j ↦
      (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)) _

/-- Evaluation formula for `stiefelHomeomorphOrthonormalFrame`. -/
@[simp, grind =] theorem stiefelHomeomorphOrthonormalFrame_apply {r N : ℕ}
    (V : StiefelManifold r N) (j : Fin r) (i : Fin N) :
    (stiefelHomeomorphOrthonormalFrame r N V).1 j i = V.1 i j := (rfl)

/-- Evaluation formula for the inverse of `stiefelHomeomorphOrthonormalFrame`. -/
@[simp, grind =] theorem stiefelHomeomorphOrthonormalFrame_symm_apply {r N : ℕ}
    (f : TauCeti.finiteOrthonormalFrame ℝ r N) (i : Fin N) (j : Fin r) :
    ((stiefelHomeomorphOrthonormalFrame r N).symm f).1 i j = f.1 j i := (rfl)

/-- The orthogonal Stiefel manifold $\mathcal{ST}(r, N)$ is compact. -/
instance instCompactSpaceStiefelManifold (r N : ℕ) : CompactSpace (StiefelManifold r N) :=
  (stiefelHomeomorphOrthonormalFrame r N).symm.compactSpace

/-- Canonical projection $\pi : \mathcal{ST}(r, N) \to \mathcal{G}(r, N)$ sending an orthonormal
basis matrix $\mathbf{V}$ to the $r$-dimensional subspace spanned by its columns. -/
noncomputable def stiefelToGrassmann {r N : ℕ} (V : StiefelManifold r N) : GrassmannManifold r N :=
  TauCeti.finiteGrassmannian.ofOrthonormalCols V.1 (by simp)

/-- Definitional unfolding of `stiefelToGrassmann` via `ofOrthonormalCols`. -/
theorem stiefelToGrassmann_def {r N : ℕ} (V : StiefelManifold r N) :
    stiefelToGrassmann V = TauCeti.finiteGrassmannian.ofOrthonormalCols V.1 (by simp) := (rfl)

/-- Bridge expressing `stiefelToGrassmann` as `frameSpan` composed with
`stiefelHomeomorphOrthonormalFrame`. -/
theorem stiefelToGrassmann_eq_frameSpan {r N : ℕ} (V : StiefelManifold r N) :
    stiefelToGrassmann V =
      TauCeti.finiteGrassmannian.frameSpan
        (stiefelHomeomorphOrthonormalFrame r N V).toFullRankFrame := by
  rw [stiefelToGrassmann_def, TauCeti.finiteGrassmannian.ofOrthonormalCols_def]; congr 1

/-- Every matrix $\mathbf{V} \in \mathcal{ST}(r, N)$ has full column rank $r$. -/
theorem rank_stiefelManifold {r N : ℕ} (V : StiefelManifold r N) : V.1.rank = r := by
  apply le_antisymm (Matrix.rank_le_width V.1)
  have h1 := Matrix.rank_mul_le_right V.1ᵀ V.1
  rwa [V.2, Matrix.rank_one, Fintype.card_fin] at h1

/-- The canonical projection from $\mathcal{ST}(r, N)$ onto $\mathcal{G}(r, N)$ is surjective:
every $r$-dimensional subspace of $\mathbb{R}^N$ admits an orthonormal basis matrix. -/
theorem stiefelToGrassmann_surjective (r N : ℕ) :
    Function.Surjective (stiefelToGrassmann (r := r) (N := N)) := fun S ↦ by
  obtain ⟨f, hf⟩ := TauCeti.finiteGrassmannian.frameSpan_toFullRankFrame_surjective S
  exact ⟨(stiefelHomeomorphOrthonormalFrame r N).symm f, by
    rw [stiefelToGrassmann_eq_frameSpan, Homeomorph.apply_symm_apply]; exact hf⟩

/-- Right multiplication of a Stiefel matrix by an orthogonal $r \times r$ matrix stays in
`StiefelManifold r N`. -/
def stiefelMulOrthogonal {r N : ℕ} (V : StiefelManifold r N)
    (Q : Matrix.orthogonalGroup (Fin r) ℝ) : StiefelManifold r N :=
  ⟨V.1 * Q.1, by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V.1ᵀ V.1, V.2, Matrix.one_mul]
    exact (Matrix.mem_orthogonalGroup_iff' (A := Q.1)).mp Q.2⟩

/-- Underlying matrix of `stiefelMulOrthogonal V Q`. -/
@[simp, grind =] theorem coe_stiefelMulOrthogonal {r N : ℕ} (V : StiefelManifold r N)
    (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
    (stiefelMulOrthogonal V Q).1 = V.1 * Q.1 := (rfl)

/-- Two Stiefel matrices $\mathbf{V}_1, \mathbf{V}_2 \in \mathcal{ST}(r, N)$ span the same
Grassmann subspace if and only if they differ by right multiplication by an orthogonal gauge matrix
$\mathbf{Q} \in O(r)$. -/
theorem stiefelToGrassmann_eq_iff {r N : ℕ} {V₁ V₂ : StiefelManifold r N} :
    stiefelToGrassmann V₁ = stiefelToGrassmann V₂ ↔
      ∃ Q : Matrix.orthogonalGroup (Fin r) ℝ, V₂.1 = V₁.1 * Q.1 := by
  rw [stiefelToGrassmann_eq_frameSpan, stiefelToGrassmann_eq_frameSpan,
    TauCeti.finiteGrassmannian.frameSpan_toFullRankFrame_eq_iff]
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨⟨A.1ᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr A.2⟩, Matrix.ext fun i j ↦ ?_⟩
    have hij := congrFun (congrFun (congrArg Subtype.val hA) j) i
    simp only [TauCeti.finiteOrthonormalFrame.coe_smul, stiefelHomeomorphOrthonormalFrame_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
      at hij ⊢
    simpa [mul_comm] using hij.symm
  · rintro ⟨Q, hQ⟩
    refine ⟨⟨Q.1ᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr Q.2⟩,
      Subtype.ext <| funext fun j ↦ funext fun i ↦ ?_⟩
    have hij := congrFun (congrFun hQ i) j
    simp only [TauCeti.finiteOrthonormalFrame.coe_smul, stiefelHomeomorphOrthonormalFrame_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
      at hij ⊢
    simpa [mul_comm] using hij.symm

/-- The horizontal tangent space $\mathcal{T}_{\mathcal{S}_0} \subset \mathbb{R}^{N \times r}$ to
the Grassmann manifold at the subspace represented by $\mathbf{V}_0 \in \mathcal{ST}(r, N)$,
consisting of all $N \times r$ matrices $\mathbf{M}$ satisfying $\mathbf{V}_0^\top \mathbf{M} = 0$.
-/
def grassmannHorizTangent {r N : ℕ} (V₀ : StiefelManifold r N) :
    Submodule ℝ (Matrix (Fin N) (Fin r) ℝ) where
  carrier := {M | V₀.1ᵀ * M = 0}
  add_mem' {A B} hA hB := by change V₀.1ᵀ * (A + B) = 0; rw [Matrix.mul_add, hA, hB, add_zero]
  zero_mem' := Matrix.mul_zero V₀.1ᵀ
  smul_mem' c {A} hA := by change V₀.1ᵀ * (c • A) = 0; rw [Matrix.mul_smul, hA, smul_zero]

/-- Membership in `grassmannHorizTangent V₀` is equivalent to `V₀.1ᵀ * M = 0`. -/
@[simp, grind =] theorem mem_grassmannHorizTangent_iff {r N : ℕ} {V₀ : StiefelManifold r N}
    {M : Matrix (Fin N) (Fin r) ℝ} :
    M ∈ grassmannHorizTangent V₀ ↔ V₀.1ᵀ * M = 0 := Iff.rfl

/-- The horizontal tangent space `grassmannHorizTangent V₀` has real dimension $(N - r) r$ whenever
$r \le N$, matching the manifold dimension of $\mathcal{G}(r, N)$. -/
theorem finrank_grassmannHorizTangent {r N : ℕ} (hr : r ≤ N) (V₀ : StiefelManifold r N) :
    Module.finrank ℝ (grassmannHorizTangent V₀) = (N - r) * r := by
  let L : Matrix (Fin N) (Fin r) ℝ →ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ :=
    { toFun := fun M ↦ V₀.1ᵀ * M
      map_add' := fun A B ↦ Matrix.mul_add V₀.1ᵀ A B
      map_smul' := fun c A ↦ by simp [Matrix.mul_smul] }
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr fun B ↦
    ⟨V₀.1 * B, by simp [L, ← Matrix.mul_assoc, V₀.2]⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, show LinearMap.ker L = grassmannHorizTangent V₀ from rfl, finrank_top,
    Module.finrank_matrix, Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, finrank_self,
    mul_one, mul_one] at hdim
  have hsub : (N - r) * r + r * r = N * r := by rw [← Nat.add_mul, Nat.sub_add_cancel hr]
  omega

/-! ### 2. ROB Interpolation via Grassmann Logarithm and Exponential -/

/-- A thin singular value decomposition of an $N \times r$ real matrix $\mathbf{A}$ consists of a
Stiefel matrix $\mathbf{U} \in \mathcal{ST}(r, N)$, nonnegative singular values
$\boldsymbol{\Omega} : \mathrm{Fin}\, r \to \mathbb{R}$, and an orthogonal matrix
$\mathbf{W} \in O(r)$ such that $\mathbf{A} = \mathbf{U} \mathrm{diag}(\boldsymbol{\Omega})
\mathbf{W}^\top$. -/
def IsThinSVD {r N : ℕ} (A : Matrix (Fin N) (Fin r) ℝ) (U : StiefelManifold r N)
    (Ω : Fin r → ℝ) (W : Matrix.orthogonalGroup (Fin r) ℝ) : Prop :=
  (∀ i, 0 ≤ Ω i) ∧ A = U.1 * Matrix.diagonal Ω * W.1ᵀ

/-- Unfolding lemma for `IsThinSVD`. -/
theorem isThinSVD_iff {r N : ℕ} {A : Matrix (Fin N) (Fin r) ℝ} {U : StiefelManifold r N}
    {Ω : Fin r → ℝ} {W : Matrix.orthogonalGroup (Fin r) ℝ} :
    IsThinSVD A U Ω W ↔ (∀ i, 0 ≤ Ω i) ∧ A = U.1 * Matrix.diagonal Ω * W.1ᵀ := Iff.rfl

private theorem mul_orthogonal_transpose {r : ℕ} (W : Matrix.orthogonalGroup (Fin r) ℝ) :
    W.1 * W.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := W.1)).mp W.2

private theorem orthogonal_transpose_mul {r : ℕ} (W : Matrix.orthogonalGroup (Fin r) ℝ) :
    W.1ᵀ * W.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (A := W.1)).mp W.2

/-- Every $N \times r$ real matrix with $r \le N$ admits a thin singular value decomposition
$\mathbf{A} = \mathbf{U} \mathrm{diag}(\boldsymbol{\Omega}) \mathbf{W}^\top$ with
$\mathbf{U} \in \mathcal{ST}(r, N)$, $\boldsymbol{\Omega}_j \ge 0$, and $\mathbf{W} \in O(r)$. -/
theorem exists_isThinSVD {r N : ℕ} (hr : r ≤ N) (A : Matrix (Fin N) (Fin r) ℝ) :
    ∃ (U : StiefelManifold r N) (Ω : Fin r → ℝ) (W : Matrix.orthogonalGroup (Fin r) ℝ),
      IsThinSVD A U Ω W := by
  let T : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) := A.toEuclideanLin
  have hdimE : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := by simp [finrank_euclideanSpace]
  have hdimF : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by simp [finrank_euclideanSpace]
  let vBasis := T.rightSingularBasis.reindex (finCongr hdimE)
  obtain ⟨wRaw, hwRaw⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  let wBasis := wRaw.reindex (finCongr hdimF)
  let Umat : Matrix (Fin N) (Fin r) ℝ := Matrix.of fun i j ↦ (wBasis (Fin.castLE hr j)).ofLp i
  have hU_orth : Umatᵀ * Umat = 1 := by
    ext j₁ j₂
    have hij := orthonormal_iff_ite.mp
      (wBasis.orthonormal.comp _ (Fin.castLE_injective hr)) j₁ j₂
    rw [PiLp.inner_apply] at hij
    simp only [Umat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Function.comp_apply, RCLike.inner_apply, conj_trivial] at hij ⊢
    convert hij using 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let Wmat : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun k j ↦ (vBasis j).ofLp k
  have hW_orth : Wmat ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; ext j₁ j₂
    have hij := orthonormal_iff_ite.mp vBasis.orthonormal j₁ j₂
    rw [PiLp.inner_apply] at hij
    simp only [Wmat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      RCLike.inner_apply, conj_trivial] at hij ⊢
    convert hij using 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  let Ω : Fin r → ℝ := fun j ↦ T.singularValues j.1
  refine ⟨⟨Umat, hU_orth⟩, Ω, ⟨Wmat, hW_orth⟩, fun j ↦ T.singularValues_nonneg j.1, ?_⟩
  have hAW : A * Wmat = Umat * Matrix.diagonal Ω := by
    ext i j
    have hTv : T (vBasis j) = Ω j • wBasis (Fin.castLE hr j) := by
      rw [show vBasis j = T.rightSingularBasis ((finCongr hdimE).symm j) by simp [vBasis],
        T.apply_rightSingularBasis]
      by_cases hσ : T.singularValues ((finCongr hdimE).symm j) = 0
      · have hΩ0 : Ω j = 0 := hσ
        rw [hσ, RCLike.ofReal_zero, zero_smul, hΩ0, zero_smul]
      · have hwj := hwRaw ((finCongr hdimE).symm j)
          ((finCongr hdimF).symm (Fin.castLE hr j)) (by simp) hσ
        rw [show wBasis (Fin.castLE hr j) = wRaw ((finCongr hdimF).symm (Fin.castLE hr j)) by
          simp [wBasis], hwj]; rfl
    have hcoord := congrFun (congrArg WithLp.ofLp hTv) i
    have hLHS : (T (vBasis j)).ofLp i = (A * Wmat) i j := by
      simp [T, Wmat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply]
    have hRHS : (Ω j • wBasis (Fin.castLE hr j)).ofLp i = (Umat * Matrix.diagonal Ω) i j := by
      simp [Umat, Matrix.mul_diagonal, mul_comm]
    exact hLHS.symm.trans (hcoord.trans hRHS)
  calc A = A * (Wmat * Wmatᵀ) := by
        rw [(Matrix.mem_orthogonalGroup_iff (A := Wmat)).mp hW_orth, Matrix.mul_one]
    _ = (A * Wmat) * Wmatᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = Umat * Matrix.diagonal Ω * Wmatᵀ := by rw [hAW]

/-- Right multiplication of `A * W` in a thin SVD equals `U * Matrix.diagonal Ω`. -/
theorem IsThinSVD.mul_right {r N : ℕ} {A : Matrix (Fin N) (Fin r) ℝ} {U : StiefelManifold r N}
    {Ω : Fin r → ℝ} {W : Matrix.orthogonalGroup (Fin r) ℝ} (h : IsThinSVD A U Ω W) :
    A * W.1 = U.1 * Matrix.diagonal Ω := by
  rw [h.2, Matrix.mul_assoc, orthogonal_transpose_mul W, Matrix.mul_one]

private theorem IsThinSVD.gram_mul_vec {r N : ℕ} {A : Matrix (Fin N) (Fin r) ℝ}
    {U : StiefelManifold r N} {Ω : Fin r → ℝ} {W : Matrix.orthogonalGroup (Fin r) ℝ}
    (h : IsThinSVD A U Ω W) (j : Fin r) :
    (Aᵀ * A) *ᵥ W.1.col j = (Ω j ^ 2) • W.1.col j := by
  have hgram : Aᵀ * A = W.1 * Matrix.diagonal (fun i ↦ Ω i ^ 2) * W.1ᵀ := by
    rw [h.2]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.1ᵀ U.1, U.2, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal Ω),
      Matrix.diagonal_mul_diagonal]
    congr 1; ext k; simp [sq]
  have hcol : W.1ᵀ *ᵥ W.1.col j = Pi.single j 1 := funext fun k ↦ by
    have hk := congrFun (congrFun (orthogonal_transpose_mul W) k) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hk
    simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.single_apply, eq_comm] using hk
  rw [hgram, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol]
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, Matrix.col_apply,
    mul_comm]

/-- Spectral functional calculus uniqueness for thin SVDs: for any function $f : \mathbb{R} \to
\mathbb{R}$ with $f(0) = 0$, the matrix $\mathbf{U} \mathrm{diag}(f \circ \boldsymbol{\Omega})
\mathbf{W}^\top$ depends only on $\mathbf{A}$ and not on the choice of thin SVD
$(\mathbf{U}, \boldsymbol{\Omega}, \mathbf{W})$. -/
theorem isThinSVD_functional_unique {r N : ℕ} {A : Matrix (Fin N) (Fin r) ℝ}
    {U₁ U₂ : StiefelManifold r N} {Ω₁ Ω₂ : Fin r → ℝ}
    {W₁ W₂ : Matrix.orthogonalGroup (Fin r) ℝ}
    (h₁ : IsThinSVD A U₁ Ω₁ W₁) (h₂ : IsThinSVD A U₂ Ω₂ W₂) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    U₁.1 * Matrix.diagonal (f ∘ Ω₁) * W₁.1ᵀ = U₂.1 * Matrix.diagonal (f ∘ Ω₂) * W₂.1ᵀ := by
  suffices hmul :
      (U₁.1 * Matrix.diagonal (f ∘ Ω₁) * W₁.1ᵀ) * W₁.1 =
        (U₂.1 * Matrix.diagonal (f ∘ Ω₂) * W₂.1ᵀ) * W₁.1 by
    calc U₁.1 * Matrix.diagonal (f ∘ Ω₁) * W₁.1ᵀ
        = ((U₁.1 * Matrix.diagonal (f ∘ Ω₁) * W₁.1ᵀ) * W₁.1) * W₁.1ᵀ := by
          rw [Matrix.mul_assoc _ W₁.1 W₁.1ᵀ, mul_orthogonal_transpose W₁, Matrix.mul_one]
      _ = ((U₂.1 * Matrix.diagonal (f ∘ Ω₂) * W₂.1ᵀ) * W₁.1) * W₁.1ᵀ := by rw [hmul]
      _ = U₂.1 * Matrix.diagonal (f ∘ Ω₂) * W₂.1ᵀ := by
          rw [Matrix.mul_assoc _ W₁.1 W₁.1ᵀ, mul_orthogonal_transpose W₁, Matrix.mul_one]
  rw [Matrix.mul_assoc _ W₁.1ᵀ W₁.1, orthogonal_transpose_mul W₁, Matrix.mul_one]
  ext i j
  let c : Fin r → ℝ := W₂.1ᵀ *ᵥ W₁.1.col j
  have hcol_W1 : W₁.1.col j = W₂.1 *ᵥ c := by
    simp [c, Matrix.mulVec_mulVec, mul_orthogonal_transpose W₂]
  have hc_eig : ∀ k : Fin r, c k ≠ 0 → Ω₂ k = Ω₁ j := fun k hck ↦ by
    have heq1 : W₂.1ᵀ *ᵥ ((Aᵀ * A) *ᵥ W₁.1.col j) = (Ω₁ j ^ 2) • c := by
      rw [h₁.gram_mul_vec j, Matrix.mulVec_smul]
    have hgram2 : W₂.1ᵀ * (Aᵀ * A) * W₂.1 = Matrix.diagonal (fun m ↦ Ω₂ m ^ 2) := by
      rw [h₂.2]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U₂.1ᵀ U₂.1, U₂.2, Matrix.one_mul,
        ← Matrix.mul_assoc W₂.1ᵀ W₂.1, orthogonal_transpose_mul W₂, Matrix.one_mul,
        Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      congr 1; ext m; ring
    have heq2 : W₂.1ᵀ *ᵥ ((Aᵀ * A) *ᵥ W₁.1.col j) =
        (Matrix.diagonal fun m ↦ Ω₂ m ^ 2) *ᵥ c := by
      rw [hcol_W1, ← hgram2]; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hcoord := congrFun (heq2.symm.trans heq1) k
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcoord
    exact (sq_eq_sq₀ (h₂.1 k) (h₁.1 j)).mp (mul_right_cancel₀ hck hcoord)
  have hLHS : (U₁.1 * Matrix.diagonal (f ∘ Ω₁)) i j = f (Ω₁ j) * U₁.1 i j := by
    simp [Matrix.mul_diagonal, mul_comm]
  have hRHS_vec : ((U₂.1 * Matrix.diagonal (f ∘ Ω₂) * W₂.1ᵀ) * W₁.1) i j =
      ((U₂.1 * Matrix.diagonal (f ∘ Ω₂)) *ᵥ c) i := by
    rw [show ((U₂.1 * Matrix.diagonal (f ∘ Ω₂) * W₂.1ᵀ) * W₁.1) i j =
      ((U₂.1 * Matrix.diagonal (f ∘ Ω₂) * W₂.1ᵀ) *ᵥ W₁.1.col j) i by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply], Matrix.mulVec_mulVec]
  rw [hLHS, hRHS_vec]
  by_cases hΩ0 : Ω₁ j = 0
  · rw [hΩ0, hf0, zero_mul]; symm
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Function.comp_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hck : c k = 0
    · simp [hck]
    · rw [hc_eig k hck, hΩ0, hf0, mul_zero, zero_mul]
  · have hA1 : (A *ᵥ W₁.1.col j) i = Ω₁ j * U₁.1 i j := by
      have hm := congrFun (congrFun h₁.mul_right i) j
      simp only [Matrix.mul_diagonal] at hm
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using hm
    have hA2 : (A *ᵥ W₁.1.col j) i = Ω₁ j * (U₂.1 *ᵥ c) i := by
      rw [hcol_W1, Matrix.mulVec_mulVec, h₂.mul_right]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hck : c k = 0
      · simp [hck]
      · rw [hc_eig k hck]; ring
    rw [mul_left_cancel₀ hΩ0 (hA1.symm.trans hA2)]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Function.comp_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hck : c k = 0
    · simp [hck]
    · rw [hc_eig k hck]; ring

/-- Projected Grassmann slope matrix
$(\mathbf{I}_N - \mathbf{V}_0 \mathbf{V}_0^\top) \mathbf{V}_m (\mathbf{V}_0^\top \mathbf{V}_m)^{-1}$
whose thin SVD determines the Grassmann logarithm of $\mathrm{range}(\mathbf{V}_m)$ at
$\mathrm{range}(\mathbf{V}_0)$. -/
noncomputable def grassmannProjSlope {r N : ℕ} (V₀ V_m : StiefelManifold r N) :
    Matrix (Fin N) (Fin r) ℝ :=
  (1 - V₀.1 * V₀.1ᵀ) * V_m.1 * (V₀.1ᵀ * V_m.1)⁻¹

/-- Definitional formula for `grassmannProjSlope`. -/
theorem grassmannProjSlope_def {r N : ℕ} (V₀ V_m : StiefelManifold r N) :
    grassmannProjSlope V₀ V_m = (1 - V₀.1 * V₀.1ᵀ) * V_m.1 * (V₀.1ᵀ * V_m.1)⁻¹ := (rfl)

/-- Simplified algebraic form of `grassmannProjSlope` when `V₀.1ᵀ * V_m.1` is invertible:
`grassmannProjSlope V₀ V_m = V_m.1 * (V₀.1ᵀ * V_m.1)⁻¹ - V₀.1`. -/
theorem grassmannProjSlope_eq_sub {r N : ℕ} (V₀ V_m : StiefelManifold r N)
    (hP : IsUnit (V₀.1ᵀ * V_m.1)) :
    grassmannProjSlope V₀ V_m = V_m.1 * (V₀.1ᵀ * V_m.1)⁻¹ - V₀.1 := by
  have hPdet : IsUnit (V₀.1ᵀ * V_m.1).det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  rw [grassmannProjSlope_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul,
    Matrix.mul_assoc V₀.1 V₀.1ᵀ V_m.1, Matrix.mul_assoc V₀.1 (V₀.1ᵀ * V_m.1),
    Matrix.mul_nonsing_inv _ hPdet, Matrix.mul_one]

/-- The projected slope matrix always lies in the horizontal tangent space at `V₀`:
`V₀.1ᵀ * grassmannProjSlope V₀ V_m = 0`. -/
@[simp, grind =] theorem transpose_mul_grassmannProjSlope {r N : ℕ}
    (V₀ V_m : StiefelManifold r N) :
    V₀.1ᵀ * grassmannProjSlope V₀ V_m = 0 := by
  rw [grassmannProjSlope_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_sub,
    Matrix.mul_one, ← Matrix.mul_assoc V₀.1ᵀ V₀.1, V₀.2, Matrix.one_mul, sub_self,
    Matrix.zero_mul, Matrix.zero_mul]

/-- If `M ∈ grassmannHorizTangent V₀` has thin SVD `(U, Ω, W)` and `f 0 = 0`, then
`U.1 * Matrix.diagonal (f ∘ Ω) * W.1ᵀ` also lies in `grassmannHorizTangent V₀`. -/
theorem horizTangent_of_isThinSVD {r N : ℕ} {V₀ : StiefelManifold r N}
    {M : Matrix (Fin N) (Fin r) ℝ} (hM : M ∈ grassmannHorizTangent V₀)
    {U : StiefelManifold r N} {Ω : Fin r → ℝ} {W : Matrix.orthogonalGroup (Fin r) ℝ}
    (hSVD : IsThinSVD M U Ω W) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    U.1 * Matrix.diagonal (f ∘ Ω) * W.1ᵀ ∈ grassmannHorizTangent V₀ := by
  rw [mem_grassmannHorizTangent_iff] at hM ⊢
  have hUW : V₀.1ᵀ * (U.1 * Matrix.diagonal (f ∘ Ω)) = 0 := by
    have hMW : V₀.1ᵀ * U.1 * Matrix.diagonal Ω = 0 := by
      rw [Matrix.mul_assoc, ← hSVD.mul_right, ← Matrix.mul_assoc, hM, Matrix.zero_mul]
    ext i j; rw [← Matrix.mul_assoc]
    simp only [Matrix.mul_diagonal, Matrix.zero_apply, Function.comp_apply]
    by_cases hΩ : Ω j = 0
    · simp [hΩ, hf0]
    · have hij := congrFun (congrFun hMW i) j
      simp only [Matrix.mul_diagonal, Matrix.zero_apply] at hij
      simp [(mul_eq_zero.mp hij).resolve_right hΩ]
  rw [← Matrix.mul_assoc, hUW, Matrix.zero_mul]

/-- The Grassmann logarithm $\mathbf{M}^m = \log_{\mathcal{S}_0}(\mathcal{S}_m)$ at reference
frame $\mathbf{V}_0 \in \mathcal{ST}(r, N)$ of a neighboring frame $\mathbf{V}_m \in
\mathcal{ST}(r, N)$ with invertible overlap $\mathbf{P} = \mathbf{V}_0^\top \mathbf{V}_m$, defined
via a thin SVD $(\mathbf{U}, \boldsymbol{\Omega}, \mathbf{W})$ of `grassmannProjSlope V₀ V_m` as
$\mathbf{U} \mathrm{diag}(\tan^{-1}(\boldsymbol{\Omega})) \mathbf{W}^\top$. By
`grassmannLog_eq_of_isThinSVD`, this matrix is independent of the chosen thin SVD. -/
noncomputable def grassmannLog {r N : ℕ} (hr : r ≤ N) (V₀ V_m : StiefelManifold r N)
    (_hP : IsUnit (V₀.1ᵀ * V_m.1)) : Matrix (Fin N) (Fin r) ℝ :=
  let h := exists_isThinSVD hr (grassmannProjSlope V₀ V_m)
  h.choose.1 * Matrix.diagonal (Real.arctan ∘ h.choose_spec.choose) *
    h.choose_spec.choose_spec.choose.1ᵀ

/-- SVD-choice independence of `grassmannLog`: for *every* thin SVD `(U, Ω, W)` of
`grassmannProjSlope V₀ V_m`, `grassmannLog hr V₀ V_m hP` equals
`U.1 * Matrix.diagonal (Real.arctan ∘ Ω) * W.1ᵀ`. -/
theorem grassmannLog_eq_of_isThinSVD {r N : ℕ} (hr : r ≤ N) (V₀ V_m : StiefelManifold r N)
    (hP : IsUnit (V₀.1ᵀ * V_m.1)) {U : StiefelManifold r N} {Ω : Fin r → ℝ}
    {W : Matrix.orthogonalGroup (Fin r) ℝ}
    (hSVD : IsThinSVD (grassmannProjSlope V₀ V_m) U Ω W) :
    grassmannLog hr V₀ V_m hP = U.1 * Matrix.diagonal (Real.arctan ∘ Ω) * W.1ᵀ := by
  let h := exists_isThinSVD hr (grassmannProjSlope V₀ V_m)
  exact isThinSVD_functional_unique h.choose_spec.choose_spec.choose_spec hSVD Real.arctan_zero

/-- The Grassmann logarithm always belongs to the horizontal tangent space
`grassmannHorizTangent V₀` ($\mathbf{V}_0^\top \mathbf{M}^m = 0$). -/
theorem grassmannLog_mem_horizTangent {r N : ℕ} (hr : r ≤ N) (V₀ V_m : StiefelManifold r N)
    (hP : IsUnit (V₀.1ᵀ * V_m.1)) :
    grassmannLog hr V₀ V_m hP ∈ grassmannHorizTangent V₀ := by
  let h := exists_isThinSVD hr (grassmannProjSlope V₀ V_m)
  rw [grassmannLog_eq_of_isThinSVD hr V₀ V_m hP h.choose_spec.choose_spec.choose_spec]
  exact horizTangent_of_isThinSVD (transpose_mul_grassmannProjSlope V₀ V_m)
    h.choose_spec.choose_spec.choose_spec Real.arctan_zero

/-- The Grassmann logarithm at the reference frame itself vanishes:
$\log_{\mathcal{S}_0}(\mathcal{S}_0) = 0$. -/
@[simp, grind =] theorem grassmannLog_self {r N : ℕ} (hr : r ≤ N) (V₀ : StiefelManifold r N)
    (hP : IsUnit (V₀.1ᵀ * V₀.1)) :
    grassmannLog hr V₀ V₀ hP = 0 := by
  have hslope : grassmannProjSlope V₀ V₀ = 0 := by
    rw [grassmannProjSlope_eq_sub V₀ V₀ hP, V₀.2, inv_one, Matrix.mul_one, sub_self]
  have hSVD : IsThinSVD (grassmannProjSlope V₀ V₀) V₀ (fun _ ↦ 0) 1 := by
    refine ⟨fun _ ↦ le_rfl, ?_⟩
    simp [hslope]
  rw [grassmannLog_eq_of_isThinSVD hr V₀ V₀ hP hSVD]
  have hdiag : Matrix.diagonal (Real.arctan ∘ fun _ : Fin r ↦ (0 : ℝ)) = 0 := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  simp [hdiag]

/-- Right $O(r)$-gauge invariance of the projected slope in the target frame $\mathbf{V}_m$:
replacing $\mathbf{V}_m$ by $\mathbf{V}_m \mathbf{Q}$ ($\mathbf{Q} \in O(r)$) leaves
`grassmannProjSlope` unchanged. -/
theorem grassmannProjSlope_mul_orthogonal {r N : ℕ} (V₀ V_m : StiefelManifold r N)
    (Q : Matrix.orthogonalGroup (Fin r) ℝ) (hP : IsUnit (V₀.1ᵀ * V_m.1)) :
    grassmannProjSlope V₀ (stiefelMulOrthogonal V_m Q) = grassmannProjSlope V₀ V_m := by
  have hQunit : IsUnit Q.1 := ⟨Unitary.toUnits Q, rfl⟩
  have hPQ : IsUnit (V₀.1ᵀ * (V_m.1 * Q.1)) := by
    rw [← Matrix.mul_assoc]; exact hP.mul hQunit
  rw [grassmannProjSlope_eq_sub V₀ (stiefelMulOrthogonal V_m Q) hPQ,
    grassmannProjSlope_eq_sub V₀ V_m hP, coe_stiefelMulOrthogonal,
    ← Matrix.mul_assoc V₀.1ᵀ V_m.1 Q.1,
    Matrix.mul_inv_rev, Matrix.nonsing_inv_eq_ringInverse (A := Q.1)]
  have hQinv : Ring.inverse Q.1 = Q.1ᵀ := by
    rw [← show (Unitary.toUnits Q : Matrix (Fin r) (Fin r) ℝ) = Q.1 from rfl, Ring.inverse_unit]
    rfl
  rw [hQinv]
  calc V_m.1 * Q.1 * (Q.1ᵀ * (V₀.1ᵀ * V_m.1)⁻¹) - V₀.1
      = V_m.1 * (Q.1 * Q.1ᵀ) * (V₀.1ᵀ * V_m.1)⁻¹ - V₀.1 := by simp only [Matrix.mul_assoc]
    _ = V_m.1 * (V₀.1ᵀ * V_m.1)⁻¹ - V₀.1 := by rw [mul_orthogonal_transpose Q, Matrix.mul_one]

/-- Right $O(r)$-gauge invariance of `grassmannLog` in the target frame $\mathbf{V}_m$:
`grassmannLog` depends on $\mathbf{V}_m$ strictly through the subspace
`stiefelToGrassmann V_m` it spans. -/
theorem grassmannLog_mul_orthogonal {r N : ℕ} (hr : r ≤ N) (V₀ V_m : StiefelManifold r N)
    (Q : Matrix.orthogonalGroup (Fin r) ℝ) (hP : IsUnit (V₀.1ᵀ * V_m.1))
    (hPQ : IsUnit (V₀.1ᵀ * (stiefelMulOrthogonal V_m Q).1)) :
    grassmannLog hr V₀ (stiefelMulOrthogonal V_m Q) hPQ = grassmannLog hr V₀ V_m hP := by
  let h := exists_isThinSVD hr (grassmannProjSlope V₀ V_m)
  have hSVD : IsThinSVD (grassmannProjSlope V₀ (stiefelMulOrthogonal V_m Q))
      h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose := by
    rw [grassmannProjSlope_mul_orthogonal V₀ V_m Q hP]; exact h.choose_spec.choose_spec.choose_spec
  rw [grassmannLog_eq_of_isThinSVD hr V₀ (stiefelMulOrthogonal V_m Q) hPQ hSVD,
    grassmannLog_eq_of_isThinSVD hr V₀ V_m hP h.choose_spec.choose_spec.choose_spec]

/-- Entrywise linear interpolation $\mathbf{M}^* = \sum_{m} w_m \mathbf{M}^m$ of tangent-space
matrices over a finite index set of sample nodes. -/
def entrywiseMatrixInterp {ι : Type*} [Fintype ι] {r N : ℕ} (w : ι → ℝ)
    (M : ι → Matrix (Fin N) (Fin r) ℝ) : Matrix (Fin N) (Fin r) ℝ :=
  ∑ m, w m • M m

/-- Entry-by-entry scalar formula $(M^*)_{ij} = \sum_m w_m M^m_{ij}$ for
`entrywiseMatrixInterp`. -/
@[simp, grind =] theorem entrywiseMatrixInterp_apply {ι : Type*} [Fintype ι] {r N : ℕ}
    (w : ι → ℝ) (M : ι → Matrix (Fin N) (Fin r) ℝ) (i : Fin N) (j : Fin r) :
    entrywiseMatrixInterp w M i j = ∑ m, w m * M m i j := by
  simp [entrywiseMatrixInterp, Matrix.sum_apply]

/-- Entrywise linear interpolation preserves membership in the horizontal tangent space
`grassmannHorizTangent V₀` for arbitrary scalar weights. -/
theorem entrywiseMatrixInterp_mem_horizTangent {ι : Type*} [Fintype ι] {r N : ℕ}
    (V₀ : StiefelManifold r N) (w : ι → ℝ) {M : ι → Matrix (Fin N) (Fin r) ℝ}
    (hM : ∀ m, M m ∈ grassmannHorizTangent V₀) :
    entrywiseMatrixInterp w M ∈ grassmannHorizTangent V₀ :=
  Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ (w m) (hM m)

/-- Nodal Kronecker-delta exactness of `entrywiseMatrixInterp`: if the weight vector $w$ satisfies
$w(m_*) = 1$ and $w(m) = 0$ for $m \ne m_*$, then `entrywiseMatrixInterp w M = M m_*`. -/
theorem entrywiseMatrixInterp_nodal {ι : Type*} [Fintype ι] {r N : ℕ} {w : ι → ℝ} {m₀ : ι}
    (hw_self : w m₀ = 1) (hw_ne : ∀ m, m ≠ m₀ → w m = 0)
    (M : ι → Matrix (Fin N) (Fin r) ℝ) :
    entrywiseMatrixInterp w M = M m₀ := by
  rw [entrywiseMatrixInterp, Finset.sum_eq_single m₀]
  · rw [hw_self, one_smul]
  · intro m _ hm; rw [hw_ne m hm, zero_smul]
  · intro h; exact absurd (Finset.mem_univ m₀) h

/-- Univariate Lagrange interpolation basis weights $w_m(p^*) = \ell_m(p^*)$ associated with sample
parameter nodes $p : \iota \to \mathbb{R}$ evaluated at a target parameter $p^* \in \mathbb{R}$. -/
noncomputable def lagrangeInterpWeights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (p_star : ℝ) (m : ι) : ℝ :=
  (Lagrange.basis Finset.univ p m).eval p_star

/-- Entrywise univariate Lagrange polynomial interpolation of matrices matches evaluating
`Lagrange.interpolate` on each $(i, j)$ matrix entry. -/
theorem entrywiseMatrixInterp_lagrange_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {r N : ℕ}
    (p : ι → ℝ) (p_star : ℝ) (M : ι → Matrix (Fin N) (Fin r) ℝ) (i : Fin N) (j : Fin r) :
    entrywiseMatrixInterp (lagrangeInterpWeights p p_star) M i j =
      (Lagrange.interpolate Finset.univ p (fun m ↦ M m i j)).eval p_star := by
  simp [lagrangeInterpWeights, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, mul_comm]

/-- Lagrange interpolation weights satisfy the Kronecker-delta property at distinct sample nodes. -/
theorem lagrangeInterpWeights_self {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → ℝ}
    (hp : Function.Injective p) (m₀ : ι) :
    lagrangeInterpWeights p (p m₀) m₀ = 1 :=
  Lagrange.eval_basis_self hp.injOn (Finset.mem_univ m₀)

/-- Lagrange interpolation weights vanish at all other sample nodes $m \ne m_0$. -/
theorem lagrangeInterpWeights_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    {m m₀ : ι} (h : m ≠ m₀) :
    lagrangeInterpWeights p (p m₀) m = 0 :=
  Lagrange.eval_basis_of_ne h (Finset.mem_univ m₀)

/-- Repaired Grassmann exponential matrix formula (Amsallem & Farhat 2008, Eq. 15): given a
reference Stiefel matrix $\mathbf{V}_0 \in \mathcal{ST}(r, N)$ and a thin SVD
$\mathbf{M} = \mathbf{U} \mathrm{diag}(\boldsymbol{\Omega}) \mathbf{W}^\top$ of a horizontal tangent
matrix $\mathbf{M} \in \mathcal{T}_{\mathcal{S}_0}$, the exponential representative is
$\mathbf{V}_0 \mathbf{W} \cos(\boldsymbol{\Omega}) + \mathbf{U} \sin(\boldsymbol{\Omega})$. -/
noncomputable def grassmannExpFormula {r N : ℕ} (V₀ U : StiefelManifold r N) (Ω : Fin r → ℝ)
    (W : Matrix.orthogonalGroup (Fin r) ℝ) : Matrix (Fin N) (Fin r) ℝ :=
  V₀.1 * W.1 * Matrix.diagonal (Real.cos ∘ Ω) + U.1 * Matrix.diagonal (Real.sin ∘ Ω)

/-- Definitional formula for `grassmannExpFormula`. -/
theorem grassmannExpFormula_def {r N : ℕ} (V₀ U : StiefelManifold r N) (Ω : Fin r → ℝ)
    (W : Matrix.orthogonalGroup (Fin r) ℝ) :
    grassmannExpFormula V₀ U Ω W =
      V₀.1 * W.1 * Matrix.diagonal (Real.cos ∘ Ω) + U.1 * Matrix.diagonal (Real.sin ∘ Ω) := (rfl)

/-- Unconditional Stiefel manifold membership of the Grassmann exponential for **all** $r, N$
(including $N < 2r$): whenever $\mathbf{M} \in \mathcal{T}_{\mathcal{S}_0}$ has thin SVD
$(\mathbf{U}, \boldsymbol{\Omega}, \mathbf{W})$, the columns of `grassmannExpFormula V₀ U Ω W` are
orthonormal. -/
theorem grassmannExpFormula_mem_stiefel {r N : ℕ} {V₀ U : StiefelManifold r N}
    {M : Matrix (Fin N) (Fin r) ℝ} {Ω : Fin r → ℝ} {W : Matrix.orthogonalGroup (Fin r) ℝ}
    (hM : M ∈ grassmannHorizTangent V₀) (hSVD : IsThinSVD M U Ω W) :
    (grassmannExpFormula V₀ U Ω W)ᵀ * grassmannExpFormula V₀ U Ω W = 1 := by
  have hUsin_orth : V₀.1ᵀ * (U.1 * Matrix.diagonal (Real.sin ∘ Ω)) = 0 := by
    have hmem := mem_grassmannHorizTangent_iff.mp (horizTangent_of_isThinSVD hM hSVD Real.sin_zero)
    calc V₀.1ᵀ * (U.1 * Matrix.diagonal (Real.sin ∘ Ω))
        = (V₀.1ᵀ * (U.1 * Matrix.diagonal (Real.sin ∘ Ω) * W.1ᵀ)) * W.1 := by
          simp only [Matrix.mul_assoc, orthogonal_transpose_mul W, Matrix.mul_one]
      _ = 0 := by rw [hmem, Matrix.zero_mul]
  have hcross1 :
      (V₀.1 * W.1 * Matrix.diagonal (Real.cos ∘ Ω))ᵀ *
        (U.1 * Matrix.diagonal (Real.sin ∘ Ω)) = 0 := by
    calc (V₀.1 * W.1 * Matrix.diagonal (Real.cos ∘ Ω))ᵀ * (U.1 * Matrix.diagonal (Real.sin ∘ Ω))
        = Matrix.diagonal (Real.cos ∘ Ω) * W.1ᵀ *
            (V₀.1ᵀ * (U.1 * Matrix.diagonal (Real.sin ∘ Ω))) := by
          simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = 0 := by rw [hUsin_orth, Matrix.mul_zero]
  have hcross2 :
      (U.1 * Matrix.diagonal (Real.sin ∘ Ω))ᵀ *
        (V₀.1 * W.1 * Matrix.diagonal (Real.cos ∘ Ω)) = 0 := by
    rw [← Matrix.transpose_transpose
      ((U.1 * Matrix.diagonal (Real.sin ∘ Ω))ᵀ * (V₀.1 * W.1 * Matrix.diagonal (Real.cos ∘ Ω))),
      Matrix.transpose_mul, Matrix.transpose_transpose, hcross1, Matrix.transpose_zero]
  have hterm1 :
      (V₀.1 * W.1 * Matrix.diagonal (Real.cos ∘ Ω))ᵀ *
        (V₀.1 * W.1 * Matrix.diagonal (Real.cos ∘ Ω)) =
        Matrix.diagonal (fun i ↦ Real.cos (Ω i) ^ 2) := by
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V₀.1ᵀ V₀.1, V₀.2, Matrix.one_mul,
      ← Matrix.mul_assoc W.1ᵀ W.1, orthogonal_transpose_mul W, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i; simp [sq]
  have hterm2 :
      (U.1 * Matrix.diagonal (Real.sin ∘ Ω))ᵀ * (U.1 * Matrix.diagonal (Real.sin ∘ Ω)) =
        Matrix.diagonal (fun i ↦ Real.sin (Ω i) ^ 2) := by
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.1ᵀ U.1, U.2, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; simp [sq]
  rw [grassmannExpFormula_def, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, hterm1, hcross1, hcross2, hterm2, add_zero, zero_add]
  ext i j; by_cases hij : i = j
  · subst hij; simp [Real.cos_sq_add_sin_sq]
  · simp [hij]

/-- Canonical Stiefel element built from `grassmannExpFormula`. -/
noncomputable def grassmannExpStiefel {r N : ℕ} {V₀ U : StiefelManifold r N}
    {M : Matrix (Fin N) (Fin r) ℝ} {Ω : Fin r → ℝ} {W : Matrix.orthogonalGroup (Fin r) ℝ}
    (hM : M ∈ grassmannHorizTangent V₀) (hSVD : IsThinSVD M U Ω W) : StiefelManifold r N :=
  ⟨grassmannExpFormula V₀ U Ω W, grassmannExpFormula_mem_stiefel hM hSVD⟩

/-- Right-aligned Grassmann exponential identity: for any two thin SVDs of the same horizontal
tangent matrix $\mathbf{M}$, multiplying `grassmannExpFormula` on the right by $\mathbf{W}_i^\top$
produces the **exact same matrix**
$\mathbf{V}_0 (\mathbf{W}_i \cos(\boldsymbol{\Omega}_i) \mathbf{W}_i^\top) +
\mathbf{U}_i \sin(\boldsymbol{\Omega}_i) \mathbf{W}_i^\top$. -/
theorem grassmannExpFormula_mul_transpose_unique {r N : ℕ} {V₀ : StiefelManifold r N}
    {M : Matrix (Fin N) (Fin r) ℝ} {U₁ U₂ : StiefelManifold r N} {Ω₁ Ω₂ : Fin r → ℝ}
    {W₁ W₂ : Matrix.orthogonalGroup (Fin r) ℝ}
    (h₁ : IsThinSVD M U₁ Ω₁ W₁) (h₂ : IsThinSVD M U₂ Ω₂ W₂) :
    grassmannExpFormula V₀ U₁ Ω₁ W₁ * W₁.1ᵀ = grassmannExpFormula V₀ U₂ Ω₂ W₂ * W₂.1ᵀ := by
  have hsin := isThinSVD_functional_unique h₁ h₂ Real.sin_zero
  have hgram_eq :
      W₁.1 * Matrix.diagonal (fun i ↦ Ω₁ i ^ 2) * W₁.1ᵀ =
        W₂.1 * Matrix.diagonal (fun i ↦ Ω₂ i ^ 2) * W₂.1ᵀ := by
    have hg (U : StiefelManifold r N) (Ω : Fin r → ℝ) (W : Matrix.orthogonalGroup (Fin r) ℝ)
        (h : IsThinSVD M U Ω W) : Mᵀ * M = W.1 * Matrix.diagonal (fun i ↦ Ω i ^ 2) * W.1ᵀ := by
      rw [h.2]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U.1ᵀ U.1, U.2, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal Ω), Matrix.diagonal_mul_diagonal]
      congr 1; ext k; simp [sq]
    exact (hg U₁ Ω₁ W₁ h₁).symm.trans (hg U₂ Ω₂ W₂ h₂)
  let g : ℝ → ℝ := fun x ↦ Real.cos (√x) - 1
  let SW₁ : StiefelManifold r r := ⟨W₁.1, orthogonal_transpose_mul W₁⟩
  let SW₂ : StiefelManifold r r := ⟨W₂.1, orthogonal_transpose_mul W₂⟩
  have hg_sub := isThinSVD_functional_unique
    (A := W₁.1 * Matrix.diagonal (fun i ↦ Ω₁ i ^ 2) * W₁.1ᵀ)
    (U₁ := SW₁) (U₂ := SW₂) (f := g)
    ⟨fun i ↦ sq_nonneg (Ω₁ i), rfl⟩ ⟨fun i ↦ sq_nonneg (Ω₂ i), hgram_eq⟩ (by simp [g])
  have hg_expand (Ω : Fin r → ℝ) (hΩ : ∀ i, 0 ≤ Ω i) (W : Matrix.orthogonalGroup (Fin r) ℝ) :
      W.1 * Matrix.diagonal (g ∘ fun i ↦ Ω i ^ 2) * W.1ᵀ =
        W.1 * Matrix.diagonal (Real.cos ∘ Ω) * W.1ᵀ - 1 := by
    have hdiag : Matrix.diagonal (g ∘ fun i ↦ Ω i ^ 2) =
        Matrix.diagonal (Real.cos ∘ Ω) - 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [g, Real.sqrt_sq (hΩ i)]
      · simp [hij]
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_orthogonal_transpose W]
  have hcos :
      W₁.1 * Matrix.diagonal (Real.cos ∘ Ω₁) * W₁.1ᵀ =
        W₂.1 * Matrix.diagonal (Real.cos ∘ Ω₂) * W₂.1ᵀ := by
    change W₁.1 * Matrix.diagonal (g ∘ fun i ↦ Ω₁ i ^ 2) * W₁.1ᵀ =
      W₂.1 * Matrix.diagonal (g ∘ fun i ↦ Ω₂ i ^ 2) * W₂.1ᵀ at hg_sub
    rw [hg_expand Ω₁ h₁.1 W₁, hg_expand Ω₂ h₂.1 W₂] at hg_sub
    exact sub_left_inj.mp hg_sub
  rw [grassmannExpFormula_def, grassmannExpFormula_def, Matrix.add_mul, Matrix.add_mul, hsin]
  congr 1; simp only [Matrix.mul_assoc] at hcos ⊢; rw [hcos]

/-- The Grassmann subspace spanned by `grassmannExpFormula V₀ U Ω W` is completely independent of
the choice of thin SVD `(U, Ω, W)` of $\mathbf{M} \in \mathcal{T}_{\mathcal{S}_0}$. -/
theorem grassmannExpStiefel_subspace_unique {r N : ℕ} {V₀ : StiefelManifold r N}
    {M : Matrix (Fin N) (Fin r) ℝ} (hM : M ∈ grassmannHorizTangent V₀)
    {U₁ U₂ : StiefelManifold r N} {Ω₁ Ω₂ : Fin r → ℝ}
    {W₁ W₂ : Matrix.orthogonalGroup (Fin r) ℝ}
    (h₁ : IsThinSVD M U₁ Ω₁ W₁) (h₂ : IsThinSVD M U₂ Ω₂ W₂) :
    stiefelToGrassmann (grassmannExpStiefel hM h₁) =
      stiefelToGrassmann (grassmannExpStiefel hM h₂) := by
  rw [stiefelToGrassmann_eq_iff]
  refine ⟨⟨W₁.1ᵀ * W₂.1, ?_⟩, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W₁.1 W₁.1ᵀ, mul_orthogonal_transpose W₁, Matrix.one_mul,
      orthogonal_transpose_mul W₂]
  · change grassmannExpFormula V₀ U₂ Ω₂ W₂ = grassmannExpFormula V₀ U₁ Ω₁ W₁ * (W₁.1ᵀ * W₂.1)
    rw [← Matrix.mul_assoc, grassmannExpFormula_mul_transpose_unique h₁ h₂,
      Matrix.mul_assoc, orthogonal_transpose_mul W₂, Matrix.mul_one]

/-- Canonical Grassmann exponential map $\exp_{\mathcal{S}_0} : \mathcal{T}_{\mathcal{S}_0} \to
\mathcal{G}(r, N)$ mapping a horizontal tangent matrix $\mathbf{M}$ to the $r$-dimensional subspace
spanned by `grassmannExpFormula V₀ U Ω W` for any thin SVD of $\mathbf{M}$. -/
noncomputable def grassmannExpSubspace {r N : ℕ} (hr : r ≤ N) (V₀ : StiefelManifold r N)
    (M : Matrix (Fin N) (Fin r) ℝ) (hM : M ∈ grassmannHorizTangent V₀) :
    GrassmannManifold r N :=
  let h := exists_isThinSVD hr M
  stiefelToGrassmann (grassmannExpStiefel hM h.choose_spec.choose_spec.choose_spec)

/-- Characterization of `grassmannExpSubspace` via *any* thin SVD `(U, Ω, W)` of `M`. -/
theorem grassmannExpSubspace_eq_of_isThinSVD {r N : ℕ} (hr : r ≤ N) (V₀ : StiefelManifold r N)
    {M : Matrix (Fin N) (Fin r) ℝ} (hM : M ∈ grassmannHorizTangent V₀)
    {U : StiefelManifold r N} {Ω : Fin r → ℝ} {W : Matrix.orthogonalGroup (Fin r) ℝ}
    (hSVD : IsThinSVD M U Ω W) :
    grassmannExpSubspace hr V₀ M hM = stiefelToGrassmann (grassmannExpStiefel hM hSVD) := by
  let h := exists_isThinSVD hr M
  exact grassmannExpStiefel_subspace_unique hM h.choose_spec.choose_spec.choose_spec hSVD

/-- Exact inverse theorem on $\mathcal{G}(r, N)$: for **all** $r \le N$ and any two Stiefel frames
$\mathbf{V}_0, \mathbf{V}_m \in \mathcal{ST}(r, N)$ with invertible overlap
$\mathbf{V}_0^\top \mathbf{V}_m$, the Grassmann exponential of the Grassmann logarithm recovers the
exact subspace spanned by $\mathbf{V}_m$:
$\exp_{\mathcal{S}_0}(\log_{\mathcal{S}_0}(\mathcal{S}_m)) = \mathcal{S}_m$. -/
theorem grassmannExpSubspace_grassmannLog {r N : ℕ} (hr : r ≤ N)
    (V₀ V_m : StiefelManifold r N) (hP : IsUnit (V₀.1ᵀ * V_m.1)) :
    grassmannExpSubspace hr V₀ (grassmannLog hr V₀ V_m hP)
      (grassmannLog_mem_horizTangent hr V₀ V_m hP) = stiefelToGrassmann V_m := by
  obtain ⟨U, Ω, W, hSVD⟩ := exists_isThinSVD hr (grassmannProjSlope V₀ V_m)
  have hlog : grassmannLog hr V₀ V_m hP = U.1 * Matrix.diagonal (Real.arctan ∘ Ω) * W.1ᵀ :=
    grassmannLog_eq_of_isThinSVD hr V₀ V_m hP hSVD
  have hlog_svd : IsThinSVD (grassmannLog hr V₀ V_m hP) U (Real.arctan ∘ Ω) W :=
    ⟨fun i ↦ Real.arctan_nonneg.mpr (hSVD.1 i), hlog⟩
  rw [grassmannExpSubspace_eq_of_isThinSVD hr V₀
    (grassmannLog_mem_horizTangent hr V₀ V_m hP) hlog_svd, stiefelToGrassmann_eq_iff]
  let V_exp := grassmannExpStiefel (grassmannLog_mem_horizTangent hr V₀ V_m hP) hlog_svd
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun i ↦ √(1 + Ω i ^ 2))
  have hcos_mul : Matrix.diagonal (Real.cos ∘ Real.arctan ∘ Ω) * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin r) (α := ℝ) with i
    simp only [Function.comp_apply, Real.cos_arctan]
    exact one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsin_mul : Matrix.diagonal (Real.sin ∘ Real.arctan ∘ Ω) * D = Matrix.diagonal Ω := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
    simp only [Function.comp_apply, Real.sin_arctan]
    exact div_mul_cancel₀ (Ω i) (Real.sqrt_pos.mpr (by positivity)).ne'
  have hVexp_D : V_exp.1 * (D * W.1ᵀ) = V_m.1 * (V₀.1ᵀ * V_m.1)⁻¹ := by
    change grassmannExpFormula V₀ U (Real.arctan ∘ Ω) W * (D * W.1ᵀ) = _
    rw [grassmannExpFormula_def, ← Matrix.mul_assoc _ D W.1ᵀ, Matrix.add_mul,
      Matrix.mul_assoc (V₀.1 * W.1), hcos_mul, Matrix.mul_one,
      Matrix.mul_assoc U.1, hsin_mul, Matrix.add_mul,
      Matrix.mul_assoc V₀.1 W.1 W.1ᵀ, mul_orthogonal_transpose W, Matrix.mul_one,
      ← hSVD.2, grassmannProjSlope_eq_sub V₀ V_m hP, add_sub_cancel]
  have hPdet : IsUnit (V₀.1ᵀ * V_m.1).det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  let Qmat : Matrix (Fin r) (Fin r) ℝ := D * W.1ᵀ * (V₀.1ᵀ * V_m.1)
  have hVm_eq : V_m.1 = V_exp.1 * Qmat := by
    calc V_m.1 = (V_m.1 * (V₀.1ᵀ * V_m.1)⁻¹) * (V₀.1ᵀ * V_m.1) := by
          rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hPdet, Matrix.mul_one]
      _ = V_exp.1 * Qmat := by rw [← hVexp_D]; simp only [Qmat, Matrix.mul_assoc]
  have hQ_orth : Qmat ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    calc Qmatᵀ * Qmat
        = (V_exp.1 * Qmat)ᵀ * (V_exp.1 * Qmat) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc V_exp.1ᵀ V_exp.1, V_exp.2, Matrix.one_mul]
      _ = 1 := by rw [← hVm_eq, V_m.2]
  exact ⟨⟨Qmat, hQ_orth⟩, hVm_eq⟩

/-- Nodal exactness of ROB manifold interpolation: at any training parameter node $m_* \in \iota$
whose interpolation weights satisfy the Kronecker-delta condition ($w(m_*) = 1$, $w(m) = 0$ for
$m \ne m_*$, as provided by `lagrangeInterpWeights`), interpolating the Grassmann logarithms and
applying `grassmannExpSubspace` recovers `stiefelToGrassmann (V m_*)` exactly. -/
theorem grassmannExpSubspace_nodal_exact {ι : Type*} [Fintype ι] {r N : ℕ} (hr : r ≤ N)
    (V₀ : StiefelManifold r N) (V : ι → StiefelManifold r N)
    (hP : ∀ m, IsUnit (V₀.1ᵀ * (V m).1)) {w : ι → ℝ} {m₀ : ι}
    (hw_self : w m₀ = 1) (hw_ne : ∀ m, m ≠ m₀ → w m = 0) :
    grassmannExpSubspace hr V₀
      (entrywiseMatrixInterp w (fun m ↦ grassmannLog hr V₀ (V m) (hP m)))
      (entrywiseMatrixInterp_mem_horizTangent V₀ w
        (fun m ↦ grassmannLog_mem_horizTangent hr V₀ (V m) (hP m))) =
      stiefelToGrassmann (V m₀) := by
  have hinterp := entrywiseMatrixInterp_nodal hw_self hw_ne
    (fun m ↦ grassmannLog hr V₀ (V m) (hP m))
  have hcongr :
      ∀ (M₁ M₂ : Matrix (Fin N) (Fin r) ℝ) (h₁ : M₁ ∈ grassmannHorizTangent V₀)
        (h₂ : M₂ ∈ grassmannHorizTangent V₀), M₁ = M₂ →
        grassmannExpSubspace hr V₀ M₁ h₁ = grassmannExpSubspace hr V₀ M₂ h₂ := by
    rintro M₁ _ h₁ h₂ rfl; rfl
  rw [hcongr _ _ _ (grassmannLog_mem_horizTangent hr V₀ (V m₀) (hP m₀)) hinterp]
  exact grassmannExpSubspace_grassmannLog hr V₀ (V m₀) (hP m₀)

/-! #### Printed Step 4 Arctan Discrepancy Counterexamples -/

/-- Reference frame $\mathbf{V}_0 = [1, 0]^\top \in \mathcal{ST}(1, 2)$ for testing the printed
exponential formula. -/
def erratumStiefelRef : StiefelManifold 1 2 :=
  ⟨Matrix.of ![![1], ![0]], by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- Target frame $\mathbf{V}_1 = [2/\sqrt{5}, 1/\sqrt{5}]^\top \in \mathcal{ST}(1, 2)$ at positive
acute angle $\tan^{-1}(1/2)$ from `erratumStiefelRef`. -/
noncomputable def erratumStiefelTarget : StiefelManifold 1 2 :=
  ⟨Matrix.of ![![2 / √5], ![1 / √5]], by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
    have hsq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hne : √5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hne]; linarith [hsq]⟩

/-- The overlap matrix $\mathbf{V}_0^\top \mathbf{V}_1 = [2/\sqrt{5}]$ on $\mathcal{ST}(1, 2)$ is
invertible. -/
theorem isUnit_erratumStiefelOverlap :
    IsUnit (erratumStiefelRef.1ᵀ * erratumStiefelTarget.1) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (erratumStiefelRef.1ᵀ * erratumStiefelTarget.1).det = 2 / √5 := by
    rw [Matrix.det_fin_one]
    simp [erratumStiefelRef, erratumStiefelTarget, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hdet, isUnit_iff_ne_zero]; positivity

/-- Discrepancy witness for the printed $\tan^{-1}(\boldsymbol{\Omega}_{k,*})$ factor in the
Grassmann exponential display: on $\mathcal{ST}(1, 2)$ with $\mathbf{V}_0 = [1, 0]^\top$,
$\mathbf{V}_1 = [2/\sqrt{5}, 1/\sqrt{5}]^\top$, and $\mathbf{M}_1 = \log_{\mathcal{S}_0}
(\mathcal{S}_1)$, for **every** decomposition $\mathbf{M}_1 = \mathbf{U}
\mathrm{diag}(\tan^{-1}(\tilde{\boldsymbol{\Omega}})) \mathbf{W}^\top$ with
$\mathbf{U} \in \mathcal{ST}(1, 2)$, $\tilde{\boldsymbol{\Omega}}_0 \ge 0$, and
$\mathbf{W} \in O(1)$, the resulting matrix $\mathbf{V}_{\mathrm{printed}} = \mathbf{V}_0
\mathbf{W} \cos(\tilde{\boldsymbol{\Omega}}) + \mathbf{U} \sin(\tilde{\boldsymbol{\Omega}})$
belongs to $\mathcal{ST}(1, 2)$ yet spans a subspace **strictly distinct** from
`stiefelToGrassmann erratumStiefelTarget`. -/
theorem grassmannExp_printed_arctan_discrepancy
    (U : StiefelManifold 1 2) (Ω_tilde : Fin 1 → ℝ) (hΩ_nonneg : ∀ i, 0 ≤ Ω_tilde i)
    (W : Matrix.orthogonalGroup (Fin 1) ℝ)
    (h_printed_svd :
      grassmannLog (by decide) erratumStiefelRef erratumStiefelTarget
          isUnit_erratumStiefelOverlap =
        U.1 * Matrix.diagonal (Real.arctan ∘ Ω_tilde) * W.1ᵀ) :
    ∃ hV : (grassmannExpFormula erratumStiefelRef U Ω_tilde W)ᵀ *
        grassmannExpFormula erratumStiefelRef U Ω_tilde W = 1,
      stiefelToGrassmann ⟨grassmannExpFormula erratumStiefelRef U Ω_tilde W, hV⟩ ≠
        stiefelToGrassmann erratumStiefelTarget := by
  let U₀ : StiefelManifold 1 2 := ⟨Matrix.of ![![0], ![1]], by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have h5 : √5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hslope : grassmannProjSlope erratumStiefelRef erratumStiefelTarget =
      Matrix.of ![![0], ![(1 : ℝ) / 2]] := by
    have hP : erratumStiefelRef.1ᵀ * erratumStiefelTarget.1 =
        Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ) / √5) := by
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp [erratumStiefelRef, erratumStiefelTarget, Matrix.mul_apply, Fin.sum_univ_two]
    have hPinv : (erratumStiefelRef.1ᵀ * erratumStiefelTarget.1)⁻¹ =
        Matrix.diagonal (fun _ : Fin 1 ↦ √5 / 2) := by
      rw [hP]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; field_simp [h5]
    rw [grassmannProjSlope_eq_sub _ _ isUnit_erratumStiefelOverlap, hPinv]
    ext i j; rw [Subsingleton.elim j 0]
    fin_cases i
    · simp [erratumStiefelRef, erratumStiefelTarget]; field_simp [h5]; ring
    · simp [erratumStiefelRef, erratumStiefelTarget]
  have hSVD_slope : IsThinSVD (grassmannProjSlope erratumStiefelRef erratumStiefelTarget)
      U₀ (fun _ ↦ (1 : ℝ) / 2) 1 := ⟨fun _ ↦ by norm_num, by
    rw [hslope]; ext i j; rw [Subsingleton.elim j 0]; fin_cases i <;> simp [U₀, Matrix.mul_apply]⟩
  have hM1 : grassmannLog (by decide) erratumStiefelRef erratumStiefelTarget
      isUnit_erratumStiefelOverlap = Matrix.of ![![0], ![Real.arctan (1 / 2)]] := by
    rw [grassmannLog_eq_of_isThinSVD (by decide) _ _ _ hSVD_slope]
    ext i j; rw [Subsingleton.elim j 0]; fin_cases i <;> simp [U₀, Matrix.vecMul, dotProduct]
  have hW_sq : W.1 0 0 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_one, sq] using
      congrFun (congrFun (orthogonal_transpose_mul W) 0) 0
  have hrow0_M := congrFun (congrFun (hM1.symm.trans h_printed_svd) 0) 0
  have hrow1_M := congrFun (congrFun (hM1.symm.trans h_printed_svd) 1) 0
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq, Function.comp_apply,
    Matrix.transpose_apply] at hrow0_M hrow1_M
  have harctan_pos : 0 < Real.arctan (1 / 2) := Real.arctan_pos.mpr (by norm_num)
  have hU00 : U.1 0 0 = 0 := by
    have hW_ne : W.1 0 0 ≠ 0 := fun h0 ↦ by norm_num [h0] at hW_sq
    have ha_ne : Real.arctan (Ω_tilde 0) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, zero_mul] at hrow1_M; exact harctan_pos.ne' hrow1_M
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hrow0_M.symm).resolve_right hW_ne)).resolve_right ha_ne
  have hU10_sq : U.1 1 0 ^ 2 = 1 := by
    have hu := congrFun (congrFun U.2 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_two,
      Fin.isValue, hU00, mul_zero, zero_add] at hu
    simpa [sq] using hu
  have hMtilde_horiz :
      U.1 * Matrix.diagonal Ω_tilde * W.1ᵀ ∈ grassmannHorizTangent erratumStiefelRef := by
    rw [mem_grassmannHorizTangent_iff]; ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [erratumStiefelRef, Matrix.mul_apply, Fin.sum_univ_two, hU00]
  refine ⟨grassmannExpFormula_mem_stiefel hMtilde_horiz ⟨hΩ_nonneg, rfl⟩, fun h_eq ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := stiefelToGrassmann_eq_iff.mp h_eq
  have hQ_sq : Q.1 0 0 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_one, sq] using
      congrFun (congrFun (orthogonal_transpose_mul Q) 0) 0
  have hUW_one : U.1 1 0 * W.1 0 0 = 1 := by
    rcases sq_eq_one_iff.mp (by rw [mul_pow, hU10_sq, hW_sq, mul_one] :
        (U.1 1 0 * W.1 0 0) ^ 2 = 1) with h1 | hm1
    · exact h1
    · exfalso
      have hneg : Real.arctan (1 / 2) = -(Real.arctan (Ω_tilde 0)) := by
        linear_combination hrow1_M + Real.arctan (Ω_tilde 0) * hm1
      linarith [Real.arctan_nonneg.mpr (hΩ_nonneg 0)]
  have hΩ_val : Ω_tilde 0 = 1 / 2 := Real.arctan_injective <| by
    have : Real.arctan (1 / 2) = Real.arctan (Ω_tilde 0) * (U.1 1 0 * W.1 0 0) := by
      linear_combination hrow1_M
    rw [hUW_one, mul_one] at this; exact this.symm
  have hVexp0 : grassmannExpFormula erratumStiefelRef U Ω_tilde W 0 0 =
      W.1 0 0 * Real.cos (1 / 2) := by
    rw [grassmannExpFormula_def]
    simp [erratumStiefelRef, Matrix.mul_apply, Matrix.vecMul, dotProduct, hU00, hΩ_val]
  have hVexp1 : grassmannExpFormula erratumStiefelRef U Ω_tilde W 1 0 =
      U.1 1 0 * Real.sin (1 / 2) := by
    rw [grassmannExpFormula_def]
    simp [erratumStiefelRef, Matrix.mul_apply, Matrix.vecMul, dotProduct, hΩ_val]
  have hQ0 : (2 : ℝ) / √5 = W.1 0 0 * Real.cos (1 / 2) * Q.1 0 0 := by
    rw [← hVexp0]; simpa [erratumStiefelTarget, Matrix.mul_apply] using congrFun (congrFun hQ 0) 0
  have hQ1 : (1 : ℝ) / √5 = U.1 1 0 * Real.sin (1 / 2) * Q.1 0 0 := by
    rw [← hVexp1]; simpa [erratumStiefelTarget, Matrix.mul_apply] using congrFun (congrFun hQ 1) 0
  have hcos_sq : (2 / √5) ^ 2 = Real.cos (1 / 2) ^ 2 := by
    rw [hQ0]; linear_combination Real.cos (1 / 2) ^ 2 * (Q.1 0 0 ^ 2 * hW_sq + hQ_sq)
  have hsin_sq : (1 / √5) ^ 2 = Real.sin (1 / 2) ^ 2 := by
    rw [hQ1]; linear_combination Real.sin (1 / 2) ^ 2 * (Q.1 0 0 ^ 2 * hU10_sq + hQ_sq)
  have hhalf_lt_pi2 : (1 : ℝ) / 2 < Real.pi / 2 := by linarith [Real.two_le_pi]
  have hcos_pos : 0 < Real.cos (1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf_lt_pi2⟩
  have hsin_pos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  have htan_val : Real.tan (1 / 2) = 1 / 2 := by
    rw [Real.tan_eq_sin_div_cos, (sq_eq_sq₀ hsin_pos.le (by positivity)).mp hsin_sq.symm,
      (sq_eq_sq₀ hcos_pos.le (by positivity)).mp hcos_sq.symm]
    field_simp [h5]
  have harctan_half : Real.arctan (1 / 2) = 1 / 2 := by
    conv_lhs => rw [← htan_val]
    exact Real.arctan_tan (by linarith [Real.pi_pos]) hhalf_lt_pi2
  exact (Real.arctan_lt_self (by norm_num : (0 : ℝ) < 1 / 2)).ne harctan_half

/-- Domain obstruction for the printed $\tan^{-1}(\boldsymbol{\Omega}_{k,*})$ factorization in Step
4: the horizontal tangent vector $\mathbf{M}_{\mathrm{big}} = [0, 2]^\top \in
\mathcal{T}_{\mathcal{S}_0}$ on $\mathcal{ST}(1, 2)$ has singular value $2 > \pi/2$ and therefore
admits **no** factorization $\mathbf{M}_{\mathrm{big}} = \mathbf{U}
\mathrm{diag}(\tan^{-1}(\tilde{\boldsymbol{\Omega}})) \mathbf{W}^\top$ with $\mathbf{U} \in
\mathcal{ST}(1, 2)$ and $\mathbf{W} \in O(1)$. -/
theorem grassmannExp_printed_arctan_no_decomp :
    Matrix.of ![![0], ![(2 : ℝ)]] ∈ grassmannHorizTangent erratumStiefelRef ∧
      ¬∃ (U : StiefelManifold 1 2) (Ω_tilde : Fin 1 → ℝ) (W : Matrix.orthogonalGroup (Fin 1) ℝ),
        Matrix.of ![![0], ![(2 : ℝ)]] =
          U.1 * Matrix.diagonal (Real.arctan ∘ Ω_tilde) * W.1ᵀ := by
  refine ⟨?_, ?_⟩
  · rw [mem_grassmannHorizTangent_iff]; ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [erratumStiefelRef, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨U, Ω_tilde, W, hEq⟩
    have hgram := congrFun (congrFun
      (congrArg (fun X : Matrix (Fin 2) (Fin 1) ℝ ↦ Xᵀ * X) hEq) 0) 0
    have hLHS : ((Matrix.of ![![0], ![(2 : ℝ)]] : Matrix (Fin 2) (Fin 1) ℝ)ᵀ *
        Matrix.of ![![0], ![(2 : ℝ)]]) 0 0 = 4 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hW_sq : W.1 0 0 ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_one, sq] using
        congrFun (congrFun (orthogonal_transpose_mul W) 0) 0
    have hRHS : ((U.1 * Matrix.diagonal (Real.arctan ∘ Ω_tilde) * W.1ᵀ)ᵀ *
        (U.1 * Matrix.diagonal (Real.arctan ∘ Ω_tilde) * W.1ᵀ)) 0 0 =
        Real.arctan (Ω_tilde 0) ^ 2 := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U.1ᵀ U.1, U.2, Matrix.one_mul]
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.diagonal_apply_eq,
        Function.comp_apply, Matrix.transpose_apply]
      linear_combination (Real.arctan (Ω_tilde 0) ^ 2) * hW_sq
    have h4 : Real.arctan (Ω_tilde 0) ^ 2 = 4 := hRHS.symm.trans (hgram.symm.trans hLHS)
    have habs : |Real.arctan (Ω_tilde 0)| < Real.pi / 2 :=
      abs_lt.mpr (Real.arctan_mem_Ioo (Ω_tilde 0))
    have hlt2 : |Real.arctan (Ω_tilde 0)| < 2 := by linarith [Real.pi_le_four]
    have hsq_lt : Real.arctan (Ω_tilde 0) ^ 2 < 4 := by
      calc Real.arctan (Ω_tilde 0) ^ 2 = |Real.arctan (Ω_tilde 0)| ^ 2 := (sq_abs _).symm
        _ < 2 ^ 2 := pow_lt_pow_left₀ hlt2 (abs_nonneg _) two_ne_zero
        _ = 4 := by norm_num
    linarith

/-! ### 3. Step A: Orthogonal Procrustes Alignment of Reduced-Order Models -/

/-- Squared Frobenius norm $\|\mathbf{A}\|_F^2 = \sum_{i,j} A_{ij}^2$ of a real $m \times n$
matrix. -/
def frobeniusNormSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

/-- Frobenius norm $\|\mathbf{A}\|_F = \sqrt{\sum_{i,j} A_{ij}^2}$ of a real $m \times n$ matrix,
matching `Matrix.Norms.Frobenius` (`frobeniusNorm_eq_norm`). -/
noncomputable def frobeniusNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  √(frobeniusNormSq A)

/-- Unfolding lemma for `frobeniusNormSq`. -/
@[simp, grind =] theorem frobeniusNormSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq A = ∑ i, ∑ j, A i j ^ 2 :=
  (rfl)

/-- Unfolding lemma for `frobeniusNorm`. -/
theorem frobeniusNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A = √(frobeniusNormSq A) :=
  (rfl)

/-- `frobeniusNormSq` is always nonnegative. -/
theorem frobeniusNormSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Trace identity $\|\mathbf{A}\|_F^2 = \mathrm{tr}(\mathbf{A}^\top \mathbf{A})$ for real
matrices. -/
theorem frobeniusNormSq_eq_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNormSq A = (Aᵀ * A).trace := by
  simp only [frobeniusNormSq_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, sq]
  exact Finset.sum_comm

/-- Compatibility of `frobeniusNorm` with `Matrix.Norms.Frobenius` norm `‖A‖`. -/
theorem frobeniusNorm_eq_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A = (open scoped Matrix.Norms.Frobenius in ‖A‖) := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobeniusNorm_def, frobeniusNormSq_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Every square $r \times r$ real matrix $\mathbf{P}$ admits an orthogonal singular value
decomposition $\mathbf{P} = \mathbf{U} \mathrm{diag}(\boldsymbol{\Sigma}) \mathbf{Z}^\top$ with
$\mathbf{U}, \mathbf{Z} \in O(r)$ and $\boldsymbol{\Sigma}_j \ge 0$. -/
theorem exists_orthogonal_svd {r : ℕ} (P : Matrix (Fin r) (Fin r) ℝ) :
    ∃ (U Z : Matrix.orthogonalGroup (Fin r) ℝ) (σ : Fin r → ℝ),
      (∀ i, 0 ≤ σ i) ∧ P = U.1 * Matrix.diagonal σ * Z.1ᵀ := by
  obtain ⟨U, σ, Z, hnonneg, hP⟩ := exists_isThinSVD (le_refl r) P
  exact ⟨⟨U.1, (Matrix.mem_orthogonalGroup_iff' (A := U.1)).mpr U.2⟩, Z, σ, hnonneg, hP⟩

/-- Orthogonal Procrustes optimality: for any two Stiefel frames $\mathbf{V}_m, \mathbf{V}_0 \in
\mathcal{ST}(r, N)$ and any orthogonal SVD $\mathbf{V}_m^\top \mathbf{V}_0 = \mathbf{U}
\mathrm{diag}(\boldsymbol{\Sigma}) \mathbf{Z}^\top$ ($\mathbf{U}, \mathbf{Z} \in O(r)$,
$\boldsymbol{\Sigma}_i \ge 0$), the orthogonal matrix $\mathbf{S}_* = \mathbf{U} \mathbf{Z}^\top \in
O(r)$ globally minimizes $\|\mathbf{V}_m \mathbf{S} - \mathbf{V}_0\|_F$ over all $\mathbf{S} \in
O(r)$. -/
theorem procrustes_minimizes_frobenius {r N : ℕ} (V_m V₀ : StiefelManifold r N)
    (U Z : Matrix.orthogonalGroup (Fin r) ℝ) (σ : Fin r → ℝ)
    (hσ : ∀ i, 0 ≤ σ i) (hSVD : V_m.1ᵀ * V₀.1 = U.1 * Matrix.diagonal σ * Z.1ᵀ) :
    U.1 * Z.1ᵀ ∈ Matrix.orthogonalGroup (Fin r) ℝ ∧
      ∀ S : Matrix.orthogonalGroup (Fin r) ℝ,
        frobeniusNorm (V_m.1 * (U.1 * Z.1ᵀ) - V₀.1) ≤ frobeniusNorm (V_m.1 * S.1 - V₀.1) := by
  have hSstar_mem : U.1 * Z.1ᵀ ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.1ᵀ U.1, orthogonal_transpose_mul U, Matrix.one_mul,
      mul_orthogonal_transpose Z]
  refine ⟨hSstar_mem, fun S ↦ Real.sqrt_le_sqrt ?_⟩
  have hexpand (Q : Matrix.orthogonalGroup (Fin r) ℝ) :
      frobeniusNormSq (V_m.1 * Q.1 - V₀.1) = 2 * (r : ℝ) - 2 * ((V_m.1ᵀ * V₀.1) * Q.1ᵀ).trace := by
    rw [frobeniusNormSq_eq_trace]
    have htr1 : (Q.1ᵀ * (V_m.1ᵀ * V₀.1)).trace = ((V_m.1ᵀ * V₀.1) * Q.1ᵀ).trace :=
      Matrix.trace_mul_comm Q.1ᵀ (V_m.1ᵀ * V₀.1)
    have htr2 : (V₀.1ᵀ * (V_m.1 * Q.1)).trace = ((V_m.1ᵀ * V₀.1) * Q.1ᵀ).trace := by
      rw [← Matrix.trace_transpose (V₀.1ᵀ * (V_m.1 * Q.1))]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [Matrix.mul_assoc, htr1]
    have hexp_mat : (V_m.1 * Q.1 - V₀.1)ᵀ * (V_m.1 * Q.1 - V₀.1) =
        1 - Q.1ᵀ * (V_m.1ᵀ * V₀.1) - (V₀.1ᵀ * (V_m.1 * Q.1) - 1) := by
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.transpose_mul, V₀.2]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V_m.1ᵀ V_m.1 Q.1, V_m.2, Matrix.one_mul, orthogonal_transpose_mul Q]
    rw [hexp_mat, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, htr1, htr2]
    simp [Matrix.trace_one, Fintype.card_fin]; ring
  let Sstar : Matrix.orthogonalGroup (Fin r) ℝ := ⟨U.1 * Z.1ᵀ, hSstar_mem⟩
  rw [hexpand Sstar, hexpand S]
  suffices htr_le : ((V_m.1ᵀ * V₀.1) * S.1ᵀ).trace ≤ ((V_m.1ᵀ * V₀.1) * Sstar.1ᵀ).trace by
    linarith
  have htr_star : ((V_m.1ᵀ * V₀.1) * Sstar.1ᵀ).trace = ∑ i, σ i := by
    change ((V_m.1ᵀ * V₀.1) * (U.1 * Z.1ᵀ)ᵀ).trace = _
    rw [hSVD, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (U.1 * Matrix.diagonal σ * Z.1ᵀ * (Z.1 * U.1ᵀ)).trace
        = (U.1 * Matrix.diagonal σ * (Z.1ᵀ * Z.1) * U.1ᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (U.1 * (Matrix.diagonal σ * U.1ᵀ)).trace := by
          rw [orthogonal_transpose_mul Z, Matrix.mul_one, Matrix.mul_assoc]
      _ = (Matrix.diagonal σ * (U.1ᵀ * U.1)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = ∑ i, σ i := by rw [orthogonal_transpose_mul U, Matrix.mul_one, Matrix.trace_diagonal]
  let R : Matrix (Fin r) (Fin r) ℝ := Z.1ᵀ * S.1ᵀ * U.1
  have hR_orth : R ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Z.1 Z.1ᵀ, mul_orthogonal_transpose Z, Matrix.one_mul,
      ← Matrix.mul_assoc S.1 S.1ᵀ, mul_orthogonal_transpose S, Matrix.one_mul,
      orthogonal_transpose_mul U]
  have htr_S : ((V_m.1ᵀ * V₀.1) * S.1ᵀ).trace = ∑ i, σ i * R i i := by
    rw [hSVD]
    calc (U.1 * Matrix.diagonal σ * Z.1ᵀ * S.1ᵀ).trace
        = (Matrix.diagonal σ * R).trace := by
          rw [Matrix.mul_assoc U.1, Matrix.mul_assoc U.1, Matrix.trace_mul_comm]
          simp only [R, Matrix.mul_assoc]
      _ = ∑ i, σ i * R i i := by simp [Matrix.trace, Matrix.diagonal_mul]
  rw [htr_star, htr_S]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hR_le : R i i ≤ 1 := by
    have hdiag := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (A := R)).mp hR_orth) i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hdiag
    have hsq_le : R i i ^ 2 ≤ 1 := by
      rw [← hdiag]
      simpa [sq] using Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (R k i)) (Finset.mem_univ i)
    exact (abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq_le))).2
  nlinarith [hσ i, hR_le]

/-- Congruence transformation $\tilde{\mathbf{B}} = \mathbf{S}^\top \mathbf{B} \mathbf{S}$ of an
$r \times r$ reduced-order operator $\mathbf{B}$ under an orthogonal Procrustes basis change
$\mathbf{S} \in O(r)$. -/
def procrustesTransformROM {r : ℕ} (S : Matrix.orthogonalGroup (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  S.1ᵀ * B * S.1

/-- Definitional formula for `procrustesTransformROM`. -/
@[simp, grind =] theorem procrustesTransformROM_def {r : ℕ} (S : Matrix.orthogonalGroup (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin r) ℝ) :
    procrustesTransformROM S B = S.1ᵀ * B * S.1 :=
  (rfl)

/-- Full-state coordinate consistency of Step A: if $\tilde{\mathbf{V}}_m = \mathbf{V}_m \mathbf{S}$
is the Procrustes-aligned basis, then any full-state snapshot $\mathbf{u} = \mathbf{V}_m \mathbf{y}$
in the span has aligned coordinates $\tilde{\mathbf{y}} = \mathbf{S}^\top \mathbf{y}$ satisfying
$\tilde{\mathbf{V}}_m \tilde{\mathbf{y}} = \mathbf{V}_m \mathbf{y}$, and the aligned reduced
evolution $\tilde{\mathbf{B}} \tilde{\mathbf{y}} = \mathbf{S}^\top (\mathbf{B} \mathbf{y})$ lifts to
the exact same full-state vector $\tilde{\mathbf{V}}_m (\tilde{\mathbf{B}} \tilde{\mathbf{y}}) =
\mathbf{V}_m (\mathbf{B} \mathbf{y})$. -/
theorem procrustesTransformROM_coord_consistent {r N : ℕ} (V_m : StiefelManifold r N)
    (S : Matrix.orthogonalGroup (Fin r) ℝ) (B : Matrix (Fin r) (Fin r) ℝ) (y : Fin r → ℝ) :
    (V_m.1 * S.1) *ᵥ (S.1ᵀ *ᵥ y) = V_m.1 *ᵥ y ∧
      (V_m.1 * S.1) *ᵥ (procrustesTransformROM S B *ᵥ (S.1ᵀ *ᵥ y)) = V_m.1 *ᵥ (B *ᵥ y) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, mul_orthogonal_transpose S, Matrix.mul_one]
  · simp only [procrustesTransformROM_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S.1 S.1ᵀ, mul_orthogonal_transpose S, Matrix.one_mul, Matrix.mul_one]

/-- Orthogonal congruence `procrustesTransformROM S` preserves matrix nonsingularity (`IsUnit`). -/
theorem isUnit_procrustesTransformROM_iff {r : ℕ} (S : Matrix.orthogonalGroup (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin r) ℝ) :
    IsUnit (procrustesTransformROM S B) ↔ IsUnit B := by
  have hS : IsUnit S.1 := ⟨Unitary.toUnits S, rfl⟩
  have hSt : IsUnit S.1ᵀ :=
    ⟨Unitary.toUnits ⟨S.1ᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr S.2⟩, rfl⟩
  rw [procrustesTransformROM_def]
  refine ⟨fun h ↦ ?_, fun h ↦ (hSt.mul h).mul hS⟩
  have hsub : B = S.1 * (S.1ᵀ * B * S.1) * S.1ᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S.1 S.1ᵀ, mul_orthogonal_transpose S, Matrix.one_mul, Matrix.mul_one]
  rw [hsub]
  exact (hS.mul h).mul hSt

/-- Orthogonal congruence `procrustesTransformROM S` preserves membership in $O(r)$. -/
theorem procrustesTransformROM_mem_orthogonalGroup {r : ℕ} (S : Matrix.orthogonalGroup (Fin r) ℝ)
    {B : Matrix (Fin r) (Fin r) ℝ} (hB : B ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    procrustesTransformROM S B ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  rw [procrustesTransformROM_def, Matrix.mem_orthogonalGroup_iff']
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc S.1 S.1ᵀ, mul_orthogonal_transpose S, Matrix.one_mul,
    ← Matrix.mul_assoc Bᵀ B, (Matrix.mem_orthogonalGroup_iff' (A := B)).mp hB,
    Matrix.one_mul, orthogonal_transpose_mul S]

/-- Orthogonal congruence `procrustesTransformROM S` preserves the characteristic polynomial
`Matrix.charpoly` (and hence all eigenvalues and algebraic multiplicities). -/
theorem charpoly_procrustesTransformROM {r : ℕ} (S : Matrix.orthogonalGroup (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin r) ℝ) :
    (procrustesTransformROM S B).charpoly = B.charpoly := by
  rw [procrustesTransformROM_def, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    mul_orthogonal_transpose S, Matrix.one_mul]

/-- Discrepancy witness for the printed objective
$\|\mathbf{V}_m^\top \mathbf{S} - \mathbf{V}_0\|_F$ preceding `\label{alg:stepA}`: even when
$r = N = 2$ (where $\mathbf{V}_m^\top \mathbf{S}$ and $\mathbf{V}_0$ have matching dimensions), take
the asymmetric rotation $\mathbf{V}_m \in \mathcal{ST}(2, 2)$ and $\mathbf{V}_0 = \mathbf{I}_2$.
Then $\mathbf{P} = \mathbf{V}_m^\top \mathbf{V}_0 = \mathbf{V}_m^\top$ has exact orthogonal SVD
$\mathbf{U} = \mathbf{V}_m^\top$, $\boldsymbol{\Sigma} = (1, 1)$, $\mathbf{Z} = \mathbf{I}_2$, so
Step A's SVD formula gives $\mathbf{S}_* = \mathbf{U} \mathbf{Z}^\top = \mathbf{V}_m^\top$ (making
the intended objective $\|\mathbf{V}_m \mathbf{S}_* - \mathbf{V}_0\|_F = 0$), whereas under the
printed transposed objective $\mathbf{S} = \mathbf{V}_m \in O(2)$ achieves $0$ while $\mathbf{S}_*$
yields strictly positive error $\|\mathbf{V}_m^\top \mathbf{S}_* - \mathbf{V}_0\|_F > 0$. -/
theorem procrustes_printed_objective_discrepancy :
    ∃ (V_m V₀ : StiefelManifold 2 2) (U Z : Matrix.orthogonalGroup (Fin 2) ℝ)
      (σ : Fin 2 → ℝ) (S_alt : Matrix.orthogonalGroup (Fin 2) ℝ),
      (∀ i, 0 ≤ σ i) ∧
      V_m.1ᵀ * V₀.1 = U.1 * Matrix.diagonal σ * Z.1ᵀ ∧
      frobeniusNorm (V_m.1 * (U.1 * Z.1ᵀ) - V₀.1) = 0 ∧
      frobeniusNorm (V_m.1ᵀ * S_alt.1 - V₀.1) <
        frobeniusNorm (V_m.1ᵀ * (U.1 * Z.1ᵀ) - V₀.1) := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
  have hR_stiefel : Rᵀ * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hR_orth : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (A := R)).mpr hR_stiefel
  let V_m : StiefelManifold 2 2 := ⟨R, hR_stiefel⟩
  let V₀ : StiefelManifold 2 2 := ⟨1, by simp⟩
  let U : Matrix.orthogonalGroup (Fin 2) ℝ :=
    ⟨Rᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr hR_orth⟩
  let Z : Matrix.orthogonalGroup (Fin 2) ℝ := 1
  refine ⟨V_m, V₀, U, Z, fun _ ↦ 1, ⟨R, hR_orth⟩, fun _ ↦ zero_le_one, by simp [V_m, V₀, U, Z],
    ?_, ?_⟩
  · have hzero : V_m.1 * (U.1 * Z.1ᵀ) - V₀.1 = 0 := by
      change R * (Rᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) - 1 = 0
      rw [Matrix.transpose_one, Matrix.mul_one,
        (Matrix.mem_orthogonalGroup_iff (A := R)).mp hR_orth, sub_self]
    simp [hzero, frobeniusNorm_def, frobeniusNormSq_def]
  · have halt : V_m.1ᵀ * R - V₀.1 = 0 := by change Rᵀ * R - 1 = 0; rw [hR_stiefel, sub_self]
    have h0 : frobeniusNorm (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      simp [frobeniusNorm_def, frobeniusNormSq_def]
    rw [halt, h0, frobeniusNorm_def, Real.sqrt_pos]
    have hentry : (V_m.1ᵀ * (U.1 * Z.1ᵀ) - V₀.1) 0 1 = 24 / 25 := by
      change (Rᵀ * (Rᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ) - 1) 0 1 = 24 / 25
      simp [R, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hle : ((V_m.1ᵀ * (U.1 * Z.1ᵀ) - V₀.1) 0 1) ^ 2 ≤
        frobeniusNormSq (V_m.1ᵀ * (U.1 * Z.1ᵀ) - V₀.1) := by
      rw [frobeniusNormSq_def]
      refine le_trans
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 2))) ?_
      exact Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        (Finset.mem_univ (0 : Fin 2))
    rw [hentry] at hle; linarith

/-! ### 4. Step B: Lie-Group Matrix Logarithm and Exponential Interpolation of PROMs -/

/-- Step B Lie-algebra logarithm map $\mathbf{M}_m = \log(\tilde{\mathbf{B}}_m
\tilde{\mathbf{B}}_{m_0}^{-1})$ mapping a nonsingular aligned reduced operator
$\tilde{\mathbf{B}}_m$ to the matrix tangent space at reference operator $\tilde{\mathbf{B}}_0$. -/
noncomputable def promLog {r : ℕ} (B₀ B_m : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  NormedSpace.log (B_m * B₀⁻¹)

/-- Definitional formula for `promLog`. -/
theorem promLog_def {r : ℕ} (B₀ B_m : Matrix (Fin r) (Fin r) ℝ) :
    promLog B₀ B_m = NormedSpace.log (B_m * B₀⁻¹) :=
  (rfl)

/-- Step B Lie-group exponential map $\tilde{\mathbf{B}}^* = \exp(\mathbf{M}^*)
\tilde{\mathbf{B}}_{m_0}$ mapping an interpolated tangent matrix $\mathbf{M}^*$ back to a
reduced-order operator. -/
noncomputable def promExp {r : ℕ} (B₀ M_star : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  NormedSpace.exp M_star * B₀

/-- Definitional formula for `promExp`. -/
theorem promExp_def {r : ℕ} (B₀ M_star : Matrix (Fin r) (Fin r) ℝ) :
    promExp B₀ M_star = NormedSpace.exp M_star * B₀ :=
  (rfl)

/-- At the reference operator $\tilde{\mathbf{B}}_0$ itself (when nonsingular), `promLog` vanishes:
$\log(\tilde{\mathbf{B}}_0 \tilde{\mathbf{B}}_0^{-1}) = \log(\mathbf{I}_r) = 0$. -/
@[simp, grind =] theorem promLog_self {r : ℕ} {B₀ : Matrix (Fin r) (Fin r) ℝ} (hB₀ : IsUnit B₀) :
    promLog B₀ B₀ = 0 := by
  have hdet : IsUnit B₀.det := (Matrix.isUnit_iff_isUnit_det _).mp hB₀
  rw [promLog_def, Matrix.mul_nonsing_inv _ hdet, NormedSpace.log_one]

/-- Evaluating `promExp` at the zero tangent matrix recovers $\tilde{\mathbf{B}}_0$ exactly. -/
@[simp, grind =] theorem promExp_zero {r : ℕ} (B₀ : Matrix (Fin r) (Fin r) ℝ) :
    promExp B₀ 0 = B₀ := by
  rw [promExp_def, NormedSpace.exp_zero, Matrix.one_mul]

/-- Lie-group manifold-preservation for nonsingular operators $GL_r(\mathbb{R})$: whenever the
reference operator $\tilde{\mathbf{B}}_0$ is nonsingular (`IsUnit`), `promExp B₀ M_star` is
nonsingular for **every** tangent matrix $\mathbf{M}^* \in \mathbb{R}^{r \times r}$. -/
theorem isUnit_promExp {r : ℕ} {B₀ : Matrix (Fin r) (Fin r) ℝ} (hB₀ : IsUnit B₀)
    (M_star : Matrix (Fin r) (Fin r) ℝ) :
    IsUnit (promExp B₀ M_star) :=
  (Matrix.isUnit_exp M_star).mul hB₀

/-- Entrywise linear interpolation of skew-symmetric tangent matrices ($\mathbf{M}_m^\top =
-\mathbf{M}_m$, the Lie algebra $\mathfrak{so}(r)$) remains skew-symmetric for arbitrary real
weights. -/
theorem transpose_entrywiseMatrixInterp_of_skew {ι : Type*} [Fintype ι] {r : ℕ} (w : ι → ℝ)
    {M : ι → Matrix (Fin r) (Fin r) ℝ} (hskew : ∀ m, (M m)ᵀ = -M m) :
    (entrywiseMatrixInterp w M)ᵀ = -entrywiseMatrixInterp w M := by
  simp only [entrywiseMatrixInterp, Matrix.transpose_sum, Matrix.transpose_smul, hskew, smul_neg,
    Finset.sum_neg_distrib]

/-- Lie-group manifold-preservation for orthogonal operators $O(r)$: whenever $\tilde{\mathbf{B}}_0
\in O(r)$ and the interpolated tangent matrix $\mathbf{M}^*$ is skew-symmetric
($(\mathbf{M}^*)^\top = -\mathbf{M}^* \in \mathfrak{so}(r)$), `promExp B₀ M_star` belongs to
$O(r)$. -/
theorem promExp_mem_orthogonalGroup {r : ℕ} {B₀ M_star : Matrix (Fin r) (Fin r) ℝ}
    (hB₀ : B₀ ∈ Matrix.orthogonalGroup (Fin r) ℝ) (hskew : M_starᵀ = -M_star) :
    promExp B₀ M_star ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  rw [promExp_def, Matrix.mem_orthogonalGroup_iff']
  have hexp_orth : (NormedSpace.exp M_star)ᵀ * NormedSpace.exp M_star = 1 := by
    rw [← Matrix.exp_transpose, hskew, ← Matrix.exp_add_of_commute (-M_star) M_star
      (Commute.neg_left (Commute.refl M_star)), neg_add_cancel, NormedSpace.exp_zero]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (NormedSpace.exp M_star)ᵀ, hexp_orth, Matrix.one_mul]
  exact (Matrix.mem_orthogonalGroup_iff' (A := B₀)).mp hB₀

/-- Local Lie-algebra tangent property on $O(r)$: for any orthogonal reference operator
$\tilde{\mathbf{B}}_0 \in O(r)$, for all $\tilde{\mathbf{B}}_m$ in a neighborhood of
$\tilde{\mathbf{B}}_0$ satisfying $\tilde{\mathbf{B}}_m \in O(r)$, the logarithm
`promLog B₀ B_m` is skew-symmetric (`(promLog B₀ B_m)ᵀ = -promLog B₀ B_m`), i.e., lies in
$\mathfrak{so}(r)$. -/
theorem eventually_transpose_promLog_eq_neg {r : ℕ} {B₀ : Matrix (Fin r) (Fin r) ℝ}
    (hB₀ : B₀ ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    ∀ᶠ B_m in 𝓝 B₀, B_m ∈ Matrix.orthogonalGroup (Fin r) ℝ →
      (promLog B₀ B_m)ᵀ = -promLog B₀ B_m := by
  open scoped Matrix.Norms.Operator in
  have hcont_mul : Continuous (fun B_m : Matrix (Fin r) (Fin r) ℝ ↦ B_m * B₀⁻¹) :=
    continuous_id.mul continuous_const
  have hB₀_unit : IsUnit B₀ := ⟨Unitary.toUnits ⟨B₀, hB₀⟩, rfl⟩
  have hB₀_det : IsUnit B₀.det := (Matrix.isUnit_iff_isUnit_det _).mp hB₀_unit
  have h_at_B₀ : B₀ * B₀⁻¹ = 1 := Matrix.mul_nonsing_inv B₀ hB₀_det
  have hev_exp_log := NormedSpace.eventually_exp_log (Matrix (Fin r) (Fin r) ℝ)
  have hev_log_exp := NormedSpace.eventually_log_exp (Matrix (Fin r) (Fin r) ℝ)
  have hcontAt_log : ContinuousAt (NormedSpace.log : Matrix (Fin r) (Fin r) ℝ → _) 1 :=
    (NormedSpace.log_hasFPowerSeriesOnBall ℚ
      (Matrix (Fin r) (Fin r) ℝ)).hasFPowerSeriesAt.continuousAt
  have hcontAt_sum : ContinuousAt
      (fun Q : Matrix (Fin r) (Fin r) ℝ ↦ NormedSpace.log Q + (NormedSpace.log Q)ᵀ) 1 :=
    hcontAt_log.add ((continuous_id.matrix_transpose.continuousAt).comp hcontAt_log)
  have hsum_zero : NormedSpace.log (1 : Matrix (Fin r) (Fin r) ℝ) +
      (NormedSpace.log (1 : Matrix (Fin r) (Fin r) ℝ))ᵀ = 0 := by simp [NormedSpace.log_one]
  have hev_Q : ∀ᶠ Q : Matrix (Fin r) (Fin r) ℝ in 𝓝 1,
      Q ∈ Matrix.orthogonalGroup (Fin r) ℝ → (NormedSpace.log Q)ᵀ = -NormedSpace.log Q := by
    filter_upwards [hev_exp_log, hcontAt_sum.eventually (hsum_zero ▸ hev_log_exp)]
      with Q hQ_exp hQ_sum hQ_orth
    have hcomm : Commute (NormedSpace.log Q) (NormedSpace.log Q)ᵀ := by
      have hlog_tr : (NormedSpace.log Q)ᵀ = NormedSpace.log Qᵀ := by
        simp_rw [NormedSpace.log_eq_tsum ℚ, Matrix.transpose_tsum, Matrix.transpose_smul,
          Matrix.transpose_pow, Matrix.transpose_sub, Matrix.transpose_one]
      rw [hlog_tr]
      have hQQ : Commute Q Qᵀ := by
        change Q * Qᵀ = Qᵀ * Q
        rw [(Matrix.mem_orthogonalGroup_iff (A := Q)).mp hQ_orth,
          (Matrix.mem_orthogonalGroup_iff' (A := Q)).mp hQ_orth]
      exact hQQ.log
    have hexp_sum : NormedSpace.exp (NormedSpace.log Q + (NormedSpace.log Q)ᵀ) = 1 := by
      change NormedSpace.exp (NormedSpace.log Q) = Q at hQ_exp
      rw [Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_transpose, hQ_exp]
      exact (Matrix.mem_orthogonalGroup_iff (A := Q)).mp hQ_orth
    have hzero : NormedSpace.log Q + (NormedSpace.log Q)ᵀ = 0 := by
      change NormedSpace.log (NormedSpace.exp (NormedSpace.log Q + (NormedSpace.log Q)ᵀ)) = _
        at hQ_sum
      rw [hexp_sum, NormedSpace.log_one] at hQ_sum
      exact hQ_sum.symm
    exact eq_neg_of_add_eq_zero_right hzero
  filter_upwards [hcont_mul.continuousAt (x := B₀) |>.eventually (h_at_B₀ ▸ hev_Q)]
    with B_m hBm hBm_orth
  have hB0_inv : B₀⁻¹ = B₀ᵀ :=
    Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff (A := B₀)).mp hB₀)
  have hprod_orth : B_m * B₀⁻¹ ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    rw [hB0_inv, Matrix.mem_orthogonalGroup_iff]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B₀ᵀ B₀, (Matrix.mem_orthogonalGroup_iff' (A := B₀)).mp hB₀,
      Matrix.one_mul]
    exact (Matrix.mem_orthogonalGroup_iff (A := B_m)).mp hBm_orth
  exact hBm hprod_orth

/-- Local exact inverse property of Step B (`promExp` $\circ$ `promLog`): for any nonsingular
reference operator $\tilde{\mathbf{B}}_0$, for all $\tilde{\mathbf{B}}_m$ in a neighborhood of
$\tilde{\mathbf{B}}_0$, $\exp(\log(\tilde{\mathbf{B}}_m \tilde{\mathbf{B}}_0^{-1}))
\tilde{\mathbf{B}}_0 = \tilde{\mathbf{B}}_m$. -/
theorem eventually_promExp_promLog {r : ℕ} {B₀ : Matrix (Fin r) (Fin r) ℝ} (hB₀ : IsUnit B₀) :
    ∀ᶠ B_m in 𝓝 B₀, promExp B₀ (promLog B₀ B_m) = B_m := by
  open scoped Matrix.Norms.Operator in
  have hB₀_det : IsUnit B₀.det := (Matrix.isUnit_iff_isUnit_det _).mp hB₀
  have hcont_mul : Continuous (fun B_m : Matrix (Fin r) (Fin r) ℝ ↦ B_m * B₀⁻¹) :=
    continuous_id.mul continuous_const
  have h_at_B₀ : B₀ * B₀⁻¹ = 1 := Matrix.mul_nonsing_inv B₀ hB₀_det
  have hev := hcont_mul.continuousAt (x := B₀) |>.eventually
    (h_at_B₀ ▸ NormedSpace.eventually_exp_log (Matrix (Fin r) (Fin r) ℝ))
  filter_upwards [hev] with B_m hBm
  change NormedSpace.exp (NormedSpace.log (B_m * B₀⁻¹)) = B_m * B₀⁻¹ at hBm
  rw [promExp_def, promLog_def, hBm, Matrix.mul_assoc, Matrix.nonsing_inv_mul B₀ hB₀_det,
    Matrix.mul_one]

/-- Nodal exactness of Step B PROM interpolation: at any training parameter node $m_* \in \iota$
where the interpolation weights satisfy the Kronecker-delta condition ($w(m_*) = 1$, $w(m) = 0$ for
$m \ne m_*$) and $\exp(\log(\tilde{\mathbf{B}}_{m_*} \tilde{\mathbf{B}}_0^{-1})) =
\tilde{\mathbf{B}}_{m_*} \tilde{\mathbf{B}}_0^{-1}$ (automatic in a neighborhood of
$\tilde{\mathbf{B}}_0$ by `eventually_promExp_promLog`), the interpolated operator
`promExp B₀ (entrywiseMatrixInterp w (fun m ↦ promLog B₀ (B m)))` equals `B m_*` exactly. -/
theorem promInterp_nodal_exact {ι : Type*} [Fintype ι] {r : ℕ}
    {B₀ : Matrix (Fin r) (Fin r) ℝ} (hB₀ : IsUnit B₀)
    (B : ι → Matrix (Fin r) (Fin r) ℝ) {w : ι → ℝ} {m_star : ι}
    (hw_self : w m_star = 1) (hw_ne : ∀ m, m ≠ m_star → w m = 0)
    (hexp_log : NormedSpace.exp (NormedSpace.log (B m_star * B₀⁻¹)) = B m_star * B₀⁻¹) :
    promExp B₀ (entrywiseMatrixInterp w (fun m ↦ promLog B₀ (B m))) = B m_star := by
  have hB₀_det : IsUnit B₀.det := (Matrix.isUnit_iff_isUnit_det _).mp hB₀
  rw [entrywiseMatrixInterp_nodal hw_self hw_ne, promExp_def, promLog_def, hexp_log,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul B₀ hB₀_det, Matrix.mul_one]

end Papers.arxiv_2306_15618
