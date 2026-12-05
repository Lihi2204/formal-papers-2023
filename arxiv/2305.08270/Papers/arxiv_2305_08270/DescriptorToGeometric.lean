module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hannes Gernandt, Friedrich Philipp, Till Preuster, Manuel Schaller, "On the equivalence of
geometric and descriptor representations of linear port-Hamiltonian systems", arXiv:2305.08270
(v1), https://arxiv.org/abs/2305.08270. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_08270.Preliminaries
public import Papers.arxiv_2305_08270.Systems

import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# From Descriptor Port-Hamiltonian Systems to Geometric Port-Hamiltonian Systems

This module formalizes Subsection 4.2 (`\label{sec:equivalence}`, lines 644–693) of Gernandt,
Philipp, Preuster, and Schaller, *On the equivalence of geometric and descriptor representations
of linear port-Hamiltonian systems* (`arXiv:2305.08270v1`), associating a geometric
port-Hamiltonian system $(\mathcal{D}, \mathcal{L}, \mathcal{R})$ with a port-Hamiltonian
descriptor system satisfying $\ker E \cap \ker Q = \{0\}$ and proving the behavioral trajectory
correspondence on $[0, \infty)$. All declarations live in `Papers.arxiv_2305_08270`.

## Main declarations

* `Papers.arxiv_2305_08270.permMatrixU`,
  `Papers.arxiv_2305_08270.conjTranspose_permMatrixU_mul_self`,
  `Papers.arxiv_2305_08270.permMatrixU_mul_conjTranspose_self`,
  `Papers.arxiv_2305_08270.toEuclideanLin_permMatrixU`,
  `Papers.arxiv_2305_08270.toEuclideanLin_conjTranspose_permMatrixU`: unitary block-permutation
  matrix $U = \begin{bmatrix} I_n & 0 & 0 \\ 0 & 0 & I_r \\ 0 & I_m & 0 \end{bmatrix}$.
* `Papers.arxiv_2305_08270.PHDescriptorSystem.skewGamma`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.tildeD`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.diracSubspace`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.lagrangeSubspace`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.resistiveSubspace`: explicit matrices $\Gamma$ and
  $\widetilde{D}$ and subspaces $\mathcal{D} = \mathrm{gr}^{-1}(U \widetilde{D} U^*)$,
  $\mathcal{L} = \mathrm{ran}\begin{bmatrix} E \\ Q \end{bmatrix}$, and
  $\mathcal{R} = \mathrm{gr}(-W) = \mathrm{ran}\begin{bmatrix} I_r \\ -W \end{bmatrix}$ for
  $W = \begin{bmatrix} R & P \\ P^* & S \end{bmatrix}$ (`sys.rawW`, $r = n + m$).
* `Papers.arxiv_2305_08270.PHDescriptorSystem.isDiracRelation_diracSubspace`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.isLagrangeRelation_lagrangeSubspace_iff`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.isResistiveRelation_resistiveSubspace_iff`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.isMaximalResistiveRelation_resistiveSubspace_iff`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.posSemidef_rawW_of_isUnit_Q`: structural
  characterizations.
* `Papers.arxiv_2305_08270.exists_singular_Q_resistiveSubspace_not_resistive`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.toGeometricSystem`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.toGeometricSystemOfIsUnitQ`: singular-$Q$
  counterexample on $\mathcal{R}$ and associated geometric port-Hamiltonian system.
* `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution.toGeometricSystem_isSolutionWith`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution.toGeometricSystem_isSolution`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.reconstructState`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.isSolution_of_toGeometricSystem_isSolutionWith`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.exists_z_of_toGeometricSystem_isSolution`,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.toGeometricSystem_isSolution_iff`,
  `Papers.arxiv_2305_08270.constrainedDescriptorSystem`,
  `Papers.arxiv_2305_08270.isUnit_Q_constrainedDescriptorSystem`,
  `Papers.arxiv_2305_08270.exists_isSolution_constrainedDescriptorSystem`, and
`Papers.arxiv_2305_08270.PHDescriptorSystem.exists_unique_z_of_toGeometricSystem_isSolutionWith`:
  trajectory equivalence, state reconstruction via $(E; Q)^\dagger$, and non-degenerate
  constrained $2 \times 1$ instantiation.

## Source correspondence

* `GPPS23_arxiv.tex`, Subsection 4.2 (`\label{sec:equivalence}`,
  Theorem 18 `\label{thm:desc_to_imp}`, lines 644–693):
  - Structural matrices and subspaces (lines 647–665):
    `Papers.arxiv_2305_08270.permMatrixU`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.skewGamma`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.tildeD`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.diracSubspace`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.lagrangeSubspace`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.resistiveSubspace`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.isDiracRelation_diracSubspace`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.isLagrangeRelation_lagrangeSubspace_iff`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.isMaximalResistiveRelation_resistiveSubspace_iff`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.posSemidef_rawW_of_isUnit_Q`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.toGeometricSystem`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.toGeometricSystemOfIsUnitQ`.
  - Part (i) (lines 667, 672–681):
    `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution.subspace_trajectory`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution.toGeometricSystem_isSolutionWith`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.IsSolution.toGeometricSystem_isSolution`.
  - Part (ii) (lines 668, 683–692):
    `Papers.arxiv_2305_08270.PHDescriptorSystem.reconstructState`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.isSolution_of_subspace_trajectory`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.exists_unique_z_of_subspace_trajectory`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.isSolution_of_toGeometricSystem_isSolutionWith`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.exists_z_of_toGeometricSystem_isSolution`,
    `Papers.arxiv_2305_08270.PHDescriptorSystem.toGeometricSystem_isSolution_iff`, and
`Papers.arxiv_2305_08270.PHDescriptorSystem.exists_unique_z_of_toGeometricSystem_isSolutionWith`.

## Formalization notes

* Unscaled vs. $Q$-congruent dissipation matrix $W$ in Theorem 18 (`\label{thm:desc_to_imp}`,
  `arXiv:2305.08270v1`, line 652 vs. Definition 13 `\eqref{e:Wpositive}`, lines 447–452):
  Definition 13 only assumes $W_{\mathrm{diss}} := \mathrm{diag}(Q^*, I)\, \mathrm{rawW}\,
  \mathrm{diag}(Q, I) \ge 0$ (`sys.posSemidef_W`), whereas Theorem 18 denotes `sys.rawW` by $W$
  and sets $\mathcal{R} := \mathrm{gr}(-W)$. By
  `Papers.arxiv_2305_08270.PHDescriptorSystem.isMaximalResistiveRelation_resistiveSubspace_iff`,
  $\mathcal{R}$ is maximal resistive (and resistive) iff `sys.rawW.PosSemidef`. This holds
  automatically when $Q$ is invertible
  (`Papers.arxiv_2305_08270.PHDescriptorSystem.posSemidef_rawW_of_isUnit_Q`), but can fail for
  singular $Q$ even under $\ker E \cap \ker Q = \{0\}$
  (`Papers.arxiv_2305_08270.exists_singular_Q_resistiveSubspace_not_resistive`). Accordingly,
  `Papers.arxiv_2305_08270.PHDescriptorSystem.toGeometricSystem` assumes `sys.rawW.PosSemidef`
  explicitly while the underlying trajectory equivalence requires only $\ker E \cap \ker Q = \{0\}$.
-/

public section

namespace Papers.arxiv_2305_08270

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

/-! ### Block-matrix and Euclidean-action helpers -/

section MatrixHelpers

private lemma fromBlocksFin_add {n₁ m₁ n₂ m₂ : ℕ} {R : Type*} [Add R]
    (A₁ A₂ : Matrix (Fin n₁) (Fin n₂) R) (B₁ B₂ : Matrix (Fin n₁) (Fin m₂) R)
    (C₁ C₂ : Matrix (Fin m₁) (Fin n₂) R) (D₁ D₂ : Matrix (Fin m₁) (Fin m₂) R) :
    fromBlocksFin A₁ B₁ C₁ D₁ + fromBlocksFin A₂ B₂ C₂ D₂ =
      fromBlocksFin (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;> simp

private lemma stackRows_mul_stackCols {n₁ m₁ d n₂ m₂ : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (A : Matrix (Fin n₁) (Fin d) R) (B : Matrix (Fin m₁) (Fin d) R)
    (C : Matrix (Fin d) (Fin n₂) R) (D : Matrix (Fin d) (Fin m₂) R) :
    stackRows A B * stackCols C D =
      fromBlocksFin (A * C) (A * D) (B * C) (B * D) := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;> simp [Matrix.mul_apply]

private lemma fromBlocksFin_mul_stackRows {n₁ m₁ n₂ m₂ d : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (A : Matrix (Fin n₁) (Fin n₂) R) (B : Matrix (Fin n₁) (Fin m₂) R)
    (C : Matrix (Fin m₁) (Fin n₂) R) (D : Matrix (Fin m₁) (Fin m₂) R)
    (P : Matrix (Fin n₂) (Fin d) R) (Q : Matrix (Fin m₂) (Fin d) R) :
    fromBlocksFin A B C D * stackRows P Q =
      stackRows (A * P + B * Q) (C * P + D * Q) := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp [Matrix.mul_apply, Fin.sum_univ_add]

private lemma stackCols_mul_fromBlocksFin {d n₁ m₁ n₂ m₂ : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (P : Matrix (Fin d) (Fin n₁) R) (Q : Matrix (Fin d) (Fin m₁) R)
    (A : Matrix (Fin n₁) (Fin n₂) R) (B : Matrix (Fin n₁) (Fin m₂) R)
    (C : Matrix (Fin m₁) (Fin n₂) R) (D : Matrix (Fin m₁) (Fin m₂) R) :
    stackCols P Q * fromBlocksFin A B C D =
      stackCols (P * A + Q * C) (P * B + Q * D) := by
  ext i j
  refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j <;> simp [Matrix.mul_apply, Fin.sum_univ_add]

private lemma toEuclideanLin_mul {𝕜 : Type*} [RCLike 𝕜] {k₁ k₂ k₃ : ℕ}
    (A : Matrix (Fin k₁) (Fin k₂) 𝕜) (B : Matrix (Fin k₂) (Fin k₃) 𝕜)
    (v : EuclideanSpace 𝕜 (Fin k₃)) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_stackRows {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ d : ℕ}
    (P : Matrix (Fin n₁) (Fin d) 𝕜) (S : Matrix (Fin n₂) (Fin d) 𝕜)
    (v : EuclideanSpace 𝕜 (Fin d)) :
    Matrix.toEuclideanLin (stackRows P S) v =
      euclidAppend₂ (Matrix.toEuclideanLin P v) (Matrix.toEuclideanLin S v) := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;>
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_stackCols_euclidAppend₂ {𝕜 : Type*} [RCLike 𝕜] {p n₁ n₂ : ℕ}
    (K : Matrix (Fin p) (Fin n₁) 𝕜) (L : Matrix (Fin p) (Fin n₂) 𝕜)
    (u : EuclideanSpace 𝕜 (Fin n₁)) (v : EuclideanSpace 𝕜 (Fin n₂)) :
    Matrix.toEuclideanLin (stackCols K L) (euclidAppend₂ u v) =
      Matrix.toEuclideanLin K u + Matrix.toEuclideanLin L v := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

private lemma ker_stackRows_eq_bot_of_ker_inf_eq_bot {𝕜 : Type*} [RCLike 𝕜] {n₁ n₂ d : ℕ}
    {P : Matrix (Fin n₁) (Fin d) 𝕜} {S : Matrix (Fin n₂) (Fin d) 𝕜}
    (hker : LinearMap.ker (Matrix.toEuclideanLin P) ⊓
      LinearMap.ker (Matrix.toEuclideanLin S) = ⊥) :
    LinearMap.ker (Matrix.toEuclideanLin (stackRows P S)) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro v hv
  rw [LinearMap.mem_ker, toEuclideanLin_stackRows, ← euclidAppend₂_zero, euclidAppend₂_inj] at hv
  exact (Submodule.mem_bot 𝕜).mp (hker ▸ ⟨LinearMap.mem_ker.mpr hv.1, LinearMap.mem_ker.mpr hv.2⟩)

private lemma isDiracRelation_euclidInvGraph_of_skew {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) 𝕜} (hA : A = -Aᴴ) :
    (euclidInvGraph A).IsDiracRelation := by
  rw [euclidInvGraph_def, Submodule.isDiracRelation_relInv_iff,
    Submodule.isDiracRelation_iff, relAdj_euclidGraph, euclidGraph_def,
    euclidGraph_def, Submodule.relNeg_graph, ← map_neg]
  exact congrArg LinearMap.graph (congrArg Matrix.toEuclideanLin hA)

end MatrixHelpers

/-! ### Unitary block-permutation matrix `permMatrixU` -/

section PermMatrixU

/-- Block-permutation matrix
$U = \begin{bmatrix} I_n & 0 & 0 \\ 0 & 0 & I_r \\ 0 & I_m & 0 \end{bmatrix}$ of size
$(n + r + m) \times ((n + m) + r)$, sending $((a, b), c) \in \mathbb{K}^{(n + m) + r}$ to
$(a, c, b) \in \mathbb{K}^{n + r + m}$. -/
def permMatrixU (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (n r m : ℕ) :
    Matrix (Fin (n + r + m)) (Fin ((n + m) + r)) 𝕜 :=
  fromBlocksFin
    (fromBlocksFin (1 : Matrix (Fin n) (Fin n) 𝕜) (0 : Matrix (Fin n) (Fin m) 𝕜)
      (0 : Matrix (Fin r) (Fin n) 𝕜) (0 : Matrix (Fin r) (Fin m) 𝕜))
    (stackRows (0 : Matrix (Fin n) (Fin r) 𝕜) (1 : Matrix (Fin r) (Fin r) 𝕜))
    (stackCols (0 : Matrix (Fin m) (Fin n) 𝕜) (1 : Matrix (Fin m) (Fin m) 𝕜))
    (0 : Matrix (Fin m) (Fin r) 𝕜)
/-- Definitional unfolding of `Papers.arxiv_2305_08270.permMatrixU`. -/
theorem permMatrixU_def (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (n r m : ℕ) :
    permMatrixU 𝕜 n r m =
      fromBlocksFin
        (fromBlocksFin (1 : Matrix (Fin n) (Fin n) 𝕜) (0 : Matrix (Fin n) (Fin m) 𝕜)
          (0 : Matrix (Fin r) (Fin n) 𝕜) (0 : Matrix (Fin r) (Fin m) 𝕜))
        (stackRows (0 : Matrix (Fin n) (Fin r) 𝕜) (1 : Matrix (Fin r) (Fin r) 𝕜))
        (stackCols (0 : Matrix (Fin m) (Fin n) 𝕜) (1 : Matrix (Fin m) (Fin m) 𝕜))
        (0 : Matrix (Fin m) (Fin r) 𝕜) := by rfl

private lemma permMatrixU_mul_permMatrixU_swap {𝕜 : Type*} [Semiring 𝕜] (n r m : ℕ) :
    permMatrixU 𝕜 n m r * permMatrixU 𝕜 n r m = 1 := by
  rw [permMatrixU_def, permMatrixU_def, fromBlocksFin_mul_fromBlocksFin,
    fromBlocksFin_mul_fromBlocksFin, stackRows_mul_stackCols,
    fromBlocksFin_mul_stackRows, stackCols_mul_fromBlocksFin, stackCols_mul_stackRows]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
  have htop :
      fromBlocksFin (1 : Matrix (Fin n) (Fin n) 𝕜) (0 : Matrix (Fin n) (Fin m) 𝕜)
          (0 : Matrix (Fin m) (Fin n) 𝕜) (0 : Matrix (Fin m) (Fin m) 𝕜) +
        fromBlocksFin (0 : Matrix (Fin n) (Fin n) 𝕜) (0 : Matrix (Fin n) (Fin m) 𝕜)
          (0 : Matrix (Fin m) (Fin n) 𝕜) (1 : Matrix (Fin m) (Fin m) 𝕜) = 1 := by
    simp [fromBlocksFin_add]
  have htr :
      stackRows (0 : Matrix (Fin n) (Fin r) 𝕜) (0 : Matrix (Fin m) (Fin r) 𝕜) = 0 := by
    ext i j; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i
  have hbl :
      stackCols (0 : Matrix (Fin r) (Fin n) 𝕜) (0 : Matrix (Fin r) (Fin m) 𝕜) = 0 := by
    ext i j; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) j
  simp [htop, htr, hbl]

/-- Conjugate transpose of `Papers.arxiv_2305_08270.permMatrixU` exchanges the middle and final
block sizes. -/
theorem conjTranspose_permMatrixU {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜] (n r m : ℕ) :
    (permMatrixU 𝕜 n r m)ᴴ = permMatrixU 𝕜 n m r := by
  rw [permMatrixU_def, permMatrixU_def, conjTranspose_fromBlocksFin,
    conjTranspose_fromBlocksFin, conjTranspose_stackRows,
    conjTranspose_stackCols]
  simp

/-- Left unitarity identity $U^* U = I$ for `Papers.arxiv_2305_08270.permMatrixU`. -/
@[simp] theorem conjTranspose_permMatrixU_mul_self {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (n r m : ℕ) : (permMatrixU 𝕜 n r m)ᴴ * permMatrixU 𝕜 n r m = 1 := by
  rw [conjTranspose_permMatrixU, permMatrixU_mul_permMatrixU_swap]

/-- Right unitarity identity $U U^* = I$ for `Papers.arxiv_2305_08270.permMatrixU`. -/
@[simp] theorem permMatrixU_mul_conjTranspose_self {𝕜 : Type*} [Semiring 𝕜] [StarRing 𝕜]
    (n r m : ℕ) : permMatrixU 𝕜 n r m * (permMatrixU 𝕜 n r m)ᴴ = 1 := by
  rw [conjTranspose_permMatrixU, permMatrixU_mul_permMatrixU_swap]

/-- Euclidean action of `Papers.arxiv_2305_08270.permMatrixU` on a three-block vector
`((a, b), c)`. -/
@[simp] theorem toEuclideanLin_permMatrixU {𝕜 : Type*} [RCLike 𝕜] {n r m : ℕ}
    (a : EuclideanSpace 𝕜 (Fin n)) (b : EuclideanSpace 𝕜 (Fin m))
    (c : EuclideanSpace 𝕜 (Fin r)) :
    Matrix.toEuclideanLin (permMatrixU 𝕜 n r m) (euclidAppend₂ (euclidAppend₂ a b) c) =
      euclidAppend₃ a c b := by
  rw [permMatrixU_def, toEuclideanLin_fromBlocksFin_euclidAppend₂,
    toEuclideanLin_fromBlocksFin_euclidAppend₂, toEuclideanLin_stackRows,
    toEuclideanLin_stackCols_euclidAppend₂]
  simp [euclidAppend₃_def, ← euclidAppend₂_add]

/-- Euclidean action of `(Papers.arxiv_2305_08270.permMatrixU 𝕜 n r m)ᴴ` on a three-block
vector `(a, c, b)`. -/
@[simp] theorem toEuclideanLin_conjTranspose_permMatrixU {𝕜 : Type*} [RCLike 𝕜] {n r m : ℕ}
    (a : EuclideanSpace 𝕜 (Fin n)) (b : EuclideanSpace 𝕜 (Fin m))
    (c : EuclideanSpace 𝕜 (Fin r)) :
    Matrix.toEuclideanLin (permMatrixU 𝕜 n r m)ᴴ (euclidAppend₃ a c b) =
      euclidAppend₂ (euclidAppend₂ a b) c := by
  rw [conjTranspose_permMatrixU, euclidAppend₃_def, toEuclideanLin_permMatrixU, euclidAppend₃_def]

end PermMatrixU

/-! ### Explicit structural matrices and subspaces of a port-Hamiltonian descriptor system -/

namespace PHDescriptorSystem

section Subspaces

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

/-- The skew-Hermitian $(n + m) \times (n + m)$ interconnection matrix
$\Gamma = \begin{bmatrix} J & B \\ -B^* & -N \end{bmatrix}$ of a descriptor system `sys`. -/
def skewGamma (sys : PHDescriptorSystem 𝕜 n m) : Matrix (Fin (n + m)) (Fin (n + m)) 𝕜 :=
  fromBlocksFin sys.J sys.B (-sys.Bᴴ) (-sys.N)
/-- Definitional unfolding of `Papers.arxiv_2305_08270.PHDescriptorSystem.skewGamma`. -/
theorem skewGamma_def (sys : PHDescriptorSystem 𝕜 n m) :
    sys.skewGamma = fromBlocksFin sys.J sys.B (-sys.Bᴴ) (-sys.N) := by rfl

/-- Skew-Hermitian symmetry $\Gamma = -\Gamma^*$ of `sys.skewGamma`. -/
theorem skew_skewGamma (sys : PHDescriptorSystem 𝕜 n m) : sys.skewGamma = -sys.skewGammaᴴ := by
  rw [skewGamma_def, conjTranspose_fromBlocksFin, fromBlocksFin_neg]; simp [sys.skew_J, sys.skew_N]

/-- Block decomposition of $-\Gamma + W$ matching the negated-state and output DAE operator
$\begin{bmatrix} -(J - R) & -(B - P) \\ (B + P)^* & S + N \end{bmatrix}$. -/
theorem neg_skewGamma_add_rawW (sys : PHDescriptorSystem 𝕜 n m) :
    -sys.skewGamma + sys.rawW =
      fromBlocksFin (-(sys.J - sys.R)) (-(sys.B - sys.P))
        (sys.B + sys.P)ᴴ (sys.S + sys.N) := by
  rw [skewGamma_def, sys.rawW_def, fromBlocksFin_neg, fromBlocksFin_add,
    Matrix.conjTranspose_add]
  congr 1 <;> [abel; abel; simp; simp [add_comm]]

/-- The Lagrange range relation $\mathcal{L} := \mathrm{ran}\begin{bmatrix} E \\ Q \end{bmatrix}
\subseteq \mathbb{K}^n \times \mathbb{K}^n$ associated with `sys`. -/
noncomputable def lagrangeSubspace (sys : PHDescriptorSystem 𝕜 n m) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n)) :=
  rangeRelation sys.E sys.Q
/-- Definitional unfolding of `Papers.arxiv_2305_08270.PHDescriptorSystem.lagrangeSubspace`. -/
theorem lagrangeSubspace_def (sys : PHDescriptorSystem 𝕜 n m) :
    sys.lagrangeSubspace = rangeRelation sys.E sys.Q := by rfl
@[simp, grind =] theorem mem_lagrangeSubspace {sys : PHDescriptorSystem 𝕜 n m}
    {p : EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n)} :
    p ∈ sys.lagrangeSubspace ↔ ∃ z : EuclideanSpace 𝕜 (Fin n),
      Matrix.toEuclideanLin sys.E z = p.1 ∧ Matrix.toEuclideanLin sys.Q z = p.2 := by
  rw [lagrangeSubspace_def, mem_rangeRelation]

/-- Because $E^* Q = Q^* E$ holds in `sys`, `sys.lagrangeSubspace` is a Lagrange relation if and
only if $\ker E \cap \ker Q = \{0\}$. -/
theorem isLagrangeRelation_lagrangeSubspace_iff (sys : PHDescriptorSystem 𝕜 n m) :
    sys.lagrangeSubspace.IsLagrangeRelation ↔
      LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
        LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥ := by
  rw [lagrangeSubspace_def, isLagrangeRelation_rangeRelation_iff,
    rank_stackRows_eq_iff_ker_inf_eq_bot]
  exact and_iff_right sys.conjTranspose_E_mul_Q.symm

/-- When `sys.Q` is invertible, $\ker E \cap \ker Q = \{0\}$ holds automatically. -/
theorem ker_E_inf_ker_Q_eq_bot_of_isUnit_Q (sys : PHDescriptorSystem 𝕜 n m) (hQ : IsUnit sys.Q) :
    LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥ := by
  have hdet : IsUnit sys.Q.det := (Matrix.isUnit_iff_isUnit_det sys.Q).mp hQ
  rw [Submodule.eq_bot_iff]; intro z hz
  have hzQ : Matrix.toEuclideanLin sys.Q z = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hz).2
  have hinv := congrArg (Matrix.toEuclideanLin sys.Q⁻¹) hzQ
  rwa [← toEuclideanLin_mul, sys.Q.nonsing_inv_mul hdet, map_zero,
    Matrix.toLpLin_one, LinearMap.id_apply] at hinv

/-- The resistive graph subspace $\mathcal{R} := \mathrm{gr}(-W) \subseteq
\mathbb{K}^{n + m} \times \mathbb{K}^{n + m}$ associated with `sys`, where $W = \mathrm{rawW}$. -/
noncomputable def resistiveSubspace (sys : PHDescriptorSystem 𝕜 n m) :
    Submodule 𝕜 (EuclideanSpace 𝕜 (Fin (n + m)) × EuclideanSpace 𝕜 (Fin (n + m))) :=
  euclidGraph (-sys.rawW)
/-- Definitional unfolding of `Papers.arxiv_2305_08270.PHDescriptorSystem.resistiveSubspace`. -/
theorem resistiveSubspace_def (sys : PHDescriptorSystem 𝕜 n m) :
    sys.resistiveSubspace = euclidGraph (-sys.rawW) := by rfl
@[simp, grind =] theorem mem_resistiveSubspace {sys : PHDescriptorSystem 𝕜 n m}
    {p : EuclideanSpace 𝕜 (Fin (n + m)) × EuclideanSpace 𝕜 (Fin (n + m))} :
    p ∈ sys.resistiveSubspace ↔ Matrix.toEuclideanLin (-sys.rawW) p.1 = p.2 := by
  rw [resistiveSubspace_def, mem_euclidGraph]

/-- Range-relation form $\mathcal{R} = \mathrm{ran}\begin{bmatrix} I_{n + m} \\ -W \end{bmatrix}$
of `sys.resistiveSubspace`. -/
theorem resistiveSubspace_eq_rangeRelation (sys : PHDescriptorSystem 𝕜 n m) :
    sys.resistiveSubspace = rangeRelation 1 (-sys.rawW) := by
  rw [resistiveSubspace_def, ← rangeRelation_one_left]

/-- Because `sys.rawW` is Hermitian, `sys.resistiveSubspace` is unconditionally a Lagrange
relation. -/
theorem isLagrangeRelation_resistiveSubspace (sys : PHDescriptorSystem 𝕜 n m) :
    sys.resistiveSubspace.IsLagrangeRelation := by
  rw [resistiveSubspace_def, Submodule.isLagrangeRelation_iff, relAdj_euclidGraph,
    Matrix.conjTranspose_neg, sys.isHermitian_rawW.eq]

/-- `sys.resistiveSubspace` is resistive if and only if `sys.rawW` is positive semi-definite. -/
theorem isResistiveRelation_resistiveSubspace_iff (sys : PHDescriptorSystem 𝕜 n m) :
    sys.resistiveSubspace.IsResistiveRelation ↔ sys.rawW.PosSemidef := by
  rw [sys.resistiveSubspace_eq_rangeRelation, isResistiveRelation_rangeRelation_iff,
    Matrix.conjTranspose_neg, sys.isHermitian_rawW.eq, Matrix.conjTranspose_one,
    Matrix.mul_one, Matrix.one_mul, neg_neg, and_iff_right rfl]

/-- `sys.resistiveSubspace` is maximal resistive if and only if `sys.rawW` is positive
semi-definite. -/
theorem isMaximalResistiveRelation_resistiveSubspace_iff (sys : PHDescriptorSystem 𝕜 n m) :
    sys.resistiveSubspace.IsMaximalResistiveRelation ↔ sys.rawW.PosSemidef := by
  rw [isMaximalResistiveRelation_euclidean_iff,
    sys.isResistiveRelation_resistiveSubspace_iff,
    and_iff_left (isLagrangeRelation_euclidean_iff.mp
      sys.isLagrangeRelation_resistiveSubspace).2]

/-- When `sys.Q` is invertible, congruence via $\mathrm{diag}(Q^{-1}, I)$ transfers positive
semi-definiteness from `sys.dissipationW` to `sys.rawW`. -/
theorem posSemidef_rawW_of_isUnit_Q (sys : PHDescriptorSystem 𝕜 n m) (hQ : IsUnit sys.Q) :
    sys.rawW.PosSemidef := by
  have hdet : IsUnit sys.Q.det := (Matrix.isUnit_iff_isUnit_det sys.Q).mp hQ
  let C : Matrix (Fin (n + m)) (Fin (n + m)) 𝕜 :=
    fromBlocksFin sys.Q⁻¹ 0 0 (1 : Matrix (Fin m) (Fin m) 𝕜)
  have hQC : fromBlocksFin sys.Q 0 0 (1 : Matrix (Fin m) (Fin m) 𝕜) * C = 1 := by
    dsimp only [C]; rw [fromBlocksFin_mul_fromBlocksFin]; simp [sys.Q.mul_nonsing_inv hdet]
  have hCTh : Cᴴ * fromBlocksFin sys.Qᴴ 0 0 (1 : Matrix (Fin m) (Fin m) 𝕜) = 1 := by
    have h := congrArg Matrix.conjTranspose hQC
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at h
    have hQblk : (fromBlocksFin sys.Q 0 0 (1 : Matrix (Fin m) (Fin m) 𝕜))ᴴ =
        fromBlocksFin sys.Qᴴ 0 0 (1 : Matrix (Fin m) (Fin m) 𝕜) := by
      rw [conjTranspose_fromBlocksFin]; simp
    rwa [hQblk] at h
  have hcong : Cᴴ * sys.dissipationW * C = sys.rawW := by
    calc Cᴴ * sys.dissipationW * C
        = (Cᴴ * fromBlocksFin sys.Qᴴ 0 0 1) * sys.rawW *
            (fromBlocksFin sys.Q 0 0 1 * C) := by
          rw [sys.dissipationW_def]; simp only [Matrix.mul_assoc]
      _ = sys.rawW := by rw [hCTh, hQC, Matrix.one_mul, Matrix.mul_one]
  rw [← hcong]; exact sys.posSemidef_dissipationW.conjTranspose_mul_mul_same C

/-- Extended skew-Hermitian block matrix
$\widetilde{D} = \begin{bmatrix} -\Gamma & -I_{n + m} \\ I_{n + m} & 0 \end{bmatrix}$ of size
$((n + m) + (n + m)) \times ((n + m) + (n + m))$. -/
def tildeD (sys : PHDescriptorSystem 𝕜 n m) :
    Matrix (Fin ((n + m) + (n + m))) (Fin ((n + m) + (n + m))) 𝕜 :=
  fromBlocksFin (-sys.skewGamma) (-1) 1 0
/-- Definitional unfolding of `Papers.arxiv_2305_08270.PHDescriptorSystem.tildeD`. -/
theorem tildeD_def (sys : PHDescriptorSystem 𝕜 n m) :
    sys.tildeD = fromBlocksFin (-sys.skewGamma) (-1) 1 0 := by rfl

/-- Skew-Hermitian symmetry $\widetilde{D} = -\widetilde{D}^*$ of `sys.tildeD`. -/
theorem skew_tildeD (sys : PHDescriptorSystem 𝕜 n m) : sys.tildeD = -sys.tildeDᴴ := by
  have hG : sys.skewGammaᴴ = -sys.skewGamma := by
    simpa only [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose sys.skew_skewGamma
  rw [tildeD_def, conjTranspose_fromBlocksFin, fromBlocksFin_neg]; simp [hG]

/-- The Dirac interconnection subspace $\mathcal{D} := \mathrm{gr}^{-1}(U \widetilde{D} U^*)$ in
$\mathbb{K}^{n + (n + m) + m} \times \mathbb{K}^{n + (n + m) + m}$ associated with `sys`. -/
noncomputable def diracSubspace (sys : PHDescriptorSystem 𝕜 n m) :
    Submodule 𝕜
      (EuclideanSpace 𝕜 (Fin (n + (n + m) + m)) × EuclideanSpace 𝕜 (Fin (n + (n + m) + m))) :=
  euclidInvGraph (permMatrixU 𝕜 n (n + m) m * sys.tildeD * (permMatrixU 𝕜 n (n + m) m)ᴴ)
/-- Definitional unfolding of `Papers.arxiv_2305_08270.PHDescriptorSystem.diracSubspace`. -/
theorem diracSubspace_def (sys : PHDescriptorSystem 𝕜 n m) :
    sys.diracSubspace =
      euclidInvGraph (permMatrixU 𝕜 n (n + m) m * sys.tildeD * (permMatrixU 𝕜 n (n + m) m)ᴴ) := by
  rfl

/-- `sys.diracSubspace` is unconditionally a Dirac relation. -/
theorem isDiracRelation_diracSubspace (sys : PHDescriptorSystem 𝕜 n m) :
    sys.diracSubspace.IsDiracRelation := by
  let U := permMatrixU 𝕜 n (n + m) m
  have hD : sys.tildeDᴴ = -sys.tildeD := by
    simpa only [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose sys.skew_tildeD
  have hskew : U * sys.tildeD * Uᴴ = -(U * sys.tildeD * Uᴴ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD, ← Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  rw [diracSubspace_def]; exact isDiracRelation_euclidInvGraph_of_skew hskew

/-- Coordinate characterization of membership in `sys.diracSubspace` for three-block flow/effort
vectors `(v, fR, y)` and `(eL, eR, u)`. -/
theorem mem_diracSubspace_iff {sys : PHDescriptorSystem 𝕜 n m}
    {v eL : EuclideanSpace 𝕜 (Fin n)} {fR eR : EuclideanSpace 𝕜 (Fin (n + m))}
    {y u : EuclideanSpace 𝕜 (Fin m)} :
    (euclidAppend₃ v fR y, euclidAppend₃ eL eR u) ∈ sys.diracSubspace ↔
      Matrix.toEuclideanLin (-sys.skewGamma) (euclidAppend₂ eL u) - eR = euclidAppend₂ v y ∧
        euclidAppend₂ eL u = fR := by
  let U := permMatrixU 𝕜 n (n + m) m
  rw [diracSubspace_def, mem_euclidInvGraph]; dsimp only
  rw [toEuclideanLin_mul, toEuclideanLin_mul, toEuclideanLin_conjTranspose_permMatrixU]
  have hU_iff : ∀ w : EuclideanSpace 𝕜 (Fin ((n + m) + (n + m))),
      Matrix.toEuclideanLin U w = euclidAppend₃ v fR y ↔
        w = euclidAppend₂ (euclidAppend₂ v y) fR := fun w ↦ by
    refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw, toEuclideanLin_permMatrixU]⟩
    have h1 := congrArg (Matrix.toEuclideanLin Uᴴ) hw
    rwa [← toEuclideanLin_mul, conjTranspose_permMatrixU_mul_self, Matrix.toLpLin_one,
      LinearMap.id_apply, toEuclideanLin_conjTranspose_permMatrixU] at h1
  rw [hU_iff, tildeD_def, toEuclideanLin_fromBlocksFin_euclidAppend₂]
  simp [sub_eq_add_neg]

end Subspaces

end PHDescriptorSystem

/-! ### Standing-assumption-compliant singular-`Q` counterexample on `resistiveSubspace` -/

section SingularQCounterexample

/-- Concrete $1 \times 1$ descriptor system (`E = 1`, `Q = 0`, `R = -1`, `J = 0`, `B = 1`,
`P = 0`, `S = 1`, `N = 0`) satisfying all `PHDescriptorSystem` axioms and
$\ker E \cap \ker Q = \{0\}$ (with `dissipationW = diag(0, 1) ≥ 0`), yet whose unscaled graph
`sys.resistiveSubspace = gr(-rawW)` is neither resistive nor maximal resistive. -/
theorem exists_singular_Q_resistiveSubspace_not_resistive {𝕜 : Type*} [RCLike 𝕜] :
    ∃ sys : PHDescriptorSystem 𝕜 1 1,
      sys.E ≠ 0 ∧ sys.B ≠ 0 ∧ sys.S ≠ 0 ∧
      LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
        LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥ ∧
      ¬ sys.resistiveSubspace.IsResistiveRelation ∧
      ¬ sys.resistiveSubspace.IsMaximalResistiveRelation := by
  let M01 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) 𝕜 :=
    fromBlocksFin (0 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 (1 : Matrix (Fin 1) (Fin 1) 𝕜)
  have hpsd : (fromBlocksFin (0 : Matrix (Fin 1) (Fin 1) 𝕜)ᴴ 0 0
        (1 : Matrix (Fin 1) (Fin 1) 𝕜) *
      fromBlocksFin (-1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 (0 : Matrix (Fin 1) (Fin 1) 𝕜)ᴴ
        (1 : Matrix (Fin 1) (Fin 1) 𝕜) *
      fromBlocksFin (0 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0
        (1 : Matrix (Fin 1) (Fin 1) 𝕜)).PosSemidef := by
    have heq : fromBlocksFin (0 : Matrix (Fin 1) (Fin 1) 𝕜)ᴴ 0 0
          (1 : Matrix (Fin 1) (Fin 1) 𝕜) *
        fromBlocksFin (-1 : Matrix (Fin 1) (Fin 1) 𝕜) 0 (0 : Matrix (Fin 1) (Fin 1) 𝕜)ᴴ
          (1 : Matrix (Fin 1) (Fin 1) 𝕜) *
        fromBlocksFin (0 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0
          (1 : Matrix (Fin 1) (Fin 1) 𝕜) = M01ᴴ * M01 := by
      dsimp only [M01]
      rw [conjTranspose_fromBlocksFin, fromBlocksFin_mul_fromBlocksFin,
        fromBlocksFin_mul_fromBlocksFin, fromBlocksFin_mul_fromBlocksFin]; simp
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self M01
  let sys : PHDescriptorSystem 𝕜 1 1 :=
    { E := 1, J := 0, R := -1, Q := 0, B := 1, P := 0, S := 1, N := 0
      conjTranspose_E_mul_Q := by simp
      skew_J := by simp, skew_N := by simp, herm_R := by simp, herm_S := by simp
      posSemidef_W := by rw [dissipationBlock_def]; exact hpsd }
  have h10 : (1 : Matrix (Fin 1) (Fin 1) 𝕜) ≠ 0 := fun h ↦ by
    simpa using congrArg (fun A : Matrix (Fin 1) (Fin 1) 𝕜 ↦ A 0 0) h
  have hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro z hz; simpa [sys] using (Submodule.mem_inf.mp hz).1
  have hnotRes : ¬ sys.resistiveSubspace.IsResistiveRelation := by
    intro hres
    let e₀ : EuclideanSpace 𝕜 (Fin 1) := EuclideanSpace.single 0 1
    let w : EuclideanSpace 𝕜 (Fin (1 + 1)) := euclidAppend₂ e₀ 0
    have hw_mem : (w, w) ∈ sys.resistiveSubspace := by
      rw [sys.mem_resistiveSubspace]; dsimp only [w]
      rw [sys.rawW_def, fromBlocksFin_neg, toEuclideanLin_fromBlocksFin_euclidAppend₂]
      simp [sys]
    have hle := (Submodule.isResistiveRelation_iff_re.mp hres).2 (w, w) hw_mem
    have hww : ⟪w, w⟫_𝕜 = 1 := by
      dsimp only [w]; rw [inner_euclidAppend₂, inner_zero_right, add_zero]; simp [e₀]
    dsimp only at hle; rw [hww, RCLike.one_re] at hle; linarith
  exact ⟨sys, h10, h10, h10, hker, hnotRes,
    fun hmax ↦ hnotRes (Submodule.isMaximalResistiveRelation_iff.mp hmax).1⟩

end SingularQCounterexample

/-! ### Associated geometric port-Hamiltonian system and trajectory equivalence -/

namespace PHDescriptorSystem

section Equivalence

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

/-- Geometric port-Hamiltonian system $(\mathcal{D}, \mathcal{L}, \mathcal{R})$ associated with a
descriptor system `sys` satisfying $\ker E \cap \ker Q = \{0\}$ and `sys.rawW.PosSemidef`. -/
noncomputable def toGeometricSystem (sys : PHDescriptorSystem 𝕜 n m)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥)
    (hW : sys.rawW.PosSemidef) : GeometricPHSystem 𝕜 n (n + m) m where
  dirac := sys.diracSubspace
  lagrange := sys.lagrangeSubspace
  resistive := sys.resistiveSubspace
  is_dirac := sys.isDiracRelation_diracSubspace
  is_lagrange := sys.isLagrangeRelation_lagrangeSubspace_iff.mpr hker
  is_maximal_resistive := sys.isMaximalResistiveRelation_resistiveSubspace_iff.mpr hW
/-- Definitional unfolding of `Papers.arxiv_2305_08270.PHDescriptorSystem.toGeometricSystem`. -/
theorem toGeometricSystem_def (sys : PHDescriptorSystem 𝕜 n m)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥) (hW : sys.rawW.PosSemidef) :
    sys.toGeometricSystem hker hW =
      { dirac := sys.diracSubspace
        lagrange := sys.lagrangeSubspace
        resistive := sys.resistiveSubspace
        is_dirac := sys.isDiracRelation_diracSubspace
        is_lagrange := sys.isLagrangeRelation_lagrangeSubspace_iff.mpr hker
        is_maximal_resistive := sys.isMaximalResistiveRelation_resistiveSubspace_iff.mpr hW } := by
  rfl
@[simp, grind =] theorem toGeometricSystem_dirac (sys : PHDescriptorSystem 𝕜 n m)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥) (hW : sys.rawW.PosSemidef) :
    (sys.toGeometricSystem hker hW).dirac = sys.diracSubspace := by rfl
@[simp, grind =] theorem toGeometricSystem_lagrange (sys : PHDescriptorSystem 𝕜 n m)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥) (hW : sys.rawW.PosSemidef) :
    (sys.toGeometricSystem hker hW).lagrange = sys.lagrangeSubspace := by rfl
@[simp, grind =] theorem toGeometricSystem_resistive (sys : PHDescriptorSystem 𝕜 n m)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥) (hW : sys.rawW.PosSemidef) :
    (sys.toGeometricSystem hker hW).resistive = sys.resistiveSubspace := by rfl

/-- Geometric port-Hamiltonian system associated with `sys` when `sys.Q` is invertible, deriving
both $\ker E \cap \ker Q = \{0\}$ and `sys.rawW.PosSemidef` automatically. -/
noncomputable def toGeometricSystemOfIsUnitQ (sys : PHDescriptorSystem 𝕜 n m)
    (hQ : IsUnit sys.Q) : GeometricPHSystem 𝕜 n (n + m) m :=
  sys.toGeometricSystem (sys.ker_E_inf_ker_Q_eq_bot_of_isUnit_Q hQ)
    (sys.posSemidef_rawW_of_isUnit_Q hQ)
/-- Definitional unfolding of
`Papers.arxiv_2305_08270.PHDescriptorSystem.toGeometricSystemOfIsUnitQ`. -/
theorem toGeometricSystemOfIsUnitQ_def (sys : PHDescriptorSystem 𝕜 n m) (hQ : IsUnit sys.Q) :
    sys.toGeometricSystemOfIsUnitQ hQ =
      sys.toGeometricSystem (sys.ker_E_inf_ker_Q_eq_bot_of_isUnit_Q hQ)
        (sys.posSemidef_rawW_of_isUnit_Q hQ) := by rfl
@[simp, grind =] theorem toGeometricSystemOfIsUnitQ_dirac (sys : PHDescriptorSystem 𝕜 n m)
    (hQ : IsUnit sys.Q) : (sys.toGeometricSystemOfIsUnitQ hQ).dirac = sys.diracSubspace := by rfl
@[simp, grind =] theorem toGeometricSystemOfIsUnitQ_lagrange (sys : PHDescriptorSystem 𝕜 n m)
    (hQ : IsUnit sys.Q) : (sys.toGeometricSystemOfIsUnitQ hQ).lagrange = sys.lagrangeSubspace := by
  rfl
@[simp, grind =] theorem toGeometricSystemOfIsUnitQ_resistive (sys : PHDescriptorSystem 𝕜 n m)
    (hQ : IsUnit sys.Q) :
    (sys.toGeometricSystemOfIsUnitQ hQ).resistive = sys.resistiveSubspace := by rfl

/-- Underlying forward trajectory theorem (requiring neither $\ker E \cap \ker Q = \{0\}$ nor
`sys.rawW.PosSemidef`): every solution `(u, z, y)` of `sys` induces curves `x = E z`, `eL = Q z`,
`fR = (Q z, u)`, and `eR = -rawW fR` satisfying `(diracSubspace, lagrangeSubspace,
resistiveSubspace)` on `[0, ∞)`. -/
theorem IsSolution.subspace_trajectory {sys : PHDescriptorSystem 𝕜 n m}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {z : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} (hsol : sys.IsSolution u z y) :
    let x : ℝ → EuclideanSpace 𝕜 (Fin n) := fun t ↦ Matrix.toEuclideanLin sys.E (z t)
    let eL : ℝ → EuclideanSpace 𝕜 (Fin n) := fun t ↦ Matrix.toEuclideanLin sys.Q (z t)
    let fR : ℝ → EuclideanSpace 𝕜 (Fin (n + m)) := fun t ↦ euclidAppend₂ (eL t) (u t)
    let eR : ℝ → EuclideanSpace 𝕜 (Fin (n + m)) :=
      fun t ↦ Matrix.toEuclideanLin (-sys.rawW) (fR t)
    ContinuousOn u (Set.Ici 0) ∧ ContDiffOn ℝ 1 x (Set.Ici 0) ∧ ContinuousOn y (Set.Ici 0) ∧
      ContinuousOn fR (Set.Ici 0) ∧ ContinuousOn eR (Set.Ici 0) ∧ ContinuousOn eL (Set.Ici 0) ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        (euclidAppend₃ (-derivWithin x (Set.Ici 0) t) (fR t) (y t),
          euclidAppend₃ (eL t) (eR t) (u t)) ∈ sys.diracSubspace ∧
        (x t, eL t) ∈ sys.lagrangeSubspace ∧ (fR t, eR t) ∈ sys.resistiveSubspace := by
  intro x eL fR eR
  obtain ⟨hu, hz, hy, hx, hdae⟩ := sys.isSolution_iff.mp hsol
  have heL : ContinuousOn eL (Set.Ici 0) := continuousOn_toEuclideanLin sys.Q hz
  have hfR : ContinuousOn fR (Set.Ici 0) := continuousOn_euclidAppend₂ heL hu
  have heR : ContinuousOn eR (Set.Ici 0) := continuousOn_toEuclideanLin (-sys.rawW) hfR
  refine ⟨hu, hx, hy, hfR, heR, heL, fun t ht ↦ ⟨?_, mem_lagrangeSubspace.mpr ⟨z t, rfl, rfl⟩,
    mem_resistiveSubspace.mpr rfl⟩⟩
  rw [mem_diracSubspace_iff]; refine ⟨?_, rfl⟩
  obtain ⟨hdx, hyt⟩ := hdae t ht
  have hcomb : Matrix.toEuclideanLin (-sys.skewGamma) (euclidAppend₂ (eL t) (u t)) - eR t =
      Matrix.toEuclideanLin (-sys.skewGamma + sys.rawW) (euclidAppend₂ (eL t) (u t)) := by
    dsimp only [eR, fR]
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, sub_neg_eq_add]
  rw [hcomb, sys.neg_skewGamma_add_rawW, toEuclideanLin_fromBlocksFin_euclidAppend₂,
    euclidAppend₂_inj]
  dsimp only [x, eL]; rw [hdx, hyt]; refine ⟨?_, rfl⟩
  simp only [map_neg, LinearMap.neg_apply]; abel

/-- If `(u, z, y)` solves `sys`, then `(u, E z, y)` solves `sys.toGeometricSystem hker hW` with
explicit witnesses `fR = (Q z, u)`, `eR = -rawW (Q z, u)`, and `eL = Q z`. -/
theorem IsSolution.toGeometricSystem_isSolutionWith {sys : PHDescriptorSystem 𝕜 n m}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {z : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} (hsol : sys.IsSolution u z y)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥) (hW : sys.rawW.PosSemidef) :
    (sys.toGeometricSystem hker hW).IsSolutionWith u
      (fun t ↦ Matrix.toEuclideanLin sys.E (z t)) y
      (fun t ↦ euclidAppend₂ (Matrix.toEuclideanLin sys.Q (z t)) (u t))
      (fun t ↦ Matrix.toEuclideanLin (-sys.rawW)
        (euclidAppend₂ (Matrix.toEuclideanLin sys.Q (z t)) (u t)))
      (fun t ↦ Matrix.toEuclideanLin sys.Q (z t)) := by
  rw [GeometricPHSystem.isSolutionWith_iff]; simpa using hsol.subspace_trajectory

/-- If `(u, z, y)` solves `sys`, then `(u, E z, y)` solves `sys.toGeometricSystem hker hW`. -/
theorem IsSolution.toGeometricSystem_isSolution {sys : PHDescriptorSystem 𝕜 n m}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {z : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} (hsol : sys.IsSolution u z y)
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥) (hW : sys.rawW.PosSemidef) :
    (sys.toGeometricSystem hker hW).IsSolution u
      (fun t ↦ Matrix.toEuclideanLin sys.E (z t)) y :=
  GeometricPHSystem.isSolution_iff.mpr ⟨_, _, _, hsol.toGeometricSystem_isSolutionWith hker hW⟩

/-- Canonical descriptor state reconstruction
$z(t) := \begin{bmatrix} E \\ Q \end{bmatrix}^\dagger \begin{bmatrix} x(t) \\ e_L(t) \end{bmatrix}$
from geometric state and Lagrangian effort trajectories `(x, eL)`. -/
noncomputable def reconstructState (sys : PHDescriptorSystem 𝕜 n m)
    (x eL : ℝ → EuclideanSpace 𝕜 (Fin n)) (t : ℝ) : EuclideanSpace 𝕜 (Fin n) :=
  Matrix.toEuclideanLin (stackRows sys.E sys.Q).pinv (euclidAppend₂ (x t) (eL t))
/-- Definitional unfolding of `Papers.arxiv_2305_08270.PHDescriptorSystem.reconstructState`. -/
theorem reconstructState_def (sys : PHDescriptorSystem 𝕜 n m)
    (x eL : ℝ → EuclideanSpace 𝕜 (Fin n)) :
    sys.reconstructState x eL =
      fun t ↦ Matrix.toEuclideanLin (stackRows sys.E sys.Q).pinv
        (euclidAppend₂ (x t) (eL t)) := by rfl
@[simp, grind =] theorem reconstructState_apply (sys : PHDescriptorSystem 𝕜 n m)
    (x eL : ℝ → EuclideanSpace 𝕜 (Fin n)) (t : ℝ) :
    sys.reconstructState x eL t =
      Matrix.toEuclideanLin (stackRows sys.E sys.Q).pinv
        (euclidAppend₂ (x t) (eL t)) := by rfl

private lemma eq_reconstructState_of_E_Q_eq {sys : PHDescriptorSystem 𝕜 n m}
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥) {x eL z : ℝ → EuclideanSpace 𝕜 (Fin n)}
    (hz : ∀ t ∈ Set.Ici (0 : ℝ),
      Matrix.toEuclideanLin sys.E (z t) = x t ∧ Matrix.toEuclideanLin sys.Q (z t) = eL t) :
    Set.EqOn z (sys.reconstructState x eL) (Set.Ici 0) := fun t ht ↦ by
  have hpinv := pinv_mul_self_of_ker_toEuclideanLin_eq_bot
    (ker_stackRows_eq_bot_of_ker_inf_eq_bot hker)
  obtain ⟨hzE, hzQ⟩ := hz t ht
  rw [reconstructState_apply, ← hzE, ← hzQ, ← toEuclideanLin_stackRows, ← toEuclideanLin_mul,
    hpinv, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma reconstructState_E_Q_eq {sys : PHDescriptorSystem 𝕜 n m}
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥) {x eL : ℝ → EuclideanSpace 𝕜 (Fin n)}
    (hL : ∀ t ∈ Set.Ici (0 : ℝ), (x t, eL t) ∈ sys.lagrangeSubspace) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      Matrix.toEuclideanLin sys.E (sys.reconstructState x eL t) = x t ∧
        Matrix.toEuclideanLin sys.Q (sys.reconstructState x eL t) = eL t := fun t ht ↦ by
  have hpinv := pinv_mul_self_of_ker_toEuclideanLin_eq_bot
    (ker_stackRows_eq_bot_of_ker_inf_eq_bot hker)
  obtain ⟨w, hwE, hwQ⟩ := mem_lagrangeSubspace.mp (hL t ht); dsimp only at hwE hwQ
  have hrec : sys.reconstructState x eL t = w := by
    rw [reconstructState_apply, ← hwE, ← hwQ, ← toEuclideanLin_stackRows, ← toEuclideanLin_mul,
      hpinv, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hrec]; exact ⟨hwE, hwQ⟩

/-- Underlying converse trajectory theorem assuming only $\ker E \cap \ker Q = \{0\}$: if
`(u, x, y, fR, eR, eL)` satisfies `(diracSubspace, lagrangeSubspace, resistiveSubspace)` on
`[0, ∞)`, then every curve `z` with `E z = x` and `Q z = eL` on `[0, ∞)` solves `sys`. -/
theorem isSolution_of_subspace_trajectory {sys : PHDescriptorSystem 𝕜 n m}
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥)
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} {fR eR : ℝ → EuclideanSpace 𝕜 (Fin (n + m))}
    {eL z : ℝ → EuclideanSpace 𝕜 (Fin n)}
    (hu : ContinuousOn u (Set.Ici 0)) (hx : ContDiffOn ℝ 1 x (Set.Ici 0))
    (hy : ContinuousOn y (Set.Ici 0)) (heL : ContinuousOn eL (Set.Ici 0))
    (hmem : ∀ t ∈ Set.Ici (0 : ℝ),
      (euclidAppend₃ (-derivWithin x (Set.Ici 0) t) (fR t) (y t),
        euclidAppend₃ (eL t) (eR t) (u t)) ∈ sys.diracSubspace ∧
      (x t, eL t) ∈ sys.lagrangeSubspace ∧ (fR t, eR t) ∈ sys.resistiveSubspace)
    (hz : ∀ t ∈ Set.Ici (0 : ℝ),
      Matrix.toEuclideanLin sys.E (z t) = x t ∧ Matrix.toEuclideanLin sys.Q (z t) = eL t) :
    sys.IsSolution u z y := by
  have hz_cont : ContinuousOn z (Set.Ici 0) :=
    (continuousOn_toEuclideanLin (stackRows sys.E sys.Q).pinv
      (continuousOn_euclidAppend₂ hx.continuousOn heL)).congr
      (eq_reconstructState_of_E_Q_eq hker hz)
  have hEz_eq : Set.EqOn (fun s ↦ Matrix.toEuclideanLin sys.E (z s)) x (Set.Ici 0) :=
    fun s hs ↦ (hz s hs).1
  rw [sys.isSolution_iff]
  refine ⟨hu, hz_cont, hy, hx.congr hEz_eq, fun t ht ↦ ?_⟩
  obtain ⟨hD, _, hR⟩ := hmem t ht
  obtain ⟨hD_eq, hfR_eq⟩ := mem_diracSubspace_iff.mp hD
  have hR_eq : Matrix.toEuclideanLin (-sys.rawW) (fR t) = eR t := mem_resistiveSubspace.mp hR
  have heR_eq : eR t = Matrix.toEuclideanLin (-sys.rawW) (euclidAppend₂ (eL t) (u t)) := by
    rw [← hR_eq, hfR_eq]
  have hcomb : Matrix.toEuclideanLin (-sys.skewGamma + sys.rawW) (euclidAppend₂ (eL t) (u t)) =
      euclidAppend₂ (-derivWithin x (Set.Ici 0) t) (y t) := by
    rw [← hD_eq, heR_eq]
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, sub_neg_eq_add]
  rw [sys.neg_skewGamma_add_rawW, toEuclideanLin_fromBlocksFin_euclidAppend₂,
    euclidAppend₂_inj] at hcomb
  rw [derivWithin_congr hEz_eq (hz t ht).1, (hz t ht).2]
  refine ⟨?_, hcomb.2.symm⟩
  have hneg := congrArg Neg.neg hcomb.1
  simp only [map_neg, LinearMap.neg_apply, neg_neg] at hneg
  exact hneg.symm.trans (by abel)

/-- Underlying existence and `[0, ∞)`-uniqueness of the reconstructed state `z` under
$\ker E \cap \ker Q = \{0\}$ alone (without `sys.rawW.PosSemidef`). -/
theorem exists_unique_z_of_subspace_trajectory {sys : PHDescriptorSystem 𝕜 n m}
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥)
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} {fR eR : ℝ → EuclideanSpace 𝕜 (Fin (n + m))}
    {eL : ℝ → EuclideanSpace 𝕜 (Fin n)}
    (hu : ContinuousOn u (Set.Ici 0)) (hx : ContDiffOn ℝ 1 x (Set.Ici 0))
    (hy : ContinuousOn y (Set.Ici 0)) (heL : ContinuousOn eL (Set.Ici 0))
    (hmem : ∀ t ∈ Set.Ici (0 : ℝ),
      (euclidAppend₃ (-derivWithin x (Set.Ici 0) t) (fR t) (y t),
        euclidAppend₃ (eL t) (eR t) (u t)) ∈ sys.diracSubspace ∧
      (x t, eL t) ∈ sys.lagrangeSubspace ∧ (fR t, eR t) ∈ sys.resistiveSubspace) :
    ∃ z : ℝ → EuclideanSpace 𝕜 (Fin n),
      (∀ t ∈ Set.Ici (0 : ℝ),
        Matrix.toEuclideanLin sys.E (z t) = x t ∧ Matrix.toEuclideanLin sys.Q (z t) = eL t) ∧
      sys.IsSolution u z y ∧
      ∀ z' : ℝ → EuclideanSpace 𝕜 (Fin n),
        (∀ t ∈ Set.Ici (0 : ℝ),
          Matrix.toEuclideanLin sys.E (z' t) = x t ∧ Matrix.toEuclideanLin sys.Q (z' t) = eL t) →
        Set.EqOn z' z (Set.Ici 0) := by
  have hz_eq := reconstructState_E_Q_eq hker (fun t ht ↦ (hmem t ht).2.1)
  exact ⟨sys.reconstructState x eL, hz_eq,
    isSolution_of_subspace_trajectory hker hu hx hy heL hmem hz_eq,
    fun _ hz' ↦ eq_reconstructState_of_E_Q_eq hker hz'⟩

/-- If `(u, x, y)` solves `sys.toGeometricSystem hker hW` with witnesses `(fR, eR, eL)`, then
every trajectory `z` satisfying `E z(t) = x(t)` and `Q z(t) = eL(t)` on `[0, ∞)` solves `sys`. -/
theorem isSolution_of_toGeometricSystem_isSolutionWith {sys : PHDescriptorSystem 𝕜 n m}
    {hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥} {hW : sys.rawW.PosSemidef}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} {fR eR : ℝ → EuclideanSpace 𝕜 (Fin (n + m))}
    {eL z : ℝ → EuclideanSpace 𝕜 (Fin n)}
    (hsol : (sys.toGeometricSystem hker hW).IsSolutionWith u x y fR eR eL)
    (hz : ∀ t ∈ Set.Ici (0 : ℝ),
      Matrix.toEuclideanLin sys.E (z t) = x t ∧ Matrix.toEuclideanLin sys.Q (z t) = eL t) :
    sys.IsSolution u z y := by
  obtain ⟨hu, hx, hy, _, _, heL, hmem⟩ := GeometricPHSystem.isSolutionWith_iff.mp hsol
  exact isSolution_of_subspace_trajectory hker hu hx hy heL (by simpa using hmem) hz

/-- If `(u, x, y)` solves `sys.toGeometricSystem hker hW` with witnesses `(fR, eR, eL)`, then
`z := sys.reconstructState x eL` satisfies `E z = x` and `Q z = eL` on `[0, ∞)`, `(u, z, y)`
solves `sys`, and any `z'` with `E z' = x` and `Q z' = eL` on `[0, ∞)` agrees with `z` on
`[0, ∞)`. -/
theorem reconstructState_spec_of_toGeometricSystem_isSolutionWith {sys : PHDescriptorSystem 𝕜 n m}
    {hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥} {hW : sys.rawW.PosSemidef}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} {fR eR : ℝ → EuclideanSpace 𝕜 (Fin (n + m))}
    {eL : ℝ → EuclideanSpace 𝕜 (Fin n)}
    (hsol : (sys.toGeometricSystem hker hW).IsSolutionWith u x y fR eR eL) :
    (∀ t ∈ Set.Ici (0 : ℝ),
      Matrix.toEuclideanLin sys.E (sys.reconstructState x eL t) = x t ∧
        Matrix.toEuclideanLin sys.Q (sys.reconstructState x eL t) = eL t) ∧
    sys.IsSolution u (sys.reconstructState x eL) y ∧
    ∀ z' : ℝ → EuclideanSpace 𝕜 (Fin n),
      (∀ t ∈ Set.Ici (0 : ℝ),
        Matrix.toEuclideanLin sys.E (z' t) = x t ∧ Matrix.toEuclideanLin sys.Q (z' t) = eL t) →
      Set.EqOn z' (sys.reconstructState x eL) (Set.Ici 0) := by
  obtain ⟨_, _, _, _, _, _, hmem⟩ := GeometricPHSystem.isSolutionWith_iff.mp hsol
  have hz_eq := reconstructState_E_Q_eq hker (fun t ht ↦ by simpa using (hmem t ht).2.1)
  exact ⟨hz_eq, isSolution_of_toGeometricSystem_isSolutionWith hsol hz_eq,
    fun _ hz' ↦ eq_reconstructState_of_E_Q_eq hker hz'⟩

/-- If `(u, x, y)` solves `sys.toGeometricSystem hker hW` with witnesses `(fR, eR, eL)`, then
there exists a trajectory `z` (unique on `[0, ∞)`) satisfying `E z(t) = x(t)` and
`Q z(t) = eL(t)` on `[0, ∞)` such that `(u, z, y)` solves `sys`. -/
theorem exists_unique_z_of_toGeometricSystem_isSolutionWith {sys : PHDescriptorSystem 𝕜 n m}
    {hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥} {hW : sys.rawW.PosSemidef}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} {fR eR : ℝ → EuclideanSpace 𝕜 (Fin (n + m))}
    {eL : ℝ → EuclideanSpace 𝕜 (Fin n)}
    (hsol : (sys.toGeometricSystem hker hW).IsSolutionWith u x y fR eR eL) :
    ∃ z : ℝ → EuclideanSpace 𝕜 (Fin n),
      (∀ t ∈ Set.Ici (0 : ℝ),
        Matrix.toEuclideanLin sys.E (z t) = x t ∧ Matrix.toEuclideanLin sys.Q (z t) = eL t) ∧
      sys.IsSolution u z y ∧
      ∀ z' : ℝ → EuclideanSpace 𝕜 (Fin n),
        (∀ t ∈ Set.Ici (0 : ℝ),
          Matrix.toEuclideanLin sys.E (z' t) = x t ∧ Matrix.toEuclideanLin sys.Q (z' t) = eL t) →
        Set.EqOn z' z (Set.Ici 0) :=
  ⟨sys.reconstructState x eL, reconstructState_spec_of_toGeometricSystem_isSolutionWith hsol⟩

/-- If `(u, x, y)` solves `sys.toGeometricSystem hker hW`, then there exists a state trajectory
`z` satisfying `E z(t) = x(t)` on `[0, ∞)` such that `(u, z, y)` solves `sys`. -/
theorem exists_z_of_toGeometricSystem_isSolution {sys : PHDescriptorSystem 𝕜 n m}
    {hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥} {hW : sys.rawW.PosSemidef}
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)}
    (hsol : (sys.toGeometricSystem hker hW).IsSolution u x y) :
    ∃ z : ℝ → EuclideanSpace 𝕜 (Fin n),
      (∀ t ∈ Set.Ici (0 : ℝ), Matrix.toEuclideanLin sys.E (z t) = x t) ∧
      sys.IsSolution u z y := by
  obtain ⟨_, _, _, hw⟩ := GeometricPHSystem.isSolution_iff.mp hsol
  obtain ⟨z, hzEQ, hzSol, _⟩ := exists_unique_z_of_toGeometricSystem_isSolutionWith hw
  exact ⟨z, fun t ht ↦ (hzEQ t ht).1, hzSol⟩

/-- Full behavioral equivalence between `sys.toGeometricSystem hker hW` and `sys`: a triple
`(u, x, y)` solves `sys.toGeometricSystem hker hW` if and only if `x(t) = E z(t)` on `[0, ∞)` for
some solution `(u, z, y)` of `sys`. -/
theorem toGeometricSystem_isSolution_iff {sys : PHDescriptorSystem 𝕜 n m}
    (hker : LinearMap.ker (Matrix.toEuclideanLin sys.E) ⊓
      LinearMap.ker (Matrix.toEuclideanLin sys.Q) = ⊥) (hW : sys.rawW.PosSemidef)
    {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} :
    (sys.toGeometricSystem hker hW).IsSolution u x y ↔
      ∃ z : ℝ → EuclideanSpace 𝕜 (Fin n),
        (∀ t ∈ Set.Ici (0 : ℝ), Matrix.toEuclideanLin sys.E (z t) = x t) ∧
        sys.IsSolution u z y := by
  refine ⟨exists_z_of_toGeometricSystem_isSolution, fun ⟨z, hzx, hzSol⟩ ↦ ?_⟩
  obtain ⟨hu, hx_z, hy, hfR, heR, heL, hmem⟩ :=
    GeometricPHSystem.isSolutionWith_iff.mp (hzSol.toGeometricSystem_isSolutionWith hker hW)
  have hEq : Set.EqOn x (fun t ↦ Matrix.toEuclideanLin sys.E (z t)) (Set.Ici 0) :=
    fun t ht ↦ (hzx t ht).symm
  refine GeometricPHSystem.isSolution_iff.mpr ⟨_, _, _,
    GeometricPHSystem.isSolutionWith_iff.mpr ⟨hu, hx_z.congr hEq, hy, hfR, heR, heL, fun t ht ↦ ?_⟩⟩
  rw [derivWithin_congr hEq (hEq ht), hEq ht]; exact hmem t ht

/-- Specialization of `toGeometricSystem_isSolution_iff` when `sys.Q` is invertible. -/
theorem toGeometricSystemOfIsUnitQ_isSolution_iff {sys : PHDescriptorSystem 𝕜 n m}
    (hQ : IsUnit sys.Q) {u : ℝ → EuclideanSpace 𝕜 (Fin m)} {x : ℝ → EuclideanSpace 𝕜 (Fin n)}
    {y : ℝ → EuclideanSpace 𝕜 (Fin m)} :
    (sys.toGeometricSystemOfIsUnitQ hQ).IsSolution u x y ↔
      ∃ z : ℝ → EuclideanSpace 𝕜 (Fin n),
        (∀ t ∈ Set.Ici (0 : ℝ), Matrix.toEuclideanLin sys.E (z t) = x t) ∧
        sys.IsSolution u z y :=
  sys.toGeometricSystem_isSolution_iff _ _

end Equivalence

end PHDescriptorSystem

/-! ### Non-degenerate constrained `2 × 1` descriptor system instantiation -/

section ConstrainedDescriptorWitness

private lemma posSemidef_constrained_rawW (𝕜 : Type*) [RCLike 𝕜] :
    (fromBlocksFin (Matrix.of ![![(0 : 𝕜), 0], ![0, 1]])
      (0 : Matrix (Fin 2) (Fin 1) 𝕜) (0 : Matrix (Fin 2) (Fin 1) 𝕜)ᴴ
      (1 : Matrix (Fin 1) (Fin 1) 𝕜)).PosSemidef := by
  let M : Matrix (Fin (2 + 1)) (Fin (2 + 1)) 𝕜 :=
    fromBlocksFin (Matrix.of ![![(0 : 𝕜), 0], ![0, 1]]) 0 0 1
  have hR_herm : (Matrix.of ![![(0 : 𝕜), 0], ![0, 1]])ᴴ = Matrix.of ![![(0 : 𝕜), 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hR_idem : Matrix.of ![![(0 : 𝕜), 0], ![0, 1]] * Matrix.of ![![(0 : 𝕜), 0], ![0, 1]] =
      Matrix.of ![![(0 : 𝕜), 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have heq : fromBlocksFin (Matrix.of ![![(0 : 𝕜), 0], ![0, 1]])
      (0 : Matrix (Fin 2) (Fin 1) 𝕜) (0 : Matrix (Fin 2) (Fin 1) 𝕜)ᴴ
      (1 : Matrix (Fin 1) (Fin 1) 𝕜) = Mᴴ * M := by
    dsimp only [M]
    rw [conjTranspose_fromBlocksFin, hR_herm, fromBlocksFin_mul_fromBlocksFin]
    simp [hR_idem]
  rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self M

/-- Concrete non-degenerate constrained port-Hamiltonian descriptor system on `𝕜^2` with `1`
external port: singular `E = diag(1, 0)`, non-identity `Q = diag(2, 1)`, skew-symmetric
`J = [0, 1; -1, 0]`, dissipative `R = diag(0, 1)`, input matrix `B = [1; 0]`, `P = 0`, `S = 1`,
and `N = 0`. -/
def constrainedDescriptorSystem (𝕜 : Type*) [RCLike 𝕜] : PHDescriptorSystem 𝕜 2 1 where
  E := Matrix.of ![![1, 0], ![0, 0]]
  J := Matrix.of ![![0, 1], ![-1, 0]]
  R := Matrix.of ![![0, 0], ![0, 1]]
  Q := Matrix.of ![![2, 0], ![0, 1]]
  B := Matrix.of ![![1], ![0]]
  P := 0
  S := 1
  N := 0
  conjTranspose_E_mul_Q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
  skew_J := by ext i j; fin_cases i <;> fin_cases j <;> simp
  skew_N := by simp
  herm_R := by ext i j; fin_cases i <;> fin_cases j <;> simp
  herm_S := by simp
  posSemidef_W := by
    have hC : (fromBlocksFin (Matrix.of ![![(2 : 𝕜), 0], ![0, 1]]) 0 0
        (1 : Matrix (Fin 1) (Fin 1) 𝕜))ᴴ =
        fromBlocksFin (Matrix.of ![![(2 : 𝕜), 0], ![0, 1]])ᴴ 0 0
          (1 : Matrix (Fin 1) (Fin 1) 𝕜) := by
      rw [conjTranspose_fromBlocksFin]; simp
    rw [dissipationBlock_def,
      ← hC]; exact (posSemidef_constrained_rawW 𝕜).conjTranspose_mul_mul_same _

/-- The co-energy matrix `Q = diag(2, 1)` of
`Papers.arxiv_2305_08270.constrainedDescriptorSystem 𝕜` is invertible. -/
theorem isUnit_Q_constrainedDescriptorSystem (𝕜 : Type*) [RCLike 𝕜] :
    IsUnit (constrainedDescriptorSystem 𝕜).Q := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (constrainedDescriptorSystem 𝕜).Q.det = 2 := by
    simp [constrainedDescriptorSystem, Matrix.det_fin_two]
  exact hdet ▸ IsUnit.mk0 (2 : 𝕜) two_ne_zero

/-- Joint intended-domain non-degeneracy and explicit nonzero steady-state trajectory `(u, z, y)`
solving both `Papers.arxiv_2305_08270.constrainedDescriptorSystem 𝕜` and its associated
geometric system `toGeometricSystem` (with nontrivial Lagrange algebraic constraints
`relIndet ≠ ⊥`). -/
theorem exists_isSolution_constrainedDescriptorSystem (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsUnit (constrainedDescriptorSystem 𝕜).E ∧ (constrainedDescriptorSystem 𝕜).Q ≠ 1 ∧
    (constrainedDescriptorSystem 𝕜).J ≠ 0 ∧ (constrainedDescriptorSystem 𝕜).R ≠ 0 ∧
    (constrainedDescriptorSystem 𝕜).B ≠ 0 ∧
    (∃ (hker : LinearMap.ker (Matrix.toEuclideanLin (constrainedDescriptorSystem 𝕜).E) ⊓
          LinearMap.ker (Matrix.toEuclideanLin (constrainedDescriptorSystem 𝕜).Q) = ⊥)
       (hW : (constrainedDescriptorSystem 𝕜).rawW.PosSemidef)
       (u y : ℝ → EuclideanSpace 𝕜 (Fin 1)) (z : ℝ → EuclideanSpace 𝕜 (Fin 2)),
      (constrainedDescriptorSystem 𝕜).lagrangeSubspace.relIndet ≠ ⊥ ∧
      z 0 ≠ 0 ∧ Matrix.toEuclideanLin (constrainedDescriptorSystem 𝕜).E (z 0) ≠ 0 ∧
      u 0 ≠ 0 ∧ y 0 ≠ 0 ∧ (constrainedDescriptorSystem 𝕜).IsSolution u z y ∧
      ((constrainedDescriptorSystem 𝕜).toGeometricSystem hker hW).IsSolution u
        (fun t ↦ Matrix.toEuclideanLin (constrainedDescriptorSystem 𝕜).E (z t)) y) := by
  let sys := constrainedDescriptorSystem 𝕜
  have hnotE : ¬ IsUnit sys.E := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : sys.E.det = 0 := by simp [sys, constrainedDescriptorSystem, Matrix.det_fin_two]
    exact hdet ▸ not_isUnit_zero
  have hQunit := isUnit_Q_constrainedDescriptorSystem 𝕜
  have hker := sys.ker_E_inf_ker_Q_eq_bot_of_isUnit_Q hQunit
  have hW : sys.rawW.PosSemidef := sys.posSemidef_rawW_of_isUnit_Q hQunit
  have hindet : sys.lagrangeSubspace.relIndet ≠ ⊥ := by
    rw [sys.lagrangeSubspace_def, ← not_isUnit_iff_relIndet_rangeRelation_ne_bot
      (sys.isLagrangeRelation_lagrangeSubspace_iff.mpr hker)]; exact hnotE
  let u : ℝ → EuclideanSpace 𝕜 (Fin 1) := fun _ ↦ WithLp.toLp 2 ![2]
  let z : ℝ → EuclideanSpace 𝕜 (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, -2]
  let y : ℝ → EuclideanSpace 𝕜 (Fin 1) := fun _ ↦ WithLp.toLp 2 ![4]
  have hEz_const : (fun s ↦ Matrix.toEuclideanLin sys.E (z s)) =
      fun _ ↦ Matrix.toEuclideanLin sys.E (z 0) := rfl
  have hsol : sys.IsSolution u z y := by
    rw [sys.isSolution_iff]
    refine ⟨continuousOn_const, continuousOn_const, continuousOn_const,
      by rw [hEz_const]; exact contDiffOn_const, fun t ht ↦ ⟨?_, ?_⟩⟩
    · rw [hEz_const, (hasDerivWithinAt_const t (Set.Ici (0 : ℝ)) _).derivWithin
        (uniqueDiffOn_Ici 0 t ht)]
      ext i; fin_cases i <;>
        simp [sys, constrainedDescriptorSystem, u, z, Matrix.toLpLin_apply, dotProduct,
          Fin.sum_univ_two]
    · ext i; fin_cases i
      simp [sys, constrainedDescriptorSystem, u, z, y, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]; norm_num
  refine ⟨hnotE, ?_, ?_, ?_, ?_, hker, hW, u, y, z, hindet, ?_, ?_, ?_, ?_,
    hsol, hsol.toGeometricSystem_isSolution hker hW⟩
  · intro h; simpa [sys, constrainedDescriptorSystem] using congrArg (fun M ↦ M 0 0) h
  · intro h; simpa [sys, constrainedDescriptorSystem] using congrArg (fun M ↦ M 0 1) h
  · intro h; simpa [sys, constrainedDescriptorSystem] using congrArg (fun M ↦ M 1 1) h
  · intro h; simpa [sys, constrainedDescriptorSystem] using congrArg (fun M ↦ M 0 0) h
  · intro h; simpa [z] using congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v.ofLp 0) h
  · intro h; simpa [sys, constrainedDescriptorSystem, z, Matrix.toLpLin_apply] using
      congrArg (fun v : EuclideanSpace 𝕜 (Fin 2) ↦ v.ofLp 0) h
  · intro h; simpa [u] using congrArg (fun v : EuclideanSpace 𝕜 (Fin 1) ↦ v.ofLp 0) h
  · intro h; simpa [y] using congrArg (fun v : EuclideanSpace 𝕜 (Fin 1) ↦ v.ofLp 0) h

end ConstrainedDescriptorWitness

end Papers.arxiv_2305_08270
