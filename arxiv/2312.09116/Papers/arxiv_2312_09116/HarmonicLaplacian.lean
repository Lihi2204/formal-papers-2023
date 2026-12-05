module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chong-Son Dröge and Anna Weller,
   "Numerical Computation of Non-Equilateral Quantum Graph Spectra",
   arXiv:2312.09116 (v1), https://arxiv.org/abs/2312.09116v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# The Harmonic Graph Laplacian and Its Spectral Theory

This module formalizes the combinatorial graph matrices and discrete spectral theory from
Section 2.1 of Chong-Son Dröge and Anna Weller, "Numerical Computation of Non-Equilateral Quantum
Graph Spectra" (`arXiv:2312.09116v1`):

1. **Inverse degree matrix and harmonic graph Laplacian (`invDegMatrix`,
   `harmLapMatrix`)**: the Moore–Penrose inverse degree matrix $\mathbf{D}^{-1}$ and
   harmonic graph Laplacian $\Delta_{\mathcal{G}} := \mathbf{D}^{-1}\mathbf{L}$, entrywise and
   matrix-vector evaluation formulas, kernel action on the all-ones vector, and identity
   $\Delta_{\mathcal{G}} = \mathbf{I} - \mathbf{D}^{-1}\mathbf{A}$ on positive-degree graphs.
2. **Matrix similarity with the normalized Laplacian (`sqrtDegUnits`)**: explicit unit
   conjugation $\mathbf{D}^{1/2} \Delta_{\mathcal{G}} \mathbf{D}^{-1/2} = \mathcal{L}$ when every
   vertex has positive degree, equality of characteristic polynomials, eigenvector transport, and
   equality of geometric and algebraic multiplicities.
3. **Ordered common eigenvalues and extremal characterizations (`harmLapEigenvalue`)**:
   increasingly ordered eigenvalues $0 = \mu_0 < \mu_1 \le \cdots \le \mu_{n-1} \le 2$ on
   connected nontrivial finite simple graphs, geometric and algebraic simplicity of eigenvalue $2$
   if and only if the graph is bipartite, strict bound $\mu_{n-2} < 2$, and the bundled spectral
   characterization `harmLapMatrix_similar_and_spectrum`.
4. **Concrete witnesses**: explicit non-bipartite complete-graph witness on `Fin 4` ($K_4$, with
   eigenvalue $4 / 3$ and $\mu_3 < 2$) and non-regular bipartite star-graph witness
   `starFinThree` on `Fin 3` ($K_{1,2}$, where $\Delta_{\mathcal{G}}$ is asymmetric yet
   attains simple eigenvalue $2$).

## Main declarations

- **Inverse degree and harmonic Laplacian matrices**: `invDegMatrix`,
  `invDegMatrix_def`, `invDegMatrix_apply_self`,
  `invDegMatrix_apply_of_ne`, `invDegMatrix_mulVec_apply`,
  `isSymm_invDegMatrix`, `degMatrix_mul_invDegMatrix_eq_one`,
  `invDegMatrix_mul_degMatrix_eq_one`,
  `invDegMatrix_eq_sq_invSqrtDegMatrix`, `harmLapMatrix`,
  `harmLapMatrix_def`, `harmLapMatrix_apply_self`,
  `harmLapMatrix_apply_self_of_degree_pos`, `harmLapMatrix_apply_of_adj`,
  `harmLapMatrix_apply_of_ne_not_adj`, `harmLapMatrix_mulVec_apply`,
  `harmLapMatrix_mulVec_apply_of_degree_pos`, `harmLapMatrix_mulVec_one`,
  `harmLapMatrix_eq_one_sub_normWalkMatrix`.
- **Similarity with `normLapMatrix`**: `sqrtDegUnits`, `val_sqrtDegUnits`,
  `val_inv_sqrtDegUnits`,
  `sqrtDegMatrix_mul_harmLapMatrix_mul_invSqrtDegMatrix`,
  `invSqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix`,
  `exists_units_conj_harmLapMatrix_eq_normLapMatrix`,
  `charpoly_harmLapMatrix_eq_normLapMatrix`,
  `harmLapMatrix_mulVec_eq_smul_iff`, `normLapMatrix_mulVec_eq_smul_iff`,
  `exists_harmLapMatrix_eigenvector_iff_exists_normLapMatrix`,
  `finrank_eigenspace_harmLapMatrix_eq`.
- **Ordered common eigenvalues and connected-graph spectrum**: `harmLapEigenvalue`,
  `harmLapEigenvalue_def`,
  `harmLapEigenvalue_eq_one_sub_normAdjEigenvalue`,
  `harmLapEigenvalue_monotone`, `harmLapEigenvalue_nonneg`,
  `harmLapEigenvalue_le_two`, `harmLapEigenvalue_zero_eq_zero`,
  `exists_normLapMatrix_eigenvector_iff_exists_harmLapEigenvalue`,
  `exists_harmLapMatrix_eigenvector_iff_exists_harmLapEigenvalue`,
  `card_filter_harmLapEigenvalue_eq`,
  `rootMultiplicity_charpoly_normLapMatrix_eq_finrank_eigenspace`,
  `rootMultiplicity_charpoly_harmLapMatrix_eq_finrank_eigenspace`,
  `harmLapMatrix_mulVec_eq_two_smul_iff`, `connected_degree_pos`,
  `connected_harmLapEigenvalue_zero_eq_zero`,
  `connected_harmLapEigenvalue_one_pos`,
  `connected_harmLapEigenvalue_last_eq_two_iff_isBipartite`,
  `connected_finrank_eigenspace_harmLapMatrix_two_le_one`,
  `connected_finrank_eigenspace_harmLapMatrix_two_eq_one_iff_isBipartite`,
  `connected_finrank_eigenspace_normLapMatrix_two_eq_one_iff_isBipartite`,
  `connected_rootMultiplicity_harmLapMatrix_two_eq_one_iff_isBipartite`,
  `connected_harmLapEigenvalue_penultimate_lt_two`,
  `harmLapMatrix_similar_and_spectrum`.
- **Concrete witnesses**: `harmLapMatrix_top_fin_four_mulVec_pair`,
  `top_fin_four_connected_not_isBipartite_and_spectrum`, `starFinThree`,
  `starFinThree_not_isSymm_harmLapMatrix`,
  `starFinThree_connected_isBipartite_and_spectrum`.

## Source correspondence

`main.tex` (`arXiv:2312.09116v1`, Section 2.1):
- Lines 154–156 (combinatorial matrices and harmonic graph Laplacian $\Delta_{\mathcal{G}} :=
  \mathbf{D}^{-1}\mathbf{L}$): `invDegMatrix`, `harmLapMatrix`,
  `harmLapMatrix_eq_one_sub_normWalkMatrix`, `sqrtDegUnits`,
  `sqrtDegMatrix_mul_harmLapMatrix_mul_invSqrtDegMatrix`,
  `invSqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix`.
- Theorem 1 (`\label{th:eigvals_normalized_laplacian}`, lines 158–164):
  `exists_units_conj_harmLapMatrix_eq_normLapMatrix`,
  `charpoly_harmLapMatrix_eq_normLapMatrix`,
  `exists_harmLapMatrix_eigenvector_iff_exists_harmLapEigenvalue`,
  `connected_harmLapEigenvalue_zero_eq_zero`,
  `connected_harmLapEigenvalue_one_pos`,
  `connected_harmLapEigenvalue_last_eq_two_iff_isBipartite`,
  `connected_finrank_eigenspace_harmLapMatrix_two_eq_one_iff_isBipartite`,
  `connected_rootMultiplicity_harmLapMatrix_two_eq_one_iff_isBipartite`,
  `connected_harmLapEigenvalue_penultimate_lt_two`,
  `harmLapMatrix_similar_and_spectrum`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix SimpleGraph
open scoped InnerProductSpace Polynomial

namespace Papers.arxiv_2312_09116

/-! ### 1. Inverse Degree Matrix and Harmonic Graph Laplacian -/

section HarmonicLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Moore–Penrose inverse degree matrix `D⁻¹` of a finite simple graph `G`, whose `(v, v)`
diagonal entry is `(deg_G(v))⁻¹` in `ℝ` (evaluating to `0` at isolated vertices). -/
noncomputable def invDegMatrix : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (G.degree v : ℝ)⁻¹

/-- Definitional expansion of `invDegMatrix`. -/
theorem invDegMatrix_def :
    invDegMatrix G = Matrix.diagonal fun v ↦ (G.degree v : ℝ)⁻¹ :=
  rfl

@[simp, grind =]
theorem invDegMatrix_apply_self (u : V) :
    invDegMatrix G u u = (G.degree u : ℝ)⁻¹ := by
  simp [invDegMatrix_def]

@[simp, grind =]
theorem invDegMatrix_apply_of_ne {u v : V} (h : u ≠ v) :
    invDegMatrix G u v = 0 := by
  simp [invDegMatrix_def, h]

@[simp, grind =]
theorem invDegMatrix_mulVec_apply (x : V → ℝ) (v : V) :
    (invDegMatrix G *ᵥ x) v = (G.degree v : ℝ)⁻¹ * x v := by
  rw [invDegMatrix_def, Matrix.mulVec_diagonal]

/-- The inverse degree matrix `invDegMatrix G` is symmetric. -/
theorem isSymm_invDegMatrix : (invDegMatrix G).IsSymm :=
  Matrix.isSymm_diagonal _

/-- When every vertex of `G` has positive degree, `D * D⁻¹ = 1`. -/
theorem degMatrix_mul_invDegMatrix_eq_one (hdeg : ∀ v : V, 0 < G.degree v) :
    G.degMatrix ℝ * invDegMatrix G = 1 := by
  rw [degMatrix, invDegMatrix_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext v
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hdeg v).ne')

/-- When every vertex of `G` has positive degree, `D⁻¹ * D = 1`. -/
theorem invDegMatrix_mul_degMatrix_eq_one (hdeg : ∀ v : V, 0 < G.degree v) :
    invDegMatrix G * G.degMatrix ℝ = 1 := by
  rw [invDegMatrix_def, degMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext v
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hdeg v).ne')

/-- Unconditional factorization `D⁻¹ = D^{-1/2} * D^{-1/2}` under `0⁻¹ = 0`. -/
theorem invDegMatrix_eq_sq_invSqrtDegMatrix :
    invDegMatrix G = G.invSqrtDegMatrix * G.invSqrtDegMatrix := by
  rw [invDegMatrix_def, G.invSqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  funext v
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- The harmonic graph Laplacian matrix `Δ_G := D⁻¹ L` of a finite simple graph `G`, defined as
`invDegMatrix G * G.lapMatrix ℝ` (with `0⁻¹ = 0` at isolated vertices). -/
noncomputable def harmLapMatrix : Matrix V V ℝ :=
  invDegMatrix G * G.lapMatrix ℝ

/-- Definitional expansion of `harmLapMatrix`. -/
theorem harmLapMatrix_def :
    harmLapMatrix G = invDegMatrix G * G.lapMatrix ℝ :=
  rfl

@[simp, grind =]
theorem harmLapMatrix_apply_self (u : V) :
    harmLapMatrix G u u = if G.degree u = 0 then 0 else 1 := by
  rw [harmLapMatrix_def, invDegMatrix_def, Matrix.diagonal_mul]
  simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_eq, adjMatrix_apply,
    G.loopless.irrefl u, ↓reduceIte, sub_zero]
  by_cases h : G.degree u = 0
  · simp [h]
  · simp [h]

/-- At any positive-degree vertex `u`, the diagonal entry `harmLapMatrix G u u` equals `1`. -/
theorem harmLapMatrix_apply_self_of_degree_pos {u : V} (h : 0 < G.degree u) :
    harmLapMatrix G u u = 1 := by
  simp [h.ne']

@[simp, grind =]
theorem harmLapMatrix_apply_of_adj {u v : V} (h : G.Adj u v) :
    harmLapMatrix G u v = -(G.degree u : ℝ)⁻¹ := by
  rw [harmLapMatrix_def, invDegMatrix_def, Matrix.diagonal_mul]
  simp [lapMatrix, degMatrix, h.ne, adjMatrix_apply, h]

@[simp, grind =]
theorem harmLapMatrix_apply_of_ne_not_adj {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    harmLapMatrix G u v = 0 := by
  rw [harmLapMatrix_def, invDegMatrix_def, Matrix.diagonal_mul]
  simp [lapMatrix, degMatrix, hne, adjMatrix_apply, hnadj]

/-- Pointwise evaluation of `harmLapMatrix G *ᵥ f` as the normalized sum of edge differences
`(deg_G(u))⁻¹ * ∑ v ∈ G.neighborFinset u, (f u - f v)`. -/
theorem harmLapMatrix_mulVec_apply (f : V → ℝ) (u : V) :
    (harmLapMatrix G *ᵥ f) u = (G.degree u : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset u, (f u - f v) := by
  rw [harmLapMatrix_def, ← Matrix.mulVec_mulVec, invDegMatrix_mulVec_apply,
    G.lapMatrix_mulVec_apply']

/-- At a positive-degree vertex `u`, `(harmLapMatrix G *ᵥ f) u` equals `f u` minus the average of
`f` over the neighbors of `u`. -/
theorem harmLapMatrix_mulVec_apply_of_degree_pos {u : V} (hu : 0 < G.degree u) (f : V → ℝ) :
    (harmLapMatrix G *ᵥ f) u = f u - (G.degree u : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset u, f v := by
  rw [harmLapMatrix_def, ← Matrix.mulVec_mulVec, invDegMatrix_mulVec_apply,
    G.lapMatrix_mulVec_apply, mul_sub,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hu.ne')]

/-- The constant-ones vector always lies in the kernel of `harmLapMatrix G`. -/
@[simp]
theorem harmLapMatrix_mulVec_one :
    harmLapMatrix G *ᵥ (1 : V → ℝ) = 0 := by
  rw [harmLapMatrix_def, ← Matrix.mulVec_mulVec, G.lapMatrix_mulVec_one_eq_zero ℝ,
    Matrix.mulVec_zero]

/-- When every vertex of `G` has positive degree, `Δ_G = 1 - D⁻¹ A`. -/
theorem harmLapMatrix_eq_one_sub_normWalkMatrix (hdeg : ∀ v : V, 0 < G.degree v) :
    harmLapMatrix G = 1 - G.normWalkMatrix := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp [(hdeg u).ne']
  · by_cases hadj : G.Adj u v
    · simp [huv, hadj]
    · simp [huv, hadj]

end HarmonicLaplacian

/-! ### 2. Similarity of `harmLapMatrix` and `normLapMatrix` -/

section Similarity

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- When every vertex of `G` has positive degree, `G.sqrtDegMatrix` and `G.invSqrtDegMatrix` form
an invertible matrix unit in `(Matrix V V ℝ)ˣ`. -/
noncomputable def sqrtDegUnits (hdeg : ∀ v : V, 0 < G.degree v) : (Matrix V V ℝ)ˣ where
  val := G.sqrtDegMatrix
  inv := G.invSqrtDegMatrix
  val_inv := G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg
  inv_val := G.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg

@[simp, grind =]
theorem val_sqrtDegUnits (hdeg : ∀ v : V, 0 < G.degree v) :
    (sqrtDegUnits G hdeg : Matrix V V ℝ) = G.sqrtDegMatrix :=
  rfl

@[simp, grind =]
theorem val_inv_sqrtDegUnits (hdeg : ∀ v : V, 0 < G.degree v) :
    (↑((sqrtDegUnits G hdeg)⁻¹) : Matrix V V ℝ) = G.invSqrtDegMatrix :=
  rfl

/-- Similarity conjugation `D^{1/2} Δ_G D^{-1/2} = ℒ(G)` when every vertex has positive degree. -/
theorem sqrtDegMatrix_mul_harmLapMatrix_mul_invSqrtDegMatrix (hdeg : ∀ v : V, 0 < G.degree v) :
    G.sqrtDegMatrix * harmLapMatrix G * G.invSqrtDegMatrix = G.normLapMatrix := by
  calc G.sqrtDegMatrix * harmLapMatrix G * G.invSqrtDegMatrix
      = (G.sqrtDegMatrix * G.invSqrtDegMatrix) *
          (G.invSqrtDegMatrix * G.lapMatrix ℝ * G.invSqrtDegMatrix) := by
        rw [harmLapMatrix_def, invDegMatrix_eq_sq_invSqrtDegMatrix]
        simp only [Matrix.mul_assoc]
    _ = G.normLapMatrix := by
        rw [G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, Matrix.one_mul,
          G.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul]

/-- Inverse similarity conjugation `D^{-1/2} ℒ(G) D^{1/2} = Δ_G` when every vertex has positive
degree. -/
theorem invSqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix (hdeg : ∀ v : V, 0 < G.degree v) :
    G.invSqrtDegMatrix * G.normLapMatrix * G.sqrtDegMatrix = harmLapMatrix G := by
  calc G.invSqrtDegMatrix * G.normLapMatrix * G.sqrtDegMatrix
      = (invDegMatrix G * G.lapMatrix ℝ) * (G.invSqrtDegMatrix * G.sqrtDegMatrix) := by
        rw [G.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul,
          invDegMatrix_eq_sq_invSqrtDegMatrix]
        simp only [Matrix.mul_assoc]
    _ = harmLapMatrix G := by
        rw [G.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg, Matrix.mul_one, harmLapMatrix_def]

/-- When every vertex of `G` has positive degree, `harmLapMatrix G` is similar to `G.normLapMatrix`
via conjugation in `(Matrix V V ℝ)ˣ`. -/
theorem exists_units_conj_harmLapMatrix_eq_normLapMatrix (hdeg : ∀ v : V, 0 < G.degree v) :
    ∃ P : (Matrix V V ℝ)ˣ,
      (P : Matrix V V ℝ) * harmLapMatrix G * (↑(P⁻¹) : Matrix V V ℝ) = G.normLapMatrix :=
  ⟨sqrtDegUnits G hdeg, sqrtDegMatrix_mul_harmLapMatrix_mul_invSqrtDegMatrix G hdeg⟩

/-- When every vertex of `G` has positive degree, `harmLapMatrix G` and `G.normLapMatrix` have the
same characteristic polynomial. -/
theorem charpoly_harmLapMatrix_eq_normLapMatrix (hdeg : ∀ v : V, 0 < G.degree v) :
    (harmLapMatrix G).charpoly = G.normLapMatrix.charpoly := by
  rw [← invSqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix G hdeg, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, Matrix.one_mul]

private lemma sqrtDegMatrix_mulVec_harmLapMatrix (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) :
    G.sqrtDegMatrix *ᵥ (harmLapMatrix G *ᵥ f) = G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ f) := by
  calc G.sqrtDegMatrix *ᵥ (harmLapMatrix G *ᵥ f)
      = (G.sqrtDegMatrix * harmLapMatrix G * (G.invSqrtDegMatrix * G.sqrtDegMatrix)) *ᵥ f := by
        rw [G.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg, Matrix.mul_one, Matrix.mulVec_mulVec]
    _ = ((G.sqrtDegMatrix * harmLapMatrix G * G.invSqrtDegMatrix) * G.sqrtDegMatrix) *ᵥ f := by
        rw [Matrix.mul_assoc (G.sqrtDegMatrix * harmLapMatrix G)]
    _ = G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ f) := by
        rw [sqrtDegMatrix_mul_harmLapMatrix_mul_invSqrtDegMatrix G hdeg, ← Matrix.mulVec_mulVec]

/-- When every vertex of `G` has positive degree, `f` satisfies `Δ_G f = μ • f` if and only if
`D^{1/2} f` satisfies `ℒ(G) (D^{1/2} f) = μ • (D^{1/2} f)`. -/
theorem harmLapMatrix_mulVec_eq_smul_iff (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) (μ : ℝ) :
    harmLapMatrix G *ᵥ f = μ • f ↔
      G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ f) = μ • (G.sqrtDegMatrix *ᵥ f) := by
  have hinv := G.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg
  refine ⟨fun h ↦ by rw [← sqrtDegMatrix_mulVec_harmLapMatrix G hdeg, h, Matrix.mulVec_smul],
    fun h ↦ ?_⟩
  have h' := congrArg (G.invSqrtDegMatrix *ᵥ ·) h
  rwa [← sqrtDegMatrix_mulVec_harmLapMatrix G hdeg, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at h'

/-- Inverse eigenvector correspondence: when every vertex of `G` has positive degree, `y` satisfies
`ℒ(G) y = μ • y` if and only if `D^{-1/2} y` satisfies `Δ_G (D^{-1/2} y) = μ • (D^{-1/2} y)`. -/
theorem normLapMatrix_mulVec_eq_smul_iff (hdeg : ∀ v : V, 0 < G.degree v) (y : V → ℝ) (μ : ℝ) :
    G.normLapMatrix *ᵥ y = μ • y ↔
      harmLapMatrix G *ᵥ (G.invSqrtDegMatrix *ᵥ y) = μ • (G.invSqrtDegMatrix *ᵥ y) := by
  have hy : G.sqrtDegMatrix *ᵥ (G.invSqrtDegMatrix *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, Matrix.one_mulVec]
  rw [harmLapMatrix_mulVec_eq_smul_iff G hdeg, hy]

/-- When every vertex of `G` has positive degree, `μ` admits a nonzero eigenvector for
`harmLapMatrix G` if and only if `μ` admits a nonzero eigenvector for `G.normLapMatrix`. -/
theorem exists_harmLapMatrix_eigenvector_iff_exists_normLapMatrix (hdeg : ∀ v : V, 0 < G.degree v)
    (μ : ℝ) :
    (∃ f : V → ℝ, f ≠ 0 ∧ harmLapMatrix G *ᵥ f = μ • f) ↔
      ∃ y : V → ℝ, y ≠ 0 ∧ G.normLapMatrix *ᵥ y = μ • y := by
  constructor
  · rintro ⟨f, hf0, hf⟩
    refine ⟨G.sqrtDegMatrix *ᵥ f, fun hy0 ↦ hf0 ?_,
      (harmLapMatrix_mulVec_eq_smul_iff G hdeg f μ).mp hf⟩
    have h' := congrArg (G.invSqrtDegMatrix *ᵥ ·) hy0
    rwa [Matrix.mulVec_mulVec, G.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h'
  · rintro ⟨y, hy0, hy⟩
    refine ⟨G.invSqrtDegMatrix *ᵥ y, fun hf0 ↦ hy0 ?_,
      (normLapMatrix_mulVec_eq_smul_iff G hdeg y μ).mp hy⟩
    have h' := congrArg (G.sqrtDegMatrix *ᵥ ·) hf0
    rwa [Matrix.mulVec_mulVec, G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h'

/-- When every vertex of `G` has positive degree, the `μ`-eigenspaces of `harmLapMatrix G` and
`G.normLapMatrix` have equal dimension over `ℝ`. -/
theorem finrank_eigenspace_harmLapMatrix_eq (hdeg : ∀ v : V, 0 < G.degree v) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (harmLapMatrix G).toLin' μ) =
      Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toLin' μ) := by
  let e : Module.End.eigenspace (harmLapMatrix G).toLin' μ ≃ₗ[ℝ]
      Module.End.eigenspace G.normLapMatrix.toLin' μ :=
    { toFun := fun f ↦ ⟨G.sqrtDegMatrix *ᵥ f.1, by
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
        exact (harmLapMatrix_mulVec_eq_smul_iff G hdeg f.1 μ).mp
          ((Matrix.toLin'_apply _ _).symm.trans (Module.End.mem_eigenspace_iff.mp f.2))⟩
      invFun := fun y ↦ ⟨G.invSqrtDegMatrix *ᵥ y.1, by
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
        exact (normLapMatrix_mulVec_eq_smul_iff G hdeg y.1 μ).mp
          ((Matrix.toLin'_apply _ _).symm.trans (Module.End.mem_eigenspace_iff.mp y.2))⟩
      map_add' := fun _ _ ↦ by ext; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext; simp [mul_left_comm]
      left_inv := fun f ↦ Subtype.ext (by
        dsimp only
        rw [Matrix.mulVec_mulVec, G.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg,
          Matrix.one_mulVec])
      right_inv := fun y ↦ Subtype.ext (by
        dsimp only
        rw [Matrix.mulVec_mulVec, G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg,
          Matrix.one_mulVec]) }
  exact e.finrank_eq

end Similarity

/-! ### 3. Ordered Common Eigenvalues `harmLapEigenvalue` and Connected-Graph Spectrum -/

section ConnectedDegree

variable {V : Type*} [Fintype V] [Nontrivial V]

/-- Every vertex of a connected finite simple graph on a nontrivial vertex type has positive
degree. -/
theorem connected_degree_pos {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (v : V) : 0 < G.degree v :=
  hconn.preconnected.degree_pos_of_nontrivial v

end ConnectedDegree

section OrderedSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Increasingly ordered eigenvalues `μ₀ ≤ μ₁ ≤ ⋯ ≤ μ_{|V|-1}` of `G.normLapMatrix` (and, when
every vertex has positive degree, the common eigenvalues of `G.harmLapMatrix` and
`G.normLapMatrix`), obtained by reversing Mathlib's decreasing enumeration `eigenvalues₀`. -/
noncomputable def harmLapEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) : ℝ :=
  G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.rev i)

/-- Definitional expansion of `harmLapEigenvalue`. -/
theorem harmLapEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    harmLapEigenvalue G i = G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.rev i) :=
  rfl

/-- Exact duality `μᵢ(Δ_G) = 1 - λᵢ(M_G)` between the increasingly ordered normalized Laplacian
eigenvalues and the decreasingly ordered normalized adjacency eigenvalues. -/
theorem harmLapEigenvalue_eq_one_sub_normAdjEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    harmLapEigenvalue G i = 1 - G.normAdjEigenvalue i := by
  rw [harmLapEigenvalue_def, G.normAdjEigenvalue_eq_one_sub_normLapMatrix]
  ring

/-- The eigenvalue enumeration `harmLapEigenvalue G` is nondecreasing (`Monotone`). -/
theorem harmLapEigenvalue_monotone (G : SimpleGraph V) [DecidableRel G.Adj] :
    Monotone (harmLapEigenvalue G) := fun _ _ hij ↦
  G.isHermitian_normLapMatrix.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every ordered eigenvalue `harmLapEigenvalue G i` is nonnegative. -/
theorem harmLapEigenvalue_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    0 ≤ harmLapEigenvalue G i :=
  G.eigenvalues₀_normLapMatrix_nonneg (Fin.rev i)

/-- Every ordered eigenvalue `harmLapEigenvalue G i` is at most `2`. -/
theorem harmLapEigenvalue_le_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    harmLapEigenvalue G i ≤ 2 :=
  G.eigenvalues₀_normLapMatrix_le_two (Fin.rev i)

/-- On any nonempty finite simple graph, the smallest eigenvalue `μ₀` equals `0`. -/
theorem harmLapEigenvalue_zero_eq_zero [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    harmLapEigenvalue G ⟨0, Fintype.card_pos⟩ = 0 := by
  rw [harmLapEigenvalue_eq_one_sub_normAdjEigenvalue, G.normAdjEigenvalue_zero_eq_one, sub_self]

/-- A real number `μ` admits a nonzero eigenvector for `G.normLapMatrix` if and only if `μ` appears
in `harmLapEigenvalue G`. -/
theorem exists_normLapMatrix_eigenvector_iff_exists_harmLapEigenvalue (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    (∃ y : V → ℝ, y ≠ 0 ∧ G.normLapMatrix *ᵥ y = μ • y) ↔
      ∃ i : Fin (Fintype.card V), harmLapEigenvalue G i = μ := by
  let hL := G.isHermitian_normLapMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b := hL.eigenvectorBasis
  constructor
  · rintro ⟨y, hy0, hy⟩
    let yL : EuclideanSpace ℝ V := WithLp.toLp 2 y
    have hrepr_ne : b.repr yL ≠ 0 := fun h0 ↦ hy0 <| by
      have hyL0 : yL = 0 := b.repr.map_eq_zero_iff.mp h0
      exact (WithLp.ofLp_eq_zero 2).mpr hyL0
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ((WithLp.ofLp_eq_zero 2).ne.mpr hrepr_ne)
    have h1 : (⇑(b j) : V → ℝ) ⬝ᵥ (G.normLapMatrix *ᵥ y) = μ * b.repr yL j := by
      rw [hy, dotProduct_smul, smul_eq_mul, b.repr_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have h2 : (⇑(b j) : V → ℝ) ⬝ᵥ (G.normLapMatrix *ᵥ y) = hL.eigenvalues j * b.repr yL j := by
      rw [← G.isSymm_normLapMatrix.dotProduct_mulVec_comm, hL.mulVec_eigenvectorBasis j,
        dotProduct_smul, smul_eq_mul, b.repr_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have heig : hL.eigenvalues j = μ := mul_right_cancel₀ hj (h2.symm.trans h1)
    refine ⟨Fin.rev (e.symm j), ?_⟩
    rw [harmLapEigenvalue_def, Fin.rev_rev, ← hL.eigenvalues_apply_equivOfCardEq,
      Equiv.apply_symm_apply, heig]
  · rintro ⟨i, rfl⟩
    let j : V := e (Fin.rev i)
    refine ⟨⇑(b j), (WithLp.ofLp_eq_zero 2).ne.mpr (b.orthonormal.ne_zero j), ?_⟩
    rw [hL.mulVec_eigenvectorBasis j, hL.eigenvalues_apply_equivOfCardEq, harmLapEigenvalue_def]

/-- When every vertex of `G` has positive degree, `μ` admits a nonzero eigenvector for
`harmLapMatrix G` if and only if `μ` appears in `harmLapEigenvalue G`. -/
theorem exists_harmLapMatrix_eigenvector_iff_exists_harmLapEigenvalue (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (μ : ℝ) :
    (∃ f : V → ℝ, f ≠ 0 ∧ harmLapMatrix G *ᵥ f = μ • f) ↔
      ∃ i : Fin (Fintype.card V), harmLapEigenvalue G i = μ :=
  (exists_harmLapMatrix_eigenvector_iff_exists_normLapMatrix G hdeg μ).trans
    (exists_normLapMatrix_eigenvector_iff_exists_harmLapEigenvalue G μ)

/-- The number of indices `i` with `harmLapEigenvalue G i = μ` equals the geometric multiplicity of
`μ` for `G.normLapMatrix`. -/
theorem card_filter_harmLapEigenvalue_eq (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ harmLapEigenvalue G i = μ).card =
      Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toLin' μ) := by
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin G.normLapMatrix
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normLapMatrix
  have hcard := hT.card_filter_eigenvalues_eq (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) μ
  let e : Module.End.eigenspace T μ ≃ₗ[ℝ] Module.End.eigenspace G.normLapMatrix.toLin' μ :=
    { toFun := fun x ↦ ⟨x.1.ofLp, by
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
        simpa [T, Matrix.toLpLin_apply] using
          congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp x.2)⟩
      invFun := fun y ↦ ⟨WithLp.toLp 2 y.1, by
        rw [Module.End.mem_eigenspace_iff]
        apply WithLp.ofLp_injective 2
        simpa [T, Matrix.toLpLin_apply] using
          (Matrix.toLin'_apply _ _).symm.trans (Module.End.mem_eigenspace_iff.mp y.2)⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hrev :
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ harmLapEigenvalue G i = μ).card =
        (Finset.univ.filter fun k : Fin (Fintype.card V) ↦
          G.isHermitian_normLapMatrix.eigenvalues₀ k = μ).card := by
    refine Finset.card_equiv Fin.revPerm fun i ↦ ?_
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [harmLapEigenvalue_def]
  rw [hrev, ← e.finrank_eq, ← hcard]
  rfl

/-- Unconditional equality between algebraic and geometric multiplicity of every real eigenvalue of
`G.normLapMatrix`. -/
theorem rootMultiplicity_charpoly_normLapMatrix_eq_finrank_eigenspace (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    G.normLapMatrix.charpoly.rootMultiplicity μ =
      Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toLin' μ) := by
  rw [← card_filter_harmLapEigenvalue_eq G μ, ← Polynomial.count_roots,
    G.isHermitian_normLapMatrix.roots_charpoly_eq_eigenvalues₀]
  have hrev :
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ harmLapEigenvalue G i = μ).card =
        (Finset.univ.filter fun k : Fin (Fintype.card V) ↦
          G.isHermitian_normLapMatrix.eigenvalues₀ k = μ).card := by
    refine Finset.card_equiv Fin.revPerm fun i ↦ ?_
    rw [Finset.mem_filter, Finset.mem_filter]
    simp [harmLapEigenvalue_def]
  rw [hrev, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
    Finset.card_def, Finset.filter_val]
  congr 1
  refine Multiset.filter_congr fun k _ ↦ ?_
  simp [eq_comm]

/-- When every vertex of `G` has positive degree, the algebraic multiplicity of `μ` as a root of
`(harmLapMatrix G).charpoly` equals the dimension of its `μ`-eigenspace. -/
theorem rootMultiplicity_charpoly_harmLapMatrix_eq_finrank_eigenspace (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (μ : ℝ) :
    (harmLapMatrix G).charpoly.rootMultiplicity μ =
      Module.finrank ℝ (Module.End.eigenspace (harmLapMatrix G).toLin' μ) := by
  rw [charpoly_harmLapMatrix_eq_normLapMatrix G hdeg,
    rootMultiplicity_charpoly_normLapMatrix_eq_finrank_eigenspace G μ,
    finrank_eigenspace_harmLapMatrix_eq G hdeg μ]

/-- On a graph where every vertex has positive degree, `f` is a `2`-eigenvector of
`harmLapMatrix G` if and only if `f` alternates in sign across every edge (`f v = -f u`). -/
theorem harmLapMatrix_mulVec_eq_two_smul_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) :
    harmLapMatrix G *ᵥ f = (2 : ℝ) • f ↔ ∀ u v : V, G.Adj u v → f v = -f u := by
  constructor
  · intro hf
    have hwalk : f + G.normWalkMatrix *ᵥ f = 0 := by
      ext u
      have hu := congrFun hf u
      rw [harmLapMatrix_eq_one_sub_normWalkMatrix G hdeg, Matrix.sub_mulVec, Matrix.one_mulVec]
        at hu
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply] at hu ⊢
      linarith
    have hinner : G.degInner f (f + G.normWalkMatrix *ᵥ f) = 0 := by
      rw [hwalk, G.degInner_zero_right]
    rw [G.degInner_add_normWalkMatrix] at hinner
    intro u v hadj
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ by
      cases e using Sym2.ind with | _ a b => exact sq_nonneg _).mp hinner s(u, v)
      (G.mem_edgeFinset.mpr hadj)
    simp only [Sym2.lift_mk, sq_eq_zero_iff] at h0
    linarith
  · intro hedge
    ext u
    rw [harmLapMatrix_mulVec_apply]
    have hsum : ∑ v ∈ G.neighborFinset u, (f u - f v) = (G.degree u : ℝ) * (2 * f u) := by
      calc ∑ v ∈ G.neighborFinset u, (f u - f v)
          = ∑ _v ∈ G.neighborFinset u, (2 * f u) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            rw [hedge u v ((G.mem_neighborFinset u v).mp hv)]
            ring
        _ = (G.degree u : ℝ) * (2 * f u) := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (hdeg u).ne')]
    simp [two_mul]

/-- On any connected finite simple graph, the smallest eigenvalue `μ₀` equals `0`. -/
theorem connected_harmLapEigenvalue_zero_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) :
    harmLapEigenvalue G ⟨0, Fintype.card_pos_iff.mpr hconn.nonempty⟩ = 0 := by
  have : Nonempty V := hconn.nonempty
  exact harmLapEigenvalue_zero_eq_zero G

section ConnectedNontrivial

variable [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a connected finite simple graph with `[Nontrivial V]`, the second-smallest eigenvalue `μ₁`
is strictly positive (`0 < μ₁`). -/
theorem connected_harmLapEigenvalue_one_pos (hconn : G.Connected) :
    0 < harmLapEigenvalue G ⟨1, Fintype.one_lt_card⟩ := by
  rw [harmLapEigenvalue_eq_one_sub_normAdjEigenvalue]
  linarith [hconn.normAdjEigenvalue_one_lt_one Fintype.one_lt_card]

/-- On a connected finite simple graph with `[Nontrivial V]`, the largest eigenvalue `μ_{n-1}`
equals `2` if and only if `G` is bipartite. -/
theorem connected_harmLapEigenvalue_last_eq_two_iff_isBipartite (hconn : G.Connected) :
    harmLapEigenvalue G ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 2 ↔
      G.IsBipartite := by
  rw [harmLapEigenvalue_eq_one_sub_normAdjEigenvalue,
    ← hconn.normAdjEigenvalue_last_eq_neg_one_iff Fintype.one_lt_card]
  constructor <;> intro h <;> linarith

/-- On any connected finite simple graph with `[Nontrivial V]`, the `2`-eigenspace of
`harmLapMatrix G` has dimension at most `1`. -/
theorem connected_finrank_eigenspace_harmLapMatrix_two_le_one (hconn : G.Connected) :
    Module.finrank ℝ (Module.End.eigenspace (harmLapMatrix G).toLin' 2) ≤ 1 := by
  let v₀ : V := hconn.nonempty.some
  let evalAt : Module.End.eigenspace (harmLapMatrix G).toLin' 2 →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x.1 v₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective evalAt := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hx_eig : harmLapMatrix G *ᵥ x.1 = (2 : ℝ) • x.1 :=
      (Matrix.toLin'_apply _ _).symm.trans (Module.End.mem_eigenspace_iff.mp x.2)
    have hedge :=
      (harmLapMatrix_mulVec_eq_two_smul_iff G (connected_degree_pos hconn) x.1).mp hx_eig
    have hwalk : ∀ {a b : V}, G.Walk a b → x.1 a = 0 → x.1 b = 0 := @fun a b w ↦ by
      induction w with
      | nil => exact id
      | cons hadj _ ih => exact fun ha ↦ ih (by rw [hedge _ _ hadj, ha, neg_zero])
    ext v
    obtain ⟨p⟩ := hconn v₀ v
    exact hwalk p (LinearMap.mem_ker.mp hx)
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (Module.finrank_self ℝ).le

/-- On a connected finite simple graph with `[Nontrivial V]`, `2` has geometric multiplicity `1`
for `harmLapMatrix G` if and only if `G` is bipartite. -/
theorem connected_finrank_eigenspace_harmLapMatrix_two_eq_one_iff_isBipartite
    (hconn : G.Connected) :
    Module.finrank ℝ (Module.End.eigenspace (harmLapMatrix G).toLin' 2) = 1 ↔ G.IsBipartite := by
  have hle := connected_finrank_eigenspace_harmLapMatrix_two_le_one hconn
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  rw [← connected_harmLapEigenvalue_last_eq_two_iff_isBipartite hconn]
  constructor
  · intro hfin
    have hne : (Module.End.eigenspace (harmLapMatrix G).toLin' 2 : Submodule ℝ (V → ℝ)) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hfin
      exact zero_ne_one hfin
    obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hf_eig : harmLapMatrix G *ᵥ f = (2 : ℝ) • f :=
      (Matrix.toLin'_apply _ _).symm.trans (Module.End.mem_eigenspace_iff.mp hf_mem)
    obtain ⟨i, hi⟩ :=
      (exists_harmLapMatrix_eigenvector_iff_exists_harmLapEigenvalue G
        (connected_degree_pos hconn) 2).mp ⟨f, hf_ne, hf_eig⟩
    have hilast : i ≤ last := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt)
    exact le_antisymm (harmLapEigenvalue_le_two G last)
      (hi ▸ harmLapEigenvalue_monotone G hilast)
  · intro hlast
    obtain ⟨f, hf_ne, hf_eig⟩ :=
      (exists_harmLapMatrix_eigenvector_iff_exists_harmLapEigenvalue G
        (connected_degree_pos hconn) 2).mpr ⟨last, hlast⟩
    have hf_mem : f ∈ Module.End.eigenspace (harmLapMatrix G).toLin' 2 := by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact hf_eig
    have hne0 : Module.finrank ℝ (Module.End.eigenspace (harmLapMatrix G).toLin' 2) ≠ 0 := by
      intro h0
      have hbot : Module.End.eigenspace (harmLapMatrix G).toLin' 2 = ⊥ :=
        Submodule.finrank_eq_zero.mp h0
      rw [hbot, Submodule.mem_bot] at hf_mem
      exact hf_ne hf_mem
    omega

/-- On a connected finite simple graph with `[Nontrivial V]`, `2` has geometric multiplicity `1`
for `G.normLapMatrix` if and only if `G` is bipartite. -/
theorem connected_finrank_eigenspace_normLapMatrix_two_eq_one_iff_isBipartite
    (hconn : G.Connected) :
    Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toLin' 2) = 1 ↔ G.IsBipartite := by
  rw [← finrank_eigenspace_harmLapMatrix_eq G (connected_degree_pos hconn) 2,
    connected_finrank_eigenspace_harmLapMatrix_two_eq_one_iff_isBipartite hconn]

/-- On a connected finite simple graph with `[Nontrivial V]`, `2` is a simple root of the
characteristic polynomial of `harmLapMatrix G` if and only if `G` is bipartite. -/
theorem connected_rootMultiplicity_harmLapMatrix_two_eq_one_iff_isBipartite (hconn : G.Connected) :
    (harmLapMatrix G).charpoly.rootMultiplicity 2 = 1 ↔ G.IsBipartite := by
  rw [rootMultiplicity_charpoly_harmLapMatrix_eq_finrank_eigenspace G
        (connected_degree_pos hconn) 2,
    connected_finrank_eigenspace_harmLapMatrix_two_eq_one_iff_isBipartite hconn]

/-- On any connected finite simple graph with `[Nontrivial V]`, the penultimate eigenvalue
`μ_{n-2}` is strictly less than `2` (even when `G` is bipartite). -/
theorem connected_harmLapEigenvalue_penultimate_lt_two (hconn : G.Connected) :
    harmLapEigenvalue G
      ⟨Fintype.card V - 2, Nat.sub_lt_of_pos_le (by omega) Fintype.one_lt_card⟩ < 2 := by
  let pen : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 2, Nat.sub_lt_of_pos_le (by omega) Fintype.one_lt_card⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  refine (harmLapEigenvalue_le_two G pen).lt_of_ne fun hpen ↦ ?_
  have hlast : harmLapEigenvalue G last = 2 := by
    have hle : pen ≤ last := Fin.mk_le_mk.mpr (by omega)
    exact le_antisymm (harmLapEigenvalue_le_two G last) (hpen ▸ harmLapEigenvalue_monotone G hle)
  have hne : pen ≠ last := fun h ↦ by
    have hv : pen.val = last.val := Fin.ext_iff.mp h
    have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    change Fintype.card V - 2 = Fintype.card V - 1 at hv
    omega
  have hsub : ({pen, last} : Finset (Fin (Fintype.card V))) ⊆
      Finset.univ.filter fun i ↦ harmLapEigenvalue G i = 2 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpen⟩
    · rw [Finset.mem_singleton.mp hi']
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast⟩
  have hcard2 : 2 ≤ (Finset.univ.filter fun i ↦ harmLapEigenvalue G i = 2).card :=
    (Finset.card_pair hne) ▸ Finset.card_le_card hsub
  have hle1 : (Finset.univ.filter fun i ↦ harmLapEigenvalue G i = 2).card ≤ 1 := by
    rw [card_filter_harmLapEigenvalue_eq G 2,
      ← finrank_eigenspace_harmLapMatrix_eq G (connected_degree_pos hconn) 2]
    exact connected_finrank_eigenspace_harmLapMatrix_two_le_one hconn
  omega

/-- Complete spectral characterization of the harmonic graph Laplacian `harmLapMatrix G` and
normalized graph Laplacian `G.normLapMatrix` on a connected nontrivial finite simple graph:
`harmLapMatrix G` and `G.normLapMatrix` are similar with identical characteristic polynomial and
common eigenvalues `0 = μ₀ < μ₁ ≤ ⋯ ≤ μ_{n-1} ≤ 2`, and `μ_{n-1} = 2` is a simple eigenvalue if and
only if `G` is bipartite. -/
theorem harmLapMatrix_similar_and_spectrum (hconn : G.Connected) :
    (∃ P : (Matrix V V ℝ)ˣ,
        (P : Matrix V V ℝ) * harmLapMatrix G * (↑(P⁻¹) : Matrix V V ℝ) = G.normLapMatrix) ∧
      (harmLapMatrix G).charpoly = G.normLapMatrix.charpoly ∧
      (∀ μ : ℝ,
        (∃ f : V → ℝ, f ≠ 0 ∧ harmLapMatrix G *ᵥ f = μ • f) ↔
          ∃ y : V → ℝ, y ≠ 0 ∧ G.normLapMatrix *ᵥ y = μ • y) ∧
      (∀ μ : ℝ,
        (∃ f : V → ℝ, f ≠ 0 ∧ harmLapMatrix G *ᵥ f = μ • f) ↔
          ∃ i : Fin (Fintype.card V), harmLapEigenvalue G i = μ) ∧
      harmLapEigenvalue G ⟨0, Fintype.card_pos⟩ = 0 ∧
      0 < harmLapEigenvalue G ⟨1, Fintype.one_lt_card⟩ ∧
      Monotone (harmLapEigenvalue G) ∧
      (∀ i : Fin (Fintype.card V), harmLapEigenvalue G i ≤ 2) ∧
      ((harmLapEigenvalue G ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 2 ∧
          Module.finrank ℝ (Module.End.eigenspace (harmLapMatrix G).toLin' 2) = 1) ↔
        G.IsBipartite) :=
  ⟨exists_units_conj_harmLapMatrix_eq_normLapMatrix G (connected_degree_pos hconn),
    charpoly_harmLapMatrix_eq_normLapMatrix G (connected_degree_pos hconn),
    exists_harmLapMatrix_eigenvector_iff_exists_normLapMatrix G (connected_degree_pos hconn),
    exists_harmLapMatrix_eigenvector_iff_exists_harmLapEigenvalue G (connected_degree_pos hconn),
    connected_harmLapEigenvalue_zero_eq_zero hconn,
    connected_harmLapEigenvalue_one_pos hconn,
    harmLapEigenvalue_monotone G,
    harmLapEigenvalue_le_two G,
    ⟨fun h ↦ (connected_harmLapEigenvalue_last_eq_two_iff_isBipartite hconn).mp h.1, fun hbip ↦
      ⟨(connected_harmLapEigenvalue_last_eq_two_iff_isBipartite hconn).mpr hbip,
        (connected_finrank_eigenspace_harmLapMatrix_two_eq_one_iff_isBipartite hconn).mpr
          hbip⟩⟩⟩

end ConnectedNontrivial

end OrderedSpectrum

/-! ### 4. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- On the complete graph `K₄ = (⊤ : SimpleGraph (Fin 4))`, the vector `![1, -1, 0, 0]` is an
eigenvector of `harmLapMatrix` with eigenvalue `4 / 3`. -/
theorem harmLapMatrix_top_fin_four_mulVec_pair :
    harmLapMatrix (⊤ : SimpleGraph (Fin 4)) *ᵥ ![(1 : ℝ), -1, 0, 0] =
      (4 / 3 : ℝ) • ![(1 : ℝ), -1, 0, 0] := by
  have hdeg : ∀ j : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree j = 3 :=
    fun j ↦ IsRegularOfDegree.top.degree_eq j
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases i <;> simp [hdeg] <;> norm_num

/-- Non-bipartite connected witness on `Fin 4`: `K₄` is connected and not bipartite, `4 / 3` lies
in `harmLapEigenvalue`, and its largest harmonic Laplacian eigenvalue is strictly less than `2`. -/
theorem top_fin_four_connected_not_isBipartite_and_spectrum :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsBipartite ∧
      (∃ i : Fin (Fintype.card (Fin 4)),
        harmLapEigenvalue (⊤ : SimpleGraph (Fin 4)) i = 4 / 3) ∧
      harmLapEigenvalue (⊤ : SimpleGraph (Fin 4))
        ⟨Fintype.card (Fin 4) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 2 := by
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected := connected_top
  have hnbip : ¬ (⊤ : SimpleGraph (Fin 4)).IsBipartite := by
    rintro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid (by decide)
    have h02 : c 0 ≠ c 2 := c.valid (by decide)
    have h12 : c 1 ≠ c 2 := c.valid (by decide)
    have hc : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    rcases hc (c 0) with h0 | h0 <;> rcases hc (c 1) with h1 | h1 <;>
      rcases hc (c 2) with h2 | h2 <;> simp_all
  have heig : ∃ i : Fin (Fintype.card (Fin 4)),
      harmLapEigenvalue (⊤ : SimpleGraph (Fin 4)) i = 4 / 3 := by
    refine (exists_harmLapMatrix_eigenvector_iff_exists_harmLapEigenvalue
      (⊤ : SimpleGraph (Fin 4)) (connected_degree_pos hconn) (4 / 3)).mp
      ⟨![(1 : ℝ), -1, 0, 0], ?_, harmLapMatrix_top_fin_four_mulVec_pair⟩
    intro h0
    have h00 := congrFun h0 0
    simp at h00
  have hlt2 : harmLapEigenvalue (⊤ : SimpleGraph (Fin 4))
      ⟨Fintype.card (Fin 4) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ < 2 :=
    (harmLapEigenvalue_le_two (⊤ : SimpleGraph (Fin 4)) _).lt_of_ne
      (mt (connected_harmLapEigenvalue_last_eq_two_iff_isBipartite hconn).mp hnbip)
  exact ⟨hconn, hnbip, heig, hlt2⟩

/-- The 3-vertex star (path) graph `K_{1,2}` on `Fin 3`, with hub `0` adjacent to leaves `1` and
`2`. -/
def starFinThree : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h0 ↦ h0.2 h0.1) (fun h0 ↦ h0.2 h0.1)⟩

/-- Decidability of adjacency in `starFinThree`. -/
instance instDecidableRelStarFinThreeAdj : DecidableRel starFinThree.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)))

private lemma degree_starFinThree :
    starFinThree.degree 0 = 2 ∧ starFinThree.degree 1 = 1 ∧ starFinThree.degree 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [← card_neighborFinset_eq_degree]
    decide

/-- On the non-regular star graph `starFinThree`, `harmLapMatrix` is not symmetric
(`Δ_G 0 1 = -1/2` whereas `Δ_G 1 0 = -1`), separating `harmLapMatrix` from `normLapMatrix`. -/
theorem starFinThree_not_isSymm_harmLapMatrix : ¬ (harmLapMatrix starFinThree).IsSymm := by
  intro hsymm
  have h01 : harmLapMatrix starFinThree 0 1 = -(2 : ℝ)⁻¹ := by
    rw [harmLapMatrix_apply_of_adj starFinThree (by decide : starFinThree.Adj 0 1),
      degree_starFinThree.1]
    norm_num
  have h10 : harmLapMatrix starFinThree 1 0 = -1 := by
    rw [harmLapMatrix_apply_of_adj starFinThree (by decide : starFinThree.Adj 1 0),
      degree_starFinThree.2.1]
    norm_num
  have heq : harmLapMatrix starFinThree 1 0 = harmLapMatrix starFinThree 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm.eq 0) 1
  linarith

/-- Connected bipartite witness on `Fin 3`: `starFinThree` is connected and bipartite,
`![1, -1, -1]` is a `2`-eigenvector of `harmLapMatrix starFinThree`, and `2` is attained as the
largest harmonic Laplacian eigenvalue with geometric and algebraic multiplicity `1`. -/
theorem starFinThree_connected_isBipartite_and_spectrum :
    starFinThree.Connected ∧
      starFinThree.IsBipartite ∧
      harmLapMatrix starFinThree *ᵥ ![(1 : ℝ), -1, -1] = (2 : ℝ) • ![(1 : ℝ), -1, -1] ∧
      harmLapEigenvalue starFinThree
        ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 2 ∧
      Module.finrank ℝ (Module.End.eigenspace (harmLapMatrix starFinThree).toLin' 2) = 1 ∧
      (harmLapMatrix starFinThree).charpoly.rootMultiplicity 2 = 1 := by
  have hconn : starFinThree.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w : Fin 3, starFinThree.Reachable 0 w := fun w ↦ by
      fin_cases w
      · exact Reachable.refl 0
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
    exact (h0 u).symm.trans (h0 v)
  have hbip : starFinThree.IsBipartite := by
    refine ⟨Coloring.mk (fun v : Fin 3 ↦ if v = 0 then (0 : Fin 2) else 1) ?_⟩
    intro u v hadj
    fin_cases u <;> fin_cases v <;> simp_all [starFinThree]
  have hevec : harmLapMatrix starFinThree *ᵥ ![(1 : ℝ), -1, -1] =
      (2 : ℝ) • ![(1 : ℝ), -1, -1] := by
    rw [harmLapMatrix_mulVec_eq_two_smul_iff starFinThree (connected_degree_pos hconn)]
    intro u v hadj
    fin_cases u <;> fin_cases v <;> simp_all [starFinThree]
  exact ⟨hconn, hbip, hevec,
    (connected_harmLapEigenvalue_last_eq_two_iff_isBipartite hconn).mpr hbip,
    (connected_finrank_eigenspace_harmLapMatrix_two_eq_one_iff_isBipartite hconn).mpr hbip,
    (connected_rootMultiplicity_harmLapMatrix_two_eq_one_iff_isBipartite hconn).mpr hbip⟩

end Witnesses

end Papers.arxiv_2312_09116
