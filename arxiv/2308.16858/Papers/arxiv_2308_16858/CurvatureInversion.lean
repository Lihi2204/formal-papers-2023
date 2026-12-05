module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Emilie Chouzenoux,
   Giorgia Franchini, Salla Latva-Aijo, Dominik Narnhofer, Jean-Christophe Pesquet, Sebastian J.
   Scott, Mahsa Yousefi, "Majorization-Minimization for sparse SVMs", arXiv:2308.16858 (v1),
   https://arxiv.org/abs/2308.16858. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2308_16858.ProblemFormulation

/-!
# Full and Thin QR Spectral Inversion of Majorant Curvature Matrices

This module formalizes the isotropic Loewner majorization of diagonal-plus-Gram curvature matrices
and their full-QR and thin-QR spectral decompositions and matrix inversions from Section 4.2.1
(including Remark 2) of Benfenati et al., *Majorization-Minimization for sparse SVMs*
(`arXiv:2308.16858v1`), verified under standard Lean axioms.

## Main declarations

- **Diagonal-plus-Gram & isotropic curvature matrices**: `diagGramMatrix`, `sigmaMaxDiag`,
  `isoGramMatrix`, `diagGramMatrix_le_isoGramMatrix`, `posDef_diagGramMatrix`,
  `isUnit_diagGramMatrix`, `posDef_isoGramMatrix`, `isUnit_isoGramMatrix`.
- **Full QR spectral decomposition & inversion**: `isSymm_mul_transpose`,
  `posSemidef_mul_transpose`,
  `isHermitian_mul_transpose`, `mul_transpose_eq_eigenvectorUnitary`,
  `nonneg_of_mul_transpose_eq_spectral`, `isoGramMatrix_eq_qr`,
  `isoGramMatrix_eq_qr_spectral_unmerged`, `isoGramMatrix_eq_spectral`,
  `inv_isoGramMatrix_eq_spectral`, `inv_isoGramMatrix_mulVec_eq_spectral`,
  `exists_qr_spectral_inv`, `exists_qr_spectral_inv_designMatrix`.
- **Thin QR $K \times K$ spectral decomposition & inversion**: `isUnitaryCols_mul_unitary`,
  `isoGramMatrix_eq_thin_spectral`, `inv_isoGramMatrix_eq_thin_spectral`,
  `inv_isoGramMatrix_mulVec_eq_thin_spectral`, `exists_thin_qr_spectral_inv`,
  `exists_thin_qr_spectral_inv_designMatrix`, `exists_thin_qr_spectral_inv_designMatrix_of_lt`.

## Source correspondence

- Section 4.2.1, Eqs. (29)–(30): `diagGramMatrix`, `sigmaMaxDiag`, `le_sigmaMaxDiag`,
  `pos_sigmaMaxDiag_of_last_pos`, `le_sigmaMaxDiag_snoc_castSucc`, `le_sigmaMaxDiag_snoc_last`,
  `pos_sigmaMaxDiag_snoc`, `isoGramMatrix`, `diagGramMatrix_le_isoGramMatrix`,
  `dotProduct_diagGramMatrix_mulVec_le_isoGramMatrix`, `posDef_diagGramMatrix`,
  `isUnit_diagGramMatrix`, `posDef_isoGramMatrix`, `isUnit_isoGramMatrix`.
- Section 4.2.1, Eqs. (31)–(34): `isoGramMatrix_eq_qr`, `isSymm_mul_transpose`,
  `posSemidef_mul_transpose`,
  `isHermitian_mul_transpose`, `mul_transpose_eq_eigenvectorUnitary`,
  `eigenvalues_mul_transpose_nonneg`, `nonneg_of_mul_transpose_eq_spectral`,
  `isoGramMatrix_eq_qr_spectral_unmerged`, `isoGramMatrix_eq_spectral`,
  `two_mul_eigenvalue_add_pos`, `inv_isoGramMatrix_eq_spectral`,
  `inv_isoGramMatrix_mulVec_eq_spectral`, `exists_qr_spectral_inv`,
  `exists_qr_spectral_inv_designMatrix`.
- Section 4.2.1, Remark 2: `isUnitaryCols_mul_unitary`, `isoGramMatrix_eq_thin_spectral`,
  `inv_isoGramMatrix_eq_thin_spectral`, `inv_isoGramMatrix_mulVec_eq_thin_spectral`,
  `exists_thin_qr_spectral_inv`, `exists_thin_qr_spectral_inv_designMatrix`,
  `exists_thin_qr_spectral_inv_designMatrix_of_lt`.
-/

public section

open Matrix
open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2308_16858

/-! ### 1. Diagonal-Plus-Gram Curvature Matrices and Loewner Majorization -/

section LoewnerMajorization

/-- Diagonal-plus-Gram curvature matrix `(2 : ℝ) • (Lᵀ * L) + Matrix.diagonal d` on
`Fin (M + 1) × Fin (M + 1)`. -/
noncomputable def diagGramMatrix {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ)
    (d : Fin (M + 1) → ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  (2 : ℝ) • (Lᵀ * L) + Matrix.diagonal d

/-- Definitional unfolding of `diagGramMatrix`. -/
theorem diagGramMatrix_def {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ)
    (d : Fin (M + 1) → ℝ) :
    diagGramMatrix L d = (2 : ℝ) • (Lᵀ * L) + Matrix.diagonal d := by rfl

/-- Every diagonal-plus-Gram curvature matrix `diagGramMatrix L d` is symmetric. -/
theorem isSymm_diagGramMatrix {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ)
    (d : Fin (M + 1) → ℝ) :
    (diagGramMatrix L d).IsSymm := by
  rw [diagGramMatrix_def, Matrix.IsSymm, transpose_add, transpose_smul, transpose_mul,
    transpose_transpose, diagonal_transpose]

/-- Every diagonal-plus-Gram curvature matrix `diagGramMatrix L d` is Hermitian over `ℝ`. -/
theorem isHermitian_diagGramMatrix {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ)
    (d : Fin (M + 1) → ℝ) :
    (diagGramMatrix L d).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact isSymm_diagGramMatrix L d

private lemma posSemidef_two_smul_transpose_mul_self {K M : ℕ}
    (L : Matrix (Fin K) (Fin (M + 1)) ℝ) :
    ((2 : ℝ) • (Lᵀ * L)).PosSemidef := by
  have hgram : (Lᵀ * L).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self L
  exact hgram.smul (by norm_num : (0 : ℝ) ≤ 2)

/-- When all diagonal entries `d j` are nonnegative, `diagGramMatrix L d` is positive
semidefinite. -/
theorem posSemidef_diagGramMatrix_of_nonneg {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ)
    {d : Fin (M + 1) → ℝ} (hd : ∀ j : Fin (M + 1), 0 ≤ d j) :
    (diagGramMatrix L d).PosSemidef := by
  rw [diagGramMatrix_def]
  exact (posSemidef_two_smul_transpose_mul_self L).add (PosSemidef.diagonal hd)

/-- When all diagonal entries `d j` are strictly positive, `diagGramMatrix L d` is positive
definite. -/
theorem posDef_diagGramMatrix {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ)
    {d : Fin (M + 1) → ℝ} (hd : ∀ j : Fin (M + 1), 0 < d j) :
    (diagGramMatrix L d).PosDef := by
  rw [diagGramMatrix_def]
  exact PosDef.posSemidef_add (posSemidef_two_smul_transpose_mul_self L) (PosDef.diagonal hd)

/-- When all diagonal entries `d j` are strictly positive, `diagGramMatrix L d` is invertible. -/
theorem isUnit_diagGramMatrix {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ)
    {d : Fin (M + 1) → ℝ} (hd : ∀ j : Fin (M + 1), 0 < d j) :
    IsUnit (diagGramMatrix L d) :=
  (posDef_diagGramMatrix L hd).isUnit

/-- Maximum diagonal curvature parameter `max_j d j` for `d : Fin (M + 1) → ℝ`. -/
noncomputable def sigmaMaxDiag {M : ℕ} (d : Fin (M + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty d

/-- Definitional unfolding of `sigmaMaxDiag`. -/
theorem sigmaMaxDiag_def {M : ℕ} (d : Fin (M + 1) → ℝ) :
    sigmaMaxDiag d = Finset.univ.sup' Finset.univ_nonempty d := by rfl

/-- Every coordinate `d j` is bounded above by `sigmaMaxDiag d`. -/
theorem le_sigmaMaxDiag {M : ℕ} (d : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    d j ≤ sigmaMaxDiag d :=
  Finset.le_sup' d (Finset.mem_univ j)

/-- Least-upper-bound characterization of `sigmaMaxDiag d`. -/
@[simp, grind =]
theorem sigmaMaxDiag_le_iff {M : ℕ} {d : Fin (M + 1) → ℝ} {c : ℝ} :
    sigmaMaxDiag d ≤ c ↔ ∀ j : Fin (M + 1), d j ≤ c := by
  simp [sigmaMaxDiag_def]

/-- `sigmaMaxDiag d` is attained at some index `j : Fin (M + 1)`. -/
theorem exists_eq_sigmaMaxDiag {M : ℕ} (d : Fin (M + 1) → ℝ) :
    ∃ j : Fin (M + 1), d j = sigmaMaxDiag d := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  exact ⟨j, hj.symm⟩

/-- If the last diagonal entry `d (Fin.last M)` is strictly positive, then `0 < sigmaMaxDiag d`. -/
theorem pos_sigmaMaxDiag_of_last_pos {M : ℕ} {d : Fin (M + 1) → ℝ}
    (hd : 0 < d (Fin.last M)) :
    0 < sigmaMaxDiag d :=
  lt_of_lt_of_le hd (le_sigmaMaxDiag d (Fin.last M))

/-- On an augmented diagonal `Fin.snoc w ε`, every feature entry `w i` is bounded above by
`sigmaMaxDiag (Fin.snoc w ε)`. -/
theorem le_sigmaMaxDiag_snoc_castSucc {N : ℕ} (w : Fin N → ℝ) (ε : ℝ) (i : Fin N) :
    w i ≤ sigmaMaxDiag (Fin.snoc w ε) := by
  simpa using le_sigmaMaxDiag (Fin.snoc w ε) i.castSucc

/-- On an augmented diagonal `Fin.snoc w ε`, the bias entry `ε` is bounded above by
`sigmaMaxDiag (Fin.snoc w ε)`. -/
theorem le_sigmaMaxDiag_snoc_last {N : ℕ} (w : Fin N → ℝ) (ε : ℝ) :
    ε ≤ sigmaMaxDiag (Fin.snoc w ε) := by
  simpa using le_sigmaMaxDiag (Fin.snoc w ε) (Fin.last N)

/-- On an augmented diagonal `Fin.snoc w ε` with `0 < ε`, `sigmaMaxDiag (Fin.snoc w ε)` is
strictly positive regardless of the sign of `w`. -/
theorem pos_sigmaMaxDiag_snoc {N : ℕ} (w : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < sigmaMaxDiag (Fin.snoc w ε) :=
  pos_sigmaMaxDiag_of_last_pos (by simpa using hε)

/-- Isotropically regularized Gram matrix `(2 : ℝ) • (Lᵀ * L) + σ • 1` on
`Fin (M + 1) × Fin (M + 1)`. -/
noncomputable def isoGramMatrix {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ) (σ : ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  (2 : ℝ) • (Lᵀ * L) + σ • (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)

/-- Definitional unfolding of `isoGramMatrix`. -/
theorem isoGramMatrix_def {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ) (σ : ℝ) :
    isoGramMatrix L σ =
      (2 : ℝ) • (Lᵀ * L) + σ • (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ) := by rfl

/-- `isoGramMatrix L σ` coincides with `diagGramMatrix L` at the constant diagonal `fun _ ↦ σ`. -/
theorem isoGramMatrix_eq_diagGramMatrix {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ) (σ : ℝ) :
    isoGramMatrix L σ = diagGramMatrix L (fun _ ↦ σ) := by
  rw [isoGramMatrix_def, diagGramMatrix_def]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Every isotropically regularized Gram matrix `isoGramMatrix L σ` is symmetric. -/
theorem isSymm_isoGramMatrix {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ) (σ : ℝ) :
    (isoGramMatrix L σ).IsSymm := by
  rw [isoGramMatrix_eq_diagGramMatrix]
  exact isSymm_diagGramMatrix L _

/-- Every isotropically regularized Gram matrix `isoGramMatrix L σ` is Hermitian over `ℝ`. -/
theorem isHermitian_isoGramMatrix {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ) (σ : ℝ) :
    (isoGramMatrix L σ).IsHermitian := by
  rw [isoGramMatrix_eq_diagGramMatrix]
  exact isHermitian_diagGramMatrix L _

/-- For `0 ≤ σ`, `isoGramMatrix L σ` is positive semidefinite. -/
theorem posSemidef_isoGramMatrix {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    (isoGramMatrix L σ).PosSemidef := by
  rw [isoGramMatrix_eq_diagGramMatrix]
  exact posSemidef_diagGramMatrix_of_nonneg L fun _ ↦ hσ

/-- For `0 < σ`, `isoGramMatrix L σ` is positive definite. -/
theorem posDef_isoGramMatrix {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    (isoGramMatrix L σ).PosDef := by
  rw [isoGramMatrix_eq_diagGramMatrix]
  exact posDef_diagGramMatrix L fun _ ↦ hσ

/-- For `0 < σ`, `isoGramMatrix L σ` is invertible. -/
theorem isUnit_isoGramMatrix {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    IsUnit (isoGramMatrix L σ) :=
  (posDef_isoGramMatrix L hσ).isUnit

/-- Exact diagonal difference `isoGramMatrix L σ - diagGramMatrix L d = diagonal (σ - d)`. -/
theorem isoGramMatrix_sub_diagGramMatrix {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ)
    (d : Fin (M + 1) → ℝ) (σ : ℝ) :
    isoGramMatrix L σ - diagGramMatrix L d = Matrix.diagonal (fun j ↦ σ - d j) := by
  rw [isoGramMatrix_eq_diagGramMatrix, diagGramMatrix_def, diagGramMatrix_def,
    add_sub_add_left_eq_sub, ← Matrix.diagonal_sub]

/-- Whenever `d j ≤ σ` for all `j`, `diagGramMatrix L d ≤ isoGramMatrix L σ` in the Loewner
order. -/
theorem diagGramMatrix_le_isoGramMatrix_of_le {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ)
    {d : Fin (M + 1) → ℝ} {σ : ℝ} (hd : ∀ j : Fin (M + 1), d j ≤ σ) :
    diagGramMatrix L d ≤ isoGramMatrix L σ := by
  rw [Matrix.le_iff, isoGramMatrix_sub_diagGramMatrix]
  exact PosSemidef.diagonal fun j ↦ sub_nonneg.mpr (hd j)

/-- **Loewner majorization of curvature matrices**: `diagGramMatrix L d` is dominated in the
Loewner partial order by `isoGramMatrix L (sigmaMaxDiag d)`. -/
theorem diagGramMatrix_le_isoGramMatrix {K M : ℕ} (L : Matrix (Fin K) (Fin (M + 1)) ℝ)
    (d : Fin (M + 1) → ℝ) :
    diagGramMatrix L d ≤ isoGramMatrix L (sigmaMaxDiag d) :=
  diagGramMatrix_le_isoGramMatrix_of_le L (le_sigmaMaxDiag d)

/-- Quadratic-form dominance induced by `diagGramMatrix_le_isoGramMatrix` on `Fin (M + 1) → ℝ`. -/
theorem dotProduct_diagGramMatrix_mulVec_le_isoGramMatrix {K M : ℕ}
    (L : Matrix (Fin K) (Fin (M + 1)) ℝ) (d : Fin (M + 1) → ℝ) (v : Fin (M + 1) → ℝ) :
    v ⬝ᵥ (diagGramMatrix L d *ᵥ v) ≤ v ⬝ᵥ (isoGramMatrix L (sigmaMaxDiag d) *ᵥ v) := by
  have hpsd := Matrix.le_iff.mp (diagGramMatrix_le_isoGramMatrix L d)
  have hnonneg := hpsd.dotProduct_mulVec_nonneg v
  simpa [sub_mulVec, dotProduct_sub] using hnonneg

end LoewnerMajorization

/-! ### 2. Full QR Spectral Decomposition and Matrix Inversion -/

section FullQRSpectralInversion

private lemma orthogonal_mul_transpose_and_transpose_mul {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.unitaryGroup m ℝ) :
    Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 := by
  have h1 := mem_unitaryGroup_iff.mp hQ
  have h2 := mem_unitaryGroup_iff'.mp hQ
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1 h2
  exact ⟨h1, h2⟩

/-- For any real rectangular matrix `R`, `R * Rᵀ` is symmetric. -/
theorem isSymm_mul_transpose {m n : Type*} [Fintype n] (R : Matrix m n ℝ) :
    (R * Rᵀ).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_transpose]

/-- For any real rectangular matrix `R`, `R * Rᵀ` is positive semidefinite. -/
theorem posSemidef_mul_transpose {m n : Type*} [Finite m] [Fintype n] (R : Matrix m n ℝ) :
    (R * Rᵀ).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose R

/-- For any real rectangular matrix `R`, `R * Rᵀ` is Hermitian over `ℝ`. -/
theorem isHermitian_mul_transpose {m n : Type*} [Finite m] [Fintype n] (R : Matrix m n ℝ) :
    (R * Rᵀ).IsHermitian :=
  (posSemidef_mul_transpose R).isHermitian

/-- Canonical real orthogonal spectral decomposition of `R * Rᵀ` via
`(isHermitian_mul_transpose R).eigenvectorUnitary` and
`(isHermitian_mul_transpose R).eigenvalues`. -/
theorem mul_transpose_eq_eigenvectorUnitary {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (R : Matrix m n ℝ) :
    R * Rᵀ =
      ((isHermitian_mul_transpose R).eigenvectorUnitary : Matrix m m ℝ) *
        Matrix.diagonal (isHermitian_mul_transpose R).eigenvalues *
        ((isHermitian_mul_transpose R).eigenvectorUnitary : Matrix m m ℝ)ᵀ := by
  have hspec := (isHermitian_mul_transpose R).spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hspec

/-- All canonical eigenvalues of `R * Rᵀ` are nonnegative. -/
theorem eigenvalues_mul_transpose_nonneg {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (R : Matrix m n ℝ) (j : m) :
    0 ≤ (isHermitian_mul_transpose R).eigenvalues j :=
  (posSemidef_mul_transpose R).eigenvalues_nonneg j

/-- In any real orthogonal spectral decomposition `R * Rᵀ = U * diagonal lam * Uᵀ` with
`U ∈ unitaryGroup m ℝ`, every diagonal eigenvalue `lam j` is nonnegative. -/
theorem nonneg_of_mul_transpose_eq_spectral {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m n ℝ} {U : Matrix m m ℝ} {lam : m → ℝ}
    (hU : U ∈ Matrix.unitaryGroup m ℝ) (hRR : R * Rᵀ = U * Matrix.diagonal lam * Uᵀ)
    (j : m) :
    0 ≤ lam j := by
  obtain ⟨_, hUtU⟩ := orthogonal_mul_transpose_and_transpose_mul hU
  have hdiag_eq : Uᴴ * (R * Rᵀ) * U = Matrix.diagonal lam := by
    rw [conjTranspose_eq_transpose_of_trivial, hRR]
    calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hpsd : (Matrix.diagonal lam).PosSemidef :=
    hdiag_eq ▸ (posSemidef_mul_transpose R).conjTranspose_mul_mul_same U
  exact posSemidef_diagonal_iff.mp hpsd j

/-- Under a factorization `Lᵀ = Q * R`, `isoGramMatrix L σ` rewrites as
`(2 : ℝ) • (Q * (R * Rᵀ) * Qᵀ) + σ • 1`. -/
theorem isoGramMatrix_eq_qr {K N : ℕ} {L : Matrix (Fin K) (Fin (N + 1)) ℝ}
    {Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {R : Matrix (Fin (N + 1)) (Fin K) ℝ}
    (hQR : Lᵀ = Q * R) (σ : ℝ) :
    isoGramMatrix L σ = (2 : ℝ) • (Q * (R * Rᵀ) * Qᵀ) + σ • 1 := by
  have hL : L = Rᵀ * Qᵀ := by
    calc L = (Lᵀ)ᵀ := (transpose_transpose L).symm
      _ = (Q * R)ᵀ := by rw [hQR]
      _ = Rᵀ * Qᵀ := transpose_mul Q R
  rw [isoGramMatrix_def, hQR]
  conv_lhs => enter [1, 2, 2]; rw [hL]
  simp only [Matrix.mul_assoc]

/-- Substituting `R * Rᵀ = U * diagonal lam * Uᵀ` into `isoGramMatrix_eq_qr` yields
`(2 : ℝ) • (Q * U * diagonal lam * Uᵀ * Qᵀ) + σ • 1`. -/
theorem isoGramMatrix_eq_qr_spectral_unmerged {K N : ℕ} {L : Matrix (Fin K) (Fin (N + 1)) ℝ}
    {Q U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {R : Matrix (Fin (N + 1)) (Fin K) ℝ}
    {lam : Fin (N + 1) → ℝ} (hQR : Lᵀ = Q * R)
    (hRR : R * Rᵀ = U * Matrix.diagonal lam * Uᵀ) (σ : ℝ) :
    isoGramMatrix L σ = (2 : ℝ) • (Q * U * Matrix.diagonal lam * Uᵀ * Qᵀ) + σ • 1 := by
  rw [isoGramMatrix_eq_qr hQR σ, hRR]
  simp only [Matrix.mul_assoc]

/-- **Full-QR spectral diagonalization of `isoGramMatrix`**: for orthogonal `Q` and `U` with
`Lᵀ = Q * R` and `R * Rᵀ = U * diagonal lam * Uᵀ`, letting `P = Q * U` gives
`isoGramMatrix L σ = P * diagonal (fun j ↦ 2 * lam j + σ) * Pᵀ`. -/
theorem isoGramMatrix_eq_spectral {K N : ℕ} {L : Matrix (Fin K) (Fin (N + 1)) ℝ}
    {Q U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {R : Matrix (Fin (N + 1)) (Fin K) ℝ}
    {lam : Fin (N + 1) → ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ)
    (hU : U ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ)
    (hQR : Lᵀ = Q * R)
    (hRR : R * Rᵀ = U * Matrix.diagonal lam * Uᵀ) (σ : ℝ) :
    isoGramMatrix L σ =
      (Q * U) * Matrix.diagonal (fun j ↦ 2 * lam j + σ) * (Q * U)ᵀ := by
  set P := Q * U
  have hP : P ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ := Submonoid.mul_mem _ hQ hU
  obtain ⟨hPPt, _⟩ := orthogonal_mul_transpose_and_transpose_mul hP
  have hterm1 : (2 : ℝ) • (Q * U * Matrix.diagonal lam * Uᵀ * Qᵀ) =
      P * Matrix.diagonal (fun j ↦ 2 * lam j) * Pᵀ := by
    calc (2 : ℝ) • (Q * U * Matrix.diagonal lam * Uᵀ * Qᵀ)
        = P * ((2 : ℝ) • Matrix.diagonal lam) * Pᵀ := by
          simp only [P, transpose_mul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
      _ = P * Matrix.diagonal (fun j ↦ 2 * lam j) * Pᵀ := by
          rw [← Matrix.diagonal_smul]; rfl
  have hterm2 : σ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) =
      P * Matrix.diagonal (fun _ ↦ σ) * Pᵀ := by
    have hd : Matrix.diagonal (fun _ : Fin (N + 1) ↦ σ) = σ • 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPPt]
  rw [isoGramMatrix_eq_qr_spectral_unmerged hQR hRR σ, hterm1, hterm2,
    ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]

/-- Strict positivity `0 < 2 * lam j + σ` for all `j` whenever `R * Rᵀ = U * diagonal lam * Uᵀ`
with orthogonal `U` and `0 < σ`. -/
theorem two_mul_eigenvalue_add_pos {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {R : Matrix m n ℝ} {U : Matrix m m ℝ} {lam : m → ℝ}
    (hU : U ∈ Matrix.unitaryGroup m ℝ) (hRR : R * Rᵀ = U * Matrix.diagonal lam * Uᵀ)
    {σ : ℝ} (hσ : 0 < σ) (j : m) :
    0 < 2 * lam j + σ := by
  have hlam := nonneg_of_mul_transpose_eq_spectral hU hRR j
  linarith

/-- **Full-QR spectral inversion of `isoGramMatrix`**: for orthogonal `Q` and `U` with
`Lᵀ = Q * R`, `R * Rᵀ = U * diagonal lam * Uᵀ`, and `0 < σ`,
`(isoGramMatrix L σ)⁻¹ = (Q * U) * diagonal (fun j ↦ (2 * lam j + σ)⁻¹) * (Q * U)ᵀ`. -/
theorem inv_isoGramMatrix_eq_spectral {K N : ℕ} {L : Matrix (Fin K) (Fin (N + 1)) ℝ}
    {Q U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {R : Matrix (Fin (N + 1)) (Fin K) ℝ}
    {lam : Fin (N + 1) → ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ)
    (hU : U ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ)
    (hQR : Lᵀ = Q * R)
    (hRR : R * Rᵀ = U * Matrix.diagonal lam * Uᵀ)
    {σ : ℝ} (hσ : 0 < σ) :
    (isoGramMatrix L σ)⁻¹ =
      (Q * U) * Matrix.diagonal (fun j ↦ (2 * lam j + σ)⁻¹) * (Q * U)ᵀ := by
  set P := Q * U
  have hP : P ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ := Submonoid.mul_mem _ hQ hU
  obtain ⟨hPPt, hPtP⟩ := orthogonal_mul_transpose_and_transpose_mul hP
  apply Matrix.inv_eq_right_inv
  rw [isoGramMatrix_eq_spectral hQ hU hQR hRR σ]
  have hdiag : Matrix.diagonal (fun j ↦ 2 * lam j + σ) *
      Matrix.diagonal (fun j ↦ (2 * lam j + σ)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin (N + 1)) (α := ℝ) with j
    exact mul_inv_cancel₀ (two_mul_eigenvalue_add_pos hU hRR hσ j).ne'
  calc (P * Matrix.diagonal (fun j ↦ 2 * lam j + σ) * Pᵀ) *
        (P * Matrix.diagonal (fun j ↦ (2 * lam j + σ)⁻¹) * Pᵀ)
      = P * Matrix.diagonal (fun j ↦ 2 * lam j + σ) * (Pᵀ * P) *
          Matrix.diagonal (fun j ↦ (2 * lam j + σ)⁻¹) * Pᵀ := by
        simp only [Matrix.mul_assoc]
    _ = P * (Matrix.diagonal (fun j ↦ 2 * lam j + σ) *
          Matrix.diagonal (fun j ↦ (2 * lam j + σ)⁻¹)) * Pᵀ := by
        rw [hPtP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hdiag, Matrix.mul_one, hPPt]

/-- Matrix-vector product `(isoGramMatrix L σ)⁻¹ *ᵥ v` evaluated via orthogonal projections and
diagonal scaling without forming the explicit matrix inverse. -/
theorem inv_isoGramMatrix_mulVec_eq_spectral {K N : ℕ} {L : Matrix (Fin K) (Fin (N + 1)) ℝ}
    {Q U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {R : Matrix (Fin (N + 1)) (Fin K) ℝ}
    {lam : Fin (N + 1) → ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ)
    (hU : U ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ)
    (hQR : Lᵀ = Q * R)
    (hRR : R * Rᵀ = U * Matrix.diagonal lam * Uᵀ)
    {σ : ℝ} (hσ : 0 < σ) (v : Fin (N + 1) → ℝ) :
    (isoGramMatrix L σ)⁻¹ *ᵥ v =
      (Q * U) *ᵥ (Matrix.diagonal (fun j ↦ (2 * lam j + σ)⁻¹) *ᵥ ((Q * U)ᵀ *ᵥ v)) := by
  rw [inv_isoGramMatrix_eq_spectral hQ hU hQR hRR hσ, mulVec_mulVec, mulVec_mulVec]

/-- **Existence of σ-independent full-QR spectral factors**: every
`L : Matrix (Fin K) (Fin (N + 1)) ℝ` admits orthogonal `Q, U ∈ unitaryGroup (Fin (N + 1)) ℝ`,
upper-trapezoidal `R`, and nonnegative eigenvalues `lam` independent of `σ` diagonalizing and
inverting `isoGramMatrix L σ` for all `σ > 0`. -/
theorem exists_qr_spectral_inv {K N : ℕ} (L : Matrix (Fin K) (Fin (N + 1)) ℝ) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ,
    ∃ (R : Matrix (Fin (N + 1)) (Fin K) ℝ),
    ∃ U ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ,
    ∃ (lam : Fin (N + 1) → ℝ),
      R.IsUpperTrapezoidal ∧
      Lᵀ = Q * R ∧
      R * Rᵀ = U * Matrix.diagonal lam * Uᵀ ∧
      (∀ j : Fin (N + 1), 0 ≤ lam j) ∧
      (Q * U) ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ ∧
      ∀ σ : ℝ, 0 < σ →
        isoGramMatrix L σ =
          (Q * U) * Matrix.diagonal (fun j ↦ 2 * lam j + σ) * (Q * U)ᵀ ∧
        (isoGramMatrix L σ)⁻¹ =
          (Q * U) * Matrix.diagonal (fun j ↦ (2 * lam j + σ)⁻¹) * (Q * U)ᵀ := by
  obtain ⟨Q, hQ, R, hR_trap, -, hQR⟩ := Matrix.exists_qr_factorization Lᵀ
  let hHerm := isHermitian_mul_transpose R
  let U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := hHerm.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ := hHerm.eigenvectorUnitary.2
  let lam : Fin (N + 1) → ℝ := hHerm.eigenvalues
  have hRR : R * Rᵀ = U * Matrix.diagonal lam * Uᵀ := mul_transpose_eq_eigenvectorUnitary R
  refine ⟨Q, hQ, R, U, hU, lam, hR_trap, hQR, hRR, eigenvalues_mul_transpose_nonneg R,
    Submonoid.mul_mem _ hQ hU, fun σ hσ ↦ ⟨?_, ?_⟩⟩
  · exact isoGramMatrix_eq_spectral hQ hU hQR hRR σ
  · exact inv_isoGramMatrix_eq_spectral hQ hU hQR hRR hσ

/-- **Full-QR spectral factorization and inversion for `designMatrix x y`**: for any dataset
`(x, y)`, there exist `σ`-independent orthogonal factors `Q, U`, upper-trapezoidal `R`, and
nonnegative eigenvalues `lam` diagonalizing and inverting `isoGramMatrix (designMatrix x y) σ` for
every `σ > 0`. -/
theorem exists_qr_spectral_inv_designMatrix {K N : ℕ}
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ,
    ∃ (R : Matrix (Fin (N + 1)) (Fin K) ℝ),
    ∃ U ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ,
    ∃ (lam : Fin (N + 1) → ℝ),
      R.IsUpperTrapezoidal ∧
      (designMatrix x y)ᵀ = Q * R ∧
      R * Rᵀ = U * Matrix.diagonal lam * Uᵀ ∧
      (∀ j : Fin (N + 1), 0 ≤ lam j) ∧
      (Q * U) ∈ Matrix.unitaryGroup (Fin (N + 1)) ℝ ∧
      ∀ σ : ℝ, 0 < σ →
        isoGramMatrix (designMatrix x y) σ =
          (Q * U) * Matrix.diagonal (fun j ↦ 2 * lam j + σ) * (Q * U)ᵀ ∧
        (isoGramMatrix (designMatrix x y) σ)⁻¹ =
          (Q * U) * Matrix.diagonal (fun j ↦ (2 * lam j + σ)⁻¹) * (Q * U)ᵀ :=
  exists_qr_spectral_inv (designMatrix x y)

end FullQRSpectralInversion

/-! ### 3. Thin QR $K \times K$ Spectral Decomposition and Inversion -/

section ThinQRSpectralInversion

/-- Right-multiplying an orthonormal-column matrix `Q₁` by an orthogonal matrix `U₁` preserves
orthonormal columns. -/
theorem isUnitaryCols_mul_unitary {K N : ℕ}
    {Q₁ : Matrix (Fin (N + 1)) (Fin K) ℝ} {U₁ : Matrix (Fin K) (Fin K) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin K) ℝ) :
    (Q₁ * U₁).IsUnitaryCols :=
  hQ₁.mul (Matrix.IsUnitaryCols.of_mem_unitaryGroup hU₁)

/-- **Thin-QR spectral expansion of `isoGramMatrix`**: when `Lᵀ = Q₁ * R₁` and the smaller
`K × K` matrix `R₁ * R₁ᵀ` has spectral decomposition `U₁ * diagonal lam₁ * U₁ᵀ`, letting
`P₁ = Q₁ * U₁` gives `isoGramMatrix L σ = P₁ * diagonal (fun k ↦ 2 * lam₁ k) * P₁ᵀ + σ • 1`. -/
theorem isoGramMatrix_eq_thin_spectral {K N : ℕ} {L : Matrix (Fin K) (Fin (N + 1)) ℝ}
    {Q₁ : Matrix (Fin (N + 1)) (Fin K) ℝ} {R₁ U₁ : Matrix (Fin K) (Fin K) ℝ}
    {lam₁ : Fin K → ℝ}
    (hQR₁ : Lᵀ = Q₁ * R₁)
    (hR₁ : R₁ * R₁ᵀ = U₁ * Matrix.diagonal lam₁ * U₁ᵀ) (σ : ℝ) :
    isoGramMatrix L σ =
      (Q₁ * U₁) * Matrix.diagonal (fun k ↦ 2 * lam₁ k) * (Q₁ * U₁)ᵀ + σ • 1 := by
  have hL : L = R₁ᵀ * Q₁ᵀ := by
    calc L = (Lᵀ)ᵀ := (transpose_transpose L).symm
      _ = (Q₁ * R₁)ᵀ := by rw [hQR₁]
      _ = R₁ᵀ * Q₁ᵀ := transpose_mul Q₁ R₁
  have hgram : Lᵀ * L = (Q₁ * U₁) * Matrix.diagonal lam₁ * (Q₁ * U₁)ᵀ := by
    calc Lᵀ * L = (Q₁ * R₁) * (R₁ᵀ * Q₁ᵀ) := by rw [hQR₁, hL]
      _ = Q₁ * (R₁ * R₁ᵀ) * Q₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = Q₁ * (U₁ * Matrix.diagonal lam₁ * U₁ᵀ) * Q₁ᵀ := by rw [hR₁]
      _ = (Q₁ * U₁) * Matrix.diagonal lam₁ * (Q₁ * U₁)ᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
  rw [isoGramMatrix_def, hgram]
  congr 1
  calc (2 : ℝ) • ((Q₁ * U₁) * Matrix.diagonal lam₁ * (Q₁ * U₁)ᵀ)
      = (Q₁ * U₁) * ((2 : ℝ) • Matrix.diagonal lam₁) * (Q₁ * U₁)ᵀ := by
        simp only [Matrix.smul_mul, Matrix.mul_smul]
    _ = (Q₁ * U₁) * Matrix.diagonal (fun k ↦ 2 * lam₁ k) * (Q₁ * U₁)ᵀ := by
        rw [← Matrix.diagonal_smul]; rfl

/-- **Thin-QR $K \times K$ spectral inversion of `isoGramMatrix`**: when `Q₁` has orthonormal
columns, `U₁ ∈ unitaryGroup (Fin K) ℝ`, `Lᵀ = Q₁ * R₁`, `R₁ * R₁ᵀ = U₁ * diagonal lam₁ * U₁ᵀ`,
and `0 < σ`, letting `P₁ = Q₁ * U₁` yields
`(isoGramMatrix L σ)⁻¹ = σ⁻¹ • (1 - P₁ * P₁ᵀ) +`
`P₁ * diagonal (fun k ↦ (2 * lam₁ k + σ)⁻¹) * P₁ᵀ`. -/
theorem inv_isoGramMatrix_eq_thin_spectral {K N : ℕ} {L : Matrix (Fin K) (Fin (N + 1)) ℝ}
    {Q₁ : Matrix (Fin (N + 1)) (Fin K) ℝ} {R₁ U₁ : Matrix (Fin K) (Fin K) ℝ}
    {lam₁ : Fin K → ℝ}
    (hQ₁ : Q₁.IsUnitaryCols)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin K) ℝ)
    (hQR₁ : Lᵀ = Q₁ * R₁)
    (hR₁ : R₁ * R₁ᵀ = U₁ * Matrix.diagonal lam₁ * U₁ᵀ)
    {σ : ℝ} (hσ : 0 < σ) :
    (isoGramMatrix L σ)⁻¹ =
      σ⁻¹ • (1 - (Q₁ * U₁) * (Q₁ * U₁)ᵀ) +
        (Q₁ * U₁) * Matrix.diagonal (fun k ↦ (2 * lam₁ k + σ)⁻¹) * (Q₁ * U₁)ᵀ := by
  set P₁ := Q₁ * U₁
  have hP₁ : P₁ᵀ * P₁ = 1 := by
    have hcols := isUnitaryCols_mul_unitary hQ₁ hU₁
    rwa [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] at hcols
  set D := Matrix.diagonal (fun k ↦ 2 * lam₁ k + σ)
  set Dinv := Matrix.diagonal (fun k ↦ (2 * lam₁ k + σ)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (n := Fin K) (α := ℝ) with k
    exact mul_inv_cancel₀ (two_mul_eigenvalue_add_pos hU₁ hR₁ hσ k).ne'
  have hdecomp : isoGramMatrix L σ = σ • (1 - P₁ * P₁ᵀ) + P₁ * D * P₁ᵀ := by
    have hD_split : D = Matrix.diagonal (fun k ↦ 2 * lam₁ k) + σ • 1 := by
      ext i j; by_cases hij : i = j <;> simp [D, hij]
    rw [isoGramMatrix_eq_thin_spectral hQR₁ hR₁ σ, hD_split]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      smul_sub]
    abel
  have hproj_mul_P₁ : (1 - P₁ * P₁ᵀ) * P₁ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hP₁, Matrix.mul_one, sub_self]
  have hP₁t_mul_proj : P₁ᵀ * (1 - P₁ * P₁ᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hP₁, Matrix.one_mul, sub_self]
  have hproj_idem : (1 - P₁ * P₁ᵀ) * (1 - P₁ * P₁ᵀ) = 1 - P₁ * P₁ᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hproj_mul_P₁, Matrix.zero_mul,
      sub_zero]
  apply Matrix.inv_eq_right_inv
  rw [hdecomp]
  have h11 : (σ • (1 - P₁ * P₁ᵀ)) * (σ⁻¹ • (1 - P₁ * P₁ᵀ)) = 1 - P₁ * P₁ᵀ := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, hproj_idem]
  have h12 : (σ • (1 - P₁ * P₁ᵀ)) * (P₁ * Dinv * P₁ᵀ) = 0 := by
    calc (σ • (1 - P₁ * P₁ᵀ)) * (P₁ * Dinv * P₁ᵀ)
        = σ • (((1 - P₁ * P₁ᵀ) * P₁) * (Dinv * P₁ᵀ)) := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hproj_mul_P₁, Matrix.zero_mul, smul_zero]
  have h21 : (P₁ * D * P₁ᵀ) * (σ⁻¹ • (1 - P₁ * P₁ᵀ)) = 0 := by
    rw [Matrix.mul_smul, Matrix.mul_assoc (P₁ * D) P₁ᵀ, hP₁t_mul_proj, Matrix.mul_zero, smul_zero]
  have h22 : (P₁ * D * P₁ᵀ) * (P₁ * Dinv * P₁ᵀ) = P₁ * P₁ᵀ := by
    calc (P₁ * D * P₁ᵀ) * (P₁ * Dinv * P₁ᵀ)
        = P₁ * D * (P₁ᵀ * P₁) * Dinv * P₁ᵀ := by simp only [Matrix.mul_assoc]
      _ = P₁ * (D * Dinv) * P₁ᵀ := by rw [hP₁, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = P₁ * P₁ᵀ := by rw [hDDinv, Matrix.mul_one]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h11, h12, h21, h22, add_zero, zero_add,
    sub_add_cancel]

/-- Matrix-vector product `(isoGramMatrix L σ)⁻¹ *ᵥ v` evaluated in `O(N K)` operations via thin
orthogonal projections onto `Fin K`. -/
theorem inv_isoGramMatrix_mulVec_eq_thin_spectral {K N : ℕ} {L : Matrix (Fin K) (Fin (N + 1)) ℝ}
    {Q₁ : Matrix (Fin (N + 1)) (Fin K) ℝ} {R₁ U₁ : Matrix (Fin K) (Fin K) ℝ}
    {lam₁ : Fin K → ℝ}
    (hQ₁ : Q₁.IsUnitaryCols)
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin K) ℝ)
    (hQR₁ : Lᵀ = Q₁ * R₁)
    (hR₁ : R₁ * R₁ᵀ = U₁ * Matrix.diagonal lam₁ * U₁ᵀ)
    {σ : ℝ} (hσ : 0 < σ) (v : Fin (N + 1) → ℝ) :
    (isoGramMatrix L σ)⁻¹ *ᵥ v =
      σ⁻¹ • (v - (Q₁ * U₁) *ᵥ ((Q₁ * U₁)ᵀ *ᵥ v)) +
        (Q₁ * U₁) *ᵥ (Matrix.diagonal (fun k ↦ (2 * lam₁ k + σ)⁻¹) *ᵥ ((Q₁ * U₁)ᵀ *ᵥ v)) := by
  rw [inv_isoGramMatrix_eq_thin_spectral hQ₁ hU₁ hQR₁ hR₁ hσ, add_mulVec, smul_mulVec, sub_mulVec,
    one_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]

/-- **Existence of σ-independent thin-QR $K \times K$ spectral factors**: when `K ≤ N + 1`, every
`L : Matrix (Fin K) (Fin (N + 1)) ℝ` admits orthonormal-column `Q₁`, upper-triangular `R₁`,
orthogonal `U₁ ∈ unitaryGroup (Fin K) ℝ`, and nonnegative eigenvalues `lam₁ : Fin K → ℝ`
independent of `σ` inverting `isoGramMatrix L σ` for all `σ > 0`. -/
theorem exists_thin_qr_spectral_inv {K N : ℕ} (hKN : K ≤ N + 1)
    (L : Matrix (Fin K) (Fin (N + 1)) ℝ) :
    ∃ (Q₁ : Matrix (Fin (N + 1)) (Fin K) ℝ) (R₁ : Matrix (Fin K) (Fin K) ℝ),
    ∃ U₁ ∈ Matrix.unitaryGroup (Fin K) ℝ,
    ∃ (lam₁ : Fin K → ℝ),
      Q₁.IsUnitaryCols ∧
      R₁.IsUpperTriangular ∧
      Lᵀ = Q₁ * R₁ ∧
      R₁ * R₁ᵀ = U₁ * Matrix.diagonal lam₁ * U₁ᵀ ∧
      (∀ k : Fin K, 0 ≤ lam₁ k) ∧
      (Q₁ * U₁).IsUnitaryCols ∧
      ∀ σ : ℝ, 0 < σ →
        isoGramMatrix L σ =
          (Q₁ * U₁) * Matrix.diagonal (fun k ↦ 2 * lam₁ k) * (Q₁ * U₁)ᵀ + σ • 1 ∧
        (isoGramMatrix L σ)⁻¹ =
          σ⁻¹ • (1 - (Q₁ * U₁) * (Q₁ * U₁)ᵀ) +
            (Q₁ * U₁) * Matrix.diagonal (fun k ↦ (2 * lam₁ k + σ)⁻¹) * (Q₁ * U₁)ᵀ := by
  obtain ⟨Q₁, R₁, hQ₁, hR₁_tri, -, hQR₁, -⟩ := Matrix.exists_thin_qr_factorization hKN Lᵀ
  let hHerm₁ := isHermitian_mul_transpose R₁
  let U₁ : Matrix (Fin K) (Fin K) ℝ := hHerm₁.eigenvectorUnitary
  have hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin K) ℝ := hHerm₁.eigenvectorUnitary.2
  let lam₁ : Fin K → ℝ := hHerm₁.eigenvalues
  have hR₁_spec : R₁ * R₁ᵀ = U₁ * Matrix.diagonal lam₁ * U₁ᵀ :=
    mul_transpose_eq_eigenvectorUnitary R₁
  refine ⟨Q₁, R₁, U₁, hU₁, lam₁, hQ₁, hR₁_tri, hQR₁, hR₁_spec,
    eigenvalues_mul_transpose_nonneg R₁, isUnitaryCols_mul_unitary hQ₁ hU₁, fun σ hσ ↦ ⟨?_, ?_⟩⟩
  · exact isoGramMatrix_eq_thin_spectral hQR₁ hR₁_spec σ
  · exact inv_isoGramMatrix_eq_thin_spectral hQ₁ hU₁ hQR₁ hR₁_spec hσ

/-- **Thin-QR $K \times K$ spectral factorization and inversion for `designMatrix x y`** when
`K ≤ N + 1`. -/
theorem exists_thin_qr_spectral_inv_designMatrix {K N : ℕ} (hKN : K ≤ N + 1)
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) :
    ∃ (Q₁ : Matrix (Fin (N + 1)) (Fin K) ℝ) (R₁ : Matrix (Fin K) (Fin K) ℝ),
    ∃ U₁ ∈ Matrix.unitaryGroup (Fin K) ℝ,
    ∃ (lam₁ : Fin K → ℝ),
      Q₁.IsUnitaryCols ∧
      R₁.IsUpperTriangular ∧
      (designMatrix x y)ᵀ = Q₁ * R₁ ∧
      R₁ * R₁ᵀ = U₁ * Matrix.diagonal lam₁ * U₁ᵀ ∧
      (∀ k : Fin K, 0 ≤ lam₁ k) ∧
      (Q₁ * U₁).IsUnitaryCols ∧
      ∀ σ : ℝ, 0 < σ →
        isoGramMatrix (designMatrix x y) σ =
          (Q₁ * U₁) * Matrix.diagonal (fun k ↦ 2 * lam₁ k) * (Q₁ * U₁)ᵀ + σ • 1 ∧
        (isoGramMatrix (designMatrix x y) σ)⁻¹ =
          σ⁻¹ • (1 - (Q₁ * U₁) * (Q₁ * U₁)ᵀ) +
            (Q₁ * U₁) * Matrix.diagonal (fun k ↦ (2 * lam₁ k + σ)⁻¹) * (Q₁ * U₁)ᵀ :=
  exists_thin_qr_spectral_inv hKN (designMatrix x y)

/-- Specialization of `exists_thin_qr_spectral_inv_designMatrix` to the strict low-sample regime
`K < N`. -/
theorem exists_thin_qr_spectral_inv_designMatrix_of_lt {K N : ℕ} (hKN : K < N)
    (x : Fin K → EuclideanSpace ℝ (Fin N)) (y : Fin K → ℝ) :
    ∃ (Q₁ : Matrix (Fin (N + 1)) (Fin K) ℝ) (R₁ : Matrix (Fin K) (Fin K) ℝ),
    ∃ U₁ ∈ Matrix.unitaryGroup (Fin K) ℝ,
    ∃ (lam₁ : Fin K → ℝ),
      Q₁.IsUnitaryCols ∧
      R₁.IsUpperTriangular ∧
      (designMatrix x y)ᵀ = Q₁ * R₁ ∧
      R₁ * R₁ᵀ = U₁ * Matrix.diagonal lam₁ * U₁ᵀ ∧
      (∀ k : Fin K, 0 ≤ lam₁ k) ∧
      (Q₁ * U₁).IsUnitaryCols ∧
      ∀ σ : ℝ, 0 < σ →
        isoGramMatrix (designMatrix x y) σ =
          (Q₁ * U₁) * Matrix.diagonal (fun k ↦ 2 * lam₁ k) * (Q₁ * U₁)ᵀ + σ • 1 ∧
        (isoGramMatrix (designMatrix x y) σ)⁻¹ =
          σ⁻¹ • (1 - (Q₁ * U₁) * (Q₁ * U₁)ᵀ) +
            (Q₁ * U₁) * Matrix.diagonal (fun k ↦ (2 * lam₁ k + σ)⁻¹) * (Q₁ * U₁)ᵀ :=
  exists_thin_qr_spectral_inv_designMatrix (by omega) x y

end ThinQRSpectralInversion

end Papers.arxiv_2308_16858
