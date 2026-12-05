module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Tong Harris, Pablo A. Parrilo,
   "Improved Nonnegativity Testing in the Bernstein Basis via Geometric Means",
   arXiv:2309.10675v1, https://arxiv.org/abs/2309.10675. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.PosSemidefProjection

/-!
# Spectral Positive-Semidefinite Projection and Matrix Square Root

This module formalizes the spectral eigendecomposition, Frobenius-norm projection onto the positive
semidefinite cone $X_+$, totalized positive-part operator `matrixPosPart`, and positive-semidefinite
matrix square root $X^{1/2}$ on real symmetric matrices under standard Lean axioms for Harris and
Parrilo, *Improved Nonnegativity Testing in the Bernstein Basis via Geometric Means*
(`arXiv:2309.10675v1`).

## Main declarations

- **Spectral eigendecomposition and Frobenius PSD projection**:
  `isHermitian_eq_eigenvectorUnitary_mul_diagonal`,
  `posSemidefPart_eq_eigenvectorUnitary_mul_diagonal`,
  `posSemidefPart_eq_eigenvectorUnitary_mul_diagonal_posPart`,
  `frobenius_norm_sub_posSemidefPart_le_real`,
  `eq_posSemidefPart_iff_forall_frobenius_norm_sq_le`.
- **Totalized PSD spectral projection on square real matrices**:
  `matrixPosPart`, `matrixPosPart_def`, `matrixPosPart_of_isHermitian`, `posSemidef_matrixPosPart`,
  `matrixPosPart_of_posSemidef`, `matrixPosPart_zero`, `matrixPosPart_eq_zero_of_neg_posSemidef`,
  `matrixPosPart_fin_one_apply`.
- **Positive-semidefinite matrix square root**:
  `posSemidef_and_sq_sqrt_real`, `eq_sqrt_of_sq_eq_real`,
  `sqrt_eq_eigenvectorUnitary_mul_diagonal`, `sqrt_diagonal_real`.

## Source correspondence

- Section 2.1 (`sections/preliminaries.tex`, lines 9–10, Notation for $X_+$ and $X^{1/2}$):
  `posSemidef_and_sq_sqrt_real`, `eq_sqrt_of_sq_eq_real`, `matrixPosPart`.
- Appendix A (`appendix/prelim-proofs.tex`, lines 3–16):
  `isHermitian_eq_eigenvectorUnitary_mul_diagonal`,
  `posSemidefPart_eq_eigenvectorUnitary_mul_diagonal`,
  `posSemidefPart_eq_eigenvectorUnitary_mul_diagonal_posPart`,
  `frobenius_norm_sub_posSemidefPart_le_real`,
  `eq_posSemidefPart_iff_forall_frobenius_norm_sq_le`,
  `sqrt_eq_eigenvectorUnitary_mul_diagonal`, `sqrt_diagonal_real`.
- Section 5 (`sections/matrix_positivity.tex`, lines 66–73): `matrixPosPart`,
  `matrixPosPart_fin_one_apply`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius MatrixOrder

namespace Papers.arxiv_2309_10675

section SpectralProjectionAndSqrt

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real orthogonal eigendecomposition $X = P D P^\top$ of a real symmetric matrix `X`, where
$P$ is `hX.eigenvectorUnitary` and $D = \mathrm{diag}(\lambda_i)$. -/
theorem isHermitian_eq_eigenvectorUnitary_mul_diagonal {X : Matrix n n ℝ}
    (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal hX.eigenvalues *
      (hX.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  conv_lhs => rw [hX.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

/-- Spectral eigendecomposition of the orthogonal positive-semidefinite projection $X_+$ of a real
symmetric matrix $X$: $X_+ = P \,\mathrm{diag}(\max(\lambda_i, 0))\, P^\top$. -/
theorem posSemidefPart_eq_eigenvectorUnitary_mul_diagonal {X : Matrix n n ℝ}
    (hX : X.IsHermitian) :
    hX.posSemidefPart =
      (hX.eigenvectorUnitary : Matrix n n ℝ) *
        Matrix.diagonal (fun i ↦ max (hX.eigenvalues i) 0) *
        (hX.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  rw [hX.posSemidefPart_eq_conjStarAlgAut, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

/-- Equivalent lattice positive-part formulation
$X_+ = P \,\mathrm{diag}((\lambda_i)_+)\, P^\top$ of the positive-semidefinite projection using
Mathlib's `(·)⁺`. -/
theorem posSemidefPart_eq_eigenvectorUnitary_mul_diagonal_posPart {X : Matrix n n ℝ}
    (hX : X.IsHermitian) :
    hX.posSemidefPart =
      (hX.eigenvectorUnitary : Matrix n n ℝ) *
        Matrix.diagonal (fun i ↦ (hX.eigenvalues i)⁺) *
        (hX.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  simp_rw [posPart_def]
  exact posSemidefPart_eq_eigenvectorUnitary_mul_diagonal hX

/-- Frobenius-norm best approximation property of `hX.posSemidefPart` on real symmetric matrices:
for every positive semidefinite $Z \in \mathbb{R}^{n \times n}$,
$\|X - X_+\|_{\mathrm{Fro}} \le \|X - Z\|_{\mathrm{Fro}}$. -/
theorem frobenius_norm_sub_posSemidefPart_le_real {X : Matrix n n ℝ}
    (hX : X.IsHermitian) :
    ∀ Z : Matrix n n ℝ, Z.PosSemidef → ‖X - hX.posSemidefPart‖ ≤ ‖X - Z‖ :=
  fun _ hZ ↦ hX.frobenius_norm_sub_posSemidefPart_le hZ

/-- Squared Frobenius-norm minimization characterization
$X_+ = \mathrm{argmin}_{Z \succeq 0} \|X - Z\|_{\mathrm{Fro}}^2$: a positive semidefinite matrix
$Y$ minimizes $\|X - Z\|_{\mathrm{Fro}}^2$ over all $Z \succeq 0$ if and only if $Y = X_+$. -/
theorem eq_posSemidefPart_iff_forall_frobenius_norm_sq_le {X Y : Matrix n n ℝ}
    (hX : X.IsHermitian) (hY : Y.PosSemidef) :
    (∀ Z : Matrix n n ℝ, Z.PosSemidef → ‖X - Y‖ ^ 2 ≤ ‖X - Z‖ ^ 2) ↔
      Y = hX.posSemidefPart := by
  constructor
  · intro hmin
    have hle : ‖X - Y‖ ^ 2 ≤ ‖X - hX.posSemidefPart‖ ^ 2 :=
      hmin hX.posSemidefPart hX.posSemidef_posSemidefPart
    have hge : ‖X - hX.posSemidefPart‖ ^ 2 ≤ ‖X - Y‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hX.frobenius_norm_sub_posSemidefPart_le hY) 2
    have heq_sq : ‖X - Y‖ ^ 2 = ‖X - hX.posSemidefPart‖ ^ 2 := le_antisymm hle hge
    have heq : ‖X - Y‖ = ‖X - hX.posSemidefPart‖ := by
      nlinarith [norm_nonneg (X - Y), norm_nonneg (X - hX.posSemidefPart)]
    exact (hX.frobenius_norm_sub_posSemidefPart_eq_iff hY).mp heq
  · rintro rfl Z hZ
    exact pow_le_pow_left₀ (norm_nonneg _) (hX.frobenius_norm_sub_posSemidefPart_le hZ) 2

/-- Totalized positive-semidefinite spectral projection $A_+ \in \mathbb{R}^{n \times n}$,
agreeing with `hA.posSemidefPart` when $A$ is symmetric (`IsHermitian`) and returning `0`
otherwise. -/
def matrixPosPart (A : Matrix n n ℝ) : Matrix n n ℝ :=
  if h : A.IsHermitian then h.posSemidefPart else 0

/-- Definitional unfolding of `matrixPosPart`. -/
lemma matrixPosPart_def (A : Matrix n n ℝ) :
    matrixPosPart A = if h : A.IsHermitian then h.posSemidefPart else 0 := by
  rfl

/-- On a Hermitian (symmetric) real matrix $A$, `matrixPosPart A` equals `hA.posSemidefPart`. -/
theorem matrixPosPart_of_isHermitian {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    matrixPosPart A = hA.posSemidefPart := by
  rw [matrixPosPart_def]
  split_ifs
  rfl

/-- The matrix positive part `matrixPosPart A` is positive semidefinite for every matrix $A$. -/
theorem posSemidef_matrixPosPart (A : Matrix n n ℝ) :
    (matrixPosPart A).PosSemidef := by
  rw [matrixPosPart_def]
  split_ifs with hA
  exacts [hA.posSemidef_posSemidefPart, Matrix.PosSemidef.zero]

/-- For any positive semidefinite matrix $A$, `matrixPosPart A = A`. -/
theorem matrixPosPart_of_posSemidef {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    matrixPosPart A = A := by
  rw [matrixPosPart_of_isHermitian hA.isHermitian]
  exact Matrix.IsHermitian.posSemidefPart_eq_self_of_posSemidef hA

/-- The positive-semidefinite projection of the zero matrix is zero. -/
@[simp]
theorem matrixPosPart_zero : matrixPosPart (0 : Matrix n n ℝ) = 0 :=
  matrixPosPart_of_posSemidef Matrix.PosSemidef.zero

/-- For any negative semidefinite matrix $A$ (i.e. `(-A).PosSemidef`), `matrixPosPart A = 0`. -/
theorem matrixPosPart_eq_zero_of_neg_posSemidef {A : Matrix n n ℝ} (hA : (-A).PosSemidef) :
    matrixPosPart A = 0 := by
  have hherm : A.IsHermitian := neg_neg A ▸ hA.isHermitian.neg
  rw [matrixPosPart_of_isHermitian hherm]
  exact hherm.posSemidefPart_eq_zero_iff.mpr hA

/-- For any positive semidefinite matrix $X \in \mathbb{R}^{n \times n}$, its matrix square root
`CFC.sqrt X` is positive semidefinite and satisfies `(CFC.sqrt X) ^ 2 = X`. -/
theorem posSemidef_and_sq_sqrt_real {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    (CFC.sqrt X).PosSemidef ∧ CFC.sqrt X ^ 2 = X :=
  ⟨Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X), CFC.sq_sqrt X hX.nonneg⟩

/-- Uniqueness of the positive-semidefinite matrix square root: if $Z \succeq 0$ and $Z^2 = X$
with $X \succeq 0$, then $Z = X^{1/2}$. -/
theorem eq_sqrt_of_sq_eq_real {X Z : Matrix n n ℝ}
    (hX : X.PosSemidef) (hZ : Z.PosSemidef) (hsq : Z ^ 2 = X) :
    Z = CFC.sqrt X := by
  symm
  rw [CFC.sqrt_eq_iff X Z hX.nonneg hZ.nonneg, ← sq]
  exact hsq

/-- Spectral eigendecomposition of the matrix square root for a positive semidefinite real matrix:
$X^{1/2} = P \,\mathrm{diag}(\sqrt{\lambda_i})\, P^\top$. -/
theorem sqrt_eq_eigenvectorUnitary_mul_diagonal {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    CFC.sqrt X =
      (hX.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *
        Matrix.diagonal (fun i ↦ Real.sqrt (hX.isHermitian.eigenvalues i)) *
        (hX.isHermitian.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ X, hX.isHermitian.cfc_eq,
    Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
      Real.coe_sqrt, Real.coe_toNNReal', max_eq_left (hX.eigenvalues_nonneg i)]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- The matrix square root of a nonnegative diagonal matrix is the diagonal matrix of entrywise
square roots. -/
theorem sqrt_diagonal_real {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  have hX : (Matrix.diagonal d).PosSemidef := Matrix.PosSemidef.diagonal hd
  have hZ : (Matrix.diagonal (fun i ↦ Real.sqrt (d i))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ Real.sqrt_nonneg (d i)
  refine (eq_sqrt_of_sq_eq_real hX hZ ?_).symm
  rw [sq, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Real.mul_self_sqrt (hd i)]
  · simp [Matrix.diagonal_apply_ne _ hij]

end SpectralProjectionAndSqrt

/-- On $1 \times 1$ real matrices (`Fin 1`), `matrixPosPart` acts on the sole entry as the scalar
positive part `(A 0 0)⁺`. -/
@[simp]
theorem matrixPosPart_fin_one_apply (A : Matrix (Fin 1) (Fin 1) ℝ) :
    matrixPosPart A 0 0 = (A 0 0)⁺ := by
  have hdiag : A = Matrix.diagonal (fun _ : Fin 1 ↦ A 0 0) := by
    ext i j; fin_cases i; fin_cases j; simp
  have hherm : (Matrix.diagonal (fun _ : Fin 1 ↦ A 0 0)).IsHermitian := by
    ext i j; fin_cases i; fin_cases j; simp
  conv_lhs => rw [hdiag]
  rw [matrixPosPart_of_isHermitian hherm, hherm.posSemidefPart_diagonal (fun _ : Fin 1 ↦ A 0 0)]
  simp [posPart_def]

end Papers.arxiv_2309_10675

end

end
