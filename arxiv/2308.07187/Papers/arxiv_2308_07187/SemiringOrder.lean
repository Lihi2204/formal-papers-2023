module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeow Meng Chee, Quoc Tung Le, Hoang Ta, "On
   the Asymptotic Nonnegative Rank of Matrices and its Applications in Information Theory",
   arXiv:2308.07187 (v1), https://arxiv.org/abs/2308.07187v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.StrassenPreorder
public import Papers.arxiv_2308_07187.Defs

/-!
# The Semiring and Strassen Preorder of Nonnegative Matrices

This module constructs the commutative semiring `NonnegMatrixQuot` (`𝕄₊`) of nonnegative matrices
modulo stable congruence equivalence (`NonnegMatrixEquiv`, `∼`), equips it with the Strassen
preorder induced by nonnegative restriction (`nonnegMatrixLe`, `≤₊`), bridges
`Order.semiringRank`, `Order.semiringSubrank`, `Order.asymptoticSemiringRank`, and
`Order.asymptoticSemiringSubrank` to their concrete counterparts in `Defs.lean`, and proves
additivity of nonnegative rank under direct sum.

## Main declarations

- `glPlusDirectSum`, `MatrixCong.directSum`, `NonnegMatrixCong.directSum`.
- `nonnegMatrixEquiv_refl`, `nonnegMatrixEquiv_symm`, `nonnegMatrixEquiv_trans`,
  `equivalence_nonnegMatrixEquiv`, `nonnegMatrixSetoid`.
- `NonnegMatrixEquiv.nonnegRank_eq`, `NonnegMatrixEquiv.nonnegSubrank_eq`.
- `NonnegMatrixEquiv.directSum`, `NonnegMatrixEquiv.kron`.
- `NonnegMatrixQuot`, `toQuot`, `instCommSemiringNonnegMatrixQuot`,
  `instPreorderNonnegMatrixQuot`, `instIsStrassenPreorderNonnegMatrixQuot`.
- `semiringRank_toQuot`, `semiringSubrank_toQuot`, `asymptoticSemiringRank_toQuot`,
  `asymptoticSemiringSubrank_toQuot`.
- `nonnegRank_directSumMat`, `nonnegRank_directSum`, `nonnegRank_directSum_nsmul`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.07187v1`):
- Section `\label{sec3:spectrum_nonnegative_matrices}`, Subsection
  `\label{subsec: asymptotic_spectrum_matrices}`: `\label{lem:congproperty}`, semiring `𝕄₊`, and
  Strassen preorder axioms on `𝕄₊`.
- Appendix `\label{appendix:techlem}`: additivity of nonnegative rank under direct sum
  `R_+(X ⊕ Y) = R_+(X) + R_+(Y)`.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2308_07187

/-! ### 1. Congruence Properties under Direct Sum -/

section CongruenceProperties

private lemma reindex_finCongr_rfl {m n : ℕ} (hm : m = m) (hn : n = n)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.reindex (finCongr hm) (finCongr hn) A = A := by
  ext i j; simp [Matrix.reindex_apply]

/-- Block direct sum of elements of `glPlus`. -/
def glPlusDirectSum {m₁ m₂ : ℕ} (X₁ : glPlus m₁) (X₂ : glPlus m₂) : glPlus (m₁ + m₂) :=
  let u : Matrix.GeneralLinearGroup (Fin (m₁ + m₂)) ℝ :=
    ⟨directSumMat X₁.1.1 X₂.1.1,
      directSumMat (X₁⁻¹ : glPlus m₁).1.1 (X₂⁻¹ : glPlus m₂).1.1,
      by
        have h₁ : X₁.1.1 * (X₁⁻¹ : glPlus m₁).1.1 = 1 := X₁.1.mul_inv
        have h₂ : X₂.1.1 * (X₂⁻¹ : glPlus m₂).1.1 = 1 := X₂.1.mul_inv
        rw [directSumMat_mul_directSumMat, h₁, h₂, directSumMat_one_one],
      by
        have h₁ : (X₁⁻¹ : glPlus m₁).1.1 * X₁.1.1 = 1 := X₁.1.inv_mul
        have h₂ : (X₂⁻¹ : glPlus m₂).1.1 * X₂.1.1 = 1 := X₂.1.inv_mul
        rw [directSumMat_mul_directSumMat, h₁, h₂, directSumMat_one_one]⟩
  ⟨u, mem_glPlus_iff.mpr
    ⟨directSumMat_nonneg (glPlus_val_nonneg X₁) (glPlus_val_nonneg X₂), by
      change (directSumMat (X₁⁻¹ : glPlus m₁).1.1
        (X₂⁻¹ : glPlus m₂).1.1).IsEntrywiseNonneg
      exact directSumMat_nonneg (glPlus_val_nonneg X₁⁻¹) (glPlus_val_nonneg X₂⁻¹)⟩⟩

@[simp] theorem glPlusDirectSum_val {m₁ m₂ : ℕ} (X₁ : glPlus m₁) (X₂ : glPlus m₂) :
    (glPlusDirectSum X₁ X₂).1.1 = directSumMat X₁.1.1 X₂.1.1 := by rfl

/-- Direct sum preserves same-size matrix congruence `MatrixCong`. -/
theorem MatrixCong.directSum {m₁ n₁ m₂ n₂ : ℕ} {A B : Matrix (Fin m₁) (Fin n₁) ℝ}
    {C D : Matrix (Fin m₂) (Fin n₂) ℝ} (hAB : MatrixCong A B) (hCD : MatrixCong C D) :
    MatrixCong (directSumMat A C) (directSumMat B D) := by
  rw [matrixCong_iff] at hAB hCD ⊢
  rcases hAB with ⟨X₁, Y₁, rfl⟩; rcases hCD with ⟨X₂, Y₂, rfl⟩
  refine ⟨glPlusDirectSum X₁ X₂, glPlusDirectSum Y₁ Y₂, ?_⟩
  rw [glPlusDirectSum_val, glPlusDirectSum_val, directSumMat_transpose,
    directSumMat_mul_directSumMat, directSumMat_mul_directSumMat]

/-- Direct sum preserves heterogeneous congruence `NonnegMatrixCong`. -/
theorem NonnegMatrixCong.directSum {A B C D : NonnegMatrix} (hAB : NonnegMatrixCong A B)
    (hCD : NonnegMatrixCong C D) : NonnegMatrixCong (A ⊕ₘ C) (B ⊕ₘ D) := by
  rcases A with ⟨ma, na, A, hA⟩; rcases B with ⟨mb, nb, B, hB⟩
  rcases C with ⟨mc, nc, C, hC⟩; rcases D with ⟨md, nd, D, hD⟩
  rw [nonnegMatrixCong_iff] at hAB hCD ⊢
  rcases hAB with ⟨hm₁, hn₁, X₁, Y₁, hval₁⟩; rcases hCD with ⟨hm₂, hn₂, X₂, Y₂, hval₂⟩
  dsimp only at hm₁ hn₁ hval₁ hm₂ hn₂ hval₂; subst hm₁ hn₁ hm₂ hn₂
  rw [reindex_finCongr_rfl] at hval₁ hval₂
  have hmc : MatrixCong (directSumMat A C) (directSumMat B D) :=
    MatrixCong.directSum (matrixCong_iff.mpr ⟨X₁, Y₁, hval₁⟩)
      (matrixCong_iff.mpr ⟨X₂, Y₂, hval₂⟩)
  rcases matrixCong_iff.mp hmc with ⟨X, Y, h⟩
  refine ⟨rfl, rfl, X, Y, ?_⟩
  change directSumMat A C =
    Matrix.reindex (finCongr (rfl : ma + mc = ma + mc).symm)
      (finCongr (rfl : na + nc = na + nc).symm) (X.1.1 * directSumMat B D * Y.1.1ᵀ)
  rw [reindex_finCongr_rfl]; exact h

end CongruenceProperties

/-! ### 2. Structural Congruences and the Equivalence Relation `∼` -/

section EquivAndStructure

private lemma directSumMat_zero_zero (m₁ n₁ m₂ n₂ : ℕ) :
    directSumMat (0 : Matrix (Fin m₁) (Fin n₁) ℝ) (0 : Matrix (Fin m₂) (Fin n₂) ℝ) = 0 := by
  rw [directSumMat_def, Matrix.fromBlocks_zero]
  ext i j; simp [Matrix.reindex_apply]

private lemma nonnegMatrixCong_zeroMat_of_eq {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) :
    NonnegMatrixCong (zeroMat m₁ n₁) (zeroMat m₂ n₂) := by
  rw [nonnegMatrixCong_iff]
  refine ⟨hm, hn, 1, 1, ?_⟩
  change (0 : Matrix (Fin m₁) (Fin n₁) ℝ) =
    Matrix.reindex (finCongr hm.symm) (finCongr hn.symm)
      ((1 : glPlus m₂).1.1 * (0 : Matrix (Fin m₂) (Fin n₂) ℝ) * (1 : glPlus n₂).1.1ᵀ)
  ext i j; simp

/-- Commutativity of direct sum on `zeroMat` up to congruence. -/
theorem nonnegMatrixCong_zeroMat_comm (m₁ n₁ m₂ n₂ : ℕ) :
    NonnegMatrixCong (zeroMat m₁ n₁ ⊕ₘ zeroMat m₂ n₂) (zeroMat m₂ n₂ ⊕ₘ zeroMat m₁ n₁) := by
  have h1 : zeroMat m₁ n₁ ⊕ₘ zeroMat m₂ n₂ = zeroMat (m₁ + m₂) (n₁ + n₂) := by
    ext <;> simp [directSumMat_zero_zero]
  have h2 : zeroMat m₂ n₂ ⊕ₘ zeroMat m₁ n₁ = zeroMat (m₂ + m₁) (n₂ + n₁) := by
    ext <;> simp [directSumMat_zero_zero]
  rw [h1, h2]
  exact nonnegMatrixCong_zeroMat_of_eq (Nat.add_comm m₁ m₂) (Nat.add_comm n₁ n₂)

/-- Commutativity of direct sum `A ⊕ₘ B ≅ B ⊕ₘ A`. -/
theorem nonnegMatrixCong_directSum_comm (A B : NonnegMatrix) :
    NonnegMatrixCong (A ⊕ₘ B) (B ⊕ₘ A) := by
  let eR : Fin (B.rows + A.rows) ≃ Fin (A.rows + B.rows) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin B.rows) (Fin A.rows)).trans finSumFinEquiv)
  let eC : Fin (B.cols + A.cols) ≃ Fin (A.cols + B.cols) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin B.cols) (Fin A.cols)).trans finSumFinEquiv)
  let B' : NonnegMatrix := ⟨B.rows + A.rows, B.cols + A.cols, directSumMat B.val A.val,
    directSumMat_nonneg B.nonneg A.nonneg⟩
  have hB' : B' = B ⊕ₘ A := rfl
  have heq : A ⊕ₘ B = toNonnegMatrix (Matrix.reindex eR eC B'.val)
      ((isEntrywiseNonneg_reindex_iff eR eC).mpr B'.nonneg) := by
    refine NonnegMatrix.ext_val rfl rfl ?_
    change directSumMat A.val B.val = Matrix.reindex (finCongr rfl) (finCongr rfl)
      (Matrix.reindex eR eC (directSumMat B.val A.val))
    rw [reindex_finCongr_rfl]
    ext i j
    simp only [directSumMat_apply, Matrix.reindex_apply]
    rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
      rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
      simp [hi, hj, eR, eC, directSumMat_apply]
  rw [heq, ← hB']
  exact nonnegMatrixCong_reindex B' eR eC

private lemma finSum_three_cases {m₁ m₂ m₃ : ℕ} (i : Fin ((m₁ + m₂) + m₃)) :
    (∃ x₁ : Fin m₁, i = Fin.castAdd m₃ (Fin.castAdd m₂ x₁)) ∨
      (∃ x₂ : Fin m₂, i = Fin.castAdd m₃ (Fin.natAdd m₁ x₂)) ∨
        (∃ x₃ : Fin m₃, i = Fin.natAdd (m₁ + m₂) x₃) := by
  rcases hpi : finSumFinEquiv.symm i with p | x₃
  · rcases hp : finSumFinEquiv.symm p with x₁ | x₂
    · left; refine ⟨x₁, ?_⟩
      calc i = finSumFinEquiv (Sum.inl p) := by rw [← hpi, finSumFinEquiv.apply_symm_apply]
        _ = Fin.castAdd m₃ p := finSumFinEquiv_apply_left p
        _ = Fin.castAdd m₃ (Fin.castAdd m₂ x₁) := by
          rw [← finSumFinEquiv_apply_left x₁, ← hp, finSumFinEquiv.apply_symm_apply]
    · right; left; refine ⟨x₂, ?_⟩
      calc i = finSumFinEquiv (Sum.inl p) := by rw [← hpi, finSumFinEquiv.apply_symm_apply]
        _ = Fin.castAdd m₃ p := finSumFinEquiv_apply_left p
        _ = Fin.castAdd m₃ (Fin.natAdd m₁ x₂) := by
          rw [← finSumFinEquiv_apply_right x₂, ← hp, finSumFinEquiv.apply_symm_apply]
  · right; right; refine ⟨x₃, ?_⟩
    calc i = finSumFinEquiv (Sum.inr x₃) := by rw [← hpi, finSumFinEquiv.apply_symm_apply]
      _ = Fin.natAdd (m₁ + m₂) x₃ := finSumFinEquiv_apply_right x₃

/-- Associativity of direct sum `(A ⊕ₘ B) ⊕ₘ C ≅ A ⊕ₘ (B ⊕ₘ C)`. -/
theorem nonnegMatrixCong_directSum_assoc (A B C : NonnegMatrix) :
    NonnegMatrixCong ((A ⊕ₘ B) ⊕ₘ C) (A ⊕ₘ (B ⊕ₘ C)) := by
  rw [nonnegMatrixCong_iff]
  refine ⟨Nat.add_assoc A.rows B.rows C.rows, Nat.add_assoc A.cols B.cols C.cols, 1, 1, ?_⟩
  change directSumMat (directSumMat A.val B.val) C.val =
    Matrix.reindex (finCongr (Nat.add_assoc A.rows B.rows C.rows).symm)
      (finCongr (Nat.add_assoc A.cols B.cols C.cols).symm)
      ((1 : glPlus (A.rows + (B.rows + C.rows))).1.1 *
        directSumMat A.val (directSumMat B.val C.val) *
        (1 : glPlus (A.cols + (B.cols + C.cols))).1.1ᵀ)
  ext i j
  simp only [Subgroup.coe_one, Units.val_one, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm]
  have h1 : ∀ {m₁ m₂ m₃ : ℕ} (h : m₁ + m₂ + m₃ = m₁ + (m₂ + m₃)) (x : Fin m₁),
      finCongr h (Fin.castAdd m₃ (Fin.castAdd m₂ x)) = Fin.castAdd (m₂ + m₃) x := by
    intro _ _ _ _ _; ext; simp
  have h2 : ∀ {m₁ m₂ m₃ : ℕ} (h : m₁ + m₂ + m₃ = m₁ + (m₂ + m₃)) (x : Fin m₂),
      finCongr h (Fin.castAdd m₃ (Fin.natAdd m₁ x)) = Fin.natAdd m₁ (Fin.castAdd m₃ x) := by
    intro _ _ _ _ _; ext; simp
  have h3 : ∀ {m₁ m₂ m₃ : ℕ} (h : m₁ + m₂ + m₃ = m₁ + (m₂ + m₃)) (x : Fin m₃),
      finCongr h (Fin.natAdd (m₁ + m₂) x) = Fin.natAdd m₁ (Fin.natAdd m₂ x) := by
    intro _ _ _ _ _; ext; simp; omega
  rcases finSum_three_cases i with ⟨x₁, rfl⟩ | ⟨x₂, rfl⟩ | ⟨x₃, rfl⟩ <;>
    rcases finSum_three_cases j with ⟨y₁, rfl⟩ | ⟨y₂, rfl⟩ | ⟨y₃, rfl⟩ <;>
    simp [h1, h2, h3]

/-- Commutativity of Kronecker product `A ⊗ₘ B ≅ B ⊗ₘ A`. -/
theorem nonnegMatrixCong_kron_comm (A B : NonnegMatrix) :
    NonnegMatrixCong (A ⊗ₘ B) (B ⊗ₘ A) := by
  let eR : Fin (B.rows * A.rows) ≃ Fin (A.rows * B.rows) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin B.rows) (Fin A.rows)).trans finProdFinEquiv)
  let eC : Fin (B.cols * A.cols) ≃ Fin (A.cols * B.cols) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin B.cols) (Fin A.cols)).trans finProdFinEquiv)
  let B' : NonnegMatrix := ⟨B.rows * A.rows, B.cols * A.cols, kronMat B.val A.val,
    kronMat_nonneg B.nonneg A.nonneg⟩
  have hB' : B' = B ⊗ₘ A := rfl
  have heq : A ⊗ₘ B = toNonnegMatrix (Matrix.reindex eR eC B'.val)
      ((isEntrywiseNonneg_reindex_iff eR eC).mpr B'.nonneg) := by
    refine NonnegMatrix.ext_val rfl rfl ?_
    change kronMat A.val B.val = Matrix.reindex (finCongr rfl) (finCongr rfl)
      (Matrix.reindex eR eC (kronMat B.val A.val))
    rw [reindex_finCongr_rfl]
    ext i j
    simp only [kronMat_apply, Matrix.reindex_apply]
    rcases hi : finProdFinEquiv.symm i with ⟨i₁, i₂⟩
    rcases hj : finProdFinEquiv.symm j with ⟨j₁, j₂⟩
    have hi' : i = finProdFinEquiv (i₁, i₂) := by
      rw [← hi, finProdFinEquiv.apply_symm_apply]
    have hj' : j = finProdFinEquiv (j₁, j₂) := by
      rw [← hj, finProdFinEquiv.apply_symm_apply]
    simp [hi', hj', eR, eC]
    ring
  rw [heq, ← hB']
  exact nonnegMatrixCong_reindex B' eR eC

private lemma finProd_sum_left_cases {m₁ m₂ m₃ : ℕ} (i : Fin ((m₁ + m₂) * m₃)) :
    (∃ x₁ : Fin m₁, ∃ x₃ : Fin m₃, i = finProdFinEquiv (Fin.castAdd m₂ x₁, x₃)) ∨
      (∃ x₂ : Fin m₂, ∃ x₃ : Fin m₃, i = finProdFinEquiv (Fin.natAdd m₁ x₂, x₃)) := by
  rcases hpi : finProdFinEquiv.symm i with ⟨p, x₃⟩
  rcases hp : finSumFinEquiv.symm p with x₁ | x₂
  · left; refine ⟨x₁, x₃, ?_⟩
    rw [← finSumFinEquiv_apply_left x₁, ← hp, finSumFinEquiv.apply_symm_apply, ← hpi,
      finProdFinEquiv.apply_symm_apply]
  · right; refine ⟨x₂, x₃, ?_⟩
    rw [← finSumFinEquiv_apply_right x₂, ← hp, finSumFinEquiv.apply_symm_apply, ← hpi,
      finProdFinEquiv.apply_symm_apply]

/-- Right distributivity of Kronecker product over direct sum:
`(A ⊕ₘ B) ⊗ₘ C ≅ (A ⊗ₘ C) ⊕ₘ (B ⊗ₘ C)`. -/
theorem nonnegMatrixCong_kron_distrib_right (A B C : NonnegMatrix) :
    NonnegMatrixCong ((A ⊕ₘ B) ⊗ₘ C) ((A ⊗ₘ C) ⊕ₘ (B ⊗ₘ C)) := by
  rw [nonnegMatrixCong_iff]
  refine ⟨Nat.add_mul A.rows B.rows C.rows, Nat.add_mul A.cols B.cols C.cols, 1, 1, ?_⟩
  change kronMat (directSumMat A.val B.val) C.val =
    Matrix.reindex (finCongr (Nat.add_mul A.rows B.rows C.rows).symm)
      (finCongr (Nat.add_mul A.cols B.cols C.cols).symm)
      ((1 : glPlus (A.rows * C.rows + B.rows * C.rows)).1.1 *
        directSumMat (kronMat A.val C.val) (kronMat B.val C.val) *
        (1 : glPlus (A.cols * C.cols + B.cols * C.cols)).1.1ᵀ)
  ext i j
  simp only [Subgroup.coe_one, Units.val_one, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm]
  have h1 : ∀ {m₁ m₂ m₃ : ℕ} (h : (m₁ + m₂) * m₃ = m₁ * m₃ + m₂ * m₃)
      (x₁ : Fin m₁) (x₃ : Fin m₃),
      finCongr h (finProdFinEquiv (Fin.castAdd m₂ x₁, x₃)) =
        Fin.castAdd (m₂ * m₃) (finProdFinEquiv (x₁, x₃)) := by
    intro _ _ _ _ _ _; ext; simp [finProdFinEquiv]
  have h2 : ∀ {m₁ m₂ m₃ : ℕ} (h : (m₁ + m₂) * m₃ = m₁ * m₃ + m₂ * m₃)
      (x₂ : Fin m₂) (x₃ : Fin m₃),
      finCongr h (finProdFinEquiv (Fin.natAdd m₁ x₂, x₃)) =
        Fin.natAdd (m₁ * m₃) (finProdFinEquiv (x₂, x₃)) := by
    intro _ _ _ _ _ _; ext; simp [finProdFinEquiv]; ring
  rcases finProd_sum_left_cases i with ⟨x₁, x₃, rfl⟩ | ⟨x₂, x₃, rfl⟩ <;>
    rcases finProd_sum_left_cases j with ⟨y₁, y₃, rfl⟩ | ⟨y₂, y₃, rfl⟩ <;>
    simp [h1, h2]

/-- Left distributivity of Kronecker product over direct sum up to congruence:
`A ⊗ₘ (B ⊕ₘ C) ≅ (A ⊗ₘ B) ⊕ₘ (A ⊗ₘ C)`. -/
theorem nonnegMatrixCong_kron_distrib_left (A B C : NonnegMatrix) :
    NonnegMatrixCong (A ⊗ₘ (B ⊕ₘ C)) ((A ⊗ₘ B) ⊕ₘ (A ⊗ₘ C)) :=
  nonnegMatrixCong_trans (nonnegMatrixCong_kron_comm A (B ⊕ₘ C))
    (nonnegMatrixCong_trans (nonnegMatrixCong_kron_distrib_right B C A)
      ((nonnegMatrixCong_kron_comm B A).directSum (nonnegMatrixCong_kron_comm C A)))

/-- Block decomposition `idMat (n + 1) ≅ idMat n ⊕ₘ idMat 1`. -/
theorem nonnegMatrixCong_idMat_succ (n : ℕ) :
    NonnegMatrixCong (idMat (n + 1)) (idMat n ⊕ₘ idMat 1) := by
  rw [nonnegMatrixCong_iff]
  refine ⟨rfl, rfl, 1, 1, ?_⟩
  change (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
    Matrix.reindex (finCongr (rfl : n + 1 = n + 1).symm)
      (finCongr (rfl : n + 1 = n + 1).symm)
      ((1 : glPlus (n + 1)).1.1 *
        directSumMat (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) *
        (1 : glPlus (n + 1)).1.1ᵀ)
  rw [reindex_finCongr_rfl]; simp

/-- Congruent nonnegative matrices are stably equivalent: `A ≅ B → A ∼ B`. -/
theorem NonnegMatrixCong.nonnegMatrixEquiv {A B : NonnegMatrix} (h : NonnegMatrixCong A B) :
    NonnegMatrixEquiv A B :=
  (nonnegMatrixEquiv_iff).mpr ⟨0, 0, 0, 0, h.directSum (nonnegMatrixCong_refl (zeroMat 0 0))⟩

/-- Reflexivity of `NonnegMatrixEquiv` (`∼`). -/
theorem nonnegMatrixEquiv_refl (A : NonnegMatrix) : NonnegMatrixEquiv A A :=
  (nonnegMatrixCong_refl A).nonnegMatrixEquiv

/-- Symmetry of `NonnegMatrixEquiv` (`∼`). -/
theorem nonnegMatrixEquiv_symm {A B : NonnegMatrix} (h : NonnegMatrixEquiv A B) :
    NonnegMatrixEquiv B A := by
  rcases nonnegMatrixEquiv_iff.mp h with ⟨a₁, a₂, b₁, b₂, hcong⟩
  exact nonnegMatrixEquiv_iff.mpr ⟨b₁, b₂, a₁, a₂, nonnegMatrixCong_symm hcong⟩

/-- Transitivity of `NonnegMatrixEquiv` (`∼`). -/
theorem nonnegMatrixEquiv_trans {A B C : NonnegMatrix}
    (hAB : NonnegMatrixEquiv A B) (hBC : NonnegMatrixEquiv B C) :
    NonnegMatrixEquiv A C := by
  rcases nonnegMatrixEquiv_iff.mp hAB with ⟨a₁, a₂, b₁, b₂, h₁⟩
  rcases nonnegMatrixEquiv_iff.mp hBC with ⟨b₁', b₂', c₁, c₂, h₂⟩
  have hL : NonnegMatrixCong (A ⊕ₘ zeroMat (a₁ + b₁') (a₂ + b₂'))
      ((A ⊕ₘ zeroMat a₁ a₂) ⊕ₘ zeroMat b₁' b₂') := by
    have hz : zeroMat (a₁ + b₁') (a₂ + b₂') = zeroMat a₁ a₂ ⊕ₘ zeroMat b₁' b₂' := by
      ext <;> simp [directSumMat_zero_zero]
    rw [hz]
    exact nonnegMatrixCong_symm (nonnegMatrixCong_directSum_assoc A _ _)
  have hM₁ : NonnegMatrixCong ((A ⊕ₘ zeroMat a₁ a₂) ⊕ₘ zeroMat b₁' b₂')
      ((B ⊕ₘ zeroMat b₁ b₂) ⊕ₘ zeroMat b₁' b₂') :=
    h₁.directSum (nonnegMatrixCong_refl _)
  have hM₂ : NonnegMatrixCong ((B ⊕ₘ zeroMat b₁ b₂) ⊕ₘ zeroMat b₁' b₂')
      ((B ⊕ₘ zeroMat b₁' b₂') ⊕ₘ zeroMat b₁ b₂) :=
    nonnegMatrixCong_trans (nonnegMatrixCong_directSum_assoc B _ _)
      (nonnegMatrixCong_trans
        ((nonnegMatrixCong_refl B).directSum (nonnegMatrixCong_zeroMat_comm b₁ b₂ b₁' b₂'))
        (nonnegMatrixCong_symm (nonnegMatrixCong_directSum_assoc B _ _)))
  have hM₃ : NonnegMatrixCong ((B ⊕ₘ zeroMat b₁' b₂') ⊕ₘ zeroMat b₁ b₂)
      ((C ⊕ₘ zeroMat c₁ c₂) ⊕ₘ zeroMat b₁ b₂) :=
    h₂.directSum (nonnegMatrixCong_refl _)
  have hR : NonnegMatrixCong ((C ⊕ₘ zeroMat c₁ c₂) ⊕ₘ zeroMat b₁ b₂)
      (C ⊕ₘ zeroMat (c₁ + b₁) (c₂ + b₂)) := by
    have hz : zeroMat (c₁ + b₁) (c₂ + b₂) = zeroMat c₁ c₂ ⊕ₘ zeroMat b₁ b₂ := by
      ext <;> simp [directSumMat_zero_zero]
    rw [hz]
    exact nonnegMatrixCong_directSum_assoc C _ _
  exact nonnegMatrixEquiv_iff.mpr ⟨a₁ + b₁', a₂ + b₂', c₁ + b₁, c₂ + b₂,
    nonnegMatrixCong_trans hL
      (nonnegMatrixCong_trans hM₁ (nonnegMatrixCong_trans hM₂ (nonnegMatrixCong_trans hM₃ hR)))⟩

/-- `NonnegMatrixEquiv` is an equivalence relation on `NonnegMatrix`. -/
theorem equivalence_nonnegMatrixEquiv : Equivalence NonnegMatrixEquiv :=
  ⟨nonnegMatrixEquiv_refl, fun h ↦ nonnegMatrixEquiv_symm h,
    fun h₁ h₂ ↦ nonnegMatrixEquiv_trans h₁ h₂⟩

/-- Setoid of nonnegative matrices modulo stable congruence equivalence `∼`. -/
@[expose] def nonnegMatrixSetoid : Setoid NonnegMatrix :=
  ⟨NonnegMatrixEquiv, equivalence_nonnegMatrixEquiv⟩

/-- Any two zero matrices are stably equivalent: `zeroMat m₁ n₁ ∼ zeroMat m₂ n₂`. -/
theorem nonnegMatrixEquiv_zeroMat (m₁ n₁ m₂ n₂ : ℕ) :
    NonnegMatrixEquiv (zeroMat m₁ n₁) (zeroMat m₂ n₂) :=
  nonnegMatrixEquiv_iff.mpr ⟨m₂, n₂, m₁, n₁, nonnegMatrixCong_zeroMat_comm m₁ n₁ m₂ n₂⟩

/-- Padding on the right by a zero matrix yields an equivalent matrix: `A ⊕ₘ 0 ∼ A`. -/
theorem nonnegMatrixEquiv_directSum_zero_right (A : NonnegMatrix) (m n : ℕ) :
    NonnegMatrixEquiv (A ⊕ₘ zeroMat m n) A := by
  refine nonnegMatrixEquiv_iff.mpr ⟨0, 0, m, n, ?_⟩
  have hz : zeroMat m n ⊕ₘ zeroMat 0 0 = zeroMat m n := by
    ext <;> simp [directSumMat_zero_zero]
  have hassoc := nonnegMatrixCong_directSum_assoc A (zeroMat m n) (zeroMat 0 0)
  rw [hz] at hassoc
  exact hassoc

/-- Tensoring a zero matrix on the left with any matrix is equivalent to `zeroMat 0 0`. -/
theorem nonnegMatrixEquiv_zeroMat_kron (m n : ℕ) (A : NonnegMatrix) :
    NonnegMatrixEquiv ((zeroMat m n).kron A) (zeroMat 0 0) := by
  have hz : (zeroMat m n).kron A = zeroMat (m * A.rows) (n * A.cols) := by
    ext <;> simp [kronMat_def]
  rw [hz]
  exact nonnegMatrixEquiv_zeroMat (m * A.rows) (n * A.cols) 0 0

/-- `idMat 0` is equivalent to `zeroMat 0 0`. -/
theorem nonnegMatrixEquiv_idMat_zero : NonnegMatrixEquiv (idMat 0) (zeroMat 0 0) := by
  have h : idMat 0 = zeroMat 0 0 := by
    refine NonnegMatrix.ext_val rfl rfl ?_
    change (1 : Matrix (Fin 0) (Fin 0) ℝ) =
      Matrix.reindex (finCongr rfl) (finCongr rfl) (0 : Matrix (Fin 0) (Fin 0) ℝ)
    rw [reindex_finCongr_rfl]
    exact Subsingleton.elim _ _
  rw [h]
  exact nonnegMatrixEquiv_refl _

/-- Monotonicity of `nonnegRank` with respect to `≤₊`. -/
theorem nonnegMatrixLe_mono_nonnegRank {A B : NonnegMatrix} (h : A ≤₊ B) :
    nonnegRank A.val ≤ nonnegRank B.val := by
  rw [nonnegMatrixLe_iff] at h
  rcases h with ⟨X, Y, hX, hY, hEq⟩
  rw [nonnegRank_le_iff A.nonneg]
  obtain ⟨B₁, B₂, hB₁, hB₂, hBEq⟩ := exists_factorization_nonnegRank B.nonneg
  refine ⟨X * B₁, B₂ * Yᵀ, hX.mul hB₁, hB₂.mul hY.transpose, ?_⟩
  rw [hEq]
  conv_lhs => rw [hBEq]
  simp only [Matrix.mul_assoc]

/-- Monotonicity of `nonnegSubrank` with respect to `≤₊`. -/
theorem nonnegMatrixLe_mono_nonnegSubrank {A B : NonnegMatrix} (h : A ≤₊ B) :
    nonnegSubrank A.val ≤ nonnegSubrank B.val := by
  rw [le_nonnegSubrank_iff_nonnegMatrixLe B.nonneg]
  exact nonnegMatrixLe_trans ((le_nonnegSubrank_iff_nonnegMatrixLe A.nonneg).mp le_rfl) h

/-- `A ≤₊ A ⊕ₘ zeroMat p q`. -/
theorem nonnegMatrixLe_directSum_zero_right (A : NonnegMatrix) (p q : ℕ) :
    A ≤₊ A ⊕ₘ zeroMat p q := by
  rw [nonnegMatrixLe_iff]
  change ∃ (X : Matrix (Fin A.rows) (Fin (A.rows + p)) ℝ)
      (Y : Matrix (Fin A.cols) (Fin (A.cols + q)) ℝ),
      X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧
        A.val = X * directSumMat A.val (0 : Matrix (Fin p) (Fin q) ℝ) * Yᵀ
  let X : Matrix (Fin A.rows) (Fin (A.rows + p)) ℝ :=
    Matrix.of fun i k ↦ if Fin.castAdd p i = k then 1 else 0
  let Y : Matrix (Fin A.cols) (Fin (A.cols + q)) ℝ :=
    Matrix.of fun j l ↦ if Fin.castAdd q j = l then 1 else 0
  have hX : X.IsEntrywiseNonneg := fun i k ↦ by
    dsimp only [X, Matrix.of_apply]; split_ifs <;> norm_num
  have hY : Y.IsEntrywiseNonneg := fun j l ↦ by
    dsimp only [Y, Matrix.of_apply]; split_ifs <;> norm_num
  refine ⟨X, Y, hX, hY, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hL : ∀ l : Fin (A.cols + q),
      (∑ k : Fin (A.rows + p), X i k * directSumMat A.val (0 : Matrix (Fin p) (Fin q) ℝ) k l) =
        directSumMat A.val (0 : Matrix (Fin p) (Fin q) ℝ) (Fin.castAdd p i) l := fun l ↦ by
    have hterm : ∀ k : Fin (A.rows + p),
        X i k * directSumMat A.val (0 : Matrix (Fin p) (Fin q) ℝ) k l =
          if k = Fin.castAdd p i then directSumMat A.val (0 : Matrix (Fin p) (Fin q) ℝ) k l
          else 0 :=
      fun k ↦ by
        dsimp only [X, Matrix.of_apply]
        by_cases hk : k = Fin.castAdd p i <;> simp [hk, eq_comm]
    simp [hterm]
  simp_rw [hL]
  have hR : ∀ l : Fin (A.cols + q),
      directSumMat A.val (0 : Matrix (Fin p) (Fin q) ℝ) (Fin.castAdd p i) l * Y j l =
        if l = Fin.castAdd q j then A.val i j else 0 := fun l ↦ by
    dsimp only [Y, Matrix.of_apply]
    by_cases hl : l = Fin.castAdd q j
    · subst hl; simp
    · simp [hl, eq_comm]
  simp [hR]

/-- `A ⊕ₘ zeroMat p q ≤₊ A`. -/
theorem directSum_zero_nonnegMatrixLe (A : NonnegMatrix) (p q : ℕ) :
    A ⊕ₘ zeroMat p q ≤₊ A := by
  rw [nonnegMatrixLe_iff]
  change ∃ (X : Matrix (Fin (A.rows + p)) (Fin A.rows) ℝ)
      (Y : Matrix (Fin (A.cols + q)) (Fin A.cols) ℝ),
      X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧
        directSumMat A.val (0 : Matrix (Fin p) (Fin q) ℝ) = X * A.val * Yᵀ
  let X : Matrix (Fin (A.rows + p)) (Fin A.rows) ℝ :=
    Matrix.of fun k i ↦ if k = Fin.castAdd p i then 1 else 0
  let Y : Matrix (Fin (A.cols + q)) (Fin A.cols) ℝ :=
    Matrix.of fun l j ↦ if l = Fin.castAdd q j then 1 else 0
  have hX : X.IsEntrywiseNonneg := fun k i ↦ by
    dsimp only [X, Matrix.of_apply]; split_ifs <;> norm_num
  have hY : Y.IsEntrywiseNonneg := fun l j ↦ by
    dsimp only [Y, Matrix.of_apply]; split_ifs <;> norm_num
  refine ⟨X, Y, hX, hY, ?_⟩
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rcases hsk : finSumFinEquiv.symm k with i | i'
  · have hk : k = Fin.castAdd p i := by
      rw [← finSumFinEquiv_apply_left i, ← hsk, finSumFinEquiv.apply_symm_apply]
    subst hk
    have hL : ∀ j : Fin A.cols, (∑ i₁ : Fin A.rows, X (Fin.castAdd p i) i₁ * A.val i₁ j) =
        A.val i j := fun j ↦ by
      have hterm : ∀ i₁ : Fin A.rows, X (Fin.castAdd p i) i₁ * A.val i₁ j =
          if i₁ = i then A.val i₁ j else 0 := fun i₁ ↦ by
        dsimp only [X, Matrix.of_apply]
        simp [Fin.ext_iff, eq_comm]
      simp [hterm]
    simp_rw [hL]
    rcases hsl : finSumFinEquiv.symm l with j | j'
    · have hl : l = Fin.castAdd q j := by
        rw [← finSumFinEquiv_apply_left j, ← hsl, finSumFinEquiv.apply_symm_apply]
      subst hl
      have hterm : ∀ j₁ : Fin A.cols, A.val i j₁ * Y (Fin.castAdd q j) j₁ =
          if j₁ = j then A.val i j₁ else 0 := fun j₁ ↦ by
        dsimp only [Y, Matrix.of_apply]
        simp [Fin.ext_iff, eq_comm]
      simp [hterm]
    · have hl : l = Fin.natAdd A.cols j' := by
        rw [← finSumFinEquiv_apply_right j', ← hsl, finSumFinEquiv.apply_symm_apply]
      subst hl
      have hY0 : ∀ j₁ : Fin A.cols, Y (Fin.natAdd A.cols j') j₁ = 0 := fun j₁ ↦ by
        dsimp only [Y, Matrix.of_apply]
        split_ifs with h
        · exfalso; have := congrArg Fin.val h; have := j₁.isLt; simp at *; omega
        · rfl
      simp [hY0]
  · have hk : k = Fin.natAdd A.rows i' := by
      rw [← finSumFinEquiv_apply_right i', ← hsk, finSumFinEquiv.apply_symm_apply]
    subst hk
    have hX0 : ∀ i₁ : Fin A.rows, X (Fin.natAdd A.rows i') i₁ = 0 := fun i₁ ↦ by
      dsimp only [X, Matrix.of_apply]
      split_ifs with h
      · exfalso; have := congrArg Fin.val h; have := i₁.isLt; simp at *; omega
      · rfl
    simp only [hX0, zero_mul, Finset.sum_const_zero]
    rcases hsl : finSumFinEquiv.symm l with j | j'
    · have hl : l = Fin.castAdd q j := by
        rw [← finSumFinEquiv_apply_left j, ← hsl, finSumFinEquiv.apply_symm_apply]
      subst hl; simp
    · have hl : l = Fin.natAdd A.cols j' := by
        rw [← finSumFinEquiv_apply_right j', ← hsl, finSumFinEquiv.apply_symm_apply]
      subst hl; simp

/-- Padding a nonnegative matrix with a zero block preserves nonnegative rank. -/
theorem nonnegRank_directSumMat_zero_right {m n p q : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsEntrywiseNonneg) :
    nonnegRank (directSumMat A (0 : Matrix (Fin p) (Fin q) ℝ)) = nonnegRank A := by
  let M := toNonnegMatrix A hA
  have h1 : nonnegRank (M ⊕ₘ zeroMat p q).val ≤ nonnegRank M.val :=
    nonnegMatrixLe_mono_nonnegRank (directSum_zero_nonnegMatrixLe M p q)
  have h2 : nonnegRank M.val ≤ nonnegRank (M ⊕ₘ zeroMat p q).val :=
    nonnegMatrixLe_mono_nonnegRank (nonnegMatrixLe_directSum_zero_right M p q)
  exact le_antisymm h1 h2

/-- Stable equivalence `A ∼ B` preserves nonnegative rank: `R_+(A) = R_+(B)`. -/
theorem NonnegMatrixEquiv.nonnegRank_eq {A B : NonnegMatrix} (h : NonnegMatrixEquiv A B) :
    nonnegRank A.val = nonnegRank B.val := by
  rcases nonnegMatrixEquiv_iff.mp h with ⟨a₁, a₂, b₁, b₂, hcong⟩
  have hL : nonnegRank (A ⊕ₘ zeroMat a₁ a₂).val = nonnegRank A.val :=
    nonnegRank_directSumMat_zero_right A.nonneg
  have hR : nonnegRank (B ⊕ₘ zeroMat b₁ b₂).val = nonnegRank B.val :=
    nonnegRank_directSumMat_zero_right B.nonneg
  rw [← hL, ← hR, hcong.nonnegRank_eq]

/-- Stable equivalence `A ∼ B` preserves nonnegative subrank: `Q_+(A) = Q_+(B)`. -/
theorem NonnegMatrixEquiv.nonnegSubrank_eq {A B : NonnegMatrix} (h : NonnegMatrixEquiv A B) :
    nonnegSubrank A.val = nonnegSubrank B.val := by
  rcases nonnegMatrixEquiv_iff.mp h with ⟨a₁, a₂, b₁, b₂, hcong⟩
  have hAB : A ≤₊ B :=
    nonnegMatrixLe_trans (nonnegMatrixLe_directSum_zero_right A a₁ a₂)
      (nonnegMatrixLe_trans hcong.nonnegMatrixLe (directSum_zero_nonnegMatrixLe B b₁ b₂))
  have hBA : B ≤₊ A :=
    nonnegMatrixLe_trans (nonnegMatrixLe_directSum_zero_right B b₁ b₂)
      (nonnegMatrixLe_trans (nonnegMatrixCong_symm hcong).nonnegMatrixLe
        (directSum_zero_nonnegMatrixLe A a₁ a₂))
  exact le_antisymm
    (nonnegMatrixLe_mono_nonnegSubrank hAB) (nonnegMatrixLe_mono_nonnegSubrank hBA)

end EquivAndStructure

/-! ### 3. Quotient Semiring `𝕄₊` -/

section QuotientSemiring

/-- Well-definedness of direct sum under stable equivalence `∼`. -/
theorem NonnegMatrixEquiv.directSum {A A' B B' : NonnegMatrix}
    (hA : NonnegMatrixEquiv A A') (hB : NonnegMatrixEquiv B B') :
    NonnegMatrixEquiv (A ⊕ₘ B) (A' ⊕ₘ B') := by
  rcases nonnegMatrixEquiv_iff.mp hA with ⟨a₁, a₂, a₁', a₂', h₁⟩
  rcases nonnegMatrixEquiv_iff.mp hB with ⟨b₁, b₂, b₁', b₂', h₂⟩
  have swapMiddle : ∀ P Q R S : NonnegMatrix,
      NonnegMatrixCong ((P ⊕ₘ Q) ⊕ₘ (R ⊕ₘ S)) ((P ⊕ₘ R) ⊕ₘ (Q ⊕ₘ S)) := by
    intro P Q R S
    refine nonnegMatrixCong_trans (nonnegMatrixCong_directSum_assoc P Q (R ⊕ₘ S)) ?_
    refine nonnegMatrixCong_trans ((nonnegMatrixCong_refl P).directSum
      (nonnegMatrixCong_symm (nonnegMatrixCong_directSum_assoc Q R S))) ?_
    refine nonnegMatrixCong_trans ((nonnegMatrixCong_refl P).directSum
      ((nonnegMatrixCong_directSum_comm Q R).directSum (nonnegMatrixCong_refl S))) ?_
    refine nonnegMatrixCong_trans ((nonnegMatrixCong_refl P).directSum
      (nonnegMatrixCong_directSum_assoc R Q S)) ?_
    exact nonnegMatrixCong_symm (nonnegMatrixCong_directSum_assoc P R (Q ⊕ₘ S))
  have hL : NonnegMatrixCong ((A ⊕ₘ B) ⊕ₘ zeroMat (a₁ + b₁) (a₂ + b₂))
      ((A ⊕ₘ zeroMat a₁ a₂) ⊕ₘ (B ⊕ₘ zeroMat b₁ b₂)) := by
    have hz : zeroMat (a₁ + b₁) (a₂ + b₂) = zeroMat a₁ a₂ ⊕ₘ zeroMat b₁ b₂ := by
      ext <;> simp [directSumMat_zero_zero]
    rw [hz]
    exact swapMiddle A B _ _
  have hM : NonnegMatrixCong ((A ⊕ₘ zeroMat a₁ a₂) ⊕ₘ (B ⊕ₘ zeroMat b₁ b₂))
      ((A' ⊕ₘ zeroMat a₁' a₂') ⊕ₘ (B' ⊕ₘ zeroMat b₁' b₂')) :=
    h₁.directSum h₂
  have hR : NonnegMatrixCong ((A' ⊕ₘ zeroMat a₁' a₂') ⊕ₘ (B' ⊕ₘ zeroMat b₁' b₂'))
      ((A' ⊕ₘ B') ⊕ₘ zeroMat (a₁' + b₁') (a₂' + b₂')) := by
    have hz : zeroMat (a₁' + b₁') (a₂' + b₂') = zeroMat a₁' a₂' ⊕ₘ zeroMat b₁' b₂' := by
      ext <;> simp [directSumMat_zero_zero]
    rw [hz]
    exact swapMiddle A' _ B' _
  exact nonnegMatrixEquiv_iff.mpr ⟨a₁ + b₁, a₂ + b₂, a₁' + b₁', a₂' + b₂',
    nonnegMatrixCong_trans hL (nonnegMatrixCong_trans hM hR)⟩

private lemma kron_zeroMat_left (m n : ℕ) (A : NonnegMatrix) :
    (zeroMat m n).kron A = zeroMat (m * A.rows) (n * A.cols) := by
  ext <;> simp [kronMat_def]

private lemma kron_zeroMat_right (A : NonnegMatrix) (m n : ℕ) :
    A.kron (zeroMat m n) = zeroMat (A.rows * m) (A.cols * n) := by
  ext <;> simp [kronMat_def]

private lemma kron_directSum_zero_decomp (A B : NonnegMatrix) (a₁ a₂ b₁ b₂ : ℕ) :
    NonnegMatrixCong ((A ⊕ₘ zeroMat a₁ a₂) ⊗ₘ (B ⊕ₘ zeroMat b₁ b₂))
      ((A ⊗ₘ B) ⊕ₘ
        zeroMat (A.rows * b₁ + a₁ * (B.rows + b₁)) (A.cols * b₂ + a₂ * (B.cols + b₂))) := by
  refine nonnegMatrixCong_trans
    (nonnegMatrixCong_kron_distrib_right A (zeroMat a₁ a₂) (B ⊕ₘ zeroMat b₁ b₂)) ?_
  refine nonnegMatrixCong_trans
    ((nonnegMatrixCong_kron_distrib_left A B (zeroMat b₁ b₂)).directSum
      (nonnegMatrixCong_refl _)) ?_
  refine nonnegMatrixCong_trans (nonnegMatrixCong_directSum_assoc (A ⊗ₘ B) _ _) ?_
  apply (nonnegMatrixCong_refl (A ⊗ₘ B)).directSum
  rw [kron_zeroMat_right, kron_zeroMat_left]
  simp only [NonnegMatrix.directSum_rows, NonnegMatrix.directSum_cols,
    zeroMat_rows, zeroMat_cols]
  have hsum : zeroMat (A.rows * b₁) (A.cols * b₂) ⊕ₘ
      zeroMat (a₁ * (B.rows + b₁)) (a₂ * (B.cols + b₂)) =
      zeroMat (A.rows * b₁ + a₁ * (B.rows + b₁)) (A.cols * b₂ + a₂ * (B.cols + b₂)) := by
    ext <;> simp [directSumMat_zero_zero]
  rw [hsum]
  exact nonnegMatrixCong_refl _

/-- Well-definedness of Kronecker product under stable equivalence `∼`. -/
theorem NonnegMatrixEquiv.kron {A A' B B' : NonnegMatrix}
    (hA : NonnegMatrixEquiv A A') (hB : NonnegMatrixEquiv B B') :
    NonnegMatrixEquiv (A ⊗ₘ B) (A' ⊗ₘ B') := by
  rcases nonnegMatrixEquiv_iff.mp hA with ⟨a₁, a₂, a₁', a₂', h₁⟩
  rcases nonnegMatrixEquiv_iff.mp hB with ⟨b₁, b₂, b₁', b₂', h₂⟩
  have hM : NonnegMatrixCong ((A ⊕ₘ zeroMat a₁ a₂) ⊗ₘ (B ⊕ₘ zeroMat b₁ b₂))
      ((A' ⊕ₘ zeroMat a₁' a₂') ⊗ₘ (B' ⊕ₘ zeroMat b₁' b₂')) := h₁.kron h₂
  have hL := kron_directSum_zero_decomp A B a₁ a₂ b₁ b₂
  have hR := kron_directSum_zero_decomp A' B' a₁' a₂' b₁' b₂'
  exact nonnegMatrixEquiv_iff.mpr ⟨_, _, _, _,
    nonnegMatrixCong_trans (nonnegMatrixCong_symm hL) (nonnegMatrixCong_trans hM hR)⟩

/-- Quotient of nonnegative matrices modulo stable congruence equivalence `∼` (`𝕄₊`). -/
abbrev NonnegMatrixQuot : Type := Quotient nonnegMatrixSetoid

/-- Canonical quotient map `NonnegMatrix → NonnegMatrixQuot`. -/
@[expose] def toQuot (A : NonnegMatrix) : NonnegMatrixQuot := Quotient.mk nonnegMatrixSetoid A

/-- Induction principle on `NonnegMatrixQuot`. -/
theorem NonnegMatrixQuot.ind {motive : NonnegMatrixQuot → Prop}
    (h : ∀ A : NonnegMatrix, motive (toQuot A)) (x : NonnegMatrixQuot) : motive x :=
  Quotient.ind h x

/-- Every element of `NonnegMatrixQuot` has a `NonnegMatrix` representative. -/
theorem NonnegMatrixQuot.exists_rep (x : NonnegMatrixQuot) : ∃ A : NonnegMatrix, toQuot A = x :=
  Quotient.exists_rep x

/-- Lift a `∼`-invariant map on `NonnegMatrix` to `NonnegMatrixQuot`. -/
def NonnegMatrixQuot.lift {α : Type*} (f : NonnegMatrix → α)
    (hf : ∀ A B, NonnegMatrixEquiv A B → f A = f B) : NonnegMatrixQuot → α :=
  Quotient.lift f hf

@[simp] theorem NonnegMatrixQuot.lift_toQuot {α : Type*} (f : NonnegMatrix → α)
    (hf : ∀ A B, NonnegMatrixEquiv A B → f A = f B) (A : NonnegMatrix) :
    NonnegMatrixQuot.lift f hf (toQuot A) = f A := by rfl

/-- Equality in `NonnegMatrixQuot` is equivalent to `NonnegMatrixEquiv` (`∼`). -/
@[simp] theorem toQuot_eq_iff {A B : NonnegMatrix} :
    toQuot A = toQuot B ↔ NonnegMatrixEquiv A B :=
  Quotient.eq (r := nonnegMatrixSetoid)

/-- Zero element `[zeroMat 0 0]` in `NonnegMatrixQuot`. -/
instance instZeroNonnegMatrixQuot : Zero NonnegMatrixQuot := ⟨toQuot (zeroMat 0 0)⟩

/-- Multiplicative identity `[idMat 1]` in `NonnegMatrixQuot`. -/
instance instOneNonnegMatrixQuot : One NonnegMatrixQuot := ⟨toQuot (idMat 1)⟩

/-- Addition on `NonnegMatrixQuot` induced by block direct sum `⊕ₘ`. -/
instance instAddNonnegMatrixQuot : Add NonnegMatrixQuot :=
  ⟨Quotient.lift₂ (fun A B ↦ toQuot (A ⊕ₘ B)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (h₁.directSum h₂)⟩

/-- Multiplication on `NonnegMatrixQuot` induced by Kronecker product `⊗ₘ`. -/
instance instMulNonnegMatrixQuot : Mul NonnegMatrixQuot :=
  ⟨Quotient.lift₂ (fun A B ↦ toQuot (A ⊗ₘ B)) fun _ _ _ _ h₁ h₂ ↦
    Quotient.sound (h₁.kron h₂)⟩

/-- Natural number cast `n ↦ [idMat n]` in `NonnegMatrixQuot`. -/
instance instNatCastNonnegMatrixQuot : NatCast NonnegMatrixQuot := ⟨fun n ↦ toQuot (idMat n)⟩

/-- `NonnegMatrixQuot` (`𝕄₊`) with direct sum `+`, Kronecker product `*`, `[zeroMat 0 0]` as
`0`, and `[idMat 1]` as `1` is a commutative semiring, with
`(n : NonnegMatrixQuot) = toQuot (idMat n)`. -/
instance instCommSemiringNonnegMatrixQuot : CommSemiring NonnegMatrixQuot where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  natCast := Nat.cast
  nsmul := nsmulRec
  npow := npowRec
  add_assoc a b c := Quotient.inductionOn₃ a b c fun A B C ↦
    Quotient.sound (nonnegMatrixCong_directSum_assoc A B C).nonnegMatrixEquiv
  zero_add := Quotient.ind fun A ↦ by
    change toQuot (zeroMat 0 0 ⊕ₘ A) = toQuot A
    exact Quotient.sound (nonnegMatrixEquiv_trans
      (nonnegMatrixCong_directSum_comm (zeroMat 0 0) A).nonnegMatrixEquiv
      (nonnegMatrixEquiv_directSum_zero_right A 0 0))
  add_zero := Quotient.ind fun A ↦ by
    change toQuot (A ⊕ₘ zeroMat 0 0) = toQuot A
    exact Quotient.sound (nonnegMatrixEquiv_directSum_zero_right A 0 0)
  add_comm a b := Quotient.inductionOn₂ a b fun A B ↦
    Quotient.sound (nonnegMatrixCong_directSum_comm A B).nonnegMatrixEquiv
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun A B C ↦
    Quotient.sound (nonnegMatrixCong_kron_assoc A B C).nonnegMatrixEquiv
  one_mul := Quotient.ind fun A ↦ by
    change toQuot ((idMat 1).kron A) = toQuot A
    exact Quotient.sound (nonnegMatrixCong_idMat_one_kron A).nonnegMatrixEquiv
  mul_one := Quotient.ind fun A ↦ by
    change toQuot (A.kron (idMat 1)) = toQuot A
    exact Quotient.sound (nonnegMatrixCong_kron_idMat_one A).nonnegMatrixEquiv
  zero_mul := Quotient.ind fun A ↦ by
    change toQuot ((zeroMat 0 0).kron A) = toQuot (zeroMat 0 0)
    exact Quotient.sound (nonnegMatrixEquiv_zeroMat_kron 0 0 A)
  mul_zero := Quotient.ind fun A ↦ by
    change toQuot (A.kron (zeroMat 0 0)) = toQuot (zeroMat 0 0)
    exact Quotient.sound (nonnegMatrixEquiv_trans
      (nonnegMatrixCong_kron_comm A (zeroMat 0 0)).nonnegMatrixEquiv
      (nonnegMatrixEquiv_zeroMat_kron 0 0 A))
  left_distrib a b c := Quotient.inductionOn₃ a b c fun A B C ↦
    Quotient.sound (nonnegMatrixCong_kron_distrib_left A B C).nonnegMatrixEquiv
  right_distrib a b c := Quotient.inductionOn₃ a b c fun A B C ↦
    Quotient.sound (nonnegMatrixCong_kron_distrib_right A B C).nonnegMatrixEquiv
  mul_comm a b := Quotient.inductionOn₂ a b fun A B ↦
    Quotient.sound (nonnegMatrixCong_kron_comm A B).nonnegMatrixEquiv
  natCast_zero := Quotient.sound nonnegMatrixEquiv_idMat_zero
  natCast_succ n := Quotient.sound (nonnegMatrixCong_idMat_succ n).nonnegMatrixEquiv

@[simp] theorem toQuot_zeroMat (m n : ℕ) : toQuot (zeroMat m n) = 0 :=
  Quotient.sound (nonnegMatrixEquiv_zeroMat m n 0 0)

@[simp] theorem toQuot_idMat (n : ℕ) : toQuot (idMat n) = (n : NonnegMatrixQuot) := by rfl

theorem toQuot_idMat_one : toQuot (idMat 1) = 1 := by rfl

@[simp] theorem toQuot_directSum (A B : NonnegMatrix) :
    toQuot (A ⊕ₘ B) = toQuot A + toQuot B := by rfl

@[simp] theorem toQuot_kron (A B : NonnegMatrix) :
    toQuot (A ⊗ₘ B) = toQuot A * toQuot B := by rfl

@[simp] theorem toQuot_kronPow (A : NonnegMatrix) (k : ℕ) :
    toQuot (A.kronPow k) = (toQuot A) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

end QuotientSemiring

/-! ### 4. Quotient Strassen Preorder `≤₊` -/

section StrassenPreorder

/-- Compatibility of `≤₊` with stable congruence equivalence `∼`. -/
theorem NonnegMatrixEquiv.nonnegMatrixLe_congr {A A' B B' : NonnegMatrix}
    (hA : NonnegMatrixEquiv A A') (hB : NonnegMatrixEquiv B B') : A ≤₊ B ↔ A' ≤₊ B' := by
  have hle : ∀ {P P' : NonnegMatrix}, NonnegMatrixEquiv P P' → P ≤₊ P' := by
    intro P P' hPP'
    rcases nonnegMatrixEquiv_iff.mp hPP' with ⟨p₁, p₂, q₁, q₂, hcong⟩
    exact nonnegMatrixLe_trans (nonnegMatrixLe_directSum_zero_right P p₁ p₂)
      (nonnegMatrixLe_trans hcong.nonnegMatrixLe (directSum_zero_nonnegMatrixLe P' q₁ q₂))
  exact ⟨fun h ↦ nonnegMatrixLe_trans (hle (nonnegMatrixEquiv_symm hA))
      (nonnegMatrixLe_trans h (hle hB)),
    fun h ↦ nonnegMatrixLe_trans (hle hA)
      (nonnegMatrixLe_trans h (hle (nonnegMatrixEquiv_symm hB)))⟩

/-- Preorder on `NonnegMatrixQuot` induced by `nonnegMatrixLe` (`≤₊`). -/
instance instPreorderNonnegMatrixQuot : Preorder NonnegMatrixQuot where
  le := Quotient.lift₂ (fun A B ↦ A ≤₊ B) fun _ _ _ _ hA hB ↦
    propext (NonnegMatrixEquiv.nonnegMatrixLe_congr hA hB)
  le_refl := Quotient.ind nonnegMatrixLe_refl
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ ↦ nonnegMatrixLe_trans h₁ h₂

@[simp] theorem toQuot_le_toQuot_iff {A B : NonnegMatrix} :
    toQuot A ≤ toQuot B ↔ A ≤₊ B := by rfl

/-- `toQuot A = 0` in `NonnegMatrixQuot` if and only if `A.val = 0`. -/
theorem toQuot_eq_zero_iff {A : NonnegMatrix} : toQuot A = 0 ↔ A.val = 0 := by
  constructor
  · intro h
    have hle : A ≤₊ zeroMat 0 0 := by
      rw [← toQuot_le_toQuot_iff, toQuot_zeroMat]; exact h.le
    rw [nonnegMatrixLe_iff] at hle
    change ∃ (X : Matrix (Fin A.rows) (Fin 0) ℝ) (Y : Matrix (Fin A.cols) (Fin 0) ℝ),
      X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧
        A.val = X * (0 : Matrix (Fin 0) (Fin 0) ℝ) * Yᵀ at hle
    rcases hle with ⟨X, Y, _, _, hEq⟩
    simp [hEq]
  · intro h
    have hA : A = zeroMat A.rows A.cols := by ext <;> simp [h]
    rw [hA, toQuot_zeroMat]

/-- `toQuot A ≠ 0` in `NonnegMatrixQuot` if and only if `A` has a strictly positive entry. -/
theorem toQuot_ne_zero_iff {A : NonnegMatrix} :
    toQuot A ≠ 0 ↔ ∃ i j, 0 < A.val i j := by
  rw [ne_eq, toQuot_eq_zero_iff]
  constructor
  · intro hne
    by_contra! hle
    apply hne
    ext i j
    exact le_antisymm (hle i j) (A.nonneg i j)
  · rintro ⟨i, j, hij⟩ h0
    have h := congrArg (fun M : Matrix (Fin A.rows) (Fin A.cols) ℝ ↦ M i j) h0
    simp at h
    linarith

private lemma nonnegMatrixLe_directSum_of_le {A B C D : NonnegMatrix}
    (hAB : A ≤₊ B) (hCD : C ≤₊ D) : A ⊕ₘ C ≤₊ B ⊕ₘ D := by
  rw [nonnegMatrixLe_iff] at hAB hCD ⊢
  rcases hAB with ⟨X₁, Y₁, hX₁, hY₁, hEq₁⟩
  rcases hCD with ⟨X₂, Y₂, hX₂, hY₂, hEq₂⟩
  change ∃ (X : Matrix (Fin (A.rows + C.rows)) (Fin (B.rows + D.rows)) ℝ)
      (Y : Matrix (Fin (A.cols + C.cols)) (Fin (B.cols + D.cols)) ℝ),
      X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧
        directSumMat A.val C.val = X * directSumMat B.val D.val * Yᵀ
  refine ⟨directSumMat X₁ X₂, directSumMat Y₁ Y₂,
    directSumMat_nonneg hX₁ hX₂, directSumMat_nonneg hY₁ hY₂, ?_⟩
  rw [hEq₁, hEq₂, directSumMat_transpose, directSumMat_mul_directSumMat,
    directSumMat_mul_directSumMat]

private lemma nonnegMatrixLe_kron_of_le {A B C D : NonnegMatrix}
    (hAB : A ≤₊ B) (hCD : C ≤₊ D) : A ⊗ₘ C ≤₊ B ⊗ₘ D := by
  rw [nonnegMatrixLe_iff] at hAB hCD ⊢
  rcases hAB with ⟨X₁, Y₁, hX₁, hY₁, hEq₁⟩
  rcases hCD with ⟨X₂, Y₂, hX₂, hY₂, hEq₂⟩
  change ∃ (X : Matrix (Fin (A.rows * C.rows)) (Fin (B.rows * D.rows)) ℝ)
      (Y : Matrix (Fin (A.cols * C.cols)) (Fin (B.cols * D.cols)) ℝ),
      X.IsEntrywiseNonneg ∧ Y.IsEntrywiseNonneg ∧
        kronMat A.val C.val = X * kronMat B.val D.val * Yᵀ
  refine ⟨kronMat X₁ X₂, kronMat Y₁ Y₂,
    kronMat_nonneg hX₁ hX₂, kronMat_nonneg hY₁ hY₂, ?_⟩
  rw [hEq₁, hEq₂, kronMat_transpose, kronMat_mul_kronMat, kronMat_mul_kronMat]

private lemma idMat_le_of_exists_pos {B : NonnegMatrix} (hpos : ∃ i j, 0 < B.val i j) :
    idMat 1 ≤₊ B := by
  rcases hpos with ⟨i₀, j₀, hB0⟩
  rw [nonnegMatrixLe_iff]
  let X : Matrix (Fin 1) (Fin B.rows) ℝ :=
    Matrix.of fun _ i ↦ if i = i₀ then (B.val i₀ j₀)⁻¹ else 0
  let Y : Matrix (Fin 1) (Fin B.cols) ℝ := Matrix.of fun _ j ↦ if j = j₀ then 1 else 0
  have hX : X.IsEntrywiseNonneg := fun _ i ↦ by
    dsimp only [X, Matrix.of_apply]; split_ifs
    · exact inv_nonneg.mpr hB0.le
    · exact le_rfl
  have hY : Y.IsEntrywiseNonneg := fun _ j ↦ by
    dsimp only [Y, Matrix.of_apply]; split_ifs <;> norm_num
  refine ⟨X, Y, hX, hY, ?_⟩
  change (1 : Matrix (Fin 1) (Fin 1) ℝ) = X * B.val * Yᵀ
  ext a b
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha hb
  simp only [Matrix.one_apply_eq, Matrix.mul_apply, Matrix.transpose_apply]
  have hL : ∀ j : Fin B.cols,
      (∑ i : Fin B.rows, X 0 i * B.val i j) = (B.val i₀ j₀)⁻¹ * B.val i₀ j := fun j ↦ by
    have hterm : ∀ i : Fin B.rows,
        X 0 i * B.val i j = if i = i₀ then (B.val i₀ j₀)⁻¹ * B.val i₀ j else 0 := fun i ↦ by
      dsimp only [X, Matrix.of_apply]; split_ifs with hi
      · subst hi; rfl
      · simp
    simp [hterm]
  simp_rw [hL]
  have hR : ∀ j : Fin B.cols,
      ((B.val i₀ j₀)⁻¹ * B.val i₀ j) * Y 0 j = if j = j₀ then 1 else 0 := fun j ↦ by
    dsimp only [Y, Matrix.of_apply]; split_ifs with hj
    · subst hj; simp [inv_mul_cancel₀ hB0.ne']
    · simp
  simp [hR]

private lemma idMat_le_idMat_iff {n m : ℕ} : idMat n ≤₊ idMat m ↔ n ≤ m := by
  classical
  constructor
  · intro h
    have hrank := nonnegMatrixLe_mono_nonnegRank h
    simpa using hrank
  · intro hnm
    rw [nonnegMatrixLe_iff]
    let X : Matrix (Fin n) (Fin m) ℝ :=
      Matrix.of fun i j ↦ if Fin.castLE hnm i = j then 1 else 0
    have hX : X.IsEntrywiseNonneg := fun i j ↦ by
      dsimp only [X, Matrix.of_apply]; split_ifs <;> norm_num
    refine ⟨X, X, hX, hX, ?_⟩
    change (1 : Matrix (Fin n) (Fin n) ℝ) = X * (1 : Matrix (Fin m) (Fin m) ℝ) * Xᵀ
    ext i j
    simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply]
    have hterm : ∀ k : Fin m, X i k * X j k = if k = Fin.castLE hnm i ∧ i = j then 1 else 0 :=
      fun k ↦ by
        dsimp only [X, Matrix.of_apply]
        by_cases hki : k = Fin.castLE hnm i <;> by_cases hij : i = j <;>
          simp [hki, hij, eq_comm]
    simp_rw [hterm]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

/-- `(NonnegMatrixQuot, ≤)` is a Strassen-preordered commutative semiring. -/
instance instIsStrassenPreorderNonnegMatrixQuot : Order.IsStrassenPreorder NonnegMatrixQuot where
  natCast_le_natCast_iff n m := by
    rw [← toQuot_idMat n, ← toQuot_idMat m, toQuot_le_toQuot_iff, idMat_le_idMat_iff]
  add_le_add a b c d hab hcd := by
    rcases NonnegMatrixQuot.exists_rep a with ⟨A, rfl⟩
    rcases NonnegMatrixQuot.exists_rep b with ⟨B, rfl⟩
    rcases NonnegMatrixQuot.exists_rep c with ⟨C, rfl⟩
    rcases NonnegMatrixQuot.exists_rep d with ⟨D, rfl⟩
    rw [← toQuot_directSum, ← toQuot_directSum, toQuot_le_toQuot_iff]
    rw [toQuot_le_toQuot_iff] at hab hcd
    exact nonnegMatrixLe_directSum_of_le hab hcd
  mul_le_mul a b c d hab hcd := by
    rcases NonnegMatrixQuot.exists_rep a with ⟨A, rfl⟩
    rcases NonnegMatrixQuot.exists_rep b with ⟨B, rfl⟩
    rcases NonnegMatrixQuot.exists_rep c with ⟨C, rfl⟩
    rcases NonnegMatrixQuot.exists_rep d with ⟨D, rfl⟩
    rw [← toQuot_kron, ← toQuot_kron, toQuot_le_toQuot_iff]
    rw [toQuot_le_toQuot_iff] at hab hcd
    exact nonnegMatrixLe_kron_of_le hab hcd
  exists_le_natCast_mul a b hb := by
    rcases NonnegMatrixQuot.exists_rep a with ⟨A, rfl⟩
    rcases NonnegMatrixQuot.exists_rep b with ⟨B, rfl⟩
    have h1B : idMat 1 ≤₊ B := idMat_le_of_exists_pos (toQuot_ne_zero_iff.mp hb)
    have hAr : A ≤₊ idMat (nonnegRank A.val) :=
      (nonnegRank_le_iff_nonnegMatrixLe A.nonneg).mp le_rfl
    have hmul : A ⊗ₘ idMat 1 ≤₊ idMat (nonnegRank A.val) ⊗ₘ B :=
      nonnegMatrixLe_kron_of_le hAr h1B
    refine ⟨nonnegRank A.val, ?_⟩
    rw [← toQuot_idMat, ← toQuot_kron, toQuot_le_toQuot_iff]
    exact nonnegMatrixLe_trans
      ((nonnegMatrixCong_symm (nonnegMatrixCong_kron_idMat_one A)).nonnegMatrixLe) hmul

/-- Algebraic rank in `NonnegMatrixQuot` coincides with `nonnegRank`. -/
theorem semiringRank_toQuot (A : NonnegMatrix) :
    Order.semiringRank (toQuot A) = nonnegRank A.val := by
  rw [Order.semiringRank_def, nonnegRank_eq_sInf_nonnegMatrixLe A.nonneg]
  rfl

/-- Algebraic subrank in `NonnegMatrixQuot` coincides with `nonnegSubrank`. -/
theorem semiringSubrank_toQuot (A : NonnegMatrix) :
    Order.semiringSubrank (toQuot A) = nonnegSubrank A.val := by
  rw [Order.semiringSubrank_def, nonnegSubrank_eq_sSup_nonnegMatrixLe A.nonneg]
  rfl

/-- Asymptotic semiring rank in `NonnegMatrixQuot` coincides with `asympNonnegRank`. -/
theorem asymptoticSemiringRank_toQuot (A : NonnegMatrix) :
    Order.asymptoticSemiringRank (toQuot A) = asympNonnegRank A := by
  rw [Order.asymptoticSemiringRank_def, asympNonnegRank_def]
  congr 1; ext x
  simp [← toQuot_kronPow, semiringRank_toQuot]

/-- Asymptotic semiring subrank in `NonnegMatrixQuot` coincides with `asympNonnegSubrank`. -/
theorem asymptoticSemiringSubrank_toQuot (A : NonnegMatrix) :
    Order.asymptoticSemiringSubrank (toQuot A) = asympNonnegSubrank A := by
  rw [Order.asymptoticSemiringSubrank_def, asympNonnegSubrank_def]
  congr 1; ext x
  simp [← toQuot_kronPow, semiringSubrank_toQuot]

end StrassenPreorder

/-! ### 5. Additivity of Nonnegative Rank under Direct Sum -/

section DirectSumAdditivity

/-- Additivity of nonnegative rank under block direct sum:
`R_+(X ⊕ Y) = R_+(X) + R_+(Y)`. -/
theorem nonnegRank_directSumMat {m₁ n₁ m₂ n₂ : ℕ} {X : Matrix (Fin m₁) (Fin n₁) ℝ}
    {Y : Matrix (Fin m₂) (Fin n₂) ℝ} (hX : X.IsEntrywiseNonneg) (hY : Y.IsEntrywiseNonneg) :
    nonnegRank (directSumMat X Y) = nonnegRank X + nonnegRank Y := by
  apply le_antisymm
  · obtain ⟨X₁, X₂, hX₁, hX₂, hEqX⟩ := exists_factorization_nonnegRank hX
    obtain ⟨Y₁, Y₂, hY₁, hY₂, hEqY⟩ := exists_factorization_nonnegRank hY
    rw [nonnegRank_le_iff (directSumMat_nonneg hX hY)]
    refine ⟨directSumMat X₁ Y₁, directSumMat X₂ Y₂,
      directSumMat_nonneg hX₁ hY₁, directSumMat_nonneg hX₂ hY₂, ?_⟩
    rw [directSumMat_mul_directSumMat]
    conv_lhs => rw [hEqX, hEqY]
  · obtain ⟨B, C, hB, hC, hEq⟩ := exists_factorization_nonnegRank (directSumMat_nonneg hX hY)
    let ℓ := nonnegRank (directSumMat X Y)
    let SX : Finset (Fin ℓ) := Finset.univ.filter fun k : Fin ℓ ↦
      (∃ i₁ : Fin m₁, B (Fin.castAdd m₂ i₁) k ≠ 0) ∧
        (∃ j₁ : Fin n₁, C k (Fin.castAdd n₂ j₁) ≠ 0)
    let SY : Finset (Fin ℓ) := Finset.univ.filter fun k : Fin ℓ ↦
      (∃ i₂ : Fin m₂, B (Fin.natAdd m₁ i₂) k ≠ 0) ∧
        (∃ j₂ : Fin n₂, C k (Fin.natAdd n₁ j₂) ≠ 0)
    have hdisj : Disjoint SX SY := by
      rw [Finset.disjoint_left]
      intro k hkX hkY
      rcases (Finset.mem_filter.mp hkX).2 with ⟨⟨i₁, hi₁⟩, _⟩
      rcases (Finset.mem_filter.mp hkY).2 with ⟨_, ⟨j₂, hj₂⟩⟩
      have h0 : (B * C) (Fin.castAdd m₂ i₁) (Fin.natAdd n₁ j₂) = 0 := by
        simpa using congrArg (fun M : Matrix _ _ ℝ ↦
          M (Fin.castAdd m₂ i₁) (Fin.natAdd n₁ j₂)) hEq.symm
      have hle : B (Fin.castAdd m₂ i₁) k * C k (Fin.natAdd n₁ j₂) ≤
          (B * C) (Fin.castAdd m₂ i₁) (Fin.natAdd n₁ j₂) := by
        rw [Matrix.mul_apply]
        exact Finset.single_le_sum (fun k' _ ↦ mul_nonneg (hB _ k') (hC k' _)) (Finset.mem_univ k)
      have hprod0 : B (Fin.castAdd m₂ i₁) k * C k (Fin.natAdd n₁ j₂) = 0 :=
        le_antisymm (h0 ▸ hle) (mul_nonneg (hB _ _) (hC _ _))
      exact mul_ne_zero hi₁ hj₂ hprod0
    have hleX : nonnegRank X ≤ SX.card := by
      rw [nonnegRank_le_iff hX]
      let eX := SX.orderIsoOfFin rfl
      let B₁ : Matrix (Fin m₁) (Fin SX.card) ℝ :=
        Matrix.of fun i₁ t ↦ B (Fin.castAdd m₂ i₁) (eX t).1
      let C₁ : Matrix (Fin SX.card) (Fin n₁) ℝ :=
        Matrix.of fun t j₁ ↦ C (eX t).1 (Fin.castAdd n₂ j₁)
      refine ⟨B₁, C₁, fun _ _ ↦ hB _ _, fun _ _ ↦ hC _ _, ?_⟩
      ext i₁ j₁
      have hij : X i₁ j₁ = (B * C) (Fin.castAdd m₂ i₁) (Fin.castAdd n₂ j₁) := by
        simpa using congrArg (fun M : Matrix _ _ ℝ ↦
          M (Fin.castAdd m₂ i₁) (Fin.castAdd n₂ j₁)) hEq
      rw [hij, Matrix.mul_apply, Matrix.mul_apply]
      have hnot : ∀ k : Fin ℓ, k ∉ SX →
          B (Fin.castAdd m₂ i₁) k * C k (Fin.castAdd n₂ j₁) = 0 := fun k hk ↦ by
        simp only [SX, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists,
          not_not] at hk
        by_cases hBi : ∃ i', B (Fin.castAdd m₂ i') k ≠ 0
        · simp [hk hBi j₁]
        · push Not at hBi; simp [hBi i₁]
      rw [← Finset.sum_filter_of_ne (p := fun k : Fin ℓ ↦ k ∈ SX)
        (fun k _ hk ↦ by by_contra hmem; exact hk (hnot k hmem))]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      symm
      refine Finset.sum_bij (fun t _ ↦ (eX t).1) (fun t _ ↦ (eX t).2)
        (fun t₁ _ t₂ _ ht ↦ eX.injective (Subtype.ext ht))
        (fun k hk ↦ ⟨eX.symm ⟨k, hk⟩, Finset.mem_univ _, by simp⟩)
        (fun t _ ↦ rfl)
    have hleY : nonnegRank Y ≤ SY.card := by
      rw [nonnegRank_le_iff hY]
      let eY := SY.orderIsoOfFin rfl
      let B₂ : Matrix (Fin m₂) (Fin SY.card) ℝ :=
        Matrix.of fun i₂ t ↦ B (Fin.natAdd m₁ i₂) (eY t).1
      let C₂ : Matrix (Fin SY.card) (Fin n₂) ℝ :=
        Matrix.of fun t j₂ ↦ C (eY t).1 (Fin.natAdd n₁ j₂)
      refine ⟨B₂, C₂, fun _ _ ↦ hB _ _, fun _ _ ↦ hC _ _, ?_⟩
      ext i₂ j₂
      have hij : Y i₂ j₂ = (B * C) (Fin.natAdd m₁ i₂) (Fin.natAdd n₁ j₂) := by
        simpa using congrArg (fun M : Matrix _ _ ℝ ↦
          M (Fin.natAdd m₁ i₂) (Fin.natAdd n₁ j₂)) hEq
      rw [hij, Matrix.mul_apply, Matrix.mul_apply]
      have hnot : ∀ k : Fin ℓ, k ∉ SY →
          B (Fin.natAdd m₁ i₂) k * C k (Fin.natAdd n₁ j₂) = 0 := fun k hk ↦ by
        simp only [SY, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists,
          not_not] at hk
        by_cases hBi : ∃ i', B (Fin.natAdd m₁ i') k ≠ 0
        · simp [hk hBi j₂]
        · push Not at hBi; simp [hBi i₂]
      rw [← Finset.sum_filter_of_ne (p := fun k : Fin ℓ ↦ k ∈ SY)
        (fun k _ hk ↦ by by_contra hmem; exact hk (hnot k hmem))]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      symm
      refine Finset.sum_bij (fun t _ ↦ (eY t).1) (fun t _ ↦ (eY t).2)
        (fun t₁ _ t₂ _ ht ↦ eY.injective (Subtype.ext ht))
        (fun k hk ↦ ⟨eY.symm ⟨k, hk⟩, Finset.mem_univ _, by simp⟩)
        (fun t _ ↦ rfl)
    calc nonnegRank X + nonnegRank Y ≤ SX.card + SY.card := Nat.add_le_add hleX hleY
      _ = (SX ∪ SY).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin ℓ)).card := Finset.card_le_univ _
      _ = ℓ := Fintype.card_fin ℓ

/-- Additivity of `nonnegRank` under `NonnegMatrix.directSum`. -/
theorem nonnegRank_directSum (A B : NonnegMatrix) :
    nonnegRank (A ⊕ₘ B).val = nonnegRank A.val + nonnegRank B.val :=
  nonnegRank_directSumMat A.nonneg B.nonneg

/-- Additivity of `Order.semiringRank` on `NonnegMatrixQuot`. -/
theorem semiringRank_add (x y : NonnegMatrixQuot) :
    Order.semiringRank (x + y) = Order.semiringRank x + Order.semiringRank y := by
  rcases NonnegMatrixQuot.exists_rep x with ⟨A, rfl⟩
  rcases NonnegMatrixQuot.exists_rep y with ⟨B, rfl⟩
  rw [← toQuot_directSum, semiringRank_toQuot, semiringRank_toQuot, semiringRank_toQuot,
    nonnegRank_directSum]

/-- `Order.semiringRank (k • toQuot A) = k * nonnegRank A.val`. -/
theorem nonnegRank_directSum_nsmul (A : NonnegMatrix) (k : ℕ) :
    Order.semiringRank (k • toQuot A) = k * nonnegRank A.val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, semiringRank_add, ih, semiringRank_toQuot]
    ring

end DirectSumAdditivity

end Papers.arxiv_2308_07187
