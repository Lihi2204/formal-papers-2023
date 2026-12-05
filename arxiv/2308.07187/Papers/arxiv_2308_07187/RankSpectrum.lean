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

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2308_07187.SemiringOrder
public import TauCeti.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# Matrix Rank as a Spectral Point

This module proves that real matrix rank is an element of the asymptotic spectrum
`Order.AsymptoticSpectrum NonnegMatrixQuot` (`𝐗(𝕄₊, ≤₊)`), formalizing Section 4.1 of
Chee–Le–Ta (`arXiv:2308.07187v1`):

1. **Minor characterization of rank**: `A.rank` equals the largest `r : ℕ` for which `A` admits
   an invertible `r × r` submatrix (`rank_eq_sSup_isUnit_submatrix`), proved via the determinantal
   rank characterizations in `TauCeti.LinearAlgebra.Matrix.Rank`.
2. **Behavior under nonnegative matrix operations, congruence, and restriction**: `rank` maps
   `zeroMat` to `0`, `idMat n` to `n`, `directSumMat` (`⊕ₘ`) to `+`, `kronMat` (`⊗ₘ`) to `*`,
   is monotone under `nonnegMatrixLe` (`≤₊`), and is invariant under `MatrixCong`,
   `NonnegMatrixCong`, and `NonnegMatrixEquiv` (`∼`). This yields `nonnegSubrank A ≤ A.rank` and
   `A.rank ≤ nonnegRank A` for entrywise nonnegative `A`.
3. **The spectral point `rankSpectralPoint`**: lifting `A ↦ (A.val.rank : NNReal)` across the
   quotient `NonnegMatrixQuot` defines `rankSpectralPoint : Order.AsymptoticSpectrum
   NonnegMatrixQuot`, proving in particular that the asymptotic spectrum is nonempty and
   `asympNonnegSubrank A ≤ (A.val.rank : ℝ) ≤ asympNonnegRank A`.

## Main declarations

- `le_rank_iff_exists_isUnit_submatrix`, `rank_le_iff_forall_not_isUnit_submatrix`,
  `rank_eq_sSup_isUnit_submatrix`.
- `rank_zeroMat`, `rank_idMat`, `rank_directSumMat`, `rank_directSum`, `rank_kronMat`, `rank_kron`,
  `rank_kronPow`, `rank_le_rank_of_nonnegMatrixLe`, `NonnegMatrixCong.rank_eq`,
  `NonnegMatrixEquiv.rank_eq`, `rank_le_nonnegRank`, `nonnegSubrank_le_rank`.
- `rankSpectralPoint`, `rankSpectralPoint_toQuot`, `rankSpectralPoint_toQuot_real`,
  `rank_le_asympNonnegRank`, `asympNonnegSubrank_le_rank`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.07187v1`):
- Section `\label{sec4:elements_spectral_point}`, Subsection `Rank` (lines 767–780):
  the minor definition of matrix rank (`rank_eq_sSup_isUnit_submatrix`) and the lemma that
  matrix rank belongs to `𝐗(𝕄₊, ≤₊)` (`rankSpectralPoint`).

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2308_07187

/-! ### 1. Minor Characterization of Matrix Rank -/

section MinorCharacterization

/-- A real `m × n` matrix has rank at least `r` if and only if it admits an invertible `r × r`
submatrix. -/
theorem le_rank_iff_exists_isUnit_submatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℕ) :
    r ≤ A.rank ↔
      ∃ (rows : Fin r ↪ Fin m) (cols : Fin r ↪ Fin n), IsUnit (A.submatrix rows cols) := by
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨fun ⟨rows, cols, hdet⟩ ↦ ⟨rows, cols, ?_⟩, fun ⟨rows, cols, hu⟩ ↦ ⟨rows, cols, ?_⟩⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  · exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)

/-- A real `m × n` matrix has rank at most `r` if and only if no `(r + 1) × (r + 1)` submatrix
is invertible. -/
theorem rank_le_iff_forall_not_isUnit_submatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (r : ℕ) :
    A.rank ≤ r ↔
      ∀ (rows : Fin (r + 1) ↪ Fin m) (cols : Fin (r + 1) ↪ Fin n),
        ¬ IsUnit (A.submatrix rows cols) := by
  rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  refine ⟨fun h rows cols hu ↦ ?_, fun h rows cols ↦ ?_⟩
  · exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)) (h rows cols)
  · by_contra hne
    exact h rows cols ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))

/-- Every real `m × n` matrix admits an invertible square submatrix of size `A.rank × A.rank`. -/
theorem exists_isUnit_submatrix_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (rows : Fin A.rank ↪ Fin m) (cols : Fin A.rank ↪ Fin n), IsUnit (A.submatrix rows cols) :=
  (le_rank_iff_exists_isUnit_submatrix A A.rank).mp le_rfl

/-- The set of sizes of invertible square submatrices of `A` is bounded above by `A.rank`. -/
theorem bddAbove_isUnit_submatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove { r : ℕ | ∃ (rows : Fin r ↪ Fin m) (cols : Fin r ↪ Fin n),
      IsUnit (A.submatrix rows cols) } :=
  ⟨A.rank, fun _ h ↦ (le_rank_iff_exists_isUnit_submatrix A _).mpr h⟩

/-- Minor characterization of rank: `A.rank` is the largest integer `r` such that `A` has an
invertible `r × r` submatrix. -/
theorem rank_eq_sSup_isUnit_submatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.rank = sSup { r : ℕ | ∃ (rows : Fin r ↪ Fin m) (cols : Fin r ↪ Fin n),
      IsUnit (A.submatrix rows cols) } := by
  let S : Set ℕ := { r : ℕ | ∃ (rows : Fin r ↪ Fin m) (cols : Fin r ↪ Fin n),
    IsUnit (A.submatrix rows cols) }
  have hne : S.Nonempty := ⟨A.rank, exists_isUnit_submatrix_rank A⟩
  have hbdd : BddAbove S := bddAbove_isUnit_submatrix A
  apply le_antisymm
  · rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    intro rows cols
    by_contra hdet
    have hmem : sSup S + 1 ∈ S :=
      ⟨rows, cols, (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)⟩
    have hle : sSup S + 1 ≤ sSup S := le_csSup hbdd hmem
    linarith
  · exact csSup_le hne fun r hr ↦
      (Matrix.le_rank_iff_exists_det_submatrix_ne_zero).mpr <| by
        rcases hr with ⟨rows, cols, hu⟩
        exact ⟨rows, cols, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)⟩

/-- A real `m × n` matrix has rank `0` if and only if it is the zero matrix. -/
theorem rank_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : A.rank = 0 ↔ A = 0 := by
  constructor
  · intro hr
    ext i j
    by_contra hne
    let rows : Fin 1 ↪ Fin m := ⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    let cols : Fin 1 ↪ Fin n := ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    have hdet : (A.submatrix rows cols).det ≠ 0 := by
      rw [Matrix.det_fin_one, Matrix.submatrix_apply]
      exact hne
    have h1 : 1 ≤ A.rank :=
      (Matrix.le_rank_iff_exists_det_submatrix_ne_zero).mpr ⟨rows, cols, hdet⟩
    linarith
  · rintro rfl
    exact Matrix.rank_zero

end MinorCharacterization

/-! ### 2. Rank under Matrix Operations, Preorder, and Congruence -/

section RankOperations

/-- The `m × n` zero `NonnegMatrix` has rank `0`. -/
theorem rank_zeroMat (m n : ℕ) : (zeroMat m n).val.rank = 0 := by
  change (0 : Matrix (Fin m) (Fin n) ℝ).rank = 0
  exact Matrix.rank_zero

/-- The `n × n` identity `NonnegMatrix` has rank `n`. -/
theorem rank_idMat (n : ℕ) : (idMat n).val.rank = n := by
  change (1 : Matrix (Fin n) (Fin n) ℝ).rank = n
  rw [Matrix.rank_one, Fintype.card_fin]

/-- Rank is additive under block direct sum of real matrices:
`rank(A ⊕ B) = rank(A) + rank(B)`. -/
theorem rank_directSumMat {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) : (directSumMat A B).rank = A.rank + B.rank := by
  rw [directSumMat_def, Matrix.rank_reindex, Matrix.rank_fromBlocks_zero]

/-- Rank is additive under `NonnegMatrix.directSum`. -/
theorem rank_directSum (A B : NonnegMatrix) :
    (A ⊕ₘ B).val.rank = A.val.rank + B.val.rank :=
  rank_directSumMat A.val B.val

/-- Rank is multiplicative under Kronecker product of real matrices:
`rank(A ⊗ B) = rank(A) * rank(B)`. -/
theorem rank_kronMat {m₁ n₁ m₂ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) : (kronMat A B).rank = A.rank * B.rank := by
  rw [kronMat_def, Matrix.rank_reindex, Matrix.rank_kronecker]

/-- Rank is multiplicative under `NonnegMatrix.kron`. -/
theorem rank_kron (A B : NonnegMatrix) :
    (A ⊗ₘ B).val.rank = A.val.rank * B.val.rank :=
  rank_kronMat A.val B.val

/-- Iterated Kronecker powers multiply rank exponentially:
`rank(A^{\otimes k}) = rank(A)^k`. -/
theorem rank_kronPow (A : NonnegMatrix) (k : ℕ) :
    (A.kronPow k).val.rank = A.val.rank ^ k := by
  induction k with
  | zero => rw [NonnegMatrix.kronPow_zero, rank_idMat, pow_zero]
  | succ k ih => rw [NonnegMatrix.kronPow_succ, rank_kron, ih, pow_succ]

/-- Left and right matrix multiplication cannot increase rank:
`rank(X B Y) ≤ rank(B)`. -/
theorem rank_mul_mul_le {l m n o : ℕ} (X : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin o) ℝ) :
    (X * B * Y).rank ≤ B.rank :=
  (Matrix.rank_mul_le_left (X * B) Y).trans (Matrix.rank_mul_le_right X B)

/-- Matrix rank is monotone with respect to the nonnegative restriction preorder `≤₊`:
`A ≤₊ B → rank(A) ≤ rank(B)`. -/
theorem rank_le_rank_of_nonnegMatrixLe {A B : NonnegMatrix} (h : A ≤₊ B) :
    A.val.rank ≤ B.val.rank := by
  rw [nonnegMatrixLe_iff] at h
  rcases h with ⟨X, Y, _, _, hEq⟩
  rw [hEq]
  exact rank_mul_mul_le X B.val Yᵀ

/-- Same-size matrix congruence `MatrixCong` preserves matrix rank. -/
theorem MatrixCong.rank_eq {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ} (h : MatrixCong A B) :
    A.rank = B.rank := by
  rcases matrixCong_iff.mp h with ⟨X, Y, hAB⟩
  rcases matrixCong_iff.mp (matrixCong_symm h) with ⟨X', Y', hBA⟩
  exact le_antisymm (hAB ▸ rank_mul_mul_le X.1.1 B Y.1.1ᵀ)
    (hBA ▸ rank_mul_mul_le X'.1.1 A Y'.1.1ᵀ)

/-- Heterogeneous congruence `NonnegMatrixCong` preserves matrix rank. -/
theorem NonnegMatrixCong.rank_eq {A B : NonnegMatrix} (h : NonnegMatrixCong A B) :
    A.val.rank = B.val.rank :=
  le_antisymm (rank_le_rank_of_nonnegMatrixLe h.nonnegMatrixLe)
    (rank_le_rank_of_nonnegMatrixLe (nonnegMatrixCong_symm h).nonnegMatrixLe)

/-- Stable congruence equivalence `NonnegMatrixEquiv` (`∼`) preserves matrix rank. -/
theorem NonnegMatrixEquiv.rank_eq {A B : NonnegMatrix} (h : NonnegMatrixEquiv A B) :
    A.val.rank = B.val.rank := by
  have hAB : A ≤₊ B :=
    (NonnegMatrixEquiv.nonnegMatrixLe_congr (nonnegMatrixEquiv_refl A) h).mp
      (nonnegMatrixLe_refl A)
  have hBA : B ≤₊ A :=
    (NonnegMatrixEquiv.nonnegMatrixLe_congr (nonnegMatrixEquiv_refl B)
      (nonnegMatrixEquiv_symm h)).mp (nonnegMatrixLe_refl B)
  exact le_antisymm (rank_le_rank_of_nonnegMatrixLe hAB) (rank_le_rank_of_nonnegMatrixLe hBA)

/-- Matrix rank is a lower bound on nonnegative rank: `rank(A) ≤ R_+(A)`. -/
theorem rank_le_nonnegRank {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsEntrywiseNonneg) :
    A.rank ≤ nonnegRank A := by
  have hle : toNonnegMatrix A hA ≤₊ idMat (nonnegRank A) :=
    (nonnegRank_le_iff_nonnegMatrixLe hA).mp le_rfl
  have hr := rank_le_rank_of_nonnegMatrixLe hle
  rwa [toNonnegMatrix_val, rank_idMat] at hr

/-- Nonnegative subrank is bounded above by matrix rank: `Q_+(A) ≤ rank(A)`. -/
theorem nonnegSubrank_le_rank {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsEntrywiseNonneg) :
    nonnegSubrank A ≤ A.rank := by
  have hle : idMat (nonnegSubrank A) ≤₊ toNonnegMatrix A hA :=
    (le_nonnegSubrank_iff_nonnegMatrixLe hA).mp le_rfl
  have hr := rank_le_rank_of_nonnegMatrixLe hle
  rwa [toNonnegMatrix_val, rank_idMat] at hr

end RankOperations

/-! ### 3. Matrix Rank as a Spectral Point in `𝐗(𝕄₊, ≤₊)` -/

section RankSpectralPoint

/-- Matrix rank as an element of the asymptotic spectrum `Order.AsymptoticSpectrum NonnegMatrixQuot`
(`𝐗(𝕄₊, ≤₊)`), obtained by lifting `A ↦ (A.val.rank : NNReal)` across `NonnegMatrixEquiv`. -/
noncomputable def rankSpectralPoint : Order.AsymptoticSpectrum NonnegMatrixQuot where
  toRingHom :=
    { toFun := Quotient.lift (fun A : NonnegMatrix ↦ (A.val.rank : NNReal))
        fun _ _ h ↦ congrArg (Nat.cast : ℕ → NNReal) h.rank_eq
      map_one' := by
        change Quotient.lift _ _ (Quotient.mk nonnegMatrixSetoid (idMat 1)) = 1
        rw [Quotient.lift_mk, rank_idMat, Nat.cast_one]
      map_mul' := Quotient.ind₂ fun A B ↦ by
        change Quotient.lift _ _ (Quotient.mk nonnegMatrixSetoid (A ⊗ₘ B)) =
          Quotient.lift _ _ (Quotient.mk nonnegMatrixSetoid A) *
            Quotient.lift _ _ (Quotient.mk nonnegMatrixSetoid B)
        simp only [Quotient.lift_mk, rank_kron, Nat.cast_mul]
      map_zero' := by
        change Quotient.lift _ _ (Quotient.mk nonnegMatrixSetoid (zeroMat 0 0)) = 0
        rw [Quotient.lift_mk, rank_zeroMat, Nat.cast_zero]
      map_add' := Quotient.ind₂ fun A B ↦ by
        change Quotient.lift _ _ (Quotient.mk nonnegMatrixSetoid (A ⊕ₘ B)) =
          Quotient.lift _ _ (Quotient.mk nonnegMatrixSetoid A) +
            Quotient.lift _ _ (Quotient.mk nonnegMatrixSetoid B)
        simp only [Quotient.lift_mk, rank_directSum, Nat.cast_add] }
  monotone' := Quotient.ind₂ fun A B h ↦ by
    change (A.val.rank : NNReal) ≤ (B.val.rank : NNReal)
    exact Nat.cast_le.mpr (rank_le_rank_of_nonnegMatrixLe (toQuot_le_toQuot_iff.mp h))

/-- Evaluation of `rankSpectralPoint` on a representative `toQuot A`. -/
@[simp] theorem rankSpectralPoint_toQuot (A : NonnegMatrix) :
    rankSpectralPoint (toQuot A) = (A.val.rank : NNReal) := by
  rw [Order.AsymptoticSpectrum.coe_def]
  rfl

/-- Real-valued evaluation of `rankSpectralPoint` on a representative `toQuot A`. -/
theorem rankSpectralPoint_toQuot_real (A : NonnegMatrix) :
    ((rankSpectralPoint (toQuot A) : NNReal) : ℝ) = (A.val.rank : ℝ) := by
  simp

/-- Evaluation of `rankSpectralPoint.toRealHom` on a representative `toQuot A`. -/
theorem rankSpectralPoint_toRealHom_toQuot (A : NonnegMatrix) :
    rankSpectralPoint.toRealHom (toQuot A) = (A.val.rank : ℝ) := by
  simp [Order.AsymptoticSpectrum.toRealHom_apply]

/-- `rankSpectralPoint` vanishes at `x : NonnegMatrixQuot` if and only if `x = 0`. -/
theorem rankSpectralPoint_eq_zero_iff (x : NonnegMatrixQuot) :
    rankSpectralPoint x = 0 ↔ x = 0 := by
  rcases NonnegMatrixQuot.exists_rep x with ⟨A, rfl⟩
  rw [rankSpectralPoint_toQuot, Nat.cast_eq_zero, rank_eq_zero_iff, toQuot_eq_zero_iff]

/-- The asymptotic spectrum of `NonnegMatrixQuot` is nonempty, witnessed by `rankSpectralPoint`. -/
theorem nonempty_asymptoticSpectrum_nonnegMatrixQuot :
    Nonempty (Order.AsymptoticSpectrum NonnegMatrixQuot) :=
  ⟨rankSpectralPoint⟩

/-- Matrix rank bounds the asymptotic nonnegative rank from below:
`rank(A) ≤ R̃_+(A)`. -/
theorem rank_le_asympNonnegRank (A : NonnegMatrix) : (A.val.rank : ℝ) ≤ asympNonnegRank A := by
  rw [← rankSpectralPoint_toQuot_real A, ← asymptoticSemiringRank_toQuot A]
  exact Order.coe_asymptoticSpectrum_le_asymptoticSemiringRank rankSpectralPoint (toQuot A)

/-- Asymptotic nonnegative subrank is bounded above by matrix rank:
`Q̃_+(A) ≤ rank(A)`. -/
theorem asympNonnegSubrank_le_rank (A : NonnegMatrix) :
    asympNonnegSubrank A ≤ (A.val.rank : ℝ) := by
  rw [← rankSpectralPoint_toQuot_real A, ← asymptoticSemiringSubrank_toQuot A]
  exact Order.asymptoticSemiringSubrank_le_coe_asymptoticSpectrum rankSpectralPoint (toQuot A)

end RankSpectralPoint

end Papers.arxiv_2308_07187
