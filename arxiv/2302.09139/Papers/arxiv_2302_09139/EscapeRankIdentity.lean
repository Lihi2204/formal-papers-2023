module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stromberg, "A Class of Algorithms for
   Quadratic Minimization", arXiv:2302.09139, https://arxiv.org/abs/2302.09139v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2302_09139.LinearImage

/-!
# Compact Rank-Factorization Projection Identity

Formalization of the compact rank-factorization projection identity (line 298) from Section 1 of
Marc Stromberg, *A Class of Algorithms for Quadratic Minimization* (`arXiv:2302.09139v1`): for a
permuted rank factorization $P \hat{A} = L U$,
$\hat{A}^+ \hat{A} = U^{\mathsf{T}} (U U^{\mathsf{T}})^{-1} U$.

## Main declarations

- `pinv_mul_self_eq_of_pluRankDecomp`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09139v1`, Section 1):
- Line 298: `pinv_mul_self_eq_of_pluRankDecomp`.
-/

public section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2302_09139

section RankFactorizationProjection

/-- **Compact rank-factorization projection identity (line 298)**: for any permuted rank
factorization $P \hat{A} = L U$ (`d : PLURankDecomp Ahat r`),
$\hat{A}^+ \hat{A} = U^{\mathsf{T}} (U U^{\mathsf{T}})^{-1} U$. -/
theorem pinv_mul_self_eq_of_pluRankDecomp {k n r : ℕ} {Ahat : Matrix (Fin k) (Fin n) ℝ}
    (d : PLURankDecomp Ahat r) :
    Ahat.pinv * Ahat = d.upperᵀ * (d.upper * d.upperᵀ)⁻¹ * d.upper := by
  let P : Matrix (Fin k) (Fin k) ℝ := d.perm.toPEquiv.toMatrix
  let L' : Matrix (Fin k) (Fin r) ℝ := Pᵀ * d.lower
  have hPtP : Pᵀ * P = 1 := by
    dsimp only [P]
    rw [← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, ← PEquiv.toMatrix_trans,
      ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  have hPt_rank : Pᵀ.rank = k := by
    rw [rank_of_det_ne_zero (isUnit_iff_ne_zero.mp
      ((isUnit_iff_isUnit_det Pᵀ).mp (IsUnit.of_mul_eq_one P hPtP))), Fintype.card_fin]
  have hL'_rank : L'.rank = r := by
    rw [Optimization.LatticeFree.rank_mul_eq_right_of_full_col_rank d.lower hPt_rank, d.rank_lower]
  have hL'_card : L'.rank = Fintype.card (Fin r) := by rw [hL'_rank, Fintype.card_fin]
  have hU_card : d.upper.rank = Fintype.card (Fin r) := by
    rw [d.isUnitEchelon_upper.rank_eq, Fintype.card_fin]
  have hAhat : Ahat = L' * d.upper := d.eq_perm_transpose_mul_lower_mul_upper
  have hpinv : Ahat.pinv = d.upperᵀ * (d.upper * d.upperᵀ)⁻¹ * (L'ᵀ * L')⁻¹ * L'ᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isMoorePenroseInverse_of_full_rank_mul hAhat hL'_card hU_card).eq_pinv.symm
  have hLL_det : IsUnit (L'ᵀ * L').det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_rank_eq hL'_rank)
  calc Ahat.pinv * Ahat
      = (d.upperᵀ * (d.upper * d.upperᵀ)⁻¹ * (L'ᵀ * L')⁻¹ * L'ᵀ) * (L' * d.upper) := by
          rw [hpinv]; exact congrArg (_ * ·) hAhat
    _ = d.upperᵀ * (d.upper * d.upperᵀ)⁻¹ * ((L'ᵀ * L')⁻¹ * (L'ᵀ * L')) * d.upper := by
          simp only [Matrix.mul_assoc]
    _ = d.upperᵀ * (d.upper * d.upperᵀ)⁻¹ * d.upper := by
          rw [nonsing_inv_mul _ hLL_det, Matrix.mul_one]

end RankFactorizationProjection

end Papers.arxiv_2302_09139
