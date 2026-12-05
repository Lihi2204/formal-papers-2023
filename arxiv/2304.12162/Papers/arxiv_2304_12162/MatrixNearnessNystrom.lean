module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Bock, Martin S. Andersen,
   "Preconditioner Design via the Bregman Divergence", arXiv:2304.12162,
   https://arxiv.org/abs/2304.12162. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12162.Defs
public import PaperLib.Analysis.Matrix.LogDetDivergenceExt
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Low-Rank Matrix Nearness and Nyström Approximations (`arxiv-2304.12162`, Section 4)

Formalization of Section 4 (`preconditioning.tex`, lines 725–1032) of Andreas Bock and
Martin S. Andersen, *Preconditioner Design via the Bregman Divergence* (`arXiv:2304.12162`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Proposition 3 (`prop:scaled:frobenius`)**: `scaledPrecond Q B r` minimizes
   `X ↦ ‖Q⁻¹ * (S - precondFromFactor Q X) * Q⁻¹ᴴ‖ ^ 2` in `L2Operator` and `Frobenius` norms
   over `{X | X.PosSemidef ∧ X.rank ≤ r}` and `{X | X.rank ≤ r}`.
2. **Proposition 4 (`prop:frob_minimiser`)**: For `hH : H.PosSemidef`, the weighted residual
   reduces to `P - twoSidedApprox Z X` and `gramLowRankApprox P Z` identifies with
   `nystromApprox H Ω`, so `(Ωᴴ * H * Ω).hermitianPseudoInverse` minimizes the Frobenius loss.
3. **Proposition 5 & Corollary 5 (`prop:Nystrom:bregman`)**: Under `hH : H.PosSemidef` and
   `Function.Injective (H * Ω).mulVec`, `nystromApprox H Ω` reproduces `Ωᴴ * H * Ω`, uniquely
   minimizes the compressed LogDet divergence, and is invariant under `Ω = Θ * R` (`IsUnit R`).
4. **Remark 2 (`remark:partial_LDL`) & Erratum**: Partial `L D Lᴴ` factorization of `Uᴴ * H * U`,
   corrected identity `Uᴴ * H * U - Uᴴ * nystromApprox H U₁ * U = fromBlocks 0 0 0 D₂`,
   and concrete `2 × 2` counterexamples refuting literal `preconditioning.tex:1017`.
-/

public section

noncomputable section

open Matrix PaperLib.Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2304_12162

/-! ### 1. Scaled Spectral & Frobenius Minimizer (`prop:scaled:frobenius`) -/

section Prop11

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma isUnit_conjTranspose_of_isUnit {Q : Matrix n n 𝕜} (hQ : IsUnit Q) : IsUnit Qᴴ := by
  rw [← star_eq_conjTranspose]; exact hQ.star

/-- Congruence scaling `scaledMat Q B = Q⁻¹ * B * Q⁻¹ᴴ` preserves positive semidefiniteness. -/
theorem scaledMat_posSemidef (Q : Matrix n n 𝕜) {B : Matrix n n 𝕜} (hB : B.PosSemidef) :
    (scaledMat Q B).PosSemidef := by
  rw [scaledMat_def, show Q⁻¹ * B * Q⁻¹ᴴ = (Q⁻¹ᴴ)ᴴ * B * Q⁻¹ᴴ by rw [conjTranspose_conjTranspose]]
  exact hB.conjTranspose_mul_mul_same Q⁻¹ᴴ

/-- Under `hQ : IsUnit Q` and `hB : B.PosSemidef`, `scaledPrecond Q B r` is positive definite. -/
theorem scaledPrecond_posDef {Q B : Matrix n n 𝕜} (hQ : IsUnit Q) (hB : B.PosSemidef) (r : ℕ) :
    (scaledPrecond Q B r).PosDef := by
  have hpd : (1 + (scaledMat Q B).truncatedSVD r).PosDef :=
    PosDef.one.add_posSemidef (posSemidef_truncatedSVD (scaledMat_posSemidef Q hB) r)
  rw [scaledPrecond_def, ← star_eq_conjTranspose]
  exact hQ.posDef_star_right_conjugate_iff.mpr hpd

/-- Congruence-scaled residual identity (`prop:scaled:frobenius`): for `S = Q * Qᴴ + B` with
invertible `Q`, `Q⁻¹ * (S - precondFromFactor Q X) * Q⁻¹ᴴ = scaledMat Q B - X`. -/
theorem scaled_sub_precondFromFactor_eq {Q B S : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hS : S = Q * Qᴴ + B) (X : Matrix n n 𝕜) :
    Q⁻¹ * (S - precondFromFactor Q X) * Q⁻¹ᴴ = scaledMat Q B - X := by
  have hQdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ
  have hQhdet : IsUnit Qᴴ.det := (isUnit_iff_isUnit_det Qᴴ).mp (isUnit_conjTranspose_of_isUnit hQ)
  have hQQh : Qᴴ * Q⁻¹ᴴ = 1 := by rw [conjTranspose_nonsing_inv Q, mul_nonsing_inv Qᴴ hQhdet]
  calc
    Q⁻¹ * (S - precondFromFactor Q X) * Q⁻¹ᴴ = Q⁻¹ * (B - Q * X * Qᴴ) * Q⁻¹ᴴ := by
          rw [hS, precondFromFactor_def]
          congr 2; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]; abel
    _ = Q⁻¹ * B * Q⁻¹ᴴ - (Q⁻¹ * Q) * X * (Qᴴ * Q⁻¹ᴴ) := by
          rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
    _ = scaledMat Q B - X := by
          rw [nonsing_inv_mul Q hQdet, Matrix.one_mul, hQQh, Matrix.mul_one, ← scaledMat_def]

/-- Congruence-scaled residual of `scaledPrecond Q B r`. -/
theorem scaled_sub_scaledPrecond_eq {Q B S : Matrix n n 𝕜} (hQ : IsUnit Q) (hS : S = Q * Qᴴ + B)
    (r : ℕ) :
    Q⁻¹ * (S - scaledPrecond Q B r) * Q⁻¹ᴴ =
      scaledMat Q B - (scaledMat Q B).truncatedSVD r := by
  rw [scaledPrecond_eq_precondFromFactor, scaled_sub_precondFromFactor_eq hQ hS]

open scoped Matrix.Norms.L2Operator in
/-- **Scaled spectral nearness bound (`prop:scaled:frobenius`)**: for any `X` with `X.rank ≤ r`,
`‖Q⁻¹ * (S - scaledPrecond Q B r) * Q⁻¹ᴴ‖ ^ 2 ≤ ‖Q⁻¹ * (S - precondFromFactor Q X) * Q⁻¹ᴴ‖ ^ 2`
in `Matrix.Norms.L2Operator`. -/
theorem scaledPrecond_l2_opNorm_sq_le {Q B S : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hS : S = Q * Qᴴ + B) (r : ℕ) {X : Matrix n n 𝕜} (hX : X.rank ≤ r) :
    ‖Q⁻¹ * (S - scaledPrecond Q B r) * Q⁻¹ᴴ‖ ^ 2 ≤
      ‖Q⁻¹ * (S - precondFromFactor Q X) * Q⁻¹ᴴ‖ ^ 2 := by
  rw [scaled_sub_scaledPrecond_eq hQ hS r, scaled_sub_precondFromFactor_eq hQ hS X]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [l2_opNorm_sub_truncatedSVD]
  exact singularValues_le_l2_opNorm_sub_of_rank_le (scaledMat Q B) hX

open scoped Matrix.Norms.L2Operator in
/-- **Scaled spectral residual minimizer (`prop:scaled:frobenius`)**:
`X★ = (scaledMat Q B).truncatedSVD r` belongs to `{X | X.PosSemidef ∧ X.rank ≤ r}`, gives
`scaledPrecond Q B r ∈ posDefSet n 𝕜`, and minimizes the scaled spectral residual over both
`{X | X.PosSemidef ∧ X.rank ≤ r}` and `{X | X.rank ≤ r}`. -/
theorem isMinOn_scaledPrecond_l2_opNorm_sq {Q B S : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (hS : S = Q * Qᴴ + B) (r : ℕ) :
    (scaledMat Q B).truncatedSVD r ∈ {X : Matrix n n 𝕜 | X.PosSemidef ∧ X.rank ≤ r} ∧
      scaledPrecond Q B r ∈ posDefSet n 𝕜 ∧
      IsMinOn (fun X ↦ ‖Q⁻¹ * (S - precondFromFactor Q X) * Q⁻¹ᴴ‖ ^ 2)
        {X : Matrix n n 𝕜 | X.PosSemidef ∧ X.rank ≤ r} ((scaledMat Q B).truncatedSVD r) ∧
      IsMinOn (fun X ↦ ‖Q⁻¹ * (S - precondFromFactor Q X) * Q⁻¹ᴴ‖ ^ 2)
        {X : Matrix n n 𝕜 | X.rank ≤ r} ((scaledMat Q B).truncatedSVD r) := by
  refine ⟨⟨posSemidef_truncatedSVD (scaledMat_posSemidef Q hB) r,
      rank_truncatedSVD_le (scaledMat Q B) r⟩,
    mem_posDefSet_iff.mpr (scaledPrecond_posDef hQ hB r), fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [← scaledPrecond_eq_precondFromFactor]; exact scaledPrecond_l2_opNorm_sq_le hQ hS r hX.2
  · simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [← scaledPrecond_eq_precondFromFactor]; exact scaledPrecond_l2_opNorm_sq_le hQ hS r hX

open scoped Matrix.Norms.Frobenius in
/-- **Scaled Frobenius nearness bound (`prop:scaled:frobenius`)**: for any `X` with `X.rank ≤ r`,
`‖Q⁻¹ * (S - scaledPrecond Q B r) * Q⁻¹ᴴ‖ ^ 2 ≤ ‖Q⁻¹ * (S - precondFromFactor Q X) * Q⁻¹ᴴ‖ ^ 2`
in `Matrix.Norms.Frobenius`. -/
theorem scaledPrecond_frobenius_sq_le {Q B S : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hS : S = Q * Qᴴ + B) (r : ℕ) {X : Matrix n n 𝕜} (hX : X.rank ≤ r) :
    ‖Q⁻¹ * (S - scaledPrecond Q B r) * Q⁻¹ᴴ‖ ^ 2 ≤
      ‖Q⁻¹ * (S - precondFromFactor Q X) * Q⁻¹ᴴ‖ ^ 2 := by
  rw [scaled_sub_scaledPrecond_eq hQ hS r, scaled_sub_precondFromFactor_eq hQ hS X,
    frobenius_norm_sub_truncatedSVD_sq]
  exact sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le (scaledMat Q B) hX

open scoped Matrix.Norms.Frobenius in
/-- **Scaled Frobenius residual minimizer (`prop:scaled:frobenius`)**:
`X★ = (scaledMat Q B).truncatedSVD r` belongs to `{X | X.PosSemidef ∧ X.rank ≤ r}` and
minimizes the scaled Frobenius residual over `{X | X.PosSemidef ∧ X.rank ≤ r}` and
`{X | X.rank ≤ r}`. -/
theorem isMinOn_scaledPrecond_frobenius_sq {Q B S : Matrix n n 𝕜} (hQ : IsUnit Q)
    (hB : B.PosSemidef) (hS : S = Q * Qᴴ + B) (r : ℕ) :
    (scaledMat Q B).truncatedSVD r ∈ {X : Matrix n n 𝕜 | X.PosSemidef ∧ X.rank ≤ r} ∧
      scaledPrecond Q B r ∈ posDefSet n 𝕜 ∧
      IsMinOn (fun X ↦ ‖Q⁻¹ * (S - precondFromFactor Q X) * Q⁻¹ᴴ‖ ^ 2)
        {X : Matrix n n 𝕜 | X.PosSemidef ∧ X.rank ≤ r} ((scaledMat Q B).truncatedSVD r) ∧
      IsMinOn (fun X ↦ ‖Q⁻¹ * (S - precondFromFactor Q X) * Q⁻¹ᴴ‖ ^ 2)
        {X : Matrix n n 𝕜 | X.rank ≤ r} ((scaledMat Q B).truncatedSVD r) := by
  refine ⟨⟨posSemidef_truncatedSVD (scaledMat_posSemidef Q hB) r,
      rank_truncatedSVD_le (scaledMat Q B) r⟩,
    mem_posDefSet_iff.mpr (scaledPrecond_posDef hQ hB r), fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [← scaledPrecond_eq_precondFromFactor]; exact scaledPrecond_frobenius_sq_le hQ hS r hX.2
  · simp only [Set.mem_ofPred_eq] at hX ⊢
    rw [← scaledPrecond_eq_precondFromFactor]; exact scaledPrecond_frobenius_sq_le hQ hS r hX

end Prop11

/-! ### 2. Proposition 4: Nyström Approximation as Frobenius Minimizer -/

section Prop12

variable {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

/-- For a Hermitian matrix over an `RCLike` field, `A.pinv = A.hermitianPseudoInverse`. -/
theorem pinv_eq_hermitianPseudoInverse_of_isHermitian {A : Matrix r r 𝕜} (hA : A.IsHermitian) :
    A.pinv = A.hermitianPseudoInverse :=
  eq_hermitianPseudoInverse_of_penrose hA (mul_pinv_mul_self A) (pinv_mul_self_mul_pinv A)
    (isHermitian_mul_pinv A) (isHermitian_pinv_mul A)

private lemma cfc_sqrt_hermitianPseudoInverse_mul_self {H : Matrix n n 𝕜} (hH : H.PosSemidef) :
    (CFC.sqrt H).hermitianPseudoInverse * H * (CFC.sqrt H).hermitianPseudoInverse =
      (CFC.sqrt H).hermitianRangeProj := by
  set S := CFC.sqrt H
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hSS : S * S = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  calc
    S.hermitianPseudoInverse * H * S.hermitianPseudoInverse
        = (S.hermitianPseudoInverse * S) * S * S.hermitianPseudoInverse := by
          rw [← hSS]; simp only [Matrix.mul_assoc]
    _ = (S * S.hermitianPseudoInverse * S) * S.hermitianPseudoInverse := by
          rw [(commute_hermitianPseudoInverse S).eq]
    _ = S.hermitianRangeProj := by rw [mul_hermitianPseudoInverse_mul hS, hermitianRangeProj_def]

omit [Fintype r] [DecidableEq r] in
private lemma cfc_sqrt_hermitianPseudoInverse_mul_left {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    (Ω : Matrix n r 𝕜) :
    (CFC.sqrt H).hermitianPseudoInverse * (H * Ω) = CFC.sqrt H * Ω := by
  set S := CFC.sqrt H
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hSS : S * S = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  calc
    S.hermitianPseudoInverse * (H * Ω)
        = (S.hermitianPseudoInverse * S * S) * Ω := by rw [← hSS]; simp only [Matrix.mul_assoc]
    _ = (S * S.hermitianPseudoInverse * S) * Ω := by rw [(commute_hermitianPseudoInverse S).eq]
    _ = S * Ω := by rw [mul_hermitianPseudoInverse_mul hS]

omit [Fintype r] [DecidableEq r] in
private lemma cfc_sqrt_hermitianPseudoInverse_mul_right {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    (Ω : Matrix n r 𝕜) :
    (H * Ω)ᴴ * (CFC.sqrt H).hermitianPseudoInverse = (CFC.sqrt H * Ω)ᴴ := by
  have h := congrArg Matrix.conjTranspose (cfc_sqrt_hermitianPseudoInverse_mul_left hH Ω)
  simpa only [conjTranspose_mul, (isHermitian_hermitianPseudoInverse (CFC.sqrt H)).eq] using h

omit [DecidableEq r] in
/-- Weighted Frobenius residual reduction (`prop:frob_minimiser`): for `hH : H.PosSemidef`,
`(CFC.sqrt H).hermitianPseudoInverse * (H - (H * Ω) * X * (H * Ω)ᴴ) *`
`(CFC.sqrt H).hermitianPseudoInverse =`
`(CFC.sqrt H).hermitianRangeProj - twoSidedApprox (CFC.sqrt H * Ω) X`. -/
theorem nystrom_frobenius_error_eq_twoSidedApprox {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    (Ω : Matrix n r 𝕜) (X : Matrix r r 𝕜) :
    (CFC.sqrt H).hermitianPseudoInverse * (H - (H * Ω) * X * (H * Ω)ᴴ) *
        (CFC.sqrt H).hermitianPseudoInverse =
      (CFC.sqrt H).hermitianRangeProj - twoSidedApprox (CFC.sqrt H * Ω) X := by
  set S_pinv := (CFC.sqrt H).hermitianPseudoInverse
  rw [Matrix.mul_sub, Matrix.sub_mul, show S_pinv * ((H * Ω) * X * (H * Ω)ᴴ) * S_pinv =
      (S_pinv * (H * Ω)) * X * ((H * Ω)ᴴ * S_pinv) by simp only [Matrix.mul_assoc],
    cfc_sqrt_hermitianPseudoInverse_mul_self hH, cfc_sqrt_hermitianPseudoInverse_mul_left hH Ω,
    cfc_sqrt_hermitianPseudoInverse_mul_right hH Ω, twoSidedApprox_def]

/-- Gram-core identification (`prop:frob_minimiser`):
`gramCore (CFC.sqrt H).hermitianRangeProj (CFC.sqrt H * Ω) =`
`(Ωᴴ * H * Ω).hermitianPseudoInverse`. -/
theorem gramCore_hermitianRangeProj_sqrt {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    (Ω : Matrix n r 𝕜) :
    gramCore (CFC.sqrt H).hermitianRangeProj (CFC.sqrt H * Ω) =
      (Ωᴴ * H * Ω).hermitianPseudoInverse := by
  set S := CFC.sqrt H; set P := S.hermitianRangeProj; set Z := S * Ω
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hSS : S * S = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  have hZZ : Zᴴ * Z = Ωᴴ * H * Ω := by
    calc Zᴴ * Z = Ωᴴ * (Sᴴ * S) * Ω := by simp only [Z, conjTranspose_mul, Matrix.mul_assoc]
      _ = Ωᴴ * H * Ω := by rw [hS.eq, hSS]
  have hPZ : P * Z = Z := by
    rw [show P * Z = (P * S) * Ω by simp only [Z, Matrix.mul_assoc], hermitianRangeProj_mul_eq hS]
  have hG_herm : (Ωᴴ * H * Ω).IsHermitian := by
    rw [← hZZ]; exact (posSemidef_conjTranspose_mul_self Z).isHermitian
  rw [gramCore_def, show Zᴴ * P * Z = Zᴴ * Z by rw [Matrix.mul_assoc, hPZ],
    pinv_mul_self_mul_pinv, hZZ, pinv_eq_hermitianPseudoInverse_of_isHermitian hG_herm]

/-- Gram low-rank approximation identification (`prop:frob_minimiser`):
`gramLowRankApprox (CFC.sqrt H).hermitianRangeProj (CFC.sqrt H * Ω) =`
`(CFC.sqrt H).hermitianPseudoInverse * nystromApprox H Ω *`
`(CFC.sqrt H).hermitianPseudoInverse`. -/
theorem gramLowRankApprox_hermitianRangeProj_sqrt {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    (Ω : Matrix n r 𝕜) :
    gramLowRankApprox (CFC.sqrt H).hermitianRangeProj (CFC.sqrt H * Ω) =
      (CFC.sqrt H).hermitianPseudoInverse * nystromApprox H Ω *
        (CFC.sqrt H).hermitianPseudoInverse := by
  rw [gramLowRankApprox_def, gramCore_hermitianRangeProj_sqrt hH Ω, nystromApprox_def]
  calc
    (CFC.sqrt H * Ω) * (Ωᴴ * H * Ω).hermitianPseudoInverse * (CFC.sqrt H * Ω)ᴴ
        = ((CFC.sqrt H).hermitianPseudoInverse * (H * Ω)) *
            (Ωᴴ * H * Ω).hermitianPseudoInverse *
            ((H * Ω)ᴴ * (CFC.sqrt H).hermitianPseudoInverse) := by
          rw [cfc_sqrt_hermitianPseudoInverse_mul_left hH Ω,
            cfc_sqrt_hermitianPseudoInverse_mul_right hH Ω]
    _ = (CFC.sqrt H).hermitianPseudoInverse *
          ((H * Ω) * (Ωᴴ * H * Ω).hermitianPseudoInverse * (H * Ω)ᴴ) *
          (CFC.sqrt H).hermitianPseudoInverse := by simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
/-- **Nyström Frobenius minimizer (`prop:frob_minimiser`)**: for `hH : H.PosSemidef`,
`X★ = (Ωᴴ * H * Ω).hermitianPseudoInverse` minimizes
`X ↦ ‖(CFC.sqrt H).hermitianPseudoInverse * (H - (H * Ω) * X * (H * Ω)ᴴ) *`
`(CFC.sqrt H).hermitianPseudoInverse‖ ^ 2` (in `Matrix.Norms.Frobenius`) over every
`X : Matrix r r 𝕜`. -/
theorem nystrom_frobenius_sq_le {H : Matrix n n 𝕜} (hH : H.PosSemidef) (Ω : Matrix n r 𝕜)
    (X : Matrix r r 𝕜) :
    ‖(CFC.sqrt H).hermitianPseudoInverse *
        (H - (H * Ω) * (Ωᴴ * H * Ω).hermitianPseudoInverse * (H * Ω)ᴴ) *
        (CFC.sqrt H).hermitianPseudoInverse‖ ^ 2 ≤
      ‖(CFC.sqrt H).hermitianPseudoInverse * (H - (H * Ω) * X * (H * Ω)ᴴ) *
        (CFC.sqrt H).hermitianPseudoInverse‖ ^ 2 := by
  set P := (CFC.sqrt H).hermitianRangeProj; set Z := CFC.sqrt H * Ω
  rw [nystrom_frobenius_error_eq_twoSidedApprox hH Ω _,
    nystrom_frobenius_error_eq_twoSidedApprox hH Ω X,
    ← gramCore_hermitianRangeProj_sqrt hH Ω,
    show twoSidedApprox Z (gramCore P Z) = gramLowRankApprox P Z from rfl]
  exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_sub_gramLowRankApprox_le P Z X) 2

open scoped Matrix.Norms.Frobenius in
/-- **Nyström Frobenius minimizer (`prop:frob_minimiser`, `IsMinOn` over `hermitianSet r 𝕜`)**:
`X★ = (Ωᴴ * H * Ω).hermitianPseudoInverse` lies in `hermitianSet r 𝕜`, gives
`(H * Ω) * X★ * (H * Ω)ᴴ = nystromApprox H Ω`, and minimizes the Frobenius nearness functional
over `hermitianSet r 𝕜`. -/
theorem isMinOn_nystrom_hermitianSet_frobenius_sq {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    (Ω : Matrix n r 𝕜) :
    (Ωᴴ * H * Ω).hermitianPseudoInverse ∈ hermitianSet r 𝕜 ∧
      (H * Ω) * (Ωᴴ * H * Ω).hermitianPseudoInverse * (H * Ω)ᴴ = nystromApprox H Ω ∧
      IsMinOn (fun X ↦
        ‖(CFC.sqrt H).hermitianPseudoInverse * (H - (H * Ω) * X * (H * Ω)ᴴ) *
          (CFC.sqrt H).hermitianPseudoInverse‖ ^ 2)
        (hermitianSet r 𝕜) (Ωᴴ * H * Ω).hermitianPseudoInverse :=
  ⟨mem_hermitianSet_iff.mpr (isHermitian_hermitianPseudoInverse _),
    (nystromApprox_def H Ω).symm, fun X _ ↦ nystrom_frobenius_sq_le hH Ω X⟩

end Prop12

/-! ### 3. Proposition 5 & Corollary 5: Bregman Minimality and QR Invariance -/

section Prop13AndCor14

variable {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

omit [DecidableEq n] [DecidableEq r] in
/-- For `hH : H.PosSemidef`, `(Ωᴴ * H * Ω).PosDef ↔ Function.Injective (H * Ω).mulVec`. -/
theorem posDef_conjTranspose_mul_mul_iff_mulVec_injective {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    (Ω : Matrix n r 𝕜) :
    (Ωᴴ * H * Ω).PosDef ↔ Function.Injective (H * Ω).mulVec := by
  classical
  set S := CFC.sqrt H
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hSS : S * S = H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  have hgram : Ωᴴ * H * Ω = (S * Ω)ᴴ * (S * Ω) := by
    calc Ωᴴ * H * Ω = Ωᴴ * (Sᴴ * S) * Ω := by rw [hS.eq, hSS]
      _ = (S * Ω)ᴴ * (S * Ω) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
  refine ⟨fun hG x y hxy ↦ ?_, fun hY ↦ ?_⟩
  · have hsub : (H * Ω) *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    have hGsub : (Ωᴴ * H * Ω) *ᵥ (x - y) = 0 := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, hsub, mulVec_zero]
    by_contra hne
    have hpos := hG.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [hGsub, dotProduct_zero] at hpos; exact lt_irrefl _ hpos
  · have hSΩ : Function.Injective (S * Ω).mulVec := fun x y hxy ↦ by
      apply hY
      calc (H * Ω) *ᵥ x = S *ᵥ ((S * Ω) *ᵥ x) := by rw [mulVec_mulVec, ← Matrix.mul_assoc, hSS]
        _ = S *ᵥ ((S * Ω) *ᵥ y) := by rw [hxy]
        _ = (H * Ω) *ᵥ y := by rw [mulVec_mulVec, ← Matrix.mul_assoc, hSS]
    rw [hgram]; simpa only [Matrix.mul_one] using PosDef.one.conjTranspose_mul_mul_same hSΩ

omit [DecidableEq n] [DecidableEq r] in
/-- Under `hH : H.PosSemidef` and `hY : Function.Injective (H * Ω).mulVec`,
`(Ωᴴ * H * Ω).PosDef`. -/
theorem posDef_conjTranspose_mul_mul_of_mulVec_injective {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    {Ω : Matrix n r 𝕜} (hY : Function.Injective (H * Ω).mulVec) :
    (Ωᴴ * H * Ω).PosDef :=
  (posDef_conjTranspose_mul_mul_iff_mulVec_injective hH Ω).mpr hY

omit [DecidableEq n] in
/-- Compressed reproduction (`prop:Nystrom:bregman`):
`Ωᴴ * nystromApprox H Ω * Ω = Ωᴴ * H * Ω`. -/
theorem conjTranspose_mul_nystromApprox_mul {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    (Ω : Matrix n r 𝕜) :
    Ωᴴ * nystromApprox H Ω * Ω = Ωᴴ * H * Ω := by
  have hY : (H * Ω)ᴴ = Ωᴴ * H := by rw [conjTranspose_mul, hH.isHermitian.eq]
  have hG_herm : (Ωᴴ * H * Ω).IsHermitian := (hH.conjTranspose_mul_mul_same Ω).isHermitian
  calc
    Ωᴴ * nystromApprox H Ω * Ω
        = (Ωᴴ * H * Ω) * (Ωᴴ * H * Ω).hermitianPseudoInverse * ((H * Ω)ᴴ * Ω) := by
          rw [nystromApprox_def]; simp only [Matrix.mul_assoc]
    _ = (Ωᴴ * H * Ω) * (Ωᴴ * H * Ω).hermitianPseudoInverse * (Ωᴴ * H * Ω) := by
          rw [hY, Matrix.mul_assoc]
    _ = Ωᴴ * H * Ω := mul_hermitianPseudoInverse_mul hG_herm

omit [DecidableEq n] in
/-- Zero-divergence identity (`prop:Nystrom:bregman`): under `hH : H.PosSemidef` and
`hG : (Ωᴴ * H * Ω).PosDef`, `logDetDiv (Ωᴴ * nystromApprox H Ω * Ω) (Ωᴴ * H * Ω) = 0`. -/
theorem logDetDiv_nystromApprox_eq_zero {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    {Ω : Matrix n r 𝕜} (hG : (Ωᴴ * H * Ω).PosDef) :
    logDetDiv (Ωᴴ * nystromApprox H Ω * Ω) (Ωᴴ * H * Ω) = 0 := by
  rw [conjTranspose_mul_nystromApprox_mul hH Ω, PaperLib.Matrix.PosDef.logDetDiv_self hG]

omit [DecidableEq n] in
/-- `nystromApprox H Ω` is positive semidefinite when `hH : H.PosSemidef`. -/
theorem nystromApprox_posSemidef {H : Matrix n n 𝕜} (hH : H.PosSemidef) (Ω : Matrix n r 𝕜) :
    (nystromApprox H Ω).PosSemidef := by
  rw [nystromApprox_def]
  exact (posSemidef_hermitianPseudoInverse
    (hH.conjTranspose_mul_mul_same Ω)).mul_mul_conjTranspose_same (H * Ω)

/-- Range inclusion (`min:rankdeficient:constraint`):
`LinearMap.range (nystromApprox H Ω).toEuclideanLin ≤ LinearMap.range (H * Ω).toEuclideanLin`. -/
theorem range_nystromApprox_le (H : Matrix n n 𝕜) (Ω : Matrix n r 𝕜) :
    LinearMap.range (nystromApprox H Ω).toEuclideanLin ≤
      LinearMap.range (H * Ω).toEuclideanLin := by
  rw [nystromApprox_def, Matrix.mul_assoc, toEuclideanLin, toLpLin_mul_same]
  exact LinearMap.range_comp_le_range _ _

omit [DecidableEq n] in
/-- **Nyström Bregman minimizer (`prop:Nystrom:bregman`)**: under `hH : H.PosSemidef` and
`hY : Function.Injective (H * Ω).mulVec`, `Ωᴴ * H * Ω` is positive definite,
`nystromApprox H Ω` satisfies `(Ωᴴ * W * Ω).PosDef` with zero compressed LogDet divergence,
and `nystromApprox H Ω` minimizes `W ↦ logDetDiv (Ωᴴ * W * Ω) (Ωᴴ * H * Ω)` over all `W`
with `(Ωᴴ * W * Ω).PosDef`. -/
theorem isMinOn_nystromApprox_bregman {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    {Ω : Matrix n r 𝕜} (hY : Function.Injective (H * Ω).mulVec) :
    (Ωᴴ * H * Ω).PosDef ∧
      (Ωᴴ * nystromApprox H Ω * Ω).PosDef ∧
      logDetDiv (Ωᴴ * nystromApprox H Ω * Ω) (Ωᴴ * H * Ω) = 0 ∧
      IsMinOn (fun W ↦ logDetDiv (Ωᴴ * W * Ω) (Ωᴴ * H * Ω))
        {W : Matrix n n 𝕜 | (Ωᴴ * W * Ω).PosDef} (nystromApprox H Ω) := by
  have hG : (Ωᴴ * H * Ω).PosDef := posDef_conjTranspose_mul_mul_of_mulVec_injective hH hY
  have hNG : (Ωᴴ * nystromApprox H Ω * Ω).PosDef := by
    rwa [conjTranspose_mul_nystromApprox_mul hH Ω]
  have hzero := logDetDiv_nystromApprox_eq_zero hH hG
  refine ⟨hG, hNG, hzero, fun W hW ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hW ⊢
  rw [hzero]; exact PaperLib.Matrix.PosDef.logDetDiv_nonneg hW hG

/-- **Nyström Bregman minimizer (`prop:Nystrom:bregman`, range-restricted PSD domain)**:
`nystromApprox H Ω` is feasible in
`{W | W.PosSemidef ∧ LinearMap.range W.toEuclideanLin ≤ LinearMap.range (H * Ω).toEuclideanLin ∧`
`(Ωᴴ * W * Ω).PosDef}` and minimizes `W ↦ logDetDiv (Ωᴴ * W * Ω) (Ωᴴ * H * Ω)` over it. -/
theorem isMinOn_nystromApprox_range_bregman {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    {Ω : Matrix n r 𝕜} (hY : Function.Injective (H * Ω).mulVec) :
    nystromApprox H Ω ∈
        {W : Matrix n n 𝕜 | W.PosSemidef ∧
          LinearMap.range W.toEuclideanLin ≤ LinearMap.range (H * Ω).toEuclideanLin ∧
          (Ωᴴ * W * Ω).PosDef} ∧
      IsMinOn (fun W ↦ logDetDiv (Ωᴴ * W * Ω) (Ωᴴ * H * Ω))
        {W : Matrix n n 𝕜 | W.PosSemidef ∧
          LinearMap.range W.toEuclideanLin ≤ LinearMap.range (H * Ω).toEuclideanLin ∧
          (Ωᴴ * W * Ω).PosDef}
        (nystromApprox H Ω) := by
  obtain ⟨_, hNG, _, hmin⟩ := isMinOn_nystromApprox_bregman hH hY
  refine ⟨⟨nystromApprox_posSemidef hH Ω, range_nystromApprox_le H Ω, hNG⟩, fun W hW ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hW; exact hmin hW.2.2

private lemma inv_sandwich_eq {G X : Matrix r r 𝕜} (hG : IsUnit G.det) (hGXG : G * X * G = G) :
    X = G⁻¹ := by
  calc
    X = (G⁻¹ * G) * X * (G * G⁻¹) := by
          rw [nonsing_inv_mul G hG, mul_nonsing_inv G hG, Matrix.one_mul, Matrix.mul_one]
    _ = G⁻¹ * (G * X * G) * G⁻¹ := by simp only [Matrix.mul_assoc]
    _ = G⁻¹ := by rw [hGXG, nonsing_inv_mul G hG, Matrix.one_mul]

/-- **Uniqueness of the Nyström Bregman minimizer (`prop:Nystrom:bregman`)**: any Hermitian `W`
with range inside `range (H * Ω)` and `(Ωᴴ * W * Ω).PosDef` achieving
`logDetDiv (Ωᴴ * W * Ω) (Ωᴴ * H * Ω) = 0` equals `nystromApprox H Ω`. -/
theorem eq_nystromApprox_of_isMinOn_range_bregman {H W : Matrix n n 𝕜} (hH : H.PosSemidef)
    {Ω : Matrix n r 𝕜} (hY : Function.Injective (H * Ω).mulVec) (hW_herm : W.IsHermitian)
    (hW_range : LinearMap.range W.toEuclideanLin ≤ LinearMap.range (H * Ω).toEuclideanLin)
    (hW_pd : (Ωᴴ * W * Ω).PosDef)
    (hzero : logDetDiv (Ωᴴ * W * Ω) (Ωᴴ * H * Ω) = 0) :
    W = nystromApprox H Ω := by
  have hG : (Ωᴴ * H * Ω).PosDef := posDef_conjTranspose_mul_mul_of_mulVec_injective hH hY
  have heq : Ωᴴ * W * Ω = Ωᴴ * H * Ω :=
    (PaperLib.Matrix.PosDef.logDetDiv_eq_zero_iff hW_pd hG).mp hzero
  set Y := H * Ω; set P := Y * Y.pinv
  have hPW : P * W = W := by
    refine toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)
    obtain ⟨z, hz⟩ := hW_range ⟨x, rfl⟩
    calc
      (P * W).toEuclideanLin x = P.toEuclideanLin (W.toEuclideanLin x) := by
            simp [toEuclideanLin, toLpLin_mul_same]
      _ = P.toEuclideanLin (Y.toEuclideanLin z) := by rw [hz]
      _ = (P * Y).toEuclideanLin z := by simp [toEuclideanLin, toLpLin_mul_same]
      _ = (Y * Y.pinv * Y).toEuclideanLin z := rfl
      _ = W.toEuclideanLin x := by rw [mul_pinv_mul_self, hz]
  have hWP : W * P = W := by
    have hconj := congrArg Matrix.conjTranspose hPW
    simpa only [conjTranspose_mul, P, (isHermitian_mul_pinv Y).eq, hW_herm.eq] using hconj
  have hW_fact : W = Y * (Y.pinv * W * Y.pinvᴴ) * Yᴴ := by
    calc W = P * W * P := by rw [hPW, hWP]
      _ = (Y * Y.pinv) * W * (Y * Y.pinv)ᴴ := by
            dsimp only [P]; rw [(isHermitian_mul_pinv Y).eq]
      _ = Y * (Y.pinv * W * Y.pinvᴴ) * Yᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
  set X := Y.pinv * W * Y.pinvᴴ
  have hGXG : (Ωᴴ * H * Ω) * X * (Ωᴴ * H * Ω) = Ωᴴ * H * Ω := by
    have hYΩ : Ωᴴ * Y = Ωᴴ * H * Ω := by simp only [Y, Matrix.mul_assoc]
    have hYΩ_h : Yᴴ * Ω = Ωᴴ * H * Ω := by
      simp only [Y, conjTranspose_mul, hH.isHermitian.eq, Matrix.mul_assoc]
    calc (Ωᴴ * H * Ω) * X * (Ωᴴ * H * Ω) = (Ωᴴ * Y) * X * (Yᴴ * Ω) := by rw [hYΩ, hYΩ_h]
      _ = Ωᴴ * (Y * X * Yᴴ) * Ω := by simp only [Matrix.mul_assoc]
      _ = Ωᴴ * H * Ω := by rw [← hW_fact, heq]
  have hX : X = (Ωᴴ * H * Ω)⁻¹ := inv_sandwich_eq ((isUnit_iff_isUnit_det _).mp hG.isUnit) hGXG
  rw [hW_fact, hX, ← hermitianPseudoInverse_of_posDef hG, nystromApprox_def]

omit [DecidableEq n] in
/-- **Parametric Nyström Bregman minimizer (`prop:Nystrom:bregman`,
`W = (H * Ω) * X * (H * Ω)ᴴ` form)**: for `X★ = (Ωᴴ * H * Ω).hermitianPseudoInverse ∈ posDefSet
r 𝕜`, every `X ∈ posDefSet r 𝕜` satisfies `(Ωᴴ * ((H * Ω) * X * (H * Ω)ᴴ) * Ω).PosDef`, and
`X★` is the unique minimizer over `posDefSet r 𝕜`. -/
theorem isMinOn_nystrom_twoSided_bregman {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    {Ω : Matrix n r 𝕜} (hY : Function.Injective (H * Ω).mulVec) :
    (Ωᴴ * H * Ω).hermitianPseudoInverse ∈ posDefSet r 𝕜 ∧
      (∀ X ∈ posDefSet r 𝕜, (Ωᴴ * ((H * Ω) * X * (H * Ω)ᴴ) * Ω).PosDef) ∧
      IsMinOn
        (fun X ↦ logDetDiv (Ωᴴ * ((H * Ω) * X * (H * Ω)ᴴ) * Ω) (Ωᴴ * H * Ω))
        (posDefSet r 𝕜) (Ωᴴ * H * Ω).hermitianPseudoInverse ∧
      (∀ X ∈ posDefSet r 𝕜,
        logDetDiv (Ωᴴ * ((H * Ω) * X * (H * Ω)ᴴ) * Ω) (Ωᴴ * H * Ω) = 0 →
          X = (Ωᴴ * H * Ω).hermitianPseudoInverse ∧
            (H * Ω) * X * (H * Ω)ᴴ = nystromApprox H Ω) := by
  have hG : (Ωᴴ * H * Ω).PosDef := posDef_conjTranspose_mul_mul_of_mulVec_injective hH hY
  have hGdet : IsUnit (Ωᴴ * H * Ω).det := (isUnit_iff_isUnit_det _).mp hG.isUnit
  have hXstar : (Ωᴴ * H * Ω).hermitianPseudoInverse.PosDef := by
    rw [hermitianPseudoInverse_of_posDef hG]; exact hG.inv
  have hW_eq (X : Matrix r r 𝕜) :
      Ωᴴ * ((H * Ω) * X * (H * Ω)ᴴ) * Ω = (Ωᴴ * H * Ω) * X * (Ωᴴ * H * Ω)ᴴ := by
    have hconj : (H * Ω)ᴴ * Ω = (Ωᴴ * H * Ω)ᴴ := by
      rw [conjTranspose_mul, hH.isHermitian.eq, hG.isHermitian.eq]
    calc Ωᴴ * ((H * Ω) * X * (H * Ω)ᴴ) * Ω = (Ωᴴ * H * Ω) * X * ((H * Ω)ᴴ * Ω) := by
          simp only [Matrix.mul_assoc]
      _ = (Ωᴴ * H * Ω) * X * (Ωᴴ * H * Ω)ᴴ := by rw [hconj]
  have hpd (X : Matrix r r 𝕜) (hX : X ∈ posDefSet r 𝕜) :
      (Ωᴴ * ((H * Ω) * X * (H * Ω)ᴴ) * Ω).PosDef := by
    rw [mem_posDefSet_iff] at hX; rw [hW_eq X, ← star_eq_conjTranspose]
    exact hG.isUnit.posDef_star_right_conjugate_iff.mpr hX
  have hzero : logDetDiv
      (Ωᴴ * ((H * Ω) * (Ωᴴ * H * Ω).hermitianPseudoInverse * (H * Ω)ᴴ) * Ω)
      (Ωᴴ * H * Ω) = 0 := by
    rw [← nystromApprox_def]; exact logDetDiv_nystromApprox_eq_zero hH hG
  refine ⟨mem_posDefSet_iff.mpr hXstar, hpd, fun X hX ↦ ?_, fun X hX hX0 ↦ ?_⟩
  · dsimp only; rw [hzero]; exact PaperLib.Matrix.PosDef.logDetDiv_nonneg (hpd X hX) hG
  · have heq := (PaperLib.Matrix.PosDef.logDetDiv_eq_zero_iff (hpd X hX) hG).mp hX0
    rw [hW_eq X, hG.isHermitian.eq] at heq
    have hXeq : X = (Ωᴴ * H * Ω).hermitianPseudoInverse := by
      rw [hermitianPseudoInverse_of_posDef hG]; exact inv_sandwich_eq hGdet heq
    exact ⟨hXeq, by rw [hXeq, ← nystromApprox_def]⟩

omit [DecidableEq n] in
/-- **Right-factor QR invariance (`preconditioning.tex:913-920`, Gram positive-definite form)**:
under `hΩ : (Ωᴴ * H * Ω).PosDef` and `hQR : Ω = Θ * R` with `hR : IsUnit R`,
`nystromApprox H Ω = nystromApprox H Θ`. -/
theorem nystromApprox_eq_of_qr_of_posDef {H : Matrix n n 𝕜} {Ω Θ : Matrix n r 𝕜}
    {R : Matrix r r 𝕜} (hΩ : (Ωᴴ * H * Ω).PosDef) (hQR : Ω = Θ * R) (hR : IsUnit R) :
    nystromApprox H Ω = nystromApprox H Θ := by
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  have hRhdet : IsUnit Rᴴ.det :=
    (isUnit_iff_isUnit_det Rᴴ).mp (by rw [← star_eq_conjTranspose]; exact hR.star)
  have hgram : Ωᴴ * H * Ω = Rᴴ * (Θᴴ * H * Θ) * R := by
    rw [hQR, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hΘ : (Θᴴ * H * Θ).PosDef := by
    rw [hgram, ← star_eq_conjTranspose] at hΩ; exact hR.posDef_star_left_conjugate_iff.mp hΩ
  have hΘdet : IsUnit (Θᴴ * H * Θ).det := (isUnit_iff_isUnit_det _).mp hΘ.isUnit
  have hinv : (Ωᴴ * H * Ω)⁻¹ = R⁻¹ * (Θᴴ * H * Θ)⁻¹ * Rᴴ⁻¹ := by
    rw [hgram]; refine Matrix.inv_eq_right_inv ?_
    calc Rᴴ * (Θᴴ * H * Θ) * R * (R⁻¹ * (Θᴴ * H * Θ)⁻¹ * Rᴴ⁻¹)
          = Rᴴ * (Θᴴ * H * Θ) * (R * R⁻¹) * (Θᴴ * H * Θ)⁻¹ * Rᴴ⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = Rᴴ * ((Θᴴ * H * Θ) * (Θᴴ * H * Θ)⁻¹) * Rᴴ⁻¹ := by
            rw [mul_nonsing_inv R hRdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ hΘdet, Matrix.mul_one, mul_nonsing_inv Rᴴ hRhdet]
  have hconj : R * (R⁻¹ * (Θᴴ * H * Θ)⁻¹ * Rᴴ⁻¹) * Rᴴ = (Θᴴ * H * Θ)⁻¹ := by
    rw [show R * (R⁻¹ * (Θᴴ * H * Θ)⁻¹ * Rᴴ⁻¹) * Rᴴ =
        (R * R⁻¹) * (Θᴴ * H * Θ)⁻¹ * (Rᴴ⁻¹ * Rᴴ) by simp only [Matrix.mul_assoc],
      mul_nonsing_inv R hRdet, nonsing_inv_mul Rᴴ hRhdet, Matrix.one_mul, Matrix.mul_one]
  have hY : H * Ω = (H * Θ) * R := by rw [hQR, Matrix.mul_assoc]
  calc nystromApprox H Ω = (H * Ω) * (Ωᴴ * H * Ω)⁻¹ * (H * Ω)ᴴ := by
          rw [nystromApprox_def, hermitianPseudoInverse_of_posDef hΩ]
    _ = (H * Θ) * (R * (R⁻¹ * (Θᴴ * H * Θ)⁻¹ * Rᴴ⁻¹) * Rᴴ) * (H * Θ)ᴴ := by
          rw [hinv, hY, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = nystromApprox H Θ := by rw [hconj, nystromApprox_def, hermitianPseudoInverse_of_posDef hΘ]

omit [DecidableEq n] in
/-- **Right-factor QR invariance (`preconditioning.tex:913-920`)**: under `hH : H.PosSemidef`,
`hY : Function.Injective (H * Ω).mulVec`, and `hQR : Ω = Θ * R` with `hR : IsUnit R`,
`nystromApprox H Ω = nystromApprox H Θ`. -/
theorem nystromApprox_eq_of_qr {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    {Ω Θ : Matrix n r 𝕜} {R : Matrix r r 𝕜} (hY : Function.Injective (H * Ω).mulVec)
    (hQR : Ω = Θ * R) (hR : IsUnit R) :
    nystromApprox H Ω = nystromApprox H Θ :=
  nystromApprox_eq_of_qr_of_posDef
    (posDef_conjTranspose_mul_mul_of_mulVec_injective hH hY) hQR hR

end Prop13AndCor14

/-! ### 4. Remark 2: Partial `L D Lᴴ` Factorization and Schur Error Erratum -/

section Remark2

variable {𝕜 n r m : Type*} [RCLike 𝕜] [Fintype n] [Fintype r] [DecidableEq r]

omit [Fintype r] [DecidableEq r] in
/-- Block decomposition of `(fromCols U₁ U₂)ᴴ * H * fromCols U₁ U₂`. -/
theorem conjTranspose_mul_fromCols (H : Matrix n n 𝕜) (U₁ : Matrix n r 𝕜)
    (U₂ : Matrix n m 𝕜) :
    (fromCols U₁ U₂)ᴴ * H * fromCols U₁ U₂ =
      fromBlocks (U₁ᴴ * H * U₁) (U₁ᴴ * H * U₂) (U₂ᴴ * H * U₁) (U₂ᴴ * H * U₂) := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.mul_assoc, mul_fromCols,
    fromRows_mul_fromCols]
  simp only [Matrix.mul_assoc]

private lemma partialLDL_blocks [Finite m] {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    (U₁ : Matrix n r 𝕜) (U₂ : Matrix n m 𝕜) :
    let H₁₁ := U₁ᴴ * H * U₁; let H₂₁ := U₂ᴴ * H * U₁; let H₂₂ := U₂ᴴ * H * U₂
    let D₁ := H₁₁.hermitianPseudoInverse
    H₁₁.PosSemidef ∧ H₁₁ * D₁ * H₁₁ = H₁₁ ∧ H₁₁ * D₁ * H₂₁ᴴ = H₂₁ᴴ ∧
      H₂₁ * D₁ * H₁₁ = H₂₁ ∧ (H₂₂ - H₂₁ * D₁ * H₂₁ᴴ).PosSemidef := by
  intro H₁₁ H₂₁ H₂₂ D₁
  let _ := Fintype.ofFinite m
  have hHtilde : (fromBlocks H₁₁ H₂₁ᴴ (H₂₁ᴴ)ᴴ H₂₂).PosSemidef := by
    have heq : (fromCols U₁ U₂)ᴴ * H * fromCols U₁ U₂ =
        fromBlocks H₁₁ H₂₁ᴴ (H₂₁ᴴ)ᴴ H₂₂ := by
      rw [conjTranspose_mul_fromCols, show U₁ᴴ * H * U₂ = H₂₁ᴴ by
          simp only [H₂₁, conjTranspose_mul, conjTranspose_conjTranspose, hH.isHermitian.eq,
            Matrix.mul_assoc],
        conjTranspose_conjTranspose]
    rw [← heq]; exact hH.conjTranspose_mul_mul_same (fromCols U₁ U₂)
  obtain ⟨h11, hker, hD2⟩ := posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁.mp hHtilde
  have h12_abs : H₁₁ * D₁ * H₂₁ᴴ = H₂₁ᴴ := by
    dsimp only [D₁]; rw [← hermitianRangeProj_def]
    exact hermitianRangeProj_mul_eq_self_iff.mpr hker
  have h21_abs : H₂₁ * D₁ * H₁₁ = H₂₁ := by
    have hDh : D₁ᴴ = D₁ := (isHermitian_hermitianPseudoInverse H₁₁).eq
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, h11.isHermitian.eq, hDh,
      Matrix.mul_assoc] using congrArg Matrix.conjTranspose h12_abs
  simp only [conjTranspose_conjTranspose] at hD2
  exact ⟨h11, mul_hermitianPseudoInverse_mul h11.isHermitian, h12_abs, h21_abs, hD2⟩

/-- **Partial `L D Lᴴ` factorization (`remark:partial_LDL`)**: for `hH : H.PosSemidef` and
`U = fromCols U₁ U₂`, `Uᴴ * H * U = L * fromBlocks D₁ 0 0 D₂ * Lᴴ` with `D₁.PosSemidef` and
`D₂.PosSemidef`, where `D₁ = H₁₁⁺` and `D₂ = H₂₂ - H₂₁ * H₁₁⁺ * H₂₁ᴴ`. -/
theorem partialLDL_factorization [Fintype m] [DecidableEq m] {H : Matrix n n 𝕜}
    (hH : H.PosSemidef) (U₁ : Matrix n r 𝕜) (U₂ : Matrix n m 𝕜) :
    let U := fromCols U₁ U₂; let H₁₁ := U₁ᴴ * H * U₁; let H₂₁ := U₂ᴴ * H * U₁
    let H₂₂ := U₂ᴴ * H * U₂; let D₁ := H₁₁.hermitianPseudoInverse
    let D₂ := H₂₂ - H₂₁ * D₁ * H₂₁ᴴ; let L := fromBlocks H₁₁ 0 (H₂₁ * D₁ * H₁₁) 1
    Uᴴ * H * U = L * fromBlocks D₁ 0 0 D₂ * Lᴴ ∧ L = fromBlocks H₁₁ 0 H₂₁ 1 ∧
      D₁.PosSemidef ∧ D₂.PosSemidef := by
  intro U H₁₁ H₂₁ H₂₂ D₁ D₂ L
  obtain ⟨h11, h11_abs, h12_abs, h21_abs, hD2⟩ := partialLDL_blocks hH U₁ U₂
  have hL : L = fromBlocks H₁₁ 0 H₂₁ 1 := by dsimp only [L]; rw [h21_abs]
  have hLh : Lᴴ = fromBlocks H₁₁ H₂₁ᴴ 0 1 := by
    rw [hL, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one, h11.isHermitian.eq]
  have h12 : U₁ᴴ * H * U₂ = H₂₁ᴴ := by
    simp only [H₂₁, conjTranspose_mul, conjTranspose_conjTranspose, hH.isHermitian.eq,
      Matrix.mul_assoc]
  refine ⟨?_, hL, posSemidef_hermitianPseudoInverse h11, hD2⟩
  rw [conjTranspose_mul_fromCols, h12, hLh, hL, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  rw [h11_abs, h12_abs, h21_abs]; congr 1; dsimp only [D₂]; rw [add_sub_cancel]

/-- **Truncated `L D₁ Lᴴ` identity (`remark:partial_LDL`)**: setting `D₂ = 0` in the partial
`L D Lᴴ` factorization gives `L * fromBlocks D₁ 0 0 0 * Lᴴ = Uᴴ * nystromApprox H U₁ * U`. -/
theorem partialLDL_truncation_eq [Fintype m] [DecidableEq m] {H : Matrix n n 𝕜}
    (hH : H.PosSemidef) (U₁ : Matrix n r 𝕜) (U₂ : Matrix n m 𝕜) :
    let U := fromCols U₁ U₂; let H₁₁ := U₁ᴴ * H * U₁; let H₂₁ := U₂ᴴ * H * U₁
    let D₁ := H₁₁.hermitianPseudoInverse; let L := fromBlocks H₁₁ 0 (H₂₁ * D₁ * H₁₁) 1
    L * fromBlocks D₁ 0 0 (0 : Matrix m m 𝕜) * Lᴴ = Uᴴ * nystromApprox H U₁ * U := by
  intro U H₁₁ H₂₁ D₁ L
  obtain ⟨h11, _, _, h21_abs, _⟩ := partialLDL_blocks hH U₁ U₂
  have hL : L = fromBlocks H₁₁ 0 H₂₁ 1 := by dsimp only [L]; rw [h21_abs]
  have hLh : Lᴴ = fromBlocks H₁₁ H₂₁ᴴ 0 1 := by
    rw [hL, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one, h11.isHermitian.eq]
  have hleft : L * fromBlocks D₁ 0 0 (0 : Matrix m m 𝕜) * Lᴴ =
      fromBlocks (H₁₁ * D₁ * H₁₁) (H₁₁ * D₁ * H₂₁ᴴ) (H₂₁ * D₁ * H₁₁) (H₂₁ * D₁ * H₂₁ᴴ) := by
    rw [hLh, hL, fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, add_zero]
  have hUHY : Uᴴ * (H * U₁) = fromRows H₁₁ H₂₁ := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul]
    simp only [H₁₁, H₂₁, Matrix.mul_assoc]
  have h11h : H₁₁ᴴ = H₁₁ := h11.isHermitian.eq
  have hYHU : (H * U₁)ᴴ * U = fromCols H₁₁ H₂₁ᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, h11h] using
      congrArg Matrix.conjTranspose hUHY
  rw [hleft]
  calc fromBlocks (H₁₁ * D₁ * H₁₁) (H₁₁ * D₁ * H₂₁ᴴ) (H₂₁ * D₁ * H₁₁) (H₂₁ * D₁ * H₂₁ᴴ)
        = (fromRows H₁₁ H₂₁ * D₁) * fromCols H₁₁ H₂₁ᴴ := by
          rw [fromRows_mul, fromRows_mul_fromCols]
    _ = (Uᴴ * (H * U₁)) * D₁ * ((H * U₁)ᴴ * U) := by rw [hUHY, hYHU]
    _ = Uᴴ * nystromApprox H U₁ * U := by
          dsimp only [D₁, H₁₁]; rw [nystromApprox_def]; simp only [Matrix.mul_assoc]

/-- **Ambient `L D₁ Lᴴ` representation (`remark:partial_LDL`, `preconditioning.tex:1011`)**:
when `U * Uᴴ = 1`, `nystromApprox H U₁ = U * L * fromBlocks D₁ 0 0 0 * Lᴴ * Uᴴ`. -/
theorem nystromApprox_eq_conj_partialLDL [DecidableEq n] [Fintype m] [DecidableEq m]
    {H : Matrix n n 𝕜} (hH : H.PosSemidef) {U₁ : Matrix n r 𝕜} {U₂ : Matrix n m 𝕜}
    (hU : fromCols U₁ U₂ * (fromCols U₁ U₂)ᴴ = 1) :
    let U := fromCols U₁ U₂; let H₁₁ := U₁ᴴ * H * U₁; let H₂₁ := U₂ᴴ * H * U₁
    let D₁ := H₁₁.hermitianPseudoInverse; let L := fromBlocks H₁₁ 0 (H₂₁ * D₁ * H₁₁) 1
    nystromApprox H U₁ = U * L * fromBlocks D₁ 0 0 (0 : Matrix m m 𝕜) * Lᴴ * Uᴴ := by
  intro U H₁₁ H₂₁ D₁ L
  calc nystromApprox H U₁ = (U * Uᴴ) * nystromApprox H U₁ * (U * Uᴴ) := by
          rw [hU, Matrix.one_mul, Matrix.mul_one]
    _ = U * (Uᴴ * nystromApprox H U₁ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * L * fromBlocks D₁ 0 0 (0 : Matrix m m 𝕜) * Lᴴ * Uᴴ := by
          rw [← partialLDL_truncation_eq hH U₁ U₂]
          dsimp only [L, D₁, H₁₁, H₂₁]; simp only [Matrix.mul_assoc]

/-- **Corrected Schur error identity (`remark:partial_LDL`, fixing `preconditioning.tex:1017`)**:
`Uᴴ * H * U - Uᴴ * nystromApprox H U₁ * U = fromBlocks 0 0 0 D₂`. -/
theorem sub_nystromApprox_eq_conj_schur [Finite m] {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    (U₁ : Matrix n r 𝕜) (U₂ : Matrix n m 𝕜) :
    let U := fromCols U₁ U₂; let H₁₁ := U₁ᴴ * H * U₁; let H₂₁ := U₂ᴴ * H * U₁
    let H₂₂ := U₂ᴴ * H * U₂; let D₂ := H₂₂ - H₂₁ * H₁₁.hermitianPseudoInverse * H₂₁ᴴ
    Uᴴ * H * U - Uᴴ * nystromApprox H U₁ * U = fromBlocks 0 0 0 D₂ := by
  intro U H₁₁ H₂₁ H₂₂ D₂
  let _ := Fintype.ofFinite m; classical
  let D₁ := H₁₁.hermitianPseudoInverse
  obtain ⟨hfac, hL, _, _⟩ := partialLDL_factorization hH U₁ U₂
  have hdiff : fromBlocks D₁ 0 0 D₂ - fromBlocks D₁ 0 0 (0 : Matrix m m 𝕜) =
      fromBlocks 0 0 0 D₂ := by ext (_ | _) (_ | _) <;> simp
  rw [hfac, ← partialLDL_truncation_eq hH U₁ U₂, ← Matrix.sub_mul, ← Matrix.mul_sub, hdiff,
    hL, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
    fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]

/-- Ambient-space form of the corrected Schur error identity when `U * Uᴴ = 1`:
`H - nystromApprox H U₁ = U * fromBlocks 0 0 0 D₂ * Uᴴ`. -/
theorem sub_nystromApprox_eq_schur_ambient [DecidableEq n] [Fintype m] {H : Matrix n n 𝕜}
    (hH : H.PosSemidef) {U₁ : Matrix n r 𝕜} {U₂ : Matrix n m 𝕜}
    (hU : fromCols U₁ U₂ * (fromCols U₁ U₂)ᴴ = 1) :
    let U := fromCols U₁ U₂; let H₁₁ := U₁ᴴ * H * U₁; let H₂₁ := U₂ᴴ * H * U₁
    let H₂₂ := U₂ᴴ * H * U₂; let D₂ := H₂₂ - H₂₁ * H₁₁.hermitianPseudoInverse * H₂₁ᴴ
    H - nystromApprox H U₁ = U * fromBlocks 0 0 0 D₂ * Uᴴ := by
  intro U H₁₁ H₂₁ H₂₂ D₂
  classical
  rw [← sub_nystromApprox_eq_conj_schur hH U₁ U₂, Matrix.mul_sub, Matrix.sub_mul,
    show U * (Uᴴ * H * U) * Uᴴ = (U * Uᴴ) * H * (U * Uᴴ) by simp only [Matrix.mul_assoc],
    show U * (Uᴴ * nystromApprox H U₁ * U) * Uᴴ =
      (U * Uᴴ) * nystromApprox H U₁ * (U * Uᴴ) by simp only [Matrix.mul_assoc], hU]
  simp only [Matrix.one_mul, Matrix.mul_one]

end Remark2

section Remark2Counterexamples

/-- **Counterexample to literal `preconditioning.tex:1017`** on `Fin 1 ⊕ Fin 1` over any
`[RCLike 𝕜]`: taking `H = fromBlocks (2 • 1) 0 0 1`, `U₁ = fromRows 0 1`, `U₂ = fromRows 1 0`
gives `H.PosSemidef` and unitary `U = fromCols U₁ U₂`, yet
`Uᴴ * H * U - nystromApprox H U₁ ≠ fromBlocks 0 0 0 D₂`. -/
theorem remark2_literal_schur_counterexample (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜)
      (U₁ U₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) 𝕜),
      let U := fromCols U₁ U₂; let H₁₁ := U₁ᴴ * H * U₁; let H₂₁ := U₂ᴴ * H * U₁
      let H₂₂ := U₂ᴴ * H * U₂; let D₂ := H₂₂ - H₂₁ * H₁₁.hermitianPseudoInverse * H₂₁ᴴ
      H.PosSemidef ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        Uᴴ * H * U - nystromApprox H U₁ ≠ fromBlocks 0 0 0 D₂ := by
  let I₁ : Matrix (Fin 1) (Fin 1) 𝕜 := 1
  let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜 := fromBlocks ((2 : ℝ) • I₁) 0 0 I₁
  let U₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) 𝕜 := fromRows 0 I₁
  let U₂ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) 𝕜 := fromRows I₁ 0
  have hU : fromCols U₁ U₂ = fromBlocks 0 I₁ I₁ 0 := by simp [U₁, U₂]
  refine ⟨H, U₁, U₂, ?_, ?_, ?_, ?_⟩
  · exact posSemidef_fromBlocks_zero_iff.mpr
      ⟨PosDef.one.posSemidef.smul (by norm_num : (0 : ℝ) ≤ 2), PosDef.one.posSemidef⟩
  · rw [hU, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one, fromBlocks_multiply]
    simp [I₁, fromBlocks_one]
  · rw [hU, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one, fromBlocks_multiply]
    simp [I₁, fromBlocks_one]
  · intro heq
    have h11 : U₁ᴴ * H * U₁ = I₁ := by
      simp [H, U₁, I₁, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows]
    have hpinv : (U₁ᴴ * H * U₁).hermitianPseudoInverse = I₁ := by
      rw [h11, hermitianPseudoInverse_of_posDef PosDef.one, inv_one]
    have hHU1 : H * U₁ = fromRows 0 I₁ := by simp [H, U₁, I₁, fromBlocks_mul_fromRows]
    have hnys : nystromApprox H U₁ = fromBlocks 0 0 0 I₁ := by
      rw [nystromApprox_def, hpinv, hHU1, Matrix.mul_one,
        conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_zero, conjTranspose_one,
        fromRows_mul_fromCols]; simp [I₁]
    have hUHU : (fromCols U₁ U₂)ᴴ * H * fromCols U₁ U₂ = fromBlocks I₁ 0 0 ((2 : ℝ) • I₁) := by
      rw [hU, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
        fromBlocks_multiply, fromBlocks_multiply]; simp [I₁]
    have h00 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) 𝕜 ↦
      M (Sum.inl 0) (Sum.inl 0)) heq
    rw [hUHU, hnys] at h00; simp [I₁] at h00

/-- Concrete `Fin 2` counterexample to literal `preconditioning.tex:1017` over any `[RCLike 𝕜]`.
-/
theorem remark2_literal_schur_counterexample_finTwo (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (H : Matrix (Fin 2) (Fin 2) 𝕜) (U₁ U₂ : Matrix (Fin 2) (Fin 1) 𝕜),
      let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv (m := 1) (n := 1)
      let U : Matrix (Fin 2) (Fin 2) 𝕜 := (fromCols U₁ U₂).submatrix id e.symm
      let H₁₁ := U₁ᴴ * H * U₁; let H₂₁ := U₂ᴴ * H * U₁
      let H₂₂ := U₂ᴴ * H * U₂; let D₂ := H₂₂ - H₂₁ * H₁₁.hermitianPseudoInverse * H₂₁ᴴ
      H.PosSemidef ∧ Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        Uᴴ * H * U - nystromApprox H U₁ ≠
          (fromBlocks 0 0 0 D₂).submatrix e.symm e.symm := by
  let H : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![(2 : 𝕜), 1]
  let U₁ : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of ![![0], ![1]]
  let U₂ : Matrix (Fin 2) (Fin 1) 𝕜 := Matrix.of ![![1], ![0]]
  have hs0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := rfl
  have hs1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := rfl
  refine ⟨H, U₁, U₂, ?_, ?_, ?_, ?_⟩
  · refine PosSemidef.diagonal fun i ↦ ?_; fin_cases i <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₁, U₂, hs0, hs1, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₁, U₂, hs0, hs1, Matrix.mul_apply, Fin.sum_univ_two]
  · intro heq
    have h11 : U₁ᴴ * H * U₁ = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [H, U₁, Matrix.mul_apply, Fin.sum_univ_two]
    have hpinv : (U₁ᴴ * H * U₁).hermitianPseudoInverse = 1 := by
      rw [h11, hermitianPseudoInverse_of_posDef PosDef.one, inv_one]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 0 0) heq
    rw [nystromApprox_def, hpinv] at h00
    simp [H, U₁, U₂, hs0, Matrix.mul_apply, Fin.sum_univ_two] at h00

end Remark2Counterexamples

end Papers.arxiv_2304_12162

end
