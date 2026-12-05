module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengchang Liu, Cheng Chen, Luo Luo,
   "Symmetric Rank-$k$ Methods", arXiv:2303.16188 (v7), https://arxiv.org/abs/2303.16188v7.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16188.BlockBFGSCoverageProof
public import Papers.arxiv_2303_16188.BlockBFGSFourVar

/-!
# Theorem 5.5: Local Superlinear Convergence of Randomized Block BFGS and Block DFP

This module combines the `k = 0` bound from `Papers.arxiv_2303_16188.BlockBFGSConvergence`,
the coupled four-variable superlinear decay theorem from
`Papers.arxiv_2303_16188.BlockBFGSFourVar`, and the complete parameter-space coverage
theorem `bfgs_coverage` from `Papers.arxiv_2303_16188.BlockBFGSCoverageProof` to establish
Theorem 5.5 of `arXiv:2303.16188v7` unconditionally across all admissible
`k < d`, `0 < μ ≤ L`, `M ≥ 0`, and `1 ≤ η₀`, under standard Lean axioms.

## Main declarations

- `integral_div_newtonDecrement_randBlockBFGSIter_le`: Theorem 5.5 for randomized block BFGS
  (Algorithm 2(a)).
- `integral_div_newtonDecrement_randBlockDFPIter_le`: Theorem 5.5 for randomized block DFP
  (Algorithm 2(b)).

## Source correspondence

- Section 5 (`symmetric-rank-k-preprint.tex`, Theorem 5.5, lines 1152–1167) and Appendix E
  (`symmetric-rank-k-preprint.tex`, lines 1854–1961).
-/

public section

noncomputable section

open scoped MatrixOrder

namespace Papers.arxiv_2303_16188

private lemma bfgs_init_le {d k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hk_lt : k < d) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 4) *
        (((d : ℝ) * condNumber L μ - (k : ℝ)) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ))) :
    M * newtonDecrement f x₀ ≤ Real.log 2 / (4 * η₀ * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη₀_pos : 0 < η₀ := by linarith
  have hκ : 1 ≤ condNumber L μ := (one_le_condNumber (by omega) hL hμ).2
  have hκ_pos : 0 < condNumber L μ := by linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hfrac : ((d : ℝ) * condNumber L μ - (k : ℝ)) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ) ≤
      1 / (η₀ * (d : ℝ)) := by
    rw [show 1 / (η₀ * (d : ℝ)) =
        ((d : ℝ) * condNumber L μ) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ) by
      field_simp [hd_pos.ne', hη₀_pos.ne', hκ_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hbound :
      (Real.log 2 / 4) *
        (((d : ℝ) * condNumber L μ - (k : ℝ)) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ)) ≤
      Real.log 2 / (4 * η₀ * (d : ℝ)) :=
    (mul_le_mul_of_nonneg_left hfrac
      (div_nonneg (Real.log_nonneg one_le_two) (by norm_num))).trans_eq (by ring)
  exact hinit.trans hbound

/-- Theorem 5.5: expected one-step Newton decrement
ratio decay for randomized block BFGS (Algorithm 2(a)) for all `k < d`,
`0 < μ ≤ L`, `M ≥ 0`, and `1 ≤ η₀`. -/
theorem integral_div_newtonDecrement_randBlockBFGSIter_le {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 4) *
        (((d : ℝ) * condNumber L μ - (k : ℝ)) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) (t : ℕ) :
    ∫ U, newtonDecrement f (randBlockBFGSIter f M x₀ G₀ U (t + 1)) /
          newtonDecrement f (randBlockBFGSIter f M x₀ G₀ U t)
      ∂(stdGaussianSeqMeasure d k) ≤
      2 * (d : ℝ) * η₀ * (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ^ t := by
  have hinit' := bfgs_init_le hk_lt hL hμ hη₀ hinit
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa only [Nat.cast_zero] using
      integral_div_newtonDecrement_randBlockBFGSIter_le_of_zero h2f hL hμ hSC
        (by omega) hη₀ hinit' hG₀_lo hG₀_hi t
  · have hd : 2 ≤ d := by omega
    have hμL : μ ≤ L := (one_le_condNumber (by omega) hL hμ).1
    exact integral_div_newtonDecrement_randBlockBFGSIter_le_of_coverage h2f hL hμ hSC
      hd hk_lt hη₀ hinit' hG₀_lo hG₀_hi (bfgs_coverage hd hk_pos hk_lt hμ.pos hμL hη₀) t

/-- Theorem 5.5: expected one-step Newton decrement
ratio decay for randomized block DFP (Algorithm 2(b)) for all `k < d`,
`0 < μ ≤ L`, `M ≥ 0`, and `1 ≤ η₀`. -/
theorem integral_div_newtonDecrement_randBlockDFPIter_le {d k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L μ M η₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (h2f : Differentiable ℝ (fderiv ℝ f)) (hL : IsLSmooth f L)
    (hμ : IsMuStronglyConvex f μ) (hSC : IsStronglySelfConcordant f M)
    (hk_lt : k < d) (hη₀ : 1 ≤ η₀)
    (hinit : M * newtonDecrement f x₀ ≤
      (Real.log 2 / 4) *
        (((d : ℝ) * condNumber L μ - (k : ℝ)) / (η₀ * (d : ℝ) ^ 2 * condNumber L μ)))
    (hG₀_lo : hessianMatrix f x₀ ≤ G₀) (hG₀_hi : G₀ ≤ η₀ • hessianMatrix f x₀) (t : ℕ) :
    ∫ U, newtonDecrement f (randBlockDFPIter f M x₀ G₀ U (t + 1)) /
          newtonDecrement f (randBlockDFPIter f M x₀ G₀ U t)
      ∂(stdGaussianSeqMeasure d k) ≤
      2 * (d : ℝ) * η₀ * (1 - (k : ℝ) / ((d : ℝ) * condNumber L μ)) ^ t := by
  have hinit' := bfgs_init_le hk_lt hL hμ hη₀ hinit
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa only [Nat.cast_zero] using
      integral_div_newtonDecrement_randBlockDFPIter_le_of_zero h2f hL hμ hSC
        (by omega) hη₀ hinit' hG₀_lo hG₀_hi t
  · have hd : 2 ≤ d := by omega
    have hμL : μ ≤ L := (one_le_condNumber (by omega) hL hμ).1
    exact integral_div_newtonDecrement_randBlockDFPIter_le_of_coverage h2f hL hμ hSC
      hd hk_lt hη₀ hinit' hG₀_lo hG₀_hi (bfgs_coverage hd hk_pos hk_lt hμ.pos hμL hη₀) t

end Papers.arxiv_2303_16188
