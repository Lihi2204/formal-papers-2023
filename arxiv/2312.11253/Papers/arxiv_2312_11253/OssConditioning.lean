module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11253.OrthogonalSubspacesThm3
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Orthogonal Subspaces System Conditioning Bounds and Structural Analysis

Formalizes Section 5.2 (`sn-article.tex`, lines 890–956) of Mohammadisiahroudi, Augustino,
Sampourmahani, and Terlaky (`arXiv:2312.11253`), *Quantum Computing Inspired Iterative Refinement
for Semidefinite Optimization*, under standard Lean axioms. Counterexample witnesses on `Fin 6`
and `Fin 2` are separated into `OssConditioningWitnesses`.

## Main declarations

- **Lemma 1 and element conditioning bounds**:
  `minEigenvalue_ge_of_isInFrobeniusNeighborhood`,
  `spectralCond_elements_le_of_isInFrobeniusNeighborhood`.
- **Gram Lemma and structural errata analysis**:
  `posDef_mul_mul_transpose`, `spectralCond_mul_mul_transpose_le`, `ossMatrixE_block`,
  `ossGramD`, `ossBlockT`, `ossMatrixE_block_mul_ossBlockT`, `ossGramD_eq_fromBlocks`,
  `transpose_ossMatrixM_mul_ossMatrixM`, `not_posDef_ossGramD`,
  `not_posDef_ossGramD_literal`, `exists_ossMatrixF_not_isSymm_fin_two`,
  `posDef_transpose_ossBlockT_mul_ossBlockT`.
- **Repaired Theorem 5 and Claim 1**:
  `posDef_transpose_ossMatrixM_mul_ossMatrixM_aho`,
  `spectralCond_ossMatrixM_aho_le_sharp`, `spectralCond_ossMatrixM_aho_le`,
  `isBigOCost_condAHO`, `exists_exponents_isBigOCost_condAHO`.

## Source correspondence

`sn-article.tex`, Section 5.2 (lines 890–956):
- Lines 912–918: `minEigenvalue_ge_of_isInFrobeniusNeighborhood`.
- Lines 921–924 (Gram Lemma): `spectralCond_mul_mul_transpose_le`.
- Lines 894–908, 926–935: `ossMatrixE_block`, `ossGramD`, `ossBlockT`,
  `transpose_ossMatrixM_mul_ossMatrixM`, `not_posDef_ossGramD`,
  `exists_ossMatrixF_not_isSymm_fin_two`.
- Lines 936–944: `spectralCond_elements_le_of_isInFrobeniusNeighborhood`,
  `isBigOCost_condAHO`, `exists_exponents_isBigOCost_condAHO`.
- Lines 946–956: `spectralCond_ossMatrixM_aho_le_sharp`,
  `spectralCond_ossMatrixM_aho_le`.

## Formalization Notes

1. **Gram proof structure (`sn-article.tex`, lines 897–935 and 949–956)**:
   - Lines 902, 903, 927, 928 write $(\mathcal{F}_s)^2$ and $(\mathcal{E}_s)^2$ on the diagonal
     of $D^{(k)}$ instead of $(\mathcal{F}_s)^\top \mathcal{F}_s$ and
     $(\mathcal{E}_s)^\top \mathcal{E}_s$; for general $P$ (`P = !![2, 1; 1, 2]`,
     `X = diagonal ![1, 3]`), $\mathcal{F}_s$ is non-symmetric and
     $(\mathcal{F}_s)^\top \mathcal{F}_s \ne \mathcal{F}_s^2$
     (`exists_ossMatrixF_not_isSymm_fin_two`).
   - Lines 905, 930 write $\mathcal{A}^\top$ instead of $\mathcal{A}_s^\top$, and lines 929–934
     invert the matrix product orientation: $(M^{(k)})^\top M^{(k)} = T^\top D^{(k)} T$ rather
     than $T D^{(k)} T^\top$ (`transpose_ossMatrixM_mul_ossMatrixM`).
   - Line 952 omits the minus sign on $-\mathcal{F}_s$ in $E^{(k)}$.
   - Most critically, $D^{(k)} = (E^{(k)})^\top E^{(k)} \in \mathbb{R}^{2N \times 2N}$ has rank at
     most $N < 2N$ and is **never** positive definite (`not_posDef_ossGramD`,
     `not_posDef_ossGramD_literal`), so the Gram Lemma (`\kappa(T D T^\top) \le \kappa(D)
     \kappa(T T^\top)`) cannot be applied to $D^{(k)}$.
2. **Theorem 5 (`sn-article.tex`, lines 946–956)**: unguarded AHO (`P = 1`) conditioning
   actually blows up to singularity inside $\mathcal{N}_F(\gamma)$ for $\gamma < 1$ when $n \ge 6$
   (`OssConditioningWitnesses.exists_literal_thm5_singular_fin_six`). Restricting to
   $\gamma < 1/2$ and proving Rayleigh bounds directly via `aho_newton_whitened_bounds` yields
   `spectralCond_ossMatrixM_aho_le_sharp` and `spectralCond_ossMatrixM_aho_le`.
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix
open scoped MatrixOrder

/-! ### 1. Lemma 1 and Element Conditioning Bounds -/

section LemmaOneAndElements

private lemma abs_dotProduct_mulVec_le_matrixFrobNorm {n : Type*} [Fintype n]
    (E : Matrix n n ℝ) (v : n → ℝ) :
    |v ⬝ᵥ (E *ᵥ v)| ≤ matrixFrobNorm E * (v ⬝ᵥ v) := by
  let V : Matrix n n ℝ := Matrix.of fun i j ↦ v i * v j
  have hdot : v ⬝ᵥ (E *ᵥ v) = ∑ i : n, ∑ j : n, V i j * E i j := by
    simp only [dotProduct, mulVec, Finset.mul_sum, V, of_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hV_norm : matrixFrobNorm V = v ⬝ᵥ v := by
    have hvv : 0 ≤ v ⬝ᵥ v := by
      simpa only [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    refine (sq_eq_sq₀ (matrixFrobNorm_nonneg V) hvv).mp ?_
    rw [matrixFrobNorm_sq]
    have hsq : ∑ i : n, ∑ j : n, ‖V i j‖ ^ 2 = (∑ i : n, v i ^ 2) * (∑ j : n, v j ^ 2) := by
      simp only [V, of_apply, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum,
        ← Finset.sum_mul]
    rw [hsq, dotProduct]
    simp only [sq]
  rw [hdot]
  exact (abs_sum_mul_le_matrixFrobNorm V E).trans_eq (by rw [hV_norm, mul_comm])

private lemma minEigenvalue_ge_of_centrality_bound {n : Type*} [Fintype n] [Nonempty n]
    [DecidableEq n] {X S : Matrix n n ℝ} {γ μ ω : ℝ}
    (hX : X.PosDef) (hS : S.PosDef) (hω : 0 < ω)
    (hωS : hS.isHermitian.isSymm.maxEigenvalue ≤ ω)
    (hNF : matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ) :
    (1 - γ) * μ / ω ≤ hX.isHermitian.isSymm.minEigenvalue := by
  obtain ⟨w, hw1, heig⟩ := hX.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
  obtain ⟨hQs, hQsq, hQdet, hQinv_s, hXinv⟩ := posDef_cfcSqrt_props hX
  set Q := CFC.sqrt X
  set v : n → ℝ := Q⁻¹ *ᵥ w
  have hv_norm : v ⬝ᵥ v = (hX.isHermitian.isSymm.minEigenvalue)⁻¹ := by
    have hmin_pos : 0 < hX.isHermitian.isSymm.minEigenvalue := hX.isSymm_minEigenvalue_pos
    have hdetX : IsUnit X.det := (isUnit_iff_isUnit_det X).mp hX.isUnit
    have hinv_eig : X⁻¹ *ᵥ w = (hX.isHermitian.isSymm.minEigenvalue)⁻¹ • w := by
      have h1 := congrArg (X⁻¹ *ᵥ ·) heig
      rw [mulVec_mulVec, nonsing_inv_mul X hdetX, one_mulVec, mulVec_smul] at h1
      simpa [smul_smul, inv_mul_cancel₀ hmin_pos.ne'] using
        congrArg ((hX.isHermitian.isSymm.minEigenvalue)⁻¹ • ·) h1.symm
    calc v ⬝ᵥ v
      _ = (Q⁻¹ *ᵥ w) ⬝ᵥ (Q⁻¹ *ᵥ w) := rfl
      _ = w ⬝ᵥ (Q⁻¹ᵀ *ᵥ (Q⁻¹ *ᵥ w)) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
      _ = w ⬝ᵥ (X⁻¹ *ᵥ w) := by rw [hQinv_s.eq, mulVec_mulVec, ← hXinv]
      _ = (hX.isHermitian.isSymm.minEigenvalue)⁻¹ * (w ⬝ᵥ w) := by
          rw [hinv_eig, dotProduct_smul, smul_eq_mul]
      _ = (hX.isHermitian.isSymm.minEigenvalue)⁻¹ := by rw [hw1, mul_one]
  have hquad_hi : v ⬝ᵥ ((Q * S * Q) *ᵥ v) ≤ ω := by
    have hQv : Q *ᵥ v = w := by
      dsimp [v]; rw [mulVec_mulVec, mul_nonsing_inv Q hQdet, one_mulVec]
    have hQtv : Qᵀ *ᵥ v = w := by rw [hQs.eq, hQv]
    have hq : v ⬝ᵥ ((Q * S * Q) *ᵥ v) = w ⬝ᵥ (S *ᵥ w) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hQv, dotProduct_mulVec, ← mulVec_transpose, hQtv]
    rw [hq]
    calc w ⬝ᵥ (S *ᵥ w)
      _ ≤ hS.isHermitian.isSymm.maxEigenvalue * (w ⬝ᵥ w) :=
          hS.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul w
      _ ≤ ω := by rw [hw1, mul_one]; exact hωS
  have hquad_lo : (1 - γ) * μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Q * S * Q) *ᵥ v) := by
    have hsplit : Q * S * Q = μ • (1 : Matrix n n ℝ) + sdoCentralityMatrix X S μ := by
      rw [sdoCentralityMatrix_def]; abel
    have hvv_nn : 0 ≤ v ⬝ᵥ v := by
      simpa only [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    have habs : |v ⬝ᵥ (sdoCentralityMatrix X S μ *ᵥ v)| ≤ (γ * μ) * (v ⬝ᵥ v) :=
      (abs_dotProduct_mulVec_le_matrixFrobNorm _ v).trans
        (mul_le_mul_of_nonneg_right hNF hvv_nn)
    have hneg : -(γ * μ * (v ⬝ᵥ v)) ≤ v ⬝ᵥ (sdoCentralityMatrix X S μ *ᵥ v) := by
      linarith [(neg_le_abs _).trans habs]
    rw [hsplit, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith
  have hmin_pos : 0 < hX.isHermitian.isSymm.minEigenvalue := hX.isSymm_minEigenvalue_pos
  have hcombined : (1 - γ) * μ * (hX.isHermitian.isSymm.minEigenvalue)⁻¹ ≤ ω :=
    (hquad_lo.trans hquad_hi).trans_eq' (by rw [hv_norm])
  have h1 : (1 - γ) * μ ≤ ω * hX.isHermitian.isSymm.minEigenvalue := by
    have h2 := mul_le_mul_of_nonneg_right hcombined hmin_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hmin_pos.ne', mul_one] at h2
  exact (div_le_iff₀ hω).mpr (by linarith)

/-- **Lemma 1 (`\label{lem: eigs}`, `sn-article.tex` lines 912–918)**: for any point
`(X, y, S)` in `IsInFrobeniusNeighborhood A b C γ` with `μ = (X * S).trace / |n|` and
`max e_max(X) e_max(S) ≤ ω` (`0 < ω`), both smallest eigenvalues satisfy
`(1 - γ) * μ / ω ≤ e_min(X)` and `(1 - γ) * μ / ω ≤ e_min(S)`. -/
theorem minEigenvalue_ge_of_isInFrobeniusNeighborhood {n m : Type*} [Fintype n] [Nonempty n]
    [Fintype m] [DecidableEq n] {A : m → Matrix n n ℝ} {b : m → ℝ} {C X S : Matrix n n ℝ}
    {y : m → ℝ} {γ μ ω : ℝ} (hX : X.PosDef) (hS : S.PosDef)
    (hNF : IsInFrobeniusNeighborhood A b C γ X y S)
    (hμ : μ = (X * S).trace / (Fintype.card n : ℝ))
    (hω : 0 < ω)
    (hω_max : max hX.isHermitian.isSymm.maxEigenvalue hS.isHermitian.isSymm.maxEigenvalue ≤ ω) :
    (1 - γ) * μ / ω ≤ hX.isHermitian.isSymm.minEigenvalue ∧
      (1 - γ) * μ / ω ≤ hS.isHermitian.isSymm.minEigenvalue := by
  rcases isInFrobeniusNeighborhood_iff.mp hNF with ⟨-, -, μ', hμ'_pos, htr, hnorm⟩
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hμ_eq : μ = μ' := by rw [hμ, htr, mul_div_cancel_left₀ _ hcard.ne']
  subst hμ_eq
  have hωX : hX.isHermitian.isSymm.maxEigenvalue ≤ ω := (le_max_left _ _).trans hω_max
  have hωS : hS.isHermitian.isSymm.maxEigenvalue ≤ ω := (le_max_right _ _).trans hω_max
  have hnorm_comm : matrixFrobNorm (sdoCentralityMatrix S X μ) ≤ γ * μ := by
    rw [sdoCentralityMatrix_def, matrixFrobNorm_sdoCentralityMatrix_comm hX hS μ]
    exact hnorm
  exact ⟨minEigenvalue_ge_of_centrality_bound hX hS hω hωS hnorm,
    minEigenvalue_ge_of_centrality_bound hS hX hω hωX hnorm_comm⟩

/-- Positive definiteness of `CFC.sqrt X` and `(CFC.sqrt X)⁻¹` for positive-definite `X`. -/
theorem posDef_cfcSqrt_and_inv {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosDef) :
    (CFC.sqrt X).PosDef ∧ ((CFC.sqrt X)⁻¹).PosDef := by
  have hQ : (CFC.sqrt X).PosDef :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X)).posDef_iff_isUnit.mpr
      (hX.isStrictlyPositive.isUnit_cfcSqrt X)
  exact ⟨hQ, hQ.inv⟩

private lemma spectralCond_cfcSqrt_sq_le {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosDef) :
    (posDef_cfcSqrt_and_inv hX).1.spectralCond ^ 2 ≤ hX.spectralCond ∧
      (posDef_cfcSqrt_and_inv hX).2.spectralCond ^ 2 ≤ hX.spectralCond := by
  set hQ := (posDef_cfcSqrt_and_inv hX).1
  obtain ⟨-, hQsq, -, -, -⟩ := posDef_cfcSqrt_props hX
  have hmin_le : Real.sqrt hX.isHermitian.isSymm.minEigenvalue ≤
      hQ.isHermitian.isSymm.minEigenvalue := by
    obtain ⟨v, hv1, heig⟩ := hQ.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hX_eig : X *ᵥ v = (hQ.isHermitian.isSymm.minEigenvalue ^ 2) • v := by
      calc X *ᵥ v = (CFC.sqrt X * CFC.sqrt X) *ᵥ v := by rw [hQsq]
        _ = CFC.sqrt X *ᵥ (CFC.sqrt X *ᵥ v) := by rw [mulVec_mulVec]
        _ = CFC.sqrt X *ᵥ (hQ.isHermitian.isSymm.minEigenvalue • v) := by rw [heig]
        _ = (hQ.isHermitian.isSymm.minEigenvalue ^ 2) • v := by
            rw [mulVec_smul, heig, smul_smul, sq]
    have hmem := (hX.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne hX_eig).1
    exact Real.sqrt_le_iff.mpr ⟨hQ.isSymm_minEigenvalue_pos.le, hmem⟩
  have hmax_le : hQ.isHermitian.isSymm.maxEigenvalue ≤
      Real.sqrt hX.isHermitian.isSymm.maxEigenvalue := by
    obtain ⟨v, hv1, heig⟩ := hQ.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hX_eig : X *ᵥ v = (hQ.isHermitian.isSymm.maxEigenvalue ^ 2) • v := by
      calc X *ᵥ v = (CFC.sqrt X * CFC.sqrt X) *ᵥ v := by rw [hQsq]
        _ = CFC.sqrt X *ᵥ (CFC.sqrt X *ᵥ v) := by rw [mulVec_mulVec]
        _ = CFC.sqrt X *ᵥ (hQ.isHermitian.isSymm.maxEigenvalue • v) := by rw [heig]
        _ = (hQ.isHermitian.isSymm.maxEigenvalue ^ 2) • v := by
            rw [mulVec_smul, heig, smul_smul, sq]
    have hmem := (hX.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne hX_eig).2
    exact Real.le_sqrt_of_sq_le hmem
  have hQ_le : hQ.spectralCond ≤
      Real.sqrt hX.isHermitian.isSymm.maxEigenvalue /
        Real.sqrt hX.isHermitian.isSymm.minEigenvalue := by
    rw [PosDef.spectralCond_def]
    exact div_le_div₀ (Real.sqrt_nonneg _) hmax_le
      (Real.sqrt_pos.mpr hX.isSymm_minEigenvalue_pos) hmin_le
  have hcond_nn : 0 ≤ hQ.spectralCond := by
    rw [PosDef.spectralCond_def]
    exact div_nonneg hQ.maxEigenvalue_pos.le hQ.isSymm_minEigenvalue_pos.le
  have hsq : hQ.spectralCond ^ 2 ≤ hX.spectralCond := by
    calc hQ.spectralCond ^ 2
      _ ≤ (Real.sqrt hX.isHermitian.isSymm.maxEigenvalue /
            Real.sqrt hX.isHermitian.isSymm.minEigenvalue) ^ 2 :=
          pow_le_pow_left₀ hcond_nn hQ_le 2
      _ = hX.spectralCond := by
          rw [div_pow, Real.sq_sqrt hX.maxEigenvalue_pos.le,
            Real.sq_sqrt hX.isSymm_minEigenvalue_pos.le, PosDef.spectralCond_def]
  exact ⟨hsq, by change hQ.inv.spectralCond ^ 2 ≤ hX.spectralCond; rwa [PosDef.spectralCond_inv]⟩

/-- **Element conditioning bounds (`sn-article.tex`, lines 941–944)**: for `(X, y, S)` in
`IsInFrobeniusNeighborhood A b C γ` with `γ < 1`, `μ = (X * S).trace / |n|`, and
`max e_max(X) e_max(S) ≤ ω` (`0 < ω`), all eight operators
`X, X⁻¹, S, S⁻¹, X^{1/2}, X^{-1/2}, S^{1/2}, S^{-1/2}` satisfy the explicit condition bounds
`ω ^ 2 / ((1 - γ) * μ)` and `ω / Real.sqrt ((1 - γ) * μ)`. -/
theorem spectralCond_elements_le_of_isInFrobeniusNeighborhood {n m : Type*} [Fintype n]
    [Nonempty n] [Fintype m] [DecidableEq n] {A : m → Matrix n n ℝ} {b : m → ℝ}
    {C X S : Matrix n n ℝ} {y : m → ℝ} {γ μ ω : ℝ} (hX : X.PosDef) (hS : S.PosDef)
    (hNF : IsInFrobeniusNeighborhood A b C γ X y S)
    (hγ : γ < 1) (hμ : μ = (X * S).trace / (Fintype.card n : ℝ)) (hω : 0 < ω)
    (hω_max : max hX.isHermitian.isSymm.maxEigenvalue hS.isHermitian.isSymm.maxEigenvalue ≤ ω) :
    hX.spectralCond ≤ ω ^ 2 / ((1 - γ) * μ) ∧
      hX.inv.spectralCond ≤ ω ^ 2 / ((1 - γ) * μ) ∧
      hS.spectralCond ≤ ω ^ 2 / ((1 - γ) * μ) ∧
      hS.inv.spectralCond ≤ ω ^ 2 / ((1 - γ) * μ) ∧
      (posDef_cfcSqrt_and_inv hX).1.spectralCond ≤ ω / Real.sqrt ((1 - γ) * μ) ∧
      (posDef_cfcSqrt_and_inv hX).2.spectralCond ≤ ω / Real.sqrt ((1 - γ) * μ) ∧
      (posDef_cfcSqrt_and_inv hS).1.spectralCond ≤ ω / Real.sqrt ((1 - γ) * μ) ∧
      (posDef_cfcSqrt_and_inv hS).2.spectralCond ≤ ω / Real.sqrt ((1 - γ) * μ) := by
  rcases isInFrobeniusNeighborhood_iff.mp hNF with ⟨-, -, μ', hμ'_pos, htr, -⟩
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hμ_pos : 0 < μ := by rw [hμ, htr, mul_div_cancel_left₀ _ hcard.ne']; exact hμ'_pos
  obtain ⟨hminX, hminS⟩ :=
    minEigenvalue_ge_of_isInFrobeniusNeighborhood hX hS hNF hμ hω hω_max
  have hden_pos : 0 < (1 - γ) * μ := mul_pos (sub_pos.mpr hγ) hμ_pos
  have hlo_pos : 0 < (1 - γ) * μ / ω := div_pos hden_pos hω
  have hωX : hX.isHermitian.isSymm.maxEigenvalue ≤ ω := (le_max_left _ _).trans hω_max
  have hωS : hS.isHermitian.isSymm.maxEigenvalue ≤ ω := (le_max_right _ _).trans hω_max
  have hcondX : hX.spectralCond ≤ ω ^ 2 / ((1 - γ) * μ) := by
    calc hX.spectralCond
      _ = hX.isHermitian.isSymm.maxEigenvalue / hX.isHermitian.isSymm.minEigenvalue :=
          hX.spectralCond_def
      _ ≤ ω / ((1 - γ) * μ / ω) :=
          div_le_div₀ hω.le hωX hlo_pos hminX
      _ = ω ^ 2 / ((1 - γ) * μ) := by field_simp [hω.ne', hden_pos.ne']
  have hcondS : hS.spectralCond ≤ ω ^ 2 / ((1 - γ) * μ) := by
    calc hS.spectralCond
      _ = hS.isHermitian.isSymm.maxEigenvalue / hS.isHermitian.isSymm.minEigenvalue :=
          hS.spectralCond_def
      _ ≤ ω / ((1 - γ) * μ / ω) :=
          div_le_div₀ hω.le hωS hlo_pos hminS
      _ = ω ^ 2 / ((1 - γ) * μ) := by field_simp [hω.ne', hden_pos.ne']
  have hsqrt_le : ∀ {M : Matrix n n ℝ} (hM : M.PosDef),
      hM.spectralCond ≤ ω ^ 2 / ((1 - γ) * μ) →
      (posDef_cfcSqrt_and_inv hM).1.spectralCond ≤ ω / Real.sqrt ((1 - γ) * μ) := by
    intro M hM hM_cond
    have hrhs : ω ^ 2 / ((1 - γ) * μ) = (ω / Real.sqrt ((1 - γ) * μ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hden_pos.le]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    exact (spectralCond_cfcSqrt_sq_le hM).1.trans (hM_cond.trans_eq hrhs)
  have hcondSqrtX := hsqrt_le hX hcondX
  have hcondSqrtS := hsqrt_le hS hcondS
  refine ⟨hcondX, ?_, hcondS, ?_, hcondSqrtX, ?_, hcondSqrtS, ?_⟩
  · rwa [PosDef.spectralCond_inv]
  · rwa [PosDef.spectralCond_inv]
  · change (posDef_cfcSqrt_and_inv hX).1.inv.spectralCond ≤ _; rwa [PosDef.spectralCond_inv]
  · change (posDef_cfcSqrt_and_inv hS).1.inv.spectralCond ≤ _; rwa [PosDef.spectralCond_inv]

end LemmaOneAndElements

/-! ### 2. Gram Lemma and Structural Conditioning Identities -/

section GramLemmaAndStructure

private lemma isSymm_mul_mul_transpose {m₁ n₁ : Type*} [Fintype n₁]
    (T : Matrix m₁ n₁ ℝ) {D : Matrix n₁ n₁ ℝ} (hD : D.IsSymm) :
    (T * D * Tᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hD.eq, Matrix.mul_assoc]

private lemma quad_mul_mul_transpose {m₁ n₁ : Type*} [Fintype m₁] [Fintype n₁]
    (T : Matrix m₁ n₁ ℝ) (D : Matrix n₁ n₁ ℝ) (c : m₁ → ℝ) :
    c ⬝ᵥ ((T * D * Tᵀ) *ᵥ c) = (Tᵀ *ᵥ c) ⬝ᵥ (D *ᵥ (Tᵀ *ᵥ c)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

private lemma nonempty_of_self_mul_transpose_posDef {m₁ n₁ : Type*}
    [Finite m₁] [Nonempty m₁] [Fintype n₁] {T : Matrix m₁ n₁ ℝ} (hTT : (T * Tᵀ).PosDef) :
    Nonempty n₁ := by
  let _ := Fintype.ofFinite m₁
  by_contra hne
  have _ : IsEmpty n₁ := not_nonempty_iff.mp hne
  have h0 : T * Tᵀ = 0 := by ext i j; simp [Matrix.mul_apply]
  obtain ⟨i₀⟩ := ‹Nonempty m₁›
  have hc : (fun _ : m₁ ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h i₀)
  have hpos := hTT.dotProduct_mulVec_pos hc
  rw [h0, zero_mulVec, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Positive definiteness of `T * D * Tᵀ` when `T * Tᵀ` and `D` are positive definite. -/
theorem posDef_mul_mul_transpose {m₁ n₁ : Type*} [Finite m₁] [Nonempty m₁] [Fintype n₁]
    {T : Matrix m₁ n₁ ℝ} {D : Matrix n₁ n₁ ℝ}
    (hTT : (T * Tᵀ).PosDef) (hD : D.PosDef) :
    (T * D * Tᵀ).PosDef := by
  let _ := Fintype.ofFinite m₁
  have _ : Nonempty n₁ := nonempty_of_self_mul_transpose_posDef hTT
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_mul_mul_transpose T hD.isHermitian.isSymm)) fun c hc ↦ ?_
  rw [star_trivial, quad_mul_mul_transpose]
  have hminD : 0 < hD.isHermitian.isSymm.minEigenvalue := hD.isSymm_minEigenvalue_pos
  have hminTT : 0 < hTT.isHermitian.isSymm.minEigenvalue := hTT.isSymm_minEigenvalue_pos
  have hc_pos : 0 < c ⬝ᵥ c := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := c)).mpr hc
  have hT_sq : (Tᵀ *ᵥ c) ⬝ᵥ (Tᵀ *ᵥ c) = c ⬝ᵥ ((T * Tᵀ) *ᵥ c) := by
    symm; rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  calc 0
    _ < hD.isHermitian.isSymm.minEigenvalue *
          (hTT.isHermitian.isSymm.minEigenvalue * (c ⬝ᵥ c)) :=
        mul_pos hminD (mul_pos hminTT hc_pos)
    _ ≤ hD.isHermitian.isSymm.minEigenvalue * ((Tᵀ *ᵥ c) ⬝ᵥ (Tᵀ *ᵥ c)) := by
        rw [hT_sq]
        exact mul_le_mul_of_nonneg_left
          (hTT.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le c) hminD.le
    _ ≤ (Tᵀ *ᵥ c) ⬝ᵥ (D *ᵥ (Tᵀ *ᵥ c)) :=
        hD.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le (Tᵀ *ᵥ c)

/-- **Gram Lemma (`sn-article.tex`, lines 921–924)**: for any full row-rank matrix
`T : Matrix m₁ n₁ ℝ` (via `(T * Tᵀ).PosDef`) and positive definite `D : Matrix n₁ n₁ ℝ`,
`T * D * Tᵀ` is positive definite and `κ₂(T * D * Tᵀ) ≤ κ₂(D) * κ₂(T * Tᵀ)`. -/
theorem spectralCond_mul_mul_transpose_le {m₁ n₁ : Type*} [Fintype m₁] [Nonempty m₁]
    [Fintype n₁] {T : Matrix m₁ n₁ ℝ} {D : Matrix n₁ n₁ ℝ}
    (hTT : (T * Tᵀ).PosDef) (hD : D.PosDef) :
    (posDef_mul_mul_transpose hTT hD).spectralCond ≤ hD.spectralCond * hTT.spectralCond := by
  have _ : Nonempty n₁ := nonempty_of_self_mul_transpose_posDef hTT
  have hminD : 0 < hD.isHermitian.isSymm.minEigenvalue := hD.isSymm_minEigenvalue_pos
  have hminTT : 0 < hTT.isHermitian.isSymm.minEigenvalue := hTT.isSymm_minEigenvalue_pos
  have hmaxD_nn : 0 ≤ hD.isHermitian.isSymm.maxEigenvalue := hD.maxEigenvalue_pos.le
  have hT_sq : ∀ c : m₁ → ℝ, (Tᵀ *ᵥ c) ⬝ᵥ (Tᵀ *ᵥ c) = c ⬝ᵥ ((T * Tᵀ) *ᵥ c) := fun c ↦ by
    symm; rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hlo : ∀ c : m₁ → ℝ,
      hD.isHermitian.isSymm.minEigenvalue * hTT.isHermitian.isSymm.minEigenvalue * (c ⬝ᵥ c) ≤
        c ⬝ᵥ ((T * D * Tᵀ) *ᵥ c) := fun c ↦ by
    rw [quad_mul_mul_transpose, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hminD.le)
      (hD.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le (Tᵀ *ᵥ c))
    rw [hT_sq]
    exact hTT.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le c
  have hhi : ∀ c : m₁ → ℝ,
      c ⬝ᵥ ((T * D * Tᵀ) *ᵥ c) ≤
        hD.isHermitian.isSymm.maxEigenvalue * hTT.isHermitian.isSymm.maxEigenvalue *
          (c ⬝ᵥ c) := fun c ↦ by
    rw [quad_mul_mul_transpose, mul_assoc]
    refine (hD.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul (Tᵀ *ᵥ c)).trans ?_
    rw [hT_sq]
    exact mul_le_mul_of_nonneg_left
      (hTT.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul c) hmaxD_nn
  have hcond := (posDef_mul_mul_transpose hTT hD).spectralCond_le_of_rayleigh_bounds
    (mul_pos hminD hminTT) hlo hhi
  exact hcond.trans_eq (by rw [PosDef.spectralCond_def, PosDef.spectralCond_def, div_mul_div_comm])

/-- Signed horizontal block operator $E^{(k)} = [-\mathcal{F}_s \;\; \mathcal{E}_s]$ of size
$N \times 2N$ (matching lines 902, 927 of `sn-article.tex`, repairing the missing minus sign on
line 952). -/
noncomputable def ossMatrixE_block {n : ℕ} (P X S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (UpperTriIdx n) (UpperTriIdx n ⊕ UpperTriIdx n) ℝ :=
  Matrix.fromCols (-ossMatrixF P X) (ossMatrixE P S)

lemma ossMatrixE_block_def {n : ℕ} (P X S : Matrix (Fin n) (Fin n) ℝ) :
    ossMatrixE_block P X S = Matrix.fromCols (-ossMatrixF P X) (ossMatrixE P S) := by rfl

@[simp, grind =] lemma ossMatrixE_block_apply {n : ℕ} (P X S : Matrix (Fin n) (Fin n) ℝ)
    (u : UpperTriIdx n) (j : UpperTriIdx n ⊕ UpperTriIdx n) :
    ossMatrixE_block P X S u j =
      Matrix.fromCols (-ossMatrixF P X) (ossMatrixE P S) u j := by rfl

/-- The $2N \times 2N$ Gram matrix $D^{(k)} = (E^{(k)})^\top E^{(k)}$ from Section 5.2
(`sn-article.tex`, lines 901–904, 926–929, 953). -/
noncomputable def ossGramD {n : ℕ} (P X S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (UpperTriIdx n ⊕ UpperTriIdx n) (UpperTriIdx n ⊕ UpperTriIdx n) ℝ :=
  (ossMatrixE_block P X S)ᵀ * ossMatrixE_block P X S

lemma ossGramD_def {n : ℕ} (P X S : Matrix (Fin n) (Fin n) ℝ) :
    ossGramD P X S = (ossMatrixE_block P X S)ᵀ * ossMatrixE_block P X S := by rfl

@[simp, grind =] lemma ossGramD_apply {n : ℕ} (P X S : Matrix (Fin n) (Fin n) ℝ)
    (i j : UpperTriIdx n ⊕ UpperTriIdx n) :
    ossGramD P X S i j = ((ossMatrixE_block P X S)ᵀ * ossMatrixE_block P X S) i j := by rfl

/-- Tall block basis matrix $T = \mathrm{diag}(\mathcal{A}_s^\top, Q_2)$ of size
$2N \times (m + k)$ (lines 904–907, 929–932 of `sn-article.tex`, repairing $\mathcal{A}^\top$
to $\mathcal{A}_s^\top$). -/
noncomputable def ossBlockT {n : ℕ} {m k : Type*}
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ) :
    Matrix (UpperTriIdx n ⊕ UpperTriIdx n) (m ⊕ k) ℝ :=
  Matrix.fromBlocks (sdoConstraintMatrix A)ᵀ 0 0 Q₂

lemma ossBlockT_def {n : ℕ} {m k : Type*}
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ) :
    ossBlockT A Q₂ = Matrix.fromBlocks (sdoConstraintMatrix A)ᵀ 0 0 Q₂ := by rfl

@[simp, grind =] lemma ossBlockT_apply {n : ℕ} {m k : Type*}
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ)
    (i : UpperTriIdx n ⊕ UpperTriIdx n) (j : m ⊕ k) :
    ossBlockT A Q₂ i j = Matrix.fromBlocks (sdoConstraintMatrix A)ᵀ 0 0 Q₂ i j := by rfl

/-- Exact factorization `ossMatrixM A Q₂ P X S = ossMatrixE_block P X S * ossBlockT A Q₂`. -/
theorem ossMatrixE_block_mul_ossBlockT {n : ℕ} {m k : Type*}
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ)
    (P X S : Matrix (Fin n) (Fin n) ℝ) :
    ossMatrixE_block P X S * ossBlockT A Q₂ = ossMatrixM A Q₂ P X S := by
  ext u (j | j)
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, ossMatrixE_block_apply,
      ossBlockT_apply, ossMatrixM_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, add_zero, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, ossMatrixE_block_apply,
      ossBlockT_apply, ossMatrixM_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add]

/-- Explicit $2 \times 2$ block form of `ossGramD`, showing $(\mathcal{F}_s)^\top \mathcal{F}_s$
and $(\mathcal{E}_s)^\top \mathcal{E}_s$ on the diagonal (fixing the missing transposes in
lines 902, 903, 927, 928 of `sn-article.tex`). -/
theorem ossGramD_eq_fromBlocks {n : ℕ} (P X S : Matrix (Fin n) (Fin n) ℝ) :
    ossGramD P X S =
      Matrix.fromBlocks
        ((ossMatrixF P X)ᵀ * ossMatrixF P X)
        (-((ossMatrixF P X)ᵀ * ossMatrixE P S))
        (-((ossMatrixE P S)ᵀ * ossMatrixF P X))
        ((ossMatrixE P S)ᵀ * ossMatrixE P S) := by
  ext (i | i) (j | j)
  · simp only [ossGramD_apply, Matrix.mul_apply, transpose_apply, ossMatrixE_block_apply,
      Matrix.fromCols_apply_inl, Matrix.fromBlocks_apply₁₁, Matrix.neg_apply, neg_mul_neg]
  · simp only [ossGramD_apply, Matrix.mul_apply, transpose_apply, ossMatrixE_block_apply,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
  · simp only [ossGramD_apply, Matrix.mul_apply, transpose_apply, ossMatrixE_block_apply,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₂₁,
      Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
  · simp only [ossGramD_apply, Matrix.mul_apply, transpose_apply, ossMatrixE_block_apply,
      Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₂₂]

/-- Repaired Gram factorization:
`(ossMatrixM A Q₂ P X S)ᵀ * ossMatrixM A Q₂ P X S =
(ossBlockT A Q₂)ᵀ * ossGramD P X S * ossBlockT A Q₂`,
establishing the `Tᵀ * D * T` orientation (rather than `T * D * Tᵀ` in `sn-article.tex`
line 934). -/
theorem transpose_ossMatrixM_mul_ossMatrixM {n : ℕ} {m k : Type*}
    (A : m → Matrix (Fin n) (Fin n) ℝ) (Q₂ : Matrix (UpperTriIdx n) k ℝ)
    (P X S : Matrix (Fin n) (Fin n) ℝ) :
    (ossMatrixM A Q₂ P X S)ᵀ * ossMatrixM A Q₂ P X S =
      (ossBlockT A Q₂)ᵀ * ossGramD P X S * ossBlockT A Q₂ := by
  rw [← ossMatrixE_block_mul_ossBlockT A Q₂ P X S, transpose_mul, ossGramD_def]
  simp only [Matrix.mul_assoc]

private lemma not_posDef_transpose_mul_self_of_card_lt {p q : Type*}
    [Fintype p] [Fintype q] (E : Matrix p q ℝ) (hlt : Fintype.card p < Fintype.card q) :
    ¬ (Eᵀ * E).PosDef := by
  intro hpd
  classical
  let L : (q → ℝ) →ₗ[ℝ] (p → ℝ) := E.mulVecLin
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hrange_le : Module.finrank ℝ (LinearMap.range L) ≤ Fintype.card p := by
    simpa only [Module.finrank_pi] using (LinearMap.range L).finrank_le
  rw [Module.finrank_pi] at hrk
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hEv : E *ᵥ v = 0 := hv_mem
  have hq_pos := hpd.dotProduct_mulVec_pos hv_ne
  have hq_zero : star v ⬝ᵥ ((Eᵀ * E) *ᵥ v) = 0 := by
    rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hEv, dotProduct_zero]
  linarith

/-- **Rank deficiency of $D^{(k)}$ (`sn-article.tex`, lines 934 and 953–955)**: for every
`n ≥ 1` and all `P, X, S`, `ossGramD P X S` is **never** positive definite, because
`ossMatrixE_block P X S` maps a `2N`-dimensional space into an `N`-dimensional space. Hence the
Gram Lemma (`spectralCond_mul_mul_transpose_le`) cannot be applied to `D^{(k)}`. -/
theorem not_posDef_ossGramD {n : ℕ} [NeZero n] (P X S : Matrix (Fin n) (Fin n) ℝ) :
    ¬ (ossGramD P X S).PosDef := by
  rw [ossGramD_def]
  refine not_posDef_transpose_mul_self_of_card_lt (ossMatrixE_block P X S) ?_
  have hn : 0 < n := NeZero.pos n
  have hcard : 0 < Fintype.card (UpperTriIdx n) := by
    rw [card_upperTriIdx]
    exact Nat.div_pos (by nlinarith) zero_lt_two
  rw [Fintype.card_sum]
  omega

/-- The unsigned literal $N \times 2N$ block `[ossMatrixF P X   ossMatrixE P S]` from
`sn-article.tex` line 952 likewise never has a positive-definite Gram matrix `Eᵀ * E`. -/
theorem not_posDef_ossGramD_literal {n : ℕ} [NeZero n] (P X S : Matrix (Fin n) (Fin n) ℝ) :
    ¬ ((Matrix.fromCols (ossMatrixF P X) (ossMatrixE P S))ᵀ *
        Matrix.fromCols (ossMatrixF P X) (ossMatrixE P S)).PosDef := by
  refine not_posDef_transpose_mul_self_of_card_lt _ ?_
  have hn : 0 < n := NeZero.pos n
  have hcard : 0 < Fintype.card (UpperTriIdx n) := by
    rw [card_upperTriIdx]
    exact Nat.div_pos (by nlinarith) zero_lt_two
  rw [Fintype.card_sum]
  omega

/-- **Non-symmetry of $\mathcal{F}_s$ (`sn-article.tex`, lines 902, 927)**: for
$P = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ and $X = \mathrm{diag}(1, 3)$,
`(ossMatrixF P X)ᵀ ≠ ossMatrixF P X` and
`(ossMatrixF P X)ᵀ * ossMatrixF P X ≠ ossMatrixF P X * ossMatrixF P X`,
refuting $(\mathcal{F}_s)^2$ in $D^{(k)} = (E^{(k)})^\top E^{(k)}$. -/
theorem exists_ossMatrixF_not_isSymm_fin_two :
    ∃ P X : Matrix (Fin 2) (Fin 2) ℝ,
      P.PosDef ∧ X.PosDef ∧
      (ossMatrixF P X)ᵀ ≠ ossMatrixF P X ∧
      (ossMatrixF P X)ᵀ * ossMatrixF P X ≠ ossMatrixF P X * ossMatrixF P X := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ) / 3, -1 / 3; -1 / 3, 2 / 3]
  let X : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3]
  have hP_symm : P.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hP_pd : P.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hP_symm) fun v hv ↦ ?_
    have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! h0; exact hv (funext fun i ↦ by fin_cases i <;> simp [h0])
    have hq : star v ⬝ᵥ (P *ᵥ v) = (v 0 + v 1) ^ 2 + v 0 ^ 2 + v 1 ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, P, Fin.isValue,
        of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one]
      ring
    rw [hq]
    rcases hv01 with h0 | h1 <;> positivity
  have hX_pd : X.PosDef := by rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX_pd.isHermitian
  have hPinv_eq : P⁻¹ = Pinv := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hPinv_symm : P⁻¹.IsSymm := by
    rw [hPinv_eq]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  let E₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let E₃ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
  have hE₁ : E₁.IsSymm := isSymm_diagonal _
  have hE₃ : E₃.IsSymm := isSymm_diagonal _
  have hFE₁ : ossMatrixF P X *ᵥ E₁.svec =
      ((diagonal ![4 / 3, -1 / 3] : Matrix (Fin 2) (Fin 2) ℝ)).svec := by
    rw [ossMatrixF_def, symmKronecker_mulVec_svec _ _ hE₁, hPinv_symm.eq, transpose_mul,
      hP_symm.eq, hX_symm.eq, hPinv_eq]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, X, E₁, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hFE₃ : ossMatrixF P X *ᵥ E₃.svec =
      ((diagonal ![-1, 4] : Matrix (Fin 2) (Fin 2) ℝ)).svec := by
    rw [ossMatrixF_def, symmKronecker_mulVec_svec _ _ hE₃, hPinv_symm.eq, transpose_mul,
      hP_symm.eq, hX_symm.eq, hPinv_eq]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, X, E₃, vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  have h_e3_fe1 : E₃.svec ⬝ᵥ (ossMatrixF P X *ᵥ E₁.svec) = -1 / 3 := by
    rw [hFE₁, dotProduct_svec_eq_trace_mul hE₃ (isSymm_diagonal _)]
    simp [E₃, trace, Fin.sum_univ_two]
  have h_e1_fe3 : E₁.svec ⬝ᵥ (ossMatrixF P X *ᵥ E₃.svec) = -1 := by
    rw [hFE₃, dotProduct_svec_eq_trace_mul hE₁ (isSymm_diagonal _)]
    simp [E₁, trace, Fin.sum_univ_two]
  have hns : (ossMatrixF P X)ᵀ ≠ ossMatrixF P X := fun hsym ↦ by
    have h1 : E₁.svec ⬝ᵥ ((ossMatrixF P X)ᵀ *ᵥ E₃.svec) =
        E₃.svec ⬝ᵥ (ossMatrixF P X *ᵥ E₁.svec) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]
    rw [hsym] at h1
    linarith
  have h_ftf : E₁.svec ⬝ᵥ (((ossMatrixF P X)ᵀ * ossMatrixF P X) *ᵥ E₁.svec) = 17 / 9 := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, hFE₁,
      dotProduct_svec_eq_trace_mul (isSymm_diagonal _) (isSymm_diagonal _)]
    simp [trace, Fin.sum_univ_two]; norm_num
  have h_ff : E₁.svec ⬝ᵥ ((ossMatrixF P X * ossMatrixF P X) *ᵥ E₁.svec) = 19 / 9 := by
    have hFE₁_eq : (diagonal ![4 / 3, -1 / 3] : Matrix (Fin 2) (Fin 2) ℝ) =
        (4 / 3 : ℝ) • E₁ + (-1 / 3 : ℝ) • E₃ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E₁, E₃]
    rw [← mulVec_mulVec, hFE₁, hFE₁_eq, svec_add, svec_smul, svec_smul, mulVec_add, mulVec_smul,
      mulVec_smul, hFE₁, hFE₃, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, dotProduct_svec_eq_trace_mul hE₁ (isSymm_diagonal _),
      dotProduct_svec_eq_trace_mul hE₁ (isSymm_diagonal _)]
    simp [E₁, trace, Fin.sum_univ_two]; norm_num
  refine ⟨P, X, hP_pd, hX_pd, hns, fun heq ↦ ?_⟩
  have hq := congrArg (fun M ↦ E₁.svec ⬝ᵥ (M *ᵥ E₁.svec)) heq
  linarith

private lemma isSymm_sum_smul {n : ℕ} {m : Type*} [Fintype m]
    {A : m → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i, (A i).IsSymm) (y : m → ℝ) :
    (∑ i : m, y i • A i).IsSymm := by
  rw [IsSymm, transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [transpose_smul, (hA i).eq]

/-- Positive definiteness of `(ossBlockT A Q₂)ᵀ * ossBlockT A Q₂` holds automatically whenever
`A` is symmetric and linearly independent and `Q₂` is a nullspace basis of `A`. -/
theorem posDef_transpose_ossBlockT_mul_ossBlockT {n : ℕ} {m k : Type*} [Finite m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A) (hQ₂ : IsSdoNullspaceBasis A Q₂) :
    ((ossBlockT A Q₂)ᵀ * ossBlockT A Q₂).PosDef := by
  let _ := Fintype.ofFinite m
  have hsym : ((ossBlockT A Q₂)ᵀ * ossBlockT A Q₂).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_transpose]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym) fun z hz ↦ ?_
  have hmul : ossBlockT A Q₂ *ᵥ z ≠ 0 := by
    intro h0
    let Δy : m → ℝ := z ∘ Sum.inl
    let lam : k → ℝ := z ∘ Sum.inr
    have hsplit : ossBlockT A Q₂ *ᵥ z =
        Sum.elim ((sdoConstraintMatrix A)ᵀ *ᵥ Δy) (Q₂ *ᵥ lam) := by
      ext (u | u)
      · simp only [mulVec, dotProduct, Fintype.sum_sum_type, ossBlockT_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, Sum.elim_inl, Δy]
        rfl
      · simp only [mulVec, dotProduct, Fintype.sum_sum_type, ossBlockT_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add, Sum.elim_inr, lam]
        rfl
    rw [hsplit] at h0
    have h1 : (sdoConstraintMatrix A)ᵀ *ᵥ Δy = 0 := funext fun u ↦ congrFun h0 (Sum.inl u)
    have h2 : Q₂ *ᵥ lam = 0 := funext fun u ↦ congrFun h0 (Sum.inr u)
    rw [transpose_sdoConstraintMatrix_mulVec] at h1
    have hsum : ∑ i : m, Δy i • A i = 0 :=
      svec_injective_of_isSymm (isSymm_sum_smul hA Δy) isSymm_zero (h1.trans svec_zero.symm)
    have hΔy0 : Δy = 0 := funext (Fintype.linearIndependent_iff.mp hAli Δy hsum)
    have hlam0 : lam = 0 := (isSdoNullspaceBasis_iff.mp hQ₂).2.1 (h2.trans (mulVec_zero Q₂).symm)
    exact hz (funext fun i ↦ match i with
      | Sum.inl i => congrFun hΔy0 i
      | Sum.inr j => congrFun hlam0 j)
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simpa only [star_trivial] using
    (dotProduct_self_star_pos_iff (v := ossBlockT A Q₂ *ᵥ z)).mpr hmul

end GramLemmaAndStructure

/-! ### 3. Repaired Theorem 5 and Claim 1 -/

section RepairedTheoremFive

private lemma matrixFrobNorm_svec_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) :
    M.svec ⬝ᵥ M.svec = matrixFrobNorm M ^ 2 := by
  rw [dotProduct_svec_eq_trace_mul hM hM, matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real, hM.eq]

private lemma l2_opNorm_cfcSqrt_sq_le {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosDef) :
    ‖(CFC.sqrt X).toEuclideanLin.toContinuousLinearMap‖ ^ 2 ≤
      hX.isHermitian.isSymm.maxEigenvalue := by
  set hQ := (posDef_cfcSqrt_and_inv hX).1
  rw [← hQ.posSemidef.maxEigenvalue_eq_l2_opNorm]
  obtain ⟨v, hv1, heig⟩ := hQ.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
  obtain ⟨-, hQsq, -, -, -⟩ := posDef_cfcSqrt_props hX
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hX_eig : X *ᵥ v = (hQ.isHermitian.isSymm.maxEigenvalue ^ 2) • v := by
    calc X *ᵥ v = (CFC.sqrt X * CFC.sqrt X) *ᵥ v := by rw [hQsq]
      _ = CFC.sqrt X *ᵥ (CFC.sqrt X *ᵥ v) := by rw [mulVec_mulVec]
      _ = CFC.sqrt X *ᵥ (hQ.isHermitian.isSymm.maxEigenvalue • v) := by rw [heig]
      _ = (hQ.isHermitian.isSymm.maxEigenvalue ^ 2) • v := by
          rw [mulVec_smul, heig, smul_smul, sq]
  exact (hX.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne hX_eig).2

private lemma aho_frob_lower {n : ℕ} [NeZero n] {X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ}
    {γ μ ω : ℝ} (hX : X.PosDef) (hS : S.PosDef) (hΔX_symm : ΔX.IsSymm) (hΔS_symm : ΔS.IsSymm)
    (horth : (ΔX * ΔS).trace = 0) (hμ : 0 < μ) (hγ : γ < 1 / 2)
    (hNF : matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ) (hω : 0 < ω)
    (hω_max : max hX.isHermitian.isSymm.maxEigenvalue hS.isHermitian.isSymm.maxEigenvalue ≤ ω) :
    (((1 - 2 * γ) * μ) ^ 2 / (2 * ω ^ 2)) *
        (matrixFrobNorm ΔX ^ 2 + matrixFrobNorm ΔS ^ 2) ≤
      matrixFrobNorm (zhangTransform 1 (X * ΔS + ΔX * S)) ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX.isHermitian
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  let R : Matrix (Fin n) (Fin n) ℝ := zhangTransform 1 (X * ΔS + ΔX * S)
  have hωX : hX.isHermitian.isSymm.maxEigenvalue ≤ ω := (le_max_left _ _).trans hω_max
  have hωS : hS.isHermitian.isSymm.maxEigenvalue ≤ ω := (le_max_right _ _).trans hω_max
  have hwhit_bound : ∀ {P M ΔP ΔM : Matrix (Fin n) (Fin n) ℝ}
      (hP : P.PosDef), M.PosDef → ΔP.IsSymm → ΔM.IsSymm →
      (ΔP * ΔM).trace = 0 →
      matrixFrobNorm (sdoCentralityMatrix P M μ) ≤ γ * μ →
      zhangTransform 1 (P * ΔM + ΔP * M) = R →
      hP.isHermitian.isSymm.maxEigenvalue ≤ ω →
      (1 - 2 * γ) * μ * matrixFrobNorm ΔP ≤ ω * matrixFrobNorm R := by
    intro P M ΔP ΔM hP hM hΔP hΔM horthPM hNFPM heqPM hωP
    obtain ⟨hlo, -⟩ := aho_newton_whitened_bounds hP hM hΔP hΔM horthPM hμ hNFPM heqPM
    obtain ⟨-, -, hQdet, -, -⟩ := posDef_cfcSqrt_props hP
    set Q := CFC.sqrt P
    have hΔP_eq : ΔP = Q * (Q⁻¹ * ΔP * Q⁻¹) * Q := by
      calc ΔP = (Q * Q⁻¹) * ΔP * (Q⁻¹ * Q) := by
            rw [mul_nonsing_inv Q hQdet, nonsing_inv_mul Q hQdet, Matrix.one_mul, Matrix.mul_one]
        _ = Q * (Q⁻¹ * ΔP * Q⁻¹) * Q := by simp only [Matrix.mul_assoc]
    have hFrob_le : matrixFrobNorm ΔP ≤ ‖Q‖ ^ 2 * matrixFrobNorm (Q⁻¹ * ΔP * Q⁻¹) := by
      calc matrixFrobNorm ΔP
        _ = matrixFrobNorm (Q * (Q⁻¹ * ΔP * Q⁻¹) * Q) := by rw [← hΔP_eq]
        _ ≤ matrixFrobNorm (Q * (Q⁻¹ * ΔP * Q⁻¹)) * ‖Q‖ :=
            matrixFrobNorm_mul_le_mul_l2_opNorm _ Q
        _ ≤ (‖Q‖ * matrixFrobNorm (Q⁻¹ * ΔP * Q⁻¹)) * ‖Q‖ :=
            mul_le_mul_of_nonneg_right (matrixFrobNorm_mul_le_l2_opNorm_mul Q _) (norm_nonneg _)
        _ = ‖Q‖ ^ 2 * matrixFrobNorm (Q⁻¹ * ΔP * Q⁻¹) := by ring
    have hQ2_le : ‖Q‖ ^ 2 ≤ ω := (l2_opNorm_cfcSqrt_sq_le hP).trans hωP
    have hc_nn : 0 ≤ (1 - 2 * γ) * μ := mul_nonneg (by linarith only [hγ]) hμ.le
    calc (1 - 2 * γ) * μ * matrixFrobNorm ΔP
      _ ≤ (1 - 2 * γ) * μ * (‖Q‖ ^ 2 * matrixFrobNorm (Q⁻¹ * ΔP * Q⁻¹)) :=
          mul_le_mul_of_nonneg_left hFrob_le hc_nn
      _ = ‖Q‖ ^ 2 * ((1 - 2 * γ) * μ * matrixFrobNorm (Q⁻¹ * ΔP * Q⁻¹)) := by ring
      _ ≤ ω * matrixFrobNorm R :=
          mul_le_mul hQ2_le hlo (mul_nonneg hc_nn (matrixFrobNorm_nonneg _)) hω.le
  have hΔX_bnd : (1 - 2 * γ) * μ * matrixFrobNorm ΔX ≤ ω * matrixFrobNorm R :=
    hwhit_bound hX hS hΔX_symm hΔS_symm horth hNF rfl hωX
  have hΔS_bnd : (1 - 2 * γ) * μ * matrixFrobNorm ΔS ≤ ω * matrixFrobNorm R := by
    have horth' : (ΔS * ΔX).trace = 0 := by rw [trace_mul_comm, horth]
    have hNF' : matrixFrobNorm (sdoCentralityMatrix S X μ) ≤ γ * μ := by
      rw [sdoCentralityMatrix_def, matrixFrobNorm_sdoCentralityMatrix_comm hX hS μ]; exact hNF
    have heq' : zhangTransform 1 (S * ΔX + ΔS * X) = R := by
      simp only [R, zhangTransform_def, inv_one, transpose_one, Matrix.one_mul, Matrix.mul_one,
        transpose_add, transpose_mul, hX_symm.eq, hS_symm.eq, hΔX_symm.eq, hΔS_symm.eq]
      congr 1; abel
    exact hwhit_bound hS hX hΔS_symm hΔX_symm horth' hNF' heq' hωS
  have hc_pos : 0 < (1 - 2 * γ) * μ := mul_pos (by linarith only [hγ]) hμ
  have h1 : ((1 - 2 * γ) * μ * matrixFrobNorm ΔX) ^ 2 ≤ (ω * matrixFrobNorm R) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc_pos.le (matrixFrobNorm_nonneg _)) hΔX_bnd 2
  have h2 : ((1 - 2 * γ) * μ * matrixFrobNorm ΔS) ^ 2 ≤ (ω * matrixFrobNorm R) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc_pos.le (matrixFrobNorm_nonneg _)) hΔS_bnd 2
  have hsum : ((1 - 2 * γ) * μ) ^ 2 * (matrixFrobNorm ΔX ^ 2 + matrixFrobNorm ΔS ^ 2) ≤
      (2 * ω ^ 2) * matrixFrobNorm R ^ 2 := by nlinarith only [h1, h2]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hsum]

private lemma aho_frob_upper {n : ℕ} [NeZero n] {X S ΔX ΔS : Matrix (Fin n) (Fin n) ℝ} {ω : ℝ}
    (hX : X.PosDef) (hS : S.PosDef) (hΔX_symm : ΔX.IsSymm) (hΔS_symm : ΔS.IsSymm)
    (hω_max : max hX.isHermitian.isSymm.maxEigenvalue hS.isHermitian.isSymm.maxEigenvalue ≤ ω) :
    matrixFrobNorm (zhangTransform 1 (X * ΔS + ΔX * S)) ^ 2 ≤
      (2 * ω ^ 2) * (matrixFrobNorm ΔX ^ 2 + matrixFrobNorm ΔS ^ 2) := by
  open scoped Matrix.Norms.L2Operator in
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX.isHermitian
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  have hωX : hX.isHermitian.isSymm.maxEigenvalue ≤ ω := (le_max_left _ _).trans hω_max
  have hωS : hS.isHermitian.isSymm.maxEigenvalue ≤ ω := (le_max_right _ _).trans hω_max
  have hω_nn : 0 ≤ ω := le_trans hX.maxEigenvalue_pos.le hωX
  have hR_eq : zhangTransform 1 (X * ΔS + ΔX * S) =
      (1 / 2 : ℝ) • (X * ΔS + ΔS * X + ΔX * S + S * ΔX) := by
    simp only [zhangTransform_def, inv_one, transpose_one, Matrix.one_mul, Matrix.mul_one,
      transpose_add, transpose_mul, hX_symm.eq, hS_symm.eq, hΔX_symm.eq, hΔS_symm.eq]
    congr 1; abel
  have hX_op : ‖X‖ ≤ ω := by
    change ‖X.toEuclideanLin.toContinuousLinearMap‖ ≤ ω
    rw [← hX.posSemidef.maxEigenvalue_eq_l2_opNorm]; exact hωX
  have hS_op : ‖S‖ ≤ ω := by
    change ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ ω
    rw [← hS.posSemidef.maxEigenvalue_eq_l2_opNorm]; exact hωS
  have h1 : matrixFrobNorm (X * ΔS) ≤ ω * matrixFrobNorm ΔS :=
    (matrixFrobNorm_mul_le_l2_opNorm_mul X ΔS).trans
      (mul_le_mul_of_nonneg_right hX_op (matrixFrobNorm_nonneg _))
  have h2 : matrixFrobNorm (ΔS * X) ≤ ω * matrixFrobNorm ΔS :=
    (matrixFrobNorm_mul_le_mul_l2_opNorm ΔS X).trans
      ((mul_le_mul_of_nonneg_left hX_op (matrixFrobNorm_nonneg ΔS)).trans_eq (mul_comm _ _))
  have h3 : matrixFrobNorm (ΔX * S) ≤ ω * matrixFrobNorm ΔX :=
    (matrixFrobNorm_mul_le_mul_l2_opNorm ΔX S).trans
      ((mul_le_mul_of_nonneg_left hS_op (matrixFrobNorm_nonneg ΔX)).trans_eq (mul_comm _ _))
  have h4 : matrixFrobNorm (S * ΔX) ≤ ω * matrixFrobNorm ΔX :=
    (matrixFrobNorm_mul_le_l2_opNorm_mul S ΔX).trans
      (mul_le_mul_of_nonneg_right hS_op (matrixFrobNorm_nonneg _))
  have htri : matrixFrobNorm (X * ΔS + ΔS * X + ΔX * S + S * ΔX) ≤
      matrixFrobNorm (X * ΔS) + matrixFrobNorm (ΔS * X) + matrixFrobNorm (ΔX * S) +
        matrixFrobNorm (S * ΔX) := by
    have t1 := matrixFrobNorm_add_le (X * ΔS) (ΔS * X)
    have t2 := matrixFrobNorm_add_le (X * ΔS + ΔS * X) (ΔX * S)
    have t3 := matrixFrobNorm_add_le (X * ΔS + ΔS * X + ΔX * S) (S * ΔX)
    linarith only [t1, t2, t3]
  have hR_le : matrixFrobNorm (zhangTransform 1 (X * ΔS + ΔX * S)) ≤
      ω * (matrixFrobNorm ΔX + matrixFrobNorm ΔS) := by
    rw [hR_eq, matrixFrobNorm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    linarith only [htri, h1, h2, h3, h4]
  have hsq : matrixFrobNorm (zhangTransform 1 (X * ΔS + ΔX * S)) ^ 2 ≤
      (ω * (matrixFrobNorm ΔX + matrixFrobNorm ΔS)) ^ 2 :=
    pow_le_pow_left₀ (matrixFrobNorm_nonneg _) hR_le 2
  have h2sq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b ↦ by
    nlinarith only [sq_nonneg (a - b)]
  calc matrixFrobNorm (zhangTransform 1 (X * ΔS + ΔX * S)) ^ 2
    _ ≤ (ω * (matrixFrobNorm ΔX + matrixFrobNorm ΔS)) ^ 2 := hsq
    _ = ω ^ 2 * (matrixFrobNorm ΔX + matrixFrobNorm ΔS) ^ 2 := by ring
    _ ≤ ω ^ 2 * (2 * (matrixFrobNorm ΔX ^ 2 + matrixFrobNorm ΔS ^ 2)) :=
        mul_le_mul_of_nonneg_left (h2sq _ _) (sq_nonneg ω)
    _ = (2 * ω ^ 2) * (matrixFrobNorm ΔX ^ 2 + matrixFrobNorm ΔS ^ 2) := by ring

private lemma aho_rayleigh_sandwich {n : ℕ} {m k : Type*} [NeZero n] [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    {X S : Matrix (Fin n) (Fin n) ℝ} {γ μ ω : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hQ₂_null : sdoConstraintMatrix A * Q₂ = 0)
    (hX : X.PosDef) (hS : S.PosDef) (hμ : 0 < μ) (hγ : γ < 1 / 2)
    (hNF : matrixFrobNorm (sdoCentralityMatrix X S μ) ≤ γ * μ)
    (hω : 0 < ω)
    (hω_max : max hX.isHermitian.isSymm.maxEigenvalue hS.isHermitian.isSymm.maxEigenvalue ≤ ω)
    (z : m ⊕ k → ℝ) :
    (((1 - 2 * γ) * μ) ^ 2 / (2 * ω ^ 2)) *
        ((ossBlockT A Q₂ *ᵥ z) ⬝ᵥ (ossBlockT A Q₂ *ᵥ z)) ≤
      (ossMatrixM A Q₂ 1 X S *ᵥ z) ⬝ᵥ (ossMatrixM A Q₂ 1 X S *ᵥ z) ∧
      (ossMatrixM A Q₂ 1 X S *ᵥ z) ⬝ᵥ (ossMatrixM A Q₂ 1 X S *ᵥ z) ≤
        (2 * ω ^ 2) * ((ossBlockT A Q₂ *ᵥ z) ⬝ᵥ (ossBlockT A Q₂ *ᵥ z)) := by
  let Δy : m → ℝ := z ∘ Sum.inl
  let lam : k → ℝ := z ∘ Sum.inr
  let ΔX : Matrix (Fin n) (Fin n) ℝ := svecInv (Q₂ *ᵥ lam)
  let ΔS : Matrix (Fin n) (Fin n) ℝ := -∑ i : m, Δy i • A i
  let R : Matrix (Fin n) (Fin n) ℝ := zhangTransform 1 (X * ΔS + ΔX * S)
  have hX_symm : X.IsSymm := isHermitian_iff_isSymm.mp hX.isHermitian
  have hS_symm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  have hΔX_symm : ΔX.IsSymm := isSymm_svecInv _
  have hΔS_symm : ΔS.IsSymm := (isSymm_sum_smul hA Δy).neg
  have hR_symm : R.IsSymm := isSymm_zhangTransform 1 _
  have hMz : ossMatrixM A Q₂ 1 X S *ᵥ z = R.svec := by
    have hz_col : ossMatrixM A Q₂ 1 X S *ᵥ z =
        ossMatrixE 1 S *ᵥ ΔX.svec + ossMatrixF 1 X *ᵥ ΔS.svec := by
      rw [ossMatrixM_def, fromCols_mulVec]
      change -(ossMatrixF 1 X * (sdoConstraintMatrix A)ᵀ) *ᵥ Δy +
        (ossMatrixE 1 S * Q₂) *ᵥ lam = _
      rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, transpose_sdoConstraintMatrix_mulVec,
        show (∑ i : m, Δy i • A i) = -ΔS from by simp [ΔS], svec_neg, mulVec_neg, neg_neg,
        svec_svecInv, add_comm]
    rw [hz_col, ossMatrixE_mulVec_add_ossMatrixF_mulVec 1 hX_symm hS_symm hΔX_symm hΔS_symm]
  have hTz : (ossBlockT A Q₂ *ᵥ z) ⬝ᵥ (ossBlockT A Q₂ *ᵥ z) =
      matrixFrobNorm ΔX ^ 2 + matrixFrobNorm ΔS ^ 2 := by
    have hsplit : ossBlockT A Q₂ *ᵥ z = Sum.elim (-ΔS.svec) ΔX.svec := by
      ext (u | u)
      · simp only [mulVec, dotProduct, Fintype.sum_sum_type, ossBlockT_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, Sum.elim_inl]
        rw [show (∑ x : m, (sdoConstraintMatrix A)ᵀ u x * z (Sum.inl x)) =
            ((sdoConstraintMatrix A)ᵀ *ᵥ Δy) u from rfl,
          transpose_sdoConstraintMatrix_mulVec,
          show (∑ i : m, Δy i • A i) = -ΔS from by simp [ΔS], svec_neg, Pi.neg_apply]
      · simp only [mulVec, dotProduct, Fintype.sum_sum_type, ossBlockT_apply,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, zero_add, Sum.elim_inr, lam, ΔX, svec_svecInv]
        rfl
    rw [hsplit]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    have hneg_sq : ∑ a : UpperTriIdx n, (-ΔS.svec) a * (-ΔS.svec) a = ΔS.svec ⬝ᵥ ΔS.svec :=
      Finset.sum_congr rfl fun a _ ↦ neg_mul_neg _ _
    rw [hneg_sq]
    change ΔS.svec ⬝ᵥ ΔS.svec + ΔX.svec ⬝ᵥ ΔX.svec = _
    rw [matrixFrobNorm_svec_sq hΔS_symm, matrixFrobNorm_svec_sq hΔX_symm, add_comm]
  have hMz_norm : (ossMatrixM A Q₂ 1 X S *ᵥ z) ⬝ᵥ (ossMatrixM A Q₂ 1 X S *ᵥ z) =
      matrixFrobNorm R ^ 2 := by
    rw [hMz, matrixFrobNorm_svec_sq hR_symm]
  rw [hTz, hMz_norm]
  have horth : (ΔX * ΔS).trace = 0 := trace_mul_eq_zero_of_isOssStep hQ₂_null hA lam Δy
  exact ⟨aho_frob_lower hX hS hΔX_symm hΔS_symm horth hμ hγ hNF hω hω_max,
    aho_frob_upper hX hS hΔX_symm hΔS_symm hω_max⟩

/-- Positive definiteness of `(ossMatrixM A Q₂ 1 X S)ᵀ * ossMatrixM A Q₂ 1 X S` for AHO (`P = 1`)
inside `IsInFrobeniusNeighborhood A b C γ` with `γ < 1 / 2`. -/
theorem posDef_transpose_ossMatrixM_mul_ossMatrixM_aho {n : ℕ} {m k : Type*} [NeZero n]
    [Fintype m] [Fintype k] {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C X S : Matrix (Fin n) (Fin n) ℝ} {y : m → ℝ} {γ : ℝ}
    {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A) (hQ₂ : IsSdoNullspaceBasis A Q₂)
    (hNF : IsInFrobeniusNeighborhood A b C γ X y S) (hγ : γ < 1 / 2) :
    ((ossMatrixM A Q₂ 1 X S)ᵀ * ossMatrixM A Q₂ 1 X S).PosDef := by
  rcases isInFrobeniusNeighborhood_iff.mp hNF with ⟨hp, hd, μ, hμ_pos, -, hnorm⟩
  have hX : X.PosDef := (isSdoPrimalInterior_iff.mp hp).1
  have hS : S.PosDef := (isSdoDualInterior_iff.mp hd).2
  let ω := max 1 (max hX.isHermitian.isSymm.maxEigenvalue hS.isHermitian.isSymm.maxEigenvalue)
  have hω : 0 < ω := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hω_max : max hX.isHermitian.isSymm.maxEigenvalue hS.isHermitian.isSymm.maxEigenvalue ≤ ω :=
    le_max_right _ _
  have hsym : ((ossMatrixM A Q₂ 1 X S)ᵀ * ossMatrixM A Q₂ 1 X S).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_transpose]
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym) fun z hz ↦ ?_
  have hT_pd := posDef_transpose_ossBlockT_mul_ossBlockT hA hAli hQ₂
  have hT_pos : 0 < (ossBlockT A Q₂ *ᵥ z) ⬝ᵥ (ossBlockT A Q₂ *ᵥ z) := by
    have h1 := hT_pd.dotProduct_mulVec_pos hz
    rwa [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at h1
  obtain ⟨hlo, -⟩ := aho_rayleigh_sandwich hA (isSdoNullspaceBasis_iff.mp hQ₂).1
    hX hS hμ_pos hγ hnorm hω hω_max z
  have hG_eq : star z ⬝ᵥ (((ossMatrixM A Q₂ 1 X S)ᵀ * ossMatrixM A Q₂ 1 X S) *ᵥ z) =
      (ossMatrixM A Q₂ 1 X S *ᵥ z) ⬝ᵥ (ossMatrixM A Q₂ 1 X S *ᵥ z) := by
    rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rw [hG_eq]
  have hc_pos : 0 < ((1 - 2 * γ) * μ) ^ 2 / (2 * ω ^ 2) := by
    have h12 : 0 < 1 - 2 * γ := by linarith
    positivity
  exact lt_of_lt_of_le (mul_pos hc_pos hT_pos) hlo

/-- **Repaired Theorem 5 (sharp constant, `sn-article.tex` lines 946–956)**: for AHO (`P = 1`)
inside `IsInFrobeniusNeighborhood A b C γ` with `γ < 1 / 2`, `μ = (X * S).trace / n`, and
`max e_max(X) e_max(S) ≤ ω` (`0 < ω`),
`κ₂(M) = √(κ₂(Mᵀ M)) ≤ (2 / (1 - 2 * γ)) * (ω ^ 2 / μ) * √(κ₂(Tᵀ T))`,
proved directly from `aho_newton_whitened_bounds` without `D^{(k)}`. -/
theorem spectralCond_ossMatrixM_aho_le_sharp {n : ℕ} {m k : Type*} [NeZero n] [Fintype m]
    [Fintype k] {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ}
    {C X S : Matrix (Fin n) (Fin n) ℝ} {y : m → ℝ} {γ μ ω : ℝ}
    {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A) (hQ₂ : IsSdoNullspaceBasis A Q₂)
    (hX : X.PosDef) (hS : S.PosDef)
    (hNF : IsInFrobeniusNeighborhood A b C γ X y S)
    (hγ : γ < 1 / 2) (hμ : μ = (X * S).trace / (n : ℝ)) (hω : 0 < ω)
    (hω_max : max hX.isHermitian.isSymm.maxEigenvalue hS.isHermitian.isSymm.maxEigenvalue ≤ ω) :
    let hT := posDef_transpose_ossBlockT_mul_ossBlockT hA hAli hQ₂
    let hG := posDef_transpose_ossMatrixM_mul_ossMatrixM_aho hA hAli hQ₂ hNF hγ
    Real.sqrt hG.spectralCond ≤
      (2 / (1 - 2 * γ)) * (ω ^ 2 / μ) * Real.sqrt hT.spectralCond := by
  intro hT hG
  rcases isInFrobeniusNeighborhood_iff.mp hNF with ⟨-, -, μ', hμ'_pos, htr, hnorm⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hμ_eq : μ = μ' := by
    rw [hμ, htr, Fintype.card_fin, mul_div_cancel_left₀ _ hn_pos.ne']
  subst hμ_eq
  have hcard : Fintype.card (m ⊕ k) = Fintype.card (UpperTriIdx n) := by
    rw [Fintype.card_sum]
    exact card_add_eq_card_upperTriIdx_of_isSdoNullspaceBasis hA hAli hQ₂
  have _ : Nonempty (m ⊕ k) := Fintype.card_pos_iff.mp <| by
    rw [hcard, card_upperTriIdx]
    have hn : 0 < n := NeZero.pos n
    exact Nat.div_pos (by nlinarith) zero_lt_two
  have hT_min_pos : 0 < hT.isHermitian.isSymm.minEigenvalue := hT.isSymm_minEigenvalue_pos
  have h12 : 0 < 1 - 2 * γ := by linarith
  let c_lo : ℝ := (((1 - 2 * γ) * μ) ^ 2 / (2 * ω ^ 2)) * hT.isHermitian.isSymm.minEigenvalue
  let c_hi : ℝ := (2 * ω ^ 2) * hT.isHermitian.isSymm.maxEigenvalue
  have hc_lo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  have hlo : ∀ z : m ⊕ k → ℝ,
      c_lo * (z ⬝ᵥ z) ≤ z ⬝ᵥ (((ossMatrixM A Q₂ 1 X S)ᵀ * ossMatrixM A Q₂ 1 X S) *ᵥ z) := by
    intro z
    have hG_z : z ⬝ᵥ (((ossMatrixM A Q₂ 1 X S)ᵀ * ossMatrixM A Q₂ 1 X S) *ᵥ z) =
        (ossMatrixM A Q₂ 1 X S *ᵥ z) ⬝ᵥ (ossMatrixM A Q₂ 1 X S *ᵥ z) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hT_z : (ossBlockT A Q₂ *ᵥ z) ⬝ᵥ (ossBlockT A Q₂ *ᵥ z) =
        z ⬝ᵥ (((ossBlockT A Q₂)ᵀ * ossBlockT A Q₂) *ᵥ z) := by
      symm; rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    obtain ⟨h1, -⟩ := aho_rayleigh_sandwich hA (isSdoNullspaceBasis_iff.mp hQ₂).1
      hX hS hμ'_pos hγ hnorm hω hω_max z
    rw [hG_z]
    refine le_trans ?_ h1
    dsimp [c_lo]; rw [mul_assoc, hT_z]
    exact mul_le_mul_of_nonneg_left (hT.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le z)
      (by positivity)
  have hhi : ∀ z : m ⊕ k → ℝ,
      z ⬝ᵥ (((ossMatrixM A Q₂ 1 X S)ᵀ * ossMatrixM A Q₂ 1 X S) *ᵥ z) ≤ c_hi * (z ⬝ᵥ z) := by
    intro z
    have hG_z : z ⬝ᵥ (((ossMatrixM A Q₂ 1 X S)ᵀ * ossMatrixM A Q₂ 1 X S) *ᵥ z) =
        (ossMatrixM A Q₂ 1 X S *ᵥ z) ⬝ᵥ (ossMatrixM A Q₂ 1 X S *ᵥ z) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hT_z : (ossBlockT A Q₂ *ᵥ z) ⬝ᵥ (ossBlockT A Q₂ *ᵥ z) =
        z ⬝ᵥ (((ossBlockT A Q₂)ᵀ * ossBlockT A Q₂) *ᵥ z) := by
      symm; rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    obtain ⟨-, h2⟩ := aho_rayleigh_sandwich hA (isSdoNullspaceBasis_iff.mp hQ₂).1
      hX hS hμ'_pos hγ hnorm hω hω_max z
    rw [hG_z]
    refine h2.trans ?_
    rw [hT_z, show c_hi * (z ⬝ᵥ z) =
        (2 * ω ^ 2) * (hT.isHermitian.isSymm.maxEigenvalue * (z ⬝ᵥ z)) from mul_assoc _ _ _]
    exact mul_le_mul_of_nonneg_left
      (hT.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul z) (by positivity)
  have hG_cond : hG.spectralCond ≤
      ((2 / (1 - 2 * γ)) * (ω ^ 2 / μ)) ^ 2 * hT.spectralCond := by
    have h1 := hG.spectralCond_le_of_rayleigh_bounds hc_lo_pos hlo hhi
    have hid : c_hi / c_lo = ((2 / (1 - 2 * γ)) * (ω ^ 2 / μ)) ^ 2 * hT.spectralCond := by
      dsimp [c_hi, c_lo]
      rw [PosDef.spectralCond_def]
      field_simp [h12.ne', hμ'_pos.ne', hω.ne', hT_min_pos.ne']
    exact h1.trans_eq hid
  have hT_nn : 0 ≤ hT.spectralCond := by
    rw [PosDef.spectralCond_def]; exact div_nonneg hT.maxEigenvalue_pos.le hT_min_pos.le
  have hrhs : ((2 / (1 - 2 * γ)) * (ω ^ 2 / μ)) ^ 2 * hT.spectralCond =
      ((2 / (1 - 2 * γ)) * (ω ^ 2 / μ) * Real.sqrt hT.spectralCond) ^ 2 := by
    rw [← Real.sq_sqrt hT_nn, ← mul_pow, Real.sq_sqrt hT_nn]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  exact hG_cond.trans_eq hrhs

/-- **Repaired Theorem 5 (`sn-article.tex`, lines 946–956)**: weakened constant form
`κ₂(M) ≤ (√2 * (3 - 2 * γ) / ((1 - γ) * (1 - 2 * γ))) * (ω ^ 2 / μ) * √(κ₂(Tᵀ T))`
deduced directly from `spectralCond_ossMatrixM_aho_le_sharp`. -/
theorem spectralCond_ossMatrixM_aho_le {n : ℕ} {m k : Type*} [NeZero n] [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C X S : Matrix (Fin n) (Fin n) ℝ}
    {y : m → ℝ} {γ μ ω : ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
    (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A) (hQ₂ : IsSdoNullspaceBasis A Q₂)
    (hX : X.PosDef) (hS : S.PosDef)
    (hNF : IsInFrobeniusNeighborhood A b C γ X y S)
    (hγ : γ < 1 / 2) (hμ : μ = (X * S).trace / (n : ℝ)) (hω : 0 < ω)
    (hω_max : max hX.isHermitian.isSymm.maxEigenvalue hS.isHermitian.isSymm.maxEigenvalue ≤ ω) :
    let hT := posDef_transpose_ossBlockT_mul_ossBlockT hA hAli hQ₂
    let hG := posDef_transpose_ossMatrixM_mul_ossMatrixM_aho hA hAli hQ₂ hNF hγ
    Real.sqrt hG.spectralCond ≤
      (Real.sqrt 2 * (3 - 2 * γ) / ((1 - γ) * (1 - 2 * γ))) * (ω ^ 2 / μ) *
        Real.sqrt hT.spectralCond := by
  intro hT hG
  have hsharp := spectralCond_ossMatrixM_aho_le_sharp hA hAli hQ₂ hX hS hNF hγ hμ hω hω_max
  rcases isInFrobeniusNeighborhood_iff.mp hNF with ⟨-, -, μ', hμ'_pos, htr, -⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hμ_pos : 0 < μ := by
    rw [hμ, htr, Fintype.card_fin, mul_div_cancel_left₀ _ hn_pos.ne']; exact hμ'_pos
  have h1γ : 0 < 1 - γ := by linarith
  have h12 : 0 < 1 - 2 * γ := by linarith
  have hsqrt2 : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hcoeff : 2 / (1 - 2 * γ) ≤ Real.sqrt 2 * (3 - 2 * γ) / ((1 - γ) * (1 - 2 * γ)) := by
    rw [div_le_div_iff₀ h12 (mul_pos h1γ h12)]
    have hnum : 2 * (1 - γ) ≤ Real.sqrt 2 * (3 - 2 * γ) := by
      have hle : 2 * (1 - γ) ≤ 3 - 2 * γ := by linarith
      have h3 : 0 ≤ 3 - 2 * γ := by linarith
      nlinarith
    nlinarith
  have hfac_nn : 0 ≤ (ω ^ 2 / μ) * Real.sqrt hT.spectralCond := by positivity
  calc Real.sqrt hG.spectralCond
    _ ≤ (2 / (1 - 2 * γ)) * (ω ^ 2 / μ) * Real.sqrt hT.spectralCond := hsharp
    _ = (2 / (1 - 2 * γ)) * ((ω ^ 2 / μ) * Real.sqrt hT.spectralCond) := by ring
    _ ≤ (Real.sqrt 2 * (3 - 2 * γ) / ((1 - γ) * (1 - 2 * γ))) *
          ((ω ^ 2 / μ) * Real.sqrt hT.spectralCond) :=
        mul_le_mul_of_nonneg_right hcoeff hfac_nn
    _ = (Real.sqrt 2 * (3 - 2 * γ) / ((1 - γ) * (1 - 2 * γ))) * (ω ^ 2 / μ) *
          Real.sqrt hT.spectralCond := by ring

/-- **Claim 1 (`\label{claim:con}`, `sn-article.tex` line 936) for AHO with `γ < 1 / 2`**:
on the domain of all `(X, y, S, ω)` in `IsInFrobeniusNeighborhood A b C γ` with `0 < ω` and
`max e_max(X) e_max(S) ≤ ω`, `√(κ₂(Mᵀ M)) = O((ω ^ 2 / μ) * √(κ₂(Tᵀ T)))`. -/
theorem isBigOCost_condAHO {n : ℕ} {m k : Type*} [NeZero n] [Fintype m] [Fintype k]
    {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {Q₂ : Matrix (UpperTriIdx n) k ℝ} {γ : ℝ}
    (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A) (hQ₂ : IsSdoNullspaceBasis A Q₂)
    (hγ : γ < 1 / 2) :
    let hT := posDef_transpose_ossBlockT_mul_ossBlockT hA hAli hQ₂
    let D : Set (Matrix (Fin n) (Fin n) ℝ × (m → ℝ) × Matrix (Fin n) (Fin n) ℝ × ℝ) :=
      { x | ∃ hNF : IsInFrobeniusNeighborhood A b C γ x.1 x.2.1 x.2.2.1,
        0 < x.2.2.2 ∧
        max
          ((isSdoPrimalInterior_iff.mp
            (isInFrobeniusNeighborhood_iff.mp hNF).1).1).isHermitian.isSymm.maxEigenvalue
          ((isSdoDualInterior_iff.mp
            (isInFrobeniusNeighborhood_iff.mp hNF).2.1).2).isHermitian.isSymm.maxEigenvalue ≤
            x.2.2.2 }
    IsBigOCost D
      (fun x ↦ by
        classical
        exact if hNF : IsInFrobeniusNeighborhood A b C γ x.1 x.2.1 x.2.2.1 then
          Real.sqrt
            (posDef_transpose_ossMatrixM_mul_ossMatrixM_aho hA hAli hQ₂ hNF hγ).spectralCond
        else 0)
      (fun x ↦
        (x.2.2.2 ^ 2 / ((x.1 * x.2.2.1).trace / (n : ℝ))) * Real.sqrt hT.spectralCond) := by
  intro hT D
  have h12 : 0 < 1 - 2 * γ := by linarith
  refine isBigOCost_iff.mpr ⟨2 / (1 - 2 * γ), div_pos zero_lt_two h12, fun x hx ↦ ?_⟩
  rcases hx with ⟨hNF, hω, hω_max⟩
  split_ifs
  have hX := (isSdoPrimalInterior_iff.mp (isInFrobeniusNeighborhood_iff.mp hNF).1).1
  have hS := (isSdoDualInterior_iff.mp (isInFrobeniusNeighborhood_iff.mp hNF).2.1).2
  have hbnd := spectralCond_ossMatrixM_aho_le_sharp hA hAli hQ₂ hX hS hNF hγ rfl hω hω_max
  rcases isInFrobeniusNeighborhood_iff.mp hNF with ⟨-, -, μ', hμ'_pos, htr, -⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hμ_pos : 0 < (x.1 * x.2.2.1).trace / (n : ℝ) := by
    rw [htr, Fintype.card_fin, mul_div_cancel_left₀ _ hn_pos.ne']; exact hμ'_pos
  have hrhs_nn :
      0 ≤ (x.2.2.2 ^ 2 / ((x.1 * x.2.2.1).trace / (n : ℝ))) * Real.sqrt hT.spectralCond := by
    positivity
  rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hrhs_nn]
  exact hbnd.trans_eq (mul_assoc _ _ _)

/-- Existential exponent formulation of Claim 1: for AHO (`P = 1`) with
`γ < 1 / 2`, there exist positive integers `p > 0` and `q > 0` (`p = 2, q = 1`) such that
`√(κ₂(Mᵀ M)) = O((ω ^ p / μ ^ q) * √(κ₂(Tᵀ T)))` uniformly over all SDO instances. -/
theorem exists_exponents_isBigOCost_condAHO {γ : ℝ} (hγ : γ < 1 / 2) :
    ∃ (p q : ℕ), 0 < p ∧ 0 < q ∧ ∃ c > 0,
      ∀ {n : ℕ} {m k : Type*} [NeZero n] [Fintype m] [Fintype k]
        {A : m → Matrix (Fin n) (Fin n) ℝ} {b : m → ℝ} {C X S : Matrix (Fin n) (Fin n) ℝ}
        {y : m → ℝ} {μ ω : ℝ} {Q₂ : Matrix (UpperTriIdx n) k ℝ}
        (hA : ∀ i, (A i).IsSymm) (hAli : LinearIndependent ℝ A)
        (hQ₂ : IsSdoNullspaceBasis A Q₂) (hX : X.PosDef) (hS : S.PosDef)
        (hNF : IsInFrobeniusNeighborhood A b C γ X y S),
        μ = (X * S).trace / (n : ℝ) → 0 < ω →
        max hX.isHermitian.isSymm.maxEigenvalue hS.isHermitian.isSymm.maxEigenvalue ≤ ω →
        Real.sqrt
            (posDef_transpose_ossMatrixM_mul_ossMatrixM_aho hA hAli hQ₂ hNF hγ).spectralCond ≤
          c * (ω ^ p / μ ^ q) *
            Real.sqrt (posDef_transpose_ossBlockT_mul_ossBlockT hA hAli hQ₂).spectralCond := by
  have h12 : 0 < 1 - 2 * γ := by linarith
  refine ⟨2, 1, by norm_num, by norm_num, 2 / (1 - 2 * γ), div_pos zero_lt_two h12, ?_⟩
  intro n m k _ _ _ A b C X S y μ ω Q₂ hA hAli hQ₂ hX hS hNF hμ hω hω_max
  simpa only [pow_one] using
    spectralCond_ossMatrixM_aho_le_sharp hA hAli hQ₂ hX hS hNF hγ hμ hω hω_max

end RepairedTheoremFive

end Papers.arxiv_2312_11253
