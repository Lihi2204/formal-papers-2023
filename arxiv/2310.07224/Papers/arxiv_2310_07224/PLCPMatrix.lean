module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Roth, Ying Cui, "On $O(n)$ Algorithms
   for Projection onto the Top-$k$-sum Sublevel Set", arXiv:2310.07224 (v2),
   https://arxiv.org/abs/2310.07224, DOI: https://doi.org/10.1007/s12532-024-00273-9. Original
   paper Copyright (c) 2024 Jake Roth, Ying Cui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07224.Formulations

import TauCeti.LinearAlgebra.Matrix.ZMatrix

/-!
# Tridiagonal Stieltjes Matrix, Parametric Monotonicity, and Contiguous-Basis Inverses for PLCP

Penalized isotonic subproblem, Cottle's parametric linear complementarity monotonicity and
convexity theory on Stieltjes matrices, closed-form tridiagonal inverses, and contiguous-basis
affine dual and slack formulas from Section 3.1, Appendix B.1, and Appendix C.1 of Jake Roth and
Ying Cui, *On $O(n)$ Algorithms for Projection onto the Top-$k$-sum Constraint*
(`arXiv:2310.07224v2`):

1. **Penalized isotonic subproblem and PLCP formulation**: tridiagonal Gram matrix `plcpMatrix`
   (`D Dᵀ`), Stieltjes property `isStieltjes_plcpMatrix`, unit-vector identity `-D 1_k = -e_k`,
   equivalence between the penalized isotonic quadratic subproblem and `LCP(D Dᵀ, D x₀ - λ e_k)`,
   and outer projection optimality when the top-$k$-sum budget equals `r`.
2. **Parametric LCP monotonicity and convexity on Stieltjes matrices**: Cottle–Veinott least-element
   dominance `stieltjes_le_of_isLCPSolution`, unique solvability and solution map
   `stieltjesPLCPSol`, coordinatewise monotonicity in `λ` along nonpositive directions,
   coordinatewise convexity in `λ`, and monotone persistence of the positive basic set.
3. **Closed-form tridiagonal inverse and contiguous-basis dual representation**: explicit inverse
   `tridiagInv` of `plcpMatrix n` and of any contiguous principal submatrix, explicit block entries
   of `Dᵀ (D Dᵀ)⁻¹`, and the contiguous-basis affine dual map `plcpBasisDual` with basic and
   non-basic slack formulas.

## Main declarations

- `plcpMatrix`, `plcpMatrix_apply`, `isStieltjes_plcpMatrix`, `neg_diffMatrix_mulVec_topOnesVec`,
  `isLCPSolution_plcpMatrix_iff_isMinOn`, `isLCPSolution_plcpMatrix_iff_unique_minimizer`,
  `plcpPrimal_eq_projTopKSumBall_sortedVec`, `plcpPrimal_eq_projTopKSumBall_of_antitone`.
- `stieltjes_le_of_isLCPSolution`, `existsUnique_isLCPSolution_of_isStieltjes`, `stieltjesPLCPSol`,
  `stieltjesPLCPSol_mono`, `convexOn_stieltjesPLCPSol`, `support_stieltjesPLCPSol_subset`.
- `tridiagInv`, `plcpMatrix_mul_tridiagInv`, `tridiagInv_mul_plcpMatrix`, `plcpContigEmb`,
  `submatrix_plcpMatrix_mul_tridiagInv`, `transpose_diffMatrix_mul_tridiagInv_apply`,
  `plcpZeroDualSub`, `plcpBasisDualSub`, `plcpBasisDualSub_eq_zero_add`, `plcpBasisDual`,
  `plcpSlack_plcpBasisDual_of_mem`, `plcpSlack_plcpBasisDual_of_notMem`.

## Source correspondence

Read against `topksum.tex` (`arXiv:2310.07224v2`):

- Section 3.1: `plcpMatrix`, `plcpMatrix_apply`, `isStieltjes_plcpMatrix`,
  `neg_diffMatrix_mulVec_topOnesVec`, `isLCPSolution_plcpMatrix_iff_isMinOn`,
  `isLCPSolution_plcpMatrix_iff_unique_minimizer`, `plcpPrimal_eq_projTopKSumBall_sortedVec`,
  `plcpPrimal_eq_projTopKSumBall_of_antitone`, `stieltjesPLCPSol`, `stieltjesPLCPSol_mono`,
  `convexOn_stieltjesPLCPSol`, `support_stieltjesPLCPSol_subset`.
- Appendix B.1 and Appendix C.1: `tridiagInv`, `plcpMatrix_mul_tridiagInv`,
  `submatrix_plcpMatrix_mul_tridiagInv`, `transpose_diffMatrix_mul_tridiagInv_apply`,
  `plcpZeroDualSub`, `plcpBasisDualSub_eq_zero_add`, `plcpSlack_plcpBasisDual_of_mem`,
  `plcpSlack_plcpBasisDual_of_notMem`.

## Formalization Notes

See `Papers.arxiv_2310_07224.PLCP` for statement discrepancies and counterexamples in
`\label{alg:Btz}` and `\label{apx:detail:plcp}`.
-/

@[expose] public section

namespace Papers.arxiv_2310_07224

open Finset Matrix
open scoped NNReal

/-! ### 1. Penalized isotonic subproblem and PLCP formulation -/

section PenalizedSubproblem

/-- The `(n - 1) × (n - 1)` tridiagonal PLCP matrix `M = D Dᵀ` associated with `diffMatrix n`. -/
def plcpMatrix (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  diffMatrix n * (diffMatrix n)ᵀ

theorem plcpMatrix_def (n : ℕ) : plcpMatrix n = diffMatrix n * (diffMatrix n)ᵀ := rfl

/-- Coordinatewise action of `(diffMatrix n)ᵀ` on a dual vector `z : Fin (n - 1) → ℝ`. -/
@[simp]
theorem transpose_diffMatrix_mulVec_apply {n : ℕ} (z : Fin (n - 1) → ℝ) (j : Fin n) :
    ((diffMatrix n)ᵀ *ᵥ z) j =
      (if hj1 : j.1 < n - 1 then z ⟨j.1, hj1⟩ else 0) -
        if _hj0 : 0 < j.1 then z ⟨j.1 - 1, by omega⟩ else 0 := by
  have hrew : ∀ i : Fin (n - 1),
      (diffMatrix n)ᵀ j i * z i =
        (if hj1 : j.1 < n - 1 then if i = ⟨j.1, hj1⟩ then z i else 0 else 0) -
          if hj0 : 0 < j.1 then if i = ⟨j.1 - 1, by omega⟩ then z i else 0 else 0 := fun i ↦ by
    rw [Matrix.transpose_apply, diffMatrix_apply]
    by_cases h1 : j.1 = i.1
    · have hj1 : j.1 < n - 1 := h1 ▸ i.isLt
      rw [ite_eq_left h1, dite_eq_left hj1, ite_eq_left (Fin.ext h1.symm)]
      by_cases hj0 : 0 < j.1
      · have hne : i ≠ ⟨j.1 - 1, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega
        rw [dite_eq_left hj0, ite_eq_right hne]; ring
      · rw [dite_eq_right hj0]; ring
    · by_cases h2 : j.1 = i.1 + 1
      · have hj0 : 0 < j.1 := by omega
        rw [ite_eq_right h1, ite_eq_left h2, dite_eq_left hj0,
          ite_eq_left (by ext; dsimp; omega : i = ⟨j.1 - 1, by omega⟩)]
        by_cases hj1 : j.1 < n - 1
        · rw [dite_eq_left hj1, ite_eq_right fun h ↦ h1 (congrArg Fin.val h).symm]; ring
        · rw [dite_eq_right hj1]; ring
      · rw [ite_eq_right h1, ite_eq_right h2, zero_mul]
        by_cases hj1 : j.1 < n - 1 <;> by_cases hj0 : 0 < j.1
        · rw [dite_eq_left hj1, ite_eq_right fun h ↦ h1 (congrArg Fin.val h).symm,
            dite_eq_left hj0, ite_eq_right fun h ↦ by
              have hv := congrArg Fin.val h; dsimp at hv; omega, sub_zero]
        · rw [dite_eq_left hj1, ite_eq_right fun h ↦ h1 (congrArg Fin.val h).symm,
            dite_eq_right hj0, sub_zero]
        · rw [dite_eq_right hj1, dite_eq_left hj0, ite_eq_right fun h ↦ by
            have hv := congrArg Fin.val h; dsimp at hv; omega, sub_zero]
        · rw [dite_eq_right hj1, dite_eq_right hj0, sub_zero]
  simp only [mulVec, dotProduct, hrew, sum_sub_distrib]
  congr 1 <;> split_ifs <;> simp

/-- Coordinatewise action of `plcpMatrix n` on `z : Fin (n - 1) → ℝ`. -/
theorem plcpMatrix_mulVec_apply {n : ℕ} (z : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    (plcpMatrix n *ᵥ z) i =
      2 * z i - (if _hi0 : 0 < i.1 then z ⟨i.1 - 1, by omega⟩ else 0) -
        if hi1 : i.1 + 1 < n - 1 then z ⟨i.1 + 1, hi1⟩ else 0 := by
  rw [plcpMatrix_def, ← mulVec_mulVec, diffMatrix_mulVec_apply,
    transpose_diffMatrix_mulVec_apply, transpose_diffMatrix_mulVec_apply]
  have hi_lt : i.1 < n - 1 := i.isLt
  have hi_pos : 0 < i.1 + 1 := Nat.succ_pos i.1
  have h1 : (⟨i.1, hi_lt⟩ : Fin (n - 1)) = i := Fin.ext rfl
  have h2 : (⟨i.1 + 1 - 1, by omega⟩ : Fin (n - 1)) = i := Fin.ext rfl
  simp only [hi_lt, ↓reduceDIte, h1, hi_pos, h2]
  ring

/-- Explicit tridiagonal entry formula for `plcpMatrix n`: `2` on the main diagonal, `-1` on the
first super- and sub-diagonals, and `0` elsewhere. -/
@[simp, grind =]
theorem plcpMatrix_apply (n : ℕ) (i j : Fin (n - 1)) :
    plcpMatrix n i j =
      if i = j then 2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -1 else 0 := by
  have heq : plcpMatrix n i j = (plcpMatrix n *ᵥ Pi.single j 1) i := by simp [mulVec_single]
  rw [heq, plcpMatrix_mulVec_apply]
  have hleft : (if _hi0 : 0 < i.1 then (Pi.single j (1 : ℝ) : Fin (n - 1) → ℝ) ⟨i.1 - 1, by omega⟩
        else 0) = if j.1 + 1 = i.1 then 1 else 0 := by
    by_cases hi0 : 0 < i.1
    · rw [dite_eq_left hi0]
      by_cases hji : j.1 + 1 = i.1
      · rw [show (⟨i.1 - 1, by omega⟩ : Fin (n - 1)) = j by ext; dsimp; omega,
          Pi.single_eq_same, ite_eq_left hji]
      · rw [Pi.single_eq_of_ne fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega,
          ite_eq_right hji]
    · rw [dite_eq_right hi0, ite_eq_right (by omega : ¬ j.1 + 1 = i.1)]
  have hright : (if hi1 : i.1 + 1 < n - 1 then
        (Pi.single j (1 : ℝ) : Fin (n - 1) → ℝ) ⟨i.1 + 1, hi1⟩ else 0) =
      if i.1 + 1 = j.1 then 1 else 0 := by
    by_cases hi1 : i.1 + 1 < n - 1
    · rw [dite_eq_left hi1]
      by_cases hij : i.1 + 1 = j.1
      · rw [show (⟨i.1 + 1, hi1⟩ : Fin (n - 1)) = j from Fin.ext hij,
          Pi.single_eq_same, ite_eq_left hij]
      · rw [Pi.single_eq_of_ne fun h ↦ hij (congrArg Fin.val h), ite_eq_right hij]
    · rw [dite_eq_right hi1, ite_eq_right (by omega : ¬ i.1 + 1 = j.1)]
  rw [hleft, hright]
  rcases eq_or_ne i j with rfl | hne
  · simp only [↓reduceIte, Pi.single_eq_same]
    rw [ite_eq_right (by omega : ¬ i.1 + 1 = i.1)]; ring
  · rw [ite_eq_right hne, Pi.single_eq_of_ne hne]
    by_cases h1 : i.1 + 1 = j.1
    · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, ite_eq_right (by omega : ¬ j.1 + 1 = i.1)]; ring
    · by_cases h2 : j.1 + 1 = i.1
      · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2]; ring
      · rw [ite_eq_right (by omega : ¬ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)), ite_eq_right h1,
          ite_eq_right h2]; ring

/-- `plcpMatrix n` is symmetric for every `n : ℕ`. -/
theorem isSymm_plcpMatrix (n : ℕ) : (plcpMatrix n).IsSymm := by
  rw [plcpMatrix_def, Matrix.IsSymm, transpose_mul, transpose_transpose]

/-- `plcpMatrix n` is a $Z$-matrix for every `n : ℕ`. -/
theorem isZMatrix_plcpMatrix (n : ℕ) : (plcpMatrix n).IsZMatrix := by
  rw [Matrix.isZMatrix_iff]; intro i j hij; rw [plcpMatrix_apply, ite_eq_right hij]
  split_ifs <;> norm_num

private lemma transpose_diffMatrix_mulVec_injective (n : ℕ) :
    Function.Injective (diffMatrix n)ᵀ.mulVec := by
  intro u v huv
  set w := u - v
  have hw0 : (diffMatrix n)ᵀ *ᵥ w = 0 := by rw [mulVec_sub, huv, sub_self]
  have hall : ∀ (m : ℕ) (hm : m < n - 1), w ⟨m, hm⟩ = 0 := by
    intro m; induction m with
    | zero =>
      intro hm; have h0 := congrFun hw0 ⟨0, by omega⟩
      rw [transpose_diffMatrix_mulVec_apply, Pi.zero_apply] at h0
      simp only [hm, ↓reduceDIte, lt_self_iff_false] at h0; linarith
    | succ m ih =>
      intro hm; have hm1 := congrFun hw0 ⟨m + 1, by omega⟩
      rw [transpose_diffMatrix_mulVec_apply, Pi.zero_apply] at hm1
      simp only [hm, ↓reduceDIte, Nat.succ_pos m] at hm1
      have hprev : w ⟨m, by omega⟩ = 0 := ih (by omega)
      rw [show (⟨m + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨m, by omega⟩ from Fin.ext rfl, hprev] at hm1
      linarith
  ext i; linarith [show u i - v i = 0 from hall i.1 i.isLt]

/-- `plcpMatrix n` is positive definite for every `n : ℕ`. -/
theorem posDef_plcpMatrix (n : ℕ) : (plcpMatrix n).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  refine ⟨isSymm_plcpMatrix n, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  rw [show x ⬝ᵥ plcpMatrix n *ᵥ x = ((diffMatrix n)ᵀ *ᵥ x) ⬝ᵥ ((diffMatrix n)ᵀ *ᵥ x) by
    rw [plcpMatrix_def, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]]
  have hv : (diffMatrix n)ᵀ *ᵥ x ≠ 0 := fun h0 ↦
    hx (transpose_diffMatrix_mulVec_injective n (h0.trans (mulVec_zero _).symm))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (mul_self_pos.mpr hj)
    (single_le_sum (fun ℓ _ ↦ mul_self_nonneg (((diffMatrix n)ᵀ *ᵥ x) ℓ)) (mem_univ j))

/-- `plcpMatrix n` is a Stieltjes matrix (symmetric positive definite $Z$-matrix) for all `n`. -/
theorem isStieltjes_plcpMatrix (n : ℕ) : (plcpMatrix n).IsStieltjes :=
  Matrix.isStieltjes_iff_posDef.mpr ⟨isZMatrix_plcpMatrix n, posDef_plcpMatrix n⟩

/-- For `1 ≤ k` and `k < n`, `diffMatrix n` maps `(topOnesVec n k).ofLp` to the `(k - 1)`-th
standard basis vector `Pi.single ⟨k - 1, _⟩ 1`. -/
theorem diffMatrix_mulVec_topOnesVec {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    diffMatrix n *ᵥ (topOnesVec n k).ofLp = Pi.single ⟨k - 1, by omega⟩ 1 := by
  ext i
  rw [diffMatrix_mulVec_apply, topOnesVec_ofLp_apply, topOnesVec_ofLp_apply]
  change (if i.1 < k then (1 : ℝ) else 0) - (if i.1 + 1 < k then 1 else 0) =
    (Pi.single ⟨k - 1, by omega⟩ (1 : ℝ) : Fin (n - 1) → ℝ) i
  rcases eq_or_ne i ⟨k - 1, by omega⟩ with rfl | hne
  · simp only [Pi.single_eq_same]
    rw [ite_eq_left (by omega : k - 1 < k), ite_eq_right (by omega : ¬ k - 1 + 1 < k), sub_zero]
  · rw [Pi.single_eq_of_ne hne]
    have hval : i.1 ≠ k - 1 := fun h ↦ hne (Fin.ext h)
    by_cases hlt : i.1 < k
    · rw [ite_eq_left hlt, ite_eq_left (by omega : i.1 + 1 < k), sub_self]
    · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ i.1 + 1 < k), sub_zero]

/-- Direction vector identity `-D 1_k = -e_k` for the top-$k$-sum PLCP when `1 ≤ k` and `k < n`. -/
theorem neg_diffMatrix_mulVec_topOnesVec {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    -diffMatrix n *ᵥ (topOnesVec n k).ofLp = -Pi.single ⟨k - 1, by omega⟩ 1 := by
  rw [neg_mulVec, diffMatrix_mulVec_topOnesVec hk hkn]

/-- Pairing `topOnesVec n k` (`1 ≤ k`, `k < n`) against `(diffMatrix n)ᵀ *ᵥ z` extracts the
`(k - 1)`-th dual coordinate `z ⟨k - 1, _⟩`. -/
theorem inner_topOnesVec_transpose_diffMatrix_mulVec {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (z : Fin (n - 1) → ℝ) :
    inner ℝ (topOnesVec n k) (WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z)) = z ⟨k - 1, by omega⟩ := by
  have hdot : inner ℝ (topOnesVec n k) (WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z)) =
      z ⬝ᵥ (diffMatrix n *ᵥ (topOnesVec n k).ofLp) := by
    calc inner ℝ (topOnesVec n k) (WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z))
        = ∑ j : Fin n, (∑ i : Fin (n - 1), diffMatrix n i j * z i) * (topOnesVec n k).ofLp j := by
          simp [PiLp.inner_apply, mulVec, dotProduct]
      _ = ∑ j : Fin n, ∑ i : Fin (n - 1), z i * (diffMatrix n i j * (topOnesVec n k).ofLp j) :=
          sum_congr rfl fun j _ ↦ by
            rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = z ⬝ᵥ (diffMatrix n *ᵥ (topOnesVec n k).ofLp) := by
          rw [sum_comm]; simp [dotProduct, mulVec, mul_sum]
  rw [hdot, diffMatrix_mulVec_topOnesVec hk hkn]; simp

/-- Squared norm / self-inner-product of `topOnesVec n k` when `k ≤ n`. -/
theorem inner_topOnesVec_self {n k : ℕ} (hkn : k ≤ n) :
    inner ℝ (topOnesVec n k) (topOnesVec n k) = (k : ℝ) := by
  rw [inner_topOnesVec_left]
  have hrew : (∑ i : Fin n, if i.1 < k then (topOnesVec n k).ofLp i else 0) =
      ∑ _i ∈ alphaIdx n k, (1 : ℝ) := by
    rw [alphaIdx_def, sum_filter]
    exact sum_congr rfl fun i _ ↦ by rw [topOnesVec_ofLp_apply]; split_ifs <;> rfl
  rw [hrew, sum_const, card_alphaIdx hkn, nsmul_eq_mul, mul_one]

private lemma plcp_primal_obj_sub {n k : ℕ} (lam r : ℝ) (x₀ u v : EuclideanSpace ℝ (Fin n)) :
    ((1 / 2 : ℝ) * ‖u - x₀‖ ^ 2 + lam * (inner ℝ (topOnesVec n k) u - r)) -
      ((1 / 2 : ℝ) * ‖v - x₀‖ ^ 2 + lam * (inner ℝ (topOnesVec n k) v - r)) =
      (1 / 2 : ℝ) * ‖u - v‖ ^ 2 - inner ℝ (x₀ - lam • topOnesVec n k - v) (u - v) := by
  have hnorm : ‖u - x₀‖ ^ 2 - ‖v - x₀‖ ^ 2 =
      ‖u - v‖ ^ 2 - 2 * inner ℝ (x₀ - v) (u - v) := by
    rw [show u - x₀ = (v - x₀) + (u - v) by abel, norm_add_sq_real,
      show v - x₀ = -(x₀ - v) by abel, inner_neg_left]; ring
  have hlin : inner ℝ (topOnesVec n k) u - inner ℝ (topOnesVec n k) v =
      inner ℝ (topOnesVec n k) (u - v) := (inner_sub_right _ u v).symm
  have hsub : inner ℝ (x₀ - lam • topOnesVec n k - v) (u - v) =
      inner ℝ (x₀ - v) (u - v) - lam * inner ℝ (topOnesVec n k) (u - v) := by
    rw [show x₀ - lam • topOnesVec n k - v = (x₀ - v) - lam • topOnesVec n k by abel,
      inner_sub_left, real_inner_smul_left]
  linear_combination (1 / 2 : ℝ) * hnorm + lam * hlin + hsub

/-- KKT / linear complementarity equivalence for the penalized isotonic subproblem: for `1 ≤ k`
and `k < n`, `z` solves `LCP(plcpMatrix n, diffMatrix n *ᵥ x₀.ofLp - lam • e_{k-1})` if and only
if `x := x₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z)` is nonincreasing and
minimizes `(1 / 2) * ‖u - x₀‖ ^ 2 + lam * (inner ℝ (topOnesVec n k) u - r)` over
`{u | Antitone u.ofLp}`. -/
theorem isLCPSolution_plcpMatrix_iff_isMinOn {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (lam r : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (z : Fin (n - 1) → ℝ) :
    Complementarity.IsLCPSolution (plcpMatrix n)
        (diffMatrix n *ᵥ x₀.ofLp - lam • Pi.single ⟨k - 1, by omega⟩ 1) z ↔
      let x := x₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z)
      Antitone x.ofLp ∧
        IsMinOn (fun u : EuclideanSpace ℝ (Fin n) ↦
          (1 / 2 : ℝ) * ‖u - x₀‖ ^ 2 + lam * (inner ℝ (topOnesVec n k) u - r))
          {u : EuclideanSpace ℝ (Fin n) | Antitone u.ofLp} x := by
  dsimp only
  set c : EuclideanSpace ℝ (Fin n) := x₀ - lam • topOnesVec n k
  set x : EuclideanSpace ℝ (Fin n) := c + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z)
  set obj : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦
    (1 / 2 : ℝ) * ‖u - x₀‖ ^ 2 + lam * (inner ℝ (topOnesVec n k) u - r)
  have hDx : plcpMatrix n *ᵥ z +
      (diffMatrix n *ᵥ x₀.ofLp - lam • Pi.single ⟨k - 1, by omega⟩ 1) =
        diffMatrix n *ᵥ x.ofLp := by
    rw [plcpMatrix_def, ← mulVec_mulVec, ← diffMatrix_mulVec_topOnesVec hk hkn]
    ext i; simp only [x, c, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
      mulVec_add, mulVec_sub, mulVec_smul, Pi.add_apply, Pi.sub_apply]; ring
  have hinner_cx : ∀ u : EuclideanSpace ℝ (Fin n),
      inner ℝ (c - x) (u - x) =
        z ⬝ᵥ (diffMatrix n *ᵥ x.ofLp) - z ⬝ᵥ (diffMatrix n *ᵥ u.ofLp) := fun u ↦ by
    have hcx : (c - x).ofLp = -((diffMatrix n)ᵀ *ᵥ z) := by ext j; simp [x]
    have htr : (u.ofLp - x.ofLp) ⬝ᵥ ((diffMatrix n)ᵀ *ᵥ z) =
        z ⬝ᵥ (diffMatrix n *ᵥ (u.ofLp - x.ofLp)) := by
      simp only [dotProduct, mulVec, transpose_apply, mul_sum]
      rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
    calc inner ℝ (c - x) (u - x)
        = -((u.ofLp - x.ofLp) ⬝ᵥ ((diffMatrix n)ᵀ *ᵥ z)) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, hcx,
            WithLp.ofLp_sub, Pi.sub_apply, Pi.neg_apply, mul_neg, sum_neg_distrib]
      _ = z ⬝ᵥ (diffMatrix n *ᵥ x.ofLp) - z ⬝ᵥ (diffMatrix n *ᵥ u.ofLp) := by
          rw [htr, mulVec_sub, dotProduct_sub]; ring
  rw [Complementarity.isLCPSolution_iff_dotProduct_eq_zero, hDx, isMinOn_iff]
  constructor
  · rintro ⟨hz, hfeas, hdot⟩
    refine ⟨antitone_iff_diffMatrix_mulVec_nonneg.mpr hfeas, fun u hu ↦ ?_⟩
    have hDu : 0 ≤ diffMatrix n *ᵥ u.ofLp := antitone_iff_diffMatrix_mulVec_nonneg.mp hu
    have hdiff := plcp_primal_obj_sub (k := k) lam r x₀ u x
    have hvi : inner ℝ (c - x) (u - x) ≤ 0 := by
      rw [hinner_cx u, hdot, zero_sub, neg_nonpos]
      exact sum_nonneg fun i _ ↦ mul_nonneg (hz i) (hDu i)
    dsimp only [obj]; nlinarith [sq_nonneg ‖u - x‖]
  · rintro ⟨hx_anti, hmin⟩
    have hfeas : 0 ≤ diffMatrix n *ᵥ x.ofLp := antitone_iff_diffMatrix_mulVec_nonneg.mp hx_anti
    have hvi : ∀ u : EuclideanSpace ℝ (Fin n), Antitone u.ofLp → inner ℝ (c - x) (u - x) ≤ 0 := by
      intro u hu
      by_contra hpos; push Not at hpos
      set δ := inner ℝ (c - x) (u - x)
      have hne : ‖u - x‖ ^ 2 ≠ 0 := fun h0 ↦ by
        have hux : u - x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u - x)])
        dsimp [δ] at hpos; rw [hux, inner_zero_right] at hpos; exact lt_irrefl 0 hpos
      have hnorm_pos : 0 < ‖u - x‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) hne.symm
      set t : ℝ := min 1 (δ / ‖u - x‖ ^ 2)
      have ht_pos : 0 < t := lt_min one_pos (div_pos hpos hnorm_pos)
      have ht_le_one : t ≤ 1 := min_le_left _ _
      have ht_le_div : t * ‖u - x‖ ^ 2 ≤ δ := (le_div_iff₀ hnorm_pos).mp (min_le_right _ _)
      let w : EuclideanSpace ℝ (Fin n) := (1 - t) • x + t • u
      have hw_anti : Antitone w.ofLp := fun i j hij ↦ by
        simp only [w, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hx_anti hij, hu hij]
      have hw_diff : w - x = t • (u - x) := by
        dsimp only [w]; rw [sub_smul, one_smul, smul_sub]; abel
      have hobj_le : obj x ≤ obj w := hmin w hw_anti
      have hobj_sub := plcp_primal_obj_sub (k := k) lam r x₀ w x
      rw [hw_diff, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, real_inner_smul_right]
        at hobj_sub
      have hmul := mul_le_mul_of_nonneg_left ht_le_div ht_pos.le
      dsimp only [obj] at hobj_le; nlinarith
    have hdot_le : z ⬝ᵥ (diffMatrix n *ᵥ x.ofLp) ≤ 0 := by
      have h0 := hvi 0 (fun _ _ _ ↦ le_rfl)
      rw [hinner_cx 0] at h0
      simp only [WithLp.ofLp_zero, mulVec_zero, dotProduct_zero, sub_zero] at h0
      exact h0
    have hdot_ge : 0 ≤ z ⬝ᵥ (diffMatrix n *ᵥ x.ofLp) := by
      have h2 := hvi ((2 : ℝ) • x) fun i j hij ↦ by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; linarith [hx_anti hij]
      rw [hinner_cx ((2 : ℝ) • x)] at h2
      simp only [WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_eq_mul] at h2; linarith
    have hdot : z ⬝ᵥ (diffMatrix n *ᵥ x.ofLp) = 0 := le_antisymm hdot_le hdot_ge
    refine ⟨fun i ↦ ?_, hfeas, hdot⟩
    let v : EuclideanSpace ℝ (Fin n) := x + topOnesVec n (i.1 + 1)
    have hv_anti : Antitone v.ofLp := fun a b hab ↦ by
      simp only [v, WithLp.ofLp_add, Pi.add_apply, topOnesVec_ofLp_apply]
      have hxab := hx_anti hab; have := Fin.le_def.mp hab
      split_ifs <;> linarith
    have hvi_i := hvi v hv_anti
    rw [hinner_cx v, hdot, zero_sub, neg_nonpos] at hvi_i
    have hDv : diffMatrix n *ᵥ v.ofLp = diffMatrix n *ᵥ x.ofLp + Pi.single i 1 := by
      have hsingle : (⟨i.1 + 1 - 1, by omega⟩ : Fin (n - 1)) = i := Fin.ext rfl
      simp only [v, WithLp.ofLp_add, mulVec_add,
        diffMatrix_mulVec_topOnesVec (Nat.succ_pos i.1) (by omega : i.1 + 1 < n), hsingle]
    rw [hDv, dotProduct_add, hdot, zero_add] at hvi_i; simpa using hvi_i

/-- Unique-minimizer formulation of `isLCPSolution_plcpMatrix_iff_isMinOn`: `z` solves
`LCP(plcpMatrix n, diffMatrix n *ᵥ x₀.ofLp - lam • e_{k-1})` if and only if
`x := x₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z)` is the unique minimizer of
`u ↦ (1 / 2) * ‖u - x₀‖ ^ 2 + lam * (inner ℝ (topOnesVec n k) u - r)` on `{u | Antitone u.ofLp}`. -/
theorem isLCPSolution_plcpMatrix_iff_unique_minimizer {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (lam r : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (z : Fin (n - 1) → ℝ) :
    Complementarity.IsLCPSolution (plcpMatrix n)
        (diffMatrix n *ᵥ x₀.ofLp - lam • Pi.single ⟨k - 1, by omega⟩ 1) z ↔
      ∀ u : EuclideanSpace ℝ (Fin n),
        (Antitone u.ofLp ∧
          IsMinOn (fun w : EuclideanSpace ℝ (Fin n) ↦
            (1 / 2 : ℝ) * ‖w - x₀‖ ^ 2 + lam * (inner ℝ (topOnesVec n k) w - r))
            {w : EuclideanSpace ℝ (Fin n) | Antitone w.ofLp} u) ↔
          u = x₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z) := by
  rw [isLCPSolution_plcpMatrix_iff_isMinOn hk hkn lam r x₀ z]
  dsimp only
  set x := x₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z)
  set obj : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦
    (1 / 2 : ℝ) * ‖w - x₀‖ ^ 2 + lam * (inner ℝ (topOnesVec n k) w - r)
  refine ⟨fun ⟨hx_anti, hx_min⟩ u ↦ ⟨fun ⟨hu_anti, hu_min⟩ ↦ ?_, fun hux ↦ hux ▸ ⟨hx_anti, hx_min⟩⟩,
    fun hall ↦ (hall x).mpr rfl⟩
  let mid : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • x
  have hmid_anti : Antitone mid.ofLp := fun i j hij ↦ by
    simp only [mid, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hu_anti hij, hx_anti hij]
  have hle_mid : obj x ≤ obj mid := isMinOn_iff.mp hx_min mid hmid_anti
  have hle_ux : obj u ≤ obj x := isMinOn_iff.mp hu_min x hx_anti
  have hle_xu : obj x ≤ obj u := isMinOn_iff.mp hx_min u hu_anti
  set a := u - x₀
  set b := x - x₀
  have hpara : obj mid = (1 / 2 : ℝ) * obj u + (1 / 2 : ℝ) * obj x - (1 / 8 : ℝ) * ‖u - x‖ ^ 2 := by
    have hm1 : mid - x₀ = (1 / 2 : ℝ) • (a + b) := by
      have h1 : mid - x₀ =
          (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • x - ((1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₀) := by
        dsimp only [mid]; rw [← add_smul]; norm_num
      have h2 : (1 / 2 : ℝ) • (a + b) =
          (1 / 2 : ℝ) • u - (1 / 2 : ℝ) • x₀ + ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • x₀) := by
        dsimp only [a, b]; rw [smul_add, smul_sub, smul_sub]
      rw [h1, h2]; abel
    have hm2 : u - x = a - b := by dsimp only [a, b]; abel
    have hnorm : ‖mid - x₀‖ ^ 2 =
        (1 / 2 : ℝ) * ‖a‖ ^ 2 + (1 / 2 : ℝ) * ‖b‖ ^ 2 - (1 / 4 : ℝ) * ‖u - x‖ ^ 2 := by
      rw [hm1, hm2, norm_smul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num, mul_pow,
        norm_add_sq_real a b, norm_sub_sq_real a b]; ring
    have hlin : inner ℝ (topOnesVec n k) mid =
        (1 / 2 : ℝ) * inner ℝ (topOnesVec n k) u + (1 / 2 : ℝ) * inner ℝ (topOnesVec n k) x := by
      dsimp only [mid]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    dsimp only [obj]; rw [hnorm, hlin]; dsimp only [a, b]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by nlinarith [norm_nonneg (u - x)]) (norm_nonneg _)))

/-- Outer projection optimality for the sorted PLCP formulation: when `1 ≤ k`, `k < n`, `0 ≤ lam`,
`z` solves `LCP(plcpMatrix n, diffMatrix n *ᵥ (sortedVec x₀).ofLp - lam • e_{k-1})`, and the
primal vector `x := sortedVec x₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z)`
satisfies the tight budget `inner ℝ (topOnesVec n k) x = r`, `x` equals
`projTopKSumBall hk hkn.le r (sortedVec x₀)`. -/
theorem plcpPrimal_eq_projTopKSumBall_sortedVec {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {lam r : ℝ}
    (hlam : 0 ≤ lam) {x₀ : EuclideanSpace ℝ (Fin n)} {z : Fin (n - 1) → ℝ}
    (hz : Complementarity.IsLCPSolution (plcpMatrix n)
      (diffMatrix n *ᵥ (sortedVec x₀).ofLp - lam • Pi.single ⟨k - 1, by omega⟩ 1) z)
    (hbud : inner ℝ (topOnesVec n k)
      (sortedVec x₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z)) = r) :
    sortedVec x₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z) =
      projTopKSumBall hk hkn.le r (sortedVec x₀) := by
  set s₀ := sortedVec x₀
  set x := s₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z)
  obtain ⟨hx_anti, hx_min⟩ := (isLCPSolution_plcpMatrix_iff_isMinOn hk hkn lam r s₀ z).mp hz
  rw [← isMinOn_sortedFeasibleSet_iff hk hkn.le r x₀]
  refine ⟨mem_sortedFeasibleSet_iff.mpr ⟨?_, hx_anti⟩, isMinOn_iff.mpr fun u hu ↦ ?_⟩
  · rw [← inner_topOnesVec_left, hbud]
  · rcases mem_sortedFeasibleSet_iff.mp hu with ⟨hu_sum, hu_anti⟩
    have hu_bud : inner ℝ (topOnesVec n k) u ≤ r := (inner_topOnesVec_left k u).trans_le hu_sum
    have hpen : (1 / 2 : ℝ) * ‖x - s₀‖ ^ 2 + lam * (inner ℝ (topOnesVec n k) x - r) ≤
        (1 / 2 : ℝ) * ‖u - s₀‖ ^ 2 + lam * (inner ℝ (topOnesVec n k) u - r) :=
      isMinOn_iff.mp hx_min u hu_anti
    rw [hbud, sub_self, mul_zero, add_zero] at hpen
    have hterm_nonpos : lam * (inner ℝ (topOnesVec n k) u - r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hu_bud)
    nlinarith [norm_nonneg (x - s₀), norm_nonneg (u - s₀)]

/-- Outer projection optimality on nonincreasing inputs: when `1 ≤ k`, `k < n`, `0 ≤ lam`,
`Antitone x₀.ofLp`, `z` solves `LCP(plcpMatrix n, diffMatrix n *ᵥ x₀.ofLp - lam • e_{k-1})`, and
`inner ℝ (topOnesVec n k) (x₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z)) = r`,
that primal vector equals `projTopKSumBall hk hkn.le r x₀`. -/
theorem plcpPrimal_eq_projTopKSumBall_of_antitone {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {lam r : ℝ}
    (hlam : 0 ≤ lam) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : Antitone x₀.ofLp)
    {z : Fin (n - 1) → ℝ}
    (hz : Complementarity.IsLCPSolution (plcpMatrix n)
      (diffMatrix n *ᵥ x₀.ofLp - lam • Pi.single ⟨k - 1, by omega⟩ 1) z)
    (hbud : inner ℝ (topOnesVec n k)
      (x₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z)) = r) :
    x₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z) =
      projTopKSumBall hk hkn.le r x₀ := by
  have hsort : sortedVec x₀ = x₀ := sortedVec_eq_self_of_antitone hx₀
  have hz' : Complementarity.IsLCPSolution (plcpMatrix n)
      (diffMatrix n *ᵥ (sortedVec x₀).ofLp - lam • Pi.single ⟨k - 1, by omega⟩ 1) z := by
    rwa [hsort]
  have hbud' : inner ℝ (topOnesVec n k)
      (sortedVec x₀ - lam • topOnesVec n k + WithLp.toLp 2 ((diffMatrix n)ᵀ *ᵥ z)) = r := by
    rwa [hsort]
  have heq := plcpPrimal_eq_projTopKSumBall_sortedVec hk hkn hlam hz' hbud'
  rwa [hsort] at heq

end PenalizedSubproblem

/-! ### 2. Cottle's parametric LCP monotonicity and convexity for Stieltjes matrices -/

section StieltjesPLCP

variable {ι : Type*} [Fintype ι]

/-- **Cottle–Veinott least-element dominance** for Stieltjes linear complementarity problems: if
`M` is a Stieltjes matrix and `z` solves `LCP(M, p)`, then `z ≤ u` coordinatewise for every vector
`u : ι → ℝ` satisfying `0 ≤ u` and `0 ≤ M *ᵥ u + p`. -/
theorem stieltjes_le_of_isLCPSolution {M : Matrix ι ι ℝ} (hM : M.IsStieltjes) {p z u : ι → ℝ}
    (hz : Complementarity.IsLCPSolution M p z) (hu : ∀ i, 0 ≤ u i)
    (hMu : ∀ i, 0 ≤ (M *ᵥ u + p) i) : z ≤ u := by
  set v : ι → ℝ := z - u
  have hv_dot_nonpos : v⁺ ⬝ᵥ M *ᵥ v ≤ 0 := by
    refine sum_nonpos fun i _ ↦ ?_
    by_cases hpos : 0 < v i
    · have hzi_pos : 0 < z i := by have := hu i; dsimp [v] at hpos; linarith
      have hMzi_zero : (M *ᵥ z + p) i = 0 := (mul_eq_zero.mp (hz.2.2 i)).resolve_left hzi_pos.ne'
      have hMvi_nonpos : (M *ᵥ v) i ≤ 0 := by
        have hdiff : (M *ᵥ v) i = (M *ᵥ z + p) i - (M *ᵥ u + p) i := by
          dsimp [v]; rw [mulVec_sub]; simp only [Pi.sub_apply]; ring
        linarith [hMu i]
      exact mul_nonpos_of_nonneg_of_nonpos (posPart_nonneg v i) hMvi_nonpos
    · simp [posPart_eq_zero.mpr (not_lt.mp hpos)]
  have hexp : v⁺ ⬝ᵥ M *ᵥ v = v⁺ ⬝ᵥ M *ᵥ v⁺ - v⁺ ⬝ᵥ M *ᵥ v⁻ := by
    calc v⁺ ⬝ᵥ M *ᵥ v = v⁺ ⬝ᵥ M *ᵥ (v⁺ - v⁻) := by rw [posPart_sub_negPart]
      _ = v⁺ ⬝ᵥ M *ᵥ v⁺ - v⁺ ⬝ᵥ M *ᵥ v⁻ := by rw [mulVec_sub, dotProduct_sub]
  have hoff : v⁺ ⬝ᵥ M *ᵥ v⁻ ≤ 0 :=
    Matrix.posPart_dotProduct_mulVec_negPart_nonpos
      (fun _ _ hij ↦ hM.isZMatrix.offDiag_nonpos hij) v
  have hv_pos_zero : v⁺ = 0 := by
    by_contra hne; exact (hM.dotProduct_mulVec_pos hne).not_ge (by linarith)
  intro i
  have hi := posPart_eq_zero.mp hv_pos_zero i
  dsimp [v] at hi; linarith

/-- Every Stieltjes matrix `M : Matrix ι ι ℝ` admits a unique solution to `LCP(M, p)` for every
vector `p : ι → ℝ`. -/
theorem existsUnique_isLCPSolution_of_isStieltjes {M : Matrix ι ι ℝ} (hM : M.IsStieltjes)
    (p : ι → ℝ) : ∃! z : ι → ℝ, Complementarity.IsLCPSolution M p z := by
  classical
  by_cases hempty : IsEmpty ι
  · exact ⟨0, ⟨fun i ↦ hempty.elim i, fun i ↦ hempty.elim i, fun i ↦ hempty.elim i⟩,
      fun _ _ ↦ funext fun i ↦ hempty.elim i⟩
  · rw [not_isEmpty_iff] at hempty
    obtain ⟨i₀⟩ := hempty
    let K : Set (EuclideanSpace ℝ ι) := {x | ∀ i, 0 ≤ x.ofLp i}
    have hK_ne : K.Nonempty := ⟨0, fun _ ↦ le_rfl⟩
    have hK_closed : IsClosed K := by
      rw [show K = ⋂ i : ι, {x : EuclideanSpace ℝ ι | 0 ≤ x.ofLp i} by ext x; simp [K]]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (EuclideanSpace.proj i).continuous
    have hK_comp : IsComplete K := hK_closed.isComplete
    have hK_conv : Convex ℝ K := fun x hx y hy a b ha hb _ i ↦
      add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
    let qForm : EuclideanSpace ℝ ι → ℝ := fun u ↦ u.ofLp ⬝ᵥ M *ᵥ u.ofLp
    have hq_cont : Continuous qForm := by
      simp only [qForm, dotProduct, mulVec]
      exact continuous_finsetSum _ fun i _ ↦
        (EuclideanSpace.proj i).continuous.mul
          (continuous_finsetSum _ fun j _ ↦ continuous_const.mul (EuclideanSpace.proj j).continuous)
    let S : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
    obtain ⟨uMin, huMin_S, huMin_le⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn
        ⟨EuclideanSpace.single i₀ 1, by simp⟩ hq_cont.continuousOn
    have huMin_norm : ‖uMin‖ = 1 := by simpa [S] using huMin_S
    have huMin_ne : uMin.ofLp ≠ 0 := fun h0 ↦ by
      have hu0 : uMin = 0 := WithLp.ofLp_injective 2 h0
      rw [hu0, norm_zero] at huMin_norm; norm_num at huMin_norm
    set α : ℝ := qForm uMin
    have hα_pos : 0 < α := hM.dotProduct_mulVec_pos huMin_ne
    have hcoercive : ∀ w : EuclideanSpace ℝ ι, α * ‖w‖ ^ 2 ≤ qForm w := fun w ↦ by
      rcases eq_or_ne w 0 with rfl | hw
      · simp [qForm]
      · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let v : EuclideanSpace ℝ ι := ‖w‖⁻¹ • w
        have hle : α ≤ qForm v :=
          isMinOn_iff.mp huMin_le v (by simp [v, norm_smul, inv_mul_cancel₀ hnorm_pos.ne'])
        have hv_eq : qForm v = ‖w‖⁻¹ ^ 2 * qForm w := by
          dsimp only [qForm, v]
          rw [WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
            smul_eq_mul]; ring
        have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖w‖)
        have hcancel : ‖w‖⁻¹ ^ 2 * ‖w‖ ^ 2 = 1 := by field_simp [hnorm_pos.ne']
        have hrhs : qForm v * ‖w‖ ^ 2 = qForm w := by
          rw [hv_eq]; linear_combination qForm w * hcancel
        linarith
    let G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦ WithLp.toLp 2 (M *ᵥ x.ofLp + p)
    have hG_diff : ∀ x y : EuclideanSpace ℝ ι, (G x - G y).ofLp = M *ᵥ (x - y).ofLp :=
      fun x y ↦ by
        ext i; simp only [G, WithLp.ofLp_sub, Pi.sub_apply, Pi.add_apply]
        rw [add_sub_add_right_eq_sub, ← Pi.sub_apply, ← mulVec_sub]
    have hstrong : GameTheory.IsStronglyMonotoneOperatorOn K α G := fun x _ y _ ↦ by
      have hinner : inner ℝ (G x - G y) (x - y) = qForm (x - y) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, qForm, dotProduct]
        rw [hG_diff x y]
      rw [hinner]; exact hcoercive (x - y)
    set L₀ : ℝ := ∑ i : ι, ∑ j : ι, |M i j|
    have hlip₀ : ∀ x y : EuclideanSpace ℝ ι, ‖G x - G y‖ ≤ L₀ * ‖x - y‖ := fun x y ↦ by
      have hcoord : ∀ j : ι, |(x - y).ofLp j| ≤ ‖x - y‖ := fun j ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j
      refine le_of_sq_le_sq ?_
        (mul_nonneg (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg _))
      rw [EuclideanSpace.real_norm_sq_eq]
      have hrow : ∀ i : ι, |(G x - G y).ofLp i| ≤ (∑ j : ι, |M i j|) * ‖x - y‖ := fun i ↦ by
        rw [congrFun (hG_diff x y) i, mulVec, dotProduct]
        calc |∑ j : ι, M i j * (x - y).ofLp j|
            ≤ ∑ j : ι, |M i j * (x - y).ofLp j| := abs_sum_le_sum_abs _ _
          _ = ∑ j : ι, |M i j| * |(x - y).ofLp j| := sum_congr rfl fun _ _ ↦ abs_mul _ _
          _ ≤ ∑ j : ι, |M i j| * ‖x - y‖ :=
              sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)
          _ = (∑ j : ι, |M i j|) * ‖x - y‖ := (sum_mul _ _ _).symm
      calc (∑ i : ι, (G x - G y).ofLp i ^ 2)
          ≤ ∑ i : ι, ((∑ j : ι, |M i j|) * ‖x - y‖) ^ 2 :=
            sum_le_sum fun i _ ↦ by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hrow i) 2
        _ ≤ (L₀ * ‖x - y‖) ^ 2 := by
            rw [mul_pow]
            have hsum_sq : (∑ i : ι, (∑ j : ι, |M i j|) ^ 2) ≤ L₀ ^ 2 :=
              sum_sq_le_sq_sum_of_nonneg fun i _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
            have hrew : (∑ i : ι, ((∑ j : ι, |M i j|) * ‖x - y‖) ^ 2) =
                (∑ i : ι, (∑ j : ι, |M i j|) ^ 2) * ‖x - y‖ ^ 2 := by
              rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ mul_pow _ _ 2
            rw [hrew]; exact mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg _)
    set L : ℝ := max α L₀
    obtain ⟨xStar, hxStar, hxUnique⟩ :=
      GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone hK_ne hK_comp hK_conv
        hα_pos (le_max_left α L₀) hstrong fun x _ y _ ↦
          (hlip₀ x y).trans (mul_le_mul_of_nonneg_right (le_max_right α L₀) (norm_nonneg _))
    have hvi_iff : ∀ u : EuclideanSpace ℝ ι,
        Complementarity.IsLCPSolution M p u.ofLp ↔
          GameTheory.IsVariationalInequalitySol K G u := fun u ↦ by
      rw [Complementarity.isLCPSolution_def]
      exact Complementarity.isNCPSolution_iff_isVariationalInequalitySol (fun v ↦ M *ᵥ v + p) u
    exact ⟨xStar.ofLp, (hvi_iff xStar).mpr hxStar, fun y hy ↦
      congrArg WithLp.ofLp (hxUnique (WithLp.toLp 2 y) ((hvi_iff (WithLp.toLp 2 y)).mp hy))⟩

/-- Parametric unique solvability of `LCP(M, q + lam • d)` for any Stieltjes matrix `M`. -/
theorem existsUnique_isLCPSolution_stieltjesPLCP {M : Matrix ι ι ℝ} (hM : M.IsStieltjes)
    (q d : ι → ℝ) (lam : ℝ) :
    ∃! z : ι → ℝ, Complementarity.IsLCPSolution M (q + lam • d) z :=
  existsUnique_isLCPSolution_of_isStieltjes hM (q + lam • d)

/-- Unique solution `z(lam)` of the parametric linear complementarity problem
`LCP(M, q + lam • d)` for a Stieltjes matrix `M`. -/
noncomputable def stieltjesPLCPSol (M : Matrix ι ι ℝ) (hM : M.IsStieltjes) (q d : ι → ℝ)
    (lam : ℝ) : ι → ℝ :=
  (existsUnique_isLCPSolution_stieltjesPLCP hM q d lam).choose

theorem stieltjesPLCPSol_def (M : Matrix ι ι ℝ) (hM : M.IsStieltjes) (q d : ι → ℝ) (lam : ℝ) :
    stieltjesPLCPSol M hM q d lam =
      (existsUnique_isLCPSolution_stieltjesPLCP hM q d lam).choose := rfl

/-- `stieltjesPLCPSol M hM q d lam` solves `LCP(M, q + lam • d)`. -/
theorem isLCPSolution_stieltjesPLCPSol (M : Matrix ι ι ℝ) (hM : M.IsStieltjes) (q d : ι → ℝ)
    (lam : ℝ) : Complementarity.IsLCPSolution M (q + lam • d) (stieltjesPLCPSol M hM q d lam) :=
  (existsUnique_isLCPSolution_stieltjesPLCP hM q d lam).choose_spec.1

/-- Uniqueness characterization of `stieltjesPLCPSol M hM q d lam`. -/
theorem eq_stieltjesPLCPSol_iff {M : Matrix ι ι ℝ} (hM : M.IsStieltjes) {q d : ι → ℝ} {lam : ℝ}
    {z : ι → ℝ} :
    z = stieltjesPLCPSol M hM q d lam ↔ Complementarity.IsLCPSolution M (q + lam • d) z :=
  ⟨fun h ↦ h ▸ isLCPSolution_stieltjesPLCPSol M hM q d lam,
    (existsUnique_isLCPSolution_stieltjesPLCP hM q d lam).choose_spec.2 z⟩

/-- When `0 ≤ q` coordinatewise, the parametric LCP solution at `lam = 0` is `0`. -/
theorem stieltjesPLCPSol_zero_of_nonneg {M : Matrix ι ι ℝ} (hM : M.IsStieltjes) {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (d : ι → ℝ) : stieltjesPLCPSol M hM q d 0 = 0 := by
  symm; rw [eq_stieltjesPLCPSol_iff]
  exact ⟨fun _ ↦ le_rfl, fun i ↦ by simp [hq i], fun _ ↦ by simp⟩

/-- **Cottle's parametric monotonicity**: for a Stieltjes matrix `M` and nonpositive direction `d`
(`∀ i, d i ≤ 0`), `stieltjesPLCPSol M hM q d` is coordinatewise nondecreasing in `lam`. -/
theorem stieltjesPLCPSol_mono (M : Matrix ι ι ℝ) (hM : M.IsStieltjes) (q : ι → ℝ) {d : ι → ℝ}
    (hd : ∀ i, d i ≤ 0) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    stieltjesPLCPSol M hM q d lam₁ ≤ stieltjesPLCPSol M hM q d lam₂ := by
  have hz₁ := isLCPSolution_stieltjesPLCPSol M hM q d lam₁
  have hz₂ := isLCPSolution_stieltjesPLCPSol M hM q d lam₂
  refine stieltjes_le_of_isLCPSolution hM hz₁ hz₂.1 fun i ↦ ?_
  have hfeas₂ := hz₂.2.1 i
  have hstep := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlam) (hd i)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfeas₂ ⊢; linarith

/-- **Cottle's parametric convexity**: for a Stieltjes matrix `M` and any `q, d : ι → ℝ`, each
coordinate `lam ↦ stieltjesPLCPSol M hM q d lam i` is convex on `Set.univ : Set ℝ`. -/
theorem convexOn_stieltjesPLCPSol (M : Matrix ι ι ℝ) (hM : M.IsStieltjes) (q d : ι → ℝ) (i : ι) :
    ConvexOn ℝ Set.univ (fun lam ↦ stieltjesPLCPSol M hM q d lam i) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  set z₁ := stieltjesPLCPSol M hM q d lam₁
  set z₂ := stieltjesPLCPSol M hM q d lam₂
  set zComb : ι → ℝ := a • z₁ + b • z₂
  have hz₁ := isLCPSolution_stieltjesPLCPSol M hM q d lam₁
  have hz₂ := isLCPSolution_stieltjesPLCPSol M hM q d lam₂
  have hz := isLCPSolution_stieltjesPLCPSol M hM q d (a • lam₁ + b • lam₂)
  have hle : stieltjesPLCPSol M hM q d (a • lam₁ + b • lam₂) ≤ zComb := by
    refine stieltjes_le_of_isLCPSolution hM hz
      (fun j ↦ add_nonneg (mul_nonneg ha (hz₁.1 j)) (mul_nonneg hb (hz₂.1 j))) fun j ↦ ?_
    have hrew : (M *ᵥ zComb + (q + (a • lam₁ + b • lam₂) • d)) j =
        a * (M *ᵥ z₁ + (q + lam₁ • d)) j + b * (M *ᵥ z₂ + (q + lam₂ • d)) j := by
      dsimp only [zComb]; rw [mulVec_add, mulVec_smul, mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hq1 : (a + b) * q j = q j := by rw [hab, one_mul]
      linarith
    rw [hrew]; exact add_nonneg (mul_nonneg ha (hz₁.2.1 j)) (mul_nonneg hb (hz₂.2.1 j))
  simpa [zComb, smul_eq_mul] using hle i

/-- **Monotone basis persistence**: for a Stieltjes matrix `M` and nonpositive direction `d`, once
a coordinate of `stieltjesPLCPSol M hM q d` becomes strictly positive at `lam₁`, it remains
strictly positive for every `lam₂ ≥ lam₁`. -/
theorem support_stieltjesPLCPSol_subset (M : Matrix ι ι ℝ) (hM : M.IsStieltjes) (q : ι → ℝ)
    {d : ι → ℝ} (hd : ∀ i, d i ≤ 0) {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    {i : ι | 0 < stieltjesPLCPSol M hM q d lam₁ i} ⊆
      {i : ι | 0 < stieltjesPLCPSol M hM q d lam₂ i} :=
  fun i hi ↦ lt_of_lt_of_le hi (stieltjesPLCPSol_mono M hM q hd hlam i)

end StieltjesPLCP

/-! ### 3. Closed-form `(DDᵀ)⁻¹`, `Dᵀ (DDᵀ)⁻¹`, and contiguous-basis dual representation -/

section TridiagInverseAndBasis

/-- Explicit symmetric `m × m` inverse matrix of `plcpMatrix (m + 1)`, with `0`-indexed `(i, j)`
entry `((m - max i.1 j.1) * (min i.1 j.1 + 1)) / (m + 1)`. -/
noncomputable def tridiagInv (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ ((m : ℝ) - max (i.1 : ℝ) (j.1 : ℝ)) * (min (i.1 : ℝ) (j.1 : ℝ) + 1) / ((m : ℝ) + 1)

theorem tridiagInv_def (m : ℕ) :
    tridiagInv m = fun i j ↦
      ((m : ℝ) - max (i.1 : ℝ) (j.1 : ℝ)) * (min (i.1 : ℝ) (j.1 : ℝ) + 1) / ((m : ℝ) + 1) := rfl

@[simp, grind =]
theorem tridiagInv_apply (m : ℕ) (i j : Fin m) :
    tridiagInv m i j =
      ((m : ℝ) - max (i.1 : ℝ) (j.1 : ℝ)) * (min (i.1 : ℝ) (j.1 : ℝ) + 1) / ((m : ℝ) + 1) := rfl

/-- `tridiagInv m` is symmetric for every `m : ℕ`. -/
theorem isSymm_tridiagInv (m : ℕ) : (tridiagInv m).IsSymm := by
  ext i j; simp [tridiagInv_apply, max_comm, min_comm]

/-- Every entry of `tridiagInv m` is strictly positive. -/
theorem tridiagInv_pos {m : ℕ} (i j : Fin m) : 0 < tridiagInv m i j := by
  rw [tridiagInv_apply]
  have hmax : max (i.1 : ℝ) (j.1 : ℝ) < (m : ℝ) :=
    max_lt (Nat.cast_lt.mpr i.isLt) (Nat.cast_lt.mpr j.isLt)
  have hmin : 0 ≤ min (i.1 : ℝ) (j.1 : ℝ) := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact div_pos (mul_pos (by linarith) (by linarith)) (by positivity)

private def tridiagKernel (m : ℕ) (t J : ℕ) : ℝ :=
  ((m + 1 : ℝ) - max (t : ℝ) (J : ℝ)) * min (t : ℝ) (J : ℝ)

private lemma tridiagKernel_zero_left (m J : ℕ) : tridiagKernel m 0 J = 0 := by simp [tridiagKernel]

private lemma tridiagKernel_succ_left {m J : ℕ} (hJ : J ≤ m) :
    tridiagKernel m (m + 1) J = 0 := by
  have hle : (J : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast hJ.trans (Nat.le_succ m)
  simp [tridiagKernel, max_eq_left hle]

private lemma tridiagInv_eq_tridiagKernel {m : ℕ} (i j : Fin m) :
    tridiagInv m i j = tridiagKernel m (i.1 + 1) (j.1 + 1) / ((m : ℝ) + 1) := by
  rw [tridiagInv_apply, tridiagKernel]
  have hmax : max ((i.1 + 1 : ℕ) : ℝ) ((j.1 + 1 : ℕ) : ℝ) = max (i.1 : ℝ) (j.1 : ℝ) + 1 := by
    push_cast; exact max_add_add_right (i.1 : ℝ) (j.1 : ℝ) 1
  have hmin : min ((i.1 + 1 : ℕ) : ℝ) ((j.1 + 1 : ℕ) : ℝ) = min (i.1 : ℝ) (j.1 : ℝ) + 1 := by
    push_cast; exact min_add_add_right (i.1 : ℝ) (j.1 : ℝ) 1
  rw [hmax, hmin]; congr 2; ring

/-- Right-inverse identity `plcpMatrix n * tridiagInv (n - 1) = 1` for every `n : ℕ`. -/
theorem plcpMatrix_mul_tridiagInv (n : ℕ) : plcpMatrix n * tridiagInv (n - 1) = 1 := by
  have hm_ne : (((n - 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  ext i j
  have hmv : (plcpMatrix n * tridiagInv (n - 1)) i j =
      (plcpMatrix n *ᵥ fun k ↦ tridiagInv (n - 1) k j) i := by
    simp only [Matrix.mul_apply, mulVec, dotProduct]
  rw [hmv, plcpMatrix_mulVec_apply, Matrix.one_apply]
  have hleft : (if _hi0 : 0 < i.1 then tridiagInv (n - 1) ⟨i.1 - 1, by omega⟩ j else 0) =
      tridiagKernel (n - 1) i.1 (j.1 + 1) / (((n - 1 : ℕ) : ℝ) + 1) := by
    split_ifs with hi0
    · rw [tridiagInv_eq_tridiagKernel]; simp [show i.1 - 1 + 1 = i.1 by omega]
    · simp [show i.1 = 0 by omega, tridiagKernel_zero_left]
  have hright : (if hi1 : i.1 + 1 < n - 1 then tridiagInv (n - 1) ⟨i.1 + 1, hi1⟩ j else 0) =
      tridiagKernel (n - 1) (i.1 + 2) (j.1 + 1) / (((n - 1 : ℕ) : ℝ) + 1) := by
    split_ifs with hi1
    · rw [tridiagInv_eq_tridiagKernel]
    · rw [show i.1 + 2 = (n - 1) + 1 by omega,
        tridiagKernel_succ_left (by omega : j.1 + 1 ≤ n - 1), zero_div]
  rw [tridiagInv_eq_tridiagKernel i j, hleft, hright]
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · rw [ite_eq_right fun h ↦ hlt.ne (congrArg Fin.val h)]
    have h1 : tridiagKernel (n - 1) (i.1 + 1) (j.1 + 1) =
        (((n - 1 : ℕ) : ℝ) + 1 - (j.1 + 1 : ℕ)) * (i.1 + 1 : ℕ) := by
      dsimp [tridiagKernel]
      rw [max_eq_right (by exact_mod_cast (by omega : i.1 + 1 ≤ j.1 + 1)),
        min_eq_left (by exact_mod_cast (by omega : i.1 + 1 ≤ j.1 + 1))]
    have h0 : tridiagKernel (n - 1) i.1 (j.1 + 1) =
        (((n - 1 : ℕ) : ℝ) + 1 - (j.1 + 1 : ℕ)) * (i.1 : ℝ) := by
      dsimp [tridiagKernel]
      rw [max_eq_right (by exact_mod_cast (by omega : i.1 ≤ j.1 + 1)),
        min_eq_left (by exact_mod_cast (by omega : i.1 ≤ j.1 + 1))]
    have h2 : tridiagKernel (n - 1) (i.1 + 2) (j.1 + 1) =
        (((n - 1 : ℕ) : ℝ) + 1 - (j.1 + 1 : ℕ)) * (i.1 + 2 : ℕ) := by
      dsimp [tridiagKernel]
      rw [max_eq_right (by exact_mod_cast (by omega : i.1 + 2 ≤ j.1 + 1)),
        min_eq_left (by exact_mod_cast (by omega : i.1 + 2 ≤ j.1 + 1))]
    rw [h1, h0, h2]; push_cast; field_simp; ring
  · have hij : i = j := Fin.ext heq; subst hij
    rw [ite_eq_left rfl]
    have h1 : tridiagKernel (n - 1) (i.1 + 1) (i.1 + 1) =
        (((n - 1 : ℕ) : ℝ) + 1 - (i.1 + 1 : ℕ)) * (i.1 + 1 : ℕ) := by
      dsimp [tridiagKernel]; rw [max_self, min_self]
    have h0 : tridiagKernel (n - 1) i.1 (i.1 + 1) =
        (((n - 1 : ℕ) : ℝ) + 1 - (i.1 + 1 : ℕ)) * (i.1 : ℝ) := by
      dsimp [tridiagKernel]
      rw [max_eq_right (by exact_mod_cast Nat.le_succ i.1),
        min_eq_left (by exact_mod_cast Nat.le_succ i.1)]
    have h2 : tridiagKernel (n - 1) (i.1 + 2) (i.1 + 1) =
        (((n - 1 : ℕ) : ℝ) + 1 - (i.1 + 2 : ℕ)) * (i.1 + 1 : ℕ) := by
      dsimp [tridiagKernel]
      rw [max_eq_left (by exact_mod_cast (by omega : i.1 + 1 ≤ i.1 + 2)),
        min_eq_right (by exact_mod_cast (by omega : i.1 + 1 ≤ i.1 + 2))]
    rw [h1, h0, h2]; push_cast; field_simp; ring
  · rw [ite_eq_right fun h ↦ hgt.ne' (congrArg Fin.val h)]
    have h1 : tridiagKernel (n - 1) (i.1 + 1) (j.1 + 1) =
        (((n - 1 : ℕ) : ℝ) + 1 - (i.1 + 1 : ℕ)) * (j.1 + 1 : ℕ) := by
      dsimp [tridiagKernel]
      rw [max_eq_left (by exact_mod_cast (by omega : j.1 + 1 ≤ i.1 + 1)),
        min_eq_right (by exact_mod_cast (by omega : j.1 + 1 ≤ i.1 + 1))]
    have h0 : tridiagKernel (n - 1) i.1 (j.1 + 1) =
        (((n - 1 : ℕ) : ℝ) + 1 - (i.1 : ℝ)) * (j.1 + 1 : ℕ) := by
      dsimp [tridiagKernel]
      rw [max_eq_left (by exact_mod_cast (by omega : j.1 + 1 ≤ i.1)),
        min_eq_right (by exact_mod_cast (by omega : j.1 + 1 ≤ i.1))]
    have h2 : tridiagKernel (n - 1) (i.1 + 2) (j.1 + 1) =
        (((n - 1 : ℕ) : ℝ) + 1 - (i.1 + 2 : ℕ)) * (j.1 + 1 : ℕ) := by
      dsimp [tridiagKernel]
      rw [max_eq_left (by exact_mod_cast (by omega : j.1 + 1 ≤ i.1 + 2)),
        min_eq_right (by exact_mod_cast (by omega : j.1 + 1 ≤ i.1 + 2))]
    rw [h1, h0, h2]; push_cast; field_simp; ring

/-- Left-inverse identity `tridiagInv (n - 1) * plcpMatrix n = 1` for every `n : ℕ`. -/
theorem tridiagInv_mul_plcpMatrix (n : ℕ) : tridiagInv (n - 1) * plcpMatrix n = 1 :=
  mul_eq_one_comm.mp (plcpMatrix_mul_tridiagInv n)

/-- Nonsingular inverse identity `(plcpMatrix n)⁻¹ = tridiagInv (n - 1)`. -/
theorem inv_plcpMatrix (n : ℕ) : (plcpMatrix n)⁻¹ = tridiagInv (n - 1) :=
  inv_eq_right_inv (plcpMatrix_mul_tridiagInv n)

/-- Order-preserving index embedding of a contiguous interval `[a, b]` (`a ≤ b`, `b < n - 1`) of
length `b - a + 1` into `Fin (n - 1)`. -/
def plcpContigEmb {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < n - 1)
    (i : Fin (b - a + 1)) : Fin (n - 1) :=
  ⟨a + i.1, by omega⟩

theorem plcpContigEmb_def {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < n - 1)
    (i : Fin (b - a + 1)) : plcpContigEmb a b hab hb i = ⟨a + i.1, by omega⟩ := rfl

@[simp, grind =]
theorem plcpContigEmb_val {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < n - 1)
    (i : Fin (b - a + 1)) : (plcpContigEmb a b hab hb i).1 = a + i.1 := rfl

/-- `plcpContigEmb a b hab hb` is injective. -/
theorem plcpContigEmb_injective {n a b : ℕ} (hab : a ≤ b) (hb : b < n - 1) :
    Function.Injective (plcpContigEmb a b hab hb) := by
  intro i₁ i₂ h; have hv := congrArg Fin.val h; dsimp [plcpContigEmb] at hv; ext; omega

/-- Right-inverse identity for the contiguous principal submatrix `M_{ξ, ξ}` of `plcpMatrix n`
along `[a, b]`. -/
theorem submatrix_plcpMatrix_mul_tridiagInv {n a b : ℕ} (hab : a ≤ b) (hb : b < n - 1) :
    (plcpMatrix n).submatrix (plcpContigEmb a b hab hb) (plcpContigEmb a b hab hb) *
      tridiagInv (b - a + 1) = 1 := by
  set m := b - a + 1
  let e : Fin m ≃ Fin (m + 1 - 1) := finCongr (Nat.add_sub_cancel m 1).symm
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h1 := congrFun (congrFun (plcpMatrix_mul_tridiagInv (m + 1)) (e i)) (e j)
  rw [Matrix.mul_apply, Matrix.one_apply, ← e.sum_comp] at h1
  simp only [e.injective.eq_iff] at h1
  refine (sum_congr rfl fun ℓ _ ↦ ?_).trans h1
  rw [Matrix.submatrix_apply, plcpMatrix_apply, plcpMatrix_apply, tridiagInv_apply,
    tridiagInv_apply]
  have heq1 : (plcpContigEmb a b hab hb i = plcpContigEmb a b hab hb ℓ) ↔ i = ℓ :=
    (plcpContigEmb_injective hab hb).eq_iff
  have hadj : ((a + i.1) + 1 = a + ℓ.1 ∨ (a + ℓ.1) + 1 = a + i.1) ↔
      (i.1 + 1 = ℓ.1 ∨ ℓ.1 + 1 = i.1) := by omega
  have hm_eq : (m + 1 - 1 : ℕ) = m := Nat.add_sub_cancel m 1
  simp only [plcpContigEmb_val, heq1, hadj, hm_eq, e, finCongr_apply, Fin.val_cast, Fin.cast_inj]
  rfl

/-- Left-inverse identity for the contiguous principal submatrix `M_{ξ, ξ}` of `plcpMatrix n`
along `[a, b]`. -/
theorem tridiagInv_mul_submatrix_plcpMatrix {n a b : ℕ} (hab : a ≤ b) (hb : b < n - 1) :
    tridiagInv (b - a + 1) *
      (plcpMatrix n).submatrix (plcpContigEmb a b hab hb) (plcpContigEmb a b hab hb) = 1 :=
  mul_eq_one_comm.mp (submatrix_plcpMatrix_mul_tridiagInv hab hb)

/-- Nonsingular inverse formula `(M_{ξ, ξ})⁻¹ = tridiagInv (b - a + 1)` on `[a, b]`. -/
theorem inv_submatrix_plcpMatrix_plcpContigEmb {n a b : ℕ} (hab : a ≤ b) (hb : b < n - 1) :
    ((plcpMatrix n).submatrix (plcpContigEmb a b hab hb) (plcpContigEmb a b hab hb))⁻¹ =
      tridiagInv (b - a + 1) :=
  inv_eq_right_inv (submatrix_plcpMatrix_mul_tridiagInv hab hb)

/-- Explicit `n × (n - 1)` block entry formula for `(diffMatrix n)ᵀ * tridiagInv (n - 1)`:
entry `(r, j)` equals `((n - 1) - j.1) / n` when `r.1 ≤ j.1` and `-(j.1 + 1) / n` when
`j.1 < r.1`. -/
theorem transpose_diffMatrix_mul_tridiagInv_apply (n : ℕ) (r : Fin n) (j : Fin (n - 1)) :
    ((diffMatrix n)ᵀ * tridiagInv (n - 1)) r j =
      (if r.1 ≤ j.1 then ((n - 1 : ℕ) : ℝ) - (j.1 : ℝ) else -((j.1 : ℝ) + 1)) /
        (((n - 1 : ℕ) : ℝ) + 1) := by
  have hmv : ((diffMatrix n)ᵀ * tridiagInv (n - 1)) r j =
      ((diffMatrix n)ᵀ *ᵥ fun i ↦ tridiagInv (n - 1) i j) r := by
    simp only [Matrix.mul_apply, mulVec, dotProduct]
  rw [hmv, transpose_diffMatrix_mulVec_apply]
  have h1 : (if hr1 : r.1 < n - 1 then tridiagInv (n - 1) ⟨r.1, hr1⟩ j else 0) =
      tridiagKernel (n - 1) (r.1 + 1) (j.1 + 1) / (((n - 1 : ℕ) : ℝ) + 1) := by
    split_ifs with hr1
    · rw [tridiagInv_eq_tridiagKernel]
    · rw [show r.1 = n - 1 by omega, tridiagKernel_succ_left (by omega : j.1 + 1 ≤ n - 1), zero_div]
  have h0 : (if _hr0 : 0 < r.1 then tridiagInv (n - 1) ⟨r.1 - 1, by omega⟩ j else 0) =
      tridiagKernel (n - 1) r.1 (j.1 + 1) / (((n - 1 : ℕ) : ℝ) + 1) := by
    split_ifs with hr0
    · rw [tridiagInv_eq_tridiagKernel]; simp [show r.1 - 1 + 1 = r.1 by omega]
    · simp [show r.1 = 0 by omega, tridiagKernel_zero_left]
  rw [h1, h0, ← sub_div]; congr 1
  by_cases hle : r.1 ≤ j.1
  · rw [ite_eq_left hle]
    have hk1 : tridiagKernel (n - 1) (r.1 + 1) (j.1 + 1) =
        (((n - 1 : ℕ) : ℝ) + 1 - (j.1 + 1 : ℕ)) * (r.1 + 1 : ℕ) := by
      dsimp [tridiagKernel]
      rw [max_eq_right (by exact_mod_cast Nat.succ_le_succ hle),
        min_eq_left (by exact_mod_cast Nat.succ_le_succ hle)]
    have hk0 : tridiagKernel (n - 1) r.1 (j.1 + 1) =
        (((n - 1 : ℕ) : ℝ) + 1 - (j.1 + 1 : ℕ)) * (r.1 : ℝ) := by
      dsimp [tridiagKernel]
      rw [max_eq_right (by exact_mod_cast (by omega : r.1 ≤ j.1 + 1)),
        min_eq_left (by exact_mod_cast (by omega : r.1 ≤ j.1 + 1))]
    rw [hk1, hk0]; push_cast; ring
  · rw [ite_eq_right hle]
    have hk1 : tridiagKernel (n - 1) (r.1 + 1) (j.1 + 1) =
        (((n - 1 : ℕ) : ℝ) + 1 - (r.1 + 1 : ℕ)) * (j.1 + 1 : ℕ) := by
      dsimp [tridiagKernel]
      rw [max_eq_left (by exact_mod_cast (by omega : j.1 + 1 ≤ r.1 + 1)),
        min_eq_right (by exact_mod_cast (by omega : j.1 + 1 ≤ r.1 + 1))]
    have hk0 : tridiagKernel (n - 1) r.1 (j.1 + 1) =
        (((n - 1 : ℕ) : ℝ) + 1 - (r.1 : ℝ)) * (j.1 + 1 : ℕ) := by
      dsimp [tridiagKernel]
      rw [max_eq_left (by exact_mod_cast (by omega : j.1 + 1 ≤ r.1)),
        min_eq_right (by exact_mod_cast (by omega : j.1 + 1 ≤ r.1))]
    rw [hk1, hk0]; push_cast; ring

/-- Zero-parameter basic dual vector `z_ξ(0) = -M_{ξ, ξ}⁻¹ q_ξ` on `[a, b]`. -/
noncomputable def plcpZeroDualSub {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < n - 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Fin (b - a + 1) → ℝ :=
  -(tridiagInv (b - a + 1) *ᵥ fun i ↦ (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab hb i))

theorem plcpZeroDualSub_def {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < n - 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    plcpZeroDualSub a b hab hb x₀ =
      -(tridiagInv (b - a + 1) *ᵥ fun i ↦
        (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab hb i)) := rfl

/-- Basic dual subvector `z_ξ(lam) = M_{ξ, ξ}⁻¹ (-q_ξ + lam • e_{k - 1 - a})` on a contiguous
interval `[a, b]` (`a ≤ b`, `b < n - 1`) for primal data `x₀ : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def plcpBasisDualSub {n : ℕ} (a b k : ℕ) (hab : a ≤ b) (hb : b < n - 1) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Fin (b - a + 1) → ℝ :=
  tridiagInv (b - a + 1) *ᵥ fun i ↦
    -(diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab hb i) +
      if a ≤ k - 1 ∧ k - 1 ≤ b ∧ i.1 = k - 1 - a then lam else 0

theorem plcpBasisDualSub_def {n : ℕ} (a b k : ℕ) (hab : a ≤ b) (hb : b < n - 1) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    plcpBasisDualSub a b k hab hb lam x₀ =
      tridiagInv (b - a + 1) *ᵥ fun i ↦
        -(diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab hb i) +
          if a ≤ k - 1 ∧ k - 1 ≤ b ∧ i.1 = k - 1 - a then lam else 0 := rfl

/-- Affine decomposition `z_ξ(lam)_i = z_ξ(0)_i + lam * (M_{ξ, ξ}⁻¹)_{i, k - 1 - a}` when
`a ≤ k - 1` and `k - 1 ≤ b`. -/
theorem plcpBasisDualSub_eq_zero_add {n a b k : ℕ} (hak : a ≤ k - 1) (hkb : k - 1 ≤ b)
    (hb : b < n - 1) (lam : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (i : Fin (b - a + 1)) :
    plcpBasisDualSub a b k (hak.trans hkb) hb lam x₀ i =
      plcpZeroDualSub a b (hak.trans hkb) hb x₀ i +
        lam * tridiagInv (b - a + 1) i ⟨k - 1 - a, by omega⟩ := by
  have hab := hak.trans hkb
  rw [plcpBasisDualSub_def, plcpZeroDualSub_def, Pi.neg_apply, mulVec, dotProduct, mulVec,
    dotProduct]
  have hsplit : ∀ p : Fin (b - a + 1),
      tridiagInv (b - a + 1) i p *
          (-(diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab hb p) +
            if a ≤ k - 1 ∧ k - 1 ≤ b ∧ p.1 = k - 1 - a then lam else 0) =
        -(tridiagInv (b - a + 1) i p * (diffMatrix n *ᵥ x₀.ofLp) (plcpContigEmb a b hab hb p)) +
          if p = ⟨k - 1 - a, by omega⟩ then lam * tridiagInv (b - a + 1) i p else 0 := fun p ↦ by
    simp only [hak, hkb, true_and]
    by_cases hp : p = ⟨k - 1 - a, by omega⟩
    · subst hp; simp; ring
    · have hp_val : p.1 ≠ k - 1 - a := fun h ↦ hp (Fin.ext h)
      rw [ite_eq_right hp_val, ite_eq_right hp]; ring
  simp only [hsplit, sum_add_distrib, sum_neg_distrib, sum_ite_eq', mem_univ, ↓reduceIte]

/-- Full dual vector `z(lam) : Fin (n - 1) → ℝ` obtained by extending `plcpBasisDualSub` by `0`
outside the contiguous basis `[a, b]`. -/
noncomputable def plcpBasisDual {n : ℕ} (a b k : ℕ) (hab : a ≤ b) (hb : b < n - 1) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Fin (n - 1) → ℝ :=
  fun j ↦
    if _hj : a ≤ j.1 ∧ j.1 ≤ b then plcpBasisDualSub a b k hab hb lam x₀ ⟨j.1 - a, by omega⟩ else 0

theorem plcpBasisDual_def {n : ℕ} (a b k : ℕ) (hab : a ≤ b) (hb : b < n - 1) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    plcpBasisDual a b k hab hb lam x₀ = fun j ↦
      if _hj : a ≤ j.1 ∧ j.1 ≤ b then plcpBasisDualSub a b k hab hb lam x₀ ⟨j.1 - a, by omega⟩
      else 0 := rfl

@[simp, grind =]
theorem plcpBasisDual_apply {n : ℕ} (a b k : ℕ) (hab : a ≤ b) (hb : b < n - 1) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (j : Fin (n - 1)) :
    plcpBasisDual a b k hab hb lam x₀ j =
      if _hj : a ≤ j.1 ∧ j.1 ≤ b then plcpBasisDualSub a b k hab hb lam x₀ ⟨j.1 - a, by omega⟩
      else 0 := rfl

/-- Basic slack vanishing `w_j(lam) = 0` for every index `j` inside a contiguous basis `[a, b]`
containing `k - 1`. -/
theorem plcpSlack_plcpBasisDual_of_mem {n a b k : ℕ}
    (hak : a ≤ k - 1) (hkb : k - 1 ≤ b) (hb : b < n - 1) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {j : Fin (n - 1)} (hj : a ≤ j.1 ∧ j.1 ≤ b) :
    (plcpMatrix n *ᵥ plcpBasisDual a b k (hak.trans hkb) hb lam x₀ +
      (diffMatrix n *ᵥ x₀.ofLp -
        lam • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))) j = 0 := by
  have hab := hak.trans hkb
  set zSub := plcpBasisDualSub a b k hab hb lam x₀
  set i : Fin (b - a + 1) := ⟨j.1 - a, by omega⟩
  have hj_emb : plcpContigEmb a b hab hb i = j := by ext; dsimp [i]; omega
  have hmv : (plcpMatrix n *ᵥ plcpBasisDual a b k hab hb lam x₀) j =
      ((plcpMatrix n).submatrix (plcpContigEmb a b hab hb)
        (plcpContigEmb a b hab hb) *ᵥ zSub) i := by
    rw [plcpMatrix_mulVec_apply, mulVec, dotProduct]
    have hsub_mv : ∑ p : Fin (b - a + 1),
        (plcpMatrix n).submatrix (plcpContigEmb a b hab hb)
          (plcpContigEmb a b hab hb) i p * zSub p =
        2 * zSub i - (if _ : 0 < i.1 then zSub ⟨i.1 - 1, by omega⟩ else 0) -
          if hi1 : i.1 + 1 < b - a + 1 then zSub ⟨i.1 + 1, hi1⟩ else 0 := by
      let e : Fin (b - a + 1) ≃ Fin (b - a + 1 + 1 - 1) :=
        finCongr (Nat.add_sub_cancel (b - a + 1) 1).symm
      have heq : ∑ p : Fin (b - a + 1),
          (plcpMatrix n).submatrix (plcpContigEmb a b hab hb) (plcpContigEmb a b hab hb) i p *
            zSub p = (plcpMatrix (b - a + 1 + 1) *ᵥ (zSub ∘ e.symm)) (e i) := by
        rw [mulVec, dotProduct, ← e.sum_comp]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [Matrix.submatrix_apply, plcpMatrix_apply, plcpMatrix_apply]
        have heq1 : (plcpContigEmb a b hab hb i = plcpContigEmb a b hab hb p) ↔ i = p :=
          (plcpContigEmb_injective hab hb).eq_iff
        have hadj : ((a + i.1) + 1 = a + p.1 ∨ (a + p.1) + 1 = a + i.1) ↔
            (i.1 + 1 = p.1 ∨ p.1 + 1 = i.1) := by omega
        simp [plcpContigEmb_val, heq1, hadj, e]
      rw [heq, plcpMatrix_mulVec_apply]
      have hl : (if _ : 0 < (e i).1 then (zSub ∘ e.symm) ⟨(e i).1 - 1, by omega⟩ else 0) =
          if _ : 0 < i.1 then zSub ⟨i.1 - 1, by omega⟩ else 0 := by
        by_cases hi0 : 0 < i.1
        · rw [dite_eq_left (by simpa [e] using hi0), dite_eq_left hi0]; simp [e]
        · rw [dite_eq_right (by simpa [e] using hi0), dite_eq_right hi0]
      have hr : (if hi1' : (e i).1 + 1 < b - a + 1 + 1 - 1 then (zSub ∘ e.symm) ⟨(e i).1 + 1, hi1'⟩
            else 0) = if hi1 : i.1 + 1 < b - a + 1 then zSub ⟨i.1 + 1, hi1⟩ else 0 := by
        by_cases hi1 : i.1 + 1 < b - a + 1
        · rw [dite_eq_left (by simp [e]; omega), dite_eq_left hi1]; simp [e]
        · rw [dite_eq_right (by simp [e]; omega), dite_eq_right hi1]
      have hc : (zSub ∘ e.symm) (e i) = zSub i := by simp [e]
      rw [hc, hl, hr]
    have hleft_eq : (if _ : 0 < j.1 then plcpBasisDual a b k hab hb lam x₀ ⟨j.1 - 1, by omega⟩
          else 0) = if _ : 0 < i.1 then zSub ⟨i.1 - 1, by omega⟩ else 0 := by
      by_cases hi0 : 0 < i.1
      · have hj0 : 0 < j.1 := by dsimp [i] at hi0; omega
        have hmem0 : a ≤ j.1 - 1 ∧ j.1 - 1 ≤ b := by dsimp [i] at hi0; omega
        rw [dite_eq_left hj0, plcpBasisDual_apply, dite_eq_left hmem0, dite_eq_left hi0]
        congr 1; ext; dsimp [i]; omega
      · rw [dite_eq_right hi0]; split_ifs with hj0
        · rw [plcpBasisDual_apply, dite_eq_right (by dsimp [i] at hi0 ⊢; omega)]
        · rfl
    have hright_eq : (if hi1' : j.1 + 1 < n - 1 then
          plcpBasisDual a b k hab hb lam x₀ ⟨j.1 + 1, hi1'⟩ else 0) =
        if hi1 : i.1 + 1 < b - a + 1 then zSub ⟨i.1 + 1, hi1⟩ else 0 := by
      by_cases hi1 : i.1 + 1 < b - a + 1
      · have hj1 : j.1 + 1 < n - 1 := by dsimp [i] at hi1; omega
        have hmem1 : a ≤ j.1 + 1 ∧ j.1 + 1 ≤ b := by dsimp [i] at hi1; omega
        rw [dite_eq_left hj1, plcpBasisDual_apply, dite_eq_left hmem1, dite_eq_left hi1]
        congr 1; ext; dsimp [i]; omega
      · rw [dite_eq_right hi1]; split_ifs with hj1
        · rw [plcpBasisDual_apply, dite_eq_right (by dsimp [i] at hi1 ⊢; omega)]
        · rfl
    rw [hsub_mv, plcpBasisDual_apply, dite_eq_left hj, hleft_eq, hright_eq]
  have hsolve : ((plcpMatrix n).submatrix (plcpContigEmb a b hab hb) (plcpContigEmb a b hab hb) *ᵥ
      zSub) i = -(diffMatrix n *ᵥ x₀.ofLp) j + if j = ⟨k - 1, by omega⟩ then lam else 0 := by
    dsimp only [zSub, plcpBasisDualSub]
    rw [mulVec_mulVec, submatrix_plcpMatrix_mul_tridiagInv hab hb, one_mulVec, hj_emb]
    simp only [hak, hkb, true_and]
    congr 1
    by_cases hjk : j = ⟨k - 1, by omega⟩
    · have hi_eq : i.1 = k - 1 - a := by have := congrArg Fin.val hjk; dsimp [i] at this ⊢; omega
      rw [ite_eq_left hi_eq, ite_eq_left hjk]
    · have hne : i.1 ≠ k - 1 - a := fun h ↦ hjk (by ext; dsimp [i] at h ⊢; omega)
      rw [ite_eq_right hne, ite_eq_right hjk]
  change (plcpMatrix n *ᵥ plcpBasisDual a b k hab hb lam x₀) j +
    ((diffMatrix n *ᵥ x₀.ofLp) j -
      lam * (Pi.single ⟨k - 1, by omega⟩ (1 : ℝ) : Fin (n - 1) → ℝ) j) = 0
  rw [hmv, hsolve]
  by_cases hjk : j = ⟨k - 1, by omega⟩
  · have hsingle : (Pi.single ⟨k - 1, by omega⟩ (1 : ℝ) : Fin (n - 1) → ℝ) j = 1 := by
      rw [← hjk, Pi.single_eq_same]
    rw [ite_eq_left hjk, hsingle]; ring
  · rw [ite_eq_right hjk, Pi.single_eq_of_ne hjk]; ring

/-- Non-basic slack formula `w_j(lam)` for any index `j` outside a contiguous basis `[a, b]`
containing `k - 1`: `q_j - z_a(lam)` at `j = a - 1`, `q_j - z_b(lam)` at `j = b + 1`, and `q_j`
everywhere else outside `[a, b]`. -/
theorem plcpSlack_plcpBasisDual_of_notMem {n a b k : ℕ}
    (hak : a ≤ k - 1) (hkb : k - 1 ≤ b) (hb : b < n - 1) (lam : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) {j : Fin (n - 1)} (hj : ¬ (a ≤ j.1 ∧ j.1 ≤ b)) :
    (plcpMatrix n *ᵥ plcpBasisDual a b k (hak.trans hkb) hb lam x₀ +
      (diffMatrix n *ᵥ x₀.ofLp -
        lam • (Pi.single ⟨k - 1, by omega⟩ 1 : Fin (n - 1) → ℝ))) j =
      (diffMatrix n *ᵥ x₀.ofLp) j -
        if j.1 + 1 = a then
          plcpBasisDualSub a b k (hak.trans hkb) hb lam x₀ (⟨0, by omega⟩ : Fin (b - a + 1))
        else if b + 1 = j.1 then
          plcpBasisDualSub a b k (hak.trans hkb) hb lam x₀ (⟨b - a, by omega⟩ : Fin (b - a + 1))
        else 0 := by
  have hab := hak.trans hkb
  have hjk : j ≠ ⟨k - 1, by omega⟩ := fun h ↦
    hj (by have := congrArg Fin.val h; dsimp at this; omega)
  change (plcpMatrix n *ᵥ plcpBasisDual a b k hab hb lam x₀) j +
    ((diffMatrix n *ᵥ x₀.ofLp) j -
      lam * (Pi.single ⟨k - 1, by omega⟩ (1 : ℝ) : Fin (n - 1) → ℝ) j) = _
  rw [Pi.single_eq_of_ne hjk, mul_zero, sub_zero, plcpMatrix_mulVec_apply, plcpBasisDual_apply,
    dite_eq_right hj, mul_zero]
  by_cases hleft : j.1 + 1 = a
  · have hj1 : j.1 + 1 < n - 1 := by omega
    have hmem1 : a ≤ j.1 + 1 ∧ j.1 + 1 ≤ b := by omega
    rw [ite_eq_left hleft, dite_eq_left hj1, plcpBasisDual_apply, dite_eq_left hmem1]
    have h0 : (if _ : 0 < j.1 then plcpBasisDual a b k hab hb lam x₀ ⟨j.1 - 1, by omega⟩
        else 0) = 0 := by
      split_ifs with hj0
      · rw [plcpBasisDual_apply, dite_eq_right (by dsimp; omega)]
      · rfl
    rw [h0, show (⟨j.1 + 1 - a, by omega⟩ : Fin (b - a + 1)) = ⟨0, by omega⟩ by ext; dsimp; omega]
    ring
  · rw [ite_eq_right hleft]
    by_cases hright : b + 1 = j.1
    · have hj0 : 0 < j.1 := by omega
      have hmem0 : a ≤ j.1 - 1 ∧ j.1 - 1 ≤ b := by omega
      rw [ite_eq_left hright, dite_eq_left hj0, plcpBasisDual_apply, dite_eq_left hmem0]
      have h1 : (if hi1 : j.1 + 1 < n - 1 then plcpBasisDual a b k hab hb lam x₀ ⟨j.1 + 1, hi1⟩
          else 0) = 0 := by
        split_ifs with hj1
        · rw [plcpBasisDual_apply, dite_eq_right (by dsimp; omega)]
        · rfl
      rw [h1, show (⟨j.1 - 1 - a, by omega⟩ : Fin (b - a + 1)) = ⟨b - a, by omega⟩ by
        ext; dsimp; omega]
      ring
    · rw [ite_eq_right hright]
      have h0 : (if _ : 0 < j.1 then plcpBasisDual a b k hab hb lam x₀ ⟨j.1 - 1, by omega⟩
          else 0) = 0 := by
        split_ifs with hj0
        · rw [plcpBasisDual_apply, dite_eq_right (by dsimp; omega)]
        · rfl
      have h1 : (if hi1 : j.1 + 1 < n - 1 then plcpBasisDual a b k hab hb lam x₀ ⟨j.1 + 1, hi1⟩
          else 0) = 0 := by
        split_ifs with hj1
        · rw [plcpBasisDual_apply, dite_eq_right (by dsimp; omega)]
        · rfl
      rw [h0, h1]; ring

end TridiagInverseAndBasis

end Papers.arxiv_2310_07224
