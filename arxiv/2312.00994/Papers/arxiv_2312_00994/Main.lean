module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Bisain, Alan Edelman, and John Urschel,
   "A New Upper Bound For the Growth Factor in Gaussian Elimination with Complete Pivoting",
   arXiv:2312.00994, https://arxiv.org/abs/2312.00994 (DOI: https://doi.org/10.1112/blms.70034).
   Original paper copyright (c) 2023-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2312_00994.AsymptoticBound
public import Papers.arxiv_2312_00994.CompletePivoting

import PaperLib.Analysis.Matrix.SingularValueDet
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Improved Upper Bound for Gaussian Elimination with Complete Pivoting

Main capstone formalization of Bisain–Edelman–Urschel (arXiv:2312.00994), proving both
Wilkinson's classical 1961 growth-factor bound (for `n ≥ 1`) and the improved sub-Wilkinson
exponential bound `g_n(ℝ) ≤ g_n(ℂ) ≤ n ^ (log n / (2 * (2 + (2 - √2) * log 2)) + 91 / 100)`
for all `n : ℕ`, together with a concrete `2 × 2` non-vacuity witness.

## Main declarations

* `exists_orth_split_frobenius_le`: orthogonal Frobenius splitting of `X - Y` into `A + B`
  with `B.rank ≤ Y.rank`, `‖A‖ ≤ ‖X‖`, and `‖B‖ ≤ ‖X - Y‖`.
* `pivotSeq`, `IsCompletelyPivoted.pivotSeq_isWilkinsonOptFeasible`,
  `IsCompletelyPivoted.pivotSeq_improved_ineq`,
  `IsCompletelyPivoted.pivotSeq_isImprovedOptFeasible`,
  `IsCompletelyPivoted.log_pivotSeq_isImprovedLPFeasible`: pivot sequence feasibility for
  Wilkinson's optimization problem, the improved optimization problem, and the improved LP.
* `IsCompletelyPivoted.firstPivot_div_lastPivot_le_improvedOptVal`,
  `IsCompletelyPivoted.firstPivot_div_lastPivot_le_exp_improvedLPVal`: single-matrix pivot
  ratio bounds by the improved optimization and LP values.
* `maxCompletePivotingGrowthFactor_le_wilkinson_exact`,
  `maxCompletePivotingGrowthFactor_le_wilkinson`,
  `maxCompletePivotingGrowthFactor_real_le_wilkinson`: Wilkinson's 1961 bounds.
* `improvedLP_diff_le`, `improvedLPVal_le`: unrestricted objective and optimal-value
  upper bounds for the improved linear program.
* `IsCompletelyPivoted.geGrowthFactor_le`, `maxCompletePivotingGrowthFactor_le`,
  `maxCompletePivotingGrowthFactor_real_le`: improved upper bounds (`thm:main`).
* `growthTwoWitness_nonvacuity`: joint non-vacuity witness at `n = 2`.

## Source correspondence

* `eqn:split`: `exists_orth_split_frobenius_le`.
* `ineq:wilk_const`: `IsCompletelyPivoted.pivotSeq_isWilkinsonOptFeasible`.
* `ineq:nl`: `IsCompletelyPivoted.pivotSeq_improved_ineq`.
* `prog:improvedo`, `prog:lin`: `IsCompletelyPivoted.pivotSeq_isImprovedOptFeasible`,
  `IsCompletelyPivoted.log_pivotSeq_isImprovedLPFeasible`,
  `IsCompletelyPivoted.firstPivot_div_lastPivot_le_improvedOptVal`,
  `IsCompletelyPivoted.firstPivot_div_lastPivot_le_exp_improvedLPVal`.
* `eqn:wilk`: `maxCompletePivotingGrowthFactor_le_wilkinson_exact`,
  `maxCompletePivotingGrowthFactor_le_wilkinson`,
  `maxCompletePivotingGrowthFactor_real_le_wilkinson`.
* `sec:lpbound`: `improvedLP_diff_le`, `improvedLPVal_le`.
* `thm:main`: `IsCompletelyPivoted.geGrowthFactor_le`,
  `maxCompletePivotingGrowthFactor_le`,
  `maxCompletePivotingGrowthFactor_real_le`.
-/

public section

namespace Papers.arxiv_2312_00994

open Matrix

/-! ### Orthogonal Frobenius Splitting (`eqn:split`) -/

section OrthogonalSplitting

private lemma rank_smul_le {m n : ℕ} (c : ℂ) (M : Matrix (Fin m) (Fin n) ℂ) :
    (c • M).rank ≤ M.rank := by
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨c • v, by simp⟩

open scoped Matrix.Norms.Frobenius InnerProductSpace in
/-- Orthogonal Frobenius splitting: for any `X, Y : Matrix (Fin k) (Fin k) ℂ`,
there exist `A, B` with `X - Y = A + B`, `B.rank ≤ Y.rank`, `‖A‖ ≤ ‖X‖`, and `‖B‖ ≤ ‖X - Y‖`
in the Frobenius norm. -/
theorem exists_orth_split_frobenius_le {k : ℕ} (X Y : Matrix (Fin k) (Fin k) ℂ) :
    ∃ (A B : Matrix (Fin k) (Fin k) ℂ),
      X - Y = A + B ∧ B.rank ≤ Y.rank ∧ ‖A‖ ≤ ‖X‖ ∧ ‖B‖ ≤ ‖X - Y‖ := by
  by_cases hY : Y = 0
  · subst hY
    exact ⟨X, 0, by simp, by simp, le_rfl, by simp [norm_nonneg]⟩
  · have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr hY
    have hY_sq : 0 < ‖Y‖ ^ 2 := sq_pos_of_pos hY_pos
    let r : ℝ := RCLike.re ⟪X, Y⟫_ℂ
    let c : ℝ := r / ‖Y‖ ^ 2
    let A : Matrix (Fin k) (Fin k) ℂ := X - (c : ℂ) • Y
    let B : Matrix (Fin k) (Fin k) ℂ := -((1 - c : ℝ) : ℂ) • Y
    refine ⟨A, B, ?_, rank_smul_le _ Y, ?_, ?_⟩
    · dsimp only [A, B]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_sub, Complex.ofReal_one]
      ring
    · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hsub : ‖A‖ ^ 2 = ‖X‖ ^ 2 - 2 * RCLike.re ⟪X, (c : ℂ) • Y⟫_ℂ + ‖(c : ℂ) • Y‖ ^ 2 := by
        simpa [A, sq] using norm_sub_sq (𝕜 := ℂ) X ((c : ℂ) • Y)
      have hre : RCLike.re ⟪X, (c : ℂ) • Y⟫_ℂ = c * r := by
        have hinner : ⟪X, (c : ℂ) • Y⟫_ℂ = (c : ℂ) * ⟪X, Y⟫_ℂ := by
          simp [Matrix.frobenius_inner_def, Finset.mul_sum, mul_assoc]
        rw [hinner, RCLike.re_eq_complex_re]
        simp [r]
      have hsmul : ‖(c : ℂ) • Y‖ ^ 2 = c ^ 2 * ‖Y‖ ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hsub, hre, hsmul]
      have hid : -2 * (c * r) + c ^ 2 * ‖Y‖ ^ 2 = -(r ^ 2 / ‖Y‖ ^ 2) := by
        dsimp only [c]; field_simp [hY_sq.ne']; ring
      have hnn : 0 ≤ r ^ 2 / ‖Y‖ ^ 2 := div_nonneg (sq_nonneg r) hY_sq.le
      linarith
    · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hB : ‖B‖ ^ 2 = (1 - c) ^ 2 * ‖Y‖ ^ 2 := by
        dsimp only [B]
        rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have hXY : ‖X - Y‖ ^ 2 = ‖X‖ ^ 2 - 2 * r + ‖Y‖ ^ 2 := by
        simpa [sq, r] using norm_sub_sq (𝕜 := ℂ) X Y
      have hid : (1 - c) ^ 2 * ‖Y‖ ^ 2 = ‖Y‖ ^ 2 - 2 * r + r ^ 2 / ‖Y‖ ^ 2 := by
        dsimp only [c]; field_simp [hY_sq.ne']; ring
      have hcs : r ^ 2 ≤ ‖X‖ ^ 2 * ‖Y‖ ^ 2 := by
        have h1 : |r| ≤ ‖⟪X, Y⟫_ℂ‖ := by
          simpa [r] using RCLike.abs_re_le_norm ⟪X, Y⟫_ℂ
        have h2 : ‖⟪X, Y⟫_ℂ‖ ≤ ‖X‖ * ‖Y‖ := norm_inner_le_norm X Y
        have h3 : r ^ 2 ≤ (‖X‖ * ‖Y‖) ^ 2 := by
          rw [← sq_abs r]
          exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2
        linarith [show (‖X‖ * ‖Y‖) ^ 2 = ‖X‖ ^ 2 * ‖Y‖ ^ 2 by ring]
      have hdiv : r ^ 2 / ‖Y‖ ^ 2 ≤ ‖X‖ ^ 2 := (div_le_iff₀ hY_sq).mpr hcs
      linarith

end OrthogonalSplitting

/-! ### Pivot Sequence and Optimization Feasibility -/

section PivotSequence

/-- Pivot sequence `k ↦ p_k` of a square matrix over an `RCLike` field, extended by `1` outside
`1 ≤ k ≤ n`. -/
noncomputable def pivotSeq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ n then pivotMag A k h.1 h.2 else 1

theorem pivotSeq_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜) (k : ℕ) :
    pivotSeq A k = if h : 1 ≤ k ∧ k ≤ n then pivotMag A k h.1 h.2 else 1 := by rfl

@[simp, grind =]
theorem pivotSeq_of_mem {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    pivotSeq A k = pivotMag A k hk1 hkn := by
  simp [pivotSeq_def, hk1, hkn]

private lemma prod_pivotSeq_eq_norm_det_geIterate {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hcp : IsCompletelyPivoted A) {k : ℕ} (hk : k ≤ n) :
    ∏ i ∈ Finset.Icc 1 k, pivotSeq A i = ‖(geIterate A k hk).det‖ := by
  rw [hcp.norm_det_geIterate_eq_prod_pivotMag k hk]
  refine Finset.prod_bij
    (fun i hi ↦ (⟨i - 1, by have := Finset.mem_Icc.mp hi; omega⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i hi j hj hij ↦ ?_)
    (fun j _ ↦ ⟨j.val + 1, Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩, by ext; simp⟩)
    (fun i hi ↦ ?_)
  · have hi1 := (Finset.mem_Icc.mp hi).1
    have hj1 := (Finset.mem_Icc.mp hj).1
    have := congrArg Fin.val hij
    dsimp only at this
    omega
  · have ⟨hi1, hik⟩ := Finset.mem_Icc.mp hi
    rw [pivotSeq_of_mem A hi1 (hik.trans hk)]
    congr 1; dsimp only; omega

/-- Every nonsingular completely pivoted complex matrix yields a feasible point of Wilkinson's
optimization problem. -/
theorem IsCompletelyPivoted.pivotSeq_isWilkinsonOptFeasible {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) (hcp : IsCompletelyPivoted A) :
    IsWilkinsonOptFeasible n (pivotSeq A) := by
  rw [isWilkinsonOptFeasible_def]
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    rw [pivotSeq_of_mem A hk1 hkn]
    exact hcp.pivotMag_pos hdet k hk1 hkn
  · have ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    rw [prod_pivotSeq_eq_norm_det_geIterate hcp hkn, pivotSeq_of_mem A hk1 hkn]
    exact norm_det_le_rpow_mul_pow_of_norm_apply_le (pivotMag_nonneg A k hk1 hkn) fun i j ↦
      (norm_apply_le_maxEntryNorm (geIterate A k hkn) i j).trans
        (hcp.pivotMag_eq_maxEntryNorm k hk1 hkn).symm.le

/-- Low-rank Hadamard constraint for pivots of a nonsingular completely pivoted complex matrix. -/
theorem IsCompletelyPivoted.pivotSeq_improved_ineq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdet : A.det ≠ 0) (hcp : IsCompletelyPivoted A) {k : ℕ} (hk : k ∈ Finset.Icc 2 (n - 1))
    {ℓ : ℕ} (hℓ : ℓ ∈ Finset.Icc 1 (min (k - 1) (n - k))) :
    (∏ i ∈ Finset.Icc 1 k, pivotSeq A i) ≤
      (k : ℝ) ^ k * (pivotSeq A (k + ℓ)) ^ (k - ℓ) * (pivotSeq A k + pivotSeq A (k + ℓ)) ^ ℓ /
        (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) := by
  have ⟨hk2, hkn1⟩ := Finset.mem_Icc.mp hk
  have ⟨hℓ1, hℓm⟩ := Finset.mem_Icc.mp hℓ
  have hℓk : ℓ ≤ k - 1 := le_trans hℓm (min_le_left _ _)
  have hℓn : ℓ ≤ n - k := le_trans hℓm (min_le_right _ _)
  have hkl : k + ℓ ≤ n := by omega
  have hkn : k ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  have hkl1 : 1 ≤ k + ℓ := by omega
  have h1 :
      IsUnit (_root_.Papers.arxiv_2312_00994.leadingBlock A (n - (k + ℓ))
        (Nat.sub_le n (k + ℓ))).det :=
    hcp.leadingBlock_det_isUnit (k + ℓ) hkl1 hkl
  have h2 :
      IsUnit (_root_.Papers.arxiv_2312_00994.leadingBlock A (n - k) (Nat.sub_le n k)).det :=
    hcp.leadingBlock_det_isUnit k hk1 hkn
  have hschur := geIterate_eq_schurComplement_geIterate A (k := k) (ℓ := ℓ) hkl h1 h2
  set N := geIterate A (k + ℓ) hkl
  set N₁₁ := _root_.Papers.arxiv_2312_00994.leadingBlock N ℓ (Nat.le_add_left ℓ k)
  set N₁₂ := N.submatrix (leadingIdx (Nat.le_add_left ℓ k)) (trailingIdx (Nat.le_add_right k ℓ))
  set N₂₁ := N.submatrix (trailingIdx (Nat.le_add_right k ℓ)) (leadingIdx (Nat.le_add_left ℓ k))
  set N₂₂ := N.submatrix (trailingIdx (Nat.le_add_right k ℓ)) (trailingIdx (Nat.le_add_right k ℓ))
  set X : Matrix (Fin k) (Fin k) ℂ := N₂₂
  set Y : Matrix (Fin k) (Fin k) ℂ := N₂₁ * N₁₁⁻¹ * N₁₂
  open scoped Matrix.Norms.Frobenius in
  have hX_norm : ‖X‖ ≤ (k : ℝ) * pivotSeq A (k + ℓ) := by
    rw [pivotSeq_of_mem A hkl1 hkl, hcp.pivotMag_eq_maxEntryNorm (k + ℓ) hkl1 hkl]
    exact (frobenius_norm_le_mul_maxEntryNorm X).trans
      (mul_le_mul_of_nonneg_left (maxEntryNorm_submatrix_le N _ _) (Nat.cast_nonneg k))
  open scoped Matrix.Norms.Frobenius in
  have hXY_norm : ‖X - Y‖ ≤ (k : ℝ) * pivotSeq A k := by
    rw [← hschur, pivotSeq_of_mem A hk1 hkn, hcp.pivotMag_eq_maxEntryNorm k hk1 hkn]
    exact frobenius_norm_le_mul_maxEntryNorm (geIterate A k hkn)
  have hY_rank : Y.rank ≤ ℓ := by
    have hmul : Y = N₂₁ * (N₁₁⁻¹ * N₁₂) := Matrix.mul_assoc N₂₁ N₁₁⁻¹ N₁₂
    rw [hmul]
    exact (Matrix.rank_mul_le_left N₂₁ (N₁₁⁻¹ * N₁₂)).trans (Matrix.rank_le_width N₂₁)
  obtain ⟨A₁, B₁, hsplit, hB₁_rank, hA₁_norm, hB₁_norm⟩ := exists_orth_split_frobenius_le X Y
  have hpkl_pos : 0 < pivotSeq A (k + ℓ) := by
    rw [pivotSeq_of_mem A hkl1 hkl]
    exact hcp.pivotMag_pos hdet (k + ℓ) hkl1 hkl
  let s : ℝ := (pivotSeq A (k + ℓ))⁻¹
  let A' : Matrix (Fin k) (Fin k) ℂ := (s : ℂ) • A₁
  let B' : Matrix (Fin k) (Fin k) ℂ := (s : ℂ) • B₁
  have hs_pos : 0 < s := inv_pos.mpr hpkl_pos
  open scoped Matrix.Norms.Frobenius in
  have hA'_norm : ‖A'‖ ≤ (k : ℝ) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    calc s * ‖A₁‖ ≤ s * ((k : ℝ) * pivotSeq A (k + ℓ)) :=
          mul_le_mul_of_nonneg_left (hA₁_norm.trans hX_norm) hs_pos.le
      _ = (k : ℝ) := by dsimp only [s]; field_simp [hpkl_pos.ne']
  open scoped Matrix.Norms.Frobenius in
  have hB'_norm : ‖B'‖ ≤ (pivotSeq A k / pivotSeq A (k + ℓ)) * (k : ℝ) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    calc s * ‖B₁‖ ≤ s * ((k : ℝ) * pivotSeq A k) :=
          mul_le_mul_of_nonneg_left (hB₁_norm.trans hXY_norm) hs_pos.le
      _ = (pivotSeq A k / pivotSeq A (k + ℓ)) * (k : ℝ) := by dsimp only [s]; ring
  have hB'_rank : B'.rank ≤ ℓ := ((rank_smul_le (s : ℂ) B₁).trans hB₁_rank).trans hY_rank
  have hhad := norm_det_add_le_of_frobenius_norm_le_of_rank_le (n := k) (ℓ := ℓ)
    (C := pivotSeq A k / pivotSeq A (k + ℓ)) (by omega) hA'_norm hB'_norm hB'_rank
  have hdet_eq : ‖(A' + B').det‖ = s ^ k * ∏ i ∈ Finset.Icc 1 k, pivotSeq A i := by
    have hsum : A' + B' = (s : ℂ) • geIterate A k hkn := by
      dsimp only [A', B']
      rw [← smul_add, ← hsplit, ← hschur]
    rw [hsum, Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le, prod_pivotSeq_eq_norm_det_geIterate hcp hkn]
  rw [hdet_eq] at hhad
  have hpkl_pow_pos : 0 < (pivotSeq A (k + ℓ)) ^ k := pow_pos hpkl_pos k
  have hmul := mul_le_mul_of_nonneg_left hhad hpkl_pow_pos.le
  have hlhs : (pivotSeq A (k + ℓ)) ^ k * (s ^ k * ∏ i ∈ Finset.Icc 1 k, pivotSeq A i) =
      ∏ i ∈ Finset.Icc 1 k, pivotSeq A i := by
    rw [← mul_assoc, ← mul_pow]
    have hs1 : pivotSeq A (k + ℓ) * s = 1 := mul_inv_cancel₀ hpkl_pos.ne'
    rw [hs1, one_pow, one_mul]
  have hrhs :
      (pivotSeq A (k + ℓ)) ^ k *
        ((k : ℝ) ^ k /
          (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) *
          (1 + pivotSeq A k / pivotSeq A (k + ℓ)) ^ ℓ) =
        (k : ℝ) ^ k * (pivotSeq A (k + ℓ)) ^ (k - ℓ) *
          (pivotSeq A k + pivotSeq A (k + ℓ)) ^ ℓ /
          (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) := by
    have hk_split : (pivotSeq A (k + ℓ)) ^ k =
        (pivotSeq A (k + ℓ)) ^ (k - ℓ) * (pivotSeq A (k + ℓ)) ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : ℓ ≤ k)]
    have hcomb : (pivotSeq A (k + ℓ)) ^ ℓ * (1 + pivotSeq A k / pivotSeq A (k + ℓ)) ^ ℓ =
        (pivotSeq A k + pivotSeq A (k + ℓ)) ^ ℓ := by
      rw [← mul_pow]
      congr 1
      field_simp [hpkl_pos.ne']; ring
    rw [hk_split]
    calc (pivotSeq A (k + ℓ)) ^ (k - ℓ) * (pivotSeq A (k + ℓ)) ^ ℓ *
          ((k : ℝ) ^ k /
            (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) *
            (1 + pivotSeq A k / pivotSeq A (k + ℓ)) ^ ℓ)
        = (k : ℝ) ^ k * (pivotSeq A (k + ℓ)) ^ (k - ℓ) *
            ((pivotSeq A (k + ℓ)) ^ ℓ * (1 + pivotSeq A k / pivotSeq A (k + ℓ)) ^ ℓ) /
            (((k - ℓ : ℕ) : ℝ) ^ (((k - ℓ : ℕ) : ℝ) / 2) * (ℓ : ℝ) ^ ((ℓ : ℝ) / 2)) := by ring
      _ = _ := by rw [hcomb]
  linarith

/-- Every nonsingular completely pivoted complex matrix yields a feasible point of the improved
optimization problem. -/
theorem IsCompletelyPivoted.pivotSeq_isImprovedOptFeasible {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) (hcp : IsCompletelyPivoted A) :
    IsImprovedOptFeasible n (pivotSeq A) := by
  rw [isImprovedOptFeasible_def]
  exact ⟨hcp.pivotSeq_isWilkinsonOptFeasible hdet,
    fun _ hk _ hℓ ↦ hcp.pivotSeq_improved_ineq hdet hk hℓ⟩

/-- Taking logarithms of the pivot sequence of a nonsingular completely pivoted complex matrix
yields a feasible point of the improved linear program. -/
theorem IsCompletelyPivoted.log_pivotSeq_isImprovedLPFeasible {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) (hcp : IsCompletelyPivoted A) :
    IsImprovedLPFeasible n (fun k ↦ Real.log (pivotSeq A k)) :=
  isImprovedLPFeasible_log_of_isImprovedOptFeasible (hcp.pivotSeq_isImprovedOptFeasible hdet)

/-- The pivot ratio `p_1 / p_n` of a nonsingular completely pivoted complex matrix is bounded above
by `improvedOptVal n`. -/
theorem IsCompletelyPivoted.firstPivot_div_lastPivot_le_improvedOptVal {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) (hcp : IsCompletelyPivoted A) :
    pivotMag A 1 le_rfl hn / pivotMag A n hn le_rfl ≤ improvedOptVal n := by
  rw [improvedOptVal_def]
  exact le_csSup (bddAbove_improvedOpt_objectives hn)
    ⟨pivotSeq A, hcp.pivotSeq_isImprovedOptFeasible hdet, by
      rw [pivotSeq_of_mem A le_rfl hn, pivotSeq_of_mem A hn le_rfl]⟩

/-- The pivot ratio `p_1 / p_n` of a nonsingular completely pivoted complex matrix is bounded above
by `exp (improvedLPVal n)`. -/
theorem IsCompletelyPivoted.firstPivot_div_lastPivot_le_exp_improvedLPVal {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) (hcp : IsCompletelyPivoted A) :
    pivotMag A 1 le_rfl hn / pivotMag A n hn le_rfl ≤ Real.exp (improvedLPVal n) :=
  (hcp.firstPivot_div_lastPivot_le_improvedOptVal hn hdet).trans (improvedOptVal_mem_Icc hn).2

end PivotSequence

/-! ### Wilkinson's 1961 Bound -/

section WilkinsonBound

private lemma wilkinsonLPBound_mono {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    wilkinsonLPBound r ≤ wilkinsonLPBound n := by
  rw [wilkinsonLPBound_def, wilkinsonLPBound_def]
  have hlog : Real.log r ≤ Real.log n := Real.log_le_log (by positivity) (by exact_mod_cast hrn)
  have hsum : ∑ k ∈ Finset.Icc 2 r, Real.log k / ((k : ℝ) - 1) ≤
      ∑ k ∈ Finset.Icc 2 n, Real.log k / ((k : ℝ) - 1) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hrn) ?_
    intro k hk _
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
    have hden : 0 ≤ (k : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2]
    exact div_nonneg hlogk hden
  linarith

/-- Wilkinson's 1961 exact complete-pivoting growth bound:
`g_n(ℂ) ≤ √n * (∏_{k=2}^n k^(1 / (k - 1)))^(1 / 2)` for `n ≥ 1`. -/
theorem maxCompletePivotingGrowthFactor_le_wilkinson_exact {n : ℕ} (hn : 1 ≤ n) :
    maxCompletePivotingGrowthFactor ℂ n ≤
      Real.sqrt n * (∏ k ∈ Finset.Icc 2 n, (k : ℝ) ^ (1 / ((k : ℝ) - 1))) ^ ((1 : ℝ) / 2) := by
  rw [← exp_wilkinsonLPBound_eq hn]
  refine maxCompletePivotingGrowthFactor_le_of_firstPivot_le ℂ hn fun r hr1 hrn B hBdet hBcp ↦ ?_
  have hp1_pos : 0 < pivotMag B 1 le_rfl hr1 := hBcp.pivotMag_pos hBdet 1 le_rfl hr1
  have hpr_pos : 0 < pivotMag B r hr1 le_rfl := hBcp.pivotMag_pos hBdet r hr1 le_rfl
  have hfeas := isWilkinsonLPFeasible_log_of_isWilkinsonOptFeasible
    (hBcp.pivotSeq_isWilkinsonOptFeasible hBdet)
  have hdiff : Real.log (pivotMag B 1 le_rfl hr1) - Real.log (pivotMag B r hr1 le_rfl) ≤
      wilkinsonLPBound n := by
    have h1 := wilkinson_lp_le hr1 hfeas
    rw [pivotSeq_of_mem B le_rfl hr1, pivotSeq_of_mem B hr1 le_rfl] at h1
    exact h1.trans (wilkinsonLPBound_mono hr1 hrn)
  rw [← Real.exp_log (div_pos hp1_pos hpr_pos), Real.log_div hp1_pos.ne' hpr_pos.ne']
  exact Real.exp_le_exp.mpr hdiff

/-- Wilkinson's 1961 growth bound: `g_n(ℂ) ≤ 2 * √n * n^(log n / 4)` for `n ≥ 1`. -/
theorem maxCompletePivotingGrowthFactor_le_wilkinson {n : ℕ} (hn : 1 ≤ n) :
    maxCompletePivotingGrowthFactor ℂ n ≤ 2 * Real.sqrt n * (n : ℝ) ^ (Real.log n / 4) :=
  (maxCompletePivotingGrowthFactor_le_wilkinson_exact hn).trans
    (by rw [← exp_wilkinsonLPBound_eq hn]; exact exp_wilkinsonLPBound_le hn)

/-- Real corollary of Wilkinson's 1961 growth bound:
`g_n(ℝ) ≤ 2 * √n * n^(log n / 4)` for `n ≥ 1`. -/
theorem maxCompletePivotingGrowthFactor_real_le_wilkinson {n : ℕ} (hn : 1 ≤ n) :
    maxCompletePivotingGrowthFactor ℝ n ≤ 2 * Real.sqrt n * (n : ℝ) ^ (Real.log n / 4) :=
  (maxCompletePivotingGrowthFactor_real_le_complex n).trans
    (maxCompletePivotingGrowthFactor_le_wilkinson hn)

end WilkinsonBound

/-! ### Unrestricted Objective Bound for the Improved Linear Program -/

section UnrestrictedLPBound

private lemma wilkinson_prefix_telescoping {n : ℕ} {q : ℕ → ℝ}
    (hq : IsWilkinsonLPFeasible n q) {k ℓ : ℕ} (hk : 1 ≤ k) (hkl : k + ℓ ≤ n) :
    (∑ i ∈ Finset.Icc 1 k, q i) / (k : ℝ) - q (k + ℓ) ≤
      (1 / 2) * (Real.log (k + ℓ : ℕ) +
        ∑ m ∈ Finset.Icc (k + 1) (k + ℓ), Real.log m / ((m : ℝ) - 1)) := by
  have havg : ∀ j : ℕ, k + j ≤ n →
      (∑ i ∈ Finset.Icc 1 k, q i) / (k : ℝ) -
          (∑ i ∈ Finset.Icc 1 (k + j), q i) / ((k + j : ℕ) : ℝ) ≤
        (1 / 2) * ∑ m ∈ Finset.Icc (k + 1) (k + j), Real.log m / ((m : ℝ) - 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hkj
      have hprev := ih (by omega)
      set m := k + j + 1
      have hm2 : 2 ≤ m := by omega
      have hm_pos : (0 : ℝ) < m := by positivity
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm2]
      have hstep_sum : ∑ i ∈ Finset.Icc 1 m, q i = (∑ i ∈ Finset.Icc 1 (k + j), q i) + q m := by
        have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (k + j)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
      have hstep_rhs : ∑ r ∈ Finset.Icc (k + 1) m, Real.log r / ((r : ℝ) - 1) =
          (∑ r ∈ Finset.Icc (k + 1) (k + j), Real.log r / ((r : ℝ) - 1)) +
            Real.log m / ((m : ℝ) - 1) := by
        have hIcc : Finset.Icc (k + 1) m = insert m (Finset.Icc (k + 1) (k + j)) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
      have hwm := (isWilkinsonLPFeasible_def n q).mp hq m (Finset.mem_Icc.mpr ⟨by omega, hkj⟩)
      have hkj_cast : ((k + j : ℕ) : ℝ) = (m : ℝ) - 1 := by
        dsimp only [m]; push_cast; ring
      have hdiff_id :
          (∑ i ∈ Finset.Icc 1 (k + j), q i) / ((k + j : ℕ) : ℝ) -
            (∑ i ∈ Finset.Icc 1 m, q i) / (m : ℝ) =
          ((∑ i ∈ Finset.Icc 1 m, q i) - (m : ℝ) * q m) / ((m : ℝ) * ((m : ℝ) - 1)) := by
        rw [hstep_sum, hkj_cast]
        field_simp [hm_pos.ne', hm1_pos.ne']
        ring
      have hstep_le :
          (∑ i ∈ Finset.Icc 1 (k + j), q i) / ((k + j : ℕ) : ℝ) -
            (∑ i ∈ Finset.Icc 1 m, q i) / (m : ℝ) ≤
          (1 / 2) * (Real.log m / ((m : ℝ) - 1)) := by
        rw [hdiff_id]
        have hsub : (∑ i ∈ Finset.Icc 1 m, q i) - (m : ℝ) * q m ≤ (m : ℝ) / 2 * Real.log m := by
          linarith
        calc ((∑ i ∈ Finset.Icc 1 m, q i) - (m : ℝ) * q m) / ((m : ℝ) * ((m : ℝ) - 1))
            ≤ ((m : ℝ) / 2 * Real.log m) / ((m : ℝ) * ((m : ℝ) - 1)) :=
              div_le_div_of_nonneg_right hsub (mul_pos hm_pos hm1_pos).le
          _ = (1 / 2) * (Real.log m / ((m : ℝ) - 1)) := by
              field_simp [hm_pos.ne', hm1_pos.ne']
      change (∑ i ∈ Finset.Icc 1 k, q i) / (k : ℝ) -
          (∑ i ∈ Finset.Icc 1 m, q i) / (m : ℝ) ≤
        (1 / 2) * ∑ r ∈ Finset.Icc (k + 1) m, Real.log r / ((r : ℝ) - 1)
      rw [hstep_rhs]
      linarith
  have h1 := havg ℓ hkl
  have hkl_pos : (0 : ℝ) < (k + ℓ : ℕ) := by positivity
  have hw := (isWilkinsonLPFeasible_def n q).mp hq (k + ℓ) (Finset.mem_Icc.mpr ⟨by omega, hkl⟩)
  have hlast : (∑ i ∈ Finset.Icc 1 (k + ℓ), q i) / ((k + ℓ : ℕ) : ℝ) - q (k + ℓ) ≤
      Real.log (k + ℓ : ℕ) / 2 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hkl_pos]
    linarith
  linarith

private lemma strict_long_range_slack_bound {k ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k - 1) :
    ((k - ℓ : ℕ) : ℝ) / 2 *
        (Real.log (k + ℓ : ℕ) + ∑ m ∈ Finset.Icc (k + 1) (k + ℓ), Real.log m / ((m : ℝ) - 1)) <
      (k : ℝ) / 2 * Real.log ((11 : ℝ) / 4 * k) := by
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by positivity
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hkl_pos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < k - ℓ by omega)
  have hadd_pos : (0 : ℝ) < (k + ℓ : ℕ) := by positivity
  have hsum_le : ∑ m ∈ Finset.Icc (k + 1) (k + ℓ), Real.log m / ((m : ℝ) - 1) ≤
      (ℓ : ℝ) * (Real.log (k + ℓ : ℕ) / (k : ℝ)) := by
    have hterm : ∀ m ∈ Finset.Icc (k + 1) (k + ℓ),
        Real.log m / ((m : ℝ) - 1) ≤ Real.log (k + ℓ : ℕ) / (k : ℝ) := by
      intro m hm
      have ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hlog_le : Real.log m ≤ Real.log (k + ℓ : ℕ) :=
        Real.log_le_log hm_pos (by exact_mod_cast hm2)
      have hlog_nn : 0 ≤ Real.log (k + ℓ : ℕ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ k + ℓ by omega))
      have hden_le : (k : ℝ) ≤ (m : ℝ) - 1 := by
        linarith [show (k + 1 : ℝ) ≤ m by exact_mod_cast hm1]
      exact div_le_div₀ hlog_nn hlog_le hk_pos hden_le
    calc ∑ m ∈ Finset.Icc (k + 1) (k + ℓ), Real.log m / ((m : ℝ) - 1)
        ≤ ∑ _m ∈ Finset.Icc (k + 1) (k + ℓ), Real.log (k + ℓ : ℕ) / (k : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (ℓ : ℝ) * (Real.log (k + ℓ : ℕ) / (k : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, show k + ℓ + 1 - (k + 1) = ℓ by omega, nsmul_eq_mul]
  have hlog_split : Real.log (k + ℓ : ℕ) = Real.log k + Real.log (((k + ℓ : ℕ) : ℝ) / (k : ℝ)) := by
    rw [Real.log_div hadd_pos.ne' hk_pos.ne']; ring
  have hlog_ratio_lt : Real.log (((k + ℓ : ℕ) : ℝ) / (k : ℝ)) < Real.log (11 / 4) := by
    refine Real.log_lt_log (div_pos hadd_pos hk_pos) ?_
    rw [div_lt_iff₀ hk_pos]
    have hlt : (k + ℓ : ℝ) < 2 * k := by exact_mod_cast (show k + ℓ < 2 * k by omega)
    push_cast; linarith
  have hlog_ratio_nn : 0 ≤ Real.log (((k + ℓ : ℕ) : ℝ) / (k : ℝ)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div hk_pos]; exact_mod_cast (show k ≤ k + ℓ by omega)
  have hlog_k_nn : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
  have hprod_lt : ((k - ℓ : ℕ) : ℝ) * ((k + ℓ : ℕ) : ℝ) < (k : ℝ) ^ 2 := by
    have h1 : ((k - ℓ : ℕ) : ℝ) = (k : ℝ) - (ℓ : ℝ) := Nat.cast_sub (by omega)
    have h2 : ((k + ℓ : ℕ) : ℝ) = (k : ℝ) + (ℓ : ℝ) := by push_cast; rfl
    rw [h1, h2]; nlinarith
  have hfac_lt : ((k - ℓ : ℕ) : ℝ) * (1 + (ℓ : ℝ) / (k : ℝ)) < (k : ℝ) := by
    have heq : ((k - ℓ : ℕ) : ℝ) * (1 + (ℓ : ℝ) / (k : ℝ)) =
        ((k - ℓ : ℕ) : ℝ) * ((k + ℓ : ℕ) : ℝ) / (k : ℝ) := by
      push_cast; field_simp [hk_pos.ne']
    rw [heq, div_lt_iff₀ hk_pos]; nlinarith
  have hlog_114_eq : Real.log ((11 : ℝ) / 4 * k) = Real.log (11 / 4) + Real.log k :=
    Real.log_mul (by norm_num) hk_pos.ne'
  have h1 : Real.log (k + ℓ : ℕ) +
      ∑ m ∈ Finset.Icc (k + 1) (k + ℓ), Real.log m / ((m : ℝ) - 1) ≤
      (1 + (ℓ : ℝ) / (k : ℝ)) * Real.log (k + ℓ : ℕ) := by
    have : Real.log (k + ℓ : ℕ) + (ℓ : ℝ) * (Real.log (k + ℓ : ℕ) / (k : ℝ)) =
        (1 + (ℓ : ℝ) / (k : ℝ)) * Real.log (k + ℓ : ℕ) := by ring
    linarith
  have h2 : ((k - ℓ : ℕ) : ℝ) * ((1 + (ℓ : ℝ) / (k : ℝ)) * Real.log (k + ℓ : ℕ)) <
      (k : ℝ) * (Real.log (11 / 4) + Real.log k) := by
    rw [hlog_split]
    have ha : ((k - ℓ : ℕ) : ℝ) * (1 + (ℓ : ℝ) / (k : ℝ)) * Real.log k ≤ (k : ℝ) * Real.log k :=
      mul_le_mul_of_nonneg_right hfac_lt.le hlog_k_nn
    have hb : ((k - ℓ : ℕ) : ℝ) * (1 + (ℓ : ℝ) / (k : ℝ)) *
        Real.log (((k + ℓ : ℕ) : ℝ) / (k : ℝ)) < (k : ℝ) * Real.log (11 / 4) := by
      calc ((k - ℓ : ℕ) : ℝ) * (1 + (ℓ : ℝ) / (k : ℝ)) *
            Real.log (((k + ℓ : ℕ) : ℝ) / (k : ℝ))
          ≤ (k : ℝ) * Real.log (((k + ℓ : ℕ) : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hfac_lt.le hlog_ratio_nn
        _ < (k : ℝ) * Real.log (11 / 4) := mul_lt_mul_of_pos_left hlog_ratio_lt hk_pos
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 hkl_pos.le
  rw [hlog_114_eq]; linarith

private def extFinSeq {n : ℕ} (v : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ n then v ⟨k - 1, by omega⟩ else 0

private lemma isImprovedLPFeasible_extFinSeq_shift_neg {n : ℕ}
    {v : Fin n → ℝ} (hv_nonpos : ∀ i : Fin n, v i ≤ 0)
    (hv_feas : IsImprovedLPFeasible n (extFinSeq v))
    {j : Fin n} (hj0 : j.val ≠ 0) (hvj0 : v j = 0) :
    ∃ ε : ℝ, 0 < ε ∧ IsImprovedLPFeasible n (extFinSeq (Function.update v j (-ε))) := by
  set m := j.val + 1
  have hm2 : 2 ≤ m := by omega
  have hmn : m ≤ n := j.isLt
  have hwilk := ((isImprovedLPFeasible_def n _).mp hv_feas).1
  have hlong := ((isImprovedLPFeasible_def n _).mp hv_feas).2
  have hext_m : extFinSeq v m = 0 := by
    have : (⟨m - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only [m]; omega)
    simp [extFinSeq, show 1 ≤ m by omega, hmn, this, hvj0]
  have hext_nonpos : ∀ i ∈ Finset.Icc 1 n, extFinSeq v i ≤ 0 := by
    intro i hi
    have ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
    simp only [extFinSeq, hi1, hin, and_self, ↓reduceDIte]
    exact hv_nonpos _
  have hslack_W :
      (∑ i ∈ Finset.Icc 1 m, extFinSeq v i) <
        (m : ℝ) / 2 * Real.log m + (m : ℝ) * extFinSeq v m := by
    have hsum_np : ∑ i ∈ Finset.Icc 1 m, extFinSeq v i ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ hext_nonpos i (Finset.Icc_subset_Icc_right hmn hi)
    have hlog_pos : 0 < Real.log m :=
      Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    have hm_pos : (0 : ℝ) < m := by positivity
    rw [hext_m, mul_zero, add_zero]
    linarith [mul_pos (div_pos hm_pos two_pos) hlog_pos]
  have hslack_L1 : ∀ k ∈ Finset.Icc 2 (n - 1), ∀ ℓ ∈ Finset.Icc 1 (min (k - 1) (n - k)),
      k + ℓ = m →
      (∑ i ∈ Finset.Icc 1 k, extFinSeq v i) <
        (k : ℝ) / 2 * Real.log ((11 : ℝ) / 4 * k) +
          ((k - ℓ : ℕ) : ℝ) * extFinSeq v (k + ℓ) + (ℓ : ℝ) * extFinSeq v k := by
    intro k hk ℓ hℓ hklm
    have ⟨hk2, _⟩ := Finset.mem_Icc.mp hk
    have ⟨hℓ1, hℓm⟩ := Finset.mem_Icc.mp hℓ
    have hℓk : ℓ ≤ k - 1 := le_trans hℓm (min_le_left _ _)
    have hkn : k ≤ n := by omega
    have hwk := (isWilkinsonLPFeasible_def n _).mp hwilk k (Finset.mem_Icc.mpr ⟨by omega, hkn⟩)
    have hsum_np : ∑ i ∈ Finset.Icc 1 k, extFinSeq v i ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ hext_nonpos i (Finset.Icc_subset_Icc_right hkn hi)
    have hk_pos : (0 : ℝ) < k := by positivity
    have h1 : (ℓ : ℝ) / (k : ℝ) * (∑ i ∈ Finset.Icc 1 k, extFinSeq v i) ≤
        (ℓ : ℝ) / 2 * Real.log k + (ℓ : ℝ) * extFinSeq v k := by
      have hmul := mul_le_mul_of_nonneg_left hwk (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) / (k : ℝ))
      have hrhs : (ℓ : ℝ) / (k : ℝ) * ((k : ℝ) / 2 * Real.log k + (k : ℝ) * extFinSeq v k) =
          (ℓ : ℝ) / 2 * Real.log k + (ℓ : ℝ) * extFinSeq v k := by
        field_simp [hk_pos.ne']
      linarith
    have h2 : ∑ i ∈ Finset.Icc 1 k, extFinSeq v i ≤
        (ℓ : ℝ) / (k : ℝ) * (∑ i ∈ Finset.Icc 1 k, extFinSeq v i) := by
      have hfrac : (ℓ : ℝ) / (k : ℝ) ≤ 1 := by
        rw [div_le_one hk_pos]; exact_mod_cast (show ℓ ≤ k by omega)
      nlinarith
    have hlog_lt : (ℓ : ℝ) / 2 * Real.log k < (k : ℝ) / 2 * Real.log ((11 : ℝ) / 4 * k) := by
      rw [Real.log_mul (by norm_num) hk_pos.ne']
      have hlog114 : 0 < Real.log ((11 : ℝ) / 4) := Real.log_pos (by norm_num)
      have hlogk : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
      have hℓk_r : (ℓ : ℝ) < k := by exact_mod_cast (show ℓ < k by omega)
      nlinarith
    rw [hklm, hext_m, mul_zero, add_zero]
    linarith
  have hslack_L2 : ∀ ℓ ∈ Finset.Icc 1 (min (m - 1) (n - m)),
      (∑ i ∈ Finset.Icc 1 m, extFinSeq v i) <
        (m : ℝ) / 2 * Real.log ((11 : ℝ) / 4 * m) +
          ((m - ℓ : ℕ) : ℝ) * extFinSeq v (m + ℓ) + (ℓ : ℝ) * extFinSeq v m := by
    intro ℓ hℓ
    have ⟨hℓ1, hℓm⟩ := Finset.mem_Icc.mp hℓ
    have hℓk : ℓ ≤ m - 1 := le_trans hℓm (min_le_left _ _)
    have hℓn : ℓ ≤ n - m := le_trans hℓm (min_le_right _ _)
    have htel := wilkinson_prefix_telescoping hwilk (k := m) (ℓ := ℓ) (by omega) (by omega)
    have hm_pos : (0 : ℝ) < m := by positivity
    have hmℓ_pos : (0 : ℝ) < ((m - ℓ : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m - ℓ by omega)
    have hsum_np : ∑ i ∈ Finset.Icc 1 m, extFinSeq v i ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ hext_nonpos i (Finset.Icc_subset_Icc_right hmn hi)
    have hscaled := mul_le_mul_of_nonneg_left htel hmℓ_pos.le
    have hratio : ((m - ℓ : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]; exact_mod_cast Nat.sub_le m ℓ
    have hsum_le : ∑ i ∈ Finset.Icc 1 m, extFinSeq v i ≤
        ((m - ℓ : ℕ) : ℝ) * ((∑ i ∈ Finset.Icc 1 m, extFinSeq v i) / (m : ℝ)) := by
      rw [mul_div_left_comm]; nlinarith
    have hstrict := strict_long_range_slack_bound (k := m) (ℓ := ℓ) hℓ1 hℓk
    rw [hext_m, mul_zero, add_zero]
    linarith
  let δs : Finset ℝ :=
    {((m : ℝ) / 2 * Real.log m + (m : ℝ) * extFinSeq v m -
        ∑ i ∈ Finset.Icc 1 m, extFinSeq v i) / (m : ℝ)} ∪
    ((Finset.Icc 2 (n - 1)).biUnion fun k ↦
      (Finset.Icc 1 (min (k - 1) (n - k))).image fun ℓ ↦
        if k + ℓ = m then
          ((k : ℝ) / 2 * Real.log ((11 : ℝ) / 4 * k) +
            ((k - ℓ : ℕ) : ℝ) * extFinSeq v (k + ℓ) + (ℓ : ℝ) * extFinSeq v k -
            ∑ i ∈ Finset.Icc 1 k, extFinSeq v i) / (k : ℝ)
        else if k = m then
          ((m : ℝ) / 2 * Real.log ((11 : ℝ) / 4 * m) +
            ((m - ℓ : ℕ) : ℝ) * extFinSeq v (m + ℓ) + (ℓ : ℝ) * extFinSeq v m -
            ∑ i ∈ Finset.Icc 1 m, extFinSeq v i) / (m : ℝ)
        else 1)
  have hδs_ne : δs.Nonempty := ⟨_, Finset.mem_union_left _ (Finset.mem_singleton_self _)⟩
  have hδs_pos : ∀ x ∈ δs, 0 < x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rw [Finset.mem_singleton.mp hx1]
      exact div_pos (by linarith) (by positivity)
    · rcases Finset.mem_biUnion.mp hx2 with ⟨k, hk, hx3⟩
      rcases Finset.mem_image.mp hx3 with ⟨ℓ, hℓ, rfl⟩
      split_ifs with h1 h2
      · have hk_pos : (0 : ℝ) < k := by have := (Finset.mem_Icc.mp hk).1; positivity
        exact div_pos (by linarith [hslack_L1 k hk ℓ hℓ h1]) hk_pos
      · subst h2
        exact div_pos (by linarith [hslack_L2 ℓ hℓ]) (by positivity)
      · exact zero_lt_one
  let ε : ℝ := (δs.min' hδs_ne) / 2
  have hε_pos : 0 < ε := half_pos (hδs_pos _ (Finset.min'_mem δs hδs_ne))
  have hε_le : ∀ x ∈ δs, ε ≤ x := fun x hx ↦ by
    have hm := Finset.min'_le δs x hx
    have hpos := hδs_pos _ (Finset.min'_mem δs hδs_ne)
    dsimp only [ε]; linarith
  let v' : Fin n → ℝ := Function.update v j (-ε)
  have hext_v' : ∀ i : ℕ, extFinSeq v' i = extFinSeq v i - if i = m then ε else 0 := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ n
    · by_cases him : i = m
      · subst him
        have hidx : (⟨m - 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp only [m]; omega)
        simp only [extFinSeq, dite_eq_left hi, hidx, v', Function.update_self, ↓reduceIte, hvj0,
          zero_sub]
      · have hidx : (⟨i - 1, by omega⟩ : Fin n) ≠ j := fun h ↦
          him (by have := congrArg Fin.val h; dsimp only at this; dsimp only [m]; omega)
        simp only [extFinSeq, dite_eq_left hi, v', Function.update_of_ne hidx, him, ↓reduceIte,
          sub_zero]
    · have him : i ≠ m := fun h ↦ hi (h ▸ ⟨by omega, hmn⟩)
      simp only [extFinSeq, dite_eq_right hi, him, ↓reduceIte, sub_zero]
  have hsum_v' : ∀ k : ℕ, ∑ i ∈ Finset.Icc 1 k, extFinSeq v' i =
      (∑ i ∈ Finset.Icc 1 k, extFinSeq v i) - if m ≤ k then ε else 0 := by
    intro k
    simp_rw [hext_v', Finset.sum_sub_distrib]
    congr 1
    by_cases hmk : m ≤ k
    · have hm_mem : m ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, hmk⟩
      rw [Finset.sum_ite_eq' (Finset.Icc 1 k) m (fun _ ↦ ε)]
      simp [hm_mem, hmk]
    · have hm_nmem : m ∉ Finset.Icc 1 k := fun h ↦ hmk (Finset.mem_Icc.mp h).2
      rw [Finset.sum_ite_eq' (Finset.Icc 1 k) m (fun _ ↦ ε)]
      simp [hm_nmem, hmk]
  refine ⟨ε, hε_pos,
    (isImprovedLPFeasible_def n _).mpr ⟨(isWilkinsonLPFeasible_def n _).mpr ?_, ?_⟩⟩
  · intro k hk
    rw [hsum_v' k, hext_v' k]
    by_cases hkm : k = m
    · subst hkm
      have hmem : ((m : ℝ) / 2 * Real.log m + (m : ℝ) * extFinSeq v m -
          ∑ i ∈ Finset.Icc 1 m, extFinSeq v i) / (m : ℝ) ∈ δs :=
        Finset.mem_union_left _ (Finset.mem_singleton_self _)
      have hle := hε_le _ hmem
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < m)] at hle
      simp only [le_refl, ↓reduceIte]; linarith
    · simp only [hkm, ↓reduceIte, sub_zero]
      have hwk := (isWilkinsonLPFeasible_def n _).mp hwilk k hk
      split_ifs <;> linarith
  · intro k hk ℓ hℓ
    rw [hsum_v' k, hext_v' (k + ℓ), hext_v' k]
    have hmem_pair :
        (if k + ℓ = m then
          ((k : ℝ) / 2 * Real.log ((11 : ℝ) / 4 * k) +
            ((k - ℓ : ℕ) : ℝ) * extFinSeq v (k + ℓ) + (ℓ : ℝ) * extFinSeq v k -
            ∑ i ∈ Finset.Icc 1 k, extFinSeq v i) / (k : ℝ)
        else if k = m then
          ((m : ℝ) / 2 * Real.log ((11 : ℝ) / 4 * m) +
            ((m - ℓ : ℕ) : ℝ) * extFinSeq v (m + ℓ) + (ℓ : ℝ) * extFinSeq v m -
            ∑ i ∈ Finset.Icc 1 m, extFinSeq v i) / (m : ℝ)
        else 1) ∈ δs :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨k, hk, Finset.mem_image.mpr ⟨ℓ, hℓ, rfl⟩⟩)
    have hle := hε_le _ hmem_pair
    have hk_pos : (0 : ℝ) < k := by have := (Finset.mem_Icc.mp hk).1; positivity
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hℓk : ℓ ≤ k - 1 := le_trans (Finset.mem_Icc.mp hℓ).2 (min_le_left _ _)
    by_cases h1 : k + ℓ = m
    · simp only [h1, ↓reduceIte] at hle
      rw [le_div_iff₀ hk_pos] at hle
      have hmk : ¬ m ≤ k := by omega
      have hkm : k ≠ m := by omega
      simp only [hmk, h1, hkm, ↓reduceIte, sub_zero]
      have hkl_le : ((k - ℓ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k ℓ
      nlinarith
    · by_cases h2 : k = m
      · subst h2
        simp only [h1, ↓reduceIte] at hle
        rw [le_div_iff₀ hk_pos] at hle
        simp only [le_refl, h1, ↓reduceIte, sub_zero]
        have hℓ_le : (ℓ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show ℓ ≤ m by omega)
        nlinarith
      · have hlk := hlong k hk ℓ hℓ
        simp only [h1, h2, ↓reduceIte, sub_zero]
        split_ifs <;> linarith

private lemma exists_improvedLP_nonpos_dominating {n : ℕ} (hn : 2 ≤ n)
    {q : ℕ → ℝ} (hq : IsImprovedLPFeasible n q) :
    ∃ q' : ℕ → ℝ, IsImprovedLPFeasible n q' ∧
      (∀ k ∈ Finset.Icc 1 n, q' k ≤ q' 1) ∧ q 1 - q n ≤ q' 1 - q' n := by
  let P : Set (Fin n → ℝ) :=
    {v | v ⟨0, by omega⟩ = 0 ∧ (∀ i : Fin n, v i ≤ 0) ∧ IsImprovedLPFeasible n (extFinSeq v)}
  have hP_nonempty : P.Nonempty := by
    refine ⟨0, rfl, fun _ ↦ le_rfl, ?_⟩
    have h0 : extFinSeq (0 : Fin n → ℝ) = fun _ ↦ 0 := by ext k; simp [extFinSeq]
    rw [h0]; exact isImprovedLPFeasible_zero n
  have hP_closed : IsClosed P := by
    have hP_eq : P =
        ({v : Fin n → ℝ | v ⟨0, by omega⟩ = 0} ∩
          ⋂ i : Fin n, {v : Fin n → ℝ | v i ≤ 0}) ∩
        ((⋂ k ∈ Finset.Icc 1 n,
            {v : Fin n → ℝ |
              (∑ i ∈ Finset.Icc 1 k, extFinSeq v i) ≤
                (k : ℝ) / 2 * Real.log k + (k : ℝ) * extFinSeq v k}) ∩
          ⋂ k ∈ Finset.Icc 2 (n - 1), ⋂ ℓ ∈ Finset.Icc 1 (min (k - 1) (n - k)),
            {v : Fin n → ℝ |
              (∑ i ∈ Finset.Icc 1 k, extFinSeq v i) ≤
                (k : ℝ) / 2 * Real.log ((11 : ℝ) / 4 * k) +
                  ((k - ℓ : ℕ) : ℝ) * extFinSeq v (k + ℓ) + (ℓ : ℝ) * extFinSeq v k}) := by
      ext v
      simp only [P, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        isImprovedLPFeasible_def, isWilkinsonLPFeasible_def]
      tauto
    have hcont_ext : ∀ k : ℕ, Continuous (fun v : Fin n → ℝ ↦ extFinSeq v k) := fun k ↦ by
      dsimp only [extFinSeq]
      split_ifs
      · exact continuous_apply _
      · exact continuous_const
    have hcont_sum_icc : ∀ k : ℕ,
        Continuous (fun v : Fin n → ℝ ↦ ∑ i ∈ Finset.Icc 1 k, extFinSeq v i) := fun k ↦ by
      induction k with
      | zero => simpa using continuous_const
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
        have heq : (fun v : Fin n → ℝ ↦ ∑ i ∈ Finset.Icc 1 (k + 1), extFinSeq v i) =
            fun v ↦ extFinSeq v (k + 1) + ∑ i ∈ Finset.Icc 1 k, extFinSeq v i := by
          ext v; rw [hIcc, Finset.sum_insert hnotmem]
        rw [heq]
        exact (hcont_ext (k + 1)).add ih
    rw [hP_eq]
    refine ((isClosed_eq (continuous_apply _) continuous_const).inter
      (isClosed_iInter fun i ↦ isClosed_le (continuous_apply i) continuous_const)).inter ?_
    refine (isClosed_biInter fun k _ ↦ isClosed_le (hcont_sum_icc k)
      (continuous_const.add (continuous_const.mul (hcont_ext k)))).inter ?_
    exact isClosed_biInter fun k _ ↦ isClosed_biInter fun ℓ _ ↦ isClosed_le (hcont_sum_icc k)
      ((continuous_const.add (continuous_const.mul (hcont_ext (k + ℓ)))).add
        (continuous_const.mul (hcont_ext k)))
  have hP_bdd : ∀ v ∈ P, ∀ i : Fin n, -wilkinsonLPBound n ≤ v i ∧ v i ≤ 0 := by
    intro v hv i
    refine ⟨?_, hv.2.1 i⟩
    have hi1 : 1 ≤ i.val + 1 := Nat.succ_pos _
    have hin : i.val + 1 ≤ n := i.isLt
    have hwilk := isWilkinsonLPFeasible_of_le hin ((isImprovedLPFeasible_def n _).mp hv.2.2).1
    have hbound := (wilkinson_lp_le hi1 hwilk).trans (wilkinsonLPBound_mono hi1 hin)
    have h1 : extFinSeq v 1 = 0 := by simp [extFinSeq, show 1 ≤ n by omega, hv.1]
    have hi : extFinSeq v (i.val + 1) = v i := by simp [extFinSeq, hi1, hin]
    rw [h1, hi] at hbound; linarith
  have hP_compact : IsCompact P :=
    IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc (a := -wilkinsonLPBound n) (b := 0))
      hP_closed (fun v hv i _ ↦ hP_bdd v hv i)
  have hcont_obj : Continuous (fun v : Fin n → ℝ ↦ -v ⟨n - 1, by omega⟩) :=
    (continuous_apply _).neg
  obtain ⟨v₀, hv₀P, hv₀_max⟩ := hP_compact.exists_isMaxOn hP_nonempty hcont_obj.continuousOn
  let M : ℝ := -v₀ ⟨n - 1, by omega⟩
  let Q : Set (Fin n → ℝ) := {v ∈ P | -v ⟨n - 1, by omega⟩ = M}
  have hQ_nonempty : Q.Nonempty := ⟨v₀, hv₀P, rfl⟩
  have hQ_compact : IsCompact Q :=
    hP_compact.of_isClosed_subset (hP_closed.inter (isClosed_eq hcont_obj continuous_const))
      (fun _ hv ↦ hv.1)
  have hcont_sum : Continuous (fun v : Fin n → ℝ ↦ -(∑ i : Fin n, v i)) := by fun_prop
  obtain ⟨vstar, hvstarQ, hvstar_max⟩ :=
    hQ_compact.exists_isMaxOn hQ_nonempty hcont_sum.continuousOn
  have hvstarP : vstar ∈ P := hvstarQ.1
  have hvstar_strict : ∀ i : Fin n, i.val ≠ 0 → vstar i < 0 := by
    intro j hj0
    by_contra hnot
    push Not at hnot
    have hvj0 : vstar j = 0 := le_antisymm (hvstarP.2.1 j) hnot
    obtain ⟨ε, hε_pos, hε_feas⟩ :=
      isImprovedLPFeasible_extFinSeq_shift_neg hvstarP.2.1 hvstarP.2.2 hj0 hvj0
    let v' : Fin n → ℝ := Function.update vstar j (-ε)
    have hv'_P : v' ∈ P := by
      refine ⟨?_, ?_, hε_feas⟩
      · have h0j : (⟨0, by omega⟩ : Fin n) ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
        simp [v', Function.update_of_ne h0j, hvstarP.1]
      · intro i
        by_cases hij : i = j
        · subst hij; simp [v']; linarith
        · simp [v', Function.update_of_ne hij, hvstarP.2.1 i]
    by_cases hjn : j = ⟨n - 1, by omega⟩
    · have hmax := hv₀_max hv'_P
      have hv'_last : -v' ⟨n - 1, by omega⟩ = ε := by simp [v', hjn]
      have hvstar_last : -vstar ⟨n - 1, by omega⟩ = 0 := by simp [← hjn, hvj0]
      have hM0 : M = 0 := by rw [← hvstarQ.2, hvstar_last]
      have hlt : -v₀ ⟨n - 1, by omega⟩ < -v' ⟨n - 1, by omega⟩ := by
        change M < -v' ⟨n - 1, by omega⟩; rw [hM0, hv'_last]; exact hε_pos
      exact absurd hmax (not_le_of_gt hlt)
    · have hv'_Q : v' ∈ Q := by
        refine ⟨hv'_P, ?_⟩
        have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ j := fun h ↦ hjn h.symm
        simp only [v', Function.update_of_ne hne]
        exact hvstarQ.2
      have hmax := hvstar_max hv'_Q
      have hsum_eq : ∑ i : Fin n, v' i = (∑ i : Fin n, vstar i) - ε := by
        have h := Finset.sum_update_of_mem (Finset.mem_univ j) vstar (-ε)
        have h' := Finset.add_sum_erase Finset.univ vstar (Finset.mem_univ j)
        rw [hvj0, zero_add] at h'
        have hsdiff : Finset.univ \ ({j} : Finset (Fin n)) = Finset.univ.erase j := by
          ext x; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
        dsimp only [v']; rw [h, hsdiff, h']; ring
      have hlt : -(∑ i : Fin n, vstar i) < -(∑ i : Fin n, v' i) := by rw [hsum_eq]; linarith
      exact absurd hmax (not_le_of_gt hlt)
  let q₀ : ℕ → ℝ := fun k ↦ q k - q 1
  have hq₀ : IsImprovedLPFeasible n q₀ := isImprovedLPFeasible_shift hq (-q 1)
  let u : Fin n → ℝ := fun i ↦ q₀ (i.val + 1)
  have hu_feas : IsImprovedLPFeasible n (extFinSeq u) := by
    have heq : ∀ k ∈ Finset.Icc 1 n, extFinSeq u k = q₀ k := fun k hk ↦ by
      have ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
      simp only [extFinSeq, hk1, hkn, and_self, ↓reduceDIte, u]
      congr 1; omega
    refine (isImprovedLPFeasible_def n _).mpr ⟨(isWilkinsonLPFeasible_def n _).mpr fun k hk ↦ ?_,
      fun k hk ℓ hℓ ↦ ?_⟩
    · rw [Finset.sum_congr rfl fun i hi ↦
            heq i (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hk).2 hi),
        heq k hk]
      exact (isWilkinsonLPFeasible_def n _).mp ((isImprovedLPFeasible_def n _).mp hq₀).1 k hk
    · have hk_mem : k ∈ Finset.Icc 1 n := by
        have := Finset.mem_Icc.mp hk; rw [Finset.mem_Icc]; omega
      have hkl_mem : k + ℓ ∈ Finset.Icc 1 n := by
        have := Finset.mem_Icc.mp hk
        have := le_trans (Finset.mem_Icc.mp hℓ).2 (min_le_right _ _)
        rw [Finset.mem_Icc]; omega
      rw [Finset.sum_congr rfl fun i hi ↦
            heq i (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hk_mem).2 hi),
        heq (k + ℓ) hkl_mem, heq k hk_mem]
      exact ((isImprovedLPFeasible_def n _).mp hq₀).2 k hk ℓ hℓ
  let s_vals : Finset ℝ :=
    (Finset.univ.filter fun i : Fin n ↦ i.val ≠ 0).image fun i ↦
      if u i ≤ vstar i then 1 else (-vstar i) / (u i - vstar i)
  have hs_ne : s_vals.Nonempty :=
    ⟨_, Finset.mem_image.mpr
      ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, rfl⟩⟩
  have hs_pos : ∀ x ∈ s_vals, 0 < x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hi0 : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
    split_ifs with h
    · exact zero_lt_one
    · push Not at h
      exact div_pos (neg_pos.mpr (hvstar_strict i hi0)) (sub_pos.mpr h)
  let t : ℝ := min 1 (s_vals.min' hs_ne)
  have ht_pos : 0 < t := lt_min zero_lt_one (hs_pos _ (Finset.min'_mem s_vals hs_ne))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  let w : Fin n → ℝ := fun i ↦ (1 - t) * vstar i + t * u i
  have hw_P : w ∈ P := by
    refine ⟨?_, ?_, ?_⟩
    · have hu0 : u ⟨0, by omega⟩ = 0 := by simp [u, q₀]
      simp [w, hvstarP.1, hu0]
    · intro i
      by_cases hi0 : i.val = 0
      · have h0 : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hu0 : u ⟨0, by omega⟩ = 0 := by simp [u, q₀]
        rw [h0]; simp [w, hvstarP.1, hu0]
      · have hmem : (if u i ≤ vstar i then 1 else (-vstar i) / (u i - vstar i)) ∈ s_vals :=
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩, rfl⟩
        have ht_le : t ≤ if u i ≤ vstar i then 1 else (-vstar i) / (u i - vstar i) :=
          le_trans (min_le_right _ _) (Finset.min'_le s_vals _ hmem)
        by_cases huv : u i ≤ vstar i
        · have hv0 : vstar i ≤ 0 := hvstarP.2.1 i
          dsimp only [w]; nlinarith
        · push Not at huv
          simp only [not_le.mpr huv, ↓reduceIte] at ht_le
          rw [le_div_iff₀ (sub_pos.mpr huv)] at ht_le
          dsimp only [w]; linarith
    · have hext_w : ∀ k : ℕ, extFinSeq w k = (1 - t) * extFinSeq vstar k + t * extFinSeq u k :=
        fun k ↦ by dsimp only [extFinSeq, w]; split_ifs <;> ring
      refine (isImprovedLPFeasible_def n _).mpr ⟨(isWilkinsonLPFeasible_def n _).mpr fun k hk ↦ ?_,
        fun k hk ℓ hℓ ↦ ?_⟩
      · simp_rw [hext_w, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 := (isWilkinsonLPFeasible_def n _).mp
          ((isImprovedLPFeasible_def n _).mp hvstarP.2.2).1 k hk
        have h2 := (isWilkinsonLPFeasible_def n _).mp
          ((isImprovedLPFeasible_def n _).mp hu_feas).1 k hk
        nlinarith
      · simp_rw [hext_w, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 := ((isImprovedLPFeasible_def n _).mp hvstarP.2.2).2 k hk ℓ hℓ
        have h2 := ((isImprovedLPFeasible_def n _).mp hu_feas).2 k hk ℓ hℓ
        nlinarith
  have hw_le : -w ⟨n - 1, by omega⟩ ≤ M := hv₀_max hw_P
  have hM_eq : M = -vstar ⟨n - 1, by omega⟩ := hvstarQ.2.symm
  have hu_le_vstar : -u ⟨n - 1, by omega⟩ ≤ -vstar ⟨n - 1, by omega⟩ := by
    have h1 : (1 - t) * (-vstar ⟨n - 1, by omega⟩) + t * (-u ⟨n - 1, by omega⟩) ≤
        -vstar ⟨n - 1, by omega⟩ := by
      have hw_neg : -w ⟨n - 1, by omega⟩ =
          (1 - t) * (-vstar ⟨n - 1, by omega⟩) + t * (-u ⟨n - 1, by omega⟩) := by
        dsimp only [w]; ring
      linarith [hw_le, hM_eq, hw_neg]
    nlinarith
  refine ⟨extFinSeq vstar, hvstarP.2.2, fun k hk ↦ ?_, ?_⟩
  · have ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have h1 : extFinSeq vstar 1 = 0 := by simp [extFinSeq, show 1 ≤ n by omega, hvstarP.1]
    rw [h1]; simp only [extFinSeq, hk1, hkn, and_self, ↓reduceDIte]; exact hvstarP.2.1 _
  · have h1 : extFinSeq vstar 1 = 0 := by simp [extFinSeq, show 1 ≤ n by omega, hvstarP.1]
    have hn_eq : extFinSeq vstar n = vstar ⟨n - 1, by omega⟩ := by
      simp [extFinSeq, show 1 ≤ n by omega]
    have hun : u ⟨n - 1, by omega⟩ = q n - q 1 := by
      dsimp only [u, q₀]; rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [h1, hn_eq]; rw [hun] at hu_le_vstar; linarith

/-- Unrestricted objective upper bound for the improved linear program: for every `n ≥ 1` and
every feasible point `q` of the improved linear program,
`q 1 - q n ≤ improvedAlpha * (Real.log n)^2 + (improvedBeta + 1 / 2) * Real.log n`. -/
theorem improvedLP_diff_le {n : ℕ} (hn : 1 ≤ n) {q : ℕ → ℝ}
    (hq : IsImprovedLPFeasible n q) :
    q 1 - q n ≤ improvedAlpha * (Real.log n) ^ 2 + (improvedBeta + 1 / 2) * Real.log n := by
  by_cases hn1 : n = 1
  · subst hn1; simp
  · obtain ⟨q', hq', hle', hdiff⟩ := exists_improvedLP_nonpos_dominating (by omega) hq
    exact hdiff.trans (improvedLP_diff_le_of_le_first hn hq' hle')

/-- Upper bound on the optimal value of the improved linear program: for every `n ≥ 1`,
`improvedLPVal n ≤ improvedAlpha * (Real.log n)^2 + (improvedBeta + 1 / 2) * Real.log n`. -/
theorem improvedLPVal_le {n : ℕ} (hn : 1 ≤ n) :
    improvedLPVal n ≤
      improvedAlpha * (Real.log n) ^ 2 + (improvedBeta + 1 / 2) * Real.log n := by
  rw [improvedLPVal_def]
  refine csSup_le ⟨0, fun _ ↦ 0, isImprovedLPFeasible_zero n, by ring⟩ ?_
  rintro r ⟨q, hq, rfl⟩
  exact improvedLP_diff_le hn hq

end UnrestrictedLPBound

/-! ### Main Theorem and Non-Vacuity Witness -/

section MainTheorem

/-- Improved single-matrix complete-pivoting growth bound: for any nonsingular
completely pivoted `n × n` complex matrix `A` (`n ≥ 1`),
`g(A) ≤ n ^ (log n / (2 * (2 + (2 - √2) * log 2)) + 91 / 100)`. -/
theorem IsCompletelyPivoted.geGrowthFactor_le {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hdet : A.det ≠ 0) (hA : IsCompletelyPivoted A) :
    geGrowthFactor A ≤
      (n : ℝ) ^ (Real.log n / (2 * (2 + (2 - Real.sqrt 2) * Real.log 2)) + 91 / 100) := by
  obtain ⟨r, hr1, hrn, hBdet, hBcp, hBmax, hBeq⟩ :=
    hA.exists_leadingBlock_max_first_pivot hn hdet
  set B := _root_.Papers.arxiv_2312_00994.leadingBlock A r hrn
  have hp1_pos : 0 < pivotMag B 1 le_rfl hr1 := hBcp.pivotMag_pos hBdet 1 le_rfl hr1
  have hpr_pos : 0 < pivotMag B r hr1 le_rfl := hBcp.pivotMag_pos hBdet r hr1 le_rfl
  have hq_feas : IsImprovedLPFeasible r (fun k ↦ Real.log (pivotSeq B k)) :=
    hBcp.log_pivotSeq_isImprovedLPFeasible hBdet
  have hq_le : ∀ k ∈ Finset.Icc 1 r, Real.log (pivotSeq B k) ≤ Real.log (pivotSeq B 1) := by
    intro k hk
    have ⟨hk1, hkr⟩ := Finset.mem_Icc.mp hk
    rw [pivotSeq_of_mem B hk1 hkr, pivotSeq_of_mem B le_rfl hr1]
    exact Real.log_le_log (hBcp.pivotMag_pos hBdet k hk1 hkr) (hBmax k hk1 hkr)
  have hdiff := improvedLP_diff_le_of_le_first hr1 hq_feas hq_le
  rw [pivotSeq_of_mem B le_rfl hr1, pivotSeq_of_mem B hr1 le_rfl] at hdiff
  have hr_pos : (0 : ℝ) < r := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_r_nn : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr1)
  have hlog_rn : Real.log r ≤ Real.log n :=
    Real.log_le_log hr_pos (by exact_mod_cast hrn)
  have hlog_sq : (Real.log r) ^ 2 ≤ (Real.log n) ^ 2 := by nlinarith
  have hα_pos : 0 < improvedAlpha := by
    rw [improvedAlpha_def]
    have hs2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hmono : improvedAlpha * (Real.log r) ^ 2 + (improvedBeta + 1 / 2) * Real.log r ≤
      improvedAlpha * (Real.log n) ^ 2 + (91 / 100 : ℝ) * Real.log n := by
    have h1 : improvedAlpha * (Real.log r) ^ 2 ≤ improvedAlpha * (Real.log n) ^ 2 :=
      mul_le_mul_of_nonneg_left hlog_sq hα_pos.le
    have h2 : (improvedBeta + 1 / 2) * Real.log r ≤ (91 / 100 : ℝ) * Real.log n := by
      rw [improvedBeta_def]
      norm_num
      nlinarith
    linarith
  have hratio_le : pivotMag B 1 le_rfl hr1 / pivotMag B r hr1 le_rfl ≤
      Real.exp (improvedAlpha * (Real.log n) ^ 2 + (91 / 100 : ℝ) * Real.log n) := by
    rw [← Real.exp_log (div_pos hp1_pos hpr_pos), Real.log_div hp1_pos.ne' hpr_pos.ne']
    exact Real.exp_le_exp.mpr (hdiff.trans hmono)
  rw [← hBeq]
  refine hratio_le.trans_eq ?_
  rw [Real.rpow_def_of_pos hn_pos, improvedAlpha_def]
  congr 1; ring

/-- Improved upper bound on the complex complete-pivoting growth factor: for every `n : ℕ`,
`g_n(ℂ) ≤ n ^ (log n / (2 * (2 + (2 - √2) * log 2)) + 91 / 100)`. -/
theorem maxCompletePivotingGrowthFactor_le {n : ℕ} :
    maxCompletePivotingGrowthFactor ℂ n ≤
      (n : ℝ) ^ (Real.log n / (2 * (2 + (2 - Real.sqrt 2) * Real.log 2)) + 91 / 100) := by
  rw [maxCompletePivotingGrowthFactor_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine le_trans (csSup_le
      ⟨geGrowthFactor (1 : Matrix (Fin 0) (Fin 0) ℂ), 1, by simp, isCompletelyPivoted_one, rfl⟩
      ?_) (Real.rpow_nonneg (Nat.cast_nonneg 0) _)
    rintro r ⟨A, _, _, rfl⟩
    rw [geGrowthFactor_def,
      le_antisymm ((maxEntryNorm_le_iff A le_rfl).mpr fun i ↦ i.elim0) (maxEntryNorm_nonneg A),
      div_zero]
  · refine csSup_le
      ⟨geGrowthFactor (1 : Matrix (Fin n) (Fin n) ℂ), 1, by simp, isCompletelyPivoted_one, rfl⟩ ?_
    rintro r ⟨A, hdet, hA, rfl⟩
    exact hA.geGrowthFactor_le hn hdet

/-- Real corollary of the improved complete-pivoting growth-factor bound: for every `n : ℕ`,
`g_n(ℝ) ≤ n ^ (log n / (2 * (2 + (2 - √2) * log 2)) + 91 / 100)`. -/
theorem maxCompletePivotingGrowthFactor_real_le {n : ℕ} :
    maxCompletePivotingGrowthFactor ℝ n ≤
      (n : ℝ) ^ (Real.log n / (2 * (2 + (2 - Real.sqrt 2) * Real.log 2)) + 91 / 100) :=
  (maxCompletePivotingGrowthFactor_real_le_complex n).trans maxCompletePivotingGrowthFactor_le

/-- Concrete non-vacuity witness at `n = 2`: `growthTwoWitness` is nonsingular and
completely pivoted, establishing the joint two-sided bound
`2 ≤ g_2(ℂ) ≤ 2 ^ (log 2 / (2 * (2 + (2 - √2) * log 2)) + 91 / 100)`. -/
theorem growthTwoWitness_nonvacuity :
    growthTwoWitness.det ≠ 0 ∧ IsCompletelyPivoted growthTwoWitness ∧
      2 ≤ maxCompletePivotingGrowthFactor ℂ 2 ∧
      maxCompletePivotingGrowthFactor ℂ 2 ≤
        (2 : ℝ) ^ (Real.log 2 / (2 * (2 + (2 - Real.sqrt 2) * Real.log 2)) + 91 / 100) :=
  ⟨by rw [growthTwoWitness_det]; norm_num, growthTwoWitness_isCompletelyPivoted,
    two_le_maxCompletePivotingGrowthFactor_complex_two,
    maxCompletePivotingGrowthFactor_le⟩

end MainTheorem

end Papers.arxiv_2312_00994
