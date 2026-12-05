/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Yan Li and Liping Zhang, "RIP-based Performance Guarantee for Low Rank Matrix Recovery via
L_{*-F} Minimization", arXiv:2308.03642v1 (2023-08-07), https://arxiv.org/abs/2308.03642v1.
Original paper copyright (c) 2023 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_2308_03642.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Relation Between Exact Constrained and Regularized Unconstrained $L_{*-F}$ Minimization

This module formalizes Section 3.1 of Yan Li and Liping Zhang, *RIP-based Performance Guarantee
for Low Rank Matrix Recovery via $L_{*-F}$ Minimization* (`arXiv:2308.03642v1`), establishing the
variational bridge between the unconstrained regularized $L_{*-F}$ problem and the exact
equality-constrained $L_{*-F}$ recovery problem as the penalty parameter $\lambda_k \to 0^+$:

1. **Regularized objective upper bounds and vanishing residuals**:
   comparing any global minimizer $X_k$ of $\mathcal{J}_{\lambda_k}$ against any feasible matrix
   $\bar{X}$ ($A(\bar{X}) = b$) bounds both $L_{*-F}(X_k) \le L_{*-F}(\bar{X})$ and
   $\frac{1}{2}\|A(X_k) - b\|_2^2 \le \lambda_k L_{*-F}(\bar{X})$, forcing $\|A(X_k) - b\|_2 \to 0$.
2. **SVD split coercivity and rank-$1$ tail control**:
   orthogonal nuclear-norm additivity across SVD rank truncations gives
   $L_{*-F}(X^1) + L_{*-F}(X^2) \le L_{*-F}(X)$, yielding
   $(2 - \sqrt{2})\sigma_2(X) \le L_{*-F}(X)$ and controlling the rank-$1$ residual
   $\|X - Y^1\|_F \le \frac{\sqrt{\min(m, n) - 1}}{2 - \sqrt{2}} L_{*-F}(X)$ alongside the leading
   rank-$1$ component $\|Y^1\|_F$ via $\delta_1 < 1$.
3. **Existence of regularized minimizers, sequence boundedness, and cluster-point optimality**:
   under $\delta_1 < 1$, every $\lambda > 0$ admits a global minimizer of $\mathcal{J}_\lambda$;
   when $A(X) = b$ is feasible and $\lambda_k \to 0^+$, any sequence of global minimizers is bounded
   in Frobenius and product bornology, possesses at least one accumulation point, and every
   accumulation point globally solves the exact constrained $L_{*-F}$ minimization problem.

## Main declarations

* `LowRankLStarF.regLStarFObj_eq_lStarF_of_mem_feasibleSet`,
  `LowRankLStarF.regLStarFObj_le_lStarF_of_isRegLStarFSol`,
  `LowRankLStarF.lStarF_le_of_isRegLStarFSol`,
  `LowRankLStarF.half_residual_sq_le_of_isRegLStarFSol`,
  `LowRankLStarF.tendsto_residual_norm_zero_of_isRegLStarFSol`,
  `LowRankLStarF.tendsto_apply_of_isRegLStarFSol`.
* `LowRankLStarF.add_lStarF_sub_svdRankTrunc_le`,
  `LowRankLStarF.lStarF_svdRankTrunc_le`,
  `LowRankLStarF.two_sub_sqrt_two_mul_second_singularValue_le_lStarF`,
  `LowRankLStarF.frobNorm_sub_svdRankTrunc_one_le_lStarF`,
  `LowRankLStarF.frobNorm_sub_canonicalBestRankApprox_one_le_lStarF`.
* `LowRankLStarF.exists_frobNorm_bound_of_hasRankRIP_one`,
  `LowRankLStarF.exists_frobNorm_bound_of_rankIsometryConstant_one_lt_one`,
  `LowRankLStarF.continuous_regLStarFObj`,
  `LowRankLStarF.exists_isRegLStarFSol_of_hasRankRIP_one`,
  `LowRankLStarF.exists_isRegLStarFSol`.
* `LowRankLStarF.isExactLStarFSol_of_mapClusterPt_isRegLStarFSol_seq`,
  `LowRankLStarF.isBounded_frobNorm_of_hasRankRIP_one_isRegLStarFSol_seq`,
  `LowRankLStarF.isBounded_frobNorm_of_isRegLStarFSol_seq`,
  `LowRankLStarF.isBounded_range_of_isRegLStarFSol_seq`,
  `LowRankLStarF.exists_mapClusterPt_of_isRegLStarFSol_seq`,
  `LowRankLStarF.unconstrained_lStarF_convergence_of_hasRankRIP`,
  `LowRankLStarF.unconstrained_lStarF_convergence`,
  `LowRankLStarF.exists_isExactLStarFSol`,
  `LowRankLStarF.tendsto_of_isUniqueExactLStarFSol`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03642v1`), Section 3, Subsection 3.1
("Relation Between Problem (`\ref{exact_pro}`) and Problem (`\ref{unonstrainpro}`)", lines
1491–1536), including inequality `\label{equpper}` and the main
unconstrained-to-constrained convergence theorem (lines 1494–1535). Monotonicity of $\{\lambda_n\}$
is relaxed to positivity $\lambda_k > 0$ with $\lambda_k \to 0$, and sequence boundedness of
$L_{*-F}(\bar{X}_{\lambda_k})$ is derived directly from `(\ref{equpper})`
($0 \le L_{*-F}(\bar{X}_{\lambda_k}) \le L_{*-F}(\bar{X})$).

## Formalization Notes

None.
-/

@[expose] public section

namespace LowRankLStarF

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Regularized Objective Bounds and Vanishing Linear Residuals -/

section ObjectiveBounds

/-- On any exact-feasible matrix `Xbar ∈ feasibleSet A b`, the regularized objective
`regLStarFObj A b lam Xbar` reduces to `lStarF Xbar`. -/
theorem regLStarFObj_eq_lStarF_of_mem_feasibleSet {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} (lam : ℝ) {Xbar : Matrix (Fin m) (Fin n) ℝ}
    (hXbar : Xbar ∈ feasibleSet A b) :
    regLStarFObj A b lam Xbar = lStarF Xbar := by
  rw [mem_feasibleSet_iff] at hXbar
  rw [regLStarFObj_def, hXbar, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero]

/-- Comparing a global minimizer `X` of `regLStarFObj A b lam` against any feasible matrix
`Xbar ∈ feasibleSet A b` bounds `lStarF X + (1 / (2 * lam)) * ‖A X - b‖ ^ 2 ≤ lStarF Xbar`. -/
theorem regLStarFObj_le_lStarF_of_isRegLStarFSol {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {lam : ℝ}
    {X Xbar : Matrix (Fin m) (Fin n) ℝ}
    (hX : IsRegLStarFSol A b lam X) (hXbar : Xbar ∈ feasibleSet A b) :
    lStarF X + (1 / (2 * lam)) * ‖A X - b‖ ^ 2 ≤ lStarF Xbar := by
  have hle := (isRegLStarFSol_def A b lam X).mp hX Xbar
  rwa [regLStarFObj_def, regLStarFObj_eq_lStarF_of_mem_feasibleSet lam hXbar] at hle

/-- For `0 < lam`, every global minimizer `X` of `regLStarFObj A b lam` satisfies
`lStarF X ≤ lStarF Xbar` for every feasible matrix `Xbar ∈ feasibleSet A b`. -/
theorem lStarF_le_of_isRegLStarFSol {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {lam : ℝ} (hlam : 0 < lam)
    {X Xbar : Matrix (Fin m) (Fin n) ℝ}
    (hX : IsRegLStarFSol A b lam X) (hXbar : Xbar ∈ feasibleSet A b) :
    lStarF X ≤ lStarF Xbar := by
  have hupp := regLStarFObj_le_lStarF_of_isRegLStarFSol hX hXbar
  have hpen : 0 ≤ (1 / (2 * lam)) * ‖A X - b‖ ^ 2 := by positivity
  linarith

/-- For `0 < lam`, every global minimizer `X` of `regLStarFObj A b lam` satisfies the residual
estimate `(1 / 2) * ‖A X - b‖ ^ 2 ≤ lam * lStarF Xbar` against any `Xbar ∈ feasibleSet A b`. -/
theorem half_residual_sq_le_of_isRegLStarFSol {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {lam : ℝ} (hlam : 0 < lam)
    {X Xbar : Matrix (Fin m) (Fin n) ℝ}
    (hX : IsRegLStarFSol A b lam X) (hXbar : Xbar ∈ feasibleSet A b) :
    (1 / 2) * ‖A X - b‖ ^ 2 ≤ lam * lStarF Xbar := by
  have hupp := regLStarFObj_le_lStarF_of_isRegLStarFSol hX hXbar
  have hnn : 0 ≤ lStarF X := lStarF_nonneg X
  have hpen : (1 / (2 * lam)) * ‖A X - b‖ ^ 2 ≤ lStarF Xbar := by linarith
  have hmul := mul_le_mul_of_nonneg_left hpen hlam.le
  have hident : lam * ((1 / (2 * lam)) * ‖A X - b‖ ^ 2) = (1 / 2) * ‖A X - b‖ ^ 2 := by
    field_simp [hlam.ne']
  rwa [hident] at hmul

/-- Along any positive penalty sequence `lam k → 0`, if `feasibleSet A b` is nonempty, the
residual norms `‖A (X k) - b‖` of regularized global minimizers converge to `0`. -/
theorem tendsto_residual_norm_zero_of_isRegLStarFSol {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} (hfeas : (feasibleSet A b).Nonempty)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hlam_tendsto : Filter.Tendsto lam Filter.atTop (nhds 0))
    {X : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hX : ∀ k, IsRegLStarFSol A b (lam k) (X k)) :
    Filter.Tendsto (fun k ↦ ‖A (X k) - b‖) Filter.atTop (nhds 0) := by
  obtain ⟨Xbar, hXbar⟩ := hfeas
  have hsq_tendsto : Filter.Tendsto (fun k ↦ ‖A (X k) - b‖ ^ 2) Filter.atTop (nhds 0) := by
    refine squeeze_zero (g := fun k ↦ 2 * lam k * lStarF Xbar)
      (fun k ↦ sq_nonneg _) (fun k ↦ ?_) ?_
    · have hhalf := half_residual_sq_le_of_isRegLStarFSol (hlam_pos k) (hX k) hXbar
      linarith
    · simpa only [mul_zero, zero_mul] using
        (hlam_tendsto.const_mul (2 : ℝ)).mul_const (lStarF Xbar)
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- Along any positive penalty sequence `lam k → 0` with `feasibleSet A b` nonempty, the
measurements `A (X k)` of regularized global minimizers converge to `b`. -/
theorem tendsto_apply_of_isRegLStarFSol {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} (hfeas : (feasibleSet A b).Nonempty)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hlam_tendsto : Filter.Tendsto lam Filter.atTop (nhds 0))
    {X : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hX : ∀ k, IsRegLStarFSol A b (lam k) (X k)) :
    Filter.Tendsto (fun k ↦ A (X k)) Filter.atTop (nhds b) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_residual_norm_zero_of_isRegLStarFSol hfeas hlam_pos hlam_tendsto hX)

end ObjectiveBounds

/-! ### 2. SVD Split Superadditivity and Rank-1 Tail Control -/

section SVDSplitBounds

private lemma sub_svdRankTrunc_eq_rectDiag {m n : ℕ} {D : Matrix.FullSVD m n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD X) (r : ℕ) :
    X - svdRankTrunc D r =
      D.U * rectDiag m n (fun i ↦ if r ≤ i.1 then D.s i else 0) * D.Vᵀ := by
  have hX : X = D.U * rectDiag m n D.s * D.Vᵀ := hD.2.2.2.2
  conv_lhs => rw [hX]
  rw [svdRankTrunc_def, ← Matrix.sub_mul, ← Matrix.mul_sub, ← map_sub]
  congr 2
  ext i
  by_cases hir : (i : ℕ) < r
  · simp [hir, Nat.not_le.mpr hir]
  · simp [hir, Nat.le_of_not_lt hir]

/-- Orthogonal SVD superadditivity of `lStarF`: splitting `X` into its rank-`r` truncation
`svdRankTrunc D r` and residual `X - svdRankTrunc D r` obeys
`lStarF (svdRankTrunc D r) + lStarF (X - svdRankTrunc D r) ≤ lStarF X`. -/
theorem add_lStarF_sub_svdRankTrunc_le {m n : ℕ} {D : Matrix.FullSVD m n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD X) (r : ℕ) :
    lStarF (svdRankTrunc D r) + lStarF (X - svdRankTrunc D r) ≤ lStarF X := by
  let X₁ := svdRankTrunc D r
  let X₂ := X - svdRankTrunc D r
  have horth : X₁ * X₂ᵀ = 0 ∧ X₁ᵀ * X₂ = 0 := by
    dsimp only [X₁, X₂]
    rw [sub_svdRankTrunc_eq_rectDiag hD r, svdRankTrunc_def]
    refine mul_transpose_rectDiag_eq_zero_of_disjoint hD.1 hD.2.1 fun k ↦ ?_
    by_cases hkr : (k : ℕ) < r
    · simp [hkr, Nat.not_le.mpr hkr]
    · simp [hkr]
  have hsum : X₁ + X₂ = X := add_sub_cancel _ _
  have hnn : Matrix.nuclearNorm X = Matrix.nuclearNorm X₁ + Matrix.nuclearNorm X₂ := by
    rw [← hsum]
    exact Matrix.nuclearNorm_add_eq_of_mul_transpose_eq_zero horth.1 horth.2
  have hfrob : ‖X‖ ≤ ‖X₁‖ + ‖X₂‖ := by
    rw [← hsum]
    exact norm_add_le X₁ X₂
  change lStarF X₁ + lStarF X₂ ≤ lStarF X
  rw [lStarF_def, lStarF_def, lStarF_def, hnn]
  linarith

/-- Any rank-`r` SVD truncation `svdRankTrunc D r` satisfies
`lStarF (svdRankTrunc D r) ≤ lStarF X`. -/
theorem lStarF_svdRankTrunc_le {m n : ℕ} {D : Matrix.FullSVD m n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD X) (r : ℕ) :
    lStarF (svdRankTrunc D r) ≤ lStarF X := by
  have hsplit := add_lStarF_sub_svdRankTrunc_le hD r
  have hnn := lStarF_nonneg (X - svdRankTrunc D r)
  linarith

private lemma two_sub_sqrt_two_pos : 0 < 2 - Real.sqrt 2 := by
  have hlt : Real.sqrt 2 < 2 := by
    refine (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp ?_
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linarith

private lemma two_sub_sqrt_two_mul_le_gap {s₀ s₁ : ℝ} (hs₁ : 0 ≤ s₁) (h01 : s₁ ≤ s₀) :
    (2 - Real.sqrt 2) * s₁ ≤ (s₀ + s₁) - Real.sqrt (s₀ ^ 2 + s₁ ^ 2) := by
  have h12 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hrhs_nn : 0 ≤ s₀ + (Real.sqrt 2 - 1) * s₁ := by nlinarith
  have hsq : s₀ ^ 2 + s₁ ^ 2 ≤ (s₀ + (Real.sqrt 2 - 1) * s₁) ^ 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hdiff : (s₀ + (Real.sqrt 2 - 1) * s₁) ^ 2 - (s₀ ^ 2 + s₁ ^ 2) =
        2 * (Real.sqrt 2 - 1) * s₁ * (s₀ - s₁) := by
      calc (s₀ + (Real.sqrt 2 - 1) * s₁) ^ 2 - (s₀ ^ 2 + s₁ ^ 2)
          = 2 * (Real.sqrt 2 - 1) * s₀ * s₁ +
              (Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2) * s₁ ^ 2 := by ring
        _ = 2 * (Real.sqrt 2 - 1) * s₁ * (s₀ - s₁) := by rw [hsq2]; ring
    have hprod_nn : 0 ≤ 2 * (Real.sqrt 2 - 1) * s₁ * (s₀ - s₁) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr h12)) hs₁)
        (sub_nonneg.mpr h01)
    linarith
  have hsqrt_le : Real.sqrt (s₀ ^ 2 + s₁ ^ 2) ≤ s₀ + (Real.sqrt 2 - 1) * s₁ :=
    Real.sqrt_le_iff.mpr ⟨hrhs_nn, hsq⟩
  linarith

private lemma sum_fin_lt_two {t : ℕ} (ht : 2 ≤ t) (f : Fin t → ℝ) :
    (∑ i : Fin t, if (i : ℕ) < 2 then f i else 0) =
      f ⟨0, by omega⟩ + f ⟨1, ht⟩ := by
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, ht⟩
  have hne : i₀ ≠ i₁ := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  have hpair : (Finset.univ.filter fun i : Fin t ↦ (i : ℕ) < 2) = {i₀, i₁} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, i₀, i₁]
    omega
  rw [← Finset.sum_filter, hpair, Finset.sum_pair hne]

/-- Lower bound on `lStarF X` via the second singular value: whenever `2 ≤ min m n`,
`(2 - √2) * singularValuesVec X ⟨1, h2⟩ ≤ lStarF X`. -/
theorem two_sub_sqrt_two_mul_second_singularValue_le_lStarF {m n : ℕ} (h2 : 2 ≤ min m n)
    (X : Matrix (Fin m) (Fin n) ℝ) :
    (2 - Real.sqrt 2) * singularValuesVec X ⟨1, h2⟩ ≤ lStarF X := by
  let D := Matrix.canonicalFullSVD X
  have hD : D.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
  have hs : D.s = singularValuesVec X := fullSVD_s_eq_singularValuesVec hD
  have h0 : 0 < min m n := by omega
  let idx₀ : Fin (min m n) := ⟨0, h0⟩
  let idx₁ : Fin (min m n) := ⟨1, h2⟩
  have htrunc_le : lStarF (svdRankTrunc D 2) ≤ lStarF X := lStarF_svdRankTrunc_le hD 2
  have htrunc_eq : lStarF (svdRankTrunc D 2) =
      (singularValuesVec X idx₀ + singularValuesVec X idx₁) -
        Real.sqrt (singularValuesVec X idx₀ ^ 2 + singularValuesVec X idx₁ ^ 2) := by
    rw [svdRankTrunc_def, hs, lStarF_mul_rectDiag_mul_transpose hD.1 hD.2.1
      (fun i ↦ by split_ifs <;> [exact singularValuesVec_nonneg X i; exact le_rfl])]
    have hsq_if : (∑ k : Fin (min m n),
        (if (k : ℕ) < 2 then singularValuesVec X k else 0) ^ 2) =
        ∑ k : Fin (min m n),
          if (k : ℕ) < 2 then singularValuesVec X k ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> simp
    rw [sum_fin_lt_two h2 (singularValuesVec X), hsq_if,
      sum_fin_lt_two h2 (fun k ↦ singularValuesVec X k ^ 2)]
  have hle01 : idx₀ ≤ idx₁ := Fin.mk_le_mk.mpr (by norm_num)
  have hgap := two_sub_sqrt_two_mul_le_gap (singularValuesVec_nonneg X idx₁)
    (singularValuesVec_antitone X hle01)
  linarith

/-- Quantitative Frobenius tail bound after removing a best rank-`1` SVD component:
`frobNorm (X - svdRankTrunc D 1) ≤ (√(min m n - 1) / (2 - √2)) * lStarF X`. -/
theorem frobNorm_sub_svdRankTrunc_one_le_lStarF {m n : ℕ} {D : Matrix.FullSVD m n}
    {X : Matrix (Fin m) (Fin n) ℝ} (hD : D.IsFullSVD X) :
    frobNorm (X - svdRankTrunc D 1) ≤
      (Real.sqrt ((min m n - 1 : ℕ) : ℝ) / (2 - Real.sqrt 2)) * lStarF X := by
  by_cases h2 : 2 ≤ min m n
  · have hcard : (Finset.univ.filter fun i : Fin (min m n) ↦ 1 ≤ i.1).card = min m n - 1 := by
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin (min m n) ↦ i.1 < 1)
          (Finset.univ.filter fun i : Fin (min m n) ↦ 1 ≤ i.1) := by
        rw [Finset.disjoint_filter]
        intro _ _ hlt hge; omega
      have hunion : (Finset.univ.filter fun i : Fin (min m n) ↦ i.1 < 1) ∪
          (Finset.univ.filter fun i : Fin (min m n) ↦ 1 ≤ i.1) = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact lt_or_ge i.1 1
      have htot : (Finset.univ.filter fun i : Fin (min m n) ↦ i.1 < 1).card +
          (Finset.univ.filter fun i : Fin (min m n) ↦ 1 ≤ i.1).card = min m n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      rw [Fin.card_filter_val_lt] at htot
      omega
    set s₁ := singularValuesVec X ⟨1, h2⟩
    have hs₁_nn : 0 ≤ s₁ := singularValuesVec_nonneg X ⟨1, h2⟩
    have hsum_le : (∑ i : Fin (min m n) with 1 ≤ i.1, singularValuesVec X i ^ 2) ≤
        ((min m n - 1 : ℕ) : ℝ) * s₁ ^ 2 := by
      calc (∑ i : Fin (min m n) with 1 ≤ i.1, singularValuesVec X i ^ 2)
          ≤ ∑ _i : Fin (min m n) with 1 ≤ _i.1, s₁ ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hle : singularValuesVec X i ≤ s₁ :=
              singularValuesVec_antitone X (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hi).2)
            exact pow_le_pow_left₀ (singularValuesVec_nonneg X i) hle 2
        _ = ((min m n - 1 : ℕ) : ℝ) * s₁ ^ 2 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hfrob_le : frobNorm (X - svdRankTrunc D 1) ≤
        Real.sqrt ((min m n - 1 : ℕ) : ℝ) * s₁ := by
      rw [frobNorm_sub_svdRankTrunc hD 1]
      refine (Real.sqrt_le_sqrt hsum_le).trans_eq ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hs₁_nn]
    have hs₁_le : s₁ ≤ lStarF X / (2 - Real.sqrt 2) :=
      (le_div_iff₀ two_sub_sqrt_two_pos).mpr
        (by simpa only [mul_comm] using two_sub_sqrt_two_mul_second_singularValue_le_lStarF h2 X)
    calc frobNorm (X - svdRankTrunc D 1)
        ≤ Real.sqrt ((min m n - 1 : ℕ) : ℝ) * s₁ := hfrob_le
      _ ≤ Real.sqrt ((min m n - 1 : ℕ) : ℝ) * (lStarF X / (2 - Real.sqrt 2)) :=
          mul_le_mul_of_nonneg_left hs₁_le (Real.sqrt_nonneg _)
      _ = (Real.sqrt ((min m n - 1 : ℕ) : ℝ) / (2 - Real.sqrt 2)) * lStarF X := by ring
  · have hle1 : min m n ≤ 1 := by omega
    have hzero : X - svdRankTrunc D 1 = 0 :=
      sub_svdRankTrunc_eq_zero_of_rank_le hD
        ((le_min (by simpa only [Fintype.card_fin] using X.rank_le_card_height)
          (by simpa only [Fintype.card_fin] using X.rank_le_card_width)).trans hle1)
    have hsub0 : min m n - 1 = 0 := by omega
    rw [hzero, frobNorm_zero, hsub0, Nat.cast_zero, Real.sqrt_zero, zero_div, zero_mul]

/-- Quantitative Frobenius tail bound for `canonicalBestRankApprox X 1`:
`frobNorm (X - canonicalBestRankApprox X 1) ≤ (√(min m n - 1) / (2 - √2)) * lStarF X`. -/
theorem frobNorm_sub_canonicalBestRankApprox_one_le_lStarF {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm (X - canonicalBestRankApprox X 1) ≤
      (Real.sqrt ((min m n - 1 : ℕ) : ℝ) / (2 - Real.sqrt 2)) * lStarF X := by
  rw [canonicalBestRankApprox_def]
  exact frobNorm_sub_svdRankTrunc_one_le_lStarF (Matrix.isFullSVD_canonicalFullSVD X)

end SVDSplitBounds

/-! ### 3. Sublevel Coercivity and Existence of Regularized Global Minimizers -/

section SublevelCoercivityAndExistence

private lemma norm_apply_le_sqrt_full_rip_mul_frobNorm {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    ‖A Y‖ ≤ Real.sqrt (1 + Matrix.rankIsometryConstant A (min m n)) * frobNorm Y := by
  have hY_rank : Y.rank ≤ min m n :=
    le_min (by simpa only [Fintype.card_fin] using Y.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using Y.rank_le_card_width)
  simpa only [frobNorm_def] using
    (Matrix.hasRankRIP_rankIsometryConstant A (min m n)).norm_le hY_rank

/-- Under `Matrix.HasRankRIP A 1 δ` with `δ < 1`, simultaneous upper bounds `lStarF X ≤ M` and
`‖A X - b‖ ≤ R` uniformly bound `frobNorm X`. -/
theorem exists_frobNorm_bound_of_hasRankRIP_one {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    (b : EuclideanSpace ℝ (Fin l)) {δ : ℝ}
    (hRIP : Matrix.HasRankRIP A 1 δ) (hδ : δ < 1) (M R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : Matrix (Fin m) (Fin n) ℝ,
      lStarF X ≤ M → ‖A X - b‖ ≤ R → frobNorm X ≤ B := by
  let K : ℝ := Real.sqrt (1 + Matrix.rankIsometryConstant A (min m n))
  let M₀ : ℝ := max M 0
  let R₀ : ℝ := max R 0
  let C₂ : ℝ := (Real.sqrt ((min m n - 1 : ℕ) : ℝ) / (2 - Real.sqrt 2)) * M₀
  let C₁ : ℝ := (R₀ + K * C₂ + ‖b‖) / Real.sqrt (1 - δ)
  have hK_nn : 0 ≤ K := Real.sqrt_nonneg _
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ
  have hsqrt_pos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr h1δ_pos
  have hC₂_nn : 0 ≤ C₂ :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) two_sub_sqrt_two_pos.le) (le_max_right M 0)
  have hR₀_nn : 0 ≤ R₀ := le_max_right R 0
  have hC₁_nn : 0 ≤ C₁ :=
    div_nonneg (add_nonneg (add_nonneg hR₀_nn (mul_nonneg hK_nn hC₂_nn)) (norm_nonneg b))
      hsqrt_pos.le
  refine ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun X hM hR ↦ ?_⟩
  let D := Matrix.canonicalFullSVD X
  have hD : D.IsFullSVD X := Matrix.isFullSVD_canonicalFullSVD X
  let Y₁ := svdRankTrunc D 1
  let Y₂ := X - svdRankTrunc D 1
  have hY₂_le : frobNorm Y₂ ≤ C₂ := by
    have htail := frobNorm_sub_svdRankTrunc_one_le_lStarF hD
    have hM₀ : lStarF X ≤ M₀ := hM.trans (le_max_left M 0)
    exact htail.trans (mul_le_mul_of_nonneg_left hM₀
      (div_nonneg (Real.sqrt_nonneg _) two_sub_sqrt_two_pos.le))
  have hAY₂_sub : ‖A Y₂ - b‖ ≤ K * C₂ + ‖b‖ := by
    have hAY₂ : ‖A Y₂‖ ≤ K * frobNorm Y₂ := norm_apply_le_sqrt_full_rip_mul_frobNorm A Y₂
    have hmul : K * frobNorm Y₂ ≤ K * C₂ := mul_le_mul_of_nonneg_left hY₂_le hK_nn
    calc ‖A Y₂ - b‖
        ≤ ‖A Y₂‖ + ‖b‖ := norm_sub_le (A Y₂) b
      _ ≤ K * C₂ + ‖b‖ := by linarith
  have hAY₁ : ‖A Y₁‖ ≤ R₀ + K * C₂ + ‖b‖ := by
    have hsplit : A Y₁ = (A X - b) - (A Y₂ - b) := by
      have hX_eq : Y₁ + Y₂ = X := add_sub_cancel _ _
      rw [← hX_eq, map_add]
      abel
    have hR₀ : ‖A X - b‖ ≤ R₀ := hR.trans (le_max_left R 0)
    calc ‖A Y₁‖
        = ‖(A X - b) - (A Y₂ - b)‖ := by rw [hsplit]
      _ ≤ ‖A X - b‖ + ‖A Y₂ - b‖ := norm_sub_le _ _
      _ ≤ R₀ + (K * C₂ + ‖b‖) := add_le_add hR₀ hAY₂_sub
      _ = R₀ + K * C₂ + ‖b‖ := by ring
  have hY₁_rank : Y₁.rank ≤ 1 := rank_svdRankTrunc_le hD 1
  have hY₁_rip : Real.sqrt (1 - δ) * frobNorm Y₁ ≤ ‖A Y₁‖ := by
    simpa only [frobNorm_def] using hRIP.le_norm hY₁_rank
  have hY₁_le : frobNorm Y₁ ≤ C₁ :=
    (le_div_iff₀ hsqrt_pos).mpr (by simpa only [mul_comm] using hY₁_rip.trans hAY₁)
  have hX_eq : Y₁ + Y₂ = X := add_sub_cancel _ _
  calc frobNorm X
      = frobNorm (Y₁ + Y₂) := by rw [hX_eq]
    _ ≤ frobNorm Y₁ + frobNorm Y₂ := frobNorm_add_le Y₁ Y₂
    _ ≤ C₁ + C₂ := add_le_add hY₁_le hY₂_le

/-- Under `Matrix.rankIsometryConstant A 1 < 1`, simultaneous upper bounds `lStarF X ≤ M` and
`‖A X - b‖ ≤ R` uniformly bound `frobNorm X`. -/
theorem exists_frobNorm_bound_of_rankIsometryConstant_one_lt_one {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    (b : EuclideanSpace ℝ (Fin l)) (hδ : Matrix.rankIsometryConstant A 1 < 1) (M R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : Matrix (Fin m) (Fin n) ℝ,
      lStarF X ≤ M → ‖A X - b‖ ≤ R → frobNorm X ≤ B :=
  exists_frobNorm_bound_of_hasRankRIP_one b (Matrix.hasRankRIP_rankIsometryConstant A 1) hδ M R

/-- Continuity of the unconstrained regularized objective `regLStarFObj A b lam`. -/
theorem continuous_regLStarFObj {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) (lam : ℝ) :
    Continuous (regLStarFObj A b lam) := by
  have hcontA : Continuous A := A.continuous_of_finiteDimensional
  have hfun : regLStarFObj A b lam =
      fun X ↦ lStarF X + (1 / (2 * lam)) * ‖A X - b‖ ^ 2 :=
    funext (regLStarFObj_def A b lam)
  rw [hfun]
  exact continuous_lStarF.add
    (continuous_const.mul (((hcontA.sub continuous_const).norm).pow 2))

/-- Existence of a global minimizer of `regLStarFObj A b lam` under `Matrix.HasRankRIP A 1 δ`
with `δ < 1` and `0 < lam`. -/
theorem exists_isRegLStarFSol_of_hasRankRIP_one {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    (b : EuclideanSpace ℝ (Fin l)) {δ : ℝ}
    (hRIP : Matrix.HasRankRIP A 1 δ) (hδ : δ < 1) {lam : ℝ} (hlam : 0 < lam) :
    ∃ X : Matrix (Fin m) (Fin n) ℝ, IsRegLStarFSol A b lam X := by
  let C : ℝ := regLStarFObj A b lam 0
  have hC_nn : 0 ≤ C := by
    dsimp only [C]
    rw [regLStarFObj_def]
    exact add_nonneg (lStarF_nonneg 0) (by positivity)
  obtain ⟨B, hB_nn, hB⟩ := exists_frobNorm_bound_of_hasRankRIP_one b hRIP hδ C
    (Real.sqrt (2 * lam * C))
  let K : Set (Matrix (Fin m) (Fin n) ℝ) := Metric.closedBall 0 B
  have hK_comp : IsCompact K := isCompact_closedBall 0 B
  have h0K : (0 : Matrix (Fin m) (Fin n) ℝ) ∈ K := Metric.mem_closedBall_self hB_nn
  obtain ⟨X₀, _, hmin⟩ := hK_comp.exists_isMinOn ⟨0, h0K⟩
    (continuous_regLStarFObj A b lam).continuousOn
  refine ⟨X₀, (isRegLStarFSol_def A b lam X₀).mpr fun Y ↦ ?_⟩
  by_cases hYC : regLStarFObj A b lam Y ≤ C
  · have hpen_nn : 0 ≤ (1 / (2 * lam)) * ‖A Y - b‖ ^ 2 := by positivity
    have hl_nn : 0 ≤ lStarF Y := lStarF_nonneg Y
    have hY_def := regLStarFObj_def A b lam Y
    have hlY : lStarF Y ≤ C := by linarith
    have hres_sq : ‖A Y - b‖ ^ 2 ≤ 2 * lam * C := by
      have hpen : (1 / (2 * lam)) * ‖A Y - b‖ ^ 2 ≤ C := by linarith
      have hmul := mul_le_mul_of_nonneg_left hpen (by positivity : 0 ≤ 2 * lam)
      have hident : (2 * lam) * ((1 / (2 * lam)) * ‖A Y - b‖ ^ 2) = ‖A Y - b‖ ^ 2 := by
        field_simp [hlam.ne']
      rwa [hident] at hmul
    have hres : ‖A Y - b‖ ≤ Real.sqrt (2 * lam * C) := by
      rw [← Real.sqrt_sq (norm_nonneg (A Y - b))]
      exact Real.sqrt_le_sqrt hres_sq
    have hYK : Y ∈ K := by
      dsimp only [K]
      rw [Metric.mem_closedBall, dist_zero_right, ← frobNorm_def]
      exact hB Y hlY hres
    exact hmin hYK
  · exact (hmin h0K).trans (le_of_lt (not_le.mp hYC))

/-- Existence of a global minimizer of `regLStarFObj A b lam` whenever
`Matrix.rankIsometryConstant A 1 < 1` and `0 < lam`. -/
theorem exists_isRegLStarFSol {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    (b : EuclideanSpace ℝ (Fin l)) (hδ : Matrix.rankIsometryConstant A 1 < 1)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ X : Matrix (Fin m) (Fin n) ℝ, IsRegLStarFSol A b lam X :=
  exists_isRegLStarFSol_of_hasRankRIP_one b (Matrix.hasRankRIP_rankIsometryConstant A 1) hδ hlam

end SublevelCoercivityAndExistence

/-! ### 4. Boundedness and Exact-Problem Optimality of Accumulation Points -/

section UnconstrainedConvergence

/-- Every accumulation point `Xstar` (`MapClusterPt Xstar Filter.atTop X`) of a sequence of
regularized global minimizers with `0 < lam k` and `lam k → 0` is a global minimizer of the
exact constrained $L_{*-F}$ problem whenever `feasibleSet A b` is nonempty. -/
theorem isExactLStarFSol_of_mapClusterPt_isRegLStarFSol_seq {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} (hfeas : (feasibleSet A b).Nonempty)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hlam_tendsto : Filter.Tendsto lam Filter.atTop (nhds 0))
    {X : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hX : ∀ k, IsRegLStarFSol A b (lam k) (X k))
    {Xstar : Matrix (Fin m) (Fin n) ℝ}
    (hXstar : MapClusterPt Xstar Filter.atTop X) :
    IsExactLStarFSol A b Xstar := by
  rw [isExactLStarFSol_def]
  have hcontA : Continuous A := A.continuous_of_finiteDimensional
  have hA_tendsto : Filter.Tendsto (A ∘ X) Filter.atTop (nhds b) :=
    tendsto_apply_of_isRegLStarFSol hfeas hlam_pos hlam_tendsto hX
  have hAXstar : A Xstar = b := by
    have hcl : MapClusterPt (A Xstar) Filter.atTop (A ∘ X) :=
      hXstar.continuousAt_comp hcontA.continuousAt
    have hnb : (nhds (A Xstar) ⊓ nhds b).NeBot :=
      hcl.clusterPt.neBot.mono (inf_le_inf_left _ hA_tendsto)
    exact eq_of_nhds_neBot hnb
  refine ⟨mem_feasibleSet_iff.mpr hAXstar, fun Y hY ↦ ?_⟩
  have hclosed : IsClosed {Z : Matrix (Fin m) (Fin n) ℝ | lStarF Z ≤ lStarF Y} :=
    isClosed_le continuous_lStarF continuous_const
  exact hclosed.mem_of_mapClusterPt hXstar
    (Filter.Eventually.of_forall fun k ↦ lStarF_le_of_isRegLStarFSol (hlam_pos k) (hX k) hY)

/-- Under `Matrix.HasRankRIP A 1 δ` with `δ < 1` and `feasibleSet A b` nonempty, any sequence of
regularized global minimizers with `0 < lam k` and `lam k → 0` is uniformly bounded in
Frobenius norm. -/
theorem isBounded_frobNorm_of_hasRankRIP_one_isRegLStarFSol_seq {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {δ : ℝ}
    (hRIP : Matrix.HasRankRIP A 1 δ) (hδ : δ < 1)
    (hfeas : (feasibleSet A b).Nonempty)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hlam_tendsto : Filter.Tendsto lam Filter.atTop (nhds 0))
    {X : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hX : ∀ k, IsRegLStarFSol A b (lam k) (X k)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, frobNorm (X k) ≤ B := by
  obtain ⟨Xbar, hXbar⟩ := hfeas
  have hres_tendsto :=
    tendsto_residual_norm_zero_of_isRegLStarFSol ⟨Xbar, hXbar⟩ hlam_pos hlam_tendsto hX
  have hres_bdd : Bornology.IsBounded (Set.range fun k ↦ ‖A (X k) - b‖) :=
    Metric.isBounded_range_of_tendsto _ hres_tendsto
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hres_bdd
  obtain ⟨B, hB_nn, hB⟩ :=
    exists_frobNorm_bound_of_hasRankRIP_one b hRIP hδ (lStarF Xbar) R
  refine ⟨B, hB_nn, fun k ↦ hB (X k) (lStarF_le_of_isRegLStarFSol (hlam_pos k) (hX k) hXbar) ?_⟩
  have hkR := hR ⟨k, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hkR
  exact hkR

/-- Under `Matrix.rankIsometryConstant A 1 < 1` and `feasibleSet A b` nonempty, any sequence of
regularized global minimizers with `0 < lam k` and `lam k → 0` is uniformly bounded in
Frobenius norm. -/
theorem isBounded_frobNorm_of_isRegLStarFSol_seq {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} (hδ : Matrix.rankIsometryConstant A 1 < 1)
    (hfeas : (feasibleSet A b).Nonempty)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hlam_tendsto : Filter.Tendsto lam Filter.atTop (nhds 0))
    {X : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hX : ∀ k, IsRegLStarFSol A b (lam k) (X k)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, frobNorm (X k) ≤ B :=
  isBounded_frobNorm_of_hasRankRIP_one_isRegLStarFSol_seq
    (Matrix.hasRankRIP_rankIsometryConstant A 1) hδ hfeas hlam_pos hlam_tendsto hX

/-- Under `Matrix.rankIsometryConstant A 1 < 1` and `feasibleSet A b` nonempty, the range of any
sequence of regularized global minimizers with `0 < lam k` and `lam k → 0` is bornologically
bounded. -/
theorem isBounded_range_of_isRegLStarFSol_seq {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} (hδ : Matrix.rankIsometryConstant A 1 < 1)
    (hfeas : (feasibleSet A b).Nonempty)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hlam_tendsto : Filter.Tendsto lam Filter.atTop (nhds 0))
    {X : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hX : ∀ k, IsRegLStarFSol A b (lam k) (X k)) :
    Bornology.IsBounded (Set.range X) := by
  obtain ⟨B, _, hB⟩ :=
    isBounded_frobNorm_of_isRegLStarFSol_seq hδ hfeas hlam_pos hlam_tendsto hX
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨B, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← frobNorm_def]
  exact hB k

/-- Under `Matrix.rankIsometryConstant A 1 < 1` and `feasibleSet A b` nonempty, any sequence of
regularized global minimizers with `0 < lam k` and `lam k → 0` admits at least one accumulation
point. -/
theorem exists_mapClusterPt_of_isRegLStarFSol_seq {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} (hδ : Matrix.rankIsometryConstant A 1 < 1)
    (hfeas : (feasibleSet A b).Nonempty)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hlam_tendsto : Filter.Tendsto lam Filter.atTop (nhds 0))
    {X : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hX : ∀ k, IsRegLStarFSol A b (lam k) (X k)) :
    ∃ Xstar : Matrix (Fin m) (Fin n) ℝ, MapClusterPt Xstar Filter.atTop X := by
  obtain ⟨B, _, hB⟩ :=
    isBounded_frobNorm_of_isRegLStarFSol_seq hδ hfeas hlam_pos hlam_tendsto hX
  have hmem : Filter.map X Filter.atTop ≤ Filter.principal (Metric.closedBall 0 B) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    refine Filter.Eventually.of_forall fun k ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, ← frobNorm_def]
    exact hB k
  have hcomp : IsCompact (Metric.closedBall (0 : Matrix (Fin m) (Fin n) ℝ) B) :=
    isCompact_closedBall 0 B
  obtain ⟨Xstar, _, hcl⟩ := hcomp.exists_mapClusterPt hmem
  exact ⟨Xstar, hcl⟩

/-- **Unconstrained-to-constrained $L_{*-F}$ convergence** (`HasRankRIP` form): if `A` satisfies
`Matrix.HasRankRIP A 1 δ` with `δ < 1`, `feasibleSet A b` is nonempty, `0 < lam k`, `lam k → 0`,
and each `X k` globally minimizes `regLStarFObj A b (lam k)`, then `X` is bounded, admits at
least one accumulation point, and every accumulation point globally solves the exact constrained
$L_{*-F}$ problem. -/
theorem unconstrained_lStarF_convergence_of_hasRankRIP {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {δ : ℝ}
    (hRIP : Matrix.HasRankRIP A 1 δ) (hδ : δ < 1)
    (hfeas : (feasibleSet A b).Nonempty)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hlam_tendsto : Filter.Tendsto lam Filter.atTop (nhds 0))
    {X : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hX : ∀ k, IsRegLStarFSol A b (lam k) (X k)) :
    Bornology.IsBounded (Set.range X) ∧
      (∃ B : ℝ, ∀ k, frobNorm (X k) ≤ B) ∧
      (∃ Xstar : Matrix (Fin m) (Fin n) ℝ, MapClusterPt Xstar Filter.atTop X) ∧
      ∀ Xstar : Matrix (Fin m) (Fin n) ℝ,
        MapClusterPt Xstar Filter.atTop X → IsExactLStarFSol A b Xstar := by
  have hδ₁ : Matrix.rankIsometryConstant A 1 < 1 :=
    lt_of_le_of_lt ((Matrix.rankIsometryConstant_le_iff A 1).mpr hRIP) hδ
  obtain ⟨B, _, hB⟩ :=
    isBounded_frobNorm_of_hasRankRIP_one_isRegLStarFSol_seq hRIP hδ hfeas hlam_pos hlam_tendsto hX
  exact ⟨isBounded_range_of_isRegLStarFSol_seq hδ₁ hfeas hlam_pos hlam_tendsto hX,
    ⟨B, hB⟩,
    exists_mapClusterPt_of_isRegLStarFSol_seq hδ₁ hfeas hlam_pos hlam_tendsto hX,
    fun _ hcl ↦ isExactLStarFSol_of_mapClusterPt_isRegLStarFSol_seq hfeas hlam_pos hlam_tendsto
      hX hcl⟩

/-- **Unconstrained-to-constrained $L_{*-F}$ convergence**: if `Matrix.rankIsometryConstant A 1 < 1`
and `feasibleSet A b` is nonempty, then for `0 < lam k`, `lam k → 0`, and global minimizers `X k`
of `regLStarFObj A b (lam k)`, the sequence `X` is bounded, admits at least one accumulation
point, and every accumulation point globally solves the exact constrained $L_{*-F}$ problem. -/
theorem unconstrained_lStarF_convergence {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)}
    (hδ : Matrix.rankIsometryConstant A 1 < 1)
    (hfeas : (feasibleSet A b).Nonempty)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hlam_tendsto : Filter.Tendsto lam Filter.atTop (nhds 0))
    {X : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hX : ∀ k, IsRegLStarFSol A b (lam k) (X k)) :
    Bornology.IsBounded (Set.range X) ∧
      (∃ B : ℝ, ∀ k, frobNorm (X k) ≤ B) ∧
      (∃ Xstar : Matrix (Fin m) (Fin n) ℝ, MapClusterPt Xstar Filter.atTop X) ∧
      ∀ Xstar : Matrix (Fin m) (Fin n) ℝ,
        MapClusterPt Xstar Filter.atTop X → IsExactLStarFSol A b Xstar :=
  unconstrained_lStarF_convergence_of_hasRankRIP
    (Matrix.hasRankRIP_rankIsometryConstant A 1) hδ hfeas hlam_pos hlam_tendsto hX

/-- Existence of a global minimizer for the exact constrained $L_{*-F}$ problem whenever
`Matrix.rankIsometryConstant A 1 < 1` and `feasibleSet A b` is nonempty, obtained as a cluster
point of unconstrained regularized minimizers along `lam k = 1 / (k + 1)`. -/
theorem exists_isExactLStarFSol {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)}
    (hδ : Matrix.rankIsometryConstant A 1 < 1)
    (hfeas : (feasibleSet A b).Nonempty) :
    ∃ Xstar : Matrix (Fin m) (Fin n) ℝ, IsExactLStarFSol A b Xstar := by
  let lam : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ by positivity
  have hlam_tendsto : Filter.Tendsto lam Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose X hX using fun k ↦ exists_isRegLStarFSol b hδ (hlam_pos k)
  obtain ⟨_, _, ⟨Xstar, hcl⟩, hopt⟩ :=
    unconstrained_lStarF_convergence hδ hfeas hlam_pos hlam_tendsto hX
  exact ⟨Xstar, hopt Xstar hcl⟩

/-- Full-sequence convergence under uniqueness: if `X₀` uniquely solves the exact constrained
$L_{*-F}$ problem and `Matrix.rankIsometryConstant A 1 < 1`, then every sequence of regularized
global minimizers with `0 < lam k` and `lam k → 0` converges to `X₀`. -/
theorem tendsto_of_isUniqueExactLStarFSol {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {X₀ : Matrix (Fin m) (Fin n) ℝ}
    (hδ : Matrix.rankIsometryConstant A 1 < 1)
    (huniq : IsUniqueExactLStarFSol A b X₀)
    {lam : ℕ → ℝ} (hlam_pos : ∀ k, 0 < lam k)
    (hlam_tendsto : Filter.Tendsto lam Filter.atTop (nhds 0))
    {X : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hX : ∀ k, IsRegLStarFSol A b (lam k) (X k)) :
    Filter.Tendsto X Filter.atTop (nhds X₀) := by
  have hfeas : (feasibleSet A b).Nonempty := ⟨X₀, ((isUniqueExactLStarFSol_def A b X₀).mp huniq).1⟩
  obtain ⟨B, _, hB⟩ :=
    isBounded_frobNorm_of_isRegLStarFSol_seq hδ hfeas hlam_pos hlam_tendsto hX
  have hcomp : IsCompact (Metric.closedBall (0 : Matrix (Fin m) (Fin n) ℝ) B) :=
    isCompact_closedBall 0 B
  refine hcomp.tendsto_nhds_of_unique_mapClusterPt
    (Filter.Eventually.of_forall fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, ← frobNorm_def]
      exact hB k)
    fun Xstar _ hcl ↦ ?_
  have hsol :=
    isExactLStarFSol_of_mapClusterPt_isRegLStarFSol_seq hfeas hlam_pos hlam_tendsto hX hcl
  obtain ⟨h₀_feas, h₀_lt⟩ := (isUniqueExactLStarFSol_def A b X₀).mp huniq
  obtain ⟨hstar_feas, hstar_le⟩ := (isExactLStarFSol_def A b Xstar).mp hsol
  by_contra hne
  exact (hstar_le X₀ h₀_feas).not_gt (h₀_lt Xstar hstar_feas hne)

end UnconstrainedConvergence

end LowRankLStarF
