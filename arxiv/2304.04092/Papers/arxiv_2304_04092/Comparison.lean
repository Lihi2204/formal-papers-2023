module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Idema, C. Vuik, "A comparison of Krylov
   methods for Shifted Skew-Symmetric Systems", arXiv:2304.04092,
   https://arxiv.org/abs/2304.04092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.RestartedGMRES
public import Papers.arxiv_2304_04092.AdvectionDiffusion
public import Papers.arxiv_2304_04092.CGW
public import Papers.arxiv_2304_04092.GCR
public import Papers.arxiv_2304_04092.HWL
public import Papers.arxiv_2304_04092.MRS3

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theoretical Comparison of Krylov Solvers for Shifted Skew-Symmetric Systems

This module formalizes Section 4 and the theoretical
explanations referenced in Section 5 of R. Idema and C. Vuik, *A comparison of Krylov methods for
Shifted Skew-Symmetric Systems* (`arXiv:2304.04092`), comparing MRS^3, GMRES, Full GCR, Truncated
GCR / Orthomin(1), CGW, HWL, and CGNR.

## Main declarations

- **Method equivalences & finite termination**: `eq_of_isMinimalResidual_of_isUnit`,
  `mrs3Seq_vs_gmresIterate_and_fullGcrSeq_of_isUnit`,
  `mrs3Seq_eq_gmresIterate_eq_fullGcrSeq_eq_truncGcrSeq`,
  `sub_toEuclideanLin_mrs3Seq_eq_zero_of_card_le`, `fullGcrSeq_x_eq_initial_of_isSkewSymm`,
  `truncGcrSeq_x_eq_initial_of_isSkewSymm`, `skewSymm_gcr_breakdown_vs_mrs3`, `mrs3Seq_neg_eq`.
- **Small-`\alpha` GCR direction-norm scaling**: `fullGcrSeq_sss_step1_beta`,
  `fullGcrSeq_sss_step1_beta_mul_gamma`, `fullGcrVTilde_sss_step2_eq`,
  `fullGcrSeq_sss_step2_beta_eq`, `truncGcrSeq_sss_step2_beta_eq`, `fullGcrSeq_sss_step2_beta_le`,
  `tendsto_fullGcrSeq_sss_step2_beta_zero`, `tendsto_fullGcrSeq_sss_step2_beta_zero_of_x0_zero`,
  `tendsto_truncGcrSeq_sss_step2_beta_zero`.
- **Gutknecht--Rozložník identity & peak--plateau connection**:
  `inner_map_eq_zero_of_isMinimalResidual`, `norm_residual_isMinimalResidual_le_galerkin`,
  `gutknecht_rozloznik_residual_eq`, `tendsto_inv_sqrt_one_sub_sq`,
  `no_galerkin_of_minimalResidual_stagnation`, `norm_residual_mrs3Seq_lt_pred_of_ne_zero`.
- **MRS^3 vs. CGW and HWL/CGNR comparisons**: `mrs3Seq_vs_cgwSeq_residual_eq`,
  `mrs3Seq_vs_cgwSeq_neg_residual_eq`, `cgwSeq_step1_sss`, `mrs3Seq_step1_norm_residual_sss`,
  `tendsto_cgwSeq_step1_norm_residual_atTop`, `tendsto_mrs3Seq_step1_norm_residual`,
  `mrs3Seq_zero_alpha_odd_stagnation`, `l2CondNumber_transpose_mul_self`,
  `cgnrSeq_energyNorm_sub_le`, `cgnrSeq_norm_residual_le`, `cgnr_hwl_vs_mrs3_summary`.
- **Non-vacuity & separation witnesses**: `comparison_finTwoShiftedWitness`,
  `comparison_finTwoJ_zero_shift`, `comparison_advDiffMatFlat_two_two`.

## Source correspondence

Corresponds to `mrs3paper.tex` (`arXiv:2304.04092`):
- Section 4 (`\label{sec:solver_comparison}`, lines 1012--1102):
  - `x_j^{MRS3} = x_j^{GMRES} = x_j^{GCR}` and Orthomin(1) collapse:
    `mrs3Seq_vs_gmresIterate_and_fullGcrSeq_of_isUnit`,
    `mrs3Seq_eq_gmresIterate_eq_fullGcrSeq_eq_truncGcrSeq`,
    `sub_toEuclideanLin_mrs3Seq_eq_zero_of_card_le`.
  - GCR skew-symmetric breakdown (`\alpha = 0`) vs. small-`\alpha` direction scaling:
    `skewSymm_gcr_breakdown_vs_mrs3`, `fullGcrVTilde_sss_step2_eq`,
    `fullGcrSeq_sss_step2_beta_le`, `tendsto_fullGcrSeq_sss_step2_beta_zero`,
    `tendsto_truncGcrSeq_sss_step2_beta_zero`.
  - `\eqref{eq:relation_mr_galerkin}` Gutknecht--Rozložník identity and peak--plateau connection:
    `gutknecht_rozloznik_residual_eq`, `tendsto_inv_sqrt_one_sub_sq`,
    `no_galerkin_of_minimalResidual_stagnation`, `mrs3Seq_vs_cgwSeq_residual_eq`,
    `mrs3Seq_vs_cgwSeq_neg_residual_eq`.
  - Small-`\alpha` CGW peak vs. MRS^3 odd-step stagnation (Section 4 & Section 5.3):
    `cgwSeq_step1_sss`, `mrs3Seq_step1_norm_residual_sss`,
    `tendsto_cgwSeq_step1_norm_residual_atTop`, `mrs3Seq_zero_alpha_odd_stagnation`.
  - CGNR / HWL normal-equations conditioning (`\kappa_2(A^T A) = \kappa_2(A)^2`) and
    Table `\ref{tab:solver_properties}` optimality/applicability properties:
    `l2CondNumber_transpose_mul_self`, `cgnrSeq_energyNorm_sub_le`, `cgnrSeq_norm_residual_le`,
    `cgnr_hwl_vs_mrs3_summary`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix Filter
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2304_04092

section Helpers

private lemma inv_toEuclideanLin_apply {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : IsUnit A) (v : EuclideanSpace ℝ I) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v ∧
      A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul A hdet, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv A hdet, toLpLin_one, LinearMap.id_apply]⟩

private lemma one_toEuclideanLin_apply {I : Type*} [Fintype I] [DecidableEq I]
    (v : EuclideanSpace ℝ I) :
    (1 : Matrix I I ℝ).toEuclideanLin v = v := by
  ext i; simp [toEuclideanLin]

private lemma norm_toEuclideanLin_le {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (v : EuclideanSpace ℝ I) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  simpa only [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
    (toEuclideanCLM (n := I) (𝕜 := ℝ) A).le_opNorm v

private lemma continuous_sss_r0 {I : Type*} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I) :
    Continuous (fun α : ℝ ↦ b - (α • (1 : Matrix I I ℝ) + S).toEuclideanLin x₀) := by
  have h : (fun α : ℝ ↦ b - (α • (1 : Matrix I I ℝ) + S).toEuclideanLin x₀) =
      fun α : ℝ ↦ (b - S.toEuclideanLin x₀) - α • x₀ := by
    funext α
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      one_toEuclideanLin_apply]
    abel
  rw [h]
  exact continuous_const.sub (continuous_id.smul continuous_const)

private lemma map_krylovSubspace_le_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Module.End ℝ E) (v : E) (k : ℕ) :
    (f.krylovSubspace v k).map f ≤ f.krylovSubspace v (k + 1) := by
  rw [Module.End.krylovSubspace_def, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
  change f ((f ^ j) v) ∈ f.krylovSubspace v (k + 1)
  rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']
  exact f.pow_apply_mem_krylovSubspace v (Nat.succ_lt_succ hj)

private lemma krylovSubspace_succ_eq_sup_pow {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Module.End ℝ E) (v : E) (k : ℕ) :
    f.krylovSubspace v (k + 1) = f.krylovSubspace v k ⊔ (ℝ ∙ (f ^ k) v) := by
  refine le_antisymm ?_ (sup_le (f.krylovSubspace_mono v (Nat.le_succ k))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (f.pow_apply_mem_krylovSubspace v (Nat.lt_succ_self k))))
  rw [Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · exact Submodule.mem_sup_left (f.pow_apply_mem_krylovSubspace v hlt)
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

private lemma neg_pow_neg_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Module.End ℝ E) (v : E) :
    ∀ j : ℕ, ((-f) ^ j) (-v) = ((-1 : ℝ) ^ (j + 1)) • (f ^ j) v
  | 0 => by simp
  | j + 1 => by
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, neg_pow_neg_apply f v j,
        LinearMap.neg_apply, map_smul, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
        ← pow_succ', pow_succ (-1 : ℝ) (j + 1), mul_neg, mul_one, neg_smul]

private lemma neg_one_pow_succ_sq (j : ℕ) :
    ((-1 : ℝ) ^ (j + 1)) * ((-1 : ℝ) ^ (j + 1)) = 1 := by
  rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

private lemma krylovSubspace_neg_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : Module.End ℝ E) (v : E) (k : ℕ) :
    Module.End.krylovSubspace (-f) (-v) k = Module.End.krylovSubspace f v k := by
  refine le_antisymm ?_ ?_ <;> rw [Module.End.krylovSubspace_def, Submodule.span_le]
  · rintro _ ⟨j, hj, rfl⟩
    dsimp only
    rw [neg_pow_neg_apply]
    exact Submodule.smul_mem _ _ (f.pow_apply_mem_krylovSubspace v hj)
  · rintro _ ⟨j, hj, rfl⟩
    dsimp only
    have heq : (f ^ j) v = ((-1 : ℝ) ^ (j + 1)) • (((-f) ^ j) (-v)) := by
      rw [neg_pow_neg_apply, smul_smul, neg_one_pow_succ_sq, one_smul]
    rw [heq]
    exact Submodule.smul_mem _ _ ((-f).pow_apply_mem_krylovSubspace (-v) hj)

end Helpers

/-! ### 1. Method Equivalences, Finite Termination, and GCR Breakdown -/

section MethodEquivalences

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Uniqueness of minimal-residual approximations over `x₀ + K_k(A, b - A x₀)` when `IsUnit A`. -/
theorem eq_of_isMinimalResidual_of_isUnit {A : Matrix I I ℝ} (hA : IsUnit A)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) {y₁ y₂ : EuclideanSpace ℝ I}
    (hy₁_mem : y₁ - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k)
    (hy₁_min : ∀ y : EuclideanSpace ℝ I,
      y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k →
      ‖b - A.toEuclideanLin y₁‖ ≤ ‖b - A.toEuclideanLin y‖)
    (hy₂_mem : y₂ - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k)
    (hy₂_min : ∀ y : EuclideanSpace ℝ I,
      y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k →
      ‖b - A.toEuclideanLin y₂‖ ≤ ‖b - A.toEuclideanLin y‖) :
    y₁ = y₂ := by
  set u := b - A.toEuclideanLin y₁
  set v := b - A.toEuclideanLin y₂
  have hnorm_eq : ‖u‖ = ‖v‖ := le_antisymm (hy₁_min y₂ hy₂_mem) (hy₂_min y₁ hy₁_mem)
  have hmid_mem : (2⁻¹ : ℝ) • (y₁ + y₂) - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k := by
    have hdiff : (2⁻¹ : ℝ) • (y₁ + y₂) - x₀ = (2⁻¹ : ℝ) • ((y₁ - x₀) + (y₂ - x₀)) := by
      simp only [smul_add]; module
    rw [hdiff]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hy₁_mem hy₂_mem)
  have hmid_le : ‖u‖ ≤ ‖b - A.toEuclideanLin ((2⁻¹ : ℝ) • (y₁ + y₂))‖ := hy₁_min _ hmid_mem
  have huv_add : u + v = (2 : ℝ) • (b - A.toEuclideanLin ((2⁻¹ : ℝ) • (y₁ + y₂))) := by
    simp only [u, v, map_smul, map_add]; module
  have hnorm_add : 2 * ‖u‖ ≤ ‖u + v‖ := by
    rw [huv_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hmid_le (by norm_num)
  have hpar := parallelogram_law_with_norm ℝ u v
  have hsq_add : 4 * ‖u‖ ^ 2 ≤ ‖u + v‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hnorm_add 2]
  have huv_zero : u - v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by have hnv : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by rw [hnorm_eq]
        linarith [hpar, hsq_add, hnv]) (sq_nonneg _)))
  have hA_diff : A.toEuclideanLin (y₁ - y₂) = 0 := by
    have hsub : u - v = A.toEuclideanLin y₂ - A.toEuclideanLin y₁ := by simp only [u, v]; abel
    rw [huv_zero, eq_comm, sub_eq_zero] at hsub
    rw [map_sub, sub_eq_zero, hsub]
  exact sub_eq_zero.mp (by rw [← (inv_toEuclideanLin_apply hA (y₁ - y₂)).1, hA_diff, map_zero])

/-- General invertible equivalence across all shifts `\alpha \in \mathbb{R}`: `mrs3Seq` coincides
with `gmresIterate` everywhere and with `fullGcrSeq` whenever GCR does not break down up to step
`k`. -/
theorem mrs3Seq_vs_gmresIterate_and_fullGcrSeq_of_isUnit {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (hunit : IsUnit A) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (mrs3Seq A α b x₀ k).x = A.gmresIterate b x₀ k ∧
      ((∀ m, 1 ≤ m → m ≤ k → (fullGcrSeq A b x₀ m).β ≠ 0) →
        (mrs3Seq A α b x₀ k).x = (fullGcrSeq A b x₀ k).x) :=
  ⟨mrs3Seq_x_eq_gmresIterate hA hunit b x₀ k, fun hβ ↦ by
    rw [mrs3Seq_x_eq_gmresIterate hA hunit b x₀ k, fullGcrSeq_x_eq_gmresIterate hunit b x₀ k hβ]⟩

/-- For shifted skew-symmetric `A` with nonzero shift `α ≠ 0`, `MRS^3`, `GMRES`, Full `GCR`, and
Truncated `GCR` / `Orthomin(1)` generate identical iterates at every iteration `k`. -/
theorem mrs3Seq_eq_gmresIterate_eq_fullGcrSeq_eq_truncGcrSeq {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (hα : α ≠ 0) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (mrs3Seq A α b x₀ k).x = A.gmresIterate b x₀ k ∧
      A.gmresIterate b x₀ k = (fullGcrSeq A b x₀ k).x ∧
      (fullGcrSeq A b x₀ k).x = (truncGcrSeq A b x₀ k).x := by
  have hunit := hA.isUnit_of_ne_zero hα
  exact ⟨mrs3Seq_x_eq_gmresIterate hA hunit b x₀ k,
    (fullGcrSeq_x_eq_gmresIterate_of_ne_zero hA hα b x₀ k).symm,
    (truncGcrSeq_eq_fullGcrSeq_of_ne_zero hA hα b x₀ k ▸ rfl)⟩

/-- Exact finite termination of `MRS^3`: for invertible shifted skew-symmetric `A` and `k ≥ |I|`,
`b - A x_k = 0` and `\varepsilon_k = 0`. -/
theorem sub_toEuclideanLin_mrs3Seq_eq_zero_of_card_le {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (hunit : IsUnit A) (b x₀ : EuclideanSpace ℝ I)
    {k : ℕ} (hk : Fintype.card I ≤ k) :
    b - A.toEuclideanLin (mrs3Seq A α b x₀ k).x = 0 ∧ (mrs3Seq A α b x₀ k).ε = 0 := by
  have hres : b - A.toEuclideanLin (mrs3Seq A α b x₀ k).x = 0 := by
    rw [mrs3Seq_x_eq_gmresIterate hA hunit b x₀ k]
    exact Matrix.sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hunit b x₀ hk
  refine ⟨hres, abs_eq_zero.mp ?_⟩
  rw [← (norm_residual_mrs3Seq hA hunit b x₀ k).2, hres, norm_zero]

/-- Complete freeze of Full GCR on any skew-symmetric matrix `S` (`α = 0`): for all `k`,
`x_k = x₀`, `r_k = b - S x₀`, `γ_k = 0` (`1 ≤ k`), and `β_k = 0` (`2 ≤ k`). -/
theorem fullGcrSeq_x_eq_initial_of_isSkewSymm {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) :
    ∀ k : ℕ,
      (fullGcrSeq S b x₀ k).x = x₀ ∧
      (fullGcrSeq S b x₀ k).r = b - S.toEuclideanLin x₀ ∧
      (1 ≤ k → (fullGcrSeq S b x₀ k).γ = 0) ∧
      (2 ≤ k → (fullGcrSeq S b x₀ k).β = 0)
  | 0 => ⟨by simp, by simp, fun h ↦ by omega, fun h ↦ by omega⟩
  | 1 => by
      have hbk := fullGcrSeq_skewSymm_breakdown hS b x₀
      have hsucc := fullGcrSeq_succ S b x₀ 0
      have hx1 : (fullGcrSeq S b x₀ 1).x = x₀ := by
        have hstep : (fullGcrSeq S b x₀ 1).x = (fullGcrSeq S b x₀ 0).x +
            (fullGcrSeq S b x₀ 1).γ • (fullGcrSeq S b x₀ 1).s := by simp only [hsucc]
        rw [hstep, hbk.1, zero_smul, add_zero, fullGcrSeq_zero]
      exact ⟨hx1, by rw [fullGcrSeq_r_eq_sub, hx1], fun _ ↦ hbk.1, fun h ↦ by omega⟩
  | k + 2 => by
      obtain ⟨ihx, _, ihγ, _⟩ := fullGcrSeq_x_eq_initial_of_isSkewSymm hS b x₀ (k + 1)
      have hβ_curr := fullGcrSeq_beta_succ_eq_zero_of_gamma_eq_zero S b x₀
        (Nat.succ_pos k) (ihγ (Nat.succ_pos k))
      have hsucc := fullGcrSeq_succ S b x₀ (k + 1)
      have hv0 := fullGcrSeq_v_eq_zero_of_beta_eq_zero S b x₀ (by omega) hβ_curr
      have hγ_curr : (fullGcrSeq S b x₀ (k + 2)).γ = 0 := by
        have hγd : (fullGcrSeq S b x₀ (k + 2)).γ =
            ⟪(fullGcrSeq S b x₀ (k + 1)).r, (fullGcrSeq S b x₀ (k + 2)).v⟫_ℝ := by
          simp only [hsucc]
        rw [hγd, hv0, inner_zero_right]
      have hx_curr : (fullGcrSeq S b x₀ (k + 2)).x = x₀ := by
        have hstep : (fullGcrSeq S b x₀ (k + 2)).x = (fullGcrSeq S b x₀ (k + 1)).x +
            (fullGcrSeq S b x₀ (k + 2)).γ • (fullGcrSeq S b x₀ (k + 2)).s := by
          simp only [hsucc]
        rw [hstep, hγ_curr, zero_smul, add_zero, ihx]
      exact ⟨hx_curr, by rw [fullGcrSeq_r_eq_sub, hx_curr], fun _ ↦ hγ_curr, fun _ ↦ hβ_curr⟩

/-- Period-2 freeze of Truncated GCR / Orthomin(1) on any skew-symmetric matrix `S` (`α = 0`): for
all `k`, `x_k = x₀`, `r_k = b - S x₀`, `γ_k = 0` (`1 ≤ k`), and `truncGcrSeq S b x₀ (k + 2) =
truncGcrSeq S b x₀ k` (`k ≥ 1`), so `β_{2m+2} = 0`. -/
theorem truncGcrSeq_x_eq_initial_of_isSkewSymm {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) :
    ∀ k : ℕ,
      (truncGcrSeq S b x₀ k).x = x₀ ∧
      (truncGcrSeq S b x₀ k).r = b - S.toEuclideanLin x₀ ∧
      (1 ≤ k → (truncGcrSeq S b x₀ k).γ = 0) ∧
      (1 ≤ k → truncGcrSeq S b x₀ (k + 2) = truncGcrSeq S b x₀ k)
  | 0 => ⟨by simp, by simp, fun h ↦ by omega, fun h ↦ by omega⟩
  | 1 => by
      have h1 := truncGcrSeq_eq_fullGcrSeq_le_two S b x₀ 1 (by omega)
      have h2 := truncGcrSeq_eq_fullGcrSeq_le_two S b x₀ 2 (by omega)
      have hbk := fullGcrSeq_skewSymm_breakdown hS b x₀
      have hfg1 := fullGcrSeq_x_eq_initial_of_isSkewSymm hS b x₀ 1
      have hfg2 := fullGcrSeq_x_eq_initial_of_isSkewSymm hS b x₀ 2
      have hst2_v : (truncGcrSeq S b x₀ 2).v = 0 := by
        rw [h2]; exact fullGcrSeq_v_eq_zero_of_beta_eq_zero S b x₀ (by omega) hbk.2.2
      have hst2_r : (truncGcrSeq S b x₀ 2).r = b - S.toEuclideanLin x₀ := h2 ▸ hfg2.2.1
      have hst2_x : (truncGcrSeq S b x₀ 2).x = x₀ := h2 ▸ hfg2.1
      have h3_eq_1 : truncGcrSeq S b x₀ 3 = truncGcrSeq S b x₀ 1 := by
        rw [truncGcrSeq_succ, truncGcrStep_def, hst2_v, hst2_r, hst2_x]
        simp only [inner_zero_left, zero_smul, sub_zero]
        rw [truncGcrSeq_succ, truncGcrSeq_zero, truncGcrStep_def]; simp
      refine ⟨h1 ▸ hfg1.1, h1 ▸ hfg1.2.1, fun _ ↦ h1 ▸ hbk.1, fun _ ↦ h3_eq_1⟩
  | 2 => by
      have h2 := truncGcrSeq_eq_fullGcrSeq_le_two S b x₀ 2 (by omega)
      have hfg2 := fullGcrSeq_x_eq_initial_of_isSkewSymm hS b x₀ 2
      have ih1 := (truncGcrSeq_x_eq_initial_of_isSkewSymm hS b x₀ 1).2.2.2 le_rfl
      have h4_eq_2 : truncGcrSeq S b x₀ 4 = truncGcrSeq S b x₀ 2 := by
        rw [show (4 : ℕ) = 3 + 1 from rfl, truncGcrSeq_succ, ih1, ← truncGcrSeq_succ]
      exact ⟨h2 ▸ hfg2.1, h2 ▸ hfg2.2.1, fun _ ↦ h2 ▸ hfg2.2.2.1 (by omega), fun _ ↦ h4_eq_2⟩
  | k + 3 => by
      obtain ⟨ihx, ihr, ihγ, ih2⟩ := truncGcrSeq_x_eq_initial_of_isSkewSymm hS b x₀ (k + 1)
      have ih_succ := (truncGcrSeq_x_eq_initial_of_isSkewSymm hS b x₀ (k + 2)).2.2.2 (by omega)
      have heq : truncGcrSeq S b x₀ (k + 3) = truncGcrSeq S b x₀ (k + 1) := ih2 (by omega)
      have hshift : truncGcrSeq S b x₀ (k + 5) = truncGcrSeq S b x₀ (k + 3) := by
        rw [show k + 5 = (k + 4) + 1 from rfl, truncGcrSeq_succ, ih_succ, ← truncGcrSeq_succ]
      exact ⟨heq ▸ ihx, heq ▸ ihr, fun _ ↦ heq ▸ ihγ (by omega), fun _ ↦ hshift⟩

/-- Skew-symmetric (`α = 0`) separation between GCR and `MRS^3`: for invertible skew-symmetric
`S` and `r₀ = b - S x₀ ≠ 0`, both Full GCR and Truncated GCR freeze at `x₀` (`γ₁ = 0`, `β₂ = 0`),
whereas `MRS^3` strictly decreases the residual norm by step 2 and reaches exact solution `0`
residual by step `|I|`. -/
theorem skewSymm_gcr_breakdown_vs_mrs3 {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (hunit : IsUnit S) (b x₀ : EuclideanSpace ℝ I) (hr₀ : b - S.toEuclideanLin x₀ ≠ 0) :
    ((fullGcrSeq S b x₀ 1).γ = 0 ∧ (fullGcrSeq S b x₀ 2).β = 0 ∧
      ∀ k : ℕ, (fullGcrSeq S b x₀ k).x = x₀ ∧ (truncGcrSeq S b x₀ k).x = x₀) ∧
      ‖b - S.toEuclideanLin (mrs3Seq S 0 b x₀ 2).x‖ < ‖b - S.toEuclideanLin x₀‖ ∧
      ∀ k : ℕ, Fintype.card I ≤ k → b - S.toEuclideanLin (mrs3Seq S 0 b x₀ k).x = 0 := by
  have hS0 : IsShiftedSkewSymm S 0 := ⟨S, hS, by simp⟩
  set r₀ := b - S.toEuclideanLin x₀
  have hSr₀ : S.toEuclideanLin r₀ ≠ 0 := fun h ↦ hr₀ (by
    calc r₀ = S⁻¹.toEuclideanLin (S.toEuclideanLin r₀) := (inv_toEuclideanLin_apply hunit r₀).1.symm
      _ = 0 := by rw [h, map_zero])
  have hSSr₀ : S.toEuclideanLin (S.toEuclideanLin r₀) ≠ 0 := fun h ↦ hSr₀ (by
    calc S.toEuclideanLin r₀ = S⁻¹.toEuclideanLin (S.toEuclideanLin (S.toEuclideanLin r₀)) :=
          (inv_toEuclideanLin_apply hunit _).1.symm
      _ = 0 := by rw [h, map_zero])
  have hden_pos : 0 < ‖S.toEuclideanLin (S.toEuclideanLin r₀)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hSSr₀)
  set t : ℝ := ‖S.toEuclideanLin r₀‖ ^ 2 / ‖S.toEuclideanLin (S.toEuclideanLin r₀)‖ ^ 2
  set y : EuclideanSpace ℝ I := x₀ + (-t) • S.toEuclideanLin r₀
  have hy_mem : y - x₀ ∈ Module.End.krylovSubspace S.toEuclideanLin r₀ 2 := by
    rw [show y - x₀ = (-t) • S.toEuclideanLin r₀ by simp [y]]
    exact Submodule.smul_mem _ _ (Module.End.pow_apply_mem_krylovSubspace (k := 2) (j := 1)
      S.toEuclideanLin r₀ (by omega))
  have hinner_rS2 : ⟪r₀, S.toEuclideanLin (S.toEuclideanLin r₀)⟫_ℝ =
      -‖S.toEuclideanLin r₀‖ ^ 2 := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, hS.transpose_eq, map_neg, LinearMap.neg_apply,
      inner_neg_left, real_inner_self_eq_norm_sq]
  have hy_sq : ‖b - S.toEuclideanLin y‖ ^ 2 = ‖r₀‖ ^ 2 -
      ‖S.toEuclideanLin r₀‖ ^ 4 / ‖S.toEuclideanLin (S.toEuclideanLin r₀)‖ ^ 2 := by
    have hres : b - S.toEuclideanLin y = r₀ + t • S.toEuclideanLin (S.toEuclideanLin r₀) := by
      simp only [y, r₀, map_add, map_smul, neg_smul, map_neg]; abel
    rw [hres, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
      hinner_rS2, mul_pow]
    dsimp only [t]; field_simp [hden_pos.ne']; ring
  have hlt_sq : ‖b - S.toEuclideanLin y‖ ^ 2 < ‖r₀‖ ^ 2 := by
    rw [hy_sq, sub_lt_self_iff]
    exact div_pos (pow_pos (norm_pos_iff.mpr hSr₀) 4) hden_pos
  have hlt_y : ‖b - S.toEuclideanLin y‖ < ‖r₀‖ := by
    nlinarith [norm_nonneg (b - S.toEuclideanLin y), norm_nonneg r₀]
  have hmin : ‖b - S.toEuclideanLin (mrs3Seq S 0 b x₀ 2).x‖ ≤ ‖b - S.toEuclideanLin y‖ := by
    rw [mrs3Seq_x_eq_gmresIterate hS0 hunit b x₀ 2]
    exact (Matrix.isLeast_norm_sub_gmresIterate hunit b x₀ 2).2 ⟨y, hy_mem, rfl⟩
  have hbk := fullGcrSeq_skewSymm_breakdown hS b x₀
  refine ⟨⟨hbk.1, hbk.2.2, fun k ↦ ⟨(fullGcrSeq_x_eq_initial_of_isSkewSymm hS b x₀ k).1,
      (truncGcrSeq_x_eq_initial_of_isSkewSymm hS b x₀ k).1⟩⟩,
    hmin.trans_lt hlt_y, fun k hk ↦ (sub_toEuclideanLin_mrs3Seq_eq_zero_of_card_le hS0 hunit
      b x₀ hk).1⟩

/-- Negation invariance of `MRS^3`: solving `-A x = -b` (shift `-α`) produces the exact same
iterates `x_k` and residual scalars `\varepsilon_k` as solving `A x = b` (shift `α`). -/
theorem mrs3Seq_neg_eq {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α)
    (hunit : IsUnit A) (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (mrs3Seq (-A) (-α) (-b) x₀ k).x = (mrs3Seq A α b x₀ k).x ∧
      (mrs3Seq (-A) (-α) (-b) x₀ k).ε = (mrs3Seq A α b x₀ k).ε := by
  have hAn := hA.neg
  have hunitn := hunit.neg
  have hm := (Matrix.isGMRESSeq_iff.mp (isGMRESSeq_mrs3Seq hA hunit b x₀)).2 k
  have hmn := (Matrix.isGMRESSeq_iff.mp (isGMRESSeq_mrs3Seq hAn hunitn (-b) x₀)).2 k
  have hneg : ∀ y : EuclideanSpace ℝ I,
      -b - (-A).toEuclideanLin y = -(b - A.toEuclideanLin y) := fun y ↦ by
    simp only [map_neg, LinearMap.neg_apply]; abel
  have hK : Module.End.krylovSubspace (-A).toEuclideanLin (-b - (-A).toEuclideanLin x₀) k =
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k := by
    have hlin : (-A).toEuclideanLin = -A.toEuclideanLin := by ext x i; simp [toEuclideanLin]
    rw [hneg x₀, hlin, krylovSubspace_neg_eq]
  have hmemn : (mrs3Seq (-A) (-α) (-b) x₀ k).x - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k := by
    simpa only [hK] using hmn.1
  have hminn : ∀ y : EuclideanSpace ℝ I,
      y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k →
      ‖b - A.toEuclideanLin (mrs3Seq (-A) (-α) (-b) x₀ k).x‖ ≤ ‖b - A.toEuclideanLin y‖ := by
    intro y hy
    simpa only [hneg, norm_neg] using hmn.2 y (by simpa only [hK] using hy)
  have hx : (mrs3Seq (-A) (-α) (-b) x₀ k).x = (mrs3Seq A α b x₀ k).x :=
    eq_of_isMinimalResidual_of_isUnit hunit b x₀ k hmemn hminn hm.1 hm.2
  have hnr1 := norm_residual_mrs3Seq hA hunit b x₀ k
  have hnr2 := norm_residual_mrs3Seq hAn hunitn (-b) x₀ k
  have hle1 : (mrs3Seq A α b x₀ k).ε ≤ 0 := by
    rw [hnr1.1]
    exact mrs3ResScalar_nonpos α _ (norm_nonneg _) k fun m _ _ ↦ lanczosBeta_nonneg _ _ m
  have hle2 : (mrs3Seq (-A) (-α) (-b) x₀ k).ε ≤ 0 := by
    rw [hnr2.1]
    exact mrs3ResScalar_nonpos (-α) _ (norm_nonneg _) k fun m _ _ ↦ lanczosBeta_nonneg _ _ m
  have habs_eq : |(mrs3Seq (-A) (-α) (-b) x₀ k).ε| = |(mrs3Seq A α b x₀ k).ε| := by
    rw [← hnr2.2, ← hnr1.2, hx, hneg, norm_neg]
  rw [abs_of_nonpos hle2, abs_of_nonpos hle1] at habs_eq
  exact ⟨hx, by linarith⟩

end MethodEquivalences

/-! ### 2. Small-`\alpha` GCR Direction-Norm Scaling -/

section SmallAlphaGCR

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Step-1 GCR direction norm on a shifted skew-symmetric matrix `A = α • 1 + S`:
`β₁ ^ 2 = α ^ 2 * ‖r₀‖ ^ 2 + ‖S r₀‖ ^ 2` and `β₁ = √(α ^ 2 * ‖r₀‖ ^ 2 + ‖S r₀‖ ^ 2)`. -/
theorem fullGcrSeq_sss_step1_beta (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) :
    let r₀ := b - (α • (1 : Matrix I I ℝ) + S).toEuclideanLin x₀
    (fullGcrSeq (α • (1 : Matrix I I ℝ) + S) b x₀ 1).β ^ 2 =
        α ^ 2 * ‖r₀‖ ^ 2 + ‖S.toEuclideanLin r₀‖ ^ 2 ∧
      (fullGcrSeq (α • (1 : Matrix I I ℝ) + S) b x₀ 1).β =
        Real.sqrt (α ^ 2 * ‖r₀‖ ^ 2 + ‖S.toEuclideanLin r₀‖ ^ 2) := by
  intro r₀
  have hβ1 : (fullGcrSeq (α • (1 : Matrix I I ℝ) + S) b x₀ 1).β =
      ‖(α • (1 : Matrix I I ℝ) + S).toEuclideanLin r₀‖ := by
    rw [fullGcrSeq_succ, fullGcrVTilde_succ]; simp [r₀]
  have hsq : (fullGcrSeq (α • (1 : Matrix I I ℝ) + S) b x₀ 1).β ^ 2 =
      α ^ 2 * ‖r₀‖ ^ 2 + ‖S.toEuclideanLin r₀‖ ^ 2 := by
    rw [hβ1, norm_toEuclideanLin_sq_of_skew hS α r₀]
  have hβ1_nn : 0 ≤ (fullGcrSeq (α • (1 : Matrix I I ℝ) + S) b x₀ 1).β := hβ1 ▸ norm_nonneg _
  exact ⟨hsq, by rw [← hsq, Real.sqrt_sq hβ1_nn]⟩

/-- Step-1 GCR product identity on a shifted skew-symmetric matrix `A = α • 1 + S`:
`β₁ * γ₁ = α * ‖r₀‖ ^ 2`. -/
theorem fullGcrSeq_sss_step1_beta_mul_gamma (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) :
    let A := α • (1 : Matrix I I ℝ) + S
    (fullGcrSeq A b x₀ 1).β * (fullGcrSeq A b x₀ 1).γ =
      α * ‖b - A.toEuclideanLin x₀‖ ^ 2 := by
  intro A
  rw [fullGcrSeq_beta_mul_gamma A b x₀ le_rfl, fullGcrSeq_zero]
  exact (isShiftedSkewSymm_smul_one_add α hS).inner_toEuclideanLin_self_eq _

/-- Exact unconditional formula for the step-2 pre-normalization GCR direction vector on
`A = α • 1 + S`: `fullGcrVTilde A b x₀ 2 = -γ₁ • S v₁`. -/
theorem fullGcrVTilde_sss_step2_eq (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) :
    let A := α • (1 : Matrix I I ℝ) + S
    fullGcrVTilde A b x₀ 2 =
      -((fullGcrSeq A b x₀ 1).γ • S.toEuclideanLin (fullGcrSeq A b x₀ 1).v) := by
  intro A
  set st1 := fullGcrSeq A b x₀ 1
  rw [fullGcrVTilde_succ, Finset.Icc_self, Finset.sum_singleton]
  have hr1 : st1.r = (b - A.toEuclideanLin x₀) - st1.γ • st1.v := by
    have hsucc := fullGcrSeq_succ A b x₀ 0
    have hr' : st1.r = (fullGcrSeq A b x₀ 0).r - st1.γ • st1.v := by
      dsimp only [st1]; simp only [hsucc]
    simpa [fullGcrSeq_zero] using hr'
  have hAr0 : A.toEuclideanLin (b - A.toEuclideanLin x₀) = st1.β • st1.v := by
    rw [fullGcrSeq_beta_smul_v A b x₀ le_rfl, fullGcrVTilde_succ]; simp
  have hAv1 : A.toEuclideanLin st1.v = α • st1.v + S.toEuclideanLin st1.v := by
    simp [A, map_add, map_smul]
  rw [hr1, map_sub, map_smul, hAr0, hAv1]
  by_cases hβ0 : st1.β = 0
  · have hv0 : st1.v = 0 := fullGcrSeq_v_eq_zero_of_beta_eq_zero A b x₀ le_rfl hβ0
    simp [hβ0, hv0]
  · have hv_norm : ‖st1.v‖ = 1 := fullGcrSeq_norm_v_eq_one A b x₀ le_rfl hβ0
    dsimp only [st1] at *
    have hvv : ⟪(fullGcrSeq A b x₀ 1).v, (fullGcrSeq A b x₀ 1).v⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
    have hvSv : ⟪(fullGcrSeq A b x₀ 1).v, S.toEuclideanLin (fullGcrSeq A b x₀ 1).v⟫_ℝ = 0 :=
      hS.inner_toEuclideanLin_self_eq_zero _
    simp only [inner_sub_right, inner_smul_right, inner_add_right, hvv, hvSv, mul_one, add_zero]
    module

/-- Exact step-2 GCR direction norm on `A = α • 1 + S`:
`β₂ = |γ₁| * ‖S v₁‖` (equivalently `β₂ = |α| * ‖r₀‖ ^ 2 / β₁ * ‖S v₁‖` when `β₁ ≠ 0`). -/
theorem fullGcrSeq_sss_step2_beta_eq (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) :
    let A := α • (1 : Matrix I I ℝ) + S
    (fullGcrSeq A b x₀ 2).β =
        |(fullGcrSeq A b x₀ 1).γ| * ‖S.toEuclideanLin (fullGcrSeq A b x₀ 1).v‖ ∧
      ((fullGcrSeq A b x₀ 1).β ≠ 0 →
        (fullGcrSeq A b x₀ 2).β =
          (|α| * ‖b - A.toEuclideanLin x₀‖ ^ 2 / (fullGcrSeq A b x₀ 1).β) *
            ‖S.toEuclideanLin (fullGcrSeq A b x₀ 1).v‖) := by
  intro A
  have hβ2 : (fullGcrSeq A b x₀ 2).β = ‖fullGcrVTilde A b x₀ 2‖ := by
    have hsucc := fullGcrSeq_succ A b x₀ 1; simp only [hsucc]
  rw [hβ2, fullGcrVTilde_sss_step2_eq α hS b x₀, norm_neg, norm_smul, Real.norm_eq_abs]
  refine ⟨rfl, fun hβ1 ↦ ?_⟩
  have hγ : (fullGcrSeq A b x₀ 1).γ = α * ‖b - A.toEuclideanLin x₀‖ ^ 2 / (fullGcrSeq A b x₀ 1).β :=
    eq_div_of_mul_eq hβ1 (by linarith [fullGcrSeq_sss_step1_beta_mul_gamma α hS b x₀])
  have hβ1_nn : 0 ≤ (fullGcrSeq A b x₀ 1).β := by
    rw [(fullGcrSeq_sss_step1_beta α hS b x₀).2]; positivity
  rw [hγ, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖b - A.toEuclideanLin x₀‖),
    abs_of_nonneg hβ1_nn]

/-- Identical step-2 direction norm for Truncated GCR / Orthomin(1) (`truncGcrSeq`). -/
theorem truncGcrSeq_sss_step2_beta_eq (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) :
    let A := α • (1 : Matrix I I ℝ) + S
    (truncGcrSeq A b x₀ 2).β =
      |(truncGcrSeq A b x₀ 1).γ| * ‖S.toEuclideanLin (truncGcrSeq A b x₀ 1).v‖ := by
  intro A
  rw [truncGcrSeq_eq_fullGcrSeq_le_two A b x₀ 1 (by omega),
    truncGcrSeq_eq_fullGcrSeq_le_two A b x₀ 2 (by omega)]
  exact (fullGcrSeq_sss_step2_beta_eq α hS b x₀).1

/-- Linear small-`α` upper bound on step-2 GCR direction norm:
`β₂ ≤ |α| * (‖r₀‖ ^ 2 / ‖S r₀‖) * ‖S‖` whenever `S r₀ ≠ 0` (and `β₂ = 0` when `S r₀ = 0`). -/
theorem fullGcrSeq_sss_step2_beta_le (α : ℝ) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) :
    let A := α • (1 : Matrix I I ℝ) + S
    let r₀ := b - A.toEuclideanLin x₀
    (S.toEuclideanLin r₀ = 0 → (fullGcrSeq A b x₀ 2).β = 0) ∧
      (S.toEuclideanLin r₀ ≠ 0 →
        (fullGcrSeq A b x₀ 2).β ≤ |α| * (‖r₀‖ ^ 2 / ‖S.toEuclideanLin r₀‖) * ‖S‖) := by
  intro A r₀
  obtain ⟨hform, hnonzero⟩ := fullGcrSeq_sss_step2_beta_eq α hS b x₀
  constructor
  · intro hSr0
    by_cases hβ1 : (fullGcrSeq A b x₀ 1).β = 0
    · rw [hform, fullGcrSeq_v_eq_zero_of_beta_eq_zero A b x₀ le_rfl hβ1, map_zero, norm_zero,
        mul_zero]
    · have hv1 : (fullGcrSeq A b x₀ 1).v =
          (fullGcrSeq A b x₀ 1).β⁻¹ • (α • r₀ + S.toEuclideanLin r₀) := by
        have hsucc := fullGcrSeq_succ A b x₀ 0
        have hv' : (fullGcrSeq A b x₀ 1).v = if (fullGcrSeq A b x₀ 1).β = 0 then 0
            else (fullGcrSeq A b x₀ 1).β⁻¹ • fullGcrVTilde A b x₀ 1 := by simp only [hsucc]
        rw [hv']; simp only [hβ1, ↓reduceIte, fullGcrVTilde_succ]
        simp [A, r₀, map_add, map_smul]
      have hSv1 : S.toEuclideanLin (fullGcrSeq A b x₀ 1).v = 0 := by
        rw [hv1, map_smul, map_add, map_smul, hSr0, smul_zero, zero_add, map_zero, smul_zero]
      rw [hform, hSv1, norm_zero, mul_zero]
  · intro hSr0
    have hS_pos : 0 < ‖S.toEuclideanLin r₀‖ := norm_pos_iff.mpr hSr0
    have hβ1_sq := (fullGcrSeq_sss_step1_beta α hS b x₀).1
    have hβ1_nn : 0 ≤ (fullGcrSeq A b x₀ 1).β := by
      rw [(fullGcrSeq_sss_step1_beta α hS b x₀).2]; positivity
    have hS_le_β1 : ‖S.toEuclideanLin r₀‖ ≤ (fullGcrSeq A b x₀ 1).β := by
      have hnn : 0 ≤ α ^ 2 * ‖r₀‖ ^ 2 := by positivity
      nlinarith
    have hβ1_ne : (fullGcrSeq A b x₀ 1).β ≠ 0 := (hS_pos.trans_le hS_le_β1).ne'
    rw [hnonzero hβ1_ne]
    have hSv1_le : ‖S.toEuclideanLin (fullGcrSeq A b x₀ 1).v‖ ≤ ‖S‖ := by
      have hv_norm : ‖(fullGcrSeq A b x₀ 1).v‖ = 1 :=
        fullGcrSeq_norm_v_eq_one A b x₀ le_rfl hβ1_ne
      simpa only [hv_norm, mul_one] using norm_toEuclideanLin_le S (fullGcrSeq A b x₀ 1).v
    have hdiv_le : |α| * ‖r₀‖ ^ 2 / (fullGcrSeq A b x₀ 1).β ≤
        |α| * (‖r₀‖ ^ 2 / ‖S.toEuclideanLin r₀‖) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (sq_nonneg _) hS_pos hS_le_β1) (abs_nonneg _)
    exact mul_le_mul hdiv_le hSv1_le (norm_nonneg _) (by positivity)

/-- Small-`\alpha` GCR step-2 direction collapse: provided `S (b - S x₀) ≠ 0`, the step-2 direction
norm `(fullGcrSeq (α • 1 + S) b x₀ 2).β` tends to `0` as `α → 0`. -/
theorem tendsto_fullGcrSeq_sss_step2_beta_zero {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I)
    (hSr : S.toEuclideanLin (b - S.toEuclideanLin x₀) ≠ 0) :
    Tendsto (fun α : ℝ ↦ (fullGcrSeq (α • (1 : Matrix I I ℝ) + S) b x₀ 2).β) (𝓝 0) (𝓝 0) := by
  let r₀ : ℝ → EuclideanSpace ℝ I := fun α ↦ b - (α • (1 : Matrix I I ℝ) + S).toEuclideanLin x₀
  have hr₀_cont : Continuous r₀ := continuous_sss_r0 S b x₀
  have hS_cont : Continuous (fun α : ℝ ↦ S.toEuclideanLin (r₀ α)) :=
    (toEuclideanCLM (n := I) (𝕜 := ℝ) S).continuous.comp hr₀_cont
  have hS0 : S.toEuclideanLin (r₀ 0) ≠ 0 := by simpa [r₀] using hSr
  have h_ev_ne : ∀ᶠ α in 𝓝 (0 : ℝ), S.toEuclideanLin (r₀ α) ≠ 0 :=
    hS_cont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hS0)
  let bound : ℝ → ℝ := fun α ↦ |α| * (‖r₀ α‖ ^ 2 / ‖S.toEuclideanLin (r₀ α)‖) * ‖S‖
  have h_le : ∀ᶠ α in 𝓝 (0 : ℝ),
      (fullGcrSeq (α • (1 : Matrix I I ℝ) + S) b x₀ 2).β ≤ bound α :=
    h_ev_ne.mono fun α hne ↦ (fullGcrSeq_sss_step2_beta_le α hS b x₀).2 hne
  have h_ge : ∀ᶠ α in 𝓝 (0 : ℝ),
      (0 : ℝ) ≤ (fullGcrSeq (α • (1 : Matrix I I ℝ) + S) b x₀ 2).β :=
    Eventually.of_forall fun α ↦ by rw [(fullGcrSeq_sss_step2_beta_eq α hS b x₀).1]; positivity
  have hbound_lim : Tendsto bound (𝓝 0) (𝓝 0) := by
    have hcont_b : ContinuousAt bound 0 := ((continuous_abs.continuousAt).mul
      ((hr₀_cont.continuousAt.norm.pow 2).div (hS_cont.continuousAt.norm)
        (norm_ne_zero_iff.mpr hS0))).mul continuousAt_const
    simpa [show bound 0 = 0 by simp [bound]] using hcont_b.tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim h_ge h_le

/-- Unconditional small-`\alpha` GCR step-2 collapse from zero initial guess `x₀ = 0`:
`(fullGcrSeq (α • 1 + S) b 0 2).β → 0` as `α → 0`. -/
theorem tendsto_fullGcrSeq_sss_step2_beta_zero_of_x0_zero {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b : EuclideanSpace ℝ I) :
    Tendsto (fun α : ℝ ↦ (fullGcrSeq (α • (1 : Matrix I I ℝ) + S) b 0 2).β) (𝓝 0) (𝓝 0) := by
  by_cases hSb : S.toEuclideanLin b = 0
  · have hzero : ∀ α : ℝ, (fullGcrSeq (α • (1 : Matrix I I ℝ) + S) b 0 2).β = 0 := fun α ↦
      (fullGcrSeq_sss_step2_beta_le α hS b 0).1 (by simpa [map_zero, sub_zero] using hSb)
    simpa only [hzero] using tendsto_const_nhds
  · exact tendsto_fullGcrSeq_sss_step2_beta_zero hS b 0 (by simpa [map_zero, sub_zero] using hSb)

/-- Small-`\alpha` Truncated GCR / Orthomin(1) step-2 collapse:
`(truncGcrSeq (α • 1 + S) b x₀ 2).β → 0` as `α → 0` whenever `S (b - S x₀) ≠ 0`. -/
theorem tendsto_truncGcrSeq_sss_step2_beta_zero {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) (hSr : S.toEuclideanLin (b - S.toEuclideanLin x₀) ≠ 0) :
    Tendsto (fun α : ℝ ↦ (truncGcrSeq (α • (1 : Matrix I I ℝ) + S) b x₀ 2).β) (𝓝 0) (𝓝 0) := by
  simpa only [truncGcrSeq_eq_fullGcrSeq_le_two _ b x₀ 2 (by omega)] using
    tendsto_fullGcrSeq_sss_step2_beta_zero hS b x₀ hSr

end SmallAlphaGCR

/-! ### 3. Gutknecht--Rozložník Identity and Peak--Plateau Connection -/

section GutknechtRozloznik

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Residual orthogonality to `A(K_m(A, r₀))` for any minimal-residual iterate `x` in
`x₀ + K_m(A, r₀)` (no invertibility hypothesis required). -/
theorem inner_map_eq_zero_of_isMinimalResidual (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    (m : ℕ) {x : EuclideanSpace ℝ I}
    (hx_mem : x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m)
    (hx_min : ∀ y : EuclideanSpace ℝ I,
      y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m →
      ‖b - A.toEuclideanLin x‖ ≤ ‖b - A.toEuclideanLin y‖)
    {u : EuclideanSpace ℝ I}
    (hu : u ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m) :
    ⟪b - A.toEuclideanLin x, A.toEuclideanLin u⟫_ℝ = 0 := by
  set r := b - A.toEuclideanLin x
  set a : ℝ := ⟪r, A.toEuclideanLin u⟫_ℝ
  set d : ℝ := ‖A.toEuclideanLin u‖ ^ 2 + 1
  have hd : 0 < d := by positivity
  set t : ℝ := a / d
  have hmem : (x + t • u) - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) m := by
    rw [show (x + t • u) - x₀ = (x - x₀) + t • u by abel]
    exact Submodule.add_mem _ hx_mem (Submodule.smul_mem _ t hu)
  have hle : ‖r‖ ≤ ‖b - A.toEuclideanLin (x + t • u)‖ := hx_min (x + t • u) hmem
  have hsq : ‖r‖ ^ 2 ≤ ‖b - A.toEuclideanLin (x + t • u)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hres : b - A.toEuclideanLin (x + t • u) = r - t • A.toEuclideanLin u := by
    simp only [r, map_add, map_smul]; abel
  rw [hres] at hsq
  conv_rhs at hsq =>
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hquad : 2 * t * a - t ^ 2 * ‖A.toEuclideanLin u‖ ^ 2 ≤ 0 := by
    have ha_def : ⟪r, A.toEuclideanLin u⟫_ℝ = a := rfl
    linarith
  have hid : 2 * t * a - t ^ 2 * ‖A.toEuclideanLin u‖ ^ 2 = a ^ 2 * (d + 1) / d ^ 2 := by
    dsimp only [t]
    have hAu : ‖A.toEuclideanLin u‖ ^ 2 = d - 1 := by simp [d]
    rw [hAu]; field_simp [hd.ne']; ring
  have hcoef : 0 < (d + 1) / d ^ 2 := by positivity
  have hle0 : a ^ 2 * ((d + 1) / d ^ 2) ≤ 0 * ((d + 1) / d ^ 2) := by
    linarith [mul_div_assoc (a ^ 2) (d + 1) (d ^ 2)]
  exact sq_eq_zero_iff.mp (le_antisymm (le_of_mul_le_mul_right hle0 hcoef) (sq_nonneg _))

/-- Residual optimality of minimal-residual iterates over any affine Krylov competitor
`xG ∈ x₀ + K_j(A, b - A x₀)`. -/
theorem norm_residual_isMinimalResidual_le_galerkin (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    (j : ℕ) {xMR xG : EuclideanSpace ℝ I}
    (hxMR_min : ∀ y : EuclideanSpace ℝ I,
      y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j →
      ‖b - A.toEuclideanLin xMR‖ ≤ ‖b - A.toEuclideanLin y‖)
    (hxG_mem : xG - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j) :
    ‖b - A.toEuclideanLin xMR‖ ≤ ‖b - A.toEuclideanLin xG‖ :=
  hxMR_min xG hxG_mem

/-- **Gutknecht--Rozložník minimal-residual / Galerkin identity**: for `1 ≤ j`, minimal-residual
iterates `xPrev` (`K_{j-1}`) and `xMR` (`K_j`), and a Galerkin iterate `xG` (`K_j`), whenever
`‖rMR‖ < ‖rPrev‖`, `‖rMR‖ = √(1 - (‖rMR‖ / ‖rPrev‖) ^ 2) * ‖rG‖` (and
`‖rG‖ = (√(1 - c ^ 2))⁻¹ * ‖rMR‖`, with `‖rMR‖ < ‖rG‖` whenever `rMR ≠ 0`). -/
theorem gutknecht_rozloznik_residual_eq (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    {j : ℕ} (hj : 1 ≤ j) {xPrev xMR xG : EuclideanSpace ℝ I}
    (hxPrev_mem : xPrev - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (j - 1))
    (hxPrev_min : ∀ y : EuclideanSpace ℝ I,
      y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (j - 1) →
      ‖b - A.toEuclideanLin xPrev‖ ≤ ‖b - A.toEuclideanLin y‖)
    (hxMR_mem : xMR - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j)
    (hxMR_min : ∀ y : EuclideanSpace ℝ I,
      y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j →
      ‖b - A.toEuclideanLin xMR‖ ≤ ‖b - A.toEuclideanLin y‖)
    (hxG_mem : xG - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j)
    (hxG_orth : ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j,
      ⟪b - A.toEuclideanLin xG, w⟫_ℝ = 0)
    (hstrict : ‖b - A.toEuclideanLin xMR‖ < ‖b - A.toEuclideanLin xPrev‖) :
    let rPrev := b - A.toEuclideanLin xPrev
    let rMR := b - A.toEuclideanLin xMR
    let rG := b - A.toEuclideanLin xG
    ‖rMR‖ = Real.sqrt (1 - (‖rMR‖ / ‖rPrev‖) ^ 2) * ‖rG‖ ∧
      ‖rG‖ = (Real.sqrt (1 - (‖rMR‖ / ‖rPrev‖) ^ 2))⁻¹ * ‖rMR‖ ∧
      (rMR ≠ 0 → ‖rMR‖ < ‖rG‖) := by
  intro rPrev rMR rG
  set r₀ := b - A.toEuclideanLin x₀
  set K := Module.End.krylovSubspace A.toEuclideanLin r₀
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  have hm' : j = m + 1 := hm
  have hm_sub : j - 1 = m := by omega
  rw [hm'] at hxMR_mem hxMR_min hxG_mem hxG_orth
  rw [hm_sub] at hxPrev_mem hxPrev_min
  have hK_sup : K (m + 1) = K m ⊔ (ℝ ∙ (A.toEuclideanLin ^ m) r₀) :=
    krylovSubspace_succ_eq_sup_pow A.toEuclideanLin r₀ m
  have hxMR_sup : xMR - x₀ ∈ K m ⊔ (ℝ ∙ (A.toEuclideanLin ^ m) r₀) := by rwa [← hK_sup]
  have hxG_sup : xG - x₀ ∈ K m ⊔ (ℝ ∙ (A.toEuclideanLin ^ m) r₀) := by rwa [← hK_sup]
  rcases Submodule.mem_sup.mp hxMR_sup with ⟨uMR, huMR, vMR, hvMR, hsumMR⟩
  rcases Submodule.mem_span_singleton.mp hvMR with ⟨cMR, hcMR⟩
  rcases Submodule.mem_sup.mp hxG_sup with ⟨uG, huG, vG, hvG, hsumG⟩
  rcases Submodule.mem_span_singleton.mp hvG with ⟨cG, hcG⟩
  have hcMR_ne : cMR ≠ 0 := fun h0 ↦ absurd (hxPrev_min xMR (by
    rw [← hsumMR, ← hcMR, h0, zero_smul, add_zero]; exact huMR)) hstrict.not_ge
  set ν : ℝ := (cG - cMR) / cMR
  set z : EuclideanSpace ℝ I := (xG - xMR) - ν • (xMR - xPrev)
  have hz_mem : z ∈ K m := by
    have hz_eq : z = uG - uMR - ν • (uMR - (xPrev - x₀)) := by
      have hxG0 : xG - x₀ = uG + cG • (A.toEuclideanLin ^ m) r₀ := by rw [← hsumG, hcG]
      have hxMR0 : xMR - x₀ = uMR + cMR • (A.toEuclideanLin ^ m) r₀ := by rw [← hsumMR, hcMR]
      have hν_mul : ν * cMR = cG - cMR := div_mul_cancel₀ _ hcMR_ne
      dsimp only [z]
      rw [show xG - xMR = (xG - x₀) - (xMR - x₀) by abel,
        show xMR - xPrev = (xMR - x₀) - (xPrev - x₀) by abel, hxG0, hxMR0,
        show (uG + cG • (A.toEuclideanLin ^ m) r₀) - (uMR + cMR • (A.toEuclideanLin ^ m) r₀) -
            ν • (uMR + cMR • (A.toEuclideanLin ^ m) r₀ - (xPrev - x₀)) =
          (uG - uMR - ν • (uMR - (xPrev - x₀))) +
            (cG - cMR - ν * cMR) • (A.toEuclideanLin ^ m) r₀ by
          simp only [smul_add, smul_sub]; module,
        hν_mul, sub_self, zero_smul, add_zero]
    rw [hz_eq]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ huG huMR)
      (Submodule.smul_mem _ ν (Submodule.sub_mem _ huMR hxPrev_mem))
  have hAz_eq : A.toEuclideanLin z = (rMR - rG) - ν • (rPrev - rMR) := by
    simp only [z, rMR, rG, rPrev, map_sub, map_smul]; module
  have h1 : ⟪rMR, A.toEuclideanLin z⟫_ℝ = 0 :=
    inner_map_eq_zero_of_isMinimalResidual A b x₀ (m + 1) hxMR_mem hxMR_min
      (Module.End.krylovSubspace_mono _ _ (Nat.le_succ m) hz_mem)
  have h2 : ⟪rG, A.toEuclideanLin z⟫_ℝ = 0 := hxG_orth (A.toEuclideanLin z)
    (map_krylovSubspace_le_succ _ _ _ (Submodule.mem_map_of_mem hz_mem))
  have h3 : ⟪rPrev, A.toEuclideanLin z⟫_ℝ = 0 :=
    inner_map_eq_zero_of_isMinimalResidual A b x₀ m hxPrev_mem hxPrev_min hz_mem
  have hAz_zero : A.toEuclideanLin z = 0 := inner_self_eq_zero.mp (by
    calc ⟪A.toEuclideanLin z, A.toEuclideanLin z⟫_ℝ
        = ⟪(rMR - rG) - ν • (rPrev - rMR), A.toEuclideanLin z⟫_ℝ := by rw [hAz_eq]
      _ = (⟪rMR, A.toEuclideanLin z⟫_ℝ - ⟪rG, A.toEuclideanLin z⟫_ℝ) -
            ν * (⟪rPrev, A.toEuclideanLin z⟫_ℝ - ⟪rMR, A.toEuclideanLin z⟫_ℝ) := by
            simp only [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
      _ = 0 := by rw [h1, h2, h3]; ring)
  have hrG_eq : rG = rMR - ν • (rPrev - rMR) := by
    have hr_diff : rMR - rG = ν • (rPrev - rMR) := sub_eq_zero.mp (hAz_eq ▸ hAz_zero)
    rw [← hr_diff]; abel
  have horth_MP : ⟪rMR, rPrev - rMR⟫_ℝ = 0 := by
    have hxMP_mem : xMR - xPrev ∈ K (m + 1) := by
      rw [show xMR - xPrev = (xMR - x₀) - (xPrev - x₀) by abel]
      exact Submodule.sub_mem _ hxMR_mem (Module.End.krylovSubspace_mono _ _ (Nat.le_succ m)
        hxPrev_mem)
    rw [show rPrev - rMR = A.toEuclideanLin (xMR - xPrev) by simp only [rPrev, rMR, map_sub]; abel]
    exact inner_map_eq_zero_of_isMinimalResidual A b x₀ (m + 1) hxMR_mem hxMR_min hxMP_mem
  have hrPrev_sq : ‖rPrev‖ ^ 2 = ‖rMR‖ ^ 2 + ‖rPrev - rMR‖ ^ 2 := by
    conv_lhs => rw [show rPrev = rMR + (rPrev - rMR) by abel, norm_add_sq_real, horth_MP,
      mul_zero, add_zero]
  have horth_GP : ⟪rG, rPrev⟫_ℝ = 0 := hxG_orth rPrev (by
    rw [show rPrev = r₀ - A.toEuclideanLin (xPrev - x₀) by simp only [rPrev, r₀, map_sub]; abel]
    exact Submodule.sub_mem _ (Module.End.mem_krylovSubspace_self (Nat.succ_pos m))
      (map_krylovSubspace_le_succ _ _ _ (Submodule.mem_map_of_mem hxPrev_mem)))
  have hP_pos : 0 < ‖rPrev‖ := (norm_nonneg rMR).trans_lt hstrict
  have hsq_lt : ‖rMR‖ ^ 2 < ‖rPrev‖ ^ 2 := pow_lt_pow_left₀ hstrict (norm_nonneg _) (by decide)
  have hd_pos : 0 < ‖rPrev‖ ^ 2 - ‖rMR‖ ^ 2 := sub_pos.mpr hsq_lt
  have hr_sub_sq : ‖rPrev - rMR‖ ^ 2 = ‖rPrev‖ ^ 2 - ‖rMR‖ ^ 2 := by linarith
  have hν_eq : ν = ‖rMR‖ ^ 2 / (‖rPrev‖ ^ 2 - ‖rMR‖ ^ 2) := by
    have hsplit : rPrev = rMR + (rPrev - rMR) := by abel
    have h1' : ⟪rMR, rPrev⟫_ℝ = ‖rMR‖ ^ 2 := by
      conv_lhs => rhs; rw [hsplit]
      rw [inner_add_right, real_inner_self_eq_norm_sq, horth_MP, add_zero]
    have h2' : ⟪rPrev - rMR, rPrev⟫_ℝ = ‖rPrev‖ ^ 2 - ‖rMR‖ ^ 2 := by
      conv_lhs => rhs; rw [hsplit]
      rw [inner_add_right, real_inner_comm, horth_MP, zero_add, real_inner_self_eq_norm_sq,
        hr_sub_sq]
    have h0' : ‖rMR‖ ^ 2 - ν * (‖rPrev‖ ^ 2 - ‖rMR‖ ^ 2) = 0 := by
      have hgp : ⟪rMR - ν • (rPrev - rMR), rPrev⟫_ℝ = 0 := hrG_eq ▸ horth_GP
      rwa [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, h1', h2'] at hgp
    exact (eq_div_iff hd_pos.ne').mpr (by linarith)
  have hrG_sq : ‖rG‖ ^ 2 = ‖rMR‖ ^ 2 + ν ^ 2 * ‖rPrev - rMR‖ ^ 2 := by
    rw [hrG_eq, norm_sub_sq_real, inner_smul_right, horth_MP, mul_zero, mul_zero, sub_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hrG_sq_id : (1 - (‖rMR‖ / ‖rPrev‖) ^ 2) * ‖rG‖ ^ 2 = ‖rMR‖ ^ 2 := by
    rw [hrG_sq, hr_sub_sq, hν_eq]; field_simp [hP_pos.ne', hd_pos.ne']; ring
  have hc_pos : 0 < 1 - (‖rMR‖ / ‖rPrev‖) ^ 2 := by
    rw [sub_pos, div_pow, div_lt_one (sq_pos_of_pos hP_pos)]; exact hsq_lt
  have hsqrt_pos : 0 < Real.sqrt (1 - (‖rMR‖ / ‖rPrev‖) ^ 2) := Real.sqrt_pos.mpr hc_pos
  have hmain : ‖rMR‖ = Real.sqrt (1 - (‖rMR‖ / ‖rPrev‖) ^ 2) * ‖rG‖ := by
    conv_lhs =>
      rw [← Real.sqrt_sq (norm_nonneg rMR), ← hrG_sq_id, Real.sqrt_mul hc_pos.le,
        Real.sqrt_sq (norm_nonneg rG)]
  have hinv : ‖rG‖ = (Real.sqrt (1 - (‖rMR‖ / ‖rPrev‖) ^ 2))⁻¹ * ‖rMR‖ := by
    conv_rhs => rhs; rw [hmain]
    rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  refine ⟨hmain, hinv, fun hne ↦ ?_⟩
  have hMR_pos : 0 < ‖rMR‖ := norm_pos_iff.mpr hne
  have hsqrt_lt1 : Real.sqrt (1 - (‖rMR‖ / ‖rPrev‖) ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, sub_lt_self_iff]
    exact sq_pos_of_pos (div_pos hMR_pos hP_pos)
  calc
    ‖rMR‖ = Real.sqrt (1 - (‖rMR‖ / ‖rPrev‖) ^ 2) * ‖rG‖ := hmain
    _ < 1 * ‖rG‖ := mul_lt_mul_of_pos_right hsqrt_lt1 (hMR_pos.trans_le (hxMR_min xG hxG_mem))
    _ = ‖rG‖ := one_mul _

/-- Peak--plateau divergence factor: `(√(1 - c ^ 2))⁻¹ → +∞` as `c → 1⁻`, explaining why a
near-plateau (`c ≈ 1`) in a minimal-residual method accompanies a peak in the Galerkin residual. -/
theorem tendsto_inv_sqrt_one_sub_sq :
    Tendsto (fun c : ℝ ↦ (Real.sqrt (1 - c ^ 2))⁻¹) (𝓝[<] 1) atTop := by
  have hcont : ContinuousAt (fun c : ℝ ↦ Real.sqrt (1 - c ^ 2)) 1 :=
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousAt
  have ht0 : Tendsto (fun c : ℝ ↦ Real.sqrt (1 - c ^ 2)) (𝓝[<] 1) (𝓝 0) :=
    ((by simp : Real.sqrt (1 - (1 : ℝ) ^ 2) = 0) ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
  have hev_mem : ∀ᶠ c in 𝓝[<] (1 : ℝ), Real.sqrt (1 - c ^ 2) ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [eventually_nhdsWithin_of_forall fun _ (hc : _ < 1) ↦ hc,
      nhdsWithin_le_nhds (eventually_gt_nhds zero_lt_one)] with c hc1 hc0
    exact Real.sqrt_pos.mpr (sub_pos.mpr (by nlinarith))
  exact tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0 hev_mem)

/-- Exact stagnation / Galerkin breakdown dichotomy: if `1 ≤ j` and a minimal-residual method
stagnates completely at step `j` (`‖rMR‖ = ‖rPrev‖` with `rPrev ≠ 0`), then no Galerkin iterate
`xG ∈ x₀ + K_j(A, b - A x₀)` can exist. -/
theorem no_galerkin_of_minimalResidual_stagnation (A : Matrix I I ℝ) (b x₀ : EuclideanSpace ℝ I)
    {j : ℕ} (hj : 1 ≤ j) {xPrev xMR : EuclideanSpace ℝ I}
    (hxPrev_mem : xPrev - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) (j - 1))
    (hxMR_min : ∀ y : EuclideanSpace ℝ I,
      y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j →
      ‖b - A.toEuclideanLin xMR‖ ≤ ‖b - A.toEuclideanLin y‖)
    (heq : ‖b - A.toEuclideanLin xMR‖ = ‖b - A.toEuclideanLin xPrev‖)
    (hne : b - A.toEuclideanLin xPrev ≠ 0) :
    ¬ ∃ xG : EuclideanSpace ℝ I,
      xG - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j ∧
      ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) j,
        ⟪b - A.toEuclideanLin xG, w⟫_ℝ = 0 := by
  rintro ⟨xG, hxG_mem, hxG_orth⟩
  set r₀ := b - A.toEuclideanLin x₀
  set K := Module.End.krylovSubspace A.toEuclideanLin r₀
  set rPrev := b - A.toEuclideanLin xPrev
  set rG := b - A.toEuclideanLin xG
  have hxPrev_mem_j : xPrev - x₀ ∈ K j :=
    Module.End.krylovSubspace_mono _ _ (Nat.sub_le j 1) hxPrev_mem
  have hxPrev_min_j : ∀ y : EuclideanSpace ℝ I,
      y - x₀ ∈ K j → ‖rPrev‖ ≤ ‖b - A.toEuclideanLin y‖ := fun y hy ↦ by
    simpa [rPrev, ← heq] using hxMR_min y hy
  have horth_PA : ⟪rPrev, A.toEuclideanLin (xG - xPrev)⟫_ℝ = 0 :=
    inner_map_eq_zero_of_isMinimalResidual A b x₀ j hxPrev_mem_j hxPrev_min_j (by
      rw [show xG - xPrev = (xG - x₀) - (xPrev - x₀) by abel]
      exact Submodule.sub_mem _ hxG_mem hxPrev_mem_j)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  have hm_sub : j - 1 = m := by omega
  have hrPrev_mem : rPrev ∈ K j := by
    rw [show rPrev = r₀ - A.toEuclideanLin (xPrev - x₀) by simp only [rPrev, r₀, map_sub]; abel, hm]
    refine Submodule.sub_mem _ (Module.End.mem_krylovSubspace_self (Nat.succ_pos m))
      (map_krylovSubspace_le_succ _ _ _ (Submodule.mem_map_of_mem ?_))
    rwa [← hm_sub]
  have hnorm0 : ‖rPrev‖ ^ 2 = 0 := by
    have hinner : ⟪rPrev, rG⟫_ℝ = ‖rPrev‖ ^ 2 := by
      rw [show rG = rPrev - A.toEuclideanLin (xG - xPrev) by simp only [rG, rPrev, map_sub]; abel,
        inner_sub_right, real_inner_self_eq_norm_sq, horth_PA, sub_zero]
    rw [real_inner_comm, hxG_orth rPrev hrPrev_mem] at hinner
    exact hinner.symm
  exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- Strict step-by-step residual norm decrease of `MRS^3` when `α ≠ 0`: for `1 ≤ j`, whenever the
previous iterate has nonzero residual `b - A x_{j-1} ≠ 0`, `‖b - A x_j‖ < ‖b - A x_{j-1}‖`. -/
theorem norm_residual_mrs3Seq_lt_pred_of_ne_zero {A : Matrix I I ℝ} {α : ℝ}
    (hA : IsShiftedSkewSymm A α) (hα : α ≠ 0) (b x₀ : EuclideanSpace ℝ I)
    {j : ℕ} (hj : 1 ≤ j)
    (hr : b - A.toEuclideanLin (mrs3Seq A α b x₀ (j - 1)).x ≠ 0) :
    ‖b - A.toEuclideanLin (mrs3Seq A α b x₀ j).x‖ <
      ‖b - A.toEuclideanLin (mrs3Seq A α b x₀ (j - 1)).x‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  simp only [Nat.succ_sub_one] at hr ⊢
  have hm_eq := mrs3Seq_eq_gmresIterate_eq_fullGcrSeq_eq_truncGcrSeq hA hα b x₀ m
  have hm1_eq := mrs3Seq_eq_gmresIterate_eq_fullGcrSeq_eq_truncGcrSeq hA hα b x₀ (m + 1)
  have hx_m : (mrs3Seq A α b x₀ m).x = (fullGcrSeq A b x₀ m).x := hm_eq.1.trans hm_eq.2.1
  have hx_m1 : (mrs3Seq A α b x₀ (m + 1)).x = (fullGcrSeq A b x₀ (m + 1)).x :=
    hm1_eq.1.trans hm1_eq.2.1
  rw [hx_m, ← fullGcrSeq_r_eq_sub A b x₀ m] at hr
  rw [hx_m, hx_m1, ← fullGcrSeq_r_eq_sub A b x₀ m, ← fullGcrSeq_r_eq_sub A b x₀ (m + 1)]
  obtain ⟨hβ, hγ⟩ := fullGcrSeq_beta_gamma_ne_zero_of_r_ne_zero hA hα b x₀ (Nat.succ_pos m) hr
  have hv_norm : ‖(fullGcrSeq A b x₀ (m + 1)).v‖ = 1 :=
    fullGcrSeq_norm_v_eq_one A b x₀ (Nat.succ_pos m) hβ
  have hsucc := fullGcrSeq_succ A b x₀ m
  have hr_step : (fullGcrSeq A b x₀ (m + 1)).r =
      (fullGcrSeq A b x₀ m).r -
        (fullGcrSeq A b x₀ (m + 1)).γ • (fullGcrSeq A b x₀ (m + 1)).v := by simp only [hsucc]
  have hγ_def : (fullGcrSeq A b x₀ (m + 1)).γ =
      ⟪(fullGcrSeq A b x₀ m).r, (fullGcrSeq A b x₀ (m + 1)).v⟫_ℝ := by simp only [hsucc]
  have hsq : ‖(fullGcrSeq A b x₀ (m + 1)).r‖ ^ 2 < ‖(fullGcrSeq A b x₀ m).r‖ ^ 2 := by
    rw [hr_step, norm_sub_sq_real, inner_smul_right, ← hγ_def, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, hv_norm, one_pow, mul_one]
    linarith [sq_pos_of_ne_zero hγ]
  nlinarith [norm_nonneg (fullGcrSeq A b x₀ (m + 1)).r, norm_nonneg (fullGcrSeq A b x₀ m).r]

end GutknechtRozloznik

/-! ### 4. Solver Comparisons: MRS^3 vs. CGW, Small-`\alpha` Divergence, and HWL / CGNR -/

/-- For any skew-symmetric matrix `S` on `[Nonempty I]`, `Matrix.symPart S = 0`, so
`(Matrix.symPart S).PosDef` fails (explaining why CGW / GenCG require `α ≠ 0`). -/
theorem not_posDef_symPart_of_isSkewSymm {I : Type*} [Nonempty I] {S : Matrix I I ℝ}
    (hS : IsSkewSymm S) : ¬ (Matrix.symPart S).PosDef := by
  intro hpos
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hdiag : 0 < (Matrix.symPart S) i₀ i₀ := hpos.diag_pos
  have h0 : (Matrix.symPart S) i₀ i₀ = 0 := by
    rw [Matrix.symPart_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      hS.diag_eq_zero i₀, add_zero, smul_zero]
  linarith

section SolverComparison

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **MRS^3 vs. CGW comparison (`α > 0`)**: for `1 ≤ j`, the residual norms satisfy
`‖r_j^{MRS^3}‖ = √(1 - (‖r_j^{MRS^3}‖ / ‖r_{j-1}^{MRS^3}‖) ^ 2) * ‖r_j^{CGW}‖`, and whenever
`r_j^{MRS^3} ≠ 0`, strict inequality `‖r_j^{MRS^3}‖ < ‖r_j^{CGW}‖` holds. -/
theorem mrs3Seq_vs_cgwSeq_residual_eq {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α)
    (hα : 0 < α) (b x₀ : EuclideanSpace ℝ I) {j : ℕ} (hj : 1 ≤ j) :
    let rPrev := b - A.toEuclideanLin (mrs3Seq A α b x₀ (j - 1)).x
    let rMR := b - A.toEuclideanLin (mrs3Seq A α b x₀ j).x
    let rCGW := b - A.toEuclideanLin (cgwSeq A b x₀ j).x
    ‖rMR‖ = Real.sqrt (1 - (‖rMR‖ / ‖rPrev‖) ^ 2) * ‖rCGW‖ ∧
      (rMR ≠ 0 → ‖rMR‖ < ‖rCGW‖) := by
  intro rPrev rMR rCGW
  have hunit := hA.isUnit_of_ne_zero hα.ne'
  have hH := hA.posDef_symPart_of_pos hα
  have hseq := Matrix.isGMRESSeq_iff.mp (isGMRESSeq_mrs3Seq hA hunit b x₀)
  by_cases hrP : rPrev = 0
  · have hMR0 : rMR = 0 := norm_eq_zero.mp (le_antisymm (by
      simpa [rPrev, rMR, hrP] using (hseq.2 j).2 (mrs3Seq A α b x₀ (j - 1)).x
        (Module.End.krylovSubspace_mono _ _ (Nat.sub_le j 1) (hseq.2 (j - 1)).1))
      (norm_nonneg _))
    have hCGW_x : (mrs3Seq A α b x₀ (j - 1)).x = (cgwSeq A b x₀ j).x :=
      eq_cgwSeq_x_of_galerkin_of_sss hA hα b x₀ j
        (Module.End.krylovSubspace_mono _ _ (Nat.sub_le j 1) (hseq.2 (j - 1)).1)
        fun w _ ↦ by change ⟪rPrev, w⟫_ℝ = 0; rw [hrP, inner_zero_left]
    have hCGW0 : rCGW = 0 := by dsimp only [rCGW]; rw [← hCGW_x]; exact hrP
    exact ⟨by rw [hMR0, hCGW0, norm_zero, mul_zero], fun h ↦ (h hMR0).elim⟩
  · have hgr := gutknecht_rozloznik_residual_eq A b x₀ hj
      (hseq.2 (j - 1)).1 (hseq.2 (j - 1)).2 (hseq.2 j).1 (hseq.2 j).2
      (cgwSeq_x_sub_mem_krylovSubspace hA hα b x₀ j) (fun w hw ↦ by
        rw [← cgwSeq_r_eq_sub hH b x₀ j]
        exact cgwSeq_r_inner_krylovSubspace_eq_zero_of_sss hA hα b x₀ j w hw)
      (norm_residual_mrs3Seq_lt_pred_of_ne_zero hA hα.ne' b x₀ hj hrP)
    exact ⟨hgr.1, hgr.2.2⟩

/-- **MRS^3 vs. CGW comparison (`α < 0`)**: using the sign-flip CGW system `-A x = -b`
(`0 < -α`), `MRS^3` on `A x = b` satisfies the identical Gutknecht--Rozložník residual identity
and strict inequality `‖b - A x_j^{MRS^3}‖ < ‖-b - (-A) x_j^{CGW}‖` (`r_j^{MRS^3} ≠ 0`). -/
theorem mrs3Seq_vs_cgwSeq_neg_residual_eq {A : Matrix I I ℝ} {α : ℝ} (hA : IsShiftedSkewSymm A α)
    (hα : α < 0) (b x₀ : EuclideanSpace ℝ I) {j : ℕ} (hj : 1 ≤ j) :
    let rPrev := b - A.toEuclideanLin (mrs3Seq A α b x₀ (j - 1)).x
    let rMR := b - A.toEuclideanLin (mrs3Seq A α b x₀ j).x
    let rCGW := -b - (-A).toEuclideanLin (cgwSeq (-A) (-b) x₀ j).x
    ‖rMR‖ = Real.sqrt (1 - (‖rMR‖ / ‖rPrev‖) ^ 2) * ‖rCGW‖ ∧
      (rMR ≠ 0 → ‖rMR‖ < ‖rCGW‖) := by
  intro rPrev rMR rCGW
  have hunit := hA.isUnit_of_ne_zero hα.ne
  have hcomp := mrs3Seq_vs_cgwSeq_residual_eq hA.neg (neg_pos.mpr hα) (-b) x₀ hj
  have hsub_eq : ∀ k : ℕ, ‖-b - (-A).toEuclideanLin (mrs3Seq (-A) (-α) (-b) x₀ k).x‖ =
      ‖b - A.toEuclideanLin (mrs3Seq A α b x₀ k).x‖ := fun k ↦ by
    rw [(mrs3Seq_neg_eq hA hunit b x₀ k).1,
      show -b - (-A).toEuclideanLin (mrs3Seq A α b x₀ k).x =
        -(b - A.toEuclideanLin (mrs3Seq A α b x₀ k).x) by
        simp only [map_neg, LinearMap.neg_apply]; abel, norm_neg]
  dsimp only at hcomp
  rw [hsub_eq (j - 1), hsub_eq j] at hcomp
  exact ⟨hcomp.1, fun h ↦ hcomp.2 (by rwa [← norm_ne_zero_iff, hsub_eq j, norm_ne_zero_iff])⟩

/-- Exact step-1 CGW residual formula on `A = α • 1 + S` (`0 < α`):
`(cgwSeq (α • 1 + S) b x₀ 1).r = -α⁻¹ • S (b - (α • 1 + S) x₀)`. -/
theorem cgwSeq_step1_sss {α : ℝ} (hα : 0 < α) {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) :
    let A := α • (1 : Matrix I I ℝ) + S
    (cgwSeq A b x₀ 1).r = -α⁻¹ • S.toEuclideanLin (b - A.toEuclideanLin x₀) := by
  intro A
  have hA := isShiftedSkewSymm_smul_one_add α hS
  have hH := hA.posDef_symPart_of_pos hα
  set r₀ := b - A.toEuclideanLin x₀
  set y : EuclideanSpace ℝ I := x₀ + α⁻¹ • r₀
  have hy_mem : y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ 1 := by
    rw [show y - x₀ = α⁻¹ • r₀ by simp [y]]
    exact Submodule.smul_mem _ _ (Module.End.mem_krylovSubspace_self le_rfl)
  have hy_res : b - A.toEuclideanLin y = -α⁻¹ • S.toEuclideanLin r₀ := by
    have hAr0 : A.toEuclideanLin r₀ = α • r₀ + S.toEuclideanLin r₀ := by
      simp [A, map_add, map_smul]
    simp only [y, r₀, map_add, map_smul, hAr0, smul_add, smul_smul, inv_mul_cancel₀ hα.ne',
      one_smul, neg_smul]
    abel
  have hy_orth : ∀ w ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ 1,
      ⟪b - A.toEuclideanLin y, w⟫_ℝ = 0 := by
    intro w hw
    rw [Module.End.krylovSubspace_one, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    rw [hy_res, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      real_inner_comm, hS.inner_toEuclideanLin_self_eq_zero r₀, mul_zero, mul_zero]
  rw [cgwSeq_r_eq_sub hH b x₀ 1,
    ← eq_cgwSeq_x_of_galerkin_of_sss hA hα b x₀ 1 hy_mem hy_orth, hy_res]

/-- Exact step-1 `MRS^3` residual norm on `A = α • 1 + S` (`α ≠ 0`):
`‖r₁^{MRS^3}‖ = ‖S r₀‖ * ‖r₀‖ / √(α ^ 2 * ‖r₀‖ ^ 2 + ‖S r₀‖ ^ 2)` (and `≤ ‖r₀‖`). -/
theorem mrs3Seq_step1_norm_residual_sss {α : ℝ} (hα : α ≠ 0) {S : Matrix I I ℝ}
    (hS : IsSkewSymm S) (b x₀ : EuclideanSpace ℝ I) :
    let A := α • (1 : Matrix I I ℝ) + S
    let r₀ := b - A.toEuclideanLin x₀
    ‖b - A.toEuclideanLin (mrs3Seq A α b x₀ 1).x‖ =
        ‖S.toEuclideanLin r₀‖ * ‖r₀‖ /
          Real.sqrt (α ^ 2 * ‖r₀‖ ^ 2 + ‖S.toEuclideanLin r₀‖ ^ 2) ∧
      ‖b - A.toEuclideanLin (mrs3Seq A α b x₀ 1).x‖ ≤ ‖r₀‖ := by
  intro A r₀
  have hA := isShiftedSkewSymm_smul_one_add α hS
  have hS_sub : A - α • (1 : Matrix I I ℝ) = S := by simp [A]
  have hnr := norm_residual_mrs3Seq hA (hA.isUnit_of_ne_zero hα) b x₀ 1
  have hr1_eq : ‖b - A.toEuclideanLin (mrs3Seq A α b x₀ 1).x‖ =
      |mrs3ResScalar α (lanczosBeta S r₀) ‖r₀‖ 1| := by
    rw [hnr.2, hnr.1, hS_sub]
  by_cases hr0 : r₀ = 0
  · rw [hr1_eq, hr0, map_zero, norm_zero, mrs3ResScalar_succ, mrs3ResScalar_zero]; simp
  · have hr0_pos : 0 < ‖r₀‖ := norm_pos_iff.mpr hr0
    have hβ2 : lanczosBeta S r₀ 2 = ‖S.toEuclideanLin r₀‖ / ‖r₀‖ := by
      have hp2 : lanczosP S r₀ 2 = -‖r₀‖⁻¹ • S.toEuclideanLin r₀ := by
        rw [lanczosP_add_two, lanczosQ_zero, smul_zero, sub_zero, lanczosQ_succ, lanczosP_one,
          lanczosBeta_one, neg_smul, map_neg, map_smul, neg_smul]
      rw [lanczosBeta_def, hp2, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv,
        abs_of_pos hr0_pos, inv_mul_eq_div]
    have hZ2_pos : 0 < ZSeq α (lanczosBeta S r₀) 2 := ZSeq_pos_of_alpha_ne_zero hα _ (by decide)
    have hsin : |givensSinSeq α (lanczosBeta S r₀) 1| =
        lanczosBeta S r₀ 2 / Real.sqrt (ZSeq α (lanczosBeta S r₀) 2) := by
      rw [givensSinSeq_def, show (1 + 1 : ℕ) = 2 from rfl]
      simp only [hZ2_pos.ne', ↓reduceIte, abs_div, abs_neg,
        abs_of_nonneg (lanczosBeta_nonneg _ _ _), abs_of_pos (Real.sqrt_pos.mpr hZ2_pos)]
    have hscaled : Real.sqrt (α ^ 2 * ‖r₀‖ ^ 2 + ‖S.toEuclideanLin r₀‖ ^ 2) =
        ‖r₀‖ * Real.sqrt (ZSeq α (lanczosBeta S r₀) 2) := by
      conv_rhs => rw [← Real.sqrt_sq hr0_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
      rw [ZSeq_two, ZSeq_one, hβ2]
      congr 1; field_simp [hr0_pos.ne']
    have hformula : ‖b - A.toEuclideanLin (mrs3Seq A α b x₀ 1).x‖ =
        ‖S.toEuclideanLin r₀‖ * ‖r₀‖ /
          Real.sqrt (α ^ 2 * ‖r₀‖ ^ 2 + ‖S.toEuclideanLin r₀‖ ^ 2) := by
      rw [hr1_eq, mrs3ResScalar_succ, mrs3ResScalar_zero, abs_mul, abs_neg, abs_neg,
        abs_of_pos hr0_pos, hsin, hβ2, hscaled]
      field_simp [hr0_pos.ne', (Real.sqrt_pos.mpr hZ2_pos).ne']
    refine ⟨hformula, ?_⟩
    rw [hformula, div_le_iff₀ (by positivity)]
    have hS_le : ‖S.toEuclideanLin r₀‖ ≤
        Real.sqrt (α ^ 2 * ‖r₀‖ ^ 2 + ‖S.toEuclideanLin r₀‖ ^ 2) := calc
      ‖S.toEuclideanLin r₀‖ = Real.sqrt (‖S.toEuclideanLin r₀‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (α ^ 2 * ‖r₀‖ ^ 2 + ‖S.toEuclideanLin r₀‖ ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
    simpa only [mul_comm ‖r₀‖ _] using mul_le_mul_of_nonneg_left hS_le hr0_pos.le

/-- **Small-`\alpha` CGW peak divergence**: when `S` is skew-symmetric and `S (b - S x₀) ≠ 0`,
the step-1 CGW residual norm blows up to `+∞` as `α → 0⁺`. -/
theorem tendsto_cgwSeq_step1_norm_residual_atTop {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) (hSr : S.toEuclideanLin (b - S.toEuclideanLin x₀) ≠ 0) :
    Tendsto (fun α : ℝ ↦ ‖(cgwSeq (α • (1 : Matrix I I ℝ) + S) b x₀ 1).r‖)
      (𝓝[>] 0) atTop := by
  let r₀ : ℝ → EuclideanSpace ℝ I := fun α ↦ b - (α • (1 : Matrix I I ℝ) + S).toEuclideanLin x₀
  have hS_cont : Continuous (fun α : ℝ ↦ ‖S.toEuclideanLin (r₀ α)‖) :=
    ((toEuclideanCLM (n := I) (𝕜 := ℝ) S).continuous.comp (continuous_sss_r0 S b x₀)).norm
  have hlim_S : Tendsto (fun α : ℝ ↦ ‖S.toEuclideanLin (r₀ α)‖) (𝓝[>] 0)
      (𝓝 ‖S.toEuclideanLin (b - S.toEuclideanLin x₀)‖) := by
    have h0 : ‖S.toEuclideanLin (r₀ 0)‖ = ‖S.toEuclideanLin (b - S.toEuclideanLin x₀)‖ := by
      simp [r₀]
    exact (h0 ▸ hS_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto (fun α : ℝ ↦ α⁻¹ * ‖S.toEuclideanLin (r₀ α)‖) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.atTop_mul_pos (norm_pos_iff.mpr hSr) hlim_S
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun α (hα : 0 < α) ↦ ?_)
  dsimp only
  rw [cgwSeq_step1_sss hα hS b x₀, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (inv_pos.mpr hα)]

/-- **Small-`\alpha` MRS^3 step-1 stability**: under `S (b - S x₀) ≠ 0`, the step-1 `MRS^3`
residual norm stays bounded (`≤ ‖r₀‖`) and converges to `‖b - S x₀‖` as `α → 0` (`α ≠ 0`),
matching exact step-1 skew-symmetric stagnation without residual blow-up. -/
theorem tendsto_mrs3Seq_step1_norm_residual {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (b x₀ : EuclideanSpace ℝ I) (hSr : S.toEuclideanLin (b - S.toEuclideanLin x₀) ≠ 0) :
    Tendsto
      (fun α : ℝ ↦ ‖b - (α • (1 : Matrix I I ℝ) + S).toEuclideanLin
        (mrs3Seq (α • (1 : Matrix I I ℝ) + S) α b x₀ 1).x‖)
      (𝓝[≠] 0) (𝓝 ‖b - S.toEuclideanLin x₀‖) := by
  let r₀ : ℝ → EuclideanSpace ℝ I := fun α ↦ b - (α • (1 : Matrix I I ℝ) + S).toEuclideanLin x₀
  have hr₀_cont : Continuous r₀ := continuous_sss_r0 S b x₀
  have hS_cont : Continuous (fun α : ℝ ↦ S.toEuclideanLin (r₀ α)) :=
    (toEuclideanCLM (n := I) (𝕜 := ℝ) S).continuous.comp hr₀_cont
  let f : ℝ → ℝ := fun α ↦ ‖S.toEuclideanLin (r₀ α)‖ * ‖r₀ α‖ /
    Real.sqrt (α ^ 2 * ‖r₀ α‖ ^ 2 + ‖S.toEuclideanLin (r₀ α)‖ ^ 2)
  have hS0 : ‖S.toEuclideanLin (r₀ 0)‖ ≠ 0 := by simpa [r₀] using norm_ne_zero_iff.mpr hSr
  have hden0 : Real.sqrt ((0 : ℝ) ^ 2 * ‖r₀ 0‖ ^ 2 + ‖S.toEuclideanLin (r₀ 0)‖ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcont_f : ContinuousAt f 0 :=
    ((hS_cont.continuousAt.norm.mul hr₀_cont.continuousAt.norm).div
      ((Real.continuous_sqrt.comp ((continuous_pow 2).mul (hr₀_cont.norm.pow 2) |>.add
        (hS_cont.norm.pow 2))).continuousAt) hden0)
  have hf0 : f 0 = ‖b - S.toEuclideanLin x₀‖ := by
    have hSr_norm : Real.sqrt ((0 : ℝ) ^ 2 * ‖r₀ 0‖ ^ 2 + ‖S.toEuclideanLin (r₀ 0)‖ ^ 2) =
        ‖S.toEuclideanLin (b - S.toEuclideanLin x₀)‖ := by simp [r₀]
    dsimp only [f]
    rw [hSr_norm, show r₀ 0 = b - S.toEuclideanLin x₀ by simp [r₀],
      mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hSr)]
  exact ((hf0 ▸ hcont_f.tendsto).mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun α (hα : α ≠ 0) ↦
      (mrs3Seq_step1_norm_residual_sss hα hS b x₀).1.symm)

/-- **Odd-step stagnation of `MRS^3` at `α = 0`**: when `S` is skew-symmetric and invertible,
for every `m : ℕ`, step `2 * m + 1` leaves the iterate and residual norm unchanged from step
`2 * m`. -/
theorem mrs3Seq_zero_alpha_odd_stagnation {S : Matrix I I ℝ} (hS : IsSkewSymm S)
    (hunit : IsUnit S) (b x₀ : EuclideanSpace ℝ I) (m : ℕ) :
    (mrs3Seq S 0 b x₀ (2 * m + 1)).x = (mrs3Seq S 0 b x₀ (2 * m)).x ∧
      ‖b - S.toEuclideanLin (mrs3Seq S 0 b x₀ (2 * m + 1)).x‖ =
        ‖b - S.toEuclideanLin (mrs3Seq S 0 b x₀ (2 * m)).x‖ := by
  set r₀ := b - S.toEuclideanLin x₀
  set β := lanczosBeta S r₀
  have hS_sub : S - (0 : ℝ) • (1 : Matrix I I ℝ) = S := by simp
  by_cases hβ : ∀ k, 1 ≤ k → k ≤ 2 * m + 1 → β k ≠ 0
  · have hβ_2m : ∀ k, 1 ≤ k → k ≤ 2 * m → β k ≠ 0 := fun k hk1 hk2 ↦ hβ k hk1 (by omega)
    have hZ_2m := ZSeq_ne_zero_of_lanczosBeta 0 hS (by simpa using hunit) r₀ hβ_2m
    have hZ_2m1 := ZSeq_ne_zero_of_lanczosBeta 0 hS (by simpa using hunit) r₀ hβ
    have hinv0 := mrs3Seq_invariants_of_ne_zero S 0 b x₀ (2 * m)
      (by simpa [hS_sub] using hβ_2m) (by simpa [hS_sub] using hZ_2m)
    have hinv1 := mrs3Seq_invariants_of_ne_zero S 0 b x₀ (2 * m + 1)
      (by simpa [hS_sub] using hβ) (by simpa [hS_sub] using hZ_2m1)
    have hZ_last : ZSeq 0 β (2 * m + 2) ≠ 0 := hZ_2m1 (2 * m + 2) (by omega) (by omega)
    have hμ_last : mrs3StepMu 0 β ‖r₀‖ (2 * m + 1) = 0 := by
      rw [mrs3StepMu_succ, givensCosSeq_odd 0 β (⟨m, rfl⟩ : Odd (2 * m + 1)),
        show 2 * m + 1 + 1 = 2 * m + 2 by ring]
      simp only [hZ_last, ↓reduceIte, RSeq_zero_alpha_even β m, zero_div, Real.sqrt_zero,
        mul_zero, zero_mul]
    have hx_eq : (mrs3Seq S 0 b x₀ (2 * m + 1)).x = (mrs3Seq S 0 b x₀ (2 * m)).x := by
      rw [hinv1.1, hinv0.1, hS_sub, Fin.sum_univ_castSucc, Fin.val_last, hμ_last, zero_smul,
        add_zero]; rfl
    exact ⟨hx_eq, by rw [hx_eq]⟩
  · push Not at hβ
    classical
    let t₀ := Nat.find hβ
    have ht₀ : 1 ≤ t₀ ∧ t₀ ≤ 2 * m + 1 ∧ β t₀ = 0 := Nat.find_spec hβ
    have hprev : ∀ s, 1 ≤ s → s < t₀ → β s ≠ 0 := fun s hs1 hlt h0 ↦
      Nat.find_min hβ hlt ⟨hs1, hlt.le.trans ht₀.2.1, h0⟩
    have hS0 : IsShiftedSkewSymm S 0 := ⟨S, hS, by simp⟩
    rcases eq_or_lt_of_le ht₀.1 with ht1 | ht2
    · have hβ1 : β 1 = 0 := by rw [ht1]; exact ht₀.2.2
      have hr0 : r₀ = 0 := by simpa [β, lanczosBeta_one] using hβ1
      have hε0 : (mrs3Seq S 0 b x₀ 0).ε = 0 := by
        rw [mrs3Seq_zero, mrs3Init_def]
        change -‖r₀‖ = 0; rw [hr0, norm_zero, neg_zero]
      have hx_eq : (mrs3Seq S 0 b x₀ (2 * m + 1)).x = (mrs3Seq S 0 b x₀ (2 * m)).x := by
        rw [mrs3Seq_eq_of_eps_eq_zero S 0 b x₀ (Nat.zero_le (2 * m + 1)) hε0,
          mrs3Seq_eq_of_eps_eq_zero S 0 b x₀ (Nat.zero_le (2 * m)) hε0]
      exact ⟨hx_eq, by rw [hx_eq]⟩
    · set p : ℕ := t₀ - 2
      have hp_eq : p + 2 = t₀ := by omega
      obtain ⟨_, heps, _, _⟩ := mrs3Seq_minimalResidual_of_ne_zero hS0 hunit b x₀
        (j := p + 1) (by simpa [hS_sub] using fun s hs1 hs2 ↦ hprev s hs1 (by omega))
      have heps0 : (mrs3Seq S 0 b x₀ (p + 1)).ε = 0 := by
        rw [heps, hS_sub]
        exact mrs3ResScalar_succ_eq_zero_of_beta_eq_zero 0 β ‖r₀‖ (hp_eq ▸ ht₀.2.2)
      have hx_eq : (mrs3Seq S 0 b x₀ (2 * m + 1)).x = (mrs3Seq S 0 b x₀ (2 * m)).x := by
        rw [mrs3Seq_eq_of_eps_eq_zero S 0 b x₀ (by omega : p + 1 ≤ 2 * m + 1) heps0,
          mrs3Seq_eq_of_eps_eq_zero S 0 b x₀ (by omega : p + 1 ≤ 2 * m) heps0]
      exact ⟨hx_eq, by rw [hx_eq]⟩

/-- Normal-equations condition number squaring identity:
`(Aᵀ * A).l2CondNumber = A.l2CondNumber ^ 2` unconditionally for every real square matrix `A`. -/
theorem l2CondNumber_transpose_mul_self (A : Matrix I I ℝ) :
    (Aᵀ * A).l2CondNumber = A.l2CondNumber ^ 2 := by
  by_cases hA : IsUnit A
  · have hnorm1 : ‖Aᵀ * A‖ = ‖A‖ * ‖A‖ := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        CStarRing.norm_star_mul_self (x := A)
    have hnorm2 : ‖(Aᵀ * A)⁻¹‖ = ‖A⁻¹‖ * ‖A⁻¹‖ := by
      have hinv : (Aᵀ * A)⁻¹ = A⁻¹ * (A⁻¹)ᵀ := by
        rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
      have h := CStarRing.norm_star_mul_self (x := (A⁻¹)ᵀ)
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose] at h
      rw [hinv, h, ← Matrix.conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    rw [l2CondNumber_def, l2CondNumber_def, hnorm1, hnorm2]; ring
  · have hnotA : ¬ IsUnit A.det := fun hd ↦ hA (A.isUnit_iff_isUnit_det.mpr hd)
    have hdet0 : A.det = 0 := by by_contra hne; exact hnotA (Ne.isUnit hne)
    have hdetAA : (Aᵀ * A).det = 0 := by rw [Matrix.det_mul, hdet0, mul_zero]
    rw [l2CondNumber_eq_zero_of_det_eq_zero hdetAA, l2CondNumber_eq_zero_of_det_eq_zero hdet0,
      zero_pow two_ne_zero]

private lemma energyNorm_transpose_mul_self_sub_inv {A : Matrix I I ℝ} (hA : IsUnit A)
    (b x : EuclideanSpace ℝ I) :
    (Aᵀ * A).energyNorm (x - A⁻¹.toEuclideanLin b) = ‖b - A.toEuclideanLin x‖ := by
  have hinner : ∀ v : EuclideanSpace ℝ I, (Aᵀ * A).energyNorm v = ‖A.toEuclideanLin v‖ := by
    intro v
    rw [Matrix.energyNorm_def, RCLike.re_to_real]
    have heq : ⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ = ‖A.toEuclideanLin v‖ ^ 2 := calc
      ⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ
          = ⟪v, Aᵀ.toEuclideanLin (A.toEuclideanLin v)⟫_ℝ := by
            simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
      _ = ⟪(Aᵀ)ᴴ.toEuclideanLin v, A.toEuclideanLin v⟫_ℝ := by
            rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint]
      _ = ‖A.toEuclideanLin v‖ ^ 2 := by
            rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
              real_inner_self_eq_norm_sq]
    rw [heq, Real.sqrt_sq (norm_nonneg _)]
  rw [hinner, map_sub, (inv_toEuclideanLin_apply hA b).2, ← norm_neg,
    show -(A.toEuclideanLin x - b) = b - A.toEuclideanLin x by abel]

/-- CGNR normal-equations residual optimality over `x₀ + K_k(Aᵀ A, Aᵀ r₀)` and Chebyshev
convergence rate `2 * ((κ₂(A) - 1) / (κ₂(A) + 1)) ^ k` (`κ₂(A) = √(κ₂(Aᵀ A))`). -/
theorem cgnrSeq_norm_residual_le {A : Matrix I I ℝ} (hA : IsUnit A)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (∀ y : EuclideanSpace ℝ I,
      y - x₀ ∈ Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin
          (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀)) k →
        ‖b - A.toEuclideanLin (cgnrSeq A b x₀ k).x‖ ≤ ‖b - A.toEuclideanLin y‖) ∧
      (∀ [Nonempty I],
        ‖b - A.toEuclideanLin (cgnrSeq A b x₀ k).x‖ ≤
          2 * ((A.l2CondNumber - 1) / (A.l2CondNumber + 1)) ^ k * ‖b - A.toEuclideanLin x₀‖) := by
  have hM := posDef_transpose_mul_self_of_isUnit hA
  have hAT_unit : IsUnit Aᵀ := Aᵀ.isUnit_iff_isUnit_det.mpr
    (by simpa [Matrix.det_transpose] using A.isUnit_iff_isUnit_det.mp hA)
  have hinv_b : (Aᵀ * A)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin b) = A⁻¹.toEuclideanLin b := by
    calc (Aᵀ * A)⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin b)
        = A⁻¹.toEuclideanLin (Aᵀ⁻¹.toEuclideanLin (Aᵀ.toEuclideanLin b)) := by
          rw [Matrix.mul_inv_rev]
          simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
      _ = A⁻¹.toEuclideanLin b := by rw [(inv_toEuclideanLin_apply hAT_unit b).1]
  have hcg := cgnrSeq_x_eq_cgIterate hA b x₀ k
  have hr₀_eq : Aᵀ.toEuclideanLin b - (Aᵀ * A).toEuclideanLin x₀ =
      Aᵀ.toEuclideanLin (b - A.toEuclideanLin x₀) := by
    rw [map_sub]; simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
  refine ⟨fun y hy ↦ ?_, fun [Nonempty I] ↦ ?_⟩
  · have hy' : y - x₀ ∈ Module.End.krylovSubspace (Aᵀ * A).toEuclideanLin
        (Aᵀ.toEuclideanLin b - (Aᵀ * A).toEuclideanLin x₀) k := by rwa [hr₀_eq]
    have hmin := ((Matrix.existsUnique_cgIterate_orthog hM (Aᵀ.toEuclideanLin b) x₀ k).2
      ((Aᵀ * A).cgIterate (Aᵀ.toEuclideanLin b) x₀ k)
      (Matrix.cgIterate_sub_mem_krylovSubspace hM _ _ _)).1.mpr
      (fun _ hw ↦ Matrix.cgIterate_orthog hM _ _ _ hw) y hy'
    rw [← hcg] at hmin
    rwa [hinv_b, energyNorm_transpose_mul_self_sub_inv hA,
      energyNorm_transpose_mul_self_sub_inv hA] at hmin
  · have hrate := Matrix.energyNorm_cgIterate_sub_le_l2CondNumber hM (Aᵀ.toEuclideanLin b) x₀ k
    dsimp only at hrate
    rwa [← hcg, hinv_b, energyNorm_transpose_mul_self_sub_inv hA,
      energyNorm_transpose_mul_self_sub_inv hA, l2CondNumber_transpose_mul_self,
      Real.sqrt_sq (Matrix.l2CondNumber_nonneg A)] at hrate

/-- CGNR `Aᵀ * A`-energy norm reformulation (`(Aᵀ * A).energyNorm (x_k - A⁻¹ b) = ‖b - A x_k‖`). -/
theorem cgnrSeq_energyNorm_sub_le [Nonempty I] {A : Matrix I I ℝ} (hA : IsUnit A)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (Aᵀ * A).energyNorm ((cgnrSeq A b x₀ k).x - A⁻¹.toEuclideanLin b) =
        ‖b - A.toEuclideanLin (cgnrSeq A b x₀ k).x‖ ∧
      (Aᵀ * A).energyNorm ((cgnrSeq A b x₀ k).x - A⁻¹.toEuclideanLin b) ≤
        2 * ((A.l2CondNumber - 1) / (A.l2CondNumber + 1)) ^ k * ‖b - A.toEuclideanLin x₀‖ := by
  rw [energyNorm_transpose_mul_self_sub_inv hA]
  exact ⟨rfl, (cgnrSeq_norm_residual_le hA b x₀ k).2⟩

/-- HWL residual optimality and Chebyshev conditioning bound on invertible skew-symmetric systems
`S` (`α = 0`). -/
theorem hwlSeq_norm_residual_le {S : Matrix I I ℝ} (hS : IsSkewSymm S) (hSu : IsUnit S)
    (b x₀ : EuclideanSpace ℝ I) (k : ℕ) :
    (∀ y : EuclideanSpace ℝ I,
      y - x₀ ∈ Module.End.krylovSubspace (Sᵀ * S).toEuclideanLin
          (Sᵀ.toEuclideanLin (b - S.toEuclideanLin x₀)) k →
        ‖b - S.toEuclideanLin (hwlSeq S b x₀ k).x‖ ≤ ‖b - S.toEuclideanLin y‖) ∧
      (∀ [Nonempty I],
        ‖b - S.toEuclideanLin (hwlSeq S b x₀ k).x‖ ≤
          2 * ((S.l2CondNumber - 1) / (S.l2CondNumber + 1)) ^ k * ‖b - S.toEuclideanLin x₀‖) := by
  simpa only [hwlSeq_x_eq_cgnrSeq_x hS b x₀ k] using cgnrSeq_norm_residual_le hSu b x₀ k

/-- Master solver-properties comparison summary across `MRS^3`, `GMRES`, `GCR` / `Orthomin(1)`,
`CGW`, `HWL`, and `CGNR`:
- for `α ≠ 0` (`IsShiftedSkewSymm A α`), `MRS^3 = GMRES = FullGCR = TruncGCR`, achieving global
  minimal-residual optimality over `x₀ + K_k(A, r₀)`; for `α > 0`, `MRS^3` beats or equals `CGW`
  and matches Gutknecht--Rozložník;
- for `α = 0` (`IsSkewSymm S`, `IsUnit S`), `MRS^3 = GMRES` remains optimal over `x₀ + K_k(S, r₀)`
  while `GCR` freezes, `CGW` does not apply (`¬ (Matrix.symPart S).PosDef`), and `HWL = CGNR`
  minimizes residuals over the normal-equations subspace `x₀ + K_k(Sᵀ S, Sᵀ r₀)` with squared
  condition number `(Sᵀ S).l2CondNumber = S.l2CondNumber ^ 2`. -/
theorem cgnr_hwl_vs_mrs3_summary [Nonempty I] :
    (∀ (A : Matrix I I ℝ) (α : ℝ), IsShiftedSkewSymm A α → α ≠ 0 →
      ∀ (b x₀ : EuclideanSpace ℝ I) (k : ℕ),
        (mrs3Seq A α b x₀ k).x = A.gmresIterate b x₀ k ∧
        (mrs3Seq A α b x₀ k).x = (fullGcrSeq A b x₀ k).x ∧
        (mrs3Seq A α b x₀ k).x = (truncGcrSeq A b x₀ k).x ∧
        ∀ y : EuclideanSpace ℝ I,
          y - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k →
            ‖b - A.toEuclideanLin (mrs3Seq A α b x₀ k).x‖ ≤ ‖b - A.toEuclideanLin y‖) ∧
    (∀ (S : Matrix I I ℝ), IsSkewSymm S → IsUnit S →
      ∀ (b x₀ : EuclideanSpace ℝ I) (k : ℕ),
        ¬ (Matrix.symPart S).PosDef ∧
        (mrs3Seq S 0 b x₀ k).x = S.gmresIterate b x₀ k ∧
        (fullGcrSeq S b x₀ k).x = x₀ ∧ (truncGcrSeq S b x₀ k).x = x₀ ∧
        (hwlSeq S b x₀ k).x = (cgnrSeq S b x₀ k).x ∧
        (Sᵀ * S).l2CondNumber = S.l2CondNumber ^ 2 ∧
        ‖b - S.toEuclideanLin (hwlSeq S b x₀ k).x‖ ≤
          2 * ((S.l2CondNumber - 1) / (S.l2CondNumber + 1)) ^ k * ‖b - S.toEuclideanLin x₀‖) := by
  refine ⟨fun A α hA hα b x₀ k ↦ ?_, fun S hS hSu b x₀ k ↦ ?_⟩
  · have hunit := hA.isUnit_of_ne_zero hα
    have heq := mrs3Seq_eq_gmresIterate_eq_fullGcrSeq_eq_truncGcrSeq hA hα b x₀ k
    refine ⟨heq.1, heq.1.trans heq.2.1, heq.1.trans (heq.2.1.trans heq.2.2), fun y hy ↦ ?_⟩
    exact ((Matrix.isGMRESSeq_iff.mp (isGMRESSeq_mrs3Seq hA hunit b x₀)).2 k).2 y hy
  · have hS0 : IsShiftedSkewSymm S 0 := ⟨S, hS, by simp⟩
    exact ⟨not_posDef_symPart_of_isSkewSymm hS, mrs3Seq_x_eq_gmresIterate hS0 hSu b x₀ k,
      (fullGcrSeq_x_eq_initial_of_isSkewSymm hS b x₀ k).1,
      (truncGcrSeq_x_eq_initial_of_isSkewSymm hS b x₀ k).1,
      hwlSeq_x_eq_cgnrSeq_x hS b x₀ k, l2CondNumber_transpose_mul_self S,
      (hwlSeq_norm_residual_le hS hSu b x₀ k).2⟩

end SolverComparison

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma norm_finTwoE0 : ‖finTwoE0‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp [finTwoE0_apply]

private lemma norm_finTwoE1 : ‖finTwoE1‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two]
  simp [finTwoE1_apply]

private lemma finTwoSkewWitness_eq_finTwoJ : finTwoSkewWitness = finTwoJ := by
  ext i j; simp

/-- Shifted `Fin 2` witness on `finTwoShiftedWitness` (`α = 2`, `b = finTwoE0`, `x₀ = 0`):
all minimal-residual methods agree at all `k`, `‖r₁^{MRS^3}‖ = 1 / √5 < 1 / 2 = ‖r₁^{CGW}‖`
satisfying Gutknecht--Rozložník, and exact termination occurs by `k = 2`. -/
theorem comparison_finTwoShiftedWitness (k : ℕ) :
    let A := finTwoShiftedWitness
    let b := finTwoE0
    (mrs3Seq A 2 b 0 k).x = A.gmresIterate b 0 k ∧
      (mrs3Seq A 2 b 0 k).x = (fullGcrSeq A b 0 k).x ∧
      (mrs3Seq A 2 b 0 k).x = (truncGcrSeq A b 0 k).x ∧
      ‖b - A.toEuclideanLin (mrs3Seq A 2 b 0 1).x‖ = 1 / Real.sqrt 5 ∧
      ‖b - A.toEuclideanLin (cgwSeq A b 0 1).x‖ = 1 / 2 ∧
      ‖b - A.toEuclideanLin (mrs3Seq A 2 b 0 1).x‖ < ‖b - A.toEuclideanLin (cgwSeq A b 0 1).x‖ ∧
      b - A.toEuclideanLin (mrs3Seq A 2 b 0 2).x = 0 := by
  have hA := isShiftedSkewSymm_finTwoShiftedWitness
  have hunit := isUnit_finTwoShiftedWitness
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have heq := mrs3Seq_eq_gmresIterate_eq_fullGcrSeq_eq_truncGcrSeq hA h2ne finTwoE0 0 k
  have hr0_eq : finTwoE0 - finTwoShiftedWitness.toEuclideanLin (0 : EuclideanSpace ℝ (Fin 2)) =
      finTwoE0 := by simp
  have hA_eq : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + finTwoSkewWitness =
      finTwoShiftedWitness := finTwoShiftedWitness_def.symm
  have hmrs1 : ‖finTwoE0 - finTwoShiftedWitness.toEuclideanLin
      (mrs3Seq finTwoShiftedWitness 2 finTwoE0 0 1).x‖ = 1 / Real.sqrt 5 := by
    have hstep1 := (mrs3Seq_step1_norm_residual_sss h2ne isSkewSymm_finTwoSkewWitness finTwoE0 0).1
    have hJe0 : ‖finTwoSkewWitness.toEuclideanLin finTwoE0‖ = 1 := by
      rw [finTwoSkewWitness_eq_finTwoJ, finTwoJ_e0, norm_finTwoE1]
    rw [hA_eq, hr0_eq, hJe0, norm_finTwoE0] at hstep1
    norm_num at hstep1
    simpa [one_div] using hstep1
  have hcgw1 : ‖finTwoE0 - finTwoShiftedWitness.toEuclideanLin
      (cgwSeq finTwoShiftedWitness finTwoE0 0 1).x‖ = 1 / 2 := by
    have hr := cgwSeq_step1_sss (α := 2) (by norm_num) isSkewSymm_finTwoSkewWitness finTwoE0 0
    dsimp only at hr
    rw [hA_eq, hr0_eq, finTwoSkewWitness_eq_finTwoJ, finTwoJ_e0] at hr
    rw [← cgwSeq_r_eq_sub posDef_symPart_finTwoShiftedWitness, hr, norm_smul, norm_neg,
      Real.norm_of_nonneg (by norm_num), norm_finTwoE1, mul_one]
    norm_num
  have hlt : ‖finTwoE0 - finTwoShiftedWitness.toEuclideanLin
      (mrs3Seq finTwoShiftedWitness 2 finTwoE0 0 1).x‖ <
      ‖finTwoE0 - finTwoShiftedWitness.toEuclideanLin
        (cgwSeq finTwoShiftedWitness finTwoE0 0 1).x‖ := by
    rw [hmrs1, hcgw1]
    exact one_div_lt_one_div_of_lt (by norm_num) (by rw [Real.lt_sqrt (by norm_num)]; norm_num)
  have hmrs2 : finTwoE0 - finTwoShiftedWitness.toEuclideanLin
      (mrs3Seq finTwoShiftedWitness 2 finTwoE0 0 2).x = 0 :=
    (sub_toEuclideanLin_mrs3Seq_eq_zero_of_card_le hA hunit finTwoE0 0 (by simp)).1
  exact ⟨heq.1, heq.1.trans heq.2.1, heq.1.trans (heq.2.1.trans heq.2.2),
    hmrs1, hcgw1, hlt, hmrs2⟩

/-- Skew-symmetric (`α = 0`) witness on `finTwoJ`, `b = finTwoE0`, `x₀ = 0`:
CGW does not apply (`¬ (Matrix.symPart finTwoJ).PosDef`), GCR freezes at `0`, `MRS^3` stagnates at
odd step `1` and solves at step `2`, and `HWL = CGNR` solves at step `1`. -/
theorem comparison_finTwoJ_zero_shift (k : ℕ) :
    ¬ (Matrix.symPart finTwoJ).PosDef ∧
      (fullGcrSeq finTwoJ finTwoE0 0 k).x = 0 ∧
      (truncGcrSeq finTwoJ finTwoE0 0 k).x = 0 ∧
      (mrs3Seq finTwoJ 0 finTwoE0 0 1).x = 0 ∧
      ‖finTwoE0 - finTwoJ.toEuclideanLin (mrs3Seq finTwoJ 0 finTwoE0 0 1).x‖ =
        ‖finTwoE0 - finTwoJ.toEuclideanLin (mrs3Seq finTwoJ 0 finTwoE0 0 0).x‖ ∧
      ‖finTwoE0 - finTwoJ.toEuclideanLin (mrs3Seq finTwoJ 0 finTwoE0 0 2).x‖ = 0 ∧
      (hwlSeq finTwoJ finTwoE0 0 1).x = (cgnrSeq finTwoJ finTwoE0 0 1).x ∧
      finTwoE0 - finTwoJ.toEuclideanLin (hwlSeq finTwoJ finTwoE0 0 1).x = 0 := by
  have hS0 : IsShiftedSkewSymm finTwoJ 0 := ⟨finTwoJ, isSkewSymm_finTwoJ, by simp⟩
  have hstag := mrs3Seq_zero_alpha_odd_stagnation isSkewSymm_finTwoJ isUnit_finTwoJ finTwoE0 0 0
  have hx1 : (mrs3Seq finTwoJ 0 finTwoE0 0 1).x = 0 := by
    simpa [mrs3Seq_zero, mrs3Init_def] using hstag.1
  have hr2 : ‖finTwoE0 - finTwoJ.toEuclideanLin (mrs3Seq finTwoJ 0 finTwoE0 0 2).x‖ = 0 := by
    rw [(sub_toEuclideanLin_mrs3Seq_eq_zero_of_card_le hS0 isUnit_finTwoJ finTwoE0 0
      (by simp)).1, norm_zero]
  have hhwl_res : finTwoE0 - finTwoJ.toEuclideanLin (hwlSeq finTwoJ finTwoE0 0 1).x = 0 := by
    rw [(witness_hwl_cgnr_finTwoJ).2.2, finTwoJ_neg_e1, sub_self]
  exact ⟨not_posDef_symPart_of_isSkewSymm isSkewSymm_finTwoJ,
    (fullGcrSeq_x_eq_initial_of_isSkewSymm isSkewSymm_finTwoJ finTwoE0 0 k).1,
    (truncGcrSeq_x_eq_initial_of_isSkewSymm isSkewSymm_finTwoJ finTwoE0 0 k).1,
    hx1, hstag.2, hr2, (witness_hwl_cgnr_finTwoJ).1, hhwl_res⟩

/-- Real `2 × 2` (`4 × 4`) 2D advection--diffusion witness `advDiffMatFlat 2 2 α 1`:
GCR collapses, CGW step-1 residual blows up, and `MRS^3` remains bounded as `α → 0⁺`, while at
`α = 1`, `MRS^3 = GMRES = FullGCR = TruncGCR`, `‖r₁^{MRS^3}‖ < ‖r₁^{CGW}‖`, and
`(Aᵀ * A).l2CondNumber = A.l2CondNumber ^ 2`. -/
theorem comparison_advDiffMatFlat_two_two (k : ℕ) :
    let S := advDiffSkewFlat 2 2 1
    let A := advDiffMatFlat 2 2 1 1
    let b : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    S.toEuclideanLin b ≠ 0 ∧
      Tendsto (fun α : ℝ ↦ (fullGcrSeq (α • (1 : Matrix (Fin 4) (Fin 4) ℝ) + S) b 0 2).β)
        (𝓝 0) (𝓝 0) ∧
      Tendsto (fun α : ℝ ↦ ‖(cgwSeq (α • (1 : Matrix (Fin 4) (Fin 4) ℝ) + S) b 0 1).r‖)
        (𝓝[>] 0) atTop ∧
      Tendsto (fun α : ℝ ↦
        ‖b - (α • (1 : Matrix (Fin 4) (Fin 4) ℝ) + S).toEuclideanLin
          (mrs3Seq (α • (1 : Matrix (Fin 4) (Fin 4) ℝ) + S) α b 0 1).x‖)
        (𝓝[≠] 0) (𝓝 ‖b‖) ∧
      (mrs3Seq A 1 b 0 k).x = A.gmresIterate b 0 k ∧
      (mrs3Seq A 1 b 0 k).x = (fullGcrSeq A b 0 k).x ∧
      (mrs3Seq A 1 b 0 k).x = (truncGcrSeq A b 0 k).x ∧
      ‖b - A.toEuclideanLin (mrs3Seq A 1 b 0 1).x‖ <
        ‖b - A.toEuclideanLin (cgwSeq A b 0 1).x‖ ∧
      (Aᵀ * A).l2CondNumber = A.l2CondNumber ^ 2 := by
  intro S A b
  have hS : IsSkewSymm S := isSkewSymm_advDiffSkewFlat 2 2 1
  have hSb : S.toEuclideanLin b ≠ 0 := by
    intro h0
    have hmul : S *ᵥ Pi.single 0 1 = ![0, -1, -1, 0] := by
      dsimp only [S]; rw [advDiffSkewFlat_two_two]
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]
    have h1 : (S.toEuclideanLin b).ofLp 1 = (S *ᵥ Pi.single 0 1) 1 := rfl
    rw [h0, hmul] at h1; simp at h1
  have hSr : S.toEuclideanLin (b - S.toEuclideanLin 0) ≠ 0 := by
    simpa [map_zero, sub_zero] using hSb
  have hA : IsShiftedSkewSymm A 1 := isShiftedSkewSymm_advDiffMatFlat 2 2 1 1
  have heq := mrs3Seq_eq_gmresIterate_eq_fullGcrSeq_eq_truncGcrSeq hA one_ne_zero b 0 k
  have hr1_ne : b - A.toEuclideanLin (mrs3Seq A 1 b 0 1).x ≠ 0 := by
    have hstep := (mrs3Seq_step1_norm_residual_sss one_ne_zero hS b 0).1
    have hA_eq : (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + S = A := by
      simpa using (advDiffMatFlat_eq_smul_one_add 2 2 1 1).symm
    rw [hA_eq, show b - A.toEuclideanLin 0 = b by simp, show ‖b‖ = 1 by simp [b]] at hstep
    rw [← norm_ne_zero_iff, hstep]
    exact div_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hSb) one_ne_zero)
      (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨hSb, tendsto_fullGcrSeq_sss_step2_beta_zero hS b 0 hSr,
    tendsto_cgwSeq_step1_norm_residual_atTop hS b 0 hSr,
    by simpa [map_zero, sub_zero] using tendsto_mrs3Seq_step1_norm_residual hS b 0 hSr,
    heq.1, heq.1.trans heq.2.1, heq.1.trans (heq.2.1.trans heq.2.2),
    (mrs3Seq_vs_cgwSeq_residual_eq hA one_pos b 0 (le_refl 1)).2 hr1_ne,
    l2CondNumber_transpose_mul_self A⟩

end Witnesses

end Papers.arxiv_2304_04092
