module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Yong Wang, Hing Cheung So, "A framework
   to generate sparsity-inducing regularizers for enhanced low-rank matrix completion",
   arXiv:2310.04954, https://arxiv.org/abs/2310.04954. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MatrixCompletion.SingularValueProx
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2310_04954.ADMMSubproblems
public import Papers.arxiv_2310_04954.InstancesHOC
public import Papers.arxiv_2310_04954.InstancesHOG
public import Papers.arxiv_2310_04954.InstancesHOW
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2310_04954.LRMCFormulations

/-!
# Repaired ADMM Convergence Analysis and Recovery Performance Metric (`RMSE`)

Formalization under standard Lean axioms of the repaired Proposition 2 convergence analysis
(`\label{Covergence-proof}` in Section 3.2) and the root-mean-square-error (`RMSE`) recovery metric
(`\label{sec:sim}` in Section 4) of Zhi-Yong Wang and Hing Cheung So, *"A framework to generate
sparsity-inducing regularizers for enhanced low-rank matrix completion"* (`arXiv:2310.04954v1`).

## Main declarations

- **Repaired Proposition 2 & concrete `MC-HOW`/`MC-HOC`/`MC-HOG` convergence**:
  `proposition2_repaired_of_shrinkage_bound`, `frobenius_sub_gsvtUpdate_le_of_prox_bound`,
  `proposition2_mcHow_converges`, `proposition2_mcHoc_converges`, `proposition2_mcHog_converges`,
  `admm_rank_one_witness_fin_three_two`.
- **Section 4 recovery metric (`RMSE`)**: `rmse`, `rmse_def`, `rmse_apply`, `rmse_nonneg`,
  `rmse_eq_zero_iff`, `rmse_eq_sampleRMSE`.

## Source correspondence

Corresponds to Sections 3.2 and 4 of `ICASSP2024_2.tex`:
- Proposition 2 (`\label{Covergence-proof}`) repaired convergence, concrete `MC-HOW`/`MC-HOC`/
  `MC-HOG` solvers, & scaled-parameter witness: `proposition2_repaired_of_shrinkage_bound`,
  `frobenius_sub_gsvtUpdate_le_of_prox_bound`, `proposition2_mcHow_converges`,
  `proposition2_mcHoc_converges`, `proposition2_mcHog_converges`,
  `admm_rank_one_witness_fin_three_two`.
- Section 4 (`\label{sec:sim}`), recovery metric `RMSE = ‖X - M‖_F / √(mn)`:
  `rmse`, `rmse_def`, `rmse_apply`, `rmse_nonneg`, `rmse_eq_zero_iff`, `rmse_eq_sampleRMSE`.

## Formalization notes

See `README.md#formalization-notes` (Item 3).
-/

@[expose] public section

namespace Papers.arxiv_2310_04954

open scoped Matrix Matrix.Norms.Frobenius

private lemma geom_sum_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    ∑ j ∈ Finset.range k, q ^ j ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have htele : (1 - q) * (∑ j ∈ Finset.range k, q ^ j) = 1 - q ^ k := by
    rw [Finset.mul_sum]
    have hsub : ∀ j : ℕ, (1 - q) * q ^ j = q ^ j - q ^ (j + 1) := fun j ↦ by
      rw [pow_succ]
      ring
    simp_rw [hsub]
    have h := Finset.sum_range_sub' (fun j : ℕ ↦ q ^ j) k
    simpa only [pow_zero] using h
  rw [le_div_iff₀' h1q, htele]
  linarith [pow_nonneg hq0 k]

private lemma runAdmm_maskProj_E_eq_zero {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ) (ρ₀ μ : ℝ) (P : ℝ → ℝ → ℝ) (k : ℕ) :
    maskProj Ω (runAdmm Ω X ρ₀ μ P k).E = 0 := by
  rcases k with _ | k
  · simp
  · rw [runAdmm_succ, admmStep_E]
    exact maskProj_eUpdate_mem Ω _ _ _

private lemma runAdmm_Λ_succ_eq {m n : ℕ} (Ω : Set (Fin m × Fin n))
    {X : Matrix (Fin m) (Fin n) ℝ} (hXc : maskProj Ωᶜ X = 0)
    {ρ₀ μ : ℝ} (hρ₀ : 0 < ρ₀) (hμ : 1 < μ) (P : ℝ → ℝ → ℝ) (k : ℕ) :
    (runAdmm Ω X ρ₀ μ P (k + 1)).Λ =
      (runAdmm Ω X ρ₀ μ P k).ρ •
        maskProj Ω ((X - (runAdmm Ω X ρ₀ μ P k).E +
          (1 / (runAdmm Ω X ρ₀ μ P k).ρ) • (runAdmm Ω X ρ₀ μ P k).Λ) -
          (runAdmm Ω X ρ₀ μ P (k + 1)).M) := by
  have hρ_pos : 0 < (runAdmm Ω X ρ₀ μ P k).ρ := by
    rw [runAdmm_ρ]
    exact mul_pos hρ₀ (pow_pos (by linarith) k)
  have hEk := runAdmm_maskProj_E_eq_zero Ω X ρ₀ μ P k
  have hEk' := runAdmm_maskProj_E_eq_zero Ω X ρ₀ μ P (k + 1)
  rw [runAdmm_succ]
  ext i j
  by_cases hij : (i, j) ∈ Ω
  · have hEij : (runAdmm Ω X ρ₀ μ P k).E i j = 0 :=
      (maskProj_eq_zero_iff Ω _).mp hEk i j hij
    have hE'ij : (admmStep Ω X μ P (runAdmm Ω X ρ₀ μ P k)).E i j = 0 := by
      simpa [runAdmm_succ] using (maskProj_eq_zero_iff Ω _).mp hEk' i j hij
    rw [admmStep_Λ, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply,
      hE'ij, smul_eq_mul, Matrix.smul_apply, smul_eq_mul, maskProj_apply_mem _ hij,
      Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      hEij, admmStep_M]
    field_simp [hρ_pos.ne']
    ring
  · have hXij : X i j = 0 := (maskProj_eq_zero_iff Ωᶜ X).mp hXc i j hij
    rw [admmStep_Λ, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.sub_apply,
      admmStep_E, eUpdate_apply_notMem _ _ _ hij, hXij, smul_eq_mul, Matrix.smul_apply,
      smul_eq_mul, maskProj_apply_notMem _ hij]
    field_simp [hρ_pos.ne']
    ring

private lemma proposition2_core {m n : ℕ} (Ω : Set (Fin m × Fin n))
    (X : Matrix (Fin m) (Fin n) ℝ)
    (M E Λ : ℕ → Matrix (Fin m) (Fin n) ℝ) (ρ : ℕ → ℝ)
    {ρ₀ μ C : ℝ} (hρ₀ : 0 < ρ₀) (hμ : 1 < μ) (hC : 0 ≤ C)
    (hM0 : M 0 = 0) (hE0 : E 0 = 0) (hΛ0 : Λ 0 = 0) (hρ0 : ρ 0 = ρ₀)
    (hρ_succ : ∀ k, ρ (k + 1) = μ * ρ k)
    (hΛ_succ : ∀ k, Λ (k + 1) = ρ k • maskProj Ω ((X - E k + (1 / ρ k) • Λ k) - M (k + 1)))
    (hΛ_diff : ∀ k, Λ (k + 1) - Λ k = ρ k • (X - M (k + 1) - E (k + 1)))
    (hshrink : ∀ k, ‖(X - E k + (1 / ρ k) • Λ k) - M (k + 1)‖ ≤ C / ρ k) :
    BddAbove (Set.range fun k ↦ ‖M k‖) ∧
    BddAbove (Set.range fun k ↦ ‖E k‖) ∧
    BddAbove (Set.range fun k ↦ ‖Λ k‖) ∧
    Filter.Tendsto (fun k ↦ ‖M (k + 1) - M k‖ ^ 2) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ ‖X - M (k + 1) - E (k + 1)‖ ^ 2) Filter.atTop (nhds 0) := by
  have hρ_eq : ∀ k : ℕ, ρ k = ρ₀ * μ ^ k := by
    intro k
    induction k with
    | zero => simp [hρ0]
    | succ k ih =>
      rw [hρ_succ, ih, pow_succ]
      ring
  have hρ_pos : ∀ k : ℕ, 0 < ρ k := fun k ↦ by
    rw [hρ_eq]
    exact mul_pos hρ₀ (pow_pos (by linarith) k)
  have hρ_ge : ∀ k : ℕ, ρ₀ ≤ ρ k := fun k ↦ by
    rw [hρ_eq]
    exact le_mul_of_one_le_right hρ₀.le (one_le_pow₀ hμ.le)
  have hρ_mono : ∀ k : ℕ, ρ k ≤ ρ (k + 1) := fun k ↦ by
    rw [hρ_succ]
    exact le_mul_of_one_le_left (hρ_pos k).le hμ.le
  have hΛ_bound : ∀ k : ℕ, ‖Λ k‖ ≤ C := by
    intro k
    rcases k with _ | k
    · simp [hΛ0, hC]
    · rw [hΛ_succ, norm_smul, Real.norm_of_nonneg (hρ_pos k).le]
      calc
        ρ k * ‖maskProj Ω _‖
            ≤ ρ k * ‖(X - E k + (1 / ρ k) • Λ k) - M (k + 1)‖ :=
              mul_le_mul_of_nonneg_left (frobenius_norm_maskProj_le Ω _) (hρ_pos k).le
        _ ≤ ρ k * (C / ρ k) := mul_le_mul_of_nonneg_left (hshrink k) (hρ_pos k).le
        _ = C := mul_div_cancel₀ C (hρ_pos k).ne'
  have hres_bound : ∀ k : ℕ, ‖X - M (k + 1) - E (k + 1)‖ ≤ 2 * C / ρ k := by
    intro k
    have hres_eq : X - M (k + 1) - E (k + 1) = (1 / ρ k) • (Λ (k + 1) - Λ k) := by
      rw [hΛ_diff, smul_smul, one_div_mul_cancel (hρ_pos k).ne', one_smul]
    rw [hres_eq, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (hρ_pos k).le)]
    calc
      (1 / ρ k) * ‖Λ (k + 1) - Λ k‖
          ≤ (1 / ρ k) * (‖Λ (k + 1)‖ + ‖Λ k‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (one_div_nonneg.mpr (hρ_pos k).le)
      _ ≤ (1 / ρ k) * (C + C) :=
            mul_le_mul_of_nonneg_left (add_le_add (hΛ_bound (k + 1)) (hΛ_bound k))
              (one_div_nonneg.mpr (hρ_pos k).le)
      _ = 2 * C / ρ k := by ring
  have hM_diff_succ : ∀ j : ℕ, ‖M (j + 2) - M (j + 1)‖ ≤ 4 * C / ρ j := by
    intro j
    let D := X - E (j + 1) + (1 / ρ (j + 1)) • Λ (j + 1)
    have hsplit : M (j + 2) - M (j + 1) =
        (M (j + 2) - D) + ((X - M (j + 1) - E (j + 1)) + (1 / ρ (j + 1)) • Λ (j + 1)) := by
      ext a b
      dsimp [D]
      ring
    have h1 : ‖M (j + 2) - D‖ ≤ C / ρ (j + 1) := by rw [norm_sub_rev]; exact hshrink (j + 1)
    have h2 : ‖(1 / ρ (j + 1)) • Λ (j + 1)‖ ≤ C / ρ (j + 1) := by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (hρ_pos (j + 1)).le)]
      calc
        (1 / ρ (j + 1)) * ‖Λ (j + 1)‖
            ≤ (1 / ρ (j + 1)) * C :=
              mul_le_mul_of_nonneg_left (hΛ_bound (j + 1))
                (one_div_nonneg.mpr (hρ_pos (j + 1)).le)
        _ = C / ρ (j + 1) := one_div_mul_eq_div _ _
    have hle1 : C / ρ (j + 1) ≤ C / ρ j := div_le_div_of_nonneg_left hC (hρ_pos j) (hρ_mono j)
    have htri1 :
        ‖M (j + 2) - M (j + 1)‖ ≤
          ‖M (j + 2) - D‖ + (‖X - M (j + 1) - E (j + 1)‖ + ‖(1 / ρ (j + 1)) • Λ (j + 1)‖) := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    have h4 : C / ρ j + (2 * C / ρ j + C / ρ j) = 4 * C / ρ j := by ring
    linarith [htri1, h1, h2, hle1, hres_bound j, h4]
  have hM_diff0 : ‖M 1 - M 0‖ ≤ ‖X‖ + C / ρ₀ := by
    have hsh0 : ‖X - M 1‖ ≤ C / ρ₀ := by
      have h := hshrink 0
      rwa [hE0, hΛ0, hρ0, sub_zero, smul_zero, add_zero] at h
    rw [hM0, sub_zero, ← sub_sub_cancel X (M 1)]
    exact (norm_sub_le X (X - M 1)).trans (add_le_add le_rfl hsh0)
  have hM_bdd : BddAbove (Set.range fun k ↦ ‖M k‖) := by
    let B_M : ℝ := (‖X‖ + C / ρ₀) + (4 * C / ρ₀) * (1 / (1 - μ⁻¹))
    refine ⟨B_M, ?_⟩
    rintro _ ⟨k, rfl⟩
    have htri : ‖M k‖ ≤ ∑ j ∈ Finset.range k, ‖M (j + 1) - M j‖ := by
      induction k with
      | zero => simp [hM0]
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have heq : M (k + 1) = M k + (M (k + 1) - M k) := (add_sub_cancel (M k) (M (k + 1))).symm
        calc
          ‖M (k + 1)‖ ≤ ‖M k‖ + ‖M (k + 1) - M k‖ :=
            (congrArg norm heq).trans_le (norm_add_le _ _)
          _ ≤ (∑ j ∈ Finset.range k, ‖M (j + 1) - M j‖) + ‖M (k + 1) - M k‖ :=
            add_le_add ih le_rfl
    refine htri.trans ?_
    rcases k with _ | k
    · simp only [Finset.range_zero, Finset.sum_empty, B_M]
      have hmu1 : 0 < 1 - μ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hμ)
      positivity
    · rw [Finset.sum_range_succ']
      have htail :
          (∑ j ∈ Finset.range k, ‖M (j + 2) - M (j + 1)‖) ≤
            (4 * C / ρ₀) * (1 / (1 - μ⁻¹)) := by
        have hterm : ∀ j : ℕ, ‖M (j + 2) - M (j + 1)‖ ≤ (4 * C / ρ₀) * (μ⁻¹) ^ j := fun j ↦ by
          refine (hM_diff_succ j).trans_eq ?_
          rw [hρ_eq, inv_pow]
          ring
        refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (geom_sum_le_inv_one_sub (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hμ) k)
          (by positivity)
      rw [add_comm]
      exact add_le_add hM_diff0 htail
  have hE_bdd : BddAbove (Set.range fun k ↦ ‖E k‖) := by
    obtain ⟨B_M, hBM⟩ := hM_bdd
    refine ⟨‖X‖ + B_M + 2 * C / ρ₀, ?_⟩
    rintro _ ⟨k, rfl⟩
    rcases k with _ | k
    · dsimp only
      rw [hE0, norm_zero]
      have hBM0 : 0 ≤ B_M := (norm_nonneg (M 0)).trans (hBM ⟨0, rfl⟩)
      positivity
    · have hdecomp : E (k + 1) = X - M (k + 1) - (X - M (k + 1) - E (k + 1)) :=
        (sub_sub_cancel (X - M (k + 1)) (E (k + 1))).symm
      have hnormE : ‖E (k + 1)‖ ≤ ‖X‖ + ‖M (k + 1)‖ + ‖X - M (k + 1) - E (k + 1)‖ := by
        calc
          ‖E (k + 1)‖ = ‖(X - M (k + 1)) - (X - M (k + 1) - E (k + 1))‖ :=
            congrArg norm hdecomp
          _ ≤ ‖X - M (k + 1)‖ + ‖X - M (k + 1) - E (k + 1)‖ := norm_sub_le _ _
          _ ≤ (‖X‖ + ‖M (k + 1)‖) + ‖X - M (k + 1) - E (k + 1)‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
      have hres_k : ‖X - M (k + 1) - E (k + 1)‖ ≤ 2 * C / ρ₀ :=
        (hres_bound k).trans (div_le_div_of_nonneg_left (by positivity) hρ₀ (hρ_ge k))
      linarith [hBM ⟨k + 1, rfl⟩]
  have hΛ_bdd : BddAbove (Set.range fun k ↦ ‖Λ k‖) :=
    ⟨C, by rintro _ ⟨k, rfl⟩; exact hΛ_bound k⟩
  have hinv_tend : Filter.Tendsto (fun k : ℕ ↦ 1 / ρ k) Filter.atTop (nhds 0) := by
    have heq : (fun k : ℕ ↦ 1 / ρ k) = fun k : ℕ ↦ (1 / ρ₀) * (μ⁻¹) ^ k := by
      ext k
      rw [hρ_eq, inv_pow]
      ring
    rw [heq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by linarith))
      (inv_lt_one_of_one_lt₀ hμ)).const_mul (1 / ρ₀)
  have hM_tend : Filter.Tendsto (fun k ↦ ‖M (k + 1) - M k‖ ^ 2) Filter.atTop (nhds 0) := by
    have hnorm_tend : Filter.Tendsto (fun k ↦ ‖M (k + 1) - M k‖) Filter.atTop (nhds 0) := by
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hinv_tend.const_mul (4 * C)) (fun j ↦ norm_nonneg _) (fun j ↦ ?_)
      refine (hM_diff_succ j).trans_eq ?_
      ring
    simpa using hnorm_tend.pow 2
  have hres_tend : Filter.Tendsto
      (fun k ↦ ‖X - M (k + 1) - E (k + 1)‖ ^ 2) Filter.atTop (nhds 0) := by
    have hnorm_tend : Filter.Tendsto
        (fun k ↦ ‖X - M (k + 1) - E (k + 1)‖) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hinv_tend.const_mul (2 * C)) (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
      refine (hres_bound k).trans_eq ?_
      ring
    simpa using hnorm_tend.pow 2
  exact ⟨hM_bdd, hE_bdd, hΛ_bdd, hM_tend, hres_tend⟩

/-- Repaired ADMM convergence guarantee: under the shrinkage residual bound
`‖D^k - M^{k+1}‖_F ≤ C / ρ^k` (`maskProj Ωᶜ X = 0`, `0 < ρ₀`, `1 < μ`, `0 ≤ C`), the ADMM
iterates `{M^k}`, `{E^k}`, and `{Λ^k}` generated by `runAdmm` are bounded and satisfy
`‖M^{k+1} - M^k‖_F ^ 2 → 0` and `‖X - M^{k+1} - E^{k+1}‖_F ^ 2 → 0` as `k → ∞`. -/
theorem proposition2_repaired_of_shrinkage_bound {m n : ℕ} (Ω : Set (Fin m × Fin n))
    {X : Matrix (Fin m) (Fin n) ℝ} (hXc : maskProj Ωᶜ X = 0)
    {ρ₀ μ C : ℝ} (hρ₀ : 0 < ρ₀) (hμ : 1 < μ) (hC : 0 ≤ C) (P : ℝ → ℝ → ℝ)
    (hshrink : ∀ k : ℕ,
      ‖(X - (runAdmm Ω X ρ₀ μ P k).E +
        (1 / (runAdmm Ω X ρ₀ μ P k).ρ) • (runAdmm Ω X ρ₀ μ P k).Λ) -
        (runAdmm Ω X ρ₀ μ P (k + 1)).M‖ ≤
      C / (runAdmm Ω X ρ₀ μ P k).ρ) :
    BddAbove (Set.range fun k ↦ ‖(runAdmm Ω X ρ₀ μ P k).M‖) ∧
    BddAbove (Set.range fun k ↦ ‖(runAdmm Ω X ρ₀ μ P k).E‖) ∧
    BddAbove (Set.range fun k ↦ ‖(runAdmm Ω X ρ₀ μ P k).Λ‖) ∧
    Filter.Tendsto
      (fun k ↦ ‖(runAdmm Ω X ρ₀ μ P (k + 1)).M - (runAdmm Ω X ρ₀ μ P k).M‖ ^ 2)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun k ↦ ‖X - (runAdmm Ω X ρ₀ μ P (k + 1)).M - (runAdmm Ω X ρ₀ μ P (k + 1)).E‖ ^ 2)
      Filter.atTop (nhds 0) :=
  proposition2_core Ω X
    (fun k ↦ (runAdmm Ω X ρ₀ μ P k).M) (fun k ↦ (runAdmm Ω X ρ₀ μ P k).E)
    (fun k ↦ (runAdmm Ω X ρ₀ μ P k).Λ) (fun k ↦ (runAdmm Ω X ρ₀ μ P k).ρ)
    hρ₀ hμ hC rfl rfl rfl rfl
    (fun k ↦ by rw [runAdmm_succ, admmStep_ρ])
    (fun k ↦ runAdmm_Λ_succ_eq Ω hXc hρ₀ hμ P k)
    (fun k ↦ by rw [runAdmm_succ, admmStep_Λ, add_sub_cancel_left])
    hshrink

/-- **Scaled-parameter GSVT shrinkage bound**: if `0 < lam`, `0 ≤ c`, and
`∀ s ≥ 0, |s - P s| ≤ c * lam`, then for every matrix `D : Matrix (Fin m) (Fin n) ℝ`,
`‖D - gsvtUpdate P D‖_F ≤ √(min m n) * c * lam`. -/
theorem frobenius_sub_gsvtUpdate_le_of_prox_bound {m n : ℕ} {lam c : ℝ}
    (hlam : 0 < lam) (hc : 0 ≤ c) {P : ℝ → ℝ} (hP : ∀ s ≥ 0, |s - P s| ≤ c * lam)
    (D : Matrix (Fin m) (Fin n) ℝ) :
    ‖D - gsvtUpdate P D‖ ≤ Real.sqrt (min m n) * c * lam := by
  let S := Matrix.canonicalThinSVD D
  have hS : S.IsOrderedThinSVD D := Matrix.isOrderedThinSVD_canonicalThinSVD D
  have hrhs : 0 ≤ Real.sqrt (min m n) * c * lam :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc) hlam.le
  refine le_of_sq_le_sq ?_ hrhs
  rw [gsvtUpdate_def, Matrix.frobenius_norm_sq_sub_spectralThreshold hS]
  have hterm : ∀ i : Fin (min m n), (S.s i - P (S.s i)) ^ 2 ≤ (c * lam) ^ 2 := fun i ↦ by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hP (S.s i) (hS.1.2.2.1 i)) 2
  have hsq : Real.sqrt (min m n) ^ 2 = ((min m n : ℕ) : ℝ) := by
    rw [Real.sq_sqrt (by positivity), ← Nat.cast_min]
  calc
    ∑ i : Fin (min m n), (S.s i - P (S.s i)) ^ 2
        ≤ ∑ _i : Fin (min m n), (c * lam) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((min m n : ℕ) : ℝ) * (c * lam) ^ 2 := by simp
    _ = (Real.sqrt (min m n) * c * lam) ^ 2 := by simp only [mul_pow, hsq]; ring

private lemma howProx_eq_of_le_scaled {σ lam x : ℝ} (hlam : 0 ≤ lam) (hx : lam ≤ x) :
    howProx σ lam x = x - x * Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2) := by
  rcases eq_or_lt_of_le (hlam.trans hx) with rfl | hxpos
  · have hlam0 : lam = 0 := le_antisymm hx hlam
    subst hlam0
    simp
  · have hexp : Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg σ)
      nlinarith
    have hnonneg : 0 ≤ x - x * Real.exp ((lam ^ 2 - x ^ 2) / σ ^ 2) := by
      nlinarith
    rw [howProx_apply, abs_of_pos hxpos, Real.sign_of_pos hxpos,
      max_eq_right hnonneg, mul_one]

private lemma abs_sub_howProx_scaled_le {lam s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s) :
    |s - howProx (Real.sqrt 2 * lam) lam s| ≤ 2 * lam := by
  let σ : ℝ := Real.sqrt 2 * lam
  have hσ_sq : σ ^ 2 = 2 * lam ^ 2 := by dsimp [σ]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rcases le_or_gt s lam with hsl | hls
  · have hzero : howProx σ lam s = 0 := by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · exact howProx_zero_right σ lam
      · have hexp : 1 ≤ Real.exp ((lam ^ 2 - s ^ 2) / σ ^ 2) := by
          rw [Real.one_le_exp_iff]
          exact div_nonneg (by nlinarith) (sq_nonneg σ)
        have hle : |s| - |s| * Real.exp ((lam ^ 2 - s ^ 2) / σ ^ 2) ≤ 0 := by
          rw [abs_of_pos hs_pos]
          nlinarith
        rw [howProx_apply, max_eq_left hle, zero_mul]
    rw [hzero, sub_zero, abs_of_nonneg hs]
    linarith
  · have hprox : howProx σ lam s = s - s * Real.exp ((lam ^ 2 - s ^ 2) / σ ^ 2) :=
      howProx_eq_of_le_scaled hlam.le hls.le
    rw [hprox, sub_sub_cancel, abs_of_nonneg (mul_nonneg hs (Real.exp_pos _).le), hσ_sq]
    let t : ℝ := s / lam
    have hexp_t : t * Real.exp (-(t ^ 2 / 2)) ≤ 1 := by
      have ht_le : t ≤ Real.exp (t ^ 2 / 2) :=
        (by nlinarith [sq_nonneg (t - 1)] : t ≤ 1 + t ^ 2 / 2).trans
          (by simpa [add_comm] using Real.add_one_le_exp (t ^ 2 / 2))
      calc
        t * Real.exp (-(t ^ 2 / 2))
            ≤ Real.exp (t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      rw [show (1 / 2 : ℝ) = -(-1 / 2 : ℝ) by norm_num, Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by simpa using h1)
    have hsplit :
        s * Real.exp ((lam ^ 2 - s ^ 2) / (2 * lam ^ 2)) =
          lam * Real.exp (1 / 2 : ℝ) * (t * Real.exp (-(t ^ 2 / 2))) := by
      have harg : (lam ^ 2 - s ^ 2) / (2 * lam ^ 2) = (1 / 2 : ℝ) + -(t ^ 2 / 2) := by
        dsimp [t]
        field_simp [hlam.ne']
        ring
      rw [harg, Real.exp_add]
      dsimp [t]
      field_simp [hlam.ne']
    rw [hsplit]
    calc
      lam * Real.exp (1 / 2 : ℝ) * (t * Real.exp (-(t ^ 2 / 2)))
          ≤ lam * Real.exp (1 / 2 : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hexp_t (mul_nonneg hlam.le (Real.exp_pos _).le)
      _ ≤ lam * 2 * 1 := by gcongr
      _ = 2 * lam := by ring

private lemma abs_sub_howProx_mul_le {α lam s : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hs : 0 ≤ s) :
    |s - howProx (α * lam) lam s| ≤ max 1 (α * Real.exp (1 / α ^ 2)) * lam := by
  let σ : ℝ := α * lam
  have hσ_pos : 0 < σ := mul_pos hα hlam
  rcases le_or_gt s lam with hsl | hls
  · have hzero : howProx σ lam s = 0 := by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · exact howProx_zero_right σ lam
      · have hexp : 1 ≤ Real.exp ((lam ^ 2 - s ^ 2) / σ ^ 2) :=
          Real.one_le_exp_iff.mpr (div_nonneg (by nlinarith) (sq_nonneg σ))
        have hle : |s| - |s| * Real.exp ((lam ^ 2 - s ^ 2) / σ ^ 2) ≤ 0 := by
          rw [abs_of_pos hs_pos]
          nlinarith
        rw [howProx_apply, max_eq_left hle, zero_mul]
    rw [hzero, sub_zero, abs_of_nonneg hs]
    exact hsl.trans ((by ring : lam = 1 * lam).trans_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlam.le))
  · have hprox : howProx σ lam s = s - s * Real.exp ((lam ^ 2 - s ^ 2) / σ ^ 2) :=
      howProx_eq_of_le_scaled hlam.le hls.le
    rw [hprox, sub_sub_cancel, abs_of_nonneg (mul_nonneg hs (Real.exp_pos _).le)]
    let u : ℝ := s / σ
    have hu_nonneg : 0 ≤ u := div_nonneg hs hσ_pos.le
    have hu_exp : u * Real.exp (-u ^ 2) ≤ 1 := by
      have hu_le : u ≤ Real.exp (u ^ 2) :=
        (by nlinarith [sq_nonneg (u - 1), sq_nonneg u] : u ≤ 1 + u ^ 2).trans
          (by simpa [add_comm] using Real.add_one_le_exp (u ^ 2))
      calc
        u * Real.exp (-u ^ 2)
            ≤ Real.exp (u ^ 2) * Real.exp (-u ^ 2) :=
              mul_le_mul_of_nonneg_right hu_le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsplit :
        s * Real.exp ((lam ^ 2 - s ^ 2) / σ ^ 2) =
          (α * Real.exp (1 / α ^ 2) * lam) * (u * Real.exp (-u ^ 2)) := by
      have harg : (lam ^ 2 - s ^ 2) / σ ^ 2 = 1 / α ^ 2 + -u ^ 2 := by
        dsimp [u, σ]
        field_simp [hα.ne', hlam.ne']
        ring
      rw [harg, Real.exp_add]
      dsimp [u, σ]
      field_simp [hα.ne', hlam.ne']
    rw [hsplit]
    calc
      (α * Real.exp (1 / α ^ 2) * lam) * (u * Real.exp (-u ^ 2))
          ≤ (α * Real.exp (1 / α ^ 2) * lam) * 1 :=
            mul_le_mul_of_nonneg_left hu_exp (by positivity)
      _ = (α * Real.exp (1 / α ^ 2)) * lam := mul_one _
      _ ≤ max 1 (α * Real.exp (1 / α ^ 2)) * lam :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hlam.le

private lemma abs_sub_hocProx_mul_le {β lam s : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hs : 0 ≤ s) :
    |s - hocProx (β * lam) lam s| ≤ (1 + β ^ 2) * lam := by
  let γ : ℝ := β * lam
  have h1β : 1 ≤ 1 + β ^ 2 := by nlinarith [sq_nonneg β]
  rcases le_or_gt s lam with hsl | hls
  · have hzero : hocProx γ lam s = 0 := by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rw [hocProx_apply, Real.sign_zero, mul_zero]
      · have hle : |s| - (γ ^ 2 + lam ^ 2) * |s| / (γ ^ 2 + s ^ 2) ≤ 0 := by
          rw [abs_of_pos hs_pos, sub_nonpos, le_div_iff₀ (by positivity)]
          nlinarith [pow_le_pow_left₀ hs hsl 2]
        rw [hocProx_apply, max_eq_left hle, zero_mul]
    rw [hzero, sub_zero, abs_of_nonneg hs]
    nlinarith
  · have hs_pos : 0 < s := hlam.trans hls
    have hnonneg : 0 ≤ s - (γ ^ 2 + lam ^ 2) * s / (γ ^ 2 + s ^ 2) := by
      rw [sub_nonneg, div_le_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ hlam.le hls.le 2]
    have hprox : hocProx γ lam s = s - (γ ^ 2 + lam ^ 2) * s / (γ ^ 2 + s ^ 2) := by
      rw [hocProx_apply, abs_of_pos hs_pos, Real.sign_of_pos hs_pos, max_eq_right hnonneg, mul_one]
    have hfrac_nonneg : 0 ≤ (γ ^ 2 + lam ^ 2) * s / (γ ^ 2 + s ^ 2) := by positivity
    rw [hprox, sub_sub_cancel, abs_of_nonneg hfrac_nonneg, div_le_iff₀ (by positivity)]
    have hnum : (γ ^ 2 + lam ^ 2) * s = (1 + β ^ 2) * (lam ^ 2 * s) := by dsimp [γ]; ring
    have hls_mul : lam ^ 2 * s ≤ lam * (γ ^ 2 + s ^ 2) := by
      have h1 : lam * s ≤ s ^ 2 := by nlinarith
      nlinarith [sq_nonneg γ]
    rw [hnum, mul_assoc]
    exact mul_le_mul_of_nonneg_left hls_mul (by positivity)

private lemma abs_sub_hogProx_mul_le {κ lam s : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (hs : 0 ≤ s) :
    |s - hogProx (κ * lam) lam s| ≤ (1 + 4 * κ ^ 2) ^ 2 * lam := by
  let τ : ℝ := κ * lam
  have h1κ : 1 ≤ (1 + 4 * κ ^ 2) ^ 2 := by nlinarith [sq_nonneg κ, sq_nonneg (4 * κ ^ 2)]
  rcases le_or_gt s lam with hsl | hls
  · have hzero : hogProx τ lam s = 0 := by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · rw [hogProx_apply, Real.sign_zero, mul_zero]
      · have hle : |s| - (lam ^ 2 + 4 * τ ^ 2) ^ 2 * |s| / (s ^ 2 + 4 * τ ^ 2) ^ 2 ≤ 0 := by
          rw [abs_of_pos hs_pos, sub_nonpos, le_div_iff₀ (by positivity), mul_comm s _]
          have hs2 : s ^ 2 + 4 * τ ^ 2 ≤ lam ^ 2 + 4 * τ ^ 2 :=
            by linarith [pow_le_pow_left₀ hs hsl 2]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs2 2) hs_pos.le
        rw [hogProx_apply, max_eq_left hle, zero_mul]
    rw [hzero, sub_zero, abs_of_nonneg hs]
    nlinarith
  · have hs_pos : 0 < s := hlam.trans hls
    have hnonneg : 0 ≤ s - (lam ^ 2 + 4 * τ ^ 2) ^ 2 * s / (s ^ 2 + 4 * τ ^ 2) ^ 2 := by
      rw [sub_nonneg, div_le_iff₀ (by positivity), mul_comm s _]
      have hs2 : lam ^ 2 + 4 * τ ^ 2 ≤ s ^ 2 + 4 * τ ^ 2 :=
        by linarith [pow_le_pow_left₀ hlam.le hls.le 2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs2 2) hs_pos.le
    have hprox : hogProx τ lam s =
        s - (lam ^ 2 + 4 * τ ^ 2) ^ 2 * s / (s ^ 2 + 4 * τ ^ 2) ^ 2 := by
      rw [hogProx_apply, abs_of_pos hs_pos, Real.sign_of_pos hs_pos, max_eq_right hnonneg, mul_one]
    have hfrac_nonneg : 0 ≤ (lam ^ 2 + 4 * τ ^ 2) ^ 2 * s / (s ^ 2 + 4 * τ ^ 2) ^ 2 := by
      positivity
    rw [hprox, sub_sub_cancel, abs_of_nonneg hfrac_nonneg, div_le_iff₀ (by positivity)]
    have hnum : (lam ^ 2 + 4 * τ ^ 2) ^ 2 * s = (1 + 4 * κ ^ 2) ^ 2 * (lam ^ 4 * s) := by
      dsimp [τ]
      ring
    have hls3 : lam ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hlam.le hls.le 3
    have hs4 : lam ^ 3 * s ≤ (s ^ 2 + 4 * τ ^ 2) ^ 2 := by
      have h1 : lam ^ 3 * s ≤ s ^ 4 :=
        (mul_le_mul_of_nonneg_right hls3 hs_pos.le).trans_eq (by ring)
      have h2 : s ^ 4 ≤ (s ^ 2 + 4 * τ ^ 2) ^ 2 :=
        (by ring : s ^ 4 = (s ^ 2) ^ 2).trans_le
          (pow_le_pow_left₀ (sq_nonneg s) (le_add_of_nonneg_right (by positivity)) 2)
      exact h1.trans h2
    have hlam4 : lam ^ 4 * s ≤ lam * (s ^ 2 + 4 * τ ^ 2) ^ 2 :=
      (by ring : lam ^ 4 * s = lam * (lam ^ 3 * s)).trans_le
        (mul_le_mul_of_nonneg_left hs4 hlam.le)
    rw [hnum, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlam4 (by positivity)

private lemma proposition2_converges_of_prox_bound {m n : ℕ} (Ω : Set (Fin m × Fin n))
    {X : Matrix (Fin m) (Fin n) ℝ} (hXc : maskProj Ωᶜ X = 0)
    {ρ₀ μ c : ℝ} (hρ₀ : 0 < ρ₀) (hμ : 1 < μ) (hc : 0 ≤ c) (P : ℝ → ℝ → ℝ)
    (hP : ∀ {lam s : ℝ}, 0 < lam → 0 ≤ s → |s - P lam s| ≤ c * lam) :
    let seq := runAdmm Ω X ρ₀ μ P
    BddAbove (Set.range fun k ↦ ‖(seq k).M‖) ∧
    BddAbove (Set.range fun k ↦ ‖(seq k).E‖) ∧
    BddAbove (Set.range fun k ↦ ‖(seq k).Λ‖) ∧
    Filter.Tendsto (fun k ↦ ‖(seq (k + 1)).M - (seq k).M‖ ^ 2) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun k ↦ ‖X - (seq (k + 1)).M - (seq (k + 1)).E‖ ^ 2) Filter.atTop (nhds 0) := by
  intro seq
  refine proposition2_repaired_of_shrinkage_bound Ω hXc hρ₀ hμ
    (C := Real.sqrt (min m n) * c) (by positivity) P fun k ↦ ?_
  have hρ_pos : 0 < (runAdmm Ω X ρ₀ μ P k).ρ := by
    rw [runAdmm_ρ]
    exact mul_pos hρ₀ (pow_pos (by linarith) k)
  have hlam_pos : 0 < 1 / (runAdmm Ω X ρ₀ μ P k).ρ := one_div_pos.mpr hρ_pos
  rw [runAdmm_succ, admmStep_M]
  exact (frobenius_sub_gsvtUpdate_le_of_prox_bound hlam_pos hc
    (fun s hs ↦ hP hlam_pos hs) _).trans_eq (mul_one_div _ _)

/-- **Repaired Proposition 2 for `MC-HOW`**: for any incomplete matrix `X` (`maskProj Ωᶜ X = 0`),
penalty parameters `0 < ρ₀` and `1 < μ`, and proportional shape scale `0 < α`
(`σ_k = α / ρ^k`, e.g. `α ≤ √2`), the `MC-HOW` iterate sequence
`mcHowRun Ω X ρ₀ μ (fun lam ↦ α * lam)` has bounded `{M^k}`, `{E^k}`, and `{Λ^k}` and satisfies
`‖M^{k+1} - M^k‖_F ^ 2 → 0` and `‖X - M^{k+1} - E^{k+1}‖_F ^ 2 → 0`. -/
theorem proposition2_mcHow_converges {m n : ℕ} (Ω : Set (Fin m × Fin n))
    {X : Matrix (Fin m) (Fin n) ℝ} (hXc : maskProj Ωᶜ X = 0)
    {ρ₀ μ α : ℝ} (hρ₀ : 0 < ρ₀) (hμ : 1 < μ) (hα : 0 < α) :
    let howSeq := mcHowRun Ω X ρ₀ μ (fun lam ↦ α * lam)
    BddAbove (Set.range fun k ↦ ‖(howSeq k).M‖) ∧ BddAbove (Set.range fun k ↦ ‖(howSeq k).E‖) ∧
      BddAbove (Set.range fun k ↦ ‖(howSeq k).Λ‖) ∧
      Filter.Tendsto (fun k ↦ ‖(howSeq (k + 1)).M - (howSeq k).M‖ ^ 2) Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun k ↦ ‖X - (howSeq (k + 1)).M - (howSeq (k + 1)).E‖ ^ 2) Filter.atTop (nhds 0) :=
  proposition2_converges_of_prox_bound Ω hXc hρ₀ hμ (zero_le_one.trans (le_max_left _ _))
    (fun lam ↦ howProx (α * lam) lam) fun hlam hs ↦ abs_sub_howProx_mul_le hα hlam hs

/-- **Repaired Proposition 2 for `MC-HOC`**: for any incomplete matrix `X` (`maskProj Ωᶜ X = 0`),
penalty parameters `0 < ρ₀` and `1 < μ`, and proportional shape scale `0 < β`
(`γ_k = β / ρ^k`, e.g. `β ≤ 1`), the `MC-HOC` iterate sequence
`mcHocRun Ω X ρ₀ μ (fun lam ↦ β * lam)` has bounded `{M^k}`, `{E^k}`, and `{Λ^k}` and satisfies
`‖M^{k+1} - M^k‖_F ^ 2 → 0` and `‖X - M^{k+1} - E^{k+1}‖_F ^ 2 → 0`. -/
theorem proposition2_mcHoc_converges {m n : ℕ} (Ω : Set (Fin m × Fin n))
    {X : Matrix (Fin m) (Fin n) ℝ} (hXc : maskProj Ωᶜ X = 0)
    {ρ₀ μ β : ℝ} (hρ₀ : 0 < ρ₀) (hμ : 1 < μ) (hβ : 0 < β) :
    let hocSeq := mcHocRun Ω X ρ₀ μ (fun lam ↦ β * lam)
    BddAbove (Set.range fun k ↦ ‖(hocSeq k).M‖) ∧ BddAbove (Set.range fun k ↦ ‖(hocSeq k).E‖) ∧
      BddAbove (Set.range fun k ↦ ‖(hocSeq k).Λ‖) ∧
      Filter.Tendsto (fun k ↦ ‖(hocSeq (k + 1)).M - (hocSeq k).M‖ ^ 2) Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun k ↦ ‖X - (hocSeq (k + 1)).M - (hocSeq (k + 1)).E‖ ^ 2) Filter.atTop (nhds 0) :=
  proposition2_converges_of_prox_bound Ω hXc hρ₀ hμ (by positivity)
    (fun lam ↦ hocProx (β * lam) lam) fun hlam hs ↦ abs_sub_hocProx_mul_le hβ hlam hs

/-- **Repaired Proposition 2 for `MC-HOG`**: for any incomplete matrix `X` (`maskProj Ωᶜ X = 0`),
penalty parameters `0 < ρ₀` and `1 < μ`, and proportional shape scale `0 < κ`
(`τ_k = κ / ρ^k`, e.g. `κ ≤ √3 / 2`), the `MC-HOG` iterate sequence
`mcHogRun Ω X ρ₀ μ (fun lam ↦ κ * lam)` has bounded `{M^k}`, `{E^k}`, and `{Λ^k}` and satisfies
`‖M^{k+1} - M^k‖_F ^ 2 → 0` and `‖X - M^{k+1} - E^{k+1}‖_F ^ 2 → 0`. -/
theorem proposition2_mcHog_converges {m n : ℕ} (Ω : Set (Fin m × Fin n))
    {X : Matrix (Fin m) (Fin n) ℝ} (hXc : maskProj Ωᶜ X = 0)
    {ρ₀ μ κ : ℝ} (hρ₀ : 0 < ρ₀) (hμ : 1 < μ) (hκ : 0 < κ) :
    let hogSeq := mcHogRun Ω X ρ₀ μ (fun lam ↦ κ * lam)
    BddAbove (Set.range fun k ↦ ‖(hogSeq k).M‖) ∧ BddAbove (Set.range fun k ↦ ‖(hogSeq k).E‖) ∧
      BddAbove (Set.range fun k ↦ ‖(hogSeq k).Λ‖) ∧
      Filter.Tendsto (fun k ↦ ‖(hogSeq (k + 1)).M - (hogSeq k).M‖ ^ 2) Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun k ↦ ‖X - (hogSeq (k + 1)).M - (hogSeq (k + 1)).E‖ ^ 2) Filter.atTop (nhds 0) :=
  proposition2_converges_of_prox_bound Ω hXc hρ₀ hμ (by positivity)
    (fun lam ↦ hogProx (κ * lam) lam) fun hlam hs ↦ abs_sub_hogProx_mul_le hκ hlam hs

/-- **Concrete intended-domain `3 × 2` rank-1 witness**: for the rank-1 incomplete matrix
`X_ex = !![1, 2; 2, 4; 0, 0]` with unobserved row 2 (`Ω_ex = {p | p.1 ≠ 2}`) and scaled HOW
proximity operator `P_ex lam = howProx (√2 * lam) lam`, `X_ex` vanishes on `Ω_exᶜ`, has
exact rank `1`, and satisfies all five boundedness and convergence guarantees of
`proposition2_repaired_of_shrinkage_bound`. -/
theorem admm_rank_one_witness_fin_three_two :
    let X_ex : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 4], ![0, 0]]
    let Ω_ex : Set (Fin 3 × Fin 2) := {p | p.1 ≠ 2}
    let P_ex : ℝ → ℝ → ℝ := fun lam ↦ howProx (Real.sqrt 2 * lam) lam
    ((2 : Fin 3), (0 : Fin 2)) ∈ Ω_exᶜ ∧
    ((2 : Fin 3), (1 : Fin 2)) ∈ Ω_exᶜ ∧
    maskProj Ω_exᶜ X_ex = 0 ∧
    X_ex.rank = 1 ∧
    BddAbove (Set.range fun k ↦ ‖(runAdmm Ω_ex X_ex 1 (21 / 20) P_ex k).M‖) ∧
    BddAbove (Set.range fun k ↦ ‖(runAdmm Ω_ex X_ex 1 (21 / 20) P_ex k).E‖) ∧
    BddAbove (Set.range fun k ↦ ‖(runAdmm Ω_ex X_ex 1 (21 / 20) P_ex k).Λ‖) ∧
    Filter.Tendsto
      (fun k ↦ ‖(runAdmm Ω_ex X_ex 1 (21 / 20) P_ex (k + 1)).M -
        (runAdmm Ω_ex X_ex 1 (21 / 20) P_ex k).M‖ ^ 2)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun k ↦ ‖X_ex - (runAdmm Ω_ex X_ex 1 (21 / 20) P_ex (k + 1)).M -
        (runAdmm Ω_ex X_ex 1 (21 / 20) P_ex (k + 1)).E‖ ^ 2)
      Filter.atTop (nhds 0) := by
  intro X_ex Ω_ex P_ex
  have hmiss0 : ((2 : Fin 3), (0 : Fin 2)) ∈ Ω_exᶜ := by simp [Ω_ex]
  have hmiss1 : ((2 : Fin 3), (1 : Fin 2)) ∈ Ω_exᶜ := by simp [Ω_ex]
  have hXc : maskProj Ω_exᶜ X_ex = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ω_ex, X_ex]
  have hrank : X_ex.rank = 1 := by
    have hmul : X_ex = Matrix.of ![![(1 : ℝ)], ![2], ![0]] * Matrix.of ![![(1 : ℝ), 2]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [X_ex, Matrix.mul_apply]
      norm_num
    have hle : X_ex.rank ≤ 1 := by
      rw [hmul]
      exact (Matrix.rank_mul_le_left _ _).trans
        (by simpa only [Fintype.card_fin] using
          Matrix.rank_le_card_width (Matrix.of ![![(1 : ℝ)], ![2], ![0]]))
    have hne : X_ex.rank ≠ 0 := by
      intro h0
      have hfin : Module.finrank ℝ (LinearMap.range X_ex.toEuclideanLin) = 0 := by
        rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, h0]
      have hX0 : X_ex = 0 :=
        (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 3) (n := Fin 2)).map_eq_zero_iff.mp
          (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hfin))
      have h00 := congrFun (congrFun hX0 0) 0
      norm_num [X_ex] at h00
    omega
  have hshrink : ∀ k : ℕ,
      ‖(X_ex - (runAdmm Ω_ex X_ex 1 (21 / 20) P_ex k).E +
        (1 / (runAdmm Ω_ex X_ex 1 (21 / 20) P_ex k).ρ) •
          (runAdmm Ω_ex X_ex 1 (21 / 20) P_ex k).Λ) -
        (runAdmm Ω_ex X_ex 1 (21 / 20) P_ex (k + 1)).M‖ ≤
      (Real.sqrt 2 * 2) / (runAdmm Ω_ex X_ex 1 (21 / 20) P_ex k).ρ := by
    intro k
    have hρ_pos : 0 < (runAdmm Ω_ex X_ex 1 (21 / 20) P_ex k).ρ := by
      rw [runAdmm_ρ]
      positivity
    have hlam_pos : 0 < 1 / (runAdmm Ω_ex X_ex 1 (21 / 20) P_ex k).ρ := one_div_pos.mpr hρ_pos
    rw [runAdmm_succ, admmStep_M]
    have hbound := frobenius_sub_gsvtUpdate_le_of_prox_bound hlam_pos (by norm_num : (0 : ℝ) ≤ 2)
      (fun s hs ↦ abs_sub_howProx_scaled_le hlam_pos hs)
      (X_ex - (runAdmm Ω_ex X_ex 1 (21 / 20) P_ex k).E +
        (1 / (runAdmm Ω_ex X_ex 1 (21 / 20) P_ex k).ρ) •
          (runAdmm Ω_ex X_ex 1 (21 / 20) P_ex k).Λ)
    have hmin : min ((3 : ℕ) : ℝ) ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hmin] at hbound
    exact hbound.trans_eq (mul_one_div (Real.sqrt 2 * 2) _)
  obtain ⟨hM, hE, hΛ, hMt, hrest⟩ := proposition2_repaired_of_shrinkage_bound
    Ω_ex hXc (by norm_num) (by norm_num) (by positivity) P_ex hshrink
  exact ⟨hmiss0, hmiss1, hXc, hrank, hM, hE, hΛ, hMt, hrest⟩

/-! ### Recovery Performance Metric (`RMSE`) -/

/-- Root mean square error `RMSE(X, M) = ‖X - M‖_F / √(m * n)` of a matrix reconstruction. -/
noncomputable def rmse {m n : ℕ} (X M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖X - M‖ / Real.sqrt (m * n)

/-- Definitional expansion of `rmse`. -/
theorem rmse_def {m n : ℕ} (X M : Matrix (Fin m) (Fin n) ℝ) :
    rmse X M = ‖X - M‖ / Real.sqrt (m * n) :=
  rfl

@[simp, grind =]
theorem rmse_apply {m n : ℕ} (X M : Matrix (Fin m) (Fin n) ℝ) :
    rmse X M = ‖X - M‖ / Real.sqrt (m * n) :=
  rfl

/-- Nonnegativity of `rmse`. -/
theorem rmse_nonneg {m n : ℕ} (X M : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ rmse X M := by
  rw [rmse_apply]
  exact div_nonneg (norm_nonneg (X - M)) (Real.sqrt_nonneg _)

/-- Vanishing characterization `rmse X M = 0 ↔ X = M`. -/
theorem rmse_eq_zero_iff {m n : ℕ} (X M : Matrix (Fin m) (Fin n) ℝ) :
    rmse X M = 0 ↔ X = M := by
  rw [rmse_apply, div_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  refine ⟨fun h ↦ h.elim id fun hsqrt ↦ ?_, fun h ↦ Or.inl h⟩
  have hprod : (m : ℝ) * (n : ℝ) ≤ 0 := (Real.sqrt_eq_zero'.mp hsqrt)
  have hmn : m = 0 ∨ n = 0 := by
    by_contra hnot
    push Not at hnot
    have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnot.1)
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnot.2)
    linarith [mul_pos hm hn]
  ext i j
  rcases hmn with rfl | rfl
  · exact Fin.elim0 i
  · exact Fin.elim0 j

/-- Equivalence identifying the matrix recovery metric `rmse X M` with the finite-sample
root-mean-square error over all matrix entries `Finset.univ : Finset (Fin m × Fin n)`. -/
theorem rmse_eq_sampleRMSE {m n : ℕ} (X M : Matrix (Fin m) (Fin n) ℝ) :
    rmse X M =
      Real.sqrt
        ((∑ p : Fin m × Fin n, (X p.1 p.2 - M p.1 p.2) ^ 2) /
          ((Finset.univ : Finset (Fin m × Fin n)).card : ℝ)) := by
  rw [rmse_apply, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
    Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  congr 1
  have hsq : ‖X - M‖ ^ 2 = ∑ p : Fin m × Fin n, (X p.1 p.2 - M p.1 p.2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sub_apply, sq]
  rw [← Real.sqrt_sq (norm_nonneg (X - M)), hsq]

end Papers.arxiv_2310_04954
