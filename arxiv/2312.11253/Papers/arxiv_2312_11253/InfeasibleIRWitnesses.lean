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

public import Papers.arxiv_2312_11253.InfeasibleIRComplexity

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning

/-!
# Active Trajectory Witnesses for Infeasible Iterative Refinement

Exhibits concrete multi-step `Fin 2` active trajectories satisfying both synchronous repaired
(`IsRepairedIrInRun`, `IsRepairedIrIiRun`) and 1-step lagged (`IsLaggedIrInRun`, `IsLaggedIrIiRun`)
infeasible iterative refinement trajectories converging in two iterations, supplementing
Appendix A of Mohammadisiahroudi, Augustino, Sampourmahani, and Terlaky
(`arXiv:2312.11253`), *Quantum Computing Inspired Iterative Refinement for Semidefinite
Optimization*.

## Main declarations

- `exists_active_repaired_ir_runs_fin_two`: simultaneous `Fin 2` non-vacuity and convergence witness
  for `IsRepairedIrInRun`, `IsRepairedIrIiRun`, `IsLaggedIrInRun`, and `IsLaggedIrIiRun`.

## Source correspondence

`sn-article.tex`, Appendix A:
- `\label{alg:IR-IN}` (lines 1304–1324), `\label{alg:IR-II}` (lines 1394–1414), and
  `\label{theo: convergence of iterative refinement}` (lines 1417–1432): concrete joint
  satisfiability and termination witness `exists_active_repaired_ir_runs_fin_two`.

## Formalization Notes

None (see `InfeasibleIRComplexity.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix

/-- Concrete non-vacuity witness on `Fin 2` exhibiting an active multi-step trajectory satisfying
`IsRepairedIrInRun`, `IsRepairedIrIiRun`, `IsLaggedIrInRun`, and `IsLaggedIrIiRun` simultaneously
for `ε = 1 / 2`, `εTilde = 1 / 8`, `ρ = 2` (with exact convergence at step `k = 2`). -/
theorem exists_active_repaired_ir_runs_fin_two :
    ∃ (A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 1 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ)
      (X S : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ℕ → Fin 1 → ℝ) (η : ℕ → ℝ),
      IsRepairedIrInRun A b C (1 / 2) (1 / 8) 2 X S y η ∧
      IsRepairedIrIiRun A b C (1 / 2) (1 / 8) 2 X S y η ∧
      IsLaggedIrInRun A b C (1 / 2) (1 / 8) 2 X S y η ∧
      IsLaggedIrIiRun A b C (1 / 2) (1 / 8) 2 X S y η ∧
      η 0 = 1 ∧ η 1 = 2 ∧ η 2 = 4 ∧
      (∀ hX₀ : (X 0).IsSymm, ∀ hS₀ : (S 0).IsSymm,
        infeasibleNonInteriorResidual A b (X 0) (S 0) hX₀ hS₀ = 1 / 2) ∧
      infeasibleInteriorResidual A b C (X 0) (y 0) (S 0) = 1 / 2 ∧
      IsSdpInfeasibleNonInteriorPrecise A b C (1 / 8) (X 2) (y 2) (S 2) ∧
      IsSdpInfeasibleInteriorPrecise A b C (1 / 8) (X 2) (y 2) (S 2) := by
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let b : Fin 1 → ℝ := fun _ ↦ 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X : ℕ → Matrix (Fin 2) (Fin 2) ℝ
    | 0 => (1 / 4 : ℝ) • 1
    | 1 => (3 / 8 : ℝ) • 1
    | _ => (1 / 2 : ℝ) • 1
  let y : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
  let S : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  let η : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k
  have htr_one : ((1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = 2 := by simp [Matrix.trace]
  have hSeq : ∀ k : ℕ, S k = sdoDualSlack A C (y k) := fun k ↦ by
    ext j l; fin_cases j <;> fin_cases l <;> simp [S, C, y, A, sdoDualSlack_apply]
  have hC_res : ∀ k : ℕ, infeasibleDualResidual A C (y k) (S k) = 0 := fun k ↦ by
    rw [infeasibleDualResidual_eq_zero_iff]; exact hSeq k
  have hb0 : sdpPrimalResidual A b (X 0) 0 = 1 / 2 := by
    simp [sdpPrimalResidual_apply, b, A, X, htr_one]; norm_num
  have hb1 : sdpPrimalResidual A b (X 1) 0 = 1 / 4 := by
    simp [sdpPrimalResidual_apply, b, A, X, htr_one]; norm_num
  have hb2 : ∀ k ≥ 2, sdpPrimalResidual A b (X k) 0 = 0 := fun k hk ↦ by
    rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
    simp [sdpPrimalResidual_apply, b, A, X, htr_one]
  have hX_symm : ∀ k : ℕ, (X k).IsSymm := fun k ↦ by
    rcases k with _ | _ | k <;> exact isSymm_one.smul _
  have hX_psd : ∀ k : ℕ, (X k).PosSemidef := fun k ↦ by
    rcases k with _ | _ | k <;> exact (PosDef.one.smul (by positivity)).posSemidef
  have hS_psd : ∀ k : ℕ, (S k).PosSemidef := fun _ ↦ PosSemidef.zero
  have hr_in_0 : ∀ hX₀ : (X 0).IsSymm, ∀ hS₀ : (S 0).IsSymm,
      infeasibleNonInteriorResidual A b (X 0) (S 0) hX₀ hS₀ = 1 / 2 := fun hX₀ hS₀ ↦ by
    have h1 : sdpPrimalResidualSup A b (X 0) = 1 / 2 := by
      refine le_antisymm ((sdpPrimalResidualSup_le_iff (by norm_num)).mpr fun i ↦ ?_) ?_
      · fin_cases i; change |sdpPrimalResidual A b (X 0) 0| ≤ 1 / 2; rw [hb0]; norm_num
      · exact (le_of_eq (by rw [hb0]; norm_num)).trans (abs_sdpPrimalResidual_le_sup A b (X 0) 0)
    have h2 : 0 ≤ hX₀.minEigenvalue := by simpa using (hX_psd 0).minEigenvalue_nonneg
    have h3 : 0 ≤ hS₀.minEigenvalue := by simpa using (hS_psd 0).minEigenvalue_nonneg
    rw [infeasibleNonInteriorResidual_def, h1]
    simp only [S, Matrix.mul_zero, Matrix.trace_zero]
    have hm1 : max (-hX₀.minEigenvalue) 0 = 0 := max_eq_right (by linarith)
    have hm2 : max (-hS₀.minEigenvalue) 0 = 0 := max_eq_right (by linarith)
    rw [hm1, hm2, max_self, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2),
      max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hr_in_1 : ∀ hX₁ : (X 1).IsSymm, ∀ hS₁ : (S 1).IsSymm,
      infeasibleNonInteriorResidual A b (X 1) (S 1) hX₁ hS₁ = 1 / 4 :=
    fun hX₁ hS₁ ↦ by
      have h1 : sdpPrimalResidualSup A b (X 1) = 1 / 4 := by
        refine le_antisymm ((sdpPrimalResidualSup_le_iff (by norm_num)).mpr fun i ↦ ?_) ?_
        · fin_cases i; change |sdpPrimalResidual A b (X 1) 0| ≤ 1 / 4; rw [hb1]; norm_num
        · exact (le_of_eq (by rw [hb1]; norm_num)).trans (abs_sdpPrimalResidual_le_sup A b (X 1) 0)
      have h2 : 0 ≤ hX₁.minEigenvalue := by simpa using (hX_psd 1).minEigenvalue_nonneg
      have h3 : 0 ≤ hS₁.minEigenvalue := by simpa using (hS_psd 1).minEigenvalue_nonneg
      rw [infeasibleNonInteriorResidual_def, h1]
      simp only [S, Matrix.mul_zero, Matrix.trace_zero]
      have hm1 : max (-hX₁.minEigenvalue) 0 = 0 := max_eq_right (by linarith)
      have hm2 : max (-hS₁.minEigenvalue) 0 = 0 := max_eq_right (by linarith)
      rw [hm1, hm2, max_self, max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4),
        max_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hr_in_ge2 : ∀ k ≥ 2, ∀ hXk : (X k).IsSymm, ∀ hSk : (S k).IsSymm,
      infeasibleNonInteriorResidual A b (X k) (S k) hXk hSk = 0 :=
    fun k hk hXk hSk ↦ by
      have h1 : sdpPrimalResidualSup A b (X k) = 0 := by
        refine le_antisymm ((sdpPrimalResidualSup_le_iff le_rfl).mpr fun i ↦ ?_)
          (sdpPrimalResidualSup_nonneg A b (X k))
        fin_cases i
        change |sdpPrimalResidual A b (X k) 0| ≤ 0
        rw [hb2 k hk]
        norm_num
      have h2 : 0 ≤ hXk.minEigenvalue := by simpa using (hX_psd k).minEigenvalue_nonneg
      have h3 : 0 ≤ hSk.minEigenvalue := by simpa using (hS_psd k).minEigenvalue_nonneg
      rw [infeasibleNonInteriorResidual_def, h1]
      simp only [S, Matrix.mul_zero, Matrix.trace_zero]
      have hm1 : max (-hXk.minEigenvalue) 0 = 0 := max_eq_right (by linarith)
      have hm2 : max (-hSk.minEigenvalue) 0 = 0 := max_eq_right (by linarith)
      rw [hm1, hm2, max_self, max_self]
  have hr_ii_0 : infeasibleInteriorResidual A b C (X 0) (y 0) (S 0) = 1 / 2 := by
    have h1 : sdpPrimalResidualSup A b (X 0) = 1 / 2 := by
      refine le_antisymm ((sdpPrimalResidualSup_le_iff (by norm_num)).mpr fun i ↦ ?_) ?_
      · fin_cases i; change |sdpPrimalResidual A b (X 0) 0| ≤ 1 / 2; rw [hb0]; norm_num
      · exact (le_of_eq (by rw [hb0]; norm_num)).trans (abs_sdpPrimalResidual_le_sup A b (X 0) 0)
    rw [infeasibleInteriorResidual_def, h1, hC_res 0, matrixFrobNorm_zero]
    simp [S]
  have hr_ii_1 : infeasibleInteriorResidual A b C (X 1) (y 1) (S 1) = 1 / 4 := by
    have h1 : sdpPrimalResidualSup A b (X 1) = 1 / 4 := by
      refine le_antisymm ((sdpPrimalResidualSup_le_iff (by norm_num)).mpr fun i ↦ ?_) ?_
      · fin_cases i; change |sdpPrimalResidual A b (X 1) 0| ≤ 1 / 4; rw [hb1]; norm_num
      · exact (le_of_eq (by rw [hb1]; norm_num)).trans (abs_sdpPrimalResidual_le_sup A b (X 1) 0)
    rw [infeasibleInteriorResidual_def, h1, hC_res 1, matrixFrobNorm_zero]
    simp [S]
  have hr_ii_ge2 : ∀ k ≥ 2, infeasibleInteriorResidual A b C (X k) (y k) (S k) = 0 :=
    fun k hk ↦ by
      have h1 : sdpPrimalResidualSup A b (X k) = 0 := by
        refine le_antisymm ((sdpPrimalResidualSup_le_iff le_rfl).mpr fun i ↦ ?_)
          (sdpPrimalResidualSup_nonneg A b (X k))
        fin_cases i
        change |sdpPrimalResidual A b (X k) 0| ≤ 0
        rw [hb2 k hk]
        norm_num
      rw [infeasibleInteriorResidual_def, h1, hC_res k, matrixFrobNorm_zero]
      simp [S]
  have hprec_in_0 : IsSdpInfeasibleNonInteriorPrecise A b C (1 / 2) (X 0) (y 0) (S 0) :=
    isSdpInfeasibleNonInteriorPrecise_iff_residual.mpr
      ⟨hX_symm 0, isSymm_zero, hSeq 0, by simp [hr_in_0]⟩
  have hprec_ii_0 : IsSdpInfeasibleInteriorPrecise A b C (1 / 2) (X 0) (y 0) (S 0) :=
    isSdpInfeasibleInteriorPrecise_iff_residual.mpr ⟨hX_psd 0, hS_psd 0, by rw [hr_ii_0]⟩
  have hprec_in_2 : IsSdpInfeasibleNonInteriorPrecise A b C (1 / 8) (X 2) (y 2) (S 2) :=
    isSdpInfeasibleNonInteriorPrecise_iff_residual.mpr
      ⟨hX_symm 2, isSymm_zero, hSeq 2, by simp [hr_in_ge2 2 le_rfl]⟩
  have hprec_ii_2 : IsSdpInfeasibleInteriorPrecise A b C (1 / 8) (X 2) (y 2) (S 2) :=
    isSdpInfeasibleInteriorPrecise_iff_residual.mpr
      ⟨hX_psd 2, hS_psd 2, by rw [hr_ii_ge2 2 le_rfl]; norm_num⟩
  have exact_ref_in : ∀ k : ℕ, ∀ s : ℝ, 0 < s → ∀ XBar : Matrix (Fin 2) (Fin 2) ℝ,
      X (k + 1) = X k + s⁻¹ • XBar → (X (k + 1)).PosSemidef →
      (∀ i, |s * sdpPrimalResidual A b (X k) i - (A i * XBar).trace| ≤ 1 / 2) →
      IsIrInRefiningPrecise A b (X k) (S k) s (1 / 2) XBar 0 0 := by
    intro k s hs XBar hXupd hXpsd hb
    have hXhat : XBar + s • X k = s • X (k + 1) := by
      rw [hXupd, smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_comm]
    have hXhat_psd : (XBar + s • X k).PosSemidef := hXhat ▸ hXpsd.smul hs.le
    refine isIrInRefiningPrecise_iff.mpr
      ⟨hXhat_psd.isHermitian.isSymm, isSymm_zero, ?_, ?_, ?_, hb, ?_⟩
    · have hge : 0 ≤ hXhat_psd.isHermitian.isSymm.minEigenvalue := hXhat_psd.minEigenvalue_nonneg
      linarith
    · have h0 : (isSymm_zero (n := Fin 2) (α := ℝ)).minEigenvalue = 0 := by
        have hm := minEigenvalue_smul_of_nonneg (isSymm_zero (n := Fin 2) (α := ℝ)) (c := 0) le_rfl
        simpa using hm
      linarith
    · simp [S]
    · simp
  have exact_ref_ii : ∀ k : ℕ, ∀ s : ℝ, 0 < s → ∀ XBar : Matrix (Fin 2) (Fin 2) ℝ,
      X (k + 1) = X k + s⁻¹ • XBar → (X (k + 1)).PosSemidef →
      (∀ i, |s * sdpPrimalResidual A b (X k) i - (A i * XBar).trace| ≤ 1 / 2) →
      IsIrIiRefiningPrecise A b C (X k) (y k) (S k) s (1 / 2) XBar 0 0 := by
    intro k s hs XBar hXupd hXpsd hb
    have hXhat : XBar + s • X k = s • X (k + 1) := by
      rw [hXupd, smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_comm]
    refine isIrIiRefiningPrecise_iff.mpr ⟨hXhat ▸ hXpsd.smul hs.le, ?_, ?_, hb, ?_⟩
    · change (0 + s • (0 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef
      rw [zero_add, smul_zero]
      exact PosSemidef.zero
    · rw [hC_res k]; simp [matrixFrobNorm_zero]
    · simp [S]
  have hX_step_0_sync : X 1 = X 0 + (η 1)⁻¹ • ((1 / 4 : ℝ) • 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, η] <;> norm_num
  have hX_step_1_sync : X 2 = X 1 + (η 2)⁻¹ • ((1 / 2 : ℝ) • 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, η] <;> norm_num
  have hX_step_0_lag : X 1 = X 0 + (η 0)⁻¹ • ((1 / 8 : ℝ) • 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, η] <;> norm_num
  have hX_step_1_lag : X 2 = X 1 + (η 1)⁻¹ • ((1 / 4 : ℝ) • 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, η] <;> norm_num
  have hrep_in : IsRepairedIrInRun A b C (1 / 2) (1 / 8) 2 X S y η := by
    refine isRepairedIrInRun_iff.mpr ⟨by simp [η], hprec_in_0, fun k hact ↦ ?_⟩
    rcases k with _ | _ | k
    · refine ⟨hX_symm 0, isSymm_zero, (1 / 4 : ℝ) • 1, 0, 0, ?_, ?_, hX_step_0_sync, ?_, ?_⟩
      · simp [η, irScalingStep_def, hr_in_0]
      · refine exact_ref_in 0 (η 1) (by simp [η]) _ hX_step_0_sync (hX_psd 1) fun i ↦ ?_
        fin_cases i
        change |η 1 * sdpPrimalResidual A b (X 0) 0 - (A 0 * ((1 / 4 : ℝ) • 1)).trace| ≤ 1 / 2
        rw [hb0]
        simp [η, A, htr_one]
        norm_num
      · simp [y]
      · exact hSeq 1
    · refine ⟨hX_symm 1, isSymm_zero, (1 / 2 : ℝ) • 1, 0, 0, ?_, ?_, hX_step_1_sync, ?_, ?_⟩
      · simp [η, irScalingStep_def, hr_in_1]; norm_num
      · refine exact_ref_in 1 (η 2) (by simp [η]) _ hX_step_1_sync (hX_psd 2) fun i ↦ ?_
        fin_cases i
        change |η 2 * sdpPrimalResidual A b (X 1) 0 - (A 0 * ((1 / 2 : ℝ) • 1)).trace| ≤ 1 / 2
        rw [hb1]
        simp [η, A, htr_one]
        norm_num
      · simp [y]
      · exact hSeq 2
    · exfalso
      have h0 := hact (hX_symm (k + 2)) isSymm_zero
      rw [hr_in_ge2 (k + 2) (by omega)] at h0
      norm_num at h0
  have hrep_ii : IsRepairedIrIiRun A b C (1 / 2) (1 / 8) 2 X S y η := by
    refine isRepairedIrIiRun_iff.mpr ⟨by simp [η], hprec_ii_0, fun k hact ↦ ?_⟩
    rcases k with _ | _ | k
    · refine ⟨(1 / 4 : ℝ) • 1, 0, 0, ?_, ?_, hX_step_0_sync, ?_, ?_⟩
      · simp [η, irScalingStep_def, hr_ii_0]
      · refine exact_ref_ii 0 (η 1) (by simp [η]) _ hX_step_0_sync (hX_psd 1) fun i ↦ ?_
        fin_cases i
        change |η 1 * sdpPrimalResidual A b (X 0) 0 - (A 0 * ((1 / 4 : ℝ) • 1)).trace| ≤ 1 / 2
        rw [hb0]
        simp [η, A, htr_one]
        norm_num
      · simp [y]
      · simp [S]
    · refine ⟨(1 / 2 : ℝ) • 1, 0, 0, ?_, ?_, hX_step_1_sync, ?_, ?_⟩
      · simp [η, irScalingStep_def, hr_ii_1]; norm_num
      · refine exact_ref_ii 1 (η 2) (by simp [η]) _ hX_step_1_sync (hX_psd 2) fun i ↦ ?_
        fin_cases i
        change |η 2 * sdpPrimalResidual A b (X 1) 0 - (A 0 * ((1 / 2 : ℝ) • 1)).trace| ≤ 1 / 2
        rw [hb1]
        simp [η, A, htr_one]
        norm_num
      · simp [y]
      · simp [S]
    · exfalso
      rw [hr_ii_ge2 (k + 2) (by omega)] at hact
      norm_num at hact
  have hlag_in : IsLaggedIrInRun A b C (1 / 2) (1 / 8) 2 X S y η := by
    refine isLaggedIrInRun_iff.mpr ⟨by simp [η], hprec_in_0, fun k hact ↦ ?_⟩
    rcases k with _ | _ | k
    · refine ⟨hX_symm 0, isSymm_zero, (1 / 8 : ℝ) • 1, 0, 0, ?_, ?_, hX_step_0_lag, ?_, ?_⟩
      · simp [η, irScalingStep_def, hr_in_0]
      · refine exact_ref_in 0 (η 0) (by simp [η]) _ hX_step_0_lag (hX_psd 1) fun i ↦ ?_
        fin_cases i
        change |η 0 * sdpPrimalResidual A b (X 0) 0 - (A 0 * ((1 / 8 : ℝ) • 1)).trace| ≤ 1 / 2
        rw [hb0]
        simp [η, A, htr_one]
        norm_num
      · simp [y]
      · exact hSeq 1
    · refine ⟨hX_symm 1, isSymm_zero, (1 / 4 : ℝ) • 1, 0, 0, ?_, ?_, hX_step_1_lag, ?_, ?_⟩
      · simp [η, irScalingStep_def, hr_in_1]; norm_num
      · refine exact_ref_in 1 (η 1) (by simp [η]) _ hX_step_1_lag (hX_psd 2) fun i ↦ ?_
        fin_cases i
        change |η 1 * sdpPrimalResidual A b (X 1) 0 - (A 0 * ((1 / 4 : ℝ) • 1)).trace| ≤ 1 / 2
        rw [hb1]
        simp [η, A, htr_one]
        norm_num
      · simp [y]
      · exact hSeq 2
    · exfalso
      have h0 := hact (hX_symm (k + 2)) isSymm_zero
      rw [hr_in_ge2 (k + 2) (by omega)] at h0
      norm_num at h0
  have hlag_ii : IsLaggedIrIiRun A b C (1 / 2) (1 / 8) 2 X S y η := by
    refine isLaggedIrIiRun_iff.mpr ⟨by simp [η], hprec_ii_0, fun k hact ↦ ?_⟩
    rcases k with _ | _ | k
    · refine ⟨(1 / 8 : ℝ) • 1, 0, 0, ?_, ?_, hX_step_0_lag, ?_, ?_⟩
      · simp [η, irScalingStep_def, hr_ii_0]
      · refine exact_ref_ii 0 (η 0) (by simp [η]) _ hX_step_0_lag (hX_psd 1) fun i ↦ ?_
        fin_cases i
        change |η 0 * sdpPrimalResidual A b (X 0) 0 - (A 0 * ((1 / 8 : ℝ) • 1)).trace| ≤ 1 / 2
        rw [hb0]
        simp [η, A, htr_one]
        norm_num
      · simp [y]
      · simp [S]
    · refine ⟨(1 / 4 : ℝ) • 1, 0, 0, ?_, ?_, hX_step_1_lag, ?_, ?_⟩
      · simp [η, irScalingStep_def, hr_ii_1]; norm_num
      · refine exact_ref_ii 1 (η 1) (by simp [η]) _ hX_step_1_lag (hX_psd 2) fun i ↦ ?_
        fin_cases i
        change |η 1 * sdpPrimalResidual A b (X 1) 0 - (A 0 * ((1 / 4 : ℝ) • 1)).trace| ≤ 1 / 2
        rw [hb1]
        simp [η, A, htr_one]
        norm_num
      · simp [y]
      · simp [S]
    · exfalso
      rw [hr_ii_ge2 (k + 2) (by omega)] at hact
      norm_num at hact
  exact ⟨A, b, C, X, S, y, η, hrep_in, hrep_ii, hlag_in, hlag_ii,
    by simp [η], by simp [η], by norm_num [η], hr_in_0, hr_ii_0, hprec_in_2, hprec_ii_2⟩

end Papers.arxiv_2312_11253
