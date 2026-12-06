module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Yuanwei Liu, Zhaolin Wang,
   Jian Chen, Tony Q. S. Quek, "Dynamic MIMO Architecture Design for Near-Field Communications",
   arXiv:2312.15757 (v1), https://arxiv.org/abs/2312.15757. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15757.DiscretePLI

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 PLI Subproblem Errata Witnesses (`arXiv:2312.15757v1`)

This module formalizes `D = 1` discrete double-phase characterization helpers and compiling
counterexamples under standard Lean axioms for the Section 4 `(P3.1)`–`(P3.5)` subproblem
discrepancies in `NF_MIIMO.tex` (`arXiv:2312.15757v1`),
complementing `ErrataWitnesses.lean` and `PliConvergenceWitnesses.lean`.

## Main declarations

- **`D = 1` double-phase helpers**: `mem_discretePhaseSet_one_iff`,
  `mem_doubleDiscretePhaseSet_one_iff`, `nearestDoubleDiscretePhase_one_of_re_lt_one`,
  `nearestDoubleDiscretePhase_one_of_one_lt_re`.
- **Erratum 7 (`(P3.1)` & `(P3.2)` `μ`-factor, Eqs. `(32a)` & `(34a)`, `L420–441`)**:
  `erratum_p31_p32_mu_factor`.
- **Erratum 8 (`(P3.3)` vs `(P3.4)` selection mismatch, `L460–480`)**:
  `erratum_p33_vs_p34_selection_mismatch`.
- **Erratum 9 (Eq. `(44)` `(P3.5)` suboptimality & `pliAnalogStep` non-monotonicity,
  `L527–530` & `L555–557`)**:
  `erratum_eq44_suboptimal_and_pliAnalogStep_nonmonotone`.
-/

public section

noncomputable section

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2312_15757

/-! ### 1. Shared `D = 1` Discrete Double-Phase Helpers (`Φ_3(1) = {-2, 0, 2}`) -/

/-- For `D = 1`, the single phase-shifter alphabet `Φ_2(1)` equals `{-1, 1}`. -/
theorem mem_discretePhaseSet_one_iff (z : ℂ) :
    z ∈ discretePhaseSet 1 ↔ z = 1 ∨ z = -1 := by
  rw [discretePhaseSet_def]
  constructor
  · rintro ⟨m, rfl⟩
    fin_cases m
    · left; simp
    · right; simp [Complex.exp_pi_mul_I]
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by decide⟩, by simp⟩
    · exact ⟨⟨1, by decide⟩, by simp [Complex.exp_pi_mul_I]⟩

/-- For `D = 1`, the double phase-shifter alphabet `Φ_3(1)` equals `{-2, 0, 2}`. -/
theorem mem_doubleDiscretePhaseSet_one_iff (z : ℂ) :
    z ∈ doubleDiscretePhaseSet 1 ↔ z = -2 ∨ z = 0 ∨ z = 2 := by
  rw [doubleDiscretePhaseSet_def]
  constructor
  · rintro ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    rw [mem_discretePhaseSet_one_iff] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
    · right; right; norm_num
    · right; left; norm_num
    · right; left; norm_num
    · left; norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨-1, (mem_discretePhaseSet_one_iff _).mpr (Or.inr rfl),
        -1, (mem_discretePhaseSet_one_iff _).mpr (Or.inr rfl), by norm_num⟩
    · exact ⟨1, (mem_discretePhaseSet_one_iff _).mpr (Or.inl rfl),
        -1, (mem_discretePhaseSet_one_iff _).mpr (Or.inr rfl), by norm_num⟩
    · exact ⟨1, (mem_discretePhaseSet_one_iff _).mpr (Or.inl rfl),
        1, (mem_discretePhaseSet_one_iff _).mpr (Or.inl rfl), by norm_num⟩

/-- On real numbers `-1 < x < 1`, the nearest `D = 1` double-phase point in `Φ_3(1)` is `0`. -/
theorem nearestDoubleDiscretePhase_one_of_re_lt_one {x : ℝ}
    (hx0 : -1 < x) (hx1 : x < 1) :
    nearestDoubleDiscretePhase 1 (x : ℂ) = 0 := by
  have hmem := (mem_doubleDiscretePhaseSet_one_iff _).mp (nearestDoubleDiscretePhase_mem 1 (x : ℂ))
  have hspec := nearestDoubleDiscretePhase_spec 1 (x : ℂ)
    ((mem_doubleDiscretePhaseSet_one_iff 0).mpr (Or.inr (Or.inl rfl)))
  rcases hmem with h | h | h
  · rw [h] at hspec
    have hnorm : ‖(-2 : ℂ) - (x : ℂ)‖ ^ 2 = (-2 - x) ^ 2 := by
      have heq : (-2 : ℂ) - (x : ℂ) = ((-2 - x : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h0 : ‖(0 : ℂ) - (x : ℂ)‖ ^ 2 = x ^ 2 := by
      have heq : (0 : ℂ) - (x : ℂ) = ((-x : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    rw [hnorm, h0] at hspec
    linarith
  · exact h
  · rw [h] at hspec
    have hnorm : ‖(2 : ℂ) - (x : ℂ)‖ ^ 2 = (2 - x) ^ 2 := by
      have heq : (2 : ℂ) - (x : ℂ) = ((2 - x : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h0 : ‖(0 : ℂ) - (x : ℂ)‖ ^ 2 = x ^ 2 := by
      have heq : (0 : ℂ) - (x : ℂ) = ((-x : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    rw [hnorm, h0] at hspec
    linarith

/-- On real numbers `1 < x`, the nearest `D = 1` double-phase point in `Φ_3(1)` is `2`. -/
theorem nearestDoubleDiscretePhase_one_of_one_lt_re {x : ℝ} (hx1 : 1 < x) :
    nearestDoubleDiscretePhase 1 (x : ℂ) = 2 := by
  have hmem := (mem_doubleDiscretePhaseSet_one_iff _).mp (nearestDoubleDiscretePhase_mem 1 (x : ℂ))
  have hspec := nearestDoubleDiscretePhase_spec 1 (x : ℂ)
    ((mem_doubleDiscretePhaseSet_one_iff 2).mpr (Or.inr (Or.inr rfl)))
  rcases hmem with h | h | h
  · rw [h] at hspec
    have hneg : ‖(-2 : ℂ) - (x : ℂ)‖ ^ 2 = (-2 - x) ^ 2 := by
      have heq : (-2 : ℂ) - (x : ℂ) = ((-2 - x : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hpos : ‖(2 : ℂ) - (x : ℂ)‖ ^ 2 = (2 - x) ^ 2 := by
      have heq : (2 : ℂ) - (x : ℂ) = ((2 - x : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hneg, hpos] at hspec
    linarith
  · rw [h] at hspec
    have h0 : ‖(0 : ℂ) - (x : ℂ)‖ ^ 2 = x ^ 2 := by
      have heq : (0 : ℂ) - (x : ℂ) = ((-x : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    have hpos : ‖(2 : ℂ) - (x : ℂ)‖ ^ 2 = (2 - x) ^ 2 := by
      have heq : (2 : ℂ) - (x : ℂ) = ((2 - x : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h0, hpos] at hspec
    linarith
  · exact h

/-! ### 2. Erratum 7: `μ`-Scaling Error in `(P3.1)` and `(P3.2)` (`L420–441`) -/

/-- Witness on `F = mseMatrix H Wbar sel 1 0 0 = 1` with `μ = 2, β = 1/2` that literal Eqs.
`(32a)` and `(34a)` (`β μ (log_2 |Γ_k| - Tr(Γ_k F_k) + M_r - ...)`) break `(P2.1)` scaling and
make `optimalWeightMatrix 2 F` strictly suboptimal for printed `(34a)` compared to
`(ln 2)⁻¹ F⁻¹`. -/
theorem erratum_p31_p32_mu_factor :
    let H : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let Wbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let sel : Fin 1 → Fin 1 → Fin 2 := fun _ _ ↦ 1
    let F := mseMatrix H Wbar sel 1 0 (0 : Matrix (Fin 1) (Fin 1) ℂ)
    let Γ_opt := optimalWeightMatrix 2 F
    let Γ_pr : Matrix (Fin 1) (Fin 1) ℂ := (((Real.log 2)⁻¹ : ℝ) : ℂ) • F⁻¹
    let printed34a := fun Γ : Matrix (Fin 1) (Fin 1) ℂ ↦
      (1 / 2 : ℝ) * 2 * (Real.logb 2 (Γ.det).re - (Γ * F).trace.re + 1)
    let Γ_test : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • 1
    Γ_opt.PosDef ∧ Γ_pr.PosDef ∧ printed34a Γ_opt < printed34a Γ_pr ∧
      printed34a Γ_test ≠ (1 / 2 : ℝ) * wmmseUserTerm 2 Γ_test F := by
  dsimp only
  let H : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let Wbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let sel : Fin 1 → Fin 1 → Fin 2 := fun _ _ ↦ 1
  let F := mseMatrix H Wbar sel 1 0 (0 : Matrix (Fin 1) (Fin 1) ℂ)
  have hF : F = 1 := by
    dsimp only [F]; rw [mseMatrix_def]; simp [H, Wbar, sel]
  have hFinv : F⁻¹ = 1 := by rw [hF]; exact Matrix.inv_eq_left_inv (by simp)
  have hF_pd : F.PosDef := by rw [hF]; exact Matrix.PosDef.one
  have hΓ_opt_pd : (optimalWeightMatrix 2 F).PosDef :=
    optimalWeightMatrix_posDef zero_lt_two hF_pd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hΓ_pr_pd : ((((Real.log 2)⁻¹ : ℝ) : ℂ) • F⁻¹).PosDef := by
    rw [hFinv]; exact Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (inv_pos.mpr hlog2_pos))
  have hopt_val :
      (1 / 2 : ℝ) * 2 *
          (Real.logb 2 ((optimalWeightMatrix 2 F).det).re -
            ((optimalWeightMatrix 2 F) * F).trace.re + 1) =
        Real.logb 2 ((2 * Real.log 2)⁻¹) - (2 * Real.log 2)⁻¹ + 1 := by
    rw [optimalWeightMatrix_def, hFinv, hF]
    simp only [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one,
      Complex.ofReal_re, Matrix.trace_smul, Matrix.trace_one, Nat.cast_one, smul_eq_mul]
    ring
  have hpr_val :
      (1 / 2 : ℝ) * 2 *
          (Real.logb 2 (((((Real.log 2)⁻¹ : ℝ) : ℂ) • F⁻¹).det).re -
            (((((Real.log 2)⁻¹ : ℝ) : ℂ) • F⁻¹) * F).trace.re + 1) =
        Real.logb 2 ((Real.log 2)⁻¹) - (Real.log 2)⁻¹ + 1 := by
    rw [hFinv, hF]
    simp only [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one,
      Complex.ofReal_re, Matrix.trace_smul, Matrix.trace_one, Nat.cast_one, smul_eq_mul]
    ring
  have hdiff : Real.logb 2 ((Real.log 2)⁻¹) - (Real.log 2)⁻¹ + 1 -
      (Real.logb 2 ((2 * Real.log 2)⁻¹) - (2 * Real.log 2)⁻¹ + 1) =
      1 - (2 * Real.log 2)⁻¹ := by
    have hsplit : (Real.log 2)⁻¹ = 2 * (2 * Real.log 2)⁻¹ := by
      field_simp [hlog2_pos.ne']
    have hlog_mul : Real.logb 2 ((Real.log 2)⁻¹) = 1 + Real.logb 2 ((2 * Real.log 2)⁻¹) := by
      rw [hsplit, Real.logb_mul two_ne_zero (inv_pos.mpr (by positivity)).ne', Real.logb_self_eq_one
        one_lt_two]
    rw [hlog_mul]
    ring
  have hlt : Real.logb 2 ((2 * Real.log 2)⁻¹) - (2 * Real.log 2)⁻¹ + 1 <
      Real.logb 2 ((Real.log 2)⁻¹) - (Real.log 2)⁻¹ + 1 := by
    have hlog_gt : 1 < 2 * Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hinv_lt : (2 * Real.log 2)⁻¹ < 1 := (inv_lt_one_iff₀).mpr (Or.inr hlog_gt)
    linarith
  have hneq :
      (1 / 2 : ℝ) * 2 *
          (Real.logb 2 (((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det).re -
            (((2 : ℂ) • 1) * F).trace.re + 1) ≠
        (1 / 2 : ℝ) * wmmseUserTerm 2 ((2 : ℂ) • 1) F := by
    rw [hF, wmmseUserTerm_def]
    simp only [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one,
      Complex.re_ofNat, Matrix.trace_smul, Matrix.trace_one,
      Nat.cast_one, smul_eq_mul, Real.logb_self_eq_one one_lt_two]
    norm_num
  refine ⟨hΓ_opt_pd, hΓ_pr_pd, ?_, hneq⟩
  rw [hopt_val, hpr_val]
  exact hlt

/-! ### 3. Erratum 8: `(P3.3)` vs `(P3.4)` Stream-Selection Mismatch (`L460–480`) -/

/-- Counterexample showing `(P3.4)` (`pliSubproblemP34Obj`) is not equivalent to `(P3.3)`
(`pliSurrogateObj`) over `sel`: on `K = 1, M_r = 2, M_t = 4 ≥ M_t^{RF} = 2, T_s = 2, D = 1`
with `H_0 = [I_2 | 0]`, `Z_0 = Γ_0 = I_2`, `P = [2 I_2; 0]`, `W = [1, 0; 0, 0]`,
`Wbar = [1, 0; 0, 0; 0, 0; 0, 0]`, `σ^2 = μ = ϱ = P_{RF} = 1`, `β = 1/2`, `P_A = 1/8`,
selecting `sel_1 = [1, 0]` strictly lowers `pliSubproblemP34Obj` relative to `sel_0 = [0, 0]`
(`-1/4 < 0`) while strictly decreasing `pliSurrogateObj` (`-7/4 < -1`), because `(P3.4)` drops
`- (β μ / (2ϱ)) ∑_{k,j} T_k^{[j,j]} ‖(P W_k)_{:,j}‖^2`. -/
theorem erratum_p33_vs_p34_selection_mismatch :
    let H : Fin 1 → Matrix (Fin 2) (Fin 4) ℂ :=
      fun _ ↦ Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]
    let Z : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let Γ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let P : Matrix (Fin 4) (Fin 2) ℂ :=
      Matrix.of ![![2, 0], ![0, 2], ![0, 0], ![0, 0]]
    let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![1, 0], ![0, 0]]
    let Wbar : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![1, 0], ![0, 0], ![0, 0], ![0, 0]]
    let sel₁ : Fin 1 → Fin 2 → Fin 2 := fun _ j ↦ if j = 0 then 1 else 0
    let sel₀ : Fin 1 → Fin 2 → Fin 2 := fun _ _ ↦ 0
    (∀ k : Fin 1, (Γ k).PosDef) ∧
      IsDiscreteDoublePhase 1 P ∧
      DigitalBeamformerFeasible 2 2 sel₁ Wbar ∧
      DigitalBeamformerFeasible 2 2 sel₀ Wbar ∧
      (∀ k : Fin 1, W k * binaryDiagMatrix (sel₁ k) = W k) ∧
      pliSubproblemP34Obj H Wbar Γ Z sel₁ P W 1 (1 / 2) 1 (1 / 8) 1 <
        pliSubproblemP34Obj H Wbar Γ Z sel₀ P W 1 (1 / 2) 1 (1 / 8) 1 ∧
      pliSurrogateObj H Wbar Γ Z sel₁ P W 1 1 (1 / 2) 1 (1 / 8) 1 <
        pliSurrogateObj H Wbar Γ Z sel₀ P W 1 1 (1 / 2) 1 (1 / 8) 1 := by
  dsimp only
  let H : Fin 1 → Matrix (Fin 2) (Fin 4) ℂ :=
    fun _ ↦ Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]
  let Z : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let Γ : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let P : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of ![![2, 0], ![0, 2], ![0, 0], ![0, 0]]
  let W : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ Matrix.of ![![1, 0], ![0, 0]]
  let Wbar : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of ![![1, 0], ![0, 0], ![0, 0], ![0, 0]]
  let sel₁ : Fin 1 → Fin 2 → Fin 2 := fun _ j ↦ if j = 0 then 1 else 0
  let sel₀ : Fin 1 → Fin 2 → Fin 2 := fun _ _ ↦ 0
  have hΓ_pd : ∀ k : Fin 1, (Γ k).PosDef := fun _ ↦ Matrix.PosDef.one
  have hdisc : IsDiscreteDoublePhase 1 P := by
    refine ⟨Matrix.of ![![1, 1], ![1, 1], ![1, 1], ![1, 1]],
      Matrix.of ![![1, -1], ![-1, 1], ![-1, -1], ![-1, -1]], ?_, ?_, ?_⟩
    · intro i j
      exact (mem_discretePhaseSet_one_iff _).mpr (by fin_cases i <;> fin_cases j <;> simp)
    · intro i j
      exact (mem_discretePhaseSet_one_iff _).mpr (by fin_cases i <;> fin_cases j <;> simp)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [P] <;> norm_num
  have hfeas1 : DigitalBeamformerFeasible 2 2 sel₁ Wbar := by
    rw [digitalBeamformerFeasible_iff]
    refine ⟨by simp [sel₁, activeStreamCount_def], ?_⟩
    rw [totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise]
    simp [sel₁, Wbar, Fin.sum_univ_two, Fin.sum_univ_four]
  have hfeas0 : DigitalBeamformerFeasible 2 2 sel₀ Wbar := by
    rw [digitalBeamformerFeasible_iff]
    refine ⟨by simp [sel₀, activeStreamCount_def], ?_⟩
    rw [totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise]
    simp [sel₀]
  have hmask1 : ∀ k : Fin 1, W k * binaryDiagMatrix (sel₁ k) = W k := by
    intro k; ext i j
    fin_cases k; fin_cases i <;> fin_cases j <;>
      simp [W, sel₁, Matrix.mul_apply, binaryDiagMatrix_def, Fin.sum_univ_two]
  have hPW : P * W 0 = Matrix.of ![![(2 : ℂ), 0], ![0, 0], ![0, 0], ![0, 0]] := by
    ext m j; fin_cases m <;> fin_cases j <;>
      simp [P, W, Matrix.mul_apply, Fin.sum_univ_two]
  have hp34_1 : pliSubproblemP34Obj H Wbar Γ Z sel₁ P W 1 (1 / 2) 1 (1 / 8) 1 = -(1 / 4 : ℝ) := by
    rw [pliSubproblemP34Obj_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.sum_univ_two, sel₁, ↓reduceIte, Fin.one_eq_zero_iff, pliPenaltyGram_def,
      pliMatchedVec_def, H, Z, Γ, Wbar]
    rw [hPW]
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four]
    norm_num
  have hp34_0 : pliSubproblemP34Obj H Wbar Γ Z sel₀ P W 1 (1 / 2) 1 (1 / 8) 1 = 0 := by
    rw [pliSubproblemP34Obj_def]
    simp [sel₀]
  have hsur_1 : pliSurrogateObj H Wbar Γ Z sel₁ P W 1 1 (1 / 2) 1 (1 / 8) 1 = -(7 / 4 : ℝ) := by
    rw [pliSurrogateObj_eq_sub_pliSubproblemP34Obj H Wbar Γ Z (fun k ↦ (hΓ_pd k).isHermitian)
      sel₁ P W 1 1 (1 / 2) 1 (1 / 8) 1, hp34_1]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [hPW]
    simp [Γ, Z, sel₁, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_four]
    norm_num
  have hsur_0 : pliSurrogateObj H Wbar Γ Z sel₀ P W 1 1 (1 / 2) 1 (1 / 8) 1 = -(1 : ℝ) := by
    rw [pliSurrogateObj_eq_sub_pliSubproblemP34Obj H Wbar Γ Z (fun k ↦ (hΓ_pd k).isHermitian)
      sel₀ P W 1 1 (1 / 2) 1 (1 / 8) 1, hp34_0]
    simp [Γ, Z, sel₀, Matrix.trace]
    norm_num
  exact ⟨hΓ_pd, hdisc, hfeas1, hfeas0, hmask1, by linarith, by linarith⟩

/-! ### 4. Erratum 9 (Part 1): Eq. `(44)` Suboptimality & `pliAnalogStep` Non-Monotonicity -/

/-- Counterexample refuting Eq. `(44)` (`L527–530`) optimality for `(P3.5)` and Algorithm 3
inner-layer monotonicity (`L555–557`) across Block 3 (`pliAnalogStep`) and Block 4
(`pliBasebandStep`): on `K = 1, M_r = 2, M_t = 4 ≥ M_t^{RF} = 2, T_s = 2, D = 1`, entrywise
quantization `quantizeAnalogMatrix` maps `Pc = [11/10, 11/10; 9/10, 9/10; 0; 0]` to
`[2, 2; 0, 0; 0; 0]`, strictly increasing `pliAnalogSubproblemObj` (`101/1250 < 14661/1250`) and
strictly decreasing `pliSurrogateObj` both immediately after `pliAnalogStep` and even after
the optimal baseband least-squares update `pliBasebandStep`. -/
theorem erratum_eq44_suboptimal_and_pliAnalogStep_nonmonotone :
    let H : Fin 1 → Matrix (Fin 2) (Fin 4) ℂ :=
      fun _ ↦ Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]
    let P_old : Matrix (Fin 4) (Fin 2) ℂ :=
      Matrix.of ![![2, 0], ![0, 2], ![0, 0], ![0, 0]]
    let W_old : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![1, 1], ![1, (4 / 5 : ℂ)]]
    let Wbar : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![(11 / 5 : ℂ), (99 / 50 : ℂ)], ![(9 / 5 : ℂ), (81 / 50 : ℂ)],
        ![0, 0], ![0, 0]]
    let sel : Fin 1 → Fin 2 → Fin 2 := fun _ _ ↦ 1
    let st : PliState 1 2 4 2 := ⟨Wbar, fun _ ↦ 1, fun _ ↦ 1, sel, P_old, W_old, 1⟩
    let st_an := pliAnalogStep 1 st
    let st_bb := pliBasebandStep st_an
    (∀ k : Fin 1, (st.Γ k).PosDef) ∧
      IsDiscreteDoublePhase 1 st.P ∧
      (∀ k : Fin 1, st.W k * binaryDiagMatrix (st.sel k) = st.W k) ∧
      activeStreamCount st.sel ≤ 2 ∧
      st_an.P = Matrix.of ![![2, 2], ![0, 0], ![0, 0], ![0, 0]] ∧
      pliAnalogSubproblemObj st.Wbar st.sel st.W st.P <
        pliAnalogSubproblemObj st.Wbar st.sel st.W st_an.P ∧
      pliSurrogateObj H st_an.Wbar st_an.Γ st_an.Z st_an.sel st_an.P st_an.W
          1 1 (1 / 2) (1 / 10) (1 / 100) 1 <
        pliSurrogateObj H st.Wbar st.Γ st.Z st.sel st.P st.W
          1 1 (1 / 2) (1 / 10) (1 / 100) 1 ∧
      pliSurrogateObj H st_bb.Wbar st_bb.Γ st_bb.Z st_bb.sel st_bb.P st_bb.W
          1 1 (1 / 2) (1 / 10) (1 / 100) 1 <
        pliSurrogateObj H st.Wbar st.Γ st.Z st.sel st.P st.W
          1 1 (1 / 2) (1 / 10) (1 / 100) 1 := by
  dsimp only
  let H : Fin 1 → Matrix (Fin 2) (Fin 4) ℂ :=
    fun _ ↦ Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0]]
  let P_old : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of ![![2, 0], ![0, 2], ![0, 0], ![0, 0]]
  let W_old : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of ![![1, 1], ![1, (4 / 5 : ℂ)]]
  let Wbar : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of ![![(11 / 5 : ℂ), (99 / 50 : ℂ)], ![(9 / 5 : ℂ), (81 / 50 : ℂ)],
      ![0, 0], ![0, 0]]
  let sel : Fin 1 → Fin 2 → Fin 2 := fun _ _ ↦ 1
  let st : PliState 1 2 4 2 := ⟨Wbar, fun _ ↦ 1, fun _ ↦ 1, sel, P_old, W_old, 1⟩
  let st_an := pliAnalogStep 1 st
  let st_bb := pliBasebandStep st_an
  have hΓ_pd : ∀ k : Fin 1, (st.Γ k).PosDef := fun _ ↦ Matrix.PosDef.one
  have hdisc : IsDiscreteDoublePhase 1 st.P := by
    refine ⟨Matrix.of ![![1, 1], ![1, 1], ![1, 1], ![1, 1]],
      Matrix.of ![![1, -1], ![-1, 1], ![-1, -1], ![-1, -1]], ?_, ?_, ?_⟩
    · intro i j
      exact (mem_discretePhaseSet_one_iff _).mpr (by fin_cases i <;> fin_cases j <;> simp)
    · intro i j
      exact (mem_discretePhaseSet_one_iff _).mpr (by fin_cases i <;> fin_cases j <;> simp)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [st, P_old] <;> norm_num
  have hmask : ∀ k : Fin 1, st.W k * binaryDiagMatrix (st.sel k) = st.W k := by
    intro k; ext i j
    fin_cases k; fin_cases i <;> fin_cases j <;>
      simp [st, W_old, sel, Matrix.mul_apply, binaryDiagMatrix_def, Fin.sum_univ_two]
  have hact : activeStreamCount st.sel ≤ 2 := by
    rw [activeStreamCount_def]; simp [st, sel]
  let Pc_exact : Matrix (Fin 4) (Fin 2) ℂ :=
    Matrix.of ![![(11 / 10 : ℂ), (11 / 10 : ℂ)], ![(9 / 10 : ℂ), (9 / 10 : ℂ)], ![0, 0], ![0, 0]]
  have hPc_cont : IsContinuousDoublePhase Pc_exact := by
    rw [isContinuousDoublePhase_iff_entry_norm_le_two]
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Pc_exact, Matrix.of_apply] <;> norm_num
  have hPc_mul : Pc_exact * W_old 0 = Wbar 0 := by
    ext m j; fin_cases m <;> fin_cases j <;>
      simp [Pc_exact, W_old, Wbar, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hPc_zero : pliAnalogSubproblemObj st.Wbar st.sel st.W Pc_exact = 0 := by
    rw [pliAnalogSubproblemObj_def]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    obtain rfl : k = 0 := Subsingleton.elim k 0
    simp [st, hPc_mul]
  have hPc_eq : pliContinuousAnalogMinimizer st.Wbar st.sel st.W = Pc_exact := by
    have hle := pliContinuousAnalogMinimizer_spec st.Wbar st.sel st.W hPc_cont
    rw [hPc_zero] at hle
    have hnonneg : 0 ≤ pliAnalogSubproblemObj st.Wbar st.sel st.W
        (pliContinuousAnalogMinimizer st.Wbar st.sel st.W) := by
      rw [pliAnalogSubproblemObj_def]
      refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hzero : pliAnalogSubproblemObj st.Wbar st.sel st.W
        (pliContinuousAnalogMinimizer st.Wbar st.sel st.W) = 0 := le_antisymm hle hnonneg
    have hmul_eq : pliContinuousAnalogMinimizer st.Wbar st.sel st.W * W_old 0 = Wbar 0 := by
      rw [pliAnalogSubproblemObj_def] at hzero
      ext m j
      have hterm0 : ‖st.Wbar 0 m j -
          (pliContinuousAnalogMinimizer st.Wbar st.sel st.W * st.W 0) m j‖ ^ 2 ≤ 0 := by
        have h1 : (∑ m' : Fin 4, ‖st.Wbar 0 m' j -
            (pliContinuousAnalogMinimizer st.Wbar st.sel st.W * st.W 0) m' j‖ ^ 2) ≤ 0 := by
          have h2 : ∑ j' : Fin 2, ((st.sel 0 j' : ℕ) : ℝ) *
              (∑ m' : Fin 4, ‖st.Wbar 0 m' j' -
                (pliContinuousAnalogMinimizer st.Wbar st.sel st.W * st.W 0) m' j'‖ ^ 2) ≤ 0 := by
            have h0le := hzero.le
            simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
              Finset.sum_singleton] at h0le
            exact h0le
          have hs : ((st.sel 0 j : ℕ) : ℝ) * (∑ m' : Fin 4, ‖st.Wbar 0 m' j -
              (pliContinuousAnalogMinimizer st.Wbar st.sel st.W * st.W 0) m' j‖ ^ 2) ≤
              ∑ j' : Fin 2, ((st.sel 0 j' : ℕ) : ℝ) * (∑ m' : Fin 4, ‖st.Wbar 0 m' j' -
                (pliContinuousAnalogMinimizer st.Wbar st.sel st.W * st.W 0) m' j'‖ ^ 2) :=
            Finset.single_le_sum
              (f := fun j' : Fin 2 ↦ ((st.sel 0 j' : ℕ) : ℝ) * (∑ m' : Fin 4,
                ‖st.Wbar 0 m' j' -
                  (pliContinuousAnalogMinimizer st.Wbar st.sel st.W * st.W 0) m' j'‖ ^ 2))
              (fun j' _ ↦
                mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
              (Finset.mem_univ j)
          have hsel1 : ((st.sel 0 j : ℕ) : ℝ) = 1 := by simp [st, sel]
          rw [hsel1, one_mul] at hs
          linarith [hs, h2]
        have hs' := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 4)))
          (fun m' _ ↦ sq_nonneg (‖st.Wbar 0 m' j -
            (pliContinuousAnalogMinimizer st.Wbar st.sel st.W * st.W 0) m' j‖))
          (Finset.mem_univ m)
        linarith
      have hsub0 : st.Wbar 0 m j -
          (pliContinuousAnalogMinimizer st.Wbar st.sel st.W * st.W 0) m j = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hterm0 (sq_nonneg _)))
      exact (sub_eq_zero.mp hsub0).symm
    let Winv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(-4 : ℂ), 5], ![5, -5]]
    have hW_inv : W_old 0 * Winv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W_old, Winv, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    calc pliContinuousAnalogMinimizer st.Wbar st.sel st.W
        = pliContinuousAnalogMinimizer st.Wbar st.sel st.W * (W_old 0 * Winv) := by
            rw [hW_inv, Matrix.mul_one]
      _ = (pliContinuousAnalogMinimizer st.Wbar st.sel st.W * W_old 0) * Winv :=
            (Matrix.mul_assoc _ _ _).symm
      _ = Wbar 0 * Winv := by rw [hmul_eq]
      _ = (Pc_exact * W_old 0) * Winv := by rw [hPc_mul]
      _ = Pc_exact * (W_old 0 * Winv) := Matrix.mul_assoc _ _ _
      _ = Pc_exact := by rw [hW_inv, Matrix.mul_one]
  have hPan : st_an.P = Matrix.of ![![2, 2], ![0, 0], ![0, 0], ![0, 0]] := by
    have hq00 : nearestDoubleDiscretePhase 1 (Pc_exact 0 0) = 2 := by
      rw [show Pc_exact 0 0 = ((11 / 10 : ℝ) : ℂ) by simp [Pc_exact]]
      exact nearestDoubleDiscretePhase_one_of_one_lt_re (by norm_num)
    have hq01 : nearestDoubleDiscretePhase 1 (Pc_exact 0 1) = 2 := by
      rw [show Pc_exact 0 1 = ((11 / 10 : ℝ) : ℂ) by simp [Pc_exact]]
      exact nearestDoubleDiscretePhase_one_of_one_lt_re (by norm_num)
    have hq10 : nearestDoubleDiscretePhase 1 (Pc_exact 1 0) = 0 := by
      rw [show Pc_exact 1 0 = ((9 / 10 : ℝ) : ℂ) by simp [Pc_exact]]
      exact nearestDoubleDiscretePhase_one_of_re_lt_one (by norm_num) (by norm_num)
    have hq11 : nearestDoubleDiscretePhase 1 (Pc_exact 1 1) = 0 := by
      rw [show Pc_exact 1 1 = ((9 / 10 : ℝ) : ℂ) by simp [Pc_exact]]
      exact nearestDoubleDiscretePhase_one_of_re_lt_one (by norm_num) (by norm_num)
    have hqZ : ∀ (m : Fin 4) (r : Fin 2), Pc_exact m r = 0 →
        nearestDoubleDiscretePhase 1 (Pc_exact m r) = 0 := by
      intro m r hm
      rw [hm, ← Complex.ofReal_zero]
      exact nearestDoubleDiscretePhase_one_of_re_lt_one (by norm_num) (by norm_num)
    dsimp only [st_an]
    rw [pliAnalogStep_def, pliAnalogStepFrom_def, hPc_eq]
    dsimp only
    ext m r
    rw [quantizeAnalogMatrix_apply]
    fin_cases m <;> fin_cases r
    · exact hq00
    · exact hq01
    · exact hq10
    · exact hq11
    · exact hqZ 2 0 (by simp [Pc_exact])
    · exact hqZ 2 1 (by simp [Pc_exact])
    · exact hqZ 3 0 (by simp [Pc_exact])
    · exact hqZ 3 1 (by simp [Pc_exact])
  have hobj_old : pliAnalogSubproblemObj st.Wbar st.sel st.W st.P = 101 / 1250 := by
    rw [pliAnalogSubproblemObj_def]
    simp only [st, P_old, W_old, Wbar, sel, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.mul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hobj_an : pliAnalogSubproblemObj st.Wbar st.sel st.W st_an.P = 14661 / 1250 := by
    rw [pliAnalogSubproblemObj_def, hPan]
    simp only [st, W_old, Wbar, sel, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.mul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hsur_an :
      pliSurrogateObj H st_an.Wbar st_an.Γ st_an.Z st_an.sel st_an.P st_an.W
          1 1 (1 / 2) (1 / 10) (1 / 100) 1 <
        pliSurrogateObj H st.Wbar st.Γ st.Z st.sel st.P st.W
          1 1 (1 / 2) (1 / 10) (1 / 100) 1 := by
    rw [pliSurrogateObj_def, pliSurrogateObj_def, ← pliAnalogSubproblemObj_def,
      ← pliAnalogSubproblemObj_def]
    change wmmseObjective H st.Wbar st.Γ st.Z st.sel 1 1 (1 / 2) (1 / 10) (1 / 100) -
        (1 / 2 : ℝ) * 1 / (2 * 1) * pliAnalogSubproblemObj st.Wbar st.sel st.W st_an.P <
      wmmseObjective H st.Wbar st.Γ st.Z st.sel 1 1 (1 / 2) (1 / 10) (1 / 100) -
        (1 / 2 : ℝ) * 1 / (2 * 1) * pliAnalogSubproblemObj st.Wbar st.sel st.W st.P
    rw [hobj_an, hobj_old]
    linarith
  have hbb_pen_ge :
      (14661 / 2500 : ℝ) ≤ pliAnalogSubproblemObj st_bb.Wbar st_bb.sel st_bb.W st_bb.P := by
    have hrow1 : ∀ j : Fin 2, (st_bb.P * st_bb.W 0) 1 j = 0 := by
      intro j
      change (st_an.P * st_bb.W 0) 1 j = 0
      rw [Matrix.mul_apply, hPan]
      simp
    rw [pliAnalogSubproblemObj_def]
    have hge1 : (∑ j : Fin 2, ((st_bb.sel 0 j : ℕ) : ℝ) *
        ‖st_bb.Wbar 0 1 j - (st_bb.P * st_bb.W 0) 1 j‖ ^ 2) ≤
        ∑ k : Fin 1, ∑ j : Fin 2, ((st_bb.sel k j : ℕ) : ℝ) *
          (∑ m : Fin 4, ‖st_bb.Wbar k m j - (st_bb.P * st_bb.W k) m j‖ ^ 2) := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact Finset.single_le_sum
        (f := fun m : Fin 4 ↦ ‖st_bb.Wbar 0 m j - (st_bb.P * st_bb.W 0) m j‖ ^ 2)
        (fun m _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 4))
    have hval1 : (∑ j : Fin 2, ((st_bb.sel 0 j : ℕ) : ℝ) *
        ‖st_bb.Wbar 0 1 j - (st_bb.P * st_bb.W 0) 1 j‖ ^ 2) = 14661 / 2500 := by
      simp only [Fin.sum_univ_two, hrow1 0, hrow1 1, sub_zero]
      change ((st.sel 0 0 : ℕ) : ℝ) * ‖st.Wbar 0 1 0‖ ^ 2 +
        ((st.sel 0 1 : ℕ) : ℝ) * ‖st.Wbar 0 1 1‖ ^ 2 = _
      simp only [st, sel, Wbar, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hnorm : ∀ x : ℝ, ‖(x : ℂ)‖ ^ 2 = x ^ 2 := fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [show (9 / 5 : ℂ) = ((9 / 5 : ℝ) : ℂ) by norm_num,
        show (81 / 50 : ℂ) = ((81 / 50 : ℝ) : ℂ) by norm_num, hnorm, hnorm]
      norm_num
    linarith
  have hsur_bb :
      pliSurrogateObj H st_bb.Wbar st_bb.Γ st_bb.Z st_bb.sel st_bb.P st_bb.W
          1 1 (1 / 2) (1 / 10) (1 / 100) 1 <
        pliSurrogateObj H st.Wbar st.Γ st.Z st.sel st.P st.W
          1 1 (1 / 2) (1 / 10) (1 / 100) 1 := by
    rw [pliSurrogateObj_def, pliSurrogateObj_def, ← pliAnalogSubproblemObj_def,
      ← pliAnalogSubproblemObj_def]
    change wmmseObjective H st.Wbar st.Γ st.Z st.sel 1 1 (1 / 2) (1 / 10) (1 / 100) -
        (1 / 2 : ℝ) * 1 / (2 * 1) * pliAnalogSubproblemObj st_bb.Wbar st_bb.sel st_bb.W st_bb.P <
      wmmseObjective H st.Wbar st.Γ st.Z st.sel 1 1 (1 / 2) (1 / 10) (1 / 100) -
        (1 / 2 : ℝ) * 1 / (2 * 1) * pliAnalogSubproblemObj st.Wbar st.sel st.W st.P
    rw [hobj_old]
    linarith
  exact ⟨hΓ_pd, hdisc, hmask, hact, hPan, by linarith, hsur_an, hsur_bb⟩

end Papers.arxiv_2312_15757
