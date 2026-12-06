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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Source Discrepancy Witnesses (`arXiv:2312.15757v1`)

This module formalizes explicit counterexamples and exact algebraic repairs for Sections 2–3
(and the Section 4 hardware power / EVD / selection formulas) verified in the compiled LaTeX
source `NF_MIIMO.tex` (`arXiv:2312.15757v1`). Additional
Section 4 PLI witnesses (`(P3.1)`–`(P3.2)` `μ`-scaling, `(P3.3)` vs `(P3.4)`, `(P3.5)`
quantization Eq. `(44)`, and Algorithm 3 convergence) live in `PliErrataWitnesses.lean`.

## Main declarations

- **Erratum 1 (Eq. `(A-5)`, L739–741)**: `erratum_eq_A5_printed_vanishes`,
  `erratum_eq_A5_repaired`.
- **Erratum 2 (Appendix A, L724 & Eq. `(A-3)`, L730–732)**:
  `erratum_appA_no_semiUnitary_when_ts_gt_mt`, `erratum_eq_A3_printed_vs_repaired`.
- **Erratum 3 (`(P2.3)` Eq. `(24a)` & Eqs. `(25)`/`(36)`, L303–310 & L454)**:
  `erratum_p23_unbounded_below`, `erratum_eq25_missing_ln2`.
- **Erratum 4 (Eq. `(33)`, L429–430)**: `erratum_eq33_counterexample`.
- **Erratum 5 (Section 4, L424, Eq. `(40)` L487–498, Eq. `(41)` L503–511)**:
  `erratum_sec4_hpc_factor_two`, `erratum_eq40_algebra_identity`,
  `erratum_eq40_missing_penalty_diag`, `erratum_eq41_printed_forces_zero_streams`.
- **Erratum 6 (Section 3.C, L370–410 & Eqs. `(28)`–`(31)`)**:
  `erratum_wmmse_beamformer_step_nonmonotone`, `erratum_alg1_bisection_jump_no_root`.
-/

public section

noncomputable section

open Complex Matrix Real
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2312_15757

/-! ### 1. Erratum 1: Sign Error in Eq. `(A-5)` (`L739–741`) -/

/-- The printed formula `exp(j arcsin(z/2)) + exp(-j (π - arcsin(z/2)))` in Eq. `(A-5)`
(`L741`) evaluates identically to `0` for every real `z`, rather than `j z`. -/
theorem erratum_eq_A5_printed_vanishes (z : ℝ) :
    Complex.exp ((Real.arcsin (z / 2) : ℂ) * Complex.I) +
      Complex.exp (((-(Real.pi - Real.arcsin (z / 2)) : ℝ) : ℂ) * Complex.I) = 0 := by
  have hexp : (((-(Real.pi - Real.arcsin (z / 2)) : ℝ) : ℂ) * Complex.I) =
      (Real.arcsin (z / 2) : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, add_neg_cancel]

/-- Repairing the outer sign to `exp(j arcsin(z/2)) + exp(j (π - arcsin(z/2)))` recovers
`j z` for every `-2 ≤ z ≤ 2` (`ofReal_mul_I_eq_exp_arcsin_add_exp`). -/
theorem erratum_eq_A5_repaired (z : ℝ) (hz0 : -2 ≤ z) (hz2 : z ≤ 2) :
    Complex.exp ((Real.arcsin (z / 2) : ℂ) * Complex.I) +
      Complex.exp (((Real.pi - Real.arcsin (z / 2) : ℝ) : ℂ) * Complex.I) =
        Complex.I * (z : ℂ) := by
  have h := (ofReal_mul_I_eq_exp_arcsin_add_exp hz0 hz2).symm
  simpa [mul_comm] using h

/-! ### 2. Erratum 2: Dimension Condition `T_s ≤ M_t` & Eq. `(A-3)` Scaling (`L724, L730`) -/

/-- When `T_s > M_t` (here `M_t = 1, T_s = 2`, which satisfies `T_s ≤ K M_r` for `K = 2, M_r = 1`),
no `M_t × T_s` matrix can have unitary columns (`Vᴴ * V = 1`), contradicting `L724` unless
`T_s ≤ M_t` is assumed. -/
theorem erratum_appA_no_semiUnitary_when_ts_gt_mt (V : Matrix (Fin 1) (Fin 2) ℂ) :
    ¬ V.IsUnitaryCols := by
  intro hV
  rw [Matrix.isUnitaryCols_iff] at hV
  have hrank : (Vᴴ * V).rank ≤ 1 :=
    (Matrix.rank_mul_le_right Vᴴ V).trans (by simpa using V.rank_le_card_height)
  rw [hV, Matrix.rank_one, Fintype.card_fin] at hrank
  omega

/-- On the genuine `IsUnitaryCols` QR factor `PtildeH = [1, 0]^T : Matrix (Fin 2) (Fin 1) ℂ`,
the printed Eq. `(A-3)` rule `Ξ^{[0,0]} = ⌈p_0⌉ / 2` referencing `P` forces `colMaxMod P 0 = √2`
(`≠ 2`, violating `L732`), whereas the repaired column-peak rescaling `scaledAnalogMatrix PtildeH`
achieves `colMaxMod (scaledAnalogMatrix PtildeH) 0 = 2`. Moreover, on a zero column `0`, the
unguarded printed formula `colMaxMod 0 0 / 2 = 0` is singular whereas `0 < rescalingFactor 0 0`. -/
theorem erratum_eq_A3_printed_vs_repaired :
    let PtildeH : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    PtildeH.IsUnitaryCols ∧
      (∀ P : Matrix (Fin 2) (Fin 1) ℂ,
        PtildeH = P * Matrix.diagonal (fun _ ↦ ((colMaxMod P 0 / 2 : ℝ) : ℂ)) →
          colMaxMod P 0 = Real.sqrt 2 ∧ colMaxMod P 0 ≠ 2) ∧
      colMaxMod (scaledAnalogMatrix PtildeH) 0 = 2 ∧
      (colMaxMod (0 : Matrix (Fin 2) (Fin 1) ℂ) 0 / 2 = 0 ∧
        0 < rescalingFactor (0 : Matrix (Fin 2) (Fin 1) ℂ) 0) := by
  dsimp only
  let PtildeH : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
  have hU : PtildeH.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [PtildeH, Matrix.mul_apply]
  have hprinted : ∀ P : Matrix (Fin 2) (Fin 1) ℂ,
      PtildeH = P * Matrix.diagonal (fun _ ↦ ((colMaxMod P 0 / 2 : ℝ) : ℂ)) →
        colMaxMod P 0 = Real.sqrt 2 ∧ colMaxMod P 0 ≠ 2 := by
    intro P hP
    set c : ℝ := colMaxMod P 0
    have hc_nonneg : 0 ≤ c := colMaxMod_nonneg P 0
    have h00 : (1 : ℂ) = P 0 0 * ((c / 2 : ℝ) : ℂ) := by
      have h := congrFun (congrFun hP 0) 0
      simpa [PtildeH, Matrix.mul_apply] using h
    have h10 : (0 : ℂ) = P 1 0 * ((c / 2 : ℝ) : ℂ) := by
      have h := congrFun (congrFun hP 1) 0
      simpa [PtildeH, Matrix.mul_apply] using h
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0] at h00
      norm_num at h00
    have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc_ne)
    have hP10 : P 1 0 = 0 := by
      have hmul0 : P 1 0 = 0 ∨ ((c / 2 : ℝ) : ℂ) = 0 := mul_eq_zero.mp h10.symm
      rcases hmul0 with hp | hdiv
      · exact hp
      · exfalso
        have hdivR : c / 2 = 0 := Complex.ofReal_eq_zero.mp hdiv
        linarith
    have hc_eq_norm : c = ‖P 0 0‖ := by
      have hsup : Finset.univ.sup (fun m : Fin 2 ↦ ‖P m 0‖₊) = ‖P 0 0‖₊ := by
        have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
        rw [huniv, Finset.sup_insert, Finset.sup_singleton, hP10, nnNorm_zero]
        simp
      dsimp only [c]
      rw [colMaxMod_def, hsup, coe_nnNorm]
    have hnorm00 : 1 = ‖P 0 0‖ * (c / 2) := by
      have h1 := congrArg norm h00
      rw [norm_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith : 0 ≤ c / 2)] at h1
      exact h1
    have hsq : c ^ 2 = 2 := by
      rw [← hc_eq_norm] at hnorm00
      linarith
    have hsqrt : c = Real.sqrt 2 := by
      rw [← hsq, Real.sqrt_sq hc_nonneg]
    have hne2 : c ≠ 2 := by
      intro hc2
      rw [hc2] at hsq
      norm_num at hsq
    exact ⟨hsqrt, hne2⟩
  have hrep_col : colMaxMod PtildeH 0 = 1 := by
    have hsup : Finset.univ.sup (fun m : Fin 2 ↦ ‖PtildeH m 0‖₊) = 1 := by
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [huniv, Finset.sup_insert, Finset.sup_singleton]
      simp [PtildeH]
    rw [colMaxMod_def, hsup]
    norm_num
  have hrep_fac : rescalingFactor PtildeH 0 = 1 / 2 := by
    rw [rescalingFactor_def, hrep_col]
    norm_num
  have hrep : colMaxMod (scaledAnalogMatrix PtildeH) 0 = 2 := by
    have hsup : Finset.univ.sup (fun m : Fin 2 ↦ ‖scaledAnalogMatrix PtildeH m 0‖₊) = 2 := by
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [huniv, Finset.sup_insert, Finset.sup_singleton]
      simp only [scaledAnalogMatrix_apply, hrep_fac, PtildeH, Matrix.of_apply,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h2 : (‖(1 : ℂ) / ((1 / 2 : ℝ) : ℂ)‖₊ : ℝ) = 2 := by norm_num
      have h0 : (‖(0 : ℂ) / ((1 / 2 : ℝ) : ℂ)‖₊ : ℝ) = 0 := by norm_num
      have h2' : ‖(1 : ℂ) / ((1 / 2 : ℝ) : ℂ)‖₊ = 2 := NNReal.coe_injective h2
      have h0' : ‖(0 : ℂ) / ((1 / 2 : ℝ) : ℂ)‖₊ = 0 := NNReal.coe_injective h0
      rw [h2', h0']
      norm_num
    rw [colMaxMod_def, hsup]
    norm_num
  have hzero_col : colMaxMod (0 : Matrix (Fin 2) (Fin 1) ℂ) 0 = 0 := by
    have hsup : Finset.univ.sup (fun m : Fin 2 ↦ ‖(0 : Matrix (Fin 2) (Fin 1) ℂ) m 0‖₊) = 0 := by
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [huniv, Finset.sup_insert, Finset.sup_singleton]
      simp
    rw [colMaxMod_def, hsup]
    norm_num
  refine ⟨hU, hprinted, hrep, ?_, ?_⟩
  · rw [hzero_col]; norm_num
  · exact rescalingFactor_pos _ 0

/-! ### 3. Erratum 3: `(P2.3)` Minimization & Missing `1 / ln 2` in `(25)`/`(36)` (`L303–310`) -/

private lemma mseMatrix_one_zero_eq_one :
    let H : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let Wbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let sel : Fin 1 → Fin 1 → Fin 2 := fun _ _ ↦ 1
    mseMatrix H Wbar sel 1 0 (0 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
  dsimp only
  rw [mseMatrix_def]
  simp

/-- Subproblem `(P2.3)` (`(24a)`, `L303`) is written as `\min_{\Gamma_k} [\log_2|\Gamma_k| - \mu
\mathrm{Tr}(\Gamma_k \mathbb{F}_k)]`; on the genuine MSE instance `mseMatrix H Wbar sel 1 0 0 = 1`
with `μ = 1`, both the printed `(24a)` objective and `wmmseUserTerm` are unbounded below as
`\Gamma_0 = \gamma I \to 0^+`. -/
theorem erratum_p23_unbounded_below (M : ℝ) :
    let H : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let Wbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let sel : Fin 1 → Fin 1 → Fin 2 := fun _ _ ↦ 1
    let F := mseMatrix H Wbar sel 1 0 (0 : Matrix (Fin 1) (Fin 1) ℂ)
    ∃ γ : ℝ, 0 < γ ∧
      let Γ : Matrix (Fin 1) (Fin 1) ℂ := ((γ : ℝ) : ℂ) • 1
      Γ.PosDef ∧
        Real.logb 2 (Γ.det).re - 1 * (Γ * F).trace.re < M ∧
        wmmseUserTerm 1 Γ F < M := by
  dsimp only
  set k : ℝ := min (M - 2) (-1)
  refine ⟨(2 : ℝ) ^ k, Real.rpow_pos_of_pos zero_lt_two k, ?_⟩
  have hγ_pos : 0 < (2 : ℝ) ^ k := Real.rpow_pos_of_pos zero_lt_two k
  have hΓ_pd : (((((2 : ℝ) ^ k : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))).PosDef :=
    Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hγ_pos)
  have hF : mseMatrix (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (fun _ ↦ 1) (fun _ _ ↦ 1) 1 0 0 = 1 := mseMatrix_one_zero_eq_one
  have hdet : (((((2 : ℝ) ^ k : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).det).re =
      (2 : ℝ) ^ k := by
    simp
  have htr : (((((2 : ℝ) ^ k : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
      mseMatrix (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (fun _ ↦ 1) (fun _ _ ↦ 1) 1 0 0).trace.re = (2 : ℝ) ^ k := by
    rw [hF, Matrix.mul_one]
    simp
  have hlog : Real.logb 2 ((2 : ℝ) ^ k) = k := Real.logb_rpow zero_lt_two one_lt_two.ne'
  have hk : k ≤ M - 2 := min_le_left _ _
  refine ⟨hΓ_pd, ?_, ?_⟩
  · rw [hdet, htr, hlog]; linarith
  · rw [wmmseUserTerm_def, hdet, htr, hlog]; simp; linarith

/-- Because `\log_2|\Gamma_k| = \ln|\Gamma_k| / \ln 2`, the maximizer of `(P2.1)` with respect to
`\Gamma_k` is `optimalWeightMatrix μ F_k = (μ ln 2)⁻¹ F_k⁻¹` rather than `μ⁻¹ F_k⁻¹`
(Eqs. `(25)` and `(36)`). On the genuine `mseMatrix H Wbar sel 1 0 0 = 1` instance at `μ = 1`,
`optimalWeightMatrix 1 F` achieves a strictly higher `wmmseUserTerm` than printed `1⁻¹ • F⁻¹`. -/
theorem erratum_eq25_missing_ln2 :
    let H : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let Wbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let sel : Fin 1 → Fin 1 → Fin 2 := fun _ _ ↦ 1
    let F := mseMatrix H Wbar sel 1 0 (0 : Matrix (Fin 1) (Fin 1) ℂ)
    let Γ_printed : Matrix (Fin 1) (Fin 1) ℂ := ((1 : ℝ)⁻¹ : ℂ) • F⁻¹
    let Γ_opt := optimalWeightMatrix 1 F
    Γ_printed.PosDef ∧ Γ_opt.PosDef ∧ wmmseUserTerm 1 Γ_printed F < wmmseUserTerm 1 Γ_opt F := by
  dsimp only
  have hF : mseMatrix (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (fun _ ↦ 1) (fun _ _ ↦ 1) 1 0 0 = 1 := mseMatrix_one_zero_eq_one
  have h1inv : (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ = 1 := Matrix.inv_eq_left_inv (by simp)
  have hF_pd : (mseMatrix (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (fun _ ↦ 1) (fun _ _ ↦ 1) 1 0 0).PosDef := by
    rw [hF]; exact Matrix.PosDef.one
  have hΓ_pr_pd : (((1 : ℝ)⁻¹ : ℂ) • (mseMatrix (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (fun _ ↦ 1) (fun _ _ ↦ 1) 1 0 0)⁻¹).PosDef := by
    rw [hF, h1inv]; simpa using Matrix.PosDef.one
  have hΓ_opt_pd := optimalWeightMatrix_posDef (show (0 : ℝ) < 1 by norm_num) hF_pd
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log zero_lt_two h2e
      _ = 1 := Real.log_exp 1
  have hStrict : 0 < Real.log ((Real.log 2)⁻¹) - 1 + Real.log 2 := by
    have h := Real.log_lt_sub_one_of_pos hlog2_pos hlog2_lt_one.ne
    rw [Real.log_inv]
    linarith
  have hdiv : 0 < (Real.log ((Real.log 2)⁻¹) - 1 + Real.log 2) / Real.log 2 :=
    div_pos hStrict hlog2_pos
  have hLHS : wmmseUserTerm 1 (((1 : ℝ)⁻¹ : ℂ) • (mseMatrix (fun _ : Fin 1 ↦
      (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ 1) (fun _ _ ↦ 1) 1 0 0)⁻¹)
      (mseMatrix (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (fun _ ↦ 1) (fun _ _ ↦ 1) 1 0 0) = 0 := by
    rw [hF, h1inv, wmmseUserTerm_def]
    simp [Real.logb_one]
  have hRHS : wmmseUserTerm 1 (optimalWeightMatrix 1 (mseMatrix (fun _ : Fin 1 ↦
      (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ 1) (fun _ _ ↦ 1) 1 0 0))
      (mseMatrix (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (fun _ ↦ 1) (fun _ _ ↦ 1) 1 0 0) =
      Real.log ((Real.log 2)⁻¹) / Real.log 2 + 1 - (Real.log 2)⁻¹ := by
    rw [hF, optimalWeightMatrix_def, h1inv, wmmseUserTerm_def]
    simp only [Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one,
      Complex.ofReal_re, Nat.cast_one, one_mul, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul, Real.logb]
  refine ⟨hΓ_pr_pd, hΓ_opt_pd, ?_⟩
  rw [hLHS, hRHS]
  have hring : Real.log ((Real.log 2)⁻¹) / Real.log 2 + 1 - (Real.log 2)⁻¹ =
      (Real.log ((Real.log 2)⁻¹) - 1 + Real.log 2) / Real.log 2 := by
    field_simp [hlog2_pos.ne']
    ring
  linarith

/-! ### 4. Erratum 4: Unmasked Penalty Upper Bound in Eq. `(33)` (`L429–430`) -/

/-- Counterexample to Eq. `(33)` (`L430`): even when `(sel, Wbar)` is `(P2)`-feasible and `P` is
`D`-bit discrete double-phase feasible for every `D`, if an inactive baseband column (`T_0^{[0,0]}
= 0`) is non-zero (`W = 1`), the LHS `‖\bar{W}_0 T_0 - P W‖_F^2 = 4` strictly exceeds the RHS
`∑_j T_0^{[j,j]} ‖\bar{w}_{j,0} - P w_{j,0}‖^2 = 0`. -/
theorem erratum_eq33_counterexample (D : ℕ) :
    let Wbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 0
    let sel : Fin 1 → Fin 1 → Fin 2 := fun _ _ ↦ 0
    let P : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • 1
    let W : Matrix (Fin 1) (Fin 1) ℂ := 1
    DigitalBeamformerFeasible 1 1 sel Wbar ∧
      IsDiscreteDoublePhase D P ∧
      (∑ j : Fin 1, (binaryDiagMatrix (sel 0) j j).re *
          ∑ m : Fin 1, ‖Wbar 0 m j - (P * W) m j‖ ^ 2) <
        ‖Wbar 0 * binaryDiagMatrix (sel 0) - P * W‖ ^ 2 := by
  dsimp only
  let Wbar : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 0
  let sel : Fin 1 → Fin 1 → Fin 2 := fun _ _ ↦ 0
  let P : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • 1
  let W : Matrix (Fin 1) (Fin 1) ℂ := 1
  have hdig : DigitalBeamformerFeasible 1 1 sel Wbar := by
    rw [digitalBeamformerFeasible_iff]
    refine ⟨by simp [sel, activeStreamCount_def], ?_⟩
    rw [totalTransmitPower_def]
    simp [Wbar]
  have hdisc : IsDiscreteDoublePhase D P := by
    refine ⟨1, 1, fun i j ↦ ?_, fun i j ↦ ?_, ?_⟩
    · fin_cases i; fin_cases j
      refine ⟨⟨0, pow_pos (by decide) D⟩, ?_⟩
      simp
    · fin_cases i; fin_cases j
      refine ⟨⟨0, pow_pos (by decide) D⟩, ?_⟩
      simp
    · ext i j
      fin_cases i; fin_cases j
      simp [P]; norm_num
  have hLHS : (∑ j : Fin 1, (binaryDiagMatrix (sel 0) j j).re *
      ∑ m : Fin 1, ‖Wbar 0 m j - (P * W) m j‖ ^ 2) = 0 := by
    simp [sel]
  have hRHS : ‖Wbar 0 * binaryDiagMatrix (sel 0) - P * W‖ ^ 2 = 4 := by
    have hsub : Wbar 0 * binaryDiagMatrix (sel 0) - P * W =
        -((2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      simp [Wbar, P, W]
    rw [hsub, norm_neg, Matrix.frobenius_norm_sq_eq_sum_normSq]
    simp [Complex.normSq]
    norm_num
  refine ⟨hdig, hdisc, ?_⟩
  linarith

/-! ### 5. Erratum 5: Section 4 HPC Factor, Eq. `(40)` Shift & Eq. `(41)` Sign (`L424–511`) -/

/-- In Section 4 (`L424, L441, L463, L476, L495`), the hardware power coefficient is printed as
`P_{RF} + M_t P_A` instead of `P_{RF} + 2 M_t P_A` from Eq. `(15)` (`L202`), undercounting the
two phase shifters per antenna by `M_t P_A`. -/
theorem erratum_sec4_hpc_factor_two :
    hardwarePower 1 1 1 1 = 3 ∧ (1 + (1 : ℝ) * 1) * (1 : ℝ) = 2 ∧ (3 : ℝ) ≠ 2 := by
  rw [hardwarePower_def]
  norm_num

/-- Exact algebraic reduction used in Eq. `(40)` (`L497`): with
`\alpha = (1 + 2\varrho\xi) / (2\varrho)`,
`J / (J + \alpha)^2 - 2 / (J + \alpha) = - (J + (1 + 2\varrho\xi) / \varrho) / (J + \alpha)^2`. -/
theorem erratum_eq40_algebra_identity (J ϱ ξ : ℝ) (hϱ : ϱ ≠ 0)
    (hden : J + (1 + 2 * ϱ * ξ) / (2 * ϱ) ≠ 0) :
    let α := (1 + 2 * ϱ * ξ) / (2 * ϱ)
    J / (J + α) ^ 2 - 2 / (J + α) =
      - (J + (1 + 2 * ϱ * ξ) / ϱ) / (J + α) ^ 2 := by
  dsimp only
  set α := (1 + 2 * ϱ * ξ) / (2 * ϱ)
  have h2α : 2 * α = (1 + 2 * ϱ * ξ) / ϱ := by
    dsimp [α]
    field_simp [hϱ]
  have hJα : J + α ≠ 0 := hden
  calc J / (J + α) ^ 2 - 2 / (J + α)
      = (J - 2 * (J + α)) / (J + α) ^ 2 := by field_simp [hJα]
    _ = - (J + 2 * α) / (J + α) ^ 2 := by ring
    _ = - (J + (1 + 2 * ϱ * ξ) / ϱ) / (J + α) ^ 2 := by rw [h2α]

/-- Concrete witness for the missing `(1 / (2ϱ)) I` term in printed Eq. `(40)` (`L487–498`):
on `H_0 = [[1 + j]]`, `Z_0 = Γ_0 = 1`, `P = 0`, `W_0 = 0`, `ϱ = 1`, `ξ = 1/2`, the true
`(P3.4)` quadratic-linear objective with `pliPenaltyGram A_W ϱ` evaluates to `-7/9` at
`w^* = pliOptimalStreamBeamformer A_W m_vec ϱ ξ`, whereas omitting `(1 / (2ϱ)) I` in printed
Eq. `(40)` gives `-8/9`. -/
theorem erratum_eq40_missing_penalty_diag :
    let H : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ Matrix.of ![![1 + Complex.I]]
    let Z : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let Γ : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let P : Matrix (Fin 1) (Fin 1) ℂ := 0
    let W : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 0
    let A_W := channelWeightGram H Z Γ
    let m_vec := pliMatchedVec H Z Γ P W 1 0 0
    let wstar := pliOptimalStreamBeamformer A_W m_vec 1 (1 / 2)
    (star wstar ⬝ᵥ (pliPenaltyGram A_W 1 *ᵥ wstar)).re - 2 * (star wstar ⬝ᵥ m_vec).re =
        -(7 / 9 : ℝ) ∧
      (star wstar ⬝ᵥ (A_W *ᵥ wstar)).re - 2 * (star wstar ⬝ᵥ m_vec).re = -(8 / 9 : ℝ) ∧
      -(7 / 9 : ℝ) ≠ -(8 / 9 : ℝ) := by
  dsimp only
  let H : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ Matrix.of ![![1 + Complex.I]]
  let Z : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let Γ : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let P : Matrix (Fin 1) (Fin 1) ℂ := 0
  let W : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 0
  have hAW : channelWeightGram H Z Γ = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [channelWeightGram_def]
    ext i j; fin_cases i; fin_cases j
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Z, Γ,
      Matrix.conjTranspose_one, Matrix.mul_apply, Matrix.conjTranspose_apply, H, Matrix.of_apply,
      Matrix.cons_val_fin_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    apply Complex.ext <;> simp; ring
  have hinv : ((((1 + 2 * (1 : ℝ) * (1 / 2) : ℝ) / (2 * 1) : ℝ) : ℂ) •
      (1 : Matrix (Fin 1) (Fin 1) ℂ) + channelWeightGram H Z Γ)⁻¹ =
      ((1 / 3 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hAW]
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]; norm_num
  have hm : pliMatchedVec H Z Γ P W 1 0 0 = fun _ ↦ 1 - Complex.I := by
    ext m
    fin_cases m
    simp only [pliMatchedVec_apply, H, Z, Γ, P, W, Matrix.mul_one, Matrix.zero_apply,
      mul_zero, add_zero, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.univ_unique,
      Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Matrix.of_apply,
      Matrix.cons_val_fin_one, Matrix.one_apply_eq]
    apply Complex.ext <;> simp
  have hwstar : pliOptimalStreamBeamformer (channelWeightGram H Z Γ)
      (pliMatchedVec H Z Γ P W 1 0 0) 1 (1 / 2) =
      fun _ ↦ ((1 / 3 : ℝ) : ℂ) * (1 - Complex.I) := by
    rw [pliOptimalStreamBeamformer_def, hinv, hm]
    ext m; fin_cases m
    simp [Matrix.mulVec, dotProduct]
  have hPG : pliPenaltyGram (channelWeightGram H Z Γ) 1 =
      ((5 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [pliPenaltyGram_def, hAW]
    ext i j; fin_cases i; fin_cases j
    simp; norm_num
  have h1 : (star (pliOptimalStreamBeamformer (channelWeightGram H Z Γ)
      (pliMatchedVec H Z Γ P W 1 0 0) 1 (1 / 2)) ⬝ᵥ
      (pliPenaltyGram (channelWeightGram H Z Γ) 1 *ᵥ
        pliOptimalStreamBeamformer (channelWeightGram H Z Γ)
          (pliMatchedVec H Z Γ P W 1 0 0) 1 (1 / 2))).re -
      2 * (star (pliOptimalStreamBeamformer (channelWeightGram H Z Γ)
        (pliMatchedVec H Z Γ P W 1 0 0) 1 (1 / 2)) ⬝ᵥ
        pliMatchedVec H Z Γ P W 1 0 0).re = -(7 / 9 : ℝ) := by
    rw [hwstar, hPG, hm]
    simp [dotProduct, Matrix.mulVec]
    norm_num
  have h2 : (star (pliOptimalStreamBeamformer (channelWeightGram H Z Γ)
      (pliMatchedVec H Z Γ P W 1 0 0) 1 (1 / 2)) ⬝ᵥ
      (channelWeightGram H Z Γ *ᵥ
        pliOptimalStreamBeamformer (channelWeightGram H Z Γ)
          (pliMatchedVec H Z Γ P W 1 0 0) 1 (1 / 2))).re -
      2 * (star (pliOptimalStreamBeamformer (channelWeightGram H Z Γ)
        (pliMatchedVec H Z Γ P W 1 0 0) 1 (1 / 2)) ⬝ᵥ
        pliMatchedVec H Z Γ P W 1 0 0).re = -(8 / 9 : ℝ) := by
    rw [hwstar, hAW, hm]
    simp [dotProduct, Matrix.mulVec]
    norm_num
  exact ⟨h1, h2, by norm_num⟩

/-- In Eq. `(41)` (`L503–511`), printing `E_{j,k} = -pliStreamContribution J y ϱ ξ ≥ 0` without
the leading minus sign and setting `\bar{E} = E_{j,k}` makes the printed threshold
`β μ E_printed + (1 - β) E_printed` unconditionally nonnegative (forcing `pliOptimalStreamSelection`
to output `0` whenever `0 ≤ pRF, pA`), whereas the repaired negative `pliStreamContribution`
properly activates stream `1`. -/
theorem erratum_eq41_printed_forces_zero_streams :
    (∀ {mt : ℕ} {J y : Fin mt → ℝ} {ϱ ξ β μ pRF pA : ℝ},
      0 < ϱ → 0 < ξ → 0 < β → β < 1 → 0 < μ → 0 ≤ pRF → 0 ≤ pA →
      (∀ i, 0 ≤ J i) → (∀ i, 0 ≤ y i) →
      let E_printed := - pliStreamContribution J y ϱ ξ
      0 ≤ β * μ * E_printed + (1 - β) * E_printed ∧
        pliOptimalStreamSelection mt β μ pRF pA E_printed = 0) ∧
    pliOptimalStreamSelection 1 (1 / 2) 2 (1 / 10) 0
      (pliStreamContribution ![2] ![2] 1 (1 / 2)) = 1 := by
  constructor
  · intro mt J y ϱ ξ β μ pRF pA hϱ hξ hβ0 hβ1 hμ hpRF hpA hJ hy
    dsimp only
    have hE_nonneg : 0 ≤ -pliStreamContribution J y ϱ ξ :=
      neg_nonneg.mpr (pliStreamContribution_nonpos hϱ hξ hJ hy)
    have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1.le
    have hsum1 : 0 ≤ β * μ * (-pliStreamContribution J y ϱ ξ) +
        (1 - β) * (-pliStreamContribution J y ϱ ξ) := by positivity
    have hsum2 : ¬ (β * μ * (-pliStreamContribution J y ϱ ξ) +
        (1 - β) * (pRF + 2 * (mt : ℝ) * pA) < 0) := by
      have hpos : 0 ≤ β * μ * (-pliStreamContribution J y ϱ ξ) +
          (1 - β) * (pRF + 2 * (mt : ℝ) * pA) := by positivity
      linarith
    refine ⟨hsum1, ?_⟩
    rw [pliOptimalStreamSelection_def]
    simp only [hsum2, ↓reduceIte]
  · rw [pliOptimalStreamSelection_def, pliStreamContribution_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Matrix.cons_val_zero, Nat.cast_one]
    split_ifs with h
    · rfl
    · norm_num at h

/-! ### 6. Erratum 6: `(Wbar, T)` Non-Monotonicity & Algorithm 1 Jumps (`L370–410`) -/

/-- Standing-hypothesis-compliant counterexample (`mt = 2 ≥ mtRF = 2`, `0 < pA`, `0 < pRF`,
`activeStreamCount st_new.sel ≤ mtRF`) to `(Wbar, T)` monotonicity at fixed `ξ`: on `K = 1,
M_r = 2, M_t = 2, M_t^{RF} = 2` with `H_0 = I_2`, `Z_0 = Γ_0 = I_2`, `σ^2 = 1`, `μ = 2`,
`β = 1/2`, `P_{RF} = 1`, `P_A = 1/16`, `P_{max} = 1/2`, the `(P2)`-feasible state
`W_old = diag(2/3, 0)`, `sel_old = [1, 0]` (power `4/9 ≤ 1/2`) is moved by
`wmmseTsBeamformerStep` at the exact complementarity multiplier `ξ = 1` (`P(ξ) = 1/2 = P_{max}`)
to `W_new = (1/2) I_2`, `sel_new = [1, 1]`, strictly increasing `beamformerSubproblemObj`
(`269/72 < 15/4`) and strictly decreasing `wmmseObjective` because Eq. `(31)` omits
`+ β μ ξ ‖w^*‖^2`. -/
theorem erratum_wmmse_beamformer_step_nonmonotone :
    let H : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let Z_old : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let Γ_old : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let W_old : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![(2 / 3 : ℂ), 0], ![0, 0]]
    let sel_old : Fin 1 → Fin 2 → Fin 2 := fun _ j ↦ if j = 0 then 1 else 0
    let st_old : WmmseTsState 1 2 2 := ⟨W_old, Γ_old, Z_old, sel_old⟩
    let st_new := wmmseTsBeamformerStep H 2 (1 / 2) 1 (1 / 16) 1 st_old
    (∀ k : Fin 1, (st_old.Γ k).PosDef) ∧
      DigitalBeamformerFeasible 2 (1 / 2) st_old.sel st_old.Wbar ∧
      activeStreamCount st_new.sel ≤ 2 ∧
      totalTransmitPower (fun k ↦ st_new.Wbar k * binaryDiagMatrix (st_new.sel k)) = 1 / 2 ∧
      beamformerSubproblemObj H st_old.Wbar st_old.Γ st_old.Z st_old.sel 1 2 (1 / 2) 1 (1 / 16) <
        beamformerSubproblemObj H st_new.Wbar st_new.Γ st_new.Z st_new.sel 1 2 (1 / 2) 1 (1 / 16) ∧
      wmmseObjective H st_new.Wbar st_new.Γ st_new.Z st_new.sel 1 2 (1 / 2) 1 (1 / 16) <
        wmmseObjective H st_old.Wbar st_old.Γ st_old.Z st_old.sel 1 2 (1 / 2) 1 (1 / 16) := by
  dsimp only
  let H : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let Z_old : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let Γ_old : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let W_old : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of ![![(2 / 3 : ℂ), 0], ![0, 0]]
  let sel_old : Fin 1 → Fin 2 → Fin 2 := fun _ j ↦ if j = 0 then 1 else 0
  let st_old : WmmseTsState 1 2 2 := ⟨W_old, Γ_old, Z_old, sel_old⟩
  let st_new := wmmseTsBeamformerStep H 2 (1 / 2) 1 (1 / 16) 1 st_old
  have hΓ_pd : ∀ k : Fin 1, (st_old.Γ k).PosDef := fun _ ↦ Matrix.PosDef.one
  have hΓ_herm : ∀ k : Fin 1, (st_old.Γ k).IsHermitian := fun k ↦ (hΓ_pd k).isHermitian
  have hA : channelWeightGram H Z_old Γ_old = 1 := by
    rw [channelWeightGram_def]
    simp [H, Z_old, Γ_old]
  have hinv : (shiftedChannelGram (channelWeightGram H Z_old Γ_old) 1)⁻¹ =
      ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [shiftedChannelGram_def, hA]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> norm_num
  have hf : ∀ j : Fin 2, streamMatchedVec H Z_old Γ_old 0 j = fun m ↦ if m = j then 1 else 0 := by
    intro j; ext m
    rw [streamMatchedVec_apply]
    simp only [H, Z_old, Γ_old, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_apply]
  have hwstar : ∀ j : Fin 2,
      optimalStreamBeamformer (channelWeightGram H Z_old Γ_old)
        (streamMatchedVec H Z_old Γ_old 0 j) 1 = fun m ↦ if m = j then (1 / 2 : ℂ) else 0 := by
    intro j
    rw [optimalStreamBeamformer_def, hinv, hf j]
    ext m
    fin_cases j <;> fin_cases m <;> simp [Matrix.mulVec, dotProduct]
  have hWnew : st_new.Wbar 0 = Matrix.of ![![(1 / 2 : ℂ), 0], ![0, (1 / 2 : ℂ)]] := by
    ext m j
    dsimp only [st_new, st_old]
    rw [wmmseTsBeamformerStep_Wbar, Matrix.of_apply, hwstar j]
    fin_cases m <;> fin_cases j <;> rfl
  have hselNew : ∀ j : Fin 2, st_new.sel 0 j = 1 := by
    intro j
    dsimp only [st_new, st_old]
    rw [wmmseTsBeamformerStep_sel, hwstar j, hA, hf j, optimalStreamSelection_def]
    have hval : (star (fun m : Fin 2 ↦ if m = j then (1 / 2 : ℂ) else 0) ⬝ᵥ
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
            fun m : Fin 2 ↦ if m = j then (1 / 2 : ℂ) else 0)).re -
        2 * (star (fun m : Fin 2 ↦ if m = j then (1 / 2 : ℂ) else 0) ⬝ᵥ
          fun m : Fin 2 ↦ if m = j then (1 : ℂ) else 0).re = -(3 / 4 : ℝ) := by
      fin_cases j <;> simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two] <;> norm_num
    rw [hval]
    split_ifs with hlt
    · rfl
    · norm_num at hlt
  have hact_new : activeStreamCount st_new.sel ≤ 2 := by
    rw [activeStreamCount_def]
    simp [Fin.sum_univ_two, hselNew 0, hselNew 1]
  have hpow_old : totalTransmitPower (fun k ↦ st_old.Wbar k * binaryDiagMatrix (st_old.sel k)) =
      4 / 9 := by
    rw [totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise]
    simp [st_old, sel_old, W_old, Fin.sum_univ_two]
    norm_num
  have hfeas_old : DigitalBeamformerFeasible 2 (1 / 2) st_old.sel st_old.Wbar := by
    rw [digitalBeamformerFeasible_iff]
    refine ⟨?_, ?_⟩
    · simp [st_old, sel_old, activeStreamCount_def]
    · linarith
  have hpow_new : totalTransmitPower (fun k ↦ st_new.Wbar k * binaryDiagMatrix (st_new.sel k)) =
      1 / 2 := by
    rw [totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.sum_univ_two, hselNew 0, hselNew 1, hWnew, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hobj_old :
      beamformerSubproblemObj H st_old.Wbar st_old.Γ st_old.Z st_old.sel 1 2 (1 / 2) 1 (1 / 16) =
        269 / 72 := by
    rw [beamformerSubproblemObj_eq_streamwise H st_old.Wbar st_old.Γ st_old.Z hΓ_herm]
    dsimp only [st_old]
    rw [hA]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.sum_univ_two, sel_old, ↓reduceIte, Fin.one_eq_zero_iff, one_mul,
      hf 0, W_old, Γ_old, Z_old]
    simp [Matrix.trace, dotProduct, Matrix.mulVec, Fin.sum_univ_two, map_div₀, map_ofNat]
    norm_num
  have hobj_new :
      beamformerSubproblemObj H st_new.Wbar st_new.Γ st_new.Z st_new.sel 1 2 (1 / 2) 1 (1 / 16) =
        15 / 4 := by
    have hΓnew : st_new.Γ = Γ_old := by dsimp only [st_new]; rw [wmmseTsBeamformerStep_Γ]
    have hZnew : st_new.Z = Z_old := by dsimp only [st_new]; rw [wmmseTsBeamformerStep_Z]
    rw [beamformerSubproblemObj_eq_streamwise H st_new.Wbar st_new.Γ st_new.Z
      (by rw [hΓnew]; exact hΓ_herm)]
    rw [hΓnew, hZnew, hA]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.sum_univ_two, hselNew 0, hselNew 1, hf 0, hf 1, hWnew, Γ_old, Z_old]
    simp [Matrix.trace, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hwmmse_lt :
      wmmseObjective H st_new.Wbar st_new.Γ st_new.Z st_new.sel 1 2 (1 / 2) 1 (1 / 16) <
        wmmseObjective H st_old.Wbar st_old.Γ st_old.Z st_old.sel 1 2 (1 / 2) 1 (1 / 16) := by
    rw [wmmseObjective_eq_sub_beamformerSubproblemObj,
      wmmseObjective_eq_sub_beamformerSubproblemObj]
    have hΓeq : st_new.Γ = st_old.Γ := by dsimp only [st_new]; rw [wmmseTsBeamformerStep_Γ]
    rw [hobj_new, hobj_old, hΓeq]
    norm_num
  exact ⟨hΓ_pd, hfeas_old, hact_new, hpow_new, by linarith, hwmmse_lt⟩

private lemma alg1_witness_stream0_lt {ξ : ℝ} (hξ0 : 0 < ξ) (hξhi : ξ ≤ 19 / 20) :
    -((4 : ℝ) * (2 + 2 * ξ) / (2 + ξ) ^ 2) < -(7 / 12 : ℝ) * Real.log 2 := by
  have hden : 0 < (2 + ξ) ^ 2 := by positivity
  have h1 : 1 < (4 : ℝ) * (2 + 2 * ξ) / (2 + ξ) ^ 2 := by
    rw [lt_div_iff₀ hden, one_mul]
    nlinarith
  have hlog : (7 / 12 : ℝ) * Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  linarith

private lemma alg1_witness_stream1_le_of_le {ξ : ℝ} (hξ0 : 0 < ξ) (hξlo : ξ ≤ 9 / 10) :
    -((1 / 4 : ℝ) * (1 / 5 + 2 * ξ) / (1 / 5 + ξ) ^ 2) < -(7 / 12 : ℝ) * Real.log 2 := by
  have hden : 0 < (1 / 5 + ξ) ^ 2 := by positivity
  have hfrac : (50 / 121 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 5 + 2 * ξ) / (1 / 5 + ξ) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) hden]
    have hfac : 50 * (1 / 5 + ξ) ^ 2 - 121 * ((1 / 4 : ℝ) * (1 / 5 + 2 * ξ)) =
        (ξ - 9 / 10) * (50 * ξ + 9 / 2) := by ring
    have hnonpos : (ξ - 9 / 10) * (50 * ξ + 9 / 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  have hlog : (7 / 12 : ℝ) * Real.log 2 < 50 / 121 := by
    have := Real.log_two_lt_d9
    linarith
  linarith

private lemma alg1_witness_stream1_ge_of_ge {ξ : ℝ} (hξhi : 19 / 20 ≤ ξ) :
    -(7 / 12 : ℝ) * Real.log 2 < -((1 / 4 : ℝ) * (1 / 5 + 2 * ξ) / (1 / 5 + ξ) ^ 2) := by
  have hden : 0 < (1 / 5 + ξ) ^ 2 := by positivity
  have hfrac : (1 / 4 : ℝ) * (1 / 5 + 2 * ξ) / (1 / 5 + ξ) ^ 2 ≤ 210 / 529 := by
    rw [div_le_div_iff₀ hden (by norm_num)]
    have hfac : 529 * ((1 / 4 : ℝ) * (1 / 5 + 2 * ξ)) - 210 * (1 / 5 + ξ) ^ 2 =
        -(ξ - 19 / 20) * (210 * ξ + 19) := by ring
    have hnonpos : -(ξ - 19 / 20) * (210 * ξ + 19) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  have hlog : (210 / 529 : ℝ) < (7 / 12 : ℝ) * Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  linarith

/-- **Algorithm 1 Bisection jump discontinuity and feasibility breakdown after `(23)`–`(25)`
(`L370–410`)**: on `K = 1, M_r = 2, M_t = 4 ≥ M_t^{RF} = 2`, `σ^2 = 1`, `μ = (ln 2)⁻¹`, `β = 1/2`,
`P_{RF} = 1/2`, `P_A = 1/96`, `P_{max} = 1/2`, starting from `(P2)`-feasible `W_old =
diag(1/2, 1/2)` padded with zeros and `sel_old = [1, 1]` (`P = 1/2 = P_{max}`), running
`wmmseTsZStep` `(23)` and `wmmseTsGammaStep` `(25)` yields `st₂` such that:
1. the initial search bracket `[1/2, 2]` satisfies `P(2) ≤ P_{max} ≤ P(1/2)`,
2. `∀ ξ > 0, 1/50 < |P(ξ) - P_{max}|` (Eq. `(29)` has no root `ξ > 0` and Algorithm 1 cannot
   terminate at any `ε_1 ≤ 1/50`), and
3. a 1-step `wmmseTsOuterStepBisection` lands at `ξ = 7/8` with transmit power strictly exceeding
   `P_{max} = 1/2`. -/
theorem erratum_alg1_bisection_jump_no_root :
    let H : Fin 1 → Matrix (Fin 2) (Fin 4) ℂ :=
      fun _ ↦ Matrix.of ![![(2 : ℂ), 0, 0, 0], ![0, 1, 0, 0]]
    let W_old : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of ![![(1 / 2 : ℂ), 0], ![0, (1 / 2 : ℂ)], ![0, 0], ![0, 0]]
    let sel_old : Fin 1 → Fin 2 → Fin 2 := fun _ _ ↦ 1
    let st_old : WmmseTsState 1 2 4 := ⟨W_old, fun _ ↦ 1, fun _ ↦ 0, sel_old⟩
    let μ : ℝ := (Real.log 2)⁻¹
    let st₂ := wmmseTsGammaStep H 1 μ (wmmseTsZStep H 1 st_old)
    let hΓ₂ : ∀ k : Fin 1, (st₂.Γ k).PosSemidef := fun k ↦
      (optimalWeightMatrix_posDef (inv_pos.mpr (Real.log_pos one_lt_two))
        (mseMatrix_posDef H st_old.Wbar st_old.sel zero_lt_one k
          (optimalCombiner H st_old.Wbar st_old.sel 1 k))).posSemidef
    let hA := channelWeightGram_posSemidef H st₂.Z st₂.Γ hΓ₂
    let G : Matrix (Fin 4) (Fin 4) ℂ := hA.isHermitian.eigenvectorUnitary
    let J : Fin 4 → ℝ := hA.isHermitian.eigenvalues
    let x : Fin 1 → Fin 2 → Fin 4 → ℝ :=
      fun k j ↦ evdProjEnergy G (streamMatchedVec H st₂.Z st₂.Γ k j)
    let st_bis := wmmseTsOuterStepBisection H zero_lt_one
      (inv_pos.mpr (Real.log_pos one_lt_two)) (1 / 2) (1 / 2) (1 / 96) (1 / 2) 1 ⟨1 / 2, 2⟩ st_old
    DigitalBeamformerFeasible 2 (1 / 2) st_old.sel st_old.Wbar ∧
      bisectionPowerSum J x (1 / 2) μ (1 / 2) (1 / 96) 2 ≤ 1 / 2 ∧
      (1 / 2 : ℝ) ≤ bisectionPowerSum J x (1 / 2) μ (1 / 2) (1 / 96) (1 / 2) ∧
      (∀ ξ : ℝ, 0 < ξ →
        (1 / 50 : ℝ) < |bisectionPowerSum J x (1 / 2) μ (1 / 2) (1 / 96) ξ - 1 / 2|) ∧
      (1 / 2 : ℝ) <
        totalTransmitPower (fun k ↦ st_bis.Wbar k * binaryDiagMatrix (st_bis.sel k)) := by
  dsimp only
  let H : Fin 1 → Matrix (Fin 2) (Fin 4) ℂ :=
    fun _ ↦ Matrix.of ![![(2 : ℂ), 0, 0, 0], ![0, 1, 0, 0]]
  let W_old : Fin 1 → Matrix (Fin 4) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of ![![(1 / 2 : ℂ), 0], ![0, (1 / 2 : ℂ)], ![0, 0], ![0, 0]]
  let sel_old : Fin 1 → Fin 2 → Fin 2 := fun _ _ ↦ 1
  let st_old : WmmseTsState 1 2 4 := ⟨W_old, fun _ ↦ 1, fun _ ↦ 0, sel_old⟩
  let μ : ℝ := (Real.log 2)⁻¹
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hμ : 0 < μ := inv_pos.mpr hlog2_pos
  let st₂ := wmmseTsGammaStep H 1 μ (wmmseTsZStep H 1 st_old)
  have hT_old : binaryDiagMatrix (sel_old 0) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sel_old]
  have hpow_old : totalTransmitPower (fun k ↦ st_old.Wbar k * binaryDiagMatrix (st_old.sel k)) =
      1 / 2 := by
    rw [totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise]
    simp [st_old, sel_old, W_old, Fin.sum_univ_two, Fin.sum_univ_four]
    norm_num
  have hfeas_old : DigitalBeamformerFeasible 2 (1 / 2) st_old.sel st_old.Wbar := by
    rw [digitalBeamformerFeasible_iff]
    refine ⟨?_, ?_⟩
    · simp [st_old, sel_old, activeStreamCount_def]
    · linarith
  have hHF : H 0 * (W_old 0 * binaryDiagMatrix (sel_old 0)) =
      Matrix.of ![![(1 : ℂ), 0], ![0, 1 / 2]] := by
    rw [hT_old, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, W_old, Matrix.mul_apply, Fin.sum_univ_four]
  have htotInv : (totalCov H (fun l ↦ st_old.Wbar l * binaryDiagMatrix (st_old.sel l)) 1 0)⁻¹ =
      Matrix.of ![![(1 / 2 : ℂ), 0], ![0, 4 / 5]] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [totalCov_def, interferenceNoiseCov_def, userGram_def]
    have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    simp only [herase, Finset.sum_empty, zero_add, Complex.ofReal_one, one_smul]
    change (Matrix.of ![![(1 / 2 : ℂ), 0], ![0, 4 / 5]]) *
        (1 + (H 0 * (W_old 0 * binaryDiagMatrix (sel_old 0))) *
          (H 0 * (W_old 0 * binaryDiagMatrix (sel_old 0)))ᴴ) = 1
    rw [hHF]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat] <;>
      norm_num
  have hZ₂ : st₂.Z 0 = Matrix.of ![![(1 / 2 : ℂ), 0], ![0, 2 / 5]] := by
    change optimalCombiner H st_old.Wbar st_old.sel 1 0 = _
    rw [optimalCombiner_def]
    have hassoc : H 0 * st_old.Wbar 0 * binaryDiagMatrix (st_old.sel 0) =
        H 0 * (W_old 0 * binaryDiagMatrix (sel_old 0)) := by simp [st_old, Matrix.mul_assoc]
    rw [hassoc, htotInv, hHF]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hmse₂ : mseMatrix H st_old.Wbar st_old.sel 1 0 (st₂.Z 0) =
      Matrix.of ![![(1 / 2 : ℂ), 0], ![0, 4 / 5]] := by
    rw [mseMatrix_def, interferenceNoiseCov_def]
    have herase : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
    simp only [herase, Finset.sum_empty, zero_add]
    have hassoc : (st₂.Z 0)ᴴ * H 0 * st_old.Wbar 0 * binaryDiagMatrix (st_old.sel 0) =
        (st₂.Z 0)ᴴ * (H 0 * (W_old 0 * binaryDiagMatrix (sel_old 0))) := by
      simp [st_old, Matrix.mul_assoc]
    rw [hassoc, hZ₂, hHF]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat] <;> norm_num
  have hΓ₂_eq : st₂.Γ 0 = Matrix.of ![![(2 : ℂ), 0], ![0, 5 / 4]] := by
    change optimalWeightMatrix μ
        (mseMatrix H st_old.Wbar st_old.sel 1 0 (optimalCombiner H st_old.Wbar st_old.sel 1 0)) =
      _
    have hZeq : optimalCombiner H st_old.Wbar st_old.sel 1 0 = st₂.Z 0 := rfl
    rw [hZeq, hmse₂, optimalWeightMatrix_def]
    have hμlog : (μ * Real.log 2)⁻¹ = 1 := by
      dsimp only [μ]; rw [inv_mul_cancel₀ hlog2_pos.ne', inv_one]
    have hinv_mse : (Matrix.of ![![(1 / 2 : ℂ), 0], ![0, 4 / 5]])⁻¹ =
        Matrix.of ![![(2 : ℂ), 0], ![0, 5 / 4]] := by
      refine Matrix.inv_eq_left_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hμlog, Complex.ofReal_one, one_smul, hinv_mse]
  have hA_eq : channelWeightGram H st₂.Z st₂.Γ =
      Matrix.diagonal ![(2 : ℂ), (1 / 5 : ℂ), 0, 0] := by
    rw [channelWeightGram_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    rw [hZ₂, hΓ₂_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat]; norm_num
  have hf0 : streamMatchedVec H st₂.Z st₂.Γ 0 0 = ![(2 : ℂ), 0, 0, 0] := by
    ext m; rw [streamMatchedVec_apply, hZ₂, hΓ₂_eq]
    fin_cases m <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
  have hf1 : streamMatchedVec H st₂.Z st₂.Γ 0 1 = ![0, (1 / 2 : ℂ), 0, 0] := by
    ext m; rw [streamMatchedVec_apply, hZ₂, hΓ₂_eq]
    fin_cases m <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num
  have hΓ₂ : ∀ k : Fin 1, (st₂.Γ k).PosSemidef := fun k ↦
    (optimalWeightMatrix_posDef hμ
      (mseMatrix_posDef H st_old.Wbar st_old.sel zero_lt_one k
        (optimalCombiner H st_old.Wbar st_old.sel 1 k))).posSemidef
  have hS_inv : ∀ ξ : ℝ, 0 < ξ →
      (shiftedChannelGram (channelWeightGram H st₂.Z st₂.Γ) ξ)⁻¹ =
        Matrix.diagonal ![(((2 + ξ)⁻¹ : ℝ) : ℂ), (((1 / 5 + ξ)⁻¹ : ℝ) : ℂ),
          ((ξ⁻¹ : ℝ) : ℂ), ((ξ⁻¹ : ℝ) : ℂ)] := by
    intro ξ hξ
    refine Matrix.inv_eq_left_inv ?_
    rw [shiftedChannelGram_def, hA_eq, add_comm ((ξ : ℂ) • 1)]
    have h2 : (2 + ξ : ℝ) ≠ 0 := by linarith
    have h2c : (2 + (ξ : ℂ)) ≠ 0 := by exact_mod_cast h2
    have h5c : (5 : ℂ)⁻¹ + (ξ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_inv, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by linarith : (5 : ℝ)⁻¹ + ξ ≠ 0)
    have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
    have hsmul : (ξ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
        Matrix.diagonal fun _ ↦ (ξ : ℂ) := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hsmul, Matrix.diagonal_add, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i
    · simp [inv_mul_cancel₀ h2c]
    · simp [inv_mul_cancel₀ h5c]
    · simp [inv_mul_cancel₀ hξc]
    · simp [inv_mul_cancel₀ hξc]
  have hw0 : ∀ ξ : ℝ, 0 < ξ →
      optimalStreamBeamformer (channelWeightGram H st₂.Z st₂.Γ)
          (streamMatchedVec H st₂.Z st₂.Γ 0 0) ξ =
        ![((2 / (2 + ξ) : ℝ) : ℂ), 0, 0, 0] := by
    intro ξ hξ
    rw [optimalStreamBeamformer_def, hS_inv ξ hξ, hf0]
    ext m; rw [Matrix.mulVec_diagonal]; fin_cases m <;> simp [div_eq_mul_inv, mul_comm]
  have hw1 : ∀ ξ : ℝ, 0 < ξ →
      optimalStreamBeamformer (channelWeightGram H st₂.Z st₂.Γ)
          (streamMatchedVec H st₂.Z st₂.Γ 0 1) ξ =
        ![0, (((1 / 2) / (1 / 5 + ξ) : ℝ) : ℂ), 0, 0] := by
    intro ξ hξ
    rw [optimalStreamBeamformer_def, hS_inv ξ hξ, hf1]
    ext m; rw [Matrix.mulVec_diagonal]; fin_cases m <;> simp [div_eq_mul_inv, mul_comm]
  have hC0 : ∀ ξ : ℝ, 0 < ξ →
      let w := optimalStreamBeamformer (channelWeightGram H st₂.Z st₂.Γ)
        (streamMatchedVec H st₂.Z st₂.Γ 0 0) ξ
      (star w ⬝ᵥ (channelWeightGram H st₂.Z st₂.Γ *ᵥ w)).re -
          2 * (star w ⬝ᵥ streamMatchedVec H st₂.Z st₂.Γ 0 0).re =
        -(4 * (2 + 2 * ξ) / (2 + ξ) ^ 2) := by
    intro ξ hξ
    dsimp only
    rw [hw0 ξ hξ, hA_eq, hf0]
    have h2 : (2 + ξ : ℝ) ≠ 0 := by linarith
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.diagonal_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.re_ofNat, Complex.ofReal_re, Complex.mul_re, Complex.im_ofNat,
      Complex.ofReal_im]
    field_simp [h2]
    ring
  have hC1 : ∀ ξ : ℝ, 0 < ξ →
      let w := optimalStreamBeamformer (channelWeightGram H st₂.Z st₂.Γ)
        (streamMatchedVec H st₂.Z st₂.Γ 0 1) ξ
      (star w ⬝ᵥ (channelWeightGram H st₂.Z st₂.Γ *ᵥ w)).re -
          2 * (star w ⬝ᵥ streamMatchedVec H st₂.Z st₂.Γ 0 1).re =
        -((1 / 4 : ℝ) * (1 / 5 + 2 * ξ) / (1 / 5 + ξ) ^ 2) := by
    intro ξ hξ
    dsimp only
    rw [hw1 ξ hξ, hA_eq, hf1]
    have h15 : (1 / 5 + ξ : ℝ) ≠ 0 := by linarith
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.diagonal_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, zero_add, zero_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im]
    field_simp [h15]
    ring
  let hA := channelWeightGram_posSemidef H st₂.Z st₂.Γ hΓ₂
  let G : Matrix (Fin 4) (Fin 4) ℂ := hA.isHermitian.eigenvectorUnitary
  let J : Fin 4 → ℝ := hA.isHermitian.eigenvalues
  let x : Fin 1 → Fin 2 → Fin 4 → ℝ :=
    fun k j ↦ evdProjEnergy G (streamMatchedVec H st₂.Z st₂.Γ k j)
  have hP_eq : ∀ ξ : ℝ, 0 < ξ →
      bisectionPowerSum J x (1 / 2) μ (1 / 2) (1 / 96) ξ =
        (((wmmseTsBeamformerStep H μ (1 / 2) (1 / 2) (1 / 96) ξ st₂).sel 0 0 : ℕ) : ℝ) *
            (4 / (2 + ξ) ^ 2) +
          (((wmmseTsBeamformerStep H μ (1 / 2) (1 / 2) (1 / 96) ξ st₂).sel 0 1 : ℕ) : ℝ) *
            ((1 / 4) / (1 / 5 + ξ) ^ 2) := by
    intro ξ hξ
    rw [← totalTransmitPower_wmmseTsBeamformerStep_eq_bisectionPowerSum H st₂ hΓ₂ hξ
        μ (1 / 2) (1 / 2) (1 / 96),
      totalTransmitPower_mul_binaryDiagMatrix_eq_streamwise]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.sum_univ_two]
    have h0n : (∑ m : Fin 4,
        ‖(wmmseTsBeamformerStep H μ (1 / 2) (1 / 2) (1 / 96) ξ st₂).Wbar 0 m 0‖ ^ 2) =
        4 / (2 + ξ) ^ 2 := by
      rw [wmmseTsBeamformerStep_Wbar]
      simp only [Matrix.of_apply, hw0 ξ hξ, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      field_simp [show (2 + ξ : ℝ) ≠ 0 by linarith]
      ring
    have h1n : (∑ m : Fin 4,
        ‖(wmmseTsBeamformerStep H μ (1 / 2) (1 / 2) (1 / 96) ξ st₂).Wbar 0 m 1‖ ^ 2) =
        (1 / 4) / (1 / 5 + ξ) ^ 2 := by
      rw [wmmseTsBeamformerStep_Wbar]
      simp only [Matrix.of_apply, hw1 ξ hξ, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
      field_simp [show (1 / 5 + ξ : ℝ) ≠ 0 by linarith]
      ring
    rw [h0n, h1n]
  have hthresh : ∀ C : ℝ,
      ((1 / 2 : ℝ) * μ * C + (1 - 1 / 2) * (1 / 2 + 2 * (4 : ℝ) * (1 / 96)) < 0) ↔
        C < -(7 / 12 : ℝ) * Real.log 2 := by
    intro C
    have hconst : (1 - (1 / 2 : ℝ)) * (1 / 2 + 2 * (4 : ℝ) * (1 / 96)) =
        ((1 / 2 : ℝ) * μ) * ((7 / 12 : ℝ) * Real.log 2) := by
      dsimp only [μ]
      field_simp [hlog2_pos.ne']
      ring
    have hhalfμ : 0 < (1 / 2 : ℝ) * μ := by positivity
    calc (1 / 2 : ℝ) * μ * C + (1 - 1 / 2) * (1 / 2 + 2 * (4 : ℝ) * (1 / 96)) < 0
        ↔ (1 / 2 : ℝ) * μ * (C + (7 / 12 : ℝ) * Real.log 2) < 0 := by
            rw [hconst, ← mul_add]
      _ ↔ C + (7 / 12 : ℝ) * Real.log 2 < 0 := by
            constructor
            · intro h; nlinarith
            · intro h; exact mul_neg_of_pos_of_neg hhalfμ h
      _ ↔ C < -(7 / 12 : ℝ) * Real.log 2 := by constructor <;> intro h <;> linarith
  have hsel0_one : ∀ {ξ : ℝ}, 0 < ξ → ξ ≤ 19 / 20 →
      (wmmseTsBeamformerStep H μ (1 / 2) (1 / 2) (1 / 96) ξ st₂).sel 0 0 = 1 := by
    intro ξ hξ0 hξhi
    rw [wmmseTsBeamformerStep_sel, hC0 ξ hξ0, optimalStreamSelection_def]
    simp only [Nat.cast_ofNat]
    exact ite_eq_left_iff.mpr fun hnot ↦
      absurd ((hthresh _).mpr (alg1_witness_stream0_lt hξ0 hξhi)) hnot
  have hsel1_one : ∀ {ξ : ℝ}, 0 < ξ → ξ ≤ 9 / 10 →
      (wmmseTsBeamformerStep H μ (1 / 2) (1 / 2) (1 / 96) ξ st₂).sel 0 1 = 1 := by
    intro ξ hξ0 hξlo
    rw [wmmseTsBeamformerStep_sel, hC1 ξ hξ0, optimalStreamSelection_def]
    simp only [Nat.cast_ofNat]
    exact ite_eq_left_iff.mpr fun hnot ↦
      absurd ((hthresh _).mpr (alg1_witness_stream1_le_of_le hξ0 hξlo)) hnot
  have hsel1_zero : ∀ {ξ : ℝ}, 19 / 20 ≤ ξ →
      (wmmseTsBeamformerStep H μ (1 / 2) (1 / 2) (1 / 96) ξ st₂).sel 0 1 = 0 := by
    intro ξ hξhi
    have hξ0 : 0 < ξ := by linarith
    rw [wmmseTsBeamformerStep_sel, hC1 ξ hξ0, optimalStreamSelection_def]
    simp only [Nat.cast_ofNat]
    exact ite_eq_right_iff.mpr fun hlt ↦ by
      have h1 := (hthresh _).mp hlt
      have h2 := alg1_witness_stream1_ge_of_ge hξhi
      linarith
  have hlow_gt : ∀ {ξ : ℝ}, 0 < ξ → ξ ≤ 9 / 10 →
      1 / 2 + 1 / 50 < bisectionPowerSum J x (1 / 2) μ (1 / 2) (1 / 96) ξ := by
    intro ξ hξ0 hξlo
    rw [hP_eq ξ hξ0, hsel0_one hξ0 (by linarith), hsel1_one hξ0 hξlo]
    simp only [Fin.val_one, Nat.cast_one, one_mul]
    have hterm0 : (400 / 841 : ℝ) ≤ 4 / (2 + ξ) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hterm1 : (25 / 121 : ℝ) ≤ (1 / 4) / (1 / 5 + ξ) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  have hhigh_lt : ∀ {ξ : ℝ}, 19 / 20 ≤ ξ →
      bisectionPowerSum J x (1 / 2) μ (1 / 2) (1 / 96) ξ < 1 / 2 - 1 / 50 := by
    intro ξ hξhi
    have hξ0 : 0 < ξ := by linarith
    rw [hP_eq ξ hξ0, hsel1_zero hξhi]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
    have hs0_le : (((wmmseTsBeamformerStep H μ (1 / 2) (1 / 2) (1 / 96) ξ st₂).sel 0 0 : ℕ) : ℝ) ≤
        1 := by
      have hlt : ((wmmseTsBeamformerStep H μ (1 / 2) (1 / 2) (1 / 96) ξ st₂).sel 0 0 : ℕ) < 2 :=
        Fin.isLt _
      have hnat : ((wmmseTsBeamformerStep H μ (1 / 2) (1 / 2) (1 / 96) ξ st₂).sel 0 0 : ℕ) ≤ 1 := by
        omega
      exact_mod_cast hnat
    have hterm0 : 4 / (2 + ξ) ^ 2 ≤ 1600 / 3481 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hp0_nn : 0 ≤ 4 / (2 + ξ) ^ 2 := by positivity
    have hmul : (((wmmseTsBeamformerStep H μ (1 / 2) (1 / 2) (1 / 96) ξ st₂).sel 0 0 : ℕ) : ℝ) *
        (4 / (2 + ξ) ^ 2) ≤ 1 * (4 / (2 + ξ) ^ 2) :=
      mul_le_mul_of_nonneg_right hs0_le hp0_nn
    linarith
  have hgap : ∀ ξ : ℝ, 0 < ξ →
      (1 / 50 : ℝ) < |bisectionPowerSum J x (1 / 2) μ (1 / 2) (1 / 96) ξ - 1 / 2| := by
    intro ξ hξ0
    by_cases h1 : ξ ≤ 9 / 10
    · have hgt := hlow_gt hξ0 h1
      rw [abs_of_pos (by linarith)]
      linarith
    · by_cases h2 : 19 / 20 ≤ ξ
      · have hlt := hhigh_lt h2
        rw [abs_of_neg (by linarith)]
        linarith
      · push Not at h1 h2
        rw [hP_eq ξ hξ0, hsel0_one hξ0 h2.le]
        simp only [Fin.val_one, Nat.cast_one, one_mul]
        generalize hb :
          (wmmseTsBeamformerStep H μ (1 / 2) (1 / 2) (1 / 96) ξ st₂).sel 0 1 = b
        fin_cases b
        · simp only [Nat.cast_zero, zero_mul, add_zero]
          have hterm0 : 4 / (2 + ξ) ^ 2 ≤ 400 / 841 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          rw [abs_of_neg (by linarith)]
          linarith
        · simp only [Nat.cast_one, one_mul]
          have hterm0 : 1600 / 3481 ≤ 4 / (2 + ξ) ^ 2 := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith
          have hterm1 : 100 / 529 ≤ (1 / 4) / (1 / 5 + ξ) ^ 2 := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith
          rw [abs_of_pos (by linarith)]
          linarith
  have hbracket2 : bisectionPowerSum J x (1 / 2) μ (1 / 2) (1 / 96) 2 ≤ 1 / 2 := by
    have := hhigh_lt (show (19 / 20 : ℝ) ≤ 2 by norm_num)
    linarith
  have hbracket12 : (1 / 2 : ℝ) ≤ bisectionPowerSum J x (1 / 2) μ (1 / 2) (1 / 96) (1 / 2) := by
    have := hlow_gt (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) ≤ 9 / 10 by norm_num)
    linarith
  let st_bis := wmmseTsOuterStepBisection H zero_lt_one hμ (1 / 2) (1 / 2) (1 / 96) (1 / 2) 1
    ⟨1 / 2, 2⟩ st_old
  have hbis_gt : (1 / 2 : ℝ) <
      totalTransmitPower (fun k ↦ st_bis.Wbar k * binaryDiagMatrix (st_bis.sel k)) := by
    have hmid1 : (⟨1 / 2, 2⟩ : BisectionState).midpoint = 5 / 4 := by
      rw [BisectionState.midpoint_def]; norm_num
    have hP54 : bisectionPowerSum J x (1 / 2) μ (1 / 2) (1 / 96) (5 / 4) < 1 / 2 := by
      have := hhigh_lt (show (19 / 20 : ℝ) ≤ 5 / 4 by norm_num)
      linarith
    have hrun : (runBisection J x (1 / 2) μ (1 / 2) (1 / 96) (1 / 2) 1 ⟨1 / 2, 2⟩).midpoint =
        7 / 8 := by
      rw [runBisection_succ, runBisection_zero, bisectionStep_def, hmid1]
      have hnot : ¬ (1 / 2 : ℝ) ≤ bisectionPowerSum J x (1 / 2) μ (1 / 2) (1 / 96) (5 / 4) := by
        linarith
      simp only [hnot, ↓reduceIte, BisectionState.midpoint_def]
      norm_num
    have hbis_eq : st_bis = wmmseTsBeamformerStep H μ (1 / 2) (1 / 2) (1 / 96) (7 / 8) st₂ := by
      dsimp only [st_bis]
      rw [wmmseTsOuterStepBisection_eq_beamformerStep]
      change wmmseTsBeamformerStep H μ (1 / 2) (1 / 2) (1 / 96)
        (runBisection J x (1 / 2) μ (1 / 2) (1 / 96) (1 / 2) 1 ⟨1 / 2, 2⟩).midpoint st₂ = _
      rw [hrun]
    rw [hbis_eq, totalTransmitPower_wmmseTsBeamformerStep_eq_bisectionPowerSum H st₂ hΓ₂
      (show (0 : ℝ) < 7 / 8 by norm_num) μ (1 / 2) (1 / 2) (1 / 96)]
    have h78 := hlow_gt (show (0 : ℝ) < 7 / 8 by norm_num) (show (7 / 8 : ℝ) ≤ 9 / 10 by norm_num)
    linarith
  exact ⟨hfeas_old, hbracket2, hbracket12, hgap, hbis_gt⟩

end Papers.arxiv_2312_15757
