module

/- Source paper attribution (adapted work):
   Authors: Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala.
   Title: An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
     Distribution Networks.
   Source: arXiv:2303.08164 (v1, 2023-03-14; https://arxiv.org/abs/2303.08164).
   Copyright © 2023 Alejandro D. Domínguez-García, Madi Zholbaryssov, Temitope Amuda, and
     Olaoluwapo Ajala (rights retained by the authors).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Notice: The source work is provided without warranty (see CC BY 4.0 Section 5). These
     Lean 4 formalization modules and accompanying documentation are an AI-generated adapted
     work derived from the source preprint. This adaptation does not imply endorsement by the
     authors or licensors. -/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2303_08164.ProblemFormulation
public import Papers.arxiv_2303_08164.StepErrorDecomposition
public import Papers.arxiv_2303_08164.WlsEstimator

/-!
# Compiled-Source Counterexamples for Boundary Shrunk-Box Projection and Proposition 2

Machine-checked counterexamples to two deterministic statement discrepancies in Proposition 1
(`eqs (39) and (45)`) and Proposition 2 (`lines 707–739, eq (48)`) of Domínguez-García,
Zholbaryssov, Amuda, and Ajala (`arXiv:2303.08164v1`):

1. **Boundary shrunk-box projection inequality (`eqs (39) and (45)`)**:
   `Papers.arxiv_2303_08164.exists_prop1_boundary_projection_ineq_counterexample`
   (`\label{main_ineq1}` line 496, `\label{main_ineq3}` line 534).
2. **Proposition 2 cost error bound (`\label{prop_result}`, `eq (48)`, line 715)**:
   `Papers.arxiv_2303_08164.exists_prop2_cost_bound_counterexample`
   (`\label{excitation_loss}` eq (47), `\label{prop_result}` eq (48)).

## Main declarations

- `Papers.arxiv_2303_08164.exists_prop1_boundary_projection_ineq_counterexample`
- `Papers.arxiv_2303_08164.exists_prop2_cost_bound_counterexample`

## Source correspondence

Anchored to `ACC_2023_Extended_Voltage_control.tex` (`v1`):
Section VI (`\label{prop:convergence_results}`, lines 465–537; `eqs (39) and (45)`,
`\label{main_ineq1}` line 496, `\label{main_ineq3}` line 534) and Proposition 2
(lines 707–739, `\label{excitation_loss}` eq (47), `\label{prop_result}` eq (48) at line 715).

## Formalization notes

- **Boundary shrunk-box non-expansiveness**: `eqs (39) and (45)` (`\label{main_ineq1}` line 496,
  `\label{main_ineq3}` line 534) fail at outer-box boundary points `q^*` because shrinking
  `[l, u]` to `[l + \eta_{\mathrm{lo}}, u - \eta_{\mathrm{hi}}]` pushes the projected iterate
  away from `q^*`.
- **Time-index shift in Proposition 2**: lines 728 and 737 (`\label{grad_ineq3}`, eq (52))
  identify `\Delta q_T` with `-\gamma_T(g_T + \zeta_T)` instead of
  `-\gamma_T(g_{T-1} + \zeta_{T-1})`, allowing a single large step from `q_0` to `q_1` to
  violate the stated steady-state cost bound at `T = 1`.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2303_08164

/-! ### 1. Boundary Shrunk-Box Non-Expansiveness Inequality Counterexample -/

section Prop1BoundaryProjectionIneq

/-- **Boundary shrunk-box non-expansiveness counterexample**: on a 1-bus, 1-DER quadratic model
with `l = !₂[-1]`, `u = !₂[1]`, `vStar = !₂[2]`, `q = !₂[1 - 1 / 10]`, `qStar = !₂[1]`,
`γ = 1 / 100`, `a₂ = 99 / 100`, `ηLo = !₂[1 / 1000]`, and `ηHi = !₂[98 / 1000]`, both `ηLo` and
`ηHi` lie strictly inside `(0, a₂ |Δq_lo|)` and `(0, a₂ |Δq_hi|)` (Modification M2), yet
shrunk-box projection strictly increases the squared distance to `qStar` relative to both the
unprojected step (refuting eq (39), `\label{main_ineq1}` line 496) and the conditional Lyapunov
bound with `L = 1` (refuting eq (45), `\label{main_ineq3}` line 534). -/
theorem exists_prop1_boundary_projection_ineq_counterexample :
    ∃ (Sφ : Matrix (Fin 1) (Fin 1) ℝ) (μc vStar l u q qStar ηLo ηHi : EuclideanSpace ℝ (Fin 1))
      (γ a₂ L : ℝ),
      (∀ i, 0 < vStar i) ∧
      q ∈ reactivePowerBox l u ∧ qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u ∧
      0 < γ ∧ 0 < a₂ ∧ a₂ < 1 ∧ 0 < L ∧
      (∀ i, 0 < ηLo i ∧ ηLo i < a₂ * |l i - q i|) ∧
      (∀ i, 0 < ηHi i ∧ ηHi i < a₂ * |u i - q i|) ∧
      (∀ φ₁ φ₂, ‖voltageRegGrad Sφ μc vStar φ₁ - voltageRegGrad Sφ μc vStar φ₂‖ ≤
        L * ‖φ₁ - φ₂‖) ∧
      onlineFeedbackNext true γ 0 Sφ
        (vStar - linearVoltageMap Sφ (0 : Matrix (Fin 1) (Fin 1) ℝ) μc q
          (0 : EuclideanSpace ℝ (Fin 1))) 0 q l u ηLo ηHi 0 0 =
        boxClamp (l + ηLo) (u - ηHi) (q - γ • voltageRegGrad Sφ μc vStar q) ∧
      ‖q - qStar - γ • voltageRegGrad Sφ μc vStar q‖ ^ 2 <
        ‖boxClamp (l + ηLo) (u - ηHi) (q - γ • voltageRegGrad Sφ μc vStar q) - qStar‖ ^ 2 ∧
      (1 + 2 * L ^ 2 * γ ^ 2) * ‖q - qStar‖ ^ 2 -
          2 * γ * (voltageRegMeanObj Sφ μc vStar q - voltageRegMeanObj Sφ μc vStar qStar) +
          2 * γ ^ 2 * ‖voltageRegGrad Sφ μc vStar qStar‖ ^ 2 <
        ‖boxClamp (l + ηLo) (u - ηHi) (q - γ • voltageRegGrad Sφ μc vStar q) - qStar‖ ^ 2 := by
  let Sφ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let μc : EuclideanSpace ℝ (Fin 1) := 0
  let vStar : EuclideanSpace ℝ (Fin 1) := !₂[2]
  let l : EuclideanSpace ℝ (Fin 1) := !₂[-1]
  let u : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let q : EuclideanSpace ℝ (Fin 1) := !₂[1 - 1 / 10]
  let qStar : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let ηLo : EuclideanSpace ℝ (Fin 1) := !₂[1 / 1000]
  let ηHi : EuclideanSpace ℝ (Fin 1) := !₂[98 / 1000]
  let γ : ℝ := 1 / 100
  let a₂ : ℝ := 99 / 100
  let L : ℝ := 1
  have hgrad_q : voltageRegGrad Sφ μc vStar q = !₂[-11 / 10] := by
    ext i; fin_cases i
    simp [voltageRegGrad_apply, Sφ, μc, vStar, q, Matrix.transpose_one, Matrix.toEuclideanLin]
    norm_num
  have hgrad_qStar : voltageRegGrad Sφ μc vStar qStar = !₂[-1] := by
    ext i; fin_cases i
    simp [voltageRegGrad_apply, Sφ, μc, vStar, qStar, Matrix.transpose_one, Matrix.toEuclideanLin]
    norm_num
  have hclamp : boxClamp (l + ηLo) (u - ηHi) (q - γ • voltageRegGrad Sφ μc vStar q) =
      !₂[902 / 1000] := by
    ext i; fin_cases i
    simp only [boxClamp_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      hgrad_q, l, u, q, ηLo, ηHi, γ]
    norm_num
  refine ⟨Sφ, μc, vStar, l, u, q, qStar, ηLo, ηHi, γ, a₂, L,
    fun i ↦ by fin_cases i; simp [vStar],
    by rw [mem_reactivePowerBox_iff]; intro i; fin_cases i; norm_num [l, u, q],
    ⟨by rw [mem_reactivePowerBox_iff]; intro i; fin_cases i; norm_num [l, u, qStar],
      fun φ hφ ↦ by
        have hφ0 := (mem_reactivePowerBox_iff.mp hφ) 0
        have hle : (1 : ℝ) ≤ 2 - φ 0 := by linarith [show φ 0 ≤ 1 by simpa [u] using hφ0.2]
        simp only [voltageRegMeanObj_apply, EuclideanSpace.real_norm_sq_eq, Finset.univ_unique,
          Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, PiLp.sub_apply, Sφ, μc, vStar,
          qStar, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.one_mulVec, add_zero,
          Matrix.cons_val_zero]
        nlinarith⟩,
    by norm_num, by norm_num, by norm_num, by norm_num,
    fun i ↦ by fin_cases i; dsimp only [ηLo, l, q, a₂, Matrix.cons_val_zero, Fin.isValue]; norm_num,
    fun i ↦ by fin_cases i; dsimp only [ηHi, u, q, a₂, Matrix.cons_val_zero, Fin.isValue]; norm_num,
    fun φ₁ φ₂ ↦ by
      have heq : voltageRegGrad Sφ μc vStar φ₁ - voltageRegGrad Sφ μc vStar φ₂ = φ₁ - φ₂ := by
        ext i; fin_cases i; simp [voltageRegGrad_apply, Sφ, μc, Matrix.transpose_one,
          Matrix.toEuclideanLin]
      rw [heq, one_mul],
    by
      have h := onlineFeedbackNext_true_eq_boxClamp_grad_add_error γ Sφ Sφ
        (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 q l u ηLo ηHi 0 μc 0 vStar
        (linearVoltageMap Sφ (0 : Matrix (Fin 1) (Fin 1) ℝ) μc q (0 : EuclideanSpace ℝ (Fin 1)))
        0 0 (by simp [linearVoltageMap_apply])
      have herr : feedbackStepError Sφ Sφ (0 : Matrix (Fin 1) (Fin 1) ℝ)
          (0 : EuclideanSpace ℝ (Fin 1)) 0 vStar
          (linearVoltageMap Sφ (0 : Matrix (Fin 1) (Fin 1) ℝ) μc q (0 : EuclideanSpace ℝ (Fin 1)))
          0 0 = 0 := by simp
      rwa [herr, add_zero] at h,
    by
      rw [hclamp, hgrad_q]
      simp only [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
        Fin.isValue, Finset.sum_singleton, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, q, qStar,
        γ, Matrix.cons_val_zero]
      norm_num,
    by
      rw [hclamp, hgrad_qStar]
      simp only [EuclideanSpace.real_norm_sq_eq, voltageRegMeanObj_apply, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, PiLp.sub_apply, Sφ, μc, vStar, q,
        qStar, γ, L, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.one_mulVec, add_zero,
        Matrix.cons_val_zero]
      norm_num⟩

end Prop1BoundaryProjectionIneq

/-! ### 2. Proposition 2 Cost Error Bound Counterexample -/

section Prop2CostBound

/-- **Proposition 2 cost-error bound counterexample**: on a 1-bus, 1-DER linear model with
`Sφ = 100`, `Sw = 1`, `μc = !₂[1]`, `vStar = !₂[1]`, `l = !₂[-1]`, `u = !₂[1]`, `q₀ = 0`,
`γ₁ = 1 / 2`, `ξ₀ = !₂[-1 / 100]`, exact sensitivity `Shat = Sφ`, and `ηLo = ηHi = !₂[1 / 10]`
(strictly satisfying the Modification M2 open-interval bounds at both `q₀` and `q₁` with
`a₂ = 1 / 2`), `q₁ = !₂[1 / 2]` lies strictly inside the shrunk box, the weighted Gram matrix is
bounded by `α I` (`α = 26 / 100`), the full step-perturbation sequence `ζ : ℕ → EuclideanSpace ℝ
(Fin 1)` satisfies `ζ 0 = feedbackStepError Sφ Sφ Sw ξ₀ 0 vStar (linearVoltageMap Sφ Sw μc q₀ ξ₀)
0 0` and `∀ l, ‖ζ l‖ ≤ B` with `B = 1`, and `qStar = 0` is optimal, yet
`voltageRegMeanObj Sφ μc vStar q₁ - voltageRegMeanObj Sφ μc vStar qStar` strictly exceeds both
`(u 0 - l 0) * ((√(1 * α) + B) / γ₁)` and `‖u - l‖ * ((√(1 * α) + B) / γ₁)`. -/
theorem exists_prop2_cost_bound_counterexample :
    ∃ (Sφ Sw : Matrix (Fin 1) (Fin 1) ℝ)
      (μc vStar l u q₀ q₁ qStar ξ₀ ηLo ηHi : EuclideanSpace ℝ (Fin 1))
      (ζ : ℕ → EuclideanSpace ℝ (Fin 1))
      (γ₁ B lam α a₂ : ℝ),
      0 < γ₁ ∧ γ₁ ≤ 1 ∧ 0 < lam ∧ lam < 1 ∧ 0 < a₂ ∧ a₂ < 1 ∧ 0 < α ∧ 0 < B ∧
      q₀ ∈ reactivePowerBox l u ∧
      (∀ i, 0 < vStar i) ∧
      linearVoltageMap Sφ Sw μc q₀ 0 = vStar ∧
      (∀ i, 0 < ηLo i ∧ ηLo i < a₂ * |l i - q₀ i|) ∧
      (∀ i, 0 < ηHi i ∧ ηHi i < a₂ * |u i - q₀ i|) ∧
      (∀ i, 0 < ηLo i ∧ ηLo i < a₂ * |l i - q₁ i|) ∧
      (∀ i, 0 < ηHi i ∧ ηHi i < a₂ * |u i - q₁ i|) ∧
      q₁ = onlineFeedbackNext true γ₁ 0 Sφ (vStar - linearVoltageMap Sφ Sw μc q₀ ξ₀) 0
        q₀ l u ηLo ηHi 0 0 ∧
      (α • (1 : Matrix (Fin 1) (Fin 1) ℝ) - wlsGram lam (fun _ ↦ (q₁ - q₀).ofLp) 1).PosDef ∧
      l 0 + ηLo 0 < q₁ 0 ∧ q₁ 0 < u 0 - ηHi 0 ∧
      ζ 0 = feedbackStepError Sφ Sφ Sw ξ₀ 0 vStar (linearVoltageMap Sφ Sw μc q₀ ξ₀) 0 0 ∧
      (∀ l, ‖ζ l‖ ≤ B) ∧
      ‖feedbackStepError Sφ Sφ Sw ξ₀ 0 vStar (linearVoltageMap Sφ Sw μc q₀ ξ₀) 0 0‖ ≤ B ∧
      qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u ∧
      (u 0 - l 0) * ((Real.sqrt (1 * α) + B) / γ₁) <
        voltageRegMeanObj Sφ μc vStar q₁ - voltageRegMeanObj Sφ μc vStar qStar ∧
      ‖u - l‖ * ((Real.sqrt (1 * α) + B) / γ₁) <
        voltageRegMeanObj Sφ μc vStar q₁ - voltageRegMeanObj Sφ μc vStar qStar := by
  let Sφ : Matrix (Fin 1) (Fin 1) ℝ := 100
  let Sw : Matrix (Fin 1) (Fin 1) ℝ := 1
  let μc : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let vStar : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let l : EuclideanSpace ℝ (Fin 1) := !₂[-1]
  let u : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let q₀ : EuclideanSpace ℝ (Fin 1) := 0
  let q₁ : EuclideanSpace ℝ (Fin 1) := !₂[1 / 2]
  let qStar : EuclideanSpace ℝ (Fin 1) := 0
  let ξ₀ : EuclideanSpace ℝ (Fin 1) := !₂[-1 / 100]
  let ηLo : EuclideanSpace ℝ (Fin 1) := !₂[1 / 10]
  let ηHi : EuclideanSpace ℝ (Fin 1) := !₂[1 / 10]
  let ζ : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦
    if k = 0 then feedbackStepError Sφ Sφ Sw ξ₀ 0 vStar (linearVoltageMap Sφ Sw μc q₀ ξ₀) 0 0
    else 0
  let γ₁ : ℝ := 1 / 2
  let B : ℝ := 1
  let lam : ℝ := 1 / 2
  let α : ℝ := 26 / 100
  let a₂ : ℝ := 1 / 2
  have hq₀_box : q₀ ∈ reactivePowerBox l u := by
    rw [mem_reactivePowerBox_iff]; intro i; fin_cases i; norm_num [l, u, q₀]
  have hζ₀_norm :
      ‖feedbackStepError Sφ Sφ Sw ξ₀ 0 vStar (linearVoltageMap Sφ Sw μc q₀ ξ₀) 0 0‖ ≤ B := by
    have heq : feedbackStepError Sφ Sφ Sw ξ₀ 0 vStar (linearVoltageMap Sφ Sw μc q₀ ξ₀) 0 0 =
        !₂[-1] := by
      ext i; fin_cases i; simp [Sφ, Sw, ξ₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      norm_num
    rw [heq]; refine le_of_sq_le_sq ?_ (by norm_num [B])
    simp only [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, Matrix.cons_val_zero, B]; norm_num
  have hζ_norm : ∀ k, ‖ζ k‖ ≤ B := by
    intro k
    dsimp only [ζ]
    split_ifs
    · exact hζ₀_norm
    · norm_num [B]
  have hbound1 : (u 0 - l 0) * ((Real.sqrt (1 * α) + B) / γ₁) <
      voltageRegMeanObj Sφ μc vStar q₁ - voltageRegMeanObj Sφ μc vStar qStar := by
    have hobj_diff : voltageRegMeanObj Sφ μc vStar q₁ - voltageRegMeanObj Sφ μc vStar qStar =
        1250 := by
      simp only [voltageRegMeanObj_apply, EuclideanSpace.real_norm_sq_eq, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, PiLp.sub_apply, PiLp.add_apply,
        Sφ, μc, vStar, q₁, qStar, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Matrix.ofNat_apply, PiLp.zero_apply, map_zero, Matrix.cons_val_zero]
      norm_num
    rw [hobj_diff, show u 0 - l 0 = 2 by norm_num [u, l], show γ₁ = 1 / 2 from rfl,
      show B = 1 from rfl, show (2 : ℝ) * ((Real.sqrt (1 * α) + 1) / (1 / 2)) =
        4 * Real.sqrt (1 * α) + 4 by ring]
    linarith [show Real.sqrt (1 * α) < 1 by rw [Real.sqrt_lt' (by norm_num)]; norm_num [α]]
  refine ⟨Sφ, Sw, μc, vStar, l, u, q₀, q₁, qStar, ξ₀, ηLo, ηHi, ζ, γ₁, B, lam, α, a₂,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hq₀_box, fun i ↦ by fin_cases i; simp [vStar],
    by simp [linearVoltageMap_apply, Sφ, Sw, μc, vStar, q₀],
    fun i ↦ by fin_cases i; norm_num [ηLo, l, q₀, a₂],
    fun i ↦ by fin_cases i; norm_num [ηHi, u, q₀, a₂],
    fun i ↦ by fin_cases i; norm_num [ηLo, l, q₁, a₂],
    fun i ↦ by fin_cases i; norm_num [ηHi, u, q₁, a₂],
    by
      ext i; fin_cases i
      simp only [onlineFeedbackNext_true, modifiedStepTilde_eq_sub, zero_smul, add_zero,
        boxClamp_apply, linearVoltageMap_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, Sφ, Sw, μc, vStar, q₀, q₁, ξ₀, l, u, ηLo, ηHi, γ₁,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Matrix.transpose_apply,
        Matrix.ofNat_apply, Matrix.one_apply_eq, PiLp.zero_apply, Matrix.cons_val_zero]; norm_num,
    by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x hx ↦ ?_⟩
      have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
      have hcalc : star x ⬝ᵥ ((α • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
          wlsGram lam (fun _ ↦ (q₁ - q₀).ofLp) 1) *ᵥ x) = (1 / 100 : ℝ) * x 0 ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
          Fin.isValue, Finset.sum_singleton, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_eq, wlsGram_apply, Finset.Icc_self, Nat.sub_self, pow_zero, one_mul,
          q₁, q₀, sub_zero, Matrix.cons_val_zero, smul_eq_mul, α]; norm_num; ring
      rw [hcalc]; positivity,
    by norm_num [l, ηLo, q₁], by norm_num [u, ηHi, q₁],
    rfl, hζ_norm, hζ₀_norm,
    ⟨hq₀_box, fun φ _ ↦ by
      have h0 : voltageRegMeanObj Sφ μc vStar qStar = 0 := by
        simp [voltageRegMeanObj_apply, qStar, Sφ, μc, vStar]
      rw [h0, voltageRegMeanObj_apply]; positivity⟩,
    hbound1,
    by
      have hnorm : ‖u - l‖ = 2 := by
        refine le_antisymm (le_of_sq_le_sq ?_ (by norm_num)) (le_of_sq_le_sq ?_ (norm_nonneg _))
        · simp [EuclideanSpace.real_norm_sq_eq, u, l]; norm_num
        · simp [EuclideanSpace.real_norm_sq_eq, u, l]; norm_num
      rwa [hnorm, ← show u 0 - l 0 = 2 by norm_num [u, l]]⟩

end Prop2CostBound

end Papers.arxiv_2303_08164

end
