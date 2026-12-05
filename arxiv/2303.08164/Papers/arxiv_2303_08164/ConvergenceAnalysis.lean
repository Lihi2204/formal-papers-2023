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

public import Papers.arxiv_2303_08164.ConvergenceHelpers

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Convergence Analysis of the Online Feedback Optimization Controller

Formalization of the positive repaired Proposition 1 almost-sure convergence results from Section VI
(`\label{sec:stabilityAnalysis}`, lines 406–540) of Domínguez-García, Zholbaryssov, Amuda, and
Ajala, *An Online Feedback Optimization Approach to Voltage Regulation in Inverter-Based Power
Distribution Networks* (`arXiv:2303.08164v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Box feasibility**: `Papers.arxiv_2303_08164.prop1_q_mem_reactivePowerBox` for all iterates
   of `Papers.arxiv_2303_08164.onlineFeedbackNext` under constant box constraints and
   Modifications M2–M3.
2. **Repaired Proposition 1 (Almost-sure convergence to `optimalSetpointSet`)**:
   - `Papers.arxiv_2303_08164.prop1_ae_tendsto_optimalSetpointSet`: almost-sure convergence of
     `Papers.arxiv_2303_08164.onlineFeedbackNext` iterates to
     `Papers.arxiv_2303_08164.optimalSetpointSet` under the affine voltage model, constant box
     constraints, Robbins–Monro step sizes, conditional zero-mean bounded-variance disturbances
     given a pre-measurement filtration, conditionally unbiased and conditionally
     mean-square-bounded sensitivity estimates given a post-measurement filtration, Modification M2
     shrink bounds (`a₂ < 1`), and summable step-weighted null-space excitation second moments.
   - `Papers.arxiv_2303_08164.prop1_ae_tendsto_optimalSetpointSet_of_uniform_nullspace_var`:
     specialization under a uniform second-moment bound on null-space excitation.
   - `Papers.arxiv_2303_08164.prop1_ae_tendsto_optimalSetpointSet_stochastic`: identification of
     the limit with an optimal setpoint of the stochastic optimization problem (7).
   - `Papers.arxiv_2303_08164.prop1_ae_tendsto_optimalSetpointSet_internal`: companion theorem
     for the internal-projection controller form in eq (38) (line 488).

## Main declarations

- `Papers.arxiv_2303_08164.prop1_q_mem_reactivePowerBox`
- `Papers.arxiv_2303_08164.prop1_ae_tendsto_optimalSetpointSet`
- `Papers.arxiv_2303_08164.prop1_ae_tendsto_optimalSetpointSet_of_uniform_nullspace_var`
- `Papers.arxiv_2303_08164.prop1_ae_tendsto_optimalSetpointSet_stochastic`
- `Papers.arxiv_2303_08164.prop1_ae_tendsto_optimalSetpointSet_internal`

## Source correspondence

Anchored to `ACC_2023_Extended_Voltage_control.tex` (`v1`):

- Section VI (`\label{sec:stabilityAnalysis}`, lines 406–540):
  - Proposition 1 (`\label{prop:convergence_results}`, lines 465–540):
    `Papers.arxiv_2303_08164.prop1_q_mem_reactivePowerBox`,
    `Papers.arxiv_2303_08164.prop1_ae_tendsto_optimalSetpointSet`,
    `Papers.arxiv_2303_08164.prop1_ae_tendsto_optimalSetpointSet_of_uniform_nullspace_var`,
    `Papers.arxiv_2303_08164.prop1_ae_tendsto_optimalSetpointSet_stochastic`,
    `Papers.arxiv_2303_08164.prop1_ae_tendsto_optimalSetpointSet_internal`.

## Formalization notes

- **Repaired Proposition 1**: Replaces condition (a)'s zero-mean nonlinear remainder with
  `η_k = 0`, strengthens the sensitivity-estimator MSE assumption to the conditional bound
  `μ[‖Shat_k - Sφ‖^2 | ℱ_k] ≤ σφ`, pairs the post-measurement filtration `ℱ_k` with the
  pre-measurement filtration `𝒢_k ≤ ℱ_k` so `μ[ξ_k | 𝒢_k] = 0`, adds summability of
  `γ_{k+1}^2 E[‖1_{¬pe} α_{k+1} ν_{k+1}‖^2]`, and replaces boundary-invalid shrunk-box
  non-expansiveness with `Papers.arxiv_2303_08164.norm_boxClamp_sub_sq_le_of_shrunk`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2303_08164

/-! ### Proposition 1: Box Feasibility and Almost-Sure Convergence -/

section Proposition1

variable {n m d : ℕ}

/-- Inductive box feasibility of the online feedback optimization controller
`onlineFeedbackNext` under constant box constraints `reactivePowerBox l u` and shrunk-box
null-space perturbation bounds. -/
theorem prop1_q_mem_reactivePowerBox {Ω : Type*} (γ : ℕ → ℝ)
    (Shat : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ)
    (vStar : EuclideanSpace ℝ (Fin n)) (v : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (q ηLo ηHi ν : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (l u : EuclideanSpace ℝ (Fin m))
    (pe : ℕ → Ω → Bool) (α b : ℕ → Ω → ℝ) {a₂ : ℝ} (ha₂ : a₂ < 1)
    (hq₀ : ∀ ω, q 0 ω ∈ reactivePowerBox l u)
    (hηLo : ∀ k ω i, 0 ≤ ηLo (k + 1) ω i ∧ ηLo (k + 1) ω i ≤ a₂ * |l i - q k ω i|)
    (hηHi : ∀ k ω i, 0 ≤ ηHi (k + 1) ω i ∧ ηHi (k + 1) ω i ≤ a₂ * |u i - q k ω i|)
    (hM3 : ∀ k ω, pe (k + 1) ω = false → 0 ≤ b (k + 1) ω ∧ |α (k + 1) ω| ≤ b (k + 1) ω ∧
      modifiedStepTilde (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
        (ηLo (k + 1) ω) (ηHi (k + 1) ω) + (γ (k + 1) * b (k + 1) ω) • ν (k + 1) ω ∈
          reactivePowerBox (l - q k ω) (u - q k ω) ∧
      modifiedStepTilde (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
        (ηLo (k + 1) ω) (ηHi (k + 1) ω) - (γ (k + 1) * b (k + 1) ω) • ν (k + 1) ω ∈
          reactivePowerBox (l - q k ω) (u - q k ω))
    (hq_succ : ∀ k ω, q (k + 1) ω =
      onlineFeedbackNext (pe (k + 1) ω) (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
        (ηLo (k + 1) ω) (ηHi (k + 1) ω) (α (k + 1) ω) (ν (k + 1) ω)) :
    ∀ k ω, q k ω ∈ reactivePowerBox l u := by
  intro k
  induction k with
  | zero => exact hq₀
  | succ k ih =>
    intro ω
    rw [hq_succ k ω]
    exact onlineFeedbackNext_mem_box _ _ _ _ _ _ (ih ω) ha₂ (hηLo k ω) (hηHi k ω) (hM3 k ω)

/-- Almost-sure convergence of `onlineFeedbackNext` iterates to `optimalSetpointSet` under the
affine voltage-response model `linearVoltageMap`, constant box constraints, Robbins–Monro step
sizes, conditionally zero-mean bounded-variance disturbances given a pre-measurement filtration,
conditionally unbiased bounded-MSE sensitivity estimates given a post-measurement filtration,
shrunk-box parameters `a₂ < 1`, and summable step-weighted null-space excitation second moments. -/
theorem prop1_ae_tendsto_optimalSetpointSet {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Sφ : Matrix (Fin n) (Fin m) ℝ) (Sw : Matrix (Fin n) (Fin d) ℝ)
    (μc vStar : EuclideanSpace ℝ (Fin n)) (l u : EuclideanSpace ℝ (Fin m))
    {σ σφ a₂ : ℝ} (γ : ℕ → ℝ) (𝒢 ℱ : Filtration ℕ mΩ)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (v : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (q ηLo ηHi ν : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (Shat : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ) (pe : ℕ → Ω → Bool) (α b : ℕ → Ω → ℝ)
    (h𝒢ℱ : ∀ k, 𝒢 k ≤ ℱ k)
    (hγ : IsRobbinsMonroStepSize (fun k ↦ γ (k + 1)))
    (hq₀ : ∀ ω, q 0 ω ∈ reactivePowerBox l u)
    (hq_adp : StronglyAdapted 𝒢 q) (hv_adp : StronglyAdapted ℱ v)
    (hv_eq : ∀ k ω, v k ω = linearVoltageMap Sφ Sw μc (q k ω) (ξ k ω))
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    (hξ_sq_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ)
    (hξ_mean : ∀ k, μ[ξ k | 𝒢 k] =ᵐ[μ] 0)
    (hξ_var : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ σ)
    (hShat_int : ∀ k, Integrable (fun ω ↦ Shat k ω - Sφ) μ)
    (hShat_sq_int : ∀ k, Integrable (fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2) μ)
    (hShat_mean : ∀ k, μ[Shat k | ℱ k] =ᵐ[μ] fun _ ↦ Sφ)
    (hShat_cond_var : ∀ k, μ[fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σφ)
    (ha₂ : a₂ < 1)
    (hηLo : ∀ k ω i, 0 ≤ ηLo (k + 1) ω i ∧ ηLo (k + 1) ω i ≤ a₂ * |l i - q k ω i|)
    (hηHi : ∀ k ω i, 0 ≤ ηHi (k + 1) ω i ∧ ηHi (k + 1) ω i ≤ a₂ * |u i - q k ω i|)
    (hM3 : ∀ k ω, pe (k + 1) ω = false → 0 ≤ b (k + 1) ω ∧ |α (k + 1) ω| ≤ b (k + 1) ω ∧
      modifiedStepTilde (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
        (ηLo (k + 1) ω) (ηHi (k + 1) ω) + (γ (k + 1) * b (k + 1) ω) • ν (k + 1) ω ∈
          reactivePowerBox (l - q k ω) (u - q k ω) ∧
      modifiedStepTilde (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
        (ηLo (k + 1) ω) (ηHi (k + 1) ω) - (γ (k + 1) * b (k + 1) ω) • ν (k + 1) ω ∈
          reactivePowerBox (l - q k ω) (u - q k ω))
    (hu_int : ∀ k, Integrable (fun ω ↦ if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
      else α (k + 1) ω • ν (k + 1) ω) μ)
    (hu_sq_int : ∀ k, Integrable (fun ω ↦ ‖if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
      else α (k + 1) ω • ν (k + 1) ω‖ ^ 2) μ)
    (hu_mean : ∀ k, μ[fun ω ↦ if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
      else α (k + 1) ω • ν (k + 1) ω | 𝒢 k] =ᵐ[μ] 0)
    (hu_sum : Summable (fun k ↦ γ (k + 1) ^ 2 *
      ∫ ω, ‖if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
        else α (k + 1) ω • ν (k + 1) ω‖ ^ 2 ∂μ))
    (hq_succ : ∀ k ω, q (k + 1) ω =
      onlineFeedbackNext (pe (k + 1) ω) (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
        (ηLo (k + 1) ω) (ηHi (k + 1) ω) (α (k + 1) ω) (ν (k + 1) ω)) :
    ∀ᵐ ω ∂μ, ∃ qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u,
      Tendsto (fun k ↦ q k ω) atTop (𝓝 qStar) := by
  have hq_box : ∀ k ω, q k ω ∈ reactivePowerBox l u :=
    prop1_q_mem_reactivePowerBox γ Shat vStar v q ηLo ηHi ν l u pe α b ha₂
      hq₀ hηLo hηHi hM3 hq_succ
  have hΩ_ne : Nonempty Ω := by
    by_contra h
    have h0 : (μ Set.univ : ℝ≥0∞) = 0 := by
      have : (Set.univ : Set Ω) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω _ ↦ h ⟨ω⟩
      rw [this, measure_empty]
    have h1 : (μ Set.univ : ℝ≥0∞) = 1 := measure_univ
    exact zero_ne_one (h0.symm.trans h1)
  obtain ⟨ω₀⟩ := hΩ_ne
  have hlu : ∀ i, l i ≤ u i := fun i ↦
    (mem_reactivePowerBox_iff.mp (hq_box 0 ω₀) i).1.trans
      (mem_reactivePowerBox_iff.mp (hq_box 0 ω₀) i).2
  obtain ⟨C, hC_nn, hproj⟩ := prop1_proj_error_props Sφ Sw μc vStar l u 𝒢 ℱ ξ v q Shat
    h𝒢ℱ hq_box hv_adp hv_eq hξ_int hξ_sq_int hξ_mean hξ_var
    hShat_int hShat_sq_int hShat_mean hShat_cond_var
  let C₂ : ℝ := 1 + 2 / (1 - a₂)
  have hC₂_pos : 0 < C₂ := by
    have : 0 < 1 - a₂ := sub_pos.mpr ha₂
    positivity
  let L : ℝ := ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖
  let βc : ℕ → ℝ := fun k ↦ (C₂ + 1) * (2 * L ^ 2) * γ (k + 1) ^ 2
  have hβc_nn : ∀ k, 0 ≤ βc k := fun k ↦ by positivity
  have hβc_sum : Summable βc := hγ.summable_sq.mul_left _
  refine ae_tendsto_optimalSetpointSet_of_rs_step hlu hq_box hq_adp hγ hβc_nn hβc_sum ?_
  intro qStar hqStar
  let gStar : EuclideanSpace ℝ (Fin m) := voltageRegGrad Sφ μc vStar qStar
  let uPert : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun k ω ↦
    if pe (k + 1) ω then 0 else α (k + 1) ω • ν (k + 1) ω
  let ζProj : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun k ω ↦
    feedbackStepError Sφ (Shat k ω) Sw (ξ k ω) 0 vStar (v k ω) 0 0
  let noiseSeq : ℕ → Ω → ℝ := fun k ω ↦
    (C₂ + 1) * (2 * γ (k + 1) ^ 2) * ‖gStar + ζProj k ω‖ ^ 2 +
      2 * γ (k + 1) ^ 2 * ‖uPert k ω‖ ^ 2
  refine ⟨noiseSeq, fun k ↦ ?_, fun k ω ↦ by positivity, ?_, fun k ↦ ?_⟩
  · have hp1 := (hproj qStar k).2.2.1
    exact (hp1.const_mul _).add ((hu_sq_int k).const_mul _)
  · have hterm1 : Summable (fun k ↦ (C₂ + 1) * 2 * (3 * ‖gStar‖ ^ 2 + C) * γ (k + 1) ^ 2) :=
      hγ.summable_sq.mul_left _
    have hterm2 : Summable (fun k ↦ 2 * (γ (k + 1) ^ 2 * ∫ ω, ‖uPert k ω‖ ^ 2 ∂μ)) :=
      hu_sum.mul_left 2
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun ω ↦ by positivity) (fun k ↦ ?_)
      (hterm1.add hterm2)
    have hp := hproj qStar k
    rw [integral_add ((hp.2.2.1).const_mul _) ((hu_sq_int k).const_mul _),
      integral_const_mul, integral_const_mul]
    have hle : ∫ ω, ‖gStar + ζProj k ω‖ ^ 2 ∂μ ≤ 3 * ‖gStar‖ ^ 2 + C := hp.2.2.2
    have hmul := mul_le_mul_of_nonneg_left hle
      (by positivity : 0 ≤ (C₂ + 1) * (2 * γ (k + 1) ^ 2))
    linarith
  · let ζ : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ ζProj k ω - uPert k ω
    have hp := hproj qStar k
    refine ⟨ζ, hp.1.sub (hu_int k), ?_, fun ω ↦ ?_⟩
    · filter_upwards [condExp_sub hp.1 (hu_int k) (𝒢 k), hp.2.1, hu_mean k] with ω h1 h2 h3
      change μ[ζProj k - uPert k | 𝒢 k] ω = 0
      rw [h1, Pi.sub_apply, h2, h3, Pi.zero_apply, sub_zero]
    · let g_k : EuclideanSpace ℝ (Fin m) := voltageRegGrad Sφ μc vStar (q k ω)
      let pNext : EuclideanSpace ℝ (Fin m) :=
        q k ω + modifiedStepTilde (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
          (ηLo (k + 1) ω) (ηHi (k + 1) ω)
      let Δ : EuclideanSpace ℝ (Fin m) := -(γ (k + 1) • (g_k + ζProj k ω))
      have hηLo' : ∀ i, 0 ≤ ηLo (k + 1) ω i ∧ ηLo (k + 1) ω i ≤ a₂ * (q k ω i - l i) := fun i ↦ by
        have hi := hηLo k ω i
        have hlo : l i ≤ q k ω i := (mem_reactivePowerBox_iff.mp (hq_box k ω) i).1
        have habs : |l i - q k ω i| = q k ω i - l i := by
          rw [abs_of_nonpos (sub_nonpos.mpr hlo)]; ring
        rwa [habs] at hi
      have hηHi' : ∀ i, 0 ≤ ηHi (k + 1) ω i ∧ ηHi (k + 1) ω i ≤ a₂ * (u i - q k ω i) := fun i ↦ by
        have hi := hηHi k ω i
        have hhi : q k ω i ≤ u i := (mem_reactivePowerBox_iff.mp (hq_box k ω) i).2
        have habs : |u i - q k ω i| = u i - q k ω i := abs_of_nonneg (sub_nonneg.mpr hhi)
        rwa [habs] at hi
      have hpNext_eq : pNext =
          boxClamp (l + ηLo (k + 1) ω) (u - ηHi (k + 1) ω) (q k ω + Δ) := by
        dsimp only [pNext]
        rw [modifiedStepTilde_eq_sub, zero_smul, add_zero]
        have hlin := feedbackStepLinear_eq (γ (k + 1)) Sφ (Shat k ω) Sw (q k ω) (ξ k ω) μc 0
          vStar (v k ω) 0 0 (by rw [hv_eq k ω, linearVoltageMap_apply, add_zero])
        rw [mul_zero, zero_smul, add_zero] at hlin
        rw [hlin]
        rfl
      have hqNext_eq : q (k + 1) ω = pNext + γ (k + 1) • uPert k ω := by
        rw [hq_succ k ω, onlineFeedbackNext_def]
        dsimp only [pNext, uPert]
        congr 1
        split_ifs <;> simp [smul_smul]
      have hq_shrunk : q k ω ∈ reactivePowerBox (l + ηLo (k + 1) ω) (u - ηHi (k + 1) ω) := by
        rw [mem_reactivePowerBox_iff]
        intro i
        have hsh := shrunkIncrement_mem_nonpos_nonneg (hq_box k ω) ha₂ (hηLo k ω) (hηHi k ω) i
        simp only [PiLp.add_apply, PiLp.sub_apply] at hsh ⊢
        exact ⟨by linarith, by linarith⟩
      have hp_sub_q : ‖pNext - q k ω‖ ≤ γ (k + 1) * ‖g_k + ζProj k ω‖ := by
        rw [hpNext_eq]
        calc ‖boxClamp (l + ηLo (k + 1) ω) (u - ηHi (k + 1) ω) (q k ω + Δ) - q k ω‖
            = ‖boxClamp (l + ηLo (k + 1) ω) (u - ηHi (k + 1) ω) (q k ω + Δ) -
                boxClamp (l + ηLo (k + 1) ω) (u - ηHi (k + 1) ω) (q k ω)‖ := by
                rw [boxClamp_eq_self hq_shrunk]
          _ ≤ ‖(q k ω + Δ) - q k ω‖ := norm_boxClamp_sub_le _ _ _ _
          _ = ‖Δ‖ := by rw [add_sub_cancel_left]
          _ = γ (k + 1) * ‖g_k + ζProj k ω‖ := by
                dsimp only [Δ]
                rw [norm_neg, norm_smul, Real.norm_of_nonneg (hγ.nonneg k)]
      have hshrunk := norm_boxClamp_sub_sq_le_of_shrunk (hq_box k ω) hqStar.1 ha₂ hηLo' hηHi'
        (Δ := Δ)
      rw [← hpNext_eq] at hshrunk
      have hΔ_norm : ‖Δ‖ ^ 2 = γ (k + 1) ^ 2 * ‖g_k + ζProj k ω‖ ^ 2 := by
        dsimp only [Δ]
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (hγ.nonneg k), mul_pow]
      have hΔ_inner : 2 * ⟪Δ, q k ω - qStar⟫_ℝ =
          -2 * γ (k + 1) * ⟪g_k, q k ω - qStar⟫_ℝ -
            2 * γ (k + 1) * ⟪ζProj k ω, q k ω - qStar⟫_ℝ := by
        dsimp only [Δ]
        rw [inner_neg_left, real_inner_smul_left, inner_add_left]
        ring
      have hq_exp : ‖q (k + 1) ω - qStar‖ ^ 2 = ‖pNext - qStar‖ ^ 2 +
          2 * γ (k + 1) * ⟪uPert k ω, q k ω - qStar⟫_ℝ +
          2 * γ (k + 1) * ⟪uPert k ω, pNext - q k ω⟫_ℝ +
          γ (k + 1) ^ 2 * ‖uPert k ω‖ ^ 2 := by
        have hsub : q (k + 1) ω - qStar = (pNext - qStar) + γ (k + 1) • uPert k ω := by
          rw [hqNext_eq]; abel
        rw [hsub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (hγ.nonneg k), mul_pow]
        have hin : ⟪pNext - qStar, γ (k + 1) • uPert k ω⟫_ℝ =
            γ (k + 1) * (⟪uPert k ω, q k ω - qStar⟫_ℝ + ⟪uPert k ω, pNext - q k ω⟫_ℝ) := by
          rw [real_inner_smul_right, real_inner_comm]
          have hadd : pNext - qStar = (q k ω - qStar) + (pNext - q k ω) := by abel
          rw [hadd, inner_add_right]
        linarith
      have hcross_le : 2 * γ (k + 1) * ⟪uPert k ω, pNext - q k ω⟫_ℝ ≤
          γ (k + 1) ^ 2 * ‖uPert k ω‖ ^ 2 + γ (k + 1) ^ 2 * ‖g_k + ζProj k ω‖ ^ 2 := by
        have hcs : ⟪uPert k ω, pNext - q k ω⟫_ℝ ≤ ‖uPert k ω‖ * ‖pNext - q k ω‖ :=
          real_inner_le_norm _ _
        have h1 : 2 * γ (k + 1) * ⟪uPert k ω, pNext - q k ω⟫_ℝ ≤
            2 * (γ (k + 1) * ‖uPert k ω‖) * (γ (k + 1) * ‖g_k + ζProj k ω‖) := by
          have hγ0 := hγ.nonneg k
          calc 2 * γ (k + 1) * ⟪uPert k ω, pNext - q k ω⟫_ℝ
              ≤ 2 * γ (k + 1) * (‖uPert k ω‖ * ‖pNext - q k ω‖) :=
                mul_le_mul_of_nonneg_left hcs (by positivity)
            _ ≤ 2 * γ (k + 1) * (‖uPert k ω‖ * (γ (k + 1) * ‖g_k + ζProj k ω‖)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hp_sub_q (norm_nonneg _)) (by positivity)
            _ = 2 * (γ (k + 1) * ‖uPert k ω‖) * (γ (k + 1) * ‖g_k + ζProj k ω‖) := by ring
        nlinarith [sq_nonneg (γ (k + 1) * ‖uPert k ω‖ - γ (k + 1) * ‖g_k + ζProj k ω‖)]
      have hgrad_ineq := inner_voltageRegGrad_sub_le Sφ μc vStar (q k ω) qStar
      have hgrad_mul : -2 * γ (k + 1) * ⟪g_k, q k ω - qStar⟫_ℝ ≤
          -2 * γ (k + 1) * (voltageRegMeanObj Sφ μc vStar (q k ω) -
            voltageRegMeanObj Sφ μc vStar qStar) := by
        have hγ0 := hγ.nonneg k
        nlinarith
      have hlip : ‖g_k - gStar‖ ≤ L * ‖q k ω - qStar‖ :=
        norm_voltageRegGrad_sub_le Sφ μc vStar (q k ω) qStar
      have hgz : ‖g_k + ζProj k ω‖ ^ 2 ≤
          2 * L ^ 2 * ‖q k ω - qStar‖ ^ 2 + 2 * ‖gStar + ζProj k ω‖ ^ 2 := by
        have hsplit : g_k + ζProj k ω = (g_k - gStar) + (gStar + ζProj k ω) := by abel
        have htri : ‖g_k + ζProj k ω‖ ≤ ‖g_k - gStar‖ + ‖gStar + ζProj k ω‖ := by
          rw [hsplit]; exact norm_add_le _ _
        have hsq1 : ‖g_k + ζProj k ω‖ ^ 2 ≤
            2 * ‖g_k - gStar‖ ^ 2 + 2 * ‖gStar + ζProj k ω‖ ^ 2 := by
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
            sq_nonneg (‖g_k - gStar‖ - ‖gStar + ζProj k ω‖)]
        have hsq2 : ‖g_k - gStar‖ ^ 2 ≤ (L * ‖q k ω - qStar‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlip 2
        nlinarith
      have hgz_mul : (C₂ + 1) * γ (k + 1) ^ 2 * ‖g_k + ζProj k ω‖ ^ 2 ≤
          βc k * ‖q k ω - qStar‖ ^ 2 +
            (C₂ + 1) * (2 * γ (k + 1) ^ 2) * ‖gStar + ζProj k ω‖ ^ 2 := by
        have hnn : 0 ≤ (C₂ + 1) * γ (k + 1) ^ 2 := by positivity
        have h1 := mul_le_mul_of_nonneg_left hgz hnn
        dsimp only [βc]
        linarith
      have hin_sub : -2 * γ (k + 1) * ⟪ζProj k ω, q k ω - qStar⟫_ℝ +
          2 * γ (k + 1) * ⟪uPert k ω, q k ω - qStar⟫_ℝ =
          -2 * γ (k + 1) * ⟪ζ ω, q k ω - qStar⟫_ℝ := by
        simp only [ζ, inner_sub_left]; ring
      rw [hΔ_norm, hΔ_inner] at hshrunk
      dsimp only [noiseSeq]
      linarith

/-- Specialization of `prop1_ae_tendsto_optimalSetpointSet` when the null-space excitation second
moment `∫ ω, ‖if pe (k + 1) ω then 0 else α (k + 1) ω • ν (k + 1) ω‖ ^ 2 ∂μ` is uniformly
bounded in `k`. -/
theorem prop1_ae_tendsto_optimalSetpointSet_of_uniform_nullspace_var
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Sφ : Matrix (Fin n) (Fin m) ℝ) (Sw : Matrix (Fin n) (Fin d) ℝ)
    (μc vStar : EuclideanSpace ℝ (Fin n)) (l u : EuclideanSpace ℝ (Fin m))
    {σ σφ σν a₂ : ℝ} (γ : ℕ → ℝ) (𝒢 ℱ : Filtration ℕ mΩ)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (v : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (q ηLo ηHi ν : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (Shat : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ) (pe : ℕ → Ω → Bool) (α b : ℕ → Ω → ℝ)
    (h𝒢ℱ : ∀ k, 𝒢 k ≤ ℱ k)
    (hγ : IsRobbinsMonroStepSize (fun k ↦ γ (k + 1)))
    (hq₀ : ∀ ω, q 0 ω ∈ reactivePowerBox l u)
    (hq_adp : StronglyAdapted 𝒢 q) (hv_adp : StronglyAdapted ℱ v)
    (hv_eq : ∀ k ω, v k ω = linearVoltageMap Sφ Sw μc (q k ω) (ξ k ω))
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    (hξ_sq_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ)
    (hξ_mean : ∀ k, μ[ξ k | 𝒢 k] =ᵐ[μ] 0)
    (hξ_var : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ σ)
    (hShat_int : ∀ k, Integrable (fun ω ↦ Shat k ω - Sφ) μ)
    (hShat_sq_int : ∀ k, Integrable (fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2) μ)
    (hShat_mean : ∀ k, μ[Shat k | ℱ k] =ᵐ[μ] fun _ ↦ Sφ)
    (hShat_cond_var : ∀ k, μ[fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σφ)
    (ha₂ : a₂ < 1)
    (hηLo : ∀ k ω i, 0 ≤ ηLo (k + 1) ω i ∧ ηLo (k + 1) ω i ≤ a₂ * |l i - q k ω i|)
    (hηHi : ∀ k ω i, 0 ≤ ηHi (k + 1) ω i ∧ ηHi (k + 1) ω i ≤ a₂ * |u i - q k ω i|)
    (hM3 : ∀ k ω, pe (k + 1) ω = false → 0 ≤ b (k + 1) ω ∧ |α (k + 1) ω| ≤ b (k + 1) ω ∧
      modifiedStepTilde (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
        (ηLo (k + 1) ω) (ηHi (k + 1) ω) + (γ (k + 1) * b (k + 1) ω) • ν (k + 1) ω ∈
          reactivePowerBox (l - q k ω) (u - q k ω) ∧
      modifiedStepTilde (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
        (ηLo (k + 1) ω) (ηHi (k + 1) ω) - (γ (k + 1) * b (k + 1) ω) • ν (k + 1) ω ∈
          reactivePowerBox (l - q k ω) (u - q k ω))
    (hu_int : ∀ k, Integrable (fun ω ↦ if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
      else α (k + 1) ω • ν (k + 1) ω) μ)
    (hu_sq_int : ∀ k, Integrable (fun ω ↦ ‖if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
      else α (k + 1) ω • ν (k + 1) ω‖ ^ 2) μ)
    (hu_mean : ∀ k, μ[fun ω ↦ if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
      else α (k + 1) ω • ν (k + 1) ω | 𝒢 k] =ᵐ[μ] 0)
    (hu_var : ∀ k, ∫ ω, ‖if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
      else α (k + 1) ω • ν (k + 1) ω‖ ^ 2 ∂μ ≤ σν)
    (hq_succ : ∀ k ω, q (k + 1) ω =
      onlineFeedbackNext (pe (k + 1) ω) (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
        (ηLo (k + 1) ω) (ηHi (k + 1) ω) (α (k + 1) ω) (ν (k + 1) ω)) :
    ∀ᵐ ω ∂μ, ∃ qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u,
      Tendsto (fun k ↦ q k ω) atTop (𝓝 qStar) := by
  have hu_sum : Summable (fun k ↦ γ (k + 1) ^ 2 *
      ∫ ω, ‖if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
        else α (k + 1) ω • ν (k + 1) ω‖ ^ 2 ∂μ) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (hu_var k) (sq_nonneg _))
      (hγ.summable_sq.mul_right σν)
  exact prop1_ae_tendsto_optimalSetpointSet Sφ Sw μc vStar l u γ 𝒢 ℱ ξ v q ηLo ηHi ν Shat pe
    α b h𝒢ℱ hγ hq₀ hq_adp hv_adp hv_eq hξ_int hξ_sq_int hξ_mean hξ_var
    hShat_int hShat_sq_int hShat_mean hShat_cond_var ha₂ hηLo hηHi hM3 hu_int hu_sq_int
    hu_mean hu_sum hq_succ

/-- Stochastic optimization formulation of almost-sure convergence: under integrability, square
integrability, and conditional zero mean of the disturbance sequence `ξ k`, the almost-sure limit
of `q k` lies simultaneously in the optimal setpoint sets
`optimalSetpointSet (voltageRegObj μ vStar (linearVoltageMap Sφ Sw μc) (ξ k)) l u` for all
`k : ℕ`. -/
theorem prop1_ae_tendsto_optimalSetpointSet_stochastic
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Sφ : Matrix (Fin n) (Fin m) ℝ) (Sw : Matrix (Fin n) (Fin d) ℝ)
    (μc vStar : EuclideanSpace ℝ (Fin n)) (l u : EuclideanSpace ℝ (Fin m))
    {σ σφ a₂ : ℝ} (γ : ℕ → ℝ) (𝒢 ℱ : Filtration ℕ mΩ)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (v : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (q ηLo ηHi ν : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (Shat : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ) (pe : ℕ → Ω → Bool) (α b : ℕ → Ω → ℝ)
    (h𝒢ℱ : ∀ k, 𝒢 k ≤ ℱ k)
    (hγ : IsRobbinsMonroStepSize (fun k ↦ γ (k + 1)))
    (hq₀ : ∀ ω, q 0 ω ∈ reactivePowerBox l u)
    (hq_adp : StronglyAdapted 𝒢 q) (hv_adp : StronglyAdapted ℱ v)
    (hv_eq : ∀ k ω, v k ω = linearVoltageMap Sφ Sw μc (q k ω) (ξ k ω))
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    (hξ_sq_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ)
    (hξ_mean : ∀ k, μ[ξ k | 𝒢 k] =ᵐ[μ] 0)
    (hξ_var : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ σ)
    (hShat_int : ∀ k, Integrable (fun ω ↦ Shat k ω - Sφ) μ)
    (hShat_sq_int : ∀ k, Integrable (fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2) μ)
    (hShat_mean : ∀ k, μ[Shat k | ℱ k] =ᵐ[μ] fun _ ↦ Sφ)
    (hShat_cond_var : ∀ k, μ[fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σφ)
    (ha₂ : a₂ < 1)
    (hηLo : ∀ k ω i, 0 ≤ ηLo (k + 1) ω i ∧ ηLo (k + 1) ω i ≤ a₂ * |l i - q k ω i|)
    (hηHi : ∀ k ω i, 0 ≤ ηHi (k + 1) ω i ∧ ηHi (k + 1) ω i ≤ a₂ * |u i - q k ω i|)
    (hM3 : ∀ k ω, pe (k + 1) ω = false → 0 ≤ b (k + 1) ω ∧ |α (k + 1) ω| ≤ b (k + 1) ω ∧
      modifiedStepTilde (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
        (ηLo (k + 1) ω) (ηHi (k + 1) ω) + (γ (k + 1) * b (k + 1) ω) • ν (k + 1) ω ∈
          reactivePowerBox (l - q k ω) (u - q k ω) ∧
      modifiedStepTilde (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
        (ηLo (k + 1) ω) (ηHi (k + 1) ω) - (γ (k + 1) * b (k + 1) ω) • ν (k + 1) ω ∈
          reactivePowerBox (l - q k ω) (u - q k ω))
    (hu_int : ∀ k, Integrable (fun ω ↦ if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
      else α (k + 1) ω • ν (k + 1) ω) μ)
    (hu_sq_int : ∀ k, Integrable (fun ω ↦ ‖if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
      else α (k + 1) ω • ν (k + 1) ω‖ ^ 2) μ)
    (hu_mean : ∀ k, μ[fun ω ↦ if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
      else α (k + 1) ω • ν (k + 1) ω | 𝒢 k] =ᵐ[μ] 0)
    (hu_sum : Summable (fun k ↦ γ (k + 1) ^ 2 *
      ∫ ω, ‖if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
        else α (k + 1) ω • ν (k + 1) ω‖ ^ 2 ∂μ))
    (hq_succ : ∀ k ω, q (k + 1) ω =
      onlineFeedbackNext (pe (k + 1) ω) (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
        (ηLo (k + 1) ω) (ηHi (k + 1) ω) (α (k + 1) ω) (ν (k + 1) ω)) :
    ∀ᵐ ω ∂μ, ∃ qStar,
      (∀ k : ℕ, qStar ∈ optimalSetpointSet
        (voltageRegObj μ vStar (linearVoltageMap Sφ Sw μc) (ξ k)) l u) ∧
      Tendsto (fun k ↦ q k ω) atTop (𝓝 qStar) := by
  have hmem_k : ∀ k, MemLp (ξ k) 2 μ := fun k ↦
    (memLp_two_iff_integrable_sq_norm (hξ_int k).aestronglyMeasurable).mpr (hξ_sq_int k)
  have hmean_k : ∀ k, ∫ ω, ξ k ω ∂μ = 0 := fun k ↦ by
    rw [← integral_condExp (𝒢.le k), integral_congr_ae (hξ_mean k)]
    simp
  have heq_k : ∀ k,
      optimalSetpointSet (voltageRegObj μ vStar (linearVoltageMap Sφ Sw μc) (ξ k)) l u =
        optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u := fun k ↦
    optimalSetpointSet_voltageRegObj_linear Sw (hmem_k k) (hmean_k k) l u
  have hconv := prop1_ae_tendsto_optimalSetpointSet Sφ Sw μc vStar l u γ 𝒢 ℱ ξ v q ηLo ηHi ν Shat
    pe α b h𝒢ℱ hγ hq₀ hq_adp hv_adp hv_eq hξ_int hξ_sq_int hξ_mean hξ_var
    hShat_int hShat_sq_int hShat_mean hShat_cond_var ha₂ hηLo hηHi hM3 hu_int hu_sq_int
    hu_mean hu_sum hq_succ
  filter_upwards [hconv] with ω ⟨qStar, hqStar_mem, hqStar_tendsto⟩
  exact ⟨qStar, fun k ↦ (heq_k k) ▸ hqStar_mem, hqStar_tendsto⟩

/-- Companion convergence theorem for the internal-projection controller form, where the
null-space perturbation is placed inside the shrunk-box projection
`boxClamp (l + ηLo) (u - ηHi)`. -/
theorem prop1_ae_tendsto_optimalSetpointSet_internal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Sφ : Matrix (Fin n) (Fin m) ℝ) (Sw : Matrix (Fin n) (Fin d) ℝ)
    (μc vStar : EuclideanSpace ℝ (Fin n)) (l u : EuclideanSpace ℝ (Fin m))
    {σ σφ a₂ : ℝ} (γ : ℕ → ℝ) (𝒢 ℱ : Filtration ℕ mΩ)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (v : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (q ηLo ηHi ν : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (Shat : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ) (pe : ℕ → Ω → Bool) (α : ℕ → Ω → ℝ)
    (h𝒢ℱ : ∀ k, 𝒢 k ≤ ℱ k)
    (hγ : IsRobbinsMonroStepSize (fun k ↦ γ (k + 1)))
    (hq₀ : ∀ ω, q 0 ω ∈ reactivePowerBox l u)
    (hq_adp : StronglyAdapted 𝒢 q) (hv_adp : StronglyAdapted ℱ v)
    (hv_eq : ∀ k ω, v k ω = linearVoltageMap Sφ Sw μc (q k ω) (ξ k ω))
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    (hξ_sq_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ)
    (hξ_mean : ∀ k, μ[ξ k | 𝒢 k] =ᵐ[μ] 0)
    (hξ_var : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ σ)
    (hShat_int : ∀ k, Integrable (fun ω ↦ Shat k ω - Sφ) μ)
    (hShat_sq_int : ∀ k, Integrable (fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2) μ)
    (hShat_mean : ∀ k, μ[Shat k | ℱ k] =ᵐ[μ] fun _ ↦ Sφ)
    (hShat_cond_var : ∀ k, μ[fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σφ)
    (ha₂ : a₂ < 1)
    (hηLo : ∀ k ω i, 0 ≤ ηLo (k + 1) ω i ∧ ηLo (k + 1) ω i ≤ a₂ * |l i - q k ω i|)
    (hηHi : ∀ k ω i, 0 ≤ ηHi (k + 1) ω i ∧ ηHi (k + 1) ω i ≤ a₂ * |u i - q k ω i|)
    (hu_int : ∀ k, Integrable (fun ω ↦ if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
      else α (k + 1) ω • ν (k + 1) ω) μ)
    (hu_sq_int : ∀ k, Integrable (fun ω ↦ ‖if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
      else α (k + 1) ω • ν (k + 1) ω‖ ^ 2) μ)
    (hu_mean : ∀ k, μ[fun ω ↦ if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
      else α (k + 1) ω • ν (k + 1) ω | 𝒢 k] =ᵐ[μ] 0)
    (hu_sum : Summable (fun k ↦ γ (k + 1) ^ 2 *
      ∫ ω, ‖if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
        else α (k + 1) ω • ν (k + 1) ω‖ ^ 2 ∂μ))
    (hq_succ : ∀ k ω, q (k + 1) ω = boxClamp (l + ηLo (k + 1) ω) (u - ηHi (k + 1) ω)
      (q k ω + γ (k + 1) • (Shat k ω)ᵀ.toEuclideanLin (vStar - v k ω) +
        if pe (k + 1) ω then 0 else (γ (k + 1) * α (k + 1) ω) • ν (k + 1) ω)) :
    ∀ᵐ ω ∂μ, ∃ qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u,
      Tendsto (fun k ↦ q k ω) atTop (𝓝 qStar) := by
  have hq_box : ∀ k ω, q k ω ∈ reactivePowerBox l u := by
    intro k
    induction k with
    | zero => exact hq₀
    | succ k ih =>
      intro ω
      rw [hq_succ k ω]
      have hsh := shrunkIncrement_mem_nonpos_nonneg (ih ω) ha₂ (hηLo k ω) (hηHi k ω)
      have hlu_shrunk : ∀ i, (l + ηLo (k + 1) ω) i ≤ (u - ηHi (k + 1) ω) i := fun i ↦ by
        have h1 := (hsh i).1
        have h2 := (hsh i).2
        simp only [PiLp.add_apply, PiLp.sub_apply] at h1 h2 ⊢
        linarith
      have hmem := boxClamp_mem hlu_shrunk
        (q k ω + γ (k + 1) • (Shat k ω)ᵀ.toEuclideanLin (vStar - v k ω) +
          if pe (k + 1) ω then 0 else (γ (k + 1) * α (k + 1) ω) • ν (k + 1) ω)
      rw [mem_reactivePowerBox_iff] at hmem ⊢
      intro i
      have hi := hmem i
      simp only [PiLp.add_apply, PiLp.sub_apply] at hi
      exact ⟨by linarith [(hηLo k ω i).1], by linarith [(hηHi k ω i).1]⟩
  have hΩ_ne : Nonempty Ω := by
    by_contra h
    have h0 : (μ Set.univ : ℝ≥0∞) = 0 := by
      have : (Set.univ : Set Ω) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω _ ↦ h ⟨ω⟩
      rw [this, measure_empty]
    have h1 : (μ Set.univ : ℝ≥0∞) = 1 := measure_univ
    exact zero_ne_one (h0.symm.trans h1)
  obtain ⟨ω₀⟩ := hΩ_ne
  have hlu : ∀ i, l i ≤ u i := fun i ↦
    (mem_reactivePowerBox_iff.mp (hq_box 0 ω₀) i).1.trans
      (mem_reactivePowerBox_iff.mp (hq_box 0 ω₀) i).2
  obtain ⟨C, _, hproj⟩ := prop1_proj_error_props Sφ Sw μc vStar l u 𝒢 ℱ ξ v q Shat
    h𝒢ℱ hq_box hv_adp hv_eq hξ_int hξ_sq_int hξ_mean hξ_var
    hShat_int hShat_sq_int hShat_mean hShat_cond_var
  let C₂ : ℝ := 1 + 2 / (1 - a₂)
  have hC₂_pos : 0 < C₂ := by
    have : 0 < 1 - a₂ := sub_pos.mpr ha₂
    positivity
  let L : ℝ := ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖
  let βc : ℕ → ℝ := fun k ↦ C₂ * (4 * L ^ 2) * γ (k + 1) ^ 2
  have hβc_nn : ∀ k, 0 ≤ βc k := fun k ↦ by positivity
  have hβc_sum : Summable βc := hγ.summable_sq.mul_left _
  refine ae_tendsto_optimalSetpointSet_of_rs_step hlu hq_box hq_adp hγ hβc_nn hβc_sum ?_
  intro qStar hqStar
  let gStar : EuclideanSpace ℝ (Fin m) := voltageRegGrad Sφ μc vStar qStar
  let uPert : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun k ω ↦
    if pe (k + 1) ω then 0 else α (k + 1) ω • ν (k + 1) ω
  let ζProj : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun k ω ↦
    feedbackStepError Sφ (Shat k ω) Sw (ξ k ω) 0 vStar (v k ω) 0 0
  let noiseSeq : ℕ → Ω → ℝ := fun k ω ↦
    C₂ * (4 * γ (k + 1) ^ 2) * ‖gStar + ζProj k ω‖ ^ 2 +
      C₂ * (2 * γ (k + 1) ^ 2) * ‖uPert k ω‖ ^ 2
  refine ⟨noiseSeq, fun k ↦ ?_, fun k ω ↦ by positivity, ?_, fun k ↦ ?_⟩
  · exact ((hproj qStar k).2.2.1.const_mul _).add ((hu_sq_int k).const_mul _)
  · have hterm1 : Summable (fun k ↦ C₂ * 4 * (3 * ‖gStar‖ ^ 2 + C) * γ (k + 1) ^ 2) :=
      hγ.summable_sq.mul_left _
    have hterm2 : Summable (fun k ↦ (C₂ * 2) * (γ (k + 1) ^ 2 * ∫ ω, ‖uPert k ω‖ ^ 2 ∂μ)) :=
      hu_sum.mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun ω ↦ by positivity) (fun k ↦ ?_)
      (hterm1.add hterm2)
    have hp := hproj qStar k
    rw [integral_add ((hp.2.2.1).const_mul _) ((hu_sq_int k).const_mul _),
      integral_const_mul, integral_const_mul]
    have hle : ∫ ω, ‖gStar + ζProj k ω‖ ^ 2 ∂μ ≤ 3 * ‖gStar‖ ^ 2 + C := hp.2.2.2
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ C₂ * (4 * γ (k + 1) ^ 2))
    linarith
  · let ζ : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ ζProj k ω - uPert k ω
    have hp := hproj qStar k
    refine ⟨ζ, hp.1.sub (hu_int k), ?_, fun ω ↦ ?_⟩
    · filter_upwards [condExp_sub hp.1 (hu_int k) (𝒢 k), hp.2.1, hu_mean k] with ω h1 h2 h3
      change μ[ζProj k - uPert k | 𝒢 k] ω = 0
      rw [h1, Pi.sub_apply, h2, h3, Pi.zero_apply, sub_zero]
    · let g_k : EuclideanSpace ℝ (Fin m) := voltageRegGrad Sφ μc vStar (q k ω)
      let Δ : EuclideanSpace ℝ (Fin m) := -(γ (k + 1) • (g_k + ζ ω))
      have hηLo' : ∀ i, 0 ≤ ηLo (k + 1) ω i ∧ ηLo (k + 1) ω i ≤ a₂ * (q k ω i - l i) := fun i ↦ by
        have hi := hηLo k ω i
        have hlo : l i ≤ q k ω i := (mem_reactivePowerBox_iff.mp (hq_box k ω) i).1
        have habs : |l i - q k ω i| = q k ω i - l i := by
          rw [abs_of_nonpos (sub_nonpos.mpr hlo)]; ring
        rwa [habs] at hi
      have hηHi' : ∀ i, 0 ≤ ηHi (k + 1) ω i ∧ ηHi (k + 1) ω i ≤ a₂ * (u i - q k ω i) := fun i ↦ by
        have hi := hηHi k ω i
        have hhi : q k ω i ≤ u i := (mem_reactivePowerBox_iff.mp (hq_box k ω) i).2
        have habs : |u i - q k ω i| = u i - q k ω i := abs_of_nonneg (sub_nonneg.mpr hhi)
        rwa [habs] at hi
      have hqNext_eq : q (k + 1) ω =
          boxClamp (l + ηLo (k + 1) ω) (u - ηHi (k + 1) ω) (q k ω + Δ) := by
        rw [hq_succ k ω]
        congr 1
        have hlin := feedbackStepLinear_eq (γ (k + 1)) Sφ (Shat k ω) Sw (q k ω) (ξ k ω) μc 0
          vStar (v k ω) (if pe (k + 1) ω then 0 else α (k + 1) ω) (ν (k + 1) ω)
          (by rw [hv_eq k ω, linearVoltageMap_apply, add_zero])
        have hsplit_u : (if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin m))
            else (γ (k + 1) * α (k + 1) ω) • ν (k + 1) ω) =
            (γ (k + 1) * (if pe (k + 1) ω then 0 else α (k + 1) ω)) • ν (k + 1) ω := by
          split_ifs <;> simp
        have hsplit_err : feedbackStepError Sφ (Shat k ω) Sw (ξ k ω) 0 vStar (v k ω)
            (if pe (k + 1) ω then 0 else α (k + 1) ω) (ν (k + 1) ω) = ζ ω := by
          dsimp only [ζ, ζProj, uPert]
          split_ifs <;> simp [feedbackStepError_def]
        rw [hsplit_u, hlin, hsplit_err]
        rfl
      have hshrunk := norm_boxClamp_sub_sq_le_of_shrunk (hq_box k ω) hqStar.1 ha₂ hηLo' hηHi'
        (Δ := Δ)
      rw [← hqNext_eq] at hshrunk
      have hΔ_norm : ‖Δ‖ ^ 2 = γ (k + 1) ^ 2 * ‖g_k + ζ ω‖ ^ 2 := by
        dsimp only [Δ]
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (hγ.nonneg k), mul_pow]
      have hΔ_inner : 2 * ⟪Δ, q k ω - qStar⟫_ℝ =
          -2 * γ (k + 1) * ⟪g_k, q k ω - qStar⟫_ℝ - 2 * γ (k + 1) * ⟪ζ ω, q k ω - qStar⟫_ℝ := by
        dsimp only [Δ]
        rw [inner_neg_left, real_inner_smul_left, inner_add_left]
        ring
      have hgrad_ineq := inner_voltageRegGrad_sub_le Sφ μc vStar (q k ω) qStar
      have hgrad_mul : -2 * γ (k + 1) * ⟪g_k, q k ω - qStar⟫_ℝ ≤
          -2 * γ (k + 1) * (voltageRegMeanObj Sφ μc vStar (q k ω) -
            voltageRegMeanObj Sφ μc vStar qStar) := by
        have hγ0 := hγ.nonneg k
        nlinarith
      have hsplit_g : ‖g_k + ζ ω‖ ^ 2 ≤
          2 * ‖g_k + ζProj k ω‖ ^ 2 + 2 * ‖uPert k ω‖ ^ 2 := by
        have hsub : g_k + ζ ω = (g_k + ζProj k ω) - uPert k ω := by dsimp only [ζ]; abel
        have htri : ‖g_k + ζ ω‖ ≤ ‖g_k + ζProj k ω‖ + ‖uPert k ω‖ := by
          rw [hsub]; exact norm_sub_le _ _
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
          sq_nonneg (‖g_k + ζProj k ω‖ - ‖uPert k ω‖)]
      have hlip : ‖g_k - gStar‖ ≤ L * ‖q k ω - qStar‖ :=
        norm_voltageRegGrad_sub_le Sφ μc vStar (q k ω) qStar
      have hgz : ‖g_k + ζProj k ω‖ ^ 2 ≤
          2 * L ^ 2 * ‖q k ω - qStar‖ ^ 2 + 2 * ‖gStar + ζProj k ω‖ ^ 2 := by
        have hsplit : g_k + ζProj k ω = (g_k - gStar) + (gStar + ζProj k ω) := by abel
        have htri : ‖g_k + ζProj k ω‖ ≤ ‖g_k - gStar‖ + ‖gStar + ζProj k ω‖ := by
          rw [hsplit]; exact norm_add_le _ _
        have hsq1 : ‖g_k + ζProj k ω‖ ^ 2 ≤
            2 * ‖g_k - gStar‖ ^ 2 + 2 * ‖gStar + ζProj k ω‖ ^ 2 := by
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
            sq_nonneg (‖g_k - gStar‖ - ‖gStar + ζProj k ω‖)]
        have hsq2 : ‖g_k - gStar‖ ^ 2 ≤ (L * ‖q k ω - qStar‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hlip 2
        nlinarith
      have hC₂_nn : 0 ≤ C₂ * γ (k + 1) ^ 2 := by positivity
      have hquad_mul : C₂ * ‖Δ‖ ^ 2 ≤ βc k * ‖q k ω - qStar‖ ^ 2 + noiseSeq k ω := by
        rw [hΔ_norm]
        have h1 := mul_le_mul_of_nonneg_left hsplit_g hC₂_nn
        have h2 := mul_le_mul_of_nonneg_left hgz (by positivity : 0 ≤ C₂ * (2 * γ (k + 1) ^ 2))
        dsimp only [βc, noiseSeq]
        linarith
      rw [hΔ_inner] at hshrunk
      linarith

end Proposition1

end Papers.arxiv_2303_08164

end
