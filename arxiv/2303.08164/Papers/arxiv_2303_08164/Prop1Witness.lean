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

public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2303_08164.ProblemFormulation
public import Papers.arxiv_2303_08164.Prop1WitnessMeasure
public import Papers.arxiv_2303_08164.Prop1WitnessProcess
public import Papers.arxiv_2303_08164.StepErrorDecomposition

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2303_08164.ConvergenceAnalysis

/-!
# Multi-Bus Non-Vacuity Witness for Repaired Proposition 1

Constructs a concrete two-bus, two-DER (`n = 2, m = 2, d = 2`) closed-loop stochastic system with
non-diagonal true voltage sensitivity matrix `Sφ = !![1, 1 / 4; 0, 1]`, interior optimal setpoint
`!₂[0, 0]` on `[-2, 2]^2`, rank-deficient conditionally unbiased sensitivity estimates `Shat_k`,
nonzero null-space excitation vectors `ν_{k+1} ∈ nullSpace (Shat_k)` with non-degenerate
conditional random amplitudes `α_{k+1}`, and strictly positive Modification M2 shrunk-box
perturbations `ηLo_{k+1}, ηHi_{k+1}` satisfying every hypothesis and the almost-sure convergence
conclusion of `Papers.arxiv_2303_08164.prop1_ae_tendsto_optimalSetpointSet`.

## Main declarations

- `Papers.arxiv_2303_08164.witXi_condExp_zero`,
  `Papers.arxiv_2303_08164.witShat_condExp_eq`,
  `Papers.arxiv_2303_08164.witAlphaNu_condExp_zero`: conditional unbiasedness and martingale
  difference identities for the witness disturbance, sensitivity estimator, and null-space
  excitation processes.
- `Papers.arxiv_2303_08164.exists_prop1_repaired_nontrivial_witness`: non-vacuity witness
  inhabiting all hypotheses and the almost-sure convergence conclusion of repaired Proposition 1.

## Source correspondence

Anchored to `ACC_2023_Extended_Voltage_control.tex` (`v1`):
Section VI (`\label{prop:convergence_results}`, lines 465–540), verifying joint satisfiability of
the repaired Proposition 1 hypotheses in
`Papers.arxiv_2303_08164.prop1_ae_tendsto_optimalSetpointSet`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2303_08164

section Prop1Witness

/-! ### 1. Conditional Expectations for the Witness Processes -/

/-- The disturbance process `witXi k` has zero conditional expectation given
`witPreFiltration k`. -/
theorem witXi_condExp_zero (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ witTriple))[witXi k | witPreFiltration k]
      =ᵐ[Measure.infinitePi (fun _ : ℕ ↦ witTriple)] 0 := by
  have := isProbabilityMeasure_witTriple
  let μ : Measure (ℕ → WitTriple) := Measure.infinitePi (fun _ ↦ witTriple)
  have hm : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → WitTriple ↦ ω k) inferInstance]
      (witXi k) := by
    rw [witXi_def]
    exact ((measurable_of_countable (fun p : WitTriple ↦ witXiFun p.1)).comp
      (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hcond := condExp_indep_eq (measurable_pi_apply k).comap_le (witPreFiltration.le k) hm
    (wit_indep_eval_pre k)
  have hint : ∫ ω, witXi k ω ∂μ = 0 := by
    simp_rw [witXi_apply]
    rw [integral_witCoord k (fun p : WitTriple ↦ p.1) witXiFun
      (witTriple_fst_prob true) (witTriple_fst_prob false)]
    ext i; fin_cases i <;> simp <;> norm_num
  exact hcond.trans (EventuallyEq.of_eq (funext fun _ ↦ hint))

/-- The sensitivity estimator `witShat k` is conditionally unbiased for `witSφ` given
`witPostFiltration k`. -/
theorem witShat_condExp_eq (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ witTriple))[witShat k | witPostFiltration k]
      =ᵐ[Measure.infinitePi (fun _ : ℕ ↦ witTriple)] fun _ ↦ witSφ := by
  have := isProbabilityMeasure_witTriple
  let μ : Measure (ℕ → WitTriple) := Measure.infinitePi (fun _ ↦ witTriple)
  have hm : StronglyMeasurable[
      MeasurableSpace.comap (fun ω : ℕ → WitTriple ↦ (ω k).2.1) inferInstance] (witShat k) := by
    have hm_set : MeasurableSet[
        MeasurableSpace.comap (fun ω : ℕ → WitTriple ↦ (ω k).2.1) inferInstance]
        {ω : ℕ → WitTriple | (ω k).2.1 = true} :=
      (measurable_iff_comap_le.mpr le_rfl) (measurableSet_singleton true)
    have heq : witShat k = fun ω ↦
        if (ω k).2.1 = true then witShatFun true else witShatFun false := by
      ext ω i j; cases h21 : (ω k).2.1 <;> simp [h21]
    rw [heq]
    exact StronglyMeasurable.ite hm_set stronglyMeasurable_const stronglyMeasurable_const
  have hle : MeasurableSpace.comap (fun ω : ℕ → WitTriple ↦ (ω k).2.1) inferInstance ≤
      MeasurableSpace.pi :=
    ((measurable_of_countable (fun p : WitTriple ↦ p.2.1)).comp
      (measurable_pi_apply k)).comap_le
  have hcond := condExp_indep_eq hle (witPostFiltration.le k) hm (wit_indep_twoOne_post k)
  have hint : ∫ ω, witShat k ω ∂μ = witSφ := by
    simp_rw [witShat_apply]
    rw [integral_witCoord k (fun p : WitTriple ↦ p.2.1) witShatFun
      (witTriple_twoOne_prob true) (witTriple_twoOne_prob false)]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]; norm_num
  exact hcond.trans (EventuallyEq.of_eq (funext fun _ ↦ hint))

/-- The Modification M3 null-space excitation term has zero conditional expectation given
`witPreFiltration k`. -/
theorem witAlphaNu_condExp_zero (k : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ witTriple))[fun ω ↦
      if witPe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin 2))
      else witAlpha (k + 1) ω • witNu (k + 1) ω | witPreFiltration k]
      =ᵐ[Measure.infinitePi (fun _ : ℕ ↦ witTriple)] 0 := by
  have := isProbabilityMeasure_witTriple
  let μ : Measure (ℕ → WitTriple) := Measure.infinitePi (fun _ ↦ witTriple)
  by_cases hpe : (k + 1) % 2 = 0
  · have hzero : (fun ω : ℕ → WitTriple ↦
        if witPe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin 2))
        else witAlpha (k + 1) ω • witNu (k + 1) ω) = 0 := by
      ext ω i; simp [hpe]
    rw [hzero, condExp_zero]
  · let mPostTwoOne : MeasurableSpace (ℕ → WitTriple) :=
      witPreFiltration k ⊔
        MeasurableSpace.comap (fun ω : ℕ → WitTriple ↦ ((ω k).1, (ω k).2.1)) inferInstance
    have hmPost_le : mPostTwoOne ≤ MeasurableSpace.pi :=
      sup_le (witPreFiltration.le k) (measurable_iff_comap_le.mp
        ((measurable_of_countable (fun p : WitTriple ↦ (p.1, p.2.1))).comp
          (measurable_pi_apply k)))
    have hpre_le : witPreFiltration k ≤ mPostTwoOne := le_sup_left
    let u : (ℕ → WitTriple) → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      if witPe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin 2))
      else witAlpha (k + 1) ω • witNu (k + 1) ω
    let r : (ℕ → WitTriple) → ℝ := fun ω ↦ if (ω k).2.2 then 1 else -1
    let g : (ℕ → WitTriple) → EuclideanSpace ℝ (Fin 2) := fun ω ↦
      (1 / ((k + 1 : ℕ) + 1 : ℝ)) • witNuFun (ω k).2.1
    have hu_eq : u = r • g := by
      ext ω i
      simp [u, r, g, hpe, smul_smul, mul_comm]
    have hr_m : StronglyMeasurable[
        MeasurableSpace.comap (fun ω : ℕ → WitTriple ↦ (ω k).2.2) inferInstance] r :=
      ((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
        (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
    have hr_int : Integrable r μ := Integrable.of_bound
      ((measurable_of_countable (fun p : WitTriple ↦ if p.2.2 then (1 : ℝ) else -1)).comp
        (measurable_pi_apply k)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        simp only [r, Real.norm_eq_abs]; cases h22 : (ω k).2.2 <;> norm_num)
    have hr_mean : ∫ ω, r ω ∂μ = 0 := by
      change ∫ ω, (fun b : Bool ↦ if b then (1 : ℝ) else -1) (ω k).2.2 ∂μ = 0
      rw [integral_witCoord k (fun p : WitTriple ↦ p.2.2)
        (fun b : Bool ↦ if b then (1 : ℝ) else -1)
        (witTriple_twoTwo_prob true) (witTriple_twoTwo_prob false)]
      norm_num
    have hr_cond : μ[r | mPostTwoOne] =ᵐ[μ] 0 :=
      (condExp_indep_eq
        ((measurable_of_countable (fun p : WitTriple ↦ p.2.2)).comp
          (measurable_pi_apply k)).comap_le
        hmPost_le hr_m (wit_indep_twoTwo_post_twoOne k)).trans
        (EventuallyEq.of_eq (funext fun _ ↦ hr_mean))
    have hg_m : StronglyMeasurable[mPostTwoOne] g := by
      have hm : Measurable[mPostTwoOne]
          (fun ω : ℕ → WitTriple ↦ ((ω k).1, (ω k).2.1)) :=
        measurable_iff_comap_le.mpr le_sup_right
      exact ((measurable_of_countable (fun p : Bool × Bool ↦
        (1 / ((k + 1 : ℕ) + 1 : ℝ)) • witNuFun p.2)).comp hm).stronglyMeasurable
    have hg_bd : ∀ ω, ‖g ω‖ ≤ 1 := fun ω ↦ by
      dsimp only [g]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hc : (1 / ((k + 1 : ℕ) + 1 : ℝ)) ≤ 1 := by
        push_cast; exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
          (by positivity)
      have hnu : ‖witNuFun (ω k).2.1‖ ≤ 1 := by
        refine le_of_sq_le_sq ?_ (by norm_num)
        cases (ω k).2.1 <;> simp [EuclideanSpace.real_norm_sq_eq]
      exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans (by simpa using hnu)
    have hrg_int : Integrable (r • g) μ := by
      refine Integrable.of_bound ((hr_int.aestronglyMeasurable).smul
        ((hg_m.mono hmPost_le).aestronglyMeasurable)) 1
        (ae_of_all _ fun ω ↦ ?_)
      change ‖r ω • g ω‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs,
        show |r ω| = 1 by dsimp only [r]; cases h22 : (ω k).2.2 <;> norm_num, one_mul]
      exact hg_bd ω
    have hpull := condExp_smul_of_aestronglyMeasurable_right hr_int hrg_int
      hg_m.aestronglyMeasurable
    have hcond_post : μ[u | mPostTwoOne] =ᵐ[μ] 0 := by
      rw [hu_eq]
      filter_upwards [hpull, hr_cond] with ω h1 h2
      change μ[r • g | mPostTwoOne] ω = 0
      rw [h1]
      change μ[r | mPostTwoOne] ω • g ω = 0
      rw [h2, Pi.zero_apply, zero_smul]
    have htw := condExp_condExp_of_le hpre_le hmPost_le (f := u) (μ := μ)
    have h0 := condExp_congr_ae (m := witPreFiltration k) hcond_post
    filter_upwards [htw, h0] with ω h1 h2
    change μ[u | witPreFiltration k] ω = 0
    rw [← h1, h2, condExp_zero, Pi.zero_apply]

/-! ### 2. Main Non-Vacuity Witness for Repaired Proposition 1 -/

/-- **Multi-bus non-vacuity witness for repaired Proposition 1**: constructs a concrete two-bus,
two-DER (`n = 2, m = 2, d = 2`) closed-loop stochastic system with non-diagonal true sensitivity
`Sφ = !![1, 1 / 4; 0, 1]`, interior optimal setpoint `qStar = !₂[0, 0] ∈ [-2, 2]^2`, non-optimal
initial setpoint `q₀ = !₂[-1 / 2, -1 / 2]`, rank-one conditionally unbiased sensitivity estimates
`Shat k` (non-degenerate, `Shat k ≠ᵐ Sφ`), nonzero null-space excitations
`ν (k + 1) ∈ nullSpace (Shat k)` with non-degenerate conditional amplitudes `α (k + 1)`, and
strictly positive Modification M2 shrunk perturbations `ηLo (k + 1), ηHi (k + 1)` satisfying every
hypothesis and the almost-sure convergence conclusion of `prop1_ae_tendsto_optimalSetpointSet`. -/
theorem exists_prop1_repaired_nontrivial_witness :
    ∃ (Sφ Sw : Matrix (Fin 2) (Fin 2) ℝ)
      (μc vStar l u : EuclideanSpace ℝ (Fin 2)) (σ σφ σν a₂ : ℝ) (γ : ℕ → ℝ)
      (μ : Measure (ℕ → Bool × Bool × Bool)) (𝒢 ℱ : Filtration ℕ MeasurableSpace.pi)
      (ξ v q ηLo ηHi ν : ℕ → (ℕ → Bool × Bool × Bool) → EuclideanSpace ℝ (Fin 2))
      (Shat : ℕ → (ℕ → Bool × Bool × Bool) → Matrix (Fin 2) (Fin 2) ℝ)
      (pe : ℕ → (ℕ → Bool × Bool × Bool) → Bool)
      (α b : ℕ → (ℕ → Bool × Bool × Bool) → ℝ),
      Sφ 0 1 ≠ 0 ∧ IsProbabilityMeasure μ ∧
      (∀ k, 𝒢 k ≤ ℱ k) ∧
      IsRobbinsMonroStepSize (fun k ↦ γ (k + 1)) ∧
      (∀ ω, q 0 ω ∈ reactivePowerBox l u) ∧
      (∀ ω, q 0 ω ∉ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u) ∧
      StronglyAdapted 𝒢 q ∧ StronglyAdapted ℱ v ∧
      (∀ k ω, v k ω = linearVoltageMap Sφ Sw μc (q k ω) (ξ k ω)) ∧
      (∀ k, Integrable (ξ k) μ) ∧
      (∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ) ∧
      (∀ k, μ[ξ k | 𝒢 k] =ᵐ[μ] 0) ∧
      0 < σ ∧ (∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ σ) ∧ (∀ k, 0 < ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ) ∧
      (∀ k, Integrable (fun ω ↦ Shat k ω - Sφ) μ) ∧
      (∀ k, Integrable (fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2) μ) ∧
      (∀ k, μ[Shat k | ℱ k] =ᵐ[μ] fun _ ↦ Sφ) ∧
      0 < σφ ∧ (∀ k, μ[fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σφ) ∧
      (∀ k, ¬ (Shat k =ᵐ[μ] fun _ ↦ Sφ)) ∧
      0 < a₂ ∧ a₂ < 1 ∧
      (∀ k ω i, 0 ≤ ηLo (k + 1) ω i ∧ ηLo (k + 1) ω i ≤ a₂ * |l i - q k ω i|) ∧
      (∀ k ω i, 0 ≤ ηHi (k + 1) ω i ∧ ηHi (k + 1) ω i ≤ a₂ * |u i - q k ω i|) ∧
      (∀ i, 0 < ηLo 1 (fun _ ↦ (true, true, true)) i ∧
        0 < ηHi 1 (fun _ ↦ (true, true, true)) i) ∧
      (∀ k ω, ν (k + 1) ω ∈ nullSpace (Shat k ω) ∧ ν (k + 1) ω ≠ 0) ∧
      (∀ k ω, pe (k + 1) ω = false → 0 ≤ b (k + 1) ω ∧ |α (k + 1) ω| ≤ b (k + 1) ω ∧
        modifiedStepTilde (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
          (ηLo (k + 1) ω) (ηHi (k + 1) ω) + (γ (k + 1) * b (k + 1) ω) • ν (k + 1) ω ∈
            reactivePowerBox (l - q k ω) (u - q k ω) ∧
        modifiedStepTilde (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
          (ηLo (k + 1) ω) (ηHi (k + 1) ω) - (γ (k + 1) * b (k + 1) ω) • ν (k + 1) ω ∈
            reactivePowerBox (l - q k ω) (u - q k ω)) ∧
      (∀ k, Integrable (fun ω ↦ if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin 2))
        else α (k + 1) ω • ν (k + 1) ω) μ) ∧
      (∀ k, Integrable (fun ω ↦ ‖if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin 2))
        else α (k + 1) ω • ν (k + 1) ω‖ ^ 2) μ) ∧
      (∀ k, μ[fun ω ↦ if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin 2))
        else α (k + 1) ω • ν (k + 1) ω | 𝒢 k] =ᵐ[μ] 0) ∧
      0 < σν ∧
      (∀ k, ∫ ω, ‖if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin 2))
        else α (k + 1) ω • ν (k + 1) ω‖ ^ 2 ∂μ ≤ σν) ∧
      (∀ k, k % 2 = 0 → 0 < ∫ ω, ‖if pe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin 2))
        else α (k + 1) ω • ν (k + 1) ω‖ ^ 2 ∂μ) ∧
      (∀ k ω, q (k + 1) ω =
        onlineFeedbackNext (pe (k + 1) ω) (γ (k + 1)) 0 (Shat k ω) (vStar - v k ω) 0 (q k ω) l u
          (ηLo (k + 1) ω) (ηHi (k + 1) ω) (α (k + 1) ω) (ν (k + 1) ω)) ∧
      (∀ᵐ ω ∂μ, ∃ qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u,
        Tendsto (fun k ↦ q k ω) atTop (𝓝 qStar)) := by
  have := isProbabilityMeasure_witTriple
  let μ : Measure (ℕ → WitTriple) := Measure.infinitePi (fun _ ↦ witTriple)
  let Sw : Matrix (Fin 2) (Fin 2) ℝ := 1
  let 𝒢 : Filtration ℕ MeasurableSpace.pi := witPreFiltration
  let ℱ : Filtration ℕ MeasurableSpace.pi := witPostFiltration
  let v : ℕ → (ℕ → WitTriple) → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ linearVoltageMap witSφ Sw witMu (witQ k ω) (witXi k ω)
  let ηLo : ℕ → (ℕ → WitTriple) → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ if k = 0 then 0 else witEtaLo (witQ (k - 1) ω)
  let ηHi : ℕ → (ℕ → WitTriple) → EuclideanSpace ℝ (Fin 2) :=
    fun k ω ↦ if k = 0 then 0 else witEtaHi (witQ (k - 1) ω)
  have hSφ01 : witSφ 0 1 ≠ 0 := by simp
  have hγ : IsRobbinsMonroStepSize (fun k ↦ witGamma (k + 1)) := by
    have hrm := (isRobbinsMonroStepSize_one_div_succ.shift 1).const_mul
      (by norm_num : (0 : ℝ) < 1 / 64)
    rw [isRobbinsMonroStepSize_iff] at hrm ⊢
    have heq : ∀ k : ℕ, witGamma (k + 1) = (1 / 64 : ℝ) * (1 / (((k + 1 : ℕ) : ℝ) + 1)) :=
      fun k ↦ by rw [witGamma_apply]; push_cast; field_simp
    simp_rw [heq]
    exact hrm
  have hv_adp : StronglyAdapted ℱ v := fun k ↦ by
    have hq_f : StronglyMeasurable[ℱ k] (witQ k) :=
      (witQ_stronglyAdapted k).mono (witPreFiltration_le_witPostFiltration k)
    have hxi_m : Measurable[ℱ k] (fun ω : ℕ → WitTriple ↦ (ω k).1) :=
      measurable_iff_comap_le.mpr ((witPostFiltration_apply k).symm ▸ le_sup_right)
    have hxi_f : StronglyMeasurable[ℱ k] (fun ω : ℕ → WitTriple ↦ witXiFun (ω k).1) :=
      ((measurable_of_countable witXiFun).comp hxi_m).stronglyMeasurable
    have hsum : v k = fun ω ↦ witSφ.toEuclideanLin (witQ k ω) + witXiFun (ω k).1 + witMu := by
      ext ω i; simp [v, linearVoltageMap_apply, Sw, Matrix.toEuclideanLin]
    rw [hsum]
    exact (((witSφ.toEuclideanLin.toContinuousLinearMap.continuous.comp_stronglyMeasurable
      hq_f).add hxi_f)).add stronglyMeasurable_const
  have hxi_sq_val : ∀ k ω, ‖witXi k ω‖ ^ 2 = 1 / 8 := fun k ω ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    cases h1 : (ω k).1 <;> simp [Fin.sum_univ_two, h1] <;> norm_num
  have hxi_int : ∀ k, Integrable (witXi k) μ := fun k ↦ by
    have hm : Measurable (witXi k) := by
      rw [witXi_def]
      exact (measurable_of_countable (fun p : WitTriple ↦ witXiFun p.1)).comp
        (measurable_pi_apply k)
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    nlinarith [hxi_sq_val k ω, norm_nonneg (witXi k ω)]
  have hxi_sq_int : ∀ k, Integrable (fun ω ↦ ‖witXi k ω‖ ^ 2) μ := fun k ↦ by
    simp_rw [hxi_sq_val]; exact integrable_const _
  have hxi_var : ∀ k, ∫ ω, ‖witXi k ω‖ ^ 2 ∂μ ≤ 1 / 8 := fun k ↦ by
    simp_rw [hxi_sq_val]; simp
  have hxi_pos : ∀ k, 0 < ∫ ω, ‖witXi k ω‖ ^ 2 ∂μ := fun k ↦ by
    simp_rw [hxi_sq_val]; simp
  have hshat_norm_le : ∀ b : Bool, ‖witShatFun b - witSφ‖ ≤ 2 := fun b ↦ by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    cases b
    · have h0 : ((witShatFun false - witSφ).toEuclideanLin x) 0 = -x 0 + (1 / 4 : ℝ) * x 1 := by
        simp only [witShatFun_false, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, witSφ_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        ring
      have h1 : ((witShatFun false - witSφ).toEuclideanLin x) 1 = x 1 := by
        simp only [witShatFun_false, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, witSφ_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        ring
      change ((witShatFun false - witSφ).toEuclideanLin x) 0 ^ 2 +
          ((witShatFun false - witSφ).toEuclideanLin x) 1 ^ 2 ≤ 2 ^ 2 * (x 0 ^ 2 + x 1 ^ 2)
      rw [h0, h1]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    · have h0 : ((witShatFun true - witSφ).toEuclideanLin x) 0 = x 0 - (1 / 4 : ℝ) * x 1 := by
        simp only [witShatFun_true, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, witSφ_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        ring
      have h1 : ((witShatFun true - witSφ).toEuclideanLin x) 1 = -x 1 := by
        simp only [witShatFun_true, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, witSφ_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        ring
      change ((witShatFun true - witSφ).toEuclideanLin x) 0 ^ 2 +
          ((witShatFun true - witSφ).toEuclideanLin x) 1 ^ 2 ≤ 2 ^ 2 * (x 0 ^ 2 + x 1 ^ 2)
      rw [h0, h1]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
  have hshat_int : ∀ k, Integrable (fun ω ↦ witShat k ω - witSφ) μ := fun k ↦ by
    have hm_set : MeasurableSet {ω : ℕ → WitTriple | (ω k).2.1 = true} :=
      ((measurable_of_countable (fun p : WitTriple ↦ p.2.1)).comp (measurable_pi_apply k))
        (measurableSet_singleton true)
    have heq : (fun ω ↦ witShat k ω - witSφ) = fun ω ↦
        if (ω k).2.1 = true then witShatFun true - witSφ else witShatFun false - witSφ := by
      ext ω i j; cases h21 : (ω k).2.1 <;> simp [h21]
    have hsm : StronglyMeasurable (fun ω ↦ witShat k ω - witSφ) := by
      rw [heq]
      exact StronglyMeasurable.ite hm_set stronglyMeasurable_const stronglyMeasurable_const
    exact Integrable.of_bound hsm.aestronglyMeasurable 2
      (ae_of_all _ fun ω ↦ by rw [witShat_apply]; exact hshat_norm_le (ω k).2.1)
  have hshat_sq_int : ∀ k, Integrable (fun ω ↦ ‖witShat k ω - witSφ‖ ^ 2) μ := fun k ↦
    Integrable.of_bound
      ((measurable_of_countable (fun p : WitTriple ↦ ‖witShatFun p.2.1 - witSφ‖ ^ 2)).comp
        (measurable_pi_apply k)).aestronglyMeasurable 4 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), witShat_apply]
        have hle := hshat_norm_le (ω k).2.1
        nlinarith [norm_nonneg (witShatFun (ω k).2.1 - witSφ)])
  have hshat_cond_var : ∀ k, μ[fun ω ↦ ‖witShat k ω - witSφ‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ 4 :=
    fun k ↦ by
    have hmono := condExp_mono (m := ℱ k) (hshat_sq_int k) (integrable_const (4 : ℝ))
      (ae_of_all _ fun ω ↦ by
        dsimp only
        rw [witShat_apply]
        have hle := hshat_norm_le (ω k).2.1
        nlinarith [norm_nonneg (witShatFun (ω k).2.1 - witSφ)])
    exact hmono.trans_eq (EventuallyEq.of_eq (condExp_const (ℱ.le k) (4 : ℝ)))
  have hshat_ne : ∀ k, ¬ (witShat k =ᵐ[μ] fun _ ↦ witSφ) := fun k heq ↦ by
    obtain ⟨ω, hω⟩ := heq.exists
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hω
    cases hb : (ω k).2.1 <;> simp [hb] at h00
  have hη_pos : ∀ i : Fin 2, 0 < ηLo 1 (fun _ ↦ (true, true, true)) i ∧
      0 < ηHi 1 (fun _ ↦ (true, true, true)) i := fun i ↦ by
    fin_cases i <;>
    · simp only [ηLo, ηHi, one_ne_zero, ↓reduceIte, witEtaLo_apply, witEtaHi_apply,
        Nat.sub_self, witQ_zero, witQ₀_apply]
      norm_num
  let uPert : ℕ → (ℕ → WitTriple) → EuclideanSpace ℝ (Fin 2) := fun k ω ↦
    if witPe (k + 1) ω then (0 : EuclideanSpace ℝ (Fin 2))
    else witAlpha (k + 1) ω • witNu (k + 1) ω
  have hu_bd : ∀ k ω, ‖uPert k ω‖ ^ 2 ≤ 1 := fun k ω ↦ by
    dsimp only [uPert]
    split_ifs with hpe
    · norm_num
    · rw [norm_smul, Real.norm_eq_abs, mul_pow]
      have hα : |witAlpha (k + 1) ω| ≤ 1 := by
        simp only [witAlpha_succ]
        have hc : (1 / (((k + 1 : ℕ) : ℝ) + 1)) ≤ 1 := by
          push_cast
          exact div_le_one_of_le₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
            (by positivity)
        split_ifs
        · norm_num
        · rw [one_mul, abs_of_pos (by positivity)]
          exact hc
        · rw [neg_mul, one_mul, abs_neg, abs_of_pos (by positivity)]
          exact hc
      have hν : ‖witNu (k + 1) ω‖ ^ 2 = 1 := by
        rw [witNu_succ, EuclideanSpace.real_norm_sq_eq]
        cases h21 : (ω k).2.1 <;> simp [Fin.sum_univ_two]
      have hα2 : |witAlpha (k + 1) ω| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (witAlpha (k + 1) ω)]
      rw [hν, mul_one]
      exact hα2
  have hu_int : ∀ k, Integrable (uPert k) μ := fun k ↦ by
    have hm : Measurable (uPert k) := by
      by_cases hpe : (k + 1) % 2 = 0
      · have heq : uPert k = 0 := by ext ω i; simp [uPert, hpe]
        rw [heq]; exact measurable_const
      · have heq : uPert k = (fun p : WitTriple ↦
            ((if p.2.2 then (1 : ℝ) else -1) * (1 / ((k + 1 : ℕ) + 1 : ℝ))) • witNuFun p.2.1) ∘
            (fun ω : ℕ → WitTriple ↦ ω k) := by
          ext ω i; simp [uPert, hpe]
        rw [heq]
        exact (measurable_of_countable _).comp (measurable_pi_apply k)
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      refine le_of_sq_le_sq ?_ (by norm_num)
      linarith [hu_bd k ω])
  have hu_sq_int : ∀ k, Integrable (fun ω ↦ ‖uPert k ω‖ ^ 2) μ := fun k ↦
    Integrable.of_bound ((hu_int k).aestronglyMeasurable.norm.pow 2) 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hu_bd k ω)
  have hu_var : ∀ k, ∫ ω, ‖uPert k ω‖ ^ 2 ∂μ ≤ 1 := fun k ↦
    (integral_mono (hu_sq_int k) (integrable_const _) (hu_bd k)).trans_eq (by simp)
  have hu_pos : ∀ k, k % 2 = 0 → 0 < ∫ ω, ‖uPert k ω‖ ^ 2 ∂μ := fun k hk ↦ by
    have hpe_ω : ∀ ω, witPe (k + 1) ω = false := fun ω ↦ by simp; omega
    have hlow : ∀ ω, (1 / ((k + 1 : ℕ) + 1 : ℝ)) ^ 2 ≤ ‖uPert k ω‖ ^ 2 := fun ω ↦ by
      dsimp only [uPert]
      simp only [hpe_ω ω, Bool.false_eq_true, ↓reduceIte, norm_smul, Real.norm_eq_abs, mul_pow]
      have hα : |witAlpha (k + 1) ω| = 1 / ((k + 1 : ℕ) + 1 : ℝ) := by
        have h1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [witAlpha_succ, h1, ↓reduceIte]
        rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / ((k + 1 : ℕ) + 1 : ℝ)))]
        cases (ω k).2.2 <;> norm_num
      have hν : ‖witNu (k + 1) ω‖ ^ 2 = 1 := by
        rw [witNu_succ, EuclideanSpace.real_norm_sq_eq]
        cases h21 : (ω k).2.1 <;> simp [Fin.sum_univ_two]
      rw [hα, hν, mul_one]
    have hpos_c : (0 : ℝ) < (1 / ((k + 1 : ℕ) + 1 : ℝ)) ^ 2 := by positivity
    have hconst : (1 / ((k + 1 : ℕ) + 1 : ℝ)) ^ 2 =
        ∫ _ : ℕ → WitTriple, (1 / ((k + 1 : ℕ) + 1 : ℝ)) ^ 2 ∂μ := by
      simp [integral_const, probReal_univ]
    exact hpos_c.trans_le (hconst ▸ integral_mono (integrable_const _) (hu_sq_int k) hlow)
  have hm3 : ∀ k ω,
      0 ≤ witB (k + 1) ω ∧ |witAlpha (k + 1) ω| ≤ witB (k + 1) ω ∧
      modifiedStepTilde (witGamma (k + 1)) 0 (witShat k ω) (witVStar - v k ω) 0 (witQ k ω)
        witL witU (ηLo (k + 1) ω) (ηHi (k + 1) ω) +
          (witGamma (k + 1) * witB (k + 1) ω) • witNu (k + 1) ω ∈
          reactivePowerBox (witL - witQ k ω) (witU - witQ k ω) ∧
      modifiedStepTilde (witGamma (k + 1)) 0 (witShat k ω) (witVStar - v k ω) 0 (witQ k ω)
        witL witU (ηLo (k + 1) ω) (ηHi (k + 1) ω) -
          (witGamma (k + 1) * witB (k + 1) ω) • witNu (k + 1) ω ∈
          reactivePowerBox (witL - witQ k ω) (witU - witQ k ω) := fun k ω ↦ by
    have hm := wit_m3_headroom k (witQ k ω) (ω k) (witQ_abs_le_five_fourths k ω)
    have hηL : ηLo (k + 1) ω = witEtaLo (witQ k ω) := by simp [ηLo]
    have hηH : ηHi (k + 1) ω = witEtaHi (witQ k ω) := by simp [ηHi]
    have hnu : witNu (k + 1) ω = witNuFun (ω k).2.1 := witNu_succ k ω
    have hb : witB (k + 1) ω = witB (k + 1) (fun _ ↦ ω k) := by simp
    have hα : witAlpha (k + 1) ω = witAlpha (k + 1) (fun _ ↦ ω k) := by simp
    have hv : v k ω = linearVoltageMap witSφ 1 witMu (witQ k ω) (witXiFun (ω k).1) := by
      simp [v, Sw]
    have hsh : witShat k ω = witShatFun (ω k).2.1 := witShat_apply k ω
    rwa [hηL, hηH, hnu, hb, hα, hv, hsh]
  have hconv := prop1_ae_tendsto_optimalSetpointSet_of_uniform_nullspace_var
    witSφ Sw witMu witVStar witL witU witGamma 𝒢 ℱ witXi v witQ ηLo ηHi witNu witShat
    witPe witAlpha witB witPreFiltration_le_witPostFiltration hγ (fun ω ↦ witQ_mem_box 0 ω)
    witQ_stronglyAdapted hv_adp (fun _ _ ↦ rfl) hxi_int hxi_sq_int witXi_condExp_zero
    hxi_var hshat_int hshat_sq_int witShat_condExp_eq hshat_cond_var
    (by norm_num : (1 / 2 : ℝ) < 1)
    (fun k ω i ↦ by
      simp only [ηLo, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      exact (wit_eta_bounds (witQ k ω)).1 i)
    (fun k ω i ↦ by
      simp only [ηHi, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      exact (wit_eta_bounds (witQ k ω)).2 i)
    (fun k ω _ ↦ hm3 k ω)
    hu_int hu_sq_int witAlphaNu_condExp_zero hu_var
    (fun k ω ↦ by
      simpa [ηLo, ηHi, v, Sw] using witStep_eq_succ k ω)
  have hq₀_not_opt : ∀ ω : ℕ → WitTriple,
      witQ 0 ω ∉ optimalSetpointSet (voltageRegMeanObj witSφ witMu witVStar) witL witU := by
    intro ω hopt
    rw [witQ_zero, mem_optimalSetpointSet_iff] at hopt
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ reactivePowerBox witL witU := by
      rw [mem_reactivePowerBox_iff]
      intro i
      fin_cases i <;> simp
    have hle := hopt.2 0 h0_mem
    have hval0 : voltageRegMeanObj witSφ witMu witVStar 0 = 0 := by
      rw [voltageRegMeanObj_apply, map_zero, zero_add]
      have hsub : witVStar - witMu = 0 := by
        ext i
        fin_cases i <;> simp
      rw [hsub, norm_zero]
      norm_num
    have hvalQ₀ : (0 : ℝ) < voltageRegMeanObj witSφ witMu witVStar witQ₀ := by
      rw [voltageRegMeanObj_apply]
      have hne : witVStar - (witSφ.toEuclideanLin witQ₀ + witMu) ≠ 0 := by
        intro h0
        have h0_coord := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] at h0_coord
        norm_num at h0_coord
      have hnorm_pos : 0 < ‖witVStar - (witSφ.toEuclideanLin witQ₀ + witMu)‖ :=
        norm_pos_iff.mpr hne
      positivity
    linarith
  refine ⟨witSφ, Sw, witMu, witVStar, witL, witU, 1 / 8, 4, 1, 1 / 2, witGamma, μ, 𝒢, ℱ,
    witXi, v, witQ, ηLo, ηHi, witNu, witShat, witPe, witAlpha, witB,
    hSφ01, inferInstance, witPreFiltration_le_witPostFiltration, hγ,
    fun ω ↦ witQ_mem_box 0 ω, hq₀_not_opt,
    witQ_stronglyAdapted, hv_adp, fun _ _ ↦ rfl, hxi_int, hxi_sq_int, witXi_condExp_zero,
    by norm_num, hxi_var, hxi_pos, hshat_int, hshat_sq_int, witShat_condExp_eq,
    by norm_num, hshat_cond_var, hshat_ne, by norm_num, by norm_num,
    fun k ω i ↦ by
      simp only [ηLo, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      exact (wit_eta_bounds (witQ k ω)).1 i,
    fun k ω i ↦ by
      simp only [ηHi, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      exact (wit_eta_bounds (witQ k ω)).2 i,
    hη_pos,
    fun k ω ↦ by
      rw [witNu_succ, witShat_apply]
      exact ⟨witNu_mem_nullSpace (ω k).2.1, witNu_ne_zero (ω k).2.1⟩,
    fun k ω _ ↦ hm3 k ω,
    hu_int, hu_sq_int, witAlphaNu_condExp_zero, by norm_num, hu_var, hu_pos,
    fun k ω ↦ by simpa [ηLo, ηHi, v, Sw] using witStep_eq_succ k ω,
    hconv⟩

end Prop1Witness

end Papers.arxiv_2303_08164

end
