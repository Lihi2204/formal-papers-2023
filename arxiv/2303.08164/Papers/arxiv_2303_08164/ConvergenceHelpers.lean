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
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2303_08164.ProblemFormulation
public import Papers.arxiv_2303_08164.StepErrorDecomposition

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Martingale.Convergence

/-!
# Convergence Analysis Helpers for Online Feedback Optimization

Auxiliary analytical and probabilistic theorems supporting the repaired Proposition 1
(`\label{prop:convergence_results}`, lines 465–540) in Section VI (`\label{sec:stabilityAnalysis}`,
lines 406–540) of Domínguez-García, Zholbaryssov, Amuda, and Ajala, *An Online Feedback
Optimization Approach to Voltage Regulation in Inverter-Based Power Distribution Networks*
(`arXiv:2303.08164v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Robbins–Siegmund descent convergence**:
   `Papers.arxiv_2303_08164.ae_tendsto_optimalSetpointSet_of_rs_step` establishes almost-sure
   convergence of box-feasible iterates to `Papers.arxiv_2303_08164.optimalSetpointSet` from a
   stochastic supermartingale-type quadratic descent inequality with summable perturbations and
   martingale-difference inner-product noise.
2. **Closed-loop projection error moment bounds**:
   `Papers.arxiv_2303_08164.prop1_proj_error_props` establishes conditional unbiasedness and
   uniform second-moment bounds for the unperturbed closed-loop feedback step error under
   conditionally zero-mean bounded-variance disturbances and conditionally unbiased bounded-MSE
   sensitivity estimates.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2303_08164

/-! ### 1. Matrix Operator-Norm, Box-Bound, and Conditional Second-Moment Helpers -/

section Helpers

private noncomputable def matTransCLM (n m : ℕ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Mᵀ.toEuclideanLin.toContinuousLinearMap
      map_add' := fun A B ↦ by
        ext y i
        simp [Matrix.transpose_add, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      map_smul' := fun c A ↦ by
        ext y i
        simp [Matrix.transpose_smul, Matrix.toEuclideanLin, Matrix.toLpLin_apply] }

private lemma l2_opNorm_transpose_mulVec_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖Mᵀ.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  have h1 : ‖Mᵀ.toEuclideanLin x‖ ≤ ‖Mᵀ‖ * ‖x‖ := Mᵀ.l2_opNorm_mulVec x
  have hct : Mᵀ = Mᴴ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  rwa [hct, Matrix.l2_opNorm_conjTranspose] at h1

private lemma box_norm_le_radius {m : ℕ} {l u q : EuclideanSpace ℝ (Fin m)}
    (hq : q ∈ reactivePowerBox l u) :
    ‖q‖ ≤ √(∑ i : Fin m, (max |l i| |u i|) ^ 2) := by
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [mem_reactivePowerBox_iff] at hq
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hqi : |q i| ≤ max |l i| |u i| := abs_le.mpr
    ⟨by linarith [(hq i).1, neg_abs_le (l i), le_max_left |l i| |u i|],
      (hq i).2.trans ((le_abs_self (u i)).trans (le_max_right _ _))⟩
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hqi 2

private lemma condExp_integrable_mul_of_condExp_le {Ω : Type*} {mF mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (hmF : mF ≤ mΩ) [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} {c : ℝ} (hX_int : Integrable X μ) (hX_nn : ∀ ω, 0 ≤ X ω)
    (hX_cond : μ[X | mF] ≤ᵐ[μ] fun _ ↦ c)
    (hY_meas : StronglyMeasurable[mF] Y) (hY_int : Integrable Y μ) (hY_nn : ∀ ω, 0 ≤ Y ω) :
    Integrable (fun ω ↦ X ω * Y ω) μ ∧ ∫ ω, X ω * Y ω ∂μ ≤ c * ∫ ω, Y ω ∂μ := by
  have hc : 0 ≤ c := by
    have h0 : 0 ≤ᵐ[μ] μ[X | mF] := condExp_nonneg (ae_of_all _ hX_nn)
    obtain ⟨ω, hω⟩ := (h0.and hX_cond).exists
    exact hω.1.trans hω.2
  let YN : ℕ → Ω → ℝ := fun N ω ↦ min (Y ω) (N : ℝ)
  have hYN_meas : ∀ N, StronglyMeasurable[mF] (YN N) := fun N ↦
    (hY_meas.measurable.min measurable_const).stronglyMeasurable
  have hYN_nn : ∀ N ω, 0 ≤ YN N ω := fun N ω ↦ le_min (hY_nn ω) (Nat.cast_nonneg N)
  have hYN_bd : ∀ N ω, ‖YN N ω‖ ≤ (N : ℝ) := fun N ω ↦ by
    rw [Real.norm_of_nonneg (hYN_nn N ω)]
    exact min_le_right _ _
  have hXYN_int : ∀ N, Integrable (fun ω ↦ X ω * YN N ω) μ := fun N ↦ by
    have hcomm : (fun ω ↦ X ω * YN N ω) = fun ω ↦ YN N ω * X ω := funext fun ω ↦ mul_comm _ _
    rw [hcomm]
    exact hX_int.bdd_mul ((hYN_meas N).mono hmF).aestronglyMeasurable (ae_of_all _ (hYN_bd N))
  have hXYN_le : ∀ N, ∫ ω, X ω * YN N ω ∂μ ≤ c * ∫ ω, Y ω ∂μ := fun N ↦ by
    have hpull := condExp_stronglyMeasurable_mul_of_bound hmF (hYN_meas N) hX_int (N : ℝ)
      (ae_of_all _ (hYN_bd N))
    have hcomm : (fun ω ↦ X ω * YN N ω) = fun ω ↦ YN N ω * X ω := funext fun ω ↦ mul_comm _ _
    have hcond_le : μ[fun ω ↦ YN N ω * X ω | mF] ≤ᵐ[μ] fun ω ↦ c * YN N ω := by
      filter_upwards [hpull, hX_cond] with ω h1 h2
      change μ[YN N * X | mF] ω ≤ c * YN N ω
      rw [h1, Pi.mul_apply, mul_comm (YN N ω) (μ[X | mF] ω)]
      exact mul_le_mul_of_nonneg_right h2 (hYN_nn N ω)
    have hYN_int : Integrable (YN N) μ :=
      hY_int.mono' ((hYN_meas N).mono hmF).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hYN_nn N ω)]; exact min_le_left _ _)
    calc ∫ ω, X ω * YN N ω ∂μ
        = ∫ ω, YN N ω * X ω ∂μ := by rw [hcomm]
      _ = ∫ ω, μ[fun ω' ↦ YN N ω' * X ω' | mF] ω ∂μ := (integral_condExp hmF).symm
      _ ≤ ∫ ω, c * YN N ω ∂μ :=
          integral_mono_ae integrable_condExp (hYN_int.const_mul c) hcond_le
      _ = c * ∫ ω, YN N ω ∂μ := integral_const_mul c _
      _ ≤ c * ∫ ω, Y ω ∂μ :=
          mul_le_mul_of_nonneg_left (integral_mono hYN_int hY_int fun ω ↦ min_le_left _ _) hc
  have h_aesm : AEStronglyMeasurable (fun ω ↦ X ω * Y ω) μ :=
    hX_int.aestronglyMeasurable.mul (hY_meas.mono hmF).aestronglyMeasurable
  have hmono : ∀ ω, Monotone (fun N : ℕ ↦ ENNReal.ofReal (X ω * YN N ω)) := fun ω i j hij ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (Nat.cast_le.mpr hij)) (hX_nn ω))
  have htend : ∀ ω, Tendsto (fun N : ℕ ↦ ENNReal.ofReal (X ω * YN N ω))
      atTop (𝓝 (ENNReal.ofReal (X ω * Y ω))) := fun ω ↦ by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (Y ω)
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ by
      simp [YN, min_eq_left (hN₀.trans (Nat.cast_le.mpr hN))]⟩)
  have htend_lint : Tendsto (fun N : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (X ω * YN N ω) ∂μ) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (X ω * Y ω) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun N ↦ (hXYN_int N).aemeasurable.ennreal_ofReal) (ae_of_all _ hmono) (ae_of_all _ htend)
  have hbound_lint : ∀ N : ℕ,
      ∫⁻ ω, ENNReal.ofReal (X ω * YN N ω) ∂μ ≤ ENNReal.ofReal (c * ∫ ω, Y ω ∂μ) := fun N ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hXYN_int N)
      (ae_of_all _ fun ω ↦ mul_nonneg (hX_nn ω) (hYN_nn N ω))]
    exact ENNReal.ofReal_le_ofReal (hXYN_le N)
  have hlint : ∫⁻ ω, ENNReal.ofReal (X ω * Y ω) ∂μ ≤ ENNReal.ofReal (c * ∫ ω, Y ω ∂μ) :=
    le_of_tendsto htend_lint (Eventually.of_forall hbound_lint)
  have hfin : HasFiniteIntegral (fun ω ↦ X ω * Y ω) μ := by
    change ∫⁻ ω, ‖X ω * Y ω‖ₑ ∂μ < ⊤
    have heq : (fun ω ↦ ‖X ω * Y ω‖ₑ) = fun ω ↦ ENNReal.ofReal (X ω * Y ω) := funext fun ω ↦
      Real.eNorm_eq_ofReal (mul_nonneg (hX_nn ω) (hY_nn ω))
    rw [heq]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨⟨h_aesm, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ mul_nonneg (hX_nn ω) (hY_nn ω))
    h_aesm]
  calc (∫⁻ ω, ENNReal.ofReal (X ω * Y ω) ∂μ).toReal
      ≤ (ENNReal.ofReal (c * ∫ ω, Y ω ∂μ)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    _ = c * ∫ ω, Y ω ∂μ :=
          ENNReal.toReal_ofReal (mul_nonneg hc (integral_nonneg hY_nn))

end Helpers

/-! ### 2. Robbins–Siegmund Descent and Projection Error Moment Bounds -/

section Proposition1Helpers

variable {n m d : ℕ}

/-- Almost-sure convergence of box-feasible adapted iterates to `optimalSetpointSet` from a
Robbins–Siegmund quadratic descent inequality with summable perturbations and
martingale-difference inner-product noise. -/
theorem ae_tendsto_optimalSetpointSet_of_rs_step {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Sφ : Matrix (Fin n) (Fin m) ℝ}
    {μc vStar : EuclideanSpace ℝ (Fin n)} {l u : EuclideanSpace ℝ (Fin m)}
    {γ βc : ℕ → ℝ} {𝒢 : Filtration ℕ mΩ} {q : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hlu : ∀ i, l i ≤ u i)
    (hq_box : ∀ k ω, q k ω ∈ reactivePowerBox l u)
    (hq_adp : StronglyAdapted 𝒢 q)
    (hγ : IsRobbinsMonroStepSize (fun k ↦ γ (k + 1)))
    (hβc_nn : ∀ k, 0 ≤ βc k) (hβc_sum : Summable βc)
    (hnoise_sum : ∀ qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u,
      ∃ noiseSeq : ℕ → Ω → ℝ, (∀ k, Integrable (noiseSeq k) μ) ∧
        (∀ k ω, 0 ≤ noiseSeq k ω) ∧ Summable (fun k ↦ ∫ ω, noiseSeq k ω ∂μ) ∧
        ∀ k, ∃ ζ : Ω → EuclideanSpace ℝ (Fin m),
          Integrable ζ μ ∧ μ[ζ | 𝒢 k] =ᵐ[μ] 0 ∧
          ∀ ω, ‖q (k + 1) ω - qStar‖ ^ 2 ≤ (1 + βc k) * ‖q k ω - qStar‖ ^ 2 -
            2 * γ (k + 1) * (voltageRegMeanObj Sφ μc vStar (q k ω) -
              voltageRegMeanObj Sφ μc vStar qStar) -
            2 * γ (k + 1) * ⟪ζ ω, q k ω - qStar⟫_ℝ + noiseSeq k ω) :
    ∀ᵐ ω ∂μ, ∃ qStar ∈ optimalSetpointSet (voltageRegMeanObj Sφ μc vStar) l u,
      Tendsto (fun k ↦ q k ω) atTop (𝓝 qStar) := by
  let f : EuclideanSpace ℝ (Fin m) → ℝ := voltageRegMeanObj Sφ μc vStar
  let X : Set (EuclideanSpace ℝ (Fin m)) := optimalSetpointSet f l u
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦
    (hasGradientAt_voltageRegMeanObj Sφ μc vStar x).continuousAt
  obtain ⟨⟨q₀Star, hq₀Star⟩, _⟩ := nonempty_isCompact_optimalSetpointSet hlu hf_cont
  obtain ⟨Ssub, hSsub_cnt, hSsub_dense⟩ := TopologicalSpace.exists_countable_dense X
  let S : Set (EuclideanSpace ℝ (Fin m)) := Subtype.val '' Ssub
  have hS_cnt : S.Countable := hSsub_cnt.image Subtype.val
  have hS_sub : S ⊆ X := fun _ ⟨p, _, hp⟩ ↦ hp ▸ p.2
  have hS_dense : X ⊆ closure S := by
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx_sub : (⟨x, hx⟩ : X) ∈ closure Ssub := hSsub_dense.closure_eq ▸ Set.mem_univ _
    obtain ⟨p, hpS, hp_dist⟩ := Metric.mem_closure_iff.mp hx_sub ε hε
    exact ⟨p.1, ⟨p, hpS, rfl⟩, hp_dist⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hyS, _⟩ := Metric.mem_closure_iff.mp (hS_dense hq₀Star) 1 zero_lt_one
    exact ⟨y, hyS⟩
  let R : ℝ := √(∑ i : Fin m, (max |l i| |u i|) ^ 2)
  have hq_norm : ∀ k ω, ‖q k ω‖ ≤ R := fun k ω ↦ box_norm_le_radius (hq_box k ω)
  have hRS_one : ∀ qStar ∈ X, ∀ᵐ ω ∂μ,
      Summable (fun k ↦ 2 * γ (k + 1) * (f (q k ω) - f qStar)) ∧
        ∃ v : ℝ, 0 ≤ v ∧ Tendsto (fun k ↦ ‖q k ω - qStar‖ ^ 2) atTop (𝓝 v) := by
    intro qStar hqStar
    obtain ⟨noiseSeq, hnoise_int, hnoise_nn, hnoise_sum_int, hstep⟩ := hnoise_sum qStar hqStar
    rw [mem_optimalSetpointSet_iff] at hqStar
    have hqStar_norm : ‖qStar‖ ≤ R := box_norm_le_radius hqStar.1
    let V : ℕ → Ω → ℝ := fun k ω ↦ ‖q k ω - qStar‖ ^ 2
    let D : ℕ → Ω → ℝ := fun k ω ↦ 2 * γ (k + 1) * (f (q k ω) - f qStar)
    let ξRS : ℕ → Ω → ℝ := fun k ↦ μ[noiseSeq k | 𝒢 k]
    have hV_adp : StronglyAdapted 𝒢 V :=
      fun k ↦ ((hq_adp k).sub stronglyMeasurable_const).norm.pow 2
    have hD_adp : StronglyAdapted 𝒢 D := fun k ↦
      ((hf_cont.comp_stronglyMeasurable (hq_adp k)).sub stronglyMeasurable_const).const_mul
        (2 * γ (k + 1))
    have hV_int : ∀ k, Integrable (V k) μ := fun k ↦
      Integrable.of_bound ((hV_adp k).mono (𝒢.le k)).aestronglyMeasurable ((2 * R) ^ 2)
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hsub : ‖q k ω - qStar‖ ≤ 2 * R :=
            (norm_sub_le _ _).trans (by linarith [hq_norm k ω, hqStar_norm])
          exact pow_le_pow_left₀ (norm_nonneg _) hsub 2)
    have hD_nn : ∀ k ω, 0 ≤ D k ω := fun k ω ↦
      mul_nonneg (mul_nonneg zero_le_two (hγ.nonneg k))
        (sub_nonneg.mpr (hqStar.2 (q k ω) (hq_box k ω)))
    have hD_int : ∀ k, Integrable (D k) μ := fun k ↦ by
      have hsub_le : ∀ ω, ‖q k ω - qStar‖ ≤ 2 * R := fun ω ↦
        (norm_sub_le _ _).trans (by linarith [hq_norm k ω, hqStar_norm])
      have hf_diff : ∀ ω, 0 ≤ f (q k ω) - f qStar ∧
          f (q k ω) - f qStar ≤ ‖voltageRegGrad Sφ μc vStar (q k ω)‖ * (2 * R) := fun ω ↦
        ⟨sub_nonneg.mpr (hqStar.2 (q k ω) (hq_box k ω)), by
          have hgrad := inner_voltageRegGrad_sub_le Sφ μc vStar (q k ω) qStar
          have hcs := real_inner_le_norm (voltageRegGrad Sφ μc vStar (q k ω)) (q k ω - qStar)
          have h1 : f (q k ω) - f qStar ≤
              ⟪voltageRegGrad Sφ μc vStar (q k ω), q k ω - qStar⟫_ℝ := by linarith
          exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_left (hsub_le ω) (norm_nonneg _)))⟩
      have hgrad_bd : ∀ ω, ‖voltageRegGrad Sφ μc vStar (q k ω)‖ ≤
          ‖voltageRegGrad Sφ μc vStar 0‖ +
            ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * R := fun ω ↦ by
        have hlip := norm_voltageRegGrad_sub_le Sφ μc vStar (q k ω) 0
        have h1 : ‖voltageRegGrad Sφ μc vStar (q k ω)‖ ≤
            ‖voltageRegGrad Sφ μc vStar (q k ω) - voltageRegGrad Sφ μc vStar 0‖ +
              ‖voltageRegGrad Sφ μc vStar 0‖ := by
          calc ‖voltageRegGrad Sφ μc vStar (q k ω)‖
              = ‖(voltageRegGrad Sφ μc vStar (q k ω) - voltageRegGrad Sφ μc vStar 0) +
                  voltageRegGrad Sφ μc vStar 0‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        have h2 : ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * ‖q k ω - 0‖ ≤
            ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * R := by
          rw [sub_zero]
          exact mul_le_mul_of_nonneg_left (hq_norm k ω) (norm_nonneg _)
        linarith
      let C_D : ℝ := (2 * γ (k + 1)) * ((‖voltageRegGrad Sφ μc vStar 0‖ +
        ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * R) * (2 * R))
      refine Integrable.of_bound ((hD_adp k).mono (𝒢.le k)).aestronglyMeasurable C_D
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hD_nn k ω)]
      have hle : f (q k ω) - f qStar ≤ (‖voltageRegGrad Sφ μc vStar 0‖ +
          ‖(Sφᵀ * Sφ).toEuclideanLin.toContinuousLinearMap‖ * R) * (2 * R) :=
        (hf_diff ω).2.trans (mul_le_mul_of_nonneg_right (hgrad_bd ω)
          (mul_nonneg zero_le_two (Real.sqrt_nonneg _)))
      exact mul_le_mul_of_nonneg_left hle (mul_nonneg zero_le_two (hγ.nonneg k))
    have hV_cond : ∀ k,
        μ[V (k + 1) | 𝒢 k] ≤ᵐ[μ] fun ω ↦ (1 + βc k) * V k ω - D k ω + ξRS k ω := by
      intro k
      obtain ⟨ζ, hζ_int, hζ_cond, hpt⟩ := hstep k
      let innerTerm : Ω → ℝ := fun ω ↦ 2 * γ (k + 1) * ⟪ζ ω, q k ω - qStar⟫_ℝ
      have hinner_aesm : AEStronglyMeasurable (fun ω ↦ ⟪ζ ω, q k ω - qStar⟫_ℝ) μ :=
        hζ_int.aestronglyMeasurable.inner
          (((hq_adp k).sub stronglyMeasurable_const).mono (𝒢.le k)).aestronglyMeasurable
      have hinner_int : Integrable (fun ω ↦ ⟪ζ ω, q k ω - qStar⟫_ℝ) μ := by
        refine (hζ_int.norm.const_mul (2 * R)).mono' hinner_aesm (ae_of_all _ fun ω ↦ ?_)
        have hsub : ‖q k ω - qStar‖ ≤ 2 * R :=
          (norm_sub_le _ _).trans (by linarith [hq_norm k ω, hqStar_norm])
        calc ‖⟪ζ ω, q k ω - qStar⟫_ℝ‖
            ≤ ‖ζ ω‖ * ‖q k ω - qStar‖ := norm_inner_le_norm _ _
          _ ≤ ‖ζ ω‖ * (2 * R) := mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
          _ = 2 * R * ‖ζ ω‖ := by ring
      have hinnerTerm_int : Integrable innerTerm μ := hinner_int.const_mul (2 * γ (k + 1))
      have hinner_cond : μ[fun ω ↦ ⟪ζ ω, q k ω - qStar⟫_ℝ | 𝒢 k] =ᵐ[μ] 0 := by
        have hpull := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ)
          ((hq_adp k).sub stronglyMeasurable_const) hinner_int hζ_int
        dsimp only [Pi.sub_apply] at hpull
        filter_upwards [hpull, hζ_cond] with ω h1 h2
        change μ[fun ω' ↦ (innerSL ℝ (ζ ω')) (q k ω' - qStar) | 𝒢 k] ω = 0
        rw [h1]
        change (innerSL ℝ (μ[ζ | 𝒢 k] ω)) (q k ω - qStar) = 0
        rw [h2, Pi.zero_apply, map_zero, zero_apply]
      have hinnerTerm_cond : μ[innerTerm | 𝒢 k] =ᵐ[μ] 0 := by
        have hsm := condExp_smul (μ := μ) (2 * γ (k + 1)) (fun ω ↦ ⟪ζ ω, q k ω - qStar⟫_ℝ) (𝒢 k)
        filter_upwards [hsm, hinner_cond] with ω h1 h2
        change μ[(2 * γ (k + 1)) • fun ω' ↦ ⟪ζ ω', q k ω' - qStar⟫_ℝ | 𝒢 k] ω = 0
        rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]
      let base : Ω → ℝ := fun ω ↦ (1 + βc k) * V k ω - D k ω
      have hbase_meas : StronglyMeasurable[𝒢 k] base :=
        ((hV_adp k).const_mul (1 + βc k)).sub (hD_adp k)
      have hbase_int : Integrable base μ := ((hV_int k).const_mul (1 + βc k)).sub (hD_int k)
      have hrhs_int : Integrable (fun ω ↦ base ω - innerTerm ω + noiseSeq k ω) μ :=
        (hbase_int.sub hinnerTerm_int).add (hnoise_int k)
      have hmono := condExp_mono (m := 𝒢 k) (hV_int (k + 1)) hrhs_int (ae_of_all _ hpt)
      have hadd := condExp_add (hbase_int.sub hinnerTerm_int) (hnoise_int k) (𝒢 k)
      have hsub := condExp_sub hbase_int hinnerTerm_int (𝒢 k)
      have hbase_cond := condExp_of_stronglyMeasurable (𝒢.le k) hbase_meas hbase_int
      filter_upwards [hmono, hadd, hsub, hinnerTerm_cond] with ω hω1 hω2 hω3 hω4
      have h_eq1 : μ[fun ω' ↦ base ω' - innerTerm ω' + noiseSeq k ω' | 𝒢 k] ω =
          μ[fun ω' ↦ base ω' - innerTerm ω' | 𝒢 k] ω + μ[noiseSeq k | 𝒢 k] ω := hω2
      have h_eq2 : μ[fun ω' ↦ base ω' - innerTerm ω' | 𝒢 k] ω =
          μ[base | 𝒢 k] ω - μ[innerTerm | 𝒢 k] ω := hω3
      rw [h_eq1, h_eq2, hbase_cond, hω4, Pi.zero_apply, sub_zero] at hω1
      exact hω1
    let P : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, (1 + βc j)⁻¹
    have hP_pos : ∀ k, 0 < P k := fun k ↦
      Finset.prod_pos fun j _ ↦ inv_pos.mpr (by linarith [hβc_nn j])
    have hP_le_one : ∀ k, P k ≤ 1 := fun k ↦
      Finset.prod_le_one₀ (fun j _ ↦ (inv_pos.mpr (by linarith [hβc_nn j])).le)
        fun j _ ↦ inv_le_one_of_one_le₀ (by linarith [hβc_nn j])
    have hP_succ : ∀ k, P (k + 1) * (1 + βc k) = P k := fun k ↦ by
      dsimp only [P]
      rw [Finset.prod_range_succ, mul_assoc, inv_mul_cancel₀ (by linarith [hβc_nn k]), mul_one]
    have hP_anti : Antitone P := antitone_nat_of_succ_le fun k ↦ by
      have hle : P (k + 1) * 1 ≤ P (k + 1) * (1 + βc k) :=
        mul_le_mul_of_nonneg_left (by linarith [hβc_nn k]) (hP_pos (k + 1)).le
      simpa [hP_succ k] using hle
    let cP : ℝ := Real.exp (- ∑' j, βc j)
    have hcP_pos : 0 < cP := Real.exp_pos _
    have hP_lb : ∀ k, cP ≤ P k := fun k ↦ by
      have h1 : ∀ j, Real.exp (- βc j) ≤ (1 + βc j)⁻¹ := fun j ↦ by
        rw [Real.exp_neg]
        exact inv_anti₀ (by linarith [hβc_nn j])
          (by simpa [add_comm] using Real.add_one_le_exp (βc j))
      have h2 : Real.exp (- ∑ j ∈ Finset.range k, βc j) ≤ P k := by
        calc Real.exp (- ∑ j ∈ Finset.range k, βc j)
            = Real.exp (∑ j ∈ Finset.range k, (- βc j)) := by rw [Finset.sum_neg_distrib]
          _ = ∏ j ∈ Finset.range k, Real.exp (- βc j) := Real.exp_sum _ _
          _ ≤ ∏ j ∈ Finset.range k, (1 + βc j)⁻¹ :=
              Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) fun j _ ↦ h1 j
      have h3 : ∑ j ∈ Finset.range k, βc j ≤ ∑' j, βc j :=
        hβc_sum.sum_le_tsum (Finset.range k) fun j _ ↦ hβc_nn j
      exact (Real.exp_le_exp.mpr (neg_le_neg h3)).trans h2
    let A : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, P (j + 1) * D j ω
    let B : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, P (j + 1) * ξRS j ω
    let Z : ℕ → Ω → ℝ := fun k ω ↦ P k * V k ω + A k ω - B k ω
    have hA_adp : StronglyAdapted 𝒢 A := fun k ↦ by
      induction k with
      | zero => simpa [A] using
          (stronglyMeasurable_const : StronglyMeasurable[𝒢 0] fun _ ↦ (0 : ℝ))
      | succ k ih =>
        have heq : A (k + 1) = fun ω ↦ A k ω + P (k + 1) * D k ω :=
          funext fun ω ↦ Finset.sum_range_succ _ k
        rw [heq]
        exact (ih.add ((hD_adp k).const_mul _)).mono (𝒢.mono (Nat.le_succ k))
    have hB_adp : StronglyAdapted 𝒢 B := fun k ↦ by
      induction k with
      | zero => simpa [B] using
          (stronglyMeasurable_const : StronglyMeasurable[𝒢 0] fun _ ↦ (0 : ℝ))
      | succ k ih =>
        have heq : B (k + 1) = fun ω ↦ B k ω + P (k + 1) * ξRS k ω :=
          funext fun ω ↦ Finset.sum_range_succ _ k
        rw [heq]
        exact (ih.add (stronglyMeasurable_condExp.const_mul _)).mono (𝒢.mono (Nat.le_succ k))
    have hZ_adp : StronglyAdapted 𝒢 Z := fun k ↦
      (((hV_adp k).const_mul (P k)).add (hA_adp k)).sub (hB_adp k)
    have hA_int : ∀ k, Integrable (A k) μ := fun k ↦ by
      induction k with
      | zero => simp [A]
      | succ k ih =>
        have heq : A (k + 1) = fun ω ↦ A k ω + P (k + 1) * D k ω :=
          funext fun ω ↦ Finset.sum_range_succ _ k
        rw [heq]
        exact ih.add ((hD_int k).const_mul (P (k + 1)))
    have hB_int : ∀ k, Integrable (B k) μ := fun k ↦ by
      induction k with
      | zero => simp [B]
      | succ k ih =>
        have heq : B (k + 1) = fun ω ↦ B k ω + P (k + 1) * ξRS k ω :=
          funext fun ω ↦ Finset.sum_range_succ _ k
        rw [heq]
        exact ih.add (integrable_condExp.const_mul (P (k + 1)))
    have hZ_int : ∀ k, Integrable (Z k) μ := fun k ↦
      (((hV_int k).const_mul (P k)).add (hA_int k)).sub (hB_int k)
    have hZ_cond : ∀ k, μ[Z (k + 1) | 𝒢 k] ≤ᵐ[μ] Z k := fun k ↦ by
      let Rk : Ω → ℝ := fun ω ↦ A k ω - B k ω + P (k + 1) * D k ω - P (k + 1) * ξRS k ω
      have hRk_meas : StronglyMeasurable[𝒢 k] Rk :=
        (((hA_adp k).sub (hB_adp k)).add ((hD_adp k).const_mul _)).sub
          (stronglyMeasurable_condExp.const_mul _)
      have hRk_int : Integrable Rk μ :=
        (((hA_int k).sub (hB_int k)).add ((hD_int k).const_mul _)).sub
          (integrable_condExp.const_mul _)
      have hZ_succ_eq : Z (k + 1) = (fun ω ↦ P (k + 1) * V (k + 1) ω) + Rk := by
        ext ω
        dsimp only [Z, A, B, Rk, Pi.add_apply]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      have hcond_add := condExp_add ((hV_int (k + 1)).const_mul (P (k + 1))) hRk_int (𝒢 k)
      have hcond_smul := condExp_smul (μ := μ) (P (k + 1)) (V (k + 1)) (𝒢 k)
      have hcond_Rk := condExp_of_stronglyMeasurable (𝒢.le k) hRk_meas hRk_int
      rw [hZ_succ_eq]
      filter_upwards [hcond_add, hcond_smul, hV_cond k] with ω h1 h2 h3
      change μ[(fun ω' ↦ P (k + 1) * V (k + 1) ω') + Rk | 𝒢 k] ω ≤ Z k ω
      rw [h1, Pi.add_apply, hcond_Rk]
      have hsm : μ[fun ω' ↦ P (k + 1) * V (k + 1) ω' | 𝒢 k] ω =
          P (k + 1) * μ[V (k + 1) | 𝒢 k] ω := h2
      rw [hsm]
      have hmul := mul_le_mul_of_nonneg_left h3 (hP_pos (k + 1)).le
      have hcalc : P (k + 1) * ((1 + βc k) * V k ω - D k ω + ξRS k ω) + Rk ω = Z k ω := by
        dsimp only [Z, Rk]
        calc P (k + 1) * ((1 + βc k) * V k ω - D k ω + ξRS k ω) +
              (A k ω - B k ω + P (k + 1) * D k ω - P (k + 1) * ξRS k ω)
            = (P (k + 1) * (1 + βc k)) * V k ω + A k ω - B k ω := by ring
          _ = P k * V k ω + A k ω - B k ω := by rw [hP_succ k]
      linarith
    have hZ : Supermartingale Z 𝒢 μ := supermartingale_nat hZ_adp hZ_int hZ_cond
    have hξRS_ae_nn : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ ξRS j ω :=
      ae_all_iff.mpr fun j ↦ condExp_nonneg (ae_of_all _ (hnoise_nn j))
    have hB_ae_nn : ∀ k, 0 ≤ᵐ[μ] B k := fun k ↦ by
      filter_upwards [hξRS_ae_nn] with ω hω
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP_pos _).le (hω j)
    have hA_nn : ∀ k ω, 0 ≤ A k ω := fun k ω ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP_pos _).le (hD_nn j ω)
    have hZ0_le : ∀ ω, Z 0 ω ≤ (2 * R) ^ 2 := fun ω ↦ by
      have hsub : ‖q 0 ω - qStar‖ ≤ 2 * R :=
        (norm_sub_le _ _).trans (by linarith [hq_norm 0 ω, hqStar_norm])
      have hV0 : V 0 ω ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsub 2
      simpa [Z, P, A, B] using hV0
    have hZ_int_le : ∀ k, ∫ ω, Z k ω ∂μ ≤ (2 * R) ^ 2 := fun k ↦ by
      have hset := hZ.setIntegral_le (Nat.zero_le k) MeasurableSet.univ
      rw [setIntegral_univ, setIntegral_univ] at hset
      have h0 : ∫ ω, Z 0 ω ∂μ ≤ (2 * R) ^ 2 := by
        calc ∫ ω, Z 0 ω ∂μ ≤ ∫ _, (2 * R) ^ 2 ∂μ :=
              integral_mono (hZ_int 0) (integrable_const _) hZ0_le
          _ = (2 * R) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
      exact hset.trans h0
    let C_B : ℝ := ∑' j, ∫ ω, noiseSeq j ω ∂μ
    have hC_B_nn : 0 ≤ C_B := tsum_nonneg fun j ↦ integral_nonneg (hnoise_nn j)
    have hB_int_le : ∀ k, ∫ ω, B k ω ∂μ ≤ C_B := fun k ↦ by
      have hsum_eq : ∫ ω, B k ω ∂μ = ∑ j ∈ Finset.range k, P (j + 1) * ∫ ω, ξRS j ω ∂μ := by
        induction k with
        | zero => simp [B]
        | succ k ih =>
          have heq : B (k + 1) = fun ω ↦ B k ω + P (k + 1) * ξRS k ω :=
            funext fun ω ↦ Finset.sum_range_succ _ k
          rw [heq, integral_add (hB_int k) (integrable_condExp.const_mul (P (k + 1))),
            integral_const_mul, ih, Finset.sum_range_succ]
      rw [hsum_eq]
      calc ∑ j ∈ Finset.range k, P (j + 1) * ∫ ω, ξRS j ω ∂μ
          = ∑ j ∈ Finset.range k, P (j + 1) * ∫ ω, noiseSeq j ω ∂μ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show ∫ ω, ξRS j ω ∂μ = ∫ ω, noiseSeq j ω ∂μ from integral_condExp (𝒢.le j)]
        _ ≤ ∑ j ∈ Finset.range k, ∫ ω, noiseSeq j ω ∂μ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_of_le_one_left (integral_nonneg (hnoise_nn j)) (hP_le_one (j + 1))
        _ ≤ C_B := hnoise_sum_int.sum_le_tsum (Finset.range k)
            fun j _ ↦ integral_nonneg (hnoise_nn j)
    let C_Z : ℝ := (2 * R) ^ 2 + 2 * C_B
    have hnegZ_bdd : ⨆ k, eLpNorm ((-Z) k) 1 μ < ∞ := by
      have h_le : ∀ k, eLpNorm ((-Z) k) 1 μ ≤ ENNReal.ofReal C_Z := fun k ↦ by
        rw [eLpNorm_one_eq_lintegral_eNorm (f := (-Z) k) (hZ_int k).neg.aestronglyMeasurable]
        have h_ae_abs : ∀ᵐ ω ∂μ, ‖(-Z) k ω‖ₑ ≤ ENNReal.ofReal (Z k ω + 2 * B k ω) := by
          filter_upwards [hB_ae_nn k] with ω hBω
          have hBω' : 0 ≤ B k ω := hBω
          rw [Real.eNorm_eq_ofReal_abs]
          have hZB_nn : 0 ≤ Z k ω + B k ω := by
            have hPV : 0 ≤ P k * V k ω := mul_nonneg (hP_pos k).le (sq_nonneg _)
            have heq : Z k ω + B k ω = P k * V k ω + A k ω := by dsimp only [Z]; ring
            linarith [hA_nn k ω]
          have habs : |(-Z) k ω| ≤ Z k ω + 2 * B k ω := by
            simp only [Pi.neg_apply, abs_neg]
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          exact ENNReal.ofReal_le_ofReal habs
        have hZB_int : Integrable (fun ω ↦ Z k ω + 2 * B k ω) μ :=
          (hZ_int k).add ((hB_int k).const_mul 2)
        have hZB_nn : 0 ≤ᵐ[μ] fun ω ↦ Z k ω + 2 * B k ω := by
          filter_upwards [hB_ae_nn k] with ω hBω
          have hBω' : 0 ≤ B k ω := hBω
          have hPV : 0 ≤ P k * V k ω := mul_nonneg (hP_pos k).le (sq_nonneg _)
          have heq : Z k ω + 2 * B k ω = P k * V k ω + A k ω + B k ω := by
            dsimp only [Z]; ring
          linarith [hA_nn k ω]
        calc ∫⁻ ω, ‖(-Z) k ω‖ₑ ∂μ
            ≤ ∫⁻ ω, ENNReal.ofReal (Z k ω + 2 * B k ω) ∂μ := lintegral_mono_ae h_ae_abs
          _ = ENNReal.ofReal (∫ ω, (Z k ω + 2 * B k ω) ∂μ) :=
              (ofReal_integral_eq_lintegral_ofReal hZB_int hZB_nn).symm
          _ ≤ ENNReal.ofReal C_Z := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [integral_add (hZ_int k) ((hB_int k).const_mul 2), integral_const_mul]
              linarith [hZ_int_le k, hB_int_le k]
      exact lt_of_le_of_lt (iSup_le h_le) ENNReal.ofReal_lt_top
    have hZ_lim_ae : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ Z k ω) atTop (𝓝 (- 𝒢.limitProcess (-Z) μ ω)) := by
      filter_upwards [hZ.neg.ae_tendsto_limitProcess hnegZ_bdd] with ω hω
      simpa using hω.neg
    have hB_lint_sup : ∫⁻ ω, ⨆ k, ENNReal.ofReal (B k ω) ∂μ < ∞ := by
      have h_ae_mono : ∀ᵐ ω ∂μ, Monotone (fun k ↦ ENNReal.ofReal (B k ω)) := by
        filter_upwards [hξRS_ae_nn] with ω hω i j hij
        refine ENNReal.ofReal_le_ofReal ?_
        have hdiff : B j ω - B i ω = ∑ m ∈ Finset.Ico i j, P (m + 1) * ξRS m ω := by
          dsimp only [B]
          rw [← Finset.sum_range_add_sum_Ico _ hij]
          ring
        have hnn : 0 ≤ B j ω - B i ω := by
          rw [hdiff]
          exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hP_pos _).le (hω m)
        linarith
      have h_meas : ∀ k, AEMeasurable (fun ω ↦ ENNReal.ofReal (B k ω)) μ := fun k ↦
        ((hB_adp k).mono (𝒢.le k)).measurable.ennreal_ofReal.aemeasurable
      rw [lintegral_iSup' h_meas h_ae_mono]
      have h_le : ∀ k, ∫⁻ ω, ENNReal.ofReal (B k ω) ∂μ ≤ ENNReal.ofReal C_B := fun k ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hB_int k) (hB_ae_nn k)]
        exact ENNReal.ofReal_le_ofReal (hB_int_le k)
      exact lt_of_le_of_lt (iSup_le h_le) ENNReal.ofReal_lt_top
    have hB_sup_ae : ∀ᵐ ω ∂μ, (⨆ k, ENNReal.ofReal (B k ω)) < ∞ :=
      ae_lt_top (Measurable.iSup fun k ↦ ((hB_adp k).mono (𝒢.le k)).measurable.ennreal_ofReal)
        hB_lint_sup.ne
    filter_upwards [hξRS_ae_nn, hZ_lim_ae, hB_sup_ae] with ω hξ_ω hZ_ω hB_ω
    have hB_mono : Monotone (fun k ↦ B k ω) := fun i j hij ↦ by
      have hdiff : B j ω - B i ω = ∑ m ∈ Finset.Ico i j, P (m + 1) * ξRS m ω := by
        dsimp only [B]
        rw [← Finset.sum_range_add_sum_Ico _ hij]
        ring
      have hnn : 0 ≤ B j ω - B i ω := by
        rw [hdiff]
        exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hP_pos _).le (hξ_ω m)
      linarith
    have hB_bdd : BddAbove (Set.range (fun k ↦ B k ω)) := by
      refine ⟨(⨆ k, ENNReal.ofReal (B k ω)).toReal, ?_⟩
      rintro _ ⟨k, rfl⟩
      have hBk_nn : 0 ≤ B k ω :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hP_pos _).le (hξ_ω j)
      calc B k ω = (ENNReal.ofReal (B k ω)).toReal := (ENNReal.toReal_ofReal hBk_nn).symm
        _ ≤ (⨆ m, ENNReal.ofReal (B m ω)).toReal :=
            ENNReal.toReal_mono hB_ω.ne (le_iSup (fun m ↦ ENNReal.ofReal (B m ω)) k)
    have hB_lim : Tendsto (fun k ↦ B k ω) atTop (𝓝 (⨆ k, B k ω)) :=
      tendsto_atTop_ciSup hB_mono hB_bdd
    have hPV_A_lim : Tendsto (fun k ↦ P k * V k ω + A k ω) atTop
        (𝓝 (- 𝒢.limitProcess (-Z) μ ω + ⨆ k, B k ω)) := by
      have heq : (fun k ↦ P k * V k ω + A k ω) = fun k ↦ Z k ω + B k ω :=
        funext fun k ↦ by dsimp only [Z]; ring
      rw [heq]
      exact hZ_ω.add hB_lim
    have hA_mono : Monotone (fun k ↦ A k ω) := fun i j hij ↦ by
      have hdiff : A j ω - A i ω = ∑ m ∈ Finset.Ico i j, P (m + 1) * D m ω := by
        dsimp only [A]
        rw [← Finset.sum_range_add_sum_Ico _ hij]
        ring
      have hnn : 0 ≤ A j ω - A i ω := by
        rw [hdiff]
        exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hP_pos _).le (hD_nn m ω)
      linarith
    have hPD_sum : Summable (fun k ↦ P (k + 1) * D k ω) := by
      rw [summable_iff_not_tendsto_nat_atTop_of_nonneg
        fun k ↦ mul_nonneg (hP_pos _).le (hD_nn k ω)]
      intro htop
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hPV_A_lim.eventually
        (Metric.ball_mem_nhds (- 𝒢.limitProcess (-Z) μ ω + ⨆ k, B k ω) zero_lt_one))
      have hA_bd : ∀ k, A k ω ≤ (- 𝒢.limitProcess (-Z) μ ω + ⨆ k, B k ω) + 1 := fun k ↦ by
        let m := max k N
        have hm_ball := Metric.mem_ball.mp (hN m (le_max_right k N))
        rw [Real.dist_eq] at hm_ball
        have hm_lt : P m * V m ω + A m ω < (- 𝒢.limitProcess (-Z) μ ω + ⨆ k, B k ω) + 1 := by
          linarith [(le_abs_self _).trans_lt hm_ball]
        have hPV_nn : 0 ≤ P m * V m ω := mul_nonneg (hP_pos m).le (sq_nonneg _)
        exact (hA_mono (le_max_left k N)).trans (by linarith)
      obtain ⟨k, hk⟩ := (htop.eventually (eventually_gt_atTop
        ((- 𝒢.limitProcess (-Z) μ ω + ⨆ k, B k ω) + 1))).exists
      exact absurd (hA_bd k) (not_le_of_gt hk)
    have hD_sum : Summable (fun k ↦ D k ω) := by
      refine Summable.of_nonneg_of_le (fun k ↦ hD_nn k ω) (fun k ↦ ?_)
        (hPD_sum.mul_left cP⁻¹)
      have h1 : cP * D k ω ≤ P (k + 1) * D k ω :=
        mul_le_mul_of_nonneg_right (hP_lb (k + 1)) (hD_nn k ω)
      calc D k ω = cP⁻¹ * (cP * D k ω) := by
            rw [← mul_assoc, inv_mul_cancel₀ hcP_pos.ne', one_mul]
        _ ≤ cP⁻¹ * (P (k + 1) * D k ω) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcP_pos.le)
    have hPD_sum_norm : Summable (fun k ↦ ‖P (k + 1) * D k ω‖) := by
      refine hPD_sum.congr fun k ↦ ?_
      exact (Real.norm_of_nonneg (mul_nonneg (hP_pos _).le (hD_nn k ω))).symm
    have hA_lim : Tendsto (fun k ↦ A k ω) atTop (𝓝 (∑' k, P (k + 1) * D k ω)) :=
      (hasSum_iff_tendsto_nat_of_summable_norm hPD_sum_norm).mp hPD_sum.hasSum
    have hPV_lim : Tendsto (fun k ↦ P k * V k ω) atTop
        (𝓝 ((- 𝒢.limitProcess (-Z) μ ω + ⨆ k, B k ω) - ∑' k, P (k + 1) * D k ω)) := by
      have heq : (fun k ↦ P k * V k ω) = fun k ↦ (P k * V k ω + A k ω) - A k ω :=
        funext fun k ↦ by ring
      rw [heq]
      exact hPV_A_lim.sub hA_lim
    have hP_lim : Tendsto P atTop (𝓝 (⨅ k, P k)) :=
      tendsto_atTop_ciInf hP_anti ⟨cP, by rintro _ ⟨k, rfl⟩; exact hP_lb k⟩
    have hP_inf_pos : 0 < ⨅ k, P k := lt_of_lt_of_le hcP_pos (le_ciInf hP_lb)
    have hV_lim_val : Tendsto (fun k ↦ V k ω) atTop
        (𝓝 (((- 𝒢.limitProcess (-Z) μ ω + ⨆ k, B k ω) -
          ∑' k, P (k + 1) * D k ω) / ⨅ k, P k)) := by
      have heq : (fun k ↦ V k ω) = fun k ↦ (P k * V k ω) / P k :=
        funext fun k ↦ by rw [mul_div_cancel_left₀ _ (hP_pos k).ne']
      rw [heq]
      exact hPV_lim.div hP_lim hP_inf_pos.ne'
    have hV_lim_nn : 0 ≤ ((- 𝒢.limitProcess (-Z) μ ω + ⨆ k, B k ω) -
        ∑' k, P (k + 1) * D k ω) / ⨅ k, P k :=
      ge_of_tendsto hV_lim_val (Eventually.of_forall fun k ↦ sq_nonneg _)
    exact ⟨hD_sum, _, hV_lim_nn, hV_lim_val⟩
  have h_all_S : ∀ᵐ ω ∂μ, ∀ p ∈ S,
      Summable (fun k ↦ 2 * γ (k + 1) * (f (q k ω) - f p)) ∧
        ∃ v : ℝ, 0 ≤ v ∧ Tendsto (fun k ↦ ‖q k ω - p‖ ^ 2) atTop (𝓝 v) :=
    (ae_ball_iff hS_cnt).mpr fun p hpS ↦ hRS_one p (hS_sub hpS)
  filter_upwards [h_all_S] with ω hω
  obtain ⟨p₀, hp₀S⟩ := hS_ne
  have hp₀X : p₀ ∈ optimalSetpointSet f l u := hS_sub hp₀S
  rw [mem_optimalSetpointSet_iff] at hp₀X
  obtain ⟨hD_sum, _⟩ := hω p₀ hp₀S
  have hliminf : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ f (q (φ j) ω)) atTop (𝓝 (f p₀)) := by
    have hnot_lower : ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ k ≥ N, f (q k ω) - f p₀ < ε := by
      intro N ε hε
      by_contra hge
      push Not at hge
      have hcomp : Summable (fun k ↦ (2 * ε) * γ (k + 1)) :=
        (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le
          (fun m ↦ mul_nonneg (by positivity) (hγ.nonneg (m + N)))
          (fun m ↦ by
            have hγ0 := hγ.nonneg (m + N)
            have hfm := hge (m + N) (Nat.le_add_left N m)
            calc (2 * ε) * γ (m + N + 1) = 2 * γ (m + N + 1) * ε := by ring
              _ ≤ 2 * γ (m + N + 1) * (f (q (m + N) ω) - f p₀) :=
                  mul_le_mul_of_nonneg_left hfm (mul_nonneg zero_le_two hγ0))
          ((summable_nat_add_iff N).mpr hD_sum))
      exact hγ.not_summable ((summable_mul_left_iff (by positivity : 2 * ε ≠ 0)).mp hcomp)
    have hstep_seq : ∀ N m : ℕ, ∃ k > m, f (q k ω) - f p₀ < 1 / ((N : ℝ) + 1) :=
      fun N m ↦ hnot_lower (m + 1) (1 / ((N : ℝ) + 1)) (by positivity)
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep_seq 0 0))
      fun j prev ↦ Classical.choose (hstep_seq (j + 1) prev)
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
      (Classical.choose_spec (hstep_seq (j + 1) (φ j))).1
    have hφ_lim : Tendsto (fun j ↦ f (q (φ j) ω)) atTop (𝓝 (f p₀)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N + 1, fun j hj ↦ ?_⟩
      obtain ⟨k, hk⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      subst hk
      have hspec : f (q (φ (k + 1)) ω) - f p₀ < 1 / (((k + 1 : ℕ) : ℝ) + 1) :=
        (Classical.choose_spec (hstep_seq (k + 1) (φ k))).2
      have hnn : 0 ≤ f (q (φ (k + 1)) ω) - f p₀ :=
        sub_nonneg.mpr (hp₀X.2 (q (φ (k + 1)) ω) (hq_box (φ (k + 1)) ω))
      rw [Real.dist_eq, abs_of_nonneg hnn]
      have hle_div : (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr
        exact_mod_cast (by omega : N ≤ k + 1)
      exact hspec.trans_le (hle_div.trans hN.le)
    exact ⟨φ, hφ_strict, hφ_lim⟩
  obtain ⟨φ, hφ_strict, hφ_lim⟩ := hliminf
  have hcomp_box : IsCompact (reactivePowerBox l u) := isCompact_reactivePowerBox l u
  obtain ⟨qStar, hqStar_box, ψ, hψ_strict, hψ_lim⟩ :=
    hcomp_box.tendsto_subseq (fun j ↦ hq_box (φ j) ω)
  have hf_qStar : f qStar = f p₀ :=
    tendsto_nhds_unique (hf_cont.continuousAt.tendsto.comp hψ_lim)
      (hφ_lim.comp hψ_strict.tendsto_atTop)
  have hqStar_X : qStar ∈ X :=
    mem_optimalSetpointSet_iff.mpr ⟨hqStar_box, fun y hy ↦ hf_qStar.symm ▸ hp₀X.2 y hy⟩
  refine ⟨qStar, hqStar_X, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hpS, hp_dist⟩ := Metric.mem_closure_iff.mp (hS_dense hqStar_X) (ε / 3) (by positivity)
  obtain ⟨v, _, hv_lim⟩ := (hω p hpS).2
  have hnorm_lim : Tendsto (fun k ↦ ‖q k ω - p‖) atTop (𝓝 √v) :=
    ((Real.continuous_sqrt.tendsto v).comp hv_lim).congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hsub_lim : Tendsto (fun j ↦ ‖q (φ (ψ j)) ω - p‖) atTop (𝓝 ‖qStar - p‖) :=
    (hψ_lim.sub tendsto_const_nhds).norm
  have hv_eq : √v = ‖qStar - p‖ :=
    tendsto_nhds_unique (hnorm_lim.comp (hφ_strict.comp hψ_strict).tendsto_atTop) hsub_lim
  rw [hv_eq] at hnorm_lim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hnorm_lim.eventually
    (Metric.ball_mem_nhds ‖qStar - p‖ (by positivity : 0 < ε / 3)))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hdist_p : ‖q k ω - p‖ < ‖qStar - p‖ + ε / 3 := by
    have hb := Metric.mem_ball.mp (hN k hk)
    rw [Real.dist_eq] at hb
    linarith [(le_abs_self (‖q k ω - p‖ - ‖qStar - p‖)).trans_lt hb]
  rw [dist_eq_norm]
  calc ‖q k ω - qStar‖
      = ‖(q k ω - p) + (p - qStar)‖ := by abel_nf
    _ ≤ ‖q k ω - p‖ + ‖p - qStar‖ := norm_add_le _ _
    _ < (‖qStar - p‖ + ε / 3) + ‖p - qStar‖ := by gcongr
    _ = 2 * dist qStar p + ε / 3 := by
        rw [dist_eq_norm, norm_sub_rev p qStar]; ring
    _ < 2 * (ε / 3) + ε / 3 := by linarith [hp_dist]
    _ = ε := by ring

/-- Conditional zero-mean property and uniform second-moment bound for the unperturbed closed-loop
feedback step error `feedbackStepError` under conditionally zero-mean bounded-variance
disturbances and conditionally unbiased bounded-MSE sensitivity estimates. -/
theorem prop1_proj_error_props {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Sφ : Matrix (Fin n) (Fin m) ℝ) (Sw : Matrix (Fin n) (Fin d) ℝ)
    (μc vStar : EuclideanSpace ℝ (Fin n)) (l u : EuclideanSpace ℝ (Fin m))
    {σ σφ : ℝ} (𝒢 ℱ : Filtration ℕ mΩ)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (v : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (q : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (Shat : ℕ → Ω → Matrix (Fin n) (Fin m) ℝ)
    (h𝒢ℱ : ∀ k, 𝒢 k ≤ ℱ k)
    (hq_box : ∀ k ω, q k ω ∈ reactivePowerBox l u)
    (hv_adp : StronglyAdapted ℱ v)
    (hv_eq : ∀ k ω, v k ω = linearVoltageMap Sφ Sw μc (q k ω) (ξ k ω))
    (hξ_int : ∀ k, Integrable (ξ k) μ)
    (hξ_sq_int : ∀ k, Integrable (fun ω ↦ ‖ξ k ω‖ ^ 2) μ)
    (hξ_mean : ∀ k, μ[ξ k | 𝒢 k] =ᵐ[μ] 0)
    (hξ_var : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ σ)
    (hShat_int : ∀ k, Integrable (fun ω ↦ Shat k ω - Sφ) μ)
    (hShat_sq_int : ∀ k, Integrable (fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2) μ)
    (hShat_mean : ∀ k, μ[Shat k | ℱ k] =ᵐ[μ] fun _ ↦ Sφ)
    (hShat_cond_var : ∀ k, μ[fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σφ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (qStar : EuclideanSpace ℝ (Fin m)) (k : ℕ),
      let ζProj : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦
        feedbackStepError Sφ (Shat k ω) Sw (ξ k ω) 0 vStar (v k ω) 0 0
      Integrable ζProj μ ∧ μ[ζProj | 𝒢 k] =ᵐ[μ] 0 ∧
        Integrable (fun ω ↦ ‖voltageRegGrad Sφ μc vStar qStar + ζProj ω‖ ^ 2) μ ∧
        ∫ ω, ‖voltageRegGrad Sφ μc vStar qStar + ζProj ω‖ ^ 2 ∂μ ≤
          3 * ‖voltageRegGrad Sφ μc vStar qStar‖ ^ 2 + C := by
  let R : ℝ := √(∑ i : Fin m, (max |l i| |u i|) ^ 2)
  let R_v : ℝ := ‖vStar - μc‖ + ‖Sφ.toEuclideanLin.toContinuousLinearMap‖ * R
  let K_Sw : ℝ := ‖Sw.toEuclideanLin.toContinuousLinearMap‖
  let K_Sφ : ℝ := ‖Sφ‖
  let σ₀ : ℝ := max σ 0
  let σφ₀ : ℝ := max σφ 0
  have hσ₀ : 0 ≤ σ₀ := le_max_right _ _
  have hσφ₀ : 0 ≤ σφ₀ := le_max_right _ _
  have hξ_var₀ : ∀ k, ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ ≤ σ₀ := fun k ↦ (hξ_var k).trans (le_max_left _ _)
  have hShat_cv₀ : ∀ k, μ[fun ω ↦ ‖Shat k ω - Sφ‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σφ₀ := fun k ↦
    (hShat_cond_var k).trans (ae_of_all _ fun _ ↦ le_max_left _ _)
  have hCv : ∀ k ω, ‖vStar - v k ω‖ ^ 2 ≤ 2 * R_v ^ 2 + 2 * K_Sw ^ 2 * ‖ξ k ω‖ ^ 2 := by
    intro k ω
    have hq_bd : ‖q k ω‖ ≤ R := box_norm_le_radius (hq_box k ω)
    have hv_sub : vStar - v k ω =
        (vStar - μc - Sφ.toEuclideanLin (q k ω)) - Sw.toEuclideanLin (ξ k ω) := by
      rw [hv_eq k ω, linearVoltageMap_apply]
      abel
    have hdet : ‖vStar - μc - Sφ.toEuclideanLin (q k ω)‖ ≤ R_v := by
      calc ‖vStar - μc - Sφ.toEuclideanLin (q k ω)‖
          ≤ ‖vStar - μc‖ + ‖Sφ.toEuclideanLin (q k ω)‖ := norm_sub_le _ _
        _ ≤ ‖vStar - μc‖ + ‖Sφ.toEuclideanLin.toContinuousLinearMap‖ * ‖q k ω‖ := by
            gcongr; exact Sφ.toEuclideanLin.toContinuousLinearMap.le_opNorm (q k ω)
        _ ≤ R_v := by dsimp only [R_v]; gcongr
    have hstoch : ‖Sw.toEuclideanLin (ξ k ω)‖ ≤ K_Sw * ‖ξ k ω‖ :=
      Sw.toEuclideanLin.toContinuousLinearMap.le_opNorm (ξ k ω)
    have hnorm : ‖vStar - v k ω‖ ≤ R_v + K_Sw * ‖ξ k ω‖ := by
      rw [hv_sub]
      exact (norm_sub_le _ _).trans (add_le_add hdet hstoch)
    have hsq1 : ‖vStar - v k ω‖ ^ 2 ≤ (R_v + K_Sw * ‖ξ k ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (R_v - K_Sw * ‖ξ k ω‖)]
  let C : ℝ := 3 * ((K_Sφ * K_Sw) ^ 2 * σ₀ + σφ₀ * (2 * R_v ^ 2 + 2 * K_Sw ^ 2 * σ₀))
  refine ⟨C, by positivity, fun qStar k ↦ ?_⟩
  let ζProj : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦
    feedbackStepError Sφ (Shat k ω) Sw (ξ k ω) 0 vStar (v k ω) 0 0
  let term1 : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ Sφᵀ.toEuclideanLin (Sw.toEuclideanLin (ξ k ω))
  let term2 : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ (Sφ - Shat k ω)ᵀ.toEuclideanLin (vStar - v k ω)
  have hζ_split : ζProj = term1 + term2 := by
    ext ω i
    simp [ζProj, term1, term2, feedbackStepError_zero_alpha]
  let L₁ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Sφᵀ.toEuclideanLin.comp Sw.toEuclideanLin).toContinuousLinearMap
  have ht1_int : Integrable term1 μ := L₁.integrable_comp (hξ_int k)
  have ht1_cond : μ[term1 | 𝒢 k] =ᵐ[μ] 0 := by
    have hcomm := L₁.comp_condExp_comm (m := 𝒢 k) (hξ_int k)
    filter_upwards [hcomm, hξ_mean k] with ω h1 h2
    change μ[L₁ ∘ ξ k | 𝒢 k] ω = 0
    rw [← h1, Function.comp_apply, h2, Pi.zero_apply, map_zero]
  have ht1_sq_int : Integrable (fun ω ↦ ‖term1 ω‖ ^ 2) μ := by
    have hnorm : ∀ ω, ‖term1 ω‖ ^ 2 ≤ (K_Sφ * K_Sw) ^ 2 * ‖ξ k ω‖ ^ 2 := fun ω ↦ by
      have h1 : ‖term1 ω‖ ≤ K_Sφ * (K_Sw * ‖ξ k ω‖) := by
        calc ‖Sφᵀ.toEuclideanLin (Sw.toEuclideanLin (ξ k ω))‖
            ≤ K_Sφ * ‖Sw.toEuclideanLin (ξ k ω)‖ := l2_opNorm_transpose_mulVec_le _ _
          _ ≤ K_Sφ * (K_Sw * ‖ξ k ω‖) :=
              mul_le_mul_of_nonneg_left (Sw.toEuclideanLin.toContinuousLinearMap.le_opNorm _)
                (norm_nonneg _)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith [show (K_Sφ * (K_Sw * ‖ξ k ω‖)) ^ 2 = (K_Sφ * K_Sw) ^ 2 * ‖ξ k ω‖ ^ 2 by ring]
    have haesm : AEStronglyMeasurable (fun ω ↦ ‖term1 ω‖ ^ 2) μ :=
      (ht1_int.aestronglyMeasurable.norm).pow 2
    exact ((hξ_sq_int k).const_mul ((K_Sφ * K_Sw) ^ 2)).mono' haesm (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hnorm ω)
  have ht1_sq_bd : ∫ ω, ‖term1 ω‖ ^ 2 ∂μ ≤ (K_Sφ * K_Sw) ^ 2 * σ₀ := by
    have hpt : ∀ ω, ‖term1 ω‖ ^ 2 ≤ (K_Sφ * K_Sw) ^ 2 * ‖ξ k ω‖ ^ 2 := fun ω ↦ by
      have h1 : ‖term1 ω‖ ≤ K_Sφ * (K_Sw * ‖ξ k ω‖) :=
        (l2_opNorm_transpose_mulVec_le _ _).trans
          (mul_le_mul_of_nonneg_left (Sw.toEuclideanLin.toContinuousLinearMap.le_opNorm _)
            (norm_nonneg _))
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
    calc ∫ ω, ‖term1 ω‖ ^ 2 ∂μ
        ≤ ∫ ω, (K_Sφ * K_Sw) ^ 2 * ‖ξ k ω‖ ^ 2 ∂μ :=
          integral_mono ht1_sq_int ((hξ_sq_int k).const_mul _) hpt
      _ = (K_Sφ * K_Sw) ^ 2 * ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ (K_Sφ * K_Sw) ^ 2 * σ₀ :=
          mul_le_mul_of_nonneg_left (hξ_var₀ k) (sq_nonneg _)
  have hv_sq_meas : StronglyMeasurable[ℱ k] (fun ω ↦ ‖vStar - v k ω‖ ^ 2) :=
    ((stronglyMeasurable_const.sub (hv_adp k)).norm).pow 2
  have hv_sq_int : Integrable (fun ω ↦ ‖vStar - v k ω‖ ^ 2) μ := by
    have haesm : AEStronglyMeasurable (fun ω ↦ ‖vStar - v k ω‖ ^ 2) μ :=
      (hv_sq_meas.mono (ℱ.le k)).aestronglyMeasurable
    have hbd_int : Integrable (fun ω ↦ 2 * R_v ^ 2 + 2 * K_Sw ^ 2 * ‖ξ k ω‖ ^ 2) μ :=
      (integrable_const _).add ((hξ_sq_int k).const_mul _)
    exact hbd_int.mono' haesm (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hCv k ω)
  have hv_sq_bd : ∫ ω, ‖vStar - v k ω‖ ^ 2 ∂μ ≤ 2 * R_v ^ 2 + 2 * K_Sw ^ 2 * σ₀ := by
    have hbd_int : Integrable (fun ω ↦ 2 * R_v ^ 2 + 2 * K_Sw ^ 2 * ‖ξ k ω‖ ^ 2) μ :=
      (integrable_const _).add ((hξ_sq_int k).const_mul _)
    calc ∫ ω, ‖vStar - v k ω‖ ^ 2 ∂μ
        ≤ ∫ ω, (2 * R_v ^ 2 + 2 * K_Sw ^ 2 * ‖ξ k ω‖ ^ 2) ∂μ :=
          integral_mono hv_sq_int hbd_int (hCv k)
      _ = 2 * R_v ^ 2 + 2 * K_Sw ^ 2 * ∫ ω, ‖ξ k ω‖ ^ 2 ∂μ := by
          rw [integral_add (integrable_const _) ((hξ_sq_int k).const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ 2 * R_v ^ 2 + 2 * K_Sw ^ 2 * σ₀ := by
          gcongr; exact hξ_var₀ k
  have hmul_sq := condExp_integrable_mul_of_condExp_le (ℱ.le k) (hShat_sq_int k)
    (fun _ ↦ sq_nonneg _) (hShat_cv₀ k) hv_sq_meas hv_sq_int (fun _ ↦ sq_nonneg _)
  have ht2_meas : AEStronglyMeasurable term2 μ := by
    have h1 : AEStronglyMeasurable (fun ω ↦ Sφ - Shat k ω) μ :=
      ((hShat_int k).aestronglyMeasurable.neg).congr (ae_of_all _ fun ω ↦ by simp [neg_sub])
    have h2 : AEStronglyMeasurable (fun ω ↦ vStar - v k ω) μ :=
      ((stronglyMeasurable_const.sub (hv_adp k)).mono (ℱ.le k)).aestronglyMeasurable
    have hL : AEStronglyMeasurable (fun ω ↦ matTransCLM n m (Sφ - Shat k ω)) μ :=
      (matTransCLM n m).continuous.comp_aestronglyMeasurable h1
    have hbilin : Continuous
        (fun p : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
            EuclideanSpace ℝ (Fin n) ↦ p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    exact hbilin.comp_aestronglyMeasurable (hL.prodMk h2)
  have ht2_sq_int : Integrable (fun ω ↦ ‖term2 ω‖ ^ 2) μ := by
    have hpt : ∀ ω, ‖term2 ω‖ ^ 2 ≤ ‖Shat k ω - Sφ‖ ^ 2 * ‖vStar - v k ω‖ ^ 2 := fun ω ↦ by
      have h1 : ‖term2 ω‖ ≤ ‖Sφ - Shat k ω‖ * ‖vStar - v k ω‖ :=
        l2_opNorm_transpose_mulVec_le (Sφ - Shat k ω) (vStar - v k ω)
      rw [norm_sub_rev] at h1
      calc ‖term2 ω‖ ^ 2 ≤ (‖Shat k ω - Sφ‖ * ‖vStar - v k ω‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ‖Shat k ω - Sφ‖ ^ 2 * ‖vStar - v k ω‖ ^ 2 := by ring
    exact hmul_sq.1.mono' (ht2_meas.norm.pow 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  have ht2_sq_bd : ∫ ω, ‖term2 ω‖ ^ 2 ∂μ ≤ σφ₀ * (2 * R_v ^ 2 + 2 * K_Sw ^ 2 * σ₀) := by
    have hpt : ∀ ω, ‖term2 ω‖ ^ 2 ≤ ‖Shat k ω - Sφ‖ ^ 2 * ‖vStar - v k ω‖ ^ 2 := fun ω ↦ by
      have h1 : ‖term2 ω‖ ≤ ‖Shat k ω - Sφ‖ * ‖vStar - v k ω‖ := by
        rw [← norm_sub_rev Sφ]; exact l2_opNorm_transpose_mulVec_le _ _
      calc ‖term2 ω‖ ^ 2 ≤ (‖Shat k ω - Sφ‖ * ‖vStar - v k ω‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ‖Shat k ω - Sφ‖ ^ 2 * ‖vStar - v k ω‖ ^ 2 := by ring
    calc ∫ ω, ‖term2 ω‖ ^ 2 ∂μ
        ≤ ∫ ω, ‖Shat k ω - Sφ‖ ^ 2 * ‖vStar - v k ω‖ ^ 2 ∂μ :=
          integral_mono ht2_sq_int hmul_sq.1 hpt
      _ ≤ σφ₀ * ∫ ω, ‖vStar - v k ω‖ ^ 2 ∂μ := hmul_sq.2
      _ ≤ σφ₀ * (2 * R_v ^ 2 + 2 * K_Sw ^ 2 * σ₀) :=
          mul_le_mul_of_nonneg_left hv_sq_bd hσφ₀
  have ht2_int : Integrable term2 μ :=
    (memLp_two_iff_integrable_sq_norm ht2_meas |>.mpr ht2_sq_int).integrable (by norm_num)
  have ht2_cond_F : μ[term2 | ℱ k] =ᵐ[μ] 0 := by
    have hSφ_sub_int : Integrable (fun ω ↦ Sφ - Shat k ω) μ :=
      (hShat_int k).neg.congr (ae_of_all _ fun ω ↦ by simp [neg_sub])
    have hpull := condExp_bilin_of_stronglyMeasurable_right (matTransCLM n m)
      (stronglyMeasurable_const.sub (hv_adp k)) ht2_int hSφ_sub_int
    dsimp only [Pi.sub_apply] at hpull
    have hShat_int' : Integrable (Shat k) μ :=
      ((hShat_int k).add (integrable_const Sφ)).congr
        (ae_of_all _ fun ω ↦ sub_add_cancel (Shat k ω) Sφ)
    have hSφ_sub_cond : μ[fun ω ↦ Sφ - Shat k ω | ℱ k] =ᵐ[μ] 0 := by
      have hconst := condExp_const (μ := μ) (ℱ.le k) Sφ
      filter_upwards [condExp_sub (integrable_const (μ := μ) Sφ) hShat_int' (ℱ k),
        hShat_mean k] with ω h1 h2
      change μ[(fun _ ↦ Sφ) - Shat k | ℱ k] ω = 0
      rw [h1, Pi.sub_apply, hconst, h2, sub_self]
    filter_upwards [hpull, hSφ_sub_cond] with ω h1 h2
    change μ[fun ω' ↦ (matTransCLM n m (Sφ - Shat k ω')) (vStar - v k ω') | ℱ k] ω = 0
    rw [h1]
    change (matTransCLM n m (μ[fun ω' ↦ Sφ - Shat k ω' | ℱ k] ω)) (vStar - v k ω) = 0
    rw [h2, Pi.zero_apply, map_zero, zero_apply]
  have ht2_cond_G : μ[term2 | 𝒢 k] =ᵐ[μ] 0 := by
    have htw := condExp_condExp_of_le (h𝒢ℱ k) (ℱ.le k) (f := term2) (μ := μ)
    have h0 := condExp_congr_ae (m := 𝒢 k) ht2_cond_F
    filter_upwards [htw, h0] with ω h1 h2
    change μ[term2 | 𝒢 k] ω = 0
    rw [← h1, h2, condExp_zero, Pi.zero_apply]
  have hζ_int : Integrable ζProj μ := by rw [hζ_split]; exact ht1_int.add ht2_int
  have hζ_cond : μ[ζProj | 𝒢 k] =ᵐ[μ] 0 := by
    rw [hζ_split]
    filter_upwards [condExp_add ht1_int ht2_int (𝒢 k), ht1_cond, ht2_cond_G] with ω h1 h2 h3
    change μ[term1 + term2 | 𝒢 k] ω = 0
    rw [h1, Pi.add_apply, h2, h3, Pi.zero_apply, add_zero]
  have htot_pt : ∀ ω, ‖voltageRegGrad Sφ μc vStar qStar + ζProj ω‖ ^ 2 ≤
      3 * ‖voltageRegGrad Sφ μc vStar qStar‖ ^ 2 + 3 * (‖term1 ω‖ ^ 2 + ‖term2 ω‖ ^ 2) := by
    intro ω
    have htri : ‖voltageRegGrad Sφ μc vStar qStar + ζProj ω‖ ≤
        ‖voltageRegGrad Sφ μc vStar qStar‖ + ‖term1 ω‖ + ‖term2 ω‖ := by
      have h1 : ζProj ω = term1 ω + term2 ω := congrFun hζ_split ω
      rw [h1]
      calc ‖voltageRegGrad Sφ μc vStar qStar + (term1 ω + term2 ω)‖
          ≤ ‖voltageRegGrad Sφ μc vStar qStar‖ + ‖term1 ω + term2 ω‖ := norm_add_le _ _
        _ ≤ ‖voltageRegGrad Sφ μc vStar qStar‖ + (‖term1 ω‖ + ‖term2 ω‖) := by
            gcongr; exact norm_add_le _ _
        _ = _ := by ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖voltageRegGrad Sφ μc vStar qStar‖ - ‖term1 ω‖),
      sq_nonneg (‖voltageRegGrad Sφ μc vStar qStar‖ - ‖term2 ω‖),
      sq_nonneg (‖term1 ω‖ - ‖term2 ω‖)]
  have htot_int : Integrable (fun ω ↦ ‖voltageRegGrad Sφ μc vStar qStar + ζProj ω‖ ^ 2) μ := by
    have haesm : AEStronglyMeasurable
        (fun ω ↦ ‖voltageRegGrad Sφ μc vStar qStar + ζProj ω‖ ^ 2) μ :=
      ((stronglyMeasurable_const.aestronglyMeasurable.add hζ_int.aestronglyMeasurable).norm).pow 2
    exact (((integrable_const _).add ((ht1_sq_int.add ht2_sq_int).const_mul 3))).mono' haesm
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact htot_pt ω)
  have htot_bd : ∫ ω, ‖voltageRegGrad Sφ μc vStar qStar + ζProj ω‖ ^ 2 ∂μ ≤
      3 * ‖voltageRegGrad Sφ μc vStar qStar‖ ^ 2 + C := by
    have hint1 : Integrable (fun ω ↦ 3 * (‖term1 ω‖ ^ 2 + ‖term2 ω‖ ^ 2)) μ :=
      (ht1_sq_int.add ht2_sq_int).const_mul 3
    have hbd_int : Integrable (fun ω ↦ 3 * ‖voltageRegGrad Sφ μc vStar qStar‖ ^ 2 +
        3 * (‖term1 ω‖ ^ 2 + ‖term2 ω‖ ^ 2)) μ :=
      (integrable_const _).add hint1
    have hsum_int :
        ∫ ω, (3 * ‖voltageRegGrad Sφ μc vStar qStar‖ ^ 2 +
          3 * (‖term1 ω‖ ^ 2 + ‖term2 ω‖ ^ 2)) ∂μ =
        3 * ‖voltageRegGrad Sφ μc vStar qStar‖ ^ 2 +
          3 * (∫ ω, ‖term1 ω‖ ^ 2 ∂μ + ∫ ω, ‖term2 ω‖ ^ 2 ∂μ) := by
      rw [integral_add (f := fun _ ↦ 3 * ‖voltageRegGrad Sφ μc vStar qStar‖ ^ 2)
        (g := fun ω ↦ 3 * (‖term1 ω‖ ^ 2 + ‖term2 ω‖ ^ 2)) (integrable_const _) hint1,
        integral_const, probReal_univ, one_smul,
        integral_const_mul 3 (fun ω ↦ ‖term1 ω‖ ^ 2 + ‖term2 ω‖ ^ 2),
        integral_add ht1_sq_int ht2_sq_int]
    calc ∫ ω, ‖voltageRegGrad Sφ μc vStar qStar + ζProj ω‖ ^ 2 ∂μ
        ≤ ∫ ω, (3 * ‖voltageRegGrad Sφ μc vStar qStar‖ ^ 2 +
            3 * (‖term1 ω‖ ^ 2 + ‖term2 ω‖ ^ 2)) ∂μ :=
          integral_mono htot_int hbd_int htot_pt
      _ = 3 * ‖voltageRegGrad Sφ μc vStar qStar‖ ^ 2 +
            3 * (∫ ω, ‖term1 ω‖ ^ 2 ∂μ + ∫ ω, ‖term2 ω‖ ^ 2 ∂μ) := hsum_int
      _ ≤ 3 * ‖voltageRegGrad Sφ μc vStar qStar‖ ^ 2 + C := by
          dsimp only [C]; linarith [ht1_sq_bd, ht2_sq_bd]
  exact ⟨hζ_int, hζ_cond, htot_int, htot_bd⟩

end Proposition1Helpers

end Papers.arxiv_2303_08164

end
