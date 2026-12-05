module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antesh Upadhyay, Abolfazl Hashemi,
   "Improved Convergence Analysis and SNR Control Strategies for Federated Learning in the
   Presence of Noise", arXiv:2307.07406 (v1), https://arxiv.org/abs/2307.07406, DOI:
   https://doi.org/10.1109/ACCESS.2023.3288613. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2307_07406.Basic
public import Papers.arxiv_2307_07406.SamplingMoments
public import Papers.arxiv_2307_07406.FedAvgSystem

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Noisy-FedAvg` Martingale-Difference and Stochastic Gradient Moment Bounds

This module proves the conditional unbiasedness, martingale-difference noise accumulation bounds,
and weighted/unweighted second-moment estimates for client stochastic gradients in `Noisy-FedAvg`
(`arXiv:2307.07406v1`, Appendix `\label{appendix:lemma-NFL}`) in a real Hilbert space `H` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_07406.integral_inner_uHat_eq_uTrue`: conditional expectation identity for
  client-averaged stochastic gradients `uHat_{k,τ}`.
* `Papers.arxiv_2307_07406.integral_uHat_sub_uTrue_norm_sq_le`: single-step `σ² / n` bound
  for the client-averaged stochastic gradient error.
* `Papers.arxiv_2307_07406.integral_uHat_sub_uTrue_sum_norm_sq_le`: `τ * (σ² / n)` martingale
  bound for accumulated client-averaged stochastic gradient noise.
* `Papers.arxiv_2307_07406.integral_gHat_sub_gradF_sum_norm_sq_le`: `τ * σ²` martingale bound
  for accumulated single-client stochastic gradient noise.
* `Papers.arxiv_2307_07406.integral_uHat_sum_norm_sq_weighted_le`,
  `Papers.arxiv_2307_07406.integral_uHat_sum_norm_sq_le`: weighted and symmetric repaired
  second-moment bounds for `∑ t < τ, uHat_{k,t}` replacing `\label{eq:feb28-3}`.
* `Papers.arxiv_2307_07406.integral_gHat_sum_norm_sq_weighted_le`,
  `Papers.arxiv_2307_07406.integral_gHat_sum_norm_sq_le`: weighted and symmetric repaired
  second-moment bounds for `∑ t < τ, gHat_{k,t}^{(i)}` replacing `\label{eq:feb28-3-1}`.
* `Papers.arxiv_2307_07406.integral_gHat_norm_sq_le`: exact single-step Pythagorean bound
  `∫ ‖gHat_{k,τ}^{(i)}‖² ≤ ∫ ‖∇f_i(w_{k,τ}^{(i)})‖² + σ²`.

## Source correspondence

* Appendix, and
  `\label{eq:feb28-3-1}` (`root_one_column.tex`, lines 901–923):
  `integral_inner_uHat_eq_uTrue`, `integral_uHat_sum_norm_sq_weighted_le`,
  `integral_gHat_sum_norm_sq_weighted_le`, and `integral_gHat_norm_sq_le`.

## Formalization Notes

* In `arXiv:2307.07406v1`, Appendix equations `\label{eq:feb28-3}` and `\label{eq:feb28-3-1}`
  omit the cross-terms between centered stochastic gradient noise at step `t` and true gradients
  at later local steps `s > t`; decomposing into the true-gradient sum plus the martingale
  difference sum with Young parameter `β > 0` yields valid `(1 + β)` / `(1 + β⁻¹)` bounds.
-/

open Finset MeasureTheory ProbabilityTheory Filter

open scoped RealInnerProductSpace ENNReal

namespace Papers.arxiv_2307_07406

public section

variable {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma map_eval_batch_eq (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (k τ : ℕ) (i : Fin sys.n) :
    (μ.map (fun ω j ↦ sys.batch k τ j ω)).map (fun b : Fin sys.n → Ξ ↦ b i) =
      μ.map (sys.batch k τ i) :=
  Measure.map_map (measurable_pi_apply i)
    (Measurable.of_eval fun j ↦ sys.hBatch_meas k τ j)

private lemma memLp_two_uHatOfScale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) : MemLp (sys.uHatOfScale η c k τ) 2 μ := by
  have hsum : ∀ s : Finset (Fin sys.n),
      MemLp (fun ω ↦ ∑ i ∈ s, sys.gHatOfScale η c k τ i ω) 2 μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (sys.gHatOfScale_memLp_two η c k τ a).add ih
  have heq : sys.uHatOfScale η c k τ =
      fun ω ↦ (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gHatOfScale η c k τ i ω := by
    ext ω
    rw [NoisyFedAvgSystem.uHatOfScale_def]
  rw [heq]
  exact (hsum Finset.univ).const_smul (sys.n : ℝ)⁻¹

private lemma memLp_two_uTrueOfScale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) : MemLp (sys.uTrueOfScale η c k τ) 2 μ := by
  have hsum : ∀ s : Finset (Fin sys.n),
      MemLp (fun ω ↦ ∑ i ∈ s, sys.gradF i (sys.localIterateOfScale η c k τ i ω)) 2 μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (sys.gradF_localIterateOfScale_memLp_two η c k τ a).add ih
  have heq : sys.uTrueOfScale η c k τ =
      fun ω ↦ (sys.n : ℝ)⁻¹ •
        ∑ i : Fin sys.n, sys.gradF i (sys.localIterateOfScale η c k τ i ω) := by
    ext ω
    rw [NoisyFedAvgSystem.uTrueOfScale_def]
  rw [heq]
  exact (hsum Finset.univ).const_smul (sys.n : ℝ)⁻¹

private lemma measurable_uHatOfScale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) : Measurable (sys.uHatOfScale η c k τ) := by
  have heq : sys.uHatOfScale η c k τ =
      fun ω ↦ (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gHatOfScale η c k τ i ω := by
    ext ω
    rw [NoisyFedAvgSystem.uHatOfScale_def]
  rw [heq]
  refine (Finset.measurable_sum (Finset.univ : Finset (Fin sys.n)) fun i _ ↦ ?_).const_smul _
  have hgi : sys.gHatOfScale η c k τ i = fun ω ↦
      sys.gStoch i (sys.localIterateOfScale η c k τ i ω) (sys.batch k τ i ω) := by
    ext ω
    rw [NoisyFedAvgSystem.gHatOfScale_def]
  rw [hgi]
  exact (sys.hgStoch_meas i).measurable.comp
    ((sys.localIterateOfScale_client_meas η c k τ i).prodMk (sys.hBatch_meas k τ i))

private lemma measurable_uTrueOfScale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) : Measurable (sys.uTrueOfScale η c k τ) := by
  have heq : sys.uTrueOfScale η c k τ =
      fun ω ↦ (sys.n : ℝ)⁻¹ •
        ∑ i : Fin sys.n, sys.gradF i (sys.localIterateOfScale η c k τ i ω) := by
    ext ω
    rw [NoisyFedAvgSystem.uTrueOfScale_def]
  rw [heq]
  refine (Finset.measurable_sum (Finset.univ : Finset (Fin sys.n)) fun i _ ↦ ?_).const_smul _
  exact (sys.hSmooth i).continuous_grad.measurable.comp
    (sys.localIterateOfScale_client_meas η c k τ i)

private lemma norm_add_sq_le_weighted {E : Type*} [NormedAddCommGroup E]
    {β : ℝ} (hβ : 0 < β) (a b : E) :
    ‖a + b‖ ^ 2 ≤ (1 + β) * ‖a‖ ^ 2 + (1 + β⁻¹) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  exact h1.trans (add_sq_le_weighted hβ ‖a‖ ‖b‖)

/-- Conditional expectation of `⟪z ω, uHat_{k,τ} ω⟫` equals `∫ ω, ⟪z ω, uTrue_{k,τ} ω⟫ ∂μ`
for any `L²(μ)` vector `z` determined prior to step `τ` of round `k`. -/
theorem integral_inner_uHat_eq_uTrue (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) {z : Ω → H} (hz_meas : Measurable z) (hz_L2 : MemLp z 2 μ)
    (hz_indep : IndepFun (fun ω j ↦ sys.batch k τ j ω)
      (fun ω ↦ (z ω, fun i ↦ sys.localIterateOfScale η c k τ i ω)) μ) :
    ∫ ω, ⟪z ω, sys.uHatOfScale η c k τ ω⟫ ∂μ =
      ∫ ω, ⟪z ω, sys.uTrueOfScale η c k τ ω⟫ ∂μ := by
  let X : Ω → H × (Fin sys.n → H) := fun ω ↦
    (z ω, fun i ↦ sys.localIterateOfScale η c k τ i ω)
  let Y : Ω → Fin sys.n → Ξ := fun ω j ↦ sys.batch k τ j ω
  have hX_meas : Measurable X := hz_meas.prodMk (sys.localIterateOfScale_meas η c k τ)
  have hY_meas : Measurable Y := Measurable.of_eval fun j ↦ sys.hBatch_meas k τ j
  have huHat_L2 : MemLp (sys.uHatOfScale η c k τ) 2 μ := memLp_two_uHatOfScale sys η c k τ
  have hint : Integrable (fun ω ↦ ⟪z ω, sys.uHatOfScale η c k τ ω⟫) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hz_L2 huHat_L2)
  let φ : H × (Fin sys.n → H) → (Fin sys.n → Ξ) → ℝ := fun p b ↦
    ⟪p.1, (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gStoch i (p.2 i) (b i)⟫
  have hφ_sm : StronglyMeasurable (Function.uncurry φ) := by
    have h1 : StronglyMeasurable (fun q : (H × (Fin sys.n → H)) × (Fin sys.n → Ξ) ↦ q.1.1) :=
      continuous_fst.stronglyMeasurable.comp_measurable measurable_fst
    have hsum : StronglyMeasurable (fun q : (H × (Fin sys.n → H)) × (Fin sys.n → Ξ) ↦
        ∑ i : Fin sys.n, sys.gStoch i (q.1.2 i) (q.2 i)) := by
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
      change StronglyMeasurable (Function.uncurry (sys.gStoch i) ∘ fun q :
          (H × (Fin sys.n → H)) × (Fin sys.n → Ξ) ↦ (q.1.2 i, q.2 i))
      exact (sys.hgStoch_meas i).comp_measurable
        (((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
    have h2 : StronglyMeasurable (fun q : (H × (Fin sys.n → H)) × (Fin sys.n → Ξ) ↦
        (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gStoch i (q.1.2 i) (q.2 i)) :=
      hsum.const_smul (sys.n : ℝ)⁻¹
    exact h1.inner h2
  have hlhs_eq : (fun ω ↦ ⟪z ω, sys.uHatOfScale η c k τ ω⟫) = fun ω ↦ φ (X ω) (Y ω) := by
    ext ω
    dsimp only [φ, X, Y]
    rw [NoisyFedAvgSystem.uHatOfScale_def]
    simp_rw [NoisyFedAvgSystem.gHatOfScale_def]
  rw [hlhs_eq, integral_comp_indepFun hz_indep.symm hX_meas hY_meas hφ_sm
    (by rwa [← hlhs_eq])]
  have hinner_eq : ∀ p : H × (Fin sys.n → H),
      ∫ b, φ p b ∂(μ.map Y) =
        ⟪p.1, (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gradF i (p.2 i)⟫ := by
    intro p
    have hg_int : ∀ i : Fin sys.n,
        Integrable (fun b : Fin sys.n → Ξ ↦ sys.gStoch i (p.2 i) (b i)) (μ.map Y) := by
      intro i
      have hsm_gi : StronglyMeasurable (sys.gStoch i (p.2 i)) := by
        change StronglyMeasurable (Function.uncurry (sys.gStoch i) ∘ fun ξ ↦ (p.2 i, ξ))
        exact (sys.hgStoch_meas i).comp_measurable (measurable_const.prodMk measurable_id)
      have heq_map : (fun b : Fin sys.n → Ξ ↦ sys.gStoch i (p.2 i) (b i)) =
          sys.gStoch i (p.2 i) ∘ fun b : Fin sys.n → Ξ ↦ b i := rfl
      rw [heq_map, ← integrable_map_measure hsm_gi.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable, map_eval_batch_eq sys k τ i]
      exact (sys.hgStoch_L2 k τ i (p.2 i)).integrable one_le_two
    have hsum_int : Integrable (fun b : Fin sys.n → Ξ ↦
        (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gStoch i (p.2 i) (b i)) (μ.map Y) :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hg_int i).smul _
    have hcomm := (innerSL ℝ p.1).integral_comp_comm hsum_int
    change ∫ b, φ p b ∂(μ.map Y) =
      ⟪p.1, ∫ b, (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gStoch i (p.2 i) (b i) ∂(μ.map Y)⟫ at hcomm
    have hsum_eq := integral_finsetSum (μ := μ.map Y) Finset.univ
      (fun (i : Fin sys.n) _ ↦ hg_int i)
    rw [hcomm, integral_smul, hsum_eq]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsm_gi : StronglyMeasurable (sys.gStoch i (p.2 i)) := by
      change StronglyMeasurable (Function.uncurry (sys.gStoch i) ∘ fun ξ ↦ (p.2 i, ξ))
      exact (sys.hgStoch_meas i).comp_measurable (measurable_const.prodMk measurable_id)
    have him : ∫ b : Fin sys.n → Ξ, sys.gStoch i (p.2 i) (b i) ∂(μ.map Y) =
        ∫ ξ, sys.gStoch i (p.2 i) ξ ∂((μ.map Y).map (fun b : Fin sys.n → Ξ ↦ b i)) :=
      (integral_map (measurable_pi_apply i).aemeasurable hsm_gi.aestronglyMeasurable).symm
    rw [him, map_eval_batch_eq sys k τ i, sys.hgStoch_unbiased k τ i (p.2 i)]
  have houter : ∫ p, ∫ b, φ p b ∂(μ.map Y) ∂(μ.map X) =
      ∫ p, ⟪p.1, (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gradF i (p.2 i)⟫ ∂(μ.map X) := by
    congr 1
    ext p
    exact hinner_eq p
  rw [show (Measure.map (fun ω j ↦ sys.batch k τ j ω) μ) = Measure.map Y μ from rfl, houter]
  have hsm2 : StronglyMeasurable (fun p : H × (Fin sys.n → H) ↦
      ⟪p.1, (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gradF i (p.2 i)⟫) := by
    have h1 : StronglyMeasurable (fun p : H × (Fin sys.n → H) ↦ p.1) :=
      continuous_fst.stronglyMeasurable
    have hsum : StronglyMeasurable (fun p : H × (Fin sys.n → H) ↦
        ∑ i : Fin sys.n, sys.gradF i (p.2 i)) :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        (sys.hSmooth i).continuous_grad.stronglyMeasurable.comp_measurable
          ((measurable_pi_apply i).comp measurable_snd)
    have h2 : StronglyMeasurable (fun p : H × (Fin sys.n → H) ↦
        (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gradF i (p.2 i)) :=
      hsum.const_smul (sys.n : ℝ)⁻¹
    exact h1.inner h2
  have hrhs_eq : (fun ω ↦ ⟪z ω, sys.uTrueOfScale η c k τ ω⟫) =
      fun ω ↦ ⟪(X ω).1, (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gradF i ((X ω).2 i)⟫ := by
    ext ω
    dsimp only [X]
    rw [NoisyFedAvgSystem.uTrueOfScale_def]
  rw [hrhs_eq]
  exact integral_map hX_meas.aemeasurable hsm2.aestronglyMeasurable

private lemma indepFun_batch_client_self (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) :
    IndepFun (sys.localIterateOfScale η c k τ i) (sys.batch k τ i) μ :=
  ((sys.indepFun_batch_client_localIterate η c k τ i).symm).comp
    ((measurable_pi_apply i).comp measurable_fst) measurable_id

private lemma integral_gHat_sub_gradF_norm_sq_le (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) :
    ∫ ω, ‖sys.gHatOfScale η c k τ i ω -
        sys.gradF i (sys.localIterateOfScale η c k τ i ω)‖ ^ 2 ∂μ ≤
      sys.σ ^ 2 := by
  let X := sys.localIterateOfScale η c k τ i
  let Y := sys.batch k τ i
  have hX_meas : Measurable X := sys.localIterateOfScale_client_meas η c k τ i
  have hXY : IndepFun X Y μ := indepFun_batch_client_self sys η c k τ i
  let ψ : H → Ξ → H := fun w ξ ↦ sys.gStoch i w ξ - sys.gradF i w
  have hψ_sm : StronglyMeasurable (Function.uncurry ψ) :=
    (sys.hgStoch_meas i).sub
      ((sys.hSmooth i).continuous_grad.stronglyMeasurable.comp_measurable measurable_fst)
  have hψ_L2 : ∀ w, MemLp (ψ w) 2 (μ.map Y) :=
    fun w ↦ (sys.hgStoch_L2 k τ i w).sub (memLp_const (sys.gradF i w))
  have hδ_eq : (fun ω ↦ ‖sys.gHatOfScale η c k τ i ω -
      sys.gradF i (sys.localIterateOfScale η c k τ i ω)‖ ^ 2) =
      fun ω ↦ ‖ψ (X ω) (Y ω)‖ ^ 2 := by
    ext ω
    dsimp only [ψ, X, Y]
    rw [NoisyFedAvgSystem.gHatOfScale_def]
  rw [hδ_eq]
  exact integral_norm_sq_comp_indepFun_le hXY hX_meas (sys.hBatch_meas k τ i)
    hψ_sm hψ_L2 (sys.hgStoch_var k τ i)

/-- Single-step variance bound for the client-averaged stochastic gradient noise
`δ_{k,τ} := uHat_{k,τ} - uTrue_{k,τ}`: `∫ ω, ‖uHat_{k,τ} ω - uTrue_{k,τ} ω‖ ^ 2 ∂μ ≤ σ² / n`. -/
theorem integral_uHat_sub_uTrue_norm_sq_le (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) :
    ∫ ω, ‖sys.uHatOfScale η c k τ ω - sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ ≤
      sys.σ ^ 2 / (sys.n : ℝ) := by
  let δ : Fin sys.n → Ω → H := fun i ω ↦
    sys.gHatOfScale η c k τ i ω - sys.gradF i (sys.localIterateOfScale η c k τ i ω)
  have hδ_L2 : ∀ i, MemLp (δ i) 2 μ := fun i ↦
    (sys.gHatOfScale_memLp_two η c k τ i).sub (sys.gradF_localIterateOfScale_memLp_two η c k τ i)
  have hint_ij : ∀ i j : Fin sys.n, Integrable (fun ω ↦ ⟪δ i ω, δ j ω⟫) μ := fun i j ↦
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hδ_L2 i) (hδ_L2 j))
  have hpt : (fun ω ↦ ‖sys.uHatOfScale η c k τ ω - sys.uTrueOfScale η c k τ ω‖ ^ 2) =
      fun ω ↦ (sys.n : ℝ)⁻¹ ^ 2 * ∑ i : Fin sys.n, ∑ j : Fin sys.n, ⟪δ i ω, δ j ω⟫ := by
    ext ω
    have hsub : sys.uHatOfScale η c k τ ω - sys.uTrueOfScale η c k τ ω =
        (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, δ i ω := by
      rw [NoisyFedAvgSystem.uHatOfScale_def, NoisyFedAvgSystem.uTrueOfScale_def,
        ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← real_inner_self_eq_norm_sq (∑ i : Fin sys.n, δ i ω), sum_inner]
    simp_rw [inner_sum]
  have hdiag : ∀ i : Fin sys.n, ∫ ω, ‖δ i ω‖ ^ 2 ∂μ ≤ sys.σ ^ 2 := fun i ↦
    integral_gHat_sub_gradF_norm_sq_le sys η c k τ i
  have hoff : ∀ {i j : Fin sys.n}, i ≠ j → ∫ ω, ⟪δ i ω, δ j ω⟫ ∂μ = 0 := by
    intro i j hij
    let jSub : {m : Fin sys.n // m ≠ i} := ⟨j, hij.symm⟩
    let X : Ω → (Fin sys.n → H) × ({m : Fin sys.n // m ≠ i} → Ξ) := fun ω ↦
      ((fun m ↦ sys.localIterateOfScale η c k τ m ω),
       (fun m : {m : Fin sys.n // m ≠ i} ↦ sys.batch k τ m.1 ω))
    have hX_meas : Measurable X :=
      (sys.localIterateOfScale_meas η c k τ).prodMk
        (Measurable.of_eval fun m ↦ sys.hBatch_meas k τ m.1)
    have hXY : IndepFun X (sys.batch k τ i) μ :=
      (sys.indepFun_batch_client_localIterate η c k τ i).symm
    let φ : ((Fin sys.n → H) × ({m : Fin sys.n // m ≠ i} → Ξ)) → Ξ → ℝ := fun p ξ ↦
      ⟪sys.gStoch i (p.1 i) ξ - sys.gradF i (p.1 i),
        sys.gStoch j (p.1 j) (p.2 jSub) - sys.gradF j (p.1 j)⟫
    have hφ_sm : StronglyMeasurable (Function.uncurry φ) := by
      have h1 : StronglyMeasurable (fun q : ((Fin sys.n → H) ×
            ({m : Fin sys.n // m ≠ i} → Ξ)) × Ξ ↦
          sys.gStoch i (q.1.1 i) q.2 - sys.gradF i (q.1.1 i)) := by
        have ha : StronglyMeasurable (fun q : ((Fin sys.n → H) ×
              ({m : Fin sys.n // m ≠ i} → Ξ)) × Ξ ↦
            sys.gStoch i (q.1.1 i) q.2) := by
          change StronglyMeasurable (Function.uncurry (sys.gStoch i) ∘ fun q :
              ((Fin sys.n → H) × ({m : Fin sys.n // m ≠ i} → Ξ)) × Ξ ↦ (q.1.1 i, q.2))
          exact (sys.hgStoch_meas i).comp_measurable
            (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
              measurable_snd)
        have hb : StronglyMeasurable (fun q : ((Fin sys.n → H) ×
              ({m : Fin sys.n // m ≠ i} → Ξ)) × Ξ ↦
            sys.gradF i (q.1.1 i)) :=
          (sys.hSmooth i).continuous_grad.stronglyMeasurable.comp_measurable
            ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
        exact ha.sub hb
      have h2 : StronglyMeasurable (fun q : ((Fin sys.n → H) ×
            ({m : Fin sys.n // m ≠ i} → Ξ)) × Ξ ↦
          sys.gStoch j (q.1.1 j) (q.1.2 jSub) - sys.gradF j (q.1.1 j)) := by
        have ha : StronglyMeasurable (fun q : ((Fin sys.n → H) ×
              ({m : Fin sys.n // m ≠ i} → Ξ)) × Ξ ↦
            sys.gStoch j (q.1.1 j) (q.1.2 jSub)) := by
          change StronglyMeasurable (Function.uncurry (sys.gStoch j) ∘ fun q :
              ((Fin sys.n → H) × ({m : Fin sys.n // m ≠ i} → Ξ)) × Ξ ↦ (q.1.1 j, q.1.2 jSub))
          exact (sys.hgStoch_meas j).comp_measurable
            (((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)).prodMk
              ((measurable_pi_apply jSub).comp (measurable_snd.comp measurable_fst)))
        have hb : StronglyMeasurable (fun q : ((Fin sys.n → H) ×
              ({m : Fin sys.n // m ≠ i} → Ξ)) × Ξ ↦
            sys.gradF j (q.1.1 j)) :=
          (sys.hSmooth j).continuous_grad.stronglyMeasurable.comp_measurable
            ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
        exact ha.sub hb
      exact h1.inner h2
    have hpt_φ : (fun ω ↦ φ (X ω) (sys.batch k τ i ω)) = fun ω ↦ ⟪δ i ω, δ j ω⟫ := by
      ext ω
      dsimp only [φ, X, jSub, δ]
      rw [NoisyFedAvgSystem.gHatOfScale_def, NoisyFedAvgSystem.gHatOfScale_def]
    have hint_φ : Integrable (fun ω ↦ φ (X ω) (sys.batch k τ i ω)) μ := by
      rw [hpt_φ]
      exact hint_ij i j
    rw [← hpt_φ, integral_comp_indepFun hXY hX_meas (sys.hBatch_meas k τ i) hφ_sm hint_φ]
    have hzero : ∀ p : (Fin sys.n → H) × ({m : Fin sys.n // m ≠ i} → Ξ),
        ∫ ξ, φ p ξ ∂(μ.map (sys.batch k τ i)) = 0 := by
      intro p
      let v2 := sys.gStoch j (p.1 j) (p.2 jSub) - sys.gradF j (p.1 j)
      have hdiff_int : Integrable (fun ξ ↦ sys.gStoch i (p.1 i) ξ - sys.gradF i (p.1 i))
          (μ.map (sys.batch k τ i)) :=
        ((sys.hgStoch_L2 k τ i (p.1 i)).integrable one_le_two).sub (integrable_const _)
      have hcomm := (innerSL ℝ v2).integral_comp_comm hdiff_int
      have hsym : (fun ξ ↦ φ p ξ) =
          fun ξ ↦ ⟪v2, sys.gStoch i (p.1 i) ξ - sys.gradF i (p.1 i)⟫ := by
        ext ξ
        exact real_inner_comm _ _
      rw [hsym]
      change ∫ ξ, ⟪v2, sys.gStoch i (p.1 i) ξ - sys.gradF i (p.1 i)⟫
          ∂(μ.map (sys.batch k τ i)) =
        ⟪v2, ∫ ξ, sys.gStoch i (p.1 i) ξ - sys.gradF i (p.1 i)
          ∂(μ.map (sys.batch k τ i))⟫ at hcomm
      rw [hcomm, integral_sub ((sys.hgStoch_L2 k τ i (p.1 i)).integrable one_le_two)
        (integrable_const _), integral_const, probReal_univ, one_smul,
        sys.hgStoch_unbiased k τ i (p.1 i), sub_self, inner_zero_right]
    simp [hzero]
  rw [hpt, integral_const_mul, integral_finsetSum Finset.univ
    (f := fun i ω ↦ ∑ j : Fin sys.n, ⟪δ i ω, δ j ω⟫)
    (fun i _ ↦ integrable_finsetSum Finset.univ (fun j _ ↦ hint_ij i j))]
  have hsum_eq : ∑ i : Fin sys.n, ∫ ω, ∑ j : Fin sys.n, ⟪δ i ω, δ j ω⟫ ∂μ =
      ∑ i : Fin sys.n, ∫ ω, ‖δ i ω‖ ^ 2 ∂μ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ (f := fun j ω ↦ ⟪δ i ω, δ j ω⟫) (fun j _ ↦ hint_ij i j),
      Finset.sum_eq_single i]
    · simp_rw [real_inner_self_eq_norm_sq]
    · intro j _ hji
      exact hoff hji.symm
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum_eq]
  have hsum_le : ∑ i : Fin sys.n, ∫ ω, ‖δ i ω‖ ^ 2 ∂μ ≤ (sys.n : ℝ) * sys.σ ^ 2 := by
    calc ∑ i : Fin sys.n, ∫ ω, ‖δ i ω‖ ^ 2 ∂μ
        ≤ ∑ _i : Fin sys.n, sys.σ ^ 2 := Finset.sum_le_sum fun i _ ↦ hdiag i
      _ = (sys.n : ℝ) * sys.σ ^ 2 := by simp
  have hn_pos : (0 : ℝ) < sys.n := Nat.cast_pos.mpr sys.hn_pos_nat
  calc (sys.n : ℝ)⁻¹ ^ 2 * ∑ i : Fin sys.n, ∫ ω, ‖δ i ω‖ ^ 2 ∂μ
      ≤ (sys.n : ℝ)⁻¹ ^ 2 * ((sys.n : ℝ) * sys.σ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
    _ = sys.σ ^ 2 / (sys.n : ℝ) := by
        field_simp [hn_pos.ne']

/-- Martingale-difference second-moment bound for the sum of client-averaged stochastic gradient
noise over `t < τ`: `∫ ω, ‖∑ t ∈ range τ, (uHat_{k,t} ω - uTrue_{k,t} ω)‖ ^ 2 ∂μ ≤
  (τ : ℝ) * (σ² / n)`. -/
theorem integral_uHat_sub_uTrue_sum_norm_sq_le (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) :
    ∀ τ : ℕ, ∫ ω, ‖∑ t ∈ Finset.range τ,
        (sys.uHatOfScale η c k t ω - sys.uTrueOfScale η c k t ω)‖ ^ 2 ∂μ ≤
      (τ : ℝ) * (sys.σ ^ 2 / (sys.n : ℝ))
  | 0 => by simp
  | τ + 1 => by
    let δ : ℕ → Ω → H := fun t ω ↦
      sys.uHatOfScale η c k t ω - sys.uTrueOfScale η c k t ω
    let S_prev : Ω → H := fun ω ↦ ∑ t ∈ Finset.range τ, δ t ω
    have hδ_meas : ∀ t, Measurable (δ t) := fun t ↦
      (measurable_uHatOfScale sys η c k t).sub (measurable_uTrueOfScale sys η c k t)
    have hδ_L2 : ∀ t, MemLp (δ t) 2 μ := fun t ↦
      (memLp_two_uHatOfScale sys η c k t).sub (memLp_two_uTrueOfScale sys η c k t)
    have hS_prev_L2 : MemLp S_prev 2 μ := by
      have hs : ∀ m : ℕ, MemLp (fun ω ↦ ∑ t ∈ Finset.range m, δ t ω) 2 μ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (hδ_L2 m)
      exact hs τ
    have hS_prev_meas : Measurable S_prev :=
      Finset.measurable_sum (Finset.range τ) fun t _ ↦ hδ_meas t
    have hind : IndepFun (fun ω j ↦ sys.batch k τ j ω)
        (fun ω ↦ (S_prev ω, fun i ↦ sys.localIterateOfScale η c k τ i ω)) μ := by
      have heq : (fun ω ↦ (S_prev ω, fun i ↦ sys.localIterateOfScale η c k τ i ω)) =
          fun ω ↦
            let w := sys.globalIterateMap η c k (sys.hist k ω)
            let ν := fun j ↦ sys.ν k j ω
            let b_pre := fun t : Fin τ ↦ fun j ↦ sys.batch k t.1 j ω
            (∑ t : Fin τ, (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n,
              (sys.gStoch i (sys.localTrajPrefix η t.1 w ν
                  (fun s : Fin t.1 ↦ b_pre ⟨s.1, Nat.lt_trans s.2 t.2⟩) i) (b_pre t i) -
              sys.gradF i (sys.localTrajPrefix η t.1 w ν
                  (fun s : Fin t.1 ↦ b_pre ⟨s.1, Nat.lt_trans s.2 t.2⟩) i)),
            sys.localTrajPrefix η τ w ν b_pre) := by
        ext ω
        · dsimp only [S_prev, δ]
          have hfin : ∑ t ∈ Finset.range τ,
              (sys.uHatOfScale η c k t ω - sys.uTrueOfScale η c k t ω) =
              ∑ t : Fin τ,
                (sys.uHatOfScale η c k t.1 ω - sys.uTrueOfScale η c k t.1 ω) :=
            (Fin.sum_univ_eq_sum_range (fun t ↦
              sys.uHatOfScale η c k t ω - sys.uTrueOfScale η c k t ω) τ).symm
          rw [hfin]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [NoisyFedAvgSystem.uHatOfScale_def, NoisyFedAvgSystem.uTrueOfScale_def]
          simp_rw [NoisyFedAvgSystem.gHatOfScale_def, NoisyFedAvgSystem.localIterateOfScale_def]
          rw [← smul_sub, ← Finset.sum_sub_distrib, sys.globalIterateOfScale_eq_map,
            sys.localTraj_eq_prefix]
        · dsimp only
          rw [NoisyFedAvgSystem.localIterateOfScale_def, sys.globalIterateOfScale_eq_map,
            sys.localTraj_eq_prefix]
      rw [heq]
      let T := (Fin k → RoundData sys.n Ξ H) × (Fin sys.n → H) × (Fin τ → Fin sys.n → Ξ)
      have hmap : Measurable (fun p : T ↦
          let w := sys.globalIterateMap η c k p.1
          (∑ t : Fin τ, (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n,
            (sys.gStoch i (sys.localTrajPrefix η t.1 w p.2.1
                (fun s : Fin t.1 ↦ p.2.2 ⟨s.1, Nat.lt_trans s.2 t.2⟩) i) (p.2.2 t i) -
            sys.gradF i (sys.localTrajPrefix η t.1 w p.2.1
                (fun s : Fin t.1 ↦ p.2.2 ⟨s.1, Nat.lt_trans s.2 t.2⟩) i)),
          sys.localTrajPrefix η τ w p.2.1 p.2.2)) := by
        have hw : Measurable (fun p : T ↦ sys.globalIterateMap η c k p.1) :=
          (sys.measurable_globalIterateMap η c k).comp measurable_fst
        have hloc_tau := (sys.measurable_localTrajPrefix η τ).comp (hw.prodMk measurable_snd)
        have hsum_m : Measurable (fun p : T ↦
            ∑ t : Fin τ, (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n,
              (sys.gStoch i (sys.localTrajPrefix η t.1 (sys.globalIterateMap η c k p.1) p.2.1
                  (fun s : Fin t.1 ↦ p.2.2 ⟨s.1, Nat.lt_trans s.2 t.2⟩) i)
                (p.2.2 t i) -
              sys.gradF i (sys.localTrajPrefix η t.1 (sys.globalIterateMap η c k p.1) p.2.1
                  (fun s : Fin t.1 ↦ p.2.2 ⟨s.1, Nat.lt_trans s.2 t.2⟩) i))) := by
          refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
          refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul _
          have hb_t : Measurable (fun p : T ↦
              fun s : Fin t.1 ↦ p.2.2 ⟨s.1, Nat.lt_trans s.2 t.2⟩) :=
            Measurable.of_eval fun s : Fin t.1 ↦
              (measurable_pi_apply (⟨s.1, Nat.lt_trans s.2 t.2⟩ : Fin τ)).comp
                (measurable_snd.comp measurable_snd)
          have hloc_t : Measurable (fun p : T ↦
              sys.localTrajPrefix η t.1 (sys.globalIterateMap η c k p.1) p.2.1
                (fun s : Fin t.1 ↦ p.2.2 ⟨s.1, Nat.lt_trans s.2 t.2⟩) i) :=
            (measurable_pi_apply i).comp
              ((sys.measurable_localTrajPrefix η t.1).comp
                (hw.prodMk ((measurable_fst.comp measurable_snd).prodMk hb_t)))
          have hb_ti : Measurable (fun p : T ↦ p.2.2 t i) :=
            (measurable_pi_apply i).comp
              ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd))
          have hg1 := (sys.hgStoch_meas i).measurable.comp (hloc_t.prodMk hb_ti)
          have hg2 := (sys.hSmooth i).continuous_grad.measurable.comp hloc_t
          exact hg1.sub hg2
        exact hsum_m.prodMk hloc_tau
      have hind_base : IndepFun (fun ω j ↦ sys.batch k τ j ω)
          (fun ω ↦ (sys.hist k ω, (fun i ↦ sys.ν k i ω),
            (fun t : Fin τ ↦ fun i ↦ sys.batch k t.1 i ω))) μ :=
        sys.hBatch_step_indep k τ
      exact hind_base.comp measurable_id hmap
    have horth : ∫ ω, ⟪S_prev ω, δ τ ω⟫ ∂μ = 0 := by
      have hsub : (fun ω ↦ ⟪S_prev ω, δ τ ω⟫) =
          fun ω ↦ ⟪S_prev ω, sys.uHatOfScale η c k τ ω⟫ -
            ⟪S_prev ω, sys.uTrueOfScale η c k τ ω⟫ := by
        ext ω
        exact inner_sub_right _ _ _
      have huHat_L2 := memLp_two_uHatOfScale sys η c k τ
      have huTrue_L2 := memLp_two_uTrueOfScale sys η c k τ
      have hint1 : Integrable (fun ω ↦ ⟪S_prev ω, sys.uHatOfScale η c k τ ω⟫) μ :=
        memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hS_prev_L2 huHat_L2)
      have hint2 : Integrable (fun ω ↦ ⟪S_prev ω, sys.uTrueOfScale η c k τ ω⟫) μ :=
        memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hS_prev_L2 huTrue_L2)
      rw [hsub, integral_sub hint1 hint2,
        integral_inner_uHat_eq_uTrue sys η c k τ hS_prev_meas hS_prev_L2 hind, sub_self]
    have hS_sq_int : Integrable (fun ω ↦ ‖S_prev ω‖ ^ 2) μ :=
      hS_prev_L2.integrable_norm_pow (by norm_num)
    have hδ_sq_int : Integrable (fun ω ↦ ‖δ τ ω‖ ^ 2) μ :=
      (hδ_L2 τ).integrable_norm_pow (by norm_num)
    have hinner_int : Integrable (fun ω ↦ 2 * ⟪S_prev ω, δ τ ω⟫) μ :=
      (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hS_prev_L2 (hδ_L2 τ))).const_mul 2
    have hint12 : Integrable (fun ω ↦ ‖S_prev ω‖ ^ 2 + 2 * ⟪S_prev ω, δ τ ω⟫) μ :=
      hS_sq_int.add hinner_int
    have hpt : (fun ω ↦ ‖∑ t ∈ Finset.range (τ + 1), δ t ω‖ ^ 2) =
        fun ω ↦ (‖S_prev ω‖ ^ 2 + 2 * ⟪S_prev ω, δ τ ω⟫) + ‖δ τ ω‖ ^ 2 := by
      ext ω
      rw [Finset.sum_range_succ]
      exact norm_add_sq_real _ _
    rw [hpt, integral_add hint12 hδ_sq_int, integral_add hS_sq_int hinner_int,
      integral_const_mul, horth, mul_zero, add_zero]
    have hih := integral_uHat_sub_uTrue_sum_norm_sq_le sys η c k τ
    have hcur := integral_uHat_sub_uTrue_norm_sq_le sys η c k τ
    push_cast
    linarith

/-- Martingale-difference second-moment bound for a single client `i`'s stochastic gradient noise
over `t < τ`: `∫ ω, ‖∑ t ∈ range τ, (gHat_{k,t}^{(i)} ω - ∇f_i(w_{k,t}^{(i)} ω))‖ ^ 2 ∂μ ≤
  (τ : ℝ) * σ²`. -/
theorem integral_gHat_sub_gradF_sum_norm_sq_le (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) (i : Fin sys.n) :
    ∀ τ : ℕ, ∫ ω, ‖∑ t ∈ Finset.range τ,
        (sys.gHatOfScale η c k t i ω -
          sys.gradF i (sys.localIterateOfScale η c k t i ω))‖ ^ 2 ∂μ ≤
      (τ : ℝ) * sys.σ ^ 2
  | 0 => by simp
  | τ + 1 => by
    let δ : ℕ → Ω → H := fun t ω ↦
      sys.gHatOfScale η c k t i ω - sys.gradF i (sys.localIterateOfScale η c k t i ω)
    let S_prev : Ω → H := fun ω ↦ ∑ t ∈ Finset.range τ, δ t ω
    have hδ_meas : ∀ t, Measurable (δ t) := fun t ↦ by
      have hg : Measurable (sys.gHatOfScale η c k t i) := by
        have h : sys.gHatOfScale η c k t i = fun ω ↦
            sys.gStoch i (sys.localIterateOfScale η c k t i ω) (sys.batch k t i ω) := by
          ext ω; rw [NoisyFedAvgSystem.gHatOfScale_def]
        rw [h]
        exact (sys.hgStoch_meas i).measurable.comp
          ((sys.localIterateOfScale_client_meas η c k t i).prodMk (sys.hBatch_meas k t i))
      exact hg.sub ((sys.hSmooth i).continuous_grad.measurable.comp
        (sys.localIterateOfScale_client_meas η c k t i))
    have hδ_L2 : ∀ t, MemLp (δ t) 2 μ := fun t ↦
      (sys.gHatOfScale_memLp_two η c k t i).sub
        (sys.gradF_localIterateOfScale_memLp_two η c k t i)
    have hS_prev_L2 : MemLp S_prev 2 μ := by
      have hs : ∀ m : ℕ, MemLp (fun ω ↦ ∑ t ∈ Finset.range m, δ t ω) 2 μ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (hδ_L2 m)
      exact hs τ
    have hS_prev_meas : Measurable S_prev :=
      Finset.measurable_sum (Finset.range τ) fun t _ ↦ hδ_meas t
    have hind : IndepFun (sys.batch k τ i)
        (fun ω ↦ (S_prev ω, sys.localIterateOfScale η c k τ i ω)) μ := by
      have heq : (fun ω ↦ (S_prev ω, sys.localIterateOfScale η c k τ i ω)) =
          fun ω ↦
            let w := sys.globalIterateMap η c k (sys.hist k ω)
            let ν := fun j ↦ sys.ν k j ω
            let b_pre := fun t : Fin τ ↦ fun j ↦ sys.batch k t.1 j ω
            (∑ t : Fin τ,
              (sys.gStoch i (sys.localTrajPrefix η t.1 w ν
                  (fun s : Fin t.1 ↦ b_pre ⟨s.1, Nat.lt_trans s.2 t.2⟩) i) (b_pre t i) -
              sys.gradF i (sys.localTrajPrefix η t.1 w ν
                  (fun s : Fin t.1 ↦ b_pre ⟨s.1, Nat.lt_trans s.2 t.2⟩) i)),
            sys.localTrajPrefix η τ w ν b_pre i) := by
        ext ω
        · dsimp only [S_prev, δ]
          have hfin : ∑ t ∈ Finset.range τ,
              (sys.gHatOfScale η c k t i ω -
                sys.gradF i (sys.localIterateOfScale η c k t i ω)) =
              ∑ t : Fin τ,
                (sys.gHatOfScale η c k t.1 i ω -
                  sys.gradF i (sys.localIterateOfScale η c k t.1 i ω)) :=
            (Fin.sum_univ_eq_sum_range (fun t ↦
              sys.gHatOfScale η c k t i ω -
                sys.gradF i (sys.localIterateOfScale η c k t i ω)) τ).symm
          rw [hfin]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [NoisyFedAvgSystem.gHatOfScale_def, NoisyFedAvgSystem.localIterateOfScale_def,
            sys.globalIterateOfScale_eq_map, sys.localTraj_eq_prefix]
        · dsimp only
          rw [NoisyFedAvgSystem.localIterateOfScale_def, sys.globalIterateOfScale_eq_map,
            sys.localTraj_eq_prefix]
      rw [heq]
      let T := (Fin k → RoundData sys.n Ξ H) × (Fin sys.n → H) ×
        (Fin τ → Fin sys.n → Ξ) × ({m : Fin sys.n // m ≠ i} → Ξ)
      have hmap : Measurable (fun p : T ↦
          let w := sys.globalIterateMap η c k p.1
          let b_pre := p.2.2.1
          (∑ t : Fin τ,
            (sys.gStoch i (sys.localTrajPrefix η t.1 w p.2.1
                (fun s : Fin t.1 ↦ b_pre ⟨s.1, Nat.lt_trans s.2 t.2⟩) i) (b_pre t i) -
            sys.gradF i (sys.localTrajPrefix η t.1 w p.2.1
                (fun s : Fin t.1 ↦ b_pre ⟨s.1, Nat.lt_trans s.2 t.2⟩) i)),
          sys.localTrajPrefix η τ w p.2.1 b_pre i)) := by
        have hw : Measurable (fun p : T ↦ sys.globalIterateMap η c k p.1) :=
          (sys.measurable_globalIterateMap η c k).comp measurable_fst
        have hb_pre_m : Measurable (fun p : T ↦ p.2.2.1) :=
          measurable_fst.comp (measurable_snd.comp measurable_snd)
        have hloc_tau := (measurable_pi_apply i).comp
          ((sys.measurable_localTrajPrefix η τ).comp
            (hw.prodMk ((measurable_fst.comp measurable_snd).prodMk hb_pre_m)))
        have hsum_m : Measurable (fun p : T ↦
            ∑ t : Fin τ,
              (sys.gStoch i (sys.localTrajPrefix η t.1 (sys.globalIterateMap η c k p.1) p.2.1
                  (fun s : Fin t.1 ↦ p.2.2.1 ⟨s.1, Nat.lt_trans s.2 t.2⟩) i)
                (p.2.2.1 t i) -
              sys.gradF i (sys.localTrajPrefix η t.1 (sys.globalIterateMap η c k p.1) p.2.1
                  (fun s : Fin t.1 ↦ p.2.2.1 ⟨s.1, Nat.lt_trans s.2 t.2⟩) i))) := by
          refine Finset.measurable_sum Finset.univ fun t _ ↦ ?_
          have hb_t : Measurable (fun p : T ↦
              fun s : Fin t.1 ↦ p.2.2.1 ⟨s.1, Nat.lt_trans s.2 t.2⟩) :=
            Measurable.of_eval fun s : Fin t.1 ↦
              (measurable_pi_apply (⟨s.1, Nat.lt_trans s.2 t.2⟩ : Fin τ)).comp hb_pre_m
          have hloc_t := (measurable_pi_apply i).comp
            ((sys.measurable_localTrajPrefix η t.1).comp
              (hw.prodMk ((measurable_fst.comp measurable_snd).prodMk hb_t)))
          have hb_ti := (measurable_pi_apply i).comp ((measurable_pi_apply t).comp hb_pre_m)
          exact ((sys.hgStoch_meas i).measurable.comp (hloc_t.prodMk hb_ti)).sub
            ((sys.hSmooth i).continuous_grad.measurable.comp hloc_t)
        exact hsum_m.prodMk hloc_tau
      have hind_base : IndepFun (sys.batch k τ i)
          (fun ω ↦ (sys.hist k ω, (fun m ↦ sys.ν k m ω),
            (fun t : Fin τ ↦ fun m ↦ sys.batch k t.1 m ω),
            (fun m : {m : Fin sys.n // m ≠ i} ↦ sys.batch k τ m.1 ω))) μ :=
        sys.hBatch_client_indep k τ i
      exact hind_base.comp measurable_id hmap
    let X : Ω → H × H := fun ω ↦ (S_prev ω, sys.localIterateOfScale η c k τ i ω)
    have hX_meas : Measurable X :=
      hS_prev_meas.prodMk (sys.localIterateOfScale_client_meas η c k τ i)
    have horth : ∫ ω, ⟪S_prev ω, δ τ ω⟫ ∂μ = 0 := by
      let φ : H × H → Ξ → ℝ := fun p ξ ↦ ⟪p.1, sys.gStoch i p.2 ξ - sys.gradF i p.2⟫
      have hφ_sm : StronglyMeasurable (Function.uncurry φ) := by
        have h1 : StronglyMeasurable (fun q : (H × H) × Ξ ↦ q.1.1) :=
          continuous_fst.stronglyMeasurable.comp_measurable measurable_fst
        have h2 : StronglyMeasurable (fun q : (H × H) × Ξ ↦
            sys.gStoch i q.1.2 q.2 - sys.gradF i q.1.2) :=
          ((sys.hgStoch_meas i).measurable.comp
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable.sub
            ((sys.hSmooth i).continuous_grad.measurable.comp
              (measurable_snd.comp measurable_fst)).stronglyMeasurable
        exact h1.inner h2
      have hint_φ : Integrable (fun ω ↦ ⟪S_prev ω, δ τ ω⟫) μ :=
        memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hS_prev_L2 (hδ_L2 τ))
      have hlhs_eq : (fun ω ↦ ⟪S_prev ω, δ τ ω⟫) = fun ω ↦ φ (X ω) (sys.batch k τ i ω) := by
        ext ω; dsimp only [φ, X, δ]; rw [NoisyFedAvgSystem.gHatOfScale_def]
      rw [hlhs_eq, integral_comp_indepFun hind.symm hX_meas (sys.hBatch_meas k τ i) hφ_sm
        (by rwa [← hlhs_eq])]
      have hzero : ∀ p : H × H, ∫ ξ, φ p ξ ∂(μ.map (sys.batch k τ i)) = 0 := by
        intro p
        have hdiff_int : Integrable (fun ξ ↦ sys.gStoch i p.2 ξ - sys.gradF i p.2)
            (μ.map (sys.batch k τ i)) :=
          ((sys.hgStoch_L2 k τ i p.2).integrable one_le_two).sub (integrable_const _)
        have hcomm := (innerSL ℝ p.1).integral_comp_comm hdiff_int
        change ∫ ξ, ⟪p.1, sys.gStoch i p.2 ξ - sys.gradF i p.2⟫ ∂(μ.map (sys.batch k τ i)) =
          ⟪p.1, ∫ ξ, sys.gStoch i p.2 ξ - sys.gradF i p.2 ∂(μ.map (sys.batch k τ i))⟫ at hcomm
        rw [hcomm, integral_sub ((sys.hgStoch_L2 k τ i p.2).integrable one_le_two)
          (integrable_const _), integral_const, probReal_univ, one_smul,
          sys.hgStoch_unbiased k τ i p.2, sub_self, inner_zero_right]
      simp [hzero]
    have hcur : ∫ ω, ‖δ τ ω‖ ^ 2 ∂μ ≤ sys.σ ^ 2 :=
      integral_gHat_sub_gradF_norm_sq_le sys η c k τ i
    have hS_sq_int : Integrable (fun ω ↦ ‖S_prev ω‖ ^ 2) μ :=
      hS_prev_L2.integrable_norm_pow (by norm_num)
    have hδ_sq_int : Integrable (fun ω ↦ ‖δ τ ω‖ ^ 2) μ :=
      (hδ_L2 τ).integrable_norm_pow (by norm_num)
    have hinner_int : Integrable (fun ω ↦ 2 * ⟪S_prev ω, δ τ ω⟫) μ :=
      (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hS_prev_L2 (hδ_L2 τ))).const_mul 2
    have hint12 : Integrable (fun ω ↦ ‖S_prev ω‖ ^ 2 + 2 * ⟪S_prev ω, δ τ ω⟫) μ :=
      hS_sq_int.add hinner_int
    have hpt : (fun ω ↦ ‖∑ t ∈ Finset.range (τ + 1), δ t ω‖ ^ 2) =
        fun ω ↦ (‖S_prev ω‖ ^ 2 + 2 * ⟪S_prev ω, δ τ ω⟫) + ‖δ τ ω‖ ^ 2 := by
      ext ω
      rw [Finset.sum_range_succ]
      exact norm_add_sq_real _ _
    rw [hpt, integral_add hint12 hδ_sq_int, integral_add hS_sq_int hinner_int,
      integral_const_mul, horth, mul_zero, add_zero]
    have hih := integral_gHat_sub_gradF_sum_norm_sq_le sys η c k i τ
    push_cast
    linarith

/-- Weighted second-moment bound for the sum of client-averaged stochastic gradients over `t < τ`:
for any `0 < β`, `∫ ω, ‖∑ t ∈ range τ, uHat_{k,t} ω‖ ^ 2 ∂μ ≤
  (1 + β) * τ * ∑ t ∈ range τ, ∫ ω, ‖uTrue_{k,t} ω‖ ^ 2 ∂μ +
  (1 + β⁻¹) * τ * (σ² / n)`. -/
theorem integral_uHat_sum_norm_sq_weighted_le (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {β : ℝ} (hβ : 0 < β) (η c : ℝ) (k τ : ℕ) :
    ∫ ω, ‖∑ t ∈ Finset.range τ, sys.uHatOfScale η c k t ω‖ ^ 2 ∂μ ≤
      (1 + β) * (τ : ℝ) * ∑ t ∈ Finset.range τ, ∫ ω, ‖sys.uTrueOfScale η c k t ω‖ ^ 2 ∂μ +
        (1 + β⁻¹) * (τ : ℝ) * (sys.σ ^ 2 / (sys.n : ℝ)) := by
  let uSum : Ω → H := fun ω ↦ ∑ t ∈ Finset.range τ, sys.uTrueOfScale η c k t ω
  let dSum : Ω → H := fun ω ↦ ∑ t ∈ Finset.range τ,
    (sys.uHatOfScale η c k t ω - sys.uTrueOfScale η c k t ω)
  have huTrue_L2 := memLp_two_uTrueOfScale sys η c k
  have huHat_L2 := memLp_two_uHatOfScale sys η c k
  have huSum_L2 : MemLp uSum 2 μ := by
    have hs : ∀ m : ℕ, MemLp (fun ω ↦ ∑ t ∈ Finset.range m, sys.uTrueOfScale η c k t ω) 2 μ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (huTrue_L2 m)
    exact hs τ
  have hdSum_L2 : MemLp dSum 2 μ := by
    have hs : ∀ m : ℕ, MemLp (fun ω ↦ ∑ t ∈ Finset.range m, sys.uHatOfScale η c k t ω) 2 μ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (huHat_L2 m)
    have heq : dSum = fun ω ↦
        (∑ t ∈ Finset.range τ, sys.uHatOfScale η c k t ω) - uSum ω := by
      ext ω
      simp [dSum, uSum, Finset.sum_sub_distrib]
    rw [heq]
    exact (hs τ).sub huSum_L2
  have hlhs_int : Integrable (fun ω ↦ ‖∑ t ∈ Finset.range τ, sys.uHatOfScale η c k t ω‖ ^ 2) μ :=
    (hdSum_L2.add huSum_L2).integrable_norm_pow (by norm_num) |>.congr
      (Eventually.of_forall fun ω ↦ by simp [dSum, uSum])
  have huSum_sq_int : Integrable (fun ω ↦ ‖uSum ω‖ ^ 2) μ :=
    huSum_L2.integrable_norm_pow (by norm_num)
  have hdSum_sq_int : Integrable (fun ω ↦ ‖dSum ω‖ ^ 2) μ :=
    hdSum_L2.integrable_norm_pow (by norm_num)
  have hpt : ∀ ω, ‖∑ t ∈ Finset.range τ, sys.uHatOfScale η c k t ω‖ ^ 2 ≤
      (1 + β) * ‖uSum ω‖ ^ 2 + (1 + β⁻¹) * ‖dSum ω‖ ^ 2 := by
    intro ω
    have heq : ∑ t ∈ Finset.range τ, sys.uHatOfScale η c k t ω = uSum ω + dSum ω := by
      simp [uSum, dSum]
    rw [heq]
    exact norm_add_sq_le_weighted hβ (uSum ω) (dSum ω)
  have hint_le : ∫ ω, ‖∑ t ∈ Finset.range τ, sys.uHatOfScale η c k t ω‖ ^ 2 ∂μ ≤
      (1 + β) * ∫ ω, ‖uSum ω‖ ^ 2 ∂μ + (1 + β⁻¹) * ∫ ω, ‖dSum ω‖ ^ 2 ∂μ := by
    calc ∫ ω, ‖∑ t ∈ Finset.range τ, sys.uHatOfScale η c k t ω‖ ^ 2 ∂μ
        ≤ ∫ ω, ((1 + β) * ‖uSum ω‖ ^ 2 + (1 + β⁻¹) * ‖dSum ω‖ ^ 2) ∂μ :=
          integral_mono hlhs_int
            ((huSum_sq_int.const_mul _).add (hdSum_sq_int.const_mul _)) hpt
      _ = (1 + β) * ∫ ω, ‖uSum ω‖ ^ 2 ∂μ + (1 + β⁻¹) * ∫ ω, ‖dSum ω‖ ^ 2 ∂μ := by
          rw [integral_add (huSum_sq_int.const_mul _) (hdSum_sq_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have huSum_cs : ∫ ω, ‖uSum ω‖ ^ 2 ∂μ ≤
      (τ : ℝ) * ∑ t ∈ Finset.range τ, ∫ ω, ‖sys.uTrueOfScale η c k t ω‖ ^ 2 ∂μ := by
    have hpt_cs : ∀ ω, ‖uSum ω‖ ^ 2 ≤
        (τ : ℝ) * ∑ t ∈ Finset.range τ, ‖sys.uTrueOfScale η c k t ω‖ ^ 2 := fun ω ↦
      norm_sum_range_sq_le τ (fun t ↦ sys.uTrueOfScale η c k t ω)
    have hint_t : ∀ t, Integrable (fun ω ↦ ‖sys.uTrueOfScale η c k t ω‖ ^ 2) μ :=
      fun t ↦ (huTrue_L2 t).integrable_norm_pow (by norm_num)
    calc ∫ ω, ‖uSum ω‖ ^ 2 ∂μ
        ≤ ∫ ω, (τ : ℝ) * ∑ t ∈ Finset.range τ, ‖sys.uTrueOfScale η c k t ω‖ ^ 2 ∂μ :=
          integral_mono huSum_sq_int ((integrable_finsetSum (Finset.range τ)
            fun t _ ↦ hint_t t).const_mul _) hpt_cs
      _ = (τ : ℝ) * ∑ t ∈ Finset.range τ, ∫ ω, ‖sys.uTrueOfScale η c k t ω‖ ^ 2 ∂μ := by
          rw [integral_const_mul, integral_finsetSum (Finset.range τ) (f := fun t ω ↦
            ‖sys.uTrueOfScale η c k t ω‖ ^ 2) (fun t _ ↦ hint_t t)]
  have hdSum_bd := integral_uHat_sub_uTrue_sum_norm_sq_le sys η c k τ
  have hmul1 : (1 + β) * ∫ ω, ‖uSum ω‖ ^ 2 ∂μ ≤
      (1 + β) * ((τ : ℝ) * ∑ t ∈ Finset.range τ, ∫ ω, ‖sys.uTrueOfScale η c k t ω‖ ^ 2 ∂μ) :=
    mul_le_mul_of_nonneg_left huSum_cs (by positivity)
  have hmul2 : (1 + β⁻¹) * ∫ ω, ‖dSum ω‖ ^ 2 ∂μ ≤
      (1 + β⁻¹) * ((τ : ℝ) * (sys.σ ^ 2 / (sys.n : ℝ))) :=
    mul_le_mul_of_nonneg_left hdSum_bd (by positivity)
  linarith

/-- Symmetric second-moment bound for the sum of client-averaged stochastic gradients over `t < τ`:
`∫ ω, ‖∑ t ∈ range τ, uHat_{k,t} ω‖ ^ 2 ∂μ ≤
  2 * τ * ∑ t ∈ range τ, ∫ ω, ‖uTrue_{k,t} ω‖ ^ 2 ∂μ + 2 * τ * (σ² / n)`. -/
theorem integral_uHat_sum_norm_sq_le (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) :
    ∫ ω, ‖∑ t ∈ Finset.range τ, sys.uHatOfScale η c k t ω‖ ^ 2 ∂μ ≤
      2 * (τ : ℝ) * ∑ t ∈ Finset.range τ, ∫ ω, ‖sys.uTrueOfScale η c k t ω‖ ^ 2 ∂μ +
        2 * (τ : ℝ) * (sys.σ ^ 2 / (sys.n : ℝ)) := by
  have h := integral_uHat_sum_norm_sq_weighted_le sys (by norm_num : (0 : ℝ) < 1) η c k τ
  norm_num at h
  exact h

/-- Weighted second-moment bound for a single client `i`'s stochastic gradient sum over `t < τ`:
for any `0 < β`, `∫ ω, ‖∑ t ∈ range τ, gHat_{k,t}^{(i)} ω‖ ^ 2 ∂μ ≤
  (1 + β) * τ * ∑ t ∈ range τ, ∫ ω, ‖∇f_i(w_{k,t}^{(i)} ω)‖ ^ 2 ∂μ +
  (1 + β⁻¹) * τ * σ²`. -/
theorem integral_gHat_sum_norm_sq_weighted_le (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {β : ℝ} (hβ : 0 < β) (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) :
    ∫ ω, ‖∑ t ∈ Finset.range τ, sys.gHatOfScale η c k t i ω‖ ^ 2 ∂μ ≤
      (1 + β) * (τ : ℝ) * ∑ t ∈ Finset.range τ,
          ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2 ∂μ +
        (1 + β⁻¹) * (τ : ℝ) * sys.σ ^ 2 := by
  let uSum : Ω → H := fun ω ↦ ∑ t ∈ Finset.range τ,
    sys.gradF i (sys.localIterateOfScale η c k t i ω)
  let dSum : Ω → H := fun ω ↦ ∑ t ∈ Finset.range τ,
    (sys.gHatOfScale η c k t i ω - sys.gradF i (sys.localIterateOfScale η c k t i ω))
  have huSum_L2 : MemLp uSum 2 μ := by
    have hs : ∀ m : ℕ, MemLp (fun ω ↦ ∑ t ∈ Finset.range m,
        sys.gradF i (sys.localIterateOfScale η c k t i ω)) 2 μ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (sys.gradF_localIterateOfScale_memLp_two η c k m i)
    exact hs τ
  have hdSum_L2 : MemLp dSum 2 μ := by
    have hs : ∀ m : ℕ, MemLp (fun ω ↦ ∑ t ∈ Finset.range m,
        (sys.gHatOfScale η c k t i ω - sys.gradF i (sys.localIterateOfScale η c k t i ω))) 2 μ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add ((sys.gHatOfScale_memLp_two η c k m i).sub
          (sys.gradF_localIterateOfScale_memLp_two η c k m i))
    exact hs τ
  have hlhs_int : Integrable (fun ω ↦ ‖∑ t ∈ Finset.range τ,
      sys.gHatOfScale η c k t i ω‖ ^ 2) μ :=
    (hdSum_L2.add huSum_L2).integrable_norm_pow (by norm_num) |>.congr
      (Eventually.of_forall fun ω ↦ by simp [dSum, uSum])
  have huSum_sq_int : Integrable (fun ω ↦ ‖uSum ω‖ ^ 2) μ :=
    huSum_L2.integrable_norm_pow (by norm_num)
  have hdSum_sq_int : Integrable (fun ω ↦ ‖dSum ω‖ ^ 2) μ :=
    hdSum_L2.integrable_norm_pow (by norm_num)
  have hpt : ∀ ω, ‖∑ t ∈ Finset.range τ, sys.gHatOfScale η c k t i ω‖ ^ 2 ≤
      (1 + β) * ‖uSum ω‖ ^ 2 + (1 + β⁻¹) * ‖dSum ω‖ ^ 2 := by
    intro ω
    have heq : ∑ t ∈ Finset.range τ, sys.gHatOfScale η c k t i ω = uSum ω + dSum ω := by
      simp [uSum, dSum]
    rw [heq]
    exact norm_add_sq_le_weighted hβ (uSum ω) (dSum ω)
  have hint_le : ∫ ω, ‖∑ t ∈ Finset.range τ, sys.gHatOfScale η c k t i ω‖ ^ 2 ∂μ ≤
      (1 + β) * ∫ ω, ‖uSum ω‖ ^ 2 ∂μ + (1 + β⁻¹) * ∫ ω, ‖dSum ω‖ ^ 2 ∂μ := by
    calc ∫ ω, ‖∑ t ∈ Finset.range τ, sys.gHatOfScale η c k t i ω‖ ^ 2 ∂μ
        ≤ ∫ ω, ((1 + β) * ‖uSum ω‖ ^ 2 + (1 + β⁻¹) * ‖dSum ω‖ ^ 2) ∂μ :=
          integral_mono hlhs_int
            ((huSum_sq_int.const_mul _).add (hdSum_sq_int.const_mul _)) hpt
      _ = (1 + β) * ∫ ω, ‖uSum ω‖ ^ 2 ∂μ + (1 + β⁻¹) * ∫ ω, ‖dSum ω‖ ^ 2 ∂μ := by
          rw [integral_add (huSum_sq_int.const_mul _) (hdSum_sq_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have huSum_cs : ∫ ω, ‖uSum ω‖ ^ 2 ∂μ ≤
      (τ : ℝ) * ∑ t ∈ Finset.range τ,
        ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2 ∂μ := by
    have hpt_cs : ∀ ω, ‖uSum ω‖ ^ 2 ≤
        (τ : ℝ) * ∑ t ∈ Finset.range τ,
          ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2 := fun ω ↦
      norm_sum_range_sq_le τ (fun t ↦ sys.gradF i (sys.localIterateOfScale η c k t i ω))
    have hint_t : ∀ t, Integrable (fun ω ↦
        ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2) μ :=
      fun t ↦ (sys.gradF_localIterateOfScale_memLp_two η c k t i).integrable_norm_pow (by norm_num)
    calc ∫ ω, ‖uSum ω‖ ^ 2 ∂μ
        ≤ ∫ ω, (τ : ℝ) * ∑ t ∈ Finset.range τ,
            ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2 ∂μ :=
          integral_mono huSum_sq_int ((integrable_finsetSum (Finset.range τ)
            fun t _ ↦ hint_t t).const_mul _) hpt_cs
      _ = (τ : ℝ) * ∑ t ∈ Finset.range τ,
            ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2 ∂μ := by
          rw [integral_const_mul, integral_finsetSum (Finset.range τ) (f := fun t ω ↦
            ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2) (fun t _ ↦ hint_t t)]
  have hdSum_bd := integral_gHat_sub_gradF_sum_norm_sq_le sys η c k i τ
  have hmul1 : (1 + β) * ∫ ω, ‖uSum ω‖ ^ 2 ∂μ ≤
      (1 + β) * ((τ : ℝ) * ∑ t ∈ Finset.range τ,
        ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2 ∂μ) :=
    mul_le_mul_of_nonneg_left huSum_cs (by positivity)
  have hmul2 : (1 + β⁻¹) * ∫ ω, ‖dSum ω‖ ^ 2 ∂μ ≤ (1 + β⁻¹) * ((τ : ℝ) * sys.σ ^ 2) :=
    mul_le_mul_of_nonneg_left hdSum_bd (by positivity)
  linarith

/-- Symmetric second-moment bound for a single client `i`'s stochastic gradient sum over `t < τ`:
`∫ ω, ‖∑ t ∈ range τ, gHat_{k,t}^{(i)} ω‖ ^ 2 ∂μ ≤
  2 * τ * ∑ t ∈ range τ, ∫ ω, ‖∇f_i(w_{k,t}^{(i)} ω)‖ ^ 2 ∂μ + 2 * τ * σ²`. -/
theorem integral_gHat_sum_norm_sq_le (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) :
    ∫ ω, ‖∑ t ∈ Finset.range τ, sys.gHatOfScale η c k t i ω‖ ^ 2 ∂μ ≤
      2 * (τ : ℝ) * ∑ t ∈ Finset.range τ,
          ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k t i ω)‖ ^ 2 ∂μ +
        2 * (τ : ℝ) * sys.σ ^ 2 := by
  have h := integral_gHat_sum_norm_sq_weighted_le sys (by norm_num : (0 : ℝ) < 1) η c k τ i
  norm_num at h
  exact h

/-- Exact single-step Pythagorean second-moment bound for `gHat_{k,τ}^{(i)}`:
`∫ ω, ‖gHat_{k,τ}^{(i)} ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖∇f_i(w_{k,τ}^{(i)} ω)‖ ^ 2 ∂μ + σ²`. -/
theorem integral_gHat_norm_sq_le (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) :
    ∫ ω, ‖sys.gHatOfScale η c k τ i ω‖ ^ 2 ∂μ ≤
      ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k τ i ω)‖ ^ 2 ∂μ + sys.σ ^ 2 := by
  let W := sys.localIterateOfScale η c k τ i
  have hW_meas := sys.localIterateOfScale_client_meas η c k τ i
  have hWY : IndepFun W (sys.batch k τ i) μ := indepFun_batch_client_self sys η c k τ i
  let ψ : H → Ξ → H := fun w ξ ↦ sys.gStoch i w ξ - sys.gradF i w
  have hψ_sm : StronglyMeasurable (Function.uncurry ψ) :=
    (sys.hgStoch_meas i).sub
      ((sys.hSmooth i).continuous_grad.stronglyMeasurable.comp_measurable measurable_fst)
  have hψ_L2 : ∀ w, MemLp (ψ w) 2 (μ.map (sys.batch k τ i)) :=
    fun w ↦ (sys.hgStoch_L2 k τ i w).sub (memLp_const (sys.gradF i w))
  have hψ_mean : ∀ w, ∫ ξ, ψ w ξ ∂(μ.map (sys.batch k τ i)) = 0 := by
    intro w
    rw [integral_sub ((sys.hgStoch_L2 k τ i w).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, sys.hgStoch_unbiased k τ i w, sub_self]
  have hpt : (fun ω ↦ ‖sys.gradF i (W ω) + ψ (W ω) (sys.batch k τ i ω)‖ ^ 2) =
      fun ω ↦ ‖sys.gHatOfScale η c k τ i ω‖ ^ 2 := by
    ext ω
    dsimp only [ψ, W]
    rw [NoisyFedAvgSystem.gHatOfScale_def, add_sub_cancel]
  have hpy := integral_norm_add_sq_comp_indepFun_le hWY hW_meas (sys.hBatch_meas k τ i)
    (sys.hSmooth i).continuous_grad.stronglyMeasurable
    (sys.gradF_localIterateOfScale_memLp_two η c k τ i) hψ_sm hψ_L2 hψ_mean
    (sys.hgStoch_var k τ i)
  rwa [hpt] at hpy

end

end Papers.arxiv_2307_07406
