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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `Noisy-FedAvg` System Model, Iterates, and Inductive `L²` Regularity

This module formalizes the `Noisy-FedAvg` federated optimization system model
(`arXiv:2307.07406v1`, Section II and Section III) in a real Hilbert
space `H` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with
expected sample-loss smoothness preservation, measurability, causal independence, and inductive
`L²(μ)` integrability of all global and local iterates.

## Main declarations

* `Papers.arxiv_2307_07406.expectedSampleLoss`,
  `Papers.arxiv_2307_07406.expectedSampleGrad`,
  `Papers.arxiv_2307_07406.hasLipschitzGrad_expectedSampleLoss`: local client objective
  `f_i(w) = ∫ x, ℓ x w ∂D_i` as an expectation of `L`-smooth sample losses and smoothness transfer.
* `Papers.arxiv_2307_07406.RoundData`: per-round random tuple `(S_k, ν_k, batch_k, e_k)`.
* `Papers.arxiv_2307_07406.NoisyFedAvgSystem`: multi-client federated learning system with
  `L`-smooth non-negative client objectives, bounded stochastic gradient variance `σ²`,
  uniform without-replacement client sampling `S_k` of size `r`, zero-mean downlink
  noise `ν_k^{(i)}`, and zero-mean uplink noise `e_k^{(i)}`.
* `Papers.arxiv_2307_07406.NoisyFedAvgSystem.uplinkRoundVar`,
  `Papers.arxiv_2307_07406.NoisyFedAvgSystem.downlinkRoundVar`: client-averaged round noise
  variance bounds.
* `Papers.arxiv_2307_07406.NoisyFedAvgSystem.globalIterate`,
  `Papers.arxiv_2307_07406.NoisyFedAvgSystem.globalIterateOfScale`: global iterates `w_k`.
* `Papers.arxiv_2307_07406.NoisyFedAvgSystem.localIterateOfScale`: local iterates `w_{k,τ}^{(i)}`.
* `Papers.arxiv_2307_07406.NoisyFedAvgSystem.global_and_local_memLp_two`: inductive `L²(μ)`
  membership for all global iterates, local client iterates, and stochastic gradients.

## Source correspondence

* Section II,
  and Section III, `\label{alg:noisy-fed-avg}`: `expectedSampleLoss`,
  `hasLipschitzGrad_expectedSampleLoss`, `NoisyFedAvgSystem`, `NoisyFedAvgSystem.obj`,
  `NoisyFedAvgSystem.grad`, `NoisyFedAvgSystem.localTraj`, `NoisyFedAvgSystem.globalIterate`,
  `NoisyFedAvgSystem.globalIterateOfScale`.
* Section II-D, `\label{as1}` (Smoothness), `\label{as-may15}` (Non-negativity),
  `\label{as-sfo}` (Bounded Variance), and `\label{as-july27}` (Noise model): `hSmooth`,
  `hNonneg`, `sInf_range_f_nonneg`, `hgStoch_unbiased`, `hgStoch_var`, `hν_mean`, `hν_var`,
  `he_mean`, `he_var`, and causal independence fields.

## Formalization Notes

None.
-/

open Finset MeasureTheory ProbabilityTheory Filter

open scoped RealInnerProductSpace ENNReal

namespace Papers.arxiv_2307_07406

public section

/-- Expected local client objective `f_i(w) = ∫ x, ℓ x w ∂D` over a sample distribution `D`. -/
noncomputable def expectedSampleLoss {𝒳 H : Type*} [MeasurableSpace 𝒳]
    (D : Measure 𝒳) (ℓ : 𝒳 → H → ℝ) (w : H) : ℝ :=
  ∫ x, ℓ x w ∂D

/-- Definitional expansion of `expectedSampleLoss`. -/
theorem expectedSampleLoss_def {𝒳 H : Type*} [MeasurableSpace 𝒳]
    (D : Measure 𝒳) (ℓ : 𝒳 → H → ℝ) (w : H) :
    expectedSampleLoss D ℓ w = ∫ x, ℓ x w ∂D := by rfl

/-- Evaluation of `expectedSampleLoss` at `w`. -/
@[simp, grind =]
theorem expectedSampleLoss_apply {𝒳 H : Type*} [MeasurableSpace 𝒳]
    (D : Measure 𝒳) (ℓ : 𝒳 → H → ℝ) (w : H) :
    expectedSampleLoss D ℓ w = ∫ x, ℓ x w ∂D := by rfl

/-- Expected local client gradient `∇f_i(w) = ∫ x, gradL x w ∂D` over a sample distribution `D`. -/
noncomputable def expectedSampleGrad {𝒳 H : Type*} [MeasurableSpace 𝒳]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : Measure 𝒳) (gradL : 𝒳 → H → H) (w : H) : H :=
  ∫ x, gradL x w ∂D

/-- Definitional expansion of `expectedSampleGrad`. -/
theorem expectedSampleGrad_def {𝒳 H : Type*} [MeasurableSpace 𝒳]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : Measure 𝒳) (gradL : 𝒳 → H → H) (w : H) :
    expectedSampleGrad D gradL w = ∫ x, gradL x w ∂D := by rfl

/-- Evaluation of `expectedSampleGrad` at `w`. -/
@[simp, grind =]
theorem expectedSampleGrad_apply {𝒳 H : Type*} [MeasurableSpace 𝒳]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (D : Measure 𝒳) (gradL : 𝒳 → H → H) (w : H) :
    expectedSampleGrad D gradL w = ∫ x, gradL x w ∂D := by rfl

/-- If `ℓ x` is `L`-smooth with gradient `gradL x` for every sample `x : 𝒳` under a probability
measure `D`, and `ℓ · w` and `gradL · w` are `D`-integrable for all `w : H`, then the expected
client objective `expectedSampleLoss D ℓ` is `L`-smooth with gradient
`expectedSampleGrad D gradL`. -/
theorem hasLipschitzGrad_expectedSampleLoss {𝒳 H : Type*} [MeasurableSpace 𝒳]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (D : Measure 𝒳) [IsProbabilityMeasure D]
    {L : ℝ} {ℓ : 𝒳 → H → ℝ} {gradL : 𝒳 → H → H}
    (hL : 0 ≤ L)
    (hSmooth : ∀ x : 𝒳, TauCeti.HasLipschitzGrad L (fun w ↦ ℓ x w) (fun w ↦ gradL x w))
    (hℓ_int : ∀ w : H, Integrable (fun x ↦ ℓ x w) D)
    (hg_int : ∀ w : H, Integrable (fun x ↦ gradL x w) D) :
    TauCeti.HasLipschitzGrad L (expectedSampleLoss D ℓ) (expectedSampleGrad D gradL) := by
  refine ⟨hL, fun w ↦ ?_, fun w₁ w₂ ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hδ : 0 < 2 * ε / (L + 1) := div_pos (by positivity) (by linarith)
    filter_upwards [Metric.ball_mem_nhds (0 : H) hδ] with h hh
    rw [mem_ball_zero_iff] at hh
    have hinner_int : Integrable (fun x ↦ ⟪gradL x w, h⟫) D := by
      have hc := (innerSL ℝ h).integrable_comp (hg_int w)
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using hc
    have hsub1 : Integrable (fun x ↦ ℓ x (w + h) - ℓ x w) D :=
      (hℓ_int (w + h)).sub (hℓ_int w)
    have hrem_int : Integrable (fun x ↦ ℓ x (w + h) - ℓ x w - ⟪gradL x w, h⟫) D :=
      hsub1.sub hinner_int
    have hinner_comm : ⟪expectedSampleGrad D gradL w, h⟫ = ∫ x, ⟪gradL x w, h⟫ ∂D := by
      have hc := ((innerSL ℝ h).integral_comp_comm (hg_int w)).symm
      simpa only [expectedSampleGrad_apply, innerSL_apply_apply, real_inner_comm] using hc
    have hdiff_eq : expectedSampleLoss D ℓ (w + h) - expectedSampleLoss D ℓ w -
          (innerSL ℝ (expectedSampleGrad D gradL w)) h =
        ∫ x, (ℓ x (w + h) - ℓ x w - ⟪gradL x w, h⟫) ∂D := by
      simp only [expectedSampleLoss_apply, innerSL_apply_apply, hinner_comm]
      rw [integral_sub hsub1 hinner_int, integral_sub (hℓ_int (w + h)) (hℓ_int w)]
    rw [hdiff_eq, Real.norm_eq_abs]
    have hquad : |∫ x, (ℓ x (w + h) - ℓ x w - ⟪gradL x w, h⟫) ∂D| ≤
        (L / 2) * ‖h‖ ^ 2 := by
      calc |∫ x, (ℓ x (w + h) - ℓ x w - ⟪gradL x w, h⟫) ∂D|
          = ‖∫ x, (ℓ x (w + h) - ℓ x w - ⟪gradL x w, h⟫) ∂D‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖ℓ x (w + h) - ℓ x w - ⟪gradL x w, h⟫‖ ∂D := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, (L / 2) * ‖h‖ ^ 2 ∂D := by
            refine integral_mono hrem_int.norm (integrable_const _) fun x ↦ ?_
            have hs := (hSmooth x).abs_sub_sub_inner_le w (w + h)
            simpa [Real.norm_eq_abs, add_sub_cancel_left] using hs
        _ = (L / 2) * ‖h‖ ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    have hcoef : (L / 2) * ‖h‖ ≤ ε := by
      have h1 : (L + 1) * ‖h‖ ≤ 2 * ε := by
        linarith [(lt_div_iff₀ (by linarith : (0 : ℝ) < L + 1)).mp hh]
      nlinarith [norm_nonneg h]
    calc |∫ x, (ℓ x (w + h) - ℓ x w - ⟪gradL x w, h⟫) ∂D|
        ≤ ((L / 2) * ‖h‖) * ‖h‖ := by
          linarith [show (L / 2) * ‖h‖ ^ 2 = (L / 2) * ‖h‖ * ‖h‖ by ring]
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg h)
  · simp only [expectedSampleGrad_apply]
    rw [← integral_sub (hg_int w₁) (hg_int w₂)]
    calc ‖∫ x, (gradL x w₁ - gradL x w₂) ∂D‖
        ≤ ∫ x, ‖gradL x w₁ - gradL x w₂‖ ∂D := norm_integral_le_integral_norm _
      _ ≤ ∫ _x, L * ‖w₁ - w₂‖ ∂D :=
          integral_mono ((hg_int w₁).sub (hg_int w₂)).norm (integrable_const _)
            fun x ↦ (hSmooth x).lipschitz w₁ w₂
      _ = L * ‖w₁ - w₂‖ := by rw [integral_const, probReal_univ, one_smul]

/-- Per-round random tuple `(S_k, ν_k, batch_k, e_k)` for `Noisy-FedAvg`. -/
abbrev RoundData (n : ℕ) (Ξ H : Type*) : Type _ :=
  Finset (Fin n) × (Fin n → H) × (ℕ → Fin n → Ξ) × (Fin n → H)

/-- Multi-client `Noisy-FedAvg` system with `L`-smooth non-negative local objectives, uniform
without-replacement client selection, and independent zero-mean downlink and uplink noise. -/
structure NoisyFedAvgSystem (Ω Ξ H : Type*) [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : Measure Ω) [IsProbabilityMeasure μ] where
  /-- Number of clients `n ≥ 2`. -/
  n : ℕ
  hn : 2 ≤ n
  /-- Participating clients per round `1 ≤ r ≤ n`. -/
  r : ℕ
  hr1 : 1 ≤ r
  hrn : r ≤ n
  /-- Local SGD steps per round `E ≥ 1`. -/
  E : ℕ
  hE : 1 ≤ E
  /-- Client objective functions `f_i : H → ℝ`. -/
  f : Fin n → H → ℝ
  /-- Client gradients `∇f_i : H → H`. -/
  gradF : Fin n → H → H
  /-- Uniform smoothness constant `L > 0`. -/
  L : ℝ
  hL : 0 < L
  /-- `L`-smoothness of every client objective `f_i`. -/
  hSmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradF i)
  /-- Non-negativity of every client objective `f_i`. -/
  hNonneg : ∀ i : Fin n, ∀ w : H, 0 ≤ f i w
  /-- Local stochastic gradient oracles `gStoch i w ξ`. -/
  gStoch : Fin n → H → Ξ → H
  hgStoch_meas : ∀ i : Fin n, StronglyMeasurable (Function.uncurry (gStoch i))
  /-- Stochastic gradient variance parameter `σ ≥ 0`. -/
  σ : ℝ
  hσ : 0 ≤ σ
  /-- Local mini-batch random variables `batch k τ i`. -/
  batch : ℕ → ℕ → Fin n → Ω → Ξ
  hBatch_meas : ∀ k τ i, Measurable (batch k τ i)
  hgStoch_L2 : ∀ k τ i w, MemLp (gStoch i w) 2 (μ.map (batch k τ i))
  hgStoch_unbiased : ∀ k τ i w,
    ∫ ξ, gStoch i w ξ ∂(μ.map (batch k τ i)) = gradF i w
  hgStoch_var : ∀ k τ i w,
    ∫ ξ, ‖gStoch i w ξ - gradF i w‖ ^ 2 ∂(μ.map (batch k τ i)) ≤ σ ^ 2
  /-- Selected client subset `S_k` of cardinality `r`. -/
  S : ℕ → Ω → Finset (Fin n)
  hS_meas : ∀ k, Measurable (S k)
  hS_card : ∀ k ω, S k ω ∈ (Finset.univ : Finset (Fin n)).powersetCard r
  hS_unif : ∀ k, ∀ B ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
    μ.real {ω | S k ω = B} = (Nat.choose n r : ℝ)⁻¹
  /-- Downlink channel noise `ν_k^{(i)}`. -/
  ν : ℕ → Fin n → Ω → H
  hν_meas : ∀ k i, Measurable (ν k i)
  hν_L2 : ∀ k i, MemLp (ν k i) 2 μ
  hν_mean : ∀ k i, ∫ ω, ν k i ω ∂μ = 0
  /-- Downlink noise second-moment bounds `N_{k,i}²`. -/
  N_sq : ℕ → Fin n → ℝ
  hN_sq : ∀ k i, 0 ≤ N_sq k i
  hν_var : ∀ k i, ∫ ω, ‖ν k i ω‖ ^ 2 ∂μ ≤ N_sq k i
  /-- Uplink channel noise `e_k^{(i)}`. -/
  e : ℕ → Fin n → Ω → H
  he_meas : ∀ k i, Measurable (e k i)
  he_L2 : ∀ k i, MemLp (e k i) 2 μ
  he_mean : ∀ k i, ∫ ω, e k i ω ∂μ = 0
  /-- Uplink noise second-moment bounds `U_{k,i}²`. -/
  U_sq : ℕ → Fin n → ℝ
  hU_sq : ∀ k i, 0 ≤ U_sq k i
  he_var : ∀ k i, ∫ ω, ‖e k i ω‖ ^ 2 ∂μ ≤ U_sq k i
  /-- Deterministic initial global iterate `w_0`. -/
  w0 : H
  /-- Independence of round-`k` randomness from prior rounds `s < k`. -/
  hRound_indep : ∀ k, IndepFun
    (fun ω ↦ (S k ω, (fun i ↦ ν k i ω), (fun τ i ↦ batch k τ i ω), (fun i ↦ e k i ω)))
    (fun ω (s : Fin k) ↦
      (S s.1 ω, (fun i ↦ ν s.1 i ω), (fun τ i ↦ batch s.1 τ i ω), (fun i ↦ e s.1 i ω))) μ
  /-- Pairwise independence of downlink noises `ν_k^{(i)}` across clients `i ≠ j`. -/
  hν_pairwise : ∀ k {i j : Fin n}, i ≠ j → IndepFun (ν k i) (ν k j) μ
  /-- Independence of uplink noise `e_k` from prior history, `S_k`, `ν_k`, and `batch_k`. -/
  he_indep : ∀ k, IndepFun (fun ω i ↦ e k i ω)
    (fun ω ↦ ((fun s : Fin k ↦
        (S s.1 ω, (fun i ↦ ν s.1 i ω), (fun τ i ↦ batch s.1 τ i ω), (fun i ↦ e s.1 i ω))),
      S k ω, (fun i ↦ ν k i ω), (fun τ i ↦ batch k τ i ω))) μ
  /-- Pairwise independence of uplink noises `e_k^{(i)}` across clients `i ≠ j`. -/
  he_pairwise : ∀ k {i j : Fin n}, i ≠ j → IndepFun (e k i) (e k j) μ
  /-- Independence of `S_k` from prior history, `ν_k`, `batch_k`, and `e_k`. -/
  hS_indep : ∀ k, IndepFun (S k)
    (fun ω ↦ ((fun s : Fin k ↦
        (S s.1 ω, (fun i ↦ ν s.1 i ω), (fun τ i ↦ batch s.1 τ i ω), (fun i ↦ e s.1 i ω))),
      (fun i ↦ ν k i ω), (fun τ i ↦ batch k τ i ω), (fun i ↦ e k i ω))) μ
  /-- Independence of step-`τ` mini-batches `batch k τ` from prior rounds, `ν_k`, and earlier
  local steps `t < τ`. -/
  hBatch_step_indep : ∀ k τ, IndepFun (fun ω i ↦ batch k τ i ω)
    (fun ω ↦ ((fun s : Fin k ↦
        (S s.1 ω, (fun i ↦ ν s.1 i ω), (fun t i ↦ batch s.1 t i ω), (fun i ↦ e s.1 i ω))),
      (fun i ↦ ν k i ω), (fun t : Fin τ ↦ fun i ↦ batch k t.1 i ω))) μ
  /-- Independence of client `i`'s step-`τ` mini-batch `batch k τ i` from prior rounds, `ν_k`,
  earlier local steps `t < τ`, and all other clients' step-`τ` mini-batches `m ≠ i`. -/
  hBatch_client_indep : ∀ k τ (i : Fin n), IndepFun (batch k τ i)
    (fun ω ↦ ((fun s : Fin k ↦
        (S s.1 ω, (fun m ↦ ν s.1 m ω), (fun t m ↦ batch s.1 t m ω), (fun m ↦ e s.1 m ω))),
      (fun m ↦ ν k m ω), (fun t : Fin τ ↦ fun m ↦ batch k t.1 m ω),
      (fun m : {m : Fin n // m ≠ i} ↦ batch k τ m.1 ω))) μ

namespace NoisyFedAvgSystem

variable {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Global objective `f(w) := n⁻¹ ∑ i, f_i(w)`. -/
@[expose] noncomputable def obj (sys : NoisyFedAvgSystem Ω Ξ H μ) (w : H) : ℝ :=
  globalObj sys.f w

/-- Definitional expansion of `NoisyFedAvgSystem.obj`. -/
theorem obj_def (sys : NoisyFedAvgSystem Ω Ξ H μ) (w : H) :
    sys.obj w = globalObj sys.f w := rfl

/-- Evaluation of `NoisyFedAvgSystem.obj` at `w`. -/
@[simp, grind =]
theorem obj_apply (sys : NoisyFedAvgSystem Ω Ξ H μ) (w : H) :
    sys.obj w = (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.f i w := by
  rw [obj_def, globalObj_apply]

/-- Global gradient `∇f(w) := n⁻¹ ∑ i, ∇f_i(w)`. -/
@[expose] noncomputable def grad (sys : NoisyFedAvgSystem Ω Ξ H μ) (w : H) : H :=
  globalGrad sys.gradF w

/-- Definitional expansion of `NoisyFedAvgSystem.grad`. -/
theorem grad_def (sys : NoisyFedAvgSystem Ω Ξ H μ) (w : H) :
    sys.grad w = globalGrad sys.gradF w := rfl

/-- Evaluation of `NoisyFedAvgSystem.grad` at `w`. -/
@[simp, grind =]
theorem grad_apply (sys : NoisyFedAvgSystem Ω Ξ H μ) (w : H) :
    sys.grad w = (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gradF i w := by
  rw [grad_def, globalGrad_apply]

/-- Every `NoisyFedAvgSystem` has at least one client (`1 ≤ sys.n`). -/
lemma hn_pos_nat (sys : NoisyFedAvgSystem Ω Ξ H μ) : 1 ≤ sys.n := by
  have := sys.hn
  omega

/-- Non-negativity of the global objective `sys.obj w ≥ 0` for all `w : H`. -/
lemma obj_nonneg (sys : NoisyFedAvgSystem Ω Ξ H μ) (w : H) : 0 ≤ sys.obj w :=
  globalObj_nonneg sys.hNonneg w

/-- The range of each client objective `sys.f i` is bounded below and its infimum `f_i*` is
non-negative (`0 ≤ sInf (Set.range (sys.f i))`). -/
theorem sInf_range_f_nonneg (sys : NoisyFedAvgSystem Ω Ξ H μ) (i : Fin sys.n) :
    BddBelow (Set.range (sys.f i)) ∧ 0 ≤ sInf (Set.range (sys.f i)) := by
  refine ⟨⟨0, ?_⟩, le_csInf (Set.range_nonempty (sys.f i)) ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact sys.hNonneg i w
  · rintro _ ⟨w, rfl⟩
    exact sys.hNonneg i w

/-- The range of the global objective `sys.obj` is bounded below and its infimum `f*` is
non-negative (`0 ≤ sInf (Set.range sys.obj)`). -/
theorem sInf_range_obj_nonneg (sys : NoisyFedAvgSystem Ω Ξ H μ) :
    BddBelow (Set.range sys.obj) ∧ 0 ≤ sInf (Set.range sys.obj) := by
  refine ⟨⟨0, ?_⟩, le_csInf (Set.range_nonempty sys.obj) ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact sys.obj_nonneg w
  · rintro _ ⟨w, rfl⟩
    exact sys.obj_nonneg w

/-- `L`-smoothness of the global objective `sys.obj` with gradient `sys.grad`. -/
lemma obj_hasLipschitzGrad (sys : NoisyFedAvgSystem Ω Ξ H μ) :
    TauCeti.HasLipschitzGrad sys.L sys.obj sys.grad :=
  hasLipschitzGrad_globalObj sys.hL.le sys.hSmooth

/-- Client-averaged uplink noise variance bound `n⁻¹ ∑ i, sys.U_sq k i` in round `k`. -/
noncomputable def uplinkRoundVar (sys : NoisyFedAvgSystem Ω Ξ H μ) (k : ℕ) : ℝ :=
  (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.U_sq k i

/-- Definitional expansion of `NoisyFedAvgSystem.uplinkRoundVar`. -/
theorem uplinkRoundVar_def (sys : NoisyFedAvgSystem Ω Ξ H μ) (k : ℕ) :
    sys.uplinkRoundVar k = (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.U_sq k i := by rfl

/-- Evaluation of `NoisyFedAvgSystem.uplinkRoundVar`. -/
@[simp, grind =]
theorem uplinkRoundVar_apply (sys : NoisyFedAvgSystem Ω Ξ H μ) (k : ℕ) :
    sys.uplinkRoundVar k = (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.U_sq k i := by rfl

/-- Non-negativity of `sys.uplinkRoundVar k`. -/
theorem uplinkRoundVar_nonneg (sys : NoisyFedAvgSystem Ω Ξ H μ) (k : ℕ) :
    0 ≤ sys.uplinkRoundVar k :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg sys.n))
    (Finset.sum_nonneg fun i _ ↦ sys.hU_sq k i)

/-- Client-averaged downlink noise variance bound `n⁻¹ ∑ i, sys.N_sq k i` in round `k`. -/
noncomputable def downlinkRoundVar (sys : NoisyFedAvgSystem Ω Ξ H μ) (k : ℕ) : ℝ :=
  (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i

/-- Definitional expansion of `NoisyFedAvgSystem.downlinkRoundVar`. -/
theorem downlinkRoundVar_def (sys : NoisyFedAvgSystem Ω Ξ H μ) (k : ℕ) :
    sys.downlinkRoundVar k = (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i := by rfl

/-- Evaluation of `NoisyFedAvgSystem.downlinkRoundVar`. -/
@[simp, grind =]
theorem downlinkRoundVar_apply (sys : NoisyFedAvgSystem Ω Ξ H μ) (k : ℕ) :
    sys.downlinkRoundVar k = (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i := by rfl

/-- Non-negativity of `sys.downlinkRoundVar k`. -/
theorem downlinkRoundVar_nonneg (sys : NoisyFedAvgSystem Ω Ξ H μ) (k : ℕ) :
    0 ≤ sys.downlinkRoundVar k :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg sys.n))
    (Finset.sum_nonneg fun i _ ↦ sys.hN_sq k i)

/-- Local client SGD trajectory starting from `w : H` with downlink noise `ν : Fin sys.n → H`
and mini-batches `b : ℕ → Fin sys.n → Ξ`. -/
@[expose] noncomputable def localTraj (sys : NoisyFedAvgSystem Ω Ξ H μ) (η : ℝ)
    (w : H) (ν : Fin sys.n → H) (b : ℕ → Fin sys.n → Ξ) : ℕ → Fin sys.n → H
  | 0, i => w + ν i
  | τ + 1, i =>
      let prev := localTraj sys η w ν b τ i
      prev - η • sys.gStoch i prev (b τ i)

lemma localTraj_eq_sum (sys : NoisyFedAvgSystem Ω Ξ H μ) (η : ℝ)
    (w : H) (ν : Fin sys.n → H) (b : ℕ → Fin sys.n → Ξ) :
    ∀ τ i, localTraj sys η w ν b τ i =
      w + ν i - η • ∑ t ∈ Finset.range τ, sys.gStoch i (localTraj sys η w ν b t i) (b t i)
  | 0, _ => by simp [localTraj]
  | τ + 1, i => by
    have ih := localTraj_eq_sum sys η w ν b τ i
    dsimp only [localTraj]
    rw [Finset.sum_range_succ, smul_add, ← sub_sub, ← ih]

/-- Prefix realization of `localTraj` at step `τ` depending only on `(b t ·)_{t < τ}`. -/
@[expose] noncomputable def localTrajPrefix (sys : NoisyFedAvgSystem Ω Ξ H μ) (η : ℝ) :
    ∀ τ : ℕ, H → (Fin sys.n → H) → (Fin τ → Fin sys.n → Ξ) → Fin sys.n → H
  | 0, w, ν, _, i => w + ν i
  | τ + 1, w, ν, b, i =>
      let prev := localTrajPrefix sys η τ w ν (fun t : Fin τ ↦ b t.castSucc) i
      prev - η • sys.gStoch i prev (b ⟨τ, Nat.lt_succ_self τ⟩ i)

lemma localTraj_eq_prefix (sys : NoisyFedAvgSystem Ω Ξ H μ) (η : ℝ)
    (w : H) (ν : Fin sys.n → H) (b : ℕ → Fin sys.n → Ξ) :
    ∀ τ, localTraj sys η w ν b τ =
      localTrajPrefix sys η τ w ν (fun t : Fin τ ↦ b t.1)
  | 0 => rfl
  | τ + 1 => by
    ext i
    dsimp only [localTraj, localTrajPrefix]
    rw [localTraj_eq_prefix sys η w ν b τ]
    rfl

lemma measurable_localTrajPrefix (sys : NoisyFedAvgSystem Ω Ξ H μ) (η : ℝ) :
    ∀ τ : ℕ, Measurable (fun p : H × (Fin sys.n → H) × (Fin τ → Fin sys.n → Ξ) ↦
      localTrajPrefix sys η τ p.1 p.2.1 p.2.2)
  | 0 => Measurable.of_eval fun i ↦
      measurable_fst.add ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
  | τ + 1 => by
    let idx : Fin (τ + 1) := ⟨τ, Nat.lt_succ_self τ⟩
    have hprev : Measurable (fun p : H × (Fin sys.n → H) × (Fin (τ + 1) → Fin sys.n → Ξ) ↦
        localTrajPrefix sys η τ p.1 p.2.1 (fun t : Fin τ ↦ p.2.2 t.castSucc)) :=
      (measurable_localTrajPrefix sys η τ).comp
        (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          ((Measurable.of_eval fun t ↦ measurable_pi_apply (Fin.castSucc t)).comp
            (measurable_snd.comp measurable_snd))))
    refine Measurable.of_eval fun i ↦ ?_
    have hpi : Measurable (fun p : H × (Fin sys.n → H) × (Fin (τ + 1) → Fin sys.n → Ξ) ↦
        localTrajPrefix sys η τ p.1 p.2.1 (fun t : Fin τ ↦ p.2.2 t.castSucc) i) :=
      (measurable_pi_apply i).comp hprev
    have hbi : Measurable (fun p : H × (Fin sys.n → H) × (Fin (τ + 1) → Fin sys.n → Ξ) ↦
        p.2.2 idx i) :=
      (measurable_pi_apply i).comp
        ((measurable_pi_apply idx).comp (measurable_snd.comp measurable_snd))
    have hg : Measurable (Function.uncurry (sys.gStoch i)) := (sys.hgStoch_meas i).measurable
    exact hpi.sub ((hg.comp (hpi.prodMk hbi)).const_smul η)

/-- Round-`k` tuple `(S_k, ν_k, batch_k, e_k)`. -/
@[expose] def roundTuple (sys : NoisyFedAvgSystem Ω Ξ H μ) (k : ℕ) (ω : Ω) :
    RoundData sys.n Ξ H :=
  (sys.S k ω, (fun i ↦ sys.ν k i ω), (fun τ i ↦ sys.batch k τ i ω), (fun i ↦ sys.e k i ω))

/-- History tuple of rounds `s < k`. -/
@[expose] def hist (sys : NoisyFedAvgSystem Ω Ξ H μ) (k : ℕ) (ω : Ω) :
    Fin k → RoundData sys.n Ξ H :=
  fun s ↦ sys.roundTuple s.1 ω

/-- Global iterate sequence `w_k` for `Noisy-FedAvg` parameterized by uplink noise scale `c : ℝ`
(`c = 1` for Algorithm 1 / eq. `(6)`; `c = η` for step-size-normalized uplink). -/
@[expose] noncomputable def globalIterateOfScale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) : ℕ → Ω → H
  | 0, _ => sys.w0
  | k + 1, ω =>
      let w := globalIterateOfScale sys η c k ω
      let loc := localTraj sys η w (fun i ↦ sys.ν k i ω) (fun τ i ↦ sys.batch k τ i ω)
      w - (sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω, (loc 0 i - loc sys.E i + c • sys.e k i ω)

/-- Initial global iterate `w_0 = sys.w0`. -/
@[simp] theorem globalIterateOfScale_zero (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (ω : Ω) : sys.globalIterateOfScale η c 0 ω = sys.w0 := rfl

/-- Global iterate sequence `w_k` for `Noisy-FedAvg` as stated in Algorithm 1 (`c = 1`). -/
@[expose] noncomputable def globalIterate (sys : NoisyFedAvgSystem Ω Ξ H μ) (η : ℝ) :
    ℕ → Ω → H :=
  sys.globalIterateOfScale η 1

/-- Definitional expansion of `NoisyFedAvgSystem.globalIterate`. -/
theorem globalIterate_def (sys : NoisyFedAvgSystem Ω Ξ H μ) (η : ℝ) :
    sys.globalIterate η = sys.globalIterateOfScale η 1 := rfl

/-- Evaluation of `NoisyFedAvgSystem.globalIterate`. -/
@[simp, grind =]
theorem globalIterate_apply (sys : NoisyFedAvgSystem Ω Ξ H μ) (η : ℝ) (k : ℕ) (ω : Ω) :
    sys.globalIterate η k ω = sys.globalIterateOfScale η 1 k ω := rfl

/-- Local client iterate `w_{k,τ}^{(i)}` in round `k` and local step `τ`. -/
@[expose] noncomputable def localIterateOfScale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) (ω : Ω) : H :=
  localTraj sys η (sys.globalIterateOfScale η c k ω)
    (fun j ↦ sys.ν k j ω) (fun t j ↦ sys.batch k t j ω) τ i

/-- Definitional expansion of `NoisyFedAvgSystem.localIterateOfScale`. -/
theorem localIterateOfScale_def (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) (ω : Ω) :
    sys.localIterateOfScale η c k τ i ω =
      localTraj sys η (sys.globalIterateOfScale η c k ω)
        (fun j ↦ sys.ν k j ω) (fun t j ↦ sys.batch k t j ω) τ i := rfl

/-- Local stochastic gradient `gHat_{k,τ}^{(i)} := gStoch i w_{k,τ}^{(i)} batch_{k,τ}^{(i)}`. -/
@[expose] noncomputable def gHatOfScale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) (ω : Ω) : H :=
  sys.gStoch i (sys.localIterateOfScale η c k τ i ω) (sys.batch k τ i ω)

/-- Definitional expansion of `NoisyFedAvgSystem.gHatOfScale`. -/
theorem gHatOfScale_def (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) (ω : Ω) :
    sys.gHatOfScale η c k τ i ω =
      sys.gStoch i (sys.localIterateOfScale η c k τ i ω) (sys.batch k τ i ω) := rfl

/-- Client-averaged true gradient `u_{k,τ} := n⁻¹ ∑ i, ∇f_i(w_{k,τ}^{(i)})`. -/
@[expose] noncomputable def uTrueOfScale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (ω : Ω) : H :=
  (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gradF i (sys.localIterateOfScale η c k τ i ω)

/-- Definitional expansion of `NoisyFedAvgSystem.uTrueOfScale`. -/
theorem uTrueOfScale_def (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (ω : Ω) :
    sys.uTrueOfScale η c k τ ω =
      (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gradF i (sys.localIterateOfScale η c k τ i ω) := rfl

/-- Client-averaged stochastic gradient `uHat_{k,τ} := n⁻¹ ∑ i, gHat_{k,τ}^{(i)}`. -/
@[expose] noncomputable def uHatOfScale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (ω : Ω) : H :=
  (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gHatOfScale η c k τ i ω

/-- Definitional expansion of `NoisyFedAvgSystem.uHatOfScale`. -/
theorem uHatOfScale_def (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (ω : Ω) :
    sys.uHatOfScale η c k τ ω =
      (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, sys.gHatOfScale η c k τ i ω := rfl

lemma localIterateOfScale_zero (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) (i : Fin sys.n) (ω : Ω) :
    sys.localIterateOfScale η c k 0 i ω =
      sys.globalIterateOfScale η c k ω + sys.ν k i ω := rfl

lemma localIterateOfScale_succ (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) (ω : Ω) :
    sys.localIterateOfScale η c k (τ + 1) i ω =
      sys.localIterateOfScale η c k τ i ω - η • sys.gHatOfScale η c k τ i ω := rfl

lemma localIterateOfScale_eq_sum (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) (ω : Ω) :
    sys.localIterateOfScale η c k τ i ω =
      sys.globalIterateOfScale η c k ω + sys.ν k i ω -
        η • ∑ t ∈ Finset.range τ, sys.gHatOfScale η c k t i ω :=
  localTraj_eq_sum sys η _ _ _ τ i

lemma globalIterateOfScale_succ_eq (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) (ω : Ω) :
    sys.globalIterateOfScale η c (k + 1) ω =
      sys.globalIterateOfScale η c k ω -
        η • ((sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω,
          ∑ τ ∈ Finset.range sys.E, sys.gHatOfScale η c k τ i ω) -
        c • ((sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω, sys.e k i ω) := by
  dsimp only [globalIterateOfScale, localIterateOfScale, gHatOfScale]
  have hdiff : ∀ i : Fin sys.n,
      localTraj sys η (sys.globalIterateOfScale η c k ω)
          (fun j ↦ sys.ν k j ω) (fun t j ↦ sys.batch k t j ω) 0 i -
        localTraj sys η (sys.globalIterateOfScale η c k ω)
          (fun j ↦ sys.ν k j ω) (fun t j ↦ sys.batch k t j ω) sys.E i =
      η • ∑ τ ∈ Finset.range sys.E,
        sys.gStoch i (localTraj sys η (sys.globalIterateOfScale η c k ω)
          (fun j ↦ sys.ν k j ω) (fun t j ↦ sys.batch k t j ω) τ i) (sys.batch k τ i ω) := by
    intro i
    rw [localTraj_eq_sum sys η _ _ _ 0 i, localTraj_eq_sum sys η _ _ _ sys.E i]
    simp only [Finset.range_zero, Finset.sum_empty, smul_zero, sub_zero]
    abel
  simp_rw [hdiff, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_comm (sys.r : ℝ)⁻¹]
  abel

/-- Deterministic measurable map realizing `sys.globalIterateOfScale η c k` from `sys.hist k`. -/
@[expose] noncomputable def globalIterateMap (sys : NoisyFedAvgSystem Ω Ξ H μ) (η c : ℝ) :
    ∀ k : ℕ, (Fin k → RoundData sys.n Ξ H) → H
  | 0, _ => sys.w0
  | k + 1, h =>
      let w := globalIterateMap sys η c k (fun s : Fin k ↦ h s.castSucc)
      let cur := h ⟨k, Nat.lt_succ_self k⟩
      let loc := localTraj sys η w cur.2.1 cur.2.2.1
      w - (sys.r : ℝ)⁻¹ • ∑ i ∈ cur.1, (loc 0 i - loc sys.E i + c • cur.2.2.2 i)

lemma globalIterateOfScale_eq_map (sys : NoisyFedAvgSystem Ω Ξ H μ) (η c : ℝ) :
    ∀ k, sys.globalIterateOfScale η c k = fun ω ↦ globalIterateMap sys η c k (sys.hist k ω)
  | 0 => rfl
  | k + 1 => by
    ext ω
    dsimp only [globalIterateOfScale, globalIterateMap, hist, roundTuple]
    rw [globalIterateOfScale_eq_map sys η c k]
    rfl

lemma measurable_globalIterateMap (sys : NoisyFedAvgSystem Ω Ξ H μ) (η c : ℝ) :
    ∀ k, Measurable (globalIterateMap sys η c k)
  | 0 => measurable_const
  | k + 1 => by
    classical
    let idx : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    have hprev : Measurable (fun h : Fin (k + 1) → RoundData sys.n Ξ H ↦
        globalIterateMap sys η c k (fun s : Fin k ↦ h s.castSucc)) :=
      (measurable_globalIterateMap sys η c k).comp
        (Measurable.of_eval fun s ↦ measurable_pi_apply (Fin.castSucc s))
    have hcur : Measurable (fun h : Fin (k + 1) → RoundData sys.n Ξ H ↦ h idx) :=
      measurable_pi_apply idx
    have hS : Measurable (fun h : Fin (k + 1) → RoundData sys.n Ξ H ↦ (h idx).1) :=
      measurable_fst.comp hcur
    have hν : Measurable (fun h : Fin (k + 1) → RoundData sys.n Ξ H ↦ (h idx).2.1) :=
      (measurable_fst.comp measurable_snd).comp hcur
    have hb_pre : ∀ τ : ℕ, Measurable (fun h : Fin (k + 1) → RoundData sys.n Ξ H ↦
        fun t : Fin τ ↦ (h idx).2.2.1 t.1) := fun τ ↦
      Measurable.of_eval fun t ↦
        (measurable_pi_apply t.1).comp
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp hcur)
    have he : ∀ i : Fin sys.n, Measurable (fun h : Fin (k + 1) → RoundData sys.n Ξ H ↦
        (h idx).2.2.2 i) := fun i ↦
      (measurable_pi_apply i).comp
        ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp hcur)
    have hloc0 : ∀ i : Fin sys.n, Measurable (fun h : Fin (k + 1) → RoundData sys.n Ξ H ↦
        localTraj sys η (globalIterateMap sys η c k (fun s : Fin k ↦ h s.castSucc))
          (h idx).2.1 (h idx).2.2.1 0 i) := by
      intro i
      simp_rw [localTraj_eq_prefix]
      exact (measurable_pi_apply i).comp
        ((measurable_localTrajPrefix sys η 0).comp
          (hprev.prodMk (hν.prodMk (hb_pre 0))))
    have hlocE : ∀ i : Fin sys.n, Measurable (fun h : Fin (k + 1) → RoundData sys.n Ξ H ↦
        localTraj sys η (globalIterateMap sys η c k (fun s : Fin k ↦ h s.castSucc))
          (h idx).2.1 (h idx).2.2.1 sys.E i) := by
      intro i
      simp_rw [localTraj_eq_prefix]
      exact (measurable_pi_apply i).comp
        ((measurable_localTrajPrefix sys η sys.E).comp
          (hprev.prodMk (hν.prodMk (hb_pre sys.E))))
    have hterm : ∀ i : Fin sys.n, Measurable (fun h : Fin (k + 1) → RoundData sys.n Ξ H ↦
        localTraj sys η (globalIterateMap sys η c k (fun s : Fin k ↦ h s.castSucc))
          (h idx).2.1 (h idx).2.2.1 0 i -
        localTraj sys η (globalIterateMap sys η c k (fun s : Fin k ↦ h s.castSucc))
          (h idx).2.1 (h idx).2.2.1 sys.E i + c • (h idx).2.2.2 i) :=
      fun i ↦ ((hloc0 i).sub (hlocE i)).add ((he i).const_smul c)
    have hsum : Measurable (fun h : Fin (k + 1) → RoundData sys.n Ξ H ↦
        ∑ i ∈ (h idx).1,
          (localTraj sys η (globalIterateMap sys η c k (fun s : Fin k ↦ h s.castSucc))
            (h idx).2.1 (h idx).2.2.1 0 i -
          localTraj sys η (globalIterateMap sys η c k (fun s : Fin k ↦ h s.castSucc))
            (h idx).2.1 (h idx).2.2.1 sys.E i + c • (h idx).2.2.2 i)) := by
      have hsplit : (fun h : Fin (k + 1) → RoundData sys.n Ξ H ↦
            ∑ i ∈ (h idx).1,
              (localTraj sys η (globalIterateMap sys η c k (fun s : Fin k ↦ h s.castSucc))
                (h idx).2.1 (h idx).2.2.1 0 i -
              localTraj sys η (globalIterateMap sys η c k (fun s : Fin k ↦ h s.castSucc))
                (h idx).2.1 (h idx).2.2.1 sys.E i + c • (h idx).2.2.2 i)) =
          fun h ↦ ∑ i : Fin sys.n, if i ∈ (h idx).1 then
              (localTraj sys η (globalIterateMap sys η c k (fun s : Fin k ↦ h s.castSucc))
                (h idx).2.1 (h idx).2.2.1 0 i -
              localTraj sys η (globalIterateMap sys η c k (fun s : Fin k ↦ h s.castSucc))
                (h idx).2.1 (h idx).2.2.1 sys.E i + c • (h idx).2.2.2 i)
            else 0 := by
        ext h
        simp [Finset.sum_ite_mem]
      rw [hsplit]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      have hmem : MeasurableSet
          ((fun h : Fin (k + 1) → RoundData sys.n Ξ H ↦ (h idx).1) ⁻¹'
            {s : Finset (Fin sys.n) | i ∈ s}) :=
        MeasurableSet.of_discrete.preimage hS
      exact (hterm i).ite hmem measurable_const
    exact hprev.sub (hsum.const_smul (sys.r : ℝ)⁻¹)

/-- Measurability of `sys.hist k`. -/
theorem hist_meas (sys : NoisyFedAvgSystem Ω Ξ H μ) (k : ℕ) : Measurable (sys.hist k) := by
  refine Measurable.of_eval fun s ↦ ?_
  have h1 := sys.hS_meas s.1
  have h2 := Measurable.of_eval fun i ↦ sys.hν_meas s.1 i
  have h3 := Measurable.of_eval fun τ ↦ Measurable.of_eval fun i ↦ sys.hBatch_meas s.1 τ i
  have h4 := Measurable.of_eval fun i ↦ sys.he_meas s.1 i
  exact h1.prodMk (h2.prodMk (h3.prodMk h4))

/-- Measurability of `sys.globalIterateOfScale η c k` for every `k : ℕ`. -/
theorem globalIterateOfScale_meas (sys : NoisyFedAvgSystem Ω Ξ H μ) (η c : ℝ) (k : ℕ) :
    Measurable (sys.globalIterateOfScale η c k) := by
  rw [globalIterateOfScale_eq_map]
  exact (measurable_globalIterateMap sys η c k).comp (sys.hist_meas k)

/-- Measurability of `sys.localIterateOfScale η c k τ` for all `k, τ : ℕ`. -/
theorem localIterateOfScale_meas (sys : NoisyFedAvgSystem Ω Ξ H μ) (η c : ℝ) (k τ : ℕ) :
    Measurable (fun ω i ↦ sys.localIterateOfScale η c k τ i ω) := by
  have heq : (fun ω i ↦ sys.localIterateOfScale η c k τ i ω) =
      fun ω ↦ localTrajPrefix sys η τ (sys.globalIterateOfScale η c k ω)
        (fun j ↦ sys.ν k j ω) (fun t : Fin τ ↦ fun j ↦ sys.batch k t.1 j ω) := by
    ext ω i
    dsimp only [localIterateOfScale]
    rw [localTraj_eq_prefix]
  rw [heq]
  have hν : Measurable (fun ω j ↦ sys.ν k j ω) := Measurable.of_eval fun j ↦ sys.hν_meas k j
  have hb : Measurable (fun ω (t : Fin τ) j ↦ sys.batch k t.1 j ω) :=
    Measurable.of_eval fun t ↦ Measurable.of_eval fun j ↦ sys.hBatch_meas k t.1 j
  exact (measurable_localTrajPrefix sys η τ).comp
    ((sys.globalIterateOfScale_meas η c k).prodMk (hν.prodMk hb))

theorem localIterateOfScale_client_meas (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) :
    Measurable (sys.localIterateOfScale η c k τ i) :=
  (measurable_pi_apply i).comp (sys.localIterateOfScale_meas η c k τ)

/-- Independence of step-`τ` mini-batches `batch k τ` from `(globalIterateOfScale η c k,
localIterateOfScale η c k τ)`. -/
theorem indepFun_batch_step_localIterate (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) :
    IndepFun (fun ω i ↦ sys.batch k τ i ω)
      (fun ω ↦ (sys.globalIterateOfScale η c k ω,
        fun i ↦ sys.localIterateOfScale η c k τ i ω)) μ := by
  have heq : (fun ω ↦ (sys.globalIterateOfScale η c k ω,
        fun i ↦ sys.localIterateOfScale η c k τ i ω)) =
      fun ω ↦
        let w := globalIterateMap sys η c k (sys.hist k ω)
        (w, localTrajPrefix sys η τ w (fun j ↦ sys.ν k j ω)
          (fun t : Fin τ ↦ fun j ↦ sys.batch k t.1 j ω)) := by
    ext ω
    · rw [globalIterateOfScale_eq_map]
    · simp only [localIterateOfScale]
      rw [globalIterateOfScale_eq_map, localTraj_eq_prefix]
  rw [heq]
  have hmap : Measurable (fun p : (Fin k → RoundData sys.n Ξ H) × (Fin sys.n → H) ×
        (Fin τ → Fin sys.n → Ξ) ↦
      let w := globalIterateMap sys η c k p.1
      (w, localTrajPrefix sys η τ w p.2.1 p.2.2)) := by
    have hw : Measurable (fun p : (Fin k → RoundData sys.n Ξ H) × (Fin sys.n → H) ×
        (Fin τ → Fin sys.n → Ξ) ↦ globalIterateMap sys η c k p.1) :=
      (measurable_globalIterateMap sys η c k).comp measurable_fst
    exact hw.prodMk ((measurable_localTrajPrefix sys η τ).comp (hw.prodMk measurable_snd))
  exact (sys.hBatch_step_indep k τ).comp measurable_id hmap

/-- Independence of client `i`'s step-`τ` mini-batch `batch k τ i` from all client iterates
`localIterateOfScale η c k τ` and all other clients' step-`τ` mini-batches `m ≠ i`. -/
theorem indepFun_batch_client_localIterate (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) :
    IndepFun (sys.batch k τ i)
      (fun ω ↦ ((fun m ↦ sys.localIterateOfScale η c k τ m ω),
        (fun m : {m : Fin sys.n // m ≠ i} ↦ sys.batch k τ m.1 ω))) μ := by
  have heq : (fun ω ↦ ((fun m ↦ sys.localIterateOfScale η c k τ m ω),
        (fun m : {m : Fin sys.n // m ≠ i} ↦ sys.batch k τ m.1 ω))) =
      fun ω ↦
        (localTrajPrefix sys η τ (globalIterateMap sys η c k (sys.hist k ω))
          (fun m ↦ sys.ν k m ω) (fun t : Fin τ ↦ fun m ↦ sys.batch k t.1 m ω),
        (fun m : {m : Fin sys.n // m ≠ i} ↦ sys.batch k τ m.1 ω)) := by
    ext ω
    · simp only [localIterateOfScale]
      rw [globalIterateOfScale_eq_map, localTraj_eq_prefix]
    · rfl
  rw [heq]
  let T := (Fin k → RoundData sys.n Ξ H) × (Fin sys.n → H) ×
    (Fin τ → Fin sys.n → Ξ) × ({m : Fin sys.n // m ≠ i} → Ξ)
  have hmap : Measurable (fun p : T ↦
      (localTrajPrefix sys η τ (globalIterateMap sys η c k p.1) p.2.1 p.2.2.1, p.2.2.2)) := by
    have hw : Measurable (fun p : T ↦ globalIterateMap sys η c k p.1) :=
      (measurable_globalIterateMap sys η c k).comp measurable_fst
    have hloc := (measurable_localTrajPrefix sys η τ).comp
      (hw.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
    exact hloc.prodMk (measurable_snd.comp (measurable_snd.comp measurable_snd))
  exact (sys.hBatch_client_indep k τ i).comp measurable_id hmap

/-- Second-moment quadratic upper bound for `sys.gStoch i y` under `μ.map (batch k τ i)`. -/
private lemma integral_gStoch_norm_sq_le (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (k τ : ℕ) (i : Fin sys.n) (y : H) :
    ∫ ξ, ‖sys.gStoch i y ξ‖ ^ 2 ∂(μ.map (sys.batch k τ i)) ≤
      (2 * sys.σ ^ 2 + 4 * ‖sys.gradF i 0‖ ^ 2) + 4 * sys.L ^ 2 * ‖y‖ ^ 2 := by
  have hg_L2 := sys.hgStoch_L2 k τ i y
  have hg_sq : Integrable (fun ξ ↦ ‖sys.gStoch i y ξ‖ ^ 2) (μ.map (sys.batch k τ i)) :=
    hg_L2.integrable_norm_pow (by norm_num)
  have hdiff_L2 : MemLp (fun ξ ↦ sys.gStoch i y ξ - sys.gradF i y) 2
      (μ.map (sys.batch k τ i)) :=
    hg_L2.sub (memLp_const (sys.gradF i y))
  have hdiff_sq : Integrable (fun ξ ↦ ‖sys.gStoch i y ξ - sys.gradF i y‖ ^ 2)
      (μ.map (sys.batch k τ i)) :=
    hdiff_L2.integrable_norm_pow (by norm_num)
  have hpt : ∀ ξ, ‖sys.gStoch i y ξ‖ ^ 2 ≤
      2 * ‖sys.gStoch i y ξ - sys.gradF i y‖ ^ 2 + 2 * ‖sys.gradF i y‖ ^ 2 := fun ξ ↦ by
    have h1 : ‖sys.gStoch i y ξ‖ ≤ ‖sys.gStoch i y ξ - sys.gradF i y‖ + ‖sys.gradF i y‖ := by
      simpa [sub_add_cancel] using norm_add_le (sys.gStoch i y ξ - sys.gradF i y) (sys.gradF i y)
    nlinarith [sq_nonneg (‖sys.gStoch i y ξ - sys.gradF i y‖ - ‖sys.gradF i y‖),
      norm_nonneg (sys.gStoch i y ξ)]
  have hint_rhs : Integrable (fun ξ ↦
      2 * ‖sys.gStoch i y ξ - sys.gradF i y‖ ^ 2 + 2 * ‖sys.gradF i y‖ ^ 2)
      (μ.map (sys.batch k τ i)) :=
    (hdiff_sq.const_mul 2).add (integrable_const _)
  have hint_le : ∫ ξ, ‖sys.gStoch i y ξ‖ ^ 2 ∂(μ.map (sys.batch k τ i)) ≤
      2 * sys.σ ^ 2 + 2 * ‖sys.gradF i y‖ ^ 2 := by
    calc ∫ ξ, ‖sys.gStoch i y ξ‖ ^ 2 ∂(μ.map (sys.batch k τ i))
        ≤ ∫ ξ, (2 * ‖sys.gStoch i y ξ - sys.gradF i y‖ ^ 2 + 2 * ‖sys.gradF i y‖ ^ 2)
            ∂(μ.map (sys.batch k τ i)) :=
          integral_mono hg_sq hint_rhs hpt
      _ = 2 * ∫ ξ, ‖sys.gStoch i y ξ - sys.gradF i y‖ ^ 2 ∂(μ.map (sys.batch k τ i)) +
            2 * ‖sys.gradF i y‖ ^ 2 := by
          rw [integral_add (hdiff_sq.const_mul 2) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ ≤ 2 * sys.σ ^ 2 + 2 * ‖sys.gradF i y‖ ^ 2 := by
          linarith [sys.hgStoch_var k τ i y]
  have hgrad_bd : ‖sys.gradF i y‖ ^ 2 ≤ 2 * ‖sys.gradF i 0‖ ^ 2 + 2 * sys.L ^ 2 * ‖y‖ ^ 2 := by
    have hlip := (sys.hSmooth i).lipschitz y 0
    rw [sub_zero] at hlip
    have htri : ‖sys.gradF i y‖ ≤ ‖sys.gradF i 0‖ + sys.L * ‖y‖ := by
      linarith [norm_le_insert' (sys.gradF i y) (sys.gradF i 0)]
    have hsq : ‖sys.gradF i y‖ ^ 2 ≤ (‖sys.gradF i 0‖ + sys.L * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖sys.gradF i 0‖ - sys.L * ‖y‖)]
  linarith

/-- Inductive `L²(μ)` membership for `globalIterateOfScale`, `localIterateOfScale`, and
`gHatOfScale` across all rounds `k` and local steps `τ`. -/
theorem global_and_local_memLp_two (sys : NoisyFedAvgSystem Ω Ξ H μ) (η c : ℝ) :
    ∀ k : ℕ, MemLp (sys.globalIterateOfScale η c k) 2 μ ∧
      (∀ τ i, MemLp (sys.localIterateOfScale η c k τ i) 2 μ) ∧
      (∀ τ i, MemLp (sys.gHatOfScale η c k τ i) 2 μ)
  | 0 => by
    have hloc_and_g : ∀ τ : ℕ, (∀ i, MemLp (sys.localIterateOfScale η c 0 τ i) 2 μ) ∧
        (∀ i, MemLp (sys.gHatOfScale η c 0 τ i) 2 μ) := by
      intro τ
      induction τ with
      | zero =>
        have hloc0 : ∀ i, MemLp (sys.localIterateOfScale η c 0 0 i) 2 μ := fun i ↦ by
          change MemLp (fun ω ↦ sys.w0 + sys.ν 0 i ω) 2 μ
          exact (memLp_const sys.w0).add (sys.hν_L2 0 i)
        refine ⟨hloc0, fun i ↦ ?_⟩
        have hind : IndepFun (sys.localIterateOfScale η c 0 0 i) (sys.batch 0 0 i) μ :=
          ((sys.indepFun_batch_client_localIterate η c 0 0 i).symm).comp
            ((measurable_pi_apply i).comp measurable_fst) measurable_id
        exact memLp_two_comp_indepFun_of_quad hind
          (sys.localIterateOfScale_client_meas η c 0 0 i) (sys.hBatch_meas 0 0 i)
          (sys.hgStoch_meas i) (sys.hgStoch_L2 0 0 i) stronglyMeasurable_id (hloc0 i)
          (by positivity) (by positivity) (sys.integral_gStoch_norm_sq_le 0 0 i)
      | succ τ ih =>
        have hloc_succ : ∀ i, MemLp (sys.localIterateOfScale η c 0 (τ + 1) i) 2 μ := fun i ↦ by
          change MemLp (fun ω ↦ sys.localIterateOfScale η c 0 τ i ω -
            η • sys.gHatOfScale η c 0 τ i ω) 2 μ
          exact (ih.1 i).sub ((ih.2 i).const_smul η)
        refine ⟨hloc_succ, fun i ↦ ?_⟩
        have hind : IndepFun (sys.localIterateOfScale η c 0 (τ + 1) i)
            (sys.batch 0 (τ + 1) i) μ :=
          ((sys.indepFun_batch_client_localIterate η c 0 (τ + 1) i).symm).comp
            ((measurable_pi_apply i).comp measurable_fst) measurable_id
        exact memLp_two_comp_indepFun_of_quad hind
          (sys.localIterateOfScale_client_meas η c 0 (τ + 1) i) (sys.hBatch_meas 0 (τ + 1) i)
          (sys.hgStoch_meas i) (sys.hgStoch_L2 0 (τ + 1) i) stronglyMeasurable_id
          (hloc_succ i) (by positivity) (by positivity)
          (sys.integral_gStoch_norm_sq_le 0 (τ + 1) i)
    exact ⟨memLp_const sys.w0, fun τ i ↦ (hloc_and_g τ).1 i, fun τ i ↦ (hloc_and_g τ).2 i⟩
  | k + 1 => by
    have hk := sys.global_and_local_memLp_two η c k
    have hw_k1 : MemLp (sys.globalIterateOfScale η c (k + 1)) 2 μ := by
      have heq : sys.globalIterateOfScale η c (k + 1) = fun ω ↦
          sys.globalIterateOfScale η c k ω -
            η • ((sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω,
              ∑ τ ∈ Finset.range sys.E, sys.gHatOfScale η c k τ i ω) -
            c • ((sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω, sys.e k i ω) :=
        funext (sys.globalIterateOfScale_succ_eq η c k)
      rw [heq]
      have hsum_L2 : ∀ (v : Fin sys.n → Ω → H), (∀ i, Measurable (v i)) →
          (∀ i, MemLp (v i) 2 μ) → MemLp (fun ω ↦ ∑ i ∈ sys.S k ω, v i ω) 2 μ := by
        intro v hv_meas hv
        have hmeas_S : Measurable (fun ω ↦ ∑ i ∈ sys.S k ω, v i ω) := by
          have hsplit : (fun ω ↦ ∑ i ∈ sys.S k ω, v i ω) =
              fun ω ↦ ∑ i : Fin sys.n, if i ∈ sys.S k ω then v i ω else 0 := by
            ext ω
            simp [Finset.sum_ite_mem]
          rw [hsplit]
          refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
          have hmem : MeasurableSet
              (sys.S k ⁻¹' {s : Finset (Fin sys.n) | i ∈ s}) :=
            MeasurableSet.of_discrete.preimage (sys.hS_meas k)
          exact (hv_meas i).ite hmem measurable_const
        have hsum_all : MemLp (fun ω ↦ ∑ i : Fin sys.n, ‖v i ω‖) 2 μ := by
          have h : ∀ s : Finset (Fin sys.n), MemLp (fun ω ↦ ∑ i ∈ s, ‖v i ω‖) 2 μ := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact (hv a).norm.add ih
          exact h Finset.univ
        exact hsum_all.mono' hmeas_S.aestronglyMeasurable (Eventually.of_forall fun ω ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) fun i _ _ ↦ norm_nonneg _))
      have hg_meas_i : ∀ i, Measurable (fun ω ↦ ∑ τ ∈ Finset.range sys.E,
          sys.gHatOfScale η c k τ i ω) := fun i ↦
        Finset.measurable_sum (Finset.range sys.E) fun τ _ ↦
          (sys.hgStoch_meas i).measurable.comp
            ((sys.localIterateOfScale_client_meas η c k τ i).prodMk (sys.hBatch_meas k τ i))
      have hg_sum_i : ∀ i, MemLp (fun ω ↦ ∑ τ ∈ Finset.range sys.E,
          sys.gHatOfScale η c k τ i ω) 2 μ := by
        intro i
        induction sys.E with
        | zero => simp
        | succ m ih =>
          simp_rw [Finset.sum_range_succ]
          exact ih.add (hk.2.2 m i)
      have hterm1 := (hsum_L2 _ hg_meas_i hg_sum_i).const_smul (sys.r : ℝ)⁻¹ |>.const_smul η
      have hterm2 :=
        (hsum_L2 (sys.e k) (sys.he_meas k) (sys.he_L2 k)).const_smul (sys.r : ℝ)⁻¹ |>.const_smul c
      exact (hk.1.sub hterm1).sub hterm2
    have hloc_and_g : ∀ τ : ℕ, (∀ i, MemLp (sys.localIterateOfScale η c (k + 1) τ i) 2 μ) ∧
        (∀ i, MemLp (sys.gHatOfScale η c (k + 1) τ i) 2 μ) := by
      intro τ
      induction τ with
      | zero =>
        have hloc0 : ∀ i, MemLp (sys.localIterateOfScale η c (k + 1) 0 i) 2 μ := fun i ↦ by
          change MemLp (fun ω ↦ sys.globalIterateOfScale η c (k + 1) ω + sys.ν (k + 1) i ω) 2 μ
          exact hw_k1.add (sys.hν_L2 (k + 1) i)
        refine ⟨hloc0, fun i ↦ ?_⟩
        have hind : IndepFun (sys.localIterateOfScale η c (k + 1) 0 i)
            (sys.batch (k + 1) 0 i) μ :=
          ((sys.indepFun_batch_client_localIterate η c (k + 1) 0 i).symm).comp
            ((measurable_pi_apply i).comp measurable_fst) measurable_id
        exact memLp_two_comp_indepFun_of_quad hind
          (sys.localIterateOfScale_client_meas η c (k + 1) 0 i) (sys.hBatch_meas (k + 1) 0 i)
          (sys.hgStoch_meas i) (sys.hgStoch_L2 (k + 1) 0 i) stronglyMeasurable_id (hloc0 i)
          (by positivity) (by positivity) (sys.integral_gStoch_norm_sq_le (k + 1) 0 i)
      | succ τ ih =>
        have hloc_succ : ∀ i, MemLp (sys.localIterateOfScale η c (k + 1) (τ + 1) i) 2 μ :=
          fun i ↦ by
            change MemLp (fun ω ↦ sys.localIterateOfScale η c (k + 1) τ i ω -
              η • sys.gHatOfScale η c (k + 1) τ i ω) 2 μ
            exact (ih.1 i).sub ((ih.2 i).const_smul η)
        refine ⟨hloc_succ, fun i ↦ ?_⟩
        have hind : IndepFun (sys.localIterateOfScale η c (k + 1) (τ + 1) i)
            (sys.batch (k + 1) (τ + 1) i) μ :=
          ((sys.indepFun_batch_client_localIterate η c (k + 1) (τ + 1) i).symm).comp
            ((measurable_pi_apply i).comp measurable_fst) measurable_id
        exact memLp_two_comp_indepFun_of_quad hind
          (sys.localIterateOfScale_client_meas η c (k + 1) (τ + 1) i)
          (sys.hBatch_meas (k + 1) (τ + 1) i)
          (sys.hgStoch_meas i) (sys.hgStoch_L2 (k + 1) (τ + 1) i) stronglyMeasurable_id
          (hloc_succ i) (by positivity) (by positivity)
          (sys.integral_gStoch_norm_sq_le (k + 1) (τ + 1) i)
    exact ⟨hw_k1, fun τ i ↦ (hloc_and_g τ).1 i, fun τ i ↦ (hloc_and_g τ).2 i⟩

theorem globalIterateOfScale_memLp_two (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) : MemLp (sys.globalIterateOfScale η c k) 2 μ :=
  (sys.global_and_local_memLp_two η c k).1

theorem localIterateOfScale_memLp_two (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) : MemLp (sys.localIterateOfScale η c k τ i) 2 μ :=
  (sys.global_and_local_memLp_two η c k).2.1 τ i

theorem gHatOfScale_memLp_two (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) : MemLp (sys.gHatOfScale η c k τ i) 2 μ :=
  (sys.global_and_local_memLp_two η c k).2.2 τ i

theorem gradF_localIterateOfScale_memLp_two (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k τ : ℕ) (i : Fin sys.n) :
    MemLp (fun ω ↦ sys.gradF i (sys.localIterateOfScale η c k τ i ω)) 2 μ := by
  have hw := sys.localIterateOfScale_memLp_two η c k τ i
  have hbd : MemLp (fun ω ↦ ‖sys.gradF i 0‖ + sys.L * ‖sys.localIterateOfScale η c k τ i ω‖)
      2 μ :=
    (memLp_const ‖sys.gradF i 0‖).add (hw.norm.const_mul sys.L)
  refine hbd.mono' ((sys.hSmooth i).continuous_grad.comp_aestronglyMeasurable
    (sys.localIterateOfScale_client_meas η c k τ i).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hlip := (sys.hSmooth i).lipschitz (sys.localIterateOfScale η c k τ i ω) 0
  rw [sub_zero] at hlip
  linarith [norm_le_insert' (sys.gradF i (sys.localIterateOfScale η c k τ i ω)) (sys.gradF i 0)]

theorem gradF_globalIterateOfScale_memLp_two (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) (i : Fin sys.n) :
    MemLp (fun ω ↦ sys.gradF i (sys.globalIterateOfScale η c k ω)) 2 μ := by
  have hw := sys.globalIterateOfScale_memLp_two η c k
  have hbd : MemLp (fun ω ↦ ‖sys.gradF i 0‖ + sys.L * ‖sys.globalIterateOfScale η c k ω‖) 2 μ :=
    (memLp_const ‖sys.gradF i 0‖).add (hw.norm.const_mul sys.L)
  refine hbd.mono' ((sys.hSmooth i).continuous_grad.comp_aestronglyMeasurable
    (sys.globalIterateOfScale_meas η c k).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hlip := (sys.hSmooth i).lipschitz (sys.globalIterateOfScale η c k ω) 0
  rw [sub_zero] at hlip
  linarith [norm_le_insert' (sys.gradF i (sys.globalIterateOfScale η c k ω)) (sys.gradF i 0)]

theorem grad_globalIterateOfScale_memLp_two (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) :
    MemLp (fun ω ↦ sys.grad (sys.globalIterateOfScale η c k ω)) 2 μ := by
  have hsum : ∀ s : Finset (Fin sys.n),
      MemLp (fun ω ↦ ∑ i ∈ s, sys.gradF i (sys.globalIterateOfScale η c k ω)) 2 μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (sys.gradF_globalIterateOfScale_memLp_two η c k a).add ih
  simp_rw [grad_apply]
  exact (hsum Finset.univ).const_smul (sys.n : ℝ)⁻¹

theorem obj_globalIterateOfScale_integrable (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ sys.obj (sys.globalIterateOfScale η c k ω)) μ := by
  have hwt := sys.globalIterateOfScale_memLp_two η c k
  have hS := sys.obj_hasLipschitzGrad
  have hdom : Integrable (fun ω ↦
      |sys.obj 0| + ‖sys.grad 0‖ * ‖sys.globalIterateOfScale η c k ω‖ +
        (sys.L / 2) * ‖sys.globalIterateOfScale η c k ω‖ ^ 2) μ :=
    ((integrable_const |sys.obj 0|).add
      ((hwt.integrable one_le_two).norm.const_mul ‖sys.grad 0‖)).add
      ((hwt.integrable_norm_pow (by norm_num)).const_mul (sys.L / 2))
  refine hdom.mono' (hS.continuous.comp_aestronglyMeasurable
    (sys.globalIterateOfScale_meas η c k).aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hsand := abs_sub_le_iff.mp
    (hS.abs_sub_sub_inner_le 0 (sys.globalIterateOfScale η c k ω))
  rw [sub_zero] at hsand
  have hcs : |⟪sys.grad 0, sys.globalIterateOfScale η c k ω⟫| ≤
      ‖sys.grad 0‖ * ‖sys.globalIterateOfScale η c k ω‖ :=
    abs_real_inner_le_norm _ _
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [hsand.2, le_abs_self (⟪sys.grad 0, sys.globalIterateOfScale η c k ω⟫),
      neg_le_abs (⟪sys.grad 0, sys.globalIterateOfScale η c k ω⟫),
      le_abs_self (sys.obj 0), neg_abs_le (sys.obj 0)]
  · linarith [hsand.1, le_abs_self (⟪sys.grad 0, sys.globalIterateOfScale η c k ω⟫),
      le_abs_self (sys.obj 0)]

end NoisyFedAvgSystem

end

end Papers.arxiv_2307_07406
