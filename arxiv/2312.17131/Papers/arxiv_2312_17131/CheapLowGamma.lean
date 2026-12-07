module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   Nikolai P. Pogorelov, "Optimal Risk Policies and Periodic Dividend Strategies for an Insurance
   Company" (arXiv: "An Optimal Periodic Dividend and Risk Control Problem for an Insurance
   Company"), arXiv:2312.17131v2, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.CheapHighGamma
public import Papers.arxiv_2312_17131.PiecewiseSmoothFit
public import Papers.arxiv_2312_17131.ProblemSetup
public import Papers.arxiv_2312_17131.ReinsuranceGamma
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Low-$\gamma$ Cheap Reinsurance Value Function and Free-Boundary Analysis

This module formalizes the low-`\gamma` cheap-reinsurance regime (`\eta = \mu`,
`0 < \gamma < \bar{\gamma}_1`) of Kelbert, Moreno-Franco, and Pogorelov, *Optimal Risk Policies and
Periodic Dividend Strategies for an Insurance Company* (`arXiv:2312.17131v2`), under standard Lean
axioms.

## Main declarations

* `alphaGammaCheap`, `c51Coeff`, `c32CheapCoeff`, `b1BarThreshold`, `cheapM2`,
  `cheapXBThreshold`, `cheapLowGammaSol`, `cheapBarrierLow`, `cheapRetentionLow`: auxiliary ratio
  `\alpha_\gamma`, smooth-fit coefficients `c_{5,1}(\alpha_\gamma)` and `c_{3,2}(\alpha_\gamma)`,
  barrier bound `\bar{b}_1`, implicit parameter `M_2`, retention knot `x_b`, explicit candidate
  value function `v_{\gamma, b}`, and optimal thresholds `b_\gamma < x_\gamma`.
* `prop5`, `rem_cheapLowGammaSol`, `prop6`: `C^2` regularity, unique root `M_2 > 0`, and NLPDS
  solution property for `b \in (0, \bar{b}_1)`, monotonicity/concavity and sub-unit feedback
  retention on `(0, x_b)`, and full HJB/NLPDS verification at `b_\gamma = \bar{b}_1`.

## Source correspondence

* `OPR_one_barrier_claims_12_12_23.tex`: Subsection 3.2
  (lines 868–919), equations `\eqref{eq5.1}`–`\eqref{opt.1}`, Proposition `\ref{prop5}`, Remark
  (lines 895–897), and Proposition `\ref{prop6}`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2312_17131

/-! ### Low-$\gamma$ Cheap Reinsurance Parameters and Explicit Solution -/

/-- Free-boundary retention ratio `\alpha_\gamma` in the low-`\gamma` cheap reinsurance regime. -/
def alphaGammaCheap (δ σ μ γ : ℝ) : ℝ :=
  ((γ + δ) / γ) * (1 + μ / (σ ^ 2 * lambdaGammaCheap δ σ μ γ))

/-- Definitional unfolding lemma for `alphaGammaCheap`. -/
theorem alphaGammaCheap_def (δ σ μ γ : ℝ) :
    alphaGammaCheap δ σ μ γ = ((γ + δ) / γ) * (1 + μ / (σ ^ 2 * lambdaGammaCheap δ σ μ γ)) := rfl

/-- Coefficient `c_{5,1}(\alpha_\gamma)` in the low-`\gamma` cheap reinsurance regime. -/
def c51Coeff (δ σ μ γ : ℝ) : ℝ :=
  σ ^ 2 / (μ * alphaGammaCheap δ σ μ γ * reinsuranceGammaPdf δ σ μ γ (alphaGammaCheap δ σ μ γ))

/-- Definitional unfolding lemma for `c_{5,1}(\alpha_\gamma)`. -/
theorem c51Coeff_def (δ σ μ γ : ℝ) :
    c51Coeff δ σ μ γ =
      σ ^ 2 /
        (μ * alphaGammaCheap δ σ μ γ *
          reinsuranceGammaPdf δ σ μ γ (alphaGammaCheap δ σ μ γ)) := rfl

/-- Coefficient `c_{3,2}(\alpha_\gamma)` in the low-`\gamma` cheap reinsurance regime. -/
def c32CheapCoeff (δ σ μ γ : ℝ) : ℝ :=
  -μ / (σ ^ 2 * alphaGammaCheap δ σ μ γ * (lambdaGammaCheap δ σ μ γ) ^ 2)

/-- Definitional unfolding lemma for `c32CheapCoeff`. -/
theorem c32CheapCoeff_def (δ σ μ γ : ℝ) :
    c32CheapCoeff δ σ μ γ =
      -μ / (σ ^ 2 * alphaGammaCheap δ σ μ γ * (lambdaGammaCheap δ σ μ γ) ^ 2) := rfl

/-- Upper barrier threshold `\bar{b}_1` in the low-`\gamma` cheap reinsurance regime. -/
def b1BarThreshold (δ σ μ γ : ℝ) : ℝ :=
  c51Coeff δ σ μ γ * reinsuranceGammaPdf δ σ μ γ 1 / (1 + δ * etaBar σ μ)

/-- Definitional unfolding lemma for `b1BarThreshold`. -/
theorem b1BarThreshold_def (δ σ μ γ : ℝ) :
    b1BarThreshold δ σ μ γ =
      c51Coeff δ σ μ γ * reinsuranceGammaPdf δ σ μ γ 1 / (1 + δ * etaBar σ μ) := rfl

/-- Radical representation of `alphaGammaCheap`. -/
theorem alphaGammaCheap_eq {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) (hγ : 0 < γ) :
    alphaGammaCheap δ σ μ γ =
      (γ + δ) * Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ)) /
        (γ * (Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ)) + μ)) := by
  rw [alphaGammaCheap_def, lambdaGammaCheap_def]
  set S := Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have h1 : -μ - S ≠ 0 := by linarith
  have h2 : S + μ ≠ 0 := by linarith
  field_simp [hσ.ne', hγ.ne', h1, h2]
  ring

/-- Strict lower bound `1 < \alpha_\gamma` for `\gamma \in (0, \bar{\gamma}_1)`. -/
theorem one_lt_alphaGammaCheap {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ)) :
    1 < alphaGammaCheap δ σ μ γ := by
  rw [alphaGammaCheap_eq hδ hσ hμ hγ.1]
  set S := Real.sqrt (μ ^ 2 + 2 * σ ^ 2 * (δ + γ))
  have hγ0 : 0 < γ := hγ.1
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  rw [one_lt_div (by positivity)]
  have hS_sq : S ^ 2 = μ ^ 2 + 2 * σ ^ 2 * (δ + γ) := Real.sq_sqrt (by positivity)
  have hsq_diff : (δ * S) ^ 2 - (γ * μ) ^ 2 =
      (δ + γ) * μ ^ 2 * (gamma1BarThreshold δ σ μ - γ) := by
    rw [gamma1BarThreshold_def, mul_pow, hS_sq]; field_simp [hμ.ne']; ring
  have hsq_pos : 0 < (δ * S) ^ 2 - (γ * μ) ^ 2 := by
    rw [hsq_diff]
    exact mul_pos (mul_pos (add_pos hδ hγ0) (sq_pos_of_pos hμ)) (sub_pos.mpr hγ.2)
  have hlin : γ * μ < δ * S := by
    by_contra hle; push Not at hle
    nlinarith [mul_pos hδ hS_pos, mul_pos hγ0 hμ]
  linarith

private lemma gamma_mul_alphaGammaCheap_lt {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : 0 < γ) :
    γ * alphaGammaCheap δ σ μ γ < δ + γ := by
  have hlam : lambdaGammaCheap δ σ μ γ < 0 := lambdaGammaCheap_neg δ γ hσ hμ
  have hdiv_neg : μ / (σ ^ 2 * lambdaGammaCheap δ σ μ γ) < 0 :=
    div_neg_of_pos_of_neg hμ (mul_neg_of_pos_of_neg (sq_pos_of_pos hσ) hlam)
  have hmul : γ * alphaGammaCheap δ σ μ γ =
      (δ + γ) * (1 + μ / (σ ^ 2 * lambdaGammaCheap δ σ μ γ)) := by
    rw [alphaGammaCheap_def]; field_simp [hγ.ne']; ring
  nlinarith [add_pos hδ hγ]

/-- Positivity of `c51Coeff` for `\gamma \in (0, \bar{\gamma}_1)`. -/
theorem c51Coeff_pos {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ)) :
    0 < c51Coeff δ σ μ γ := by
  have hα : 0 < alphaGammaCheap δ σ μ γ := zero_lt_one.trans (one_lt_alphaGammaCheap hδ hσ hμ hγ)
  have hg : 0 < reinsuranceGammaPdf δ σ μ γ (alphaGammaCheap δ σ μ γ) :=
    reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 hα
  rw [c51Coeff_def]
  positivity

/-- Negativity of `c32CheapCoeff` for `\gamma \in (0, \bar{\gamma}_1)`. -/
theorem c32CheapCoeff_neg {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ)) :
    c32CheapCoeff δ σ μ γ < 0 := by
  have hα : 0 < alphaGammaCheap δ σ μ γ := zero_lt_one.trans (one_lt_alphaGammaCheap hδ hσ hμ hγ)
  have hlam_sq : 0 < (lambdaGammaCheap δ σ μ γ) ^ 2 :=
    sq_pos_of_neg (lambdaGammaCheap_neg δ γ hσ hμ)
  rw [c32CheapCoeff_def]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hμ) (by positivity)

/-- Positivity of `b1BarThreshold` for `\gamma \in (0, \bar{\gamma}_1)`. -/
theorem b1BarThreshold_pos {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ)) :
    0 < b1BarThreshold δ σ μ γ := by
  have hc51 := c51Coeff_pos hδ hσ hμ hγ
  have hg1 := reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 zero_lt_one
  have hη := etaBar_pos hσ hμ
  rw [b1BarThreshold_def]
  positivity

/-- Parameter `M_2 \ge 0` solving
`\mathrm{e}^{-M_2} g(\mathrm{e}^{-M_2}) = b(1 + \delta\bar{\eta}) / c_{5,1}(\alpha_\gamma)`. -/
def cheapM2 (δ σ μ γ b : ℝ) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧
    Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)) =
      b * (1 + δ * etaBar σ μ) / c51Coeff δ σ μ γ}

/-- Definitional unfolding lemma for `cheapM2`. -/
theorem cheapM2_def (δ σ μ γ b : ℝ) :
    cheapM2 δ σ μ γ b =
      sInf {β : ℝ | 0 ≤ β ∧
        Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)) =
          b * (1 + δ * etaBar σ μ) / c51Coeff δ σ μ γ} := rfl

private lemma strictAntiOn_exp_neg_mul_reinsuranceGammaPdf {δ σ μ γ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) (hγ : 0 < γ) :
    StrictAntiOn (fun β : ℝ ↦ Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)))
      (Set.Ici 0) := by
  have hη := etaBar_pos hσ hμ
  have h1_lt : 1 < (etaBar σ μ * (δ + γ) + 1) / (γ * etaBar σ μ) := by
    rw [one_lt_div (mul_pos hγ hη)]; nlinarith
  have hmono_z := strictMonoOn_mul_reinsuranceGammaPdf hδ hσ hμ hγ
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have h1_mem : Real.exp (-β₁) ∈
      Set.Ioc 0 ((etaBar σ μ * (δ + γ) + 1) / (γ * etaBar σ μ)) :=
    ⟨Real.exp_pos _, (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ₁)).trans h1_lt.le⟩
  have h2_mem : Real.exp (-β₂) ∈
      Set.Ioc 0 ((etaBar σ μ * (δ + γ) + 1) / (γ * etaBar σ μ)) :=
    ⟨Real.exp_pos _, (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hβ₂)).trans h1_lt.le⟩
  exact hmono_z h2_mem h1_mem (Real.exp_lt_exp.mpr (neg_lt_neg hlt))

private lemma exp_neg_mul_reinsuranceGammaPdf_eq (δ σ μ γ β : ℝ) :
    Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)) =
      ((reinsuranceGammaRate σ μ γ) ^ (reinsuranceGammaShape δ σ μ γ) /
        Real.Gamma (reinsuranceGammaShape δ σ μ γ)) *
        (Real.exp (-β)) ^ (reinsuranceGammaShape δ σ μ γ) *
        Real.exp (-(reinsuranceGammaRate σ μ γ * Real.exp (-β))) := by
  rw [reinsuranceGammaPdf_apply, TauCeti.Probability.gammaPDFReal_of_nonneg (Real.exp_pos _).le]
  have hpow := (Real.rpow_add (Real.exp_pos (-β)) 1 (reinsuranceGammaShape δ σ μ γ - 1)).symm
  rw [Real.rpow_one, add_sub_cancel] at hpow
  rw [← hpow]; ring

/-- Existence, positivity, and boundary behavior of `cheapM2` on `(0, \bar{b}_1]`. -/
theorem cheapM2_spec {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ)) :
    0 ≤ cheapM2 δ σ μ γ b ∧
      Real.exp (-cheapM2 δ σ μ γ b) *
          reinsuranceGammaPdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b)) =
        b * (1 + δ * etaBar σ μ) / c51Coeff δ σ μ γ ∧
      (b < b1BarThreshold δ σ μ γ → 0 < cheapM2 δ σ μ γ b) ∧
      (b = b1BarThreshold δ σ μ γ → cheapM2 δ σ μ γ b = 0) := by
  have hη := etaBar_pos hσ hμ
  have hc51 := c51Coeff_pos hδ hσ hμ hγ
  let ψ : ℝ → ℝ := fun β ↦ Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β))
  have hanti_ψ : StrictAntiOn ψ (Set.Ici 0) :=
    strictAntiOn_exp_neg_mul_reinsuranceGammaPdf hδ hσ hμ hγ.1
  have hs_pos : 0 < reinsuranceGammaShape δ σ μ γ :=
    zero_lt_one.trans (one_lt_reinsuranceGammaShape hδ hσ hμ hγ.1)
  have hfn : ψ = fun β ↦
      ((reinsuranceGammaRate σ μ γ) ^ (reinsuranceGammaShape δ σ μ γ) /
        Real.Gamma (reinsuranceGammaShape δ σ μ γ)) *
        (Real.exp (-β)) ^ (reinsuranceGammaShape δ σ μ γ) *
        Real.exp (-(reinsuranceGammaRate σ μ γ * Real.exp (-β))) :=
    funext (exp_neg_mul_reinsuranceGammaPdf_eq δ σ μ γ)
  have hcont_ψ : Continuous ψ := by
    rw [hfn]
    have hneg_exp : Continuous (fun β : ℝ ↦ Real.exp (-β)) :=
      Real.continuous_exp.comp continuous_neg
    exact (continuous_const.mul ((Real.continuous_rpow_const hs_pos.le).comp hneg_exp)).mul
      (Real.continuous_exp.comp (continuous_const.mul hneg_exp).neg)
  have hlim_ψ : Tendsto ψ atTop (𝓝 0) := by
    rw [hfn]
    have hexp0 : Tendsto (fun β : ℝ ↦ Real.exp (-β)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hpow0 : Tendsto (fun β : ℝ ↦ (Real.exp (-β)) ^ (reinsuranceGammaShape δ σ μ γ))
        atTop (𝓝 ((0 : ℝ) ^ (reinsuranceGammaShape δ σ μ γ))) :=
      (Real.continuous_rpow_const hs_pos.le).continuousAt.tendsto.comp hexp0
    rw [Real.zero_rpow hs_pos.ne'] at hpow0
    have hexp1 : Tendsto (fun β : ℝ ↦ Real.exp (-(reinsuranceGammaRate σ μ γ * Real.exp (-β))))
        atTop (𝓝 (Real.exp (-(reinsuranceGammaRate σ μ γ * 0)))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt.tendsto.comp
        hexp0
    simp only [mul_zero, neg_zero, Real.exp_zero] at hexp1
    simpa using ((tendsto_const_nhds.mul hpow0).mul hexp1)
  set target := b * (1 + δ * etaBar σ μ) / c51Coeff δ σ μ γ
  have htarget_pos : 0 < target := by have := hb.1; positivity
  have hψ0 : ψ 0 = reinsuranceGammaPdf δ σ μ γ 1 := by simp [ψ]
  have htarget_le : target ≤ ψ 0 := by
    have hb2 := hb.2
    rw [b1BarThreshold_def, le_div_iff₀ (by positivity)] at hb2
    rw [hψ0, div_le_iff₀ hc51]
    linarith
  obtain ⟨β₀, hβ₀_nonneg, hβ₀_eq⟩ : ∃ β ≥ 0, ψ β = target := by
    rcases eq_or_lt_of_le htarget_le with h_eq | h_lt
    · exact ⟨0, le_rfl, h_eq.symm⟩
    · obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 hlim_ψ).2 target htarget_pos)
      set B := max M 1
      obtain ⟨β, hβ_mem, hβ_eq⟩ := intermediate_value_Icc'
        (le_trans zero_le_one (le_max_right M 1)) hcont_ψ.continuousOn
        ⟨(hM B (le_max_left M 1)).le, h_lt.le⟩
      exact ⟨β, hβ_mem.1, hβ_eq⟩
  have hset : {β : ℝ | 0 ≤ β ∧ ψ β = target} = {β₀} :=
    Set.ext fun β ↦ ⟨fun ⟨h1, h2⟩ ↦ hanti_ψ.injOn h1 hβ₀_nonneg (h2.trans hβ₀_eq.symm),
      fun h ↦ h ▸ ⟨hβ₀_nonneg, hβ₀_eq⟩⟩
  have hm2_eq : cheapM2 δ σ μ γ b = β₀ := by
    rw [cheapM2_def]
    exact (congrArg sInf hset).trans (csInf_singleton β₀)
  have hm2_spec : 0 ≤ cheapM2 δ σ μ γ b ∧ ψ (cheapM2 δ σ μ γ b) = target :=
    hm2_eq ▸ ⟨hβ₀_nonneg, hβ₀_eq⟩
  refine ⟨hm2_spec.1, hm2_spec.2, fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · rcases eq_or_lt_of_le hm2_spec.1 with h0 | hpos
    · have h1 : ψ 0 = target := h0 ▸ hm2_spec.2
      dsimp only [target] at h1
      rw [hψ0] at h1
      have h2 : b = b1BarThreshold δ σ μ γ := by
        rw [b1BarThreshold_def, h1]
        field_simp [(by positivity : 1 + δ * etaBar σ μ ≠ 0), hc51.ne']
      linarith
    · exact hpos
  · have htarget_eq : target = ψ 0 := by
      dsimp only [target]
      rw [hψ0, heq, b1BarThreshold_def]
      field_simp [(by positivity : 1 + δ * etaBar σ μ ≠ 0), hc51.ne']
    exact hanti_ψ.injOn hm2_spec.1 le_rfl (hm2_spec.2.trans htarget_eq)

/-- Free-boundary retention point `x_b` in the low-`\gamma` cheap reinsurance regime. -/
def cheapXBThreshold (δ σ μ γ b : ℝ) : ℝ :=
  c51Coeff δ σ μ γ *
    (reinsuranceGammaCdf δ σ μ γ (alphaGammaCheap δ σ μ γ) -
      reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b))) + b

/-- Definitional unfolding lemma for `cheapXBThreshold`. -/
theorem cheapXBThreshold_def (δ σ μ γ b : ℝ) :
    cheapXBThreshold δ σ μ γ b =
      c51Coeff δ σ μ γ *
        (reinsuranceGammaCdf δ σ μ γ (alphaGammaCheap δ σ μ γ) -
          reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b))) + b := rfl

/-- Explicit solution `v_{\gamma, b}` in the low-`\gamma` cheap reinsurance regime. -/
def cheapLowGammaSol (δ σ μ γ b x : ℝ) : ℝ :=
  let vb := (1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) * b / (δ * etaBar σ μ)
  if x < b then
    ((1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) *
        b ^ (1 / (1 + δ * etaBar σ μ)) / (δ * etaBar σ μ)) *
      x ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ))
  else if x < cheapXBThreshold δ σ μ γ b then
    (1 / (δ + γ)) *
      ((c51Coeff δ σ μ γ / etaBar σ μ) *
        reinsuranceGammaPdf δ σ μ γ
          (reinsuranceGammaCdfInv δ σ μ γ
            ((x - b) / c51Coeff δ σ μ γ +
              reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b)))) +
       γ * (vb + x - b))
  else
    c32CheapCoeff δ σ μ γ *
      Real.exp (lambdaGammaCheap δ σ μ γ * (x - cheapXBThreshold δ σ μ γ b)) +
      (γ / (γ + δ)) * (x - b + vb + μ / (δ + γ))

/-- Definitional unfolding lemma for `cheapLowGammaSol`. -/
theorem cheapLowGammaSol_def (δ σ μ γ b x : ℝ) :
    cheapLowGammaSol δ σ μ γ b x =
      let vb := (1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) * b / (δ * etaBar σ μ)
      if x < b then
        ((1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) *
            b ^ (1 / (1 + δ * etaBar σ μ)) / (δ * etaBar σ μ)) *
          x ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ))
      else if x < cheapXBThreshold δ σ μ γ b then
        (1 / (δ + γ)) *
          ((c51Coeff δ σ μ γ / etaBar σ μ) *
            reinsuranceGammaPdf δ σ μ γ
              (reinsuranceGammaCdfInv δ σ μ γ
                ((x - b) / c51Coeff δ σ μ γ +
                  reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b)))) +
           γ * (vb + x - b))
      else
        c32CheapCoeff δ σ μ γ *
          Real.exp (lambdaGammaCheap δ σ μ γ * (x - cheapXBThreshold δ σ μ γ b)) +
          (γ / (γ + δ)) * (x - b + vb + μ / (δ + γ)) := rfl

/-- Optimal periodic dividend barrier `b_\gamma` in the low-`\gamma` cheap reinsurance regime. -/
def cheapBarrierLow (δ σ μ γ : ℝ) : ℝ :=
  c51Coeff δ σ μ γ * reinsuranceGammaPdf δ σ μ γ 1 / (1 + δ * etaBar σ μ)

/-- Definitional unfolding lemma for `cheapBarrierLow`. -/
theorem cheapBarrierLow_def (δ σ μ γ : ℝ) :
    cheapBarrierLow δ σ μ γ =
      c51Coeff δ σ μ γ * reinsuranceGammaPdf δ σ μ γ 1 / (1 + δ * etaBar σ μ) := rfl

/-- Optimal full risk-retention threshold `x_\gamma` in the low-`\gamma` cheap reinsurance
regime. -/
def cheapRetentionLow (δ σ μ γ : ℝ) : ℝ :=
  c51Coeff δ σ μ γ *
    (reinsuranceGammaCdf δ σ μ γ (alphaGammaCheap δ σ μ γ) - reinsuranceGammaCdf δ σ μ γ 1) +
    cheapBarrierLow δ σ μ γ

/-- Definitional unfolding lemma for `cheapRetentionLow`. -/
theorem cheapRetentionLow_def (δ σ μ γ : ℝ) :
    cheapRetentionLow δ σ μ γ =
      c51Coeff δ σ μ γ *
        (reinsuranceGammaCdf δ σ μ γ (alphaGammaCheap δ σ μ γ) -
          reinsuranceGammaCdf δ σ μ γ 1) +
        cheapBarrierLow δ σ μ γ := rfl

/-- Ordering `b < x_b` for `b \in (0, \bar{b}_1]`. -/
theorem b_lt_cheapXBThreshold {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ)) :
    b < cheapXBThreshold δ σ μ γ b := by
  have hm2 := (cheapM2_spec hδ hσ hμ hγ hb).1
  have hexp_le : Real.exp (-cheapM2 δ σ μ γ b) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hm2)
  have hα_gt : 1 < alphaGammaCheap δ σ μ γ := one_lt_alphaGammaCheap hδ hσ hμ hγ
  have hcdf_lt : reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b)) <
      reinsuranceGammaCdf δ σ μ γ (alphaGammaCheap δ σ μ γ) :=
    strictMonoOn_reinsuranceGammaCdf hδ hσ hμ hγ.1 (Real.exp_pos _).le
      (zero_lt_one.trans hα_gt).le (hexp_le.trans_lt hα_gt)
  rw [cheapXBThreshold_def]
  linarith [mul_pos (c51Coeff_pos hδ hσ hμ hγ) (sub_pos.mpr hcdf_lt)]

/-! ### Smooth-Fit Glue, Regularity, and Monotonicity on `(0, \bar{b}_1]` -/

private def cheapLowY (δ σ μ γ b x : ℝ) : ℝ :=
  reinsuranceGammaCdfInv δ σ μ γ
    ((x - b) / c51Coeff δ σ μ γ + reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b)))

private lemma cheapLowY_def (δ σ μ γ b x : ℝ) :
    cheapLowY δ σ μ γ b x =
      reinsuranceGammaCdfInv δ σ μ γ
        ((x - b) / c51Coeff δ σ μ γ +
          reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b))) := rfl

private def cheapLowDeriv1 (δ σ μ γ b x : ℝ) : ℝ :=
  if x < b then
    Real.exp (cheapM2 δ σ μ γ b) * b ^ (1 / (1 + δ * etaBar σ μ)) *
      x ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1)
  else if x < cheapXBThreshold δ σ μ γ b then
    1 / cheapLowY δ σ μ γ b x
  else
    c32CheapCoeff δ σ μ γ * lambdaGammaCheap δ σ μ γ *
      Real.exp (lambdaGammaCheap δ σ μ γ * (x - cheapXBThreshold δ σ μ γ b)) + γ / (γ + δ)

private def cheapLowDeriv2 (δ σ μ γ b x : ℝ) : ℝ :=
  if x < b then
    Real.exp (cheapM2 δ σ μ γ b) * b ^ (1 / (1 + δ * etaBar σ μ)) *
      (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1) *
      x ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 2)
  else if x < cheapXBThreshold δ σ μ γ b then
    -1 / (c51Coeff δ σ μ γ * (cheapLowY δ σ μ γ b x) ^ 2 *
      reinsuranceGammaPdf δ σ μ γ (cheapLowY δ σ μ γ b x))
  else
    c32CheapCoeff δ σ μ γ * (lambdaGammaCheap δ σ μ γ) ^ 2 *
      Real.exp (lambdaGammaCheap δ σ μ γ * (x - cheapXBThreshold δ σ μ γ b))

private lemma cheapLowY_spec {δ σ μ γ b x : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hx : x ∈ Set.Icc b (cheapXBThreshold δ σ μ γ b)) :
    0 < cheapLowY δ σ μ γ b x ∧
      cheapLowY δ σ μ γ b x ≤ alphaGammaCheap δ σ μ γ ∧
      reinsuranceGammaCdf δ σ μ γ (cheapLowY δ σ μ γ b x) =
        (x - b) / c51Coeff δ σ μ γ +
          reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b)) ∧
      ((x - b) / c51Coeff δ σ μ γ +
        reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b))) ∈ Set.Ioo 0 1 := by
  have hc51 := c51Coeff_pos hδ hσ hμ hγ
  have hs : 0 < reinsuranceGammaShape δ σ μ γ :=
    zero_lt_one.trans (one_lt_reinsuranceGammaShape hδ hσ hμ hγ.1)
  have hr : 0 < reinsuranceGammaRate σ μ γ := reinsuranceGammaRate_pos hσ hμ hγ.1
  set u := (x - b) / c51Coeff δ σ μ γ +
    reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b))
  have hu_ge : reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b)) ≤ u := by
    linarith [div_nonneg (sub_nonneg.mpr hx.1) hc51.le]
  have hu_le : u ≤ reinsuranceGammaCdf δ σ μ γ (alphaGammaCheap δ σ μ γ) := by
    have h1 := hx.2
    rw [cheapXBThreshold_def] at h1
    have h2 : (x - b) / c51Coeff δ σ μ γ ≤
        reinsuranceGammaCdf δ σ μ γ (alphaGammaCheap δ σ μ γ) -
          reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b)) :=
      (div_le_iff₀ hc51).mpr (by linarith)
    linarith
  have hlow_pos : 0 < reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b)) := by
    rw [reinsuranceGammaCdf_apply]
    exact TauCeti.regularizedGamma_pos hs (mul_pos hr (Real.exp_pos _))
  have hhigh_lt : reinsuranceGammaCdf δ σ μ γ (alphaGammaCheap δ σ μ γ) < 1 := by
    rw [reinsuranceGammaCdf_apply]
    exact TauCeti.regularizedGamma_lt_one _ _
  have hu_mem : u ∈ Set.Ioo 0 1 := ⟨hlow_pos.trans_le hu_ge, hu_le.trans_lt hhigh_lt⟩
  have hy_pos : 0 < cheapLowY δ σ μ γ b x := reinsuranceGammaCdfInv_pos hδ hσ hμ hγ.1 hu_mem
  have hy_eq : reinsuranceGammaCdf δ σ μ γ (cheapLowY δ σ μ γ b x) = u :=
    (reinsuranceGammaCdfInv_spec hδ hσ hμ hγ.1 ⟨hu_mem.1.le, hu_mem.2⟩).2
  have hα_nonneg : 0 ≤ alphaGammaCheap δ σ μ γ :=
    (zero_lt_one.trans (one_lt_alphaGammaCheap hδ hσ hμ hγ)).le
  have hy_le : cheapLowY δ σ μ γ b x ≤ alphaGammaCheap δ σ μ γ := by
    by_contra hgt; push Not at hgt
    exact (strictMonoOn_reinsuranceGammaCdf hδ hσ hμ hγ.1 hα_nonneg hy_pos.le hgt).not_ge
      (hy_eq ▸ hu_le)
  exact ⟨hy_pos, hy_le, hy_eq, hu_mem⟩

private lemma cheapLowY_at_b {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) :
    cheapLowY δ σ μ γ b b = Real.exp (-cheapM2 δ σ μ γ b) := by
  rw [cheapLowY, sub_self, zero_div, zero_add]
  exact reinsuranceGammaCdfInv_comp hδ hσ hμ hγ (Real.exp_pos _).le

private lemma cheapLowY_at_xb {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ)) :
    cheapLowY δ σ μ γ b (cheapXBThreshold δ σ μ γ b) = alphaGammaCheap δ σ μ γ := by
  have hc51 := c51Coeff_pos hδ hσ hμ hγ
  have hα : 0 ≤ alphaGammaCheap δ σ μ γ :=
    (zero_lt_one.trans (one_lt_alphaGammaCheap hδ hσ hμ hγ)).le
  rw [cheapLowY, cheapXBThreshold_def]
  have harg : (c51Coeff δ σ μ γ *
      (reinsuranceGammaCdf δ σ μ γ (alphaGammaCheap δ σ μ γ) -
        reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b))) + b - b) /
      c51Coeff δ σ μ γ +
      reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b)) =
      reinsuranceGammaCdf δ σ μ γ (alphaGammaCheap δ σ μ γ) := by
    field_simp [hc51.ne']; ring
  rw [harg]
  exact reinsuranceGammaCdfInv_comp hδ hσ hμ hγ.1 hα

private lemma hasDerivAt_cheapLowY {δ σ μ γ b x : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hx : x ∈ Set.Icc b (cheapXBThreshold δ σ μ γ b)) :
    HasDerivAt (cheapLowY δ σ μ γ b)
      (1 / (c51Coeff δ σ μ γ * reinsuranceGammaPdf δ σ μ γ (cheapLowY δ σ μ γ b x))) x := by
  obtain ⟨_, _, _, hu_mem⟩ := cheapLowY_spec hδ hσ hμ hγ hx
  have hu_deriv : HasDerivAt (fun t : ℝ ↦ (t - b) / c51Coeff δ σ μ γ +
      reinsuranceGammaCdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b))) (1 / c51Coeff δ σ μ γ) x :=
    ((((hasDerivAt_id' x).sub_const b).div_const (c51Coeff δ σ μ γ)).add_const _).congr_deriv
      (by ring)
  exact ((hasDerivAt_reinsuranceGammaCdfInv hδ hσ hμ hγ.1 hu_mem).comp x hu_deriv).congr_deriv
    (by dsimp only [cheapLowY]; ring)

private lemma cheapLow_match_b {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ)) :
    let vb := (1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) * b / (δ * etaBar σ μ)
    let p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
    ((1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) *
        b ^ (1 / (1 + δ * etaBar σ μ)) / (δ * etaBar σ μ)) * b ^ p =
      (1 / (δ + γ)) *
        ((c51Coeff δ σ μ γ / etaBar σ μ) *
          reinsuranceGammaPdf δ σ μ γ (cheapLowY δ σ μ γ b b) +
          γ * (vb + b - b)) ∧
    Real.exp (cheapM2 δ σ μ γ b) * b ^ (1 / (1 + δ * etaBar σ μ)) * b ^ (p - 1) =
      1 / cheapLowY δ σ μ γ b b ∧
    Real.exp (cheapM2 δ σ μ γ b) * b ^ (1 / (1 + δ * etaBar σ μ)) * (p - 1) * b ^ (p - 2) =
      -1 / (c51Coeff δ σ μ γ * (cheapLowY δ σ μ γ b b) ^ 2 *
        reinsuranceGammaPdf δ σ μ γ (cheapLowY δ σ μ γ b b)) := by
  have hm2 := (cheapM2_spec hδ hσ hμ hγ hb).2.1
  have hη := etaBar_pos hσ hμ
  have hc51 := c51Coeff_pos hδ hσ hμ hγ
  have hden : 1 + δ * etaBar σ μ ≠ 0 := by positivity
  rw [cheapLowY_at_b hδ hσ hμ hγ.1]
  have hg_eq : reinsuranceGammaPdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b)) =
      Real.exp (cheapM2 δ σ μ γ b) * b * (1 + δ * etaBar σ μ) / c51Coeff δ σ μ γ := by
    rw [eq_div_iff hc51.ne'] at hm2 ⊢
    calc
      reinsuranceGammaPdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b)) * c51Coeff δ σ μ γ
        = Real.exp (cheapM2 δ σ μ γ b) *
            (Real.exp (-cheapM2 δ σ μ γ b) *
              reinsuranceGammaPdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b)) *
              c51Coeff δ σ μ γ) := by
          rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (cheapM2 δ σ μ γ b) * b * (1 + δ * etaBar σ μ) := by rw [hm2]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hpow : b ^ (1 / (1 + δ * etaBar σ μ)) *
        b ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) = b := by
      rw [← Real.rpow_add hb.1,
        show 1 / (1 + δ * etaBar σ μ) + δ * etaBar σ μ / (1 + δ * etaBar σ μ) = 1 by
          field_simp [hden],
        Real.rpow_one]
    have hLHS : ((1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) *
        b ^ (1 / (1 + δ * etaBar σ μ)) / (δ * etaBar σ μ)) *
        b ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) =
        (1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) * b / (δ * etaBar σ μ) := by
      rw [div_mul_eq_mul_div, mul_assoc (_ * _), hpow]
    rw [hLHS, hg_eq]
    field_simp [(add_pos hδ hγ.1).ne', hδ.ne', hη.ne', hc51.ne']; ring
  · have hpow : b ^ (1 / (1 + δ * etaBar σ μ)) *
        b ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1) = 1 := by
      rw [← Real.rpow_add hb.1,
        show 1 / (1 + δ * etaBar σ μ) + (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1) = 0 by
          field_simp [hden]; ring,
        Real.rpow_zero]
    rw [mul_assoc, hpow, mul_one, one_div, ← Real.exp_neg, neg_neg]
  · have hpow : b ^ (1 / (1 + δ * etaBar σ μ)) *
        b ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 2) = b⁻¹ := by
      rw [← Real.rpow_add hb.1,
        show 1 / (1 + δ * etaBar σ μ) + (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 2) = -1 by
          field_simp [hden]; ring,
        Real.rpow_neg_one]
    have hLHS : Real.exp (cheapM2 δ σ μ γ b) * b ^ (1 / (1 + δ * etaBar σ μ)) *
        (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1) *
        b ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 2) =
        Real.exp (cheapM2 δ σ μ γ b) * (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1) *
          (b ^ (1 / (1 + δ * etaBar σ μ)) *
            b ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 2)) := by ring
    rw [hLHS, hpow, hg_eq, show Real.exp (cheapM2 δ σ μ γ b) =
      (Real.exp (-cheapM2 δ σ μ γ b))⁻¹ by rw [← Real.exp_neg, neg_neg]]
    field_simp [Real.exp_ne_zero (-cheapM2 δ σ μ γ b), hb.1.ne', hden, hc51.ne']; ring

private lemma cheapLow_match_xb {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ)) :
    let vb := (1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) * b / (δ * etaBar σ μ)
    let xb := cheapXBThreshold δ σ μ γ b
    (1 / (δ + γ)) *
        ((c51Coeff δ σ μ γ / etaBar σ μ) *
          reinsuranceGammaPdf δ σ μ γ (cheapLowY δ σ μ γ b xb) +
          γ * (vb + xb - b)) =
      c32CheapCoeff δ σ μ γ * Real.exp (lambdaGammaCheap δ σ μ γ * (xb - xb)) +
        (γ / (γ + δ)) * (xb - b + vb + μ / (δ + γ)) ∧
    1 / cheapLowY δ σ μ γ b xb =
      c32CheapCoeff δ σ μ γ * lambdaGammaCheap δ σ μ γ *
        Real.exp (lambdaGammaCheap δ σ μ γ * (xb - xb)) + γ / (γ + δ) ∧
    -1 / (c51Coeff δ σ μ γ * (cheapLowY δ σ μ γ b xb) ^ 2 *
        reinsuranceGammaPdf δ σ μ γ (cheapLowY δ σ μ γ b xb)) =
      c32CheapCoeff δ σ μ γ * (lambdaGammaCheap δ σ μ γ) ^ 2 *
        Real.exp (lambdaGammaCheap δ σ μ γ * (xb - xb)) := by
  have hα := zero_lt_one.trans (one_lt_alphaGammaCheap hδ hσ hμ hγ)
  have hgα := (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 hα).ne'
  have hlam := (lambdaGammaCheap_neg δ γ hσ hμ).ne
  dsimp only
  rw [cheapLowY_at_xb hδ hσ hμ hγ]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hα_rel : 1 + μ / (σ ^ 2 * lambdaGammaCheap δ σ μ γ) =
      alphaGammaCheap δ σ μ γ * γ / (δ + γ) := by
    rw [alphaGammaCheap_def]
    field_simp [hγ.1.ne', (add_pos hδ hγ.1).ne', (add_pos hγ.1 hδ).ne']
    ring
  have h2 : 1 / alphaGammaCheap δ σ μ γ =
      c32CheapCoeff δ σ μ γ * lambdaGammaCheap δ σ μ γ + γ / (γ + δ) := by
    have hμ_div : μ / (σ ^ 2 * lambdaGammaCheap δ σ μ γ) =
        alphaGammaCheap δ σ μ γ * γ / (δ + γ) - 1 := by linarith
    have hc32_lam : c32CheapCoeff δ σ μ γ * lambdaGammaCheap δ σ μ γ =
        -(1 / alphaGammaCheap δ σ μ γ) * (μ / (σ ^ 2 * lambdaGammaCheap δ σ μ γ)) := by
      rw [c32CheapCoeff_def]
      field_simp [hσ.ne', hlam, hα.ne']
    rw [hc32_lam, hμ_div]
    field_simp [hα.ne', (add_pos hδ hγ.1).ne', (add_pos hγ.1 hδ).ne']
    ring
  have h3 : -1 / (c51Coeff δ σ μ γ * alphaGammaCheap δ σ μ γ ^ 2 *
      reinsuranceGammaPdf δ σ μ γ (alphaGammaCheap δ σ μ γ)) =
      c32CheapCoeff δ σ μ γ * lambdaGammaCheap δ σ μ γ ^ 2 := by
    rw [c51Coeff_def, c32CheapCoeff_def]
    field_simp [hσ.ne', hμ.ne', hα.ne', hgα, hlam]
  have h1 : (1 / (δ + γ)) *
      ((c51Coeff δ σ μ γ / etaBar σ μ) *
        reinsuranceGammaPdf δ σ μ γ (alphaGammaCheap δ σ μ γ) +
        γ * ((1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) * b / (δ * etaBar σ μ) +
          cheapXBThreshold δ σ μ γ b - b)) =
      c32CheapCoeff δ σ μ γ + (γ / (γ + δ)) *
        (cheapXBThreshold δ σ μ γ b - b +
          (1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) * b / (δ * etaBar σ μ) +
          μ / (δ + γ)) := by
    have hterm1 : (c51Coeff δ σ μ γ / etaBar σ μ) *
        reinsuranceGammaPdf δ σ μ γ (alphaGammaCheap δ σ μ γ) =
        μ / (2 * alphaGammaCheap δ σ μ γ) := by
      rw [c51Coeff_def, etaBar_def]; field_simp [hσ.ne', hμ.ne', hα.ne', hgα]
    have hquad := lambdaGammaCheap_quad hδ hσ hγ.1 (μ := μ)
    have hdiv : (δ + γ) / (σ ^ 2 * lambdaGammaCheap δ σ μ γ ^ 2) =
        1 / 2 + μ / (σ ^ 2 * lambdaGammaCheap δ σ μ γ) := by
      field_simp [hσ.ne', hlam]
      linear_combination -2 * hquad
    have hdiv2 : (δ + γ) / (σ ^ 2 * lambdaGammaCheap δ σ μ γ ^ 2) =
        alphaGammaCheap δ σ μ γ * γ / (δ + γ) - 1 / 2 := by linarith
    have hc32_eq : c32CheapCoeff δ σ μ γ =
        -(μ / (alphaGammaCheap δ σ μ γ * (δ + γ))) *
          ((δ + γ) / (σ ^ 2 * lambdaGammaCheap δ σ μ γ ^ 2)) := by
      rw [c32CheapCoeff_def]
      field_simp [hσ.ne', hlam, hα.ne', (add_pos hδ hγ.1).ne']
    rw [hterm1, hc32_eq, hdiv2]
    field_simp [hα.ne', (add_pos hδ hγ.1).ne', (add_pos hγ.1 hδ).ne']
    ring
  exact ⟨h1, h2, h3⟩

private lemma cheapLowGammaSol_at_b {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ)) :
    cheapLowGammaSol δ σ μ γ b b =
      (1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) * b / (δ * etaBar σ μ) := by
  have hb_lt := b_lt_cheapXBThreshold hδ hσ hμ hγ hb
  have hm1 := (cheapLow_match_b hδ hσ hμ hγ hb).1
  dsimp only [cheapLowGammaSol]
  rw [ite_eq_right (lt_irrefl b), ite_eq_left hb_lt, ← cheapLowY_def]
  change _ = _ at hm1
  rw [← hm1]
  have hden : 1 + δ * etaBar σ μ ≠ 0 := by linarith [mul_pos hδ (etaBar_pos hσ hμ)]
  have hpow : b ^ (1 / (1 + δ * etaBar σ μ)) *
      b ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ)) = b := by
    rw [← Real.rpow_add hb.1,
      show 1 / (1 + δ * etaBar σ μ) + δ * etaBar σ μ / (1 + δ * etaBar σ μ) = 1 by
        field_simp [hden],
      Real.rpow_one]
  rw [div_mul_eq_mul_div, mul_assoc (_ * _), hpow]

private lemma hasDerivAt_cheapLowMiddle {δ σ μ γ b x : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hx : x ∈ Set.Icc b (cheapXBThreshold δ σ μ γ b)) :
    let vb := (1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) * b / (δ * etaBar σ μ)
    HasDerivAt (fun t ↦ (1 / (δ + γ)) *
        ((c51Coeff δ σ μ γ / etaBar σ μ) *
          reinsuranceGammaPdf δ σ μ γ (cheapLowY δ σ μ γ b t) + γ * (vb + t - b)))
      (1 / cheapLowY δ σ μ γ b x) x := by
  intro vb
  obtain ⟨hy_pos, _, _, _⟩ := cheapLowY_spec hδ hσ hμ hγ hx
  have hc51 := (c51Coeff_pos hδ hσ hμ hγ).ne'
  have hη := (etaBar_pos hσ hμ).ne'
  have hg_ne := (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 hy_pos).ne'
  have hy_d := hasDerivAt_cheapLowY hδ hσ hμ hγ hx
  have hg_d := (hasDerivAt_reinsuranceGammaPdf δ σ μ γ hy_pos).comp x hy_d
  have hlin : HasDerivAt (fun t ↦ γ * (vb + t - b)) γ x :=
    ((((hasDerivAt_id' x).const_add vb).sub_const b).const_mul γ).congr_deriv (by ring)
  refine (((hg_d.const_mul (c51Coeff δ σ μ γ / etaBar σ μ)).add hlin).const_mul
    (1 / (δ + γ))).congr_deriv ?_
  field_simp [hc51, hη, hg_ne, hy_pos.ne', (add_pos hδ hγ.1).ne']
  ring

private lemma hasDerivAt_cheapLowGammaSol {δ σ μ γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cheapLowGammaSol δ σ μ γ b) (cheapLowDeriv1 δ σ μ γ b x) x := by
  obtain ⟨m1, m2, _⟩ := cheapLow_match_b hδ hσ hμ hγ hb
  obtain ⟨n1, n2, _⟩ := cheapLow_match_xb (b := b) hδ hσ hμ hγ
  have hb_lt := b_lt_cheapXBThreshold hδ hσ hμ hγ hb
  have hη := etaBar_pos hσ hμ
  have hden : 1 + δ * etaBar σ μ ≠ 0 := by positivity
  set vb := (1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) * b / (δ * etaBar σ μ)
  set xb := cheapXBThreshold δ σ μ γ b
  dsimp only [cheapLowGammaSol, cheapLowDeriv1]
  refine hasDerivAt_piecewise_two_knots_Ioi
    (f₁' := fun t ↦ Real.exp (cheapM2 δ σ μ γ b) * b ^ (1 / (1 + δ * etaBar σ μ)) *
      t ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1))
    (f₂ := fun t ↦ (1 / (δ + γ)) *
      ((c51Coeff δ σ μ γ / etaBar σ μ) *
        reinsuranceGammaPdf δ σ μ γ (cheapLowY δ σ μ γ b t) + γ * (vb + t - b)))
    (f₃ := fun t ↦ c32CheapCoeff δ σ μ γ * Real.exp (lambdaGammaCheap δ σ μ γ * (t - xb)) +
      (γ / (γ + δ)) * (t - b + vb + μ / (δ + γ)))
    (f₂' := fun t ↦ 1 / cheapLowY δ σ μ γ b t)
    (f₃' := fun t ↦ c32CheapCoeff δ σ μ γ * lambdaGammaCheap δ σ μ γ *
      Real.exp (lambdaGammaCheap δ σ μ γ * (t - xb)) + γ / (γ + δ))
    hb.1 hb_lt (fun y hy ↦ ?_)
    (fun y hy ↦ hasDerivAt_cheapLowMiddle hδ hσ hμ hγ hy)
    (fun y _ ↦ ?_) m1 n1 m2 n2 hx
  · refine (hasDerivAt_const_mul_rpow hy.1).congr_deriv ?_
    field_simp [hδ.ne', hη.ne', hden]
  · have hexp : HasDerivAt (fun t ↦ Real.exp (lambdaGammaCheap δ σ μ γ * (t - xb)))
        (Real.exp (lambdaGammaCheap δ σ μ γ * (y - xb)) * lambdaGammaCheap δ σ μ γ) y :=
      ((((hasDerivAt_id' y).sub_const xb).const_mul (lambdaGammaCheap δ σ μ γ)).exp).congr_deriv
        (by ring)
    have hlin : HasDerivAt (fun t ↦ (γ / (γ + δ)) * (t - b + vb + μ / (δ + γ)))
        (γ / (γ + δ)) y :=
      (((((hasDerivAt_id' y).sub_const b).add_const vb).add_const (μ / (δ + γ))).const_mul
        (γ / (γ + δ))).congr_deriv (by ring)
    exact ((hexp.const_mul (c32CheapCoeff δ σ μ γ)).add hlin).congr_deriv (by ring)

private lemma hasDerivAt_cheapLowDeriv1 {δ σ μ γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cheapLowDeriv1 δ σ μ γ b) (cheapLowDeriv2 δ σ μ γ b x) x := by
  obtain ⟨_, m2, m3⟩ := cheapLow_match_b hδ hσ hμ hγ hb
  obtain ⟨_, n2, n3⟩ := cheapLow_match_xb (b := b) hδ hσ hμ hγ
  have hb_lt := b_lt_cheapXBThreshold hδ hσ hμ hγ hb
  set xb := cheapXBThreshold δ σ μ γ b
  unfold cheapLowDeriv1 cheapLowDeriv2
  refine hasDerivAt_piecewise_two_knots_Ioi
    (f₁' := fun t ↦ Real.exp (cheapM2 δ σ μ γ b) * b ^ (1 / (1 + δ * etaBar σ μ)) *
      (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1) *
      t ^ (δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 2))
    (f₂ := fun t ↦ 1 / cheapLowY δ σ μ γ b t)
    (f₃ := fun t ↦ c32CheapCoeff δ σ μ γ * lambdaGammaCheap δ σ μ γ *
      Real.exp (lambdaGammaCheap δ σ μ γ * (t - xb)) + γ / (γ + δ))
    (f₂' := fun t ↦ -1 / (c51Coeff δ σ μ γ * (cheapLowY δ σ μ γ b t) ^ 2 *
      reinsuranceGammaPdf δ σ μ γ (cheapLowY δ σ μ γ b t)))
    (f₃' := fun t ↦ c32CheapCoeff δ σ μ γ * (lambdaGammaCheap δ σ μ γ) ^ 2 *
      Real.exp (lambdaGammaCheap δ σ μ γ * (t - xb)))
    hb.1 hb_lt
    (fun y hy ↦ (hasDerivAt_const_mul_rpow hy.1).congr_deriv
      (by rw [show δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1 - 1 =
        δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 2 by ring]))
    (fun y hy ↦ ?_) (fun y _ ↦ ?_) m2 n2 m3 n3 hx
  · obtain ⟨hy_pos, _, _, _⟩ := cheapLowY_spec hδ hσ hμ hγ hy
    have hd := (hasDerivAt_const y (1 : ℝ)).div (hasDerivAt_cheapLowY hδ hσ hμ hγ hy) hy_pos.ne'
    exact hd.congr_deriv (by
      field_simp [(c51Coeff_pos hδ hσ hμ hγ).ne', hy_pos.ne',
        (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 hy_pos).ne']
      ring)
  · have hexp : HasDerivAt (fun t ↦ Real.exp (lambdaGammaCheap δ σ μ γ * (t - xb)))
        (Real.exp (lambdaGammaCheap δ σ μ γ * (y - xb)) * lambdaGammaCheap δ σ μ γ) y :=
      ((((hasDerivAt_id' y).sub_const xb).const_mul (lambdaGammaCheap δ σ μ γ)).exp).congr_deriv
        (by ring)
    exact ((hexp.const_mul (c32CheapCoeff δ σ μ γ * lambdaGammaCheap δ σ μ γ)).add_const
      (γ / (γ + δ))).congr_deriv (by ring)

private lemma deriv_cheapLowGammaSol {δ σ μ γ b x : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ)) (hx : 0 < x) :
    deriv (cheapLowGammaSol δ σ μ γ b) x = cheapLowDeriv1 δ σ μ γ b x :=
  (hasDerivAt_cheapLowGammaSol hδ hσ hμ hγ hb hx).deriv

private lemma deriv2_cheapLowGammaSol {δ σ μ γ b x : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ)) (hx : 0 < x) :
    deriv (deriv (cheapLowGammaSol δ σ μ γ b)) x = cheapLowDeriv2 δ σ μ γ b x :=
  deriv2_eq_on_Ioi (fun _ ↦ hasDerivAt_cheapLowGammaSol hδ hσ hμ hγ hb)
    (fun _ ↦ hasDerivAt_cheapLowDeriv1 hδ hσ hμ hγ hb) hx

private lemma continuous_cheapLowGammaSol {δ σ μ γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ)) :
    Continuous (cheapLowGammaSol δ σ μ γ b) := by
  obtain ⟨m1, _, _⟩ := cheapLow_match_b hδ hσ hμ hγ hb
  obtain ⟨n1, _, _⟩ := cheapLow_match_xb (b := b) hδ hσ hμ hγ
  have hb_lt := b_lt_cheapXBThreshold hδ hσ hμ hγ hb
  have hη := etaBar_pos hσ hμ
  refine continuous_piecewise_two_knots
    (f₂ := fun t ↦ (1 / (δ + γ)) *
      ((c51Coeff δ σ μ γ / etaBar σ μ) *
        reinsuranceGammaPdf δ σ μ γ (cheapLowY δ σ μ γ b t) +
        γ * ((1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) * b / (δ * etaBar σ μ) +
          t - b)))
    (f₃ := fun t ↦ c32CheapCoeff δ σ μ γ *
      Real.exp (lambdaGammaCheap δ σ μ γ * (t - cheapXBThreshold δ σ μ γ b)) +
      (γ / (γ + δ)) * (t - b +
        (1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) * b / (δ * etaBar σ μ) +
        μ / (δ + γ)))
    hb_lt
    (continuous_const.mul (Real.continuous_rpow_const (by positivity))).continuousOn
    (fun y hy ↦ (hasDerivAt_cheapLowMiddle hδ hσ hμ hγ hy).continuousAt.continuousWithinAt)
    (by fun_prop) m1 n1

private lemma continuousOn_cheapLowDeriv2 {δ σ μ γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ)) :
    ContinuousOn (cheapLowDeriv2 δ σ μ γ b) (Set.Ioi 0) := by
  obtain ⟨_, _, m3⟩ := cheapLow_match_b hδ hσ hμ hγ hb
  obtain ⟨_, _, n3⟩ := cheapLow_match_xb (b := b) hδ hσ hμ hγ
  have hb_lt := b_lt_cheapXBThreshold hδ hσ hμ hγ hb
  have hc51 := (c51Coeff_pos hδ hσ hμ hγ).ne'
  have hy_cont : ContinuousOn (cheapLowY δ σ μ γ b) (Set.Icc b (cheapXBThreshold δ σ μ γ b)) :=
    fun y hy ↦ (hasDerivAt_cheapLowY hδ hσ hμ hγ hy).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn (fun t ↦ reinsuranceGammaPdf δ σ μ γ (cheapLowY δ σ μ γ b t))
      (Set.Icc b (cheapXBThreshold δ σ μ γ b)) :=
    (continuousOn_reinsuranceGammaPdf δ σ μ γ).comp hy_cont
      fun y hy ↦ (cheapLowY_spec hδ hσ hμ hγ hy).1
  refine continuousOn_Ioi_piecewise_two_knots
    (f₂ := fun t ↦ -1 / (c51Coeff δ σ μ γ * (cheapLowY δ σ μ γ b t) ^ 2 *
      reinsuranceGammaPdf δ σ μ γ (cheapLowY δ σ μ γ b t)))
    (f₃ := fun t ↦ c32CheapCoeff δ σ μ γ * (lambdaGammaCheap δ σ μ γ) ^ 2 *
      Real.exp (lambdaGammaCheap δ σ μ γ * (t - cheapXBThreshold δ σ μ γ b)))
    hb.1 hb_lt
    (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht ↦ Or.inl ht.1.ne'))
    (continuousAt_const.mul
      (continuousAt_id.rpow_const (Or.inl hb.1.ne'))).continuousWithinAt
    (continuousOn_const.div ((continuousOn_const.mul (hy_cont.pow 2)).mul hg_cont) fun y hy ↦ by
      have hy_pos := (cheapLowY_spec hδ hσ hμ hγ hy).1
      exact mul_ne_zero (mul_ne_zero hc51 (pow_ne_zero 2 hy_pos.ne'))
        (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 hy_pos).ne')
    (by fun_prop) m3 n3

private lemma cheapLow_power_ode {δ σ μ γ b x : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hb0 : 0 < b) (hx0 : 0 < x) :
    let p := δ * etaBar σ μ / (1 + δ * etaBar σ μ);
    let C := ((1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) *
      b ^ (1 / (1 + δ * etaBar σ μ)) / (δ * etaBar σ μ));
    -μ ^ 2 * (Real.exp (cheapM2 δ σ μ γ b) * b ^ (1 / (1 + δ * etaBar σ μ)) * x ^ (p - 1)) ^ 2 /
        (2 * σ ^ 2 *
          (Real.exp (cheapM2 δ σ μ γ b) * b ^ (1 / (1 + δ * etaBar σ μ)) * (p - 1) *
            x ^ (p - 2))) -
      δ * (C * x ^ p) = 0 := by
  intro p C
  have hη := etaBar_pos hσ hμ
  have hden : 1 + δ * etaBar σ μ ≠ 0 := by positivity
  have hp_lt : p < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp_lt.ne
  set A := Real.exp (cheapM2 δ σ μ γ b) * b ^ (1 / (1 + δ * etaBar σ μ))
  have hA_ne : A ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) (Real.rpow_pos_of_pos hb0 _).ne'
  have hpow_sq : (x ^ (p - 1)) ^ 2 = x ^ p * x ^ (p - 2) := by
    rw [← Real.rpow_natCast (x ^ (p - 1)) 2, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    congr 1; ring
  have hx2_ne : x ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hx0 (p - 2)).ne'
  have h1 : -μ ^ 2 * (A * x ^ (p - 1)) ^ 2 / (2 * σ ^ 2 * (A * (p - 1) * x ^ (p - 2))) =
      -(μ ^ 2 / (2 * σ ^ 2)) * (1 / (p - 1)) * A * x ^ p := by
    rw [show (A * x ^ (p - 1)) ^ 2 = A ^ 2 * (x ^ (p - 1)) ^ 2 by ring, hpow_sq]
    field_simp [hσ.ne', hA_ne, hp1_ne, hx2_ne]
  rw [h1]
  dsimp only [C, p, A]
  rw [etaBar_def]
  field_simp [hδ.ne', hσ.ne', hμ.ne', hden]
  ring

private lemma prop5_of_Ioc {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ)) :
    let v := cheapLowGammaSol δ σ μ γ b
    let xb := cheapXBThreshold δ σ μ γ b
    ContDiffOn ℝ 2 v (Set.Ioi 0) ∧
    ContinuousOn v (Set.Ici 0) ∧
    v 0 = 0 ∧
    isNlpdsSolution δ σ μ μ γ v xb b := by
  intro v xb
  have hb_lt := b_lt_cheapXBThreshold hδ hσ hμ hγ hb
  have hη := etaBar_pos hσ hμ
  have hc2 : ContDiffOn ℝ 2 v (Set.Ioi 0) :=
    contDiffOn_Ioi_of_hasDerivAt (fun _ ↦ hasDerivAt_cheapLowGammaSol hδ hσ hμ hγ hb)
      (fun _ ↦ hasDerivAt_cheapLowDeriv1 hδ hσ hμ hγ hb)
      (continuousOn_cheapLowDeriv2 hδ hσ hμ hγ hb)
  have hcont : ContinuousOn v (Set.Ici 0) :=
    (continuous_cheapLowGammaSol hδ hσ hμ hγ hb).continuousOn
  have hv0 : v 0 = 0 := by
    dsimp only [v, cheapLowGammaSol]
    rw [ite_eq_left hb.1,
      Real.zero_rpow (by positivity : δ * etaBar σ μ / (1 + δ * etaBar σ μ) ≠ 0), mul_zero]
  refine ⟨hc2, hcont, hv0, ?_⟩
  rw [isNlpdsSolution_def]
  refine ⟨hv0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx0 : 0 < x := hx.1
    rw [sub_self, zero_mul, add_zero, deriv_cheapLowGammaSol hδ hσ hμ hγ hb hx0,
      deriv2_cheapLowGammaSol hδ hσ hμ hγ hb hx0]
    rcases lt_trichotomy x b with hlt | rfl | hgt
    · dsimp only [v, cheapLowGammaSol, cheapLowDeriv1, cheapLowDeriv2]
      rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt),
        add_zero]
      exact cheapLow_power_ode hδ hσ hμ hb.1 hx0
    · obtain ⟨m1, m2, m3⟩ := cheapLow_match_b hδ hσ hμ hγ hb
      dsimp only [v, cheapLowGammaSol, cheapLowDeriv1, cheapLowDeriv2]
      rw [ite_eq_right (lt_irrefl x), ite_eq_left hb_lt,
        ite_eq_right (lt_irrefl x), ite_eq_left hb_lt,
        ite_eq_right (lt_irrefl x), ite_eq_left hb_lt,
        ite_eq_right (lt_irrefl x), add_zero, ← cheapLowY_def]
      change _ = _ at m1 m2 m3
      rw [← m1, ← m2, ← m3]
      exact cheapLow_power_ode hδ hσ hμ hb.1 hx0
    · have hvb := cheapLowGammaSol_at_b hδ hσ hμ hγ hb
      dsimp only [v] at hvb ⊢
      rw [ite_eq_left hgt, hvb]
      dsimp only [cheapLowGammaSol, cheapLowDeriv1, cheapLowDeriv2]
      rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_left hx.2,
        ite_eq_right (not_lt_of_gt hgt), ite_eq_left hx.2,
        ite_eq_right (not_lt_of_gt hgt), ite_eq_left hx.2, ← cheapLowY_def]
      obtain ⟨hy_pos, _, _, _⟩ := cheapLowY_spec hδ hσ hμ hγ ⟨hgt.le, hx.2.le⟩
      have hc51 := (c51Coeff_pos hδ hσ hμ hγ).ne'
      have hg_ne := (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 hy_pos).ne'
      rw [etaBar_def]
      field_simp [hσ.ne', hμ.ne', hc51, hy_pos.ne', hg_ne, (add_pos hδ hγ.1).ne']
      ring
  · have hbx : b < x := hb_lt.trans hx
    have hx0 : 0 < x := hb.1.trans hbx
    have hvb := cheapLowGammaSol_at_b hδ hσ hμ hγ hb
    rw [deriv_cheapLowGammaSol hδ hσ hμ hγ hb hx0, deriv2_cheapLowGammaSol hδ hσ hμ hγ hb hx0,
      ite_eq_left hbx]
    dsimp only [v] at hvb ⊢
    rw [hvb]
    dsimp only [cheapLowGammaSol, cheapLowDeriv1, cheapLowDeriv2]
    rw [ite_eq_right (not_lt_of_gt hbx), ite_eq_right (not_lt_of_gt hx),
      ite_eq_right (not_lt_of_gt hbx), ite_eq_right (not_lt_of_gt hx),
      ite_eq_right (not_lt_of_gt hbx), ite_eq_right (not_lt_of_gt hx)]
    have hlam := lambdaGammaCheap_quad hδ hσ hγ.1 (μ := μ)
    set vb := (1 + δ * etaBar σ μ) * Real.exp (cheapM2 δ σ μ γ b) * b / (δ * etaBar σ μ)
    suffices (1 / 2) * σ ^ 2 * (c32CheapCoeff δ σ μ γ * lambdaGammaCheap δ σ μ γ ^ 2 *
        Real.exp (lambdaGammaCheap δ σ μ γ * (x - xb))) +
        μ * (c32CheapCoeff δ σ μ γ * lambdaGammaCheap δ σ μ γ *
          Real.exp (lambdaGammaCheap δ σ μ γ * (x - xb)) + γ / (γ + δ)) -
        δ * (c32CheapCoeff δ σ μ γ * Real.exp (lambdaGammaCheap δ σ μ γ * (x - xb)) +
          (γ / (γ + δ)) * (x - b + vb + μ / (δ + γ))) +
        γ * (x - b + vb -
          (c32CheapCoeff δ σ μ γ * Real.exp (lambdaGammaCheap δ σ μ γ * (x - xb)) +
            (γ / (γ + δ)) * (x - b + vb + μ / (δ + γ)))) =
        c32CheapCoeff δ σ μ γ * Real.exp (lambdaGammaCheap δ σ μ γ * (x - xb)) *
          ((1 / 2) * σ ^ 2 * lambdaGammaCheap δ σ μ γ ^ 2 +
            μ * lambdaGammaCheap δ σ μ γ - (δ + γ)) by
      rw [this, hlam, mul_zero]
    field_simp [(add_pos hδ hγ.1).ne', (add_pos hγ.1 hδ).ne']
    ring

private lemma deriv2_neg_and_strictMonoOn_cheapLowGammaSol {δ σ μ γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ)) :
    let v := cheapLowGammaSol δ σ μ γ b
    (∀ x > 0, deriv (deriv v) x < 0) ∧ StrictMonoOn v (Set.Ioi 0) := by
  intro v
  have hb0 : 0 < b := hb.1
  have hη := etaBar_pos hσ hμ
  have hc51 := c51Coeff_pos hδ hσ hμ hγ
  have hc32 := c32CheapCoeff_neg hδ hσ hμ hγ
  have hlam := lambdaGammaCheap_neg δ γ hσ hμ
  have hconc : ∀ x > 0, deriv (deriv v) x < 0 := by
    intro x hx
    rw [deriv2_cheapLowGammaSol hδ hσ hμ hγ hb hx]
    dsimp only [cheapLowDeriv2]
    split_ifs with h1 h2
    · have hp_sub : δ * etaBar σ μ / (1 + δ * etaBar σ μ) - 1 < 0 :=
        sub_lt_zero.mpr ((div_lt_one (by positivity)).mpr (by linarith [mul_pos hδ hη]))
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hp_sub)
        (Real.rpow_pos_of_pos hx _)
    · obtain ⟨hy_pos, _, _, _⟩ := cheapLowY_spec hδ hσ hμ hγ ⟨not_lt.mp h1, h2.le⟩
      have hg_pos := reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 hy_pos
      exact div_neg_of_neg_of_pos neg_one_lt_zero (by positivity)
    · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc32 (sq_pos_of_neg hlam))
        (Real.exp_pos _)
  refine ⟨hconc, strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (continuous_cheapLowGammaSol hδ hσ hμ hγ hb).continuousOn fun x hx ↦ ?_⟩
  rw [interior_Ioi] at hx
  rw [deriv_cheapLowGammaSol hδ hσ hμ hγ hb hx]
  dsimp only [cheapLowDeriv1]
  split_ifs with h1 h2
  · exact mul_pos (by positivity) (Real.rpow_pos_of_pos hx _)
  · exact div_pos zero_lt_one (cheapLowY_spec hδ hσ hμ hγ ⟨not_lt.mp h1, h2.le⟩).1
  · have hpos : 0 < c32CheapCoeff δ σ μ γ * lambdaGammaCheap δ σ μ γ *
        Real.exp (lambdaGammaCheap δ σ μ γ * (x - cheapXBThreshold δ σ μ γ b)) :=
      mul_pos (mul_pos_of_neg_of_neg hc32 hlam) (Real.exp_pos _)
    have hγ0 : 0 < γ := hγ.1
    linarith [show 0 < γ / (γ + δ) by positivity]

private lemma cheapLow_ratio_below_b {δ σ μ γ b x : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hb0 : 0 < b) (hx : x ∈ Set.Ioo 0 b) :
    cheapLowDeriv1 δ σ μ γ b x / cheapLowDeriv2 δ σ μ γ b x = -(1 + δ * etaBar σ μ) * x := by
  rw [cheapLowDeriv1, ite_eq_left hx.2, cheapLowDeriv2, ite_eq_left hx.2]
  have hη := etaBar_pos hσ hμ
  have hden : 1 + δ * etaBar σ μ ≠ 0 := by positivity
  set p := δ * etaBar σ μ / (1 + δ * etaBar σ μ)
  have hp1 : p - 1 = -1 / (1 + δ * etaBar σ μ) := by dsimp only [p]; field_simp [hden]; ring
  have hp1_ne : p - 1 ≠ 0 := by rw [hp1]; positivity
  set A := Real.exp (cheapM2 δ σ μ γ b) * b ^ (1 / (1 + δ * etaBar σ μ))
  have hA_ne : A ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) (Real.rpow_pos_of_pos hb0 _).ne'
  have hpow : x ^ (p - 1) / x ^ (p - 2) = x := by
    rw [← Real.rpow_sub hx.1, show p - 1 - (p - 2) = 1 by ring, Real.rpow_one]
  have hsplit : A * x ^ (p - 1) / (A * (p - 1) * x ^ (p - 2)) =
      (1 / (p - 1)) * (x ^ (p - 1) / x ^ (p - 2)) := by field_simp [hA_ne, hp1_ne]
  rw [hsplit, hpow, hp1]
  field_simp [hden]

private lemma cheapLow_ratio_at_xb {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ)) :
    let v := cheapLowGammaSol δ σ μ γ b;
    let xb := cheapXBThreshold δ σ μ γ b;
    -μ * deriv v xb / (σ ^ 2 * deriv (deriv v) xb) = 1 := by
  intro v xb
  have hb_lt := b_lt_cheapXBThreshold hδ hσ hμ hγ hb
  have hxb_pos : 0 < xb := hb.1.trans hb_lt
  obtain ⟨_, n2, n3⟩ := cheapLow_match_xb (b := b) hδ hσ hμ hγ
  rw [deriv_cheapLowGammaSol hδ hσ hμ hγ hb hxb_pos,
    deriv2_cheapLowGammaSol hδ hσ hμ hγ hb hxb_pos,
    cheapLowDeriv1, ite_eq_right (not_lt_of_gt hb_lt), ite_eq_right (lt_irrefl xb),
    cheapLowDeriv2, ite_eq_right (not_lt_of_gt hb_lt), ite_eq_right (lt_irrefl xb)]
  change _ = _ at n2 n3
  rw [← n2, ← n3, cheapLowY_at_xb hδ hσ hμ hγ, c51Coeff_def]
  have hα := (zero_lt_one.trans (one_lt_alphaGammaCheap hδ hσ hμ hγ)).ne'
  have hgα := (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1
    (zero_lt_one.trans (one_lt_alphaGammaCheap hδ hσ hμ hγ))).ne'
  field_simp [hσ.ne', hμ.ne', hα, hgα]

private lemma strictAntiOn_Ioi_of_three_pieces {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (h1 : StrictAntiOn f (Set.Ioc 0 a))
    (h2 : StrictAntiOn f (Set.Icc a b))
    (h3 : StrictAntiOn f (Set.Ici b)) :
    StrictAntiOn f (Set.Ioi 0) := by
  intro x hx y hy hxy
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have hb_mem2 : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
  have hb_mem3 : b ∈ Set.Ici b := le_rfl
  rcases lt_or_ge x a with hxa | hax
  · rcases le_or_gt y a with hya | hay
    · exact h1 ⟨hx, hxa.le⟩ ⟨hy, hya⟩ hxy
    · have hxa' := h1 ⟨hx, hxa.le⟩ ⟨ha, le_rfl⟩ hxa
      rcases le_or_gt y b with hyb | hby
      · exact (h2 ha_mem ⟨hay.le, hyb⟩ hay).trans hxa'
      · exact ((h3 hb_mem3 hby.le hby).trans (h2 ha_mem hb_mem2 hab)).trans hxa'
  · rcases lt_or_ge x b with hxb | hbx
    · rcases le_or_gt y b with hyb | hby
      · exact h2 ⟨hax, hxb.le⟩ ⟨hax.trans hxy.le, hyb⟩ hxy
      · exact (h3 hb_mem3 hby.le hby).trans (h2 ⟨hax, hxb.le⟩ hb_mem2 hxb)
    · exact h3 hbx (hbx.trans hxy.le) hxy

private lemma strictAntiOn_ratio_cheapLowGammaSol {δ σ μ γ b : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ)) :
    StrictAntiOn (fun x ↦ deriv (cheapLowGammaSol δ σ μ γ b) x /
      deriv (deriv (cheapLowGammaSol δ σ μ γ b)) x) (Set.Ioi 0) := by
  set v := cheapLowGammaSol δ σ μ γ b
  set xb := cheapXBThreshold δ σ μ γ b
  have hb_lt := b_lt_cheapXBThreshold hδ hσ hμ hγ hb
  obtain ⟨hconc, _⟩ := deriv2_neg_and_strictMonoOn_cheapLowGammaSol hδ hσ hμ hγ hb
  let R : ℝ → ℝ := fun x ↦ cheapLowDeriv1 δ σ μ γ b x / cheapLowDeriv2 δ σ μ γ b x
  have hR_eq : Set.EqOn (fun x ↦ deriv v x / deriv (deriv v) x) R (Set.Ioi 0) := fun x hx ↦ by
    dsimp only [R]
    rw [deriv_cheapLowGammaSol hδ hσ hμ hγ hb hx, deriv2_cheapLowGammaSol hδ hσ hμ hγ hb hx]
  have hd2_ne : ∀ x > 0, cheapLowDeriv2 δ σ μ γ b x ≠ 0 := fun x hx ↦
    (deriv2_cheapLowGammaSol hδ hσ hμ hγ hb hx ▸ hconc x hx).ne
  have hR_cont : ContinuousOn R (Set.Ioi 0) :=
    ContinuousOn.div
      (DifferentiableOn.continuousOn fun x hx ↦
        (hasDerivAt_cheapLowDeriv1 hδ hσ hμ hγ hb hx).differentiableAt.differentiableWithinAt)
      (continuousOn_cheapLowDeriv2 hδ hσ hμ hγ hb) fun x hx ↦ hd2_ne x hx
  have h1 : StrictAntiOn R (Set.Ioc 0 b) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 b) (hR_cont.mono Set.Ioc_subset_Ioi_self)
      fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    have hev : R =ᶠ[𝓝 x] fun t ↦ -(1 + δ * etaBar σ μ) * t := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact cheapLow_ratio_below_b hδ hσ hμ hb.1 ht
    have hd : HasDerivAt (fun t : ℝ ↦ -(1 + δ * etaBar σ μ) * t) (-(1 + δ * etaBar σ μ)) x :=
      ((hasDerivAt_id' x).const_mul (-(1 + δ * etaBar σ μ))).congr_deriv (by ring)
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    linarith [mul_pos hδ (etaBar_pos hσ hμ)]
  have h2 : StrictAntiOn R (Set.Icc b xb) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc b xb)
      (hR_cont.mono fun x hx ↦ hb.1.trans_le hx.1) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hc51 := (c51Coeff_pos hδ hσ hμ hγ).ne'
    have hev : R =ᶠ[𝓝 x] fun t ↦
        -c51Coeff δ σ μ γ *
          (cheapLowY δ σ μ γ b t * reinsuranceGammaPdf δ σ μ γ (cheapLowY δ σ μ γ b t)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      dsimp only [R, cheapLowDeriv1, cheapLowDeriv2]
      rw [ite_eq_right (not_lt_of_gt ht.1), ite_eq_left ht.2,
        ite_eq_right (not_lt_of_gt ht.1), ite_eq_left ht.2]
      obtain ⟨hy_pos, _, _, _⟩ := cheapLowY_spec hδ hσ hμ hγ ⟨ht.1.le, ht.2.le⟩
      have hg_ne := (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 hy_pos).ne'
      field_simp [hc51, hy_pos.ne', hg_ne]
    obtain ⟨hy_pos, hy_le, _, _⟩ := cheapLowY_spec hδ hσ hμ hγ ⟨hx.1.le, hx.2.le⟩
    have hg_ne := (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 hy_pos).ne'
    have hd_comp := ((deriv_mul_reinsuranceGammaPdf δ σ μ γ hy_pos).comp x
      (hasDerivAt_cheapLowY hδ hσ hμ hγ ⟨hx.1.le, hx.2.le⟩)).const_mul (-c51Coeff δ σ μ γ)
    have hd : HasDerivAt (fun t ↦ -c51Coeff δ σ μ γ *
        (cheapLowY δ σ μ γ b t * reinsuranceGammaPdf δ σ μ γ (cheapLowY δ σ μ γ b t)))
        (-(etaBar σ μ * (δ + γ) - etaBar σ μ * γ * cheapLowY δ σ μ γ b x + 1)) x :=
      hd_comp.congr_deriv (by field_simp [hc51, hg_ne])
    rw [(hd.congr_of_eventuallyEq hev).deriv]
    have hγy_lt : γ * cheapLowY δ σ μ γ b x < δ + γ :=
      (mul_le_mul_of_nonneg_left hy_le hγ.1.le).trans_lt
        (gamma_mul_alphaGammaCheap_lt hδ hσ hμ hγ.1)
    have hpos : 0 < etaBar σ μ * (δ + γ - γ * cheapLowY δ σ μ γ b x) :=
      mul_pos (etaBar_pos hσ hμ) (sub_pos.mpr hγy_lt)
    linarith
  have h3 : StrictAntiOn R (Set.Ici xb) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici xb)
      (hR_cont.mono fun x hx ↦ (hb.1.trans hb_lt).trans_le hx) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hc32 := c32CheapCoeff_neg hδ hσ hμ hγ
    have hlam := lambdaGammaCheap_neg δ γ hσ hμ
    have hev : R =ᶠ[𝓝 x] fun t ↦
        1 / lambdaGammaCheap δ σ μ γ +
          (γ / (c32CheapCoeff δ σ μ γ * (lambdaGammaCheap δ σ μ γ) ^ 2 * (γ + δ))) *
            Real.exp (-lambdaGammaCheap δ σ μ γ * (t - xb)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      dsimp only [R, cheapLowDeriv1, cheapLowDeriv2]
      rw [← show xb = cheapXBThreshold δ σ μ γ b from rfl,
        ite_eq_right (not_lt_of_gt (hb_lt.trans ht)), ite_eq_right (not_lt_of_gt ht),
        ite_eq_right (not_lt_of_gt (hb_lt.trans ht)), ite_eq_right (not_lt_of_gt ht),
        show Real.exp (-lambdaGammaCheap δ σ μ γ * (t - xb)) =
          (Real.exp (lambdaGammaCheap δ σ μ γ * (t - xb)))⁻¹ by
          rw [← Real.exp_neg]; congr 1; ring]
      field_simp [hc32.ne, hlam.ne, (add_pos hγ.1 hδ).ne',
        Real.exp_ne_zero (lambdaGammaCheap δ σ μ γ * (t - xb))]
    have hexp : HasDerivAt (fun t ↦ Real.exp (-lambdaGammaCheap δ σ μ γ * (t - xb)))
        (Real.exp (-lambdaGammaCheap δ σ μ γ * (x - xb)) * (-lambdaGammaCheap δ σ μ γ)) x :=
      ((((hasDerivAt_id' x).sub_const xb).const_mul (-lambdaGammaCheap δ σ μ γ)).exp).congr_deriv
        (by ring)
    have hdR := ((hexp.const_mul _).const_add _).congr_of_eventuallyEq hev
    rw [hdR.deriv]
    have hsimpl : (γ / (c32CheapCoeff δ σ μ γ * lambdaGammaCheap δ σ μ γ ^ 2 * (γ + δ))) *
        (Real.exp (-lambdaGammaCheap δ σ μ γ * (x - xb)) * (-lambdaGammaCheap δ σ μ γ)) =
        -(γ * Real.exp (-lambdaGammaCheap δ σ μ γ * (x - xb)) /
          (c32CheapCoeff δ σ μ γ * lambdaGammaCheap δ σ μ γ * (γ + δ))) := by
      field_simp [hc32.ne, hlam.ne, (add_pos hγ.1 hδ).ne']
    rw [hsimpl, neg_lt_zero]
    exact div_pos (mul_pos hγ.1 (Real.exp_pos _))
      (mul_pos (mul_pos_of_neg_of_neg hc32 hlam) (add_pos hγ.1 hδ))
  exact (strictAntiOn_Ioi_of_three_pieces hb.1 hb_lt h1 h2 h3).congr
    fun {x} hx ↦ (hR_eq hx).symm

/-! ### Main Compiled Results (`prop5`, Remark, and `prop6`) -/

/-- Smoothness, boundary behavior, NLPDS solution property, and unique positive root `M_2` of
`cheapLowGammaSol` for fixed `b \in (0, \bar{b}_1)` and `\eta = \mu`. -/
theorem prop5 {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioo 0 (b1BarThreshold δ σ μ γ)) :
    let v := cheapLowGammaSol δ σ μ γ b
    let xb := cheapXBThreshold δ σ μ γ b
    ContDiffOn ℝ 2 v (Set.Ioi 0) ∧
    ContinuousOn v (Set.Ici 0) ∧
    v 0 = 0 ∧
    isNlpdsSolution δ σ μ μ γ v xb b ∧
    0 < cheapM2 δ σ μ γ b ∧
    Real.exp (-cheapM2 δ σ μ γ b) *
        reinsuranceGammaPdf δ σ μ γ (Real.exp (-cheapM2 δ σ μ γ b)) =
      b * (1 + δ * etaBar σ μ) / c51Coeff δ σ μ γ ∧
    (∃! β, 0 < β ∧
      Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)) =
        b * (1 + δ * etaBar σ μ) / c51Coeff δ σ μ γ) := by
  intro v xb
  have hb_ioc : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ) := ⟨hb.1, hb.2.le⟩
  obtain ⟨hc2, hcont, hv0, hnlpds⟩ := prop5_of_Ioc hδ hσ hμ hγ hb_ioc
  obtain ⟨_, hm2_eq, hm2_pos_fn, _⟩ := cheapM2_spec hδ hσ hμ hγ hb_ioc
  have hm2_pos : 0 < cheapM2 δ σ μ γ b := hm2_pos_fn hb.2
  have hanti := strictAntiOn_exp_neg_mul_reinsuranceGammaPdf hδ hσ hμ hγ.1
  refine ⟨hc2, hcont, hv0, hnlpds, hm2_pos, hm2_eq,
    ⟨cheapM2 δ σ μ γ b, ⟨hm2_pos, hm2_eq⟩, fun β ⟨hβ_pos, hβ_eq⟩ ↦ ?_⟩⟩
  exact hanti.injOn hβ_pos.le hm2_pos.le (hβ_eq.trans hm2_eq.symm)

/-- Monotonicity of `\beta \mapsto \mathrm{e}^{-\beta} g(\mathrm{e}^{-\beta})`, strict monotonicity
and concavity of `cheapLowGammaSol` on `(0, x_b)`, and sub-unit feedback retention below `x_b` with
full retention at `x_b`. -/
theorem rem_cheapLowGammaSol {δ σ μ γ b : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ))
    (hb : b ∈ Set.Ioo 0 (b1BarThreshold δ σ μ γ)) :
    let v := cheapLowGammaSol δ σ μ γ b
    let xb := cheapXBThreshold δ σ μ γ b
    (∀ β > 0, 0 < Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β))) ∧
    StrictAntiOn (fun β ↦ Real.exp (-β) * reinsuranceGammaPdf δ σ μ γ (Real.exp (-β)))
      (Set.Ici 0) ∧
    StrictMonoOn v (Set.Ioo 0 xb) ∧
    (∀ x ∈ Set.Ioo 0 xb, deriv (deriv v) x < 0) ∧
    (∀ x ∈ Set.Ioo 0 xb, -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) < 1) ∧
    -μ * deriv v xb / (σ ^ 2 * deriv (deriv v) xb) = 1 ∧
    (∀ x ∈ Set.Ioo 0 xb, optimalRetentionFeedback σ μ v xb x < 1) ∧
    optimalRetentionFeedback σ μ v xb xb = 1 := by
  intro v xb
  have hb_ioc : b ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ) := ⟨hb.1, hb.2.le⟩
  have hxb_pos : 0 < xb := hb.1.trans (b_lt_cheapXBThreshold hδ hσ hμ hγ hb_ioc)
  obtain ⟨hconc, hmono⟩ := deriv2_neg_and_strictMonoOn_cheapLowGammaSol hδ hσ hμ hγ hb_ioc
  have hanti_R := strictAntiOn_ratio_cheapLowGammaSol hδ hσ hμ hγ hb_ioc
  have hat_xb := cheapLow_ratio_at_xb hδ hσ hμ hγ hb_ioc
  have hlt_xb : ∀ x ∈ Set.Ioo 0 xb, -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) < 1 := by
    intro x hx
    have hR_lt : deriv v xb / deriv (deriv v) xb < deriv v x / deriv (deriv v) x :=
      hanti_R hx.1 hxb_pos hx.2
    have hneg : -μ / σ ^ 2 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hμ) (sq_pos_of_pos hσ)
    have hmul := mul_lt_mul_of_neg_left hR_lt hneg
    linarith [show (-μ / σ ^ 2) * (deriv v xb / deriv (deriv v) xb) = 1 by rw [← hat_xb]; ring,
      show (-μ / σ ^ 2) * (deriv v x / deriv (deriv v) x) =
        -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) by ring]
  refine ⟨fun β _ ↦
      mul_pos (Real.exp_pos _) (reinsuranceGammaPdf_pos hδ hσ hμ hγ.1 (Real.exp_pos _)),
    strictAntiOn_exp_neg_mul_reinsuranceGammaPdf hδ hσ hμ hγ.1,
    hmono.mono (fun x hx ↦ hx.1),
    fun x hx ↦ hconc x hx.1,
    hlt_xb,
    hat_xb,
    fun x hx ↦ by rw [optimalRetentionFeedback_def, ite_eq_left hx.2]; exact hlt_xb x hx,
    by rw [optimalRetentionFeedback_def, ite_eq_right (lt_irrefl xb)]⟩

/-- Verification that `cheapLowGammaSol` at `b_\gamma = \bar{b}_1` solves both the free-boundary
NLPDS and the HJB equation with thresholds `b_\gamma < x_\gamma` when
`\gamma \in (0, \bar{\gamma}_1)`. -/
theorem prop6 {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : γ ∈ Set.Ioo 0 (gamma1BarThreshold δ σ μ)) :
    let bγ := cheapBarrierLow δ σ μ γ
    let xγ := cheapRetentionLow δ σ μ γ
    let v := cheapLowGammaSol δ σ μ γ bγ
    0 < bγ ∧
    bγ < xγ ∧
    isHjbSolution δ σ μ μ γ v ∧
    isNlpdsSolution δ σ μ μ γ v xγ bγ ∧
    ContDiffOn ℝ 2 v (Set.Ioi 0) ∧
    ContinuousOn v (Set.Ici 0) ∧
    StrictMonoOn v (Set.Ioi 0) ∧
    (∀ x > 0, deriv (deriv v) x < 0) ∧
    AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) ∧
    Tendsto (fun x ↦ μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)) (𝓝[>] 0) (𝓝 0) ∧
    maxRetentionThreshold σ μ v = xγ ∧
    dividendBarrierThreshold v = bγ := by
  intro bγ xγ v
  have hbγ_eq_b1 : bγ = b1BarThreshold δ σ μ γ := rfl
  have hbγ_pos : 0 < bγ := hbγ_eq_b1 ▸ b1BarThreshold_pos hδ hσ hμ hγ
  have hb_ioc : bγ ∈ Set.Ioc 0 (b1BarThreshold δ σ μ γ) := ⟨hbγ_pos, hbγ_eq_b1.le⟩
  have hm2_zero : cheapM2 δ σ μ γ bγ = 0 := (cheapM2_spec hδ hσ hμ hγ hb_ioc).2.2.2 hbγ_eq_b1
  have hxb_eq : cheapXBThreshold δ σ μ γ bγ = xγ := by
    rw [cheapXBThreshold_def, hm2_zero, neg_zero, Real.exp_zero]; rfl
  have hb_lt_xγ : bγ < xγ := hxb_eq ▸ b_lt_cheapXBThreshold hδ hσ hμ hγ hb_ioc
  have hxγ_pos : 0 < xγ := hbγ_pos.trans hb_lt_xγ
  obtain ⟨hc2, hcont, _, hnlpds_xb⟩ := prop5_of_Ioc hδ hσ hμ hγ hb_ioc
  have hnlpds : isNlpdsSolution δ σ μ μ γ v xγ bγ := hxb_eq ▸ hnlpds_xb
  obtain ⟨hconc, hmono⟩ := deriv2_neg_and_strictMonoOn_cheapLowGammaSol hδ hσ hμ hγ hb_ioc
  have hanti_R := strictAntiOn_ratio_cheapLowGammaSol hδ hσ hμ hγ hb_ioc
  have hratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0) :=
    hanti_R.antitoneOn
  have hlim0 : Tendsto (fun x ↦ μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun x ↦ μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)) =ᶠ[𝓝[>] 0]
        fun x ↦ -(μ / σ ^ 2) * (1 + δ * etaBar σ μ) * x := by
      filter_upwards [Ioo_mem_nhdsGT hbγ_pos] with x hx
      rw [deriv_cheapLowGammaSol hδ hσ hμ hγ hb_ioc hx.1,
        deriv2_cheapLowGammaSol hδ hσ hμ hγ hb_ioc hx.1]
      linear_combination (μ / σ ^ 2) * cheapLow_ratio_below_b (γ := γ) hδ hσ hμ hbγ_pos hx
    rw [tendsto_congr' hev]
    have hc : Continuous (fun x : ℝ ↦ -(μ / σ ^ 2) * (1 + δ * etaBar σ μ) * x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hat_xγ : -μ * deriv v xγ / (σ ^ 2 * deriv (deriv v) xγ) = 1 :=
    hxb_eq ▸ cheapLow_ratio_at_xb hδ hσ hμ hγ hb_ioc
  have hxγ_eq : maxRetentionThreshold σ μ v = xγ := by
    refine maxRetentionThreshold_eq_of hxγ_pos (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hR_lt := hanti_R hx.1 hxγ_pos hx.2
      have hneg : -μ / σ ^ 2 < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hμ) (sq_pos_of_pos hσ)
      have hmul := mul_lt_mul_of_neg_left hR_lt hneg
      linarith [show (-μ / σ ^ 2) * (deriv v xγ / deriv (deriv v) xγ) = 1 by rw [← hat_xγ]; ring,
        show (-μ / σ ^ 2) * (deriv v x / deriv (deriv v) x) =
          -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) by ring]
    · have hneg : -μ / σ ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (sq_nonneg σ)
      have hle := mul_le_mul_of_nonpos_left (hratio hxγ_pos (hxγ_pos.trans_le hx) hx) hneg
      linarith [show (-μ / σ ^ 2) * (deriv v xγ / deriv (deriv v) xγ) = 1 by rw [← hat_xγ]; ring,
        show (-μ / σ ^ 2) * (deriv v x / deriv (deriv v) x) =
          -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) by ring]
  have hdv_bγ : deriv v bγ = 1 := by
    rw [deriv_cheapLowGammaSol hδ hσ hμ hγ hb_ioc hbγ_pos, cheapLowDeriv1,
      ite_eq_right (lt_irrefl bγ), ite_eq_left (hxb_eq.symm ▸ hb_lt_xγ),
      cheapLowY_at_b hδ hσ hμ hγ.1, hm2_zero, neg_zero, Real.exp_zero, div_one]
  have hanti_dv : StrictAntiOn (deriv v) (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      ((hc2.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).continuousOn) fun x hx ↦ by
      rw [interior_Ioi] at hx; exact hconc x hx
  have hbγ_eq : dividendBarrierThreshold v = bγ :=
    dividendBarrierThreshold_eq_of hbγ_pos (fun x hx ↦ hdv_bγ ▸ (hanti_dv hx.1 hbγ_pos hx.2).le)
      hdv_bγ (fun x hx ↦ hdv_bγ ▸ hanti_dv hbγ_pos (hbγ_pos.trans hx) hx)
  have hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty :=
    ⟨xγ, hxγ_pos, hat_xγ.ge⟩
  have hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty :=
    ⟨bγ + 1, by positivity,
      (hanti_dv hbγ_pos (by positivity : 0 < bγ + 1) (lt_add_one bγ)).trans_eq hdv_bγ⟩
  have hhjb : isHjbSolution δ σ μ μ γ v := by
    rw [p1 hσ hμ le_rfl hγ.1 hc2 hcont hmono.monotoneOn hconc hratio hxγ_ne hbγ_ne,
      hxγ_eq, hbγ_eq]
    exact hnlpds
  exact ⟨hbγ_pos, hb_lt_xγ, hhjb, hnlpds, hc2, hcont, hmono, hconc, hratio, hlim0, hxγ_eq, hbγ_eq⟩

end Papers.arxiv_2312_17131

end
