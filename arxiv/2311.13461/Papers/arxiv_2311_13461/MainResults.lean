module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Renaud Rivier, "An
   exact bandit model for the risk-volatility tradeoff", arXiv:2311.13461,
   https://arxiv.org/abs/2311.13461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13461.Defs
public import Papers.arxiv_2311_13461.MeasureChangeODE
public import Papers.arxiv_2311_13461.OptimalAllocation

import PaperLib.Probability.BrownianMotion.BesselProcess
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2311_13461.KaratzasDynkin
import Papers.arxiv_2311_13461.KaratzasTheorem
import Papers.arxiv_2311_13461.ResolventODE

/-!
# Main Stochastic Gittins Index and Risk-Volatility Tradeoff Theorems

This module synthesizes the main stochastic results of Max-Olivier Hongler and Renaud Rivier,
*An exact bandit model for the risk-volatility tradeoff* (`arXiv:2311.13461`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

* `Papers.«arxiv-2311.13461».thm_gittins_doobs`,
  `Papers.«arxiv-2311.13461».thm_gittins_doobs_exists`: stochastic Gittins index under Doob
  $h$-transform measure change.
* `Papers.«arxiv-2311.13461».cor_drifted_bm_gittins`: stochastic Gittins index of drifted Brownian
  motion.
* `Papers.«arxiv-2311.13461».cor_dmps_gittins`: stochastic Gittins index of the non-Gaussian
  dynamic mean-preserving spread (DMPS) diffusion for $0 < \Gamma < \alpha / 2$.
* `Papers.«arxiv-2311.13461».stochasticTwoArmGittinsIndex`,
  `Papers.«arxiv-2311.13461».thm_optimal_allocation`,
  `Papers.«arxiv-2311.13461».thm_regime_a_stochastic`,
  `Papers.«arxiv-2311.13461».thm_regime_c_stochastic`,
  `Papers.«arxiv-2311.13461».thm_risk_volatility_reversal_b1_stochastic`,
  `Papers.«arxiv-2311.13461».thm_risk_volatility_reversal_b2_stochastic`: stochastic two-armed
  bandit threshold allocation and complete phase-diagram characterization directly on
  `diffusionGittinsIndex`.
* `Papers.«arxiv-2311.13461».constant_policy_isAdmissibleAllocationPolicy`,
  `Papers.«arxiv-2311.13461».armEngagedTime_le`,
  `Papers.«arxiv-2311.13461».armEngagedTime_isStronglyProgressive`,
  `Papers.«arxiv-2311.13461».intermittentBanditState_isStronglyProgressive`,
  `Papers.«arxiv-2311.13461».expectedCumulativeReward_mem_Icc`,
  `Papers.«arxiv-2311.13461».optimalBanditValue_mem_Icc`,
  `Papers.«arxiv-2311.13461».bandit_reward_bounds`: admissibility, engaged-time strong
  progressivity, and value bounds $[k, K]$ for multi-armed diffusive bandits.
* `Papers.«arxiv-2311.13461».twoArmBandit_isMultiArmedBanditArms`,
  `Papers.«arxiv-2311.13461».joint_nonvacuity_bandit_witness`: canonical two-dimensional Wiener
  space realization and joint non-vacuity witness inhabiting the DMPS Karatzas regime
  $\Gamma < \alpha / 2$ and the mixed-allocation regime simultaneously.

## Source correspondence

* `BAND_MR.tex:595-622` (Theorem 3.1, `\label{THM:GITTINS-DOOBS}`,
  `\label{GITTINS-WRONSK-DOOBS}`): `thm_gittins_doobs`, `thm_gittins_doobs_exists`.
* `BAND_MR.tex:757-772` (Corollary 3.4, `\label{CG4}`, `\label{GITTINS-BM-2}`):
  `cor_drifted_bm_gittins`.
* `BAND_MR.tex:826-847` (Corollary 3.5, `\label{CG5}`, `\label{GITTINS-DMPS}`):
  `cor_dmps_gittins`.
* `BAND_MR.tex:905-954` (Theorem 4.1, `\label{OPTALOC}`, `\label{DIAGRA}`, `\label{FIGURE1}`):
  `thm_optimal_allocation`, `thm_regime_a_stochastic`, `thm_regime_c_stochastic`,
  `thm_risk_volatility_reversal_b1_stochastic`, `thm_risk_volatility_reversal_b2_stochastic`.
* `BAND_MR.tex:315-380` (Section 2 multi-armed bandit model):
  `constant_policy_isAdmissibleAllocationPolicy`, `bandit_reward_bounds`,
  `twoArmBandit_isMultiArmedBanditArms`, `joint_nonvacuity_bandit_witness`.
-/

public section

namespace Papers.arxiv_2311_13461

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Stochastic Doob measure-change Gittins index theorem -/

/-- Stochastic Gittins index under a Doob $h$-transform change of measure: for a strictly positive
Doob $\Gamma$-harmonic function $F$ whose modified drift $m(x) = \mu(x) + \sigma^2 (\ln F)'(x)$
satisfies the strict Karatzas drift-derivative condition, the stochastic `diffusionGittinsIndex`
of the modified diffusion coincides with `doobGittinsFormula` for any homogeneous boundary ODE
pair of $\mathcal{L}_{\alpha + \Gamma}$. -/
theorem thm_gittins_doobs {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {μ h F φ_sum η_sum : ℝ → ℝ}
    {σ Γ α α₀ b k K : ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (hσ : 0 < σ) (hΓ : 0 < Γ) (hμ : ContDiff ℝ 1 μ)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hF : IsPositiveDoobHarmonic σ μ Γ F)
    (hK : SatisfiesStrictKaratzasCondition (doobModifiedDrift σ μ F) α α₀ b)
    (hode_sum : SatisfiesHomogeneousBoundaryODE σ μ (α + Γ) φ_sum η_sum) :
    ∀ x, diffusionGittinsIndex ℱ W P (doobModifiedDrift σ μ F) σ α h x =
      doobGittinsFormula σ h φ_sum η_sum F x := by
  obtain ⟨φαΓ, ηαΓ, hode_mod, hidx⟩ := karatzas_gittins_analytic_exists hW hcW hσ
    (hF.contDiff_one_doobModifiedDrift hμ) hK.toKaratzasDriftCondition hadm
  intro x
  rw [hidx x]
  exact gittinsAnalyticFormula_eq_doobGittinsFormula hσ hΓ hadm.1 hμ.continuous hF
    hode_mod hode_sum h x

/-- Existential form of the stochastic Doob measure-change Gittins index theorem: constructs a
homogeneous boundary ODE pair $(\varphi_{\alpha + \Gamma}, \eta_{\alpha + \Gamma})$ of
$\mathcal{L}_{\alpha + \Gamma}$ directly from the modified diffusion's homogeneous solutions and
identifies `diffusionGittinsIndex` with `doobGittinsFormula`. -/
theorem thm_gittins_doobs_exists {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {μ h F : ℝ → ℝ}
    {σ Γ α α₀ b k K : ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (hσ : 0 < σ) (hΓ : 0 < Γ) (hμ : ContDiff ℝ 1 μ)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hF : IsPositiveDoobHarmonic σ μ Γ F)
    (hK : SatisfiesStrictKaratzasCondition (doobModifiedDrift σ μ F) α α₀ b) :
    ∃ φ_sum η_sum, SatisfiesHomogeneousBoundaryODE σ μ (α + Γ) φ_sum η_sum ∧
      ∀ x, diffusionGittinsIndex ℱ W P (doobModifiedDrift σ μ F) σ α h x =
        doobGittinsFormula σ h φ_sum η_sum F x := by
  obtain ⟨φαΓ, ηαΓ, hode_mod, -⟩ := karatzas_gittins_analytic_exists hW hcW hσ
    (hF.contDiff_one_doobModifiedDrift hμ) hK.toKaratzasDriftCondition hadm
  have hode_sum := satisfiesHomogeneousBoundaryODE_mul_doob hΓ hadm.1 hF hode_mod
  exact ⟨fun x ↦ F x * φαΓ x, fun x ↦ F x * ηαΓ x, hode_sum,
    thm_gittins_doobs hW hcW hσ hΓ hμ hadm hF hK hode_sum⟩

/-! ### 2. Stochastic Gittins indices for drifted Brownian motion and DMPS diffusions -/

/-- Closed-form stochastic Gittins index for drifted Brownian motion
$\mathrm{d}X_t = \mu_0\,\mathrm{d}t + \sigma\,\mathrm{d}W_t$ across all real drifts $\mu_0$ and
positive volatilities $\sigma > 0$. -/
theorem cor_drifted_bm_gittins {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {h : ℝ → ℝ} {α k K : ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (hadm : IsAdmissibleRewardStructure h α k K) (μ₀ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ x, diffusionGittinsIndex ℱ W P (fun _ ↦ μ₀) σ α h x =
      driftedBmGittinsFormula μ₀ σ α h x := by
  have hμ : ContDiff ℝ 1 (fun _ : ℝ ↦ μ₀) := contDiff_const
  have hK := driftedBm_satisfiesKaratzasDriftCondition μ₀ hadm.1
  have hode := driftedBm_satisfiesHomogeneousBoundaryODE μ₀ hσ hadm.1
  intro x
  rw [karatzas_gittins_analytic hW hcW hσ hμ hK hadm hode x]
  exact driftedBm_analytic_gittins_explicit hadm μ₀ hσ x

/-- Closed-form stochastic Gittins index for the non-Gaussian dynamic mean-preserving spread
(DMPS) diffusion $\mathrm{d}X_t = \sigma^2 A \tanh(A X_t)\,\mathrm{d}t + \sigma\,\mathrm{d}W_t$
when $0 < \Gamma < \alpha / 2$ and $\sigma > 0$. -/
theorem cor_dmps_gittins {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {h : ℝ → ℝ} {α k K Γ σ : ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
    (hadm : IsAdmissibleRewardStructure h α k K) (hΓ : 0 < Γ) (hσ : 0 < σ)
    (hΓα : Γ < α / 2) :
    ∀ x, diffusionGittinsIndex ℱ W P (dmpsDrift σ Γ) σ α h x =
      dmpsGittinsFormula σ α Γ h x := by
  have hmod := doobModifiedDrift_dmpsDoobF hσ hΓ
  have hF := dmps_isPositiveDoobHarmonic hσ hΓ
  have hK : SatisfiesStrictKaratzasCondition (doobModifiedDrift σ 0 (dmpsDoobF σ Γ)) α
      ((α - 2 * Γ) / 2) (α + 1) := by
    rw [hmod]
    exact dmps_satisfiesStrictKaratzasCondition hσ hΓ hΓα
  have hode_sum := dmpsSum_satisfiesHomogeneousBoundaryODE hσ hadm.1 hΓ
  have hzero : ContDiff ℝ 1 (0 : ℝ → ℝ) := contDiff_const
  have hdoob := thm_gittins_doobs hW hcW hσ hΓ hzero hadm hF hK hode_sum
  intro x
  rw [← hmod, hdoob x]
  exact doobGittinsFormula_dmps_eq hadm hΓ hσ x

/-! ### 3. Stochastic two-armed bandit threshold allocation and phase diagram -/

/-- Two-arm stochastic Gittins index family assigning the pure Brownian diffusion index to arm `0`
and the non-Gaussian DMPS diffusion index to arm `1`. -/
noncomputable def stochasticTwoArmGittinsIndex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (σ₁ σ₂ α Γ : ℝ) (h : ℝ → ℝ) (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then diffusionGittinsIndex ℱ (W 0) P 0 σ₁ α h x
  else diffusionGittinsIndex ℱ (W 1) P (dmpsDrift σ₂ Γ) σ₂ α h x

theorem stochasticTwoArmGittinsIndex_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (σ₁ σ₂ α Γ : ℝ) (h : ℝ → ℝ) :
    stochasticTwoArmGittinsIndex ℱ W P σ₁ σ₂ α Γ h = fun i x ↦
      if i = 0 then diffusionGittinsIndex ℱ (W 0) P 0 σ₁ α h x
      else diffusionGittinsIndex ℱ (W 1) P (dmpsDrift σ₂ Γ) σ₂ α h x := by rfl

@[simp, grind =]
theorem stochasticTwoArmGittinsIndex_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (σ₁ σ₂ α Γ : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    stochasticTwoArmGittinsIndex ℱ W P σ₁ σ₂ α Γ h 0 x =
      diffusionGittinsIndex ℱ (W 0) P 0 σ₁ α h x := by rfl

@[simp, grind =]
theorem stochasticTwoArmGittinsIndex_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : Fin 2 → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (σ₁ σ₂ α Γ : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    stochasticTwoArmGittinsIndex ℱ W P σ₁ σ₂ α Γ h 1 x =
      diffusionGittinsIndex ℱ (W 1) P (dmpsDrift σ₂ Γ) σ₂ α h x := by rfl

/-- Identification of `stochasticTwoArmGittinsIndex` with the closed-form analytic family
`twoArmGittinsIndex` whenever $0 < \Gamma < \alpha / 2$. -/
theorem stochasticTwoArmGittinsIndex_eq_twoArmGittinsIndex {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {h : ℝ → ℝ}
    {σ₁ σ₂ α Γ k K : ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hcW : ∀ j ω, Continuous (fun t ↦ W j t ω))
    (hΓ : 0 < Γ) (hΓα : Γ < α / 2) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hadm : IsAdmissibleRewardStructure h α k K) :
    stochasticTwoArmGittinsIndex ℱ W P σ₁ σ₂ α Γ h = twoArmGittinsIndex σ₁ σ₂ α Γ h := by
  ext i x
  fin_cases i
  · exact bm_diffusionGittinsIndex_eq (hW.coord_isFilteredPreBrownianReal 0) (hcW 0) hσ₁ hadm x
  · exact cor_dmps_gittins (hW.coord_isFilteredPreBrownianReal 1) (hcW 1) hadm hΓ hσ₂ hΓα x

private lemma greedy_zero_of_lt {idx : Fin 2 → ℝ → ℝ} {x : ℝ}
    (hlt : idx 1 x < idx 0 x) :
    IsGittinsGreedySelection idx (fun _ ↦ x) 0 ∧
      ¬ IsGittinsGreedySelection idx (fun _ ↦ x) 1 := by
  refine ⟨fun i ↦ ?_, fun h1 ↦ ?_⟩
  · fin_cases i
    · exact le_rfl
    · exact hlt.le
  · linarith [h1 0]

private lemma greedy_one_of_lt {idx : Fin 2 → ℝ → ℝ} {x : ℝ}
    (hlt : idx 0 x < idx 1 x) :
    IsGittinsGreedySelection idx (fun _ ↦ x) 1 ∧
      ¬ IsGittinsGreedySelection idx (fun _ ↦ x) 0 := by
  refine ⟨fun i ↦ ?_, fun h0 ↦ ?_⟩
  · fin_cases i
    · exact hlt.le
    · exact le_rfl
  · linarith [h0 1]

/-- Stochastic two-armed bandit threshold allocation theorem: in the mixed-allocation regime with
$0 < \Gamma < \alpha / 2$, there exist real thresholds $x_+, x_-$ such that the stochastic
`diffusionGittinsIndex` of the DMPS arm strictly exceeds that of the pure Brownian arm for all
$x > x_+$, while the reverse strict inequality holds for all $x < x_-$. -/
theorem thm_optimal_allocation {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {h : ℝ → ℝ} {σ₁ σ₂ α Γ k K : ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hcW : ∀ j ω, Continuous (fun t ↦ W j t ω))
    (hΓ : 0 < Γ) (hΓα : Γ < α / 2) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hreg : SatisfiesMixedAllocationRegime σ₁ σ₂ α Γ) :
    ∃ x_plus x_minus : ℝ,
      (∀ x > x_plus,
        diffusionGittinsIndex ℱ (W 0) P 0 σ₁ α h x <
          diffusionGittinsIndex ℱ (W 1) P (dmpsDrift σ₂ Γ) σ₂ α h x) ∧
      (∀ x < x_minus,
        diffusionGittinsIndex ℱ (W 1) P (dmpsDrift σ₂ Γ) σ₂ α h x <
          diffusionGittinsIndex ℱ (W 0) P 0 σ₁ α h x) := by
  have hbm := bm_diffusionGittinsIndex_eq (hW.coord_isFilteredPreBrownianReal 0) (hcW 0) hσ₁ hadm
  have hdmps := cor_dmps_gittins (hW.coord_isFilteredPreBrownianReal 1) (hcW 1) hadm hΓ hσ₂ hΓα
  obtain ⟨x_plus, x_minus, hpos, hneg⟩ := optimal_allocation_thresholds hΓ hσ₁ hσ₂ hadm hreg
  refine ⟨x_plus, x_minus, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hbm x, hdmps x]; exact hpos x hx
  · rw [hbm x, hdmps x]; exact hneg x hx

/-- Stochastic pure-Brownian dominance regime: when
$\frac{\sigma_2}{\sigma_1} \le \sqrt{1 + \frac{\Gamma}{\alpha}} - \sqrt{\frac{\Gamma}{\alpha}}$
and $0 < \Gamma < \alpha / 2$, the Brownian arm's stochastic `diffusionGittinsIndex` strictly
dominates the DMPS arm's index at every state $x \in \mathbb{R}$, making arm `0` the unique greedy
Gittins selection at equal-wealth states. -/
theorem thm_regime_a_stochastic {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {h : ℝ → ℝ} {σ₁ σ₂ α Γ k K : ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hcW : ∀ j ω, Continuous (fun t ↦ W j t ω))
    (hΓ : 0 < Γ) (hΓα : Γ < α / 2) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hbelow : σ₂ / σ₁ ≤ Real.sqrt (1 + Γ / α) - Real.sqrt (Γ / α)) (x : ℝ) :
    diffusionGittinsIndex ℱ (W 1) P (dmpsDrift σ₂ Γ) σ₂ α h x <
        diffusionGittinsIndex ℱ (W 0) P 0 σ₁ α h x ∧
      IsGittinsGreedySelection (stochasticTwoArmGittinsIndex ℱ W P σ₁ σ₂ α Γ h) (fun _ ↦ x) 0 ∧
      ¬ IsGittinsGreedySelection (stochasticTwoArmGittinsIndex ℱ W P σ₁ σ₂ α Γ h)
        (fun _ ↦ x) 1 := by
  have hbm := bm_diffusionGittinsIndex_eq (hW.coord_isFilteredPreBrownianReal 0) (hcW 0) hσ₁ hadm x
  have hdmps := cor_dmps_gittins (hW.coord_isFilteredPreBrownianReal 1) (hcW 1) hadm hΓ hσ₂ hΓα x
  have hlt : diffusionGittinsIndex ℱ (W 1) P (dmpsDrift σ₂ Γ) σ₂ α h x <
      diffusionGittinsIndex ℱ (W 0) P 0 σ₁ α h x := by
    rw [hbm, hdmps]
    exact bm_dominates_below_mixed_regime hΓ hσ₁ hσ₂ hadm hbelow x
  exact ⟨hlt, greedy_zero_of_lt (idx := stochasticTwoArmGittinsIndex ℱ W P σ₁ σ₂ α Γ h) hlt⟩

/-- Stochastic DMPS dominance regime: when
$\sqrt{1 + \frac{\Gamma}{\alpha}} + \sqrt{\frac{\Gamma}{\alpha}} \le \frac{\sigma_2}{\sigma_1}$
and $0 < \Gamma < \alpha / 2$, the DMPS arm's stochastic `diffusionGittinsIndex` strictly dominates
the Brownian arm's index at every state $x \in \mathbb{R}$, making arm `1` the unique greedy
Gittins selection at equal-wealth states. -/
theorem thm_regime_c_stochastic {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {h : ℝ → ℝ} {σ₁ σ₂ α Γ k K : ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hcW : ∀ j ω, Continuous (fun t ↦ W j t ω))
    (hΓ : 0 < Γ) (hΓα : Γ < α / 2) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (habove : Real.sqrt (1 + Γ / α) + Real.sqrt (Γ / α) ≤ σ₂ / σ₁) (x : ℝ) :
    diffusionGittinsIndex ℱ (W 0) P 0 σ₁ α h x <
        diffusionGittinsIndex ℱ (W 1) P (dmpsDrift σ₂ Γ) σ₂ α h x ∧
      IsGittinsGreedySelection (stochasticTwoArmGittinsIndex ℱ W P σ₁ σ₂ α Γ h) (fun _ ↦ x) 1 ∧
      ¬ IsGittinsGreedySelection (stochasticTwoArmGittinsIndex ℱ W P σ₁ σ₂ α Γ h)
        (fun _ ↦ x) 0 := by
  have hbm := bm_diffusionGittinsIndex_eq (hW.coord_isFilteredPreBrownianReal 0) (hcW 0) hσ₁ hadm x
  have hdmps := cor_dmps_gittins (hW.coord_isFilteredPreBrownianReal 1) (hcW 1) hadm hΓ hσ₂ hΓα x
  have hlt : diffusionGittinsIndex ℱ (W 0) P 0 σ₁ α h x <
      diffusionGittinsIndex ℱ (W 1) P (dmpsDrift σ₂ Γ) σ₂ α h x := by
    rw [hbm, hdmps]
    exact dmps_dominates_above_mixed_regime hΓ hσ₁ hσ₂ hadm habove x
  exact ⟨hlt, greedy_one_of_lt (idx := stochasticTwoArmGittinsIndex ℱ W P σ₁ σ₂ α Γ h) hlt⟩

/-- Stochastic risk-volatility reversal when the DMPS arm is less volatile ($\sigma_2 < \sigma_1$):
although a zero-spread Gaussian arm with volatility $\sigma_2$ has strictly smaller stochastic
Gittins index than arm `0` everywhere, turning on spread $0 < \Gamma < \alpha / 2$ inside the
mixed-allocation regime causes the DMPS arm to strictly dominate arm `0` for all states
$x \ge x_+$, making arm `1` the unique greedy Gittins selection. -/
theorem thm_risk_volatility_reversal_b1_stochastic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {h : ℝ → ℝ}
    {σ₁ σ₂ α Γ k K : ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hcW : ∀ j ω, Continuous (fun t ↦ W j t ω))
    (hΓ : 0 < Γ) (hΓα : Γ < α / 2) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hvol : σ₂ < σ₁)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hreg : SatisfiesMixedAllocationRegime σ₁ σ₂ α Γ) :
    (∀ x : ℝ,
      diffusionGittinsIndex ℱ (W 1) P 0 σ₂ α h x <
        diffusionGittinsIndex ℱ (W 0) P 0 σ₁ α h x) ∧
    (∀ x ≥ upperAllocationThreshold σ₁ σ₂ α Γ,
      diffusionGittinsIndex ℱ (W 0) P 0 σ₁ α h x <
        diffusionGittinsIndex ℱ (W 1) P (dmpsDrift σ₂ Γ) σ₂ α h x ∧
      IsGittinsGreedySelection (stochasticTwoArmGittinsIndex ℱ W P σ₁ σ₂ α Γ h) (fun _ ↦ x) 1 ∧
      ¬ IsGittinsGreedySelection (stochasticTwoArmGittinsIndex ℱ W P σ₁ σ₂ α Γ h)
        (fun _ ↦ x) 0) := by
  have hbm0 := bm_diffusionGittinsIndex_eq (hW.coord_isFilteredPreBrownianReal 0) (hcW 0) hσ₁ hadm
  have hbm1 := bm_diffusionGittinsIndex_eq (hW.coord_isFilteredPreBrownianReal 1) (hcW 1) hσ₂ hadm
  have hdmps := cor_dmps_gittins (hW.coord_isFilteredPreBrownianReal 1) (hcW 1) hadm hΓ hσ₂ hΓα
  have hrev := risk_volatility_reversal_b1 hΓ hσ₁ hσ₂ hvol hadm hreg
  have hst := stochasticTwoArmGittinsIndex_eq_twoArmGittinsIndex hW hcW hΓ hΓα hσ₁ hσ₂ hadm
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hbm0 x, hbm1 x, ← dmpsGittinsFormula_zero_spread hσ₂ hadm.1 h x]
    exact hrev.1 x
  · rw [hbm0 x, hdmps x, hst]
    exact hrev.2 x hx

/-- Stochastic risk-volatility reversal when the DMPS arm is more volatile ($\sigma_1 < \sigma_2$):
although a zero-spread Gaussian arm with volatility $\sigma_2$ strictly dominates arm `0`
everywhere, under spread $0 < \Gamma < \alpha / 2$ inside the mixed-allocation regime there exists
a lower wealth threshold $x_-$ below which the pure Brownian arm `0` strictly dominates the DMPS
arm `1` and becomes the unique greedy Gittins selection. -/
theorem thm_risk_volatility_reversal_b2_stochastic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin 2 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} {h : ℝ → ℝ}
    {σ₁ σ₂ α Γ k K : ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hcW : ∀ j ω, Continuous (fun t ↦ W j t ω))
    (hΓ : 0 < Γ) (hΓα : Γ < α / 2) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hvol : σ₁ < σ₂)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hreg : SatisfiesMixedAllocationRegime σ₁ σ₂ α Γ) :
    (∀ x : ℝ,
      diffusionGittinsIndex ℱ (W 0) P 0 σ₁ α h x <
        diffusionGittinsIndex ℱ (W 1) P 0 σ₂ α h x) ∧
    ∃ x_minus : ℝ, ∀ x < x_minus,
      diffusionGittinsIndex ℱ (W 1) P (dmpsDrift σ₂ Γ) σ₂ α h x <
        diffusionGittinsIndex ℱ (W 0) P 0 σ₁ α h x ∧
      IsGittinsGreedySelection (stochasticTwoArmGittinsIndex ℱ W P σ₁ σ₂ α Γ h) (fun _ ↦ x) 0 ∧
      ¬ IsGittinsGreedySelection (stochasticTwoArmGittinsIndex ℱ W P σ₁ σ₂ α Γ h)
        (fun _ ↦ x) 1 := by
  have hbm0 := bm_diffusionGittinsIndex_eq (hW.coord_isFilteredPreBrownianReal 0) (hcW 0) hσ₁ hadm
  have hbm1 := bm_diffusionGittinsIndex_eq (hW.coord_isFilteredPreBrownianReal 1) (hcW 1) hσ₂ hadm
  have hdmps := cor_dmps_gittins (hW.coord_isFilteredPreBrownianReal 1) (hcW 1) hadm hΓ hσ₂ hΓα
  obtain ⟨hdom0, x_minus, hrev⟩ := risk_volatility_reversal_b2 hΓ hσ₁ hσ₂ hvol hadm hreg
  have hst := stochasticTwoArmGittinsIndex_eq_twoArmGittinsIndex hW hcW hΓ hΓα hσ₁ hσ₂ hadm
  refine ⟨fun x ↦ ?_, x_minus, fun x hx ↦ ?_⟩
  · rw [hbm0 x, hbm1 x, ← dmpsGittinsFormula_zero_spread hσ₂ hadm.1 h x]
    exact hdom0 x
  · rw [hbm0 x, hdmps x, hst]
    exact hrev x hx

/-! ### 4. Admissible policies, engaged-time progressivity, and value bounds -/

/-- Every constant allocation policy engaging a fixed arm `j` is admissible. -/
theorem constant_policy_isAdmissibleAllocationPolicy {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N : ℕ} (ℱ : Filtration ℝ≥0 mΩ) (j : Fin N) :
    IsAdmissibleAllocationPolicy ℱ (fun _ _ ↦ j) :=
  isStronglyProgressive_const ℱ j

private lemma stronglyMeasurable_uncurry_of_isStronglyProgressive {Ω β : Type*}
    {mΩ : MeasurableSpace Ω} [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    {ℱ : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → β} (hu : IsStronglyProgressive ℱ u) :
    StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ u p.1 p.2) := by
  refine stronglyMeasurable_of_tendsto atTop (f := fun (n : ℕ) (p : ℝ≥0 × Ω) ↦ u (min p.1 n) p.2)
    (fun n ↦ ?_) ?_
  · have hcomp : (fun p : ℝ≥0 × Ω ↦ u (min p.1 n) p.2) =
        (fun q : Set.Iic (n : ℝ≥0) × Ω ↦ u q.1 q.2) ∘
          (fun p : ℝ≥0 × Ω ↦ (⟨min p.1 (n : ℝ≥0), min_le_right p.1 (n : ℝ≥0)⟩, p.2)) := rfl
    rw [hcomp]
    have hmap : @Measurable (ℝ≥0 × Ω) (Set.Iic (n : ℝ≥0) × Ω)
        (MeasurableSpace.prod inferInstance (ℱ n))
        (MeasurableSpace.prod inferInstance (ℱ n))
        (fun p ↦ (⟨min p.1 (n : ℝ≥0), min_le_right p.1 (n : ℝ≥0)⟩, p.2)) := by
      refine @Measurable.prodMk (ℝ≥0 × Ω) (MeasurableSpace.prod inferInstance (ℱ n))
        (Set.Iic (n : ℝ≥0)) Ω inferInstance (ℱ n) _ _ ?_
        (@measurable_snd ℝ≥0 Ω inferInstance (ℱ n))
      exact ((continuous_id.min continuous_const).measurable.comp
        (@measurable_fst ℝ≥0 Ω inferInstance (ℱ n))).subtype_mk
    exact ((hu n).comp_measurable hmap).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le n))
  · rw [tendsto_pi_nhds]
    intro ⟨t, ω⟩
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop n₀] with n hn
    have hle : t ≤ (n : ℝ≥0) := hn₀.trans (Nat.cast_le.mpr hn)
    simp [min_eq_left hle]

private lemma integrableOn_indicator_Ioc_of_policy {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → Fin N} (hA : IsAdmissibleAllocationPolicy ℱ A)
    (j : Fin N) (ω : Ω) (a b : ℝ) :
    IntegrableOn (fun s : ℝ ↦ if A s.toNNReal ω = j then (1 : ℝ) else 0) (Ioc a b) volume := by
  have hsm : StronglyMeasurable (fun s : ℝ ↦ if A s.toNNReal ω = j then (1 : ℝ) else 0) := by
    have h1 := (stronglyMeasurable_uncurry_of_isStronglyProgressive hA).comp_measurable
      (continuous_real_toNNReal.measurable.prodMk (measurable_const (a := ω)))
    exact (continuous_of_discreteTopology
      (f := fun i : Fin N ↦ if i = j then (1 : ℝ) else 0)).comp_stronglyMeasurable h1
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
    hsm.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  split_ifs <;> simp

/-- For every admissible allocation policy $A$, the cumulative engaged time accrued by any arm `j`
up to physical time $t$ never exceeds $t$. -/
theorem armEngagedTime_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → Fin N} (hA : IsAdmissibleAllocationPolicy ℱ A)
    (j : Fin N) (t : ℝ≥0) (ω : Ω) :
    armEngagedTime A j t ω ≤ t := by
  rw [armEngagedTime_apply, Real.toNNReal_le_iff_le_coe]
  have hint := integrableOn_indicator_Ioc_of_policy hA j ω 0 (t : ℝ)
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc (0 : ℝ) (t : ℝ)) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  calc
    ∫ s in Ioc (0 : ℝ) (t : ℝ), (if A s.toNNReal ω = j then (1 : ℝ) else 0)
        ≤ ∫ _ in Ioc (0 : ℝ) (t : ℝ), (1 : ℝ) :=
          setIntegral_mono_on hint hconst measurableSet_Ioc fun s _ ↦ by split_ifs <;> norm_num
    _ = (t : ℝ) := by
          simp [Measure.real, Real.volume_Ioc]

/-- For every admissible allocation policy $A$, the cumulative engaged time process
`armEngagedTime A j` is strongly progressively measurable with respect to `ℱ`. -/
theorem armEngagedTime_isStronglyProgressive {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → Fin N} (hA : IsAdmissibleAllocationPolicy ℱ A)
    (j : Fin N) :
    IsStronglyProgressive ℱ (armEngagedTime A j) := by
  have hadapt : StronglyAdapted ℱ (armEngagedTime A j) := by
    intro t
    have hcomp : armEngagedTime A j t = fun ω ↦ Real.toNNReal
        (∫ s in Ioc (0 : ℝ) (t : ℝ), if A (min s.toNNReal t) ω = j then (1 : ℝ) else 0) := by
      ext ω
      rw [armEngagedTime_apply]
      apply congrArg (fun r : ℝ ↦ (r.toNNReal : ℝ))
      refine setIntegral_congr_fun (measurableSet_Ioc (a := (0 : ℝ)) (b := (t : ℝ))) fun s hs ↦ ?_
      have hs_le : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      simp [min_eq_left hs_le]
    rw [hcomp]
    refine continuous_real_toNNReal.comp_stronglyMeasurable ?_
    have hmap : @Measurable (ℝ × Ω) (Set.Iic t × Ω)
        (MeasurableSpace.prod inferInstance (ℱ t))
        (MeasurableSpace.prod inferInstance (ℱ t))
        (fun p ↦ (⟨min p.1.toNNReal t, min_le_right p.1.toNNReal t⟩, p.2)) := by
      refine @Measurable.prodMk (ℝ × Ω) (MeasurableSpace.prod inferInstance (ℱ t))
        (Set.Iic t) Ω inferInstance (ℱ t) _ _ ?_
        (@measurable_snd ℝ Ω inferInstance (ℱ t))
      exact (((continuous_real_toNNReal.min continuous_const).measurable).comp
        (@measurable_fst ℝ Ω inferInstance (ℱ t))).subtype_mk
    have hA_prod : StronglyMeasurable[MeasurableSpace.prod inferInstance (ℱ t)]
        (fun p : ℝ × Ω ↦ if A (min p.1.toNNReal t) p.2 = j then (1 : ℝ) else 0) :=
      (continuous_of_discreteTopology
        (f := fun i : Fin N ↦ if i = j then (1 : ℝ) else 0)).comp_stronglyMeasurable
        ((hA t).comp_measurable hmap)
    exact @StronglyMeasurable.integral_prod_left ℝ Ω ℝ inferInstance (ℱ t)
      (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) _ _ _ _ hA_prod
  have hcont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ armEngagedTime A j t ω) := by
    intro ω
    have hlip : LipschitzWith 1 (fun t : ℝ≥0 ↦
        ∫ s in Ioc (0 : ℝ) (t : ℝ), if A s.toNNReal ω = j then (1 : ℝ) else 0) := by
      refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
      wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
      · rw [dist_comm, dist_comm t₁ t₂]; exact this t₂ t₁ (le_of_not_ge hle)
      have hsub :
          (∫ s in Ioc (0 : ℝ) (t₂ : ℝ), if A s.toNNReal ω = j then (1 : ℝ) else 0) -
          (∫ s in Ioc (0 : ℝ) (t₁ : ℝ), if A s.toNNReal ω = j then (1 : ℝ) else 0) =
          ∫ s in Ioc (t₁ : ℝ) (t₂ : ℝ), if A s.toNNReal ω = j then (1 : ℝ) else 0 := by
        have hunion : Ioc (0 : ℝ) (t₂ : ℝ) = Ioc (0 : ℝ) (t₁ : ℝ) ∪ Ioc (t₁ : ℝ) (t₂ : ℝ) :=
          (Ioc_union_Ioc_eq_Ioc t₁.coe_nonneg (NNReal.coe_le_coe.mpr hle)).symm
        rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (integrableOn_indicator_Ioc_of_policy hA j ω 0 t₁)
          (integrableOn_indicator_Ioc_of_policy hA j ω t₁ t₂)]
        ring
      have hnn : 0 ≤ ∫ s in Ioc (t₁ : ℝ) (t₂ : ℝ),
          if A s.toNNReal ω = j then (1 : ℝ) else 0 :=
        setIntegral_nonneg measurableSet_Ioc fun s _ ↦ by split_ifs <;> norm_num
      have hle_diff :
          (∫ s in Ioc (t₁ : ℝ) (t₂ : ℝ), if A s.toNNReal ω = j then (1 : ℝ) else 0) ≤
            (t₂ : ℝ) - (t₁ : ℝ) := by
        calc
          ∫ s in Ioc (t₁ : ℝ) (t₂ : ℝ), (if A s.toNNReal ω = j then (1 : ℝ) else 0)
              ≤ ∫ _ in Ioc (t₁ : ℝ) (t₂ : ℝ), (1 : ℝ) :=
                setIntegral_mono_on (integrableOn_indicator_Ioc_of_policy hA j ω t₁ t₂)
                  (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                  fun s _ ↦ by split_ifs <;> norm_num
          _ = (t₂ : ℝ) - (t₁ : ℝ) := by
                simp [Measure.real, Real.volume_Ioc, sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle)]
      rw [Real.dist_eq, abs_sub_comm, hsub, abs_of_nonneg hnn, NNReal.coe_one, one_mul,
        NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle))]
      exact hle_diff
    rw [armEngagedTime_def]
    exact continuous_real_toNNReal.comp hlip.continuous
  exact hadapt.isStronglyProgressive_of_continuous hcont

/-- The intermittent bandit state process $X^{(j)}_{\mathrm{engaged}(j, t)}$ is strongly
progressively measurable whenever the underlying arm process $X^{(j)}$ is strongly progressive and
the allocation policy $A$ is admissible. -/
theorem intermittentBanditState_isStronglyProgressive {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {X : Fin N → ℝ≥0 → Ω → ℝ} {A : ℝ≥0 → Ω → Fin N} {j : Fin N}
    (hX : IsStronglyProgressive ℱ (X j)) (hA : IsAdmissibleAllocationPolicy ℱ A) :
    IsStronglyProgressive ℱ (intermittentBanditState X A j) := by
  rw [intermittentBanditState_def]
  exact hX.comp (armEngagedTime_isStronglyProgressive hA j) (armEngagedTime_le hA j)

private lemma activeBanditState_isStronglyProgressive {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {N : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {X : Fin N → ℝ≥0 → Ω → ℝ} {A : ℝ≥0 → Ω → Fin N}
    (hX : ∀ j, IsStronglyProgressive ℱ (X j)) (hA : IsAdmissibleAllocationPolicy ℱ A) :
    IsStronglyProgressive ℱ (fun t ω ↦ intermittentBanditState X A (A t ω) t ω) := by
  have hsum : (fun t ω ↦ intermittentBanditState X A (A t ω) t ω) =
      fun t ω ↦ ∑ j : Fin N,
        (if A t ω = j then (1 : ℝ) else 0) * intermittentBanditState X A j t ω := by
    ext t ω
    simp
  rw [hsum]
  refine IsStronglyProgressive.finsetSum fun j _ ↦ ?_
  have hind : IsStronglyProgressive ℱ (fun t ω ↦ if A t ω = j then (1 : ℝ) else 0) :=
    fun t ↦ (continuous_of_discreteTopology
      (f := fun i : Fin N ↦ if i = j then (1 : ℝ) else 0)).comp_stronglyMeasurable (hA t)
  exact hind.mul (intermittentBanditState_isStronglyProgressive (hX j) hA)

private lemma integral_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-α * s) = 1 / α := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr hα) (0 : ℝ)
  simpa [neg_div, neg_neg, one_div] using h

/-- For every admissible reward structure $(h, \alpha, k, K)$, every family of strongly progressive
bandit arms, and every admissible allocation policy $A$, the expected discounted cumulative reward
lies strictly inside the open interval $(k, K)$. -/
theorem expectedCumulativeReward_mem_Ioo {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℝ → ℝ} {α k K : ℝ} {X : Fin N → ℝ≥0 → Ω → ℝ} {A : ℝ≥0 → Ω → Fin N}
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hX : ∀ j, IsStronglyProgressive ℱ (X j)) (hA : IsAdmissibleAllocationPolicy ℱ A) :
    expectedCumulativeReward P α h X A ∈ Ioo k K := by
  have hα : 0 < α := hadm.1
  have hact := stronglyMeasurable_uncurry_of_isStronglyProgressive
    (activeBanditState_isStronglyProgressive hX hA)
  let F : ℝ × Ω → ℝ := fun p ↦
    Real.exp (-α * p.1) * h (intermittentBanditState X A (A p.1.toNNReal p.2) p.1.toNNReal p.2)
  have hF_sm : StronglyMeasurable F := by
    have h1 : StronglyMeasurable (fun p : ℝ × Ω ↦ Real.exp (-α * p.1)) :=
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).stronglyMeasurable.comp_measurable measurable_fst
    have h2 : StronglyMeasurable (fun p : ℝ × Ω ↦
        h (intermittentBanditState X A (A p.1.toNNReal p.2) p.1.toNNReal p.2)) :=
      hadm.continuous.comp_stronglyMeasurable
        (hact.comp_measurable
          ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
    exact h1.mul h2
  have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-α * s)) (Ioi (0 : ℝ)) volume := by
    simpa [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) (0 : ℝ)
  have hF_int : ∀ ω, IntegrableOn (fun s ↦ F (s, ω)) (Ioi (0 : ℝ)) volume := by
    intro ω
    refine (hexp_int.const_mul (max |α * k| |α * K|)).mono'
      (hF_sm.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hadm.abs_le _) (Real.exp_pos _).le
  have hpath : ∀ ω, ∫ s in Ioi (0 : ℝ), F (s, ω) ∈ Ioo k K := by
    intro ω
    have hlow_int : ∫ s in Ioi (0 : ℝ), Real.exp (-α * s) * (α * k) = k := by
      rw [integral_mul_const, integral_exp_neg_mul_Ioi hα, one_div_mul_eq_div,
        mul_div_cancel_left₀ k hα.ne']
    have hhigh_int : ∫ s in Ioi (0 : ℝ), Real.exp (-α * s) * (α * K) = K := by
      rw [integral_mul_const, integral_exp_neg_mul_Ioi hα, one_div_mul_eq_div,
        mul_div_cancel_left₀ K hα.ne']
    constructor
    · rw [← sub_pos, ← hlow_int, ← integral_sub (hF_int ω) (hexp_int.mul_const (α * k))]
      have hpos : ∀ s : ℝ, 0 < F (s, ω) - Real.exp (-α * s) * (α * k) := fun s ↦ by
        dsimp only [F]
        rw [← mul_sub]
        exact mul_pos (Real.exp_pos _) (sub_pos.mpr (hadm.lt_of_mem _).1)
      refine (setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun s ↦ (hpos s).le)
        ((hF_int ω).sub (hexp_int.mul_const (α * k)))).mpr ?_
      have hsupp : Function.support (fun s ↦ F (s, ω) - Real.exp (-α * s) * (α * k)) ∩
          Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext s; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hpos s).ne', h⟩⟩
      rw [hsupp, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · rw [← sub_pos, ← hhigh_int, ← integral_sub (hexp_int.mul_const (α * K)) (hF_int ω)]
      have hpos : ∀ s : ℝ, 0 < Real.exp (-α * s) * (α * K) - F (s, ω) := fun s ↦ by
        dsimp only [F]
        rw [← mul_sub]
        exact mul_pos (Real.exp_pos _) (sub_pos.mpr (hadm.lt_of_mem _).2)
      refine (setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun s ↦ (hpos s).le)
        ((hexp_int.mul_const (α * K)).sub (hF_int ω))).mpr ?_
      have hsupp : Function.support (fun s ↦ Real.exp (-α * s) * (α * K) - F (s, ω)) ∩
          Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext s; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hpos s).ne', h⟩⟩
      rw [hsupp, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
  have houter_sm : StronglyMeasurable (fun ω ↦ ∫ s in Ioi (0 : ℝ), F (s, ω)) :=
    hF_sm.integral_prod_left
  have houter_int : Integrable (fun ω ↦ ∫ s in Ioi (0 : ℝ), F (s, ω)) P := by
    refine (integrable_const (max |k| |K|)).mono' houter_sm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, _root_.abs_le]
    have hω := hpath ω
    exact ⟨by linarith [neg_abs_le k, le_max_left |k| |K|, hω.1],
      by linarith [le_abs_self K, le_max_right |k| |K|, hω.2]⟩
  rw [expectedCumulativeReward_apply]
  constructor
  · rw [← sub_pos, show (∫ ω, (∫ s in Ioi (0 : ℝ), F (s, ω)) ∂P) - k =
        ∫ ω, ((∫ s in Ioi (0 : ℝ), F (s, ω)) - k) ∂P by
          rw [integral_sub houter_int (integrable_const k)]; simp]
    refine (integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ (sub_pos.mpr (hpath ω).1).le)
      (houter_int.sub (integrable_const k))).mpr ?_
    have hsupp : Function.support (fun ω ↦ (∫ s in Ioi (0 : ℝ), F (s, ω)) - k) = univ := by
      ext ω; simp [(sub_pos.mpr (hpath ω).1).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one
  · rw [← sub_pos, show K - (∫ ω, (∫ s in Ioi (0 : ℝ), F (s, ω)) ∂P) =
        ∫ ω, (K - (∫ s in Ioi (0 : ℝ), F (s, ω))) ∂P by
          rw [integral_sub (integrable_const K) houter_int]; simp]
    refine (integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ (sub_pos.mpr (hpath ω).2).le)
      ((integrable_const K).sub houter_int)).mpr ?_
    have hsupp : Function.support (fun ω ↦ K - (∫ s in Ioi (0 : ℝ), F (s, ω))) = univ := by
      ext ω; simp [(sub_pos.mpr (hpath ω).2).ne']
    rw [hsupp, measure_univ]
    exact zero_lt_one

/-- For every admissible reward structure $(h, \alpha, k, K)$, every family of strongly progressive
bandit arms, and every admissible allocation policy $A$, the expected discounted cumulative reward
lies in $[k, K]$. -/
theorem expectedCumulativeReward_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℝ → ℝ} {α k K : ℝ} {X : Fin N → ℝ≥0 → Ω → ℝ} {A : ℝ≥0 → Ω → Fin N}
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hX : ∀ j, IsStronglyProgressive ℱ (X j)) (hA : IsAdmissibleAllocationPolicy ℱ A) :
    expectedCumulativeReward P α h X A ∈ Icc k K :=
  Ioo_subset_Icc_self (expectedCumulativeReward_mem_Ioo hadm hX hA)

/-- For any positive number of strongly progressive bandit arms and any admissible reward structure
$(h, \alpha, k, K)$, the optimal multi-armed bandit value lies in $(k, K]$. -/
theorem optimalBanditValue_mem_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N)
    {h : ℝ → ℝ} {α k K : ℝ} {X : Fin N → ℝ≥0 → Ω → ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hX : ∀ j, IsStronglyProgressive ℱ (X j)) :
    optimalBanditValue ℱ P α h X ∈ Ioc k K := by
  let S := expectedCumulativeReward P α h X '' {A | IsAdmissibleAllocationPolicy ℱ A}
  let A₀ : ℝ≥0 → Ω → Fin N := fun _ _ ↦ ⟨0, hN⟩
  have hA0 : IsAdmissibleAllocationPolicy ℱ A₀ :=
    constant_policy_isAdmissibleAllocationPolicy ℱ ⟨0, hN⟩
  have hmem : expectedCumulativeReward P α h X A₀ ∈ S := ⟨A₀, hA0, rfl⟩
  have hne : S.Nonempty := ⟨_, hmem⟩
  have hbdd : BddAbove S := ⟨K, by
    rintro _ ⟨A, hA, rfl⟩
    exact (expectedCumulativeReward_mem_Icc hadm hX hA).2⟩
  rw [optimalBanditValue_def]
  refine ⟨?_, csSup_le hne fun _ ⟨A, hA, hr⟩ ↦
    hr ▸ (expectedCumulativeReward_mem_Icc hadm hX hA).2⟩
  exact lt_of_lt_of_le (expectedCumulativeReward_mem_Ioo hadm hX hA0).1 (le_csSup hbdd hmem)

/-- For any positive number of strongly progressive bandit arms and any admissible reward structure
$(h, \alpha, k, K)$, the optimal multi-armed bandit value lies in $[k, K]$. -/
theorem optimalBanditValue_mem_Icc {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N)
    {h : ℝ → ℝ} {α k K : ℝ} {X : Fin N → ℝ≥0 → Ω → ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hX : ∀ j, IsStronglyProgressive ℱ (X j)) :
    optimalBanditValue ℱ P α h X ∈ Icc k K :=
  Ioc_subset_Icc_self (optimalBanditValue_mem_Ioc hN hadm hX)

/-- Value bounds for any multi-armed diffusive bandit system: every admissible allocation policy
achieves expected cumulative reward in $(k, K)$, and the optimal bandit value lies in $(k, K]$. -/
theorem bandit_reward_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin N → ℝ≥0 → Ω → ℝ}
    {μ σ : Fin N → ℝ → ℝ} {X : Fin N → ℝ≥0 → Ω → ℝ} {h : ℝ → ℝ} {α k K : ℝ}
    (hN : 0 < N) (harms : IsMultiArmedBanditArms ℱ P W μ σ X)
    (hadm : IsAdmissibleRewardStructure h α k K) :
    (∀ A, IsAdmissibleAllocationPolicy ℱ A → expectedCumulativeReward P α h X A ∈ Ioo k K) ∧
      optimalBanditValue ℱ P α h X ∈ Ioc k K := by
  have : IsProbabilityMeasure P := harms.1.isProbabilityMeasure
  have hX : ∀ j, IsStronglyProgressive ℱ (X j) :=
    fun j ↦ (harms.2.2.2.1 j).isStronglyPredictable_X.isStronglyProgressive
  exact ⟨fun A hA ↦ expectedCumulativeReward_mem_Ioo hadm hX hA,
    optimalBanditValue_mem_Ioc hN hadm hX⟩

/-! ### 5. Canonical two-armed bandit realization and joint non-vacuity witness -/

private lemma lipschitzWith_dmpsDrift {σ Γ : ℝ} (hσ : 0 < σ) (hΓ : 0 < Γ) :
    LipschitzWith (Real.toNNReal (2 * Γ)) (dmpsDrift σ Γ) := by
  have hcd : ContDiff ℝ 1 (dmpsDrift σ Γ) := by
    rw [← doobModifiedDrift_dmpsDoobF hσ hΓ]
    exact (dmps_isPositiveDoobHarmonic hσ hΓ).contDiff_one_doobModifiedDrift contDiff_const
  refine lipschitzWith_of_nnNorm_deriv_le (hcd.differentiable one_ne_zero) fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * Γ), deriv_dmpsDrift hσ hΓ x]
  have hc_pos : 0 < ((Real.cosh (dmpsRateA σ Γ * x)) ^ 2)⁻¹ :=
    inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos _))
  have hc_le : ((Real.cosh (dmpsRateA σ Γ * x)) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh _))
  rw [abs_of_pos (mul_pos (by positivity) hc_pos)]
  exact mul_le_of_le_one_right (by positivity) hc_le

/-- Canonical realization of the two-armed diffusive bandit consisting of a pure Brownian arm
with volatility $\sigma_1$ and a non-Gaussian DMPS arm with volatility $\sigma_2$ and spread
parameter $\Gamma$, driven by any continuous two-dimensional filtered Brownian motion. -/
theorem twoArmBandit_isMultiArmedBanditArms {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : Fin 2 → ℝ≥0 → Ω → ℝ}
    {σ₁ σ₂ Γ : ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ j ω, Continuous (fun t ↦ W j t ω))
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hΓ : 0 < Γ) :
    IsMultiArmedBanditArms ℱ P W
      (fun j ↦ if j = 0 then (0 : ℝ → ℝ) else dmpsDrift σ₂ Γ)
      (fun j _ ↦ if j = 0 then σ₁ else σ₂)
      (fun j ↦ if j = 0 then diffusionArmProcess 0 σ₁ (W 0) 0
        else diffusionArmProcess (dmpsDrift σ₂ Γ) σ₂ (W 1) 0) := by
  refine ⟨hW, hcW, fun j ↦ ?_, fun j ↦ ?_, fun j ω ↦ ?_⟩
  · fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, isDiffusiveArmCoeff_iff]
      refine ⟨contDiff_const, contDiff_const, fun _ ↦ hσ₁, ?_⟩
      rw [show deriv (fun _ : ℝ ↦ σ₁) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ σ₁]
      exact Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      rw [← doobModifiedDrift_dmpsDoobF hσ₂ hΓ]
      exact (dmps_isPositiveDoobHarmonic hσ₂ hΓ).isDiffusiveArmCoeff hσ₂ contDiff_const
  · fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte]
      exact isItoProcess_diffusionArmProcess (LipschitzWith.const 0) σ₁ 0
        (hW.coord_isFilteredPreBrownianReal 0) (hcW 0)
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      exact isItoProcess_diffusionArmProcess (lipschitzWith_dmpsDrift hσ₂ hΓ) σ₂ 0
        (hW.coord_isFilteredPreBrownianReal 1) (hcW 1)
  · fin_cases j <;> simp

/-- Joint non-vacuity witness on canonical two-dimensional Wiener space
`Fin 2 → ℕ → C(unitInterval, ℝ)`: at $\sigma_1 = \sigma_2 = 1$, $\alpha = 1$, $\Gamma = 1/4$, and
reward `tanhReward 1 0 1`, the DMPS Karatzas condition $\Gamma < \alpha / 2$, the mixed-allocation
regime, the multi-armed diffusive bandit axioms, strict positivity of the optimal bandit value,
closed-form stochastic Gittins index identifications, and both two-armed allocation thresholds all
hold simultaneously. -/
theorem joint_nonvacuity_bandit_witness :
    Nontrivial (Fin 2 → ℕ → C(unitInterval, ℝ)) ∧
      IsAdmissibleRewardStructure (tanhReward 1 0 1) 1 0 1 ∧
      (0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < (1 : ℝ) / 2) ∧
      SatisfiesMixedAllocationRegime 1 1 1 (1 / 4) ∧
      ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 2 → ℕ → C(unitInterval, ℝ))))
        (X : Fin 2 → ℝ≥0 → (Fin 2 → ℕ → C(unitInterval, ℝ)) → ℝ),
        IsMultiArmedBanditArms ℱ (piGluedWienerMeasure (Fin 2)) (piGluedWienerProcess (Fin 2))
          (fun j ↦ if j = 0 then (0 : ℝ → ℝ) else dmpsDrift 1 (1 / 4))
          (fun _ _ ↦ (1 : ℝ)) X ∧
        optimalBanditValue ℱ (piGluedWienerMeasure (Fin 2)) 1 (tanhReward 1 0 1) X ∈ Ioc 0 1 ∧
        (∀ x,
          diffusionGittinsIndex ℱ (piGluedWienerProcess (Fin 2) 0)
            (piGluedWienerMeasure (Fin 2)) 0 1 1 (tanhReward 1 0 1) x =
            bmGittinsFormula 1 1 (tanhReward 1 0 1) x) ∧
        (∀ x,
          diffusionGittinsIndex ℱ (piGluedWienerProcess (Fin 2) 1)
            (piGluedWienerMeasure (Fin 2)) (dmpsDrift 1 (1 / 4)) 1 1 (tanhReward 1 0 1) x =
            dmpsGittinsFormula 1 1 (1 / 4) (tanhReward 1 0 1) x) ∧
        ∃ x_plus x_minus : ℝ,
          (∀ x > x_plus,
            diffusionGittinsIndex ℱ (piGluedWienerProcess (Fin 2) 0)
              (piGluedWienerMeasure (Fin 2)) 0 1 1 (tanhReward 1 0 1) x <
            diffusionGittinsIndex ℱ (piGluedWienerProcess (Fin 2) 1)
              (piGluedWienerMeasure (Fin 2)) (dmpsDrift 1 (1 / 4)) 1 1 (tanhReward 1 0 1) x) ∧
          (∀ x < x_minus,
            diffusionGittinsIndex ℱ (piGluedWienerProcess (Fin 2) 1)
              (piGluedWienerMeasure (Fin 2)) (dmpsDrift 1 (1 / 4)) 1 1 (tanhReward 1 0 1) x <
            diffusionGittinsIndex ℱ (piGluedWienerProcess (Fin 2) 0)
              (piGluedWienerMeasure (Fin 2)) 0 1 1 (tanhReward 1 0 1) x) := by
  have hadm : IsAdmissibleRewardStructure (tanhReward 1 0 1) 1 0 1 :=
    isAdmissibleRewardStructure_tanhReward zero_lt_one zero_lt_one
  have hΓ : (0 : ℝ) < 1 / 4 := by norm_num
  have hΓα : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hreg : SatisfiesMixedAllocationRegime 1 1 1 (1 / 4) := by
    rw [satisfiesMixedAllocationRegime_iff]
    have h14 : Real.sqrt ((1 / 4 : ℝ) / 1) = 1 / 2 := by
      rw [div_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h54_gt : (1 / 2 : ℝ) < Real.sqrt (1 + (1 / 4 : ℝ) / 1) := by
      rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h54_lt : Real.sqrt (1 + (1 / 4 : ℝ) / 1) < 3 / 2 := by
      rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [h14, div_one]
    exact ⟨by linarith, by linarith⟩
  have hW := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hcW : ∀ (j : Fin 2) ω, Continuous (fun t ↦ piGluedWienerProcess (Fin 2) j t ω) :=
    fun j ω ↦ continuous_gluedWienerProcess (ω j)
  have harms0 := twoArmBandit_isMultiArmedBanditArms hW hcW zero_lt_one zero_lt_one hΓ
  have hσ_eq : (fun (j : Fin 2) (_ : ℝ) ↦ if j = 0 then (1 : ℝ) else 1) = fun _ _ ↦ (1 : ℝ) := by
    ext j x; simp
  rw [hσ_eq] at harms0
  have hbounds := bandit_reward_bounds (by norm_num : 0 < 2) harms0 hadm
  exact ⟨inferInstance, hadm, ⟨hΓ, hΓα⟩, hreg, _, _, harms0, hbounds.2,
    bm_diffusionGittinsIndex_eq (hW.coord_isFilteredPreBrownianReal 0) (hcW 0) zero_lt_one hadm,
    cor_dmps_gittins (hW.coord_isFilteredPreBrownianReal 1) (hcW 1) hadm hΓ zero_lt_one hΓα,
    thm_optimal_allocation hW hcW hΓ hΓα zero_lt_one zero_lt_one hadm hreg⟩

end Papers.arxiv_2311_13461
