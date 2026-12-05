module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Levi, Alon Beck, Yohai Bar-Sinai,
   "Grokking in Linear Estimators -- A Solvable Model that Groks without Understanding",
   arXiv:2310.16441 (v1), https://arxiv.org/abs/2310.16441. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric
import TauCeti.Probability.Distributions.MarchenkoPastur.Basic
import TauCeti.Probability.Distributions.Semicircle.Moments

/-!
# Marchenko-Pastur Loss Dynamics and Hypergeometric Closed Form

This module formalizes the Marchenko-Pastur expected training and generalization loss curves
for single-output linear estimators (`mpTrainLoss`, `mpGenLoss`), their bulk-density and
zero-eigenvalue point-mass decompositions, late-time limits in the underparameterized (`λ ≤ 1`)
and overparameterized (`λ > 1`) regimes, the differential identity `d L_gen / dt = -4 η₀ L_tr`,
and the closed-form regularized confluent hypergeometric representation of the training loss
using Mathlib's canonical `Complex.regularizedHGFun 0 {(2 : ℂ)}`.

## Main declarations

- `mpTrainLoss`, `mpGenLoss`: expected training and generalization losses under
  `ProbabilityTheory.marchenkoPasturMeasure lam`.
- `mpDensity_formula_eq`, `mpTrainLoss_zero`, `mpGenLoss_zero`,
  `mpTrainLoss_eq_integral_density`, `mpGenLoss_eq_pointMass_add_integral_density`,
  `hasDerivAt_mpGenLoss`: Marchenko-Pastur density formula, initial values, bulk decompositions,
  and the differential relation `d L_gen / dt = -4 η₀ L_tr`.
- `tendsto_mpTrainLoss_atTop`, `tendsto_mpGenLoss_atTop`, `tendsto_mpGenLoss_atTop_of_le_one`,
  `tendsto_mpGenLoss_atTop_of_one_lt`: late-time limits `0` vs. `max 0 (1 - lam⁻¹)`.
- `regularizedHGFun_zero_two_ofReal_re_eq_tsum`, `regularizedHGFun_zero_two_ofReal_im`,
  `mpTrainLoss_eq_exp_mul_regularizedHGFun`: power-series identification and closed-form
  training loss identity in terms of Mathlib's `Complex.regularizedHGFun 0 {(2 : ℂ)}`.

## Source correspondence

- `arXiv:2310.16441v1`, Section 3.1.1 (`\label{sec:simplified}`, Eqs. `\ref{eq:MPD}`,
  `\ref{eq:train_loss_anal}`, `(390)`) and Appendix B (`\label{sec:app_grokking_time_difference}`,
  Eqs. `(697)`, `\ref{eq:app_lgen_ltrain}`).

## Formalization notes

- Lines 392 and 699 write `_0\tilde{F}_1(a; z) = _0F_1(a; z) Γ(a)` instead of
  `_0F_1(a; z) / Γ(a)`; at the only parameter `a = 2` used in the paper, `Γ(2) = 1`, so
  `Complex.regularizedHGFun 0 {(2 : ℂ)}` and Eq. `(390)` are unaffected.
-/

public section

namespace Papers.arxiv_2310_16441

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

section MarchenkoPasturLosses

/-- Expected training loss `L_tr(η₀, λ, t) = E_{ν ~ MP(λ)}[ν exp(-4 η₀ ν t)]`. -/
noncomputable def mpTrainLoss (η₀ lam t : ℝ) : ℝ :=
  ∫ ν, ν * Real.exp (-4 * η₀ * ν * t) ∂ProbabilityTheory.marchenkoPasturMeasure lam

/-- Definitional unfolding of `mpTrainLoss`. -/
theorem mpTrainLoss_def (η₀ lam t : ℝ) :
    mpTrainLoss η₀ lam t =
      ∫ ν, ν * Real.exp (-4 * η₀ * ν * t) ∂ProbabilityTheory.marchenkoPasturMeasure lam := by
  unfold mpTrainLoss
  rfl

/-- Expected generalization loss `L_gen(η₀, λ, t) = E_{ν ~ MP(λ)}[exp(-4 η₀ ν t)]`. -/
noncomputable def mpGenLoss (η₀ lam t : ℝ) : ℝ :=
  ∫ ν, Real.exp (-4 * η₀ * ν * t) ∂ProbabilityTheory.marchenkoPasturMeasure lam

/-- Definitional unfolding of `mpGenLoss`. -/
theorem mpGenLoss_def (η₀ lam t : ℝ) :
    mpGenLoss η₀ lam t =
      ∫ ν, Real.exp (-4 * η₀ * ν * t) ∂ProbabilityTheory.marchenkoPasturMeasure lam := by
  unfold mpGenLoss
  rfl

/-- On `(λ_-, λ_+)`, `ProbabilityTheory.marchenkoPasturDensity` matches the paper's density formula
`√((λ_+ - ν)(ν - λ_-)) / (2 π λ ν)` (`Eq. \ref{eq:MPD}`), with zero-atom mass `(1 - λ⁻¹)^+`. -/
theorem mpDensity_formula_eq {lam ν : ℝ} (hlam : 0 < lam)
    (hν : ν ∈ Ioo ((1 - Real.sqrt lam) ^ 2) ((1 + Real.sqrt lam) ^ 2)) :
    ProbabilityTheory.marchenkoPasturDensity lam ν =
      Real.sqrt (((1 + Real.sqrt lam) ^ 2 - ν) * (ν - (1 - Real.sqrt lam) ^ 2)) /
        (2 * Real.pi * lam * ν) ∧
      (ProbabilityTheory.marchenkoPasturMeasure lam).real {0} = max 0 (1 - lam⁻¹) := by
  have hmem : ν ∈ Ioo (ProbabilityTheory.marchenkoPasturLowerEdge lam)
      (ProbabilityTheory.marchenkoPasturUpperEdge lam) := by
    simpa [ProbabilityTheory.marchenkoPasturLowerEdge_def,
      ProbabilityTheory.marchenkoPasturUpperEdge_def] using hν
  refine ⟨?_, ProbabilityTheory.marchenkoPasturMeasure_real_singleton_zero hlam⟩
  rw [ProbabilityTheory.marchenkoPasturDensity_of_mem_Ioo hlam hmem,
    ProbabilityTheory.marchenkoPasturLowerEdge_def,
    ProbabilityTheory.marchenkoPasturUpperEdge_def, mul_comm (ν - (1 - Real.sqrt lam) ^ 2)]

/-- At `t = 0`, the Marchenko-Pastur expected training loss equals `1` for every `0 ≤ lam`. -/
theorem mpTrainLoss_zero (η₀ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    mpTrainLoss η₀ lam 0 = 1 := by
  simp only [mpTrainLoss_def, mul_zero, Real.exp_zero, mul_one]
  exact ProbabilityTheory.integral_id_marchenkoPasturMeasure hlam

/-- At `t = 0`, the Marchenko-Pastur expected generalization loss equals `1` for `0 ≤ lam`. -/
theorem mpGenLoss_zero (η₀ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    mpGenLoss η₀ lam 0 = 1 := by
  have : IsProbabilityMeasure (ProbabilityTheory.marchenkoPasturMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hlam
  simp [mpGenLoss_def]

private lemma integrable_mul_marchenkoPasturDensity (lam : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun ν ↦ ProbabilityTheory.marchenkoPasturDensity lam ν * g ν) volume := by
  let a := ProbabilityTheory.marchenkoPasturLowerEdge lam
  let b := ProbabilityTheory.marchenkoPasturUpperEdge lam
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine ((ProbabilityTheory.integrable_marchenkoPasturDensity lam).const_mul (max M 0)).mono'
    ((ProbabilityTheory.measurable_marchenkoPasturDensity lam).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (ae_of_all _ fun ν ↦ ?_)
  by_cases hν : ν ∈ Ioo a b
  · rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (ProbabilityTheory.marchenkoPasturDensity_nonneg lam ν), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM ν (Ioo_subset_Icc_self hν)).trans (le_max_left M 0))
      (ProbabilityTheory.marchenkoPasturDensity_nonneg lam ν)
  · simp [ProbabilityTheory.marchenkoPasturDensity_of_notMem_Ioo hν]

private lemma integral_marchenkoPasturMeasure_of_pos {lam : ℝ} (hlam : 0 < lam)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ ν, g ν ∂ProbabilityTheory.marchenkoPasturMeasure lam =
      max 0 (1 - lam⁻¹) * g 0 + ∫ ν, g ν * ProbabilityTheory.marchenkoPasturDensity lam ν := by
  let μ₁ : Measure ℝ := ENNReal.ofReal (max 0 (1 - lam⁻¹)) • Measure.dirac 0
  let μ₂ : Measure ℝ :=
    volume.withDensity (fun x ↦ ↑(Real.toNNReal (ProbabilityTheory.marchenkoPasturDensity lam x)))
  have hmeas_nn :
      Measurable (fun x ↦ Real.toNNReal (ProbabilityTheory.marchenkoPasturDensity lam x)) :=
    (ProbabilityTheory.measurable_marchenkoPasturDensity lam).real_toNNReal
  have hint₁ : Integrable g μ₁ :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_lt_top.ne
  have hint₂ : Integrable g μ₂ := by
    rw [integrable_withDensity_iff hmeas_nn.coe_nnreal_ennreal
      (ae_of_all _ fun _ ↦ ENNReal.coe_lt_top)]
    refine (integrable_mul_marchenkoPasturDensity lam hg).congr (ae_of_all _ fun ν ↦ ?_)
    dsimp only
    rw [ENNReal.coe_toReal,
      Real.coe_toNNReal _ (ProbabilityTheory.marchenkoPasturDensity_nonneg lam ν), mul_comm]
  have hmp : ProbabilityTheory.marchenkoPasturMeasure lam = μ₁ + μ₂ := by
    rw [ProbabilityTheory.marchenkoPasturMeasure_of_pos hlam]
    congr 2
  rw [hmp, integral_add_measure hint₁ hint₂]
  congr 1
  · simp only [μ₁, integral_smul_measure, integral_dirac, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (le_max_left 0 _)]
  · dsimp only [μ₂]
    rw [integral_withDensity_eq_integral_smul hmeas_nn g]
    refine integral_congr_ae (ae_of_all _ fun ν ↦ ?_)
    dsimp only
    rw [NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (ProbabilityTheory.marchenkoPasturDensity_nonneg lam ν), mul_comm]

/-- For `0 < lam`, `mpTrainLoss η₀ lam t` reduces to the continuous bulk integral against
`ProbabilityTheory.marchenkoPasturDensity lam` because the zero-eigenvalue atom carries weight
`ν = 0`. -/
theorem mpTrainLoss_eq_integral_density (η₀ : ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    mpTrainLoss η₀ lam t =
      ∫ ν, ν * Real.exp (-4 * η₀ * ν * t) * ProbabilityTheory.marchenkoPasturDensity lam ν := by
  rw [mpTrainLoss_def, integral_marchenkoPasturMeasure_of_pos hlam (by fun_prop)]
  simp

/-- For `0 < lam`, `mpGenLoss η₀ lam t` decomposes into the zero-eigenvalue plateau
`max 0 (1 - lam⁻¹)` plus the continuous bulk integral against
`ProbabilityTheory.marchenkoPasturDensity lam`. -/
theorem mpGenLoss_eq_pointMass_add_integral_density (η₀ : ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    mpGenLoss η₀ lam t =
      max 0 (1 - lam⁻¹) +
        ∫ ν, Real.exp (-4 * η₀ * ν * t) * ProbabilityTheory.marchenkoPasturDensity lam ν := by
  rw [mpGenLoss_def, integral_marchenkoPasturMeasure_of_pos hlam (by fun_prop)]
  simp

/-- Differential relation `d L_gen / dt = -4 η₀ L_tr` for all `0 ≤ lam` and `t : ℝ`. -/
theorem hasDerivAt_mpGenLoss (η₀ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    HasDerivAt (mpGenLoss η₀ lam) (-4 * η₀ * mpTrainLoss η₀ lam t) t := by
  rcases lt_or_ge lam 0 with hneg | hlam_ge
  · linarith
  let μ := ProbabilityTheory.marchenkoPasturMeasure lam
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hlam_ge
  let b := ProbabilityTheory.marchenkoPasturUpperEdge lam
  have hb_nonneg : 0 ≤ b :=
    (ProbabilityTheory.marchenkoPasturLowerEdge_nonneg lam).trans
      (ProbabilityTheory.marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge lam)
  let C : ℝ := 4 * |η₀| * b * Real.exp (4 * |η₀| * b * (|t| + 1))
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (fun ν ↦ Real.exp (-4 * η₀ * ν * s)) μ :=
    Eventually.of_forall fun _ ↦
      (by fun_prop : Continuous fun ν ↦ Real.exp (-4 * η₀ * ν * _)).aestronglyMeasurable
  have hF_int : Integrable (fun ν ↦ Real.exp (-4 * η₀ * ν * t)) μ := by
    refine (integrable_const (Real.exp (4 * |η₀| * b * |t|))).mono'
      (by fun_prop : Continuous fun ν ↦ Real.exp (-4 * η₀ * ν * t)).aestronglyMeasurable ?_
    filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have h1 : |-4 * η₀ * ν * t| ≤ 4 * |η₀| * b * |t| := by
      calc |-4 * η₀ * ν * t| = (4 * |η₀| * |ν|) * |t| := by simp [abs_mul, abs_neg]
        _ ≤ (4 * |η₀| * b) * |t| := by
            rw [abs_of_nonneg hν.1]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hν.2 (by positivity)) (abs_nonneg _)
    exact (le_abs_self _).trans h1
  have hF'_meas : AEStronglyMeasurable (fun ν ↦ -4 * η₀ * ν * Real.exp (-4 * η₀ * ν * t)) μ :=
    (by fun_prop :
      Continuous fun ν ↦ -4 * η₀ * ν * Real.exp (-4 * η₀ * ν * t)).aestronglyMeasurable
  have h_bound : ∀ᵐ ν ∂μ, ∀ s ∈ Metric.ball t 1,
      ‖-4 * η₀ * ν * Real.exp (-4 * η₀ * ν * s)‖ ≤ C := by
    filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hs_abs : |s| ≤ |t| + 1 := by
      have := abs_sub_abs_le_abs_sub s t
      linarith
    have hpre : |-4 * η₀ * ν| ≤ 4 * |η₀| * b := by
      calc |-4 * η₀ * ν| = 4 * |η₀| * |ν| := by simp [abs_mul, abs_neg]
        _ ≤ 4 * |η₀| * b := by
          rw [abs_of_nonneg hν.1]
          exact mul_le_mul_of_nonneg_left hν.2 (by positivity)
    have hexp_le : Real.exp (-4 * η₀ * ν * s) ≤ Real.exp (4 * |η₀| * b * (|t| + 1)) := by
      rw [Real.exp_le_exp]
      calc -4 * η₀ * ν * s ≤ |-4 * η₀ * ν * s| := le_abs_self _
        _ = |-4 * η₀ * ν| * |s| := by simp [abs_mul]
        _ ≤ (4 * |η₀| * b) * (|t| + 1) :=
          mul_le_mul hpre hs_abs (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hpre hexp_le (Real.exp_nonneg _) (by positivity)
  have h_diff : ∀ᵐ ν ∂μ, ∀ s ∈ Metric.ball t 1,
      HasDerivAt (fun u ↦ Real.exp (-4 * η₀ * ν * u))
        (-4 * η₀ * ν * Real.exp (-4 * η₀ * ν * s)) s := by
    refine ae_of_all _ fun ν s _ ↦ ?_
    have hd : HasDerivAt (fun u ↦ -4 * η₀ * ν * u) (-4 * η₀ * ν) s := by
      simpa using (hasDerivAt_id s).const_mul (-4 * η₀ * ν)
    simpa [mul_comm] using hd.exp
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t zero_lt_one) hF_meas hF_int hF'_meas h_bound
    (integrable_const C) h_diff).2
  have hrew :
      (∫ ν, -4 * η₀ * ν * Real.exp (-4 * η₀ * ν * t) ∂μ) = -4 * η₀ * mpTrainLoss η₀ lam t := by
    rw [mpTrainLoss_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ν ↦ ?_)
    ring
  rwa [hrew] at hmain

/-- For `0 < η₀` and `lam : ℝ` (in particular `0 ≤ lam`), the expected training loss vanishes as
`t → ∞`. -/
theorem tendsto_mpTrainLoss_atTop {η₀ lam : ℝ} (hη : 0 < η₀) :
    Tendsto (mpTrainLoss η₀ lam) atTop (𝓝 0) := by
  let μ := ProbabilityTheory.marchenkoPasturMeasure lam
  have hmeas : ∀ᶠ t : ℝ in atTop, AEStronglyMeasurable (fun ν ↦ ν * Real.exp (-4 * η₀ * ν * t)) μ :=
    Eventually.of_forall fun _ ↦
      (by fun_prop : Continuous fun ν ↦ ν * Real.exp (-4 * η₀ * ν * _)).aestronglyMeasurable
  have hbound : ∀ᶠ t : ℝ in atTop, ∀ᵐ ν ∂μ, ‖ν * Real.exp (-4 * η₀ * ν * t)‖ ≤ ν := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hν.1, abs_of_pos (Real.exp_pos _)]
    have hnonneg : 0 ≤ η₀ * ν * t := mul_nonneg (mul_nonneg hη.le hν.1) ht
    have hexp : Real.exp (-4 * η₀ * ν * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith
    exact mul_le_of_le_one_right hν.1 hexp
  have hlim : ∀ᵐ ν ∂μ, Tendsto (fun t ↦ ν * Real.exp (-4 * η₀ * ν * t)) atTop (𝓝 0) := by
    filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν
    rcases eq_or_lt_of_le hν.1 with rfl | hνpos
    · simp
    · have hslope : -4 * η₀ * ν < 0 := by nlinarith
      have hexp : Tendsto (fun t ↦ Real.exp (-4 * η₀ * ν * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hslope)
      simpa using tendsto_const_nhds.mul hexp
  have htend := tendsto_integral_filter_of_dominated_convergence
    (fun ν ↦ ν) hmeas hbound (ProbabilityTheory.integrable_id_marchenkoPasturMeasure lam) hlim
  simp only [integral_zero] at htend
  rw [funext (mpTrainLoss_def η₀ lam)]
  exact htend

/-- For `0 < η₀` and `0 < lam`, the expected generalization loss converges as `t → ∞` to the
zero-eigenvalue plateau `max 0 (1 - lam⁻¹)`. -/
theorem tendsto_mpGenLoss_atTop {η₀ lam : ℝ} (hη : 0 < η₀) (hlam : 0 < lam) :
    Tendsto (mpGenLoss η₀ lam) atTop (𝓝 (max 0 (1 - lam⁻¹))) := by
  have hmeas : ∀ᶠ t : ℝ in atTop,
      AEStronglyMeasurable (fun ν ↦ Real.exp (-4 * η₀ * ν * t) *
        ProbabilityTheory.marchenkoPasturDensity lam ν) volume :=
    Eventually.of_forall fun _ ↦
      ((by fun_prop : Continuous fun ν ↦ Real.exp (-4 * η₀ * ν * _)).aestronglyMeasurable).mul
        (ProbabilityTheory.measurable_marchenkoPasturDensity lam).aestronglyMeasurable
  have hbound : ∀ᶠ t : ℝ in atTop, ∀ᵐ ν ∂volume,
      ‖Real.exp (-4 * η₀ * ν * t) * ProbabilityTheory.marchenkoPasturDensity lam ν‖ ≤
        ProbabilityTheory.marchenkoPasturDensity lam ν := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine ae_of_all _ fun ν ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (ProbabilityTheory.marchenkoPasturDensity_nonneg lam ν)]
    by_cases hν : ν ∈ Ioo (ProbabilityTheory.marchenkoPasturLowerEdge lam)
        (ProbabilityTheory.marchenkoPasturUpperEdge lam)
    · have hνpos : 0 < ν :=
        (ProbabilityTheory.marchenkoPasturLowerEdge_nonneg lam).trans_lt hν.1
      have hnonneg : 0 ≤ η₀ * ν * t := mul_nonneg (mul_nonneg hη.le hνpos.le) ht
      have hexp : Real.exp (-4 * η₀ * ν * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      exact mul_le_of_le_one_left (ProbabilityTheory.marchenkoPasturDensity_nonneg lam ν) hexp
    · rw [ProbabilityTheory.marchenkoPasturDensity_of_notMem_Ioo hν, mul_zero]
  have hlim : ∀ᵐ ν ∂volume,
      Tendsto (fun t ↦ Real.exp (-4 * η₀ * ν * t) *
        ProbabilityTheory.marchenkoPasturDensity lam ν) atTop (𝓝 0) := by
    refine ae_of_all _ fun ν ↦ ?_
    by_cases hν : ν ∈ Ioo (ProbabilityTheory.marchenkoPasturLowerEdge lam)
        (ProbabilityTheory.marchenkoPasturUpperEdge lam)
    · have hνpos : 0 < ν :=
        (ProbabilityTheory.marchenkoPasturLowerEdge_nonneg lam).trans_lt hν.1
      have hslope : -4 * η₀ * ν < 0 := by nlinarith
      have hexp : Tendsto (fun t ↦ Real.exp (-4 * η₀ * ν * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hslope)
      simpa using hexp.mul tendsto_const_nhds
    · simp [ProbabilityTheory.marchenkoPasturDensity_of_notMem_Ioo hν]
  have hint_tend := tendsto_integral_filter_of_dominated_convergence
    (ProbabilityTheory.marchenkoPasturDensity lam) hmeas hbound
    (ProbabilityTheory.integrable_marchenkoPasturDensity lam) hlim
  simp only [integral_zero] at hint_tend
  have heq : mpGenLoss η₀ lam = fun t ↦ max 0 (1 - lam⁻¹) +
      ∫ ν, Real.exp (-4 * η₀ * ν * t) * ProbabilityTheory.marchenkoPasturDensity lam ν :=
    funext (mpGenLoss_eq_pointMass_add_integral_density η₀ hlam)
  rw [heq]
  simpa using tendsto_const_nhds.add hint_tend

/-- In the underparameterized or critical regime `0 < lam ≤ 1`, the expected generalization loss
vanishes as `t → ∞`. -/
theorem tendsto_mpGenLoss_atTop_of_le_one {η₀ lam : ℝ} (hη : 0 < η₀) (hlam : 0 < lam)
    (hle : lam ≤ 1) :
    Tendsto (mpGenLoss η₀ lam) atTop (𝓝 0) := by
  have hmax : max 0 (1 - lam⁻¹) = 0 := max_eq_left (sub_nonpos.mpr ((one_le_inv₀ hlam).mpr hle))
  simpa [hmax] using tendsto_mpGenLoss_atTop hη hlam

/-- In the overparameterized regime `1 < lam`, the expected generalization loss plateaus at the
strictly positive floor `1 - lam⁻¹` as `t → ∞`. -/
theorem tendsto_mpGenLoss_atTop_of_one_lt {η₀ lam : ℝ} (hη : 0 < η₀) (hlam : 1 < lam) :
    Tendsto (mpGenLoss η₀ lam) atTop (𝓝 (1 - lam⁻¹)) ∧ 0 < 1 - lam⁻¹ := by
  have hpos : 0 < 1 - lam⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hlam)
  refine ⟨?_, hpos⟩
  simpa [max_eq_right hpos.le] using tendsto_mpGenLoss_atTop hη (zero_lt_one.trans hlam)

end MarchenkoPasturLosses

section HypergeometricSeries

/-- For any real argument `z`, Mathlib's canonical regularized confluent hypergeometric function
`Complex.regularizedHGFun 0 {(2 : ℂ)} (z : ℂ)` has vanishing imaginary part. -/
theorem regularizedHGFun_zero_two_ofReal_im (z : ℝ) :
    (Complex.regularizedHGFun 0 {(2 : ℂ)} (z : ℂ)).im = 0 := by
  simpa using Complex.regularizedHGFun_zero_singleton_ofReal_im (2 : ℝ) z

/-- Series expansion of Mathlib's canonical regularized confluent hypergeometric function
`₀F̃₁(2; z) = (Complex.regularizedHGFun 0 {(2 : ℂ)} (z : ℂ)).re` on the real line:
`∑_{k=0}^∞ z^k / (k! (k+1)!)`. -/
theorem regularizedHGFun_zero_two_ofReal_re_eq_tsum (z : ℝ) :
    (Complex.regularizedHGFun 0 {(2 : ℂ)} (z : ℂ)).re =
      ∑' k : ℕ, z ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) := by
  have hsum :
      HasSum (fun k : ℕ ↦ z ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)))
        (Complex.regularizedHGFun 0 {(2 : ℂ)} (z : ℂ)).re := by
    have h := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (2 : ℝ) z
    have hcast : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
    rw [hcast] at h
    refine h.congr_fun fun k ↦ ?_
    have hgam : Real.Gamma ((2 : ℝ) + (k : ℝ)) = ((k + 1).factorial : ℝ) := by
      have harg : (2 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [harg, Real.Gamma_nat_eq_factorial]
    rw [hgam]
  exact hsum.tsum_eq.symm

private lemma integral_mul_sub_pow_marchenkoPastur {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    ∫ ν, ν * (lam + 1 - ν) ^ k ∂ProbabilityTheory.marchenkoPasturMeasure lam =
      (-2 * Real.sqrt lam) ^ k * ∫ u, u ^ k ∂TauCeti.Probability.semicircleMeasure := by
  let y : ℝ≥0 := ⟨lam, hlam⟩
  have h1 : ∫ ν, ν * (lam + 1 - ν) ^ k ∂ProbabilityTheory.marchenkoPasturMeasure lam =
      ∫ x, (lam + 1 - x) ^ k ∂TauCeti.Probability.semicircleReal (1 + y) y := by
    rw [ProbabilityTheory.marchenkoPasturMeasure_eq_marchenkoPastur hlam]
    simpa [smul_eq_mul] using
      TauCeti.Probability.integral_smul_marchenkoPastur y (fun ν ↦ (lam + 1 - ν) ^ k)
  rw [h1, TauCeti.Probability.semicircleReal_def]
  have hmeas : Measurable fun u : ℝ ↦ (1 + (y : ℝ)) + 2 * Real.sqrt (y : ℝ) * u := by fun_prop
  have hcont : Continuous fun x : ℝ ↦ (lam + 1 - x) ^ k := by fun_prop
  rw [integral_map hmeas.aemeasurable hcont.aestronglyMeasurable]
  have hcongr : (fun u : ℝ ↦ (lam + 1 - ((1 + (y : ℝ)) + 2 * Real.sqrt (y : ℝ) * u)) ^ k) =
      fun u : ℝ ↦ (-2 * Real.sqrt lam) ^ k * u ^ k := by
    ext u
    have hy : (y : ℝ) = lam := rfl
    rw [hy, ← mul_pow]
    congr 1
    ring
  rw [hcongr, integral_const_mul]

private lemma catalan_div_two_mul_factorial (m : ℕ) :
    (catalan m : ℝ) / ((2 * m).factorial : ℝ) =
      1 / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by
  have hm_le : m ≤ 2 * m := Nat.le_mul_of_pos_left m two_pos
  have hcat : (m + 1) * catalan m = (2 * m).choose m := succ_mul_catalan_eq_centralBinom m
  have hbin : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    simpa [two_mul] using Nat.choose_mul_factorial_mul_factorial hm_le
  have hnat : (2 * m).factorial = m.factorial * (m + 1).factorial * catalan m := by
    calc (2 * m).factorial = (2 * m).choose m * m.factorial * m.factorial := hbin.symm
      _ = ((m + 1) * catalan m) * m.factorial * m.factorial := by rw [hcat]
      _ = m.factorial * ((m + 1) * m.factorial) * catalan m := by ring
      _ = m.factorial * (m + 1).factorial * catalan m := by rw [Nat.factorial_succ]
  have hreal : ((2 * m).factorial : ℝ) =
      (m.factorial : ℝ) * ((m + 1).factorial : ℝ) * (catalan m : ℝ) := by
    exact_mod_cast hnat
  have hcat_pos : 0 < catalan m :=
    Nat.pos_of_mul_pos_left (hcat.symm ▸ Nat.choose_pos hm_le)
  have hf2 : (m.factorial : ℝ) * ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [hreal, div_eq_div_iff (mul_ne_zero hf2 (Nat.cast_ne_zero.mpr hcat_pos.ne')) hf2]
  ring

/-- Closed-form hypergeometric solution for the Marchenko-Pastur expected training loss:
`L_tr(η₀, λ, t) = exp(-4 η₀ (λ + 1) t) · ₀F̃₁(2; 16 η₀² t² λ)` for all `0 ≤ lam`, stated on
Mathlib's canonical `Complex.regularizedHGFun 0 {(2 : ℂ)}`. -/
theorem mpTrainLoss_eq_exp_mul_regularizedHGFun (η₀ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) :
    mpTrainLoss η₀ lam t =
      Real.exp (-4 * η₀ * (lam + 1) * t) *
        (Complex.regularizedHGFun 0 {(2 : ℂ)} ((16 * η₀ ^ 2 * t ^ 2 * lam : ℝ) : ℂ)).re := by
  let μ := ProbabilityTheory.marchenkoPasturMeasure lam
  let b := ProbabilityTheory.marchenkoPasturUpperEdge lam
  let M : ℝ := b + lam + 1
  have hM_nonneg : 0 ≤ M := by
    have := ProbabilityTheory.marchenkoPasturLowerEdge_nonneg lam
    have := ProbabilityTheory.marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge lam
    dsimp [M, b]
    linarith
  have hfactor : ∀ ν : ℝ,
      ν * Real.exp (-4 * η₀ * ν * t) =
        Real.exp (-4 * η₀ * (lam + 1) * t) *
          ∑' k : ℕ, ν * ((4 * η₀ * t * (lam + 1 - ν)) ^ k / (k.factorial : ℝ)) := by
    intro ν
    have hexp : Real.exp (-4 * η₀ * ν * t) =
        Real.exp (-4 * η₀ * (lam + 1) * t) * Real.exp (4 * η₀ * t * (lam + 1 - ν)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp2 : Real.exp (4 * η₀ * t * (lam + 1 - ν)) =
        ∑' k : ℕ, (4 * η₀ * t * (lam + 1 - ν)) ^ k / (k.factorial : ℝ) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hsumm : Summable fun k : ℕ ↦ (4 * η₀ * t * (lam + 1 - ν)) ^ k / (k.factorial : ℝ) := by
      simpa using Real.summable_pow_div_factorial (4 * η₀ * t * (lam + 1 - ν))
    calc ν * Real.exp (-4 * η₀ * ν * t)
        = Real.exp (-4 * η₀ * (lam + 1) * t) * (ν * Real.exp (4 * η₀ * t * (lam + 1 - ν))) := by
          rw [hexp]; ring
      _ = Real.exp (-4 * η₀ * (lam + 1) * t) *
            ∑' k : ℕ, ν * ((4 * η₀ * t * (lam + 1 - ν)) ^ k / (k.factorial : ℝ)) := by
          rw [hexp2, ← hsumm.tsum_mul_left]
  rw [mpTrainLoss_def]
  have hcongr : (∫ (ν : ℝ), ν * Real.exp (-4 * η₀ * ν * t) ∂μ) =
      Real.exp (-4 * η₀ * (lam + 1) * t) *
        ∫ (ν : ℝ), (∑' k : ℕ, ν * ((4 * η₀ * t * (lam + 1 - ν)) ^ k / (k.factorial : ℝ))) ∂μ := by
    calc (∫ (ν : ℝ), ν * Real.exp (-4 * η₀ * ν * t) ∂μ)
        = ∫ (ν : ℝ), Real.exp (-4 * η₀ * (lam + 1) * t) *
            (∑' k : ℕ, ν * ((4 * η₀ * t * (lam + 1 - ν)) ^ k / (k.factorial : ℝ))) ∂μ :=
          integral_congr_ae (ae_of_all _ hfactor)
      _ = Real.exp (-4 * η₀ * (lam + 1) * t) *
            ∫ (ν : ℝ), (∑' k : ℕ, ν * ((4 * η₀ * t * (lam + 1 - ν)) ^ k / (k.factorial : ℝ))) ∂μ :=
          integral_const_mul _ _
  rw [hcongr]
  congr 1
  have hf_meas : ∀ k : ℕ,
      AEStronglyMeasurable
        (fun ν : ℝ ↦ ν * ((4 * η₀ * t * (lam + 1 - ν)) ^ k / (k.factorial : ℝ))) μ :=
    fun k ↦ (by fun_prop : Continuous fun ν : ℝ ↦
      ν * ((4 * η₀ * t * (lam + 1 - ν)) ^ k / (k.factorial : ℝ))).aestronglyMeasurable
  have hf_bound : ∀ k : ℕ,
      ∫⁻ ν, ‖ν * ((4 * η₀ * t * (lam + 1 - ν)) ^ k / (k.factorial : ℝ))‖₊ ∂μ ≤
        ENNReal.ofReal (M * (4 * |η₀| * |t| * M) ^ k / (k.factorial : ℝ)) := by
    intro k
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
    have hae : ∀ᵐ ν ∂μ,
        ‖ν * ((4 * η₀ * t * (lam + 1 - ν)) ^ k / (k.factorial : ℝ))‖₊ ≤
          ENNReal.ofReal (M * (4 * |η₀| * |t| * M) ^ k / (k.factorial : ℝ)) := by
      filter_upwards [ProbabilityTheory.ae_mem_Icc_marchenkoPasturMeasure lam] with ν hν
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_le_ofReal_iff (by positivity)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hν.1, abs_div, abs_pow,
        abs_of_pos hfac_pos, mul_div_assoc]
      have hνM : ν ≤ M := by dsimp [M, b]; linarith [hν.2]
      have hdiffM : |lam + 1 - ν| ≤ M := by
        rw [abs_le]
        dsimp [M, b]
        constructor <;> linarith [hν.1, hν.2]
      have hbase : |4 * η₀ * t * (lam + 1 - ν)| ≤ 4 * |η₀| * |t| * M := by
        calc |4 * η₀ * t * (lam + 1 - ν)| = 4 * |η₀| * |t| * |lam + 1 - ν| := by
              simp [abs_mul]
          _ ≤ 4 * |η₀| * |t| * M := by gcongr
      exact mul_le_mul hνM (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbase k)
        (Nat.cast_nonneg _)) (by positivity) hM_nonneg
    calc ∫⁻ ν, ‖ν * ((4 * η₀ * t * (lam + 1 - ν)) ^ k / (k.factorial : ℝ))‖₊ ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal (M * (4 * |η₀| * |t| * M) ^ k / (k.factorial : ℝ)) ∂μ :=
          lintegral_mono_ae hae
      _ = ENNReal.ofReal (M * (4 * |η₀| * |t| * M) ^ k / (k.factorial : ℝ)) * μ univ :=
          lintegral_const _
      _ = ENNReal.ofReal (M * (4 * |η₀| * |t| * M) ^ k / (k.factorial : ℝ)) := by
          have : IsProbabilityMeasure μ :=
            ProbabilityTheory.isProbabilityMeasure_marchenkoPasturMeasure hlam
          simp
  have hsum_ne_top :
      (∑' k : ℕ, ∫⁻ ν, ‖ν * ((4 * η₀ * t * (lam + 1 - ν)) ^ k / (k.factorial : ℝ))‖₊ ∂μ) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hf_bound)
    have hsumm : Summable fun k : ℕ ↦ M * (4 * |η₀| * |t| * M) ^ k / (k.factorial : ℝ) := by
      simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (4 * |η₀| * |t| * M)).mul_left M
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum hf_meas hsum_ne_top]
  let term : ℕ → ℝ := fun k ↦
    ((4 * η₀ * t) ^ k / (k.factorial : ℝ)) *
      ((-2 * Real.sqrt lam) ^ k * ∫ u, u ^ k ∂TauCeti.Probability.semicircleMeasure)
  have hterm_eq : (fun k : ℕ ↦
      ∫ ν, ν * ((4 * η₀ * t * (lam + 1 - ν)) ^ k / (k.factorial : ℝ)) ∂μ) = term := by
    ext k
    have hsplit : (fun ν : ℝ ↦ ν * ((4 * η₀ * t * (lam + 1 - ν)) ^ k / (k.factorial : ℝ))) =
        fun ν : ℝ ↦ ((4 * η₀ * t) ^ k / (k.factorial : ℝ)) * (ν * (lam + 1 - ν) ^ k) := by
      ext ν
      rw [mul_pow]
      ring
    rw [hsplit, integral_const_mul, integral_mul_sub_pow_marchenkoPastur hlam k]
  rw [hterm_eq]
  have hodd : ∀ m : ℕ, term (2 * m + 1) = 0 := fun m ↦ by
    simp [term, TauCeti.Probability.integral_pow_two_mul_add_one_semicircleMeasure]
  have heven : ∀ m : ℕ,
      term (2 * m) = (16 * η₀ ^ 2 * t ^ 2 * lam) ^ m /
        ((m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by
    intro m
    dsimp [term]
    rw [TauCeti.Probability.integral_pow_two_mul_semicircleMeasure m]
    have hp1 : (4 * η₀ * t) ^ (2 * m) = (16 * η₀ ^ 2 * t ^ 2) ^ m := by
      rw [pow_mul]
      congr 1
      ring
    have hp2 : (-2 * Real.sqrt lam) ^ (2 * m) = (4 * lam) ^ m := by
      rw [pow_mul]
      congr 1
      calc (-2 * Real.sqrt lam) ^ 2 = 4 * Real.sqrt lam ^ 2 := by ring
        _ = 4 * lam := by rw [Real.sq_sqrt hlam]
    rw [hp1, hp2]
    have h4 : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero m four_ne_zero
    calc ((16 * η₀ ^ 2 * t ^ 2) ^ m / ((2 * m).factorial : ℝ)) *
          ((4 * lam) ^ m * ((catalan m : ℝ) / 4 ^ m))
        = ((16 * η₀ ^ 2 * t ^ 2) ^ m * lam ^ m) * (4 ^ m / 4 ^ m) *
            ((catalan m : ℝ) / ((2 * m).factorial : ℝ)) := by
          rw [mul_pow]
          ring
      _ = (16 * η₀ ^ 2 * t ^ 2 * lam) ^ m / ((m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by
          rw [div_self h4, mul_one, catalan_div_two_mul_factorial m,
            ← mul_pow (16 * η₀ ^ 2 * t ^ 2) lam m, mul_one_div]
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b h ↦ by dsimp only at h; omega
  have hext : term = Function.extend (fun m : ℕ ↦ 2 * m) (fun m : ℕ ↦ term (2 * m)) 0 := by
    ext k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, hinj.extend_apply]
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨m', hm'⟩; omega), Pi.zero_apply, hodd]
  rw [hext, tsum_extend_zero hinj, regularizedHGFun_zero_two_ofReal_re_eq_tsum]
  exact tsum_congr heven

end HypergeometricSeries

end Papers.arxiv_2310_16441
