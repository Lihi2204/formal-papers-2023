module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Daniele Rinaldo,
   "Skew-Normal Diffusions", arXiv:2301.09225 (v4), https://arxiv.org/abs/2301.09225. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.DoobTransform
public import PaperLib.Probability.Distributions.ExtendedSkewNormal
public import PaperLib.Probability.StochasticCalculus.Girsanov
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Papers.arxiv_2301_09225.GirsanovEntropy
public import Papers.arxiv_2301_09225.TimeVaryingSkew

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Process.StochasticInterval

/-!
# Proposition 1 Girsanov Bridge, Dai Pra Control, and Section 4.3 $\mathcal{B}$-SDEs

Formalizes the continuous-time Girsanov change-of-measure formulation of Proposition 1 (Section 2,
Eqs. (14)–(15)), the Dai Pra quadratic-energy stochastic-control optimality
theorem for the Doob $h$-transform measure, and the $\mathcal{B}$-SDE branch superposition of
Section 4.3 (Eqs. (35)–(36)) of Max-Olivier Hongler and
Daniele Rinaldo, *Skew-Normal Diffusions* (`arXiv:2301.09225 (v4)`, dated 2025-11-19), entirely
under standard Lean axioms.

## Main declarations

- `timeVarControlDrift`, `timeVarControlDrift_def`: horizon-cut optimal feedback drift
  $u^*(s, \omega) = \mathbf{1}_{s \le T_0}\,\mathrm{timeVarDrift}(\mathrm{sgn}, T, s, x_0 + W_s)$.
- `timeVarDoobH_ratio_eq_stochasticExp`, `timeVarDoobMeasure_eq_girsanovMeasure`: Doléans–Dade
  stochastic exponential identification and measure coincidence.
- `timeVar_girsanov_sde_and_law`: Proposition 1 Girsanov bridge linking `timeVarDoobMeasure`, the
  pathwise SDE `SolvesTimeInhomogAdditiveSDE (timeVarDrift sgn T)`, and `extendedSkewNormalMeasure`
  marginals at every intermediate time $t \in (0, T_0]$.
- `klDiv_timeVarDoobMeasure_eq_half_integral_quadVar`, `daiPra_optimalControl_timeVar`: exact
  quadratic-energy identity and Dai Pra stochastic-control optimality.
- `timeVarBernoulliMixture_branch_sde`: Section 4.3 (Eq. (35)) $\mathcal{B}$-SDE branch
  superposition.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real InformationTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2301_09225

section Prop1GirsanovAndDaiPra

/-- Horizon-cut feedback control drift $u^*(s, \omega) = \mathbf{1}_{s \le T_0}\,
\mu_{\mathrm{timeVar}}(s, x_0 + W_s(\omega))$ for Proposition 1 and Dai Pra control. -/
@[expose] def timeVarControlDrift {Ω : Type*} (sgn T x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T₀ : ℝ≥0)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  if s ≤ T₀ then timeVarDrift sgn T (s : ℝ) (x₀ + W s ω) else 0

/-- Definitional formula for `timeVarControlDrift`. -/
theorem timeVarControlDrift_def {Ω : Type*} (sgn T x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T₀ s : ℝ≥0)
    (ω : Ω) : timeVarControlDrift sgn T x₀ W T₀ s ω =
      if s ≤ T₀ then timeVarDrift sgn T (s : ℝ) (x₀ + W s ω) else 0 := rfl

private def timeVarScaleExt (T : ℝ) (T₀ : ℝ≥0) (s : ℝ) : ℝ :=
  if s ≤ (T₀ : ℝ) then (√(T - s))⁻¹
  else (√(T - (T₀ : ℝ)))⁻¹ + (1 / (2 * (T - (T₀ : ℝ)) * √(T - (T₀ : ℝ)))) * (s - (T₀ : ℝ))

private lemma hasDerivAt_inv_sqrt_sub {T s : ℝ} (hs : s < T) :
    HasDerivAt (fun r : ℝ ↦ (√(T - r))⁻¹) (1 / (2 * (T - s) * √(T - s))) s := by
  have hpos : 0 < T - s := sub_pos.mpr hs
  have hsq_ne : √(T - s) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h1 : HasDerivAt (fun r : ℝ ↦ T - r) (-1) s := (hasDerivAt_id' s).const_sub T
  have h2 : HasDerivAt (fun r : ℝ ↦ √(T - r)) ((-1) / (2 * √(T - s))) s := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1.sqrt hpos.ne'
  refine (h2.inv hsq_ne).congr_deriv ?_
  have hsq : √(T - s) ^ 2 = T - s := Real.sq_sqrt hpos.le
  field_simp [hpos.ne', hsq_ne]
  linarith [hsq]

private lemma contDiff_timeVarScaleExt {T : ℝ} {T₀ : ℝ≥0} (hT₀ : (T₀ : ℝ) < T) :
    ContDiff ℝ 1 (timeVarScaleExt T T₀) ∧
      ∀ s ≤ (T₀ : ℝ), timeVarScaleExt T T₀ s = (√(T - s))⁻¹ ∧
        deriv (timeVarScaleExt T T₀) s = 1 / (2 * (T - s) * √(T - s)) := by
  let δ : ℝ := T - (T₀ : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hT₀
  let g' : ℝ → ℝ := fun s ↦
    if s ≤ (T₀ : ℝ) then 1 / (2 * (T - s) * √(T - s)) else 1 / (2 * δ * √δ)
  have hderiv : ∀ s : ℝ, HasDerivAt (timeVarScaleExt T T₀) (g' s) s := by
    intro s
    rcases lt_trichotomy s (T₀ : ℝ) with hlt | rfl | hgt
    · have heq : timeVarScaleExt T T₀ =ᶠ[𝓝 s] fun r ↦ (√(T - r))⁻¹ :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Iio (T₀ : ℝ), Iio_mem_nhds hlt,
          fun r hr ↦ by simp [timeVarScaleExt, le_of_lt hr]⟩
      simpa [g', hlt.le] using (hasDerivAt_inv_sqrt_sub (hlt.trans hT₀)).congr_of_eventuallyEq heq
    · have hleft : HasDerivWithinAt (timeVarScaleExt T T₀) (1 / (2 * δ * √δ)) (Iic (T₀ : ℝ))
          (T₀ : ℝ) := by
        refine (hasDerivAt_inv_sqrt_sub hT₀).hasDerivWithinAt.congr
          (fun r (hr : r ≤ (T₀ : ℝ)) ↦ by simp [timeVarScaleExt, hr]) (by simp [timeVarScaleExt])
      have hright : HasDerivWithinAt (timeVarScaleExt T T₀) (1 / (2 * δ * √δ)) (Ici (T₀ : ℝ))
          (T₀ : ℝ) := by
        have haff : HasDerivAt (fun r : ℝ ↦ (√δ)⁻¹ + (1 / (2 * δ * √δ)) * (r - (T₀ : ℝ)))
            (1 / (2 * δ * √δ)) (T₀ : ℝ) := by
          simpa using (((hasDerivAt_id' (T₀ : ℝ)).sub_const (T₀ : ℝ)).const_mul
            (1 / (2 * δ * √δ))).const_add (√δ)⁻¹
        refine haff.hasDerivWithinAt.congr (fun r (hr : (T₀ : ℝ) ≤ r) ↦ ?_)
          (by simp [timeVarScaleExt, δ])
        rcases eq_or_lt_of_le hr with rfl | hlt
        · simp [timeVarScaleExt, δ]
        · simp [timeVarScaleExt, not_le.mpr hlt, δ]
      have hunion := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa [g', δ] using hunion
    · have heq : timeVarScaleExt T T₀ =ᶠ[𝓝 s]
          fun r ↦ (√δ)⁻¹ + (1 / (2 * δ * √δ)) * (r - (T₀ : ℝ)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi (T₀ : ℝ), Ioi_mem_nhds hgt,
          fun r hr ↦ by simp [timeVarScaleExt, not_le.mpr hr, δ]⟩
      have haff : HasDerivAt (fun r : ℝ ↦ (√δ)⁻¹ + (1 / (2 * δ * √δ)) * (r - (T₀ : ℝ)))
          (1 / (2 * δ * √δ)) s := by
        simpa using (((hasDerivAt_id' s).sub_const (T₀ : ℝ)).const_mul
          (1 / (2 * δ * √δ))).const_add (√δ)⁻¹
      simpa [g', not_le.mpr hgt] using haff.congr_of_eventuallyEq heq
  have hg'_cont : Continuous g' := by
    have h1 : ContinuousOn (fun s ↦ 1 / (2 * (T - s) * √(T - s))) (Iic (T₀ : ℝ)) := by
      intro s hs
      have hpos : 0 < T - s := sub_pos.mpr (lt_of_le_of_lt hs hT₀)
      have hne : 2 * (T - s) * √(T - s) ≠ 0 := by positivity
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    have h2 : ContinuousOn (fun _ : ℝ ↦ 1 / (2 * δ * √δ)) (Ici (T₀ : ℝ)) := continuousOn_const
    rw [continuous_iff_continuousAt]
    intro s
    rcases lt_trichotomy s (T₀ : ℝ) with hlt | rfl | hgt
    · have hpos : 0 < T - s := sub_pos.mpr (hlt.trans hT₀)
      have hne : 2 * (T - s) * √(T - s) ≠ 0 := by positivity
      have heq : g' =ᶠ[𝓝 s] fun r ↦ 1 / (2 * (T - r) * √(T - r)) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Iio (T₀ : ℝ), Iio_mem_nhds hlt,
          fun r hr ↦ by simp [g', le_of_lt hr]⟩
      exact ContinuousAt.congr (by fun_prop (disch := assumption)) heq.symm
    · have hl : ContinuousWithinAt g' (Iic (T₀ : ℝ)) (T₀ : ℝ) :=
        (h1 (T₀ : ℝ) le_rfl).congr (fun r (hr : r ≤ (T₀ : ℝ)) ↦ by simp [g', hr]) (by simp [g'])
      have hr : ContinuousWithinAt g' (Ici (T₀ : ℝ)) (T₀ : ℝ) :=
        (h2 (T₀ : ℝ) le_rfl).congr (fun r (hr : (T₀ : ℝ) ≤ r) ↦ by
          rcases eq_or_lt_of_le hr with rfl | hlt
          · simp [g', δ]
          · simp [g', not_le.mpr hlt]) (by simp [g', δ])
      have hu := hl.union hr
      rwa [Iic_union_Ici, continuousWithinAt_univ] at hu
    · have heq : g' =ᶠ[𝓝 s] fun _ ↦ 1 / (2 * δ * √δ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi (T₀ : ℝ), Ioi_mem_nhds hgt,
          fun r hr ↦ by simp [g', not_le.mpr hr]⟩
      exact continuousAt_const.congr heq.symm
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hderiv s).differentiableAt, ?_⟩, fun s hs ↦ ?_⟩
  · rwa [show deriv (timeVarScaleExt T T₀) = g' from funext fun s ↦ (hderiv s).deriv]
  · exact ⟨by simp [timeVarScaleExt, hs], by rw [(hderiv s).deriv]; simp [g', hs]⟩

private lemma abs_timeVarDrift_le {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {T₀ : ℝ≥0}
    (hT₀ : (T₀ : ℝ) < T) {s : ℝ} (hs : s ≤ (T₀ : ℝ)) (x : ℝ) :
    |timeVarDrift sgn T s x| ≤
      (√(T - (T₀ : ℝ)))⁻¹ * (inverseMillsRatio 0 + (√(T - (T₀ : ℝ)))⁻¹ * |x|) := by
  have hδ : 0 < T - (T₀ : ℝ) := sub_pos.mpr hT₀
  have hTs : T - (T₀ : ℝ) ≤ T - s := by linarith
  have hinv_le : (√(T - s))⁻¹ ≤ (√(T - (T₀ : ℝ)))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_sqrt hTs)
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hlip : |inverseMillsRatio (sgn * timeVarSkewness T s * x) - inverseMillsRatio 0| ≤
      |sgn * timeVarSkewness T s * x| := by
    simpa [Real.dist_eq, sub_zero] using
      lipschitzWith_one_inverseMillsRatio.dist_le_mul (sgn * timeVarSkewness T s * x) 0
  have hr_le : inverseMillsRatio (sgn * (√(T - s))⁻¹ * x) ≤
      inverseMillsRatio 0 + (√(T - (T₀ : ℝ)))⁻¹ * |x| := by
    have h1 : inverseMillsRatio (sgn * timeVarSkewness T s * x) ≤
        inverseMillsRatio 0 + |sgn * timeVarSkewness T s * x| := by
      linarith [(abs_sub_le_iff.mp hlip).1]
    have h2 : |sgn * timeVarSkewness T s * x| = (√(T - s))⁻¹ * |x| := by
      rw [abs_mul, abs_mul, hsgn_abs, one_mul, timeVarSkewness_def, one_div,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    rw [h2, timeVarSkewness_def, one_div] at h1
    exact h1.trans (by gcongr)
  rw [timeVarDrift_def, abs_mul, abs_mul, hsgn_abs, one_mul, timeVarSkewness_def, one_div,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    abs_of_nonneg (inverseMillsRatio_nonneg _)]
  exact mul_le_mul hinv_le hr_le (inverseMillsRatio_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))

private lemma locallyBrownianIntegrable_timeVarControlDrift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) {W : ℝ≥0 → Ω → ℝ}
    (hW_adap : StronglyAdapted ℱ W) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (sgn T x₀ : ℝ) {T₀ : ℝ≥0} (hT₀ : (T₀ : ℝ) < T) :
    LocallyBrownianIntegrable ℱ P (timeVarControlDrift sgn T x₀ W T₀) := by
  let base : ℝ≥0 → Ω → ℝ := fun t ω ↦ timeVarDrift sgn T (min t T₀ : ℝ) (x₀ + W t ω)
  have hbase_cont (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ base t ω) := by
    have hTsub : ∀ t : ℝ≥0, 0 < T - (min t T₀ : ℝ) := fun t ↦
      sub_pos.mpr (lt_of_le_of_lt (NNReal.coe_le_coe.mpr (min_le_right t T₀)) hT₀)
    have hsk_cont : Continuous (fun t : ℝ≥0 ↦ timeVarSkewness T (min t T₀ : ℝ)) := by
      simp_rw [timeVarSkewness_def]
      refine continuous_const.div (Real.continuous_sqrt.comp (continuous_const.sub
        (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))) fun t ↦
          (Real.sqrt_pos.mpr (hTsub t)).ne'
    have hX_cont : Continuous (fun t : ℝ≥0 ↦ x₀ + W t ω) := continuous_const.add (hW_cont ω)
    simp_rw [base, timeVarDrift_def]
    exact (continuous_const.mul hsk_cont).mul
      (continuous_inverseMillsRatio.comp ((continuous_const.mul hsk_cont).mul hX_cont))
  have hbase_adap : StronglyAdapted ℱ base := fun t ↦ by
    have hX_sm : StronglyMeasurable[ℱ t] (fun ω ↦ x₀ + W t ω) :=
      stronglyMeasurable_const.add (hW_adap t)
    simp only [base, timeVarDrift_def]
    exact stronglyMeasurable_const.mul
      (continuous_inverseMillsRatio.comp_stronglyMeasurable (stronglyMeasurable_const.mul hX_sm))
  have hbase_pred : IsStronglyPredictable ℱ base :=
    hbase_adap.isStronglyPredictable_of_continuous hbase_cont
  have hcut_eq : timeVarControlDrift sgn T x₀ W T₀ =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (T₀ : WithTop ℝ≥0) then base t ω else 0 := by
    ext t ω
    simp only [timeVarControlDrift_def, WithTop.coe_le_coe, base]
    by_cases ht : t ≤ T₀
    · simp [ht]
    · simp [ht]
  have hpred : IsStronglyPredictable ℱ (timeVarControlDrift sgn T x₀ W T₀) := by
    rw [hcut_eq]
    exact MeasureTheory.IsStronglyPredictable.ite_le hbase_pred (isStoppingTime_const ℱ T₀)
  refine ⟨hpred, .of_forall fun ω S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 S)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 S)
    (hbase_cont ω).continuousOn
  refine MemLp.of_bound
    (((hpred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (max C 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [hcut_eq]; dsimp only
  by_cases hst : (s : WithTop ℝ≥0) ≤ (T₀ : WithTop ℝ≥0)
  · rw [ite_eq_left hst]; exact (hC s ⟨zero_le, hs.2⟩).trans (le_max_left C 0)
  · rw [ite_eq_right hst, norm_zero]; exact le_max_right C 0

private lemma isItoProcess_log_timeVarDoobH {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X μ : ℝ≥0 → Ω → ℝ} (hX : IsItoProcess ℱ W P X μ 1)
    {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {T₀ : ℝ≥0} (hT₀ : (T₀ : ℝ) < T) :
    IsItoProcess ℱ W P
      (fun (t : ℝ≥0) ω ↦ Real.log (timeVarDoobH sgn T (min t T₀ : ℝ) (X (min t T₀) ω)) -
        Real.log (timeVarDoobH sgn T 0 (X 0 ω)))
      (fun (t : ℝ≥0) ω ↦ (if t ≤ T₀ then timeVarDrift sgn T (t : ℝ) (X t ω) else 0) * μ t ω -
        (1 / 2) * (if t ≤ T₀ then timeVarDrift sgn T (t : ℝ) (X t ω) else 0) ^ 2)
      (fun (t : ℝ≥0) ω ↦ if t ≤ T₀ then timeVarDrift sgn T (t : ℝ) (X t ω) else 0) := by
  let H : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T₀ then timeVarDrift sgn T (t : ℝ) (X t ω) else 0
  obtain ⟨hg_cd, hg_eq⟩ := contDiff_timeVarScaleExt hT₀
  have hU := isItoProcess_det_mul hX hg_cd
  let F : ℝ → ℝ := fun u ↦ Real.log (stdGaussianCDF (sgn * u))
  have hF_cd : ContDiff ℝ 2 F :=
    (contDiff_stdGaussianCDF.comp (contDiff_const.mul contDiff_id)).log
      fun u ↦ stdGaussianCDF_ne_zero _
  have hF_d1 : ∀ u : ℝ, deriv F u = sgn * inverseMillsRatio (sgn * u) := fun u ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ stdGaussianCDF (sgn * r))
        (stdGaussianPDF (sgn * u) * sgn) u := by
      have hlin : HasDerivAt (fun r : ℝ ↦ sgn * r) sgn u := by
        simpa using (hasDerivAt_id' u).const_mul sgn
      exact (hasDerivAt_stdGaussianCDF (sgn * u)).comp u hlin
    rw [(h1.log (stdGaussianCDF_ne_zero _)).deriv, inverseMillsRatio_def]; ring
  have hF_d2 : ∀ u : ℝ, deriv (deriv F) u =
      -(sgn * u) * inverseMillsRatio (sgn * u) - (inverseMillsRatio (sgn * u)) ^ 2 := fun u ↦ by
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    rw [funext hF_d1]
    have hlin : HasDerivAt (fun r : ℝ ↦ sgn * r) sgn u := by
      simpa using (hasDerivAt_id' u).const_mul sgn
    have h1 : HasDerivAt (fun r : ℝ ↦ inverseMillsRatio (sgn * r))
        (-inverseMillsRatio (sgn * u) * (sgn * u + inverseMillsRatio (sgn * u)) * sgn) u :=
      (hasDerivAt_inverseMillsRatio (sgn * u)).comp u hlin
    rw [(h1.const_mul sgn).deriv]
    linear_combination
      (-inverseMillsRatio (sgn * u) * (sgn * u + inverseMillsRatio (sgn * u))) * hsgn2
  have hFU := hU.comp_contDiff hF_cd
  have hF0_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ -F (timeVarScaleExt T T₀ 0 * X 0 ω)) :=
    (hF_cd.continuous.comp (continuous_const.mul continuous_id)).neg.comp_stronglyMeasurable
      (hX.stronglyAdapted_X 0)
  have hFU_shift := hFU.add (IsItoProcess.const hW hc hF0_sm)
  have hstop := hFU_shift.stoppedProcess (isStoppingTime_const ℱ T₀)
  have hproc : MeasureTheory.stoppedProcess
      ((fun (t : ℝ≥0) ω ↦ F (timeVarScaleExt T T₀ (t : ℝ) * X t ω)) +
        fun (_ : ℝ≥0) ω ↦ -F (timeVarScaleExt T T₀ 0 * X 0 ω))
      (fun _ ↦ (T₀ : WithTop ℝ≥0)) =
      fun (t : ℝ≥0) ω ↦ Real.log (timeVarDoobH sgn T (min t T₀ : ℝ) (X (min t T₀) ω)) -
        Real.log (timeVarDoobH sgn T 0 (X 0 ω)) := by
    ext t ω
    have h0_eq : timeVarScaleExt T T₀ 0 = (√T)⁻¹ := by
      simpa using (hg_eq 0 T₀.coe_nonneg).1
    have hle_min : (min t T₀ : ℝ) ≤ (T₀ : ℝ) := NNReal.coe_le_coe.mpr (min_le_right t T₀)
    have hmin_eq : timeVarScaleExt T T₀ (min t T₀ : ℝ) = (√(T - (min t T₀ : ℝ)))⁻¹ :=
      (hg_eq _ hle_min).1
    have hstop_pt : MeasureTheory.stoppedProcess
        ((fun (t : ℝ≥0) ω ↦ F (timeVarScaleExt T T₀ (t : ℝ) * X t ω)) +
          fun (_ : ℝ≥0) ω ↦ -F (timeVarScaleExt T T₀ 0 * X 0 ω))
        (fun _ ↦ (T₀ : WithTop ℝ≥0)) t ω =
        F (timeVarScaleExt T T₀ (min t T₀ : ℝ) * X (min t T₀) ω) -
          F (timeVarScaleExt T T₀ 0 * X 0 ω) := by
      by_cases ht : t ≤ T₀
      · rw [MeasureTheory.stoppedProcess_eq_of_le (τ := fun _ ↦ (T₀ : WithTop ℝ≥0))
            (WithTop.coe_le_coe.mpr ht), min_eq_left ht,
          min_eq_left (NNReal.coe_le_coe.mpr ht)]
        simp [Pi.add_apply, sub_eq_add_neg]
      · rw [MeasureTheory.stoppedProcess_eq_of_ge (τ := fun _ ↦ (T₀ : WithTop ℝ≥0))
            (WithTop.coe_le_coe.mpr (le_of_not_ge ht)), min_eq_right (le_of_not_ge ht),
          min_eq_right (NNReal.coe_le_coe.mpr (le_of_not_ge ht))]
        simp [Pi.add_apply, sub_eq_add_neg, WithTop.untopA, WithTop.untopD]; rfl
    rw [hstop_pt, hmin_eq, h0_eq]
    simp only [F, timeVarDoobH_def, timeVarSkewness_def, sub_zero, one_div, mul_assoc]
  have hdrift : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (T₀ : WithTop ℝ≥0) then
      (((fun (t : ℝ≥0) ω ↦ deriv F (timeVarScaleExt T T₀ (t : ℝ) * X t ω) *
          (deriv (timeVarScaleExt T T₀) (t : ℝ) * X t ω + timeVarScaleExt T T₀ (t : ℝ) * μ t ω) +
        (1 / 2) * deriv (deriv F) (timeVarScaleExt T T₀ (t : ℝ) * X t ω) *
          (timeVarScaleExt T T₀ (t : ℝ) * (1 : ℝ≥0 → Ω → ℝ) t ω) ^ 2) : ℝ≥0 → Ω → ℝ) +
        (0 : ℝ≥0 → Ω → ℝ)) t ω else 0) =
      fun t ω ↦ H t ω * μ t ω - (1 / 2) * (H t ω) ^ 2 := by
    ext t ω
    simp only [WithTop.coe_le_coe, Pi.add_apply, Pi.zero_apply, Pi.one_apply, add_zero, mul_one, H]
    by_cases ht : t ≤ T₀
    · rw [ite_eq_left ht, ite_eq_left ht]
      obtain ⟨hg1, hg2⟩ := hg_eq (t : ℝ) (NNReal.coe_le_coe.mpr ht)
      have hpos : 0 < T - (t : ℝ) := sub_pos.mpr (lt_of_le_of_lt (NNReal.coe_le_coe.mpr ht) hT₀)
      have hsq : √(T - (t : ℝ)) ^ 2 = T - (t : ℝ) := Real.sq_sqrt hpos.le
      have hsq_ne : √(T - (t : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      rw [hF_d1, hF_d2, hg1, hg2, timeVarDrift_def, timeVarSkewness_def]
      simp only [one_div]
      have harg : sgn * ((√(T - (t : ℝ)))⁻¹ * X t ω) = sgn * (√(T - (t : ℝ)))⁻¹ * X t ω := by ring
      rw [harg]
      set r := inverseMillsRatio (sgn * (√(T - (t : ℝ)))⁻¹ * X t ω)
      have hcub : (2 * (T - (t : ℝ)) * √(T - (t : ℝ)))⁻¹ = 2⁻¹ * ((√(T - (t : ℝ)))⁻¹) ^ 3 := by
        field_simp [hpos.ne', hsq_ne]; linarith [hsq]
      rw [hcub]
      linear_combination (2⁻¹ * ((√(T - (t : ℝ)))⁻¹) ^ 2 * r ^ 2) * hsgn2
    · rw [ite_eq_right ht, ite_eq_right ht]; ring
  have hvol : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (T₀ : WithTop ℝ≥0) then
      ((fun (t : ℝ≥0) ω ↦ deriv F (timeVarScaleExt T T₀ (t : ℝ) * X t ω) *
          (timeVarScaleExt T T₀ (t : ℝ) * (1 : ℝ≥0 → Ω → ℝ) t ω)) + 0) t ω else 0) = H := by
    ext t ω
    simp only [WithTop.coe_le_coe, Pi.add_apply, Pi.zero_apply, Pi.one_apply, add_zero, mul_one, H]
    by_cases ht : t ≤ T₀
    · rw [ite_eq_left ht, ite_eq_left ht, hF_d1, (hg_eq _ (NNReal.coe_le_coe.mpr ht)).1,
        timeVarDrift_def, timeVarSkewness_def, one_div]
      have harg : sgn * ((√(T - (t : ℝ)))⁻¹ * X t ω) = sgn * (√(T - (t : ℝ)))⁻¹ * X t ω := by ring
      rw [harg]; ring
    · rw [ite_eq_right ht, ite_eq_right ht]
  rwa [hproc, hdrift, hvol] at hstop

/-- **Doléans–Dade identification for Proposition 1 (Section 2, Eq. (14))**: for every
horizon $T_0 < T$, the stopped normalized Doob $h$-transform ratio
$h^\pm(t \wedge T_0, x_0 + W_{t \wedge T_0}) / h^\pm(0, x_0)$ is `P`-indistinguishable from the
Brownian stochastic exponential `hW.stochasticExp (timeVarControlDrift sgn T x₀ W T₀)`. -/
theorem timeVarDoobH_ratio_eq_stochasticExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) {T₀ : ℝ≥0} (hT₀ : (T₀ : ℝ) < T) :
    (fun (t : ℝ≥0) ω ↦ timeVarDoobH sgn T (min t T₀ : ℝ) (x₀ + W (min t T₀) ω) /
        timeVarDoobH sgn T 0 x₀) ≡ᵐ[P]
      hW.stochasticExp (timeVarControlDrift sgn T x₀ W T₀) := by
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hW_cont
  have hW_adap : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hW_pred : IsStronglyPredictable ℱ W := hW_adap.isStronglyPredictable_of_continuous hW_cont
  have hX : IsItoProcess ℱ W P (fun t ω ↦ x₀ + W t ω) 0 1 := by
    have hsum := (IsItoProcess.const hW hc (ξ := fun _ ↦ x₀) stronglyMeasurable_const).add
      (IsItoProcess.of_brownian hW hc hW_pred)
    have h0 : (0 : ℝ≥0 → Ω → ℝ) + 0 = 0 := zero_add 0
    have h1 : (0 : ℝ≥0 → Ω → ℝ) + 1 = 1 := zero_add 1
    rwa [h0, h1] at hsum
  have hL := isItoProcess_log_timeVarDoobH hW hc hX hsgn hT₀
  have hL_drift : (fun (t : ℝ≥0) ω ↦ (if t ≤ T₀ then timeVarDrift sgn T (t : ℝ) (x₀ + W t ω)
        else 0) * (0 : ℝ≥0 → Ω → ℝ) t ω -
      (1 / 2) * (if t ≤ T₀ then timeVarDrift sgn T (t : ℝ) (x₀ + W t ω) else 0) ^ 2) =
      fun t ω ↦ -(1 / 2) * (timeVarControlDrift sgn T x₀ W T₀ t ω) ^ 2 := by
    ext t ω; by_cases ht : t ≤ T₀ <;> simp [timeVarControlDrift_def, ht]
  have hL_vol : (fun (t : ℝ≥0) ω ↦ if t ≤ T₀ then timeVarDrift sgn T (t : ℝ) (x₀ + W t ω) else 0) =
      timeVarControlDrift sgn T x₀ W T₀ := rfl
  rw [hL_drift, hL_vol] at hL
  have hL0 : (fun ω ↦ Real.log (timeVarDoobH sgn T (min (0 : ℝ≥0) T₀ : ℝ)
        (x₀ + W (min (0 : ℝ≥0) T₀) ω)) -
      Real.log (timeVarDoobH sgn T 0 (x₀ + W 0 ω))) =ᵐ[P] 0 := .of_forall fun ω ↦ by simp
  have hexp := eq_stochasticExp_of_log_isItoProcess hL hL0
  filter_upwards [hexp, hW.eval_zero_ae_eq_zero] with ω hω hW0 t
  have h1 := hω t
  rw [Real.exp_sub, Real.exp_log (timeVarDoobH_pos _ _ _ _),
    Real.exp_log (timeVarDoobH_pos _ _ _ _), hW0, add_zero] at h1
  exact h1

/-- Martingale property of `hW.stochasticExp (timeVarControlDrift sgn T x₀ W T₀)` stopped at `T₀`
and coincidence of `timeVarDoobMeasure` with `girsanovMeasure`. -/
theorem timeVarDoobMeasure_eq_girsanovMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) {T₀ : ℝ≥0} (hT₀ : (T₀ : ℝ) < T) :
    let H := timeVarControlDrift sgn T x₀ W T₀
    LocallyBrownianIntegrable ℱ P H ∧
      Martingale (fun t ↦ hW.stochasticExp H (min t T₀)) ℱ P ∧
      timeVarDoobMeasure P sgn T x₀ W T₀ = girsanovMeasure P (hW.stochasticExp H) T₀ := by
  intro H
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH_loc := locallyBrownianIntegrable_timeVarControlDrift P
    (fun t ↦ (hW.adapted t).stronglyMeasurable) hW_cont sgn T x₀ hT₀
  have hratio := timeVarDoobH_ratio_eq_stochasticExp hW hW_cont hsgn x₀ hT₀
  have hZ_mart : Martingale (fun t ↦ hW.stochasticExp H (min t T₀)) ℱ P := by
    refine ⟨fun t ↦
      ((hW.isStronglyPredictable_stochasticExp hH_loc.isStronglyPredictable).stronglyAdapted
        (min t T₀)).mono (ℱ.mono (min_le_left t T₀)), fun s t hst ↦ ?_⟩
    have hZ_t : hW.stochasticExp H (min t T₀) =ᵐ[P]
        fun ω ↦ timeVarDoobH sgn T (min t T₀ : ℝ) (x₀ + W (min t T₀) ω) /
          timeVarDoobH sgn T 0 x₀ :=
      (hratio.ae_eq_eval (min t T₀)).symm.mono fun ω hω ↦ by
        simpa [min_eq_left (min_le_right t T₀)] using hω
    have hZ_s : hW.stochasticExp H (min s T₀) =ᵐ[P]
        fun ω ↦ timeVarDoobH sgn T (min s T₀ : ℝ) (x₀ + W (min s T₀) ω) /
          timeVarDoobH sgn T 0 x₀ :=
      (hratio.ae_eq_eval (min s T₀)).symm.mono fun ω hω ↦ by
        simpa [min_eq_left (min_le_right s T₀)] using hω
    refine (condExp_congr_ae hZ_t).trans ?_
    by_cases hs : s ≤ T₀
    · have hle : s ≤ min t T₀ := le_min hst hs
      have hlt : (min t T₀ : ℝ) < T :=
        lt_of_le_of_lt (NNReal.coe_le_coe.mpr (min_le_right t T₀)) hT₀
      refine (condExp_timeVarDoobH_ratio hW hsgn x₀ hle hlt).trans ?_
      filter_upwards [hZ_s] with ω hω
      rw [min_eq_left hs]
      rw [min_eq_left hs, min_eq_left (NNReal.coe_le_coe.mpr hs)] at hω
      exact hω.symm
    · have hT_le : T₀ ≤ s := le_of_not_ge hs
      have hmin_t : min t T₀ = T₀ := min_eq_right (hT_le.trans hst)
      have hmin_s : min s T₀ = T₀ := min_eq_right hT_le
      have hmin_tR : min (t : ℝ) (T₀ : ℝ) = (T₀ : ℝ) :=
        min_eq_right (NNReal.coe_le_coe.mpr (hT_le.trans hst))
      have hmin_sR : min (s : ℝ) (T₀ : ℝ) = (T₀ : ℝ) :=
        min_eq_right (NNReal.coe_le_coe.mpr hT_le)
      rw [hmin_t, hmin_tR]
      have hsm : StronglyMeasurable[ℱ s]
          (fun ω ↦ timeVarDoobH sgn T (T₀ : ℝ) (x₀ + W T₀ ω) / timeVarDoobH sgn T 0 x₀) :=
        ((((measurable_timeVarDoobH sgn T (T₀ : ℝ)).comp
          (measurable_const.add (hW.adapted T₀))).div_const _).stronglyMeasurable).mono
            (ℱ.mono hT_le)
      refine (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s) hsm
        (integrable_timeVarDoobH_ratio hW.toIsPreBrownianReal sgn T x₀ T₀))).trans ?_
      filter_upwards [hZ_s] with ω hω
      rw [hmin_s]
      rw [hmin_s, hmin_sR] at hω
      exact hω.symm
  have hQ_eq : timeVarDoobMeasure P sgn T x₀ W T₀ = girsanovMeasure P (hW.stochasticExp H) T₀ := by
    rw [timeVarDoobMeasure_def, girsanovMeasure_def]
    refine withDensity_congr_ae ((hratio.ae_eq_eval T₀).mono fun ω hω ↦ ?_)
    simp only [min_self] at hω
    exact congrArg ENNReal.ofReal hω
  exact ⟨hH_loc, hZ_mart, hQ_eq⟩

/-- **Proposition 1 Girsanov bridge (Section 2, Eqs. (14)–(15))**: under
the horizon-$T_0$ Doob measure $Q_{T_0} =
\mathrm{timeVarDoobMeasure}\;P\;\mathrm{sgn}\;T\;x_0\;W\;T_0$
($T_0 < T$):
1. The drift-compensated process $\widetilde{W}_t = W_t - \int_0^{t \wedge T_0}
   \mathrm{timeVarDrift}(\mathrm{sgn}, T, s, x_0 + W_s)\,\mathrm{d}s$ is a continuous filtered
   Brownian motion on $(\mathcal{F}, Q_{T_0})$.
2. For $Q_{T_0}$-a.e. $\omega$, the path $t \mapsto x_0 + W_t(\omega)$ solves Proposition 1's
   pathwise SDE `SolvesTimeInhomogAdditiveSDE (timeVarDrift sgn T) T₀ x₀` driven by
   $\widetilde{W}$.
3. At every intermediate time $t \in (0, T_0]$, the marginal law of $x_0 + W_t$ under $Q_{T_0}$ has
   density `timeVarTPD` and coincides with Azzalini's `extendedSkewNormalMeasure`. -/
theorem timeVar_girsanov_sde_and_law {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) {T₀ : ℝ≥0} (hT₀ : (T₀ : ℝ) < T) :
    let H := timeVarControlDrift sgn T x₀ W T₀
    let Q := timeVarDoobMeasure P sgn T x₀ W T₀
    let W_tilde := girsanovDrift W H T₀
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ W_tilde Q ∧ IsBrownianReal W_tilde Q ∧
      (∀ᵐ ω ∂Q, SolvesTimeInhomogAdditiveSDE (timeVarDrift sgn T) (T₀ : ℝ) x₀
        (fun r ↦ W_tilde r.toNNReal ω) (fun r ↦ x₀ + W r.toNNReal ω)) ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ T₀ →
        Q.map (fun ω ↦ x₀ + W t ω) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (timeVarTPD sgn T x₀ (t : ℝ) x)) ∧
        Q.map (fun ω ↦ x₀ + W t ω) =
          extendedSkewNormalMeasure x₀ (Real.sqrt (t : ℝ))
            (sgn * Real.sqrt ((t : ℝ) / (T - (t : ℝ)))) (sgn * x₀ / Real.sqrt T) := by
  intro H Q W_tilde
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hW_cont
  obtain ⟨hH_loc, hZ_mart, hQ_eq⟩ := timeVarDoobMeasure_eq_girsanovMeasure hW hW_cont hsgn x₀ hT₀
  obtain ⟨hQ_prob, hQP, hPQ, hWQ⟩ := hW.isFilteredPreBrownianReal_girsanovDrift hc hH_loc hZ_mart
  have hBQ := hW.isBrownianReal_girsanovDrift hc hH_loc hZ_mart
  rw [← hQ_eq] at hQ_prob hQP hPQ hWQ hBQ
  refine ⟨hQ_prob, hQP, hPQ, hWQ, hBQ, ?_, fun t ht0 htT₀ ↦ ?_⟩
  · filter_upwards [hQP (hW.eval_zero_ae_eq_zero)] with ω hW0
    refine ⟨(continuous_const.add ((hW_cont ω).comp continuous_real_toNNReal)).continuousOn,
      fun r hr ↦ ?_⟩
    have hr_nn : r.toNNReal ≤ T₀ := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have htilde : W_tilde r.toNNReal ω =
        W r.toNNReal ω - ∫ s in Ioc 0 r.toNNReal, H s ω ∂nnvolume := by
      simp [W_tilde, girsanovDrift_apply, min_eq_left hr_nn]
    have hint_eq : ∫ s in Ioc 0 r.toNNReal, H s ω ∂nnvolume =
        ∫ u in (0 : ℝ)..r, timeVarDrift sgn T u (x₀ + W u.toNNReal ω) := by
      have hcongr : ∫ s in Ioc 0 r.toNNReal, H s ω ∂nnvolume =
          ∫ s in Ioc 0 r.toNNReal, timeVarDrift sgn T (s : ℝ) (x₀ + W (s : ℝ).toNNReal ω)
            ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          simp [H, timeVarControlDrift_def, hs.2.trans hr_nn, Real.toNNReal_coe]
      rw [hcongr, integral_nnvolume_Ioc_eq_intervalIntegral
        (fun u ↦ timeVarDrift sgn T u (x₀ + W u.toNNReal ω)) r.toNNReal,
        Real.coe_toNNReal r hr.1]
    have hW0_tilde : W_tilde 0 ω = 0 := by simp [W_tilde, girsanovDrift_apply, hW0]
    dsimp only
    rw [Real.toNNReal_zero, hW0_tilde, sub_zero, htilde, hint_eq]
    ring
  · have htT : (t : ℝ) < T := lt_of_le_of_lt (NNReal.coe_le_coe.mpr htT₀) hT₀
    have hWt_meas : Measurable (W t) := (hW.adapted t).mono (ℱ.le t) le_rfl
    have hX_meas : Measurable (fun ω ↦ x₀ + W t ω) := measurable_const.add hWt_meas
    have hmap_eq : Q.map (fun ω ↦ x₀ + W t ω) =
        (timeVarDoobMeasure P sgn T x₀ W t).map (fun ω ↦ x₀ + W t ω) := by
      ext A hA
      have hpre_Ft : MeasurableSet[ℱ t] ((fun ω ↦ x₀ + W t ω) ⁻¹' A) :=
        (measurable_const.add (hW.adapted t)) hA
      have hpre : MeasurableSet ((fun ω ↦ x₀ + W t ω) ⁻¹' A) := ℱ.le t _ hpre_Ft
      rw [Measure.map_apply hX_meas hA, Measure.map_apply hX_meas hA]
      dsimp only [Q]
      rw [timeVarDoobMeasure_def, timeVarDoobMeasure_def,
        withDensity_apply _ hpre, withDensity_apply _ hpre,
        ← ofReal_integral_eq_lintegral_ofReal
          (integrable_timeVarDoobH_ratio hW.toIsPreBrownianReal sgn T x₀ T₀).integrableOn
          (.of_forall fun _ ↦ div_nonneg (timeVarDoobH_nonneg _ _ _ _)
            (timeVarDoobH_nonneg _ _ _ _)),
        ← ofReal_integral_eq_lintegral_ofReal
          (integrable_timeVarDoobH_ratio hW.toIsPreBrownianReal sgn T x₀ t).integrableOn
          (.of_forall fun _ ↦ div_nonneg (timeVarDoobH_nonneg _ _ _ _)
            (timeVarDoobH_nonneg _ _ _ _))]
      congr 1
      have hcond := condExp_timeVarDoobH_ratio hW hsgn x₀ htT₀ hT₀
      rw [← setIntegral_condExp (ℱ.le t)
        (integrable_timeVarDoobH_ratio hW.toIsPreBrownianReal sgn T x₀ T₀) hpre_Ft]
      exact setIntegral_congr_ae hpre (hcond.mono fun _ hω _ ↦ hω)
    rw [hmap_eq]
    exact map_timeVarDoobMeasure_eq hW.toIsPreBrownianReal hsgn x₀ ht0 htT hWt_meas

/-- **Exact Dai Pra quadratic-energy identity**: under the horizon-$T_0$ Doob measure
$Q^* = \mathrm{timeVarDoobMeasure}\;P\;\mathrm{sgn}\;T\;x_0\;W\;T_0$, the optimal feedback control
$u^* = \mathrm{timeVarControlDrift}\;\mathrm{sgn}\;T\;x_0\;W\;T_0$ has finite expected
quadratic energy and satisfies
$$D_{\mathrm{KL}}(Q^* \parallel P) = \mathrm{ofReal}\!\left(\tfrac{1}{2}\,\mathbb{E}_{Q^*}
  \!\left[\int_0^{T_0} (u^*_s)^2\,\mathrm{d}s\right]\right).$$ -/
theorem klDiv_timeVarDoobMeasure_eq_half_integral_quadVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) {T₀ : ℝ≥0} (hT₀ : (T₀ : ℝ) < T) :
    let H := timeVarControlDrift sgn T x₀ W T₀
    let Q := timeVarDoobMeasure P sgn T x₀ W T₀
    Integrable (itoQuadVar H T₀) Q ∧
      klDiv Q P = ENNReal.ofReal ((1 / 2) * ∫ ω, itoQuadVar H T₀ ω ∂Q) := by
  intro H Q
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hW_cont
  obtain ⟨hH_loc, hZ_mart, hQ_eq⟩ := timeVarDoobMeasure_eq_girsanovMeasure hW hW_cont hsgn x₀ hT₀
  obtain ⟨hQ_prob, hQP, -, hWQ, hBQ, -, -⟩ :=
    timeVar_girsanov_sde_and_law hW hW_cont hsgn x₀ hT₀
  let W_tilde := girsanovDrift W H T₀
  have hW_adap : StronglyAdapted ℱ W := fun t ↦ (hW.adapted t).stronglyMeasurable
  have hW_pred : IsStronglyPredictable ℱ W := hW_adap.isStronglyPredictable_of_continuous hW_cont
  have hH_bi_Q : BrownianIntegrable ℱ Q H := by
    refine ⟨hH_loc.isStronglyPredictable, fun S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have haesm := (hH_loc.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (μ := (nnvolume.restrict (Ioc 0 S)).prod Q)
    refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _),
      lintegral_prod _ (haesm.aemeasurable.pow_const 2).ennreal_ofReal]
    let M : ℝ := (timeVarDoobH sgn T 0 x₀)⁻¹
    let a : ℝ := (√(T - (T₀ : ℝ)))⁻¹ * inverseMillsRatio 0 +
      ((√(T - (T₀ : ℝ)))⁻¹) ^ 2 * |x₀|
    let b : ℝ := ((√(T - (T₀ : ℝ)))⁻¹) ^ 2
    have hM_nn : 0 ≤ M := inv_nonneg.mpr (timeVarDoobH_nonneg _ _ _ _)
    have hpt (s : ℝ≥0) (ω : Ω) : (H s ω) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 * (W s ω) ^ 2 := by
      by_cases hs : s ≤ T₀
      · have habs := abs_timeVarDrift_le hsgn hT₀ (NNReal.coe_le_coe.mpr hs) (x₀ + W s ω)
        have htri : |x₀ + W s ω| ≤ |x₀| + |W s ω| := abs_add_le x₀ (W s ω)
        have hlin : |H s ω| ≤ a + b * |W s ω| := by
          rw [show H s ω = timeVarDrift sgn T (s : ℝ) (x₀ + W s ω) by
            simp [H, timeVarControlDrift_def, hs]]
          have h1 : (√(T - (T₀ : ℝ)))⁻¹ * (inverseMillsRatio 0 +
                (√(T - (T₀ : ℝ)))⁻¹ * |x₀ + W s ω|) ≤
              (√(T - (T₀ : ℝ)))⁻¹ * (inverseMillsRatio 0 +
                (√(T - (T₀ : ℝ)))⁻¹ * (|x₀| + |W s ω|)) := by gcongr
          calc |timeVarDrift sgn T (s : ℝ) (x₀ + W s ω)|
              ≤ _ := habs
            _ ≤ _ := h1
            _ = a + b * |W s ω| := by dsimp only [a, b]; ring
        have hsq1 : (H s ω) ^ 2 ≤ (a + b * |W s ω|) ^ 2 := by
          rw [← sq_abs (H s ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) hlin 2
        have hsq2 : (a + b * |W s ω|) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 * (W s ω) ^ 2 := by
          have := sq_nonneg (a - b * |W s ω|)
          have hwb : |W s ω| ^ 2 = (W s ω) ^ 2 := sq_abs (W s ω)
          nlinarith
        exact hsq1.trans hsq2
      · rw [show H s ω = 0 by simp [H, timeVarControlDrift_def, hs], zero_pow two_ne_zero]
        positivity
    have hdens_le : ∀ ω : Ω, ENNReal.ofReal (timeVarDoobH sgn T (T₀ : ℝ) (x₀ + W T₀ ω) /
        timeVarDoobH sgn T 0 x₀) ≤ ENNReal.ofReal M := fun ω ↦ ENNReal.ofReal_le_ofReal (by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left hM_nn (timeVarDoobH_lt_one _ _ _ _).le)
    refine (setLIntegral_mono (g := fun _ ↦ ENNReal.ofReal (M * (2 * a ^ 2 + 2 * b ^ 2 * (S : ℝ))))
      measurable_const fun s hs ↦ ?_).trans_lt
      (by rw [setLIntegral_const, nnvolume_Ioc, tsub_zero]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
    have hHs_meas : Measurable (fun ω ↦ ENNReal.ofReal ((H s ω) ^ 2)) :=
      (((hH_loc.isStronglyPredictable.stronglyAdapted s).mono (ℱ.le s)).measurable.pow_const
        2).ennreal_ofReal
    have hQ_dens_meas : Measurable (fun ω ↦ ENNReal.ofReal (timeVarDoobH sgn T (T₀ : ℝ)
        (x₀ + W T₀ ω) / timeVarDoobH sgn T 0 x₀)) :=
      (((measurable_timeVarDoobH sgn T (T₀ : ℝ)).comp (measurable_const.add
        ((hW.adapted T₀).mono (ℱ.le T₀) le_rfl))).div_const _).ennreal_ofReal
    change ∫⁻ ω, ENNReal.ofReal ((H s ω) ^ 2) ∂Q ≤ _
    dsimp only [Q]
    rw [timeVarDoobMeasure_def, lintegral_withDensity_eq_lintegral_mul P hQ_dens_meas hHs_meas]
    calc ∫⁻ ω, ENNReal.ofReal (timeVarDoobH sgn T (T₀ : ℝ) (x₀ + W T₀ ω) /
            timeVarDoobH sgn T 0 x₀) * ENNReal.ofReal ((H s ω) ^ 2) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal M * ENNReal.ofReal (2 * a ^ 2 + 2 * b ^ 2 * (W s ω) ^ 2) ∂P :=
          lintegral_mono fun ω ↦ mul_le_mul' (hdens_le ω) (ENNReal.ofReal_le_ofReal (hpt s ω))
      _ = ENNReal.ofReal M * ∫⁻ ω, ENNReal.ofReal (2 * a ^ 2 + 2 * b ^ 2 * (W s ω) ^ 2) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (M * (2 * a ^ 2 + 2 * b ^ 2 * (s : ℝ))) := by
          have hWsq_int : Integrable (fun ω ↦ (W s ω) ^ 2) P :=
            (hW.memLp_eval s (by simp)).integrable_sq
          have hWsq : Integrable (fun ω ↦ 2 * a ^ 2 + 2 * b ^ 2 * (W s ω) ^ 2) P :=
            (integrable_const _).add (hWsq_int.const_mul (2 * b ^ 2))
          have hWsq_val : ∫ ω, (W s ω) ^ 2 ∂P = (s : ℝ) := by
            have hcomp := (hW.hasLaw_eval s).integral_comp
              (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
            simpa [TauCeti.Probability.integral_sq_gaussianReal] using hcomp
          rw [← ofReal_integral_eq_lintegral_ofReal hWsq (.of_forall fun _ ↦ by positivity),
            integral_add (integrable_const _) (hWsq_int.const_mul _),
            integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
            hWsq_val, ← ENNReal.ofReal_mul hM_nn]
      _ ≤ ENNReal.ofReal (M * (2 * a ^ 2 + 2 * b ^ 2 * (S : ℝ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs.2)
              (mul_nonneg zero_le_two (sq_nonneg b))) _) hM_nn)
  have hqv_int_Q : Integrable (itoQuadVar H T₀) Q := by
    have hsq := (hH_bi_Q.memLp_timeMeasure T₀).integrable_sq.integral_prod_right
    exact hsq.congr (.of_forall fun ω ↦ by
      dsimp only; rw [itoQuadVar_apply, timeMeasure_def, ← nnvolume_def]; rfl)
  have hX_Q : IsItoProcess ℱ W_tilde Q (fun t ω ↦ x₀ + W t ω) H 1 := by
    have hH_loc_Q : LocallyBrownianIntegrable ℱ Q H := hH_bi_Q.locallyBrownianIntegrable
    refine ⟨hWQ, hBQ.2,
      stronglyMeasurable_const.add hW_pred,
      hQP (hc.mono fun _ hω ↦ continuous_const.add hω),
      hH_loc.isStronglyPredictable, hH_loc_Q.ae_integrableOn,
      (locallyBrownianIntegrable_const_iff (P := Q)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hQP (hW.eval_zero_ae_eq_zero),
      hWQ.localItoIntegral_one_indist hBQ.2] with ω hW0 h1 t
    rw [hW0, add_zero, h1 t]
    have hcut_int : ∫ s in Ioc 0 t, H s ω ∂nnvolume = ∫ s in Ioc 0 (min t T₀), H s ω ∂nnvolume := by
      have hfun : (fun s : ℝ≥0 ↦ H s ω) = (Iic T₀).indicator (fun s ↦ H s ω) := by
        ext s; simp only [Set.indicator_apply, mem_Iic, H, timeVarControlDrift_def]
        split_ifs <;> rfl
      rw [hfun, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      simp [hs.2.trans (min_le_right t T₀)]
    rw [hcut_int]
    change x₀ + W t ω = x₀ + (∫ s in Ioc 0 (min t T₀), H s ω ∂nnvolume) + girsanovDrift W H T₀ t ω
    rw [girsanovDrift_apply]; ring
  have hL_Q := isItoProcess_log_timeVarDoobH hWQ hBQ.2 hX_Q hsgn hT₀
  have hL_Q_drift : (fun (t : ℝ≥0) ω ↦ (if t ≤ T₀ then timeVarDrift sgn T (t : ℝ) (x₀ + W t ω)
        else 0) * H t ω -
      (1 / 2) * (if t ≤ T₀ then timeVarDrift sgn T (t : ℝ) (x₀ + W t ω) else 0) ^ 2) =
      fun t ω ↦ (1 / 2) * (H t ω) ^ 2 := by
    ext t ω; change H t ω * H t ω - (1 / 2) * (H t ω) ^ 2 = (1 / 2) * (H t ω) ^ 2; ring
  have hL_Q_vol : (fun (t : ℝ≥0) ω ↦ if t ≤ T₀ then timeVarDrift sgn T (t : ℝ) (x₀ + W t ω)
      else 0) = H := rfl
  rw [hL_Q_drift, hL_Q_vol] at hL_Q
  have hlog_eq_Q : (fun ω ↦ Real.log (timeVarDoobH sgn T (T₀ : ℝ) (x₀ + W T₀ ω) /
        timeVarDoobH sgn T 0 x₀)) =ᵐ[Q]
      fun ω ↦ (1 / 2) * itoQuadVar H T₀ ω + hWQ.itoIntegral H T₀ ω := by
    filter_upwards [hL_Q.eq_indist, hQP hW.eval_zero_ae_eq_zero,
      hWQ.localItoIntegral_eq_itoIntegral_indist hBQ.2 hH_bi_Q] with ω hω hW0 hito
    have h1 := hω T₀
    simp only [min_self, min_eq_left (zero_le (a := T₀)), NNReal.coe_zero,
      min_eq_left T₀.coe_nonneg, sub_self, zero_add, hW0, add_zero] at h1
    rw [Real.log_div (timeVarDoobH_ne_zero _ _ _ _) (timeVarDoobH_ne_zero _ _ _ _),
      h1, integral_const_mul, ← itoQuadVar_apply, hito T₀]
  have hint_log_Q : ∫ ω, Real.log (timeVarDoobH sgn T (T₀ : ℝ) (x₀ + W T₀ ω) /
      timeVarDoobH sgn T 0 x₀) ∂Q = (1 / 2) * ∫ ω, itoQuadVar H T₀ ω ∂Q := by
    rw [integral_congr_ae hlog_eq_Q,
      integral_add (hqv_int_Q.const_mul (1 / 2))
        ((hWQ.memLp_itoIntegral hBQ.2 hH_bi_Q T₀).integrable one_le_two),
      integral_const_mul, hWQ.integral_itoIntegral_eq_zero hBQ.2 hH_bi_Q T₀, add_zero]
  have hkl_Q := (klDiv_timeVarDoobMeasure_le hW.toIsPreBrownianReal hsgn x₀ hT₀
    ((hW.adapted T₀).mono (ℱ.le T₀) le_rfl) rfl (by
      have := klDiv_girsanovMeasure_le_half_integral_quadVar hW hc hH_loc hZ_mart
        (hQ_eq ▸ hqv_int_Q)
      rw [← hQ_eq] at this; exact this.1)).1
  exact ⟨hqv_int_Q, hkl_Q.trans (congrArg ENNReal.ofReal hint_log_Q)⟩

/-- **Dai Pra stochastic-control optimality**: among all admissible
Girsanov-controlled diffusions `Q_u = girsanovMeasure P (hW.stochasticExp u) T₀` of finite
control energy $\mathbb{E}_{Q_u}[\int_0^{T_0} u_s^2\,\mathrm{d}s] < \infty$ whose terminal
marginal law $(x_0 + W_{T_0})_* Q_u$ matches Proposition 1's extended skew-normal law, the
feedback drift `u* = timeVarControlDrift sgn T x₀ W T₀` uniquely minimizes both
$D_{\mathrm{KL}}(Q_u \parallel P)$ and the quadratic control cost
$\frac{1}{2}\mathbb{E}_{Q_u}[\int_0^{T_0} u_s^2\,\mathrm{d}s]$:
$$\tfrac{1}{2}\mathbb{E}_{Q^*}[\mathrm{itoQuadVar}(u^*)_{T_0}] = D_{\mathrm{KL}}(Q^* \parallel P)
  \le D_{\mathrm{KL}}(Q_u \parallel P)
  \le \tfrac{1}{2}\mathbb{E}_{Q_u}[\mathrm{itoQuadVar}(u)_{T_0}],$$
with $D_{\mathrm{KL}}(Q^* \parallel P) = D_{\mathrm{KL}}(Q_u \parallel P) \iff Q_u = Q^*$. -/
theorem daiPra_optimalControl_timeVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W u : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) {T₀ : ℝ≥0} (hT₀ : (T₀ : ℝ) < T)
    (hu : LocallyBrownianIntegrable ℱ P u)
    (hZu_mart : Martingale (fun t ↦ hW.stochasticExp u (min t T₀)) ℱ P)
    (hEu_int : Integrable (itoQuadVar u T₀) (girsanovMeasure P (hW.stochasticExp u) T₀))
    (hmap : (girsanovMeasure P (hW.stochasticExp u) T₀).map (fun ω ↦ x₀ + W T₀ ω) =
      (timeVarDoobMeasure P sgn T x₀ W T₀).map (fun ω ↦ x₀ + W T₀ ω)) :
    let uStar := timeVarControlDrift sgn T x₀ W T₀
    let QStar := timeVarDoobMeasure P sgn T x₀ W T₀
    let Qu := girsanovMeasure P (hW.stochasticExp u) T₀
    klDiv QStar P = ENNReal.ofReal ((1 / 2) * ∫ ω, itoQuadVar uStar T₀ ω ∂QStar) ∧
      klDiv QStar P ≤ klDiv Qu P ∧
      klDiv Qu P ≤ ENNReal.ofReal ((1 / 2) * ∫ ω, itoQuadVar u T₀ ω ∂Qu) ∧
      (1 / 2) * ∫ ω, itoQuadVar uStar T₀ ω ∂QStar ≤ (1 / 2) * ∫ ω, itoQuadVar u T₀ ω ∂Qu ∧
      (klDiv QStar P = klDiv Qu P ↔ Qu = QStar) := by
  intro uStar QStar Qu
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hW_cont
  obtain ⟨hQu_prob, -, -, -⟩ := hW.isFilteredPreBrownianReal_girsanovDrift hc hu hZu_mart
  obtain ⟨hQu_fin, hQu_le⟩ :=
    klDiv_girsanovMeasure_le_half_integral_quadVar hW hc hu hZu_mart hEu_int
  have hQStar_eq := (klDiv_timeVarDoobMeasure_eq_half_integral_quadVar hW hW_cont hsgn x₀ hT₀).2
  have hproj := klDiv_timeVarDoobMeasure_le hW.toIsPreBrownianReal hsgn x₀ hT₀
    ((hW.adapted T₀).mono (ℱ.le T₀) le_rfl) hmap hQu_fin
  have hreal_le : (1 / 2) * ∫ ω, itoQuadVar uStar T₀ ω ∂QStar ≤
      (1 / 2) * ∫ ω, itoQuadVar u T₀ ω ∂Qu := by
    have h1 : ENNReal.ofReal ((1 / 2) * ∫ ω, itoQuadVar uStar T₀ ω ∂QStar) ≤
        ENNReal.ofReal ((1 / 2) * ∫ ω, itoQuadVar u T₀ ω ∂Qu) :=
      hQStar_eq ▸ hproj.2.1.trans hQu_le
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (integral_nonneg fun ω ↦ by
        rw [itoQuadVar_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _))).mp h1
  exact ⟨hQStar_eq, hproj.2.1, hQu_le, hreal_le, hproj.2.2⟩

/-- **Section 4.3 $\mathcal{B}$-SDE branch superposition (Eq. (35))**: mixing the two
Girsanov-tilted measures `Q⁻` and `Q⁺` with weights $p_\pm(x_0, T) = \Phi(\pm x_0 / \sqrt{T})$
recovers the reference Brownian law `P`, while under each branch measure `Q^{sgn}` the coordinate
process $x_0 + W_t$ solves the $\mathrm{sgn}$-branch SDE driven by a `Q^{sgn}`-Brownian motion with
extended skew-normal marginals. -/
theorem timeVarBernoulliMixture_branch_sde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {T : ℝ} (x₀ : ℝ) {T₀ : ℝ≥0} (hT₀ : (T₀ : ℝ) < T) :
    (timeVarBernoulliMixture P T x₀ W T₀).map Prod.snd = P ∧
      ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        let H := timeVarControlDrift sgn T x₀ W T₀
        let Q := timeVarDoobMeasure P sgn T x₀ W T₀
        let W_tilde := girsanovDrift W H T₀
        IsFilteredPreBrownianReal ℱ W_tilde Q ∧ IsBrownianReal W_tilde Q ∧
          (∀ᵐ ω ∂Q, SolvesTimeInhomogAdditiveSDE (timeVarDrift sgn T) (T₀ : ℝ) x₀
            (fun r ↦ W_tilde r.toNNReal ω) (fun r ↦ x₀ + W r.toNNReal ω)) := by
  refine ⟨(timeVarBernoulliMixture_snd hW x₀ hT₀).1, fun sgn hsgn ↦ ?_⟩
  obtain ⟨-, -, -, hWQ, hBQ, hsde, -⟩ := timeVar_girsanov_sde_and_law hW hW_cont hsgn x₀ hT₀
  exact ⟨hWQ, hBQ, hsde⟩

end Prop1GirsanovAndDaiPra

end Papers.arxiv_2301_09225

end
