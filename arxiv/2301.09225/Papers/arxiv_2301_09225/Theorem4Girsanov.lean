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
public import Papers.arxiv_2301_09225.OUMartingaleTransform
public import Papers.arxiv_2301_09225.StationarityReversingOU

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2301_09225.GirsanovEntropy
import Papers.arxiv_2301_09225.NoiseAndOrnsteinUhlenbeck
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Process.StochasticInterval

/-!
# Stationarity-Reversing OU Girsanov Bridge, Dai Pra Control, and Repulsive OU

Formalizes the continuous-time Girsanov change-of-measure formulation, Dai Pra quadratic-energy
stochastic-control optimality, $\mathcal{B}$-SDE branch superposition, and repulsive
Ornstein–Uhlenbeck harmonic Girsanov bridge for the stationarity-reversing OU Doob
$h$-transforms extending Section 2 and Section 4.2 / Appendix D of Max-Olivier Hongler and
Daniele Rinaldo, *Skew-Normal Diffusions*
(`arXiv:2301.09225 (v4)`, dated 2025-11-19), under standard Lean axioms.

## Main declarations

- `ouSkewControlDrift`, `ouSkewControlDrift_def`, `ouSkewDoobH_ratio_eq_stochasticExp`,
  `ouSkewDoobMeasure_eq_girsanovMeasure`, `ouSkew_girsanov_sde_and_law`: stationarity-reversing OU
  Girsanov bridge.
- `klDiv_ouSkewDoobMeasure_eq_half_integral_quadVar`, `daiPra_optimalControl_ouSkew`: exact
  quadratic-energy identity and Dai Pra stochastic-control optimality.
- `ouSkewBernoulliMixture_branch_sde`: $\mathcal{B}$-SDE branch superposition.
- `hRepulsiveControlDrift`, `hRepulsiveControlDrift_def`, `hRepulsiveOUDoobMeasure`,
  `hRepulsiveOUDoobMeasure_def`, `hRepulsiveOU_ratio_eq_stochasticExp`,
  `repulsiveOU_girsanov_sde_and_law`: time-independent harmonic Girsanov bridge from
  `repulsiveOUProcess`.

## Source correspondence

- Extends Section 2 and Section 4.2 / Appendix D of
  `skn_new_version_final.tex` (`arXiv:2301.09225 (v4)`,
  2025-11-19).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real InformationTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2301_09225

section Helpers

private lemma continuous_ouNoiseXProcess_nnreal {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (c x₀ : ℝ) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦ ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) (t : ℝ)) := by
  let w : ℝ → ℝ := fun r ↦ W r.toNNReal ω
  have hw : Continuous w := (hW_cont ω).comp continuous_real_toNNReal
  have heq : ouNoiseXProcess c x₀ w = fun t ↦ x₀ * rexp (-c * t) + w t -
      c * (rexp (-c * t) * ∫ s in (0 : ℝ)..t, rexp (c * s) * w s) := funext fun t ↦ by
    rw [ouNoiseXProcess_def, ← intervalIntegral.integral_const_mul (rexp (-c * t))]
    congr 2; exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hreal : Continuous (ouNoiseXProcess c x₀ w) := by
    rw [heq]
    have hprim : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, rexp (c * s) * w s) :=
      intervalIntegral.continuous_primitive (fun a b ↦ ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).mul hw).intervalIntegrable a b) 0
    have hexp : Continuous (fun t : ℝ ↦ rexp (-c * t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact ((continuous_const.mul hexp).add hw).sub (continuous_const.mul (hexp.mul hprim))
  exact hreal.comp NNReal.continuous_coe

private lemma ouNoiseXProcess_zero_eq {Ω : Type*} (c x₀ : ℝ) {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW0 : W 0 ω = 0) : ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) 0 = x₀ := by
  rw [ouNoiseXProcess_def, mul_zero, Real.exp_zero, mul_one, Real.toNNReal_zero, hW0, add_zero,
    intervalIntegral.integral_same, mul_zero, sub_zero]

private lemma ouNoiseXProcess_eq_add_nnvolume {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (c x₀ : ℝ) {ω : Ω} (hW0 : W 0 ω = 0) (t : ℝ≥0) :
    ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) (t : ℝ) =
      x₀ + (∫ s in Ioc 0 t,
        -c * ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) (s : ℝ) ∂nnvolume) + W t ω := by
  have hsol := (existsUnique_ouNoiseXProcess c x₀ t.coe_nonneg (Z := fun r ↦ W r.toNNReal ω)
    ((hW_cont ω).comp continuous_real_toNNReal).continuousOn
    (by simpa [Real.toNNReal_zero] using hW0)).1
  have ht := hsol.2 (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  dsimp only at ht
  rw [Real.toNNReal_coe, Real.toNNReal_zero, hW0, sub_zero,
    ← integral_nnvolume_Ioc_eq_intervalIntegral
      (fun r ↦ -c * ouNoiseXProcess c x₀ (fun s ↦ W s.toNNReal ω) r) t] at ht
  exact ht

private lemma stoppedProcess_const_apply {Ω : Type*} (Y : ℝ≥0 → Ω → ℝ) (T₀ t : ℝ≥0) (ω : Ω) :
    MeasureTheory.stoppedProcess Y (fun _ ↦ (T₀ : WithTop ℝ≥0)) t ω = Y (min t T₀) ω := by
  by_cases ht : t ≤ T₀
  · rw [MeasureTheory.stoppedProcess_eq_of_le (τ := fun _ ↦ (T₀ : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr ht), min_eq_left ht]
  · rw [MeasureTheory.stoppedProcess_eq_of_ge (τ := fun _ ↦ (T₀ : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr (le_of_not_ge ht)), min_eq_right (le_of_not_ge ht)]; rfl

private lemma isItoProcess_ouNoiseXProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    (c x₀ : ℝ) :
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) (t : ℝ)
    IsItoProcess ℱ W P X (fun t ω ↦ -c * X t ω) 1 := by
  intro X
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hW_cont
  have hX_cont := continuous_ouNoiseXProcess_nnreal hW_cont c x₀
  have hX_adap : StronglyAdapted ℱ X := fun t ↦
    (stronglyAdapted_stationaryOUProcess c x₀ hW.adapted hW_cont t).stronglyMeasurable
  have hX_pred := hX_adap.isStronglyPredictable_of_continuous hX_cont
  refine ⟨hW, hc, hX_pred, .of_forall hX_cont, stronglyMeasurable_const.mul hX_pred,
    .of_forall fun ω S ↦ integrableOn_nnvolume_Ioc_of_continuous
      (continuous_const.mul (hX_cont ω)) S,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hW.eval_zero_ae_eq_zero, hW.localItoIntegral_one_indist hc] with ω hW0 h1 t
  rw [h1 t, show X 0 ω = x₀ from ouNoiseXProcess_zero_eq c x₀ hW0]
  exact ouNoiseXProcess_eq_add_nnvolume hW_cont c x₀ hW0 t

private lemma locallyBrownianIntegrable_comp_ite_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) {X : ℝ≥0 → Ω → ℝ}
    (hX_adap : StronglyAdapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    {f : ℝ → ℝ} (hf_cont : Continuous f) (T₀ : ℝ≥0) :
    LocallyBrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T₀ then f (X s ω) else 0) := by
  let base : ℝ≥0 → Ω → ℝ := fun s ω ↦ f (X s ω)
  have hbase_cont (ω : Ω) : Continuous (fun s : ℝ≥0 ↦ base s ω) := hf_cont.comp (hX_cont ω)
  have hbase_adap : StronglyAdapted ℱ base := fun s ↦ hf_cont.comp_stronglyMeasurable (hX_adap s)
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T₀ then f (X s ω) else 0) := by
    simpa only [WithTop.coe_le_coe] using MeasureTheory.IsStronglyPredictable.ite_le
      (hbase_adap.isStronglyPredictable_of_continuous hbase_cont) (isStoppingTime_const ℱ T₀)
  refine ⟨hpred, .of_forall fun ω S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 S)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 S)
    (hbase_cont ω).continuousOn
  refine MemLp.of_bound (((hpred.mono ℱ.predictable_le_prod).measurable.comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (max C 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  by_cases hst : s ≤ T₀
  · simp only [hst, ↓reduceIte]; exact (hC s ⟨zero_le, hs.2⟩).trans (le_max_left C 0)
  · simp only [hst, ↓reduceIte, norm_zero]; exact le_max_right C 0

private lemma martingale_stochasticExp_min_of_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W H M : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hH_loc : LocallyBrownianIntegrable ℱ P H)
    (hM : Martingale M ℱ P) (T₀ : ℝ≥0)
    (hind : (fun t ω ↦ M (min t T₀) ω) ≡ᵐ[P] hW.stochasticExp H) :
    Martingale (fun t ↦ hW.stochasticExp H (min t T₀)) ℱ P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨fun t ↦ ((hW.isStronglyPredictable_stochasticExp
    hH_loc.isStronglyPredictable).stronglyAdapted (min t T₀)).mono (ℱ.mono (min_le_left t T₀)),
    fun s t hst ↦ ?_⟩
  have hZ_eq (u : ℝ≥0) : hW.stochasticExp H (min u T₀) =ᵐ[P] M (min u T₀) :=
    (hind.ae_eq_eval (min u T₀)).symm.mono fun ω hω ↦ by
      simpa only [min_eq_left (min_le_right u T₀)] using hω
  refine (condExp_congr_ae (hZ_eq t)).trans ?_
  by_cases hs : s ≤ T₀
  · exact (hM.condExp_ae_eq (le_min hst hs)).trans
      ((hZ_eq s).symm.mono fun ω hω ↦ by simpa only [min_eq_left hs] using hω)
  · have hT_le : T₀ ≤ s := le_of_not_ge hs
    rw [min_eq_right (hT_le.trans hst)]
    exact (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
      ((hM.stronglyAdapted T₀).mono (ℱ.mono hT_le)) (hM.integrable T₀))).trans
      ((hZ_eq s).symm.mono fun ω hω ↦ by simpa only [min_eq_right hT_le] using hω)

private lemma map_withDensity_eq_of_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hM_nn : ∀ t ω, 0 ≤ M t ω) {X : Ω → ℝ} {t T₀ : ℝ≥0}
    (htT₀ : t ≤ T₀) (hX : Measurable[ℱ t] X) :
    (P.withDensity fun ω ↦ ENNReal.ofReal (M T₀ ω)).map X =
      (P.withDensity fun ω ↦ ENNReal.ofReal (M t ω)).map X := by
  have hXm : Measurable X := hX.mono (ℱ.le t) le_rfl
  ext A hA
  have hpre_Ft : MeasurableSet[ℱ t] (X ⁻¹' A) := hX hA
  have hpre : MeasurableSet (X ⁻¹' A) := ℱ.le t _ hpre_Ft
  rw [Measure.map_apply hXm hA, Measure.map_apply hXm hA, withDensity_apply _ hpre,
    withDensity_apply _ hpre,
    ← ofReal_integral_eq_lintegral_ofReal (hM.integrable T₀).integrableOn (.of_forall (hM_nn T₀)),
    ← ofReal_integral_eq_lintegral_ofReal (hM.integrable t).integrableOn (.of_forall (hM_nn t))]
  congr 1; rw [← setIntegral_condExp (ℱ.le t) (hM.integrable T₀) hpre_Ft]
  exact setIntegral_congr_ae hpre ((hM.condExp_ae_eq htT₀).mono fun _ hω _ ↦ hω)

private lemma solvesSDE_ouNoiseXProcess_girsanovDrift {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω)) (c x₀ : ℝ) (T₀ : ℝ≥0) {f b : ℝ → ℝ}
    (hf_cont : Continuous f) (hdrift : ∀ y, -c * y + f y = b y) {ω : Ω} (hW0 : W 0 ω = 0) :
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ ouNoiseXProcess c x₀ (fun r ↦ W r.toNNReal ω) (t : ℝ)
    let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ≤ T₀ then f (X s ω) else 0
    SolvesTimeInhomogAdditiveSDE (fun _ y ↦ b y) (T₀ : ℝ) x₀
      (fun r ↦ girsanovDrift W H T₀ r.toNNReal ω) (fun r ↦ X r.toNNReal ω) := by
  intro X H
  have hX_cont : Continuous (fun r : ℝ ↦ X r.toNNReal ω) :=
    (continuous_ouNoiseXProcess_nnreal hW_cont c x₀ ω).comp continuous_real_toNNReal
  refine ⟨hX_cont.continuousOn, fun r hr ↦ ?_⟩
  have hr_nn : r.toNNReal ≤ T₀ := Real.toNNReal_le_iff_le_coe.mpr hr.2
  have h1 : ∫ s in Ioc 0 r.toNNReal, -c * X s ω ∂nnvolume =
      ∫ u in (0 : ℝ)..r, -c * X u.toNNReal ω := by
    rw [setIntegral_congr_fun measurableSet_Ioc
        (fun s _ ↦ show -c * X s ω = -c * X (s : ℝ).toNNReal ω by simp),
      integral_nnvolume_Ioc_eq_intervalIntegral (fun u ↦ -c * X u.toNNReal ω) r.toNNReal,
      Real.coe_toNNReal r hr.1]
  have hint_H : ∫ s in Ioc 0 r.toNNReal, H s ω ∂nnvolume =
      ∫ u in (0 : ℝ)..r, f (X u.toNNReal ω) := by
    rw [setIntegral_congr_fun measurableSet_Ioc
        (fun s hs ↦ show H s ω = f (X (s : ℝ).toNNReal ω) by simp [H, hs.2.trans hr_nn]),
      integral_nnvolume_Ioc_eq_intervalIntegral (fun u ↦ f (X u.toNNReal ω)) r.toNNReal,
      Real.coe_toNNReal r hr.1]
  have hi1 : IntervalIntegrable (fun u ↦ -c * X u.toNNReal ω) volume 0 r :=
    (continuous_const.mul hX_cont).intervalIntegrable 0 r
  have hi2 : IntervalIntegrable (fun u ↦ f (X u.toNNReal ω)) volume 0 r :=
    (hf_cont.comp hX_cont).intervalIntegrable 0 r
  have hadd : (∫ u in (0 : ℝ)..r, -c * X u.toNNReal ω) + (∫ u in (0 : ℝ)..r, f (X u.toNNReal ω)) =
      ∫ u in (0 : ℝ)..r, b (X u.toNNReal ω) := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun u _ ↦ hdrift (X u.toNNReal ω)
  have hsol_r : X r.toNNReal ω =
      x₀ + (∫ s in Ioc 0 r.toNNReal, -c * X s ω ∂nnvolume) + W r.toNNReal ω :=
    ouNoiseXProcess_eq_add_nnvolume hW_cont c x₀ hW0 r.toNNReal
  dsimp only
  rw [Real.toNNReal_zero, show girsanovDrift W H T₀ 0 ω = 0 by simp [girsanovDrift_apply, hW0],
    sub_zero, girsanovDrift_apply, min_eq_left hr_nn, hint_H, hsol_r, h1]
  linarith [hadd]

private lemma isItoProcess_log_ouDoob {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {X μ : ℝ≥0 → Ω → ℝ} (hX : IsItoProcess ℱ W P X μ 1)
    {sgn lam q : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (hq : q = lam ∨ q = 0)
    (T₀ : ℝ≥0) :
    let F : ℝ → ℝ := fun x ↦ q * x ^ 2 + Real.log (stdGaussianCDF (sgn * √(2 * lam) * x))
    let H : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T₀ then
      2 * q * X t ω + sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * X t ω) else 0
    IsItoProcess ℱ W P
      (fun (t : ℝ≥0) ω ↦ -q * (min t T₀ : ℝ) + F (X (min t T₀) ω) - F (X 0 ω))
      (fun (t : ℝ≥0) ω ↦ H t ω * (μ t ω + (2 * q - lam) * X t ω) - (1 / 2) * (H t ω) ^ 2) H := by
  intro F H
  let a : ℝ := sgn * √(2 * lam)
  have ha2 : a ^ 2 = 2 * lam := by
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    dsimp only [a]; rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt (by positivity)]
  have hq0 : q * (q - lam) = 0 := by rcases hq with rfl | rfl <;> ring
  have hF_cd : ContDiff ℝ 2 F :=
    (contDiff_const.mul (contDiff_id.pow 2)).add
      ((contDiff_stdGaussianCDF.comp (contDiff_const.mul contDiff_id)).log
        fun _ ↦ stdGaussianCDF_ne_zero _)
  have hF_d1 : ∀ x : ℝ, deriv F x = 2 * q * x + a * inverseMillsRatio (a * x) := fun x ↦ by
    have hq_d : HasDerivAt (fun y : ℝ ↦ q * y ^ 2) (2 * q * x) x :=
      (((hasDerivAt_id' x).pow 2).const_mul q).congr_deriv (by ring)
    have hcdf : HasDerivAt (fun y : ℝ ↦ stdGaussianCDF (a * y)) (stdGaussianPDF (a * x) * a) x :=
      (hasDerivAt_stdGaussianCDF (a * x)).comp x (by simpa using (hasDerivAt_id' x).const_mul a)
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (stdGaussianCDF (a * y)))
        (a * inverseMillsRatio (a * x)) x :=
      (hcdf.log (stdGaussianCDF_ne_zero _)).congr_deriv (by rw [inverseMillsRatio_def]; ring)
    exact (hq_d.fun_add hlog).deriv
  have hF_d2 : ∀ x : ℝ, deriv (deriv F) x =
      2 * q - 2 * lam * (a * x * inverseMillsRatio (a * x) +
        inverseMillsRatio (a * x) ^ 2) := fun x ↦ by
    rw [funext hF_d1]
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 * q * y) (2 * q) x := by
      simpa using (hasDerivAt_id' x).const_mul (2 * q)
    have hr : HasDerivAt (fun y : ℝ ↦ inverseMillsRatio (a * y))
        (-inverseMillsRatio (a * x) * (a * x + inverseMillsRatio (a * x)) * a) x :=
      (hasDerivAt_inverseMillsRatio (a * x)).comp x (by simpa using (hasDerivAt_id' x).const_mul a)
    have h2 : HasDerivAt (fun y : ℝ ↦ a * inverseMillsRatio (a * y))
        (-a ^ 2 * (a * x * inverseMillsRatio (a * x) + inverseMillsRatio (a * x) ^ 2)) x :=
      (hr.const_mul a).congr_deriv (by ring)
    rw [(hlin.fun_add h2).deriv, ha2]; ring
  have hdet := isItoProcess_det_contDiff hW hc (g := fun t : ℝ ↦ -q * t)
    (contDiff_const.mul contDiff_id)
  have hF0_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ -F (X 0 ω)) :=
    hF_cd.continuous.neg.comp_stronglyMeasurable (hX.stronglyAdapted_X 0)
  have hstop := ((hdet.add (hX.comp_contDiff hF_cd)).add
    (IsItoProcess.const hW hc hF0_sm)).stoppedProcess (isStoppingTime_const ℱ T₀)
  have hproc : MeasureTheory.stoppedProcess
      (((fun (t : ℝ≥0) (_ : Ω) ↦ -q * (t : ℝ)) + fun t ω ↦ F (X t ω)) +
        fun (_ : ℝ≥0) ω ↦ -F (X 0 ω)) (fun _ ↦ (T₀ : WithTop ℝ≥0)) =
      fun (t : ℝ≥0) ω ↦ -q * (min t T₀ : ℝ) + F (X (min t T₀) ω) - F (X 0 ω) := by
    ext t ω; rw [stoppedProcess_const_apply]
    simp only [Pi.add_apply, NNReal.coe_min, sub_eq_add_neg]
  have hderiv_det : deriv (fun t : ℝ ↦ -q * t) = fun _ ↦ -q := funext fun _ ↦ by simp
  have hdrift : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (T₀ : WithTop ℝ≥0) then
      ((((fun (t : ℝ≥0) (_ : Ω) ↦ deriv (fun r : ℝ ↦ -q * r) (t : ℝ)) +
        fun (t : ℝ≥0) ω ↦ deriv F (X t ω) * μ t ω +
          (1 / 2) * deriv (deriv F) (X t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω ^ 2) : ℝ≥0 → Ω → ℝ) +
        (0 : ℝ≥0 → Ω → ℝ)) t ω else 0) =
      fun t ω ↦ H t ω * (μ t ω + (2 * q - lam) * X t ω) - (1 / 2) * (H t ω) ^ 2 := by
    ext t ω
    simp only [WithTop.coe_le_coe, Pi.add_apply, Pi.zero_apply, Pi.one_apply, add_zero, one_pow,
      mul_one, hderiv_det, H]
    by_cases ht : t ≤ T₀
    · simp only [ht, ↓reduceIte, hF_d1, hF_d2]
      set r := inverseMillsRatio (a * X t ω)
      change -q + ((2 * q * X t ω + a * r) * μ t ω +
          (1 / 2) * (2 * q - 2 * lam * (a * X t ω * r + r ^ 2))) =
        (2 * q * X t ω + a * r) * (μ t ω + (2 * q - lam) * X t ω) -
          (1 / 2) * (2 * q * X t ω + a * r) ^ 2
      linear_combination (1 / 2 * r ^ 2) * ha2 - (2 * X t ω ^ 2) * hq0
    · simp only [ht, ↓reduceIte]; ring
  have hvol : (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (T₀ : WithTop ℝ≥0) then
      ((((0 : ℝ≥0 → Ω → ℝ) + fun (t : ℝ≥0) ω ↦ deriv F (X t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω) :
        ℝ≥0 → Ω → ℝ) + (0 : ℝ≥0 → Ω → ℝ)) t ω else 0) = H := by
    ext t ω
    simp only [WithTop.coe_le_coe, Pi.add_apply, Pi.zero_apply, Pi.one_apply, zero_add, add_zero,
      mul_one, hF_d1, H, a]
  rwa [hproc, hdrift, hvol] at hstop

private lemma log_ouSkewDoobH_eq (sgn lam s x : ℝ) :
    Real.log (ouSkewDoobH sgn lam s x) =
      -lam * s + (lam * x ^ 2 + Real.log (stdGaussianCDF (sgn * √(2 * lam) * x))) := by
  rw [ouSkewDoobH_def,
    Real.log_mul (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _))
      (stdGaussianCDF_ne_zero _),
    Real.log_mul (Real.exp_ne_zero _) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp]
  ring

private lemma sq_ouSkewControl_le {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1)
    (x : ℝ) :
    (2 * lam * x + sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * x)) ^ 2 ≤
      2 * (√(2 * lam) * inverseMillsRatio 0) ^ 2 + 2 * (4 * lam) ^ 2 * x ^ 2 := by
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have habs_u : |sgn * √(2 * lam) * x| = √(2 * lam) * |x| := by
    rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hlip := lipschitzWith_one_inverseMillsRatio.dist_le_mul (sgn * √(2 * lam) * x) 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero, NNReal.coe_one, one_mul, habs_u] at hlip
  have hr_le : inverseMillsRatio (sgn * √(2 * lam) * x) ≤ inverseMillsRatio 0 + √(2 * lam) * |x| :=
    by linarith [(abs_sub_le_iff.mp hlip).1]
  have hlin : |2 * lam * x + sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * x)| ≤
      √(2 * lam) * inverseMillsRatio 0 + 4 * lam * |x| := by
    calc |2 * lam * x + sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * x)|
        ≤ |2 * lam * x| + |sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * x)| :=
          abs_add_le _ _
      _ = 2 * lam * |x| + √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * x) := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * lam), abs_mul, abs_mul, hsgn_abs,
            one_mul, abs_of_nonneg (Real.sqrt_nonneg _),
            abs_of_nonneg (inverseMillsRatio_nonneg _)]
      _ ≤ 2 * lam * |x| + √(2 * lam) * (inverseMillsRatio 0 + √(2 * lam) * |x|) := by gcongr
      _ = √(2 * lam) * inverseMillsRatio 0 + 4 * lam * |x| := by
          linear_combination |x| * Real.mul_self_sqrt (by positivity : 0 ≤ 2 * lam)
  have hsq : (2 * lam * x + sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * x)) ^ 2 ≤
      (√(2 * lam) * inverseMillsRatio 0 + 4 * lam * |x|) ^ 2 :=
    calc (2 * lam * x + sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * x)) ^ 2
        = |2 * lam * x + sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * x)| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (√(2 * lam) * inverseMillsRatio 0 + 4 * lam * |x|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hlin 2
  nlinarith [sq_nonneg (√(2 * lam) * inverseMillsRatio 0 - 4 * lam * |x|), sq_abs x]

end Helpers

/-! ### Stationarity-reversing OU Girsanov bridge, Dai Pra control, and superposition -/

section OUSkewGirsanovAndDaiPra

/-- Horizon-cut optimal feedback control drift
$u^*(s, \omega) = \mathbf{1}_{s \le T_0}\bigl(2\lambda X_s + \mathrm{sgn}\sqrt{2\lambda}\,
r(\mathrm{sgn}\sqrt{2\lambda}\,X_s)\bigr)$ along `stationaryOUProcess`. -/
def ouSkewControlDrift {Ω : Type*} (sgn lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T₀ : ℝ≥0)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  if s ≤ T₀ then
    2 * lam * stationaryOUProcess lam x₀ W s ω +
      sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * stationaryOUProcess lam x₀ W s ω)
  else 0

/-- Definitional formula for `ouSkewControlDrift`. -/
theorem ouSkewControlDrift_def {Ω : Type*} (sgn lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T₀ s : ℝ≥0)
    (ω : Ω) :
    ouSkewControlDrift sgn lam x₀ W T₀ s ω =
      if s ≤ T₀ then
        2 * lam * stationaryOUProcess lam x₀ W s ω +
          sgn * √(2 * lam) *
            inverseMillsRatio (sgn * √(2 * lam) * stationaryOUProcess lam x₀ W s ω)
      else 0 := by rfl

/-- **Doléans–Dade identification for the stationarity-reversing OU Doob $h$-transform**: the
stopped normalized Doob ratio
$h_\pm^\lambda(t \wedge T_0, X_{t \wedge T_0}) / h_\pm^\lambda(0, x_0)$ along
`stationaryOUProcess` is `P`-indistinguishable from
`hW.stochasticExp (ouSkewControlDrift sgn lam x₀ W T₀)`. -/
theorem ouSkewDoobH_ratio_eq_stochasticExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) (T₀ : ℝ≥0) :
    (fun (t : ℝ≥0) ω ↦ ouSkewDoobH sgn lam (min t T₀ : ℝ)
          (stationaryOUProcess lam x₀ W (min t T₀) ω) / ouSkewDoobH sgn lam 0 x₀) ≡ᵐ[P]
      hW.stochasticExp (ouSkewControlDrift sgn lam x₀ W T₀) := by
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hW_cont
  have hX : IsItoProcess ℱ W P (stationaryOUProcess lam x₀ W)
      (fun t ω ↦ -lam * stationaryOUProcess lam x₀ W t ω) 1 :=
    isItoProcess_ouNoiseXProcess hW hW_cont lam x₀
  have hL := isItoProcess_log_ouDoob hW hc hX hlam hsgn (Or.inl rfl) T₀
  have hproc : (fun (t : ℝ≥0) ω ↦ -lam * (min t T₀ : ℝ) + (lam *
        stationaryOUProcess lam x₀ W (min t T₀) ω ^ 2 +
        Real.log (stdGaussianCDF (sgn * √(2 * lam) * stationaryOUProcess lam x₀ W (min t T₀) ω))) -
      (lam * stationaryOUProcess lam x₀ W 0 ω ^ 2 +
        Real.log (stdGaussianCDF (sgn * √(2 * lam) * stationaryOUProcess lam x₀ W 0 ω)))) =
      fun (t : ℝ≥0) ω ↦ Real.log (ouSkewDoobH sgn lam (min t T₀ : ℝ)
        (stationaryOUProcess lam x₀ W (min t T₀) ω)) -
        Real.log (ouSkewDoobH sgn lam 0 (stationaryOUProcess lam x₀ W 0 ω)) := by
    ext t ω; rw [log_ouSkewDoobH_eq, log_ouSkewDoobH_eq]; ring
  have hH_eq : (fun (t : ℝ≥0) ω ↦ if t ≤ T₀ then 2 * lam * stationaryOUProcess lam x₀ W t ω +
      sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * stationaryOUProcess lam x₀ W t ω)
      else 0) = ouSkewControlDrift sgn lam x₀ W T₀ := by
    ext t ω; exact (ouSkewControlDrift_def ..).symm
  have hdrift : (fun (t : ℝ≥0) ω ↦ (if t ≤ T₀ then 2 * lam * stationaryOUProcess lam x₀ W t ω +
        sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * stationaryOUProcess lam x₀ W t ω)
        else 0) * (-lam * stationaryOUProcess lam x₀ W t ω +
          (2 * lam - lam) * stationaryOUProcess lam x₀ W t ω) -
      (1 / 2) * (if t ≤ T₀ then 2 * lam * stationaryOUProcess lam x₀ W t ω +
        sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * stationaryOUProcess lam x₀ W t ω)
        else 0) ^ 2) = fun t ω ↦ -(1 / 2) * (ouSkewControlDrift sgn lam x₀ W T₀ t ω) ^ 2 := by
    ext t ω; rw [ouSkewControlDrift_def]; ring
  dsimp only at hL; rw [hproc, hdrift, hH_eq] at hL
  have hL0 : (fun ω ↦ Real.log (ouSkewDoobH sgn lam (min (0 : ℝ≥0) T₀ : ℝ)
        (stationaryOUProcess lam x₀ W (min (0 : ℝ≥0) T₀) ω)) -
      Real.log (ouSkewDoobH sgn lam 0 (stationaryOUProcess lam x₀ W 0 ω))) =ᵐ[P] 0 :=
    .of_forall fun ω ↦ by simp
  filter_upwards [eq_stochasticExp_of_log_isItoProcess hL hL0, hW.eval_zero_ae_eq_zero]
    with ω hω hW0 t
  have h1 := hω t
  rw [Real.exp_sub, Real.exp_log (ouSkewDoobH_pos _ _ _ _),
    Real.exp_log (ouSkewDoobH_pos _ _ _ _),
    show stationaryOUProcess lam x₀ W 0 ω = x₀ from ouNoiseXProcess_zero_eq lam x₀ hW0] at h1
  exact h1

/-- Martingale property of `hW.stochasticExp (ouSkewControlDrift sgn lam x₀ W T₀)` stopped at `T₀`
and coincidence of `ouSkewDoobMeasure` with `girsanovMeasure`. -/
theorem ouSkewDoobMeasure_eq_girsanovMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) (T₀ : ℝ≥0) :
    let H := ouSkewControlDrift sgn lam x₀ W T₀
    LocallyBrownianIntegrable ℱ P H ∧
      Martingale (fun t ↦ hW.stochasticExp H (min t T₀)) ℱ P ∧
      ouSkewDoobMeasure P sgn lam x₀ W T₀ = girsanovMeasure P (hW.stochasticExp H) T₀ := by
  intro H
  have hf_cont : Continuous (fun x : ℝ ↦
      2 * lam * x + sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * x)) :=
    (continuous_const.mul continuous_id).add (continuous_const.mul
      (continuous_inverseMillsRatio.comp (continuous_const.mul continuous_id)))
  have hH_loc : LocallyBrownianIntegrable ℱ P H := by
    have h := locallyBrownianIntegrable_comp_ite_le P
      (fun t ↦ (stronglyAdapted_stationaryOUProcess lam x₀ hW.adapted hW_cont t).stronglyMeasurable)
      (continuous_ouNoiseXProcess_nnreal hW_cont lam x₀) hf_cont T₀
    simpa only [← ouSkewControlDrift_def] using h
  have hratio := ouSkewDoobH_ratio_eq_stochasticExp hW hW_cont hlam hsgn x₀ T₀
  have hZ_mart := martingale_stochasticExp_min_of_indist hW hH_loc
    (martingale_ouSkewDoobH_ratio hW hW_cont hlam hsgn x₀) T₀ hratio
  have hQ_eq : ouSkewDoobMeasure P sgn lam x₀ W T₀ = girsanovMeasure P (hW.stochasticExp H) T₀ := by
    rw [ouSkewDoobMeasure_def, girsanovMeasure_def]
    exact withDensity_congr_ae ((hratio.ae_eq_eval T₀).mono fun ω hω ↦ by
      simp only [min_self] at hω; exact congrArg ENNReal.ofReal hω)
  exact ⟨hH_loc, hZ_mart, hQ_eq⟩

/-- **Stationarity-reversing OU Girsanov bridge**: under `ouSkewDoobMeasure`, the
drift-compensated process `girsanovDrift W H T₀` is a continuous filtered Brownian motion,
`stationaryOUProcess lam x₀ W` solves the pathwise SDE with drift `ouSkewDrift sgn lam`, and every
intermediate marginal at $t \in (0, T_0]$ has density `ouSkewPDF` = `extendedSkewNormalMeasure`. -/
theorem ouSkew_girsanov_sde_and_law {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) (T₀ : ℝ≥0) :
    let H := ouSkewControlDrift sgn lam x₀ W T₀
    let Q := ouSkewDoobMeasure P sgn lam x₀ W T₀
    let W_tilde := girsanovDrift W H T₀
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ W_tilde Q ∧ IsBrownianReal W_tilde Q ∧
      (∀ᵐ ω ∂Q, SolvesTimeInhomogAdditiveSDE (fun _ y ↦ ouSkewDrift sgn lam y) (T₀ : ℝ) x₀
        (fun r ↦ W_tilde r.toNNReal ω) (fun r ↦ stationaryOUProcess lam x₀ W r.toNNReal ω)) ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ T₀ →
        Q.map (stationaryOUProcess lam x₀ W t) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (ouSkewPDF sgn lam x₀ (t : ℝ) x)) ∧
        Q.map (stationaryOUProcess lam x₀ W t) =
          extendedSkewNormalMeasure (ouSkewMeanPlus lam x₀ t) (ouSkewStdPlus lam t)
            (sgn * Real.sqrt (Real.exp (2 * lam * t) - 1)) (sgn * Real.sqrt (2 * lam) * x₀) := by
  intro H Q W_tilde
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hW_cont
  obtain ⟨hH_loc, hZ_mart, hQ_eq⟩ := ouSkewDoobMeasure_eq_girsanovMeasure hW hW_cont hlam hsgn x₀ T₀
  obtain ⟨hQ_prob, hQP, hPQ, hWQ⟩ := hW.isFilteredPreBrownianReal_girsanovDrift hc hH_loc hZ_mart
  have hBQ := hW.isBrownianReal_girsanovDrift hc hH_loc hZ_mart
  rw [← hQ_eq] at hQ_prob hQP hPQ hWQ hBQ
  refine ⟨hQ_prob, hQP, hPQ, hWQ, hBQ, ?_, fun t ht0 htT₀ ↦ ?_⟩
  · have hf_cont : Continuous (fun y : ℝ ↦
        2 * lam * y + sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * y)) :=
      (continuous_const.mul continuous_id).add (continuous_const.mul
        (continuous_inverseMillsRatio.comp (continuous_const.mul continuous_id)))
    have hH_eq : H = fun s ω ↦ if s ≤ T₀ then 2 * lam * stationaryOUProcess lam x₀ W s ω +
        sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * stationaryOUProcess lam x₀ W s ω)
        else 0 := by ext s ω; exact ouSkewControlDrift_def ..
    filter_upwards [hQP hW.eval_zero_ae_eq_zero] with ω hW0
    dsimp only [W_tilde]; rw [hH_eq]
    exact solvesSDE_ouNoiseXProcess_girsanovDrift hW_cont lam x₀ T₀ hf_cont
      (fun y ↦ by rw [ouSkewDrift_def]; ring) hW0
  · have hmap_eq : Q.map (stationaryOUProcess lam x₀ W t) =
        (ouSkewDoobMeasure P sgn lam x₀ W t).map (stationaryOUProcess lam x₀ W t) := by
      dsimp only [Q]; rw [ouSkewDoobMeasure_def, ouSkewDoobMeasure_def]
      exact map_withDensity_eq_of_martingale
        (martingale_ouSkewDoobH_ratio hW hW_cont hlam hsgn x₀)
        (fun _ _ ↦ div_nonneg (ouSkewDoobH_nonneg _ _ _ _) (ouSkewDoobH_nonneg _ _ _ _)) htT₀
        (stronglyAdapted_stationaryOUProcess lam x₀ hW.adapted hW_cont t)
    rw [hmap_eq]
    exact map_ouSkewDoobMeasure_eq hW.toIsPreBrownianReal hW_cont hlam hsgn x₀ ht0

/-- **Exact Dai Pra quadratic-energy identity**: under `ouSkewDoobMeasure`, the
optimal feedback control `ouSkewControlDrift` has finite expected quadratic energy and satisfies
$D_{\mathrm{KL}}(Q^* \parallel P) = \mathrm{ofReal}(\frac{1}{2}\mathbb{E}_{Q^*}[\int_0^{T_0}
(u^*_s)^2\,\mathrm{d}s])$. -/
theorem klDiv_ouSkewDoobMeasure_eq_half_integral_quadVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) (T₀ : ℝ≥0) :
    let H := ouSkewControlDrift sgn lam x₀ W T₀
    let Q := ouSkewDoobMeasure P sgn lam x₀ W T₀
    Integrable (itoQuadVar H T₀) Q ∧
      klDiv Q P = ENNReal.ofReal ((1 / 2) * ∫ ω, itoQuadVar H T₀ ω ∂Q) := by
  intro H Q
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hW_cont
  obtain ⟨hH_loc, hZ_mart, hQ_eq⟩ := ouSkewDoobMeasure_eq_girsanovMeasure hW hW_cont hlam hsgn x₀ T₀
  obtain ⟨hQ_prob, hQP, -, hWQ, hBQ, -, hlaw_Q⟩ :=
    ouSkew_girsanov_sde_and_law hW hW_cont hlam hsgn x₀ T₀
  let W_tilde := girsanovDrift W H T₀
  let X := stationaryOUProcess lam x₀ W
  have hX_cont := continuous_ouNoiseXProcess_nnreal hW_cont lam x₀
  have hX_adap : StronglyAdapted ℱ X := fun t ↦
    (stronglyAdapted_stationaryOUProcess lam x₀ hW.adapted hW_cont t).stronglyMeasurable
  have hX_pred := hX_adap.isStronglyPredictable_of_continuous hX_cont
  have hH_bi_Q : BrownianIntegrable ℱ Q H := by
    refine ⟨hH_loc.isStronglyPredictable, fun S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
    have haesm := (hH_loc.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
      (μ := (nnvolume.restrict (Ioc 0 S)).prod Q)
    refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _),
      lintegral_prod _ (haesm.aemeasurable.pow_const 2).ennreal_ofReal]
    let a : ℝ := √(2 * lam) * inverseMillsRatio 0
    let b : ℝ := 4 * lam
    let c₀ : ℝ := (stdGaussianCDF (sgn * √(2 * lam) * x₀))⁻¹
    let M_X : ℝ := c₀ * (ouSkewVarPlus lam (T₀ : ℝ) + (ouSkewMeanPlus lam x₀ (T₀ : ℝ)) ^ 2)
    have hc₀_nn : 0 ≤ c₀ := inv_nonneg.mpr (stdGaussianCDF_nonneg _)
    have hMX_nn : 0 ≤ M_X := mul_nonneg hc₀_nn
      (add_nonneg (ouSkewVarPlus_nonneg hlam T₀.coe_nonneg) (sq_nonneg _))
    have hsq_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) :=
      (measurable_id.pow_const 2).ennreal_ofReal
    refine (setLIntegral_mono (g := fun _ ↦ ENNReal.ofReal (2 * a ^ 2 + 2 * b ^ 2 * M_X))
      measurable_const fun s hs ↦ ?_).trans_lt
      (by rw [setLIntegral_const, nnvolume_Ioc, tsub_zero]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
    change ∫⁻ ω, ENNReal.ofReal ((H s ω) ^ 2) ∂Q ≤ ENNReal.ofReal (2 * a ^ 2 + 2 * b ^ 2 * M_X)
    by_cases hsT : s ≤ T₀
    · have hs0 : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs.1
      have hsT' : (s : ℝ) ≤ (T₀ : ℝ) := NNReal.coe_le_coe.mpr hsT
      have hvp : 0 < ouSkewVarPlus lam (s : ℝ) := ouSkewVarPlus_pos hlam hs0
      have hvp_ne : (ouSkewVarPlus lam (s : ℝ)).toNNReal ≠ 0 := by
        rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ hvp.le]; exact hvp.ne'
      have hsq_le : ∫⁻ ω, ENNReal.ofReal ((X s ω) ^ 2) ∂Q ≤ ENNReal.ofReal M_X := by
        calc ∫⁻ ω, ENNReal.ofReal ((X s ω) ^ 2) ∂Q
            = ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(Q.map (X s)) :=
              (lintegral_map hsq_meas ((hX_adap s).mono (ℱ.le s)).measurable).symm
          _ = ∫⁻ x, ENNReal.ofReal (ouSkewPDF sgn lam x₀ (s : ℝ) x) * ENNReal.ofReal (x ^ 2) := by
              have hpdf_meas : Measurable
                  (fun x : ℝ ↦ ENNReal.ofReal (ouSkewPDF sgn lam x₀ (s : ℝ) x)) := by
                simp_rw [ouSkewPDF_def, ouStationaryPDF_def]
                exact ((measurable_gaussianPDFReal _ _).mul
                  ((measurable_ouSkewDoobH sgn lam (s : ℝ)).div_const _)).ennreal_ofReal
              rw [(hlaw_Q s hs.1 hsT).1,
                lintegral_withDensity_eq_lintegral_mul volume hpdf_meas hsq_meas]
              rfl
          _ ≤ ∫⁻ x, ENNReal.ofReal c₀ * (ENNReal.ofReal (ouRepulsivePDF lam x₀ (s : ℝ) x) *
                ENNReal.ofReal (x ^ 2)) :=
              lintegral_mono fun x ↦ by
                rw [← mul_assoc, ← ENNReal.ofReal_mul hc₀_nn]; gcongr
                rw [ouSkewPDF_eq_repulsive_mul_hRepulsiveOU hlam hs0 sgn x₀ x, hRepulsiveOU_def,
                  hRepulsiveOU_def, div_eq_mul_inv]
                have h1 := mul_le_mul_of_nonneg_right (stdGaussianCDF_lt_one
                  (sgn * √(2 * lam) * x)).le hc₀_nn
                have hnn : 0 ≤ ouRepulsivePDF lam x₀ (s : ℝ) x := gaussianPDFReal_nonneg _ _ _
                dsimp only [c₀] at h1 ⊢; nlinarith
          _ = ENNReal.ofReal c₀ * ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(gaussianReal
                (ouSkewMeanPlus lam x₀ (s : ℝ)) (ouSkewVarPlus lam (s : ℝ)).toNNReal) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                gaussianReal_of_var_ne_zero _ hvp_ne,
                lintegral_withDensity_eq_lintegral_mul volume (measurable_gaussianPDF _ _) hsq_meas]
              rfl
          _ = ENNReal.ofReal (c₀ * (ouSkewVarPlus lam (s : ℝ) +
                (ouSkewMeanPlus lam x₀ (s : ℝ)) ^ 2)) := by
              rw [← ofReal_integral_eq_lintegral_ofReal
                (TauCeti.integrable_pow_gaussianReal _ _ 2) (.of_forall fun _ ↦ sq_nonneg _),
                TauCeti.Probability.integral_sq_gaussianReal, Real.coe_toNNReal _ hvp.le,
                ← ENNReal.ofReal_mul hc₀_nn]
          _ ≤ ENNReal.ofReal M_X := ENNReal.ofReal_le_ofReal (by
              dsimp only [M_X]
              have hv_le : ouSkewVarPlus lam (s : ℝ) ≤ ouSkewVarPlus lam (T₀ : ℝ) := by
                rw [ouSkewVarPlus_def, ouSkewVarPlus_def]; gcongr
              have hm_le : (ouSkewMeanPlus lam x₀ (s : ℝ)) ^ 2 ≤
                  (ouSkewMeanPlus lam x₀ (T₀ : ℝ)) ^ 2 := by
                rw [ouSkewMeanPlus_def, ouSkewMeanPlus_def, mul_pow, mul_pow]; gcongr
              gcongr)
      calc ∫⁻ ω, ENNReal.ofReal ((H s ω) ^ 2) ∂Q
          ≤ ∫⁻ ω, (ENNReal.ofReal (2 * a ^ 2) +
              ENNReal.ofReal (2 * b ^ 2) * ENNReal.ofReal ((X s ω) ^ 2)) ∂Q :=
            lintegral_mono fun ω ↦ by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
                (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              simpa only [H, ouSkewControlDrift_def, X, hsT, ↓reduceIte, a, b] using
                sq_ouSkewControl_le hlam hsgn (X s ω)
        _ = ENNReal.ofReal (2 * a ^ 2) +
              ENNReal.ofReal (2 * b ^ 2) * ∫⁻ ω, ENNReal.ofReal ((X s ω) ^ 2) ∂Q := by
            rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (2 * a ^ 2) + ENNReal.ofReal (2 * b ^ 2) * ENNReal.ofReal M_X := by
            gcongr
        _ = ENNReal.ofReal (2 * a ^ 2 + 2 * b ^ 2 * M_X) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
    · simp only [H, ouSkewControlDrift_def, hsT, ↓reduceIte, zero_pow two_ne_zero,
        ENNReal.ofReal_zero, lintegral_zero]
      exact bot_le
  have hqv_int_Q : Integrable (itoQuadVar H T₀) Q :=
    ((hH_bi_Q.memLp_timeMeasure T₀).integrable_sq.integral_prod_right).congr (.of_forall fun ω ↦ by
      dsimp only; rw [itoQuadVar_apply, timeMeasure_def, ← nnvolume_def]; rfl)
  have hX_Q : IsItoProcess ℱ W_tilde Q X (fun t ω ↦ -lam * X t ω + H t ω) 1 := by
    have hH_loc_Q := hH_bi_Q.locallyBrownianIntegrable
    refine ⟨hWQ, hBQ.2, hX_pred, .of_forall hX_cont,
      (stronglyMeasurable_const.mul hX_pred).add hH_loc.isStronglyPredictable,
      hH_loc_Q.ae_integrableOn.mono fun ω hHω S ↦
        (integrableOn_nnvolume_Ioc_of_continuous (continuous_const.mul (hX_cont ω)) S).add (hHω S),
      (locallyBrownianIntegrable_const_iff (P := Q)).mpr stronglyMeasurable_const, ?_⟩
    filter_upwards [hQP hW.eval_zero_ae_eq_zero, hWQ.localItoIntegral_one_indist hBQ.2,
      hH_loc_Q.ae_integrableOn] with ω hW0 h1 hHω t
    have ht : X t ω = x₀ + (∫ s in Ioc 0 t, -lam * X s ω ∂nnvolume) + W t ω :=
      ouNoiseXProcess_eq_add_nnvolume hW_cont lam x₀ hW0 t
    have hcut_int : ∫ s in Ioc 0 t, H s ω ∂nnvolume = ∫ s in Ioc 0 (min t T₀), H s ω ∂nnvolume := by
      have hfun : (fun s : ℝ≥0 ↦ H s ω) = (Iic T₀).indicator (fun s ↦ H s ω) := by
        ext s; simp only [Set.indicator_apply, mem_Iic, H, ouSkewControlDrift_def]
        split_ifs <;> rfl
      rw [hfun, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp [hs.2.trans (min_le_right t T₀)]
    have hX_int : IntegrableOn (fun s ↦ -lam * X s ω) (Ioc 0 t) nnvolume :=
      integrableOn_nnvolume_Ioc_of_continuous (continuous_const.mul (hX_cont ω)) t
    rw [h1 t, show X 0 ω = x₀ from ouNoiseXProcess_zero_eq lam x₀ hW0,
      integral_add hX_int (hHω t), hcut_int]
    change X t ω = x₀ + ((∫ s in Ioc 0 t, -lam * X s ω ∂nnvolume) +
      ∫ s in Ioc 0 (min t T₀), H s ω ∂nnvolume) + girsanovDrift W H T₀ t ω
    rw [girsanovDrift_apply]; linarith [ht]
  have hL_Q := isItoProcess_log_ouDoob hWQ hBQ.2 hX_Q hlam hsgn (Or.inl rfl) T₀
  have hproc_Q : (fun (t : ℝ≥0) ω ↦ -lam * (min t T₀ : ℝ) + (lam * X (min t T₀) ω ^ 2 +
        Real.log (stdGaussianCDF (sgn * √(2 * lam) * X (min t T₀) ω))) -
      (lam * X 0 ω ^ 2 + Real.log (stdGaussianCDF (sgn * √(2 * lam) * X 0 ω)))) =
      fun (t : ℝ≥0) ω ↦ Real.log (ouSkewDoobH sgn lam (min t T₀ : ℝ) (X (min t T₀) ω)) -
        Real.log (ouSkewDoobH sgn lam 0 (X 0 ω)) := by
    ext t ω; rw [log_ouSkewDoobH_eq, log_ouSkewDoobH_eq]; ring
  have hH_eq : (fun (t : ℝ≥0) ω ↦ if t ≤ T₀ then 2 * lam * X t ω + sgn * √(2 * lam) *
      inverseMillsRatio (sgn * √(2 * lam) * X t ω) else 0) = H := by
    ext t ω; exact (ouSkewControlDrift_def ..).symm
  have hL_Q_drift : (fun (t : ℝ≥0) ω ↦ (if t ≤ T₀ then 2 * lam * X t ω + sgn * √(2 * lam) *
        inverseMillsRatio (sgn * √(2 * lam) * X t ω) else 0) * ((-lam * X t ω + H t ω) +
        (2 * lam - lam) * X t ω) - (1 / 2) * (if t ≤ T₀ then 2 * lam * X t ω + sgn * √(2 * lam) *
        inverseMillsRatio (sgn * √(2 * lam) * X t ω) else 0) ^ 2) =
      fun t ω ↦ (1 / 2) * (H t ω) ^ 2 := by
    ext t ω; dsimp only [H, X]; rw [ouSkewControlDrift_def]; ring
  dsimp only at hL_Q; rw [hproc_Q, hL_Q_drift, hH_eq] at hL_Q
  have hlog_eq_Q : (fun ω ↦ Real.log (ouSkewDoobH sgn lam (T₀ : ℝ) (X T₀ ω) /
        ouSkewDoobH sgn lam 0 x₀)) =ᵐ[Q]
      fun ω ↦ (1 / 2) * itoQuadVar H T₀ ω + hWQ.itoIntegral H T₀ ω := by
    filter_upwards [hL_Q.eq_indist, hQP hW.eval_zero_ae_eq_zero,
      hWQ.localItoIntegral_eq_itoIntegral_indist hBQ.2 hH_bi_Q] with ω hω hW0 hito
    have h1 := hω T₀
    simp only [min_self, min_eq_left (zero_le (a := T₀)), NNReal.coe_zero,
      min_eq_left T₀.coe_nonneg, sub_self, zero_add] at h1
    rw [show X 0 ω = x₀ from ouNoiseXProcess_zero_eq lam x₀ hW0] at h1
    rw [Real.log_div (ouSkewDoobH_ne_zero _ _ _ _) (ouSkewDoobH_ne_zero _ _ _ _),
      h1, integral_const_mul, ← itoQuadVar_apply, hito T₀]
  have hint_log_Q : ∫ ω, Real.log (ouSkewDoobH sgn lam (T₀ : ℝ) (X T₀ ω) /
      ouSkewDoobH sgn lam 0 x₀) ∂Q = (1 / 2) * ∫ ω, itoQuadVar H T₀ ω ∂Q := by
    rw [integral_congr_ae hlog_eq_Q, integral_add (hqv_int_Q.const_mul (1 / 2))
      ((hWQ.memLp_itoIntegral hBQ.2 hH_bi_Q T₀).integrable one_le_two),
      integral_const_mul, hWQ.integral_itoIntegral_eq_zero hBQ.2 hH_bi_Q T₀, add_zero]
  have hQ_fin : klDiv Q P ≠ ⊤ := by
    have := (klDiv_girsanovMeasure_le_half_integral_quadVar hW hc hH_loc hZ_mart
      (hQ_eq ▸ hqv_int_Q)).1
    rwa [← hQ_eq] at this
  exact ⟨hqv_int_Q, (klDiv_ouSkewDoobMeasure_le hW.toIsPreBrownianReal hW_cont hlam hsgn x₀ T₀ rfl
    hQ_fin).1.trans (congrArg ENNReal.ofReal hint_log_Q)⟩

/-- **Dai Pra stochastic-control optimality**: among all admissible
Girsanov-controlled diffusions `Q_u = girsanovMeasure P (hW.stochasticExp u) T₀` of finite
control energy matching the terminal law $(X_{T_0})_* Q_u$, `ouSkewControlDrift` uniquely
minimizes both $D_{\mathrm{KL}}(Q_u \parallel P)$ and $\frac{1}{2}\mathbb{E}_{Q_u}[\int_0^{T_0}
u_s^2\,\mathrm{d}s]$. -/
theorem daiPra_optimalControl_ouSkew {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W u : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) (T₀ : ℝ≥0)
    (hu : LocallyBrownianIntegrable ℱ P u)
    (hZu_mart : Martingale (fun t ↦ hW.stochasticExp u (min t T₀)) ℱ P)
    (hEu_int : Integrable (itoQuadVar u T₀) (girsanovMeasure P (hW.stochasticExp u) T₀))
    (hmap : (girsanovMeasure P (hW.stochasticExp u) T₀).map (stationaryOUProcess lam x₀ W T₀) =
      (ouSkewDoobMeasure P sgn lam x₀ W T₀).map (stationaryOUProcess lam x₀ W T₀)) :
    let uStar := ouSkewControlDrift sgn lam x₀ W T₀
    let QStar := ouSkewDoobMeasure P sgn lam x₀ W T₀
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
  have hQStar_eq :=
    (klDiv_ouSkewDoobMeasure_eq_half_integral_quadVar hW hW_cont hlam hsgn x₀ T₀).2
  have hproj := klDiv_ouSkewDoobMeasure_le hW.toIsPreBrownianReal hW_cont hlam hsgn x₀ T₀ hmap
    hQu_fin
  have hreal_le : (1 / 2) * ∫ ω, itoQuadVar uStar T₀ ω ∂QStar ≤
      (1 / 2) * ∫ ω, itoQuadVar u T₀ ω ∂Qu :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
      (integral_nonneg fun ω ↦ by
        rw [itoQuadVar_apply]; exact integral_nonneg fun _ ↦ sq_nonneg _))).mp
      (hQStar_eq ▸ hproj.2.1.trans hQu_le)
  exact ⟨hQStar_eq, hproj.2.1, hQu_le, hreal_le, hproj.2.2⟩

/-- **$\mathcal{B}$-SDE branch superposition**: mixing `Q⁻` and `Q⁺` with weights
$p_\pm(\lambda, x_0) = \Phi(\pm\sqrt{2\lambda}\,x_0)$ recovers `ouRepulsiveMeasure`, while under
each branch measure `Q^{sgn}` the process `stationaryOUProcess lam x₀ W` solves the
$\mathrm{sgn}$-branch SDE driven by a `Q^{sgn}`-Brownian motion. -/
theorem ouSkewBernoulliMixture_branch_sde {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {lam : ℝ} (hlam : 0 < lam) (x₀ : ℝ) (T₀ : ℝ≥0) :
    (ouSkewBernoulliMixture P lam x₀ W T₀).map Prod.snd = ouRepulsiveMeasure P lam x₀ W T₀ ∧
      ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        let H := ouSkewControlDrift sgn lam x₀ W T₀
        let Q := ouSkewDoobMeasure P sgn lam x₀ W T₀
        let W_tilde := girsanovDrift W H T₀
        IsFilteredPreBrownianReal ℱ W_tilde Q ∧ IsBrownianReal W_tilde Q ∧
          (∀ᵐ ω ∂Q, SolvesTimeInhomogAdditiveSDE (fun _ y ↦ ouSkewDrift sgn lam y) (T₀ : ℝ) x₀
            (fun r ↦ W_tilde r.toNNReal ω)
            (fun r ↦ stationaryOUProcess lam x₀ W r.toNNReal ω)) := by
  have := isProbabilityMeasure_ouSkewDoobMeasure hW.toIsPreBrownianReal hW_cont hlam
    (Or.inr rfl) x₀ T₀
  have := isProbabilityMeasure_ouSkewDoobMeasure hW.toIsPreBrownianReal hW_cont hlam
    (Or.inl rfl) x₀ T₀
  refine ⟨?_, fun sgn hsgn ↦ by
      obtain ⟨-, -, -, hWQ, hBQ, hsde, -⟩ := ouSkew_girsanov_sde_and_law hW hW_cont hlam hsgn x₀ T₀
      exact ⟨hWQ, hBQ, hsde⟩⟩
  rw [ouSkewBernoulliMixture_def, Measure.map_add _ _ measurable_snd,
    Measure.map_snd_prod, Measure.map_snd_prod, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ false), smul_apply,
    Measure.dirac_apply_of_mem (mem_univ true), smul_eq_mul, mul_one, smul_eq_mul, mul_one]
  exact ouSkewDoobMeasure_superposition hW.toIsPreBrownianReal hW_cont hlam x₀ T₀

end OUSkewGirsanovAndDaiPra

/-! ### Time-independent Girsanov bridge from the repulsive Ornstein–Uhlenbeck process -/

section RepulsiveOUGirsanov

/-- Horizon-cut feedback control drift along `repulsiveOUProcess`. -/
def hRepulsiveControlDrift {Ω : Type*} (sgn lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T₀ : ℝ≥0)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  if s ≤ T₀ then
    sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * repulsiveOUProcess lam x₀ W s ω)
  else 0

/-- Definitional formula for `hRepulsiveControlDrift`. -/
theorem hRepulsiveControlDrift_def {Ω : Type*} (sgn lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T₀ s : ℝ≥0)
    (ω : Ω) :
    hRepulsiveControlDrift sgn lam x₀ W T₀ s ω =
      if s ≤ T₀ then
        sgn * √(2 * lam) *
          inverseMillsRatio (sgn * √(2 * lam) * repulsiveOUProcess lam x₀ W s ω)
      else 0 := by rfl

/-- Time-independent Doob-tilted probability measure
$Q_{\mathrm{rep}} = P.\mathrm{withDensity}\bigl(h_{\mathrm{rep}}(X_t^{\mathrm{rep}}) /
h_{\mathrm{rep}}(x_0)\bigr)$ on $\Omega$. -/
def hRepulsiveOUDoobMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (sgn lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : Measure Ω :=
  P.withDensity fun ω ↦ ENNReal.ofReal
    (hRepulsiveOU sgn lam (repulsiveOUProcess lam x₀ W t ω) / hRepulsiveOU sgn lam x₀)

/-- Definitional formula for `hRepulsiveOUDoobMeasure`. -/
theorem hRepulsiveOUDoobMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (sgn lam x₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    hRepulsiveOUDoobMeasure P sgn lam x₀ W t = P.withDensity fun ω ↦ ENNReal.ofReal
      (hRepulsiveOU sgn lam (repulsiveOUProcess lam x₀ W t ω) / hRepulsiveOU sgn lam x₀) := by rfl

/-- **Doléans–Dade identification for `hRepulsiveOU`**: the stopped harmonic ratio
$h_{\mathrm{rep}}(X_{t \wedge T_0}^{\mathrm{rep}}) / h_{\mathrm{rep}}(x_0)$ along
`repulsiveOUProcess` is `P`-indistinguishable from
`hW.stochasticExp (hRepulsiveControlDrift sgn lam x₀ W T₀)`. -/
theorem hRepulsiveOU_ratio_eq_stochasticExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) (T₀ : ℝ≥0) :
    (fun (t : ℝ≥0) ω ↦ hRepulsiveOU sgn lam (repulsiveOUProcess lam x₀ W (min t T₀) ω) /
        hRepulsiveOU sgn lam x₀) ≡ᵐ[P]
      hW.stochasticExp (hRepulsiveControlDrift sgn lam x₀ W T₀) := by
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hW_cont
  let X := repulsiveOUProcess lam x₀ W
  have hX : IsItoProcess ℱ W P X (fun t ω ↦ -(-lam) * X t ω) 1 :=
    isItoProcess_ouNoiseXProcess hW hW_cont (-lam) x₀
  have hL := isItoProcess_log_ouDoob hW hc hX hlam hsgn (Or.inr rfl) T₀
  have hproc : (fun (t : ℝ≥0) ω ↦ -(0 : ℝ) * (min t T₀ : ℝ) +
        (0 * X (min t T₀) ω ^ 2 + Real.log (stdGaussianCDF (sgn * √(2 * lam) * X (min t T₀) ω))) -
        (0 * X 0 ω ^ 2 + Real.log (stdGaussianCDF (sgn * √(2 * lam) * X 0 ω)))) =
      fun (t : ℝ≥0) ω ↦ Real.log (hRepulsiveOU sgn lam (X (min t T₀) ω)) -
        Real.log (hRepulsiveOU sgn lam (X 0 ω)) := by
    ext t ω; rw [hRepulsiveOU_def, hRepulsiveOU_def]; ring
  have hH_eq : (fun (t : ℝ≥0) ω ↦ if t ≤ T₀ then 2 * (0 : ℝ) * X t ω + sgn * √(2 * lam) *
      inverseMillsRatio (sgn * √(2 * lam) * X t ω) else 0) =
      hRepulsiveControlDrift sgn lam x₀ W T₀ := by
    ext t ω; rw [hRepulsiveControlDrift_def]; split_ifs <;> ring
  have hdrift : (fun (t : ℝ≥0) ω ↦ (if t ≤ T₀ then 2 * (0 : ℝ) * X t ω + sgn * √(2 * lam) *
        inverseMillsRatio (sgn * √(2 * lam) * X t ω) else 0) * (-(-lam) * X t ω +
        (2 * 0 - lam) * X t ω) - (1 / 2) * (if t ≤ T₀ then 2 * (0 : ℝ) * X t ω + sgn * √(2 * lam) *
        inverseMillsRatio (sgn * √(2 * lam) * X t ω) else 0) ^ 2) =
      fun t ω ↦ -(1 / 2) * (hRepulsiveControlDrift sgn lam x₀ W T₀ t ω) ^ 2 := by
    ext t ω; rw [hRepulsiveControlDrift_def]; split_ifs <;> ring
  dsimp only at hL; rw [hproc, hdrift, hH_eq] at hL
  have hL0 : (fun ω ↦ Real.log (hRepulsiveOU sgn lam (X (min (0 : ℝ≥0) T₀) ω)) -
      Real.log (hRepulsiveOU sgn lam (X 0 ω))) =ᵐ[P] 0 := .of_forall fun ω ↦ by simp
  filter_upwards [eq_stochasticExp_of_log_isItoProcess hL hL0, hW.eval_zero_ae_eq_zero]
    with ω hω hW0 t
  have h1 := hω t
  rw [Real.exp_sub, hRepulsiveOU_def, hRepulsiveOU_def, Real.exp_log (stdGaussianCDF_pos _),
    Real.exp_log (stdGaussianCDF_pos _),
    show X 0 ω = x₀ from ouNoiseXProcess_zero_eq (-lam) x₀ hW0] at h1
  simpa only [hRepulsiveOU_def] using h1

/-- **Repulsive OU harmonic Girsanov bridge**: under `hRepulsiveOUDoobMeasure`, the
drift-compensated process `girsanovDrift W H_rep T₀` is a continuous filtered Brownian motion,
`repulsiveOUProcess lam x₀ W` solves the pathwise SDE with drift `ouSkewDrift sgn lam`, and every
intermediate marginal at $t \in (0, T_0]$ has density `ouSkewPDF` = `extendedSkewNormalMeasure`. -/
theorem repulsiveOU_girsanov_sde_and_law {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {sgn lam : ℝ} (hlam : 0 < lam) (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) (T₀ : ℝ≥0) :
    let H := hRepulsiveControlDrift sgn lam x₀ W T₀
    let Q := hRepulsiveOUDoobMeasure P sgn lam x₀ W T₀
    let W_tilde := girsanovDrift W H T₀
    IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ W_tilde Q ∧ IsBrownianReal W_tilde Q ∧
      (∀ᵐ ω ∂Q, SolvesTimeInhomogAdditiveSDE (fun _ y ↦ ouSkewDrift sgn lam y) (T₀ : ℝ) x₀
        (fun r ↦ W_tilde r.toNNReal ω) (fun r ↦ repulsiveOUProcess lam x₀ W r.toNNReal ω)) ∧
      ∀ t : ℝ≥0, 0 < t → t ≤ T₀ →
        Q.map (repulsiveOUProcess lam x₀ W t) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (ouSkewPDF sgn lam x₀ (t : ℝ) x)) ∧
        Q.map (repulsiveOUProcess lam x₀ W t) =
          extendedSkewNormalMeasure (ouSkewMeanPlus lam x₀ t) (ouSkewStdPlus lam t)
            (sgn * Real.sqrt (Real.exp (2 * lam * t) - 1)) (sgn * Real.sqrt (2 * lam) * x₀) := by
  intro H Q W_tilde
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall hW_cont
  have hf_cont : Continuous (fun y : ℝ ↦
      sgn * √(2 * lam) * inverseMillsRatio (sgn * √(2 * lam) * y)) :=
    continuous_const.mul (continuous_inverseMillsRatio.comp (continuous_const.mul continuous_id))
  have hH_loc : LocallyBrownianIntegrable ℱ P H := by
    have h := locallyBrownianIntegrable_comp_ite_le P
      (fun t ↦ (stronglyAdapted_repulsiveOUProcess lam x₀ hW.adapted hW_cont t).stronglyMeasurable)
      (continuous_ouNoiseXProcess_nnreal hW_cont (-lam) x₀) hf_cont T₀
    simpa only [← hRepulsiveControlDrift_def] using h
  have hratio := hRepulsiveOU_ratio_eq_stochasticExp hW hW_cont hlam hsgn x₀ T₀
  have hZ_mart := martingale_stochasticExp_min_of_indist hW hH_loc
    (martingale_hRepulsiveOU_ratio hW hW_cont hlam hsgn x₀) T₀ hratio
  have hQ_eq : Q = girsanovMeasure P (hW.stochasticExp H) T₀ := by
    dsimp only [Q]; rw [hRepulsiveOUDoobMeasure_def, girsanovMeasure_def]
    exact withDensity_congr_ae ((hratio.ae_eq_eval T₀).mono fun ω hω ↦ by
      simp only [min_self] at hω; exact congrArg ENNReal.ofReal hω)
  obtain ⟨hQ_prob, hQP, hPQ, hWQ⟩ := hW.isFilteredPreBrownianReal_girsanovDrift hc hH_loc hZ_mart
  have hBQ := hW.isBrownianReal_girsanovDrift hc hH_loc hZ_mart
  rw [← hQ_eq] at hQ_prob hQP hPQ hWQ hBQ
  refine ⟨hQ_prob, hQP, hPQ, hWQ, hBQ, ?_, fun t ht0 htT₀ ↦ ?_⟩
  · have hH_eq : H = fun s ω ↦ if s ≤ T₀ then sgn * √(2 * lam) *
        inverseMillsRatio (sgn * √(2 * lam) * repulsiveOUProcess lam x₀ W s ω) else 0 := by
      ext s ω; exact hRepulsiveControlDrift_def ..
    filter_upwards [hQP hW.eval_zero_ae_eq_zero] with ω hW0
    dsimp only [W_tilde]; rw [hH_eq]
    exact solvesSDE_ouNoiseXProcess_girsanovDrift hW_cont (-lam) x₀ T₀ hf_cont
      (fun y ↦ by rw [ouSkewDrift_def]; ring) hW0
  · have ht : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht0
    have hXt_Ft := stronglyAdapted_repulsiveOUProcess lam x₀ hW.adapted hW_cont t
    have hmap_proj : Q.map (repulsiveOUProcess lam x₀ W t) =
        (hRepulsiveOUDoobMeasure P sgn lam x₀ W t).map (repulsiveOUProcess lam x₀ W t) := by
      dsimp only [Q]; rw [hRepulsiveOUDoobMeasure_def, hRepulsiveOUDoobMeasure_def]
      exact map_withDensity_eq_of_martingale
        (martingale_hRepulsiveOU_ratio hW hW_cont hlam hsgn x₀)
        (fun _ _ ↦ div_nonneg (stdGaussianCDF_nonneg _) (stdGaussianCDF_nonneg _)) htT₀ hXt_Ft
    let φ : ℝ → ℝ := fun z ↦ hRepulsiveOU sgn lam z / hRepulsiveOU sgn lam x₀
    have hφ_meas : Measurable φ :=
      (continuous_stdGaussianCDF.measurable.comp (by fun_prop)).div_const _
    have hv := ouSkewVarPlus_pos hlam ht
    have hv_ne : (ouSkewVarPlus lam t).toNNReal ≠ 0 := by
      rw [← NNReal.coe_ne_zero, Real.coe_toNNReal _ hv.le]; exact hv.ne'
    have hdens : Q.map (repulsiveOUProcess lam x₀ W t) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (ouSkewPDF sgn lam x₀ (t : ℝ) x)) := by
      rw [hmap_proj, hRepulsiveOUDoobMeasure_def]
      change (P.withDensity ((fun z ↦ ENNReal.ofReal (φ z)) ∘ repulsiveOUProcess lam x₀ W t)).map
        (repulsiveOUProcess lam x₀ W t) = _
      rw [Measure.map_withDensity_comp (hXt_Ft.mono (ℱ.le t) le_rfl) hφ_meas.ennreal_ofReal,
        (hasLaw_repulsiveOUProcess hW.toIsPreBrownianReal hW_cont hlam x₀ t).map_eq,
        gaussianReal_of_var_ne_zero _ hv_ne,
        ← withDensity_mul _ (measurable_gaussianPDF _ _) hφ_meas.ennreal_ofReal]
      congr 1; ext x; simp only [Pi.mul_apply, gaussianPDF_def, φ]
      rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ouRepulsivePDF_def,
        ← ouSkewPDF_eq_repulsive_mul_hRepulsiveOU hlam ht sgn x₀ x]
    refine ⟨hdens, ?_⟩
    rw [hdens, extendedSkewNormalMeasure_def]; congr 1; ext x
    exact congrArg ENNReal.ofReal (ouSkewPDF_eq_extendedSkewNormalPDF hlam hsgn x₀ ht x)

end RepulsiveOUGirsanov

end Papers.arxiv_2301_09225

end
