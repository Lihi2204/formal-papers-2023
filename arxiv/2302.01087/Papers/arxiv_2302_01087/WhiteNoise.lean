module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "A Cluster Expansion Proof
   That The Stochastic Exponential Of A Brownian Motion Is A Martingale", arXiv:2302.01087 (v2),
   https://arxiv.org/abs/2302.01087v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticCalculus.StochasticExponential
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.StochasticExpSDE
import PaperLib.Probability.StochasticCalculus.WeightedWienerIncrement.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Finance.SimpleStrategy.Approximation

/-!
# Global Half-Line Gaussian White Noise and the Deterministic Itô–Wiener Bridge

This module formalizes under standard Lean axioms the Gaussian white-noise calculus, weighted
white-noise pairing, finite-horizon quadratic energy, and deterministic Itô–Wiener stochastic
exponential bridge for `arXiv:2302.01087v2`:

1. **Global half-line Gaussian white-noise linear isometry (`whiteNoiseL2`)**: extends
   `IsPreBrownianReal.wienerIntegralL2` across cofinal horizons to a global linear isometry
   `Lp ℝ 2 (nnvolume : Measure ℝ≥0) →ₗᵢ[ℝ] Lp ℝ 2 P` via Cauchy completeness, establishing
   indicator evaluations, uniqueness, moments, Gaussian laws, and orthogonality–independence.
2. **Weighted white noise, local `L²` integrands, and finite-horizon energy**: defines
   `IsLocallyL2`, its non-totalized `ℝ≥0∞` lower-integral criterion, `energyPhi`,
   `weightedWhiteNoiseL2`, and `horizonWhiteNoiseL2`, proving its centered Gaussian law,
   covariance `energyPhi ψ (min s t)`, and second-moment identity `energyPhi ψ t`.
3. **Deterministic Itô–Wiener bridge and stochastic exponential representation**: defines
   `detProcess`, identifies `itoIntegral (detProcess Ω ψ) t` and
   `localItoIntegral (detProcess Ω ψ) t` almost surely with `horizonWhiteNoiseL2`, proves
   Gaussianity and `ℱ s`-independence of increments on `[s, t]`, establishes the white-noise,
   multiplicative-increment, and linear SDE representations of `stochasticExp (detProcess Ω ψ)`,
   and constructs concrete Wiener-space counterexamples for `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2302_01087.restrictTimeMeasureLp`, `Papers.arxiv_2302_01087.whiteNoiseL2`,
  `Papers.arxiv_2302_01087.tendsto_wienerIntegralL2_whiteNoiseL2`,
  `Papers.arxiv_2302_01087.whiteNoiseL2_eq_wienerIntegralL2_of_ae_zero_Ioi`,
  `Papers.arxiv_2302_01087.whiteNoiseL2_indicatorConstLp_Ioc`,
  `Papers.arxiv_2302_01087.whiteNoiseL2_indicatorConstLp_Ioc_zero`,
  `Papers.arxiv_2302_01087.eq_whiteNoiseL2_of_indicatorConstLp_Ioc`.
* `Papers.arxiv_2302_01087.inner_whiteNoiseL2`, `Papers.arxiv_2302_01087.norm_whiteNoiseL2_sq`,
  `Papers.arxiv_2302_01087.integral_whiteNoiseL2_eq_zero`,
  `Papers.arxiv_2302_01087.covariance_whiteNoiseL2`,
  `Papers.arxiv_2302_01087.variance_whiteNoiseL2`,
  `Papers.arxiv_2302_01087.hasLaw_whiteNoiseL2`,
  `Papers.arxiv_2302_01087.hasGaussianLaw_whiteNoiseL2`,
  `Papers.arxiv_2302_01087.hasGaussianLaw_prod_whiteNoiseL2`,
  `Papers.arxiv_2302_01087.indepFun_whiteNoiseL2_iff`.
* `Papers.arxiv_2302_01087.IsLocallyL2`, `Papers.arxiv_2302_01087.energyPhi`,
  `Papers.arxiv_2302_01087.isLocallyL2_iff_forall_lintegral_sq_lt_top`,
  `Papers.arxiv_2302_01087.weightedWhiteNoiseL2`, `Papers.arxiv_2302_01087.horizonWhiteNoiseL2`,
  `Papers.arxiv_2302_01087.variance_horizonWhiteNoiseL2_eq_energyPhi`,
  `Papers.arxiv_2302_01087.integral_sq_horizonWhiteNoiseL2_eq_energyPhi`,
  `Papers.arxiv_2302_01087.errata_lemma_2_6_missing_sq_counterexample`.
* `Papers.arxiv_2302_01087.detProcess`,
  `Papers.arxiv_2302_01087.itoIntegral_detProcess_ae_eq_horizonWhiteNoiseL2`,
  `Papers.arxiv_2302_01087.localItoIntegral_detProcess_ae_eq_horizonWhiteNoiseL2`,
  `Papers.arxiv_2302_01087.hasLaw_localItoIntegral_detProcess_sub`,
  `Papers.arxiv_2302_01087.indepFun_localItoIntegral_detProcess_sub`,
  `Papers.arxiv_2302_01087.detStochasticExp_ae_eq_exp_horizonWhiteNoiseL2`,
  `Papers.arxiv_2302_01087.detStochasticExp_zero_ae_eq_one`,
  `Papers.arxiv_2302_01087.detStochasticExp_eq_mul_incr_ae`,
  `Papers.arxiv_2302_01087.detStochasticExp_eq_one_add_localItoIntegral_indist`,
  `Papers.arxiv_2302_01087.errata_eq_1_2_stochasticExp_zero_ne_zero`,
  `Papers.arxiv_2302_01087.errata_eq_1_4_stochasticExp_ne_localItoIntegral`.

## Source correspondence

* `arXiv:2302.01087v2`, Section 1, Eqs. (1.1)–(1.6):
  `detStochasticExp_ae_eq_exp_horizonWhiteNoiseL2`, `detStochasticExp_zero_ae_eq_one`,
  `detStochasticExp_eq_one_add_localItoIntegral_indist`,
  `isLocallyL2_iff_forall_lintegral_sq_lt_top`, `errata_eq_1_2_stochasticExp_zero_ne_zero`,
  `errata_eq_1_4_stochasticExp_ne_localItoIntegral`.
* `arXiv:2302.01087v2`, Section 2.1, Definition 2.1, Eqs. (2.1)–(2.3): `whiteNoiseL2`,
  `inner_whiteNoiseL2`, `norm_whiteNoiseL2_sq`, `covariance_whiteNoiseL2`, `variance_whiteNoiseL2`,
  `whiteNoiseL2_indicatorConstLp_Ioc_zero`.
* `arXiv:2302.01087v2`, Section 2.1, Proposition 2.5 & Lemma 2.6, Eqs. (2.19)–(2.22):
  `weightedWhiteNoiseL2`, `covariance_weightedWhiteNoiseL2`, `horizonWhiteNoiseL2`,
  `variance_horizonWhiteNoiseL2_eq_energyPhi`, `integral_sq_horizonWhiteNoiseL2_eq_energyPhi`,
  `errata_lemma_2_6_missing_sq_counterexample`.
* `arXiv:2302.01087v2`, Section 2.1, Proposition 2.7, Eq. (2.23):
  `itoIntegral_detProcess_ae_eq_horizonWhiteNoiseL2`,
  `localItoIntegral_detProcess_ae_eq_horizonWhiteNoiseL2`,
  `detStochasticExp_ae_eq_exp_horizonWhiteNoiseL2`.

## Formalization Notes

* `arXiv:2302.01087v2`, Section 1, Eq. (1.2) (`Z(0) = 0`) and Eq. (1.4)
  (`Z(t) = ∫_0^t ψ(u) Z(u) dB(u)`): for the exponential defined in Eq. (1.1), `Z(0) = exp(0) = 1`
  almost surely rather than `0`, and the integral equation is `Z(t) = 1 + ∫_0^t ψ(u) Z(u) dB(u)`;
  witnessed on `stdWienerInfinitePi` by `errata_eq_1_2_stochasticExp_zero_ne_zero` and
  `errata_eq_1_4_stochasticExp_ne_localItoIntegral`.
* `arXiv:2302.01087v2`, Section 2.1, Lemma 2.6, Eqs. (2.21)–(2.22): the time-ordered integral over
  `0 < t_2 < t_1 < t` of a symmetric Dirac kernel yields `(1 / 2) ∫_0^t |ψ(t_1)|^2 dt_1` (while the
  full square `[0, t]^2` yields `∫_0^t |ψ(t_1)|^2 dt_1`), and the final equality writes
  `‖ψ‖_{L^2(ℝ)}` (and `‖ψ‖_{L^2(ℝ^+)}` in Eq. (2.22)) without squaring the norm and over the global
  line rather than `(0, t]`; witnessed by `errata_lemma_2_6_missing_sq_counterexample` and repaired
  in `variance_horizonWhiteNoiseL2_eq_energyPhi` and `integral_sq_horizonWhiteNoiseL2_eq_energyPhi`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2302_01087

/-! ### 1. Global half-line Gaussian white-noise linear isometry -/

section WhiteNoiseIsometry

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

private lemma timeMeasure_eq_restrict_nnvolume (T : ℝ≥0) :
    timeMeasure T = nnvolume.restrict (Ioc 0 T) := by rw [timeMeasure_def, ← nnvolume_def]

private lemma memLp_restrict_timeMeasure (T : ℝ≥0) (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    MemLp (⇑f) 2 (timeMeasure T) := by
  rw [timeMeasure_eq_restrict_nnvolume]; exact (Lp.memLp f).restrict (Ioc 0 T)

/-- Continuous linear restriction contraction from half-line `Lp ℝ 2 nnvolume` to finite-horizon
`Lp ℝ 2 (timeMeasure T)`. -/
def restrictTimeMeasureLp (T : ℝ≥0) :
    Lp ℝ 2 (nnvolume : Measure ℝ≥0) →L[ℝ] Lp ℝ 2 (timeMeasure T) :=
  LinearMap.mkContinuous
    { toFun f := (memLp_restrict_timeMeasure T f).toLp ⇑f
      map_add' f g := by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        rw [timeMeasure_eq_restrict_nnvolume]; exact ae_restrict_of_ae (Lp.coeFn_add f g)
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        rw [timeMeasure_eq_restrict_nnvolume]; exact ae_restrict_of_ae (Lp.coeFn_smul c f) }
    1 fun f ↦ by
      change ‖(memLp_restrict_timeMeasure T f).toLp ⇑f‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp, Lp.norm_def, timeMeasure_eq_restrict_nnvolume]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_mono_measure (⇑f) Measure.restrict_le_self)

/-- `restrictTimeMeasureLp T f` agrees `timeMeasure T`-almost everywhere with `f`. -/
theorem coeFn_restrictTimeMeasureLp (T : ℝ≥0) (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    ⇑(restrictTimeMeasureLp T f) =ᵐ[timeMeasure T] ⇑f :=
  (memLp_restrict_timeMeasure T f).coeFn_toLp (f := ⇑f)

private lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [sq])

private def truncNnvolumeLp (T : ℝ≥0) (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    Lp ℝ 2 (nnvolume : Measure ℝ≥0) :=
  ((Lp.memLp f).indicator measurableSet_Ioc.nullMeasurableSet).toLp ((Ioc 0 T).indicator ⇑f)

private lemma coeFn_truncNnvolumeLp (T : ℝ≥0) (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    ⇑(truncNnvolumeLp T f) =ᵐ[nnvolume] (Ioc 0 T).indicator ⇑f :=
  ((Lp.memLp f).indicator measurableSet_Ioc.nullMeasurableSet).coeFn_toLp

private lemma extendToNnvolume_memLp (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    MemLp ((Ioc 0 T).indicator ⇑f) 2 nnvolume := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
    ← timeMeasure_eq_restrict_nnvolume]
  exact Lp.memLp f

private def extendToNnvolumeLp (T : ℝ≥0) :
    Lp ℝ 2 (timeMeasure T) →L[ℝ] Lp ℝ 2 (nnvolume : Measure ℝ≥0) :=
  LinearMap.mkContinuous
    { toFun f := (extendToNnvolume_memLp T f).toLp ((Ioc 0 T).indicator ⇑f)
      map_add' f g := by
        rw [← MemLp.toLp_add]
        have hr : ⇑(f + g) =ᵐ[nnvolume.restrict (Ioc 0 T)] ⇑f + ⇑g := by
          rw [← timeMeasure_eq_restrict_nnvolume]; exact Lp.coeFn_add f g
        exact MemLp.toLp_congr _ _ (((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).mp
          hr).trans (.of_eq (indicator_add' (Ioc 0 T) _ _)))
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        have hr : ⇑(c • f) =ᵐ[nnvolume.restrict (Ioc 0 T)] c • ⇑f := by
          rw [← timeMeasure_eq_restrict_nnvolume]; exact Lp.coeFn_smul c f
        exact MemLp.toLp_congr _ _ (((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).mp
          hr).trans (.of_eq (indicator_const_smul (Ioc 0 T) c _))) }
    1 fun f ↦ by
      change ‖(extendToNnvolume_memLp T f).toLp _‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict
        measurableSet_Ioc.nullMeasurableSet, ← timeMeasure_eq_restrict_nnvolume, ← Lp.norm_def]

private lemma coeFn_extendToNnvolumeLp (T : ℝ≥0) (f : Lp ℝ 2 (timeMeasure T)) :
    ⇑(extendToNnvolumeLp T f) =ᵐ[nnvolume] (Ioc 0 T).indicator ⇑f :=
  (extendToNnvolume_memLp T f).coeFn_toLp

private lemma restrictTimeMeasureLp_trunc_eq {s T : ℝ≥0} (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    ⇑(restrictTimeMeasureLp T (truncNnvolumeLp s f)) =ᵐ[timeMeasure T]
      (Ioc 0 s).indicator ⇑(restrictTimeMeasureLp s f) := by
  have h1 : ⇑(restrictTimeMeasureLp T (truncNnvolumeLp s f)) =ᵐ[timeMeasure T]
      (Ioc 0 s).indicator ⇑f := (coeFn_restrictTimeMeasureLp T _).trans <| by
    rw [timeMeasure_eq_restrict_nnvolume]; exact ae_restrict_of_ae (coeFn_truncNnvolumeLp s f)
  have hs : ⇑(restrictTimeMeasureLp s f) =ᵐ[nnvolume.restrict (Ioc 0 s)] ⇑f := by
    rw [← timeMeasure_eq_restrict_nnvolume]; exact coeFn_restrictTimeMeasureLp s f
  exact h1.trans (by
    rw [timeMeasure_eq_restrict_nnvolume]
    exact ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).mp hs).symm)

private lemma wienerIntegralL2_restrict_sub_norm_sq (hB : IsPreBrownianReal B P)
    {s T : ℝ≥0} (hsT : s ≤ T) (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    ‖hB.wienerIntegralL2 T (restrictTimeMeasureLp T f) -
        hB.wienerIntegralL2 s (restrictTimeMeasureLp s f)‖ ^ 2 =
      ‖truncNnvolumeLp T f - truncNnvolumeLp s f‖ ^ 2 := by
  have hsub : hB.wienerIntegralL2 s (restrictTimeMeasureLp s f) =
      hB.wienerIntegralL2 T (restrictTimeMeasureLp T (truncNnvolumeLp s f)) :=
    (hB.wienerIntegralL2_restriction_eq hsT (restrictTimeMeasureLp s f)
      (restrictTimeMeasureLp_trunc_eq f)).symm
  rw [hsub, ← map_sub, hB.norm_wienerIntegralL2, lp_norm_sq_eq_integral, lp_norm_sq_eq_integral]
  have htr_res : ⇑(truncNnvolumeLp s f) =ᵐ[timeMeasure T] (Ioc 0 s).indicator ⇑f := by
    rw [timeMeasure_eq_restrict_nnvolume]; exact ae_restrict_of_ae (coeFn_truncNnvolumeLp s f)
  have huT_ae : ∀ᵐ u ∂timeMeasure T, u ∈ Ioc 0 T := by
    rw [timeMeasure_eq_restrict_nnvolume]; exact ae_restrict_mem measurableSet_Ioc
  have h1 : ∀ᵐ u ∂timeMeasure T,
      (restrictTimeMeasureLp T f - restrictTimeMeasureLp T (truncNnvolumeLp s f)) u =
        (Ioc s T).indicator (⇑f) u := by
    filter_upwards [Lp.coeFn_sub (restrictTimeMeasureLp T f)
        (restrictTimeMeasureLp T (truncNnvolumeLp s f)),
      coeFn_restrictTimeMeasureLp T f, coeFn_restrictTimeMeasureLp T (truncNnvolumeLp s f),
      htr_res, huT_ae] with u hdiff hf htr1 htr2 huT
    rw [hdiff, Pi.sub_apply, hf, htr1, htr2]
    by_cases hus : u ≤ s
    · rw [indicator_of_mem (mem_Ioc.mpr ⟨huT.1, hus⟩), sub_self,
        indicator_of_notMem (fun h : u ∈ Ioc s T ↦ h.1.not_ge hus)]
    · push Not at hus
      rw [indicator_of_notMem (fun h : u ∈ Ioc 0 s ↦ hus.not_ge h.2), sub_zero,
        indicator_of_mem (mem_Ioc.mpr ⟨hus, huT.2⟩)]
  have h2 : ∀ᵐ u ∂nnvolume,
      (truncNnvolumeLp T f - truncNnvolumeLp s f) u = (Ioc s T).indicator (⇑f) u := by
    filter_upwards [Lp.coeFn_sub (truncNnvolumeLp T f) (truncNnvolumeLp s f),
      coeFn_truncNnvolumeLp T f, coeFn_truncNnvolumeLp s f] with u hdiff hT hs
    rw [hdiff, Pi.sub_apply, hT, hs]
    by_cases huT : u ∈ Ioc 0 T
    · rw [indicator_of_mem huT]
      by_cases hus : u ≤ s
      · rw [indicator_of_mem (mem_Ioc.mpr ⟨huT.1, hus⟩), sub_self,
          indicator_of_notMem (fun h : u ∈ Ioc s T ↦ h.1.not_ge hus)]
      · push Not at hus
        rw [indicator_of_notMem (fun h : u ∈ Ioc 0 s ↦ hus.not_ge h.2), sub_zero,
          indicator_of_mem (mem_Ioc.mpr ⟨hus, huT.2⟩)]
    · rw [indicator_of_notMem huT,
        indicator_of_notMem (fun h : u ∈ Ioc 0 s ↦ huT ⟨h.1, h.2.trans hsT⟩),
        sub_self, indicator_of_notMem (fun h : u ∈ Ioc s T ↦ huT ⟨bot_le.trans_lt h.1, h.2⟩)]
  have hind_sq : (fun u ↦ ((Ioc s T).indicator (⇑f) u) ^ 2) =
      (Ioc s T).indicator (fun u ↦ (f u) ^ 2) := by
    ext u; by_cases hu : u ∈ Ioc s T <;> simp [hu]
  rw [integral_congr_ae (h1.mono fun _ hu ↦ congrArg (· ^ 2) hu),
    integral_congr_ae (h2.mono fun _ hu ↦ congrArg (· ^ 2) hu)]
  rw [timeMeasure_eq_restrict_nnvolume, hind_sq, integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ s))]

private lemma tendsto_truncNnvolumeLp (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    Tendsto (fun n : ℕ ↦ truncNnvolumeLp n f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n : ℕ ↦ ‖truncNnvolumeLp n f - f‖ ^ 2) atTop (𝓝 0) := by
    have h0 (n : ℕ) : ‖truncNnvolumeLp n f - f‖ ^ 2 =
        ∫ u, ((Ioc 0 (n : ℝ≥0)).indicator (⇑f) u - f u) ^ 2 ∂nnvolume := by
      rw [lp_norm_sq_eq_integral]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (truncNnvolumeLp n f) f, coeFn_truncNnvolumeLp n f]
        with u hsub htr
      rw [hsub, Pi.sub_apply, htr]
    simp_rw [h0]; rw [← integral_zero ℝ≥0 ℝ (μ := nnvolume)]
    refine tendsto_integral_of_dominated_convergence (fun u ↦ (f u) ^ 2)
      (fun n ↦ (((Lp.memLp f).indicator measurableSet_Ioc.nullMeasurableSet).sub
        (Lp.memLp f)).aestronglyMeasurable.pow 2)
      (Lp.memLp f).integrable_sq (fun n ↦ .of_forall fun u ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hu : u ∈ Ioc 0 (n : ℝ≥0) <;> simp [hu, sq_nonneg]
    · have hne0 : ∀ᵐ u ∂nnvolume, u ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with u hu0
      obtain ⟨N, hN⟩ := exists_nat_ge u
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
      simp [show u ∈ Ioc 0 (n : ℝ≥0) from ⟨pos_iff_ne_zero.mpr hu0, hN.trans (Nat.cast_le.mpr hn)⟩]
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma cauchySeq_wienerIntegralL2_nat (hB : IsPreBrownianReal B P)
    (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    CauchySeq (fun n : ℕ ↦ hB.wienerIntegralL2 n (restrictTimeMeasureLp n f)) := by
  have hc_tr := (tendsto_truncNnvolumeLp f).cauchySeq
  rw [Metric.cauchySeq_iff] at hc_tr ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc_tr ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hsq_eq {a b : ℕ} (hab : a ≤ b) :
      dist (hB.wienerIntegralL2 b (restrictTimeMeasureLp b f))
        (hB.wienerIntegralL2 a (restrictTimeMeasureLp a f)) =
        dist (truncNnvolumeLp b f) (truncNnvolumeLp a f) := by
    rw [dist_eq_norm, dist_eq_norm]
    have h := wienerIntegralL2_restrict_sub_norm_sq hB (Nat.cast_le.mpr hab) f
    nlinarith [norm_nonneg (hB.wienerIntegralL2 b (restrictTimeMeasureLp b f) -
      hB.wienerIntegralL2 a (restrictTimeMeasureLp a f)),
      norm_nonneg (truncNnvolumeLp b f - truncNnvolumeLp a f)]
  rcases le_total m n with hmn | hnm
  · rw [dist_comm, hsq_eq hmn, dist_comm]; exact hN m hm n hn
  · exact hsq_eq hnm ▸ hN m hm n hn

private lemma tendsto_limUnder_wienerIntegralL2_nat (hB : IsPreBrownianReal B P)
    (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    Tendsto (fun n : ℕ ↦ hB.wienerIntegralL2 n (restrictTimeMeasureLp n f)) atTop
      (𝓝 (limUnder atTop fun n : ℕ ↦ hB.wienerIntegralL2 n (restrictTimeMeasureLp n f))) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchySeq_wienerIntegralL2_nat hB f))

/-- **Global half-line Gaussian white-noise linear isometry**: extends the finite-horizon
Paley–Wiener–Zygmund Wiener integral `hB.wienerIntegralL2` across cofinal horizons `n : ℕ` to a
real linear isometry `Lp ℝ 2 (nnvolume : Measure ℝ≥0) →ₗᵢ[ℝ] Lp ℝ 2 P`. -/
def whiteNoiseL2 (hB : IsPreBrownianReal B P) :
    Lp ℝ 2 (nnvolume : Measure ℝ≥0) →ₗᵢ[ℝ] Lp ℝ 2 P where
  toFun f := limUnder atTop (fun n : ℕ ↦ hB.wienerIntegralL2 n (restrictTimeMeasureLp n f))
  map_add' f g := tendsto_nhds_unique (tendsto_limUnder_wienerIntegralL2_nat hB (f + g)) <| by
    simpa only [map_add] using (tendsto_limUnder_wienerIntegralL2_nat hB f).add
      (tendsto_limUnder_wienerIntegralL2_nat hB g)
  map_smul' c f := by
    simp only [RingHom.id_apply]
    exact tendsto_nhds_unique (tendsto_limUnder_wienerIntegralL2_nat hB (c • f)) <| by
      simpa only [map_smul] using (tendsto_limUnder_wienerIntegralL2_nat hB f).const_smul c
  norm_map' f := by
    have hnorm1 := (tendsto_limUnder_wienerIntegralL2_nat hB f).norm
    have hnorm_eq (n : ℕ) :
        ‖hB.wienerIntegralL2 n (restrictTimeMeasureLp n f)‖ = ‖truncNnvolumeLp n f‖ := by
      have h0 := wienerIntegralL2_restrict_sub_norm_sq hB (zero_le : (0 : ℝ≥0) ≤ n) f
      have htr0 : truncNnvolumeLp 0 f = 0 := by
        apply Lp.ext
        filter_upwards [coeFn_truncNnvolumeLp 0 f, Lp.coeFn_zero ℝ 2 nnvolume] with u h1 h2
        rw [h1, h2]; simp
      rw [hB.wienerIntegralL2_zero, sub_zero, htr0, sub_zero] at h0
      nlinarith [norm_nonneg (hB.wienerIntegralL2 n (restrictTimeMeasureLp n f)),
        norm_nonneg (truncNnvolumeLp n f)]
    simp_rw [hnorm_eq] at hnorm1
    exact tendsto_nhds_unique hnorm1 (tendsto_truncNnvolumeLp f).norm

/-- Finite-horizon Wiener integrals along `n : ℕ` converge in `Lp ℝ 2 P` to `whiteNoiseL2 hB f`. -/
theorem tendsto_wienerIntegralL2_whiteNoiseL2 (hB : IsPreBrownianReal B P)
    (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    Tendsto (fun n : ℕ ↦ hB.wienerIntegralL2 n (restrictTimeMeasureLp n f))
      atTop (𝓝 (whiteNoiseL2 hB f)) :=
  tendsto_limUnder_wienerIntegralL2_nat hB f

/-- If `f : Lp ℝ 2 nnvolume` vanishes `nnvolume`-almost everywhere on `(T, ∞)`, then its global
white-noise integral agrees with the finite-horizon Wiener integral at horizon `T`. -/
theorem whiteNoiseL2_eq_wienerIntegralL2_of_ae_zero_Ioi (hB : IsPreBrownianReal B P)
    {T : ℝ≥0} {f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)}
    (hf : ∀ᵐ s ∂nnvolume, s ∈ Ioi T → f s = 0) :
    whiteNoiseL2 hB f = hB.wienerIntegralL2 T (restrictTimeMeasureLp T f) := by
  obtain ⟨N, hN⟩ := exists_nat_ge T
  refine tendsto_nhds_unique (tendsto_wienerIntegralL2_whiteNoiseL2 hB f) ?_
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ ?_)
  symm; refine hB.wienerIntegralL2_restriction_eq (hN.trans (Nat.cast_le.mpr hn))
    (restrictTimeMeasureLp T f) ?_
  have hf_res : ∀ᵐ s ∂timeMeasure n, s ∈ Ioi T → f s = 0 := by
    rw [timeMeasure_eq_restrict_nnvolume]; exact ae_restrict_of_ae hf
  have hmem_n : ∀ᵐ s ∂timeMeasure n, s ∈ Ioc 0 (n : ℝ≥0) := by
    rw [timeMeasure_eq_restrict_nnvolume]; exact ae_restrict_mem measurableSet_Ioc
  have hres_n : ⇑(restrictTimeMeasureLp n f) =ᵐ[timeMeasure n] (Ioc 0 T).indicator ⇑f := by
    filter_upwards [coeFn_restrictTimeMeasureLp n f, hf_res, hmem_n] with s hs hzero hs_mem
    rw [hs]; by_cases hsT : s ≤ T
    · rw [indicator_of_mem (mem_Ioc.mpr ⟨hs_mem.1, hsT⟩)]
    · push Not at hsT
      rw [indicator_of_notMem (fun h : s ∈ Ioc 0 T ↦ hsT.not_ge h.2), hzero hsT]
  have hT : ⇑(restrictTimeMeasureLp T f) =ᵐ[nnvolume.restrict (Ioc 0 T)] ⇑f := by
    rw [← timeMeasure_eq_restrict_nnvolume]; exact coeFn_restrictTimeMeasureLp T f
  exact hres_n.trans (by
    rw [timeMeasure_eq_restrict_nnvolume]
    exact ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).mp hT).symm)

/-- On an ordered half-open interval indicator `c · 1_{(a, b]}` (`a ≤ b`), `whiteNoiseL2 hB`
evaluates to the scaled Brownian increment `c • (hB.toL2 b - hB.toL2 a)`. -/
theorem whiteNoiseL2_indicatorConstLp_Ioc (hB : IsPreBrownianReal B P)
    {a b : ℝ≥0} (hab : a ≤ b) (c : ℝ) :
    whiteNoiseL2 hB (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (by simp) c) =
      c • (hB.toL2 b - hB.toL2 a) := by
  let g : Lp ℝ 2 (nnvolume : Measure ℝ≥0) :=
    indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (by simp) c
  have hg_zero : ∀ᵐ s ∂nnvolume, s ∈ Ioi b → g s = 0 := by
    filter_upwards [indicatorConstLp_coeFn (μ := nnvolume) (p := 2) (s := Ioc a b)
      (hs := measurableSet_Ioc) (hμs := by simp) (c := c)] with s hs hbs
    rw [hs, indicator_of_notMem (fun h : s ∈ Ioc a b ↦ hbs.not_ge h.2)]
  rw [whiteNoiseL2_eq_wienerIntegralL2_of_ae_zero_Ioi hB hg_zero]
  have hres : restrictTimeMeasureLp b g =
      indicatorConstLp (μ := timeMeasure b) 2 (s := Ioc a b) measurableSet_Ioc
        (measure_ne_top _ _) c := by
    apply Lp.ext; have hg_res : ⇑g =ᵐ[timeMeasure b] (Ioc a b).indicator fun _ ↦ c := by
      rw [timeMeasure_eq_restrict_nnvolume]
      exact ae_restrict_of_ae (indicatorConstLp_coeFn (μ := nnvolume) (p := 2) (s := Ioc a b)
        (hs := measurableSet_Ioc) (hμs := by simp) (c := c))
    filter_upwards [coeFn_restrictTimeMeasureLp b g, hg_res,
      indicatorConstLp_coeFn (μ := timeMeasure b) (p := 2) (s := Ioc a b)
        (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := c)] with s h1 h2 h3
    rw [h1, h2, h3]
  rw [hres, hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le b hab c, min_self, min_eq_left hab]

/-- Integrating white noise against the indicator `1_{(0, t]}` recovers `hB.toL2 t` in `Lp ℝ 2 P`
and `B t` almost surely under `P`. -/
theorem whiteNoiseL2_indicatorConstLp_Ioc_zero (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    whiteNoiseL2 hB (indicatorConstLp 2 (s := Ioc 0 t) measurableSet_Ioc (by simp) 1) =
      hB.toL2 t ∧
    ⇑(whiteNoiseL2 hB (indicatorConstLp 2 (s := Ioc 0 t) measurableSet_Ioc (by simp) 1)) =ᵐ[P]
      B t := by
  have heq : whiteNoiseL2 hB (indicatorConstLp 2 (s := Ioc 0 t) measurableSet_Ioc (by simp) 1) =
      hB.toL2 t := by
    rw [whiteNoiseL2_indicatorConstLp_Ioc hB (zero_le : (0 : ℝ≥0) ≤ t) 1,
      hB.toL2_zero, sub_zero, one_smul]
  exact ⟨heq, heq ▸ hB.coeFn_toL2 t⟩

/-- **Uniqueness of the global half-line white-noise continuous linear map**: any continuous linear
operator `L : Lp ℝ 2 nnvolume →L[ℝ] Lp ℝ 2 P` matching `hB.toL2 b - hB.toL2 a` on ordered interval
indicators `1_{(a, b]}` (`a ≤ b`) coincides with `(whiteNoiseL2 hB).toContinuousLinearMap`. -/
theorem eq_whiteNoiseL2_of_indicatorConstLp_Ioc (hB : IsPreBrownianReal B P)
    (L : Lp ℝ 2 (nnvolume : Measure ℝ≥0) →L[ℝ] Lp ℝ 2 P)
    (hL : ∀ ⦃a b : ℝ≥0⦄, a ≤ b →
      L (indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (by simp) 1) =
        hB.toL2 b - hB.toL2 a) :
    L = (whiteNoiseL2 hB).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hLn (n : ℕ) : L.comp (extendToNnvolumeLp n) =
      (hB.wienerIntegralL2 n).toContinuousLinearMap := by
    refine hB.eq_wienerIntegralL2_of_indicatorConstLp_Ioc n _ fun a b hab ↦ ?_
    have hinter : Ioc (0 : ℝ≥0) n ∩ Ioc a b = Ioc (min a n) (min b n) := by
      rw [Set.Ioc_inter_Ioc, max_eq_right (zero_le : (0 : ℝ≥0) ≤ a), min_comm (n : ℝ≥0) b]
      rcases le_or_gt a n with han | hna
      · rw [min_eq_left han]
      · rw [min_eq_right hna.le, min_eq_right (hna.le.trans hab),
          Set.Ioc_eq_empty (not_lt.mpr hna.le), Set.Ioc_eq_empty (lt_irrefl _)]
    let f₀ : Lp ℝ 2 (timeMeasure n) :=
      indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1
    let g₀ : Lp ℝ 2 (nnvolume : Measure ℝ≥0) :=
      indicatorConstLp 2 (s := Ioc (min a n) (min b n)) measurableSet_Ioc (by simp) 1
    have hext : extendToNnvolumeLp n f₀ = g₀ := by
      apply Lp.ext; have hr : ⇑f₀ =ᵐ[nnvolume.restrict (Ioc 0 n)]
          (Ioc a b).indicator fun _ ↦ (1 : ℝ) := by
        rw [← timeMeasure_eq_restrict_nnvolume]; exact indicatorConstLp_coeFn
      filter_upwards [coeFn_extendToNnvolumeLp n f₀,
        (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).mp hr,
        indicatorConstLp_coeFn (μ := nnvolume) (p := 2) (s := Ioc (min a n) (min b n))
          (hs := measurableSet_Ioc) (hμs := by simp) (c := (1 : ℝ))] with u h1 h2 h3
      rw [h1, h2, show g₀ u = _ from h3, indicator_indicator, hinter]
    change L (extendToNnvolumeLp n f₀) = _; rw [hext, hL (min_le_min_right (n : ℝ≥0) hab)]
  have htr_eq (n : ℕ) : extendToNnvolumeLp n (restrictTimeMeasureLp n f) = truncNnvolumeLp n f := by
    apply Lp.ext; have h1 : ⇑(restrictTimeMeasureLp n f) =ᵐ[nnvolume.restrict (Ioc 0 n)] ⇑f := by
      rw [← timeMeasure_eq_restrict_nnvolume]; exact coeFn_restrictTimeMeasureLp n f
    filter_upwards [coeFn_extendToNnvolumeLp n (restrictTimeMeasureLp n f),
      (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).mp h1,
      coeFn_truncNnvolumeLp n f] with u hu1 hu2 hu3
    exact hu1.trans (hu2.trans hu3.symm)
  have hstep (n : ℕ) : L (truncNnvolumeLp n f) =
      hB.wienerIntegralL2 n (restrictTimeMeasureLp n f) := by
    rw [← htr_eq n]; exact congrArg (· (restrictTimeMeasureLp n f)) (hLn n)
  have hlimL : Tendsto (fun n : ℕ ↦ L (truncNnvolumeLp n f)) atTop (𝓝 (L f)) :=
    (L.continuous.tendsto f).comp (tendsto_truncNnvolumeLp f)
  exact tendsto_nhds_unique (hlimL.congr hstep) (tendsto_wienerIntegralL2_whiteNoiseL2 hB f)

/-- Norm preservation (`L²` isometry) for `whiteNoiseL2`. -/
@[grind =]
theorem norm_whiteNoiseL2 (hB : IsPreBrownianReal B P) (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    ‖whiteNoiseL2 hB f‖ = ‖f‖ := (whiteNoiseL2 hB).norm_map f

/-- Inner product preservation for global half-line Gaussian white-noise integrals. -/
@[grind =]
theorem inner_whiteNoiseL2 (hB : IsPreBrownianReal B P)
    (f g : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    ⟪whiteNoiseL2 hB f, whiteNoiseL2 hB g⟫_ℝ = ⟪f, g⟫_ℝ := (whiteNoiseL2 hB).inner_map_map f g

/-- Squared `L²(P)` norm of `whiteNoiseL2 hB f` equals the half-line Lebesgue integral of `f^2`. -/
theorem norm_whiteNoiseL2_sq (hB : IsPreBrownianReal B P) (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    ‖whiteNoiseL2 hB f‖ ^ 2 = ∫ s, (f s) ^ 2 ∂nnvolume := by
  rw [norm_whiteNoiseL2, lp_norm_sq_eq_integral]

/-- Every global Gaussian white-noise integral has expectation zero under `P`. -/
@[simp, grind =]
theorem integral_whiteNoiseL2_eq_zero (hB : IsPreBrownianReal B P)
    (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) : ∫ ω, whiteNoiseL2 hB f ω ∂P = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let oneP : Lp ℝ 2 P := Lp.const 2 P (1 : ℝ)
  have hint_eq (Y : Lp ℝ 2 P) : ∫ ω, Y ω ∂P = ⟪oneP, Y⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 P (1 : ℝ)] with ω h1; rw [h1]; simp
  have hlim : Tendsto (fun n : ℕ ↦ ⟪oneP, hB.wienerIntegralL2 n (restrictTimeMeasureLp n f)⟫_ℝ)
      atTop (𝓝 ⟪oneP, whiteNoiseL2 hB f⟫_ℝ) :=
    ((innerSL ℝ oneP).continuous.tendsto _).comp (tendsto_wienerIntegralL2_whiteNoiseL2 hB f)
  have h0 (n : ℕ) : ⟪oneP, hB.wienerIntegralL2 n (restrictTimeMeasureLp n f)⟫_ℝ = 0 := by
    rw [← hint_eq, hB.integral_wienerIntegralL2_eq_zero]
  rw [hint_eq]; exact tendsto_nhds_unique (hlim.congr h0) tendsto_const_nhds

/-- Covariance of two global Gaussian white-noise integrals equals the half-line Lebesgue integral
of the pointwise product of their integrands. -/
theorem covariance_whiteNoiseL2 (hB : IsPreBrownianReal B P)
    (f g : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    cov[whiteNoiseL2 hB f, whiteNoiseL2 hB g; P] = ∫ s, f s * g s ∂nnvolume := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _), integral_whiteNoiseL2_eq_zero,
    integral_whiteNoiseL2_eq_zero, mul_zero, sub_zero]
  have hin : ∫ ω, whiteNoiseL2 hB f ω * whiteNoiseL2 hB g ω ∂P =
      ⟪whiteNoiseL2 hB f, whiteNoiseL2 hB g⟫_ℝ := by
    rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_comm])
  simp_rw [Pi.mul_apply]; rw [hin, inner_whiteNoiseL2, L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_comm])

/-- Variance of `whiteNoiseL2 hB f` equals the half-line Lebesgue integral of `f^2`. -/
theorem variance_whiteNoiseL2 (hB : IsPreBrownianReal B P)
    (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    Var[whiteNoiseL2 hB f; P] = ∫ s, (f s) ^ 2 ∂nnvolume := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [← covariance_self (Lp.stronglyMeasurable _).aemeasurable, covariance_whiteNoiseL2]
  simp_rw [sq]

/-- **Centered Gaussian law of the global white-noise integral**: for every
`f : Lp ℝ 2 nnvolume`, `whiteNoiseL2 hB f` has distribution `gaussianReal 0 (‖f‖ ^ 2).toNNReal`
under `P`. -/
theorem hasLaw_whiteNoiseL2 (hB : IsPreBrownianReal B P)
    (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    HasLaw (whiteNoiseL2 hB f) (gaussianReal 0 (‖f‖ ^ 2).toNNReal) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let g : ℕ → Lp ℝ 2 P := fun n ↦ hB.wienerIntegralL2 n (restrictTimeMeasureLp n f)
  let target : Lp ℝ 2 P := whiteNoiseL2 hB f
  have hg_tend : Tendsto g atTop (𝓝 target) := tendsto_wienerIntegralL2_whiteNoiseL2 hB f
  have hdist : TendstoInDistribution (fun n ↦ ⇑(g n)) atTop (⇑target) (fun _ ↦ P) P :=
    (tendstoInMeasure_of_tendsto_Lp hg_tend).tendstoInDistribution fun n ↦
      (Lp.stronglyMeasurable (g n)).aemeasurable
  refine ⟨(Lp.stronglyMeasurable target).aemeasurable, Measure.ext_of_charFun ?_⟩
  ext t
  have hcf_n (n : ℕ) : charFun (P.map (⇑(g n))) t =
      Complex.exp (Complex.ofReal (-(‖g n‖ ^ 2 * t ^ 2 / 2))) := by
    rw [(hB.hasLaw_wienerIntegralL2 n (restrictTimeMeasureLp n f)).map_eq, charFun_gaussianReal]
    dsimp only [g]; rw [hB.norm_wienerIntegralL2]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow, coe_nnNorm,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, zero_sub]
  have heq : charFun (P.map (⇑target)) t =
      Complex.exp (Complex.ofReal (-(‖target‖ ^ 2 * t ^ 2 / 2))) :=
    tendsto_nhds_unique ((hdist.tendsto_charFun t).congr hcf_n) <|
      (Complex.continuous_exp.tendsto _).comp ((Complex.continuous_ofReal.tendsto _).comp
        ((((hg_tend.norm.pow 2).mul_const (t ^ 2)).div_const 2).neg))
  change charFun (P.map (⇑target)) t = charFun (gaussianReal 0 (‖f‖ ^ 2).toNNReal) t
  rw [heq, charFun_gaussianReal, norm_whiteNoiseL2 hB f, Real.coe_toNNReal _ (sq_nonneg _)]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, zero_sub]

/-- Every global white-noise integral `whiteNoiseL2 hB f` has a Gaussian law under `P`. -/
theorem hasGaussianLaw_whiteNoiseL2 (hB : IsPreBrownianReal B P)
    (f : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) : HasGaussianLaw (whiteNoiseL2 hB f) P :=
  (hasLaw_whiteNoiseL2 hB f).hasGaussianLaw

/-- Any pair of global white-noise integrals `(whiteNoiseL2 hB f, whiteNoiseL2 hB g)` is jointly
Gaussian on `ℝ × ℝ` under `P`. -/
theorem hasGaussianLaw_prod_whiteNoiseL2 (hB : IsPreBrownianReal B P)
    (f g : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    HasGaussianLaw (fun ω ↦ (whiteNoiseL2 hB f ω, whiteNoiseL2 hB g ω)) P := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have haemeas : AEMeasurable (fun ω ↦ (whiteNoiseL2 hB f ω, whiteNoiseL2 hB g ω)) P :=
    (Lp.stronglyMeasurable _).aemeasurable.prodMk (Lp.stronglyMeasurable _).aemeasurable
  refine ⟨haemeas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  let α : ℝ := L (1, 0); let β : ℝ := L (0, 1)
  have hL_pair (x y : ℝ) : L (x, y) = α * x + β * y := by
    conv_lhs => rw [show (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; dsimp only [α, β]; ring
  let h : Lp ℝ 2 (nnvolume : Measure ℝ≥0) := α • f + β • g
  refine ⟨0, (‖h‖ ^ 2).toNNReal, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable haemeas]
  have hae : L ∘ (fun ω ↦ (whiteNoiseL2 hB f ω, whiteNoiseL2 hB g ω)) =ᵐ[P] whiteNoiseL2 hB h := by
    rw [show whiteNoiseL2 hB h = α • whiteNoiseL2 hB f + β • whiteNoiseL2 hB g by
      simp [h, map_add, map_smul]]
    filter_upwards [Lp.coeFn_add (α • whiteNoiseL2 hB f) (β • whiteNoiseL2 hB g),
      Lp.coeFn_smul α (whiteNoiseL2 hB f), Lp.coeFn_smul β (whiteNoiseL2 hB g)]
      with ω hadd hsmul1 hsmul2
    simp only [Function.comp_apply, hL_pair]
    rw [hadd, Pi.add_apply, hsmul1, hsmul2]; simp [Pi.smul_apply, smul_eq_mul]
  rw [Measure.map_congr hae, (hasLaw_whiteNoiseL2 hB h).map_eq]

/-- **Orthogonality–independence equivalence for global Gaussian white-noise integrals**:
`whiteNoiseL2 hB f` and `whiteNoiseL2 hB g` are stochastically independent under `P` if and only if
`⟪f, g⟫_ℝ = 0` in `Lp ℝ 2 nnvolume`. -/
theorem indepFun_whiteNoiseL2_iff (hB : IsPreBrownianReal B P)
    (f g : Lp ℝ 2 (nnvolume : Measure ℝ≥0)) :
    IndepFun (whiteNoiseL2 hB f) (whiteNoiseL2 hB g) P ↔ ⟪f, g⟫_ℝ = 0 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hcov : cov[whiteNoiseL2 hB f, whiteNoiseL2 hB g; P] = ⟪f, g⟫_ℝ := by
    rw [covariance_whiteNoiseL2, L2.inner_def]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_comm])
  refine ⟨fun hind ↦ hcov ▸ hind.covariance_eq_zero (Lp.memLp _) (Lp.memLp _), fun horth ↦ ?_⟩
  exact (hasGaussianLaw_prod_whiteNoiseL2 hB f g).indepFun_of_covariance_eq_zero
    (hcov.trans horth)

end WhiteNoiseIsometry

/-! ### 2. Weighted white noise, local `L²` integrands, and finite-horizon energy -/

section WeightedWhiteNoiseAndEnergy

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Local square-integrability on every finite half-open horizon `(0, T]` with respect to Lebesgue
time measure `timeMeasure T`. -/
def IsLocallyL2 (ψ : ℝ≥0 → ℝ) : Prop := ∀ T : ℝ≥0, MemLp ψ 2 (timeMeasure T)

/-- Definitional `↔` characterization of `IsLocallyL2`. -/
@[simp, grind =]
theorem isLocallyL2_iff {ψ : ℝ≥0 → ℝ} : IsLocallyL2 ψ ↔ ∀ T : ℝ≥0, MemLp ψ 2 (timeMeasure T) := by
  rfl

/-- Horizon projection of `IsLocallyL2`. -/
theorem IsLocallyL2.memLp {ψ : ℝ≥0 → ℝ} (hψ : IsLocallyL2 ψ) (T : ℝ≥0) :
    MemLp ψ 2 (timeMeasure T) := hψ T

/-- Every `IsLocallyL2` function has Lebesgue-integrable square on `(0, T]` for all `T : ℝ≥0`. -/
theorem IsLocallyL2.integrableOn_sq {ψ : ℝ≥0 → ℝ} (hψ : IsLocallyL2 ψ) (T : ℝ≥0) :
    IntegrableOn (fun u ↦ (ψ u) ^ 2) (Ioc 0 T) nnvolume := by
  rw [IntegrableOn, ← timeMeasure_eq_restrict_nnvolume]; exact (hψ.memLp T).integrable_sq

/-- Every continuous function `ψ : ℝ≥0 → ℝ` belongs to `IsLocallyL2`. -/
theorem IsLocallyL2.of_continuous {ψ : ℝ≥0 → ℝ} (hψ : Continuous ψ) : IsLocallyL2 ψ := fun T ↦ by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hψ.continuousOn
  refine MemLp.of_bound hψ.measurable.aestronglyMeasurable C ?_
  rw [timeMeasure_eq_restrict_nnvolume]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hC u ⟨bot_le, hu.2⟩

/-- Every globally square-integrable function `ψ ∈ L²(ℝ≥0, nnvolume)` belongs to `IsLocallyL2`. -/
theorem IsLocallyL2.of_memLp_nnvolume {ψ : ℝ≥0 → ℝ} (hψ : MemLp ψ 2 nnvolume) :
    IsLocallyL2 ψ := fun T ↦ by rw [timeMeasure_eq_restrict_nnvolume]; exact hψ.restrict (Ioc 0 T)

/-- Constant functions on `ℝ≥0` belong to `IsLocallyL2`. -/
theorem IsLocallyL2.const (c : ℝ) : IsLocallyL2 (fun _ ↦ c) := fun _ ↦ memLp_const c

/-- Scalar multiplication preserves `IsLocallyL2`. -/
theorem IsLocallyL2.const_mul {ψ : ℝ≥0 → ℝ} (hψ : IsLocallyL2 ψ) (c : ℝ) :
    IsLocallyL2 (fun u ↦ c * ψ u) := fun T ↦ (hψ.memLp T).const_mul c

/-- Pointwise addition preserves `IsLocallyL2`. -/
theorem IsLocallyL2.add {ψ₁ ψ₂ : ℝ≥0 → ℝ} (h₁ : IsLocallyL2 ψ₁) (h₂ : IsLocallyL2 ψ₂) :
    IsLocallyL2 (ψ₁ + ψ₂) := fun T ↦ (h₁.memLp T).add (h₂.memLp T)

/-- Non-totalized `ℝ≥0∞` lower-integral characterization of `IsLocallyL2` for measurable `ψ`:
`IsLocallyL2 ψ` holds if and only if `∫⁻ u in Ioc 0 t, ‖ψ u‖ₑ ^ 2 ∂nnvolume < ∞` for every finite
horizon `t : ℝ≥0`. -/
theorem isLocallyL2_iff_forall_lintegral_sq_lt_top {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) :
    IsLocallyL2 ψ ↔ ∀ t : ℝ≥0, ∫⁻ u in Ioc 0 t, ‖ψ u‖ₑ ^ 2 ∂nnvolume < ∞ := by
  constructor
  · intro hψ t
    have he : eLpNorm ψ 2 (timeMeasure t) < ∞ := hψ.memLp t
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hψm.aestronglyMeasurable, ENNReal.toReal_ofNat, timeMeasure_eq_restrict_nnvolume] at he
    have hlt := ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ 2) he.ne
    rw [← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one] at hlt
    simpa only [ENNReal.rpow_two] using hlt
  · intro hfin t
    change eLpNorm ψ 2 (timeMeasure t) < ∞
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hψm.aestronglyMeasurable, ENNReal.toReal_ofNat, timeMeasure_eq_restrict_nnvolume]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    simpa only [ENNReal.rpow_two] using (hfin t).ne

/-- Cumulative deterministic quadratic energy `∫ u in Ioc 0 t, (ψ u) ^ 2 ∂nnvolume` on `(0, t]`. -/
def energyPhi (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := ∫ u in Ioc 0 t, (ψ u) ^ 2 ∂nnvolume

/-- Definitional unfolding lemma for `energyPhi`. -/
theorem energyPhi_def (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) :
    energyPhi ψ t = ∫ u in Ioc 0 t, (ψ u) ^ 2 ∂nnvolume := by rfl

/-- At horizon `t = 0`, `energyPhi ψ 0` vanishes identically. -/
@[simp, grind =]
theorem energyPhi_zero (ψ : ℝ≥0 → ℝ) : energyPhi ψ 0 = 0 := by simp [energyPhi]

/-- `energyPhi ψ t` is nonnegative for every `ψ` and `t`. -/
theorem energyPhi_nonneg (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) : 0 ≤ energyPhi ψ t :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Under `IsLocallyL2 ψ`, `t ↦ energyPhi ψ t` is monotone nondecreasing on `ℝ≥0`. -/
theorem monotone_energyPhi {ψ : ℝ≥0 → ℝ} (hψ : IsLocallyL2 ψ) : Monotone (energyPhi ψ) :=
  fun _ t hst ↦ setIntegral_mono_set (hψ.integrableOn_sq t) (.of_forall fun _ ↦ sq_nonneg _)
    (.of_forall fun _ hu ↦ Ioc_subset_Ioc_right hst hu)

/-- Increment identity for `energyPhi`: for `s ≤ t` and `IsLocallyL2 ψ`,
`energyPhi ψ t - energyPhi ψ s = ∫ u in Ioc s t, (ψ u) ^ 2 ∂nnvolume`. -/
theorem energyPhi_sub_of_le {ψ : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t) (hψ : IsLocallyL2 ψ) :
    energyPhi ψ t - energyPhi ψ s = ∫ u in Ioc s t, (ψ u) ^ 2 ∂nnvolume := by
  have hdisj : Disjoint (Ioc 0 s) (Ioc s t) := disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
  have hunion : Ioc (0 : ℝ≥0) s ∪ Ioc s t = Ioc 0 t :=
    Ioc_union_Ioc_eq_Ioc (bot_le : (0 : ℝ≥0) ≤ s) hst
  have hint_st := (hψ.integrableOn_sq t).mono_set (Ioc_subset_Ioc_left (bot_le : (0 : ℝ≥0) ≤ s))
  linarith [show energyPhi ψ t = energyPhi ψ s + ∫ u in Ioc s t, (ψ u) ^ 2 ∂nnvolume by
    rw [energyPhi_def, energyPhi_def, ← hunion,
      setIntegral_union hdisj measurableSet_Ioc (hψ.integrableOn_sq s) hint_st]]

/-- If `ψ : ℝ≥0 → ℝ` is continuous and strictly positive everywhere, then `energyPhi ψ` is
strictly increasing on `ℝ≥0`. -/
theorem strictMono_energyPhi_of_continuous_pos {ψ : ℝ≥0 → ℝ} (hψc : Continuous ψ)
    (hψp : ∀ t, 0 < ψ t) : StrictMono (energyPhi ψ) := by
  intro s t hst
  have hψ : IsLocallyL2 ψ := .of_continuous hψc
  rw [← sub_pos, energyPhi_sub_of_le hst.le hψ]
  obtain ⟨u₀, _, hu₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨s, le_rfl, hst.le⟩
    (hψc.pow 2).continuousOn
  have hlen_pos : 0 < ((t - s : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub hst.le, sub_pos]; exact_mod_cast hst
  calc 0 < ((t - s : ℝ≥0) : ℝ) * (ψ u₀) ^ 2 := mul_pos hlen_pos (pow_pos (hψp u₀) 2)
    _ = ∫ _ in Ioc s t, (ψ u₀) ^ 2 ∂nnvolume := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal]
    _ ≤ ∫ u in Ioc s t, (ψ u) ^ 2 ∂nnvolume :=
        setIntegral_mono_on
          (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
          ((hψ.integrableOn_sq t).mono_set (Ioc_subset_Ioc_left (bot_le : (0 : ℝ≥0) ≤ s)))
          measurableSet_Ioc fun u hu ↦ hu₀_min ⟨hu.1.le, hu.2⟩

/-- Distributional pairing `∫ (ψ(s) φ(s)) ξ(s) ds` of the weighted Gaussian white noise
`Ξ(s) = ψ(s) ξ(s)` against a test function `φ` with `ψ · φ ∈ L²(ℝ≥0, nnvolume)`. -/
def weightedWhiteNoiseL2 (hB : IsPreBrownianReal B P) {ψ φ : ℝ≥0 → ℝ}
    (hprod : MemLp (fun s ↦ ψ s * φ s) 2 nnvolume) : Lp ℝ 2 P :=
  whiteNoiseL2 hB (hprod.toLp (fun s ↦ ψ s * φ s))

/-- Definitional unfolding lemma for `weightedWhiteNoiseL2`. -/
theorem weightedWhiteNoiseL2_def (hB : IsPreBrownianReal B P) {ψ φ : ℝ≥0 → ℝ}
    (hprod : MemLp (fun s ↦ ψ s * φ s) 2 nnvolume) :
    weightedWhiteNoiseL2 hB hprod = whiteNoiseL2 hB (hprod.toLp (fun s ↦ ψ s * φ s)) := by rfl

/-- Every weighted white-noise pairing `weightedWhiteNoiseL2 hB hprod` has zero expectation. -/
@[simp, grind =]
theorem integral_weightedWhiteNoiseL2_eq_zero (hB : IsPreBrownianReal B P) {ψ φ : ℝ≥0 → ℝ}
    (hprod : MemLp (fun s ↦ ψ s * φ s) 2 nnvolume) :
    ∫ ω, weightedWhiteNoiseL2 hB hprod ω ∂P = 0 := integral_whiteNoiseL2_eq_zero hB _

/-- Centered Gaussian law of the weighted white-noise pairing `weightedWhiteNoiseL2 hB hprod`. -/
theorem hasLaw_weightedWhiteNoiseL2 (hB : IsPreBrownianReal B P) {ψ φ : ℝ≥0 → ℝ}
    (hprod : MemLp (fun s ↦ ψ s * φ s) 2 nnvolume) :
    HasLaw (weightedWhiteNoiseL2 hB hprod)
      (gaussianReal 0 (∫ s, (ψ s * φ s) ^ 2 ∂nnvolume).toNNReal) P := by
  have hsq : ‖hprod.toLp (fun s ↦ ψ s * φ s)‖ ^ 2 = ∫ s, (ψ s * φ s) ^ 2 ∂nnvolume := by
    rw [lp_norm_sq_eq_integral]
    exact integral_congr_ae (hprod.coeFn_toLp.mono fun _ hs ↦ congrArg (· ^ 2) hs)
  rw [← hsq]; exact hasLaw_whiteNoiseL2 hB _

/-- Distributional covariance of weighted Gaussian white noise `Ξ(s) = ψ(s) ξ(s)` paired against
two test functions `φ₁, φ₂`, realizing the formal identity `E[Ξ(t) Ξ(s)] = ψ(t) ψ(s) δ(t - s)` in
`L²(ℝ≥0, nnvolume)`. -/
theorem covariance_weightedWhiteNoiseL2 (hB : IsPreBrownianReal B P) {ψ φ₁ φ₂ : ℝ≥0 → ℝ}
    (hprod₁ : MemLp (fun s ↦ ψ s * φ₁ s) 2 nnvolume)
    (hprod₂ : MemLp (fun s ↦ ψ s * φ₂ s) 2 nnvolume) :
    cov[weightedWhiteNoiseL2 hB hprod₁, weightedWhiteNoiseL2 hB hprod₂; P] =
      ∫ s, (ψ s) ^ 2 * (φ₁ s * φ₂ s) ∂nnvolume := by
  rw [weightedWhiteNoiseL2_def, weightedWhiteNoiseL2_def, covariance_whiteNoiseL2]
  refine integral_congr_ae ?_
  filter_upwards [hprod₁.coeFn_toLp, hprod₂.coeFn_toLp] with s h1 h2
  rw [h1, h2]; ring

/-- Finite-horizon integrated weighted white noise `∫_0^t ψ(u) ξ(u) du` in `Lp ℝ 2 P` for any
local `L²` weight `ψ`. -/
def horizonWhiteNoiseL2 (hB : IsPreBrownianReal B P) {ψ : ℝ≥0 → ℝ} (hψ : IsLocallyL2 ψ)
    (t : ℝ≥0) : Lp ℝ 2 P :=
  hB.wienerIntegralL2 t ((hψ.memLp t).toLp ψ)

/-- Definitional unfolding lemma for `horizonWhiteNoiseL2`. -/
theorem horizonWhiteNoiseL2_def (hB : IsPreBrownianReal B P) {ψ : ℝ≥0 → ℝ} (hψ : IsLocallyL2 ψ)
    (t : ℝ≥0) : horizonWhiteNoiseL2 hB hψ t = hB.wienerIntegralL2 t ((hψ.memLp t).toLp ψ) := by
  rfl

/-- For `IsLocallyL2 ψ`, multiplying `ψ` by `(Ioc 0 t).indicator 1` yields a globally
square-integrable function on `(ℝ≥0, nnvolume)`. -/
theorem IsLocallyL2.memLp_mul_indicator_Ioc_one {ψ : ℝ≥0 → ℝ} (hψ : IsLocallyL2 ψ) (t : ℝ≥0) :
    MemLp (fun s ↦ ψ s * (Ioc 0 t).indicator 1 s) 2 nnvolume := by
  have heq : (fun s ↦ ψ s * (Ioc 0 t).indicator (1 : ℝ≥0 → ℝ) s) = (Ioc 0 t).indicator ψ := by
    ext s; by_cases hs : s ∈ Ioc 0 t <;> simp [hs]
  rw [heq, memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
    ← timeMeasure_eq_restrict_nnvolume]; exact hψ.memLp t

/-- `horizonWhiteNoiseL2` agrees with `weightedWhiteNoiseL2` paired against the horizon indicator
`(Ioc 0 t).indicator 1`. -/
theorem horizonWhiteNoiseL2_eq_weightedWhiteNoiseL2 (hB : IsPreBrownianReal B P) {ψ : ℝ≥0 → ℝ}
    (hψ : IsLocallyL2 ψ) (t : ℝ≥0)
    (hprod : MemLp (fun s ↦ ψ s * (Ioc 0 t).indicator 1 s) 2 nnvolume :=
      hψ.memLp_mul_indicator_Ioc_one t) :
    horizonWhiteNoiseL2 hB hψ t = weightedWhiteNoiseL2 hB hprod := by
  symm; rw [weightedWhiteNoiseL2_def, horizonWhiteNoiseL2_def]
  have hzero : ∀ᵐ s ∂nnvolume,
      s ∈ Ioi t → hprod.toLp (fun u ↦ ψ u * (Ioc 0 t).indicator 1 u) s = 0 := by
    filter_upwards [hprod.coeFn_toLp] with s hs hst
    rw [hs, indicator_of_notMem (fun h : s ∈ Ioc 0 t ↦ hst.not_ge h.2), mul_zero]
  rw [whiteNoiseL2_eq_wienerIntegralL2_of_ae_zero_Ioi hB hzero]; congr 1; apply Lp.ext
  have hprod_res : ⇑(hprod.toLp (fun u ↦ ψ u * (Ioc 0 t).indicator 1 u)) =ᵐ[timeMeasure t]
      fun u ↦ ψ u * (Ioc 0 t).indicator 1 u := by
    rw [timeMeasure_eq_restrict_nnvolume]; exact ae_restrict_of_ae hprod.coeFn_toLp
  have hmem_t : ∀ᵐ s ∂timeMeasure t, s ∈ Ioc 0 t := by
    rw [timeMeasure_eq_restrict_nnvolume]; exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [coeFn_restrictTimeMeasureLp t _, hprod_res, (hψ.memLp t).coeFn_toLp, hmem_t]
    with s h1 h2 h3 hs_mem
  rw [h1, h2, h3, indicator_of_mem hs_mem, Pi.one_apply, mul_one]

/-- Every finite-horizon integrated weighted white noise has expectation zero under `P`. -/
@[simp, grind =]
theorem integral_horizonWhiteNoiseL2_eq_zero (hB : IsPreBrownianReal B P) {ψ : ℝ≥0 → ℝ}
    (hψ : IsLocallyL2 ψ) (t : ℝ≥0) :
    ∫ ω, horizonWhiteNoiseL2 hB hψ t ω ∂P = 0 := hB.integral_wienerIntegralL2_eq_zero t _

/-- Centered Gaussian law `gaussianReal 0 (energyPhi ψ t).toNNReal` of `horizonWhiteNoiseL2`. -/
theorem hasLaw_horizonWhiteNoiseL2 (hB : IsPreBrownianReal B P) {ψ : ℝ≥0 → ℝ}
    (hψ : IsLocallyL2 ψ) (t : ℝ≥0) :
    HasLaw (horizonWhiteNoiseL2 hB hψ t) (gaussianReal 0 (energyPhi ψ t).toNNReal) P := by
  have hvar : (‖(hψ.memLp t).toLp ψ‖₊ ^ 2 : ℝ≥0) = (energyPhi ψ t).toNNReal := by
    apply NNReal.eq; rw [NNReal.coe_pow, coe_nnNorm, Real.coe_toNNReal _ (energyPhi_nonneg ψ t),
      lp_norm_sq_eq_integral, energyPhi_def, ← timeMeasure_eq_restrict_nnvolume]
    exact integral_congr_ae (((hψ.memLp t).coeFn_toLp).mono fun _ hu ↦ congrArg (· ^ 2) hu)
  rw [horizonWhiteNoiseL2_def, ← hvar]; exact hB.hasLaw_wienerIntegralL2 t _

/-- Two-time covariance of `horizonWhiteNoiseL2` equals `energyPhi ψ (min s t)`. -/
theorem covariance_horizonWhiteNoiseL2 (hB : IsPreBrownianReal B P) {ψ : ℝ≥0 → ℝ}
    (hψ : IsLocallyL2 ψ) (s t : ℝ≥0) :
    cov[horizonWhiteNoiseL2 hB hψ s, horizonWhiteNoiseL2 hB hψ t; P] = energyPhi ψ (min s t) := by
  rw [horizonWhiteNoiseL2_eq_weightedWhiteNoiseL2 hB hψ s,
    horizonWhiteNoiseL2_eq_weightedWhiteNoiseL2 hB hψ t, covariance_weightedWhiteNoiseL2]
  have hind : (fun u ↦ (ψ u) ^ 2 * ((Ioc 0 s).indicator (1 : ℝ≥0 → ℝ) u *
      (Ioc 0 t).indicator (1 : ℝ≥0 → ℝ) u)) =
      (Ioc 0 (min s t)).indicator (fun u ↦ (ψ u) ^ 2) := by
    ext u; by_cases hus : u ∈ Ioc 0 s <;> by_cases hut : u ∈ Ioc 0 t <;> simp_all [Set.mem_Ioc]
  rw [hind, integral_indicator measurableSet_Ioc, energyPhi_def]

/-- Variance of `horizonWhiteNoiseL2 hB hψ t` equals the finite-horizon quadratic energy
`energyPhi ψ t`. -/
theorem variance_horizonWhiteNoiseL2_eq_energyPhi (hB : IsPreBrownianReal B P) {ψ : ℝ≥0 → ℝ}
    (hψ : IsLocallyL2 ψ) (t : ℝ≥0) : Var[horizonWhiteNoiseL2 hB hψ t; P] = energyPhi ψ t := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [← covariance_self (Lp.stronglyMeasurable _).aemeasurable, covariance_horizonWhiteNoiseL2,
    min_self]

/-- Second moment of `horizonWhiteNoiseL2 hB hψ t` equals the finite-horizon quadratic energy
`energyPhi ψ t = ∫ u in Ioc 0 t, (ψ u) ^ 2 ∂nnvolume`. -/
theorem integral_sq_horizonWhiteNoiseL2_eq_energyPhi (hB : IsPreBrownianReal B P) {ψ : ℝ≥0 → ℝ}
    (hψ : IsLocallyL2 ψ) (t : ℝ≥0) :
    ∫ ω, (horizonWhiteNoiseL2 hB hψ t ω) ^ 2 ∂P = energyPhi ψ t := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hvar := variance_horizonWhiteNoiseL2_eq_energyPhi hB hψ t
  rw [variance_eq_sub (Lp.memLp _), integral_horizonWhiteNoiseL2_eq_zero,
    zero_pow two_ne_zero, sub_zero] at hvar
  simpa only [Pi.pow_apply] using hvar

private lemma energyPhi_eq_intervalIntegral (T : ℝ≥0) (f : ℝ → ℝ) :
    ∫ s in Ioc 0 T, f (s : ℝ) ∂nnvolume = ∫ u in (0 : ℝ)..T, f u := by
  have hmap : (nnvolume.restrict (Ioc 0 T)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (0 : ℝ) T) := by
    rw [nnvolume_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_right.mpr fun u (hu : u ∈ Ioc (0 : ℝ) T) ↦ Set.mem_Ici.mpr hu.1.le]
  rw [intervalIntegral.integral_of_le T.coe_nonneg]
  by_cases hint : IntegrableOn f (Ioc (0 : ℝ) T) volume
  · rw [← hmap, integral_map NNReal.continuous_coe.measurable.aemeasurable
      (by rw [hmap]; exact hint.aestronglyMeasurable)]
  · have hnot_dom : ¬ IntegrableOn (fun s : ℝ≥0 ↦ f (s : ℝ)) (Ioc 0 T) nnvolume := fun h ↦
      hint (by rw [IntegrableOn, ← hmap]
               exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mpr h)
    rw [integral_undef hnot_dom, integral_undef hint]

private lemma memLp_exp_neg_mul_nnvolume (c : ℝ) :
    MemLp (fun u : ℝ≥0 ↦ c * Real.exp (-(u : ℝ))) 2 nnvolume := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have hint_real : IntegrableOn (fun x : ℝ ↦ (c * Real.exp (-x)) ^ 2) (Ici 0) volume := by
    rw [show (fun x : ℝ ↦ (c * Real.exp (-x)) ^ 2) = fun x : ℝ ↦ c ^ 2 * Real.exp ((-2) * x) by
      ext x; rw [mul_pow, ← Real.exp_nat_mul]; congr 1; ring_nf,
      integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul (c ^ 2)
  rw [IntegrableOn, ← map_coe_nnvolume] at hint_real
  exact (NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff).mp hint_real

/-- Concrete counterexample for `README.md#formalization-notes` on the missing exponent and
global-norm domain in
the integrated weighted white-noise energy identity: for the smooth, strictly positive, globally
`L²(ℝ≥0)` function `ψ(u) = 2 exp(-u)` at `t = 1`, `energyPhi ψ 1` differs both from the unsquared
horizon `L²` norm `√(energyPhi ψ 1)` and from the global squared `L²(ℝ≥0)` norm
`∫ u, (ψ u) ^ 2 ∂nnvolume`. -/
theorem errata_lemma_2_6_missing_sq_counterexample :
    let ψ : ℝ≥0 → ℝ := fun u ↦ 2 * Real.exp (-(u : ℝ))
    Continuous ψ ∧ (∀ u, 0 < ψ u) ∧ MemLp ψ 2 nnvolume ∧
      energyPhi ψ 1 ≠ Real.sqrt (energyPhi ψ 1) ∧
      energyPhi ψ 1 ≠ ∫ u, (ψ u) ^ 2 ∂nnvolume := by
  intro ψ
  have hcont : Continuous ψ := by fun_prop
  have hpos : ∀ u, 0 < ψ u := fun _ ↦ mul_pos two_pos (Real.exp_pos _)
  have hmem : MemLp ψ 2 nnvolume := memLp_exp_neg_mul_nnvolume 2
  have hphi1_gt : 1 < energyPhi ψ 1 := by
    have heq : energyPhi ψ 1 = 2 * (1 - Real.exp (-2)) := by
      let g : ℝ → ℝ := fun x ↦ 4 * Real.exp (-2 * x)
      rw [energyPhi_def, show (fun u : ℝ≥0 ↦ (ψ u) ^ 2) = fun u : ℝ≥0 ↦ g (u : ℝ) by
        ext u; dsimp only [ψ, g]; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf,
        energyPhi_eq_intervalIntegral 1 g, NNReal.coe_one]
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun y : ℝ ↦ -2 * Real.exp (-2 * y)) (g x) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) x := by
          simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
        exact (h1.exp.const_mul (-2 : ℝ)).congr_deriv (by dsimp only [g]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous g).intervalIntegrable _ _)]
      simp only [mul_one, mul_zero, Real.exp_zero]; ring
    have hexp_neg2 : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith [Real.add_one_le_exp (2 : ℝ)]
    linarith
  have hne_sqrt : energyPhi ψ 1 ≠ Real.sqrt (energyPhi ψ 1) := fun h ↦ by
    have hsq := (congrArg (· ^ 2) h).trans (Real.sq_sqrt (by linarith))
    nlinarith
  have hne_glob : energyPhi ψ 1 ≠ ∫ u, (ψ u) ^ 2 ∂nnvolume :=
    ((strictMono_energyPhi_of_continuous_pos hcont hpos (by norm_num : (1 : ℝ≥0) < 2)).trans_le
      (setIntegral_le_integral hmem.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
        (s := Ioc 0 2))).ne
  exact ⟨hcont, hpos, hmem, hne_sqrt, hne_glob⟩

end WeightedWhiteNoiseAndEnergy

/-! ### 3. Deterministic Itô–Wiener bridge, increment independence, and stochastic exponential -/

section DeterministicItoWienerBridge

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- Deterministic time-dependent process `(t, ω) ↦ ψ t` on `ℝ≥0 × Ω`. -/
def detProcess (Ω : Type*) (ψ : ℝ≥0 → ℝ) : ℝ≥0 → Ω → ℝ := fun t _ ↦ ψ t

/-- Definitional unfolding lemma for `detProcess`. -/
theorem detProcess_def (Ω : Type*) (ψ : ℝ≥0 → ℝ) : detProcess Ω ψ = fun t _ ↦ ψ t := by rfl

/-- Pointwise evaluation of `detProcess Ω ψ`. -/
@[simp, grind =]
theorem detProcess_apply (Ω : Type*) (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) :
    detProcess Ω ψ t ω = ψ t := by rfl

/-- Every Borel-measurable deterministic function `ψ : ℝ≥0 → ℝ` defines a strongly predictable
process `detProcess Ω ψ` on any raw filtration `ℱ`. -/
theorem isStronglyPredictable_detProcess {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) :
    IsStronglyPredictable ℱ (detProcess Ω ψ) :=
  (hψm.comp ℱ.measurable_fst_predictable).stronglyMeasurable

/-- On a finite measure space, every measurable `IsLocallyL2` function `ψ` yields a
`BrownianIntegrable` deterministic process `detProcess Ω ψ`. -/
theorem brownianIntegrable_detProcess [IsFiniteMeasure P] {ψ : ℝ≥0 → ℝ}
    (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) :
    BrownianIntegrable ℱ P (detProcess Ω ψ) := by
  refine ⟨isStronglyPredictable_detProcess hψm, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact (hψ.memLp T).comp_fst P

/-- Every measurable `IsLocallyL2` function `ψ` yields a `LocallyBrownianIntegrable` deterministic
process `detProcess Ω ψ`. -/
theorem locallyBrownianIntegrable_detProcess {ψ : ℝ≥0 → ℝ}
    (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) :
    LocallyBrownianIntegrable ℱ P (detProcess Ω ψ) := by
  refine ⟨isStronglyPredictable_detProcess hψm, .of_forall fun _ T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact hψ.memLp T

/-- The cumulative quadratic variation of `detProcess Ω ψ` equals `energyPhi ψ t` identically. -/
@[grind =]
theorem itoQuadVar_detProcess_eq_energyPhi (ψ : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) :
    itoQuadVar (detProcess Ω ψ) t ω = energyPhi ψ t := by
  rw [itoQuadVar_apply, energyPhi_def]; rfl

private lemma itoIntegral_detProcess_congr_ae_timeMeasure
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {g₁ g₂ : ℝ≥0 → ℝ} (hgm₁ : Measurable g₁) (hg₁ : IsLocallyL2 g₁)
    (hgm₂ : Measurable g₂) (hg₂ : IsLocallyL2 g₂) {t : ℝ≥0}
    (hg : g₁ =ᵐ[timeMeasure t] g₂) :
    hW.itoIntegral (detProcess Ω g₁) t =ᵐ[P] hW.itoIntegral (detProcess Ω g₂) t := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbi₁ := brownianIntegrable_detProcess (ℱ := ℱ) (P := P) hgm₁ hg₁
  have hbi₂ := brownianIntegrable_detProcess (ℱ := ℱ) (P := P) hgm₂ hg₂
  have hcut₁ := (hW.itoIntegral_indicator_Iic_indist hc hbi₁ t).ae_eq_eval t
  have hcut₂ := (hW.itoIntegral_indicator_Iic_indist hc hbi₂ t).ae_eq_eval t
  rw [min_self] at hcut₁ hcut₂
  have hcongr : hW.itoIntegral (fun u ω ↦ if u ≤ t then detProcess Ω g₁ u ω else 0) ≡ᵐ[P]
      hW.itoIntegral (fun u ω ↦ if u ≤ t then detProcess Ω g₂ u ω else 0) := by
    refine hW.itoIntegral_congr_indist hc (hbi₁.ite_le_const t)
      (hbi₂.ite_le_const t).isStronglyPredictable fun T ↦ ?_
    have hae_T : (fun u : ℝ≥0 ↦ if u ≤ t then g₁ u else 0) =ᵐ[timeMeasure T]
        fun u : ℝ≥0 ↦ if u ≤ t then g₂ u else 0 := by
      have hg_nn : ∀ᵐ u ∂nnvolume, u ∈ Ioc 0 t → g₁ u = g₂ u :=
        (ae_restrict_iff' measurableSet_Ioc).mp (by rwa [← timeMeasure_eq_restrict_nnvolume])
      rw [timeMeasure_eq_restrict_nnvolume]
      filter_upwards [ae_restrict_of_ae hg_nn, ae_restrict_mem measurableSet_Ioc] with u hu huT
      by_cases hut : u ≤ t
      · rw [ite_eq_left hut, ite_eq_left hut, hu ⟨huT.1, hut⟩]
      · rw [ite_eq_right hut, ite_eq_right hut]
    exact Measure.quasiMeasurePreserving_fst.ae_eq_comp hae_T
  exact hcut₁.symm.trans ((hcongr.ae_eq_eval t).trans hcut₂)

private def borelRepTime (t : ℝ≥0) (f : Lp ℝ 2 (timeMeasure t)) : ℝ≥0 → ℝ :=
  (Ioc 0 t).indicator ((Lp.memLp f).aestronglyMeasurable.mk ⇑f)

private lemma measurable_borelRepTime (t : ℝ≥0) (f : Lp ℝ 2 (timeMeasure t)) :
    Measurable (borelRepTime t f) :=
  (Lp.memLp f).aestronglyMeasurable.measurable_mk.indicator measurableSet_Ioc

private lemma borelRepTime_ae_eq (t : ℝ≥0) (f : Lp ℝ 2 (timeMeasure t)) :
    borelRepTime t f =ᵐ[timeMeasure t] ⇑f := by
  have hu_ae : ∀ᵐ u ∂timeMeasure t, u ∈ Ioc 0 t := by
    rw [timeMeasure_eq_restrict_nnvolume]; exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [(Lp.memLp f).aestronglyMeasurable.ae_eq_mk, hu_ae] with u hmk hu
  dsimp only [borelRepTime]; rw [indicator_of_mem hu, hmk]

private lemma isLocallyL2_borelRepTime (t : ℝ≥0) (f : Lp ℝ 2 (timeMeasure t)) :
    IsLocallyL2 (borelRepTime t f) := by
  refine IsLocallyL2.of_memLp_nnvolume ?_
  dsimp only [borelRepTime]
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
    ← timeMeasure_eq_restrict_nnvolume]
  exact (Lp.memLp f).ae_eq (Lp.memLp f).aestronglyMeasurable.ae_eq_mk

/-- **Exact Itô–Wiener identification**: for any filtered Brownian motion `(ℱ, W, P)` with almost
surely continuous paths and any measurable `IsLocallyL2` integrand `ψ`, the Itô stochastic integral
`hW.itoIntegral (detProcess Ω ψ) t` agrees `P`-almost surely with
`horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t`. -/
theorem itoIntegral_detProcess_ae_eq_horizonWhiteNoiseL2
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (t : ℝ≥0) :
    hW.itoIntegral (detProcess Ω ψ) t =ᵐ[P]
      horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let hbi_rep (f : Lp ℝ 2 (timeMeasure t)) :
      BrownianIntegrable ℱ P (detProcess Ω (borelRepTime t f)) :=
    brownianIntegrable_detProcess (measurable_borelRepTime t f) (isLocallyL2_borelRepTime t f)
  let toL2Map (f : Lp ℝ 2 (timeMeasure t)) : Lp ℝ 2 P :=
    (hW.memLp_itoIntegral hc (hbi_rep f) t).toLp
      (hW.itoIntegral (detProcess Ω (borelRepTime t f)) t)
  have hcoe_map (f : Lp ℝ 2 (timeMeasure t)) :
      ⇑(toL2Map f) =ᵐ[P] hW.itoIntegral (detProcess Ω (borelRepTime t f)) t :=
    (hW.memLp_itoIntegral hc (hbi_rep f) t).coeFn_toLp
  let L : Lp ℝ 2 (timeMeasure t) →L[ℝ] Lp ℝ 2 P :=
    LinearMap.mkContinuous
      { toFun := toL2Map
        map_add' f g := by
          rw [← MemLp.toLp_add]
          have hrep : borelRepTime t (f + g) =ᵐ[timeMeasure t]
              borelRepTime t f + borelRepTime t g :=
            (borelRepTime_ae_eq t (f + g)).trans ((Lp.coeFn_add f g).trans
              ((borelRepTime_ae_eq t f).add (borelRepTime_ae_eq t g)).symm)
          have hcongr := itoIntegral_detProcess_congr_ae_timeMeasure hW hc
            (measurable_borelRepTime t (f + g)) (isLocallyL2_borelRepTime t (f + g))
            ((measurable_borelRepTime t f).add (measurable_borelRepTime t g))
            ((isLocallyL2_borelRepTime t f).add (isLocallyL2_borelRepTime t g)) hrep
          exact MemLp.toLp_congr _ _ (hcongr.trans
            ((hW.itoIntegral_add_indist hc (hbi_rep f) (hbi_rep g)).ae_eq_eval t))
        map_smul' c f := by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
          have hrep : borelRepTime t (c • f) =ᵐ[timeMeasure t] fun u ↦ c * borelRepTime t f u :=
            (borelRepTime_ae_eq t (c • f)).trans ((Lp.coeFn_smul c f).trans
              ((borelRepTime_ae_eq t f).mono fun u hu ↦ by simp [hu]))
          have hcongr := itoIntegral_detProcess_congr_ae_timeMeasure hW hc
            (measurable_borelRepTime t (c • f)) (isLocallyL2_borelRepTime t (c • f))
            ((measurable_borelRepTime t f).const_mul c)
            ((isLocallyL2_borelRepTime t f).const_mul c) hrep
          exact MemLp.toLp_congr _ _ (hcongr.trans
            ((hW.itoIntegral_const_mul_indist hc (hbi_rep f) c).ae_eq_eval t)) }
      1 fun f ↦ by
        change ‖toL2Map f‖ ≤ 1 * ‖f‖
        rw [one_mul, Lp.norm_toLp, hW.eLpNorm_itoIntegral_eq hc (hbi_rep f) t, Lp.norm_def]
        have hprod_eq : eLpNorm (Function.uncurry (detProcess Ω (borelRepTime t f))) 2
            ((timeMeasure t).prod P) = eLpNorm (⇑f) 2 (timeMeasure t) := by
          refine (eLpNorm_two_eq_iff_integral_sq_eq ((hbi_rep f).memLp_timeMeasure t)
            (Lp.memLp f)).mpr ?_
          have hprod_int : ∫ p, (borelRepTime t f p.1) ^ 2 ∂((timeMeasure t).prod P) =
              ∫ u, (borelRepTime t f u) ^ 2 ∂timeMeasure t := by
            simpa using integral_prod_mul (μ := timeMeasure t) (ν := P)
              (fun u ↦ (borelRepTime t f u) ^ 2) (fun _ : Ω ↦ (1 : ℝ))
          change ∫ p, (borelRepTime t f p.1) ^ 2 ∂((timeMeasure t).prod P) = _
          rw [hprod_int]
          exact integral_congr_ae ((borelRepTime_ae_eq t f).mono fun _ hu ↦ congrArg (· ^ 2) hu)
        rw [hprod_eq]
  have hL_eq : L = (hW.toIsPreBrownianReal.wienerIntegralL2 t).toContinuousLinearMap := by
    refine hW.toIsPreBrownianReal.eq_wienerIntegralL2_of_indicatorConstLp_Ioc t L fun a b hab ↦ ?_
    let f₀ : Lp ℝ 2 (timeMeasure t) :=
      indicatorConstLp 2 (s := Ioc a b) measurableSet_Ioc (measure_ne_top _ _) 1
    let g_ind : ℝ≥0 → ℝ := (Ioc a b).indicator fun _ ↦ (1 : ℝ)
    let τ : ℕ → ℝ≥0 := fun j ↦ if j = 0 then 0 else if j = 1 then a else b
    let c : ℕ → Ω → ℝ := fun j _ ↦ if j = 1 then 1 else 0
    have hτ : MonotoneOn τ (Set.Iic 2) := fun i _ j _ hij ↦ by
      dsimp only [τ]
      by_cases hi0 : i = 0
      · rw [ite_eq_left hi0]; exact bot_le
      · rw [ite_eq_right hi0, ite_eq_right (by omega : j ≠ 0)]
        by_cases hi1 : i = 1
        · rw [ite_eq_left hi1]; split_ifs <;> [exact le_rfl; exact hab]
        · rw [ite_eq_right hi1, ite_eq_right (by omega : j ≠ 1)]
    have ha_sm : ∀ j < 2, StronglyMeasurable[ℱ (τ j)] (c j) := fun _ _ ↦ stronglyMeasurable_const
    have ha_L2 : ∀ j < 2, MemLp (c j) 2 P := fun _ _ ↦ memLp_const _
    have hhold_eq : detProcess Ω g_ind = simpleHolding τ 2 c := by
      ext u ω; rw [detProcess_apply, simpleHolding_def, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [τ, c, g_ind, ↓reduceIte, Nat.one_ne_zero, zero_add,
        show (1 + 1 : ℕ) ≠ 0 by omega, show (1 + 1 : ℕ) ≠ 1 by omega]
      by_cases hu0 : u ∈ Ioc 0 a <;> by_cases hu1 : u ∈ Ioc a b <;> simp [hu0, hu1]
    have hgains_eq (ω : Ω) : simpleGains τ 2 c W t ω = W (min b t) ω - W (min a t) ω := by
      rw [simpleGains_def, Finset.sum_range_succ, Finset.sum_range_one]; simp [τ, c]
    have hg_loc : IsLocallyL2 g_ind := fun T ↦
      (memLp_const (μ := timeMeasure T) (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet
    have hcongr := itoIntegral_detProcess_congr_ae_timeMeasure hW hc
      (measurable_borelRepTime t f₀) (isLocallyL2_borelRepTime t f₀)
      (measurable_const.indicator measurableSet_Ioc) hg_loc
      ((borelRepTime_ae_eq t f₀).trans indicatorConstLp_coeFn)
    apply Lp.ext; filter_upwards [hcoe_map f₀, hcongr,
      hhold_eq ▸ (hW.itoIntegral_simpleHolding_indist hc hτ ha_sm ha_L2).ae_eq_eval t,
      Lp.coeFn_sub (hW.toIsPreBrownianReal.toL2 (min b t)) (hW.toIsPreBrownianReal.toL2 (min a t)),
      hW.toIsPreBrownianReal.coeFn_toL2 (min b t),
      hW.toIsPreBrownianReal.coeFn_toL2 (min a t)] with ω h1 h2 h3 h4 h5 h6
    change toL2Map f₀ ω = _; rw [h1, h2, h3, hgains_eq, h4, Pi.sub_apply, h5, h6]
  have hψ_eq : horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t = toL2Map ((hψ.memLp t).toLp ψ) := by
    change _ = L ((hψ.memLp t).toLp ψ); rw [hL_eq]; rfl
  have hcongr_ψ := itoIntegral_detProcess_congr_ae_timeMeasure hW hc hψm hψ
    (measurable_borelRepTime t _) (isLocallyL2_borelRepTime t _)
    ((hψ.memLp t).coeFn_toLp.symm.trans (borelRepTime_ae_eq t ((hψ.memLp t).toLp ψ)).symm)
  rw [hψ_eq]; exact hcongr_ψ.trans (hcoe_map ((hψ.memLp t).toLp ψ)).symm

/-- **Localized Itô–Wiener identification**: `hW.localItoIntegral (detProcess Ω ψ) t` agrees
`P`-almost surely with `horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t`. -/
theorem localItoIntegral_detProcess_ae_eq_horizonWhiteNoiseL2
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (t : ℝ≥0) :
    hW.localItoIntegral (detProcess Ω ψ) t =ᵐ[P]
      horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact ((hW.localItoIntegral_eq_itoIntegral_indist hc
    (brownianIntegrable_detProcess hψm hψ)).ae_eq_eval t).trans
    (itoIntegral_detProcess_ae_eq_horizonWhiteNoiseL2 hW hc hψm hψ t)

private lemma localItoIntegral_detProcess_sub_ae_eq_wienerIntegralL2
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) {s t : ℝ≥0} (hst : s ≤ t) :
    (fun ω ↦ hW.localItoIntegral (detProcess Ω ψ) t ω -
        hW.localItoIntegral (detProcess Ω ψ) s ω) =ᵐ[P]
      hW.toIsPreBrownianReal.wienerIntegralL2 t
        (((hψ.memLp t).indicator measurableSet_Ioc.nullMeasurableSet).toLp
          ((Ioc s t).indicator ψ)) := by
  have hm_s : MemLp ((Ioc 0 s).indicator ψ) 2 (timeMeasure t) :=
    (hψ.memLp t).indicator measurableSet_Ioc.nullMeasurableSet
  let g_s : Lp ℝ 2 (timeMeasure t) := hm_s.toLp ((Ioc 0 s).indicator ψ)
  let g_st : Lp ℝ 2 (timeMeasure t) :=
    ((hψ.memLp t).indicator measurableSet_Ioc.nullMeasurableSet).toLp ((Ioc s t).indicator ψ)
  have hut_ae : ∀ᵐ u ∂timeMeasure t, u ∈ Ioc 0 t := by
    rw [timeMeasure_eq_restrict_nnvolume]; exact ae_restrict_mem measurableSet_Ioc
  have hsum : (hψ.memLp t).toLp ψ = g_s + g_st := by
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ (hut_ae.mono fun u hut ↦ ?_)
    dsimp only [Pi.add_apply]
    by_cases hle : u ≤ s
    · rw [indicator_of_mem (mem_Ioc.mpr ⟨hut.1, hle⟩),
        indicator_of_notMem (fun h : u ∈ Ioc s t ↦ h.1.not_ge hle), add_zero]
    · push Not at hle
      rw [indicator_of_notMem (fun h : u ∈ Ioc 0 s ↦ hle.not_ge h.2),
        indicator_of_mem (mem_Ioc.mpr ⟨hle, hut.2⟩), zero_add]
  have hs_eq : hW.toIsPreBrownianReal.wienerIntegralL2 t g_s =
      horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ s := by
    refine hW.toIsPreBrownianReal.wienerIntegralL2_restriction_eq hst ((hψ.memLp s).toLp ψ) ?_
    have hr : ⇑((hψ.memLp s).toLp ψ) =ᵐ[nnvolume.restrict (Ioc 0 s)] ψ := by
      rw [← timeMeasure_eq_restrict_nnvolume]; exact (hψ.memLp s).coeFn_toLp
    exact hm_s.coeFn_toLp.trans (by
      rw [timeMeasure_eq_restrict_nnvolume]
      exact ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).mp hr).symm)
  have hdiff : hW.toIsPreBrownianReal.wienerIntegralL2 t g_st =
      horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t -
        horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ s := by
    rw [horizonWhiteNoiseL2_def, hsum, map_add, hs_eq, add_sub_cancel_left]
  filter_upwards [localItoIntegral_detProcess_ae_eq_horizonWhiteNoiseL2 hW hc hψm hψ t,
    localItoIntegral_detProcess_ae_eq_horizonWhiteNoiseL2 hW hc hψm hψ s,
    Lp.coeFn_sub (horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t)
      (horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ s)] with ω ht hs hsub_coe
  rw [ht, hs, hdiff, hsub_coe, Pi.sub_apply]

/-- **Gaussian law of deterministic Itô integral increments**: for `s ≤ t`, the increment of
`hW.localItoIntegral (detProcess Ω ψ)` over `[s, t]` has distribution
`gaussianReal 0 (energyPhi ψ t - energyPhi ψ s).toNNReal` under `P`. -/
theorem hasLaw_localItoIntegral_detProcess_sub
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw
      (fun ω ↦ hW.localItoIntegral (detProcess Ω ψ) t ω -
        hW.localItoIntegral (detProcess Ω ψ) s ω)
      (gaussianReal 0 (energyPhi ψ t - energyPhi ψ s).toNNReal) P := by
  have hm_st : MemLp ((Ioc s t).indicator ψ) 2 (timeMeasure t) :=
    (hψ.memLp t).indicator measurableSet_Ioc.nullMeasurableSet
  let g_st : Lp ℝ 2 (timeMeasure t) := hm_st.toLp ((Ioc s t).indicator ψ)
  have hvar : (‖g_st‖₊ ^ 2 : ℝ≥0) = (energyPhi ψ t - energyPhi ψ s).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_pow, coe_nnNorm,
      Real.coe_toNNReal _ (sub_nonneg.mpr (monotone_energyPhi hψ hst)), lp_norm_sq_eq_integral,
      energyPhi_sub_of_le hst hψ]
    have h1 : ∫ u, (g_st u) ^ 2 ∂timeMeasure t =
        ∫ u, ((Ioc s t).indicator ψ u) ^ 2 ∂timeMeasure t :=
      integral_congr_ae (hm_st.coeFn_toLp.mono fun _ hu ↦ congrArg (· ^ 2) hu)
    have hind_sq : (fun u ↦ ((Ioc s t).indicator ψ u) ^ 2) =
        (Ioc s t).indicator (fun u ↦ (ψ u) ^ 2) := by
      ext u; by_cases hu : u ∈ Ioc s t <;> simp [hu]
    rw [h1, hind_sq, timeMeasure_eq_restrict_nnvolume, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ s))]
  rw [← hvar]
  exact (hW.toIsPreBrownianReal.hasLaw_wienerIntegralL2 t g_st).congr
    (localItoIntegral_detProcess_sub_ae_eq_wienerIntegralL2 hW hc hψm hψ hst)

/-- **Filtration independence of deterministic Itô integral increments**: for `s ≤ t` and any
`ℱ s`-measurable random variable `X : Ω → E`, `X` is stochastically independent of the increment
`ω ↦ hW.localItoIntegral (detProcess Ω ψ) t ω - hW.localItoIntegral (detProcess Ω ψ) s ω`. -/
theorem indepFun_localItoIntegral_detProcess_sub {E : Type*} [MeasurableSpace E]
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) {s t : ℝ≥0} (hst : s ≤ t)
    {X : Ω → E} (hX : Measurable[ℱ s] X) :
    IndepFun X
      (fun ω ↦ hW.localItoIntegral (detProcess Ω ψ) t ω -
        hW.localItoIntegral (detProcess Ω ψ) s ω) P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let g_inc : ℝ≥0 → ℝ := (Ioc s t).indicator ψ
  have hm_st : MemLp g_inc 2 (timeMeasure t) :=
    (hψ.memLp t).indicator measurableSet_Ioc.nullMeasurableSet
  let g_st : Lp ℝ 2 (timeMeasure t) := hm_st.toLp g_inc
  have hg_bi : BrownianIntegrable (⊤ : Filtration ℝ≥0 _) (Measure.dirac ())
      (detProcess Unit g_inc) :=
    brownianIntegrable_detProcess (hψm.indicator measurableSet_Ioc)
      (fun T ↦ (hψ.memLp T).indicator measurableSet_Ioc.nullMeasurableSet)
  obtain ⟨n, τ, a, -, -, hτ_strict, -, -, herr⟩ := hg_bi.exists_seq_simpleHolding_tendsto_eLpNorm
  let u_m (m j : ℕ) : ℝ≥0 := min t (max s (τ m j))
  let v_m (m j : ℕ) : ℝ≥0 := min t (max s (τ m (j + 1)))
  have huv_le (m j : ℕ) (hj : j < n m) : u_m m j ≤ v_m m j :=
    min_le_min_left t (max_le_max_left s ((hτ_strict m).monotoneOn
      (mem_Iic.mpr hj.le) (mem_Iic.mpr (by omega)) (Nat.le_succ j)))
  have hu_mem (m j : ℕ) : u_m m j ∈ Icc s t := ⟨le_min hst (le_max_left _ _), min_le_left _ _⟩
  have hv_mem (m j : ℕ) : v_m m j ∈ Icc s t := ⟨le_min hst (le_max_left _ _), min_le_left _ _⟩
  let S_m (m : ℕ) : Lp ℝ 2 (timeMeasure t) :=
    ∑ j ∈ Finset.range (n m), indicatorConstLp 2 (s := Ioc (u_m m j) (v_m m j)) measurableSet_Ioc
      (measure_ne_top _ _) (a m j ())
  have hS_tend : Tendsto S_m atTop (𝓝 g_st) := by
    let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr t)
      (fun _ ↦ zero_le) fun m ↦ ?_
    have hae_m : ⇑(S_m m) =ᵐ[timeMeasure t]
        (Ioc s t).indicator (fun r ↦ simpleHolding (τ m) (n m) (a m) r ()) := by
      have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.range (n m)) (fun j ↦
        indicatorConstLp (μ := timeMeasure t) 2 (s := Ioc (u_m m j) (v_m m j))
          measurableSet_Ioc (measure_ne_top _ _) (a m j ()))
      have hcoe_j : ∀ᶠ r in ae (timeMeasure t), ∀ j ∈ Finset.range (n m),
          indicatorConstLp (μ := timeMeasure t) 2 (s := Ioc (u_m m j) (v_m m j))
            measurableSet_Ioc (measure_ne_top _ _) (a m j ()) r =
            (Ioc (u_m m j) (v_m m j)).indicator (fun _ ↦ a m j ()) r :=
        eventually_all_finset (Finset.range (n m)) |>.mpr fun _ _ ↦ indicatorConstLp_coeFn
      filter_upwards [hcoe_sum, hcoe_j] with r hsum hj
      rw [hsum, Finset.sum_apply, Finset.sum_congr rfl hj]; simp only [simpleHolding_def]
      have hinter (j : ℕ) : Ioc s t ∩ Ioc (τ m j) (τ m (j + 1)) = Ioc (u_m m j) (v_m m j) := by
        ext x
        simp only [u_m, v_m, mem_inter_iff, mem_Ioc, min_lt_iff, max_lt_iff, le_min_iff, le_max_iff]
        refine ⟨fun ⟨⟨hsx, hxt⟩, ⟨h1, h2⟩⟩ ↦ ⟨Or.inr ⟨hsx, h1⟩, hxt, Or.inr h2⟩, ?_⟩
        rintro ⟨htx | ⟨hsx, hτx⟩, hxt, h2⟩
        · exact absurd (htx.trans_le hxt) (lt_irrefl _)
        · exact h2.elim (fun hxs ↦ absurd (hsx.trans_le hxs) (lt_irrefl _))
            fun hxτ ↦ ⟨⟨hsx, hxt⟩, hτx, hxτ⟩
      by_cases hr : r ∈ Ioc s t
      · rw [indicator_of_mem hr]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← hinter j, ← indicator_indicator, indicator_of_mem hr]
      · rw [indicator_of_notMem hr]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [← hinter j, ← indicator_indicator, indicator_of_notMem hr]
    have hm_hold : MemLp (fun r ↦ simpleHolding (τ m) (n m) (a m) r ()) 2 (timeMeasure t) := by
      simp_rw [simpleHolding_def]
      exact memLp_finsetSum (Finset.range (n m)) fun j _ ↦
        (memLp_const (μ := timeMeasure t) (a m j ())).indicator measurableSet_Ioc.nullMeasurableSet
    have hprod_eq : eLpNorm (fun p : ℝ≥0 × Unit ↦
        simpleHolding (τ m) (n m) (a m) p.1 p.2 - detProcess Unit g_inc p.1 p.2) 2
        ((timeMeasure t).prod (Measure.dirac ())) =
        eLpNorm (fun r ↦ simpleHolding (τ m) (n m) (a m) r () - g_inc r) 2 (timeMeasure t) := by
      refine (eLpNorm_two_eq_iff_integral_sq_eq
        ((hm_hold.sub hm_st).comp_fst (Measure.dirac ())) (hm_hold.sub hm_st)).mpr ?_
      simpa using integral_prod_mul (μ := timeMeasure t) (ν := Measure.dirac ())
        (fun r ↦ (simpleHolding (τ m) (n m) (a m) r () - g_inc r) ^ 2) (fun _ : Unit ↦ (1 : ℝ))
    rw [hprod_eq]
    refine (eLpNorm_congr_ae (hae_m.sub .rfl)).trans_le (eLpNorm_mono_eNorm
      ((hm_hold.indicator measurableSet_Ioc.nullMeasurableSet).sub hm_st).aestronglyMeasurable
      fun r ↦ ?_)
    dsimp only [Pi.sub_apply, g_inc]; by_cases hr : r ∈ Ioc s t <;> simp [hr]
  let Y_m (m : ℕ) (ω : Ω) : ℝ :=
    ∑ j ∈ Finset.range (n m), a m j () * ((W (v_m m j) ω - W s ω) - (W (u_m m j) ω - W s ω))
  have hY_ae (m : ℕ) : ⇑(hW.toIsPreBrownianReal.wienerIntegralL2 t (S_m m)) =ᵐ[P] Y_m m := by
    have hw_sum : hW.toIsPreBrownianReal.wienerIntegralL2 t (S_m m) =
        ∑ j ∈ Finset.range (n m), a m j () •
          (hW.toIsPreBrownianReal.toL2 (v_m m j) - hW.toIsPreBrownianReal.toL2 (u_m m j)) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hW.toIsPreBrownianReal.wienerIntegralL2_indicatorConstLp_Ioc_of_le t
        (huv_le m j (Finset.mem_range.mp hj)),
        min_eq_left (hv_mem m j).2, min_eq_left (hu_mem m j).2]
    rw [hw_sum]
    have hcoe_sum := Lp.coeFn_finsetSum (s := Finset.range (n m)) fun j ↦
      a m j () • (hW.toIsPreBrownianReal.toL2 (v_m m j) - hW.toIsPreBrownianReal.toL2 (u_m m j))
    have hcoe_terms : ∀ᶠ ω in ae P, ∀ j ∈ Finset.range (n m),
        (a m j () • (hW.toIsPreBrownianReal.toL2 (v_m m j) -
          hW.toIsPreBrownianReal.toL2 (u_m m j)) : Lp ℝ 2 P) ω =
          a m j () * ((W (v_m m j) ω - W s ω) - (W (u_m m j) ω - W s ω)) := by
      refine eventually_all_finset (Finset.range (n m)) |>.mpr fun j _ ↦ ?_
      let dL2 := hW.toIsPreBrownianReal.toL2 (v_m m j) - hW.toIsPreBrownianReal.toL2 (u_m m j)
      filter_upwards [Lp.coeFn_smul (a m j ()) dL2,
        Lp.coeFn_sub (hW.toIsPreBrownianReal.toL2 (v_m m j))
          (hW.toIsPreBrownianReal.toL2 (u_m m j)),
        hW.toIsPreBrownianReal.coeFn_toL2 (v_m m j),
        hW.toIsPreBrownianReal.coeFn_toL2 (u_m m j)] with ω h1 h2 h3 h4
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, h4]; ring
    filter_upwards [hcoe_sum, hcoe_terms] with ω hs ht
    rw [hs, Finset.sum_apply, Finset.sum_congr rfl ht]
  have hprob : TendstoInMeasure P Y_m atTop
      (hW.toIsPreBrownianReal.wienerIntegralL2 t g_st) :=
    (tendstoInMeasure_of_tendsto_Lp
      (((hW.toIsPreBrownianReal.wienerIntegralL2 t).continuous.tendsto g_st).comp hS_tend)).congr
      (fun m ↦ hY_ae m) .rfl
  obtain ⟨φ, _, hφ_ae⟩ := hprob.exists_seq_tendsto_ae
  let Y : Ω → ℝ := fun ω ↦ limUnder atTop (fun k ↦ Y_m (φ k) ω)
  have hY_eq : Y =ᵐ[P] fun ω ↦ hW.localItoIntegral (detProcess Ω ψ) t ω -
      hW.localItoIntegral (detProcess Ω ψ) s ω :=
    EventuallyEq.trans (hφ_ae.mono fun _ hω ↦ hω.limUnder_eq)
      (localItoIntegral_detProcess_sub_ae_eq_wienerIntegralL2 hW hc hψm hψ hst).symm
  have hY_le : MeasurableSpace.comap Y inferInstance ≤
      ⨆ u ∈ Icc s t, MeasurableSpace.comap (fun ω ↦ W u ω - W s ω) inferInstance := by
    clear! mΩ
    let ℐ : MeasurableSpace Ω :=
      ⨆ u ∈ Icc s t, MeasurableSpace.comap (fun ω ↦ W u ω - W s ω) inferInstance
    have hY_sm (m : ℕ) : Measurable[ℐ] (Y_m m) := by
      refine Finset.measurable_fun_sum (Finset.range (n m)) fun j _ ↦ ?_
      have hm_inc (u : ℝ≥0) (hu : u ∈ Icc s t) : Measurable[ℐ] (fun ω ↦ W u ω - W s ω) :=
        (comap_measurable (fun ω ↦ W u ω - W s ω)).mono (le_iSup₂_of_le u hu le_rfl) le_rfl
      exact ((hm_inc (v_m m j) (hv_mem m j)).sub (hm_inc (u_m m j) (hu_mem m j))).const_mul _
    exact (StronglyMeasurable.limUnder (l := atTop) fun k ↦
      (hY_sm (φ k)).stronglyMeasurable).measurable.comap_le
  exact ((IndepFun_iff_Indep X Y P).mpr
    (indep_of_indep_of_le (hW.indep_iSup_comap_sub s t).symm hX.comap_le hY_le)).congr .rfl hY_eq

/-- **White-noise representation of the deterministic Doléans–Dade stochastic exponential**:
`hW.stochasticExp (detProcess Ω ψ) t` agrees `P`-almost surely with
`exp (horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t - (1 / 2) * energyPhi ψ t)`. -/
theorem detStochasticExp_ae_eq_exp_horizonWhiteNoiseL2
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) (t : ℝ≥0) :
    hW.stochasticExp (detProcess Ω ψ) t =ᵐ[P]
      fun ω ↦ Real.exp (horizonWhiteNoiseL2 hW.toIsPreBrownianReal hψ t ω -
        (1 / 2) * energyPhi ψ t) := by
  filter_upwards [localItoIntegral_detProcess_ae_eq_horizonWhiteNoiseL2 hW hc hψm hψ t] with ω hω
  rw [hW.stochasticExp_apply, hω, itoQuadVar_detProcess_eq_energyPhi]

/-- **Time-zero initial condition of the deterministic stochastic exponential**: at `t = 0`,
`hW.stochasticExp (detProcess Ω ψ) 0` equals `1` `P`-almost surely. -/
theorem detStochasticExp_zero_ae_eq_one
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) :
    hW.stochasticExp (detProcess Ω ψ) 0 =ᵐ[P] fun _ ↦ (1 : ℝ) :=
  hW.stochasticExp_zero_time_ae_eq hc (locallyBrownianIntegrable_detProcess hψm hψ)

/-- **Multiplicative increment factorization of the deterministic stochastic exponential**: for any
times `s, t : ℝ≥0`, `hW.stochasticExp (detProcess Ω ψ) t` factors into its value at `s` times the
shifted exponential of the `localItoIntegral` and `energyPhi` increments from `s` to `t`. -/
theorem detStochasticExp_eq_mul_incr_ae
    (hW : IsFilteredPreBrownianReal ℱ W P) (ψ : ℝ≥0 → ℝ) (s t : ℝ≥0) :
    hW.stochasticExp (detProcess Ω ψ) t =ᵐ[P]
      fun ω ↦ hW.stochasticExp (detProcess Ω ψ) s ω *
        Real.exp ((hW.localItoIntegral (detProcess Ω ψ) t ω -
          hW.localItoIntegral (detProcess Ω ψ) s ω) -
          (1 / 2) * (energyPhi ψ t - energyPhi ψ s)) :=
  .of_forall fun ω ↦ by
    dsimp only
    rw [hW.stochasticExp_apply, hW.stochasticExp_apply, itoQuadVar_detProcess_eq_energyPhi,
      itoQuadVar_detProcess_eq_energyPhi, ← Real.exp_add]
    congr 1; ring

/-- **Linear stochastic differential equation for the deterministic stochastic exponential**:
`Z = hW.stochasticExp (detProcess Ω ψ)` satisfies `Z_t = 1 + ∫_0^t Z_s ψ(s) dW_s` up to
`P`-indistinguishability. -/
theorem detStochasticExp_eq_one_add_localItoIntegral_indist
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ψ : ℝ≥0 → ℝ} (hψm : Measurable ψ) (hψ : IsLocallyL2 ψ) :
    hW.stochasticExp (detProcess Ω ψ) ≡ᵐ[P]
      fun t ω ↦ 1 + hW.localItoIntegral
        (fun s ω' ↦ hW.stochasticExp (detProcess Ω ψ) s ω' * ψ s) t ω :=
  hW.stochasticExp_eq_one_add_localItoIntegral_indist hc
    (locallyBrownianIntegrable_detProcess hψm hψ)

/-- Concrete Wiener-space counterexample for `README.md#formalization-notes` on the time-zero
initial value of the
Doléans–Dade stochastic exponential: on `stdWienerInfinitePi` driven by `gluedWienerProcess` with
its natural filtration and smooth strictly positive `ψ(u) = exp(-u) ∈ L²(ℝ≥0, nnvolume)`,
`stochasticExp (detProcess _ ψ) 0` equals `1` (hence is nonzero) almost surely and has expectation
`1`. -/
theorem errata_eq_1_2_stochasticExp_zero_ne_zero :
    let Ω := ℕ → C(unitInterval, ℝ)
    let hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural gluedWienerProcess hmeas
    let hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
      isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
    let ψ : ℝ≥0 → ℝ := fun u ↦ Real.exp (-(u : ℝ))
    Continuous ψ ∧ (∀ u, 0 < ψ u) ∧ MemLp ψ 2 nnvolume ∧
      (∀ᵐ ω ∂stdWienerInfinitePi,
        hW.stochasticExp (detProcess Ω ψ) 0 ω = 1 ∧
        hW.stochasticExp (detProcess Ω ψ) 0 ω ≠ 0) ∧
      ∫ ω, hW.stochasticExp (detProcess Ω ψ) 0 ω ∂stdWienerInfinitePi = 1 := by
  intro Ω hmeas ℱ hW ψ
  have hcont : Continuous ψ := Real.continuous_exp.comp NNReal.continuous_coe.neg
  have hmem : MemLp ψ 2 nnvolume := by simpa only [one_mul] using memLp_exp_neg_mul_nnvolume 1
  have hae1 := detStochasticExp_zero_ae_eq_one hW (.of_forall continuous_gluedWienerProcess)
    hcont.measurable (.of_memLp_nnvolume hmem)
  refine ⟨hcont, fun _ ↦ Real.exp_pos _, hmem,
    hae1.mono fun _ hω ↦ ⟨hω, hω.symm ▸ one_ne_zero⟩, ?_⟩
  rw [integral_congr_ae hae1]; simp

/-- Concrete Wiener-space counterexample for `README.md#formalization-notes` on the unshifted
integral representation
without the initial value `1`: on `stdWienerInfinitePi` driven by `gluedWienerProcess` with smooth
strictly positive `ψ(u) = exp(-u) ∈ L²(ℝ≥0, nnvolume)`, at `t = 0` the pure stochastic integral
`∫_0^0 Z(s) ψ(s) dW(s)` vanishes almost surely whereas `Z(0) = 1`. -/
theorem errata_eq_1_4_stochasticExp_ne_localItoIntegral :
    let Ω := ℕ → C(unitInterval, ℝ)
    let hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural gluedWienerProcess hmeas
    let hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
      isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
    let ψ : ℝ≥0 → ℝ := fun u ↦ Real.exp (-(u : ℝ))
    ∀ᵐ ω ∂stdWienerInfinitePi,
      hW.stochasticExp (detProcess Ω ψ) 0 ω ≠
        hW.localItoIntegral (fun s ω' ↦ hW.stochasticExp (detProcess Ω ψ) s ω' * ψ s) 0 ω := by
  intro Ω hmeas ℱ hW ψ
  have hcont : Continuous ψ := Real.continuous_exp.comp NNReal.continuous_coe.neg
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  have hloc : LocallyBrownianIntegrable ℱ stdWienerInfinitePi (detProcess Ω ψ) :=
    locallyBrownianIntegrable_detProcess hcont.measurable (.of_continuous hcont)
  filter_upwards [detStochasticExp_zero_ae_eq_one hW hc hcont.measurable (.of_continuous hcont),
    hW.localItoIntegral_zero_time_ae_eq hc
      (hW.locallyBrownianIntegrable_stochasticExp_mul hc hloc)] with ω h1 h0
  change _ ≠ hW.localItoIntegral
    (fun s ω' ↦ hW.stochasticExp (detProcess Ω ψ) s ω' * detProcess Ω ψ s ω') 0 ω
  rw [h1, h0]; exact one_ne_zero

end DeterministicItoWienerBridge

end Papers.arxiv_2302_01087

end
end
