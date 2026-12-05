module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   "An Optimal Periodic Dividend and Risk Control Problem for an Insurance Company",
   arXiv:2312.17131v2, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.ProblemSetup
public import Papers.arxiv_2312_17131.Verification.BrownianPoissonModel
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import Papers.arxiv_2312_17131.Verification.BarrierSDEHelpers
import Papers.arxiv_2312_17131.Verification.PoissonCompensator
import Papers.arxiv_2312_17131.Verification.PoissonMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FourthMoment
import PaperLib.Probability.StochasticProcess.PredictableStopping
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.PointProcess.Poisson.IntegerValued
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.Stopping

/-!
# Stopped Jump-Diffusion Itô Formula and Verification Inequalities

This module establishes the discounted stopped jump-diffusion Itô expectation identity
(`\eqref{ver1}`--`\eqref{ver5}`) for controlled surplus processes on an arbitrary
`IsBrownianPoissonSetup` without requiring right-continuity or completeness of the base filtration,
together with the `L^4` increment bound and stopping-time boundary characterizations needed for the
verification theorem of Kelbert and Moreno-Franco (`arXiv:2312.17131v2`), under
standard Lean axioms.

## Main declarations

* `cleanIto`, `cleanContinuousSurplus`, `cleanSurplus`, `cleanSurplusLeft`: right-continuous
  adapted version and predictable left-limit version of a controlled surplus process on
  `(ℋ.ambientNullAugmentation P).rightCont`.
* `isStoppingTime_hittingAfter_cleanSurplus`, `hittingAfter_cleanSurplus_le_ruinTime`,
  `cleanSurplus_bounds_up_to_exit`: stopping-time and exit-interval properties.
* `integral_pow_four_itoIntegral_sub_le`, `integral_sum_sq_and_pow4_itoIntegral_le`: fourth-moment
  and quadratic-variation increment estimates.
* `stopPt`, `tendsto_dyadic_jump_sum`, `poisson_compensator_stopped_eq`,
  `ito_noJump_cell_error`, `contDiff_two_hjb_bounds`: dyadic Itô approximation building blocks.

## Source correspondence

* `Document_5.tex` (`arXiv:2312.17131v2`): Subsection `\ref{S2.1}`,
  verification identities `\eqref{ver3}`--`\eqref{er1}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2312_17131

/-! ### 1. Clean Filtration Lift and Càdlàg Modification of Controlled Surpluses -/

section CleanSurplus

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Monotonicity from a filtration to its right-continuous ambient null augmentation. -/
theorem filtration_le_rightCont_null (ℋ : Filtration ℝ≥0 mΩ) (P : Measure Ω) :
    ℋ ≤ (ℋ.ambientNullAugmentation P).rightCont :=
  (ℋ.le_ambientNullAugmentation P).trans (ℋ.ambientNullAugmentation P).le_rightCont

/-- A `[0, 1]`-valued `ℋ`-predictable control is Brownian-integrable on the lifted filtration. -/
theorem brownianIntegrable_rightCont_of_mem_Icc
    {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) {u : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1) :
    BrownianIntegrable ((ℋ.ambientNullAugmentation P).rightCont) P u :=
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  brownianIntegrable_of_mem_Icc P
    (hu_pred.mono (predictable_mono (filtration_le_rightCont_null ℋ P))) hu_mem

private lemma cleanSurplus_exists_null {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) {u ν : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t) :
    let hSetup'' := hSetup.ambientNullAugmentation.rightCont
    ∃ N₀ : Set Ω, MeasurableSet N₀ ∧ P N₀ = 0 ∧ ∀ ω ∉ N₀,
      IsGoodPoissonPath Nγ ω ∧ Continuous (fun t ↦ W t ω) ∧
      Continuous (fun t ↦ hSetup''.isFilteredBrownian.itoIntegral u t ω) ∧
      hSetup''.isFilteredBrownian.itoIntegral u 0 ω = 0 ∧
      (∀ t : ℝ≥0, leftRiemannPoissonIntegral Nγ ν t ω = dividendProcess Nγ ν t ω) ∧
      (∀ t : ℝ≥0, hSetup.isFilteredBrownian.localItoIntegral u t ω =
        hSetup''.isFilteredBrownian.itoIntegral u t ω) := by
  let hSetup'' := hSetup.ambientNullAugmentation.rightCont
  have hu_bi'' := brownianIntegrable_rightCont_of_mem_Icc hSetup hu_pred hu_mem
  have hloc := (localItoIntegral_mono_filtration_indist (filtration_le_rightCont_null ℋ P)
    hSetup.isFilteredBrownian hSetup''.isFilteredBrownian hSetup.ae_continuous_W
    (locallyBrownianIntegrable_of_isStronglyPredictable_mem_Icc ℋ P hu_pred hu_mem)).trans
    (hSetup''.isFilteredBrownian.localItoIntegral_eq_itoIntegral_indist
      hSetup.ae_continuous_W hu_bi'')
  obtain ⟨N₀, hsub, hm, h0⟩ := exists_measurable_superset_of_null <| ae_iff.mp <|
    (hSetup.ae_isGoodPoissonPath hγ).and (hSetup.ae_continuous_W.and
      ((hSetup''.isFilteredBrownian.ae_continuous_itoIntegral hSetup.ae_continuous_W hu_bi'').and
        ((hSetup''.isFilteredBrownian.itoIntegral_zero_ae_eq hSetup.ae_continuous_W hu_bi'').and
          ((ae_eq_dividendProcess_leftRiemannPoissonIntegral hγ hSetup hν_lc).and hloc))))
  exact ⟨N₀, hm, h0, fun ω hω ↦ not_not.mp fun hc ↦ hω (hsub hc)⟩

/-- Measurable null exceptional set outside which paths and stochastic integrals are regular. -/
def cleanNull {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) {u ν : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t) : Set Ω :=
  (cleanSurplus_exists_null hγ hSetup hu_pred hu_mem hν_lc).choose

/-- Clean `ℋ''`-adapted everywhere-continuous version of
`hSetup''.isFilteredBrownian.itoIntegral u`. -/
def cleanIto {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) {u ν : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t)
    (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ cleanNull hγ hSetup hu_pred hu_mem hν_lc then 0
    else (hSetup.ambientNullAugmentation.rightCont).isFilteredBrownian.itoIntegral u t ω

/-- Continuous drift-plus-Brownian part associated with `cleanIto`. -/
def cleanContinuousSurplus {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (σ μ η x : ℝ) {u ν : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  x + (∫ s in Set.Ioc 0 t, (η - (1 - u s ω) * μ) ∂nnvolume) +
    σ * cleanIto hγ hSetup hu_pred hu_mem hν_lc t ω

/-- Clean `(ℋ.ambientNullAugmentation P).rightCont`-adapted, everywhere right-continuous version
of a controlled surplus process. -/
def cleanSurplus {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (σ μ η x : ℝ) {u ν : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t)
    (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ cleanNull hγ hSetup hu_pred hu_mem hν_lc then x
    else cleanContinuousSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc t ω -
      leftRiemannPoissonIntegral Nγ ν t ω

section CleanProps

variable {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0}
  (hγ : 0 < γ) {P : Measure Ω} (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
  (σ μ η x : ℝ) {u ν : ℝ≥0 → Ω → ℝ}
  (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
  (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t)

private lemma cleanNull_spec :
    let hSetup'' := hSetup.ambientNullAugmentation.rightCont
    MeasurableSet (cleanNull hγ hSetup hu_pred hu_mem hν_lc) ∧
      P (cleanNull hγ hSetup hu_pred hu_mem hν_lc) = 0 ∧
      ∀ ω ∉ cleanNull hγ hSetup hu_pred hu_mem hν_lc,
        IsGoodPoissonPath Nγ ω ∧ Continuous (fun t ↦ W t ω) ∧
        Continuous (fun t ↦ hSetup''.isFilteredBrownian.itoIntegral u t ω) ∧
        hSetup''.isFilteredBrownian.itoIntegral u 0 ω = 0 ∧
        (∀ t : ℝ≥0, leftRiemannPoissonIntegral Nγ ν t ω = dividendProcess Nγ ν t ω) ∧
        (∀ t : ℝ≥0, hSetup.isFilteredBrownian.localItoIntegral u t ω =
          hSetup''.isFilteredBrownian.itoIntegral u t ω) :=
  (cleanSurplus_exists_null hγ hSetup hu_pred hu_mem hν_lc).choose_spec

/-- Almost every sample point lies outside `cleanNull`. -/
theorem ae_notMem_cleanNull : ∀ᵐ ω ∂P, ω ∉ cleanNull hγ hSetup hu_pred hu_mem hν_lc :=
  compl_mem_ae_iff.mpr (cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.1

/-- Sample points outside `cleanNull` have good Poisson paths. -/
theorem isGoodPoissonPath_of_notMem_cleanNull {ω : Ω}
    (hω : ω ∉ cleanNull hγ hSetup hu_pred hu_mem hν_lc) : IsGoodPoissonPath Nγ ω :=
  ((cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.2 ω hω).1

/-- Outside `cleanNull`, `cleanSurplus` equals the continuous part minus `dividendProcess`. -/
theorem cleanSurplus_eq_of_notMem_cleanNull {ω : Ω}
    (hω : ω ∉ cleanNull hγ hSetup hu_pred hu_mem hν_lc) (s : ℝ≥0) :
    cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc s ω =
      cleanContinuousSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc s ω -
        dividendProcess Nγ ν s ω := by
  classical
  have hsp := (cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.2 ω hω
  simp only [cleanSurplus, ite_eq_right hω, hsp.2.2.2.2.1 s]

private lemma cleanNull_measurableSet_rightCont (t : ℝ≥0) :
    MeasurableSet[(ℋ.ambientNullAugmentation P).rightCont t]
      (cleanNull hγ hSetup hu_pred hu_mem hν_lc) :=
  (ℋ.ambientNullAugmentation P).le_rightCont t _
    (ℋ.measurableSet_ambientNullAugmentation_of_null P t
      (cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).1
      (cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.1)

/-- Definitional unfolding lemma for `cleanContinuousSurplus`. -/
theorem cleanContinuousSurplus_apply (t : ℝ≥0) (ω : Ω) :
    cleanContinuousSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc t ω =
      x + (∫ s in Set.Ioc 0 t, (η - (1 - u s ω) * μ) ∂nnvolume) +
        σ * cleanIto hγ hSetup hu_pred hu_mem hν_lc t ω := by rfl

/-- `cleanIto` is `P`-indistinguishable from the `ℋ''`-Itô integral of `u`. -/
theorem cleanIto_indist :
    cleanIto hγ hSetup hu_pred hu_mem hν_lc ≡ᵐ[P]
      (hSetup.ambientNullAugmentation.rightCont).isFilteredBrownian.itoIntegral u := by
  classical
  filter_upwards [compl_mem_ae_iff.mpr (cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.1]
    with _ hω _
  exact ite_eq_right hω

/-- Every sample path of `cleanIto` is continuous. -/
theorem continuous_cleanIto (ω : Ω) :
    Continuous (fun t ↦ cleanIto hγ hSetup hu_pred hu_mem hν_lc t ω) := by
  classical
  by_cases hω : ω ∈ cleanNull hγ hSetup hu_pred hu_mem hν_lc
  · exact continuous_const.congr fun t ↦ (ite_eq_left hω).symm
  · exact ((cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.2 ω hω).2.2.1.congr fun t ↦
      (ite_eq_right hω).symm

/-- `cleanIto` vanishes identically at time `0`. -/
theorem cleanIto_zero (ω : Ω) : cleanIto hγ hSetup hu_pred hu_mem hν_lc 0 ω = 0 := by
  classical
  by_cases hω : ω ∈ cleanNull hγ hSetup hu_pred hu_mem hν_lc
  · exact ite_eq_left hω
  · exact (ite_eq_right hω).trans
      ((cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.2 ω hω).2.2.2.1

/-- `cleanIto` at time `t` is `P`-integrable with zero expectation. -/
theorem integral_cleanIto_eq_zero (t : ℝ≥0) :
    Integrable (fun ω ↦ cleanIto hγ hSetup hu_pred hu_mem hν_lc t ω) P ∧
      ∫ ω, cleanIto hγ hSetup hu_pred hu_mem hν_lc t ω ∂P = 0 := by
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  let hSetup'' := hSetup.ambientNullAugmentation.rightCont
  have hu_bi'' := brownianIntegrable_rightCont_of_mem_Icc hSetup hu_pred hu_mem
  have hae := (cleanIto_indist hγ hSetup hu_pred hu_mem hν_lc).ae_eq_eval t
  exact ⟨((hSetup''.isFilteredBrownian.memLp_itoIntegral hSetup.ae_continuous_W hu_bi''
      t).integrable one_le_two).congr hae.symm, (integral_congr_ae hae).trans
    (hSetup''.isFilteredBrownian.integral_itoIntegral_eq_zero hSetup.ae_continuous_W hu_bi'' t)⟩

/-- Running supremum of `|cleanIto|` over `[0, t]` belongs to `L^2(P)`. -/
theorem memLp_sSup_abs_cleanIto (t : ℝ≥0) :
    MemLp (fun ω ↦ sSup ((fun s ↦ |cleanIto hγ hSetup hu_pred hu_mem hν_lc s ω|) '' Set.Icc 0 t))
      2 P := by
  let hSetup'' := hSetup.ambientNullAugmentation.rightCont
  refine (hSetup''.isFilteredBrownian.memLp_sSup_abs_itoIntegral hSetup.ae_continuous_W
    (brownianIntegrable_rightCont_of_mem_Icc hSetup hu_pred hu_mem) t).ae_eq
    ((cleanIto_indist hγ hSetup hu_pred hu_mem hν_lc).mono fun ω hω ↦ ?_)
  congr 1; ext y; simp only [Set.mem_image, Set.mem_Icc]
  exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, hω s ▸ h⟩, fun ⟨s, hs, h⟩ ↦ ⟨s, hs, (hω s).symm ▸ h⟩⟩

private lemma adapted_cleanIto :
    Adapted ((ℋ.ambientNullAugmentation P).rightCont)
      (cleanIto hγ hSetup hu_pred hu_mem hν_lc) := fun t ↦ by
  classical
  let hSetup'' := hSetup.ambientNullAugmentation.rightCont
  exact Measurable.ite (cleanNull_measurableSet_rightCont hγ hSetup hu_pred hu_mem hν_lc t)
    measurable_const ((hSetup''.isFilteredBrownian.martingale_itoIntegral hSetup.ae_continuous_W
      (brownianIntegrable_rightCont_of_mem_Icc hSetup hu_pred hu_mem)).stronglyAdapted
        t).measurable

/-- `cleanSurplus` is adapted to `(ℋ.ambientNullAugmentation P).rightCont`. -/
theorem adapted_cleanSurplus (hν_ad : Adapted ℋ ν) :
    Adapted ((ℋ.ambientNullAugmentation P).rightCont)
      (cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc) := fun t ↦ by
  classical
  let hle := filtration_le_rightCont_null ℋ P
  exact Measurable.ite (cleanNull_measurableSet_rightCont hγ hSetup hu_pred hu_mem hν_lc t)
    measurable_const (((adapted_Xc le_rfl (hu_pred.mono (predictable_mono hle)) x η μ σ
      (adapted_cleanIto hγ hSetup hu_pred hu_mem hν_lc)) t).sub
      ((adapted_leftRiemannPoissonIntegral hSetup hν_ad t).mono (hle t) le_rfl))

/-- Every sample path of `cleanSurplus` is right-continuous on `[0, \infty)`. -/
theorem isRightContinuous_cleanSurplus (ω : Ω) :
    IsRightContinuous (fun t ↦ cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc t ω) := by
  classical
  intro t; by_cases hω : ω ∈ cleanNull hγ hSetup hu_pred hu_mem hν_lc
  · exact (continuousWithinAt_const (b := x)).congr
      (fun _ _ ↦ by simp only [cleanSurplus, ite_eq_left hω])
      (by simp only [cleanSurplus, ite_eq_left hω])
  · have hsp := (cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.2 ω hω
    exact ((continuous_Xc hu_pred hu_mem x η μ σ (continuous_cleanIto hγ hSetup hu_pred hu_mem
        hν_lc ω) ω).continuousWithinAt.sub
      (hsp.1.continuousWithinAt_Ioi_dividendProcess (ν := ν) t)).congr
      (fun s _ ↦ by simp only [cleanSurplus, ite_eq_right hω, hsp.2.2.2.2.1 s]; rfl)
      (by simp only [cleanSurplus, ite_eq_right hω, hsp.2.2.2.2.1 t]; rfl)

/-- `cleanSurplus` equals `x` at time `0` for every `\omega`. -/
theorem cleanSurplus_zero (ω : Ω) :
    cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc 0 ω = x := by
  classical
  by_cases hω : ω ∈ cleanNull hγ hSetup hu_pred hu_mem hν_lc
  · simp [cleanSurplus, hω]
  · have hsp := (cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.2 ω hω
    have hL0 : dividendProcess Nγ ν 0 ω = 0 := by
      rw [dividendProcess_def, show Set.Iic (0 : ℝ≥0) = {0} by ext; simp,
        Measure.restrict_singleton, hsp.1.singleton_zero, zero_smul, integral_zero_measure]
    simp [cleanSurplus, cleanContinuousSurplus, hω, cleanIto_zero, hsp.2.2.2.2.1 0, hL0]

/-- On any `IsControlledSurplus` `(u, \nu, X)`, `cleanSurplus` is `P`-indistinguishable from `X`. -/
theorem cleanSurplus_ae_eq {X : ℝ≥0 → Ω → ℝ}
    (hCS : IsControlledSurplus ℋ W Nγ P σ μ η x u ν X) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc t ω = X t ω := by
  classical
  filter_upwards [compl_mem_ae_iff.mpr (cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.1,
    hCS.ae_eq] with ω hω hX t
  have hsp := (cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.2 ω hω
  have hloc : hCS.isFilteredBrownian.localItoIntegral u t ω =
      cleanIto hγ hSetup hu_pred hu_mem hν_lc t ω := by
    rw [cleanIto, ite_eq_right hω]; exact hsp.2.2.2.2.2 t
  simp only [cleanSurplus, cleanContinuousSurplus, ite_eq_right hω, hsp.2.2.2.2.1 t, hX t, ← hloc]

/-- Pathwise upper bound `cleanSurplus \le cleanContinuousSurplus` whenever `\nu \ge 0`. -/
theorem cleanSurplus_le_cleanContinuousSurplus (hν_nn : ∀ t ω, 0 ≤ ν t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc t ω ≤
        cleanContinuousSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc t ω := by
  classical
  filter_upwards [compl_mem_ae_iff.mpr (cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.1]
    with ω hω t
  have hdiv := ((cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.2 ω hω).2.2.2.2.1 t
  simp only [cleanSurplus, ite_eq_right hω, hdiv]
  exact sub_le_self _ (integral_nonneg fun s ↦ hν_nn s ω)

/-- The open-complement hitting time `hittingAfter cleanSurplus (Set.Icc a b)ᶜ 0` is a stopping
time with respect to `(ℋ.ambientNullAugmentation P).rightCont`. -/
theorem isStoppingTime_hittingAfter_cleanSurplus (hν_ad : Adapted ℋ ν) (a b : ℝ) :
    IsStoppingTime ((ℋ.ambientNullAugmentation P).rightCont)
      (hittingAfter (cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc) (Set.Icc a b)ᶜ 0) :=
  (adapted_cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc
    hν_ad).isStoppingTime_hittingAfter_of_isOpen
    (isRightContinuous_cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc)
    isClosed_Icc.isOpen_compl 0

/-- For `0 \le a`, `hittingAfter cleanSurplus (Set.Icc a b)ᶜ 0` never exceeds `ruinTime`. -/
theorem hittingAfter_cleanSurplus_le_ruinTime {a b : ℝ} (ha : 0 ≤ a) (ω : Ω) :
    hittingAfter (cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc) (Set.Icc a b)ᶜ 0 ω ≤
      ruinTime (cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc) ω :=
  ruinTime_def _ _ ▸ le_iInf₂ fun _ ⟨_, ht_neg⟩ ↦
    hittingAfter_le_of_mem zero_le fun hmem ↦ ht_neg.not_ge (ha.trans hmem.1)

/-- On any `IsGoodPoissonPath`, `N_\gamma(\omega)` equals the Dirac sum over positive arrivals. -/
theorem goodPath_measure_eq_sum {Nγ : Ω → Measure ℝ≥0} {ω : Ω}
    (hgood : IsGoodPoissonPath Nγ ω) :
    Nγ ω = Measure.sum (fun k : ℕ ↦ Measure.dirac (arrivalTime Nγ (k + 1) ω)) := by
  rw [hgood.eq_renewalArrivalMeasure, renewalArrivalMeasure_def]; congr 1 with k
  rw [arrivalTime_succ, hgood.eq_renewalArrivalMeasure, occurrenceTime_renewalArrivalMeasure,
    ENNReal.toNNReal_coe]

/-- On any `IsGoodPoissonPath`, each positive arrival epoch has unit mass. -/
theorem goodPath_singleton_eq_one {Nγ : Ω → Measure ℝ≥0} {ω : Ω}
    (hgood : IsGoodPoissonPath Nγ ω) (k₀ : ℕ) : (Nγ ω) {arrivalTime Nγ (k₀ + 1) ω} = 1 := by
  rw [goodPath_measure_eq_sum hgood, Measure.sum_apply _ (measurableSet_singleton _),
    tsum_eq_single k₀ (fun k hk ↦ by
      rw [Measure.dirac_apply' _ (measurableSet_singleton _), indicator_of_notMem]
      exact fun (h : arrivalTime Nγ (k + 1) ω = _) ↦
        hk (Nat.succ_injective (hgood.strictMono_arrival.injective h)))]
  simp

/-- On any `IsGoodPoissonPath`, every non-arrival singleton has zero mass. -/
theorem goodPath_singleton_eq_zero {Nγ : Ω → Measure ℝ≥0} {ω : Ω}
    (hgood : IsGoodPoissonPath Nγ ω) {s : ℝ≥0} (hs : ∀ k : ℕ, arrivalTime Nγ (k + 1) ω ≠ s) :
    (Nγ ω) {s} = 0 := by
  rw [goodPath_measure_eq_sum hgood, Measure.sum_apply _ (measurableSet_singleton s)]
  exact tsum_eq_zero_iff.mpr fun k ↦ by
    rw [Measure.dirac_apply' _ (measurableSet_singleton s), indicator_of_notMem (hs k)]

private lemma tendsto_cleanSurplus_nhdsLT {ω : Ω}
    (hω : ω ∉ cleanNull hγ hSetup hu_pred hu_mem hν_lc) {r : ℝ≥0} (hr : 0 < r) :
    let Xc := cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc
    Tendsto (fun k : ℕ ↦ Xc (r * (1 - 1 / ((k : ℝ≥0) + 2))) ω) atTop
      (𝓝 (surplusLeftLimit Nγ Xc ν r ω)) := by
  have hsp := (cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.2 ω hω
  exact (hsp.1.tendsto_surplus_nhdsLT (continuous_Xc hu_pred hu_mem x η μ σ
    (continuous_cleanIto hγ hSetup hu_pred hu_mem hν_lc ω) ω).continuousWithinAt
    fun q _ ↦ by simp only [cleanSurplus, ite_eq_right hω, hsp.2.2.2.2.1 q]; rfl).comp
    (tendsto_mul_one_sub_nhdsLT r hr)

/-- Nonnegativity of `cleanSurplus` at `s` from nonnegativity of `X_{s-}` and `\nu_s \le X_{s-}`. -/
theorem cleanSurplus_nonneg_of_sing {ω : Ω} (hgood : IsGoodPoissonPath Nγ ω) {s : ℝ≥0}
    (hsurp_nn : 0 ≤ surplusLeftLimit Nγ (cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc) ν s ω)
    (hν_bd : ν s ω ≤ surplusLeftLimit Nγ
      (cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc) ν s ω) :
    0 ≤ cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc s ω := by
  by_cases hex : ∃ k : ℕ, arrivalTime Nγ (k + 1) ω = s
  · obtain ⟨k, rfl⟩ := hex
    rw [surplusLeftLimit_def, goodPath_singleton_eq_one hgood k, ENNReal.toReal_one,
      mul_one] at hν_bd; linarith
  · have h0 := goodPath_singleton_eq_zero hgood fun k h ↦ hex ⟨k, h⟩
    simpa [surplusLeftLimit_def, h0] using hsurp_nn

/-- Up to hitting `(Set.Icc a b)ᶜ`, `cleanSurplus` remains in `[0, b]` and `surplusLeftLimit`
remains in `[a, b]`. -/
theorem cleanSurplus_bounds_up_to_exit {X : ℝ≥0 → Ω → ℝ}
    (hCS : IsControlledSurplus ℋ W Nγ P σ μ η x u ν X) (hν_nn : ∀ t ω, 0 ≤ ν t ω)
    (hν_le : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) ≤ ruinTime X ω → ν t ω ≤ surplusLeftLimit Nγ X ν t ω)
    {a b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      (s : WithTop ℝ≥0) ≤
        hittingAfter (cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc) (Set.Icc a b)ᶜ 0 ω →
      cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc s ω ∈ Set.Icc 0 b ∧
        surplusLeftLimit Nγ (cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc) ν s ω ∈
          Set.Icc a b := by
  classical
  let Xc := cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc
  filter_upwards [compl_mem_ae_iff.mpr (cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.1,
    cleanSurplus_ae_eq hγ hSetup σ μ η x hu_pred hu_mem hν_lc hCS, hν_le]
    with ω hω hX_eq hν_le_ω s hs_le
  have hgood := ((cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.2 ω hω).1
  have hν_bd : ν s ω ≤ surplusLeftLimit Nγ Xc ν s ω := by
    have hs_ruin : (s : WithTop ℝ≥0) ≤ ruinTime X ω :=
      (show ruinTime Xc ω = ruinTime X ω by simp only [Xc, ruinTime_def, hX_eq]) ▸ hs_le.trans
        (hittingAfter_cleanSurplus_le_ruinTime hγ hSetup σ μ η x hu_pred hu_mem hν_lc ha ω)
    simpa [Xc, surplusLeftLimit_def, hX_eq s] using hν_le_ω s hs_ruin
  have hsurp_mem : surplusLeftLimit Nγ Xc ν s ω ∈ Set.Icc a b := by
    rcases (zero_le : 0 ≤ s).eq_or_lt with rfl | hs_pos
    · simpa [Xc, surplusLeftLimit_def, cleanSurplus_zero, hgood.singleton_zero] using ⟨hax, hxb⟩
    · refine isClosed_Icc.mem_of_tendsto (tendsto_cleanSurplus_nhdsLT hγ hSetup σ μ η x
        hu_pred hu_mem hν_lc hω hs_pos) (.of_forall fun k ↦ by
        by_contra hnot
        exact ((hittingAfter_le_of_mem zero_le hnot).trans_lt (WithTop.coe_lt_coe.mpr
          (mul_lt_of_lt_one_right hs_pos (tsub_lt_self zero_lt_one (by positivity))))).not_ge hs_le)
  refine ⟨⟨cleanSurplus_nonneg_of_sing hγ hSetup σ μ η x hu_pred hu_mem hν_lc hgood
    (ha.trans hsurp_mem.1) hν_bd, ?_⟩, hsurp_mem⟩
  by_cases hex : ∃ k : ℕ, arrivalTime Nγ (k + 1) ω = s
  · obtain ⟨k, rfl⟩ := hex
    change Xc (arrivalTime Nγ (k + 1) ω) ω ≤ b
    rw [show Xc (arrivalTime Nγ (k + 1) ω) ω =
      surplusLeftLimit Nγ Xc ν (arrivalTime Nγ (k + 1) ω) ω -
        ν (arrivalTime Nγ (k + 1) ω) ω by
      rw [surplusLeftLimit_def, goodPath_singleton_eq_one hgood k, ENNReal.toReal_one,
        mul_one]; ring]
    exact (sub_le_self _ (hν_nn _ ω)).trans hsurp_mem.2
  · have h0 := goodPath_singleton_eq_zero hgood fun k h ↦ hex ⟨k, h⟩
    change Xc s ω ≤ b
    rw [show Xc s ω = surplusLeftLimit Nγ Xc ν s ω by simp [surplusLeftLimit_def, h0]]
    exact hsurp_mem.2

end CleanProps

end CleanSurplus

/-! ### 2. Fourth-Moment Increment Bound for Bounded Itô Integrals -/

section FourthMomentBound

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Fourth-moment increment bound `\mathbb{E}[(M_t - M_s)^4] \le 36 B^4 (t - s)^2` for any
Brownian It\^o integral `M` of a uniformly bounded integrand `|\theta| \le B` on a raw filtration
`ℱ`, with integrability of `(M_t - M_s)^4`. -/
theorem integral_pow_four_itoIntegral_sub_le {ℱ : Filtration ℝ≥0 mΩ} {W θ : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hθ : BrownianIntegrable ℱ P θ)
    {B : ℝ} (_hB : 0 ≤ B) (hθ_bdd : ∀ r ω, |θ r ω| ≤ B) {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun ω ↦ (hW.itoIntegral θ t ω - hW.itoIntegral θ s ω) ^ 4) P ∧
      ∫ ω, (hW.itoIntegral θ t ω - hW.itoIntegral θ s ω) ^ 4 ∂P ≤
        36 * B ^ 4 * ((t : ℝ) - s) ^ 2 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hq_sp := (isStronglyPredictable_itoQuadVar hθ.isStronglyPredictable).stronglyAdapted
  have hq_meas : Measurable (fun ω ↦ itoQuadVar θ t ω - itoQuadVar θ s ω) :=
    ((hq_sp t).mono (ℱ.le t)).measurable.sub ((hq_sp s).mono (ℱ.le s)).measurable
  have hθ_int (ω : Ω) (a b : ℝ≥0) :
      IntegrableOn (fun q ↦ (θ q ω) ^ 2) (Set.Ioc a b) nnvolume :=
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    Integrable.of_bound (((hθ.isStronglyPredictable.mono
      ℱ.predictable_le_prod).comp_measurable (measurable_id.prodMk measurable_const)).pow
        2).aestronglyMeasurable (B ^ 2) (.of_forall fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hθ_bdd q ω) 2)
  have hq_bd (ω : Ω) : 0 ≤ itoQuadVar θ t ω - itoQuadVar θ s ω ∧
      itoQuadVar θ t ω - itoQuadVar θ s ω ≤ B ^ 2 * ((t : ℝ) - s) := by
    have heq : itoQuadVar θ t ω - itoQuadVar θ s ω = ∫ q in Set.Ioc s t, (θ q ω) ^ 2 ∂nnvolume := by
      simp only [itoQuadVar_apply]
      rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hst, setIntegral_union
          (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hθ_int ω 0 s) (hθ_int ω s t),
        add_sub_cancel_left]
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc s t)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    refine ⟨heq ▸ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _, heq ▸ ?_⟩
    have hle := integral_mono (hθ_int ω s t) (integrableOn_const (C := B ^ 2) measure_Ioc_lt_top.ne)
      fun q ↦ (sq_abs (θ q ω)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (hθ_bdd q ω) 2
    rwa [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
      NNReal.coe_sub hst, mul_comm] at hle
  have hq2_int : Integrable (fun ω ↦ (itoQuadVar θ t ω - itoQuadVar θ s ω) ^ 2) P :=
    Integrable.of_bound (hq_meas.pow_const 2).aestronglyMeasurable ((B ^ 2 * ((t : ℝ) - s)) ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hq_bd ω).1 (hq_bd ω).2 2)
  refine ⟨hW.integrable_pow_four_itoIntegral_sub hc hθ hst hq2_int,
    (hW.integral_pow_four_itoIntegral_sub_le hc hθ hst hq2_int).trans ?_⟩
  have hle := integral_mono hq2_int (integrable_const ((B ^ 2 * ((t : ℝ) - s)) ^ 2)) fun ω ↦
    pow_le_pow_left₀ (hq_bd ω).1 (hq_bd ω).2 2
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_eq (by ring)

end FourthMomentBound

/-! ### 3. Discounted Stopped Jump-Diffusion Itô Formula and Verification Inequalities -/

section StoppedJumpDiffusionIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Zero-expectation orthogonality of a bounded `ℱ_u`-measurable factor with an Itô increment. -/
theorem integral_mul_itoIntegral_sub_eq_zero {ℱ : Filtration ℝ≥0 mΩ}
    {W θ : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hθ : BrownianIntegrable ℱ P θ)
    {u v : ℝ≥0} (huv : u ≤ v) {a : Ω → ℝ} (ha_meas : Measurable[ℱ u] a)
    {C : ℝ} (hC : 0 ≤ C) (ha_bdd : ∀ ω, |a ω| ≤ C) :
    Integrable (fun ω ↦ a ω * (hW.itoIntegral θ v ω - hW.itoIntegral θ u ω)) P ∧
      ∫ ω, a ω * (hW.itoIntegral θ v ω - hW.itoIntegral θ u ω) ∂P = 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hG_bi := brownianIntegrable_indicator_Ioc_mul v ha_meas.stronglyMeasurable hC ha_bdd hθ
  have hae := hW.itoIntegral_indicator_Ioc_mul_ae_eq hc huv le_rfl
    ha_meas.stronglyMeasurable hC ha_bdd hθ
  exact ⟨((hW.memLp_itoIntegral hc hG_bi v).integrable one_le_two).congr hae,
    (integral_congr_ae hae.symm).trans (hW.integral_itoIntegral_eq_zero hc hG_bi v)⟩

private lemma integral_mul_itoIntegral_sub_sq_eq_of_nonneg {ℱ : Filtration ℝ≥0 mΩ}
    {W θ : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hθ : BrownianIntegrable ℱ P θ)
    {u v : ℝ≥0} (huv : u ≤ v) {d : Ω → ℝ} (hd_meas : Measurable[ℱ u] d)
    (hd_nn : ∀ ω, 0 ≤ d ω) {C : ℝ} (hd_bdd : ∀ ω, d ω ≤ C) :
    Integrable (fun ω ↦ d ω * (hW.itoIntegral θ v ω - hW.itoIntegral θ u ω) ^ 2) P ∧
      Integrable (fun ω ↦ d ω * ∫ s in Set.Ioc u v, (θ s ω) ^ 2 ∂nnvolume) P ∧
      ∫ ω, d ω * (hW.itoIntegral θ v ω - hW.itoIntegral θ u ω) ^ 2 ∂P =
        ∫ ω, d ω * ∫ s in Set.Ioc u v, (θ s ω) ^ 2 ∂nnvolume ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have : IsFiniteMeasure (timeMeasure v) := by
    rw [timeMeasure_def, ← nnvolume_def]; exact isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let s : Ω → ℝ := fun ω ↦ Real.sqrt (d ω)
  have hs_sm : StronglyMeasurable[ℱ u] s :=
    (Real.continuous_sqrt.measurable.comp hd_meas).stronglyMeasurable
  have hs_bdd (ω : Ω) : |s ω| ≤ Real.sqrt C :=
    (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (Real.sqrt_le_sqrt (hd_bdd ω))
  let G : ℝ≥0 → Ω → ℝ := fun r ω ↦ (Set.Ioc u v).indicator (fun _ ↦ s ω * θ r ω) r
  have hG_bi := brownianIntegrable_indicator_Ioc_mul v hs_sm (Real.sqrt_nonneg C) hs_bdd hθ
  have hae_sq : (fun ω ↦ (hW.itoIntegral G v ω) ^ 2) =ᵐ[P]
      fun ω ↦ d ω * (hW.itoIntegral θ v ω - hW.itoIntegral θ u ω) ^ 2 :=
    (hW.itoIntegral_indicator_Ioc_mul_ae_eq hc huv le_rfl hs_sm (Real.sqrt_nonneg C) hs_bdd
      hθ).mono fun ω hω ↦ by dsimp only; rw [hω, mul_pow, Real.sq_sqrt (hd_nn ω)]
  have hG_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (G p.1 p.2) ^ 2) ((timeMeasure v).prod P) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def, Function.uncurry_def] using
      (hG_bi.memLp v).integrable_sq
  have hI_eq (ω : Ω) : (∫ r in Set.Ioc 0 v, (G r ω) ^ 2 ∂nnvolume) =
      d ω * ∫ r in Set.Ioc u v, (θ r ω) ^ 2 ∂nnvolume := by
    have hsq : (fun r ↦ (G r ω) ^ 2) = (Set.Ioc u v).indicator (fun r ↦ d ω * (θ r ω) ^ 2) := by
      ext r; by_cases hr : r ∈ Set.Ioc u v <;> simp [G, s, hr, mul_pow, Real.sq_sqrt (hd_nn ω)]
    rw [hsq, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr
      (Set.Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ u) le_rfl), integral_const_mul]
  refine ⟨(hW.memLp_itoIntegral hc hG_bi v).integrable_sq.congr hae_sq,
    by simpa only [timeMeasure_def, ← nnvolume_def, hI_eq] using hG_prod.integral_prod_right, ?_⟩
  rw [← integral_congr_ae hae_sq, hW.integral_sq_itoIntegral hc hG_bi v,
    integral_prod_symm _ hG_prod]
  simp_rw [timeMeasure_def, ← nnvolume_def, hI_eq]

/-- Weighted Itô isometry for a bounded `ℱ_u`-measurable multiplier and squared increment. -/
theorem integral_mul_itoIntegral_sub_sq_eq {ℱ : Filtration ℝ≥0 mΩ}
    {W θ : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hθ : BrownianIntegrable ℱ P θ)
    {u v : ℝ≥0} (huv : u ≤ v) {d : Ω → ℝ} (hd_meas : Measurable[ℱ u] d)
    {C : ℝ} (hC : 0 ≤ C) (hd_bdd : ∀ ω, |d ω| ≤ C) :
    Integrable (fun ω ↦ d ω * (hW.itoIntegral θ v ω - hW.itoIntegral θ u ω) ^ 2) P ∧
      Integrable (fun ω ↦ d ω * ∫ s in Set.Ioc u v, (θ s ω) ^ 2 ∂nnvolume) P ∧
      ∫ ω, d ω * (hW.itoIntegral θ v ω - hW.itoIntegral θ u ω) ^ 2 ∂P =
        ∫ ω, d ω * ∫ s in Set.Ioc u v, (θ s ω) ^ 2 ∂nnvolume ∂P := by
  let dp : Ω → ℝ := fun ω ↦ max (d ω) 0; let dm : Ω → ℝ := fun ω ↦ max (-d ω) 0
  have h1 := integral_mul_itoIntegral_sub_sq_eq_of_nonneg hW hc hθ huv
    (hd_meas.max measurable_const) (fun _ ↦ le_max_right _ _)
    fun ω ↦ max_le ((le_abs_self _).trans (hd_bdd ω)) hC
  have h2 := integral_mul_itoIntegral_sub_sq_eq_of_nonneg hW hc hθ huv
    (hd_meas.neg.max measurable_const) (fun _ ↦ le_max_right _ _)
    fun ω ↦ max_le ((neg_le_abs _).trans (hd_bdd ω)) hC
  have hsp (f : Ω → ℝ) : (fun ω ↦ d ω * f ω) = (fun ω ↦ dp ω * f ω) - fun ω ↦ dm ω * f ω := by
    ext ω; simp only [Pi.sub_apply, dp, dm, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  rw [hsp _, hsp _]
  exact ⟨h1.1.sub h2.1, h1.2.1.sub h2.2.1, (integral_sub h1.1 h2.1).trans
    ((congrArg₂ (· - ·) h1.2.2 h2.2.2).trans (integral_sub h1.2.1 h2.2.1).symm)⟩

private lemma second_order_taylor_step {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x y : ℝ}
    (hne : x ≠ y) :
    ∃ ξ ∈ uIoo x y,
      f y - f x - deriv f x * (y - x) - (1 / 2) * deriv (deriv f) x * (y - x) ^ 2 =
        (1 / 2) * (deriv (deriv f) ξ - deriv (deriv f) x) * (y - x) ^ 2 := by
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
    (hf.contDiffOn : ContDiffOn ℝ ((1 : ℕ) + 1) f (Set.uIcc x y))
  rw [taylorWithinEval_succ, taylor_within_zero_eval] at hrem
  simp only [zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one,
    iteratedDerivWithin_one, smul_eq_mul, ((hf.differentiable two_ne_zero)
      x).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_uIcc hne x left_mem_uIcc),
    iteratedDeriv_succ, iteratedDeriv_zero, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hrem
  exact ⟨ξ, hξ, by linarith⟩

private lemma exp_neg_sub_linear_bound (δ : ℝ) {t a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbt : b ≤ t) :
    |Real.exp (-δ * b) - Real.exp (-δ * a)| ≤ |δ| * Real.exp (|δ| * t) * (b - a) ∧
    |Real.exp (-δ * b) - Real.exp (-δ * a) - (-δ * Real.exp (-δ * a)) * (b - a)| ≤
      δ ^ 2 * Real.exp (|δ| * t) * (b - a) ^ 2 := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (-δ * s)
  have hf_d (s : ℝ) : HasDerivAt f (-δ * f s) s :=
    ((hasDerivAt_id s).const_mul (-δ)).exp.congr_deriv (by simp [f]; ring)
  have hbd {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ t) :
      |f v - f u| ≤ |δ| * Real.exp (|δ| * t) * (v - u) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] using
      (convex_Icc (0 : ℝ) t).norm_image_sub_le_of_norm_deriv_le
        (fun s _ ↦ (hf_d s).differentiableAt)
        (fun s hs ↦ by
          rw [Real.norm_eq_abs, (hf_d s).deriv, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
            rw [abs_mul, abs_neg, abs_of_nonneg hs.1]
            exact mul_le_mul_of_nonneg_left hs.2 (abs_nonneg δ))) (abs_nonneg δ))
        ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩
  refine ⟨hbd ha hab hbt, ?_⟩
  rcases hab.eq_or_lt with rfl | hlt; · simp
  obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope f _ hlt
    (fun s _ ↦ (hf_d s).continuousAt.continuousWithinAt) fun s _ ↦ hf_d s
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hs
  rw [show f b - f a - -δ * f a * (b - a) = -δ * (f ξ - f a) * (b - a) by rw [← hs]; ring,
    abs_mul, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hab)]
  calc |δ| * |f ξ - f a| * (b - a)
      ≤ |δ| * (|δ| * Real.exp (|δ| * t) * (ξ - a)) * (b - a) := by
        gcongr; exact hbd ha hξ.1.le (hξ.2.le.trans hbt)
    _ ≤ |δ| * (|δ| * Real.exp (|δ| * t) * (b - a)) * (b - a) := by gcongr; exact hξ.2.le
    _ = δ ^ 2 * Real.exp (|δ| * t) * (b - a) ^ 2 := by
        rw [mul_assoc (|δ|), ← mul_assoc (|δ|), ← sq_abs δ]; ring

/-- Young-type cutoff bound `1_p |x| ≤ 1_p r + x^4 / r^3`. -/
theorem abs_mul_ite_le_pow4 (p : Prop) [Decidable p] {x r : ℝ} (hr : 0 < r) :
    (if p then |x| else 0) ≤ (if p then r else 0) + x ^ 4 / r ^ 3 := by
  split_ifs
  · by_cases h : |x| ≤ r
    · linarith [show 0 ≤ x ^ 4 / r ^ 3 by positivity]
    · have : |x| ≤ x ^ 4 / r ^ 3 := (le_div_iff₀ (pow_pos hr 3)).mpr <| by
        calc |x| * r ^ 3 ≤ |x| * |x| ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (not_le.mp h).le 3) (abs_nonneg x)
          _ = (|x| ^ 2) ^ 2 := by ring
          _ = x ^ 4 := by rw [sq_abs]; ring
      linarith
  · positivity

/-- Young-type cutoff bound `1_p x^2 ≤ 1_p r + x^4 / r`. -/
theorem sq_mul_ite_le_pow4 (p : Prop) [Decidable p] {x r : ℝ} (hr : 0 < r) :
    (if p then x ^ 2 else 0) ≤ (if p then r else 0) + x ^ 4 / r := by
  split_ifs
  · by_cases h : x ^ 2 ≤ r
    · linarith [show 0 ≤ x ^ 4 / r by positivity]
    · exact le_add_of_nonneg_of_le (by positivity)
        ((le_div_iff₀ hr).mpr (by nlinarith [sq_nonneg x]))
  · positivity

/-- Real-valued stopped time `min s (\tau \omega)` coerced back to `\mathbb{R}_{\ge 0}`. -/
def stopPt (s : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (s : WithTop ℝ≥0) (τ ω)).untop (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))

/-- Definitional unfolding lemma for `stopPt`. -/
theorem stopPt_def (s : ℝ≥0) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    stopPt s τ ω = (min (s : WithTop ℝ≥0) (τ ω)).untop
      (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)) := by rfl

/-- Coercing `stopPt s \tau \omega` to `WithTop \mathbb{R}_{\ge 0}` equals `min s (\tau \omega)`. -/
theorem coe_stopPt {s : ℝ≥0} {τ : Ω → WithTop ℝ≥0} {ω : Ω} :
    (stopPt s τ ω : WithTop ℝ≥0) = min (s : WithTop ℝ≥0) (τ ω) := WithTop.coe_untop _ _

/-- `stopPt s \tau \omega \le s`. -/
theorem stopPt_le_left {s : ℝ≥0} {τ : Ω → WithTop ℝ≥0} {ω : Ω} : stopPt s τ ω ≤ s :=
  WithTop.coe_le_coe.mp (coe_stopPt.symm ▸ min_le_left _ _)

/-- `(stopPt s \tau \omega : WithTop \mathbb{R}_{\ge 0}) \le \tau \omega`. -/
theorem coe_stopPt_le_right {s : ℝ≥0} {τ : Ω → WithTop ℝ≥0} {ω : Ω} :
    (stopPt s τ ω : WithTop ℝ≥0) ≤ τ ω := coe_stopPt.symm ▸ min_le_right _ _

/-- Monotonicity of `stopPt` in the deterministic cutoff `s`. -/
theorem stopPt_mono {s₁ s₂ : ℝ≥0} (h : s₁ ≤ s₂) {τ : Ω → WithTop ℝ≥0} {ω : Ω} :
    stopPt s₁ τ ω ≤ stopPt s₂ τ ω :=
  WithTop.coe_le_coe.mp
    (by rw [coe_stopPt, coe_stopPt]; exact min_le_min_right _ (by exact_mod_cast h))

/-- Rewriting `stopPt s τ ω` as `min s (stopPt t τ ω)` when `s ≤ t`. -/
theorem stopPt_eq_min_stopPt {s t : ℝ≥0} (hst : s ≤ t) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    stopPt s τ ω = min s (stopPt t τ ω) := by
  rw [← WithTop.coe_eq_coe, coe_stopPt, WithTop.coe_min, coe_stopPt, ← min_assoc,
    min_eq_left (WithTop.coe_le_coe.mpr hst)]

/-- `stopPt s τ ω = s` iff `s ≤ τ ω`. -/
theorem stopPt_eq_self_iff {s : ℝ≥0} {τ : Ω → WithTop ℝ≥0} {ω : Ω} :
    stopPt s τ ω = s ↔ (s : WithTop ℝ≥0) ≤ τ ω := by
  rw [← WithTop.coe_eq_coe, coe_stopPt, min_eq_left_iff]

/-- `stopPt` is constant on `[s₁, s₂]` whenever `τ ω < s₁`. -/
theorem stopPt_eq_of_τ_lt {s₁ s₂ : ℝ≥0} {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    (h1 : τ ω < (s₁ : WithTop ℝ≥0)) (h12 : s₁ ≤ s₂) : stopPt s₁ τ ω = stopPt s₂ τ ω := by
  rw [← WithTop.coe_eq_coe, coe_stopPt, coe_stopPt, min_eq_right h1.le,
    min_eq_right (h1.le.trans (WithTop.coe_le_coe.mpr h12))]

/-- Stopped half-open cell `(stopPt s₁ τ ω, stopPt s₂ τ ω]` is contained in `(s₁, s₂]`. -/
theorem Ioc_stopPt_subset {s₁ s₂ : ℝ≥0} (h12 : s₁ ≤ s₂) {τ : Ω → WithTop ℝ≥0} {ω : Ω} :
    Set.Ioc (stopPt s₁ τ ω) (stopPt s₂ τ ω) ⊆ Set.Ioc s₁ s₂ := by
  intro r hr; by_cases hs : (s₁ : WithTop ℝ≥0) ≤ τ ω
  · rw [stopPt_eq_self_iff.mpr hs] at hr; exact ⟨hr.1, hr.2.trans stopPt_le_left⟩
  · rw [stopPt_eq_of_τ_lt (not_le.mp hs) h12] at hr; exact absurd (hr.1.trans_le hr.2) (lt_irrefl _)

/-- Every `s ∈ (0, t]` belongs to a unique dyadic subinterval of `[0, t]`. -/
theorem exists_unique_dyadic_cell {t s : ℝ≥0} (hs : s ∈ Set.Ioc 0 t) (m : ℕ) :
    let grid : ℕ → ℝ≥0 := fun k ↦ ((k : ℝ≥0) * t) / ((2 ^ m : ℕ) : ℝ≥0)
    ∃! k ∈ Finset.range (2 ^ m), s ∈ Set.Ioc (grid k) (grid (k + 1)) := by
  intro grid
  have hmono : Monotone grid := fun _ _ hjk ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) t.coe_nonneg) (by positivity)
  have htop : s ∈ Set.Ioc (grid 0) (grid (2 ^ m)) := by
    simpa [grid, mul_div_cancel_left₀ t (by positivity : (((2 ^ m : ℕ) : ℝ≥0)) ≠ 0)] using hs
  obtain ⟨k₀, hk₀, hk₀_mem⟩ : ∃ k < 2 ^ m, s ∈ Set.Ioc (grid k) (grid (k + 1)) := by
    by_contra hnone; push Not at hnone
    have hlt (k : ℕ) (hk : k ≤ 2 ^ m) : grid k < s := by
      induction k with
      | zero => exact htop.1
      | succ r ih => exact lt_of_not_ge fun hge ↦ hnone r hk ⟨ih (Nat.le_of_succ_le hk), hge⟩
    exact not_lt_of_ge htop.2 (hlt (2 ^ m) le_rfl)
  refine ⟨k₀, ⟨Finset.mem_range.mpr hk₀, hk₀_mem⟩, fun k ⟨_, hk_mem⟩ ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge (hk_mem.2.trans (hmono (Nat.succ_le_of_lt hlt))) hk₀_mem.1
  · exact not_lt_of_ge (hk₀_mem.2.trans (hmono (Nat.succ_le_of_lt hgt))) hk_mem.1

private lemma Ioc_ae_eq_Iic_of_good {Nγ : Ω → Measure ℝ≥0} {ω : Ω}
    (hgood : IsGoodPoissonPath Nγ ω) (t : ℝ≥0) :
    (Set.Ioc 0 t : Set ℝ≥0) =ᵐ[Nγ ω] (Set.Iic t : Set ℝ≥0) :=
  ae_eq_set.2 ⟨by rw [Set.sdiff_eq_empty.mpr Set.Ioc_subset_Iic_self, measure_empty],
    by rw [show Set.Iic t \ Set.Ioc 0 t = {0} by ext s; by_cases hs : s = 0 <;>
      simp [hs, pos_iff_ne_zero], hgood.singleton_zero]⟩

/-- Pathwise convergence of the dyadic jump-cell increments to the stopped Poisson jump integral. -/
theorem tendsto_dyadic_jump_sum {Nγ : Ω → Measure ℝ≥0} {X ν : ℝ≥0 → Ω → ℝ}
    {XcCont : ℝ≥0 → ℝ} {ω : Ω} (hgood : IsGoodPoissonPath Nγ ω)
    (hXcCont : Continuous XcCont) (hX_eq : ∀ s, X s ω = XcCont s - dividendProcess Nγ ν s ω)
    (hX_rc : IsRightContinuous (fun s ↦ X s ω))
    {g : ℝ → ℝ} (hg : Continuous g) (δ : ℝ) (t : ℝ≥0) (τ : Ω → WithTop ℝ≥0) :
    let grid : ℕ → ℕ → ℝ≥0 := fun m k ↦ ((k : ℝ≥0) * t) / ((2 ^ m : ℕ) : ℝ≥0)
    let tStop := stopPt t τ ω
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (2 ^ m),
        if (Nγ ω) (Set.Ioc (grid m k) (grid m (k + 1))) ≠ 0 then
          Real.exp (-δ * (stopPt (grid m (k + 1)) τ ω : ℝ)) *
            g (X (stopPt (grid m (k + 1)) τ ω) ω) -
          Real.exp (-δ * (stopPt (grid m k) τ ω : ℝ)) * g (X (stopPt (grid m k) τ ω) ω)
        else 0) atTop
      (𝓝 (∫ s in Set.Ioc 0 tStop, Real.exp (-δ * (s : ℝ)) *
        (g (surplusLeftLimit Nγ X ν s ω - ν s ω) - g (surplusLeftLimit Nγ X ν s ω)) ∂(Nγ ω))) := by
  intro grid tStop; have : IsLocallyFiniteMeasure (Nγ ω) := hgood.isLocallyFiniteMeasure
  let K : ℕ := ⌊(Nγ ω).real (Set.Ioc 0 t)⌋₊ + 1; let T (j : ℕ) : ℝ≥0 := arrivalTime Nγ (j + 1) ω
  have hgrid_mono (m : ℕ) : Monotone (grid m) := fun _ _ hjk ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) t.coe_nonneg) (by positivity)
  have hgrid_last (m : ℕ) : grid m (2 ^ m) = t := mul_div_cancel_left₀ t (by positivity)
  have hgrid_step (m k : ℕ) : (grid m (k + 1) : ℝ) - grid m k = (t : ℝ) / (2 : ℝ) ^ m := by
    dsimp [grid]; push_cast; ring
  have hΔ_lim : Tendsto (fun m : ℕ ↦ (t : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using (tendsto_const_nhds (x :=
      (t : ℝ))).mul (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  have hsep_ij : ∀ᶠ m in atTop, ∀ i ∈ Finset.range K, ∀ j ∈ Finset.range K, i < j →
      (t : ℝ) / (2 : ℝ) ^ m < (T j : ℝ) - T i :=
    (Filter.eventually_all_finset _).mpr fun i _ ↦ (Filter.eventually_all_finset _).mpr fun j _ ↦
      if hij : i < j then (hΔ_lim.eventually (Iio_mem_nhds (sub_pos.mpr (NNReal.coe_lt_coe.mpr
        (hgood.strictMono_arrival (Nat.succ_lt_succ hij)))))).mono fun _ h _ ↦ h
      else .of_forall fun _ hc ↦ absurd hc hij
  have hsep_stop : ∀ᶠ m in atTop, ∀ j ∈ Finset.range K, T j ≠ tStop →
      (t : ℝ) / (2 : ℝ) ^ m < |(T j : ℝ) - tStop| :=
    (Filter.eventually_all_finset _).mpr fun j _ ↦
      if hne : T j ≠ tStop then (hΔ_lim.eventually (Iio_mem_nhds (abs_pos.mpr (sub_ne_zero.mpr
        (NNReal.coe_injective.ne hne))))).mono fun _ h _ ↦ h
      else .of_forall fun _ hc ↦ absurd hc hne
  let ψ (m k : ℕ) : ℝ := Real.exp (-δ * (stopPt (grid m (k + 1)) τ ω : ℝ)) *
      g (X (stopPt (grid m (k + 1)) τ ω) ω) -
    Real.exp (-δ * (stopPt (grid m k) τ ω : ℝ)) * g (X (stopPt (grid m k) τ ω) ω)
  have hev_rew : ∀ᶠ m in atTop, (∑ k ∈ Finset.range (2 ^ m),
      if (Nγ ω) (Set.Ioc (grid m k) (grid m (k + 1))) ≠ 0 then ψ m k else 0) =
      ∑ j ∈ Finset.range K, ∑ k ∈ Finset.range (2 ^ m),
        if T j ∈ Set.Ioc (grid m k) (grid m (k + 1)) then ψ m k else 0 := by
    filter_upwards [hsep_ij] with m hm_ij; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmeas_eq : (Nγ ω) (Set.Ioc (grid m k) (grid m (k + 1))) =
        ∑ j ∈ Finset.range K, if T j ∈ Set.Ioc (grid m k) (grid m (k + 1)) then 1 else 0 := by
      rw [goodPath_measure_eq_sum hgood, Measure.sum_apply _ measurableSet_Ioc,
        tsum_eq_sum (s := Finset.range K) fun j hj ↦ by
          rw [Measure.dirac_apply' _ measurableSet_Ioc, indicator_of_notMem]
          exact fun (hmem : T j ∈ Set.Ioc (grid m k) (grid m (k + 1))) ↦
            (hgood.lt_arrivalTime_succ t (by simpa [K] using hj)).not_ge (hmem.2.trans
              ((hgrid_mono m (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans_eq
                (hgrid_last m)))]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_apply]; rfl
    have huniq : ∀ i ∈ Finset.range K, ∀ j ∈ Finset.range K,
        T i ∈ Set.Ioc (grid m k) (grid m (k + 1)) →
        T j ∈ Set.Ioc (grid m k) (grid m (k + 1)) → i = j := fun i hi j hj hTi hTj ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hij | hji
      · exact ((show (T j : ℝ) - T i ≤ (t : ℝ) / (2 : ℝ) ^ m by
          rw [← hgrid_step m k]; linarith [NNReal.coe_lt_coe.mpr hTi.1,
            NNReal.coe_le_coe.mpr hTj.2])).not_gt (hm_ij i hi j hj hij)
      · exact ((show (T i : ℝ) - T j ≤ (t : ℝ) / (2 : ℝ) ^ m by
          rw [← hgrid_step m k]; linarith [NNReal.coe_lt_coe.mpr hTj.1,
            NNReal.coe_le_coe.mpr hTi.2])).not_gt (hm_ij j hj i hi hji)
    by_cases hJ : (Nγ ω) (Set.Ioc (grid m k) (grid m (k + 1))) ≠ 0
    · obtain ⟨j₀, hj₀, hTj₀⟩ : ∃ j ∈ Finset.range K, T j ∈ Set.Ioc (grid m k) (grid m (k + 1)) := by
        by_contra hnone; push Not at hnone
        exact hJ (hmeas_eq ▸ Finset.sum_eq_zero fun j hj ↦ ite_eq_right (hnone j hj))
      rw [ite_eq_left hJ, Finset.sum_eq_single j₀ (fun j hj hne ↦ ite_eq_right fun hTj ↦
        hne (huniq j hj j₀ hj₀ hTj hTj₀)) (fun hc ↦ absurd hj₀ hc), ite_eq_left hTj₀]
    · have hnone : ∀ j ∈ Finset.range K, T j ∉ Set.Ioc (grid m k) (grid m (k + 1)) := fun j hj hTj ↦
        hJ (by
          rw [hmeas_eq, Finset.sum_eq_single j (fun i hi hne ↦ ite_eq_right fun hTi ↦
            hne (huniq i hi j hj hTi hTj)) (fun hc ↦ absurd hj hc), ite_eq_left hTj]
          exact one_ne_zero)
      rw [ite_eq_right hJ, Finset.sum_eq_zero fun j hj ↦ ite_eq_right (hnone j hj)]
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Iic_of_good hgood tStop),
    hgood.integral_Iic_eq_sum_of_le _ stopPt_le_left]
  refine Tendsto.congr' (hev_rew.mono fun _ h ↦ h.symm) ?_
  suffices ∀ S : Finset ℕ, S ⊆ Finset.range K →
      Tendsto (fun m ↦ ∑ j ∈ S, ∑ k ∈ Finset.range (2 ^ m),
        if T j ∈ Set.Ioc (grid m k) (grid m (k + 1)) then ψ m k else 0) atTop
        (𝓝 (∑ j ∈ S, if T j ≤ tStop then Real.exp (-δ * (T j : ℝ)) *
          (g (surplusLeftLimit Nγ X ν (T j) ω - ν (T j) ω) -
            g (surplusLeftLimit Nγ X ν (T j) ω)) else 0)) from this _ Subset.rfl
  intro S hS; induction S using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hjK : j ∈ Finset.range K := hS (Finset.mem_insert_self j s)
    refine Tendsto.add ?_ (ih fun x hx ↦ hS (Finset.mem_insert_of_mem hx))
    have hTj_pos : 0 < T j := by simpa [T] using hgood.strictMono_arrival (Nat.succ_pos j)
    have hX_jump : X (T j) ω = surplusLeftLimit Nγ X ν (T j) ω - ν (T j) ω := by
      rw [surplusLeftLimit_def, show T j = arrivalTime Nγ (j + 1) ω from rfl,
        goodPath_singleton_eq_one hgood j, ENNReal.toReal_one, mul_one]; ring
    rcases le_or_gt (T j) tStop with hTj_le | hTj_gt
    · rw [ite_eq_left hTj_le]
      have hTj_mem : T j ∈ Set.Ioc 0 t := ⟨hTj_pos, hTj_le.trans stopPt_le_left⟩
      let k₀ (m : ℕ) : ℕ := (exists_unique_dyadic_cell hTj_mem m).choose
      have hk₀ (m : ℕ) := (exists_unique_dyadic_cell hTj_mem m).choose_spec
      simp_rw [show ∀ m, (∑ k ∈ Finset.range (2 ^ m),
          if T j ∈ Set.Ioc (grid m k) (grid m (k + 1)) then ψ m k else 0) = ψ m (k₀ m) from
        fun m ↦ by rw [Finset.sum_eq_single (k₀ m) (fun k hk hne ↦ ite_eq_right fun hmem ↦
          hne ((hk₀ m).2 k ⟨hk, hmem⟩)) (fun hc ↦ absurd (hk₀ m).1.1 hc), ite_eq_left (hk₀ m).1.2]]
      have hleft_stop (m : ℕ) : stopPt (grid m (k₀ m)) τ ω = grid m (k₀ m) := by
        rw [stopPt_eq_min_stopPt ((hgrid_mono m (Nat.le_of_lt
          (Finset.mem_range.mp (hk₀ m).1.1))).trans_eq (hgrid_last m)),
          min_eq_left ((hk₀ m).1.2.1.le.trans hTj_le)]
      have hleft_tend : Tendsto (fun m ↦ grid m (k₀ m)) atTop (𝓝[<] (T j)) :=
        tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp (Metric.tendsto_nhds.mpr fun ε hε ↦
          (hΔ_lim.eventually (Iio_mem_nhds hε)).mono fun m hm ↦ by
            rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
              (NNReal.coe_le_coe.mpr (hk₀ m).1.2.1.le))]
            exact (sub_le_sub_right (NNReal.coe_le_coe.mpr (hk₀ m).1.2.2) _).trans_lt
              (by rwa [← hgrid_step m (k₀ m)] at hm)), .of_forall fun m ↦ (hk₀ m).1.2.1⟩
      have hright_tend : Tendsto (fun m ↦ stopPt (grid m (k₀ m + 1)) τ ω) atTop (𝓝[≥] (T j)) := by
        have hmem (m : ℕ) : T j ≤ stopPt (grid m (k₀ m + 1)) τ ω := by
          rw [stopPt_eq_min_stopPt ((hgrid_mono m (Nat.succ_le_of_lt (Finset.mem_range.mp
            (hk₀ m).1.1))).trans_eq (hgrid_last m))]; exact le_min (hk₀ m).1.2.2 hTj_le
        refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp (Metric.tendsto_nhds.mpr
          fun ε hε ↦ (hΔ_lim.eventually (Iio_mem_nhds hε)).mono fun m hm ↦ ?_), .of_forall hmem⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hmem m)))]
        have h1 : (stopPt (grid m (k₀ m + 1)) τ ω : ℝ) ≤ grid m (k₀ m + 1) :=
          NNReal.coe_le_coe.mpr stopPt_le_left
        have h2 : (grid m (k₀ m) : ℝ) ≤ T j := NNReal.coe_le_coe.mpr (hk₀ m).1.2.1.le
        rw [← hgrid_step m (k₀ m)] at hm; linarith
      have hright_X :
          Tendsto (fun m ↦ X (stopPt (grid m (k₀ m + 1)) τ ω) ω) atTop (𝓝 (X (T j) ω)) :=
        ((show Set.Ici (T j) = insert (T j) (Set.Ioi (T j)) by
            ext s; simp [le_iff_lt_or_eq, or_comm]) ▸
          continuousWithinAt_insert_self.mpr (hX_rc (T j))).tendsto.comp hright_tend
      have hleft_X : Tendsto (fun m ↦ X (stopPt (grid m (k₀ m)) τ ω) ω) atTop
          (𝓝 (surplusLeftLimit Nγ X ν (T j) ω)) := by
        simp_rw [hleft_stop]
        exact (hgood.tendsto_surplus_nhdsLT hXcCont.continuousWithinAt (fun s _ ↦ hX_eq s)).comp
          hleft_tend
      have hexp_c : Continuous fun s : ℝ≥0 ↦ Real.exp (-δ * (s : ℝ)) :=
        Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)
      simpa only [ψ, hX_jump, ← mul_sub, Function.comp_apply, hleft_stop] using
        ((hexp_c.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin hright_tend)).mul
          (hg.continuousAt.tendsto.comp hright_X)).sub
          ((hexp_c.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin hleft_tend)).mul
            (hg.continuousAt.tendsto.comp hleft_X))
    · rw [ite_eq_right hTj_gt.not_ge]
      refine tendsto_const_nhds.congr' <| hsep_stop.mono fun m hm_stop ↦ ?_
      symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
      split_ifs with hTj_cell
      · have hk1_le : grid m (k + 1) ≤ t :=
          (hgrid_mono m (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans_eq (hgrid_last m)
        have hsep := hm_stop j hjK hTj_gt.ne'
        rw [abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hTj_gt)), ← hgrid_step m k] at hsep
        have hgt_k : tStop ≤ grid m k :=
          NNReal.coe_le_coe.mp (by linarith [NNReal.coe_le_coe.mpr hTj_cell.2])
        dsimp only [ψ]
        rw [stopPt_eq_min_stopPt hk1_le, min_eq_right (hgt_k.trans (hgrid_mono m (Nat.le_succ k))),
          stopPt_eq_min_stopPt ((hgrid_mono m (Nat.le_succ k)).trans hk1_le), min_eq_right hgt_k,
          sub_self]
      · rfl

/-- The strict sublevel `{ω | τ ω < s}` belongs to `ℱ s` for any stopping time `τ`. -/
theorem measurableSet_lt_filtration {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (s : ℝ≥0) :
    MeasurableSet[ℱ s] {ω | τ ω < (s : WithTop ℝ≥0)} := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | hs
  · rw [show {ω | τ ω < ((0 : ℝ≥0) : WithTop ℝ≥0)} = ∅ by ext ω; cases τ ω <;> simp]
    exact @MeasurableSet.empty Ω (ℱ 0)
  · rw [show {ω | τ ω < (s : WithTop ℝ≥0)} =
        ⋃ k : ℕ, {ω | τ ω ≤ ((s * (1 - 1 / ((k : ℝ≥0) + 2)) : ℝ≥0) : WithTop ℝ≥0)} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; constructor
      · intro hlt; obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (lt_of_lt_of_le hlt le_top).ne
        obtain ⟨k, hk⟩ := ((tendsto_nhds_of_tendsto_nhdsWithin (tendsto_mul_one_sub_nhdsLT s
          hs)).eventually (Ioi_mem_nhds (WithTop.coe_lt_coe.mp (hr ▸ hlt)))).exists
        exact ⟨k, by rw [← hr, WithTop.coe_le_coe]; exact hk.le⟩
      · rintro ⟨k, hk⟩; exact hk.trans_lt (WithTop.coe_lt_coe.mpr (mul_lt_of_lt_one_right hs
          (tsub_lt_self zero_lt_one (by positivity : (0 : ℝ≥0) < 1 / ((k : ℝ≥0) + 2)))))]
    exact MeasurableSet.iUnion fun k ↦
      ℱ.mono (mul_le_of_le_one_right s.coe_nonneg tsub_le_self) _ (hτ.measurableSet_le _)

/-- `ω ↦ (stopPt s τ ω : ℝ)` is `ℱ s`-measurable for any stopping time `τ`. -/
theorem measurable_stopPt {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (s : ℝ≥0) : Measurable[ℱ s] (fun ω ↦ (stopPt s τ ω : ℝ)) := by
  let : MeasurableSpace Ω := ℱ s; refine measurable_of_Iic fun a ↦ ?_
  by_cases hsa : (s : ℝ) ≤ a
  · convert @MeasurableSet.univ Ω (ℱ s) using 1; ext ω
    simp [(NNReal.coe_le_coe.mpr stopPt_le_left).trans hsa]
  · by_cases ha0 : a < 0
    · convert @MeasurableSet.empty Ω (ℱ s) using 1; ext ω
      simp [not_le.mpr (ha0.trans_le (NNReal.coe_nonneg _))]
    · let r : ℝ≥0 := ⟨a, not_lt.mp ha0⟩
      rw [show (fun ω ↦ (stopPt s τ ω : ℝ)) ⁻¹' Set.Iic a = {ω | τ ω ≤ (r : WithTop ℝ≥0)} by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
        rw [show a = (r : ℝ) from rfl, NNReal.coe_le_coe, ← WithTop.coe_le_coe, coe_stopPt,
          min_le_iff]
        exact ⟨fun h ↦ h.resolve_left (not_le.mpr (WithTop.coe_lt_coe.mpr
          (NNReal.coe_lt_coe.mp (show (r : ℝ) < (s : ℝ) from not_le.mp hsa)))), Or.inr⟩]
      exact ℱ.mono (show r ≤ s from (not_le.mp hsa).le) _ (hτ.measurableSet_le r)

/-- The stochastic interval indicator `1_{s ≤ τ}` is strongly predictable. -/
theorem isStronglyPredictable_ite_le {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) :
    IsStronglyPredictable ℱ (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0) :=
  StronglyAdapted.isStronglyPredictable_of_isLeftContinuous (fun s ↦ StronglyMeasurable.ite (by
    rw [show {ω | (s : WithTop ℝ≥0) ≤ τ ω} = {ω | τ ω < (s : WithTop ℝ≥0)}ᶜ by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]]
    exact (measurableSet_lt_filtration hτ s).compl) stronglyMeasurable_const
    stronglyMeasurable_const) fun _ _ ↦ continuousWithinAt_Iio_ite_le continuousWithinAt_const

private lemma indicator_Ioc_stopPt_eq {τ : Ω → WithTop ℝ≥0} (t : ℝ≥0) (F : ℝ≥0 → Ω → ℝ)
    (ω : Ω) :
    (Set.Ioc 0 t).indicator (fun s ↦ if (s : WithTop ℝ≥0) ≤ τ ω then F s ω else 0) =
      (Set.Ioc 0 (stopPt t τ ω)).indicator (fun s ↦ F s ω) := by
  ext s; simp only [Set.indicator_apply, Set.mem_Ioc]
  have hle : s ≤ stopPt t τ ω ↔ s ≤ t ∧ (s : WithTop ℝ≥0) ≤ τ ω := by
    rw [← WithTop.coe_le_coe, coe_stopPt, le_min_iff, WithTop.coe_le_coe]
  by_cases h1 : 0 < s ∧ s ≤ t
  · rw [ite_eq_left h1]; by_cases hτ : (s : WithTop ℝ≥0) ≤ τ ω
    · rw [ite_eq_left hτ, ite_eq_left ⟨h1.1, hle.mpr ⟨h1.2, hτ⟩⟩]
    · rw [ite_eq_right hτ, ite_eq_right fun h ↦ hτ (hle.mp h.2).2]
  · rw [ite_eq_right h1, ite_eq_right fun h ↦ h1 ⟨h.1, (hle.mp h.2).1⟩]

/-- Integrability of the stopped time integral of a bounded strongly predictable process. -/
theorem integrable_Ioc_stopPt_of_bdd {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {F : ℝ≥0 → Ω → ℝ} (hF : IsStronglyPredictable ℱ F)
    {C : ℝ} (hC : 0 ≤ C) (hF_bd : ∀ s ω, |F s ω| ≤ C) (t : ℝ≥0) :
    Integrable (fun ω ↦ ∫ s in Set.Ioc 0 (stopPt t τ ω), F s ω ∂nnvolume) P := by
  let Fτ : ℝ≥0 → Ω → ℝ := fun s ω ↦ (if (s : WithTop ℝ≥0) ≤ τ ω then (1 : ℝ) else 0) * F s ω
  have hFτ : IsStronglyPredictable ℱ Fτ := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; exact (isStronglyPredictable_ite_le hτ).mul hF
  have hmeas : Measurable fun ω ↦ ∫ s in Set.Ioc 0 t, Fτ s ω ∂nnvolume :=
    ((isStronglyPredictable_integral_Ioc hFτ).isStronglyProgressive.stronglyAdapted.adapted
      t).mono (ℱ.le t) le_rfl
  have heq (ω : Ω) : (∫ s in Set.Ioc 0 t, Fτ s ω ∂nnvolume) =
      ∫ s in Set.Ioc 0 (stopPt t τ ω), F s ω ∂nnvolume := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    simpa only [Fτ, ite_mul, one_mul, zero_mul] using
      congrArg (integral nnvolume) (indicator_Ioc_stopPt_eq t F ω)
  simp_rw [← heq]
  refine Integrable.of_bound hmeas.aestronglyMeasurable (C * (t : ℝ)) (.of_forall fun ω ↦ ?_)
  have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hbd (s : ℝ≥0) : |Fτ s ω| ≤ C := by
    dsimp only [Fτ]; split_ifs <;> [simpa using hF_bd s ω; simpa using hC]
  have hint : IntegrableOn (fun s ↦ |Fτ s ω|) (Set.Ioc 0 t) nnvolume := Integrable.of_bound
    (continuous_abs.comp_stronglyMeasurable ((hFτ.mono ℱ.predictable_le_prod).comp_measurable
      (measurable_id.prodMk (measurable_const : Measurable fun _ : ℝ≥0 ↦ ω)))).aestronglyMeasurable
    C (.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hbd s)
  have hle := integral_mono hint (integrableOn_const measure_Ioc_lt_top.ne) hbd
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
    ENNReal.coe_toReal, mul_comm] at hle
  exact (Real.norm_eq_abs _).symm ▸ (norm_integral_le_integral_norm fun s ↦ Fτ s ω).trans
    (by simpa only [Real.norm_eq_abs] using hle)

/-- Adapted left-continuous version of the pre-jump left limit of `cleanSurplus`. -/
def cleanSurplusLeft {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (σ μ η x : ℝ) {u ν : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t) (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if t = 0 ∨ ω ∈ cleanNull hγ hSetup hu_pred hu_mem hν_lc then x
    else liminf (fun k : ℕ ↦ cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc
      (t * (1 - 1 / ((k : ℝ≥0) + 2))) ω) atTop

/-- Outside `cleanNull`, `cleanSurplusLeft` agrees with `surplusLeftLimit`. -/
theorem cleanSurplusLeft_eq_surplusLeftLimit {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (σ μ η x : ℝ) {u ν : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t)
    {t : ℝ≥0} {ω : Ω} (hω : ω ∉ cleanNull hγ hSetup hu_pred hu_mem hν_lc) :
    cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem hν_lc t ω =
      surplusLeftLimit Nγ (cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc) ν t ω := by
  classical
  rcases eq_or_ne t 0 with rfl | ht0
  · have hgood := ((cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.2 ω hω).1
    simp [cleanSurplusLeft, surplusLeftLimit_def, cleanSurplus_zero, hgood.singleton_zero]
  · simp only [cleanSurplusLeft, ite_eq_right (not_or.mpr ⟨ht0, hω⟩)]
    exact (tendsto_cleanSurplus_nhdsLT hγ hSetup σ μ η x hu_pred hu_mem hν_lc hω
      (pos_iff_ne_zero.mpr ht0)).liminf_eq

/-- `cleanSurplusLeft` is adapted to `(ℋ.ambientNullAugmentation P).rightCont`. -/
theorem adapted_cleanSurplusLeft {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (σ μ η x : ℝ) {u ν : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν_ad : Adapted ℋ ν) (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t) :
    Adapted ((ℋ.ambientNullAugmentation P).rightCont)
      (cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem hν_lc) := fun t ↦ by
  classical
  let ℋ'' := (ℋ.ambientNullAugmentation P).rightCont
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [show cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem hν_lc 0 = fun _ ↦ x by
      ext ω; simp [cleanSurplusLeft]]; exact measurable_const
  · rw [show cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem hν_lc t = fun ω ↦
        if ω ∈ cleanNull hγ hSetup hu_pred hu_mem hν_lc then x else liminf (fun k : ℕ ↦
          cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc
            (t * (1 - 1 / ((k : ℝ≥0) + 2))) ω) atTop by ext ω; simp [cleanSurplusLeft, ht0]]
    exact Measurable.ite (cleanNull_measurableSet_rightCont hγ hSetup hu_pred hu_mem hν_lc t)
      measurable_const (Measurable.liminf fun k ↦
        (adapted_cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc hν_ad _).mono
          (ℋ''.mono (mul_le_of_le_one_right t.coe_nonneg tsub_le_self)) le_rfl)

/-- Every sample path of `cleanSurplusLeft` is left-continuous. -/
theorem leftContinuous_cleanSurplusLeft {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (σ μ η x : ℝ) {u ν : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t) (ω : Ω) (t : ℝ≥0) :
    ContinuousWithinAt (fun s ↦ cleanSurplusLeft hγ hSetup σ μ η x hu_pred hu_mem hν_lc s ω)
      (Set.Iio t) t := by
  classical
  by_cases hω : ω ∈ cleanNull hγ hSetup hu_pred hu_mem hν_lc
  · exact continuousWithinAt_const.congr
      (fun _ _ ↦ ite_eq_left (Or.inr hω)) (ite_eq_left (Or.inr hω))
  · have hsp := (cleanNull_spec hγ hSetup hu_pred hu_mem hν_lc).2.2 ω hω
    exact (hsp.1.continuousWithinAt_Iio_surplusLeftLimit (continuous_Xc hu_pred hu_mem x η μ σ
      (continuous_cleanIto hγ hSetup hu_pred hu_mem hν_lc ω) ω).continuousWithinAt
      fun q _ ↦ by simp only [cleanSurplus, ite_eq_right hω, hsp.2.2.2.2.1 q]; rfl).congr
      (fun s _ ↦ cleanSurplusLeft_eq_surplusLeftLimit hγ hSetup σ μ η x hu_pred hu_mem hν_lc hω)
      (cleanSurplusLeft_eq_surplusLeftLimit hγ hSetup σ μ η x hu_pred hu_mem hν_lc hω)

/-- Stopped Poisson compensator expectation identity on `(0, t ∧ τ]`. -/
theorem poisson_compensator_stopped_eq {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ((ℋ.ambientNullAugmentation P).rightCont) τ)
    {H : ℝ≥0 → Ω → ℝ} (hH_ad : Adapted ((ℋ.ambientNullAugmentation P).rightCont) H)
    (hH_lc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ H s ω) (Set.Iio t) t)
    (hH_bdd : ∃ C : ℝ, ∀ s ω, |H s ω| ≤ C) (t : ℝ≥0) :
    Integrable (fun ω ↦ ∫ s in Set.Ioc 0 (stopPt t τ ω), H s ω ∂(Nγ ω)) P ∧
      Integrable (fun ω ↦ ∫ s in Set.Ioc 0 (stopPt t τ ω), H s ω ∂nnvolume) P ∧
      ∫ ω, (∫ s in Set.Ioc 0 (stopPt t τ ω), H s ω ∂(Nγ ω)) ∂P =
        (γ : ℝ) * ∫ ω, (∫ s in Set.Ioc 0 (stopPt t τ ω), H s ω ∂nnvolume) ∂P := by
  classical
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  let ℋ'' := (ℋ.ambientNullAugmentation P).rightCont
  let ℋ''' := ℋ''.ambientNullAugmentation P
  let Hτ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then H s ω else 0
  have hHτ_ad : Adapted ℋ''' Hτ := fun s ↦ ((hH_ad s).ite (by
    rw [show {ω | (s : WithTop ℝ≥0) ≤ τ ω} = {ω | τ ω < (s : WithTop ℝ≥0)}ᶜ by
      ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]]
    exact (measurableSet_lt_filtration hτ s).compl) measurable_const).mono
      (ℋ''.le_ambientNullAugmentation P s) le_rfl
  obtain ⟨C, hC⟩ := hH_bdd; have hC_nn : 0 ≤ max C 0 := le_max_right C 0
  obtain ⟨_, hN_int, hcomp⟩ := integral_poisson_eq_gamma_integral hγ
    hSetup.ambientNullAugmentation.rightCont hHτ_ad
    (hH_lc.mono fun _ h s ↦ continuousWithinAt_Iio_ite_le (h s))
    ⟨max C 0, fun s ω ↦ by
      dsimp only [Hτ]; split_ifs
      · exact (hC s ω).trans (le_max_left C 0)
      · rwa [abs_zero]⟩ t
  have hIoc_eq (ω : Ω) : (∫ s in Set.Ioc 0 t, Hτ s ω ∂nnvolume) =
      ∫ s in Set.Ioc 0 (stopPt t τ ω), H s ω ∂nnvolume := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    exact congrArg (integral nnvolume) (indicator_Ioc_stopPt_eq t H ω)
  have hN_ae : (fun ω ↦ ∫ s in Set.Iic t, Hτ s ω ∂(Nγ ω)) =ᵐ[P]
      fun ω ↦ ∫ s in Set.Ioc 0 (stopPt t τ ω), H s ω ∂(Nγ ω) := by
    filter_upwards [hSetup.ae_isGoodPoissonPath hγ] with ω hgood
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Iic_of_good hgood t),
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    exact congrArg (integral (Nγ ω)) (indicator_Ioc_stopPt_eq t H ω)
  obtain ⟨N_lc, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hH_lc
  let H' : ℝ≥0 → Ω → ℝ := fun s ω ↦ if ω ∈ N_lc then 0 else H s ω
  have hH'_pred : IsStronglyPredictable ℋ''' H' :=
    StronglyAdapted.isStronglyPredictable_of_isLeftContinuous
      (fun s ↦ (Measurable.ite (ℋ''.measurableSet_ambientNullAugmentation_of_null P s hN_meas
        hN_null) measurable_const ((hH_ad s).mono (ℋ''.le_ambientNullAugmentation P s)
          le_rfl)).stronglyMeasurable)
      fun ω s ↦ by
        by_cases hω : ω ∈ N_lc
        · exact continuousWithinAt_const.congr (fun _ _ ↦ ite_eq_left hω) (ite_eq_left hω)
        · exact ((not_not.mp fun hc ↦ hω (hN_sub hc)) s).congr (fun _ _ ↦ ite_eq_right hω)
            (ite_eq_right hω)
  have hL_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 (stopPt t τ ω), H s ω ∂nnvolume) P :=
    (integrable_Ioc_stopPt_of_bdd (hτ.mono_filtration (ℋ''.le_ambientNullAugmentation P)) hH'_pred
      hC_nn (fun s ω ↦ by
        dsimp only [H']; split_ifs
        · rwa [abs_zero]
        · exact (hC s ω).trans (le_max_left C 0)) t).congr <|
      Filter.Eventually.mono (compl_mem_ae_iff.mpr hN_null) fun ω hω ↦
        setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ ite_eq_right hω
  exact ⟨hN_int.congr hN_ae, hL_int, by rw [← integral_congr_ae hN_ae, hcomp]; simp_rw [hIoc_eq]⟩

/-- The Poisson jump count on `(0, t]` lies in `L^2(P)` with expectation `γ t`. -/
theorem memLp_poisson_Ioc_two {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (t : ℝ≥0) :
    MemLp (fun ω ↦ (Nγ ω).real (Set.Ioc 0 t)) 2 P ∧
      ∫ ω, (Nγ ω).real (Set.Ioc 0 t) ∂P = (γ : ℝ) * (t : ℝ) := by
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  have : IsLocallyFiniteMeasure ((γ : ℝ≥0∞) • nnvolume) :=
    nnvolume.isLocallyFiniteMeasure_smul ENNReal.coe_ne_top
  have hnat : HasLaw (fun ω ↦ ⌊(Nγ ω (Set.Ioc 0 t)).toNNReal⌋₊) (poissonMeasure (γ * t)) P := by
    simpa only [smul_nnvolume_Ioc, ENNReal.toNNReal_coe, tsub_zero] using
      hSetup.isPoisson.hasLaw_nat_count_Ioc 0 t
  have hlaw : HasLaw (fun ω ↦ (Nγ ω).real (Set.Ioc 0 t))
      ((poissonMeasure (γ * t)).map (Nat.cast : ℕ → ℝ)) P :=
    ((hasLaw_map (P := poissonMeasure (γ * t)) (X := (Nat.cast : ℕ → ℝ))
      (measurable_of_countable _).aemeasurable).fun_comp hnat).congr
      ((hSetup.isPoisson.ae_exists_eq_natCast (A := Set.Ioc 0 t) measurableSet_Ioc
        measure_Ioc_lt_top).mono fun _ ⟨_, hk⟩ ↦ by simp [measureReal_def, hk])
  exact ⟨(IdentDistrib.mk measurable_id.aemeasurable hlaw.aemeasurable
      (by rw [Measure.map_id, hlaw.map_eq])).memLp_snd (memLp_id_map_cast_poissonMeasure _ 2),
    by simpa [NNReal.coe_mul] using integral_of_hasLaw_map_cast_poissonMeasure hlaw⟩

/-- Dyadic sum bounds for squared and fourth-power Itô increments with `|θ| ≤ 1`. -/
theorem integral_sum_sq_and_pow4_itoIntegral_le {ℱ : Filtration ℝ≥0 mΩ}
    {W θ : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hθ : BrownianIntegrable ℱ P θ)
    (hθ_bdd : ∀ r ω, |θ r ω| ≤ 1) (t : ℝ≥0) (m : ℕ) :
    let grid : ℕ → ℝ≥0 := fun k ↦ ((k : ℝ≥0) * t) / ((2 ^ m : ℕ) : ℝ≥0)
    let M := hW.itoIntegral θ
    Integrable (fun ω ↦ ∑ k ∈ Finset.range (2 ^ m), (M (grid (k + 1)) ω - M (grid k) ω) ^ 2) P ∧
      (∫ ω, (∑ k ∈ Finset.range (2 ^ m), (M (grid (k + 1)) ω - M (grid k) ω) ^ 2) ∂P) ≤ (t : ℝ) ∧
      Integrable (fun ω ↦ ∑ k ∈ Finset.range (2 ^ m), (M (grid (k + 1)) ω - M (grid k) ω) ^ 4) P ∧
      (∫ ω, (∑ k ∈ Finset.range (2 ^ m), (M (grid (k + 1)) ω - M (grid k) ω) ^ 4) ∂P) ≤
        36 * (t : ℝ) ^ 2 / (2 : ℝ) ^ m := by
  intro grid M; have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Δt : ℝ := (t : ℝ) / (2 : ℝ) ^ m
  have hmono : Monotone grid := fun _ _ hjk ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) t.coe_nonneg) (by positivity)
  have hstep (k : ℕ) : (grid (k + 1) : ℝ) - grid k = Δt := by dsimp [grid, Δt]; push_cast; ring
  have h2 (k : ℕ) : Integrable (fun ω ↦ (M (grid (k + 1)) ω - M (grid k) ω) ^ 2) P ∧
      ∫ ω, (M (grid (k + 1)) ω - M (grid k) ω) ^ 2 ∂P ≤ Δt := by
    have hD2 := integral_mul_itoIntegral_sub_sq_eq_of_nonneg hW hc hθ (hmono (Nat.le_succ k))
      (d := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    simp only [one_mul] at hD2
    refine ⟨hD2.1, hD2.2.2.trans_le ((integral_mono hD2.2.1 (integrable_const Δt) fun ω ↦ ?_
      ).trans_eq (by simp))⟩
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc (grid k) (grid (k + 1)))) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have hθ_on : IntegrableOn (fun s ↦ (θ s ω) ^ 2) (Set.Ioc (grid k) (grid (k + 1))) nnvolume :=
      Integrable.of_bound (((hθ.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
        (measurable_id.prodMk measurable_const)).pow 2).aestronglyMeasurable 1
        (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hθ_bdd s ω))
    have hle := integral_mono hθ_on (integrableOn_const measure_Ioc_lt_top.ne)
      fun s ↦ (sq_abs (θ s ω)).symm ▸ pow_le_one₀ (abs_nonneg _) (hθ_bdd s ω)
    rwa [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, nnvolume_Ioc,
      ENNReal.coe_toReal, NNReal.coe_sub (hmono (Nat.le_succ k)), hstep k] at hle
  have h4 (k : ℕ) := integral_pow_four_itoIntegral_sub_le hW hc hθ zero_le_one hθ_bdd
    (hmono (Nat.le_succ k))
  refine ⟨integrable_finsetSum _ fun k _ ↦ (h2 k).1, ?_,
    integrable_finsetSum _ fun k _ ↦ (h4 k).1, ?_⟩
  · rw [integral_finsetSum _ fun k _ ↦ (h2 k).1]
    exact (Finset.sum_le_sum fun k _ ↦ (h2 k).2).trans_eq (by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        Δt]; exact mul_div_cancel₀ _ (by positivity))
  · rw [integral_finsetSum _ fun k _ ↦ (h4 k).1]
    refine (Finset.sum_le_sum fun k _ ↦ by
      simpa only [M, one_pow, mul_one, hstep k] using (h4 k).2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Δt]
    field_simp

/-- Deterministic second-order Taylor remainder estimate on a jump-free dyadic cell. -/
theorem ito_noJump_cell_error {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {lo hi Cg η_g errMod : ℝ}
    (hCg : 0 ≤ Cg) (hg_bd : ∀ y ∈ Set.Icc lo hi, |g y| ≤ Cg ∧ |deriv g y| ≤ Cg ∧
      |deriv (deriv g) y| ≤ Cg)
    (hg_mod : ∀ y z, y ∈ Set.Icc lo hi → z ∈ Set.Icc lo hi → |y - z| ≤ η_g →
      |deriv (deriv g) y - deriv (deriv g) z| ≤ errMod)
    (herrMod_nn : 0 ≤ errMod) (δ σ η μ t : ℝ) :
    ∃ CR ≥ 0, ∀ {a b Δt ΔD ΔI X_a X_b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t → b - a ≤ Δt → 0 ≤ Δt →
      |ΔD| ≤ (|η| + |μ|) * Δt → X_b - X_a = ΔD + σ * ΔI →
      X_a ∈ Set.Icc lo hi → X_b ∈ Set.Icc lo hi →
      let ea := Real.exp (-δ * a); let eb := Real.exp (-δ * b); let Ke := Real.exp (|δ| * t)
      |(eb * g X_b - ea * g X_a) - (ea * (-δ * g X_a) * (b - a) + ea * deriv g X_a * ΔD +
          ea * deriv g X_a * σ * ΔI + (1 / 2) * ea * deriv (deriv g) X_a * σ ^ 2 * ΔI ^ 2)| ≤
        CR * (Δt ^ 2 + Δt * |ΔI|) +
          Ke * σ ^ 2 * (if |X_b - X_a| ≤ η_g then errMod else 2 * Cg) * ΔI ^ 2 := by
  let L : ℝ := |η| + |μ|; let Ke := Real.exp (|δ| * t)
  refine ⟨Ke * (Cg * (δ ^ 2 + |δ| * L + |δ| * |σ| + (1 / 2) * L ^ 2 + |σ| * L) +
    (errMod + 2 * Cg) * L ^ 2), by positivity, fun {a b Δt ΔD ΔI X_a X_b} ha hab hbt hba hΔt
    hΔD hX_diff hXa hXb ↦ ?_⟩
  intro ea eb Ke'; have hea_nn : 0 ≤ ea := (Real.exp_pos _).le
  have hea_le : ea ≤ Ke := Real.exp_le_exp.mpr <| (le_abs_self _).trans <| by
    rw [abs_mul, abs_neg, abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (hab.trans hbt) (abs_nonneg δ)
  have hexp := exp_neg_sub_linear_bound δ ha hab hbt
  have hg_diff : |g X_b - g X_a| ≤ Cg * |X_b - X_a| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ hg.differentiable two_ne_zero z)
      (fun z hz ↦ by rw [Real.norm_eq_abs]; exact (hg_bd z hz).2.1) (convex_Icc lo hi) hXa hXb
  have hX_abs : |X_b - X_a| ≤ L * Δt + |σ| * |ΔI| :=
    hX_diff ▸ (abs_add_le _ _).trans (add_le_add hΔD (by rw [abs_mul]))
  have hX_sq : (X_b - X_a) ^ 2 ≤ 2 * L ^ 2 * Δt ^ 2 + 2 * σ ^ 2 * ΔI ^ 2 := by
    have hΔD2 : ΔD ^ 2 ≤ (L * Δt) ^ 2 := (sq_abs ΔD) ▸ pow_le_pow_left₀ (abs_nonneg _) hΔD 2
    rw [hX_diff]; nlinarith [sq_nonneg (ΔD - σ * ΔI), mul_pow σ ΔI 2, mul_pow L Δt 2]
  let osc : ℝ := if |X_b - X_a| ≤ η_g then errMod else 2 * Cg
  have hosc_nn : 0 ≤ osc := by dsimp [osc]; split_ifs <;> positivity
  have hosc_le : osc ≤ errMod + 2 * Cg := by dsimp [osc]; split_ifs <;> linarith
  have htay : |g X_b - g X_a - deriv g X_a * (X_b - X_a) -
      (1 / 2) * deriv (deriv g) X_a * (X_b - X_a) ^ 2| ≤ (1 / 2) * osc * (X_b - X_a) ^ 2 := by
    by_cases heq : X_a = X_b
    · subst heq; simp only [sub_self, mul_zero, zero_pow two_ne_zero, abs_zero]; positivity
    · obtain ⟨ξ, hξ, hrem⟩ := second_order_taylor_step hg heq
      have ⟨hξ_mem, hξ_dist⟩ : ξ ∈ Set.Icc lo hi ∧ |ξ - X_a| ≤ |X_b - X_a| := by
        rcases le_total X_a X_b with h | h
        · rw [Set.uIoo_of_le h] at hξ; exact ⟨⟨hXa.1.trans hξ.1.le, hξ.2.le.trans hXb.2⟩, by
            rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr hξ.1.le)]
            linarith [hξ.2]⟩
        · rw [Set.uIoo_of_ge h] at hξ; exact ⟨⟨hXb.1.trans hξ.1.le, hξ.2.le.trans hXa.2⟩, by
            rw [abs_sub_comm X_b X_a, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm ξ X_a,
              abs_of_nonneg (sub_nonneg.mpr hξ.2.le)]; linarith [hξ.1]⟩
      have hd2_le : |deriv (deriv g) ξ - deriv (deriv g) X_a| ≤ osc := by
        dsimp only [osc]; split_ifs with hη
        · exact hg_mod ξ X_a hξ_mem hXa (hξ_dist.trans hη)
        · exact (abs_sub _ _).trans (by linarith [(hg_bd ξ hξ_mem).2.2, (hg_bd X_a hXa).2.2])
      rw [hrem, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg (X_b - X_a))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2_le (by norm_num))
        (sq_nonneg _)
  set S : ℝ := Δt ^ 2 + Δt * |ΔI|
  have hS1 : Δt ^ 2 ≤ S := le_add_of_nonneg_right (mul_nonneg hΔt (abs_nonneg _))
  have hS2 : Δt * |ΔI| ≤ S := le_add_of_nonneg_left (sq_nonneg _)
  have hKe_nn : 0 ≤ Ke := (Real.exp_pos _).le; have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  have h1 : |(eb - ea - -δ * ea * (b - a)) * g X_a| ≤ Ke * Cg * δ ^ 2 * S :=
    (abs_mul _ _).trans_le <| (mul_le_mul hexp.2 (hg_bd X_a hXa).1 (abs_nonneg _)
      (by positivity)).trans <| (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (sub_nonneg.mpr hab) hba 2).trans hS1) (by positivity)) hCg).trans_eq
      (by ring)
  have h2 : |(eb - ea) * (g X_b - g X_a)| ≤ Ke * Cg * (|δ| * L + |δ| * |σ|) * S :=
    (abs_mul _ _).trans_le <| (mul_le_mul (hexp.1.trans (mul_le_mul_of_nonneg_left hba
      (by positivity))) (hg_diff.trans (mul_le_mul_of_nonneg_left hX_abs hCg))
      (abs_nonneg _) (by positivity)).trans <| by
        have hstep1 : |δ| * Ke * Δt * (Cg * (L * Δt + |σ| * |ΔI|)) =
            Ke * Cg * (|δ| * L * Δt ^ 2 + |δ| * |σ| * (Δt * |ΔI|)) := by ring
        have hstep2 : Ke * Cg * (|δ| * L * Δt ^ 2 + |δ| * |σ| * (Δt * |ΔI|)) ≤
            Ke * Cg * (|δ| * L * S + |δ| * |σ| * S) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hS1 (by positivity))
            (mul_le_mul_of_nonneg_left hS2 (by positivity))) (mul_nonneg hKe_nn hCg)
        exact (hstep1 ▸ hstep2).trans_eq (by ring)
  have h3 : |ea * (g X_b - g X_a - deriv g X_a * (X_b - X_a) -
      (1 / 2) * deriv (deriv g) X_a * (X_b - X_a) ^ 2)| ≤
      Ke * (errMod + 2 * Cg) * L ^ 2 * S + Ke * σ ^ 2 * osc * ΔI ^ 2 := by
    rw [abs_mul, abs_of_nonneg hea_nn]
    refine (mul_le_mul hea_le (htay.trans (mul_le_mul_of_nonneg_left hX_sq (by positivity)))
      (abs_nonneg _) (Real.exp_pos _).le).trans ?_
    have hstep1 : Ke * ((1 / 2) * osc * (2 * L ^ 2 * Δt ^ 2 + 2 * σ ^ 2 * ΔI ^ 2)) =
        Ke * osc * L ^ 2 * Δt ^ 2 + Ke * σ ^ 2 * osc * ΔI ^ 2 := by ring
    have hstep2 : Ke * osc * L ^ 2 * Δt ^ 2 ≤ Ke * (errMod + 2 * Cg) * L ^ 2 * S :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hosc_le hKe_nn)
        (sq_nonneg L)) hS1 (sq_nonneg Δt) (by positivity)
    linarith
  have h4 : |(1 / 2) * ea * deriv (deriv g) X_a * (ΔD ^ 2 + 2 * σ * ΔD * ΔI)| ≤
      Ke * Cg * ((1 / 2) * L ^ 2 + |σ| * L) * S := by
    have hΔD2 : |ΔD ^ 2 + 2 * σ * ΔD * ΔI| ≤ L ^ 2 * S + 2 * |σ| * L * S :=
      (abs_add_le _ _).trans (add_le_add (((abs_of_nonneg (sq_nonneg ΔD) ▸ sq_abs ΔD ▸
        pow_le_pow_left₀ (abs_nonneg _) hΔD 2).trans_eq (mul_pow L Δt 2)).trans
        (mul_le_mul_of_nonneg_left hS1 (sq_nonneg L))) (by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_two]
          calc 2 * |σ| * |ΔD| * |ΔI| ≤ 2 * |σ| * (L * Δt) * |ΔI| := by gcongr
            _ = 2 * |σ| * L * (Δt * |ΔI|) := by ring
            _ ≤ 2 * |σ| * L * S := mul_le_mul_of_nonneg_left hS2 (by positivity)))
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg hea_nn]
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hea_le (by norm_num))
      (hg_bd X_a hXa).2.2 (abs_nonneg _) (by positivity)) hΔD2 (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  rw [show (eb * g X_b - ea * g X_a) - (ea * (-δ * g X_a) * (b - a) + ea * deriv g X_a * ΔD +
      ea * deriv g X_a * σ * ΔI + (1 / 2) * ea * deriv (deriv g) X_a * σ ^ 2 * ΔI ^ 2) =
      ((eb - ea - -δ * ea * (b - a)) * g X_a + (eb - ea) * (g X_b - g X_a)) +
      (ea * (g X_b - g X_a - deriv g X_a * (X_b - X_a) -
        (1 / 2) * deriv (deriv g) X_a * (X_b - X_a) ^ 2) +
       (1 / 2) * ea * deriv (deriv g) X_a * (ΔD ^ 2 + 2 * σ * ΔD * ΔI)) by
    rw [show X_b - X_a = ΔD + σ * ΔI from hX_diff]; ring]
  have hbd := ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2))
    ((abs_add_le _ _).trans (add_le_add h3 h4))))
  refine hbd.trans_eq ?_; dsimp only [osc, Ke, Ke', S, L]; ring

/-- Measurability of the clean surplus sampled at the finite cutoff `stopPt t τ`. -/
theorem measurable_cleanSurplus_stopPt {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P) (σ μ η x : ℝ) {u ν : ℝ≥0 → Ω → ℝ}
    (hu_pred : IsStronglyPredictable ℋ u) (hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1)
    (hν_ad : Adapted ℋ ν) (hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ((ℋ.ambientNullAugmentation P).rightCont) τ)
    (t : ℝ≥0) :
    Measurable fun ω ↦
      cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc (stopPt t τ ω) ω := by
  classical
  let ℋ'' := (ℋ.ambientNullAugmentation P).rightCont
  let Xc := cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc
  let grid (m k : ℕ) : ℝ≥0 := ((k : ℝ≥0) * t) / ((2 ^ m : ℕ) : ℝ≥0)
  have hstop_m : Measurable fun ω ↦ (stopPt t τ ω : ℝ) :=
    (measurable_stopPt hτ t).mono (ℋ''.le t) le_rfl
  let Y (m : ℕ) (ω : Ω) : ℝ := if stopPt t τ ω = 0 then Xc 0 ω else
    ∑ k ∈ Finset.range (2 ^ m),
      if stopPt t τ ω ∈ Set.Ioc (grid m k) (grid m (k + 1)) then Xc (grid m (k + 1)) ω else 0
  have hY_meas (m : ℕ) : Measurable (Y m) := Measurable.ite
    (by convert hstop_m (measurableSet_singleton 0) using 1; ext ω; simp [NNReal.coe_eq_zero])
    ((adapted_cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc hν_ad 0).mono (ℋ''.le 0) le_rfl)
    (Finset.measurable_sum _ fun k _ ↦ Measurable.ite (by
      convert hstop_m (measurableSet_Ioc (a := (grid m k : ℝ)) (b := (grid m (k + 1) : ℝ))) using 1
      ext ω; simp [Set.mem_Ioc])
      ((adapted_cleanSurplus hγ hSetup σ μ η x hu_pred hu_mem hν_lc hν_ad _).mono
        (ℋ''.le _) le_rfl) measurable_const)
  refine measurable_of_tendsto_metrizable hY_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  by_cases h0 : stopPt t τ ω = 0
  · simp only [Y, ite_eq_left h0, h0]; exact tendsto_const_nhds
  · have hmem : stopPt t τ ω ∈ Set.Ioc 0 t := ⟨pos_iff_ne_zero.mpr h0, stopPt_le_left⟩
    let k₀ (m : ℕ) : ℕ := (exists_unique_dyadic_cell hmem m).choose
    have hk₀ (m : ℕ) := (exists_unique_dyadic_cell hmem m).choose_spec
    have hY_eq (m : ℕ) : Y m ω = Xc (grid m (k₀ m + 1)) ω := by
      simp only [Y, ite_eq_right h0]
      rw [Finset.sum_eq_single (k₀ m) (fun k hk hne ↦ ite_eq_right fun hm ↦
        hne ((hk₀ m).2 k ⟨hk, hm⟩)) (fun hc ↦ absurd (hk₀ m).1.1 hc), ite_eq_left (hk₀ m).1.2]
    have hΔ : Tendsto (fun m : ℕ ↦ (t : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using (tendsto_const_nhds (x :=
        (t : ℝ))).mul (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    have htend : Tendsto (fun m ↦ grid m (k₀ m + 1)) atTop (𝓝[≥] (stopPt t τ ω)) :=
      tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp (Metric.tendsto_nhds.mpr fun ε hε ↦
        (hΔ.eventually (Iio_mem_nhds hε)).mono fun m hm ↦ by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hk₀ m).1.2.2))]
          have hst : (grid m (k₀ m + 1) : ℝ) - grid m (k₀ m) = (t : ℝ) / (2 : ℝ) ^ m := by
            dsimp [grid]; push_cast; ring
          linarith [NNReal.coe_lt_coe.mpr (hk₀ m).1.2.1]), .of_forall fun m ↦ (hk₀ m).1.2.2⟩
    simpa only [hY_eq] using ((show Set.Ici (stopPt t τ ω) = insert (stopPt t τ ω)
        (Set.Ioi (stopPt t τ ω)) by ext s; simp [le_iff_lt_or_eq, or_comm]) ▸
      continuousWithinAt_insert_self.mpr (isRightContinuous_cleanSurplus hγ hSetup σ μ η x
        hu_pred hu_mem hν_lc ω (stopPt t τ ω))).tendsto.comp htend

/-- The number of dyadic cells containing a Poisson arrival is bounded by `Nγ(0, t]`. -/
theorem sum_jump_indicators_le_real {Nγ : Ω → Measure ℝ≥0} {ω : Ω}
    (hgood : IsGoodPoissonPath Nγ ω) (t : ℝ≥0) (m : ℕ) :
    let grid (k : ℕ) : ℝ≥0 := ((k : ℝ≥0) * t) / ((2 ^ m : ℕ) : ℝ≥0)
    (∑ k ∈ Finset.range (2 ^ m),
      if (Nγ ω) (Set.Ioc (grid k) (grid (k + 1))) ≠ 0 then (1 : ℝ) else 0) ≤
      (Nγ ω).real (Set.Ioc 0 t) := by
  intro grid; have : IsLocallyFiniteMeasure (Nγ ω) := hgood.isLocallyFiniteMeasure
  have hmono : Monotone grid := fun _ _ hjk ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) t.coe_nonneg) (by positivity)
  have hsub (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
      Set.Ioc (grid k) (grid (k + 1)) ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc (zero_le)
    ((hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans_eq
      (mul_div_cancel_left₀ t (by positivity)))
  have hfin : (Nγ ω) (Set.Ioc 0 t) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hterm (k : ℕ) (hk : k ∈ Finset.range (2 ^ m)) :
      (if (Nγ ω) (Set.Ioc (grid k) (grid (k + 1))) ≠ 0 then (1 : ℝ) else 0) ≤
        (Nγ ω).real (Set.Ioc (grid k) (grid (k + 1))) := by
    split_ifs with hne
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, arrivalTime Nγ (j + 1) ω ∈ Set.Ioc (grid k) (grid (k + 1)) := by
        by_contra hnone; push Not at hnone
        refine hne (by
          rw [goodPath_measure_eq_sum hgood, Measure.sum_apply _ measurableSet_Ioc]
          exact tsum_eq_zero_iff.mpr fun j ↦ by
            rw [Measure.dirac_apply' _ measurableSet_Ioc, indicator_of_notMem (hnone j)])
      have hge1 : (1 : ℝ≥0∞) ≤ (Nγ ω) (Set.Ioc (grid k) (grid (k + 1))) := by
        rw [goodPath_measure_eq_sum hgood, Measure.sum_apply _ measurableSet_Ioc]
        have hdir : (1 : ℝ≥0∞) ≤ Measure.dirac (arrivalTime Nγ (j + 1) ω)
            (Set.Ioc (grid k) (grid (k + 1))) := by
          rw [Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_of_mem hj]; rfl
        exact hdir.trans (le_tsum (f := fun i ↦ Measure.dirac (arrivalTime Nγ (i + 1) ω)
          (Set.Ioc (grid k) (grid (k + 1)))) j)
      simpa [measureReal_def] using
        ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono (hsub k hk))) hge1
    · exact measureReal_nonneg
  refine (Finset.sum_le_sum hterm).trans ?_
  have hdisj : Set.PairwiseDisjoint (Finset.range (2 ^ m) : Set ℕ)
      (fun k ↦ Set.Ioc (grid k) (grid (k + 1))) := fun i _ j _ hij ↦ by
    rcases lt_or_gt_of_ne hij with h | h
    · exact Set.Ioc_disjoint_Ioc_of_le (hmono (Nat.succ_le_of_lt h))
    · exact (Set.Ioc_disjoint_Ioc_of_le (hmono (Nat.succ_le_of_lt h))).symm
  rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_Ioc)
    (fun k hk ↦ ne_top_of_le_ne_top hfin (measure_mono (hsub k hk)))]
  exact measureReal_mono (Set.iUnion₂_subset hsub) hfin

/-- Indicator identity linking a stopped cell `(s₁ ∧ τ, s₂ ∧ τ]` to `(s₁, s₂] ∩ {s ≤ τ}`. -/
theorem indicator_Ioc_stopPt_cell_eq {τ : Ω → WithTop ℝ≥0} {s₁ s₂ : ℝ≥0} (h12 : s₁ ≤ s₂)
    (F : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (Set.Ioc s₁ s₂).indicator (fun s ↦ if (s : WithTop ℝ≥0) ≤ τ ω then F s ω else 0) =
      (Set.Ioc (stopPt s₁ τ ω) (stopPt s₂ τ ω)).indicator (fun s ↦ F s ω) := by
  ext s; simp only [Set.indicator_apply, Set.mem_Ioc]
  have hle : s ≤ stopPt s₂ τ ω ↔ s ≤ s₂ ∧ (s : WithTop ℝ≥0) ≤ τ ω := by
    rw [← WithTop.coe_le_coe, coe_stopPt, le_min_iff, WithTop.coe_le_coe]
  by_cases h1 : s₁ < s ∧ s ≤ s₂
  · rw [ite_eq_left h1]; by_cases hτ : (s : WithTop ℝ≥0) ≤ τ ω
    · rw [ite_eq_left hτ, stopPt_eq_self_iff.mpr ((WithTop.coe_le_coe.mpr h1.1.le).trans hτ),
        ite_eq_left ⟨h1.1, hle.mpr ⟨h1.2, hτ⟩⟩]
    · rw [ite_eq_right hτ, ite_eq_right fun h ↦ hτ (hle.mp h.2).2]
  · rw [ite_eq_right h1, ite_eq_right fun (h : stopPt s₁ τ ω < s ∧ s ≤ stopPt s₂ τ ω) ↦
      h1 (Ioc_stopPt_subset h12 h)]

/-- Uniform derivative and discounted HJB bounds for a globally `C^2` function on `[lo, hi]`. -/
theorem contDiff_two_hjb_bounds {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (δ σ μ η lo hi : ℝ) (t : ℝ≥0) :
    ∃ Cg ≥ 0, (∀ y ∈ Set.Icc lo hi, |g y| ≤ Cg ∧ |deriv g y| ≤ Cg ∧ |deriv (deriv g) y| ≤ Cg) ∧
      ∀ {r : ℝ≥0}, r ≤ t → ∀ {uv y : ℝ}, uv ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc lo hi →
        |Real.exp (-δ * (r : ℝ)) * hjbOperator δ σ μ η g uv y| ≤
          Real.exp (|δ| * (t : ℝ)) * ((1 / 2) * σ ^ 2 * Cg + (|η| + |μ|) * Cg + |δ| * Cg) := by
  have hg1 : ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2
  obtain ⟨C0, hC0⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hg1.continuous.continuousOn
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg1.continuous_deriv le_rfl).continuousOn
  let Cg : ℝ := max 0 (max C0 (max C1 C2))
  have hbd (y : ℝ) (hy : y ∈ Set.Icc lo hi) :
      |g y| ≤ Cg ∧ |deriv g y| ≤ Cg ∧ |deriv (deriv g) y| ≤ Cg :=
    ⟨(Real.norm_eq_abs _ ▸ hC0 y hy).trans ((le_max_left _ _).trans (le_max_right _ _)),
     (Real.norm_eq_abs _ ▸ hC1 y hy).trans (((le_max_left _ _).trans (le_max_right _ _)).trans
       (le_max_right _ _)),
     (Real.norm_eq_abs _ ▸ hC2 y hy).trans (((le_max_right _ _).trans (le_max_right _ _)).trans
       (le_max_right _ _))⟩
  refine ⟨Cg, le_max_left _ _, hbd, fun {r} hr {uv y} huv hy ↦ ?_⟩
  have hCg : 0 ≤ Cg := le_max_left _ _
  rw [abs_mul, abs_of_pos (Real.exp_pos _), hjbOperator_def]
  refine mul_le_mul (Real.exp_le_exp.mpr <| (le_abs_self _).trans <| by
    rw [abs_mul, abs_neg, abs_of_nonneg r.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hr) (abs_nonneg δ))
    ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (sq_nonneg _), mul_pow]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg σ)
        (by nlinarith [huv.1, huv.2])) (by norm_num)) (hbd y hy).2.2 (abs_nonneg _) (by positivity))
      (by
        rw [abs_mul]; exact mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl (by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg μ)
            (abs_le.mpr ⟨by linarith [huv.2], by linarith [huv.1]⟩))))
          (hbd y hy).2.1 (abs_nonneg _) (by positivity))))
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbd y hy).1 (abs_nonneg δ))))
    (abs_nonneg _) (Real.exp_pos _).le

end StoppedJumpDiffusionIto
end Papers.arxiv_2312_17131
end
