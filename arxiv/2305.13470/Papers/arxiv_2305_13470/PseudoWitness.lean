module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Coeurjolly, Ismaïla Ba, and
   Achmad Choiruddin, "Regularization techniques for inhomogeneous (spatial) point processes
   intensity and conditional intensity estimation", arXiv:2305.13470 (v1, 2023-05-22),
   https://arxiv.org/abs/2305.13470v1. Original paper copyright (c) 2023 Jean-François Coeurjolly,
   Ismaïla Ba, and Achmad Choiruddin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and
   formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import PaperLib.Probability.PointProcess.PointConfiguration.Basic
public import PaperLib.Probability.PointProcess.PointConfiguration.MeasureBridge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2305_13470.LowDimInference
public import Papers.arxiv_2305_13470.PenalizedObjectives
public import Papers.arxiv_2305_13470.RegularizedCalculus
public import Papers.arxiv_2305_13470.SpatialPointProcesses

import PaperLib.Probability.PointProcess.PoissonConfigMeasure
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2305_13470.MainTheorem

/-!
# Conditional-Intensity Non-Vacuity Witness for `arxiv-2305.13470`

This module constructs a genuine, non-degenerate, intended-domain non-vacuity witness on
`ProbabilityTheory.PointConfig (EuclideanSpace ℝ (Fin 1))` jointly satisfying all hypotheses
`(\mathcal{C}.1)`–`(\mathcal{C}.7)` and both oracle consistency and sparsity conclusions of
Theorem `\ref{thm}` for the penalized log-pseudolikelihood (`penalizedPseudoObj`):

* `Papers.arxiv_2305_13470.exists_lsfr_penalizedPseudoObj_witness`: on `ℝ^1` (`d = 1`, `p_n = 2`,
  `s_n = 1`, `R_n = 1`, `\beta_0 = (0, 1)`) with observation windows `D_n = [-1, 2(n+1) + 1]`,
  eroded domains `D_n \ominus 1 = [0, 2(n+1)]`, and exponential conditional intensity
  `\lambda(u, \omega; \beta_0) = \exp(\beta_0^\top z_n(u, \omega))`, verifies `SatisfiesLSFR`,
  `HasPapangelouIntensity`, `\mu_n = \int_{D_n \ominus 1} \mathbb{E}[\lambda]\,\mathrm{d}u`,
  `(\mathcal{C}.2)`–`(\mathcal{C}.7)`, global maximization, `O_P(\sqrt{p_n / \mu_n})`
  consistency, and `P(\hat\beta_{n,0} = 0) \to 1` oracle sparsity.

## Main declarations

* `Papers.arxiv_2305_13470.exists_lsfr_penalizedPseudoObj_witness`

## Source correspondence

Instantiates all hypotheses of Theorem `\ref{thm}` (Section 4.2, lines 354–417) for the
Papangelou conditional-intensity model (`\eqref{eq:model2}`, `\eqref{eq:lsfr}`,
`\eqref{eq:llambda}`) of `main.tex` (`arXiv:2305.13470v1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2305_13470

open ProbabilityTheory

private def gFinOneMeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma gMeasurePreserving_finOne :
    MeasurePreserving gFinOneMeasEquiv (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

private lemma gIsFiniteMeasure_restrict {W : Set (EuclideanSpace ℝ (Fin 1))}
    (hWb : IsBounded W) : IsFiniteMeasure (volume.restrict W) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  obtain ⟨r, hr⟩ := hWb.subset_closedBall 0
  exact (measure_mono hr).trans_lt (isCompact_closedBall 0 r).measure_lt_top

private def gIcc (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {u | a ≤ u 0 ∧ u 0 ≤ b}

private def gIco (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {u | a ≤ u 0 ∧ u 0 < b}

private lemma gMeasurableSet_Icc (a b : ℝ) : MeasurableSet (gIcc a b) :=
  measurableSet_Icc.preimage gFinOneMeasEquiv.measurable

private lemma gMeasurableSet_Ico (a b : ℝ) : MeasurableSet (gIco a b) :=
  measurableSet_Ico.preimage gFinOneMeasEquiv.measurable

private lemma gIsBounded_Icc (a b : ℝ) : IsBounded (gIcc a b) := by
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨max |a| |b|, fun u hu ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [abs_le]
  constructor
  · have : -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left _ _)
    linarith [neg_abs_le a, hu.1]
  · have : |b| ≤ max |a| |b| := le_max_right _ _
    linarith [le_abs_self b, hu.2]

private lemma gIsBounded_Ico (a b : ℝ) : IsBounded (gIco a b) :=
  (gIsBounded_Icc a b).subset fun _ hu ↦ ⟨hu.1, hu.2.le⟩

private lemma gSetIntegral_Icc_split (a m b : ℝ) (ham : a ≤ m) (hmb : m ≤ b)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf1 : IntegrableOn f (gIco a m) volume) (hf2 : IntegrableOn f (gIcc m b) volume) :
    ∫ u in gIcc a b, f u = (∫ u in gIco a m, f u) + ∫ u in gIcc m b, f u := by
  have hunion : gIcc a b = gIco a m ∪ gIcc m b := by
    ext u
    simp only [gIcc, gIco, mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨ha, hb⟩
      rcases lt_or_ge (u 0) m with hlt | hge
      · exact Or.inl ⟨ha, hlt⟩
      · exact Or.inr ⟨hge, hb⟩
    · rintro (⟨ha, hlt⟩ | ⟨hge, hb⟩)
      · exact ⟨ha, hlt.le.trans hmb⟩
      · exact ⟨ham.trans hge, hb⟩
  have hdisj : Disjoint (gIco a m) (gIcc m b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
  rw [hunion, setIntegral_union hdisj (gMeasurableSet_Icc m b) hf1 hf2]

private lemma gSetIntegral_const_Icc (a b c : ℝ) (hab : a ≤ b) :
    ∫ _ in gIcc a b, c ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))) = (b - a) * c := by
  rw [setIntegral_const, smul_eq_mul]
  have hpre : gIcc a b = gFinOneMeasEquiv ⁻¹' Icc a b := by
    ext u; simp [gIcc, gFinOneMeasEquiv]
  rw [hpre, Measure.real, gMeasurePreserving_finOne.measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma gSetIntegral_const_Ico (a b c : ℝ) (hab : a ≤ b) :
    ∫ _ in gIco a b, c ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))) = (b - a) * c := by
  rw [setIntegral_const, smul_eq_mul]
  have hpre : gIco a b = gFinOneMeasEquiv ⁻¹' Ico a b := by
    ext u; simp [gIco, gFinOneMeasEquiv]
  rw [hpre, Measure.real, gMeasurePreserving_finOne.measure_preimage
    measurableSet_Ico.nullMeasurableSet, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma erodedDomain_gIcc (a b : ℝ) :
    erodedDomain (gIcc (a - 1) (b + 1)) 1 = gIcc a b := by
  ext u
  rw [mem_erodedDomain]
  simp only [gIcc, mem_ofPred_eq]
  constructor
  · intro hsub
    have hm : u - WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ Metric.closedBall u 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
        EuclideanSpace.norm_eq]
      simp
    have hp : u + WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ Metric.closedBall u 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq]
      simp
    have h1 := (hsub hm).1
    have h2 := (hsub hp).2
    simp only [PiLp.sub_apply, PiLp.add_apply] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨ha, hb⟩ x hx
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq] at hx
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, abs_le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private def gObsDom (n : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  gIcc (-1) (2 * ((n : ℝ) + 1) + 1)

private def gErodDom (n : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  gIcc 0 (2 * ((n : ℝ) + 1))

private lemma erodedDomain_gObsDom (n : ℕ) : erodedDomain (gObsDom n) 1 = gErodDom n := by
  simpa [gObsDom, gErodDom, zero_sub] using erodedDomain_gIcc 0 (2 * ((n : ℝ) + 1))

private def gCov (n : ℕ) (u : EuclideanSpace ℝ (Fin 1))
    (_ : PointConfig (EuclideanSpace ℝ (Fin 1))) : EuclideanSpace ℝ (Fin 2) :=
  if u 0 < (n : ℝ) + 1 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![0, 1]

private def gCov0 (n : ℕ) (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  gCov n u PointConfig.empty

private def gBeta0 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

private def gMu (n : ℕ) : ℝ :=
  (1 + Real.exp 1) * ((n : ℝ) + 1)

private def gIntens (n : ℕ) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  expIntensity (gCov0 n) gBeta0

private def gMeas (n : ℕ) : Measure (PointConfig (EuclideanSpace ℝ (Fin 1))) :=
  poissonConfigMeasure 1
    ((volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
      fun u ↦ ENNReal.ofReal (gIntens n u))

private lemma gNorm_cov0 (n : ℕ) (u : EuclideanSpace ℝ (Fin 1)) : ‖gCov0 n u‖ = 1 := by
  dsimp only [gCov0, gCov]
  split_ifs <;> (rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [Real.norm_eq_abs])

private lemma gMeasurable_cov0 (n : ℕ) : Measurable (gCov0 n) := by
  have hm : MeasurableSet {u : EuclideanSpace ℝ (Fin 1) | u 0 < (n : ℝ) + 1} :=
    measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable measurable_const
  exact Measurable.ite hm measurable_const measurable_const

private lemma gMeasurable_intens (n : ℕ) : Measurable (gIntens n) :=
  measurable_expIntensity (gMeasurable_cov0 n) gBeta0

private lemma gIntens_eq (n : ℕ) (u : EuclideanSpace ℝ (Fin 1)) :
    gIntens n u = if u 0 < (n : ℝ) + 1 then 1 else Real.exp 1 := by
  simp only [gIntens, expIntensity_apply, gCov0, gCov, gBeta0]
  split_ifs
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    norm_num

private lemma gIntens_le_exp_one (n : ℕ) (u : EuclideanSpace ℝ (Fin 1)) :
    gIntens n u ≤ Real.exp 1 := by
  rw [gIntens_eq]
  split_ifs
  · exact Real.one_le_exp zero_le_one
  · exact le_rfl

private lemma gLocallyIntegrable_intens (n : ℕ) : LocallyIntegrable (gIntens n) volume := by
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  have := gIsFiniteMeasure_restrict hK.isBounded
  refine Integrable.of_bound (gMeasurable_intens n).aestronglyMeasurable (Real.exp 1)
    (Eventually.of_forall fun u ↦ ?_)
  have hnn : 0 ≤ gIntens n u := expIntensity_nonneg _ _ u
  rw [Real.norm_of_nonneg hnn]
  exact gIntens_le_exp_one n u

private lemma gIsLocallyFinite_withDensity (n : ℕ) :
    IsLocallyFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
      fun u ↦ ENNReal.ofReal (gIntens n u)) := by
  refine ⟨fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩⟩
  rw [withDensity_apply _ measurableSet_ball]
  have hle : (∫⁻ u in Metric.ball x 1, ENNReal.ofReal (gIntens n u) ∂volume) ≤
      ∫⁻ _ in Metric.ball x 1, ENNReal.ofReal (Real.exp 1) ∂volume :=
    setLIntegral_mono' measurableSet_ball fun u _ ↦
      ENNReal.ofReal_le_ofReal (gIntens_le_exp_one n u)
  refine hle.trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((isCompact_closedBall x 1).measure_lt_top.trans_le'
      (measure_mono Metric.ball_subset_closedBall))

private lemma gNullSingleton_withDensity (n : ℕ) :
    NullSingletonClass ((volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
      fun u ↦ ENNReal.ofReal (gIntens n u)) := by
  refine ⟨fun x ↦ ?_⟩
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton]
  simp

private lemma gIntegral_intens_erod (n : ℕ) :
    ∫ u in gErodDom n, gIntens n u = gMu n := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hn2 : (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
  have hi1 : IntegrableOn (gIntens n) (gIco 0 ((n : ℝ) + 1)) volume := by
    have := gIsFiniteMeasure_restrict (gIsBounded_Ico 0 ((n : ℝ) + 1))
    exact Integrable.of_bound (gMeasurable_intens n).aestronglyMeasurable
      (Real.exp 1) (Eventually.of_forall fun u ↦ by
        have hnn : 0 ≤ gIntens n u := expIntensity_nonneg _ _ u
        rw [Real.norm_of_nonneg hnn]
        exact gIntens_le_exp_one n u)
  have hi2 : IntegrableOn (gIntens n) (gIcc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1))) volume := by
    have := gIsFiniteMeasure_restrict (gIsBounded_Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)))
    exact Integrable.of_bound (gMeasurable_intens n).aestronglyMeasurable
      (Real.exp 1) (Eventually.of_forall fun u ↦ by
        have hnn : 0 ≤ gIntens n u := expIntensity_nonneg _ _ u
        rw [Real.norm_of_nonneg hnn]
        exact gIntens_le_exp_one n u)
  rw [show gErodDom n = gIcc 0 (2 * ((n : ℝ) + 1)) from rfl,
    gSetIntegral_Icc_split 0 ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)) hn1 hn2 hi1 hi2]
  have hl : ∫ u in gIco 0 ((n : ℝ) + 1), gIntens n u =
      ∫ _ in gIco 0 ((n : ℝ) + 1), (1 : ℝ) :=
    setIntegral_congr_fun (gMeasurableSet_Ico 0 _) fun u hu ↦ by
      rw [gIntens_eq]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hu.2).elim
  have hr : ∫ u in gIcc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)), gIntens n u =
      ∫ _ in gIcc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)), Real.exp 1 :=
    setIntegral_congr_fun (gMeasurableSet_Icc _ _) fun u hu ↦ by
      rw [gIntens_eq]; exact ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr hu.1 hlt).elim
  rw [hl, hr, gSetIntegral_const_Ico 0 _ 1 hn1, gSetIntegral_const_Icc _ _ _ hn2]
  dsimp only [gMu]
  ring

private lemma gMu_pos (n : ℕ) : 0 < gMu n := by
  dsimp only [gMu]; positivity

private lemma tendsto_gMu : Tendsto gMu atTop atTop :=
  (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
    (by positivity : 0 < 1 + Real.exp 1)

/-- **Intended-domain non-vacuity witness for
`penalizedPseudoObj_oracle_consistency_and_sparsity`**: on
`PointConfig (EuclideanSpace ℝ (Fin 1))` with `p_n = 2`, `s_n = 1`, `R_n = 1`, `\beta_0 = (0, 1)`,
observation windows `D_n = [-1, 2(n+1) + 1]` (`D_n \ominus 1 = [0, 2(n+1)]`), finite-range locally
stable exponential conditional intensity `\lambda(u, \omega; \beta_0) = \exp(\beta_0^\top
z_n(u, \omega))`, expected eroded-window count `\mu_n = (1 + e)(n+1)`, and adaptive-lasso weights
`\tau_n = (\mu_n^{-1/4}, \mu_n^{-3/4})`, all conditions `(\mathcal{C}.1)`–`(\mathcal{C}.7)`,
`HasPapangelouIntensity`, `SatisfiesLSFR`, global maximization, `O_P(\sqrt{p_n / \mu_n})`
consistency, and `P(\hat\beta_{n,0} = 0) \to 1` oracle sparsity hold jointly. -/
theorem exists_lsfr_penalizedPseudoObj_witness :
    ∃ (P : (n : ℕ) → Measure (PointConfig (EuclideanSpace ℝ (Fin 1))))
      (_ : ∀ n, IsProbabilityMeasure (P n))
      (D : ℕ → Set (EuclideanSpace ℝ (Fin 1))) (R : ℕ → ℝ) (p s : ℕ → ℕ)
      (z : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → PointConfig (EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 2))
      (β₀ : (n : ℕ) → EuclideanSpace ℝ (Fin 2))
      (Hmean : (n : ℕ) → Matrix (Fin 2) (Fin 2) ℝ)
      (μ : ℕ → ℝ) (τ : (n : ℕ) → PointConfig (EuclideanSpace ℝ (Fin 1)) → Fin 2 → ℝ)
      (β_hat : (n : ℕ) → PointConfig (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 2)),
      (∀ n, p n = 2 ∧
        Hmean n = pseudoHessianSample (D n) (R n) (z n) (β₀ n) PointConfig.empty ∧
        SatisfiesLSFR (expCondIntensity (z n) (β₀ n)) (R n) (Real.exp 1) ∧
        HasPapangelouIntensity (P n) 1
          (fun v ω ↦ ENNReal.ofReal (expCondIntensity (z n) (β₀ n) (v 0) ω)) ∧
        μ n = ∫ u in erodedDomain (D n) (R n), ∫ ω, expCondIntensity (z n) (β₀ n) u ω ∂(P n)) ∧
      (∀ᶠ n in atTop, ∀ j : Fin 2, j.1 < p n - s n → β₀ n j = 0) ∧
      (∀ n ω, IsMaxOn (fun β ↦ penalizedPseudoObj (D n) (R n) (z n) (μ n) (τ n ω) β ω) univ
        (β_hat n ω)) ∧
      (IsBigOInProb P (fun n ω ↦ β_hat n ω - β₀ n) (fun n ↦ Real.sqrt ((p n : ℝ) / μ n)) ∧
        Tendsto (fun n ↦ (P n).real
          {ω | ∀ j : Fin 2, j.1 < p n - s n → β_hat n ω j = 0}) atTop (𝓝 1)) := by
  classical
  let τseq : ℕ → Fin 2 → ℝ := fun n j ↦
    if j = 0 then (gMu n) ^ (-(1 : ℝ) / 4) else (gMu n) ^ (-(3 : ℝ) / 4)
  let Hseq : (n : ℕ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun n ↦ pseudoHessianSample (gObsDom n) 1 (gCov n) gBeta0 PointConfig.empty
  let Q : (n : ℕ) → PointConfig (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun n ω β ↦ penalizedPseudoObj (gObsDom n) 1 (gCov n) (gMu n) (τseq n) β ω
  let β_hat : (n : ℕ) → PointConfig (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ if h : ∃ β, IsMaxOn (Q n ω) univ β then Classical.choose h else 0
  have hProb : ∀ n, IsProbabilityMeasure (gMeas n) := fun n ↦ by
    have := gIsLocallyFinite_withDensity n
    have := gNullSingleton_withDensity n
    exact (isPoissonRandomMeasure_toMeasure_poissonConfigMeasure 1 _).isProbabilityMeasure
  have hall_max : ∀ n ω, IsMaxOn (Q n ω) univ (β_hat n ω) := by
    intro n ω
    have hQeq : Q n ω =
        fun β ↦ penalizedPoissonObj (gErodDom n) (gCov0 n) (gMu n) (τseq n) β ω := by
      ext β
      dsimp only [Q]
      rw [penalizedPseudoObj_apply, pseudoLogLik_apply, erodedDomain_gObsDom]
      simp only [penalizedPoissonObj_apply, poissonLogLik_apply, intExp_def, gCov0, gCov]
    have hDb_n : Bornology.IsBounded (gErodDom n) := gIsBounded_Icc 0 (2 * ((n : ℝ) + 1))
    have hDm_n : MeasurableSet (gErodDom n) := gMeasurableSet_Icc 0 (2 * ((n : ℝ) + 1))
    have hQ_cont : Continuous (Q n ω) := by
      rw [hQeq]
      exact continuous_penalizedPoissonObj hDb_n hDm_n (gMeasurable_cov0 n)
        ⟨1, zero_le_one, fun u _ ↦ (gNorm_cov0 n u).le⟩ (gMu n) (τseq n) ω
    have hQ_conc : ConcaveOn ℝ univ (Q n ω) := by
      rw [hQeq]
      exact concaveOn_penalizedPoissonObj hDb_n hDm_n (gMeasurable_cov0 n)
        ⟨1, zero_le_one, fun u _ ↦ (gNorm_cov0 n u).le⟩ (gMu_pos n).le
        (fun j ↦ by dsimp only [τseq]; split_ifs <;> exact Real.rpow_nonneg (gMu_pos n).le _) ω
    have hex : ∃ β, IsMaxOn (Q n ω) univ β := by
      let N0 : ℝ := ((ω.pts ∩ gIco 0 ((n : ℝ) + 1)).ncard : ℝ)
      let N1 : ℝ := ((ω.pts ∩ gIcc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1))).ncard : ℝ)
      let mτ : ℝ := min (τseq n 0) (τseq n 1)
      have hmτ_pos : 0 < mτ :=
        lt_min (Real.rpow_pos_of_pos (gMu_pos n) _) (Real.rpow_pos_of_pos (gMu_pos n) _)
      let C₀ : ℝ := max (N0 + N1) 1
      have hC0_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let R : ℝ := Real.sqrt 2 *
        ((2 * (gMu n)⁻¹ * (C₀ * max (Real.log C₀) 0 + ((n : ℝ) + 1)) + 1) / mτ + 1)
      have hR_pos : 0 < R := by
        have hlog_nn : 0 ≤ C₀ * max (Real.log C₀) 0 := mul_nonneg hC0_pos.le (le_max_right _ _)
        have hn_nn : 0 ≤ (n : ℝ) + 1 := by positivity
        have hmu_inv : 0 ≤ (gMu n)⁻¹ := inv_nonneg.mpr (gMu_pos n).le
        positivity
      refine (exists_and_forall_isMaxOn_lt_of_concaveOn_sphere hR_pos hQ_cont hQ_conc
        (β₀ := 0) fun β hβ ↦ ?_).1
      rw [sub_zero] at hβ
      have hmax_abs : R / Real.sqrt 2 ≤ |β 0| ∨ R / Real.sqrt 2 ≤ |β 1| := by
        by_contra hlt
        rw [not_or, not_le, not_le] at hlt
        have hsq : ‖β‖ ^ 2 < R ^ 2 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
          simp only [Real.norm_eq_abs, sq_abs]
          have h0 : |β 0| ^ 2 < (R / Real.sqrt 2) ^ 2 :=
            sq_lt_sq' (by linarith [abs_nonneg (β 0), hlt.1]) hlt.1
          have h1 : |β 1| ^ 2 < (R / Real.sqrt 2) ^ 2 :=
            sq_lt_sq' (by linarith [abs_nonneg (β 1), hlt.2]) hlt.2
          simp only [sq_abs] at h0 h1
          have hr2 : (R / Real.sqrt 2) ^ 2 + (R / Real.sqrt 2) ^ 2 = R ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
          linarith
        rw [hβ] at hsq
        exact hsq.false
      have hR_div : R / Real.sqrt 2 =
          (2 * (gMu n)⁻¹ * (C₀ * max (Real.log C₀) 0 + ((n : ℝ) + 1)) + 1) / mτ + 1 := by
        dsimp only [R]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      have hQ0 : Q n ω 0 = -(gMu n)⁻¹ * (2 * ((n : ℝ) + 1)) := by
        rw [hQeq]
        simp only [penalizedPoissonObj_apply, poissonLogLik_apply, weightedL1Penalty_apply]
        have hsum0 : (∑' u : ↑(ω.pts ∩ gErodDom n),
            ⟪(0 : EuclideanSpace ℝ (Fin 2)), gCov0 n u.1⟫_ℝ) = 0 := by
          simp_rw [inner_zero_left, tsum_zero]
        have hint0 : intExp (volume.restrict (gErodDom n)) (gCov0 n)
            (0 : EuclideanSpace ℝ (Fin 2)) = 2 * ((n : ℝ) + 1) := by
          rw [intExp_def]
          have he1 : ∀ u, Real.exp ⟪(0 : EuclideanSpace ℝ (Fin 2)), gCov0 n u⟫_ℝ = 1 :=
            fun u ↦ by simp
          simp_rw [he1]
          rw [show gErodDom n = gIcc 0 (2 * ((n : ℝ) + 1)) from rfl,
            gSetIntegral_const_Icc 0 (2 * ((n : ℝ) + 1)) 1 (by positivity)]
          ring
        rw [hsum0, hint0, zero_sub]
        simp
      have hint_lb : ((n : ℝ) + 1) * (Real.exp (β 0) + Real.exp (β 1)) =
          ∫ u in gErodDom n, expIntensity (gCov0 n) β u := by
        have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
        have hn2 : (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
        have hi1 : IntegrableOn (expIntensity (gCov0 n) β) (gIco 0 ((n : ℝ) + 1)) volume := by
          have := gIsFiniteMeasure_restrict (gIsBounded_Ico 0 ((n : ℝ) + 1))
          refine Integrable.of_bound
            (measurable_expIntensity (gMeasurable_cov0 n) β).aestronglyMeasurable
            (Real.exp ‖β‖) (Eventually.of_forall fun u ↦ ?_)
          rw [Real.norm_of_nonneg (expIntensity_nonneg _ _ _), expIntensity_apply]
          exact Real.exp_le_exp.mpr ((real_inner_le_norm β (gCov0 n u)).trans_eq
            (by rw [gNorm_cov0, mul_one]))
        have hi2 : IntegrableOn (expIntensity (gCov0 n) β)
            (gIcc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1))) volume := by
          have := gIsFiniteMeasure_restrict (gIsBounded_Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)))
          refine Integrable.of_bound
            (measurable_expIntensity (gMeasurable_cov0 n) β).aestronglyMeasurable
            (Real.exp ‖β‖) (Eventually.of_forall fun u ↦ ?_)
          rw [Real.norm_of_nonneg (expIntensity_nonneg _ _ _), expIntensity_apply]
          exact Real.exp_le_exp.mpr ((real_inner_le_norm β (gCov0 n u)).trans_eq
            (by rw [gNorm_cov0, mul_one]))
        rw [show gErodDom n = gIcc 0 (2 * ((n : ℝ) + 1)) from rfl,
          gSetIntegral_Icc_split 0 ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)) hn1 hn2 hi1 hi2]
        have hl : ∫ u in gIco 0 ((n : ℝ) + 1), expIntensity (gCov0 n) β u =
            ∫ _ in gIco 0 ((n : ℝ) + 1), Real.exp (β 0) :=
          setIntegral_congr_fun (gMeasurableSet_Ico 0 _) fun u hu ↦ by
            simp [expIntensity_apply, gCov0, gCov, hu.2, EuclideanSpace.inner_eq_star_dotProduct,
              dotProduct, Fin.sum_univ_two]
        have hr : ∫ u in gIcc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)), expIntensity (gCov0 n) β u =
            ∫ _ in gIcc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)), Real.exp (β 1) :=
          setIntegral_congr_fun (gMeasurableSet_Icc _ _) fun u hu ↦ by
            have hnot : ¬ (u 0 < (n : ℝ) + 1) := not_lt.mpr hu.1
            simp [expIntensity_apply, gCov0, gCov, hnot, EuclideanSpace.inner_eq_star_dotProduct,
              dotProduct, Fin.sum_univ_two]
        rw [hl, hr, gSetIntegral_const_Ico 0 _ _ hn1, gSetIntegral_const_Icc _ _ _ hn2]
        ring
      have hsum_ub : (∑' u : ↑(ω.pts ∩ gErodDom n), ⟪β, gCov0 n u.1⟫_ℝ) ≤
          N0 * max (β 0) 0 + N1 * max (β 1) 0 := by
        have : Fintype ↑(ω.pts ∩ gErodDom n) := (ω.finite_inter hDb_n).fintype
        rw [tsum_fintype]
        have hpt : ∀ u : ↑(ω.pts ∩ gErodDom n), ⟪β, gCov0 n u.1⟫_ℝ ≤
            (if u.1 0 < (n : ℝ) + 1 then max (β 0) 0 else max (β 1) 0) := fun u ↦ by
          dsimp only [gCov0, gCov]
          split_ifs
          · have hin : ⟪β, WithLp.toLp 2 ![1, 0]⟫_ℝ = β 0 := by
              simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
            rw [hin]; exact le_max_left _ _
          · have hin : ⟪β, WithLp.toLp 2 ![0, 1]⟫_ℝ = β 1 := by
              simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
            rw [hin]; exact le_max_left _ _
        have h1 := Finset.sum_le_sum (s := Finset.univ) fun u _ ↦ hpt u
        have hf0 := (ω.finite_inter (gIsBounded_Ico 0 ((n : ℝ) + 1))).fintype
        have hf1 := (ω.finite_inter (gIsBounded_Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)))).fintype
        have hs0 : (ω.pts ∩ gIco 0 ((n : ℝ) + 1)).ncard =
            Finset.card (Finset.univ.filter fun u : ↑(ω.pts ∩ gErodDom n) ↦
              u.1 0 < (n : ℝ) + 1) := by
          rw [Set.ncard_def, ← Set.coe_fintypeCard, ENat.toNat_natCast]
          refine Finset.card_bij
            (fun x _ ↦ ⟨x.1, ⟨x.2.1, x.2.2.1, x.2.2.2.le.trans (by linarith)⟩⟩) ?_ ?_ ?_
          · intro x _; simp [x.2.2.2]
          · intro x₁ _ x₂ _ h
            exact Subtype.ext (congrArg (Subtype.val : ↑(ω.pts ∩ gErodDom n) → _) h)
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact ⟨⟨u.1, u.2.1, u.2.2.1, hu⟩, Finset.mem_univ _, rfl⟩
        have hs1 : (ω.pts ∩ gIcc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1))).ncard =
            Finset.card (Finset.univ.filter fun u : ↑(ω.pts ∩ gErodDom n) ↦
              ¬ u.1 0 < (n : ℝ) + 1) := by
          rw [Set.ncard_def, ← Set.coe_fintypeCard, ENat.toNat_natCast]
          refine Finset.card_bij
            (fun x _ ↦ ⟨x.1, ⟨x.2.1, by linarith [x.2.2.1], x.2.2.2⟩⟩) ?_ ?_ ?_
          · intro x _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            exact x.2.2.1
          · intro x₁ _ x₂ _ h
            exact Subtype.ext (congrArg (Subtype.val : ↑(ω.pts ∩ gErodDom n) → _) h)
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hu
            exact ⟨⟨u.1, u.2.1, hu, u.2.2.2⟩, Finset.mem_univ _, rfl⟩
        have hsplit : (∑ u : ↑(ω.pts ∩ gErodDom n),
            if u.1 0 < (n : ℝ) + 1 then max (β 0) 0 else max (β 1) 0) =
            N0 * max (β 0) 0 + N1 * max (β 1) 0 := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          dsimp only [N0, N1]; rw [hs0, hs1]
        exact h1.trans_eq hsplit
      have hpiece (c : ℝ) (hcC : c ≤ C₀) (x : ℝ) :
          (gMu n)⁻¹ * (c * max x 0 - ((n : ℝ) + 1) * Real.exp x) ≤
            (gMu n)⁻¹ * (C₀ * max x 0 - 1 * Real.exp x) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h1 : c * max x 0 ≤ C₀ * max x 0 := mul_le_mul_of_nonneg_right hcC (le_max_right _ _)
        have h2 : 1 * Real.exp x ≤ ((n : ℝ) + 1) * Real.exp x :=
          mul_le_mul_of_nonneg_right hn1 (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (gMu_pos n).le)
      have hQβ : Q n ω β ≤ (gMu n)⁻¹ * (C₀ * max (β 0) 0 - Real.exp (β 0)) +
          (gMu n)⁻¹ * (C₀ * max (β 1) 0 - Real.exp (β 1)) -
          mτ * (|β 0| + |β 1|) := by
        rw [hQeq]
        simp only [penalizedPoissonObj_apply, poissonLogLik_apply, intExp_def,
          ← expIntensity_apply]
        rw [← hint_lb]
        have hpen_lb : mτ * (|β 0| + |β 1|) ≤ weightedL1Penalty (τseq n) β := by
          rw [weightedL1Penalty_apply, Fin.sum_univ_two, mul_add]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
        have h1 := hpiece N0 (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
          (le_max_left _ _)) (β 0)
        have h2 := hpiece N1 (le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
          (le_max_left _ _)) (β 1)
        have hsum' : (gMu n)⁻¹ * ((∑' u : ↑(ω.pts ∩ gErodDom n), ⟪β, gCov0 n u.1⟫_ℝ) -
            ((n : ℝ) + 1) * (Real.exp (β 0) + Real.exp (β 1))) ≤
            (gMu n)⁻¹ * (N0 * max (β 0) 0 - ((n : ℝ) + 1) * Real.exp (β 0)) +
            (gMu n)⁻¹ * (N1 * max (β 1) 0 - ((n : ℝ) + 1) * Real.exp (β 1)) := by
          have hle : (∑' u : ↑(ω.pts ∩ gErodDom n), ⟪β, gCov0 n u.1⟫_ℝ) -
              ((n : ℝ) + 1) * (Real.exp (β 0) + Real.exp (β 1)) ≤
              (N0 * max (β 0) 0 - ((n : ℝ) + 1) * Real.exp (β 0)) +
              (N1 * max (β 1) 0 - ((n : ℝ) + 1) * Real.exp (β 1)) := by linarith
          calc
            (gMu n)⁻¹ * ((∑' u : ↑(ω.pts ∩ gErodDom n), ⟪β, gCov0 n u.1⟫_ℝ) -
                ((n : ℝ) + 1) * (Real.exp (β 0) + Real.exp (β 1)))
                ≤ (gMu n)⁻¹ * ((N0 * max (β 0) 0 - ((n : ℝ) + 1) * Real.exp (β 0)) +
                    (N1 * max (β 1) 0 - ((n : ℝ) + 1) * Real.exp (β 1))) :=
                  mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (gMu_pos n).le)
            _ = _ := mul_add _ _ _
        simpa only [one_mul] using sub_le_sub (hsum'.trans (add_le_add h1 h2)) hpen_lb
      have h_global_ub (x : ℝ) : C₀ * max x 0 - Real.exp x ≤ C₀ * max (Real.log C₀) 0 := by
        by_cases hx : x ≤ 0
        · rw [max_eq_right hx, mul_zero, zero_sub]
          exact (neg_nonpos.mpr (Real.exp_pos x).le).trans
            (mul_nonneg hC0_pos.le (le_max_right _ _))
        · push Not at hx
          rw [max_eq_left hx.le]
          have hexp : Real.exp (x - Real.log C₀) ≥ x - Real.log C₀ + 1 := by
            linarith [Real.add_one_le_exp (x - Real.log C₀)]
          have hexp2 : Real.exp x ≥ C₀ * (x - Real.log C₀ + 1) := by
            have heq : Real.exp x = C₀ * Real.exp (x - Real.log C₀) := by
              rw [Real.exp_sub, Real.exp_log hC0_pos, mul_div_cancel₀ _ hC0_pos.ne']
            rw [heq]; exact mul_le_mul_of_nonneg_left hexp hC0_pos.le
          have hlog : Real.log C₀ ≤ max (Real.log C₀) 0 := le_max_left _ _
          nlinarith
      have hQ0_bound : Q n ω β ≤ 2 * (gMu n)⁻¹ * (C₀ * max (Real.log C₀) 0) -
          mτ * (|β 0| + |β 1|) := by
        have h0 := mul_le_mul_of_nonneg_left (h_global_ub (β 0)) (inv_nonneg.mpr (gMu_pos n).le)
        have h1 := mul_le_mul_of_nonneg_left (h_global_ub (β 1)) (inv_nonneg.mpr (gMu_pos n).le)
        linarith
      have hsum_abs_ge : R / Real.sqrt 2 ≤ |β 0| + |β 1| := by
        rcases hmax_abs with h0 | h1
        · linarith [abs_nonneg (β 1)]
        · linarith [abs_nonneg (β 0)]
      have hmτ_mul : mτ * (R / Real.sqrt 2) >
          2 * (gMu n)⁻¹ * (C₀ * max (Real.log C₀) 0 + ((n : ℝ) + 1)) := by
        rw [hR_div, mul_add, mul_div_cancel₀ _ hmτ_pos.ne']; linarith
      have hmτ_le : mτ * (R / Real.sqrt 2) ≤ mτ * (|β 0| + |β 1|) :=
        mul_le_mul_of_nonneg_left hsum_abs_ge hmτ_pos.le
      have hQlt : Q n ω β < -(gMu n)⁻¹ * (2 * ((n : ℝ) + 1)) := by linarith
      linarith [hQ0]
    dsimp only [β_hat]
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  refine ⟨gMeas, hProb, gObsDom, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 1, gCov, fun _ ↦ gBeta0,
    Hseq, gMu, fun n _ ↦ τseq n, β_hat, ?_, ?_, hall_max, ?_⟩
  · intro n
    have := gIsLocallyFinite_withDensity n
    have := gNullSingleton_withDensity n
    have hlsfr : SatisfiesLSFR (expCondIntensity (gCov n) gBeta0) 1 (Real.exp 1) := by
      refine satisfiesLSFR_iff.mpr
        ⟨hasFiniteRange_iff.mpr fun _ _ ↦ rfl, isLocallyStable_iff.mpr fun u _ ↦ ?_⟩
      change gIntens n u ≤ Real.exp 1
      exact gIntens_le_exp_one n u
    have hpap : HasPapangelouIntensity (gMeas n) 1
        (fun v ω ↦ ENNReal.ofReal (expCondIntensity (gCov n) gBeta0 (v 0) ω)) := by
      have hp := hasPapangelouIntensity_poissonConfigMeasure
        (gLocallyIntegrable_intens n) (gMeasurable_intens n) 1
      have heq : (fun (u : Fin 1 → EuclideanSpace ℝ (Fin 1))
          (_ : PointConfig (EuclideanSpace ℝ (Fin 1))) ↦
          ∏ i : Fin 1, ENNReal.ofReal (gIntens n (u i))) =
          fun v ω ↦ ENNReal.ofReal (expCondIntensity (gCov n) gBeta0 (v 0) ω) := by
        ext v ω
        simp [gIntens, gCov0, gCov, expIntensity_apply, expCondIntensity_apply]
      rwa [heq] at hp
    have hmu : gMu n = ∫ u in erodedDomain (gObsDom n) 1,
        ∫ _, expCondIntensity (gCov n) gBeta0 u PointConfig.empty ∂(gMeas n) := by
      rw [erodedDomain_gObsDom]
      have hcongr : ∀ u, (∫ _, expCondIntensity (gCov n) gBeta0 u PointConfig.empty ∂(gMeas n)) =
          gIntens n u := fun u ↦ by
        rw [integral_const, probReal_univ, one_smul]
        rfl
      simp_rw [hcongr, gIntegral_intens_erod]
    exact ⟨rfl, rfl, hlsfr, hpap, hmu⟩
  · refine Eventually.of_forall fun n j hj ↦ ?_
    dsimp only at hj
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    simp [gBeta0]
  · have hWb : ∀ᶠ n in atTop, IsBounded (erodedDomain (gObsDom n) 1) :=
      Eventually.of_forall fun n ↦ by
        rw [erodedDomain_gObsDom]; exact gIsBounded_Icc 0 (2 * ((n : ℝ) + 1))
    have hWm : ∀ᶠ n in atTop, MeasurableSet (erodedDomain (gObsDom n) 1) :=
      Eventually.of_forall fun n ↦ by
        rw [erodedDomain_gObsDom]; exact gMeasurableSet_Icc 0 (2 * ((n : ℝ) + 1))
    have hz_m : ∀ᶠ n in atTop, ∀ ω, Measurable fun u ↦ gCov n u ω :=
      Eventually.of_forall fun n _ ↦ gMeasurable_cov0 n
    have hz_b : ∀ᶠ n in atTop, ∀ ω, ∃ B : ℝ, 0 ≤ B ∧
        ∀ u ∈ erodedDomain (gObsDom n) 1, ‖gCov n u ω‖ ≤ B :=
      Eventually.of_forall fun n _ ↦ ⟨1, zero_le_one, fun u _ ↦ (gNorm_cov0 n u).le⟩
    have hs_le : ∀ᶠ (_ : ℕ) in atTop, (1 : ℕ) ≤ 2 := Eventually.of_forall fun _ ↦ by norm_num
    have hzero : ∀ᶠ (_ : ℕ) in atTop, ∀ j : Fin 2, j.1 < 2 - 1 → gBeta0 j = 0 :=
      Eventually.of_forall fun _ j hj ↦ by
        have : j = 0 := Fin.ext (by omega)
        subst this; simp [gBeta0]
    have hτ_nn : ∀ᶠ n in atTop, ∀ _ : PointConfig (EuclideanSpace ℝ (Fin 1)), ∀ j : Fin 2,
        0 ≤ τseq n j :=
      Eventually.of_forall fun n _ j ↦ by
        dsimp only [τseq]; split_ifs <;> exact Real.rpow_nonneg (gMu_pos n).le _
    have hC3 : IsBigOInProb gMeas
        (fun n ω ↦ pseudoScore (gObsDom n) 1 (gCov n) gBeta0 ω)
        (fun n ↦ Real.sqrt ((2 : ℕ) * gMu n)) := by
      have hsq : ∀ n,
          Integrable (fun ω ↦ ‖pseudoScore (gObsDom n) 1 (gCov n) gBeta0 ω‖ ^ 2) (gMeas n) ∧
            ∫ ω, ‖pseudoScore (gObsDom n) 1 (gCov n) gBeta0 ω‖ ^ 2 ∂(gMeas n) ≤
              1 * Real.sqrt ((2 : ℕ) * gMu n) ^ 2 := by
        intro n
        have hscore_eq : ∀ ω, pseudoScore (gObsDom n) 1 (gCov n) gBeta0 ω =
            poissonScore (gErodDom n) (gCov0 n) gBeta0 ω := fun ω ↦ by
          rw [pseudoScore_apply, erodedDomain_gObsDom]
          simp only [poissonScore_apply, gCov0, gCov]
        simp_rw [hscore_eq]
        let Λ : Measure (EuclideanSpace ℝ (Fin 1)) :=
          (volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
            fun u ↦ ENNReal.ofReal (gIntens n u)
        have := gIsLocallyFinite_withDensity n
        have := gNullSingleton_withDensity n
        have hprm : IsPoissonRandomMeasure (gMeas n) PointConfig.toMeasure Λ := by
          simpa [gMeas, one_smul] using isPoissonRandomMeasure_toMeasure_poissonConfigMeasure 1 Λ
        have hDb : Bornology.IsBounded (gErodDom n) := gIsBounded_Icc 0 (2 * ((n : ℝ) + 1))
        have hDm : MeasurableSet (gErodDom n) := gMeasurableSet_Icc 0 (2 * ((n : ℝ) + 1))
        have : IsFiniteMeasure (volume.restrict (gErodDom n)) := gIsFiniteMeasure_restrict hDb
        have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 1))) (gErodDom n) < ∞ := by
          have hlt : (volume.restrict (gErodDom n)) univ < ∞ := measure_lt_top _ univ
          simpa [Measure.restrict_apply_univ] using hlt
        let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
          fun k u ↦ (gErodDom n).indicator (fun x ↦ gCov0 n x k) u
        have hf_m (k : Fin 2) : Measurable (f k) :=
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) k).measurable.comp
            (gMeasurable_cov0 n)).indicator hDm
        have hf_le (k : Fin 2) (u : EuclideanSpace ℝ (Fin 1)) : |f k u| ≤ 1 := by
          by_cases hu : u ∈ gErodDom n
          · simp only [f, indicator_of_mem hu]
            exact (show |gCov0 n u k| ≤ ‖gCov0 n u‖ by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gCov0 n u) k).trans_eq
              (gNorm_cov0 n u)
          · simp [f, hu]
        have hf_int (k : Fin 2) : Integrable (f k) Λ := by
          refine ⟨(hf_m k).aestronglyMeasurable, ?_⟩
          rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul _
            (gMeasurable_intens n).ennreal_ofReal (hf_m k).eNorm]
          refine (lintegral_mono
            (g := (gErodDom n).indicator fun _ ↦ ENNReal.ofReal (Real.exp 1))
            fun u ↦ ?_).trans_lt ?_
          · by_cases hu : u ∈ gErodDom n
            · have hnn : 0 ≤ gIntens n u := expIntensity_nonneg _ _ u
              have hfk : |(gCov0 n u).ofLp k| ≤ 1 := by
                simpa [f, indicator_of_mem hu] using hf_le k u
              simp only [Pi.mul_apply, f, indicator_of_mem hu, Real.eNorm_eq_ofReal_abs]
              rw [← ENNReal.ofReal_mul hnn]
              exact ENNReal.ofReal_le_ofReal
                ((mul_le_of_le_one_right hnn hfk).trans (gIntens_le_exp_one n u))
            · simp [f, hu]
          · rw [lintegral_indicator hDm, setLIntegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol
        have hf2_int (k : Fin 2) : Integrable (fun u ↦ f k u ^ 2) Λ := by
          refine ⟨((hf_m k).pow_const 2).aestronglyMeasurable, ?_⟩
          rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul _
            (gMeasurable_intens n).ennreal_ofReal ((hf_m k).pow_const 2).eNorm]
          refine (lintegral_mono
            (g := (gErodDom n).indicator fun _ ↦ ENNReal.ofReal (Real.exp 1))
            fun u ↦ ?_).trans_lt ?_
          · by_cases hu : u ∈ gErodDom n
            · have hnn : 0 ≤ gIntens n u := expIntensity_nonneg _ _ u
              have hsqk : (gCov0 n u).ofLp k ^ 2 ≤ 1 := by
                have hfk : |(gCov0 n u).ofLp k| ≤ 1 := by
                  simpa [f, indicator_of_mem hu] using hf_le k u
                rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hfk
              simp only [Pi.mul_apply, f, indicator_of_mem hu, Real.eNorm_eq_ofReal_abs,
                abs_of_nonneg (sq_nonneg ((gCov0 n u).ofLp k))]
              rw [← ENNReal.ofReal_mul hnn]
              exact ENNReal.ofReal_le_ofReal
                ((mul_le_of_le_one_right hnn hsqk).trans (gIntens_le_exp_one n u))
            · simp [f, hu]
          · rw [lintegral_indicator hDm, setLIntegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol
        have hscore_k (k : Fin 2) (ω : PointConfig (EuclideanSpace ℝ (Fin 1))) :
            poissonScore (gErodDom n) (gCov0 n) gBeta0 ω k =
              (∫ x, f k x ∂ω.toMeasure) - ∫ x, f k x ∂Λ := by
          have hω_fin : ω.toMeasure (gErodDom n) < ∞ := by
            rw [ω.toMeasure_apply hDm]
            exact ENat.toENNReal_lt_top.mpr (encard_lt_top_iff.mpr (ω.finite_inter hDb))
          have hω_int : Integrable (f k) ω.toMeasure := by
            refine ⟨(hf_m k).aestronglyMeasurable, ?_⟩
            refine (lintegral_mono
              (g := (gErodDom n).indicator fun _ ↦ (1 : ℝ≥0∞))
              fun u ↦ ?_).trans_lt ?_
            · by_cases hu : u ∈ gErodDom n
              · simp only [indicator_of_mem hu, Real.eNorm_eq_ofReal_abs]
                exact ENNReal.ofReal_le_one.mpr (hf_le k u)
              · simp [f, hu]
            · rw [lintegral_indicator hDm, setLIntegral_const, one_mul]; exact hω_fin
          have hto := ω.integral_toMeasure (hf_m k) hω_int
          have htsum_eq : ∑' x : ω.pts, f k x.1 = ∑' u : ↑(ω.pts ∩ gErodDom n), gCov0 n u.1 k := by
            have heq_f : (fun x : ω.pts ↦ f k x.1) =
                {x : ω.pts | x.1 ∈ gErodDom n}.indicator (fun x : ω.pts ↦ gCov0 n x.1 k) := by
              ext x; by_cases hx : x.1 ∈ gErodDom n <;> simp [f, hx]
            rw [heq_f, ← tsum_subtype {x : ω.pts | x.1 ∈ gErodDom n}
              (fun x : ω.pts ↦ gCov0 n x.1 k)]
            let e : {x : ω.pts | x.1 ∈ gErodDom n} ≃ ↑(ω.pts ∩ gErodDom n) :=
              { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
                invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
            exact e.tsum_eq (fun u : ↑(ω.pts ∩ gErodDom n) ↦ gCov0 n u.1 k)
          have hΛ_eq : ∫ x, f k x ∂Λ =
              ∫ u in gErodDom n, Real.exp ⟪gBeta0, gCov0 n u⟫_ℝ * gCov0 n u k := by
            rw [integral_withDensity_eq_integral_toReal_smul (gMeasurable_intens n).ennreal_ofReal
              (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
            have heq : (fun u ↦ (ENNReal.ofReal (gIntens n u)).toReal • f k u) =
                (gErodDom n).indicator (fun u ↦ Real.exp ⟪gBeta0, gCov0 n u⟫_ℝ * gCov0 n u k) := by
              ext u; by_cases hu : u ∈ gErodDom n
              · simp [f, hu, gIntens, expIntensity_apply, ENNReal.toReal_ofReal (Real.exp_pos _).le]
              · simp [f, hu]
            rw [heq, integral_indicator hDm]
          have hsum_k : (∑' u : ↑(ω.pts ∩ gErodDom n), gCov0 n u.1) k =
              ∑' u : ↑(ω.pts ∩ gErodDom n), gCov0 n u.1 k := by
            have : Fintype ↑(ω.pts ∩ gErodDom n) := (ω.finite_inter hDb).fintype
            let pk : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) k
            rw [tsum_fintype, tsum_fintype]
            simpa only [pk, PiLp.proj_apply] using
              map_sum pk (fun b : ↑(ω.pts ∩ gErodDom n) ↦ gCov0 n b.1) Finset.univ
          have hsmul_k : (∫ u in gErodDom n, Real.exp ⟪gBeta0, gCov0 n u⟫_ℝ • gCov0 n u) k =
              ∫ u in gErodDom n, Real.exp ⟪gBeta0, gCov0 n u⟫_ℝ * gCov0 n u k := by
            have hint_smul : Integrable (fun u ↦ Real.exp ⟪gBeta0, gCov0 n u⟫_ℝ • gCov0 n u)
                (volume.restrict (gErodDom n)) := by
              refine Integrable.of_bound
                ((Real.continuous_exp.measurable.comp
                  ((continuous_const.inner continuous_id).measurable.comp
                    (gMeasurable_cov0 n))).aestronglyMeasurable.smul
                  (gMeasurable_cov0 n).aestronglyMeasurable)
                (Real.exp 1) (Eventually.of_forall fun u ↦ ?_)
              rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, gNorm_cov0, mul_one]
              exact gIntens_le_exp_one n u
            let pk : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) k
            have hpk := pk.integral_comp_comm hint_smul
            simp only [pk, PiLp.proj_apply] at hpk
            rw [← hpk]
            exact setIntegral_congr_fun hDm fun u _ ↦ by rw [PiLp.smul_apply, smul_eq_mul]
          rw [poissonScore_apply, PiLp.sub_apply, hsum_k, hsmul_k, hto, htsum_eq, hΛ_eq]
        have hi (k : Fin 2) :
            Integrable (fun ω ↦ (poissonScore (gErodDom n) (gCov0 n) gBeta0 ω k) ^ 2)
              (gMeas n) := by
          simpa only [hscore_k k, sq] using hprm.integrable_sub_mul_sub
            (hf_m k) (hf_m k) (hf_int k) (hf_int k) (hf2_int k) (hf2_int k)
        have hnorm_eq : (fun ω ↦ ‖poissonScore (gErodDom n) (gCov0 n) gBeta0 ω‖ ^ 2) =
            fun ω ↦ (poissonScore (gErodDom n) (gCov0 n) gBeta0 ω 0) ^ 2 +
              (poissonScore (gErodDom n) (gCov0 n) gBeta0 ω 1) ^ 2 := by
          ext ω
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
          simp only [Real.norm_eq_abs, sq_abs]
        refine ⟨?_, ?_⟩
        · rw [hnorm_eq]; exact (hi 0).add (hi 1)
        · rw [hnorm_eq, integral_add (hi 0) (hi 1)]
          have hm (k : Fin 2) :
              (∫ ω, (poissonScore (gErodDom n) (gCov0 n) gBeta0 ω k) ^ 2 ∂(gMeas n)) =
                ∫ x, f k x ^ 2 ∂Λ := by
            simp_rw [hscore_k k, sq]
            exact hprm.integral_sub_mul_sub
              (hf_m k) (hf_m k) (hf_int k) (hf_int k) (hf2_int k) (hf2_int k)
          rw [hm 0, hm 1, ← integral_add (hf2_int 0) (hf2_int 1)]
          have hsum_sq : (fun u ↦ f 0 u ^ 2 + f 1 u ^ 2) =
              (gErodDom n).indicator (fun _ ↦ (1 : ℝ)) := by
            ext u; by_cases hu : u ∈ gErodDom n
            · simp only [f, indicator_of_mem hu, gCov0, gCov]
              split_ifs <;> norm_num
            · simp [f, hu]
          rw [hsum_sq, integral_withDensity_eq_integral_toReal_smul
            (gMeasurable_intens n).ennreal_ofReal
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
          have heq2 : (fun u ↦ (ENNReal.ofReal (gIntens n u)).toReal •
              (gErodDom n).indicator (fun _ ↦ (1 : ℝ)) u) =
              (gErodDom n).indicator (gIntens n) := by
            ext u; by_cases hu : u ∈ gErodDom n
            · simp only [hu, indicator_of_mem, smul_eq_mul, mul_one]
              exact ENNReal.toReal_ofReal (expIntensity_nonneg _ _ u)
            · simp [hu]
          rw [heq2, integral_indicator hDm, gIntegral_intens_erod, one_mul,
            Real.sq_sqrt (mul_nonneg (by norm_num) (gMu_pos n).le)]
          have : (0 : ℝ) ≤ gMu n := (gMu_pos n).le
          have h2 : ((2 : ℕ) : ℝ) = 2 := rfl
          rw [h2]
          linarith
      exact isBigOInProb_of_integral_norm_sq_le
        (Eventually.of_forall fun n ↦ Real.sqrt_pos.mpr (mul_pos (by norm_num) (gMu_pos n)))
        (Eventually.of_forall fun n ↦ (hsq n).1)
        ⟨1, zero_le_one, Eventually.of_forall fun n ↦ (hsq n).2⟩
    have hH_eq : ∀ n ω, pseudoHessianSample (gObsDom n) 1 (gCov n) gBeta0 ω =
        poissonHessian (gErodDom n) (gCov0 n) gBeta0 := fun n ω ↦ by
      simp only [pseudoHessianSample_def, poissonHessian_def, erodedDomain_gObsDom,
        expCondIntensity_apply]; rfl
    have hC4_coercive : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n in atTop,
        ∀ ϕ : EuclideanSpace ℝ (Fin 2), ‖ϕ‖ = 1 →
          α ≤ (gMu n)⁻¹ * (ϕ.ofLp ⬝ᵥ (Hseq n).mulVec ϕ.ofLp) := by
      refine ⟨(1 + Real.exp 1)⁻¹, by positivity, Eventually.of_forall fun n ϕ hϕ ↦ ?_⟩
      dsimp only [Hseq]
      rw [hH_eq n PointConfig.empty]
      change (1 + Real.exp 1)⁻¹ ≤ (gMu n)⁻¹ *
        (ϕ.ofLp ⬝ᵥ (poissonHessian (gIcc 0 (2 * ((n : ℝ) + 1))) (gCov0 n) gBeta0).mulVec ϕ.ofLp)
      rw [quadForm_poissonHessian_eq (gIsBounded_Icc 0 (2 * ((n : ℝ) + 1)))
        (gMeasurableSet_Icc 0 (2 * ((n : ℝ) + 1))) (gMeasurable_cov0 n)
        ⟨1, zero_le_one, fun u _ ↦ (gNorm_cov0 n u).le⟩ gBeta0 ϕ]
      have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      have hn2 : (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
      let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
        fun u ↦ ⟪ϕ, gCov0 n u⟫_ℝ ^ 2 * expIntensity (gCov0 n) gBeta0 u
      have hf_m : Measurable f :=
        (((continuous_const.inner continuous_id).measurable.comp
          (gMeasurable_cov0 n)).pow_const 2).mul (gMeasurable_intens n)
      have hf_bdd : ∀ u, ‖f u‖ ≤ ‖ϕ‖ ^ 2 * Real.exp 1 := fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (expIntensity_nonneg _ _ _))]
        have h1 : ⟪ϕ, gCov0 n u⟫_ℝ ^ 2 ≤ ‖ϕ‖ ^ 2 := by
          have hc := (abs_real_inner_le_norm ϕ (gCov0 n u)).trans_eq (by rw [gNorm_cov0, mul_one])
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
        exact mul_le_mul h1 (gIntens_le_exp_one n u) (expIntensity_nonneg _ _ _) (sq_nonneg _)
      have hi1 : IntegrableOn f (gIco 0 ((n : ℝ) + 1)) volume := by
        have := gIsFiniteMeasure_restrict (gIsBounded_Ico 0 ((n : ℝ) + 1))
        exact Integrable.of_bound hf_m.aestronglyMeasurable _ (Eventually.of_forall hf_bdd)
      have hi2 : IntegrableOn f (gIcc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1))) volume := by
        have := gIsFiniteMeasure_restrict (gIsBounded_Icc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)))
        exact Integrable.of_bound hf_m.aestronglyMeasurable _ (Eventually.of_forall hf_bdd)
      rw [gSetIntegral_Icc_split 0 ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)) hn1 hn2 hi1 hi2]
      have hl : ∫ u in gIco 0 ((n : ℝ) + 1), f u = ∫ _ in gIco 0 ((n : ℝ) + 1), (ϕ 0) ^ 2 :=
        setIntegral_congr_fun (gMeasurableSet_Ico 0 _) fun u hu ↦ by
          simp only [f, gCov0, gCov, hu.2, ↓reduceIte, expIntensity_apply, gBeta0,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          norm_num
      have hr : ∫ u in gIcc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)), f u =
          ∫ _ in gIcc ((n : ℝ) + 1) (2 * ((n : ℝ) + 1)), Real.exp 1 * (ϕ 1) ^ 2 :=
        setIntegral_congr_fun (gMeasurableSet_Icc _ _) fun u hu ↦ by
          have hnot : ¬ (u 0 < (n : ℝ) + 1) := not_lt.mpr hu.1
          simp only [f, gCov0, gCov, hnot, ↓reduceIte, expIntensity_apply, gBeta0,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          norm_num; ring
      rw [hl, hr, gSetIntegral_const_Ico 0 _ _ hn1, gSetIntegral_const_Icc _ _ _ hn2]
      have hnorm_sq : (ϕ 0) ^ 2 + (ϕ 1) ^ 2 = 1 := by
        have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hϕ
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity), one_pow] at hsq
        simpa only [Real.norm_eq_abs, sq_abs] using hsq
      have heq : (gMu n)⁻¹ * (((n : ℝ) + 1 - 0) * (ϕ 0) ^ 2 +
          (2 * ((n : ℝ) + 1) - ((n : ℝ) + 1)) * (Real.exp 1 * (ϕ 1) ^ 2)) =
          (1 + Real.exp 1)⁻¹ * ((ϕ 0) ^ 2 + Real.exp 1 * (ϕ 1) ^ 2) := by
        dsimp only [gMu]
        have hn : (n : ℝ) + 1 ≠ 0 := by positivity
        have he : 1 + Real.exp 1 ≠ 0 := by positivity
        field_simp; ring
      rw [heq]
      have h1_le : (1 : ℝ) ≤ (ϕ 0) ^ 2 + Real.exp 1 * (ϕ 1) ^ 2 := by
        nlinarith [Real.one_le_exp zero_le_one, sq_nonneg (ϕ 1)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1_le
        (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 + Real.exp 1))
    have hC4_fluct : IsLittleOInProb gMeas
        (fun n ω ↦ symmQuadSup (pseudoHessianSample (gObsDom n) 1 (gCov n) gBeta0 ω - Hseq n))
        gMu := by
      have hzero_fn : (fun n ω ↦ symmQuadSup
          (pseudoHessianSample (gObsDom n) 1 (gCov n) gBeta0 ω - Hseq n)) = fun _ _ ↦ 0 := by
        ext n ω; dsimp only [Hseq]
        rw [hH_eq n ω, hH_eq n PointConfig.empty, sub_self, symmQuadSup_zero]
      rw [hzero_fn]
      exact isLittleOInProb_of_tendsto_zero gMeas
        (by simp) (Eventually.of_forall gMu_pos)
    have hC5 : Tendsto (fun n ↦ ((2 : ℕ) : ℝ) ^ 4 / gMu n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_gMu
    have hC6_cubic : ∀ K : ℝ, 0 < K → IsBigOInProb gMeas
        (fun n ω ↦ cubicIntSup (erodedDomain (gObsDom n) 1) (fun u ↦ gCov n u ω) gBeta0
          (K * Real.sqrt ((2 : ℕ) / gMu n)))
        (fun n ↦ ((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * gMu n) := by
      intro K hK
      have h_rad_ev : ∀ᶠ n in atTop, K * Real.sqrt ((2 : ℝ) / gMu n) ≤ 1 := by
        have ht : Tendsto (fun n ↦ K * Real.sqrt ((2 : ℝ) / gMu n)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n ↦ (2 : ℝ) / gMu n) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_gMu
          have hs := (Real.continuous_sqrt.tendsto 0).comp h0
          rw [Real.sqrt_zero] at hs; simpa using hs.const_mul K
        exact ht.eventually (Iic_mem_nhds zero_lt_one)
      have hcov_eq : ∀ n ω, (fun u ↦ gCov n u ω) = gCov0 n := fun _ _ ↦ rfl
      simp_rw [hcov_eq]
      refine isBigOInProb_of_deterministic gMeas ⟨Real.exp 1, Real.exp_pos 1, ?_⟩
      filter_upwards [h_rad_ev] with n hn
      have hr0 : 0 ≤ K * Real.sqrt ((2 : ℕ) / gMu n) := mul_nonneg hK.le (Real.sqrt_nonneg _)
      have h_sup : cubicIntSup (erodedDomain (gObsDom n) 1) (gCov0 n) gBeta0
          (K * Real.sqrt ((2 : ℕ) / gMu n)) ≤ Real.exp 1 * gMu n := by
        rw [erodedDomain_gObsDom]
        refine csSup_le ⟨_, ⟨gBeta0, Metric.mem_closedBall_self hr0, rfl⟩⟩ ?_
        rintro _ ⟨β, hβ, rfl⟩
        have hdist : ‖β - gBeta0‖ ≤ 1 :=
          (Metric.mem_closedBall.mp hβ).trans (by norm_num at hn ⊢; exact hn)
        have hle_exp (u : EuclideanSpace ℝ (Fin 1)) :
            ‖gCov0 n u‖ ^ 3 * expIntensity (gCov0 n) β u ≤ Real.exp 1 * gIntens n u := by
          rw [gNorm_cov0, one_pow, one_mul, expIntensity_apply, gIntens, expIntensity_apply]
          have hdiff : ⟪β, gCov0 n u⟫_ℝ - ⟪gBeta0, gCov0 n u⟫_ℝ ≤ 1 := by
            rw [← inner_sub_left]
            exact (real_inner_le_norm _ _).trans (by rw [gNorm_cov0, mul_one]; exact hdist)
          calc
            Real.exp ⟪β, gCov0 n u⟫_ℝ
                = Real.exp (⟪β, gCov0 n u⟫_ℝ - ⟪gBeta0, gCov0 n u⟫_ℝ + ⟪gBeta0, gCov0 n u⟫_ℝ) := by
                  ring_nf
            _ = Real.exp (⟪β, gCov0 n u⟫_ℝ - ⟪gBeta0, gCov0 n u⟫_ℝ) *
                  Real.exp ⟪gBeta0, gCov0 n u⟫_ℝ := Real.exp_add _ _
            _ ≤ Real.exp 1 * Real.exp ⟪gBeta0, gCov0 n u⟫_ℝ :=
                mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdiff) (Real.exp_pos _).le
        have hint_pt : IntegrableOn (gIntens n) (gErodDom n) volume := by
          have := gIsFiniteMeasure_restrict (gIsBounded_Icc 0 (2 * ((n : ℝ) + 1)))
          rw [show gErodDom n = gIcc 0 (2 * ((n : ℝ) + 1)) from rfl]
          exact Integrable.of_bound (gMeasurable_intens n).aestronglyMeasurable (Real.exp 1)
            (Eventually.of_forall fun u ↦ by
              have hnn_i : 0 ≤ gIntens n u := expIntensity_nonneg _ _ u
              rw [Real.norm_of_nonneg hnn_i]; exact gIntens_le_exp_one n u)
        have hint_β : IntegrableOn (fun u ↦ ‖gCov0 n u‖ ^ 3 * expIntensity (gCov0 n) β u)
            (gErodDom n) volume := by
          have := gIsFiniteMeasure_restrict (gIsBounded_Icc 0 (2 * ((n : ℝ) + 1)))
          rw [show gErodDom n = gIcc 0 (2 * ((n : ℝ) + 1)) from rfl]
          refine Integrable.of_bound
            ((((continuous_norm.measurable.comp (gMeasurable_cov0 n)).pow_const 3).mul
              (measurable_expIntensity (gMeasurable_cov0 n) β)).aestronglyMeasurable)
            (Real.exp 1 * Real.exp 1) (Eventually.of_forall fun u ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) 3)
            (expIntensity_nonneg _ _ _))]
          exact (hle_exp u).trans (mul_le_mul_of_nonneg_left (gIntens_le_exp_one n u)
            (Real.exp_pos _).le)
        calc
          ∫ u in gErodDom n, ‖gCov0 n u‖ ^ 3 * expIntensity (gCov0 n) β u
              ≤ ∫ u in gErodDom n, Real.exp 1 * gIntens n u :=
                setIntegral_mono_on hint_β (hint_pt.const_mul _)
                  (gMeasurableSet_Icc 0 (2 * ((n : ℝ) + 1))) fun u _ ↦ hle_exp u
          _ = Real.exp 1 * ∫ u in gErodDom n, gIntens n u := integral_const_mul _ _
          _ = Real.exp 1 * gMu n := by rw [gIntegral_intens_erod]
      have hsqrt2 : (1 : ℝ) ≤ (2 : ℝ) * Real.sqrt 2 := by
        have : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by norm_num)
        nlinarith
      have hnn : 0 ≤ cubicIntSup (erodedDomain (gObsDom n) 1) (gCov0 n) gBeta0
          (K * Real.sqrt ((2 : ℕ) / gMu n)) := by
        rw [erodedDomain_gObsDom]
        exact cubicIntSup_nonneg (gIsBounded_Icc 0 (2 * ((n : ℝ) + 1)))
          (gMeasurableSet_Icc 0 (2 * ((n : ℝ) + 1)))
          ⟨1, zero_le_one, fun u _ ↦ (gNorm_cov0 n u).le⟩ gBeta0 hr0
      rw [abs_of_nonneg hnn]
      calc
        cubicIntSup (erodedDomain (gObsDom n) 1) (gCov0 n) gBeta0
            (K * Real.sqrt ((2 : ℕ) / gMu n)) ≤ Real.exp 1 * gMu n := h_sup
        _ ≤ Real.exp 1 * ((2 : ℝ) * Real.sqrt 2) * gMu n :=
            mul_le_mul_of_nonneg_right
              (le_mul_of_one_le_right (Real.exp_pos 1).le hsqrt2) (gMu_pos n).le
        _ = Real.exp 1 * (((2 : ℕ) : ℝ) * Real.sqrt (2 : ℕ) * gMu n) := by
            rw [Nat.cast_ofNat]; ring
    have hC6_cross : ∀ K : ℝ, 0 < K → IsBigOInProb gMeas
        (fun n ω ↦ crossIntSup (erodedDomain (gObsDom n) 1) (fun u ↦ gCov n u ω) gBeta0
          (K * Real.sqrt ((2 : ℕ) / gMu n)) 1)
        (fun n ↦ Real.sqrt (2 : ℕ) * gMu n) := by
      intro K hK
      have h_rad_ev : ∀ᶠ n in atTop, K * Real.sqrt ((2 : ℝ) / gMu n) ≤ 1 := by
        have ht : Tendsto (fun n ↦ K * Real.sqrt ((2 : ℝ) / gMu n)) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n ↦ (2 : ℝ) / gMu n) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_gMu
          have hs := (Real.continuous_sqrt.tendsto 0).comp h0
          rw [Real.sqrt_zero] at hs; simpa using hs.const_mul K
        exact ht.eventually (Iic_mem_nhds zero_lt_one)
      have hcov_eq : ∀ n ω, (fun u ↦ gCov n u ω) = gCov0 n := fun _ _ ↦ rfl
      simp_rw [hcov_eq]
      refine isBigOInProb_of_deterministic gMeas ⟨Real.exp 1, Real.exp_pos 1, ?_⟩
      filter_upwards [h_rad_ev] with n hn
      have hr0 : 0 ≤ K * Real.sqrt ((2 : ℕ) / gMu n) := mul_nonneg hK.le (Real.sqrt_nonneg _)
      have h_sup : crossIntSup (erodedDomain (gObsDom n) 1) (gCov0 n) gBeta0
          (K * Real.sqrt ((2 : ℕ) / gMu n)) 1 ≤ Real.exp 1 * gMu n := by
        rw [erodedDomain_gObsDom]
        refine csSup_le
          ⟨_, ⟨(⟨0, by norm_num⟩, gBeta0), ⟨mem_univ _, Metric.mem_closedBall_self hr0⟩, rfl⟩⟩ ?_
        rintro _ ⟨⟨j, β⟩, ⟨_, hβ⟩, rfl⟩
        have hdist : ‖β - gBeta0‖ ≤ 1 :=
          (Metric.mem_closedBall.mp hβ).trans (by norm_num at hn ⊢; exact hn)
        have hle_exp (u : EuclideanSpace ℝ (Fin 1)) :
            |gCov0 n u j.1| * ‖gCov0 n u‖ * expIntensity (gCov0 n) β u ≤
              Real.exp 1 * gIntens n u := by
          have hj1 : |gCov0 n u j.1| ≤ 1 :=
            (show |gCov0 n u j.1| ≤ ‖gCov0 n u‖ by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gCov0 n u) j.1).trans_eq
              (gNorm_cov0 n u)
          rw [gNorm_cov0, mul_one, expIntensity_apply, gIntens, expIntensity_apply]
          have hdiff : ⟪β, gCov0 n u⟫_ℝ - ⟪gBeta0, gCov0 n u⟫_ℝ ≤ 1 := by
            rw [← inner_sub_left]
            exact (real_inner_le_norm _ _).trans (by rw [gNorm_cov0, mul_one]; exact hdist)
          have hexp : Real.exp ⟪β, gCov0 n u⟫_ℝ ≤ Real.exp 1 * Real.exp ⟪gBeta0, gCov0 n u⟫_ℝ := by
            calc
              Real.exp ⟪β, gCov0 n u⟫_ℝ
                  = Real.exp
                      (⟪β, gCov0 n u⟫_ℝ - ⟪gBeta0, gCov0 n u⟫_ℝ + ⟪gBeta0, gCov0 n u⟫_ℝ) := by
                    ring_nf
              _ = Real.exp (⟪β, gCov0 n u⟫_ℝ - ⟪gBeta0, gCov0 n u⟫_ℝ) *
                    Real.exp ⟪gBeta0, gCov0 n u⟫_ℝ := Real.exp_add _ _
              _ ≤ Real.exp 1 * Real.exp ⟪gBeta0, gCov0 n u⟫_ℝ :=
                  mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdiff) (Real.exp_pos _).le
          exact (mul_le_mul_of_nonneg_right hj1 (Real.exp_pos _).le).trans (by simpa using hexp)
        have hint_pt : IntegrableOn (gIntens n) (gErodDom n) volume := by
          have := gIsFiniteMeasure_restrict (gIsBounded_Icc 0 (2 * ((n : ℝ) + 1)))
          rw [show gErodDom n = gIcc 0 (2 * ((n : ℝ) + 1)) from rfl]
          exact Integrable.of_bound (gMeasurable_intens n).aestronglyMeasurable (Real.exp 1)
            (Eventually.of_forall fun u ↦ by
              have hnn_i : 0 ≤ gIntens n u := expIntensity_nonneg _ _ u
              rw [Real.norm_of_nonneg hnn_i]; exact gIntens_le_exp_one n u)
        have hint_β : IntegrableOn
            (fun u ↦ |gCov0 n u j.1| * ‖gCov0 n u‖ * expIntensity (gCov0 n) β u)
            (gErodDom n) volume := by
          have := gIsFiniteMeasure_restrict (gIsBounded_Icc 0 (2 * ((n : ℝ) + 1)))
          rw [show gErodDom n = gIcc 0 (2 * ((n : ℝ) + 1)) from rfl]
          refine Integrable.of_bound
            ((((continuous_abs.measurable.comp
              ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j.1).measurable.comp
                (gMeasurable_cov0 n))).mul
              (continuous_norm.measurable.comp (gMeasurable_cov0 n))).mul
              (measurable_expIntensity (gMeasurable_cov0 n) β)).aestronglyMeasurable)
            (Real.exp 1 * Real.exp 1) (Eventually.of_forall fun u ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
            (expIntensity_nonneg _ _ _))]
          exact (hle_exp u).trans (mul_le_mul_of_nonneg_left (gIntens_le_exp_one n u)
            (Real.exp_pos _).le)
        calc
          ∫ u in gErodDom n, |gCov0 n u j.1| * ‖gCov0 n u‖ * expIntensity (gCov0 n) β u
              ≤ ∫ u in gErodDom n, Real.exp 1 * gIntens n u :=
                setIntegral_mono_on hint_β (hint_pt.const_mul _)
                  (gMeasurableSet_Icc 0 (2 * ((n : ℝ) + 1))) fun u _ ↦ hle_exp u
          _ = Real.exp 1 * ∫ u in gErodDom n, gIntens n u := integral_const_mul _ _
          _ = Real.exp 1 * gMu n := by rw [gIntegral_intens_erod]
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one.symm ▸ Real.sqrt_le_sqrt (by norm_num)
      have hnn : 0 ≤ crossIntSup (erodedDomain (gObsDom n) 1) (gCov0 n) gBeta0
          (K * Real.sqrt ((2 : ℕ) / gMu n)) 1 := by
        rw [erodedDomain_gObsDom]
        exact crossIntSup_nonneg (gIsBounded_Icc 0 (2 * ((n : ℝ) + 1)))
          (gMeasurableSet_Icc 0 (2 * ((n : ℝ) + 1)))
          ⟨1, zero_le_one, fun u _ ↦ (gNorm_cov0 n u).le⟩ gBeta0 hr0 1
      rw [abs_of_nonneg hnn]
      calc
        crossIntSup (erodedDomain (gObsDom n) 1) (gCov0 n) gBeta0
            (K * Real.sqrt ((2 : ℕ) / gMu n)) 1 ≤ Real.exp 1 * gMu n := h_sup
        _ ≤ Real.exp 1 * Real.sqrt 2 * gMu n :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Real.exp_pos 1).le hsqrt2)
              (gMu_pos n).le
        _ = Real.exp 1 * (Real.sqrt (2 : ℕ) * gMu n) := by rw [Nat.cast_ofNat]; ring
    have hC7_1 : IsLittleOInProb gMeas
        (fun n (_ : PointConfig (EuclideanSpace ℝ (Fin 1))) ↦
          maxActiveWeight 2 1 (τseq n) * Real.sqrt ((1 : ℕ) * gMu n / (2 : ℕ)))
        (fun _ ↦ 1) := by
      have heq : (fun n ↦ maxActiveWeight 2 1 (τseq n) *
          Real.sqrt ((1 : ℕ) * gMu n / (2 : ℕ))) =ᶠ[atTop]
          fun n ↦ (Real.sqrt 2)⁻¹ * (gMu n) ^ (-(1 : ℝ) / 4) := by
        refine Eventually.of_forall fun n ↦ ?_
        have hmax_eq : maxActiveWeight 2 1 (τseq n) = (gMu n) ^ (-(3 : ℝ) / 4) := by
          refine le_antisymm ?_
            ((by simp [τseq] : (gMu n) ^ (-(3 : ℝ) / 4) ≤ τseq n 1).trans
              (le_maxActiveWeight (τseq n) (by norm_num)))
          exact maxActiveWeight_le_of_forall (Real.rpow_nonneg (gMu_pos n).le _) fun j hj ↦ by
            have : j = 1 := Fin.ext (by omega)
            subst this; simp [τseq]
        dsimp only
        rw [hmax_eq]
        have hp := gMu_pos n
        have hsq : Real.sqrt ((1 : ℕ) * gMu n / (2 : ℕ)) =
            (Real.sqrt 2)⁻¹ * (gMu n) ^ ((1 : ℝ) / 2) := by
          rw [Nat.cast_one, Nat.cast_ofNat, one_mul,
            Real.sqrt_div (by positivity), Real.sqrt_eq_rpow]
          ring
        rw [hsq, ← mul_assoc, mul_comm ((gMu n) ^ _), mul_assoc, ← Real.rpow_add hp]
        congr 2; norm_num
      have htend : Tendsto (fun n ↦ maxActiveWeight 2 1 (τseq n) *
          Real.sqrt ((1 : ℕ) * gMu n / (2 : ℕ))) atTop (𝓝 0) := by
        refine Tendsto.congr' heq.symm ?_
        have h0 : Tendsto (fun n ↦ (gMu n) ^ (-(1 : ℝ) / 4)) atTop (𝓝 0) := by
          have hc := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_gMu
          exact hc.congr fun n ↦ by simp [neg_div]
        simpa using h0.const_mul (Real.sqrt 2)⁻¹
      have habs : (fun n ↦ |maxActiveWeight 2 1 (τseq n) *
          Real.sqrt ((1 : ℕ) * gMu n / (2 : ℕ))| / 1) =ᶠ[atTop]
          fun n ↦ maxActiveWeight 2 1 (τseq n) * Real.sqrt ((1 : ℕ) * gMu n / (2 : ℕ)) := by
        filter_upwards [heq] with n hn
        rw [div_one, hn, abs_of_nonneg
          (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.rpow_nonneg (gMu_pos n).le _))]
      exact isLittleOInProb_of_tendsto_zero gMeas
        (htend.congr' habs.symm) (Eventually.of_forall fun _ ↦ zero_lt_one)
    have hC7_2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (gMeas n).real
        {(_ : PointConfig (EuclideanSpace ℝ (Fin 1))) |
          1 < 2 ∧ Real.sqrt ((2 : ℝ) ^ 2 / gMu n) ≥
            ε * minInactiveWeight 2 1 (τseq n)}) atTop (𝓝 0) := by
      intro ε hε
      have htend : Tendsto
          (fun n ↦ Real.sqrt ((2 : ℝ) ^ 2 / gMu n) / minInactiveWeight 2 1 (τseq n))
          atTop (𝓝 0) := by
        have heq :
            (fun n ↦ Real.sqrt ((2 : ℝ) ^ 2 / gMu n) / minInactiveWeight 2 1 (τseq n)) =ᶠ[atTop]
            fun n ↦ 2 * (gMu n) ^ (-(1 : ℝ) / 4) := by
          refine Eventually.of_forall fun n ↦ ?_
          have hmin_eq : minInactiveWeight 2 1 (τseq n) = (gMu n) ^ (-(1 : ℝ) / 4) := by
            refine le_antisymm
              ((minInactiveWeight_le (τseq n) (j := 0) (by norm_num)).trans (by simp [τseq])) ?_
            obtain ⟨j, hj, hmin⟩ := exists_eq_minInactiveWeight (τseq n) (by norm_num : 1 < 2)
            rw [hmin]
            have : j = 0 := Fin.ext (by omega)
            subst this; simp [τseq]
          dsimp only
          rw [hmin_eq]
          have hp := gMu_pos n
          have hsq : Real.sqrt ((2 : ℝ) ^ 2 / gMu n) = 2 * (gMu n) ^ (-(1 : ℝ) / 2) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num), div_eq_mul_inv,
              Real.sqrt_eq_rpow, ← Real.rpow_neg hp.le]
            congr 2; norm_num
          rw [hsq, mul_div_assoc, ← Real.rpow_sub hp]
          congr 2; norm_num
        refine Tendsto.congr' heq.symm ?_
        have h0 : Tendsto (fun n ↦ (gMu n) ^ (-(1 : ℝ) / 4)) atTop (𝓝 0) := by
          have hc := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_gMu
          exact hc.congr fun n ↦ by simp [neg_div]
        simpa using h0.const_mul 2
      have hev := htend.eventually (Iio_mem_nhds hε)
      have hzero_ev : (fun n ↦ (gMeas n).real
          {(_ : PointConfig (EuclideanSpace ℝ (Fin 1))) |
            1 < 2 ∧ Real.sqrt ((2 : ℝ) ^ 2 / gMu n) ≥
              ε * minInactiveWeight 2 1 (τseq n)}) =ᶠ[atTop] fun _ ↦ 0 := by
        filter_upwards [hev] with n hlt
        have hm_pos : 0 < minInactiveWeight 2 1 (τseq n) := by
          refine minInactiveWeight_pos_of_forall (by norm_num) fun j _ ↦ ?_
          dsimp only [τseq]; split_ifs <;> exact Real.rpow_pos_of_pos (gMu_pos n) _
        have hnot : ¬ ε * minInactiveWeight 2 1 (τseq n) ≤ Real.sqrt ((2 : ℝ) ^ 2 / gMu n) :=
          not_le.mpr ((div_lt_iff₀ hm_pos).mp hlt)
        have hemp : {(_ : PointConfig (EuclideanSpace ℝ (Fin 1))) |
            1 < 2 ∧ Real.sqrt ((2 : ℝ) ^ 2 / gMu n) ≥
              ε * minInactiveWeight 2 1 (τseq n)} = ∅ := by
          ext _; simp only [mem_ofPred_eq, ge_iff_le, mem_empty_iff_false, iff_false, not_and]
          intro _; exact hnot
        rw [hemp, measureReal_empty]
      exact tendsto_const_nhds.congr' hzero_ev.symm
    have hmax : Tendsto (fun n ↦ (gMeas n).real
        {ω | ¬ IsMaxOn (Q n ω) univ (β_hat n ω)}) atTop (𝓝 0) := by
      have hzero_fn : (fun n ↦ (gMeas n).real {ω | ¬ IsMaxOn (Q n ω) univ (β_hat n ω)}) =
          fun _ ↦ 0 := funext fun n ↦ by
        have hemp : {ω | ¬ IsMaxOn (Q n ω) univ (β_hat n ω)} = ∅ := by
          ext ω; simp [hall_max n ω]
        rw [hemp, measureReal_empty]
      rw [hzero_fn]
      exact tendsto_const_nhds
    exact penalizedPseudoObj_oracle_consistency_and_sparsity (X := fun _ ω ↦ ω)
      hWb hWm hz_m hz_b hs_le hzero hτ_nn tendsto_gMu hC3 hC4_coercive hC4_fluct hC5
      hC6_cubic hC6_cross hC7_1 hC7_2 hmax

end Papers.arxiv_2305_13470

end
