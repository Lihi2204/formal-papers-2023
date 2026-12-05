module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Derumigny, Johannes Schmidt-Hieber,
   "Lower bounds for the trade-off between bias and mean absolute deviation", arXiv:2303.11706,
   https://arxiv.org/abs/2303.11706, DOI: https://doi.org/10.1016/j.spl.2024.110182. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Gaussian.WhiteNoise.CameronMartin
public import Papers.arxiv_2303_11706.BiasMadTradeoff
public import Papers.arxiv_2303_11706.HolderRescaling
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Pointwise Estimation Bias–MAD Trade-Off in the Gaussian White Noise Model (`arXiv:2303.11706`)

Formalization of Section 4 (lines 554–642) of Alexis Derumigny and Johannes Schmidt-Hieber,
*Lower bounds for the trade-off between bias and mean absolute deviation*,
Statistics & Probability Letters 213 (2024), 110182 (`arXiv:2303.11706`).

Building on the canonical path-space Gaussian white noise model `ProbabilityTheory.gwnLaw` on
`C(unitInterval, ℝ)` (`PaperLib.Probability.GaussianWhiteNoise.CameronMartin`), the abstract
Hellinger MAD lower bounds (`BiasMadTradeoff`), and the $\beta$-Hölder spaces `holderBall β R`
and rescaling lemma (`HolderSmoothness`, `HolderRescaling`), we establish:

1. **Median predicate and quantile existence (`HasMedian`, `hasMedian_iff`, `exists_hasMedian`,
   `hasMedian_gaussianReal`)**: measure-theoretic median definition, existence via
   `Measure.quantile (1 / 2)`, and exact median characterization for Gaussian laws.
2. **Gaussian white noise Hellinger and MAD lower bounds (`gwn_ehellingerSq_eq`,
   `gwn_sqHellingerDist_eq`, `gwn_lintegral_abs_sub_mad_lower_bound`,
   `gwn_abs_sub_mad_lower_bound`, `gwn_abs_sub_mad_lower_bound_of_mem_holderBall`)**: eqs.
   `\eqref{eq.Hell_GWN}` and `\eqref{eq.Hell_GWN_rewritten}` on $C([0, 1], \mathbb{R})$.
3. **Triangle-inequality comparison with minimax $L^1$ risk (`gwn_bias_risk_triangle`,
   `gwn_sSup_mad_ge_l1_risk_sub_bias`, `gwn_sSup_mad_ge_bias_sub_l1_risk`)**: comparison between
   worst-case MAD, worst-case $L^1$ risk, and worst-case bias (lines 598–610).
4. **Main lower bound**: general centering, mean-centered, and
   median-centered lower bounds (`gwn_mad_lower_bound_centering_witness`,
   `gwn_mad_lower_bound_mean`, `gwn_mad_lower_bound_median`,
   `gwn_mad_lower_bound_quantile_median_ennreal`) with explicit constants `gwnMadConst` and
   `gwnMadThreshold`.

## Main declarations

* `HasMedian`, `hasMedian_iff`, `exists_hasMedian`, `hasMedian_gaussianReal`
* `gwn_ehellingerSq_eq`, `gwn_sqHellingerDist_eq`, `gwn_lintegral_abs_sub_mad_lower_bound`,
  `gwn_abs_sub_mad_lower_bound`, `gwn_abs_sub_mad_lower_bound_of_mem_holderBall`
* `gwn_bias_risk_triangle`, `gwn_sSup_mad_ge_l1_risk_sub_bias`,
  `gwn_sSup_mad_ge_bias_sub_l1_risk`
* `gwnMadConst`, `gwnMadConst_def`, `gwnMadThreshold`, `gwnMadThreshold_def`,
  `gwn_mad_lower_bound_centering_witness`, `gwn_mad_lower_bound_mean_witness`,
  `gwn_mad_lower_bound_mean_ennreal`, `gwn_mad_lower_bound_mean`,
  `gwn_mad_lower_bound_mean_of_sSup_bias`, `gwn_mad_lower_bound_median_witness`,
  `gwn_mad_lower_bound_median`, `gwn_mad_lower_bound_quantile_median_ennreal`

## Source correspondence

* `main_StatsAndProbLetters.tex` (Section 4, lines 554–642):
  * Eq. `\eqref{eq.mod_GWN}` & `\eqref{eq.Hell_GWN}` (lines 557–572): `gwn_ehellingerSq_eq`,
    `gwn_sqHellingerDist_eq`.
  * Eq. `\eqref{eq.Hell_GWN_rewritten}` (lines 573–579): `gwn_lintegral_abs_sub_mad_lower_bound`,
    `gwn_abs_sub_mad_lower_bound`, `gwn_abs_sub_mad_lower_bound_of_mem_holderBall`.
  * Theorem `\ref{thm.MAD_lb}` (lines 584–596 & 613–641): `gwn_mad_lower_bound_centering_witness`,
    `gwn_mad_lower_bound_mean_witness`, `gwn_mad_lower_bound_mean_ennreal`,
    `gwn_mad_lower_bound_mean`, `gwn_mad_lower_bound_mean_of_sSup_bias`,
    `gwn_mad_lower_bound_median_witness`, `gwn_mad_lower_bound_median`,
    `gwn_mad_lower_bound_quantile_median_ennreal`.
  * Triangle-inequality $L^1$-risk comparison (lines 598–610): `gwn_bias_risk_triangle`,
    `gwn_sSup_mad_ge_l1_risk_sub_bias`, `gwn_sSup_mad_ge_bias_sub_l1_risk`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_11706

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open PaperLib.ProbabilityTheory (gwnLaw)
open scoped ENNReal NNReal

/-! ### Measure-theoretic medians and quantile existence -/

section Medians

/-- `HasMedian μ X m` holds when `m` splits the probability mass of `X` under `μ` so that
`1 / 2 ≤ μ.real {ω | X ω ≤ m}` and `1 / 2 ≤ μ.real {ω | m ≤ X ω}`. -/
def HasMedian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (m : ℝ) : Prop :=
  1 / 2 ≤ μ.real {ω | X ω ≤ m} ∧ 1 / 2 ≤ μ.real {ω | m ≤ X ω}

/-- Characterization of `HasMedian`. -/
@[simp, grind =]
theorem hasMedian_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {m : ℝ} :
    HasMedian μ X m ↔ 1 / 2 ≤ μ.real {ω | X ω ≤ m} ∧ 1 / 2 ≤ μ.real {ω | m ≤ X ω} :=
  Iff.rfl

/-- Every a.e.-measurable real-valued random variable on a probability space admits a median, given
by `(μ.map X).quantile (1 / 2)`. -/
theorem exists_hasMedian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) :
    HasMedian μ X ((μ.map X).quantile (1 / 2)) := by
  let ν : Measure ℝ := μ.map X
  let m : ℝ := ν.quantile (1 / 2)
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hle : 1 / 2 ≤ ν.real (Set.Iic m) := by
    simpa only [ν, m, cdf_eq_real] using Measure.le_cdf_quantile ν (by norm_num : (1 / 2 : ℝ) < 1)
  have hlt : ν.real (Set.Iio m) ≤ 1 / 2 :=
    Measure.measureReal_Iio_quantile_le ν (by norm_num : (0 : ℝ) < 1 / 2)
  have hge : 1 / 2 ≤ ν.real (Set.Ici m) := by
    have hcomp : (Set.Iio m)ᶜ = Set.Ici m := Set.compl_Iio
    have hprob := probReal_compl_eq_one_sub (μ := ν) (measurableSet_Iio (a := m))
    rw [hcomp] at hprob
    linarith
  have hpre1 : {ω | X ω ≤ m} = X ⁻¹' Set.Iic m := rfl
  have hpre2 : {ω | m ≤ X ω} = X ⁻¹' Set.Ici m := rfl
  refine ⟨?_, ?_⟩
  · rw [hpre1, ← map_measureReal_apply_of_aemeasurable hX measurableSet_Iic]
    exact hle
  · rw [hpre2, ← map_measureReal_apply_of_aemeasurable hX measurableSet_Ici]
    exact hge

/-- Every random variable with univariate Gaussian law `gaussianReal μ v` has `μ` as a median
(including the degenerate case `v = 0`). -/
theorem hasMedian_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) :
    HasMedian P X μ := by
  have hle_eq_ge : (gaussianReal 0 v).real (Set.Iic 0) = (gaussianReal 0 v).real (Set.Ici 0) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic 0 = Set.Ici 0 := by
      ext x; simp
    calc
      (gaussianReal 0 v).real (Set.Iic 0)
          = ((gaussianReal 0 v).map (fun x : ℝ ↦ -x)).real (Set.Iic 0) := by
            rw [gaussianReal_map_neg, neg_zero]
      _ = (gaussianReal 0 v).real ((fun x : ℝ ↦ -x) ⁻¹' Set.Iic 0) :=
            map_measureReal_apply measurable_neg measurableSet_Iic
      _ = (gaussianReal 0 v).real (Set.Ici 0) := by rw [hpre]
  have hsum : 1 ≤ (gaussianReal 0 v).real (Set.Iic 0) + (gaussianReal 0 v).real (Set.Ici 0) := by
    calc
      (1 : ℝ) = (gaussianReal 0 v).real Set.univ := probReal_univ.symm
      _ = (gaussianReal 0 v).real (Set.Iic 0 ∪ Set.Ici 0) := by
            rw [show (Set.Iic (0 : ℝ) ∪ Set.Ici 0) = Set.univ by
              ext x; simp]
      _ ≤ (gaussianReal 0 v).real (Set.Iic 0) + (gaussianReal 0 v).real (Set.Ici 0) :=
            measureReal_union_le _ _
  have hhalf_le : 1 / 2 ≤ (gaussianReal 0 v).real (Set.Iic 0) := by linarith
  have hhalf_ge : 1 / 2 ≤ (gaussianReal 0 v).real (Set.Ici 0) := by linarith
  have hshift_le : (gaussianReal μ v).real (Set.Iic μ) = (gaussianReal 0 v).real (Set.Iic 0) := by
    have hpre : (fun x : ℝ ↦ x - μ) ⁻¹' Set.Iic 0 = Set.Iic μ := by
      ext x; simp
    rw [← hpre, ← map_measureReal_apply (by fun_prop : Measurable (fun x : ℝ ↦ x - μ))
      measurableSet_Iic, gaussianReal_map_sub_const μ, sub_self]
  have hshift_ge : (gaussianReal μ v).real (Set.Ici μ) = (gaussianReal 0 v).real (Set.Ici 0) := by
    have hpre : (fun x : ℝ ↦ x - μ) ⁻¹' Set.Ici 0 = Set.Ici μ := by
      ext x; simp
    rw [← hpre, ← map_measureReal_apply (by fun_prop : Measurable (fun x : ℝ ↦ x - μ))
      measurableSet_Ici, gaussianReal_map_sub_const μ, sub_self]
  refine ⟨?_, ?_⟩
  · have h1 : {ω | X ω ≤ μ} = X ⁻¹' Set.Iic μ := rfl
    rw [h1, ← map_measureReal_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic, hX.map_eq,
      hshift_le]
    exact hhalf_le
  · have h2 : {ω | μ ≤ X ω} = X ⁻¹' Set.Ici μ := rfl
    rw [h2, ← map_measureReal_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici, hX.map_eq,
      hshift_ge]
    exact hhalf_ge

end Medians

/-! ### Gaussian white noise Hellinger identity and MAD lower bound -/

section GwnHellingerAndMad

/-- **Gaussian white noise squared Hellinger distance in `ℝ≥0∞`**: for `n ≥ 1` and regression
functions $f, g \in L^2([0, 1])$,
`ehellingerSq (gwnLaw (Real.sqrt n)⁻¹ f) (gwnLaw (Real.sqrt n)⁻¹ g) =
  ENNReal.ofReal (1 - Real.exp (-((n : ℝ) / 8 * ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2)))`. -/
theorem gwn_ehellingerSq_eq {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ehellingerSq (gwnLaw (Real.sqrt n)⁻¹ f) (gwnLaw (Real.sqrt n)⁻¹ g) =
      ENNReal.ofReal (1 - Real.exp (-((n : ℝ) / 8 * ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2))) :=
  PaperLib.ProbabilityTheory.ehellingerSq_gwnLaw_inv_sqrt hn hf hg

/-- **Gaussian white noise squared Hellinger distance in `ℝ`**: for `n ≥ 1` and
$f, g \in L^2([0, 1])$,
`sqHellingerDist (gwnLaw (Real.sqrt n)⁻¹ f) (gwnLaw (Real.sqrt n)⁻¹ g) =
  1 - Real.exp (-((n : ℝ) / 8 * ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2))`. -/
theorem gwn_sqHellingerDist_eq {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    sqHellingerDist (gwnLaw (Real.sqrt n)⁻¹ f) (gwnLaw (Real.sqrt n)⁻¹ g) =
      1 - Real.exp (-((n : ℝ) / 8 * ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2)) :=
  PaperLib.ProbabilityTheory.sqHellingerDist_gwnLaw_inv_sqrt hn hf hg

/-- **Gaussian white noise Hellinger MAD lower bound in `ℝ≥0∞`**: change-of-measure lower bound for
observables `X` whose centered deviations `γ ↦ |X γ - u|` and `γ ↦ |X γ - v|` are a.e. strongly
measurable under `gwnLaw (Real.sqrt n)⁻¹ f` and `gwnLaw (Real.sqrt n)⁻¹ g` (without integrability
assumptions). -/
theorem gwn_lintegral_abs_sub_mad_lower_bound {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {X : C(unitInterval, ℝ) → ℝ} {u v : ℝ}
    (hXu : AEStronglyMeasurable (fun γ ↦ |X γ - u|) (gwnLaw (Real.sqrt n)⁻¹ f))
    (hXv : AEStronglyMeasurable (fun γ ↦ |X γ - v|) (gwnLaw (Real.sqrt n)⁻¹ g)) :
    ENNReal.ofReal (1 / 5 : ℝ) *
        ENNReal.ofReal (Real.exp (-((n : ℝ) / 4 * ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2))) *
        ENNReal.ofReal |u - v| ≤
      max (∫⁻ γ, ENNReal.ofReal |X γ - u| ∂gwnLaw (Real.sqrt n)⁻¹ f)
        (∫⁻ γ, ENNReal.ofReal |X γ - v| ∂gwnLaw (Real.sqrt n)⁻¹ g) := by
  have hlb := lintegral_abs_sub_mad_lower_bound hXu hXv
  obtain ⟨_, h1H_top, h1H_toReal, _⟩ :=
    one_sub_ehellingerSq_toReal_eq (gwnLaw (Real.sqrt n)⁻¹ f) (gwnLaw (Real.sqrt n)⁻¹ g)
  have haff_sq :
      (1 - ehellingerSq (gwnLaw (Real.sqrt n)⁻¹ f) (gwnLaw (Real.sqrt n)⁻¹ g)) ^ 2 =
        ENNReal.ofReal (Real.exp (-((n : ℝ) / 4 * ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2))) := by
    rw [← ENNReal.ofReal_toReal h1H_top, h1H_toReal, gwn_sqHellingerDist_eq hn hf hg]
    have hexp_nn :
        0 ≤ 1 - (1 - Real.exp (-((n : ℝ) / 8 * ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2))) := by
      linarith [Real.exp_pos (-((n : ℝ) / 8 * ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2))]
    rw [← ENNReal.ofReal_pow hexp_nn, sub_sub_cancel, ← Real.exp_nat_mul]
    congr 2
    ring
  rwa [haff_sq] at hlb

/-- **Gaussian white noise Hellinger MAD lower bound in `ℝ`**: real Bochner expectation version for
integrable observables `X`. -/
theorem gwn_abs_sub_mad_lower_bound {n : ℕ} (hn : 0 < n) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))
    {X : C(unitInterval, ℝ) → ℝ}
    (hXf : Integrable X (gwnLaw (Real.sqrt n)⁻¹ f))
    (hXg : Integrable X (gwnLaw (Real.sqrt n)⁻¹ g)) (u v : ℝ) :
    (1 / 5 : ℝ) * Real.exp (-((n : ℝ) / 4 * ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2)) * |u - v| ≤
      max (∫ γ, |X γ - u| ∂gwnLaw (Real.sqrt n)⁻¹ f)
        (∫ γ, |X γ - v| ∂gwnLaw (Real.sqrt n)⁻¹ g) := by
  have hlb := abs_sub_mad_lower_bound hXf hXg u v
  have hexp_sq :
      (1 - sqHellingerDist (gwnLaw (Real.sqrt n)⁻¹ f) (gwnLaw (Real.sqrt n)⁻¹ g)) ^ 2 =
        Real.exp (-((n : ℝ) / 4 * ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2)) := by
    rw [gwn_sqHellingerDist_eq hn hf hg, sub_sub_cancel, ← Real.exp_nat_mul]
    congr 1
    ring
  rwa [hexp_sq] at hlb

/-- **Gaussian white noise MAD lower bound for $\beta$-Hölder functions**: specialization of
`gwn_abs_sub_mad_lower_bound` to $f, g \in \mathscr{C}^\beta(R)$. -/
theorem gwn_abs_sub_mad_lower_bound_of_mem_holderBall {n : ℕ} (hn : 0 < n) {β R : ℝ}
    {f g : ℝ → ℝ} (hf : f ∈ holderBall β R) (hg : g ∈ holderBall β R)
    {X : C(unitInterval, ℝ) → ℝ}
    (hXf : Integrable X (gwnLaw (Real.sqrt n)⁻¹ f))
    (hXg : Integrable X (gwnLaw (Real.sqrt n)⁻¹ g)) (u v : ℝ) :
    (1 / 5 : ℝ) * Real.exp (-((n : ℝ) / 4 * ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2)) * |u - v| ≤
      max (∫ γ, |X γ - u| ∂gwnLaw (Real.sqrt n)⁻¹ f)
        (∫ γ, |X γ - v| ∂gwnLaw (Real.sqrt n)⁻¹ g) :=
  gwn_abs_sub_mad_lower_bound hn (memLp_two_of_mem_holderBall hf)
    (memLp_two_of_mem_holderBall hg) hXf hXg u v

end GwnHellingerAndMad

/-! ### Triangle-inequality comparison between worst-case MAD, $L^1$ risk, and bias -/

section RiskComparison

/-- **Pointwise triangle inequality comparing mean-centered MAD, $L^1$ risk, and bias**: bounds
both `E[|X - a|] - |E[X] - a|` and `|E[X] - a| - E[|X - a|]` by `E[|X - E[X]|]`. -/
theorem gwn_bias_risk_triangle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) (a : ℝ) :
    ∫ ω, |X ω - a| ∂P - |∫ ω, X ω ∂P - a| ≤ ∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P ∧
      |∫ ω, X ω ∂P - a| - ∫ ω, |X ω - a| ∂P ≤ ∫ ω, |X ω - ∫ ω', X ω' ∂P| ∂P := by
  let m : ℝ := ∫ ω, X ω ∂P
  have h1_int : Integrable (fun ω ↦ |X ω - a|) P := (hX.sub (integrable_const a)).abs
  have hm_int : Integrable (fun ω ↦ |X ω - m|) P := (hX.sub (integrable_const m)).abs
  have h_le1 : ∫ ω, |X ω - a| ∂P ≤ ∫ ω, |X ω - m| ∂P + |m - a| := by
    calc
      ∫ ω, |X ω - a| ∂P ≤ ∫ ω, (|X ω - m| + |m - a|) ∂P := by
            refine integral_mono h1_int (hm_int.add (integrable_const _)) fun ω ↦ ?_
            rw [show X ω - a = (X ω - m) + (m - a) by ring]
            exact abs_add_le _ _
      _ = ∫ ω, |X ω - m| ∂P + |m - a| := by
            rw [integral_add hm_int (integrable_const _), integral_const, probReal_univ,
              smul_eq_mul, one_mul]
  have h_le2 : |m - a| ≤ ∫ ω, |X ω - m| ∂P + ∫ ω, |X ω - a| ∂P := by
    calc
      |m - a| = ∫ ω, |m - a| ∂P := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ ω, (|X ω - m| + |X ω - a|) ∂P := by
            refine integral_mono (integrable_const _) (hm_int.add h1_int) fun ω ↦ ?_
            rw [show m - a = (X ω - a) - (X ω - m) by ring]
            linarith [abs_sub (X ω - a) (X ω - m), abs_sub_comm (X ω - a) (X ω - m)]
      _ = ∫ ω, |X ω - m| ∂P + ∫ ω, |X ω - a| ∂P := integral_add hm_int h1_int
  exact ⟨by linarith, by linarith⟩

/-- Worst-case mean-centered MAD dominates worst-case $L^1$ risk minus worst-case bias over
`holderBall β R` (with `BddAbove` guards on the bias and MAD sets). -/
theorem gwn_sSup_mad_ge_l1_risk_sub_bias {n : ℕ} {β R : ℝ} (hβ : 0 < β) (x₀ : ℝ)
    {estimator : C(unitInterval, ℝ) → ℝ}
    (hint : ∀ f ∈ holderBall β R, Integrable estimator (gwnLaw (Real.sqrt n)⁻¹ f))
    (hbdd_bias : BddAbove ((fun f ↦ |∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f - f x₀|) ''
      holderBall β R))
    (hbdd_mad : BddAbove ((fun f ↦ ∫ γ, |estimator γ -
      ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ f| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
      holderBall β R)) :
    sSup ((fun f ↦ ∫ γ, |estimator γ - f x₀| ∂gwnLaw (Real.sqrt n)⁻¹ f) '' holderBall β R) -
        sSup ((fun f ↦ |∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f - f x₀|) ''
          holderBall β R) ≤
      sSup ((fun f ↦ ∫ γ, |estimator γ -
        ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ f| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
        holderBall β R) := by
  have hne : ((fun f ↦ ∫ γ, |estimator γ - f x₀| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
      holderBall β R).Nonempty :=
    ⟨_, ⟨0, zero_mem_holderBall hβ R, rfl⟩⟩
  rw [sub_le_iff_le_add]
  refine csSup_le hne ?_
  rintro _ ⟨f, hf, rfl⟩
  have htri := (gwn_bias_risk_triangle (hint f hf) (f x₀)).1
  have hmad_le :
      ∫ γ, |estimator γ - ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ f|
          ∂gwnLaw (Real.sqrt n)⁻¹ f ≤
        sSup ((fun g ↦ ∫ γ, |estimator γ -
          ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ g| ∂gwnLaw (Real.sqrt n)⁻¹ g) ''
          holderBall β R) :=
    le_csSup hbdd_mad ⟨f, hf, rfl⟩
  have hbias_le :
      |∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f - f x₀| ≤
        sSup ((fun g ↦ |∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ g - g x₀|) ''
          holderBall β R) :=
    le_csSup hbdd_bias ⟨f, hf, rfl⟩
  linarith

/-- Worst-case mean-centered MAD dominates worst-case bias minus worst-case $L^1$ risk over
`holderBall β R` (with `BddAbove` guards on the $L^1$-risk and MAD sets). -/
theorem gwn_sSup_mad_ge_bias_sub_l1_risk {n : ℕ} {β R : ℝ} (hβ : 0 < β) (x₀ : ℝ)
    {estimator : C(unitInterval, ℝ) → ℝ}
    (hint : ∀ f ∈ holderBall β R, Integrable estimator (gwnLaw (Real.sqrt n)⁻¹ f))
    (hbdd_risk : BddAbove ((fun f ↦ ∫ γ, |estimator γ - f x₀| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
      holderBall β R))
    (hbdd_mad : BddAbove ((fun f ↦ ∫ γ, |estimator γ -
      ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ f| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
      holderBall β R)) :
    sSup ((fun f ↦ |∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f - f x₀|) '' holderBall β R) -
        sSup ((fun f ↦ ∫ γ, |estimator γ - f x₀| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
          holderBall β R) ≤
      sSup ((fun f ↦ ∫ γ, |estimator γ -
        ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ f| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
        holderBall β R) := by
  have hne : ((fun f ↦ |∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f - f x₀|) ''
      holderBall β R).Nonempty :=
    ⟨_, ⟨0, zero_mem_holderBall hβ R, rfl⟩⟩
  rw [sub_le_iff_le_add]
  refine csSup_le hne ?_
  rintro _ ⟨f, hf, rfl⟩
  have htri := (gwn_bias_risk_triangle (hint f hf) (f x₀)).2
  have hmad_le :
      ∫ γ, |estimator γ - ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ f|
          ∂gwnLaw (Real.sqrt n)⁻¹ f ≤
        sSup ((fun g ↦ ∫ γ, |estimator γ -
          ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ g| ∂gwnLaw (Real.sqrt n)⁻¹ g) ''
          holderBall β R) :=
    le_csSup hbdd_mad ⟨f, hf, rfl⟩
  have hrisk_le :
      ∫ γ, |estimator γ - f x₀| ∂gwnLaw (Real.sqrt n)⁻¹ f ≤
        sSup ((fun g ↦ ∫ γ, |estimator γ - g x₀| ∂gwnLaw (Real.sqrt n)⁻¹ g) ''
          holderBall β R) :=
    le_csSup hbdd_risk ⟨f, hf, rfl⟩
  linarith

end RiskComparison

/-! ### Main lower bound for mean and median centering -/

section TheoremMadLowerBound

/-- Explicit prefactor `c(β, C, R)` (positive whenever `0 < β`, `0 < R`, and `0 < C`) for the
pointwise Gaussian white noise bias–MAD lower bound, built from `bumpKernel`. -/
def gwnMadConst (β C R : ℝ) : ℝ :=
  let V := R / holderNormOn β Set.univ bumpKernel
  (1 / 5 : ℝ) * Real.exp (-((2 / V) ^ (1 / β) * C * ∫ x : ℝ, bumpKernel x ^ 2)) *
    C ^ (β / (2 * β + 1))

/-- Definitional unfolding of `gwnMadConst`. -/
theorem gwnMadConst_def (β C R : ℝ) :
    gwnMadConst β C R =
      let V := R / holderNormOn β Set.univ bumpKernel
      (1 / 5 : ℝ) * Real.exp (-((2 / V) ^ (1 / β) * C * ∫ x : ℝ, bumpKernel x ^ 2)) *
        C ^ (β / (2 * β + 1)) := by rfl

/-- Explicit threshold sample size `N(β, C, R) ≥ 1` ensuring the localized perturbation radius
`r_n = (2 / V)^{1/β} (C / n)^{1/(2β+1)}` satisfies `r_n ≤ 1`. -/
def gwnMadThreshold (β C R : ℝ) : ℕ :=
  let V := R / holderNormOn β Set.univ bumpKernel
  max 1 (Nat.ceil (C * (2 / V) ^ ((2 * β + 1) / β)))

/-- Definitional unfolding of `gwnMadThreshold`. -/
theorem gwnMadThreshold_def (β C R : ℝ) :
    gwnMadThreshold β C R =
      let V := R / holderNormOn β Set.univ bumpKernel
      max 1 (Nat.ceil (C * (2 / V) ^ ((2 * β + 1) / β))) := by rfl

private lemma gwnMadConst_pos {β C R : ℝ} (hβ : 0 < β) (hC : 0 < C) (hR : 0 < R) :
    0 < gwnMadConst β C R := by
  have hKnorm_pos : 0 < holderNormOn β Set.univ bumpKernel :=
    lt_of_lt_of_le one_pos (one_le_holderNormOn_bumpKernel hβ)
  have hV_pos : 0 < R / holderNormOn β Set.univ bumpKernel := div_pos hR hKnorm_pos
  rw [gwnMadConst_def]
  positivity

private lemma gwnMadThreshold_pos (β C R : ℝ) : 0 < gwnMadThreshold β C R :=
  lt_of_lt_of_le one_pos (le_max_left 1 _)

private lemma intervalIntegral_bumpKernel_rescale_sq_le (x₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x in (0 : ℝ)..1, bumpKernel ((x - x₀) / r) ^ 2) ≤ r * ∫ u : ℝ, bumpKernel u ^ 2 := by
  have hsub :
      (∫ x in (0 : ℝ)..1, bumpKernel ((x - x₀) / r) ^ 2) =
        ∫ y in (0 - x₀)..(1 - x₀), bumpKernel (y / r) ^ 2 :=
    intervalIntegral.integral_comp_sub_right (fun y ↦ bumpKernel (y / r) ^ 2) x₀
  have hdiv :
      (∫ y in (0 - x₀)..(1 - x₀), bumpKernel (y / r) ^ 2) =
        r * ∫ u in ((0 - x₀) / r)..((1 - x₀) / r), bumpKernel u ^ 2 := by
    rw [intervalIntegral.integral_comp_div (fun u ↦ bumpKernel u ^ 2) hr.ne', smul_eq_mul]
  have hle_ab : (0 - x₀) / r ≤ (1 - x₀) / r := by gcongr; norm_num
  have h_full :
      (∫ u in ((0 - x₀) / r)..((1 - x₀) / r), bumpKernel u ^ 2) ≤
        ∫ u : ℝ, bumpKernel u ^ 2 := by
    rw [intervalIntegral.integral_of_le hle_ab]
    exact setIntegral_le_integral integrable_bumpKernel_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
  rw [hsub, hdiv]
  exact mul_le_mul_of_nonneg_left h_full hr.le

/-- **Core centering-agnostic pointwise bias–MAD lower bound in `ℝ≥0∞`**: for `0 < β`, `0 < R`,
`0 < C`, and `x₀ : ℝ`, using `c = gwnMadConst β C R > 0` and `N = gwnMadThreshold β C R ≥ 1`, any
sample size `n ≥ N`, any estimator `estimator : C(unitInterval, ℝ) → ℝ`, and any centering family
`center : (ℝ → ℝ) → ℝ` with uniform bias strictly below `(C / n) ^ (β / (2 * β + 1))` admits a
smooth function `f ∈ holderBall β R` achieving the `c * n ^ (-(β / (2 * β + 1)))` lower bound. -/
theorem gwn_mad_lower_bound_centering_witness {β R C : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hC : 0 < C) (x₀ : ℝ) :
    0 < gwnMadConst β C R ∧ 0 < gwnMadThreshold β C R ∧
      ∀ n ≥ gwnMadThreshold β C R,
        ∀ (estimator : C(unitInterval, ℝ) → ℝ) (center : (ℝ → ℝ) → ℝ),
          (∀ f ∈ holderBall β R,
            AEStronglyMeasurable (fun γ ↦ |estimator γ - center f|)
              (gwnLaw (Real.sqrt n)⁻¹ f)) →
          (∀ f ∈ holderBall β R,
            |center f - f x₀| < (C / (n : ℝ)) ^ (β / (2 * β + 1))) →
          ∃ f ∈ holderBall β R,
            ENNReal.ofReal (gwnMadConst β C R * (n : ℝ) ^ (-(β / (2 * β + 1)))) ≤
              ∫⁻ γ, ENNReal.ofReal |estimator γ - center f| ∂gwnLaw (Real.sqrt n)⁻¹ f := by
  refine ⟨gwnMadConst_pos hβ hC hR, gwnMadThreshold_pos β C R, fun n hn estimator center
    hmeas hbias ↦ ?_⟩
  have hn_pos_nat : 0 < n := lt_of_lt_of_le (gwnMadThreshold_pos β C R) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  have hK_class : bumpKernel ∈ holderClass β Set.univ := bumpKernel_mem_holderClass hβ
  have hKnorm_pos : 0 < holderNormOn β Set.univ bumpKernel :=
    lt_of_lt_of_le one_pos (one_le_holderNormOn_bumpKernel hβ)
  let V : ℝ := R / holderNormOn β Set.univ bumpKernel
  have hV_pos : 0 < V := div_pos hR hKnorm_pos
  let r : ℝ := (2 / V) ^ (1 / β) * (C / (n : ℝ)) ^ (1 / (2 * β + 1))
  have hr_pos : 0 < r := by
    have h1 : 0 < (2 / V) ^ (1 / β) := Real.rpow_pos_of_pos (div_pos zero_lt_two hV_pos) _
    have h2 : 0 < (C / (n : ℝ)) ^ (1 / (2 * β + 1)) :=
      Real.rpow_pos_of_pos (div_pos hC hn_pos) _
    exact mul_pos h1 h2
  have hr_le_one : r ≤ 1 := by
    have hn' : max 1 (Nat.ceil (C * (2 / V) ^ ((2 * β + 1) / β))) ≤ n := by
      simpa only [gwnMadThreshold_def, V] using hn
    have hceil_le : C * (2 / V) ^ ((2 * β + 1) / β) ≤ (n : ℝ) :=
      Nat.ceil_le.mp (le_trans (le_max_right 1 _) hn')
    have hCn_le : C / (n : ℝ) ≤ (V / 2) ^ ((2 * β + 1) / β) := by
      rw [div_le_iff₀ hn_pos]
      have hV2_pos : 0 < 2 / V := div_pos zero_lt_two hV_pos
      have hinv : (V / 2) ^ ((2 * β + 1) / β) = ((2 / V) ^ ((2 * β + 1) / β))⁻¹ := by
        rw [← inv_div 2 V, Real.inv_rpow hV2_pos.le]
      rw [hinv, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hV2_pos _)]
      exact hceil_le
    have hpow_le : (C / (n : ℝ)) ^ (1 / (2 * β + 1)) ≤ (V / 2) ^ (1 / β) := by
      calc
        (C / (n : ℝ)) ^ (1 / (2 * β + 1))
            ≤ ((V / 2) ^ ((2 * β + 1) / β)) ^ (1 / (2 * β + 1)) :=
              Real.rpow_le_rpow (div_nonneg hC.le hn_pos.le) hCn_le (by positivity)
        _ = (V / 2) ^ (1 / β) := by
              rw [← Real.rpow_mul (div_nonneg hV_pos.le zero_le_two)]
              congr 1
              have h2β1 : 2 * β + 1 ≠ 0 := by positivity
              field_simp [hβ.ne', h2β1]
    have hV2_inv : (2 / V) ^ (1 / β) * (V / 2) ^ (1 / β) = 1 := by
      rw [← Real.mul_rpow (div_nonneg zero_le_two hV_pos.le) (div_nonneg hV_pos.le zero_le_two)]
      have hmul1 : (2 / V) * (V / 2) = 1 := by field_simp [hV_pos.ne']
      rw [hmul1, Real.one_rpow]
    calc
      r = (2 / V) ^ (1 / β) * (C / (n : ℝ)) ^ (1 / (2 * β + 1)) := rfl
      _ ≤ (2 / V) ^ (1 / β) * (V / 2) ^ (1 / β) :=
            mul_le_mul_of_nonneg_left hpow_le
              (Real.rpow_nonneg (div_nonneg zero_le_two hV_pos.le) _)
      _ = 1 := hV2_inv
  let ψ : ℝ := (C / (n : ℝ)) ^ (β / (2 * β + 1))
  have hr_pow_β : V * r ^ β = 2 * ψ := by
    have h1 : r ^ β =
        ((2 / V) ^ (1 / β)) ^ β * ((C / (n : ℝ)) ^ (1 / (2 * β + 1))) ^ β :=
      Real.mul_rpow (Real.rpow_nonneg (div_nonneg zero_le_two hV_pos.le) _)
        (Real.rpow_nonneg (div_nonneg hC.le hn_pos.le) _)
    have h2 : ((2 / V) ^ (1 / β)) ^ β = 2 / V := by
      rw [← Real.rpow_mul (div_nonneg zero_le_two hV_pos.le), one_div_mul_cancel hβ.ne',
        Real.rpow_one]
    have h3 : ((C / (n : ℝ)) ^ (1 / (2 * β + 1))) ^ β = ψ := by
      rw [← Real.rpow_mul (div_nonneg hC.le hn_pos.le)]
      congr 1
      ring
    rw [h1, h2, h3]
    field_simp [hV_pos.ne']
  let fθ (θ : ℝ) : ℝ → ℝ := fun x ↦ θ * V * r ^ β * bumpKernel ((x - x₀) / r)
  have hf_ball : ∀ {θ : ℝ}, |θ| ≤ 1 → fθ θ ∈ holderBall β R := fun hθ ↦
    rescale_mem_holderBall hβ hR hθ hr_pos hr_le_one hK_class hKnorm_pos
  have hf1_ball : fθ 1 ∈ holderBall β R := hf_ball (by norm_num)
  have hfm1_ball : fθ (-1) ∈ holderBall β R := hf_ball (by norm_num)
  have hf0_ball : (0 : ℝ → ℝ) ∈ holderBall β R := zero_mem_holderBall hβ R
  have hf1_val : fθ 1 x₀ = 2 * ψ := by
    simp [fθ, hr_pow_β]
  have hfm1_val : fθ (-1) x₀ = -(2 * ψ) := by
    have : fθ (-1) x₀ = -1 * (V * r ^ β) * bumpKernel ((x₀ - x₀) / r) := by
      simp [fθ, mul_assoc]
    rw [this, hr_pow_β, sub_self, zero_div, bumpKernel_zero]
    ring
  have hL2_le : ∀ {θ : ℝ}, θ ^ 2 = 1 →
      (∫ x in (0 : ℝ)..1, (fθ θ x - (0 : ℝ → ℝ) x) ^ 2) ≤
        4 * (2 / V) ^ (1 / β) * (C / (n : ℝ)) * ∫ u : ℝ, bumpKernel u ^ 2 := by
    intro θ hθ2
    have hsq_eq : ∀ x : ℝ, (fθ θ x - (0 : ℝ → ℝ) x) ^ 2 =
        (V * r ^ β) ^ 2 * bumpKernel ((x - x₀) / r) ^ 2 := fun x ↦ by
      simp only [fθ, Pi.zero_apply, sub_zero]
      calc
        (θ * V * r ^ β * bumpKernel ((x - x₀) / r)) ^ 2
            = θ ^ 2 * (V * r ^ β) ^ 2 * bumpKernel ((x - x₀) / r) ^ 2 := by ring
        _ = (V * r ^ β) ^ 2 * bumpKernel ((x - x₀) / r) ^ 2 := by rw [hθ2, one_mul]
    simp_rw [hsq_eq, intervalIntegral.integral_const_mul]
    have hker_le := intervalIntegral_bumpKernel_rescale_sq_le x₀ hr_pos
    have h_mul1 :
        (V * r ^ β) ^ 2 * ∫ x in (0 : ℝ)..1, bumpKernel ((x - x₀) / r) ^ 2 ≤
          (V * r ^ β) ^ 2 * (r * ∫ u : ℝ, bumpKernel u ^ 2) :=
      mul_le_mul_of_nonneg_left hker_le (sq_nonneg _)
    have h_alg :
        (V * r ^ β) ^ 2 * r = 4 * (2 / V) ^ (1 / β) * (C / (n : ℝ)) := by
      have hpow_sum :
          ψ ^ 2 * (C / (n : ℝ)) ^ (1 / (2 * β + 1)) = C / (n : ℝ) := by
        rw [← Real.rpow_natCast ψ 2, ← Real.rpow_mul (div_nonneg hC.le hn_pos.le)]
        dsimp [ψ]
        rw [← Real.rpow_add (div_pos hC hn_pos)]
        have hexp : β / (2 * β + 1) * 2 + 1 / (2 * β + 1) = 1 := by
          have h2β1 : 2 * β + 1 ≠ 0 := by positivity
          field_simp [h2β1]
        rw [hexp, Real.rpow_one]
      calc
        (V * r ^ β) ^ 2 * r
            = (2 * ψ) ^ 2 * ((2 / V) ^ (1 / β) * (C / (n : ℝ)) ^ (1 / (2 * β + 1))) := by
                rw [hr_pow_β]
        _ = 4 * (2 / V) ^ (1 / β) * (ψ ^ 2 * (C / (n : ℝ)) ^ (1 / (2 * β + 1))) := by ring
        _ = 4 * (2 / V) ^ (1 / β) * (C / (n : ℝ)) := by rw [hpow_sum]
    calc
      (V * r ^ β) ^ 2 * ∫ x in (0 : ℝ)..1, bumpKernel ((x - x₀) / r) ^ 2
          ≤ (V * r ^ β) ^ 2 * (r * ∫ u : ℝ, bumpKernel u ^ 2) := h_mul1
      _ = ((V * r ^ β) ^ 2 * r) * ∫ u : ℝ, bumpKernel u ^ 2 := by ring
      _ = 4 * (2 / V) ^ (1 / β) * (C / (n : ℝ)) * ∫ u : ℝ, bumpKernel u ^ 2 := by rw [h_alg]
  have hexp_ge : ∀ {θ : ℝ}, θ ^ 2 = 1 →
      Real.exp (-((2 / V) ^ (1 / β) * C * ∫ u : ℝ, bumpKernel u ^ 2)) ≤
        Real.exp (-((n : ℝ) / 4 * ∫ x in (0 : ℝ)..1, (fθ θ x - (0 : ℝ → ℝ) x) ^ 2)) := by
    intro θ hθ2
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have hmul := mul_le_mul_of_nonneg_left (hL2_le hθ2) (by positivity : 0 ≤ (n : ℝ) / 4)
    have hrhs :
        (n : ℝ) / 4 * (4 * (2 / V) ^ (1 / β) * (C / (n : ℝ)) * ∫ u : ℝ, bumpKernel u ^ 2) =
          (2 / V) ^ (1 / β) * C * ∫ u : ℝ, bumpKernel u ^ 2 := by
      field_simp [hn_pos.ne']
    rwa [hrhs] at hmul
  have hconst_prod :
      gwnMadConst β C R * (n : ℝ) ^ (-(β / (2 * β + 1))) =
        (1 / 5 : ℝ) * Real.exp (-((2 / V) ^ (1 / β) * C * ∫ u : ℝ, bumpKernel u ^ 2)) * ψ := by
    have hdiv_rpow :
        C ^ (β / (2 * β + 1)) * (n : ℝ) ^ (-(β / (2 * β + 1))) = ψ := by
      dsimp [ψ]
      rw [Real.div_rpow hC.le hn_pos.le, Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
    rw [gwnMadConst_def]
    dsimp only [V]
    rw [mul_assoc, hdiv_rpow]
  have h_apply_theta : ∀ {θ : ℝ}, |θ| ≤ 1 → θ ^ 2 = 1 → ψ ≤ |center (fθ θ) - center 0| →
      ∃ f ∈ holderBall β R,
        ENNReal.ofReal (gwnMadConst β C R * (n : ℝ) ^ (-(β / (2 * β + 1)))) ≤
          ∫⁻ γ, ENNReal.ofReal |estimator γ - center f| ∂gwnLaw (Real.sqrt n)⁻¹ f := by
    intro θ hθ1 hθ2 hdiff
    have hfθ_ball := hf_ball hθ1
    have hlb := gwn_lintegral_abs_sub_mad_lower_bound hn_pos_nat
      (memLp_two_of_mem_holderBall hfθ_ball) (memLp_two_of_mem_holderBall hf0_ball)
      (hmeas (fθ θ) hfθ_ball) (hmeas 0 hf0_ball)
    have hexp_enn :
        ENNReal.ofReal (gwnMadConst β C R * (n : ℝ) ^ (-(β / (2 * β + 1)))) ≤
          ENNReal.ofReal (1 / 5 : ℝ) *
            ENNReal.ofReal
              (Real.exp (-((n : ℝ) / 4 * ∫ x in (0 : ℝ)..1, (fθ θ x - (0 : ℝ → ℝ) x) ^ 2))) *
            ENNReal.ofReal |center (fθ θ) - center 0| := by
      rw [hconst_prod, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hexp_ge hθ2))
        zero_le) (ENNReal.ofReal_le_ofReal hdiff)
    have h_max := hexp_enn.trans hlb
    rcases le_total
        (∫⁻ γ, ENNReal.ofReal |estimator γ - center (fθ θ)| ∂gwnLaw (Real.sqrt n)⁻¹ (fθ θ))
        (∫⁻ γ, ENNReal.ofReal |estimator γ - center 0| ∂gwnLaw (Real.sqrt n)⁻¹ 0) with h0 | hθ_ge
    · rw [max_eq_right h0] at h_max
      exact ⟨0, hf0_ball, h_max⟩
    · rw [max_eq_left hθ_ge] at h_max
      exact ⟨fθ θ, hfθ_ball, h_max⟩
  rcases le_or_gt (center 0) 0 with hc0 | hc0
  · have hb1 := hbias (fθ 1) hf1_ball
    rw [hf1_val] at hb1
    have hc1_ge : ψ ≤ center (fθ 1) := by linarith [(abs_lt.mp hb1).1]
    have hdiff : ψ ≤ |center (fθ 1) - center 0| := by
      have : ψ ≤ center (fθ 1) - center 0 := by linarith
      exact this.trans (le_abs_self _)
    exact h_apply_theta (by norm_num) (by norm_num) hdiff
  · have hbm1 := hbias (fθ (-1)) hfm1_ball
    rw [hfm1_val] at hbm1
    have hcm1_le : center (fθ (-1)) ≤ -ψ := by linarith [(abs_lt.mp hbm1).2]
    have hdiff : ψ ≤ |center (fθ (-1)) - center 0| := by
      have hneg : ψ ≤ -(center (fθ (-1)) - center 0) := by linarith
      exact hneg.trans (neg_le_abs _)
    exact h_apply_theta (by norm_num) (by norm_num) hdiff

/-- **Pointwise bias–MAD lower bound under mean centering (witness form)**: for any estimator
integrable under all laws in `holderBall β R` with uniform bias strictly below
`(C / n) ^ (β / (2 * β + 1))`, there exists `f ∈ holderBall β R` whose mean-centered MAD is at
least `gwnMadConst β C R * n ^ (-(β / (2 * β + 1)))`. -/
theorem gwn_mad_lower_bound_mean_witness {β R C : ℝ} (hβ : 0 < β) (hR : 0 < R) (hC : 0 < C)
    (x₀ : ℝ) :
    0 < gwnMadConst β C R ∧ 0 < gwnMadThreshold β C R ∧
      ∀ n ≥ gwnMadThreshold β C R,
        ∀ (estimator : C(unitInterval, ℝ) → ℝ),
          (∀ f ∈ holderBall β R, Integrable estimator (gwnLaw (Real.sqrt n)⁻¹ f)) →
          (∀ f ∈ holderBall β R,
            |∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f - f x₀| <
              (C / (n : ℝ)) ^ (β / (2 * β + 1))) →
          ∃ f ∈ holderBall β R,
            gwnMadConst β C R * (n : ℝ) ^ (-(β / (2 * β + 1))) ≤
              ∫ γ, |estimator γ - ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ f|
                ∂gwnLaw (Real.sqrt n)⁻¹ f := by
  obtain ⟨hc_pos, hN_pos, hcore⟩ := gwn_mad_lower_bound_centering_witness hβ hR hC x₀
  refine ⟨hc_pos, hN_pos, fun n hn estimator hint hbias ↦ ?_⟩
  let center : (ℝ → ℝ) → ℝ := fun f ↦ ∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f
  have hmeas : ∀ f ∈ holderBall β R,
      AEStronglyMeasurable (fun γ ↦ |estimator γ - center f|) (gwnLaw (Real.sqrt n)⁻¹ f) :=
    fun f hf ↦ ((hint f hf).sub (integrable_const (center f))).abs.aestronglyMeasurable
  obtain ⟨f, hf, h_enn⟩ := hcore n hn estimator center hmeas hbias
  have h_abs_int : Integrable (fun γ ↦ |estimator γ - center f|) (gwnLaw (Real.sqrt n)⁻¹ f) :=
    ((hint f hf).sub (integrable_const (center f))).abs
  rw [← ofReal_integral_eq_lintegral_ofReal h_abs_int (ae_of_all _ fun _ ↦ abs_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)] at h_enn
  exact ⟨f, hf, h_enn⟩

/-- **Pointwise bias–MAD lower bound under mean centering (`ℝ≥0∞` supremum form)**. -/
theorem gwn_mad_lower_bound_mean_ennreal {β R C : ℝ} (hβ : 0 < β) (hR : 0 < R) (hC : 0 < C)
    (x₀ : ℝ) :
    0 < gwnMadConst β C R ∧ 0 < gwnMadThreshold β C R ∧
      ∀ n ≥ gwnMadThreshold β C R,
        ∀ (estimator : C(unitInterval, ℝ) → ℝ),
          (∀ f ∈ holderBall β R, Integrable estimator (gwnLaw (Real.sqrt n)⁻¹ f)) →
          (∀ f ∈ holderBall β R,
            |∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f - f x₀| <
              (C / (n : ℝ)) ^ (β / (2 * β + 1))) →
          ENNReal.ofReal (gwnMadConst β C R * (n : ℝ) ^ (-(β / (2 * β + 1)))) ≤
            ⨆ f ∈ holderBall β R,
              ∫⁻ γ, ENNReal.ofReal |estimator γ -
                ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ f| ∂gwnLaw (Real.sqrt n)⁻¹ f := by
  obtain ⟨hc_pos, hN_pos, hcore⟩ := gwn_mad_lower_bound_centering_witness hβ hR hC x₀
  refine ⟨hc_pos, hN_pos, fun n hn estimator hint hbias ↦ ?_⟩
  let center : (ℝ → ℝ) → ℝ := fun f ↦ ∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f
  have hmeas : ∀ f ∈ holderBall β R,
      AEStronglyMeasurable (fun γ ↦ |estimator γ - center f|) (gwnLaw (Real.sqrt n)⁻¹ f) :=
    fun f hf ↦ ((hint f hf).sub (integrable_const (center f))).abs.aestronglyMeasurable
  obtain ⟨f, hf, h_enn⟩ := hcore n hn estimator center hmeas hbias
  exact h_enn.trans (le_biSup (fun g ↦
    ∫⁻ γ, ENNReal.ofReal |estimator γ - center g| ∂gwnLaw (Real.sqrt n)⁻¹ g) hf)

/-- **Pointwise bias–MAD lower bound under mean centering (real `sSup` form)**: guarded by
`BddAbove` of the MAD family over `holderBall β R`. -/
theorem gwn_mad_lower_bound_mean {β R C : ℝ} (hβ : 0 < β) (hR : 0 < R) (hC : 0 < C) (x₀ : ℝ) :
    0 < gwnMadConst β C R ∧ 0 < gwnMadThreshold β C R ∧
      ∀ n ≥ gwnMadThreshold β C R,
        ∀ (estimator : C(unitInterval, ℝ) → ℝ),
          (∀ f ∈ holderBall β R, Integrable estimator (gwnLaw (Real.sqrt n)⁻¹ f)) →
          (∀ f ∈ holderBall β R,
            |∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f - f x₀| <
              (C / (n : ℝ)) ^ (β / (2 * β + 1))) →
          BddAbove ((fun f ↦ ∫ γ, |estimator γ -
            ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ f| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
            holderBall β R) →
          gwnMadConst β C R * (n : ℝ) ^ (-(β / (2 * β + 1))) ≤
            sSup ((fun f ↦ ∫ γ, |estimator γ -
              ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ f| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
              holderBall β R) := by
  obtain ⟨hc_pos, hN_pos, hwit⟩ := gwn_mad_lower_bound_mean_witness hβ hR hC x₀
  refine ⟨hc_pos, hN_pos, fun n hn estimator hint hbias hbdd ↦ ?_⟩
  obtain ⟨f, hf, hle⟩ := hwit n hn estimator hint hbias
  exact hle.trans (le_csSup hbdd ⟨f, hf, rfl⟩)

/-- **Pointwise bias–MAD lower bound with `sSup`-form bias hypothesis** (explicitly guarded by
`BddAbove`). -/
theorem gwn_mad_lower_bound_mean_of_sSup_bias {β R C : ℝ} (hβ : 0 < β) (hR : 0 < R) (hC : 0 < C)
    (x₀ : ℝ) :
    0 < gwnMadConst β C R ∧ 0 < gwnMadThreshold β C R ∧
      ∀ n ≥ gwnMadThreshold β C R,
        ∀ (estimator : C(unitInterval, ℝ) → ℝ),
          (∀ f ∈ holderBall β R, Integrable estimator (gwnLaw (Real.sqrt n)⁻¹ f)) →
          BddAbove ((fun f ↦ |∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f - f x₀|) ''
            holderBall β R) →
          sSup ((fun f ↦ |∫ γ, estimator γ ∂gwnLaw (Real.sqrt n)⁻¹ f - f x₀|) ''
            holderBall β R) < (C / (n : ℝ)) ^ (β / (2 * β + 1)) →
          BddAbove ((fun f ↦ ∫ γ, |estimator γ -
            ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ f| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
            holderBall β R) →
          gwnMadConst β C R * (n : ℝ) ^ (-(β / (2 * β + 1))) ≤
            sSup ((fun f ↦ ∫ γ, |estimator γ -
              ∫ γ', estimator γ' ∂gwnLaw (Real.sqrt n)⁻¹ f| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
              holderBall β R) := by
  obtain ⟨hc_pos, hN_pos, hmain⟩ := gwn_mad_lower_bound_mean hβ hR hC x₀
  refine ⟨hc_pos, hN_pos, fun n hn estimator hint hbdd_bias hbias_sup hbdd_mad ↦ ?_⟩
  refine hmain n hn estimator hint (fun f hf ↦ ?_) hbdd_mad
  exact lt_of_le_of_lt (le_csSup hbdd_bias ⟨f, hf, rfl⟩) hbias_sup

/-- **Pointwise bias–MAD lower bound under median centering (witness form)**: for any estimator and
median family satisfying `HasMedian` with uniform median bias below `(C / n) ^ (β / (2 * β + 1))`,
some `f ∈ holderBall β R` achieves the `gwnMadConst β C R * n ^ (-(β / (2 * β + 1)))` MAD lower
bound. -/
theorem gwn_mad_lower_bound_median_witness {β R C : ℝ} (hβ : 0 < β) (hR : 0 < R) (hC : 0 < C)
    (x₀ : ℝ) :
    0 < gwnMadConst β C R ∧ 0 < gwnMadThreshold β C R ∧
      ∀ n ≥ gwnMadThreshold β C R,
        ∀ (estimator : C(unitInterval, ℝ) → ℝ) (med : (ℝ → ℝ) → ℝ),
          (∀ f ∈ holderBall β R, HasMedian (gwnLaw (Real.sqrt n)⁻¹ f) estimator (med f)) →
          (∀ f ∈ holderBall β R,
            Integrable (fun γ ↦ |estimator γ - med f|) (gwnLaw (Real.sqrt n)⁻¹ f)) →
          (∀ f ∈ holderBall β R, |med f - f x₀| < (C / (n : ℝ)) ^ (β / (2 * β + 1))) →
          ∃ f ∈ holderBall β R,
            gwnMadConst β C R * (n : ℝ) ^ (-(β / (2 * β + 1))) ≤
              ∫ γ, |estimator γ - med f| ∂gwnLaw (Real.sqrt n)⁻¹ f := by
  obtain ⟨hc_pos, hN_pos, hcore⟩ := gwn_mad_lower_bound_centering_witness hβ hR hC x₀
  refine ⟨hc_pos, hN_pos, fun n hn estimator med _ hint hbias ↦ ?_⟩
  obtain ⟨f, hf, h_enn⟩ :=
    hcore n hn estimator med (fun g hg ↦ (hint g hg).aestronglyMeasurable) hbias
  rw [← ofReal_integral_eq_lintegral_ofReal (hint f hf) (ae_of_all _ fun _ ↦ abs_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)] at h_enn
  exact ⟨f, hf, h_enn⟩

/-- **Pointwise bias–MAD lower bound under median centering (real `sSup` form)**: guarded by
`BddAbove` of the median-centered MAD family over `holderBall β R`. -/
theorem gwn_mad_lower_bound_median {β R C : ℝ} (hβ : 0 < β) (hR : 0 < R) (hC : 0 < C) (x₀ : ℝ) :
    0 < gwnMadConst β C R ∧ 0 < gwnMadThreshold β C R ∧
      ∀ n ≥ gwnMadThreshold β C R,
        ∀ (estimator : C(unitInterval, ℝ) → ℝ) (med : (ℝ → ℝ) → ℝ),
          (∀ f ∈ holderBall β R, HasMedian (gwnLaw (Real.sqrt n)⁻¹ f) estimator (med f)) →
          (∀ f ∈ holderBall β R,
            Integrable (fun γ ↦ |estimator γ - med f|) (gwnLaw (Real.sqrt n)⁻¹ f)) →
          (∀ f ∈ holderBall β R, |med f - f x₀| < (C / (n : ℝ)) ^ (β / (2 * β + 1))) →
          BddAbove ((fun f ↦ ∫ γ, |estimator γ - med f| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
            holderBall β R) →
          gwnMadConst β C R * (n : ℝ) ^ (-(β / (2 * β + 1))) ≤
            sSup ((fun f ↦ ∫ γ, |estimator γ - med f| ∂gwnLaw (Real.sqrt n)⁻¹ f) ''
              holderBall β R) := by
  obtain ⟨hc_pos, hN_pos, hwit⟩ := gwn_mad_lower_bound_median_witness hβ hR hC x₀
  refine ⟨hc_pos, hN_pos, fun n hn estimator med hmed hint hbias hbdd ↦ ?_⟩
  obtain ⟨f, hf, hle⟩ := hwit n hn estimator med hmed hint hbias
  exact hle.trans (le_csSup hbdd ⟨f, hf, rfl⟩)

/-- **Pointwise bias–MAD lower bound (canonical quantile median in `ℝ≥0∞`, no integrability
required)**: specializes to the measurable median
`med f = ((gwnLaw (Real.sqrt n)⁻¹ f).map estimator).quantile (1 / 2)` for arbitrary measurable
estimators `estimator : C(unitInterval, ℝ) → ℝ`. -/
theorem gwn_mad_lower_bound_quantile_median_ennreal {β R C : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hC : 0 < C) (x₀ : ℝ) :
    0 < gwnMadConst β C R ∧ 0 < gwnMadThreshold β C R ∧
      ∀ n ≥ gwnMadThreshold β C R,
        ∀ (estimator : C(unitInterval, ℝ) → ℝ),
          Measurable estimator →
          (∀ f ∈ holderBall β R,
            |((gwnLaw (Real.sqrt n)⁻¹ f).map estimator).quantile (1 / 2) - f x₀| <
              (C / (n : ℝ)) ^ (β / (2 * β + 1))) →
          ENNReal.ofReal (gwnMadConst β C R * (n : ℝ) ^ (-(β / (2 * β + 1)))) ≤
            ⨆ f ∈ holderBall β R,
              ∫⁻ γ, ENNReal.ofReal
                |estimator γ - ((gwnLaw (Real.sqrt n)⁻¹ f).map estimator).quantile (1 / 2)|
                ∂gwnLaw (Real.sqrt n)⁻¹ f := by
  obtain ⟨hc_pos, hN_pos, hcore⟩ := gwn_mad_lower_bound_centering_witness hβ hR hC x₀
  refine ⟨hc_pos, hN_pos, fun n hn estimator hest hbias ↦ ?_⟩
  let med : (ℝ → ℝ) → ℝ := fun f ↦ ((gwnLaw (Real.sqrt n)⁻¹ f).map estimator).quantile (1 / 2)
  have hmeas : ∀ f ∈ holderBall β R,
      AEStronglyMeasurable (fun γ ↦ |estimator γ - med f|) (gwnLaw (Real.sqrt n)⁻¹ f) :=
    fun _ _ ↦ ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.comp
      hest).aestronglyMeasurable
  obtain ⟨f, hf, h_enn⟩ := hcore n hn estimator med hmeas hbias
  exact h_enn.trans (le_biSup (fun g ↦
    ∫⁻ γ, ENNReal.ofReal |estimator γ - med g| ∂gwnLaw (Real.sqrt n)⁻¹ g) hf)

end TheoremMadLowerBound

end Papers.arxiv_2303_11706
