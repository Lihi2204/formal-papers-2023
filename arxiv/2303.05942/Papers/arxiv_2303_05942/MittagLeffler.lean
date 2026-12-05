module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicPartialFraction
public import Papers.arxiv_2303_05942.GreenFunctions
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Mittag-Leffler Hyperbolic Series Expansions via Brownian Motion

Section 5 (`main.tex:640-705`) of Salminen and Vignat (`arXiv:2303.05942v1`), deducing the four
Mittag-Leffler partial-fraction expansions of $\coth z$, $1 / \sinh z$, $\tanh z$, and
$1 / \cosh z$ (Theorem `MiLe`: `(ml1)`–`(ml4)`) from the reflected and killed Brownian Green
function identities `(RBMG2)` and `(KBMG2)` together with the killed Brownian exit-time survival
identity `(exit1)` and independent exponential killing identities `(cosh1)` and `(cosh2)`.

## Main declarations

* `Papers.«arxiv-2303.05942».killedExitTime`,
  `Papers.«arxiv-2303.05942».probReal_killedExitTime_gt_eq_setIntegral`,
  `Papers.«arxiv-2303.05942».probReal_killedExitTime_gt_of_isBrownianReal`: first exit time $H$
  from $(-1, 1)$ (`(HH)`) and survival probability identity `(exit1)`.
* `Papers.«arxiv-2303.05942».setIntegral_two_mul_pY_zero_eq_tsum`: spectral survival series for
  $\int_{-1}^1 2 p_Y(t; 0, y)\,dy$.
* `Papers.«arxiv-2303.05942».probReal_expTime_lt_killedExitTime`,
  `Papers.«arxiv-2303.05942».integral_exp_mul_survival_eq_greenY`,
  `Papers.«arxiv-2303.05942».integral_two_mul_alpha_mul_greenY_zero_eq_one_sub_inv_cosh`,
  `Papers.«arxiv-2303.05942».integral_two_mul_alpha_mul_greenY_zero_eq_tsum`,
  `Papers.«arxiv-2303.05942».cosh1_eq_cosh2`: probabilistic and analytic forms of `(cosh1)` and
  `(cosh2)`.
* `Papers.«arxiv-2303.05942».mittagLeffler_coth_via_RBM`,
  `Papers.«arxiv-2303.05942».mittagLeffler_csch_via_RBM`,
  `Papers.«arxiv-2303.05942».mittagLeffler_tanh_via_KBM`,
  `Papers.«arxiv-2303.05942».mittagLeffler_sech_via_KBM`,
  `Papers.«arxiv-2303.05942».hasSum_ml4_paired`,
  `Papers.«arxiv-2303.05942».erratum_ml4_not_summable`: Theorem `MiLe` (`(ml1)`–`(ml4)`) proved
  directly via Brownian Green functions, paired summability of `(ml4)`, and sharpness of
  conditional convergence in `(ml4)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.05942v1`, Section 5,
lines 640–705: Theorem `MiLe` at lines 643–665 with `(ml1)`–`(ml4)`, `(HH)` at line 674,
`(exit1)` at line 679, `(cosh1)` at lines 683–692, and `(cosh2)` at lines 695–703).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2303_05942

/-! ### 1. Killed Brownian Exit Time `H` and Survival Formula (`(HH)`, `(exit1)`) -/

/-- First exit time $H = \inf\{t \ge 0 : x + W_t \notin (-1, 1)\}$ of one-dimensional Brownian
motion started at $x$ from $(-1, 1)$. -/
def killedExitTime {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  MeasureTheory.firstExitTime (fun s ω ↦ x + W s ω) (Set.Ioo (-1 : ℝ) 1) ω

/-- Definitional unfolding of `killedExitTime`. -/
theorem killedExitTime_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (x : ℝ) :
    killedExitTime W x =
      MeasureTheory.firstExitTime (fun s ω ↦ x + W s ω) (Set.Ioo (-1 : ℝ) 1) := by rfl

/-- Pointwise evaluation of `killedExitTime`. -/
@[simp]
theorem killedExitTime_apply {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) :
    killedExitTime W x ω =
      MeasureTheory.firstExitTime (fun s ω ↦ x + W s ω) (Set.Ioo (-1 : ℝ) 1) ω := by rfl

/-- Borel measurability of `killedExitTime W x` when `W` has measurable marginals and continuous
paths. -/
theorem measurable_killedExitTime {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ s : ℝ≥0, Measurable (W s)) (hcont : ∀ ω, Continuous (W · ω)) (x : ℝ) :
    Measurable (killedExitTime W x) :=
  MeasureTheory.measurable_firstExitTime (fun s ↦ measurable_const.add (hmeas s))
    (fun ω ↦ continuous_const.add (hcont ω)) isOpen_Ioo

private lemma sin_nat_add_one_mul_pi_div_two_ml (k : ℕ) :
    Real.sin ((k + 1 : ℝ) * Real.pi / 2) =
      if Even k then (-1 : ℝ) ^ (k / 2) else 0 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : Even (m + m) := ⟨m, rfl⟩
    have hdiv : (m + m) / 2 = m := by omega
    simp only [hev, ↓reduceIte, hdiv]
    rw [show ((m + m : ℕ) + 1 : ℝ) * Real.pi / 2 =
        Real.pi / 2 + (m : ℝ) * Real.pi by push_cast; ring,
      Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
  · have hodd : ¬ Even (2 * m + 1) := by intro h; obtain ⟨j, hj⟩ := h; omega
    simp only [hodd, ↓reduceIte]
    rw [show ((2 * m + 1 : ℕ) + 1 : ℝ) * Real.pi / 2 = ((m + 1 : ℕ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_nat_mul_pi]

private lemma tsum_nat_even_odd_ml {f : ℕ → ℝ} (hf : Summable f) :
    ∑' k : ℕ, f k = (∑' n : ℕ, f (2 * n)) + ∑' n : ℕ, f (2 * n + 1) := by
  have he : Summable fun n : ℕ ↦ f (2 * n) :=
    hf.comp_injective (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))
  have ho : Summable fun n : ℕ ↦ f (2 * n + 1) :=
    hf.comp_injective ((add_left_injective 1).comp
      (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0)))
  exact (he.hasSum.even_add_odd ho.hasSum).tsum_eq

private lemma summable_exp_neg_eigenval {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℕ ↦ Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) := by
  have hc : 0 < Real.pi ^ 2 * t / 8 := by positivity
  refine ((summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).comp_injective
    (add_left_injective 1)).of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hsq : ((k + 1 : ℕ) : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by
    push_cast; nlinarith
  nlinarith

private lemma continuous_two_mul_pY_right (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Continuous fun y : ℝ ↦ 2 * pY t x y := by
  have heq : (fun y : ℝ ↦ 2 * pY t x y) = fun y : ℝ ↦
      ∑' k : ℕ, Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2) := by
    ext y
    rw [spectral_rep_KBM x y ht]; ring
  rw [heq]
  refine continuous_tsum (fun k ↦ by fun_prop) (summable_exp_neg_eigenval ht) fun k y ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)| ≤ 1 := Real.abs_sin_le_one _
  calc Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        |Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2)| *
        |Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)|
      ≤ Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) * 1 * 1 := by gcongr
    _ = Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) := by ring

/-- Survival probability identity for Brownian motion started at $x \in [-1, 1]$ and killed upon
exiting $(-1, 1)$: for $t > 0$, $\mathbb{P}(H > t \mid Y_0 = x) = \int_{-1}^1 2 p_Y(t; x, y)\,dy$.
-/
theorem probReal_killedExitTime_gt_eq_setIntegral
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | (t : WithTop ℝ≥0) < killedExitTime W x ω} =
      ∫ y in Set.Ioo (-1 : ℝ) 1, 2 * pY t x y := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hlaw := congrArg (fun μ : Measure ℝ ↦ μ Set.univ)
    (killedBrownian_eq_withDensity_of_mem_Icc hW hcont hx ht)
  have hmeas_Xt : Measurable (fun ω ↦ x + W t ω) :=
    measurable_const.add ((hW.adapted t).mono (ℱ.le t) le_rfl)
  rw [killedBrownianLaw_apply, Measure.map_apply hmeas_Xt MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    at hlaw
  have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (-1 : ℝ) 1)] fun y : ℝ ↦ 2 * pY t x y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact mul_nonneg zero_le_two (pY_nonneg_of_mem_Icc ht_pos hx ⟨hy.1.le, hy.2.le⟩)
  have hmeas_y : AEStronglyMeasurable (fun y : ℝ ↦ 2 * pY t x y)
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    (continuous_two_mul_pY_right x ht_pos).aestronglyMeasurable
  rw [measureReal_def, show {ω | (t : WithTop ℝ≥0) < killedExitTime W x ω} =
      {ω | (t : WithTop ℝ≥0) < MeasureTheory.firstExitTime (fun s ω ↦ x + W s ω)
        (Set.Ioo (-1) 1) ω} from rfl,
    hlaw, ← integral_eq_lintegral_of_nonneg_ae hnn hmeas_y]

/-- Filtration-free survival probability identity for everywhere-continuous Brownian motion
`IsBrownianReal W P` started at `x ∈ [-1, 1]`. -/
theorem probReal_killedExitTime_gt_of_isBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsBrownianReal W P) (hmeas : ∀ s : ℝ≥0, Measurable (W s))
    (hcont : ∀ ω, Continuous (W · ω))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ≥0} (ht : 0 < t) :
    P.real {ω | (t : WithTop ℝ≥0) < killedExitTime W x ω} =
      ∫ y in Set.Ioo (-1 : ℝ) 1, 2 * pY t x y :=
  probReal_killedExitTime_gt_eq_setIntegral
    (hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
      fun s ↦ (hmeas s).stronglyMeasurable) hcont hx ht

/-! ### 2. Spectral Survival Series and Exponential Killing (`(cosh1)`, `(cosh2)`) -/

private lemma setIntegral_Ioo_sin_mode (k : ℕ) :
    ∫ y in Set.Ioo (-1 : ℝ) 1, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2) =
      (2 / ((k + 1 : ℝ) * Real.pi)) * (1 - (-1 : ℝ) ^ (k + 1)) := by
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let c : ℝ := (k + 1 : ℝ) * Real.pi / 2
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hderiv : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ -(Real.cos (c * (u + 1)) / c))
        (Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)) y := fun y _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ c * (u + 1)) c y := by
      simpa using ((hasDerivAt_id y).add_const (1 : ℝ)).const_mul c
    have hcos := (Real.hasDerivAt_cos (c * (y + 1))).comp y hlin
    refine (hcos.div_const c).neg.congr_deriv ?_
    have harg : c * (y + 1) = (k + 1 : ℝ) * Real.pi * (y + 1) / 2 := by dsimp [c]; ring
    rw [harg]; field_simp [hc]
  have hint : IntervalIntegrable (fun y : ℝ ↦ Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2))
      volume (-1) 1 := (by fun_prop : Continuous _).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : c * (1 + 1) = ((k + 1 : ℕ) : ℝ) * Real.pi := by dsimp [c]; push_cast; ring
  have h0 : c * (-1 + 1) = 0 := by ring
  rw [h1, h0, Real.cos_nat_mul_pi, Real.cos_zero]
  dsimp [c]
  field_simp [Real.pi_ne_zero, (show (k : ℝ) + 1 ≠ 0 by positivity)]
  ring

private lemma abs_setIntegral_Ioo_sin_mode_le (k : ℕ) :
    |∫ y in Set.Ioo (-1 : ℝ) 1, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)| ≤
      4 / ((k + 1 : ℝ) * Real.pi) := by
  rw [setIntegral_Ioo_sin_mode k, abs_mul,
    abs_of_pos (by positivity : 0 < 2 / ((k + 1 : ℝ) * Real.pi))]
  have hpow : |1 - (-1 : ℝ) ^ (k + 1)| ≤ 2 := by
    rcases neg_one_pow_eq_or ℝ (k + 1) with h | h <;> rw [h] <;> norm_num
  calc (2 / ((k + 1 : ℝ) * Real.pi)) * |1 - (-1 : ℝ) ^ (k + 1)|
      ≤ (2 / ((k + 1 : ℝ) * Real.pi)) * 2 := by gcongr
    _ = 4 / ((k + 1 : ℝ) * Real.pi) := by ring

private lemma setIntegral_two_mul_pY_eq_tsum (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ y in Set.Ioo (-1 : ℝ) 1, 2 * pY t x y =
      ∑' k : ℕ, Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        (∫ y in Set.Ioo (-1 : ℝ) 1, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)) := by
  have heq : ∀ y : ℝ, 2 * pY t x y =
      ∑' k : ℕ, Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2) := fun y ↦ by
    rw [spectral_rep_KBM x y ht]; ring
  simp_rw [heq]
  let F : ℕ → ℝ → ℝ := fun k y ↦
    Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := fun k ↦
    (by fun_prop : Continuous (F k)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hF_sum : Summable fun k : ℕ ↦ ∫ y in Set.Ioo (-1 : ℝ) 1, ‖F k y‖ := by
    refine ((summable_exp_neg_eigenval ht).mul_left 2).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hb : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        ‖F k y‖ ≤ Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) := fun y _ ↦ by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
            |Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2)| *
            |Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)|
          ≤ Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) * 1 * 1 := by
              gcongr <;> exact Real.abs_sin_le_one _
        _ = Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) := by ring
    exact (setIntegral_mono_on (hF_int k).norm (integrableOn_const (by simp))
      measurableSet_Ioo hb).trans_eq (by simp; ring)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact tsum_congr fun k ↦ integral_const_mul _ _

/-- Spectral survival series at starting point `x = 0`: for `t > 0`,
`∫ y in Ioo (-1) 1, 2 * pY t 0 y =
  ∑' n : ℕ, (-1)^n * (4 / ((2 * n + 1) * π)) * exp (-((2 * n + 1)^2 * π^2 / 8) * t)`. -/
theorem setIntegral_two_mul_pY_zero_eq_tsum {t : ℝ} (ht : 0 < t) :
    ∫ y in Set.Ioo (-1 : ℝ) 1, 2 * pY t 0 y =
      ∑' n : ℕ, (-1 : ℝ) ^ n * (4 / ((2 * (n : ℝ) + 1) * Real.pi)) *
        Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t) := by
  rw [setIntegral_two_mul_pY_eq_tsum 0 ht]
  have hs : Summable fun k : ℕ ↦
      Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.sin ((k + 1 : ℝ) * Real.pi * (0 + 1) / 2) *
        (∫ y in Set.Ioo (-1 : ℝ) 1, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)) := by
    refine ((summable_exp_neg_eigenval ht).mul_right 4).of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |Real.sin ((k + 1 : ℝ) * Real.pi * (0 + 1) / 2)| ≤ 1 := Real.abs_sin_le_one _
    have h2 : |∫ y in Set.Ioo (-1 : ℝ) 1, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)| ≤ 4 := by
      refine (abs_setIntegral_Ioo_sin_mode_le k).trans ?_
      have hkpi : 1 ≤ (k + 1 : ℝ) * Real.pi := by nlinarith [Real.pi_gt_three]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    calc Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
          |Real.sin ((k + 1 : ℝ) * Real.pi * (0 + 1) / 2)| *
          |∫ y in Set.Ioo (-1 : ℝ) 1, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)|
        ≤ Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) * 1 * 4 := by gcongr
      _ = Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) * 4 := by ring
  rw [tsum_nat_even_odd_ml hs]
  have hodd : (∑' n : ℕ,
      Real.exp (-(((2 * n + 1 : ℕ) + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.sin (((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * (0 + 1) / 2) *
        (∫ y in Set.Ioo (-1 : ℝ) 1,
          Real.sin (((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * (y + 1) / 2))) = 0 := by
    have h0 : (fun n : ℕ ↦
        Real.exp (-(((2 * n + 1 : ℕ) + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
          Real.sin (((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * (0 + 1) / 2) *
          (∫ y in Set.Ioo (-1 : ℝ) 1,
            Real.sin (((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * (y + 1) / 2))) = 0 := by
      ext n
      have hsin : Real.sin (((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * (0 + 1) / 2) = 0 := by
        rw [zero_add, mul_one, sin_nat_add_one_mul_pi_div_two_ml (2 * n + 1)]
        have hne : ¬ Even (2 * n + 1) := by intro ⟨j, hj⟩; omega
        simp [hne]
      rw [hsin, mul_zero, zero_mul, Pi.zero_apply]
    rw [h0]; exact tsum_zero
  rw [hodd, add_zero]
  refine tsum_congr fun n ↦ ?_
  rw [zero_add, mul_one, sin_nat_add_one_mul_pi_div_two_ml (2 * n)]
  have hev : Even (2 * n) := ⟨n, by omega⟩
  simp only [hev, ↓reduceIte, Nat.mul_div_right n two_pos]
  rw [setIntegral_Ioo_sin_mode (2 * n)]
  have hp : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  rw [hp]; push_cast; ring

/-- Fubini identity connecting the exponentially discounted survival integral to the spatial Green
function integral for all `x : ℝ` and `α > 0`. -/
theorem integral_exp_mul_survival_eq_greenY {α : ℝ} (hα : 0 < α) (x : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), α * Real.exp (-α * t) *
        (∫ y in Set.Ioo (-1 : ℝ) 1, 2 * pY t x y) =
      ∫ y in (-1 : ℝ)..1, 2 * α * greenY α x y := by
  have hlhs_congr : Set.EqOn
      (fun t : ℝ ↦ α * Real.exp (-α * t) * (∫ y in Set.Ioo (-1 : ℝ) 1, 2 * pY t x y))
      (fun t : ℝ ↦ ∑' k : ℕ,
        (α * Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          (∫ y in Set.Ioo (-1 : ℝ) 1, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2))) *
          Real.exp (-((α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)))
      (Set.Ioi (0 : ℝ)) := fun t ht ↦ by
    dsimp only
    rw [setIntegral_two_mul_pY_eq_tsum x ht, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hexp : Real.exp (-α * t) * Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) =
        Real.exp (-((α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination α * Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
      (∫ y in Set.Ioo (-1 : ℝ) 1, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)) * hexp
  rw [setIntegral_congr_fun measurableSet_Ioi hlhs_congr]
  let G : ℕ → ℝ → ℝ := fun k t ↦
    (α * Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
      (∫ y in Set.Ioo (-1 : ℝ) 1, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2))) *
      Real.exp (-(α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)
  have hG_int : ∀ k : ℕ, Integrable (G k) (volume.restrict (Set.Ioi (0 : ℝ))) := fun k ↦
    (integrableOn_exp_neg_mul_Ioi (by positivity :
      0 < α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)).const_mul _
  have hG_sum : Summable fun k : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖G k t‖ := by
    have hp : Summable fun k : ℕ ↦
        (32 * α / Real.pi ^ 3) * (1 / ((k : ℝ) + 1) ^ 3) := by
      refine Summable.mul_left _ ?_
      have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)
      rw [← summable_nat_add_iff 1] at h
      simpa [one_div] using h
    refine hp.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    let lam_k : ℝ := α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8
    have hlam_pos : 0 < lam_k := by dsimp [lam_k]; positivity
    have hnorm_G : ∀ t : ℝ, ‖G k t‖ =
        |α * Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          (∫ y in Set.Ioo (-1 : ℝ) 1, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2))| *
          Real.exp (-lam_k * t) := fun t ↦ by
      dsimp only [G, lam_k]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simp_rw [hnorm_G]
    rw [integral_const_mul, integral_Ioi_exp_neg_mul hlam_pos, one_div]
    have hc_le : |α * Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          (∫ y in Set.Ioo (-1 : ℝ) 1, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2))| ≤
        α * 1 * (4 / ((k + 1 : ℝ) * Real.pi)) := by
      rw [abs_mul, abs_mul, abs_of_pos hα]
      gcongr
      · exact Real.abs_sin_le_one _
      · exact abs_setIntegral_Ioo_sin_mode_le k
    have hlam_ge : (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8 ≤ lam_k := by dsimp [lam_k]; linarith
    have hinv_le : lam_k⁻¹ ≤ 8 / ((k + 1 : ℝ) ^ 2 * Real.pi ^ 2) := by
      rw [inv_eq_one_div]
      exact (div_le_div_iff₀ hlam_pos (by positivity)).mpr (by linarith)
    calc |α * Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
            (∫ y in Set.Ioo (-1 : ℝ) 1, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2))| *
            lam_k⁻¹
        ≤ (α * 1 * (4 / ((k + 1 : ℝ) * Real.pi))) *
            (8 / ((k + 1 : ℝ) ^ 2 * Real.pi ^ 2)) :=
            mul_le_mul hc_le hinv_le (inv_nonneg.mpr hlam_pos.le) (by positivity)
      _ = (32 * α / Real.pi ^ 3) * (1 / ((k : ℝ) + 1) ^ 3) := by
            field_simp [Real.pi_ne_zero]; ring
  have hlhs_congr2 : Set.EqOn
      (fun t : ℝ ↦ ∑' k : ℕ,
        (α * Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
          (∫ y in Set.Ioo (-1 : ℝ) 1, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2))) *
          Real.exp (-((α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t)))
      (fun t : ℝ ↦ ∑' k : ℕ, G k t) (Set.Ioi 0) :=
    fun t _ ↦ tsum_congr fun k ↦ by dsimp [G]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hlhs_congr2,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum]
  have hlhs_val : (∑' k : ℕ, ∫ t in Set.Ioi (0 : ℝ), G k t) =
      ∑' k : ℕ, (α / (α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
        Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        (∫ y in Set.Ioo (-1 : ℝ) 1, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)) := by
    refine tsum_congr fun k ↦ ?_
    dsimp only [G]
    rw [integral_const_mul, integral_Ioi_exp_neg_mul (by positivity)]
    ring
  rw [hlhs_val, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  have hgreen : ∀ y : ℝ, 2 * α * greenY α x y =
      ∑' k : ℕ, (α / (α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
        Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2) := fun y ↦ by
    rw [greenY_eq_spectral hα x y, ← mul_assoc, mul_assoc 2 α, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    ring
  simp_rw [hgreen]
  let H : ℕ → ℝ → ℝ := fun k y ↦
    (α / (α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)
  have hH_int : ∀ k : ℕ, Integrable (H k) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := fun k ↦
    (by fun_prop : Continuous (H k)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hH_sum : Summable fun k : ℕ ↦ ∫ y in Set.Ioo (-1 : ℝ) 1, ‖H k y‖ := by
    have hp : Summable fun k : ℕ ↦
        (16 * α / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
      refine Summable.mul_left _ ?_
      have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
      rw [← summable_nat_add_iff 1] at h
      simpa [one_div] using h
    refine hp.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hb : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        ‖H k y‖ ≤ (8 * α / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := fun y _ ↦ by
      dsimp only [H]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < α / (α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8))]
      have h1 : α / (α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) ≤
          α / ((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) :=
        div_le_div_of_nonneg_left hα.le (by positivity) (by linarith)
      calc (α / (α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
            |Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2)| *
            |Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)|
          ≤ (α / ((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) * 1 * 1 := by
              gcongr <;> exact Real.abs_sin_le_one _
        _ = (8 * α / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
              field_simp [Real.pi_ne_zero]
    exact (setIntegral_mono_on (hH_int k).norm (integrableOn_const (by simp))
      measurableSet_Ioo hb).trans_eq (by simp; ring)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hH_int hH_sum]
  exact (tsum_congr fun k ↦ integral_const_mul _ _).symm

/-- Probabilistic independent-exponential killing identity: for an `Exp(α)` random time `Tα`
(`α > 0`) independent of a Brownian motion `W` started at `x ∈ [-1, 1]`,
`P.real {ω | Tα ω < killedExitTime W x ω} =
  ∫ t in Ioi 0, α * exp (-α * t) * ∫ y in Ioo (-1) 1, 2 * pY t x y`. -/
theorem probReal_expTime_lt_killedExitTime
    {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {Tα : Ω → ℝ} {P : Measure Ω}
    (hW : IsBrownianReal W P) (hmeas : ∀ s : ℝ≥0, Measurable (W s))
    (hcont : ∀ ω, Continuous (W · ω))
    {α : ℝ} (hα : 0 < α) (hT_law : HasLaw Tα (expMeasure α) P)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hind : IndepFun Tα (killedExitTime W x) P) :
    P.real {ω | (Real.toNNReal (Tα ω) : WithTop ℝ≥0) < killedExitTime W x ω} =
      ∫ t in Set.Ioi (0 : ℝ), α * Real.exp (-α * t) *
        (∫ y in Set.Ioo (-1 : ℝ) 1, 2 * pY t x y) := by
  have := (hW.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let H := killedExitTime W x
  have hH_meas : Measurable H := measurable_killedExitTime hmeas hcont x
  let S : Set (ℝ × WithTop ℝ≥0) := {p | (Real.toNNReal p.1 : WithTop ℝ≥0) < p.2}
  have hS_meas : MeasurableSet S := by
    have hm1 : Measurable (fun p : ℝ × WithTop ℝ≥0 ↦ (Real.toNNReal p.1 : WithTop ℝ≥0)) :=
      WithTop.continuous_coe.measurable.comp
        (continuous_real_toNNReal.measurable.comp measurable_fst)
    exact measurableSet_lt hm1 measurable_snd
  have hev : {ω | (Real.toNNReal (Tα ω) : WithTop ℝ≥0) < H ω} =
      (fun ω ↦ (Tα ω, H ω)) ⁻¹' S := rfl
  have hprod_map : P.map (fun ω ↦ (Tα ω, H ω)) = (expMeasure α).prod (P.map H) := by
    rw [hind.map_prod_eq_prod_map_map hT_law.aemeasurable hH_meas.aemeasurable, hT_law.map_eq]
  have : IsProbabilityMeasure (P.map H) :=
    (Measure.isProbabilityMeasure_map_iff hH_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (expMeasure α) :=
    hT_law.isProbabilityMeasure_iff.mp inferInstance
  have hlin : P {ω | (Real.toNNReal (Tα ω) : WithTop ℝ≥0) < H ω} =
      ∫⁻ t, P {ω | (Real.toNNReal t : WithTop ℝ≥0) < H ω} ∂(expMeasure α) := by
    rw [hev, ← Measure.map_apply_of_aemeasurable
        (hT_law.aemeasurable.prodMk hH_meas.aemeasurable) hS_meas,
      hprod_map, ← lintegral_indicator_one hS_meas,
      MeasureTheory.lintegral_prod (S.indicator 1) (measurable_one.indicator hS_meas).aemeasurable]
    refine lintegral_congr fun t ↦ ?_
    have hsec : MeasurableSet {u : WithTop ℝ≥0 | (Real.toNNReal t : WithTop ℝ≥0) < u} :=
      measurableSet_lt measurable_const measurable_id
    have hind_eq : (fun u : WithTop ℝ≥0 ↦ S.indicator (1 : (ℝ × WithTop ℝ≥0) → ℝ≥0∞) (t, u)) =
        {u : WithTop ℝ≥0 | (Real.toNNReal t : WithTop ℝ≥0) < u}.indicator 1 := by
      ext u
      by_cases hu : (Real.toNNReal t : WithTop ℝ≥0) < u
      · rw [Set.indicator_of_mem (show (t, u) ∈ S from hu), Set.indicator_of_mem hu]; rfl
      · rw [Set.indicator_of_notMem (show (t, u) ∉ S from hu), Set.indicator_of_notMem hu]
    rw [hind_eq, lintegral_indicator_one hsec, Measure.map_apply hH_meas hsec]
    rfl
  rw [measureReal_def, hlin]
  have hae_pos := TauCeti.Probability.ae_pos_expMeasure α
  have hcongr_exp : (fun t : ℝ ↦ P {ω | (Real.toNNReal t : WithTop ℝ≥0) < H ω}) =ᵐ[expMeasure α]
      fun t : ℝ ↦ ENNReal.ofReal (∫ y in Set.Ioo (-1 : ℝ) 1, 2 * pY t x y) := by
    filter_upwards [hae_pos] with t ht
    have ht_nn : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
    have hsurv := probReal_killedExitTime_gt_of_isBrownianReal hW hmeas hcont hx ht_nn
    rw [Real.coe_toNNReal t ht.le] at hsurv
    rw [← hsurv, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  rw [lintegral_congr_ae hcongr_exp]
  let g : ℝ → ℝ := fun t ↦ ∫ y in Set.Ioo (-1 : ℝ) 1, 2 * pY t x y
  have hg_nn : ∀ᵐ t ∂(expMeasure α), 0 ≤ g t := by
    filter_upwards [hae_pos] with t ht
    exact setIntegral_nonneg measurableSet_Ioo fun y hy ↦
      mul_nonneg zero_le_two (pY_nonneg_of_mem_Icc ht hx ⟨hy.1.le, hy.2.le⟩)
  have hg_le : ∀ᵐ t ∂(expMeasure α), ‖g t‖ ≤ 1 := by
    filter_upwards [hae_pos] with t ht
    have ht_nn : 0 < Real.toNNReal t := Real.toNNReal_pos.mpr ht
    have hsurv := probReal_killedExitTime_gt_of_isBrownianReal hW hmeas hcont hx ht_nn
    rw [Real.coe_toNNReal t ht.le] at hsurv
    change ‖∫ y in Set.Ioo (-1 : ℝ) 1, 2 * pY t x y‖ ≤ 1
    rw [← hsurv, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hg_meas_Ioi : AEStronglyMeasurable g (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hcont_Ioi : ContinuousOn g (Set.Ioi 0) := fun s hs ↦ by
      have hs2 : 0 < s / 2 := half_pos hs
      have hcont_u : ContinuousOn (fun t : ℝ ↦
          ∑' k : ℕ, Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
            Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) *
            (∫ y in Set.Ioo (-1 : ℝ) 1,
              Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2))) (Set.Ioi (s / 2)) := by
        refine continuousOn_tsum (fun k ↦ by fun_prop)
          ((summable_exp_neg_eigenval hs2).mul_right 4) fun k t ht ↦ ?_
        have ht_le : s / 2 ≤ t := le_of_lt ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) ≤
            Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * (s / 2)) :=
          Real.exp_le_exp.mpr (by
            have hc : 0 ≤ (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8 := by positivity
            nlinarith)
        have h2 : |∫ y in Set.Ioo (-1 : ℝ) 1,
            Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)| ≤ 4 := by
          refine (abs_setIntegral_Ioo_sin_mode_le k).trans ?_
          have hkpi : 1 ≤ (k + 1 : ℝ) * Real.pi := by nlinarith [Real.pi_gt_three]
          exact (div_le_iff₀ (by positivity)).mpr (by linarith)
        calc Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
              |Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2)| *
              |∫ y in Set.Ioo (-1 : ℝ) 1, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)|
            ≤ Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * (s / 2)) * 1 * 4 := by
                gcongr; exact Real.abs_sin_le_one _
          _ = Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * (s / 2)) * 4 := by ring
      exact ((hcont_u s (by simp; linarith)).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs)] with t ht
            exact setIntegral_two_mul_pY_eq_tsum x ht)
        (setIntegral_two_mul_pY_eq_tsum x hs)).continuousAt
        (Ioi_mem_nhds (half_lt_self hs)) |>.continuousWithinAt
    exact hcont_Ioi.aestronglyMeasurable measurableSet_Ioi
  have hg_meas : AEStronglyMeasurable g (expMeasure α) := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi]
    exact hg_meas_Ioi.mono_ac (withDensity_absolutelyContinuous _ _)
  have hg_int : Integrable g (expMeasure α) := Integrable.of_bound hg_meas 1 hg_le
  rw [← integral_eq_lintegral_of_nonneg_ae hg_nn hg_meas,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hα g]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp only [g, smul_eq_mul]
  rw [show -(α * t) = -α * t by ring]

private lemma sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (by linarith : -u < u)]

/-- Hyperbolic evaluation `(cosh1)`: for `α > 0`,
`∫ y in (-1)..1, 2 * α * greenY α 0 y = 1 - 1 / cosh (√(2 * α))`. -/
theorem integral_two_mul_alpha_mul_greenY_zero_eq_one_sub_inv_cosh {α : ℝ} (hα : 0 < α) :
    ∫ y in (-1 : ℝ)..1, 2 * α * greenY α 0 y = 1 - 1 / Real.cosh (Real.sqrt (2 * α)) := by
  let r : ℝ := Real.sqrt (2 * α)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hcosh_pos : 0 < Real.cosh r := Real.cosh_pos r
  have hsinh_pos : 0 < Real.sinh r := sinh_pos_of_pos hr
  have h2α : 2 * α = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hsinh2 : Real.sinh (2 * r) = 2 * Real.sinh r * Real.cosh r := Real.sinh_two_mul r
  have hcont_g : ContinuousOn (fun y : ℝ ↦ 2 * α * greenY α 0 y) (Set.Icc (-1 : ℝ) 1) := by
    have heq : ∀ y : ℝ, 2 * α * greenY α 0 y =
        ∑' k : ℕ, (α / (α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
          Real.sin ((k + 1 : ℝ) * Real.pi * (0 + 1) / 2) *
          Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2) := fun y ↦ by
      rw [greenY_eq_spectral hα 0 y, ← mul_assoc, mul_assoc 2 α, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by ring
    simp_rw [heq]
    refine (continuous_tsum
      (u := fun k : ℕ ↦ (8 * α / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2))
      (fun k ↦ by fun_prop) ?_ fun k y ↦ ?_).continuousOn
    · have hp : Summable fun k : ℕ ↦ (8 * α / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
        refine Summable.mul_left _ ?_
        have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
        rw [← summable_nat_add_iff 1] at h
        simpa [one_div] using h
      exact hp
    · rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < α / (α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8))]
      have h1 : α / (α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) ≤
          α / ((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) :=
        div_le_div_of_nonneg_left hα.le (by positivity) (by linarith)
      calc (α / (α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
            |Real.sin ((k + 1 : ℝ) * Real.pi * (0 + 1) / 2)| *
            |Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)|
          ≤ (α / ((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) * 1 * 1 := by
              gcongr <;> exact Real.abs_sin_le_one _
        _ = (8 * α / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
              field_simp [Real.pi_ne_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_g.mono (Set.Icc_subset_Icc_right zero_le_one) |>.intervalIntegrable_of_Icc
      (by norm_num))
    (hcont_g.mono (Set.Icc_subset_Icc_left (by norm_num)) |>.intervalIntegrable_of_Icc
      zero_le_one)]
  have hleft_eq : Set.EqOn (fun y : ℝ ↦ 2 * α * greenY α 0 y)
      (fun y : ℝ ↦ (r / (2 * Real.cosh r)) * Real.sinh ((y + 1) * r))
      (Set.uIcc (-1 : ℝ) 0) := fun y hy ↦ by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hy
    dsimp only
    rw [greenY_eq_hyperbolic hα hy.1 hy.2 zero_le_one]
    change 2 * α * (Real.sinh ((1 - 0) * r) * Real.sinh ((y + 1) * r) /
      (r * Real.sinh (2 * r))) = _
    rw [sub_zero, one_mul, h2α, hsinh2]
    field_simp [hr.ne', hsinh_pos.ne', hcosh_pos.ne']
  have hright_eq : Set.EqOn (fun y : ℝ ↦ 2 * α * greenY α 0 y)
      (fun y : ℝ ↦ (r / (2 * Real.cosh r)) * Real.sinh ((1 - y) * r))
      (Set.uIcc (0 : ℝ) 1) := fun y hy ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hy
    dsimp only
    rw [greenY_eq_hyperbolic_of_le hα (by norm_num) hy.1 hy.2]
    change 2 * α * (Real.sinh ((1 - y) * r) * Real.sinh ((0 + 1) * r) /
      (r * Real.sinh (2 * r))) = _
    rw [zero_add, one_mul, h2α, hsinh2]
    field_simp [hr.ne', hsinh_pos.ne', hcosh_pos.ne']
  rw [intervalIntegral.integral_congr hleft_eq, intervalIntegral.integral_congr hright_eq,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hint1 : ∫ y in (-1 : ℝ)..0, Real.sinh ((y + 1) * r) = (Real.cosh r - 1) / r := by
    have hd : ∀ y ∈ Set.uIcc (-1 : ℝ) 0,
        HasDerivAt (fun u : ℝ ↦ Real.cosh ((u + 1) * r) / r)
          (Real.sinh ((y + 1) * r)) y := fun y _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ (u + 1) * r) r y :=
        (((hasDerivAt_id y).add_const (1 : ℝ)).mul_const r).congr_deriv (by ring)
      exact (hlin.cosh.div_const r).congr_deriv (by field_simp [hr.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable (-1) 0)]
    simp [sub_div]
  have hint2 : ∫ y in (0 : ℝ)..1, Real.sinh ((1 - y) * r) = (Real.cosh r - 1) / r := by
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ -(Real.cosh ((1 - u) * r) / r))
          (Real.sinh ((1 - y) * r)) y := fun y _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ (1 - u) * r) (-r) y :=
        (((hasDerivAt_id y).const_sub (1 : ℝ)).mul_const r).congr_deriv (by ring)
      exact (hlin.cosh.div_const r).neg.congr_deriv (by field_simp [hr.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    simp; ring
  rw [hint1, hint2]
  field_simp [hr.ne', hcosh_pos.ne']
  ring

/-- Spectral Green-function series `(cosh2)`: for `α > 0`,
`∫ y in (-1)..1, 2 * α * greenY α 0 y =
  ∑' n : ℕ, (-1)^n * (4 / ((2 * n + 1) * π)) * (8 * α / (8 * α + (2 * n + 1)^2 * π^2))`. -/
theorem integral_two_mul_alpha_mul_greenY_zero_eq_tsum {α : ℝ} (hα : 0 < α) :
    ∫ y in (-1 : ℝ)..1, 2 * α * greenY α 0 y =
      ∑' n : ℕ, (-1 : ℝ) ^ n * (4 / ((2 * (n : ℝ) + 1) * Real.pi)) *
        (8 * α / (8 * α + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2)) := by
  rw [← integral_exp_mul_survival_eq_greenY hα 0]
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ α * Real.exp (-α * t) * (∫ y in Set.Ioo (-1 : ℝ) 1, 2 * pY t 0 y))
      (fun t : ℝ ↦ ∑' n : ℕ,
        ((-1 : ℝ) ^ n * (4 / ((2 * (n : ℝ) + 1) * Real.pi)) * α) *
          Real.exp (-((α + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t)))
      (Set.Ioi (0 : ℝ)) := fun t ht ↦ by
    dsimp only
    rw [setIntegral_two_mul_pY_zero_eq_tsum ht, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hexp : Real.exp (-α * t) *
        Real.exp (-((2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t) =
        Real.exp (-((α + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination (-1 : ℝ) ^ n * (4 / ((2 * (n : ℝ) + 1) * Real.pi)) * α * hexp
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  let F : ℕ → ℝ → ℝ := fun n t ↦
    ((-1 : ℝ) ^ n * (4 / ((2 * (n : ℝ) + 1) * Real.pi)) * α) *
      Real.exp (-(α + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t)
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) := fun n ↦
    (integrableOn_exp_neg_mul_Ioi (by positivity :
      0 < α + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8)).const_mul _
  have hF_sum : Summable fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ := by
    have hp : Summable fun n : ℕ ↦
        (32 * α / Real.pi ^ 3) * (1 / ((n : ℝ) + 1) ^ 3) := by
      refine Summable.mul_left _ ?_
      have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)
      rw [← summable_nat_add_iff 1] at h
      simpa [one_div] using h
    refine hp.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    let lam_n : ℝ := α + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8
    have hlam_pos : 0 < lam_n := by dsimp [lam_n]; positivity
    have hnorm : ∀ t : ℝ, ‖F n t‖ =
        (4 / ((2 * (n : ℝ) + 1) * Real.pi) * α) * Real.exp (-lam_n * t) := fun t ↦ by
      dsimp only [F, lam_n]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_pos (by positivity), abs_of_pos hα, abs_of_pos (Real.exp_pos _)]
    simp_rw [hnorm]
    rw [integral_const_mul, integral_Ioi_exp_neg_mul hlam_pos, one_div]
    have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) + 1 := by
      rcases n with _ | m
      · norm_num
      · push_cast; linarith
    have hc1 : 4 / ((2 * (n : ℝ) + 1) * Real.pi) * α ≤
        4 * α / (((n : ℝ) + 1) * Real.pi) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right h2n Real.pi_pos.le)
    have hc2 : lam_n⁻¹ ≤ 8 / (((n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
      rw [inv_eq_one_div]
      refine (div_le_div_iff₀ hlam_pos (by positivity)).mpr ?_
      have hsq : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by nlinarith
      have hmul : ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      dsimp [lam_n]; linarith
    calc (4 / ((2 * (n : ℝ) + 1) * Real.pi) * α) * lam_n⁻¹
        ≤ (4 * α / (((n : ℝ) + 1) * Real.pi)) * (8 / (((n : ℝ) + 1) ^ 2 * Real.pi ^ 2)) :=
            mul_le_mul hc1 hc2 (inv_nonneg.mpr hlam_pos.le) (by positivity)
      _ = (32 * α / Real.pi ^ 3) * (1 / ((n : ℝ) + 1) ^ 3) := by
            field_simp [Real.pi_ne_zero]; ring
  have hcongr2 : Set.EqOn
      (fun t : ℝ ↦ ∑' n : ℕ,
        ((-1 : ℝ) ^ n * (4 / ((2 * (n : ℝ) + 1) * Real.pi)) * α) *
          Real.exp (-((α + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) * t)))
      (fun t : ℝ ↦ ∑' n : ℕ, F n t) (Set.Ioi 0) :=
    fun t _ ↦ tsum_congr fun n ↦ by dsimp [F]; congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr2,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun n ↦ ?_
  dsimp only [F]
  rw [integral_const_mul, integral_Ioi_exp_neg_mul (by positivity)]
  have hd1 : α + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8 ≠ 0 := by positivity
  have hd2 : 8 * α + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, (show 2 * (n : ℝ) + 1 ≠ 0 by positivity), hd1, hd2]

/-- Combined identity equating `(cosh1)` and `(cosh2)` for every `α > 0`. -/
theorem cosh1_eq_cosh2 {α : ℝ} (hα : 0 < α) :
    1 - 1 / Real.cosh (Real.sqrt (2 * α)) =
      ∑' n : ℕ, (-1 : ℝ) ^ n * (4 / ((2 * (n : ℝ) + 1) * Real.pi)) *
        (8 * α / (8 * α + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2)) :=
  (integral_two_mul_alpha_mul_greenY_zero_eq_one_sub_inv_cosh hα).symm.trans
    (integral_two_mul_alpha_mul_greenY_zero_eq_tsum hα)

/-! ### 3. Mittag-Leffler Hyperbolic Series via Brownian Green Functions (`MiLe`) -/

private lemma tsum_int_split_zero_ml {f : ℤ → ℝ} (hf : Summable f) :
    ∑' n : ℤ, f n = f 0 + ∑' k : ℕ, (f ((k : ℤ) + 1) + f (-((k : ℤ) + 1))) := by
  have hs1 : Summable (fun k : ℕ ↦ f k) := hf.comp_injective Nat.cast_injective
  have hs1' : Summable (fun k : ℕ ↦ f ((k : ℤ) + 1)) :=
    (hs1.comp_injective Nat.succ_injective).congr fun k ↦ by simp [Nat.cast_add]
  have hs2 : Summable (fun k : ℕ ↦ f (-((k : ℤ) + 1))) :=
    hf.comp_injective fun a b h ↦ by omega
  rw [tsum_of_nat_of_neg_add_one hs1 hs2, hs1.tsum_eq_zero_add, add_assoc]
  congr 1
  rw [show (∑' b : ℕ, f ((b + 1 : ℕ) : ℤ)) = ∑' b : ℕ, f ((b : ℤ) + 1) from
    tsum_congr fun b ↦ by simp [Nat.cast_add], ← hs1'.tsum_add hs2]

/-- First Mittag-Leffler expansion (`coth z`, both one-sided and bilateral series over `ℤ` for
`z ≠ 0`) derived directly from `theorem_t11_RBMG2` at `x = y = 1`. -/
theorem mittagLeffler_coth_via_RBM {z : ℝ} (hz : z ≠ 0) :
    (Real.coth z = 1 / z + 2 * z * ∑' n : ℕ, 1 / (z ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2)) ∧
    (Real.coth z = z * ∑' n : ℤ, 1 / (z ^ 2 + (n : ℝ) ^ 2 * Real.pi ^ 2)) := by
  have hpos_case : ∀ {u : ℝ}, 0 < u →
      Real.coth u = 1 / u + 2 * u * ∑' n : ℕ, 1 / (u ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
    intro u hu
    let α : ℝ := u ^ 2 / 8
    have hα : 0 < α := by dsimp [α]; positivity
    have hrbm := theorem_t11_RBMG2 hα (by norm_num : (-1 : ℝ) ≤ 1) le_rfl le_rfl
    have hsqrt : Real.sqrt (2 * α) = u / 2 := by
      dsimp [α]
      rw [show 2 * (u ^ 2 / 8) = (u / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h2sqrt : 2 * Real.sqrt (2 * α) = u := by rw [hsqrt]; ring
    have hcos_sq : ∀ n : ℕ, Real.cos ((n + 1 : ℝ) * Real.pi * (1 + 1) / 2) *
        Real.cos ((n + 1 : ℝ) * Real.pi * (1 + 1) / 2) = 1 := fun n ↦ by
      rw [show (n + 1 : ℝ) * Real.pi * (1 + 1) / 2 = ((n + 1 : ℕ) : ℝ) * Real.pi by
        push_cast; ring, Real.cos_nat_mul_pi, ← pow_two, ← pow_mul, mul_comm, pow_mul,
        neg_one_sq, one_pow]
    have hsum1 : (∑' n : ℕ, (1 / (α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (1 + 1) / 2) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (1 + 1) / 2)) =
        ∑' n : ℕ, 1 / (α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) :=
      tsum_congr fun n ↦ by rw [mul_assoc, hcos_sq n, mul_one]
    rw [hsum1, show (1 - 1 : ℝ) = 0 by ring, zero_mul, Real.cosh_zero, one_mul,
      show (1 + 1 : ℝ) * Real.sqrt (2 * α) = 2 * Real.sqrt (2 * α) by ring, h2sqrt, hsqrt] at hrbm
    have hsinh_ne : Real.sinh u ≠ 0 := (sinh_pos_of_pos hu).ne'
    have hsum_eq : (∑' n : ℕ, 1 / (α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) =
        8 * ∑' n : ℕ, 1 / (u ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp [α]
      have hd1 : u ^ 2 / 8 + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8 ≠ 0 := by positivity
      have hd2 : u ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2 ≠ 0 := by positivity
      field_simp [hd1, hd2]
    have h2α : 1 / (2 * α) = 4 / u ^ 2 := by dsimp [α]; field_simp [hu.ne']; ring
    rw [hsum_eq, h2α] at hrbm
    set S := ∑' n : ℕ, 1 / (u ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2)
    rw [Real.coth_def]
    field_simp [hu.ne', hsinh_ne] at hrbm ⊢
    linarith
  have h1 : Real.coth z =
      1 / z + 2 * z * ∑' n : ℕ, 1 / (z ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
    rcases lt_trichotomy 0 z with hz_pos | rfl | hz_neg
    · exact hpos_case hz_pos
    · exact absurd rfl hz
    · have h := hpos_case (neg_pos.mpr hz_neg)
      rw [Real.coth_neg, div_neg, neg_sq] at h
      linarith
  refine ⟨h1, ?_⟩
  rw [h1, tsum_int_split_zero_ml (Real.summable_coth_int_term hz), mul_add]
  have hf0 : z * (1 / (z ^ 2 + ((0 : ℤ) : ℝ) ^ 2 * Real.pi ^ 2)) = 1 / z := by
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero]
    field_simp [hz]
  have hpair : z * (∑' k : ℕ, (1 / (z ^ 2 + (((k : ℤ) + 1 : ℤ) : ℝ) ^ 2 * Real.pi ^ 2) +
        1 / (z ^ 2 + ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2 * Real.pi ^ 2))) =
      2 * z * ∑' n : ℕ, 1 / (z ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
    rw [show (2 * z : ℝ) = z * 2 by ring, mul_assoc]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    push_cast; rw [neg_sq]; ring
  rw [hf0, hpair]

/-- Second Mittag-Leffler expansion (`1 / sinh z`, both one-sided and bilateral series over `ℤ` for
`z ≠ 0`) derived directly from `theorem_t11_RBMG2` at `x = 1, y = -1`. -/
theorem mittagLeffler_csch_via_RBM {z : ℝ} (hz : z ≠ 0) :
    (1 / Real.sinh z =
      1 / z + 2 * z * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / (z ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2)) ∧
    (1 / Real.sinh z = z * ∑' n : ℤ, (-1 : ℝ) ^ n / (z ^ 2 + (n : ℝ) ^ 2 * Real.pi ^ 2)) := by
  have hpos_case : ∀ {u : ℝ}, 0 < u →
      1 / Real.sinh u =
        1 / u + 2 * u *
          ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / (u ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
    intro u hu
    let α : ℝ := u ^ 2 / 8
    have hα : 0 < α := by dsimp [α]; positivity
    have hrbm := theorem_t11_RBMG2 hα le_rfl (by norm_num : (-1 : ℝ) ≤ 1) le_rfl
    have hsqrt : Real.sqrt (2 * α) = u / 2 := by
      dsimp [α]
      rw [show 2 * (u ^ 2 / 8) = (u / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h2sqrt : 2 * Real.sqrt (2 * α) = u := by rw [hsqrt]; ring
    have hcos_pair : ∀ n : ℕ, Real.cos ((n + 1 : ℝ) * Real.pi * (1 + 1) / 2) *
        Real.cos ((n + 1 : ℝ) * Real.pi * (-1 + 1) / 2) = (-1 : ℝ) ^ (n + 1) := fun n ↦ by
      rw [show (-1 + 1 : ℝ) = 0 by ring, mul_zero, zero_div, Real.cos_zero, mul_one,
        show (n + 1 : ℝ) * Real.pi * (1 + 1) / 2 = ((n + 1 : ℕ) : ℝ) * Real.pi by
          push_cast; ring, Real.cos_nat_mul_pi]
    have hsum1 : (∑' n : ℕ, (1 / (α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (1 + 1) / 2) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (-1 + 1) / 2)) =
        ∑' n : ℕ, (1 / (α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) * (-1 : ℝ) ^ (n + 1) :=
      tsum_congr fun n ↦ by rw [mul_assoc, hcos_pair n]
    rw [hsum1, show (1 - 1 : ℝ) = 0 by ring, show (1 + -1 : ℝ) = 0 by ring, zero_mul,
      Real.cosh_zero, mul_one, h2sqrt, hsqrt] at hrbm
    have hsinh_ne : Real.sinh u ≠ 0 := (sinh_pos_of_pos hu).ne'
    have hsum_eq : (∑' n : ℕ, (1 / (α + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
          (-1 : ℝ) ^ (n + 1)) =
        8 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / (u ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      dsimp [α]
      have hd1 : u ^ 2 / 8 + (n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8 ≠ 0 := by positivity
      have hd2 : u ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2 ≠ 0 := by positivity
      field_simp [hd1, hd2]
    have h2α : 1 / (2 * α) = 4 / u ^ 2 := by dsimp [α]; field_simp [hu.ne']; ring
    rw [hsum_eq, h2α] at hrbm
    set S := ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / (u ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2)
    field_simp [hu.ne', hsinh_ne] at hrbm ⊢
    linarith
  have h1 : 1 / Real.sinh z =
      1 / z + 2 * z * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / (z ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
    rcases lt_trichotomy 0 z with hz_pos | rfl | hz_neg
    · exact hpos_case hz_pos
    · exact absurd rfl hz
    · have h := hpos_case (neg_pos.mpr hz_neg)
      rw [Real.sinh_neg, div_neg, div_neg, neg_sq] at h
      linarith
  refine ⟨h1, ?_⟩
  rw [h1, tsum_int_split_zero_ml (Real.summable_csch_int_term hz), mul_add]
  have hf0 : z * ((-1 : ℝ) ^ (0 : ℤ) / (z ^ 2 + ((0 : ℤ) : ℝ) ^ 2 * Real.pi ^ 2)) = 1 / z := by
    simp only [zpow_zero, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, add_zero]
    field_simp [hz]
  have hpair : z * (∑' k : ℕ,
        ((-1 : ℝ) ^ ((k : ℤ) + 1) / (z ^ 2 + (((k : ℤ) + 1 : ℤ) : ℝ) ^ 2 * Real.pi ^ 2) +
          (-1 : ℝ) ^ (-((k : ℤ) + 1)) / (z ^ 2 + ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 2 * Real.pi ^ 2))) =
      2 * z * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / (z ^ 2 + ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
    rw [show (2 * z : ℝ) = z * 2 by ring, mul_assoc]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hz1 : (-1 : ℝ) ^ ((k : ℤ) + 1) = (-1 : ℝ) ^ (k + 1) := by
      rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    have hz2 : (-1 : ℝ) ^ (-((k : ℤ) + 1)) = (-1 : ℝ) ^ (k + 1) := by
      rw [zpow_neg, hz1, inv_eq_one_div]
      rcases neg_one_pow_eq_or ℝ (k + 1) with hp | hp <;> rw [hp] <;> norm_num
    rw [hz1, hz2]
    push_cast; rw [neg_sq]; ring
  rw [hf0, hpair]

/-- Third Mittag-Leffler expansion (`tanh z` for all `z : ℝ`, indexed both from `n = 0` with
`2n + 1` and from `n = 1` with `2n - 1`) derived directly from `theorem_t11_KBMG2` at `x = y = 0`.
-/
theorem mittagLeffler_tanh_via_KBM (z : ℝ) :
    Real.tanh z = 8 * z * ∑' n : ℕ, 1 / (4 * z ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
  have hpos_case : ∀ {u : ℝ}, 0 < u →
      Real.tanh u = 8 * u * ∑' n : ℕ, 1 / (4 * u ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
    intro u hu
    let α : ℝ := u ^ 2 / 2
    have hα : 0 < α := by dsimp [α]; positivity
    have hkbm := theorem_t11_KBMG2 hα (by norm_num : (-1 : ℝ) ≤ 0) le_rfl zero_le_one
    have hsqrt : Real.sqrt (2 * α) = u := by
      dsimp [α]; rw [show 2 * (u ^ 2 / 2) = u ^ 2 by ring, Real.sqrt_sq hu.le]
    rw [hsqrt, sub_zero, zero_add, one_mul, Real.sinh_two_mul] at hkbm
    have hsinh_ne : Real.sinh u ≠ 0 := (sinh_pos_of_pos hu).ne'
    have hcosh_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have hs : Summable fun k : ℕ ↦
        (1 / (α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
          Real.sin ((k + 1 : ℝ) * Real.pi * 1 / 2) *
          Real.sin ((k + 1 : ℝ) * Real.pi * 1 / 2) := by
      have hp : Summable fun k : ℕ ↦ (8 / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
        refine Summable.mul_left _ ?_
        have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
        rw [← summable_nat_add_iff 1] at h
        simpa [one_div] using h
      refine hp.of_norm_bounded fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity)]
      have h1 : 1 / (α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) ≤
          1 / ((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      calc (1 / (α + (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
            |Real.sin ((k + 1 : ℝ) * Real.pi * 1 / 2)| *
            |Real.sin ((k + 1 : ℝ) * Real.pi * 1 / 2)|
          ≤ (1 / ((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) * 1 * 1 := by
              gcongr <;> exact Real.abs_sin_le_one _
        _ = (8 / Real.pi ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by
              field_simp [Real.pi_ne_zero]
    rw [tsum_nat_even_odd_ml hs] at hkbm
    have hodd : (∑' n : ℕ,
        (1 / (α + ((2 * n + 1 : ℕ) + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
          Real.sin (((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * 1 / 2) *
          Real.sin (((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * 1 / 2)) = 0 := by
      have h0 : (fun n : ℕ ↦
          (1 / (α + ((2 * n + 1 : ℕ) + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
            Real.sin (((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * 1 / 2) *
            Real.sin (((2 * n + 1 : ℕ) + 1 : ℝ) * Real.pi * 1 / 2)) = 0 := by
        ext n
        rw [mul_one, sin_nat_add_one_mul_pi_div_two_ml (2 * n + 1)]
        have hne : ¬ Even (2 * n + 1) := by intro ⟨j, hj⟩; omega
        simp [hne]
      rw [h0]; exact tsum_zero
    have heven : (∑' n : ℕ,
        (1 / (α + ((2 * n : ℕ) + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8)) *
          Real.sin (((2 * n : ℕ) + 1 : ℝ) * Real.pi * 1 / 2) *
          Real.sin (((2 * n : ℕ) + 1 : ℝ) * Real.pi * 1 / 2)) =
        8 * ∑' n : ℕ, 1 / (4 * u ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      rw [mul_one, sin_nat_add_one_mul_pi_div_two_ml (2 * n)]
      have hev : Even (2 * n) := ⟨n, by omega⟩
      simp only [hev, ↓reduceIte, Nat.mul_div_right n two_pos]
      have hp : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
        rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      rw [mul_assoc, hp, mul_one]
      dsimp [α]; push_cast
      have hd1 : u ^ 2 / 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8 ≠ 0 := by positivity
      have hd2 : 4 * u ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    rw [hodd, add_zero, heven] at hkbm
    set S := ∑' n : ℕ, 1 / (4 * u ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2)
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hu.ne', hsinh_ne, hcosh_ne] at hkbm ⊢
    linarith
  rcases lt_trichotomy 0 z with hz_pos | rfl | hz_neg
  · exact hpos_case hz_pos
  · simp
  · have h := hpos_case (neg_pos.mpr hz_neg)
    rw [Real.tanh_neg, neg_sq] at h
    linarith

/-- Fourth Mittag-Leffler expansion (`1 / cosh z` for all `z : ℝ` as ordered partial-sum convergence
over `Finset.range N`) derived directly from equating `(cosh1)` and `(cosh2)` (`cosh1_eq_cosh2`). -/
theorem mittagLeffler_sech_via_KBM (z : ℝ) :
    Tendsto (fun N : ℕ ↦ 4 * Real.pi * ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ n * ((2 * (n : ℝ) + 1) / (4 * z ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2)))
      atTop (𝓝 (1 / Real.cosh z)) := by
  have hleib := Real.tendsto_sum_sech 0
  rw [Real.sech_zero] at hleib
  have hleib' : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ n * (4 / ((2 * (n : ℝ) + 1) * Real.pi))) atTop (𝓝 1) := by
    refine hleib.congr fun N ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hd : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hd]; ring
  by_cases hz : z = 0
  · subst hz
    rw [Real.cosh_zero, div_one]
    refine hleib'.congr fun N ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hd : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hd]; ring
  · let α : ℝ := z ^ 2 / 2
    have hα : 0 < α := by dsimp [α]; positivity
    have hcosh12 := cosh1_eq_cosh2 hα
    have hsqrt : Real.sqrt (2 * α) = |z| := by
      dsimp [α]; rw [show 2 * (z ^ 2 / 2) = z ^ 2 by ring, Real.sqrt_sq_eq_abs]
    rw [hsqrt, Real.cosh_abs] at hcosh12
    let g : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * (4 / ((2 * (n : ℝ) + 1) * Real.pi)) *
      (8 * α / (8 * α + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2))
    have hg_sum : Summable g := by
      have hp : Summable fun n : ℕ ↦
          (32 * α / Real.pi ^ 3) * (1 / ((n : ℝ) + 1) ^ 3) := by
        refine Summable.mul_left _ ?_
        have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)
        rw [← summable_nat_add_iff 1] at h
        simpa [one_div] using h
      refine hp.of_norm_bounded fun n ↦ ?_
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity), abs_of_pos (by positivity)]
      have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) + 1 := by
        rcases n with _ | m
        · norm_num
        · push_cast; linarith
      have hc1 : 4 / ((2 * (n : ℝ) + 1) * Real.pi) ≤ 4 / (((n : ℝ) + 1) * Real.pi) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right h2n Real.pi_pos.le)
      have hc2 : 8 * α / (8 * α + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2) ≤
          8 * α / (((n : ℝ) + 1) ^ 2 * Real.pi ^ 2) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have hsq : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by nlinarith
        have hmul : ((n : ℝ) + 1) ^ 2 * Real.pi ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        linarith
      calc (4 / ((2 * (n : ℝ) + 1) * Real.pi)) *
            (8 * α / (8 * α + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2))
          ≤ (4 / (((n : ℝ) + 1) * Real.pi)) * (8 * α / (((n : ℝ) + 1) ^ 2 * Real.pi ^ 2)) :=
              mul_le_mul hc1 hc2 (by positivity) (by positivity)
        _ = (32 * α / Real.pi ^ 3) * (1 / ((n : ℝ) + 1) ^ 3) := by
              field_simp [Real.pi_ne_zero]; ring
    have hg_tend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, g n)
        atTop (𝓝 (1 - 1 / Real.cosh z)) := by
      rw [hcosh12]
      exact hg_sum.hasSum.tendsto_sum_nat
    have hdiff := hleib'.sub hg_tend
    rw [show (1 : ℝ) - (1 - 1 / Real.cosh z) = 1 / Real.cosh z by ring] at hdiff
    refine hdiff.congr fun N ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [g, α]
    have hd1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : 8 * (z ^ 2 / 2) + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 ≠ 0 := by positivity
    have hd3 : 4 * z ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hd1, hd2, hd3]; ring

/-- Paired absolute summability of the `1 / cosh z` series: grouping consecutive `(2k, 2k + 1)`
terms yields an absolutely summable series on `ℕ` with sum `1 / cosh z`. -/
theorem hasSum_ml4_paired (z : ℝ) :
    HasSum (fun k : ℕ ↦ 4 * Real.pi *
      ((4 * (k : ℝ) + 1) / (4 * z ^ 2 + (4 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) -
        (4 * (k : ℝ) + 3) / (4 * z ^ 2 + (4 * (k : ℝ) + 3) ^ 2 * Real.pi ^ 2)))
      (1 / Real.cosh z) := by
  simpa [Real.sech_def, one_div] using Real.hasSum_sech_paired z

/-- Sharpness witness for `(ml4)`: for every `z : ℝ`, the ungrouped alternating series in `(ml4)`
is not unconditionally `Summable` on `ℕ`. -/
theorem erratum_ml4_not_summable (z : ℝ) :
    ¬ Summable fun n : ℕ ↦
      (-1 : ℝ) ^ n * ((2 * (n : ℝ) + 1) / (4 * z ^ 2 + (2 * (n : ℝ) + 1) ^ 2 * Real.pi ^ 2)) :=
  Real.not_summable_sech_term z

end Papers.arxiv_2303_05942

end
end
