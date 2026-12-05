module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethungshan Shitiri, Ho-Shin Cho, "An
   $M$-ary Concentration Shift Keying with Common Detection Thresholds For Multitransmitter
   Molecular Communication", arXiv:2310.13991 (v1), https://arxiv.org/abs/2310.13991v1, DOI:
   https://doi.org/10.1109/JIOT.2024.3359999. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Three-Dimensional Free-Diffusion Molecular Communication Channel

This module formalizes the three-dimensional free-diffusion molecular communication channel model
of Shitiri and Cho (`arXiv:2310.13991v1`, Section III and Section III-A) under standard Lean
axioms.

A point transmitter at distance $y > 0$ from a fully absorbing spherical receiver of radius
$r > 0$ in an unbounded 3D medium with diffusion coefficient $D > 0$ releases molecules at
$t = 0$. The transmitter-receiver distance $Y$ follows the uniform law
`TauCeti.Probability.uniformMeasure` on $(y_{\min}, y_{\max}]$ with density
`TauCeti.Probability.uniformPDFReal`. The hitting rate $f_{\mathrm{hit}}(y, t)$ and cumulative
hit fraction $F_{\mathrm{hit}}(y, t)$ satisfy both the Fundamental Theorem of Calculus on
compact intervals $[t_1, t_2] \subset (0, \infty)$ and the improper Lebesgue integral identity
on $(0, t]$. Over symbol intervals of duration $t_{\mathrm{sym}} > 0$, the channel impulse
response $h(y, i)$ records the absorption probability in the $i$-th symbol slot.

## Main declarations

* `Papers.arxiv_2310_13991.uniformPDFReal_nonneg_of_lt`,
  `Papers.arxiv_2310_13991.uniformPDFReal_pos_of_mem`,
  `Papers.arxiv_2310_13991.intervalIntegral_uniformPDFReal`,
  `Papers.arxiv_2310_13991.integral_uniformMeasure_eq_intervalIntegral`: Bridge lemmas for
  `TauCeti.Probability.uniformMeasure` and `TauCeti.Probability.uniformPDFReal`.
* `Papers.arxiv_2310_13991.hittingRate`,
  `Papers.arxiv_2310_13991.cumulativeHitFraction`: Hitting rate $f_{\mathrm{hit}}(y, t)$ and
  cumulative hit fraction $F_{\mathrm{hit}}(y, t)$.
* `Papers.arxiv_2310_13991.hasDerivAt_cumulativeHitFraction`,
  `Papers.arxiv_2310_13991.intervalIntegral_hittingRate_eq_sub`,
  `Papers.arxiv_2310_13991.integrableOn_hittingRate_Ioc`,
  `Papers.arxiv_2310_13991.setIntegral_hittingRate_Ioc_eq_cumulativeHitFraction`: Analytic
  derivative, proper FTC identity, and improper integral derivation on $(0, t]$.
* `Papers.arxiv_2310_13991.strictMonoOn_cumulativeHitFraction_time`,
  `Papers.arxiv_2310_13991.strictAntiOn_cumulativeHitFraction_dist`,
  `Papers.arxiv_2310_13991.tendsto_cumulativeHitFraction_atTop`: Monotonicity and asymptotic
  capture probability $\frac{r}{y + r}$.
* `Papers.arxiv_2310_13991.channelImpulseResponse`: Channel impulse response $h(y, i)$, bounds
  in $[0, 1]$, continuity in $y$, and telescoping cumulative sums.

## Source correspondence

* Section III, $Y \sim \mathcal{U}(y_{\min}, y_{\max})$:
  `TauCeti.Probability.uniformMeasure`, `TauCeti.Probability.uniformPDFReal`,
  `intervalIntegral_uniformPDFReal`, `integral_uniformMeasure_eq_intervalIntegral`.
* Section III-A, Eq. (1): `hittingRate`.
* Section III-A, Eq. (2): `cumulativeHitFraction`,
  `hasDerivAt_cumulativeHitFraction`, `intervalIntegral_hittingRate_eq_sub`,
  `integrableOn_hittingRate_Ioc`, `setIntegral_hittingRate_Ioc_eq_cumulativeHitFraction`.
* Section III-A, Eq. (3): `channelImpulseResponse`,
  `channelImpulseResponse_one`, `channelImpulseResponse_eq_erfc_sub`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2310_13991

/-! ### Uniform transmitter-receiver distance distribution -/

/-- When $y_{\min} < y_{\max}$, `TauCeti.Probability.uniformPDFReal` is everywhere nonnegative. -/
theorem uniformPDFReal_nonneg_of_lt {yMin yMax : ℝ} (h : yMin < yMax) (y : ℝ) :
    0 ≤ uniformPDFReal yMin yMax y := by
  by_cases hy : y ∈ Set.Ioc yMin yMax
  · rw [uniformPDFReal_of_mem hy]
    exact inv_nonneg.2 (sub_nonneg.2 h.le)
  · rw [uniformPDFReal_of_notMem hy]

/-- When $y_{\min} < y_{\max}$, `TauCeti.Probability.uniformPDFReal` is strictly positive on
$(y_{\min}, y_{\max}]$. -/
theorem uniformPDFReal_pos_of_mem {yMin yMax y : ℝ} (h : yMin < yMax)
    (hy : y ∈ Set.Ioc yMin yMax) :
    0 < uniformPDFReal yMin yMax y := by
  rw [uniformPDFReal_of_mem hy]
  exact inv_pos.2 (sub_pos.2 h)

/-- The uniform density `TauCeti.Probability.uniformPDFReal` integrates to $1$ over
$[y_{\min}, y_{\max}]$ whenever $y_{\min} < y_{\max}$. -/
theorem intervalIntegral_uniformPDFReal {yMin yMax : ℝ} (h : yMin < yMax) :
    (∫ y in yMin..yMax, uniformPDFReal yMin yMax y) = 1 := by
  have hcongr :
      EqOn (uniformPDFReal yMin yMax) (fun _ ↦ (yMax - yMin)⁻¹) (Set.Ioc yMin yMax) :=
    fun _ hy ↦ uniformPDFReal_of_mem hy
  rw [intervalIntegral.integral_of_le h.le, setIntegral_congr_fun measurableSet_Ioc hcongr,
    ← intervalIntegral.integral_of_le h.le, intervalIntegral.integral_const, smul_eq_mul,
    mul_inv_cancel₀ (sub_ne_zero.2 h.ne')]

/-- Expectation against `TauCeti.Probability.uniformMeasure` equals the weighted interval
integral with `TauCeti.Probability.uniformPDFReal` whenever $y_{\min} \le y_{\max}$. -/
theorem integral_uniformMeasure_eq_intervalIntegral {yMin yMax : ℝ} (h : yMin ≤ yMax)
    (g : ℝ → ℝ) :
    (∫ y, g y ∂uniformMeasure yMin yMax) =
      ∫ y in yMin..yMax, g y * uniformPDFReal yMin yMax y := by
  have hcongr :
      EqOn (fun y ↦ g y * uniformPDFReal yMin yMax y) (fun y ↦ g y * (yMax - yMin)⁻¹)
        (Set.Ioc yMin yMax) := by
    intro y hy
    dsimp only
    rw [uniformPDFReal_of_mem hy]
  rw [integral_uniformMeasure h, intervalIntegral.integral_of_le h, smul_eq_mul,
    intervalIntegral.integral_of_le h, setIntegral_congr_fun measurableSet_Ioc hcongr,
    integral_mul_const, mul_comm]

/-! ### Three-dimensional free-diffusion hitting rate and cumulative hit fraction -/

/-- Hitting rate $f_{\mathrm{hit}}(y, t)$ of molecules released at time $t = 0$ at distance $y$
from a fully absorbing spherical receiver of radius $r$ in a 3D medium with diffusion coefficient
$D$:
$$f_{\mathrm{hit}}(y, t) = \frac{r}{y + r} \frac{y}{\sqrt{4 \pi D t^3}}
  \exp\!\left(-\frac{y^2}{4 D t}\right).$$ -/
def hittingRate (r D y t : ℝ) : ℝ :=
  (r / (y + r)) * (y / Real.sqrt (4 * Real.pi * D * t ^ 3)) * Real.exp (-y ^ 2 / (4 * D * t))

/-- Defining formula for `hittingRate`. -/
theorem hittingRate_def (r D y t : ℝ) :
    hittingRate r D y t =
      (r / (y + r)) * (y / Real.sqrt (4 * Real.pi * D * t ^ 3)) *
        Real.exp (-y ^ 2 / (4 * D * t)) := by
  rfl

/-- For $r > 0$, $D > 0$, $y > 0$, and $t > 0$, the molecular hitting rate is strictly
positive. -/
theorem hittingRate_pos {r D y t : ℝ} (hr : 0 < r) (hD : 0 < D) (hy : 0 < y) (ht : 0 < t) :
    0 < hittingRate r D y t := by
  rw [hittingRate_def]
  positivity

/-- For nonnegative parameters $r \ge 0$ and $y \ge 0$, the hitting rate is nonnegative. -/
theorem hittingRate_nonneg {r D y t : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) :
    0 ≤ hittingRate r D y t := by
  rw [hittingRate_def]
  positivity

/-- Cumulative fraction $F_{\mathrm{hit}}(y, t)$ of molecules absorbed by the spherical receiver
up to time $t$:
$$F_{\mathrm{hit}}(y, t) = \frac{r}{y + r} \mathrm{erfc}\!\left(\frac{y}{\sqrt{4 D t}}\right)$$
for $t > 0$, and $0$ for $t \le 0$. -/
def cumulativeHitFraction (r D y t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else (r / (y + r)) * TauCeti.Real.erfc (y / Real.sqrt (4 * D * t))

/-- Defining formula for `cumulativeHitFraction`. -/
theorem cumulativeHitFraction_def (r D y t : ℝ) :
    cumulativeHitFraction r D y t =
      if t ≤ 0 then 0 else (r / (y + r)) * TauCeti.Real.erfc (y / Real.sqrt (4 * D * t)) := by
  rfl

/-- For nonpositive time $t \le 0$, the cumulative hit fraction vanishes. -/
@[simp, grind =]
theorem cumulativeHitFraction_of_nonpos {r D y t : ℝ} (ht : t ≤ 0) :
    cumulativeHitFraction r D y t = 0 := by
  rw [cumulativeHitFraction_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- At the initial release instant $t = 0$, the cumulative hit fraction is $0$. -/
theorem cumulativeHitFraction_zero (r D y : ℝ) :
    cumulativeHitFraction r D y 0 = 0 :=
  cumulativeHitFraction_of_nonpos le_rfl

/-- For positive time $t > 0$, the cumulative hit fraction is given by
$\frac{r}{y + r} \mathrm{erfc}(y / \sqrt{4 D t})$. -/
theorem cumulativeHitFraction_of_pos {r D y t : ℝ} (ht : 0 < t) :
    cumulativeHitFraction r D y t =
      (r / (y + r)) * TauCeti.Real.erfc (y / Real.sqrt (4 * D * t)) := by
  rw [cumulativeHitFraction_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 ht)]

private theorem sqrt_four_pi_mul_cube {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Real.sqrt (4 * Real.pi * D * t ^ 3) =
      Real.sqrt Real.pi * Real.sqrt (4 * D * t) * t := by
  have h1 : 4 * Real.pi * D * t ^ 3 = Real.pi * (4 * D * t) * t ^ 2 := by ring
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq ht.le]

private theorem hasDerivAt_dist_div_sqrt {D y t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (fun s ↦ y / Real.sqrt (4 * D * s))
      (-y / (2 * t * Real.sqrt (4 * D * t))) t := by
  have h4Dt : 0 < 4 * D * t := by positivity
  have hsqrt_pos : 0 < Real.sqrt (4 * D * t) := Real.sqrt_pos.2 h4Dt
  have hlin : HasDerivAt (fun s ↦ 4 * D * s) (4 * D) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * D)
  have hsqrt :
      HasDerivAt (fun s ↦ Real.sqrt (4 * D * s)) ((4 * D) / (2 * Real.sqrt (4 * D * t))) t :=
    hlin.sqrt h4Dt.ne'
  have hdiv :
      HasDerivAt (fun s ↦ y / Real.sqrt (4 * D * s))
        ((0 * Real.sqrt (4 * D * t) - y * ((4 * D) / (2 * Real.sqrt (4 * D * t)))) /
          (Real.sqrt (4 * D * t)) ^ 2) t :=
    (hasDerivAt_const t y).div hsqrt hsqrt_pos.ne'
  refine hdiv.congr_deriv ?_
  rw [Real.sq_sqrt h4Dt.le]
  have hDne : D ≠ 0 := hD.ne'
  have htne : t ≠ 0 := ht.ne'
  have hsne : Real.sqrt (4 * D * t) ≠ 0 := hsqrt_pos.ne'
  field_simp
  ring

/-- The time derivative of $F_{\mathrm{hit}}(y, t)$ for $D > 0$ and $t > 0$ is the molecular
hitting rate $f_{\mathrm{hit}}(y, t)$. -/
theorem hasDerivAt_cumulativeHitFraction {r D y t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    HasDerivAt (cumulativeHitFraction r D y) (hittingRate r D y t) t := by
  have h4Dt : 0 < 4 * D * t := by positivity
  have hsqrt_pos : 0 < Real.sqrt (4 * D * t) := Real.sqrt_pos.2 h4Dt
  have herfc :=
    (TauCeti.Real.hasDerivAt_erfc (y / Real.sqrt (4 * D * t))).comp t
      (hasDerivAt_dist_div_sqrt (y := y) hD ht)
  have hmul := herfc.const_mul (r / (y + r))
  have heq :
      cumulativeHitFraction r D y =ᶠ[𝓝 t]
        fun s ↦ (r / (y + r)) * TauCeti.Real.erfc (y / Real.sqrt (4 * D * s)) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact cumulativeHitFraction_of_pos hs
  refine (hmul.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hittingRate_def, sqrt_four_pi_mul_cube hD ht]
  have hsq : -(y / Real.sqrt (4 * D * t)) ^ 2 = -y ^ 2 / (4 * D * t) := by
    rw [div_pow, Real.sq_sqrt h4Dt.le, neg_div]
  rw [hsq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have htne : t ≠ 0 := ht.ne'
  have hsne : Real.sqrt (4 * D * t) ≠ 0 := hsqrt_pos.ne'
  field_simp

/-- In `deriv` form, $\frac{\partial}{\partial t} F_{\mathrm{hit}}(y, t) = f_{\mathrm{hit}}(y, t)$
for $D > 0$ and $t > 0$. -/
theorem deriv_cumulativeHitFraction {r D y t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    deriv (cumulativeHitFraction r D y) t = hittingRate r D y t :=
  (hasDerivAt_cumulativeHitFraction hD ht).deriv

/-- As $t \to 0^+$, the cumulative hit fraction $F_{\mathrm{hit}}(y, t)$ converges to $0$ whenever
$D > 0$ and $y > 0$. -/
theorem tendsto_cumulativeHitFraction_nhdsGT_zero {r D y : ℝ} (hD : 0 < D) (hy : 0 < y) :
    Tendsto (cumulativeHitFraction r D y) (𝓝[>] 0) (𝓝 0) := by
  have h4D : 0 < 4 * D := by positivity
  have hlin : Tendsto (fun t : ℝ ↦ 4 * D * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Continuous (fun t : ℝ ↦ 4 * D * t) := continuous_const.mul continuous_id
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos h4D ht
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (4 * D * t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h := Real.continuous_sqrt.tendsto 0
      rw [Real.sqrt_zero] at h
      exact h.comp (hlin.mono_right nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact Real.sqrt_pos.2 (mul_pos h4D ht)
  have hinv : Tendsto (fun t : ℝ ↦ (Real.sqrt (4 * D * t))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsqrt
  have hquot : Tendsto (fun t : ℝ ↦ y / Real.sqrt (4 * D * t)) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hy hinv
  have herfc :
      Tendsto (fun t : ℝ ↦ (r / (y + r)) * TauCeti.Real.erfc (y / Real.sqrt (4 * D * t)))
        (𝓝[>] 0) (𝓝 0) := by
    simpa using (TauCeti.Real.tendsto_erfc_atTop.comp hquot).const_mul (r / (y + r))
  refine herfc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (cumulativeHitFraction_of_pos ht).symm

/-- For $D > 0$ and $y > 0$, the cumulative hit fraction $t \mapsto F_{\mathrm{hit}}(y, t)$ is
continuous on $[0, \infty)$. -/
theorem continuousOn_cumulativeHitFraction_Ici {r D y : ℝ} (hD : 0 < D) (hy : 0 < y) :
    ContinuousOn (cumulativeHitFraction r D y) (Set.Ici 0) := by
  intro t (ht : 0 ≤ t)
  rcases eq_or_lt_of_le ht with rfl | hpos
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, cumulativeHitFraction_zero]
    exact tendsto_cumulativeHitFraction_nhdsGT_zero hD hy
  · exact (hasDerivAt_cumulativeHitFraction hD hpos).continuousAt.continuousWithinAt

/-- For $D > 0$ and $0 < t_1 \le t_2$, the hitting rate $t \mapsto f_{\mathrm{hit}}(y, t)$ is
continuous on $[t_1, t_2]$. -/
theorem continuousOn_hittingRate_Icc {r D y t₁ t₂ : ℝ} (hD : 0 < D) (ht₁ : 0 < t₁) :
    ContinuousOn (hittingRate r D y) (Set.Icc t₁ t₂) := by
  have heq :
      hittingRate r D y = fun t ↦
        (r / (y + r)) * (y / Real.sqrt (4 * Real.pi * D * t ^ 3)) *
          Real.exp (-y ^ 2 / (4 * D * t)) :=
    funext (hittingRate_def r D y)
  rw [heq]
  intro t ht
  have ht_pos : 0 < t := ht₁.trans_le ht.1
  have h1 : 4 * Real.pi * D * t ^ 3 ≠ 0 := by positivity
  have h2 : 4 * D * t ≠ 0 := by positivity
  have hsqrt : Real.sqrt (4 * Real.pi * D * t ^ 3) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  fun_prop (disch := assumption)

/-- Fundamental Theorem of Calculus linking the hitting rate and cumulative hit fraction: for
$D > 0$ and $0 < t_1 \le t_2$,
$\int_{t_1}^{t_2} f_{\mathrm{hit}}(y, t)\,dt =
  F_{\mathrm{hit}}(y, t_2) - F_{\mathrm{hit}}(y, t_1)$. -/
theorem intervalIntegral_hittingRate_eq_sub {r D y t₁ t₂ : ℝ} (hD : 0 < D) (ht₁ : 0 < t₁)
    (hle : t₁ ≤ t₂) :
    (∫ t in t₁..t₂, hittingRate r D y t) =
      cumulativeHitFraction r D y t₂ - cumulativeHitFraction r D y t₁ := by
  have hderiv :
      ∀ t ∈ Set.uIcc t₁ t₂,
        HasDerivAt (cumulativeHitFraction r D y) (hittingRate r D y t) t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    exact hasDerivAt_cumulativeHitFraction hD (ht₁.trans_le ht.1)
  have hint : IntervalIntegrable (hittingRate r D y) volume t₁ t₂ :=
    (continuousOn_hittingRate_Icc hD ht₁).intervalIntegrable_of_Icc hle
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-! ### Positivity, bounds, monotonicity, steady-state limit, and improper integral -/

/-- For $r > 0$, $D > 0$, $y > 0$, and $t > 0$, the cumulative hit fraction is strictly
positive. -/
theorem cumulativeHitFraction_pos {r D y t : ℝ} (hr : 0 < r) (hD : 0 < D) (hy : 0 < y)
    (ht : 0 < t) :
    0 < cumulativeHitFraction r D y t := by
  rw [cumulativeHitFraction_of_pos ht]
  have harg : 0 < y / Real.sqrt (4 * D * t) := div_pos hy (Real.sqrt_pos.2 (by positivity))
  have h2 : 0 < TauCeti.Real.erfc (y / Real.sqrt (4 * D * t)) :=
    (TauCeti.Real.erfc_pos _).trans (TauCeti.Real.strictAnti_erfc (lt_two_mul_self harg))
  positivity

/-- For $r \ge 0$ and $y \ge 0$, the cumulative hit fraction is nonnegative for all $t$. -/
theorem cumulativeHitFraction_nonneg {r D y t : ℝ} (hr : 0 ≤ r) (hy : 0 ≤ y) :
    0 ≤ cumulativeHitFraction r D y t := by
  rw [cumulativeHitFraction_def]
  split_ifs
  · exact le_rfl
  · have h2 : 0 ≤ TauCeti.Real.erfc (y / Real.sqrt (4 * D * t)) :=
      (TauCeti.Real.erfc_pos _).le
    positivity

/-- For $r > 0$, $D > 0$, $y > 0$, and $t > 0$, the cumulative hit fraction is strictly bounded
above by the asymptotic capture probability $\frac{r}{y + r}$. -/
theorem cumulativeHitFraction_lt_captureProb {r D y t : ℝ} (hr : 0 < r) (hD : 0 < D) (hy : 0 < y)
    (ht : 0 < t) :
    cumulativeHitFraction r D y t < r / (y + r) := by
  rw [cumulativeHitFraction_of_pos ht]
  have harg : 0 < y / Real.sqrt (4 * D * t) := by positivity
  have herfc : TauCeti.Real.erfc (y / Real.sqrt (4 * D * t)) < 1 := by
    simpa [TauCeti.Real.erfc_zero] using TauCeti.Real.strictAnti_erfc harg
  have hcap : 0 < r / (y + r) := by positivity
  calc
    (r / (y + r)) * TauCeti.Real.erfc (y / Real.sqrt (4 * D * t))
      < (r / (y + r)) * 1 := mul_lt_mul_of_pos_left herfc hcap
    _ = r / (y + r) := mul_one _

/-- For $r > 0$, $D > 0$, $y > 0$, and $t > 0$, the cumulative hit fraction is strictly less than
$1$. -/
theorem cumulativeHitFraction_lt_one {r D y t : ℝ} (hr : 0 < r) (hD : 0 < D) (hy : 0 < y)
    (ht : 0 < t) :
    cumulativeHitFraction r D y t < 1 := by
  have hcap : r / (y + r) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  exact (cumulativeHitFraction_lt_captureProb hr hD hy ht).trans hcap

/-- For $r > 0$, $D > 0$, and $y > 0$, the cumulative hit fraction
$t \mapsto F_{\mathrm{hit}}(y, t)$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_cumulativeHitFraction_time {r D y : ℝ} (hr : 0 < r) (hD : 0 < D)
    (hy : 0 < y) :
    StrictMonoOn (cumulativeHitFraction r D y) (Set.Ici 0) := by
  intro t₁ (ht₁ : 0 ≤ t₁) t₂ (_ : 0 ≤ t₂) hlt
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · rw [cumulativeHitFraction_zero]
    exact cumulativeHitFraction_pos hr hD hy hlt
  · have ht₂_pos : 0 < t₂ := ht₁_pos.trans hlt
    rw [cumulativeHitFraction_of_pos ht₁_pos, cumulativeHitFraction_of_pos ht₂_pos]
    have h4D : 0 < 4 * D := by positivity
    have hsqrt_lt : Real.sqrt (4 * D * t₁) < Real.sqrt (4 * D * t₂) :=
      Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left hlt h4D)
    have hdiv_lt : y / Real.sqrt (4 * D * t₂) < y / Real.sqrt (4 * D * t₁) :=
      div_lt_div_of_pos_left hy (Real.sqrt_pos.2 (by positivity)) hsqrt_lt
    have herfc_lt :
        TauCeti.Real.erfc (y / Real.sqrt (4 * D * t₁)) <
          TauCeti.Real.erfc (y / Real.sqrt (4 * D * t₂)) :=
      TauCeti.Real.strictAnti_erfc hdiv_lt
    exact mul_lt_mul_of_pos_left herfc_lt (by positivity)

/-- For $r > 0$, $D > 0$, and $t > 0$, the cumulative hit fraction
$y \mapsto F_{\mathrm{hit}}(y, t)$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_cumulativeHitFraction_dist {r D t : ℝ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < t) :
    StrictAntiOn (fun y ↦ cumulativeHitFraction r D y t) (Set.Ioi 0) := by
  intro y₁ (hy₁ : 0 < y₁) y₂ (_ : 0 < y₂) hlt
  simp only [cumulativeHitFraction_of_pos ht]
  have hsqrt : 0 < Real.sqrt (4 * D * t) := Real.sqrt_pos.2 (by positivity)
  have hcap_lt : r / (y₂ + r) < r / (y₁ + r) :=
    div_lt_div_of_pos_left hr (by linarith) (by linarith)
  have harg_lt : y₁ / Real.sqrt (4 * D * t) < y₂ / Real.sqrt (4 * D * t) :=
    div_lt_div_of_pos_right hlt hsqrt
  have herfc_lt :
      TauCeti.Real.erfc (y₂ / Real.sqrt (4 * D * t)) <
        TauCeti.Real.erfc (y₁ / Real.sqrt (4 * D * t)) :=
    TauCeti.Real.strictAnti_erfc harg_lt
  have hcap_pos : 0 < r / (y₂ + r) := by positivity
  exact mul_lt_mul_of_pos_of_nonneg hcap_lt.le herfc_lt hcap_pos (TauCeti.Real.erfc_pos _).le

/-- As $t \to \infty$, the cumulative hit fraction $F_{\mathrm{hit}}(y, t)$ converges to the
steady-state capture probability $\frac{r}{y + r}$. -/
theorem tendsto_cumulativeHitFraction_atTop {r D y : ℝ} (hD : 0 < D) :
    Tendsto (cumulativeHitFraction r D y) atTop (𝓝 (r / (y + r))) := by
  have h4D : 0 < 4 * D := by positivity
  have hlin : Tendsto (fun t : ℝ ↦ 4 * D * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop h4D tendsto_id
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (4 * D * t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlin
  have hinv : Tendsto (fun t : ℝ ↦ (Real.sqrt (4 * D * t))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hquot : Tendsto (fun t : ℝ ↦ y / Real.sqrt (4 * D * t)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul y
  have herfc :
      Tendsto (fun t : ℝ ↦ TauCeti.Real.erfc (y / Real.sqrt (4 * D * t))) atTop (𝓝 1) := by
    have hcont := TauCeti.Real.continuous_erfc.tendsto 0
    rw [TauCeti.Real.erfc_zero] at hcont
    exact hcont.comp hquot
  have hmul :
      Tendsto (fun t : ℝ ↦ (r / (y + r)) * TauCeti.Real.erfc (y / Real.sqrt (4 * D * t)))
        atTop (𝓝 (r / (y + r))) := by
    simpa using herfc.const_mul (r / (y + r))
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (cumulativeHitFraction_of_pos ht).symm

private theorem tendsto_approxLower_nhdsGT {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ t / ((n : ℝ) + 2)) atTop (𝓝[>] 0) := by
  have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (tendsto_const_nhds.div_atTop hden) ?_
  filter_upwards with n
  exact Set.mem_Ioi.2 (by positivity)

private theorem approxLower_pos {t : ℝ} (ht : 0 < t) (n : ℕ) :
    0 < t / ((n : ℝ) + 2) := by
  positivity

private theorem approxLower_le {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t / ((n : ℝ) + 2) ≤ t := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact div_le_self ht.le h1

private theorem integrableOn_hittingRate_Ioc_approx {r D y t : ℝ} (hD : 0 < D) (ht : 0 < t)
    (n : ℕ) :
    IntegrableOn (hittingRate r D y) (Set.Ioc (t / ((n : ℝ) + 2)) t) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (approxLower_le ht n)).1
    ((continuousOn_hittingRate_Icc hD (approxLower_pos ht n)).intervalIntegrable_of_Icc
      (approxLower_le ht n))

private theorem setIntegral_hittingRate_Ioc_approx {r D y t : ℝ} (hD : 0 < D) (ht : 0 < t)
    (n : ℕ) :
    (∫ s in Set.Ioc (t / ((n : ℝ) + 2)) t, hittingRate r D y s) =
      cumulativeHitFraction r D y t - cumulativeHitFraction r D y (t / ((n : ℝ) + 2)) := by
  rw [← intervalIntegral.integral_of_le (approxLower_le ht n)]
  exact intervalIntegral_hittingRate_eq_sub hD (approxLower_pos ht n) (approxLower_le ht n)

/-- For $r > 0$, $D > 0$, $y > 0$, and $t > 0$, the molecular hitting rate is Lebesgue integrable
on the half-open interval $(0, t]$. -/
theorem integrableOn_hittingRate_Ioc {r D y t : ℝ} (hr : 0 < r) (hD : 0 < D) (hy : 0 < y)
    (ht : 0 < t) :
    IntegrableOn (hittingRate r D y) (Set.Ioc 0 t) := by
  let a : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 2)
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left
    (I := cumulativeHitFraction r D y t)
    (fun n ↦ integrableOn_hittingRate_Ioc_approx hD ht n)
    ((tendsto_approxLower_nhdsGT ht).mono_right nhdsWithin_le_nhds) ?_
  filter_upwards with n
  have hcongr : EqOn (fun s ↦ ‖hittingRate r D y s‖) (hittingRate r D y) (Set.Ioc (a n) t) :=
    fun _ _ ↦ Real.norm_of_nonneg (hittingRate_nonneg hr.le hy.le)
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
    setIntegral_hittingRate_Ioc_approx hD ht n]
  exact sub_le_self _ (cumulativeHitFraction_nonneg hr.le hy.le)

/-- Improper integral derivation of the cumulative hit fraction: for $r > 0$, $D > 0$, $y > 0$,
and $t > 0$, $\int_{(0, t]} f_{\mathrm{hit}}(y, s)\,ds = F_{\mathrm{hit}}(y, t)$. -/
theorem setIntegral_hittingRate_Ioc_eq_cumulativeHitFraction {r D y t : ℝ} (hr : 0 < r)
    (hD : 0 < D) (hy : 0 < y) (ht : 0 < t) :
    (∫ s in Set.Ioc 0 t, hittingRate r D y s) = cumulativeHitFraction r D y t := by
  let a : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 2)
  have hφ : AECover (volume.restrict (Set.Ioc 0 t)) atTop (fun n ↦ Set.Ioc (a n) t) :=
    aecover_Ioc_of_Ioc ((tendsto_approxLower_nhdsGT ht).mono_right nhdsWithin_le_nhds)
      tendsto_const_nhds
  have hnng : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 t)] hittingRate r D y :=
    ae_of_all _ fun _ ↦ hittingRate_nonneg hr.le hy.le
  have hfi :
      ∀ n, IntegrableOn (hittingRate r D y) (Set.Ioc (a n) t) (volume.restrict (Set.Ioc 0 t)) :=
    fun n ↦ (integrableOn_hittingRate_Ioc_approx hD ht n).restrict
  have htend_sub :
      Tendsto (fun n ↦ cumulativeHitFraction r D y t - cumulativeHitFraction r D y (a n))
        atTop (𝓝 (cumulativeHitFraction r D y t)) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_cumulativeHitFraction_nhdsGT_zero hD hy).comp (tendsto_approxLower_nhdsGT ht))
  have htend :
      Tendsto
        (fun n ↦ ∫ s in Set.Ioc (a n) t, hittingRate r D y s ∂volume.restrict (Set.Ioc 0 t))
        atTop (𝓝 (cumulativeHitFraction r D y t)) := by
    refine htend_sub.congr fun n ↦ ?_
    have hsub : Set.Ioc (a n) t ⊆ Set.Ioc 0 t :=
      Set.Ioc_subset_Ioc_left (approxLower_pos ht n).le
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 hsub,
      setIntegral_hittingRate_Ioc_approx hD ht n]
  exact hφ.integral_eq_of_tendsto_of_nonneg_ae (cumulativeHitFraction r D y t) hnng hfi htend

/-! ### Channel impulse response (CIR) -/

/-- Channel impulse response $h(y, i)$ giving the probability that a molecule released at $t = 0$
at distance $y$ is absorbed by the receiver during the $i$-th symbol period of duration
$t_{\mathrm{sym}}$:
$$h(y, i) = F_{\mathrm{hit}}(y, i t_{\mathrm{sym}}) -
  F_{\mathrm{hit}}(y, (i - 1) t_{\mathrm{sym}}).$$ -/
def channelImpulseResponse (r D tSym y : ℝ) (i : ℕ) : ℝ :=
  cumulativeHitFraction r D y ((i : ℝ) * tSym) -
    cumulativeHitFraction r D y (((i : ℝ) - 1) * tSym)

/-- Defining formula for `channelImpulseResponse`. -/
theorem channelImpulseResponse_def (r D tSym y : ℝ) (i : ℕ) :
    channelImpulseResponse r D tSym y i =
      cumulativeHitFraction r D y ((i : ℝ) * tSym) -
        cumulativeHitFraction r D y (((i : ℝ) - 1) * tSym) := by rfl

/-- At index $i = 0$ with $t_{\mathrm{sym}} \ge 0$, the channel impulse response vanishes. -/
@[simp, grind =]
theorem channelImpulseResponse_zero {r D tSym y : ℝ} (ht : 0 ≤ tSym) :
    channelImpulseResponse r D tSym y 0 = 0 := by
  have h0 : ((0 : ℕ) : ℝ) * tSym ≤ 0 := by simp
  have h1 : (((0 : ℕ) : ℝ) - 1) * tSym ≤ 0 := by linarith
  rw [channelImpulseResponse_def, cumulativeHitFraction_of_nonpos h0,
    cumulativeHitFraction_of_nonpos h1, sub_self]

/-- For the first symbol period ($i = 1$), the channel impulse response coincides with
$F_{\mathrm{hit}}(y, t_{\mathrm{sym}})$. -/
theorem channelImpulseResponse_one_eq_cumulativeHitFraction (r D tSym y : ℝ) :
    channelImpulseResponse r D tSym y 1 = cumulativeHitFraction r D y tSym := by
  rw [channelImpulseResponse_def]
  simp

/-- Closed-form complementary error function expression for $h(y, 1)$ when $t_{\mathrm{sym}} > 0$:
$h(y, 1) = \frac{r}{y + r} \mathrm{erfc}(y / \sqrt{4 D t_{\mathrm{sym}}})$. -/
theorem channelImpulseResponse_one {r D tSym y : ℝ} (ht : 0 < tSym) :
    channelImpulseResponse r D tSym y 1 =
      (r / (y + r)) * TauCeti.Real.erfc (y / Real.sqrt (4 * D * tSym)) := by
  rw [channelImpulseResponse_one_eq_cumulativeHitFraction, cumulativeHitFraction_of_pos ht]

/-- Closed-form difference of complementary error functions for $h(y, i)$ when $i \ge 2$ and
$t_{\mathrm{sym}} > 0$. -/
theorem channelImpulseResponse_eq_erfc_sub {r D tSym y : ℝ} {i : ℕ} (hi : 2 ≤ i)
    (ht : 0 < tSym) :
    channelImpulseResponse r D tSym y i =
      (r / (y + r)) *
        (TauCeti.Real.erfc (y / Real.sqrt (4 * D * ((i : ℝ) * tSym))) -
          TauCeti.Real.erfc (y / Real.sqrt (4 * D * (((i : ℝ) - 1) * tSym)))) := by
  have hi_real : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have ht1 : 0 < (i : ℝ) * tSym := mul_pos (by linarith) ht
  have ht2 : 0 < ((i : ℝ) - 1) * tSym := mul_pos (by linarith) ht
  rw [channelImpulseResponse_def, cumulativeHitFraction_of_pos ht1,
    cumulativeHitFraction_of_pos ht2, mul_sub]

/-- For $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, $y > 0$, and $i \ge 1$, the channel impulse
response $h(y, i)$ is strictly positive. -/
theorem channelImpulseResponse_pos {r D tSym y : ℝ} {i : ℕ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < tSym) (hy : 0 < y) (hi : 1 ≤ i) :
    0 < channelImpulseResponse r D tSym y i := by
  rw [channelImpulseResponse_def, sub_pos]
  have hi_real : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have h1 : 0 ≤ ((i : ℝ) - 1) * tSym := mul_nonneg (by linarith) ht.le
  have h2 : 0 ≤ (i : ℝ) * tSym := mul_nonneg (by linarith) ht.le
  have hlt : ((i : ℝ) - 1) * tSym < (i : ℝ) * tSym := mul_lt_mul_of_pos_right (by linarith) ht
  exact strictMonoOn_cumulativeHitFraction_time hr hD hy h1 h2 hlt

/-- For nonnegative $r \ge 0$, $t_{\mathrm{sym}} \ge 0$, and $y \ge 0$, the channel impulse
response $h(y, i)$ is nonnegative for every $i$. -/
theorem channelImpulseResponse_nonneg {r D tSym y : ℝ} {i : ℕ} (hr : 0 ≤ r) (ht : 0 ≤ tSym)
    (hy : 0 ≤ y) :
    0 ≤ channelImpulseResponse r D tSym y i := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [channelImpulseResponse_def, cumulativeHitFraction_def, cumulativeHitFraction_def]
    simp
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [channelImpulseResponse_def, mul_zero, mul_zero, sub_self]
    · rcases eq_or_lt_of_le hy with rfl | hy_pos
      · rcases Nat.lt_trichotomy i 1 with hi0 | rfl | hi2
        · have hi_eq : i = 0 := Nat.lt_one_iff.1 hi0
          subst hi_eq
          rw [channelImpulseResponse_zero ht]
        · rw [channelImpulseResponse_one_eq_cumulativeHitFraction]
          exact cumulativeHitFraction_nonneg hr hy
        · rw [channelImpulseResponse_eq_erfc_sub hi2 ht_pos]
          simp
      · rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · rw [channelImpulseResponse_zero ht]
        · rcases le_or_gt D 0 with hD | hD
          · rcases Nat.eq_or_lt_of_le hi_pos with rfl | hi2
            · rw [channelImpulseResponse_one_eq_cumulativeHitFraction]
              exact cumulativeHitFraction_nonneg hr hy
            · rw [channelImpulseResponse_eq_erfc_sub hi2 ht_pos]
              have hi_real : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
              have hle1 : 4 * D * ((i : ℝ) * tSym) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hD)
                  (mul_nonneg (by linarith) ht_pos.le)
              have hle2 : 4 * D * (((i : ℝ) - 1) * tSym) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hD)
                  (mul_nonneg (by linarith) ht_pos.le)
              rw [Real.sqrt_eq_zero_of_nonpos hle1, Real.sqrt_eq_zero_of_nonpos hle2]
              simp
          · exact (channelImpulseResponse_pos hr_pos hD ht_pos hy_pos hi_pos).le

/-- For $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, $y > 0$, and $i \ge 1$, the channel impulse
response is bounded above by the capture probability $\frac{r}{y + r}$. -/
theorem channelImpulseResponse_lt_captureProb {r D tSym y : ℝ} {i : ℕ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < tSym) (hy : 0 < y) (hi : 1 ≤ i) :
    channelImpulseResponse r D tSym y i < r / (y + r) := by
  rw [channelImpulseResponse_def]
  have hi_real : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hpos : 0 < (i : ℝ) * tSym := mul_pos (by linarith) ht
  have hnonneg : 0 ≤ cumulativeHitFraction r D y (((i : ℝ) - 1) * tSym) :=
    cumulativeHitFraction_nonneg hr.le hy.le
  linarith [cumulativeHitFraction_lt_captureProb hr hD hy hpos]

/-- For $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, $y > 0$, and $i \ge 1$, the channel impulse
response $h(y, i)$ is strictly less than $1$. -/
theorem channelImpulseResponse_lt_one {r D tSym y : ℝ} {i : ℕ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < tSym) (hy : 0 < y) (hi : 1 ≤ i) :
    channelImpulseResponse r D tSym y i < 1 :=
  (channelImpulseResponse_lt_captureProb hr hD ht hy hi).trans
    ((div_lt_one (by linarith)).2 (by linarith))

/-- For $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, $y > 0$, and $i \ge 1$, the channel impulse
response $h(y, i)$ lies in $[0, 1]$. -/
theorem channelImpulseResponse_mem_Icc {r D tSym y : ℝ} {i : ℕ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < tSym) (hy : 0 < y) (hi : 1 ≤ i) :
    channelImpulseResponse r D tSym y i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(channelImpulseResponse_pos hr hD ht hy hi).le,
    (channelImpulseResponse_lt_one hr hD ht hy hi).le⟩

/-- For $r > 0$, $D > 0$, and $t_{\mathrm{sym}} > 0$, the first-period CIR $y \mapsto h(y, 1)$ is
strictly decreasing in distance $y$ on $(0, \infty)$. -/
theorem strictAntiOn_channelImpulseResponse_one_dist {r D tSym : ℝ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < tSym) :
    StrictAntiOn (fun y ↦ channelImpulseResponse r D tSym y 1) (Set.Ioi 0) := by
  simpa only [channelImpulseResponse_one_eq_cumulativeHitFraction] using
    strictAntiOn_cumulativeHitFraction_dist hr hD ht

/-- For $r > 0$, $D > 0$, and $y > 0$, the first-period CIR $t_{\mathrm{sym}} \mapsto h(y, 1)$ is
strictly increasing in symbol duration $t_{\mathrm{sym}}$ on $(0, \infty)$. -/
theorem strictMonoOn_channelImpulseResponse_one_tSym {r D y : ℝ} (hr : 0 < r) (hD : 0 < D)
    (hy : 0 < y) :
    StrictMonoOn (fun tSym ↦ channelImpulseResponse r D tSym y 1) (Set.Ioi 0) := by
  simpa only [channelImpulseResponse_one_eq_cumulativeHitFraction] using
    (strictMonoOn_cumulativeHitFraction_time hr hD hy).mono Set.Ioi_subset_Ici_self

/-- As the symbol duration $t_{\mathrm{sym}} \to \infty$, the first-period CIR $h(y, 1)$
converges to the steady-state capture probability $\frac{r}{y + r}$. -/
theorem tendsto_channelImpulseResponse_one_atTop {r D y : ℝ} (hD : 0 < D) :
    Tendsto (fun tSym ↦ channelImpulseResponse r D tSym y 1) atTop (𝓝 (r / (y + r))) := by
  simpa only [channelImpulseResponse_one_eq_cumulativeHitFraction] using
    tendsto_cumulativeHitFraction_atTop hD

/-- Telescoping cumulative sum of the channel impulse response over symbol periods $1, \ldots, n$:
$\sum_{i=1}^{n} h(y, i) = F_{\mathrm{hit}}(y, n t_{\mathrm{sym}})$. -/
theorem sum_channelImpulseResponse_Icc_one (r D tSym y : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, channelImpulseResponse r D tSym y i) =
      cumulativeHitFraction r D y ((n : ℝ) * tSym) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), ih,
      channelImpulseResponse_def]
    push_cast
    ring_nf

/-- Telescoping cumulative sum of the ISI channel impulse response over symbol periods
$2, \ldots, k + 1$:
$\sum_{i=2}^{k+1} h(y, i) =
  F_{\mathrm{hit}}(y, (k + 1) t_{\mathrm{sym}}) - F_{\mathrm{hit}}(y, t_{\mathrm{sym}})$. -/
theorem sum_channelImpulseResponse_Icc_two (r D tSym y : ℝ) (k : ℕ) :
    (∑ i ∈ Finset.Icc 2 (k + 1), channelImpulseResponse r D tSym y i) =
      cumulativeHitFraction r D y (((k + 1 : ℕ) : ℝ) * tSym) -
        cumulativeHitFraction r D y tSym := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : 2 ≤ k + 1 + 1 := by omega
    rw [Finset.sum_Icc_succ_top hle, ih, channelImpulseResponse_def]
    push_cast
    ring_nf

/-- For $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, and $y > 0$, the cumulative sum
$\sum_{i=1}^{n} h(y, i)$ is strictly less than $1$. -/
theorem sum_channelImpulseResponse_Icc_one_lt_one {r D tSym y : ℝ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < tSym) (hy : 0 < y) (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, channelImpulseResponse r D tSym y i) < 1 := by
  rw [sum_channelImpulseResponse_Icc_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact cumulativeHitFraction_lt_one hr hD hy (mul_pos (Nat.cast_pos.2 hn) ht)

/-- For $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, and $y > 0$, the cumulative ISI sum
$\sum_{i=2}^{k+1} h(y, i)$ is strictly less than $1$. -/
theorem sum_channelImpulseResponse_Icc_two_lt_one {r D tSym y : ℝ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < tSym) (hy : 0 < y) (k : ℕ) :
    (∑ i ∈ Finset.Icc 2 (k + 1), channelImpulseResponse r D tSym y i) < 1 := by
  rw [sum_channelImpulseResponse_Icc_two]
  have hlt := cumulativeHitFraction_lt_one hr hD hy (mul_pos (Nat.cast_pos.2 (Nat.succ_pos k)) ht)
  have hnonneg : 0 ≤ cumulativeHitFraction r D y tSym := cumulativeHitFraction_nonneg hr.le hy.le
  linarith

private theorem continuousOn_cumulativeHitFraction_dist {r D t yMin yMax : ℝ} (hr : 0 < r)
    (hyMin : 0 < yMin) :
    ContinuousOn (fun y ↦ cumulativeHitFraction r D y t) (Set.Icc yMin yMax) := by
  by_cases ht : t ≤ 0
  · simp only [cumulativeHitFraction_of_nonpos ht]
    exact continuousOn_const
  · push Not at ht
    simp only [cumulativeHitFraction_of_pos ht]
    intro y hy
    have hyr : y + r ≠ 0 := by linarith [hy.1]
    have hcont_erfc :
        ContinuousAt (fun z : ℝ ↦ TauCeti.Real.erfc (z / Real.sqrt (4 * D * t))) y :=
      (TauCeti.Real.continuous_erfc.comp (continuous_id.div_const _)).continuousAt
    have hcont_cap : ContinuousAt (fun z : ℝ ↦ r / (z + r)) y := by fun_prop (disch := assumption)
    exact (hcont_cap.mul hcont_erfc).continuousWithinAt

/-- For $r > 0$ and $y_{\min} > 0$, the channel impulse response $y \mapsto h(y, i)$ is continuous
on $[y_{\min}, y_{\max}]$. -/
theorem continuousOn_channelImpulseResponse_dist {r D tSym yMin yMax : ℝ} (hr : 0 < r)
    (hyMin : 0 < yMin) (i : ℕ) :
    ContinuousOn (fun y ↦ channelImpulseResponse r D tSym y i) (Set.Icc yMin yMax) :=
  (continuousOn_cumulativeHitFraction_dist hr hyMin).sub
    (continuousOn_cumulativeHitFraction_dist hr hyMin)

end Papers.arxiv_2310_13991
