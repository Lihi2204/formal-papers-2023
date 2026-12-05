module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cheng Li, Ze-Chun Hu, Qian-Qian Zhou,
"A study on the Weibull and Pareto distributions motivated by Chvátal's theorem",
arXiv:2305.02114v1 (2023-05-03 preprint), https://arxiv.org/abs/2305.02114v1.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Pareto.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Minimum Probability Below a Multiple of the Expectation for the Pareto Distribution

Formalization of Section 3 of Cheng Li, Ze-Chun Hu, and Qian-Qian Zhou,
*"A study on the Weibull and Pareto distributions motivated by Chvátal's theorem"*
(`main.tex`, `arXiv:2305.02114v1`).

For a Pareto random variable $X$ with threshold $a > 0$ and shape $\theta > 1$, having density
$f(x) = \theta a^\theta x^{-(\theta + 1)} I_{(a, \infty)}(x)$ almost everywhere and expectation
$\mathbb{E}[X] = \frac{\theta a}{\theta - 1}$, and for any $\kappa > 0$, whenever either
$\kappa < 1$ and $1 < \theta \le \frac{1}{1 - \kappa}$, or $\kappa \ge 1$ and $\theta > 1$, the
probability $P(X \le \kappa \mathbb{E}[X])$ is independent of $a$ and equals
$$g_\kappa(\theta) = 1 - \left(\frac{\theta - 1}{\kappa \theta}\right)^\theta.$$
Via the substitution $x = 1 - \frac{1}{\theta} \in (0, 1)$ and
$h_\kappa(x) = \frac{\ln(x / \kappa)}{x - 1}$, we establish:
- For $0 < \kappa < 1$, $g_\kappa$ attains its minimum $0$ on $\left(1, \frac{1}{1 - \kappa}\right]$
  at $\theta = \frac{1}{1 - \kappa}$ (and $P(X \le \kappa \mathbb{E}[X]) = 0$ for all
  $\theta \ge \frac{1}{1 - \kappa}$).
- For $\kappa = 1$, $g_1$ is strictly decreasing on $(1, \infty)$ with infimum
  $\lim_{\theta \to \infty} g_1(\theta) = 1 - e^{-1}$.
- For $\kappa > 1$, $g_\kappa$ attains a unique global minimum on $(1, \infty)$ at
  $\theta_0(\kappa) = \frac{1}{1 - x_0(\kappa)}$, where $x_0(\kappa)$ is the unique zero of
  $\varphi_\kappa(x) = 1 - \frac{1}{x} - \ln\!\left(\frac{x}{\kappa}\right)$ on $(0, 1)$.

## Main declarations

- **Pareto density, expectation, and tail probability (`Papers.arxiv_2305_02114`)**:
  `paretoPDFReal_ae_eq_indicator_Ioi`, `integral_eq_of_hasLaw_paretoMeasure`,
  `paretoMeanProb`, `paretoMeanProb_def`, `cdf_paretoMeasure_mul_integral`,
  `cdf_paretoMeasure_mul_integral_of_gt`, `measureReal_le_mul_integral_paretoMeasure`,
  `paretoMeanProb_eq_integral`.
- **Auxiliary functions and Lemma 3.2 (`Papers.arxiv_2305_02114`)**:
  `paretoH`, `paretoH_def`, `paretoPhi`, `paretoPhi_def`,
  `paretoMeanProb_eq_one_sub_exp_neg_paretoH`, `hasDerivAt_paretoH`, `hasDerivAt_paretoPhi`,
  `strictMonoOn_paretoPhi_Ioc_one`, `strictAntiOn_paretoH_Ioc`, `isLeast_paretoH_Ioc`,
  `strictAntiOn_paretoH_one_Ioo`, `tendsto_paretoH_one_nhdsLT_one`, `isGLB_paretoH_one_Ioo`,
  `existsUnique_paretoPhi_eq_zero`, `paretoRoot`, `isLeast_paretoH_Ioo`,
  `paretoH_strictMin_of_one_lt`.
- **Proposition 3.1 and measure formulations (`Papers.arxiv_2305_02114`)**:
  `paretoMinShape`, `one_lt_paretoMinShape`, `strictAntiOn_paretoMeanProb_Ioc`,
  `isLeast_paretoMeanProb_Ioc`, `strictAntiOn_paretoMeanProb_one_Ioi`,
  `tendsto_paretoMeanProb_one_atTop`, `isGLB_paretoMeanProb_one_Ioi`,
  `isLeast_paretoMeanProb_of_one_lt`, `paretoMeanProb_strictMin_of_one_lt`,
  `isLeast_measureReal_le_mul_integral_pareto_of_lt_one`,
  `isGLB_measureReal_le_mul_integral_pareto_one`,
  `isLeast_measureReal_le_mul_integral_pareto_of_one_lt`, `pareto_witness_one_two`,
  `pareto_witness_one_lt`.

## Source correspondence

- `main.tex` (Section 3, lines 230–346):
  - Setup & density/expectation/probability (lines 233–250):
    `paretoPDFReal_ae_eq_indicator_Ioi`, `integral_eq_of_hasLaw_paretoMeasure`,
    `paretoMeanProb`, `measureReal_le_mul_integral_paretoMeasure`, `paretoMeanProb_eq_integral`.
  - Eqs. (3.1)–(3.2): `paretoH`, `paretoMeanProb_eq_one_sub_exp_neg_paretoH`.
  - Lemma 3.2: `isLeast_paretoH_Ioc`, `tendsto_paretoH_one_nhdsLT_one`,
    `isGLB_paretoH_one_Ioo`, `existsUnique_paretoPhi_eq_zero`, `isLeast_paretoH_Ioo`,
    `paretoH_strictMin_of_one_lt`.
  - Proposition 3.1: `isLeast_paretoMeanProb_Ioc`,
    `tendsto_paretoMeanProb_one_atTop`, `isGLB_paretoMeanProb_one_Ioi`,
    `isLeast_paretoMeanProb_of_one_lt`, `paretoMeanProb_strictMin_of_one_lt`,
    `isLeast_measureReal_le_mul_integral_pareto_of_lt_one`,
    `isGLB_measureReal_le_mul_integral_pareto_one`,
    `isLeast_measureReal_le_mul_integral_pareto_of_one_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2305_02114

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology

/-! ### Pareto density, expectation, and probability `P(X ≤ κ E[X])` -/

/-- Almost-everywhere agreement of Mathlib's `paretoPDFReal a θ` with the open-interval indicator
`θ * a ^ θ * x ^ (-(θ + 1)) * I_{(a, ∞)}(x)`. -/
theorem paretoPDFReal_ae_eq_indicator_Ioi (a θ : ℝ) :
    paretoPDFReal a θ =ᵐ[volume]
      Set.indicator (Set.Ioi a) (fun x : ℝ ↦ θ * a ^ θ * x ^ (-(θ + 1))) := by
  filter_upwards [volume.ae_ne a] with x hxa
  rw [paretoPDFReal]
  by_cases h : a < x
  · simp [h, h.le]
  · have hnot : ¬ a ≤ x := fun hle ↦ h (lt_of_le_of_ne hle (Ne.symm hxa))
    simp [h, hnot]

/-- Expectation of any random variable with law `paretoMeasure a θ` (`a > 0`, `θ > 1`). -/
theorem integral_eq_of_hasLaw_paretoMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a θ : ℝ} (ha : 0 < a) (hθ : 1 < θ)
    (hX : HasLaw X (paretoMeasure a θ) P) :
    ∫ ω, X ω ∂P = θ * a / (θ - 1) := by
  rw [← integral_id_paretoMeasure ha hθ]
  exact hX.integral_eq

/-- The probability function `g_κ(θ) := 1 - ((θ - 1) / (κ * θ)) ^ θ` for the Pareto
distribution. -/
def paretoMeanProb (κ θ : ℝ) : ℝ :=
  1 - ((θ - 1) / (κ * θ)) ^ θ

/-- Definitional expansion of `paretoMeanProb`. -/
theorem paretoMeanProb_def (κ θ : ℝ) :
    paretoMeanProb κ θ = 1 - ((θ - 1) / (κ * θ)) ^ θ := rfl

private theorem mul_integral_le_threshold_iff {a θ κ : ℝ} (ha : 0 < a) (hθ : 1 < θ)
    (hκ : 0 < κ) :
    a ≤ κ * (θ * a / (θ - 1)) ↔ (κ < 1 → θ ≤ 1 / (1 - κ)) := by
  have hθ1 : 0 < θ - 1 := sub_pos.mpr hθ
  have hmul : κ * (θ * a / (θ - 1)) = a * (κ * θ / (θ - 1)) := by ring
  rw [hmul, le_mul_iff_one_le_right ha, one_le_div hθ1]
  constructor
  · intro h hκ1
    have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
    rw [le_div_iff₀ h1κ]
    linarith
  · intro h
    rcases lt_or_ge κ 1 with hκ1 | hκ1
    · have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
      have hle := (le_div_iff₀ h1κ).mp (h hκ1)
      linarith
    · nlinarith

/-- Explicit CDF evaluation at `κ * E[X]` in the valid parameter region:
`κ < 1` and `1 < θ ≤ 1 / (1 - κ)`, or `κ ≥ 1` and `θ > 1`. -/
theorem cdf_paretoMeasure_mul_integral {a θ κ : ℝ} (ha : 0 < a) (hθ : 1 < θ) (hκ : 0 < κ)
    (hdom : (κ < 1 ∧ θ ≤ 1 / (1 - κ)) ∨ 1 ≤ κ) :
    cdf (paretoMeasure a θ) (κ * ∫ y, y ∂paretoMeasure a θ) = paretoMeanProb κ θ := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hθ1 : 0 < θ - 1 := sub_pos.mpr hθ
  have hcond : κ < 1 → θ ≤ 1 / (1 - κ) := by
    intro hκ1
    rcases hdom with ⟨_, hle⟩ | hge
    · exact hle
    · linarith
  have ha_le : a ≤ κ * (θ * a / (θ - 1)) := (mul_integral_le_threshold_iff ha hθ hκ).mpr hcond
  rw [integral_id_paretoMeasure ha hθ, cdf_paretoMeasure_eq ha hθ0,
    ite_eq_right (not_lt.mpr ha_le), paretoMeanProb_def]
  have hdiv : a / (κ * (θ * a / (θ - 1))) = (θ - 1) / (κ * θ) := by
    field_simp [ha.ne', hθ0.ne', hθ1.ne', hκ.ne']
  rw [hdiv]

/-- Above the threshold `θ > 1 / (1 - κ)` when `0 < κ < 1`, `κ E[X] < a` and the CDF vanishes. -/
theorem cdf_paretoMeasure_mul_integral_of_gt {a θ κ : ℝ} (ha : 0 < a) (hθ : 1 < θ) (hκ : 0 < κ)
    (hκ1 : κ < 1) (hgt : 1 / (1 - κ) < θ) :
    cdf (paretoMeasure a θ) (κ * ∫ y, y ∂paretoMeasure a θ) = 0 := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hlt : κ * (θ * a / (θ - 1)) < a := by
    by_contra hle
    have h' := (mul_integral_le_threshold_iff ha hθ hκ).mp (not_lt.mp hle) hκ1
    linarith
  rw [integral_id_paretoMeasure ha hθ, cdf_paretoMeasure_eq ha hθ0, ite_eq_left hlt]

/-- Probability `P(X ≤ κ E[X]) = paretoMeanProb κ θ` for any random variable `X` with law
`paretoMeasure a θ` in the valid parameter region (independent of `a`). -/
theorem measureReal_le_mul_integral_paretoMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a θ κ : ℝ} (ha : 0 < a) (hθ : 1 < θ) (hκ : 0 < κ)
    (hdom : (κ < 1 ∧ θ ≤ 1 / (1 - κ)) ∨ 1 ≤ κ) (hX : HasLaw X (paretoMeasure a θ) P) :
    P.real {ω | X ω ≤ κ * ∫ ω', X ω' ∂P} = paretoMeanProb κ θ := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  let _ : IsProbabilityMeasure (paretoMeasure a θ) := isProbabilityMeasure_paretoMeasure ha hθ0
  rw [integral_eq_of_hasLaw_paretoMeasure ha hθ hX]
  have hpre : {ω | X ω ≤ κ * (θ * a / (θ - 1))} = X ⁻¹' Set.Iic (κ * (θ * a / (θ - 1))) := rfl
  rw [hpre, measureReal_def, ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic,
    hX.map_eq, ← measureReal_def, ← cdf_eq_real, ← integral_id_paretoMeasure ha hθ]
  exact cdf_paretoMeasure_mul_integral ha hθ hκ hdom

/-- Direct integral evaluation for the Pareto tail probability:
`∫ t in a..(κ * θ * a / (θ - 1)), θ * a^θ * t^(-(θ + 1)) = paretoMeanProb κ θ`. -/
theorem paretoMeanProb_eq_integral {a θ κ : ℝ} (ha : 0 < a) (hθ : 1 < θ) (hκ : 0 < κ)
    (hdom : (κ < 1 ∧ θ ≤ 1 / (1 - κ)) ∨ 1 ≤ κ) :
    ∫ t in a..(κ * θ * a / (θ - 1)), θ * a ^ θ * t ^ (-(θ + 1)) = paretoMeanProb κ θ := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hθ1 : 0 < θ - 1 := sub_pos.mpr hθ
  have hcond : κ < 1 → θ ≤ 1 / (1 - κ) := by
    intro hκ1
    rcases hdom with ⟨_, hle⟩ | hge
    · exact hle
    · linarith
  have ha_le : a ≤ κ * θ * a / (θ - 1) := by
    simpa [mul_div_assoc, mul_assoc] using (mul_integral_le_threshold_iff ha hθ hκ).mpr hcond
  have hzero : (0 : ℝ) ∉ Set.uIcc a (κ * θ * a / (θ - 1)) := by
    rw [uIcc_of_le ha_le]
    intro h
    linarith [h.1]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, hzero⟩)]
  have hexp : -(θ + 1) + 1 = -θ := by ring
  have hb_pos : 0 < κ * θ * a / (θ - 1) := by positivity
  rw [hexp, Real.rpow_neg hb_pos.le, Real.rpow_neg ha.le]
  have hdiv : a ^ θ / (κ * θ * a / (θ - 1)) ^ θ = ((θ - 1) / (κ * θ)) ^ θ := by
    rw [← Real.div_rpow ha.le hb_pos.le]
    congr 1
    field_simp [ha.ne', hθ0.ne', hθ1.ne', hκ.ne']
  have hapow : a ^ θ ≠ 0 := (Real.rpow_pos_of_pos ha θ).ne'
  have hbpow : (κ * θ * a / (θ - 1)) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hb_pos θ).ne'
  calc
    θ * a ^ θ * ((((κ * θ * a / (θ - 1)) ^ θ)⁻¹ - (a ^ θ)⁻¹) / -θ)
      = 1 - a ^ θ / (κ * θ * a / (θ - 1)) ^ θ := by
        field_simp [hθ0.ne', hapow, hbpow]
        ring
    _ = paretoMeanProb κ θ := by
        rw [hdiv, paretoMeanProb_def]

/-! ### Auxiliary functions `paretoH` and `paretoPhi`, monotonicity, and extrema -/

/-- Auxiliary function `h_κ(x) := log(x / κ) / (x - 1)` (analyzed on `(0, κ]` for `κ < 1` and on
`(0, 1)` for `κ ≥ 1`). -/
def paretoH (κ x : ℝ) : ℝ :=
  Real.log (x / κ) / (x - 1)

/-- Definitional expansion of `paretoH`. -/
theorem paretoH_def (κ x : ℝ) : paretoH κ x = Real.log (x / κ) / (x - 1) := rfl

/-- Auxiliary function `φ_κ(x) := 1 - 1 / x - log(x / κ)` (analyzed on `(0, 1]`). -/
def paretoPhi (κ x : ℝ) : ℝ :=
  1 - 1 / x - Real.log (x / κ)

/-- Definitional expansion of `paretoPhi`. -/
theorem paretoPhi_def (κ x : ℝ) : paretoPhi κ x = 1 - 1 / x - Real.log (x / κ) := rfl

/-- Change-of-variables identity `g_κ(θ) = 1 - exp(-h_κ(1 - 1 / θ))` for `κ > 0, θ > 1`. -/
theorem paretoMeanProb_eq_one_sub_exp_neg_paretoH {κ θ : ℝ} (hκ : 0 < κ) (hθ : 1 < θ) :
    paretoMeanProb κ θ = 1 - Real.exp (-paretoH κ (1 - 1 / θ)) := by
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  have hx : 1 - 1 / θ = (θ - 1) / θ := by field_simp [hθ0.ne']
  have hpos : 0 < (θ - 1) / (κ * θ) := by positivity
  have hsub : (1 - 1 / θ) - 1 = -(1 / θ) := by ring
  have hdiv : (1 - 1 / θ) / κ = (θ - 1) / (κ * θ) := by
    rw [hx, div_div, mul_comm θ κ]
  have hlog_eq : -(Real.log ((θ - 1) / (κ * θ)) / -(1 / θ)) =
      θ * Real.log ((θ - 1) / (κ * θ)) := by
    rw [div_neg, neg_neg, div_div_eq_mul_div, div_one, mul_comm]
  rw [paretoMeanProb_def, paretoH_def, hdiv, hsub, hlog_eq, Real.rpow_def_of_pos hpos,
    mul_comm (Real.log ((θ - 1) / (κ * θ))) θ]

/-- Derivative of `paretoH κ` away from `1` on `(0, ∞)`:
`h_κ'(x) = φ_κ(x) / (x - 1)^2`. -/
theorem hasDerivAt_paretoH {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) (hx1 : x ≠ 1) :
    HasDerivAt (paretoH κ) (paretoPhi κ x / (x - 1) ^ 2) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.log (t / κ)) (1 / x) x := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / κ) (1 / κ) x := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id x).div_const κ
    have hlog := hdiv.log (div_pos hx hκ).ne'
    refine hlog.congr_deriv ?_
    field_simp [hx.ne', hκ.ne']
  have hden : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hq := hnum.div hden (sub_ne_zero.mpr hx1)
  refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [paretoPhi_def, mul_one]
  field_simp [hx.ne', sub_ne_zero.mpr hx1]

/-- Derivative of `paretoPhi κ` on `(0, ∞)`: `φ_κ'(x) = (1 - x) / x^2`. -/
theorem hasDerivAt_paretoPhi {κ x : ℝ} (hκ : 0 < κ) (hx : 0 < x) :
    HasDerivAt (paretoPhi κ) ((1 - x) / x ^ 2) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 1 / t) (1 / x ^ 2) x := by
    have hinv := (hasDerivAt_inv hx.ne').const_sub 1
    refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [one_div])).congr_deriv
      ?_
    simp [one_div]
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (t / κ)) (1 / x) x := by
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / κ) (1 / κ) x :=
      (hasDerivAt_id x).div_const κ
    have hlog := hdiv.log (div_pos hx hκ).ne'
    refine hlog.congr_deriv ?_
    field_simp [hx.ne', hκ.ne']
  have h := h1.sub h2
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  field_simp [hx.ne']

/-- `paretoPhi κ` is continuous on `(0, 1]`. -/
theorem continuousOn_paretoPhi_Ioc {κ : ℝ} (hκ : 0 < κ) :
    ContinuousOn (paretoPhi κ) (Set.Ioc 0 1) := fun _ hx ↦
  (hasDerivAt_paretoPhi hκ hx.1).continuousAt.continuousWithinAt

/-- `paretoPhi κ` is strictly increasing on `(0, 1]` for `κ > 0`. -/
theorem strictMonoOn_paretoPhi_Ioc_one {κ : ℝ} (hκ : 0 < κ) :
    StrictMonoOn (paretoPhi κ) (Set.Ioc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1) (continuousOn_paretoPhi_Ioc hκ) fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_paretoPhi hκ hx.1).deriv]
  exact div_pos (sub_pos.mpr hx.2) (sq_pos_of_pos hx.1)

/-- Value of `paretoPhi κ` at `1`: `φ_κ(1) = log κ`. -/
@[simp]
theorem paretoPhi_one (κ : ℝ) : paretoPhi κ 1 = Real.log κ := by
  simp [paretoPhi_def, Real.log_inv]

/-- Value of `paretoH κ` at `κ`: `h_κ(κ) = 0`. -/
@[simp]
theorem paretoH_self {κ : ℝ} (hκ : 0 < κ) : paretoH κ κ = 0 := by
  simp [paretoH_def, div_self hκ.ne']

/-- For `0 < κ < 1`, `h_κ` is strictly decreasing on `(0, κ]`. -/
theorem strictAntiOn_paretoH_Ioc {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    StrictAntiOn (paretoH κ) (Set.Ioc 0 κ) := by
  have hcont : ContinuousOn (paretoH κ) (Set.Ioc 0 κ) := fun x hx ↦
    (hasDerivAt_paretoH hκ hx.1 (hx.2.trans_lt hκ1).ne).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 κ) hcont fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have hx1 : x ≠ 1 := (hx.2.trans hκ1).ne
  rw [(hasDerivAt_paretoH hκ hx.1 hx1).deriv]
  have hle : paretoPhi κ x < paretoPhi κ κ :=
    strictMonoOn_paretoPhi_Ioc_one hκ ⟨hx.1, hx.2.le.trans hκ1.le⟩ ⟨hκ, hκ1.le⟩ hx.2
  have hκval : paretoPhi κ κ = (κ - 1) / κ := by
    rw [paretoPhi_def, div_self hκ.ne', Real.log_one, sub_zero]
    field_simp [hκ.ne']
  have hκneg : paretoPhi κ κ < 0 := by
    rw [hκval]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hκ1) hκ
  exact div_neg_of_neg_of_pos (hle.trans hκneg) (sq_pos_iff.mpr (sub_ne_zero.mpr hx1))

/-- For `0 < κ < 1`, `h_κ` attains its unique minimum `0` on `(0, κ]` at `κ`. -/
theorem isLeast_paretoH_Ioc {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    IsLeast (paretoH κ '' Set.Ioc 0 κ) 0 := by
  refine ⟨⟨κ, ⟨hκ, le_rfl⟩, paretoH_self hκ⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← paretoH_self hκ]
  exact (strictAntiOn_paretoH_Ioc hκ hκ1).antitoneOn hx ⟨hκ, le_rfl⟩ hx.2

/-- Strict uniqueness of the minimizer of `paretoH κ` on `(0, κ]` for `0 < κ < 1`. -/
theorem paretoH_pos_of_mem_Ico {κ x : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hx : x ∈ Set.Ico 0 κ)
    (hx0 : 0 < x) :
    0 < paretoH κ x := by
  rw [← paretoH_self hκ]
  exact strictAntiOn_paretoH_Ioc hκ hκ1 ⟨hx0, hx.2.le⟩ ⟨hκ, le_rfl⟩ hx.2

/-- For `κ = 1`, `h_1` is strictly decreasing on `(0, 1)`. -/
theorem strictAntiOn_paretoH_one_Ioo : StrictAntiOn (paretoH 1) (Set.Ioo 0 1) := by
  have hcont : ContinuousOn (paretoH 1) (Set.Ioo 0 1) := fun x hx ↦
    (hasDerivAt_paretoH one_pos hx.1 hx.2.ne).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_paretoH one_pos hx.1 hx.2.ne).deriv]
  have hφ : paretoPhi 1 x < 0 := by
    have h := strictMonoOn_paretoPhi_Ioc_one one_pos ⟨hx.1, hx.2.le⟩ ⟨one_pos, le_rfl⟩ hx.2
    simpa using h
  exact div_neg_of_neg_of_pos hφ (sq_pos_iff.mpr (sub_ne_zero.mpr hx.2.ne))

/-- For `κ = 1`, `lim_{x → 1⁻} h_1(x) = 1`. -/
theorem tendsto_paretoH_one_nhdsLT_one :
    Tendsto (paretoH 1) (𝓝[<] 1) (𝓝 1) := by
  have hderiv := (Real.hasDerivAt_log one_ne_zero).tendsto_slope
  simp only [inv_one] at hderiv
  have heq : (fun x : ℝ ↦ paretoH 1 x) =ᶠ[𝓝[<] 1] fun x : ℝ ↦ slope Real.log 1 x := by
    filter_upwards with x
    simp [paretoH_def, slope_def_field]
  rw [tendsto_congr' heq]
  exact hderiv.mono_left (nhdsWithin_mono _ fun _ hx ↦ hx.ne)

/-- For `κ = 1`, `inf_{x ∈ (0, 1)} h_1(x) = 1`. -/
theorem isGLB_paretoH_one_Ioo : IsGLB (paretoH 1 '' Set.Ioo 0 1) 1 := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine le_of_tendsto (f := paretoH 1) (a := (1 : ℝ)) tendsto_paretoH_one_nhdsLT_one ?_
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    exact (strictAntiOn_paretoH_one_Ioo hx ⟨hx.1.trans hy.1, hy.2⟩ hy.1).le
  · intro b hb
    refine ge_of_tendsto (f := paretoH 1) (a := (1 : ℝ)) tendsto_paretoH_one_nhdsLT_one ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact hb ⟨x, hx, rfl⟩

/-- For `κ = 1`, `sInf (h_1 '' (0, 1)) = 1`. -/
theorem sInf_paretoH_one_Ioo : sInf (paretoH 1 '' Set.Ioo 0 1) = 1 :=
  isGLB_paretoH_one_Ioo.csInf_eq ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩

/-- Boundary limit `lim_{x → 0⁺} φ_κ(x) = -∞` for `κ > 0`. -/
theorem tendsto_paretoPhi_nhdsGT_zero {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (paretoPhi κ) (𝓝[>] 0) atBot := by
  have hsplit : paretoPhi κ =ᶠ[𝓝[>] 0]
      fun x : ℝ ↦ (1 + Real.log κ) - (x * Real.log x + 1) / x := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [paretoPhi_def, Real.log_div hx.ne' hκ.ne']
    field_simp [hx.ne']
    ring
  rw [tendsto_congr' hsplit]
  have hmul : Tendsto (fun x : ℝ ↦ x * Real.log x + 1) (𝓝[>] 0) (𝓝 1) := by
    have hc : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      have h := Real.continuous_mul_log.continuousAt.tendsto (x := (0 : ℝ))
      simp only [zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    simpa only [zero_add] using hc.add_const 1
  have hdiv : Tendsto (fun x : ℝ ↦ (x * Real.log x + 1) / x) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using hmul.pos_mul_atTop one_pos tendsto_inv_nhdsGT_zero
  simpa only [sub_eq_add_neg, Function.comp_def] using
    (tendsto_const_nhds (x := 1 + Real.log κ)).add_atBot (tendsto_neg_atTop_atBot.comp hdiv)

/-- For `κ > 1`, `φ_κ` has a unique zero in `(0, 1)`. -/
theorem existsUnique_paretoPhi_eq_zero {κ : ℝ} (hκ : 1 < κ) :
    ∃! x₀ ∈ Set.Ioo (0 : ℝ) 1, paretoPhi κ x₀ = 0 := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have h1 : 0 < paretoPhi κ 1 := by
    rw [paretoPhi_one]
    exact Real.log_pos hκ
  have hev := ((tendsto_paretoPhi_nhdsGT_zero hκ0).eventually (eventually_lt_atBot 0)).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one))
  obtain ⟨a, ha_neg, ha_mem⟩ := hev.exists
  have hcont : ContinuousOn (paretoPhi κ) (Set.Icc a 1) :=
    (continuousOn_paretoPhi_Ioc hκ0).mono fun x hx ↦ ⟨ha_mem.1.trans_le hx.1, hx.2⟩
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc ha_mem.2.le hcont ⟨ha_neg.le, h1.le⟩
  have hx₀_pos : 0 < x₀ := ha_mem.1.trans_le hx₀_mem.1
  have hx₀_lt : x₀ < 1 := by
    refine lt_of_le_of_ne hx₀_mem.2 ?_
    rintro rfl
    linarith
  refine ⟨x₀, ⟨⟨hx₀_pos, hx₀_lt⟩, hx₀_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy y x₀ with hlt | rfl | hgt
  · have := strictMonoOn_paretoPhi_Ioc_one hκ0 ⟨hy_mem.1, hy_mem.2.le⟩ ⟨hx₀_pos, hx₀_lt.le⟩ hlt
    linarith
  · rfl
  · have := strictMonoOn_paretoPhi_Ioc_one hκ0 ⟨hx₀_pos, hx₀_lt.le⟩ ⟨hy_mem.1, hy_mem.2.le⟩ hgt
    linarith

/-- The unique zero `x₀(κ) ∈ (0, 1)` of `φ_κ` when `κ > 1` (totalized to `1 / 2` for `κ ≤ 1`). -/
def paretoRoot (κ : ℝ) : ℝ :=
  if h : 1 < κ then Classical.choose (existsUnique_paretoPhi_eq_zero h).exists else 1 / 2

/-- For `κ > 1`, `paretoRoot κ ∈ (0, 1)`. -/
theorem paretoRoot_mem_Ioo {κ : ℝ} (hκ : 1 < κ) : paretoRoot κ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [paretoRoot]
  split_ifs
  exact (Classical.choose_spec (existsUnique_paretoPhi_eq_zero hκ).exists).1

/-- For `κ > 1`, `paretoPhi κ (paretoRoot κ) = 0`. -/
@[simp]
theorem paretoPhi_paretoRoot {κ : ℝ} (hκ : 1 < κ) : paretoPhi κ (paretoRoot κ) = 0 := by
  rw [paretoRoot]
  split_ifs
  exact (Classical.choose_spec (existsUnique_paretoPhi_eq_zero hκ).exists).2

/-- Any zero `x ∈ (0, 1)` of `paretoPhi κ` (`κ > 1`) equals `paretoRoot κ`. -/
theorem paretoRoot_eq_of_eq_zero {κ x : ℝ} (hκ : 1 < κ) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hφ : paretoPhi κ x = 0) : x = paretoRoot κ :=
  (existsUnique_paretoPhi_eq_zero hκ).unique ⟨hx, hφ⟩
    ⟨paretoRoot_mem_Ioo hκ, paretoPhi_paretoRoot hκ⟩

/-- For `κ > 1`, `paretoH κ` is strictly decreasing on `(0, x₀(κ)]`. -/
theorem strictAntiOn_paretoH_Ioc_root {κ : ℝ} (hκ : 1 < κ) :
    StrictAntiOn (paretoH κ) (Set.Ioc 0 (paretoRoot κ)) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hroot := paretoRoot_mem_Ioo hκ
  have hcont : ContinuousOn (paretoH κ) (Set.Ioc 0 (paretoRoot κ)) := fun x hx ↦
    (hasDerivAt_paretoH hκ0 hx.1 (hx.2.trans_lt hroot.2).ne).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (paretoRoot κ)) hcont fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  have hx1 : x ≠ 1 := (hx.2.trans hroot.2).ne
  rw [(hasDerivAt_paretoH hκ0 hx.1 hx1).deriv]
  have hφ : paretoPhi κ x < 0 := by
    rw [← paretoPhi_paretoRoot hκ]
    exact strictMonoOn_paretoPhi_Ioc_one hκ0 ⟨hx.1, (hx.2.trans hroot.2).le⟩
      ⟨hroot.1, hroot.2.le⟩ hx.2
  exact div_neg_of_neg_of_pos hφ (sq_pos_iff.mpr (sub_ne_zero.mpr hx1))

/-- For `κ > 1`, `paretoH κ` is strictly increasing on `[x₀(κ), 1)`. -/
theorem strictMonoOn_paretoH_Ico_root {κ : ℝ} (hκ : 1 < κ) :
    StrictMonoOn (paretoH κ) (Set.Ico (paretoRoot κ) 1) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hroot := paretoRoot_mem_Ioo hκ
  have hcont : ContinuousOn (paretoH κ) (Set.Ico (paretoRoot κ) 1) := fun x hx ↦
    (hasDerivAt_paretoH hκ0 (hroot.1.trans_le hx.1) hx.2.ne).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ico (paretoRoot κ) 1) hcont fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have hx0 : 0 < x := hroot.1.trans hx.1
  rw [(hasDerivAt_paretoH hκ0 hx0 hx.2.ne).deriv]
  have hφ : 0 < paretoPhi κ x := by
    rw [← paretoPhi_paretoRoot hκ]
    exact strictMonoOn_paretoPhi_Ioc_one hκ0 ⟨hroot.1, hroot.2.le⟩ ⟨hx0, hx.2.le⟩ hx.1
  exact div_pos hφ (sq_pos_iff.mpr (sub_ne_zero.mpr hx.2.ne))

/-- For `κ > 1`, `h_κ` attains its unique minimum on `(0, 1)` at `x₀(κ) = paretoRoot κ`. -/
theorem isLeast_paretoH_Ioo {κ : ℝ} (hκ : 1 < κ) :
    IsLeast (paretoH κ '' Set.Ioo 0 1) (paretoH κ (paretoRoot κ)) := by
  have hroot := paretoRoot_mem_Ioo hκ
  refine ⟨⟨paretoRoot κ, hroot, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases le_total x (paretoRoot κ) with hle | hge
  · exact (strictAntiOn_paretoH_Ioc_root hκ).antitoneOn ⟨hx.1, hle⟩ ⟨hroot.1, le_rfl⟩ hle
  · exact (strictMonoOn_paretoH_Ico_root hκ).monotoneOn ⟨le_rfl, hroot.2⟩ ⟨hge, hx.2⟩ hge

/-- Strict uniqueness of the minimizer of `paretoH κ` on `(0, 1)` for `κ > 1`. -/
theorem paretoH_strictMin_of_one_lt {κ x : ℝ} (hκ : 1 < κ) (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hne : x ≠ paretoRoot κ) :
    paretoH κ (paretoRoot κ) < paretoH κ x := by
  have hroot := paretoRoot_mem_Ioo hκ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_paretoH_Ioc_root hκ ⟨hx.1, hlt.le⟩ ⟨hroot.1, le_rfl⟩ hlt
  · exact strictMonoOn_paretoH_Ico_root hκ ⟨le_rfl, hroot.2⟩ ⟨hgt.le, hx.2⟩ hgt

/-- Minimizing Pareto shape parameter `θ₀(κ) := 1 / (1 - x₀(κ))` for `κ > 1`. -/
def paretoMinShape (κ : ℝ) : ℝ :=
  1 / (1 - paretoRoot κ)

/-- Definitional expansion of `paretoMinShape`. -/
theorem paretoMinShape_def (κ : ℝ) : paretoMinShape κ = 1 / (1 - paretoRoot κ) := rfl

/-- For `κ > 1`, `1 < paretoMinShape κ`. -/
theorem one_lt_paretoMinShape {κ : ℝ} (hκ : 1 < κ) : 1 < paretoMinShape κ := by
  have hroot := paretoRoot_mem_Ioo hκ
  rw [paretoMinShape_def, one_lt_div (sub_pos.mpr hroot.2)]
  linarith [hroot.1]

private theorem one_sub_one_div_paretoMinShape {κ : ℝ} (hκ : 1 < κ) :
    1 - 1 / paretoMinShape κ = paretoRoot κ := by
  have h : 1 - paretoRoot κ ≠ 0 := (sub_pos.mpr (paretoRoot_mem_Ioo hκ).2).ne'
  rw [paretoMinShape_def]
  field_simp [h]
  ring

private theorem strictMono_one_sub_exp_neg :
    StrictMono (fun y : ℝ ↦ 1 - Real.exp (-y)) := fun _ _ h ↦
  sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) 1

private theorem one_sub_inv_strictMonoOn :
    StrictMonoOn (fun θ : ℝ ↦ 1 - 1 / θ) (Set.Ioi 1) := fun _ (h₁ : 1 < _) _ _ hlt ↦
  sub_lt_sub_left (one_div_lt_one_div_of_lt (zero_lt_one.trans h₁) hlt) 1

/-- For `0 < κ < 1`, `g_κ` is strictly decreasing on `(1, 1 / (1 - κ)]`. -/
theorem strictAntiOn_paretoMeanProb_Ioc {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    StrictAntiOn (paretoMeanProb κ) (Set.Ioc 1 (1 / (1 - κ))) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  rw [paretoMeanProb_eq_one_sub_exp_neg_paretoH hκ hθ₁.1,
    paretoMeanProb_eq_one_sub_exp_neg_paretoH hκ hθ₂.1]
  refine strictMono_one_sub_exp_neg ?_
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ1
  have hx₁ : 1 - 1 / θ₁ ∈ Set.Ioc 0 κ := by
    refine ⟨sub_pos.mpr (div_lt_one (zero_lt_one.trans hθ₁.1) |>.mpr hθ₁.1), ?_⟩
    have hdiv : 1 - κ ≤ 1 / θ₁ :=
      (le_div_iff₀ (zero_lt_one.trans hθ₁.1)).mpr (by
        have hle := (le_div_iff₀ h1κ).mp hθ₁.2
        linarith)
    linarith
  have hx₂ : 1 - 1 / θ₂ ∈ Set.Ioc 0 κ := by
    refine ⟨sub_pos.mpr (div_lt_one (zero_lt_one.trans hθ₂.1) |>.mpr hθ₂.1), ?_⟩
    have hdiv : 1 - κ ≤ 1 / θ₂ :=
      (le_div_iff₀ (zero_lt_one.trans hθ₂.1)).mpr (by
        have hle := (le_div_iff₀ h1κ).mp hθ₂.2
        linarith)
    linarith
  exact strictAntiOn_paretoH_Ioc hκ hκ1 hx₁ hx₂ (one_sub_inv_strictMonoOn hθ₁.1 hθ₂.1 hlt)

/-- Value of `paretoMeanProb κ` at the endpoint `1 / (1 - κ)` (`0 < κ < 1`). -/
theorem paretoMeanProb_inv_one_sub {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    paretoMeanProb κ (1 / (1 - κ)) = 0 := by
  have h1κ : 1 - κ ≠ 0 := (sub_pos.mpr hκ1).ne'
  rw [paretoMeanProb_def,
    show (1 / (1 - κ) - 1) / (κ * (1 / (1 - κ))) = 1 by field_simp [h1κ, hκ.ne']; ring,
    Real.one_rpow, sub_self]

/-- For `0 < κ < 1`, `g_κ` attains its minimum `0` on `(1, 1 / (1 - κ)]` at `θ = 1 / (1 - κ)`. -/
theorem isLeast_paretoMeanProb_Ioc {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    IsLeast (paretoMeanProb κ '' Set.Ioc 1 (1 / (1 - κ))) 0 := by
  have hmem : 1 / (1 - κ) ∈ Set.Ioc 1 (1 / (1 - κ)) :=
    ⟨(one_lt_div (sub_pos.mpr hκ1)).mpr (by linarith), le_rfl⟩
  refine ⟨⟨1 / (1 - κ), hmem, paretoMeanProb_inv_one_sub hκ hκ1⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  rw [← paretoMeanProb_inv_one_sub hκ hκ1]
  exact (strictAntiOn_paretoMeanProb_Ioc hκ hκ1).antitoneOn hθ hmem hθ.2

/-- Strict uniqueness of the minimizer of `paretoMeanProb κ` on `(1, 1 / (1 - κ)]` for
`0 < κ < 1`. -/
theorem paretoMeanProb_pos_of_mem_Ioo {κ θ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    (hθ : θ ∈ Set.Ioo 1 (1 / (1 - κ))) :
    0 < paretoMeanProb κ θ := by
  have hmem : 1 / (1 - κ) ∈ Set.Ioc 1 (1 / (1 - κ)) :=
    ⟨(one_lt_div (sub_pos.mpr hκ1)).mpr (by linarith), le_rfl⟩
  rw [← paretoMeanProb_inv_one_sub hκ hκ1]
  exact strictAntiOn_paretoMeanProb_Ioc hκ hκ1 ⟨hθ.1, hθ.2.le⟩ hmem hθ.2

/-- For `κ = 1`, `g_1` is strictly decreasing on `(1, ∞)`. -/
theorem strictAntiOn_paretoMeanProb_one_Ioi :
    StrictAntiOn (paretoMeanProb 1) (Set.Ioi 1) := by
  intro θ₁ (hθ₁ : 1 < θ₁) θ₂ (hθ₂ : 1 < θ₂) hlt
  rw [paretoMeanProb_eq_one_sub_exp_neg_paretoH one_pos hθ₁,
    paretoMeanProb_eq_one_sub_exp_neg_paretoH one_pos hθ₂]
  refine strictMono_one_sub_exp_neg ?_
  have hx₁ : 1 - 1 / θ₁ ∈ Set.Ioo 0 1 :=
    ⟨sub_pos.mpr (div_lt_one (zero_lt_one.trans hθ₁) |>.mpr hθ₁),
      sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans hθ₁))⟩
  have hx₂ : 1 - 1 / θ₂ ∈ Set.Ioo 0 1 :=
    ⟨sub_pos.mpr (div_lt_one (zero_lt_one.trans hθ₂) |>.mpr hθ₂),
      sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans hθ₂))⟩
  exact strictAntiOn_paretoH_one_Ioo hx₁ hx₂ (one_sub_inv_strictMonoOn hθ₁ hθ₂ hlt)

private theorem tendsto_one_sub_one_div_atTop :
    Tendsto (fun θ : ℝ ↦ 1 - 1 / θ) atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    exact sub_lt_self 1 (one_div_pos.mpr hθ)

/-- For `κ = 1`, `lim_{θ → ∞} g_1(θ) = 1 - exp(-1)`. -/
theorem tendsto_paretoMeanProb_one_atTop :
    Tendsto (paretoMeanProb 1) atTop (𝓝 (1 - Real.exp (-1))) := by
  have hev : paretoMeanProb 1 =ᶠ[atTop] fun θ : ℝ ↦ 1 - Real.exp (-paretoH 1 (1 - 1 / θ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with θ hθ
    exact paretoMeanProb_eq_one_sub_exp_neg_paretoH one_pos hθ
  rw [tendsto_congr' hev]
  have hh := tendsto_paretoH_one_nhdsLT_one.comp tendsto_one_sub_one_div_atTop
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hh.neg
  exact (tendsto_const_nhds (x := (1 : ℝ))).sub hexp

/-- For `κ = 1`, `inf_{θ ∈ (1, ∞)} g_1(θ) = 1 - exp(-1)`. -/
theorem isGLB_paretoMeanProb_one_Ioi :
    IsGLB (paretoMeanProb 1 '' Set.Ioi 1) (1 - Real.exp (-1)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨θ, (hθ : 1 < θ), rfl⟩
    refine le_of_tendsto (f := paretoMeanProb 1) (a := 1 - Real.exp (-1))
      tendsto_paretoMeanProb_one_atTop ?_
    filter_upwards [eventually_ge_atTop θ] with η hη
    exact strictAntiOn_paretoMeanProb_one_Ioi.antitoneOn hθ (hθ.trans_le hη) hη
  · intro b hb
    refine ge_of_tendsto (f := paretoMeanProb 1) (a := 1 - Real.exp (-1))
      tendsto_paretoMeanProb_one_atTop ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with θ hθ
    exact hb ⟨θ, hθ, rfl⟩

/-- For `κ = 1`, `sInf (g_1 '' (1, ∞)) = 1 - exp(-1)`. -/
theorem sInf_paretoMeanProb_one_Ioi :
    sInf (paretoMeanProb 1 '' Set.Ioi 1) = 1 - Real.exp (-1) :=
  isGLB_paretoMeanProb_one_Ioi.csInf_eq ⟨_, ⟨2, by norm_num, rfl⟩⟩

/-- For `κ > 1`, `g_κ` attains its global minimum on `(1, ∞)` at `θ₀(κ) = 1 / (1 - x₀(κ))`. -/
theorem isLeast_paretoMeanProb_of_one_lt {κ : ℝ} (hκ : 1 < κ) :
    IsLeast (paretoMeanProb κ '' Set.Ioi 1) (paretoMeanProb κ (paretoMinShape κ)) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hθ₀ : 1 < paretoMinShape κ := one_lt_paretoMinShape hκ
  refine ⟨⟨paretoMinShape κ, hθ₀, rfl⟩, ?_⟩
  rintro _ ⟨θ, (hθ : 1 < θ), rfl⟩
  rw [paretoMeanProb_eq_one_sub_exp_neg_paretoH hκ0 hθ₀,
    paretoMeanProb_eq_one_sub_exp_neg_paretoH hκ0 hθ, one_sub_one_div_paretoMinShape hκ]
  have hx : 1 - 1 / θ ∈ Set.Ioo 0 1 :=
    ⟨sub_pos.mpr (div_lt_one (zero_lt_one.trans hθ) |>.mpr hθ),
      sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans hθ))⟩
  exact strictMono_one_sub_exp_neg.monotone ((isLeast_paretoH_Ioo hκ).2 ⟨1 - 1 / θ, hx, rfl⟩)

/-- Strict uniqueness of the minimizer of `paretoMeanProb κ` on `(1, ∞)` for `κ > 1`. -/
theorem paretoMeanProb_strictMin_of_one_lt {κ θ : ℝ} (hκ : 1 < κ) (hθ : 1 < θ)
    (hne : θ ≠ paretoMinShape κ) :
    paretoMeanProb κ (paretoMinShape κ) < paretoMeanProb κ θ := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have hθ₀ : 1 < paretoMinShape κ := one_lt_paretoMinShape hκ
  rw [paretoMeanProb_eq_one_sub_exp_neg_paretoH hκ0 hθ₀,
    paretoMeanProb_eq_one_sub_exp_neg_paretoH hκ0 hθ, one_sub_one_div_paretoMinShape hκ]
  have hx : 1 - 1 / θ ∈ Set.Ioo 0 1 :=
    ⟨sub_pos.mpr (div_lt_one (zero_lt_one.trans hθ) |>.mpr hθ),
      sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans hθ))⟩
  refine strictMono_one_sub_exp_neg (paretoH_strictMin_of_one_lt hκ hx ?_)
  intro heq
  apply hne
  have h1 : 1 / θ = 1 - paretoRoot κ := by linarith
  have hr : 1 - paretoRoot κ ≠ 0 := (sub_pos.mpr (paretoRoot_mem_Ioo hκ).2).ne'
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  rw [paretoMinShape_def]
  field_simp [hθ0.ne', hr] at h1 ⊢
  linarith

/-! ### Measure-level formulations on `paretoMeasure` and joint non-vacuity witnesses -/

/-- For `a > 0` and `0 < κ < 1`, on `θ ∈ (1, 1 / (1 - κ)]`, `P(X_θ ≤ κ E[X_θ])` attains its
minimum `0` at `θ = 1 / (1 - κ)`. -/
theorem isLeast_measureReal_le_mul_integral_pareto_of_lt_one {a κ : ℝ} (ha : 0 < a)
    (hκ : 0 < κ) (hκ1 : κ < 1) :
    IsLeast ((fun θ : ℝ ↦ (paretoMeasure a θ).real
      {x | x ≤ κ * ∫ y, y ∂paretoMeasure a θ}) '' Set.Ioc 1 (1 / (1 - κ))) 0 := by
  have heq : (fun θ : ℝ ↦ (paretoMeasure a θ).real
      {x | x ≤ κ * ∫ y, y ∂paretoMeasure a θ}) '' Set.Ioc 1 (1 / (1 - κ)) =
      paretoMeanProb κ '' Set.Ioc 1 (1 / (1 - κ)) := by
    ext y
    constructor <;> rintro ⟨θ, hθ, rfl⟩ <;> refine ⟨θ, hθ, ?_⟩
    · simpa only [id] using (measureReal_le_mul_integral_paretoMeasure ha hθ.1 hκ
        (Or.inl ⟨hκ1, hθ.2⟩) (HasLaw.id (μ := paretoMeasure a θ))).symm
    · simpa only [id] using measureReal_le_mul_integral_paretoMeasure ha hθ.1 hκ
        (Or.inl ⟨hκ1, hθ.2⟩) (HasLaw.id (μ := paretoMeasure a θ))
  rw [heq]
  exact isLeast_paretoMeanProb_Ioc hκ hκ1

/-- For `a > 0` and `κ = 1`, the infimum over `θ ∈ (1, ∞)` of `P(X_θ ≤ E[X_θ])` is
`1 - exp(-1)`. -/
theorem isGLB_measureReal_le_mul_integral_pareto_one {a : ℝ} (ha : 0 < a) :
    IsGLB ((fun θ : ℝ ↦ (paretoMeasure a θ).real
      {x | x ≤ ∫ y, y ∂paretoMeasure a θ}) '' Set.Ioi 1) (1 - Real.exp (-1)) := by
  have heq : (fun θ : ℝ ↦ (paretoMeasure a θ).real
      {x | x ≤ ∫ y, y ∂paretoMeasure a θ}) '' Set.Ioi 1 =
      paretoMeanProb 1 '' Set.Ioi 1 := by
    ext y
    constructor <;> rintro ⟨θ, (hθ : 1 < θ), rfl⟩ <;> refine ⟨θ, hθ, ?_⟩
    · simpa only [id, one_mul] using
        (measureReal_le_mul_integral_paretoMeasure ha hθ one_pos (Or.inr le_rfl)
          (HasLaw.id (μ := paretoMeasure a θ))).symm
    · simpa only [id, one_mul] using
        measureReal_le_mul_integral_paretoMeasure ha hθ one_pos (Or.inr le_rfl)
          (HasLaw.id (μ := paretoMeasure a θ))
  rw [heq]
  exact isGLB_paretoMeanProb_one_Ioi

/-- For `a > 0` and `κ > 1`, `P(X_θ ≤ κ E[X_θ])` attains its minimum over `θ ∈ (1, ∞)` at
`θ₀(κ) = paretoMinShape κ`. -/
theorem isLeast_measureReal_le_mul_integral_pareto_of_one_lt {a κ : ℝ} (ha : 0 < a) (hκ : 1 < κ) :
    IsLeast ((fun θ : ℝ ↦ (paretoMeasure a θ).real
      {x | x ≤ κ * ∫ y, y ∂paretoMeasure a θ}) '' Set.Ioi 1)
      (paretoMeanProb κ (paretoMinShape κ)) := by
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  have heq : (fun θ : ℝ ↦ (paretoMeasure a θ).real
      {x | x ≤ κ * ∫ y, y ∂paretoMeasure a θ}) '' Set.Ioi 1 =
      paretoMeanProb κ '' Set.Ioi 1 := by
    ext y
    constructor <;> rintro ⟨θ, (hθ : 1 < θ), rfl⟩ <;> refine ⟨θ, hθ, ?_⟩
    · simpa only [id] using
        (measureReal_le_mul_integral_paretoMeasure ha hθ hκ0 (Or.inr hκ.le)
          (HasLaw.id (μ := paretoMeasure a θ))).symm
    · simpa only [id] using
        measureReal_le_mul_integral_paretoMeasure ha hθ hκ0 (Or.inr hκ.le)
          (HasLaw.id (μ := paretoMeasure a θ))
  rw [heq]
  exact isLeast_paretoMeanProb_of_one_lt hκ

/-- Intended-domain witness at `a = 1, θ = 2, κ = 1`: `paretoMeasure 1 2` has expectation `2` and
`P(X ≤ E[X]) = 3 / 4`. -/
theorem pareto_witness_one_two :
    (paretoMeasure 1 2).real {x | x ≤ ∫ y, y ∂paretoMeasure 1 2} = 3 / 4 := by
  have h := measureReal_le_mul_integral_paretoMeasure (a := 1) (θ := 2) (κ := 1)
    one_pos one_lt_two one_pos (Or.inr le_rfl) (HasLaw.id (μ := paretoMeasure 1 2))
  simp only [id, one_mul] at h
  rw [h, paretoMeanProb_def]
  norm_num

/-- Intended-domain witness for `κ = 2 > 1`: `1 < θ₀(2)` and
`φ_2(1 - 1 / θ₀(2)) = φ_2(x₀(2)) = 0`. -/
theorem pareto_witness_one_lt :
    1 < paretoMinShape 2 ∧ paretoPhi 2 (paretoRoot 2) = 0 ∧
      paretoPhi 2 (1 - 1 / paretoMinShape 2) = 0 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  exact ⟨one_lt_paretoMinShape h2, paretoPhi_paretoRoot h2,
    by rw [one_sub_one_div_paretoMinShape h2, paretoPhi_paretoRoot h2]⟩

end

end Papers.arxiv_2305_02114
