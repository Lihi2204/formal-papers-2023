module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ruschel, Benoit Huard, "Sounding the
   metabolic orchestra: A delay dynamical systems perspective on the glucose-insulin regulatory
   response to on-off glucose infusion", arXiv:2310.02697, https://arxiv.org/abs/2310.02697.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Delayed Glucose-Insulin Regulatory Model, Positivity, and Fasting Equilibrium

This module formalizes the system-level two-delay glucose-insulin regulatory feedback model
studied by Ruschel and Huard under standard Lean axioms. We formalize the general Hill response
functions, the five physiological metabolic pathways and their standard clinical parameter
values, the two-delay differential equation solution predicates, forward strict positivity
invariance and exponential dissipative upper bounds on finite horizons, existence and uniqueness
of the positive equilibrium under constant glucose and insulin infusion rates, and rigorous
rational enclosures for the physiological fasting equilibrium `(G*, I*)`.

## Main declarations

- `Papers.«arxiv-2310.02697».hillFn`: Hill response nonlinearity `M * x ^ h / (x ^ h + K ^ h)`
  together with positivity, saturation bounds, reciprocal-exponent identities, monotonicity and
  antitonicity on `(0, ∞)`, boundary limits, and exact derivatives.
- `Papers.«arxiv-2310.02697».insulinProdPathway`,
  `Papers.«arxiv-2310.02697».glucoseUtilIndepPathway`,
  `Papers.«arxiv-2310.02697».glucoseUtilLinearFactor`,
  `Papers.«arxiv-2310.02697».glucoseUtilDepFactor`,
  `Papers.«arxiv-2310.02697».hepaticGlucosePathway`: parameterized physiological response
  pathways `f₁, f₂, f₃, f₄, f₅` and standard specializations `stdF1`–`stdF5`, `stdD`.
- `Papers.«arxiv-2310.02697».IsGlucoseInsulinSol`,
  `Papers.«arxiv-2310.02697».IsGlucoseInsulinSolOn`: solution predicates for the two-delay
  glucose-insulin feedback system.
- `Papers.«arxiv-2310.02697».positivity_of_isGlucoseInsulinSolOn`,
  `Papers.«arxiv-2310.02697».dissipative_bounds_of_isStdGlucoseInsulinSolOn`: forward strict
  positivity invariance and exponential dissipative bounds for positive histories and nonnegative
  bounded infusions.
- `Papers.«arxiv-2310.02697».IsConstantInfusionEquilibrium`,
  `Papers.«arxiv-2310.02697».existsUnique_constantInfusionEquilibrium`,
  `Papers.«arxiv-2310.02697».constInfusionEquilibrium`: existence and uniqueness of the positive
  steady state under constant infusion.
- `Papers.«arxiv-2310.02697».fastingGStar`, `Papers.«arxiv-2310.02697».fastingIStar`,
  `Papers.«arxiv-2310.02697».fastingGStar_bounds`,
  `Papers.«arxiv-2310.02697».fastingIStar_bounds`: physiological fasting equilibrium and
  rigorous bounds `8400 < fastingGStar < 8800` and `67 < fastingIStar < 74`.

## Source correspondence

- `main.tex` (`arXiv:2310.02697v1`):
  - Introduction, lines 100–117: physiological interpretation of pathways `f₁`–`f₅`, delays
    `τ_I, τ_G`, and Hill nonlinearities.
  - Discussion, lines 323–324: positivity of glucose and insulin trajectories and transient
    excursions relative to physiological bounds.
  - Methods, lines 353–379, Eqs. `\label{eq:G}`–`\label{eq:I}`: two-delay DDE system, pathway
    formulas `f₁`–`f₅`, physiological constants, and unique fasting equilibrium `(G*, I*)`.
-/

public section

namespace Papers.arxiv_2310_02697

open Real Set Filter Topology

/-! ### 1. Hill Response Function -/

/-- The general Hill response function `x ↦ M * x ^ h / (x ^ h + K ^ h)` with amplitude `M`,
half-saturation scale `K`, and Hill exponent `h`. -/
noncomputable def hillFn (M K h x : ℝ) : ℝ :=
  M * x ^ h / (x ^ h + K ^ h)

theorem hillFn_def (M K h : ℝ) :
    hillFn M K h = fun x ↦ M * x ^ h / (x ^ h + K ^ h) := by
  rfl

theorem hillFn_apply (M K h x : ℝ) :
    hillFn M K h x = M * x ^ h / (x ^ h + K ^ h) := by
  rfl

/-- For positive scale `K` and positive Hill exponent `h`, `hillFn M K h 0 = 0`. -/
theorem hillFn_zero_of_pos {M K h : ℝ} (hK : 0 < K) (hh : 0 < h) :
    hillFn M K h 0 = 0 := by
  rw [hillFn_apply, Real.zero_rpow hh.ne', zero_add, mul_zero,
    div_eq_iff (Real.rpow_pos_of_pos hK h).ne', zero_mul]

/-- At the half-saturation point `x = K > 0`, `hillFn M K h K = M / 2`. -/
theorem hillFn_self {M K h : ℝ} (hK : 0 < K) :
    hillFn M K h K = M / 2 := by
  rw [hillFn_apply]
  have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
  field_simp [hKh.ne']
  ring

/-- Strict positivity of `hillFn M K h x` on `(0, ∞)` when `0 < M` and `0 < K`. -/
theorem hillFn_pos {M K h x : ℝ} (hM : 0 < M) (hK : 0 < K) (hx : 0 < x) :
    0 < hillFn M K h x := by
  rw [hillFn_apply]
  have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hx h
  have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
  positivity

/-- Nonnegativity of `hillFn M K h x` on `[0, ∞)` for `0 ≤ M`, `0 < K`, and `0 < h`. -/
theorem hillFn_nonneg_of_nonneg {M K h x : ℝ} (hM : 0 ≤ M) (hK : 0 < K) (hh : 0 < h)
    (hx : 0 ≤ x) : 0 ≤ hillFn M K h x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [hillFn_zero_of_pos hK hh]
  · rw [hillFn_apply]
    have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hxpos h
    have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
    positivity

/-- Strict saturation upper bound `hillFn M K h x < M` for `0 < M`, `0 < K`, and `0 < x`. -/
theorem hillFn_lt_top_val {M K h x : ℝ} (hM : 0 < M) (hK : 0 < K) (hx : 0 < x) :
    hillFn M K h x < M := by
  rw [hillFn_apply]
  have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hx h
  have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- Non-strict upper bound `hillFn M K h x ≤ M` on `[0, ∞)` for `0 ≤ M`, `0 < K`, `0 < h`. -/
theorem hillFn_le_top_val_of_nonneg {M K h x : ℝ} (hM : 0 ≤ M) (hK : 0 < K) (hh : 0 < h)
    (hx : 0 ≤ x) : hillFn M K h x ≤ M := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [hillFn_zero_of_pos hK hh]
    exact hM
  · rw [hillFn_apply]
    have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hxpos h
    have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- Ratio-power identity `hillFn M K h x = M / (1 + (x / K) ^ (-h))` for `0 < K` and `0 < x`. -/
theorem hillFn_eq_div_one_add_rpow {M K h x : ℝ} (hK : 0 < K) (hx : 0 < x) :
    hillFn M K h x = M / (1 + (x / K) ^ (-h)) := by
  rw [hillFn_apply]
  have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hx h
  have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
  have hdiv : (x / K) ^ (-h) = K ^ h / x ^ h := by
    rw [Real.rpow_neg (div_nonneg hx.le hK.le), Real.div_rpow hx.le hK.le, inv_div]
  rw [hdiv]
  field_simp [hxh.ne', (by linarith : x ^ h + K ^ h ≠ 0)]

/-- Negative-exponent symmetry `hillFn M K h x = M * K ^ (-h) / (x ^ (-h) + K ^ (-h))` on
`(0, ∞)`. -/
theorem hillFn_neg_eq {M K h x : ℝ} (hK : 0 < K) (hx : 0 < x) :
    hillFn M K h x = M * K ^ (-h) / (x ^ (-h) + K ^ (-h)) := by
  rw [hillFn_apply]
  have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hx h
  have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
  rw [Real.rpow_neg hx.le, Real.rpow_neg hK.le]
  field_simp [hxh.ne', hKh.ne', (by linarith : x ^ h + K ^ h ≠ 0)]
  ring

/-- Exact derivative of `hillFn M K h` on `(0, ∞)`. -/
theorem hasDerivAt_hillFn {M K h x : ℝ} (hK : 0 < K) (hx : 0 < x) :
    HasDerivAt (hillFn M K h) (M * h * K ^ h * x ^ (h - 1) / (x ^ h + K ^ h) ^ 2) x := by
  rw [hillFn_def]
  have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hx h
  have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ h) (h * x ^ (h - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hnum : HasDerivAt (fun y : ℝ ↦ M * y ^ h) (M * (h * x ^ (h - 1))) x :=
    hpow.const_mul M
  have hden : HasDerivAt (fun y : ℝ ↦ y ^ h + K ^ h) (h * x ^ (h - 1)) x :=
    hpow.add_const (K ^ h)
  convert hnum.div hden (by linarith) using 1
  field_simp [(by linarith : x ^ h + K ^ h ≠ 0)]
  ring

theorem differentiableAt_hillFn {M K h x : ℝ} (hK : 0 < K) (hx : 0 < x) :
    DifferentiableAt ℝ (hillFn M K h) x :=
  (hasDerivAt_hillFn hK hx).differentiableAt

theorem continuousAt_hillFn {M K h x : ℝ} (hK : 0 < K) (hx : 0 < x) :
    ContinuousAt (hillFn M K h) x :=
  (hasDerivAt_hillFn hK hx).continuousAt

theorem continuousOn_hillFn_Ioi {M K h : ℝ} (hK : 0 < K) :
    ContinuousOn (hillFn M K h) (Ioi 0) :=
  fun _ hx ↦ (continuousAt_hillFn hK hx).continuousWithinAt

theorem continuousOn_hillFn_Ici {M K h : ℝ} (hK : 0 < K) (hh : 0 < h) :
    ContinuousOn (hillFn M K h) (Ici 0) := by
  rw [hillFn_def]
  have hpow : ContinuousOn (fun x : ℝ ↦ x ^ h) (Ici 0) :=
    (Real.continuous_rpow_const hh.le).continuousOn
  exact (continuousOn_const.mul hpow).div (hpow.add continuousOn_const) fun x hx ↦ by
    linarith [Real.rpow_nonneg (mem_Ici.mp hx) h, Real.rpow_pos_of_pos hK h]

/-- Formula for `deriv (hillFn M K h) x` for `0 < K` and `0 < x`. -/
theorem deriv_hillFn {M K h x : ℝ} (hK : 0 < K) (hx : 0 < x) :
    deriv (hillFn M K h) x = M * h * K ^ h * x ^ (h - 1) / (x ^ h + K ^ h) ^ 2 :=
  (hasDerivAt_hillFn hK hx).deriv

/-- Positive-exponent form of `deriv (hillFn M K h) x` convenient when `h < 0`. -/
theorem deriv_hillFn_eq_neg_form {M K h x : ℝ} (hK : 0 < K) (hx : 0 < x) :
    deriv (hillFn M K h) x = M * h * K ^ (-h) * x ^ (-h - 1) / (x ^ (-h) + K ^ (-h)) ^ 2 := by
  rw [deriv_hillFn hK hx]
  have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hx h
  have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
  have hx1 : x ^ (-h - 1) = x ^ (h - 1) / (x ^ h) ^ 2 := by
    have : -h - 1 = (h - 1) - h * 2 := by ring
    rw [this, Real.rpow_sub hx, Real.rpow_mul hx.le, Real.rpow_two]
  rw [hx1, Real.rpow_neg hx.le, Real.rpow_neg hK.le]
  field_simp [hxh.ne', hKh.ne', (by linarith : x ^ h + K ^ h ≠ 0)]
  ring

/-- Dimensionless ratio form of `deriv (hillFn M K h) x` on `(0, ∞)`. -/
theorem deriv_hillFn_eq_rpow_div {M K h x : ℝ} (hK : 0 < K) (hx : 0 < x) :
    deriv (hillFn M K h) x = M * h * (x / K) ^ (-h) / (x * (1 + (x / K) ^ (-h)) ^ 2) := by
  rw [deriv_hillFn hK hx]
  have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hx h
  have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
  have hdiv : (x / K) ^ (-h) = K ^ h / x ^ h := by
    rw [Real.rpow_neg (div_nonneg hx.le hK.le), Real.div_rpow hx.le hK.le, inv_div]
  have hx1 : x ^ (h - 1) * x = x ^ h := by
    rw [← Real.rpow_add_one hx.ne']
    ring_nf
  rw [hdiv]
  field_simp [hx.ne', hxh.ne', (by linarith : x ^ h + K ^ h ≠ 0)]
  linear_combination M * h * hx1

/-- Strict positivity of `deriv (hillFn M K h) x` when `0 < M`, `0 < K`, `0 < h`, `0 < x`. -/
theorem deriv_hillFn_pos {M K h x : ℝ} (hM : 0 < M) (hK : 0 < K) (hh : 0 < h) (hx : 0 < x) :
    0 < deriv (hillFn M K h) x := by
  rw [deriv_hillFn hK hx]
  have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hx h
  have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
  have hx1 : 0 < x ^ (h - 1) := Real.rpow_pos_of_pos hx (h - 1)
  positivity

/-- Strict negativity of `deriv (hillFn M K h) x` when `0 < M`, `0 < K`, `h < 0`, `0 < x`. -/
theorem deriv_hillFn_neg {M K h x : ℝ} (hM : 0 < M) (hK : 0 < K) (hh : h < 0) (hx : 0 < x) :
    deriv (hillFn M K h) x < 0 := by
  rw [deriv_hillFn hK hx]
  have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hx h
  have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
  have hx1 : 0 < x ^ (h - 1) := Real.rpow_pos_of_pos hx (h - 1)
  have hnum : M * h * K ^ h * x ^ (h - 1) < 0 := by
    have : M * K ^ h * x ^ (h - 1) > 0 := by positivity
    nlinarith
  exact div_neg_of_neg_of_pos hnum (by positivity)

/-- Strict monotonicity of `hillFn M K h` on `(0, ∞)` for `0 < M`, `0 < K`, `0 < h`. -/
theorem strictMonoOn_hillFn {M K h : ℝ} (hM : 0 < M) (hK : 0 < K) (hh : 0 < h) :
    StrictMonoOn (hillFn M K h) (Ioi 0) := by
  intro x hx y hy hxy
  rw [hillFn_apply, hillFn_apply]
  have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hx h
  have hyh : 0 < y ^ h := Real.rpow_pos_of_pos hy h
  have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
  have hMK : 0 < M * K ^ h := mul_pos hM hKh
  have hlt : x ^ h < y ^ h := Real.rpow_lt_rpow hx.le hxy hh
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Strict monotonicity of `hillFn M K h` on `[0, ∞)` for `0 < M`, `0 < K`, `0 < h`. -/
theorem strictMonoOn_hillFn_Ici {M K h : ℝ} (hM : 0 < M) (hK : 0 < K) (hh : 0 < h) :
    StrictMonoOn (hillFn M K h) (Ici 0) := by
  intro x hx y _hy hxy
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hxpos
  · rw [hillFn_zero_of_pos hK hh]
    exact hillFn_pos hM hK hxy
  · exact strictMonoOn_hillFn hM hK hh hxpos (lt_trans hxpos hxy) hxy

/-- Strict antitonicity of `hillFn M K h` on `(0, ∞)` for `0 < M`, `0 < K`, `h < 0`. -/
theorem strictAntiOn_hillFn {M K h : ℝ} (hM : 0 < M) (hK : 0 < K) (hh : h < 0) :
    StrictAntiOn (hillFn M K h) (Ioi 0) := by
  intro x hx y hy hxy
  rw [hillFn_apply, hillFn_apply]
  have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hx h
  have hyh : 0 < y ^ h := Real.rpow_pos_of_pos hy h
  have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
  have hMK : 0 < M * K ^ h := mul_pos hM hKh
  have hgt : y ^ h < x ^ h := Real.rpow_lt_rpow_of_neg hx hxy hh
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Right-hand limit `hillFn M K h x → M` as `x → 0⁺` for inhibitory Hill exponent `h < 0`. -/
theorem tendsto_hillFn_nhdsWithin_zero_of_neg {M K h : ℝ} (hK : 0 < K) (hh : h < 0) :
    Tendsto (hillFn M K h) (nhdsWithin 0 (Ioi 0)) (nhds M) := by
  have hcongr : hillFn M K h =ᶠ[nhdsWithin 0 (Ioi 0)] fun x ↦ M / (1 + (x / K) ^ (-h)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hillFn_eq_div_one_add_rpow hK hx
  rw [tendsto_congr' hcongr]
  have hpow : Continuous (fun x : ℝ ↦ (x / K) ^ (-h)) :=
    (continuous_id.div_const K).rpow_const fun _ ↦ Or.inr (by linarith)
  have hlim : Tendsto (fun x : ℝ ↦ M / (1 + (x / K) ^ (-h))) (nhds 0)
      (nhds (M / (1 + ((0 : ℝ) / K) ^ (-h)))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add hpow.continuousAt.tendsto) (by
      rw [zero_div, Real.zero_rpow (by linarith)]
      norm_num)
  rw [zero_div, Real.zero_rpow (by linarith), add_zero, div_one] at hlim
  exact tendsto_nhdsWithin_of_tendsto_nhds hlim

/-- Decay limit `hillFn M K h x → 0` as `x → +∞` for inhibitory Hill exponent `h < 0`. -/
theorem tendsto_hillFn_atTop_of_neg {M K h : ℝ} (hK : 0 < K) (hh : h < 0) :
    Tendsto (hillFn M K h) atTop (nhds 0) := by
  have hcongr : hillFn M K h =ᶠ[atTop] fun x ↦ M / (1 + (x / K) ^ (-h)) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact hillFn_eq_div_one_add_rpow hK hx
  rw [tendsto_congr' hcongr]
  have hdiv : Tendsto (fun x : ℝ ↦ x / K) atTop atTop :=
    tendsto_id.atTop_div_const hK
  have hpow : Tendsto (fun x : ℝ ↦ (x / K) ^ (-h)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < -h)).comp hdiv
  have hden : Tendsto (fun x : ℝ ↦ 1 + (x / K) ^ (-h)) atTop atTop :=
    tendsto_const_nhds.add_atTop hpow
  exact tendsto_const_nhds.div_atTop hden

/-! ### 2. Physiological Pathway Functions and Standard Clinical Constants -/

/-- Pancreatic insulin production pathway `f₁(G) = Rm * G ^ h₁ / (G ^ h₁ + (Vg * k₁) ^ h₁)`. -/
noncomputable def insulinProdPathway (Rm Vg k1 h1 G : ℝ) : ℝ :=
  Rm * G ^ h1 / (G ^ h1 + (Vg * k1) ^ h1)

theorem insulinProdPathway_def (Rm Vg k1 h1 G : ℝ) :
    insulinProdPathway Rm Vg k1 h1 G = Rm * G ^ h1 / (G ^ h1 + (Vg * k1) ^ h1) := by
  rfl

theorem insulinProdPathway_eq_hillFn (Rm Vg k1 h1 : ℝ) :
    insulinProdPathway Rm Vg k1 h1 = hillFn Rm (Vg * k1) h1 := by
  rfl

/-- Insulin-independent glucose utilization pathway
`f₂(G) = Ub * G ^ h₂ / (G ^ h₂ + (Vg * k₂) ^ h₂)`. -/
noncomputable def glucoseUtilIndepPathway (Ub Vg k2 h2 G : ℝ) : ℝ :=
  Ub * G ^ h2 / (G ^ h2 + (Vg * k2) ^ h2)

theorem glucoseUtilIndepPathway_def (Ub Vg k2 h2 G : ℝ) :
    glucoseUtilIndepPathway Ub Vg k2 h2 G = Ub * G ^ h2 / (G ^ h2 + (Vg * k2) ^ h2) := by
  rfl

theorem glucoseUtilIndepPathway_eq_hillFn (Ub Vg k2 h2 : ℝ) :
    glucoseUtilIndepPathway Ub Vg k2 h2 = hillFn Ub (Vg * k2) h2 := by
  rfl

/-- Linear glucose factor `f₃(G) = G / (C₃ * Vg)` in insulin-dependent muscle glucose uptake. -/
noncomputable def glucoseUtilLinearFactor (C3 Vg G : ℝ) : ℝ :=
  G / (C3 * Vg)

theorem glucoseUtilLinearFactor_def (C3 Vg G : ℝ) :
    glucoseUtilLinearFactor C3 Vg G = G / (C3 * Vg) := by
  rfl

/-- Insulin-dependent glucose utilization factor
`f₄(I) = U₀ + (Um - U₀) * I ^ h₄ / (I ^ h₄ + (1 / Vi + 1 / (E * ti)) ^ (-h₄) * k₄ ^ h₄)`. -/
noncomputable def glucoseUtilDepFactor (U0 Um Vi E ti k4 h4 I : ℝ) : ℝ :=
  U0 + (Um - U0) * I ^ h4 / (I ^ h4 + (1 / Vi + 1 / (E * ti)) ^ (-h4) * k4 ^ h4)

theorem glucoseUtilDepFactor_def (U0 Um Vi E ti k4 h4 I : ℝ) :
    glucoseUtilDepFactor U0 Um Vi E ti k4 h4 I =
      U0 + (Um - U0) * I ^ h4 / (I ^ h4 + (1 / Vi + 1 / (E * ti)) ^ (-h4) * k4 ^ h4) := by
  rfl

/-- Representation of `glucoseUtilDepFactor` as `U₀ + hillFn (Um - U₀) K₄ h₄ I` with effective
half-saturation constant `K₄ = (1 / Vi + 1 / (E * ti))⁻¹ * k₄`. -/
theorem glucoseUtilDepFactor_eq_add_hillFn {U0 Um Vi E ti k4 h4 : ℝ}
    (hVi : 0 < Vi) (hE : 0 < E) (hti : 0 < ti) (hk4 : 0 ≤ k4) (I : ℝ) :
    glucoseUtilDepFactor U0 Um Vi E ti k4 h4 I =
      U0 + hillFn (Um - U0) ((1 / Vi + 1 / (E * ti))⁻¹ * k4) h4 I := by
  rw [glucoseUtilDepFactor_def, hillFn_apply]
  have ha : 0 < 1 / Vi + 1 / (E * ti) := by positivity
  rw [Real.mul_rpow (inv_nonneg.mpr ha.le) hk4, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]

/-- Hepatic glucose production pathway `f₅(I) = Rg * I ^ h₅ / (I ^ h₅ + (Vp * k₅) ^ h₅)`. -/
noncomputable def hepaticGlucosePathway (Rg Vp k5 h5 I : ℝ) : ℝ :=
  Rg * I ^ h5 / (I ^ h5 + (Vp * k5) ^ h5)

theorem hepaticGlucosePathway_def (Rg Vp k5 h5 I : ℝ) :
    hepaticGlucosePathway Rg Vp k5 h5 I = Rg * I ^ h5 / (I ^ h5 + (Vp * k5) ^ h5) := by
  rfl

theorem hepaticGlucosePathway_eq_hillFn (Rg Vp k5 h5 : ℝ) :
    hepaticGlucosePathway Rg Vp k5 h5 = hillFn Rg (Vp * k5) h5 := by
  rfl

/-- Standard maximal pancreatic insulin secretion rate `Rm = 210`. -/
noncomputable def stdRm : ℝ := 210
/-- Standard insulin distribution volume `Vi = 11`. -/
noncomputable def stdVi : ℝ := 11
/-- Standard glucose distribution space `Vg = 10`. -/
noncomputable def stdVg : ℝ := 10
/-- Standard transcapillary insulin exchange rate `E = 0.2 = 1 / 5`. -/
noncomputable def stdE : ℝ := 1 / 5
/-- Standard insulin-independent glucose utilization amplitude `Ub = 72`. -/
noncomputable def stdUb : ℝ := 72
/-- Standard interstitial insulin degradation time constant `ti = 100`. -/
noncomputable def stdTi : ℝ := 100
/-- Standard glucose utilization scaling constant `C₃ = 1000`. -/
noncomputable def stdC3 : ℝ := 1000
/-- Standard maximal hepatic glucose production rate `Rg = 180`. -/
noncomputable def stdRg : ℝ := 180
/-- Standard basal insulin-dependent glucose utilization offset `U₀ = 40`. -/
noncomputable def stdU0 : ℝ := 40
/-- Standard plasma insulin volume `Vp = 3`. -/
noncomputable def stdVp : ℝ := 3
/-- Standard maximal insulin-dependent glucose utilization rate `Um = 940`. -/
noncomputable def stdUm : ℝ := 940
/-- Standard Hill exponent `h₁ = 2` for insulin secretion. -/
noncomputable def stdH1 : ℝ := 2
/-- Standard half-saturation parameter `k₁ = 6000` for insulin secretion. -/
noncomputable def stdK1 : ℝ := 6000
/-- Standard Hill exponent `h₂ = 1.8 = 9 / 5` for insulin-independent glucose utilization. -/
noncomputable def stdH2 : ℝ := 9 / 5
/-- Standard half-saturation parameter `k₂ = 103.5 = 207 / 2` for `f₂`. -/
noncomputable def stdK2 : ℝ := 207 / 2
/-- Standard Hill exponent `h₄ = 1.5 = 3 / 2` for insulin-dependent glucose utilization. -/
noncomputable def stdH4 : ℝ := 3 / 2
/-- Standard half-saturation parameter `k₄ = 80` for `f₄`. -/
noncomputable def stdK4 : ℝ := 80
/-- Standard effective half-saturation scale `(1 / Vi + 1 / (E * ti))⁻¹ * k₄ = 17600 / 31`. -/
noncomputable def stdK4Eff : ℝ := 17600 / 31
/-- Standard inhibitory Hill exponent `h₅ = -8.54 = -427 / 50` for hepatic glucose production. -/
noncomputable def stdH5 : ℝ := -427 / 50
/-- Standard half-saturation parameter `k₅ = 26.7 = 267 / 10` for `f₅`. -/
noncomputable def stdK5 : ℝ := 267 / 10
/-- Standard plasma insulin degradation rate `d = 0.06 = 3 / 50`. -/
noncomputable def stdD : ℝ := 3 / 50

theorem stdRm_def : stdRm = 210 := by rfl
theorem stdVi_def : stdVi = 11 := by rfl
theorem stdVg_def : stdVg = 10 := by rfl
theorem stdE_def : stdE = 1 / 5 := by rfl
theorem stdUb_def : stdUb = 72 := by rfl
theorem stdTi_def : stdTi = 100 := by rfl
theorem stdC3_def : stdC3 = 1000 := by rfl
theorem stdRg_def : stdRg = 180 := by rfl
theorem stdU0_def : stdU0 = 40 := by rfl
theorem stdVp_def : stdVp = 3 := by rfl
theorem stdUm_def : stdUm = 940 := by rfl
theorem stdH1_def : stdH1 = 2 := by rfl
theorem stdK1_def : stdK1 = 6000 := by rfl
theorem stdH2_def : stdH2 = 9 / 5 := by rfl
theorem stdK2_def : stdK2 = 207 / 2 := by rfl
theorem stdH4_def : stdH4 = 3 / 2 := by rfl
theorem stdK4_def : stdK4 = 80 := by rfl
theorem stdK4Eff_def : stdK4Eff = 17600 / 31 := by rfl
theorem stdH5_def : stdH5 = -427 / 50 := by rfl
theorem stdK5_def : stdK5 = 267 / 10 := by rfl
theorem stdD_def : stdD = 3 / 50 := by rfl

/-- Standard insulin production pathway `f₁` evaluated at the physiological constants. -/
noncomputable def stdF1 (G : ℝ) : ℝ :=
  insulinProdPathway stdRm stdVg stdK1 stdH1 G

/-- Standard insulin-independent glucose utilization pathway `f₂`. -/
noncomputable def stdF2 (G : ℝ) : ℝ :=
  glucoseUtilIndepPathway stdUb stdVg stdK2 stdH2 G

/-- Standard linear glucose utilization factor `f₃`. -/
noncomputable def stdF3 (G : ℝ) : ℝ :=
  glucoseUtilLinearFactor stdC3 stdVg G

/-- Standard insulin-dependent glucose utilization factor `f₄`. -/
noncomputable def stdF4 (I : ℝ) : ℝ :=
  glucoseUtilDepFactor stdU0 stdUm stdVi stdE stdTi stdK4 stdH4 I

/-- Standard hepatic glucose production pathway `f₅`. -/
noncomputable def stdF5 (I : ℝ) : ℝ :=
  hepaticGlucosePathway stdRg stdVp stdK5 stdH5 I

theorem stdF1_eq_hillFn (G : ℝ) : stdF1 G = hillFn 210 60000 2 G := by
  change hillFn stdRm (stdVg * stdK1) stdH1 G = _
  rw [stdRm_def, stdVg_def, stdK1_def, stdH1_def]
  norm_num

theorem stdF1_eq_hillFn_fun : stdF1 = hillFn 210 60000 2 := funext stdF1_eq_hillFn
theorem stdF1_eq_sq (G : ℝ) : stdF1 G = 210 * G ^ 2 / (G ^ 2 + 60000 ^ 2) := by
  rw [stdF1_eq_hillFn, hillFn_apply, Real.rpow_two, Real.rpow_two]

theorem stdF2_eq_hillFn (G : ℝ) : stdF2 G = hillFn 72 1035 (9 / 5) G := by
  change hillFn stdUb (stdVg * stdK2) stdH2 G = _
  rw [stdUb_def, stdVg_def, stdK2_def, stdH2_def]; norm_num

theorem stdF2_eq_hillFn_fun : stdF2 = hillFn 72 1035 (9 / 5) := funext stdF2_eq_hillFn

theorem stdF3_def (G : ℝ) : stdF3 G = G / 10000 := by
  change G / (stdC3 * stdVg) = G / 10000
  rw [stdC3_def, stdVg_def]; norm_num

theorem stdF3_fun_def : stdF3 = fun G ↦ G / 10000 := funext stdF3_def

theorem stdF4_eq_add_hillFn (I : ℝ) : stdF4 I = 40 + hillFn 900 stdK4Eff (3 / 2) I := by
  change glucoseUtilDepFactor stdU0 stdUm stdVi stdE stdTi stdK4 stdH4 I = _
  rw [glucoseUtilDepFactor_eq_add_hillFn (by rw [stdVi_def]; norm_num)
    (by rw [stdE_def]; norm_num) (by rw [stdTi_def]; norm_num) (by rw [stdK4_def]; norm_num)]
  rw [stdU0_def, stdUm_def, stdVi_def, stdE_def, stdTi_def, stdK4_def, stdH4_def, stdK4Eff_def]
  norm_num

theorem stdF4_eq_add_hillFn_fun : stdF4 = fun I ↦ 40 + hillFn 900 stdK4Eff (3 / 2) I :=
  funext stdF4_eq_add_hillFn

theorem stdF5_eq_hillFn (I : ℝ) : stdF5 I = hillFn 180 (801 / 10) (-427 / 50) I := by
  change hillFn stdRg (stdVp * stdK5) stdH5 I = _
  rw [stdRg_def, stdVp_def, stdK5_def, stdH5_def]; norm_num

theorem stdF5_eq_hillFn_fun : stdF5 = hillFn 180 (801 / 10) (-427 / 50) := funext stdF5_eq_hillFn

theorem stdF1_zero : stdF1 0 = 0 := by rw [stdF1_eq_sq]; norm_num
theorem stdF2_zero : stdF2 0 = 0 := by
  rw [stdF2_eq_hillFn]; exact hillFn_zero_of_pos (by norm_num) (by norm_num)
theorem stdF3_zero : stdF3 0 = 0 := by rw [stdF3_def]; norm_num

theorem stdF1_nonneg {G : ℝ} (hG : 0 ≤ G) : 0 ≤ stdF1 G := by
  rw [stdF1_eq_hillFn]; exact hillFn_nonneg_of_nonneg (by norm_num) (by norm_num) (by norm_num) hG
theorem stdF1_pos {G : ℝ} (hG : 0 < G) : 0 < stdF1 G := by
  rw [stdF1_eq_hillFn]; exact hillFn_pos (by norm_num) (by norm_num) hG
theorem stdF1_lt {G : ℝ} (hG : 0 < G) : stdF1 G < 210 := by
  rw [stdF1_eq_hillFn]; exact hillFn_lt_top_val (by norm_num) (by norm_num) hG
theorem stdF1_le {G : ℝ} (hG : 0 ≤ G) : stdF1 G ≤ 210 := by
  rw [stdF1_eq_hillFn]
  exact hillFn_le_top_val_of_nonneg (by norm_num) (by norm_num) (by norm_num) hG

theorem stdF2_nonneg {G : ℝ} (hG : 0 ≤ G) : 0 ≤ stdF2 G := by
  rw [stdF2_eq_hillFn]; exact hillFn_nonneg_of_nonneg (by norm_num) (by norm_num) (by norm_num) hG
theorem stdF2_pos {G : ℝ} (hG : 0 < G) : 0 < stdF2 G := by
  rw [stdF2_eq_hillFn]; exact hillFn_pos (by norm_num) (by norm_num) hG
theorem stdF2_lt {G : ℝ} (hG : 0 < G) : stdF2 G < 72 := by
  rw [stdF2_eq_hillFn]; exact hillFn_lt_top_val (by norm_num) (by norm_num) hG
theorem stdF3_pos {G : ℝ} (hG : 0 < G) : 0 < stdF3 G := by rw [stdF3_def]; linarith

theorem stdF4_gt {I : ℝ} (hI : 0 < I) : 40 < stdF4 I := by
  rw [stdF4_eq_add_hillFn]
  linarith [hillFn_pos (M := 900) (K := stdK4Eff) (h := 3 / 2)
    (by norm_num) (by rw [stdK4Eff_def]; norm_num) hI]
theorem stdF4_lt {I : ℝ} (hI : 0 < I) : stdF4 I < 940 := by
  rw [stdF4_eq_add_hillFn]
  linarith [hillFn_lt_top_val (M := 900) (K := stdK4Eff) (h := 3 / 2)
    (by norm_num) (by rw [stdK4Eff_def]; norm_num) hI]
theorem stdF4_pos {I : ℝ} (hI : 0 < I) : 0 < stdF4 I := lt_trans (by norm_num) (stdF4_gt hI)

theorem stdF5_pos {I : ℝ} (hI : 0 < I) : 0 < stdF5 I := by
  rw [stdF5_eq_hillFn]; exact hillFn_pos (by norm_num) (by norm_num) hI
theorem stdF5_lt {I : ℝ} (hI : 0 < I) : stdF5 I < 180 := by
  rw [stdF5_eq_hillFn]; exact hillFn_lt_top_val (by norm_num) (by norm_num) hI

theorem strictMonoOn_stdF1 : StrictMonoOn stdF1 (Ioi 0) := by
  rw [stdF1_eq_hillFn_fun]; exact strictMonoOn_hillFn (by norm_num) (by norm_num) (by norm_num)
theorem strictMonoOn_stdF2 : StrictMonoOn stdF2 (Ioi 0) := by
  rw [stdF2_eq_hillFn_fun]; exact strictMonoOn_hillFn (by norm_num) (by norm_num) (by norm_num)
theorem strictMonoOn_stdF4 : StrictMonoOn stdF4 (Ioi 0) := by
  intro x hx y hy hxy
  rw [stdF4_eq_add_hillFn, stdF4_eq_add_hillFn]
  linarith [strictMonoOn_hillFn (M := 900) (K := stdK4Eff) (h := 3 / 2)
    (by norm_num) (by rw [stdK4Eff_def]; norm_num) (by norm_num) hx hy hxy]
theorem strictAntiOn_stdF5 : StrictAntiOn stdF5 (Ioi 0) := by
  rw [stdF5_eq_hillFn_fun]; exact strictAntiOn_hillFn (by norm_num) (by norm_num) (by norm_num)

theorem differentiableAt_stdF1 {G : ℝ} (hG : 0 < G) : DifferentiableAt ℝ stdF1 G := by
  rw [stdF1_eq_hillFn_fun]; exact differentiableAt_hillFn (by norm_num) hG
theorem differentiableAt_stdF2 {G : ℝ} (hG : 0 < G) : DifferentiableAt ℝ stdF2 G := by
  rw [stdF2_eq_hillFn_fun]; exact differentiableAt_hillFn (by norm_num) hG
theorem differentiableAt_stdF3 (G : ℝ) : DifferentiableAt ℝ stdF3 G := by
  rw [stdF3_fun_def]; exact differentiableAt_id.div_const 10000
theorem differentiableAt_stdF4 {I : ℝ} (hI : 0 < I) : DifferentiableAt ℝ stdF4 I := by
  rw [stdF4_eq_add_hillFn_fun]
  exact (differentiableAt_const 40).add
    (differentiableAt_hillFn (by rw [stdK4Eff_def]; norm_num) hI)
theorem differentiableAt_stdF5 {I : ℝ} (hI : 0 < I) : DifferentiableAt ℝ stdF5 I := by
  rw [stdF5_eq_hillFn_fun]; exact differentiableAt_hillFn (by norm_num) hI

/-- Derivative of `stdF1` on `(0, ∞)`. -/
theorem deriv_stdF1 {G : ℝ} (hG : 0 < G) :
    deriv stdF1 G = 420 * 60000 ^ 2 * G / (G ^ 2 + 60000 ^ 2) ^ 2 := by
  rw [stdF1_eq_hillFn_fun, deriv_hillFn (by norm_num) hG]
  norm_num [Real.rpow_two, Real.rpow_one]

/-- Derivative of `stdF2` on `(0, ∞)`. -/
theorem deriv_stdF2 {G : ℝ} (hG : 0 < G) :
    deriv stdF2 G =
      72 * (9 / 5) * 1035 ^ (9 / 5 : ℝ) * G ^ (4 / 5 : ℝ) /
        (G ^ (9 / 5 : ℝ) + 1035 ^ (9 / 5 : ℝ)) ^ 2 := by
  rw [stdF2_eq_hillFn_fun, deriv_hillFn (by norm_num) hG]
  norm_num

theorem deriv_stdF2_eq_hillFn (G : ℝ) :
    deriv stdF2 G = deriv (hillFn 72 1035 (9 / 5)) G := by
  rw [stdF2_eq_hillFn_fun]

/-- Derivative of `stdF3` everywhere on `ℝ`. -/
theorem deriv_stdF3 (G : ℝ) : deriv stdF3 G = 1 / 10000 := by
  rw [stdF3_fun_def]
  exact ((hasDerivAt_id G).div_const 10000).deriv

/-- Derivative of `stdF4` on `(0, ∞)` in terms of `hillFn`. -/
theorem deriv_stdF4_eq_hillFn {I : ℝ} (hI : 0 < I) :
    deriv stdF4 I = deriv (hillFn 900 stdK4Eff (3 / 2)) I := by
  rw [stdF4_eq_add_hillFn_fun]
  have hh := hasDerivAt_hillFn (M := 900) (K := stdK4Eff) (h := 3 / 2)
    (by rw [stdK4Eff_def]; norm_num) hI
  rw [(hh.const_add 40).deriv, hh.deriv]

/-- Explicit derivative of `stdF4` on `(0, ∞)`. -/
theorem deriv_stdF4 {I : ℝ} (hI : 0 < I) :
    deriv stdF4 I =
      900 * (3 / 2) * stdK4Eff ^ (3 / 2 : ℝ) * I ^ (1 / 2 : ℝ) /
        (I ^ (3 / 2 : ℝ) + stdK4Eff ^ (3 / 2 : ℝ)) ^ 2 := by
  rw [deriv_stdF4_eq_hillFn hI, deriv_hillFn (by rw [stdK4Eff_def]; norm_num) hI]
  norm_num

/-- Derivative of `stdF5` on `(0, ∞)` in positive-exponent form. -/
theorem deriv_stdF5 {I : ℝ} (hI : 0 < I) :
    deriv stdF5 I =
      180 * (-427 / 50) * (801 / 10 : ℝ) ^ (427 / 50 : ℝ) * I ^ (377 / 50 : ℝ) /
        (I ^ (427 / 50 : ℝ) + (801 / 10 : ℝ) ^ (427 / 50 : ℝ)) ^ 2 := by
  rw [stdF5_eq_hillFn_fun, deriv_hillFn_eq_neg_form (by norm_num) hI]
  norm_num

theorem deriv_stdF5_eq_hillFn (I : ℝ) :
    deriv stdF5 I = deriv (hillFn 180 (801 / 10) (-427 / 50)) I := by
  rw [stdF5_eq_hillFn_fun]

theorem deriv_stdF1_pos {G : ℝ} (hG : 0 < G) : 0 < deriv stdF1 G := by
  rw [stdF1_eq_hillFn_fun]; exact deriv_hillFn_pos (by norm_num) (by norm_num) (by norm_num) hG

theorem deriv_stdF2_pos {G : ℝ} (hG : 0 < G) : 0 < deriv stdF2 G := by
  rw [deriv_stdF2_eq_hillFn]; exact deriv_hillFn_pos (by norm_num) (by norm_num) (by norm_num) hG

theorem deriv_stdF3_pos (G : ℝ) : 0 < deriv stdF3 G := by
  rw [deriv_stdF3]; norm_num

theorem deriv_stdF4_pos {I : ℝ} (hI : 0 < I) : 0 < deriv stdF4 I := by
  rw [deriv_stdF4_eq_hillFn hI]
  exact deriv_hillFn_pos (by norm_num) (by rw [stdK4Eff_def]; norm_num) (by norm_num) hI

theorem deriv_stdF5_neg {I : ℝ} (hI : 0 < I) : deriv stdF5 I < 0 := by
  rw [deriv_stdF5_eq_hillFn]; exact deriv_hillFn_neg (by norm_num) (by norm_num) (by norm_num) hI

/-! ### 3. Two-Delay Glucose-Insulin DDE Solution Predicates -/

/-- Global solution predicate on `ℝ` for the two-delay glucose-insulin feedback system
`G'(t) = Gin(t) - f₂(G(t)) - f₃(G(t)) * f₄(I(t)) + f₅(I(t - τ_G))` and
`I'(t) = Iin(t) + f₁(G(t - τ_I)) - d * I(t)`. -/
def IsGlucoseInsulinSol (f1 f2 f3 f4 f5 : ℝ → ℝ) (d tauI tauG : ℝ)
    (Gin Iin G I : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt G (Gin t - f2 (G t) - f3 (G t) * f4 (I t) + f5 (I (t - tauG))) t ∧
    HasDerivAt I (Iin t + f1 (G (t - tauI)) - d * I t) t

@[simp]
theorem isGlucoseInsulinSol_iff (f1 f2 f3 f4 f5 : ℝ → ℝ) (d tauI tauG : ℝ)
    (Gin Iin G I : ℝ → ℝ) :
    IsGlucoseInsulinSol f1 f2 f3 f4 f5 d tauI tauG Gin Iin G I ↔
      ∀ t : ℝ,
        HasDerivAt G (Gin t - f2 (G t) - f3 (G t) * f4 (I t) + f5 (I (t - tauG))) t ∧
        HasDerivAt I (Iin t + f1 (G (t - tauI)) - d * I t) t := by
  rfl

/-- Solution predicate on a time set `s ⊆ ℝ` for the two-delay glucose-insulin feedback system. -/
def IsGlucoseInsulinSolOn (f1 f2 f3 f4 f5 : ℝ → ℝ) (d tauI tauG : ℝ)
    (Gin Iin G I : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt G (Gin t - f2 (G t) - f3 (G t) * f4 (I t) + f5 (I (t - tauG))) t ∧
    HasDerivAt I (Iin t + f1 (G (t - tauI)) - d * I t) t

@[simp]
theorem isGlucoseInsulinSolOn_iff (f1 f2 f3 f4 f5 : ℝ → ℝ) (d tauI tauG : ℝ)
    (Gin Iin G I : ℝ → ℝ) (s : Set ℝ) :
    IsGlucoseInsulinSolOn f1 f2 f3 f4 f5 d tauI tauG Gin Iin G I s ↔
      ∀ t ∈ s,
        HasDerivAt G (Gin t - f2 (G t) - f3 (G t) * f4 (I t) + f5 (I (t - tauG))) t ∧
        HasDerivAt I (Iin t + f1 (G (t - tauI)) - d * I t) t := by
  rfl

/-- Global solution predicate specialized to the standard physiological pathways `stdF1`–`stdF5`
and insulin degradation rate `stdD`. -/
def IsStdGlucoseInsulinSol (tauI tauG : ℝ) (Gin Iin G I : ℝ → ℝ) : Prop :=
  IsGlucoseInsulinSol stdF1 stdF2 stdF3 stdF4 stdF5 stdD tauI tauG Gin Iin G I

@[simp]
theorem isStdGlucoseInsulinSol_iff (tauI tauG : ℝ) (Gin Iin G I : ℝ → ℝ) :
    IsStdGlucoseInsulinSol tauI tauG Gin Iin G I ↔
      IsGlucoseInsulinSol stdF1 stdF2 stdF3 stdF4 stdF5 stdD tauI tauG Gin Iin G I := by
  rfl

/-- Set-restricted solution predicate specialized to the standard physiological pathways
`stdF1`–`stdF5` and degradation rate `stdD`. -/
def IsStdGlucoseInsulinSolOn (tauI tauG : ℝ) (Gin Iin G I : ℝ → ℝ) (s : Set ℝ) : Prop :=
  IsGlucoseInsulinSolOn stdF1 stdF2 stdF3 stdF4 stdF5 stdD tauI tauG Gin Iin G I s

@[simp]
theorem isStdGlucoseInsulinSolOn_iff (tauI tauG : ℝ) (Gin Iin G I : ℝ → ℝ) (s : Set ℝ) :
    IsStdGlucoseInsulinSolOn tauI tauG Gin Iin G I s ↔
      IsGlucoseInsulinSolOn stdF1 stdF2 stdF3 stdF4 stdF5 stdD tauI tauG Gin Iin G I s := by
  rfl

/-! ### 4. Forward Strict Positivity and Exponential Dissipative Bounds -/

/-- Forward strict positivity invariance: for any continuous trajectory `(G, I)` on
`[-max τ_I τ_G, T]` solving the two-delay glucose-insulin DDE on `(0, T]` (or `[0, T]`) with
strictly positive initial history on `[-max τ_I τ_G, 0]` and nonnegative infusion rates
`Gin, Iin ≥ 0`, both `G(t) > 0` and `I(t) > 0` hold for all `t ∈ [0, T]`. -/
theorem positivity_of_isGlucoseInsulinSolOn {f1 f2 f3 f4 f5 : ℝ → ℝ}
    {d tauI tauG T : ℝ} {Gin Iin G I : ℝ → ℝ}
    (hf1 : ∀ u, 0 ≤ u → 0 ≤ f1 u) (hf2 : f2 0 = 0) (hf3 : f3 0 = 0)
    (hf5 : ∀ v, 0 < v → 0 < f5 v)
    (htauI : 0 ≤ tauI) (htauG : 0 ≤ tauG)
    (hGcont : ContinuousOn G (Icc (-max tauI tauG) T))
    (hIcont : ContinuousOn I (Icc (-max tauI tauG) T))
    (hsol : IsGlucoseInsulinSolOn f1 f2 f3 f4 f5 d tauI tauG Gin Iin G I (Ioc 0 T))
    (hhist : ∀ s ∈ Icc (-max tauI tauG) 0, 0 < G s ∧ 0 < I s)
    (hinf : ∀ t ∈ Icc 0 T, 0 ≤ Gin t ∧ 0 ≤ Iin t) :
    ∀ t ∈ Icc 0 T, 0 < G t ∧ 0 < I t := by
  let τ := max tauI tauG
  have hτI : tauI ≤ τ := le_max_left _ _
  have hτG : tauG ≤ τ := le_max_right _ _
  have hτ : 0 ≤ τ := le_trans htauI hτI
  have hsub : Icc (0 : ℝ) T ⊆ Icc (-τ) T := fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨t0, ht0Icc, ht0bad⟩ := hnot
  let S : Set ℝ := (Icc 0 T ∩ G ⁻¹' Iic 0) ∪ (Icc 0 T ∩ I ⁻¹' Iic 0)
  have hS_closed : IsClosed S :=
    ((hGcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
      ((hIcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have hS_ne : S.Nonempty := by
    refine ⟨t0, ?_⟩
    by_cases hGt0 : 0 < G t0
    · exact Or.inr ⟨ht0Icc, ht0bad hGt0⟩
    · exact Or.inl ⟨ht0Icc, le_of_not_gt hGt0⟩
  have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ by rcases hs with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.1⟩
  let tStar := sInf S
  have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htStar_Icc : tStar ∈ Icc 0 T := by rcases htStar_mem with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have h0_pos : 0 < G 0 ∧ 0 < I 0 := hhist 0 ⟨by linarith, le_rfl⟩
  have htStar_pos : 0 < tStar := by
    rcases eq_or_lt_of_le htStar_Icc.1 with h0 | hpos
    · exfalso
      rw [← h0] at htStar_mem
      rcases htStar_mem with ⟨_, hG0⟩ | ⟨_, hI0⟩ <;>
        simp only [mem_preimage, mem_Iic] at * <;> linarith [h0_pos.1, h0_pos.2]
    · exact hpos
  have hbefore : ∀ s ∈ Icc (-τ) T, s < tStar → 0 < G s ∧ 0 < I s := by
    intro s hs hslt
    by_cases hs0 : s ≤ 0
    · exact hhist s ⟨hs.1, hs0⟩
    · push Not at hs0
      by_contra hsbad
      push Not at hsbad
      have hsS : s ∈ S := by
        by_cases hGs : 0 < G s
        · exact Or.inr ⟨⟨hs0.le, hs.2⟩, hsbad hGs⟩
        · exact Or.inl ⟨⟨hs0.le, hs.2⟩, le_of_not_gt hGs⟩
      linarith [csInf_le hS_bdd hsS]
  have hne : (𝓝[Ioo 0 tStar] tStar).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo htStar_pos.ne]
    exact ⟨htStar_pos.le, le_rfl⟩
  have hIoosub : Ioo 0 tStar ⊆ Icc (-τ) T :=
    fun s hs ↦ ⟨by linarith [hs.1], le_trans hs.2.le htStar_Icc.2⟩
  have hGtStar_nonneg : 0 ≤ G tStar := by
    have hlim := ((hGcont tStar (hsub htStar_Icc)).mono hIoosub).tendsto
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hbefore s (hIoosub hs) hs.2).1.le
  have hG_nonneg : ∀ s ∈ Icc (-τ) tStar, 0 ≤ G s := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hslt
    · exact hGtStar_nonneg
    · exact (hbefore s ⟨hs.1, le_trans hs.2 htStar_Icc.2⟩ hslt).1.le
  let φ : ℝ → ℝ := fun t ↦ Real.exp (d * t) * I t
  have hφ_cont : ContinuousOn φ (Icc 0 tStar) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hIcont.mono fun s hs ↦ ⟨by linarith [hs.1], le_trans hs.2 htStar_Icc.2⟩)
  have hφ_mono : MonotoneOn φ (Icc 0 tStar) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 tStar) hφ_cont
      (f' := fun t ↦ Real.exp (d * t) * (Iin t + f1 (G (t - tauI)))) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      have htIoc : t ∈ Ioc 0 T := ⟨ht.1, le_trans ht.2.le htStar_Icc.2⟩
      have hexp : HasDerivAt (fun s ↦ Real.exp (d * s)) (d * Real.exp (d * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul d).exp
      have hId := (hsol t htIoc).2
      have hmul := hexp.mul hId
      have heq : d * Real.exp (d * t) * I t +
          Real.exp (d * t) * (Iin t + f1 (G (t - tauI)) - d * I t) =
          Real.exp (d * t) * (Iin t + f1 (G (t - tauI))) := by ring
      rw [heq] at hmul
      exact hmul.hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hdelay : t - tauI ∈ Icc (-τ) tStar := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hIin : 0 ≤ Iin t := (hinf t ⟨ht.1.le, le_trans ht.2.le htStar_Icc.2⟩).2
      have hf1t : 0 ≤ f1 (G (t - tauI)) := hf1 _ (hG_nonneg _ hdelay)
      positivity
  have hItStar_pos : 0 < I tStar := by
    have hle : φ 0 ≤ φ tStar :=
      hφ_mono ⟨le_rfl, htStar_pos.le⟩ ⟨htStar_pos.le, le_rfl⟩ htStar_pos.le
    simp only [φ, mul_zero, Real.exp_zero, one_mul] at hle
    have hexp : 0 < Real.exp (d * tStar) := Real.exp_pos _
    exact pos_of_mul_pos_right (lt_of_lt_of_le h0_pos.2 hle) hexp.le
  have hI_pos : ∀ s ∈ Icc (-τ) tStar, 0 < I s := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hslt
    · exact hItStar_pos
    · exact (hbefore s ⟨hs.1, le_trans hs.2 htStar_Icc.2⟩ hslt).2
  have hGtStar_zero : G tStar = 0 := by
    rcases htStar_mem with ⟨_, hG0⟩ | ⟨_, hI0⟩
    · simp only [mem_preimage, mem_Iic] at hG0
      exact le_antisymm hG0 hGtStar_nonneg
    · simp only [mem_preimage, mem_Iic] at hI0
      linarith
  have hGd := (hsol tStar ⟨htStar_pos, htStar_Icc.2⟩).1
  set g' := Gin tStar - f2 (G tStar) - f3 (G tStar) * f4 (I tStar) + f5 (I (tStar - tauG))
  have hg'_pos : 0 < g' := by
    have hdelayG : tStar - tauG ∈ Icc (-τ) tStar := ⟨by linarith, by linarith⟩
    have hf5_pos : 0 < f5 (I (tStar - tauG)) := hf5 _ (hI_pos _ hdelayG)
    have hGin_nonneg : 0 ≤ Gin tStar := (hinf tStar htStar_Icc).1
    simp only [g', hGtStar_zero, hf2, hf3, zero_mul, sub_zero]
    linarith
  have hslope_tendsto : Tendsto (slope G tStar) (𝓝[Ioo 0 tStar] tStar) (𝓝 g') :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hGd).1.mono_left
      (nhdsWithin_mono tStar Ioo_subset_Iio_self)
  have hg'_nonpos : g' ≤ 0 := by
    refine le_of_tendsto hslope_tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field, hGtStar_zero, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hbefore s (hIoosub hs) hs.2).1.le (by linarith [hs.2])
  linarith

/-- Forward strict positivity invariance specialized to `IsGlucoseInsulinSolOn ... (Icc 0 T)`. -/
theorem positivity_of_isGlucoseInsulinSolOn_Icc {f1 f2 f3 f4 f5 : ℝ → ℝ}
    {d tauI tauG T : ℝ} {Gin Iin G I : ℝ → ℝ}
    (hf1 : ∀ u, 0 ≤ u → 0 ≤ f1 u) (hf2 : f2 0 = 0) (hf3 : f3 0 = 0)
    (hf5 : ∀ v, 0 < v → 0 < f5 v)
    (htauI : 0 ≤ tauI) (htauG : 0 ≤ tauG)
    (hGcont : ContinuousOn G (Icc (-max tauI tauG) T))
    (hIcont : ContinuousOn I (Icc (-max tauI tauG) T))
    (hsol : IsGlucoseInsulinSolOn f1 f2 f3 f4 f5 d tauI tauG Gin Iin G I (Icc 0 T))
    (hhist : ∀ s ∈ Icc (-max tauI tauG) 0, 0 < G s ∧ 0 < I s)
    (hinf : ∀ t ∈ Icc 0 T, 0 ≤ Gin t ∧ 0 ≤ Iin t) :
    ∀ t ∈ Icc 0 T, 0 < G t ∧ 0 < I t :=
  positivity_of_isGlucoseInsulinSolOn hf1 hf2 hf3 hf5 htauI htauG hGcont hIcont
    (fun t ht ↦ hsol t (Ioc_subset_Icc_self ht)) hhist hinf

/-- Forward strict positivity for the standard physiological system `IsStdGlucoseInsulinSolOn`. -/
theorem positivity_of_isStdGlucoseInsulinSolOn {tauI tauG T : ℝ} {Gin Iin G I : ℝ → ℝ}
    (htauI : 0 ≤ tauI) (htauG : 0 ≤ tauG)
    (hGcont : ContinuousOn G (Icc (-max tauI tauG) T))
    (hIcont : ContinuousOn I (Icc (-max tauI tauG) T))
    (hsol : IsStdGlucoseInsulinSolOn tauI tauG Gin Iin G I (Icc 0 T))
    (hhist : ∀ s ∈ Icc (-max tauI tauG) 0, 0 < G s ∧ 0 < I s)
    (hinf : ∀ t ∈ Icc 0 T, 0 ≤ Gin t ∧ 0 ≤ Iin t) :
    ∀ t ∈ Icc 0 T, 0 < G t ∧ 0 < I t :=
  positivity_of_isGlucoseInsulinSolOn_Icc (fun _ hu ↦ stdF1_nonneg hu) stdF2_zero stdF3_zero
    (fun _ hv ↦ stdF5_pos hv) htauI htauG hGcont hIcont hsol hhist hinf

private lemma linear_dissipative_bound {y y' : ℝ → ℝ} {c M T : ℝ}
    (hc : 0 < c) (hcont : ContinuousOn y (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt y (y' s) s)
    (hle : ∀ s ∈ Ioo 0 T, y' s + c * y s ≤ M) :
    ∀ t ∈ Icc 0 T, y t ≤ M / c + (y 0 - M / c) * Real.exp (-c * t) := by
  let q := M / c
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (c * s) * (y s - q)
  have hanti : AntitoneOn ψ (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hcont.sub continuousOn_const))
      (f' := fun s ↦ Real.exp (c * s) * (c * (y s - q) + y' s)) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hexp : HasDerivAt (fun u ↦ Real.exp (c * u)) (c * Real.exp (c * s)) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul c).exp
      convert (hexp.mul ((hd s hs).sub_const q)).hasDerivWithinAt using 1
      ring
    · intro s hs
      rw [interior_Icc] at hs
      have hcq : c * q = M := mul_div_cancel₀ M hc.ne'
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hle s hs])
  intro t ht
  have h0le := hanti ⟨le_rfl, le_trans ht.1 ht.2⟩ ht ht.1
  simp only [ψ, mul_zero, Real.exp_zero, one_mul] at h0le
  have hmul := mul_le_mul_of_nonneg_right h0le (Real.exp_pos (-c * t)).le
  have hexp : Real.exp (c * t) * (y t - q) * Real.exp (-c * t) = y t - q := by
    calc Real.exp (c * t) * (y t - q) * Real.exp (-c * t)
        = (y t - q) * (Real.exp (c * t) * Real.exp (-c * t)) := by ring
      _ = (y t - q) * Real.exp (c * t + -c * t) := by rw [← Real.exp_add]
      _ = y t - q := by simp
  linarith

/-- General exponential dissipative upper bounds on `[0, T]` for positive trajectories under
bounded infusions `Gin t ≤ Gmax` and `Iin t ≤ Imax`. -/
theorem dissipative_bounds_of_isGlucoseInsulinSolOn {f1 f2 f3 f4 f5 : ℝ → ℝ}
    {Rm Rg a d tauI tauG T Gmax Imax : ℝ} {Gin Iin G I : ℝ → ℝ}
    (hd : 0 < d) (ha : 0 < a)
    (hf1 : ∀ u, 0 ≤ u → f1 u ≤ Rm) (hf2 : ∀ u, 0 ≤ u → 0 ≤ f2 u)
    (hf34 : ∀ u v, 0 ≤ u → 0 < v → a * u ≤ f3 u * f4 v)
    (hf5 : ∀ v, 0 < v → f5 v ≤ Rg)
    (htauI : 0 ≤ tauI) (htauG : 0 ≤ tauG)
    (hGcont : ContinuousOn G (Icc 0 T)) (hIcont : ContinuousOn I (Icc 0 T))
    (hsol : IsGlucoseInsulinSolOn f1 f2 f3 f4 f5 d tauI tauG Gin Iin G I (Ioc 0 T))
    (hpos : ∀ s ∈ Icc (-max tauI tauG) T, 0 < G s ∧ 0 < I s)
    (hupper : ∀ t ∈ Icc 0 T, Gin t ≤ Gmax ∧ Iin t ≤ Imax) :
    ∀ t ∈ Icc 0 T,
      G t ≤ (Gmax + Rg) / a + (G 0 - (Gmax + Rg) / a) * Real.exp (-a * t) ∧
      I t ≤ (Imax + Rm) / d + (I 0 - (Imax + Rm) / d) * Real.exp (-d * t) := by
  have hG := linear_dissipative_bound ha hGcont (fun s hs ↦ (hsol s ⟨hs.1, hs.2.le⟩).1)
    (M := Gmax + Rg) fun s hs ↦ by
      have hsPos := hpos s ⟨by linarith [hs.1, le_max_left tauI tauG], hs.2.le⟩
      have hdPos := hpos (s - tauG)
        ⟨by linarith [hs.1, le_max_right tauI tauG], by linarith [hs.2]⟩
      linarith [(hupper s ⟨hs.1.le, hs.2.le⟩).1, hf2 _ hsPos.1.le,
        hf34 _ _ hsPos.1.le hsPos.2, hf5 _ hdPos.2]
  have hI := linear_dissipative_bound hd hIcont (fun s hs ↦ (hsol s ⟨hs.1, hs.2.le⟩).2)
    (M := Imax + Rm) fun s hs ↦ by
      have hdPos := hpos (s - tauI)
        ⟨by linarith [hs.1, le_max_left tauI tauG], by linarith [hs.2]⟩
      linarith [(hupper s ⟨hs.1.le, hs.2.le⟩).2, hf1 _ hdPos.1.le]
  exact fun t ht ↦ ⟨hG t ht, hI t ht⟩

/-- Combined forward positivity and exponential dissipative bounds on `[0, T]` for the standard
physiological system under bounded nonnegative infusions `0 ≤ Gin t ≤ Gmax`,
`0 ≤ Iin t ≤ Imax`. -/
theorem dissipative_bounds_of_isStdGlucoseInsulinSolOn {tauI tauG T Gmax Imax : ℝ}
    {Gin Iin G I : ℝ → ℝ}
    (htauI : 0 ≤ tauI) (htauG : 0 ≤ tauG)
    (hGcont : ContinuousOn G (Icc (-max tauI tauG) T))
    (hIcont : ContinuousOn I (Icc (-max tauI tauG) T))
    (hsol : IsStdGlucoseInsulinSolOn tauI tauG Gin Iin G I (Icc 0 T))
    (hhist : ∀ s ∈ Icc (-max tauI tauG) 0, 0 < G s ∧ 0 < I s)
    (hinf : ∀ t ∈ Icc 0 T, (0 ≤ Gin t ∧ Gin t ≤ Gmax) ∧ (0 ≤ Iin t ∧ Iin t ≤ Imax)) :
    ∀ t ∈ Icc 0 T,
      (0 < G t ∧ 0 < I t) ∧
      G t ≤ (Gmax + 180) * 250 + (G 0 - (Gmax + 180) * 250) * Real.exp (-(1 / 250) * t) ∧
      I t ≤ (Imax + 210) / stdD + (I 0 - (Imax + 210) / stdD) * Real.exp (-stdD * t) := by
  have hposIcc : ∀ t ∈ Icc 0 T, 0 < G t ∧ 0 < I t :=
    positivity_of_isStdGlucoseInsulinSolOn htauI htauG hGcont hIcont hsol hhist
      fun t ht ↦ ⟨(hinf t ht).1.1, (hinf t ht).2.1⟩
  have hposAll : ∀ s ∈ Icc (-max tauI tauG) T, 0 < G s ∧ 0 < I s := by
    intro s hs
    by_cases hs0 : s ≤ 0
    · exact hhist s ⟨hs.1, hs0⟩
    · push Not at hs0
      exact hposIcc s ⟨hs0.le, hs.2⟩
  have hsub : Icc (0 : ℝ) T ⊆ Icc (-max tauI tauG) T :=
    fun s hs ↦ ⟨by linarith [hs.1, le_max_left tauI tauG], hs.2⟩
  have hdiss := dissipative_bounds_of_isGlucoseInsulinSolOn
    (Rm := 210) (Rg := 180) (a := 1 / 250) (d := stdD)
    (by rw [stdD_def]; norm_num) (by norm_num)
    (fun _ hu ↦ stdF1_le hu) (fun _ hu ↦ stdF2_nonneg hu)
    (fun u v hu hv ↦ by
      rw [stdF3_def]
      have h40 : 40 ≤ stdF4 v := (stdF4_gt hv).le
      have hdiv : 0 ≤ u / 10000 := by positivity
      nlinarith)
    (fun _ hv ↦ (stdF5_lt hv).le)
    htauI htauG (hGcont.mono hsub) (hIcont.mono hsub)
    (fun t ht ↦ hsol t (Ioc_subset_Icc_self ht)) hposAll
    (fun t ht ↦ ⟨(hinf t ht).1.2, (hinf t ht).2.2⟩)
  intro t ht
  obtain ⟨hGb, hIb⟩ := hdiss t ht
  refine ⟨hposIcc t ht, ?_, hIb⟩
  linarith

/-! ### 5. Unique Positive Equilibrium and Physiological Fasting Bracket -/

/-- Positive constant-infusion steady state `(G*, I*)` of the glucose-insulin system. -/
def IsConstantInfusionEquilibrium (f1 f2 f3 f4 f5 : ℝ → ℝ)
    (d Gin Iin Gstar Istar : ℝ) : Prop :=
  0 < Gstar ∧ 0 < Istar ∧
    Gin - f2 Gstar - f3 Gstar * f4 Istar + f5 Istar = 0 ∧
    Iin + f1 Gstar - d * Istar = 0

@[simp]
theorem isConstantInfusionEquilibrium_iff (f1 f2 f3 f4 f5 : ℝ → ℝ)
    (d Gin Iin Gstar Istar : ℝ) :
    IsConstantInfusionEquilibrium f1 f2 f3 f4 f5 d Gin Iin Gstar Istar ↔
      0 < Gstar ∧ 0 < Istar ∧
        Gin - f2 Gstar - f3 Gstar * f4 Istar + f5 Istar = 0 ∧
        Iin + f1 Gstar - d * Istar = 0 := by
  rfl

/-- Constant functions `(fun _ ↦ G*, fun _ ↦ I*)` solve the two-delay DDE for arbitrary delays
`τ_I, τ_G` under constant infusions `(Gin, Iin)` if and only if the two steady-state algebraic
equations hold. -/
theorem isGlucoseInsulinSol_const_iff (f1 f2 f3 f4 f5 : ℝ → ℝ)
    (d tauI tauG Gin Iin Gstar Istar : ℝ) :
    IsGlucoseInsulinSol f1 f2 f3 f4 f5 d tauI tauG
      (fun _ ↦ Gin) (fun _ ↦ Iin) (fun _ ↦ Gstar) (fun _ ↦ Istar) ↔
      Gin - f2 Gstar - f3 Gstar * f4 Istar + f5 Istar = 0 ∧
      Iin + f1 Gstar - d * Istar = 0 := by
  constructor
  · intro h
    obtain ⟨hG, hI⟩ := h 0
    exact ⟨(hasDerivAt_const 0 Gstar).unique hG |>.symm,
      (hasDerivAt_const 0 Istar).unique hI |>.symm⟩
  · rintro ⟨hG, hI⟩ t
    simp only [hG, hI]
    exact ⟨hasDerivAt_const t Gstar, hasDerivAt_const t Istar⟩

private lemma hillFn_lt_mul_div_rpow {M K h x : ℝ} (hM : 0 < M) (hK : 0 < K) (hx : 0 < x) :
    hillFn M K h x < M * (x / K) ^ h := by
  rw [hillFn_apply, Real.div_rpow hx.le hK.le, mul_div_assoc']
  have hxh : 0 < x ^ h := Real.rpow_pos_of_pos hx h
  have hKh : 0 < K ^ h := Real.rpow_pos_of_pos hK h
  have hMxx : 0 < M * x ^ h * x ^ h := by positivity
  rw [div_lt_div_iff₀ (by linarith) hKh]
  nlinarith

private lemma strictAntiOn_residual_aux {f1 f2 f3 f4 f5 : ℝ → ℝ} {d Gin Iin : ℝ}
    (hd : 0 < d) (hIin : 0 ≤ Iin)
    (hf1_pos : ∀ {x}, 0 < x → 0 < f1 x) (hf1_mono : StrictMonoOn f1 (Ioi 0))
    (hf2_mono : StrictMonoOn f2 (Ioi 0))
    (hf3_pos : ∀ {x}, 0 < x → 0 < f3 x) (hf3_mono : StrictMonoOn f3 (Ioi 0))
    (hf4_pos : ∀ {u}, 0 < u → 0 < f4 u) (hf4_mono : StrictMonoOn f4 (Ioi 0))
    (hf5_anti : StrictAntiOn f5 (Ioi 0)) :
    StrictAntiOn (fun G ↦ Gin - f2 G - f3 G * f4 ((Iin + f1 G) / d) + f5 ((Iin + f1 G) / d))
      (Ioi 0) := by
  intro x hx y hy hxy
  have hIx : 0 < (Iin + f1 x) / d := div_pos (by linarith [hf1_pos hx]) hd
  have hIy : 0 < (Iin + f1 y) / d := div_pos (by linarith [hf1_pos hy]) hd
  have hIlt : (Iin + f1 x) / d < (Iin + f1 y) / d :=
    div_lt_div_of_pos_right (by linarith [hf1_mono hx hy hxy]) hd
  have hf2xy : f2 x < f2 y := hf2_mono hx hy hxy
  have hf3xy : f3 x < f3 y := hf3_mono hx hy hxy
  have hf4xy : f4 ((Iin + f1 x) / d) < f4 ((Iin + f1 y) / d) := hf4_mono hIx hIy hIlt
  have hf5xy : f5 ((Iin + f1 y) / d) < f5 ((Iin + f1 x) / d) := hf5_anti hIx hIy hIlt
  have hmul : f3 x * f4 ((Iin + f1 x) / d) < f3 y * f4 ((Iin + f1 y) / d) := by
    nlinarith [hf3_pos hx, hf4_pos hIy]
  linarith

/-- Existence and uniqueness of a positive steady state `(G*, I*)` for all positive physiological
pathway parameters and nonnegative constant infusions `0 ≤ Gin`, `0 ≤ Iin`. -/
theorem existsUnique_constantInfusionEquilibrium
    {Rm Ub C3 Vg U0 Um Vi E ti Rg Vp h1 k1 h2 k2 h4 k4 h5 k5 d Gin Iin : ℝ}
    (hRm : 0 < Rm) (hUb : 0 < Ub) (hC3 : 0 < C3) (hVg : 0 < Vg)
    (hU0 : 0 < U0) (hUm : U0 < Um) (hVi : 0 < Vi) (hE : 0 < E) (hti : 0 < ti)
    (hRg : 0 < Rg) (hVp : 0 < Vp)
    (hh1 : 0 < h1) (hk1 : 0 < k1) (hh2 : 0 < h2) (hk2 : 0 < k2)
    (hh4 : 0 < h4) (hk4 : 0 < k4) (hh5 : h5 < 0) (hk5 : 0 < k5)
    (hd : 0 < d) (hGin : 0 ≤ Gin) (hIin : 0 ≤ Iin) :
    ∃! p : ℝ × ℝ, IsConstantInfusionEquilibrium
      (insulinProdPathway Rm Vg k1 h1)
      (glucoseUtilIndepPathway Ub Vg k2 h2)
      (glucoseUtilLinearFactor C3 Vg)
      (glucoseUtilDepFactor U0 Um Vi E ti k4 h4)
      (hepaticGlucosePathway Rg Vp k5 h5)
      d Gin Iin p.1 p.2 := by
  let f1 := insulinProdPathway Rm Vg k1 h1
  let f2 := glucoseUtilIndepPathway Ub Vg k2 h2
  let f3 := glucoseUtilLinearFactor C3 Vg
  let f4 := glucoseUtilDepFactor U0 Um Vi E ti k4 h4
  let f5 := hepaticGlucosePathway Rg Vp k5 h5
  have hK1 : 0 < Vg * k1 := mul_pos hVg hk1
  have hK2 : 0 < Vg * k2 := mul_pos hVg hk2
  have hK4 : 0 < (1 / Vi + 1 / (E * ti))⁻¹ * k4 := by positivity
  have hK5 : 0 < Vp * k5 := mul_pos hVp hk5
  have hCV : 0 < C3 * Vg := mul_pos hC3 hVg
  have hUm0 : 0 < Um - U0 := sub_pos.mpr hUm
  have hUmpos : 0 < Um := lt_trans hU0 hUm
  have hf1_eq : f1 = hillFn Rm (Vg * k1) h1 := insulinProdPathway_eq_hillFn _ _ _ _
  have hf2_eq : f2 = hillFn Ub (Vg * k2) h2 := glucoseUtilIndepPathway_eq_hillFn _ _ _ _
  have hf4_eq : ∀ I, f4 I = U0 + hillFn (Um - U0) ((1 / Vi + 1 / (E * ti))⁻¹ * k4) h4 I :=
    glucoseUtilDepFactor_eq_add_hillFn hVi hE hti hk4.le
  have hf5_eq : f5 = hillFn Rg (Vp * k5) h5 := hepaticGlucosePathway_eq_hillFn _ _ _ _
  let IofG : ℝ → ℝ := fun G ↦ (Iin + f1 G) / d
  let Φ : ℝ → ℝ := fun G ↦ Gin - f2 G - f3 G * f4 (IofG G) + f5 (IofG G)
  have hIofG_pos : ∀ {G}, 0 < G → 0 < IofG G := by
    intro G hG
    have : 0 < f1 G := by rw [hf1_eq]; exact hillFn_pos hRm hK1 hG
    exact div_pos (by linarith) hd
  have hIofG_lt : ∀ {G}, 0 < G → IofG G < (Iin + Rm) / d := by
    intro G hG
    have : f1 G < Rm := by rw [hf1_eq]; exact hillFn_lt_top_val hRm hK1 hG
    exact div_lt_div_of_pos_right (by linarith) hd
  have hΦ_anti : StrictAntiOn Φ (Ioi 0) :=
    strictAntiOn_residual_aux hd hIin
      (fun hx ↦ by rw [hf1_eq]; exact hillFn_pos hRm hK1 hx)
      (by rw [hf1_eq]; exact strictMonoOn_hillFn hRm hK1 hh1)
      (by rw [hf2_eq]; exact strictMonoOn_hillFn hUb hK2 hh2)
      (fun hx ↦ by simp only [f3, glucoseUtilLinearFactor_def]; exact div_pos hx hCV)
      (fun x _ y _ hxy ↦ by
        simp only [f3, glucoseUtilLinearFactor_def]; exact div_lt_div_of_pos_right hxy hCV)
      (fun hu ↦ by rw [hf4_eq]; linarith [hillFn_pos (h := h4) hUm0 hK4 hu])
      (fun x hx y hy hxy ↦ by
        rw [hf4_eq, hf4_eq]; linarith [strictMonoOn_hillFn hUm0 hK4 hh4 hx hy hxy])
      (by rw [hf5_eq]; exact strictAntiOn_hillFn hRg hK5 hh5)
  have hΦ_cont : ContinuousOn Φ (Ioi 0) := by
    intro G hG
    have hIG : 0 < IofG G := hIofG_pos hG
    have hc1 : ContinuousAt f1 G := by rw [hf1_eq]; exact continuousAt_hillFn hK1 hG
    have hcI : ContinuousAt IofG G := (continuousAt_const.add hc1).div_const d
    have hc2 : ContinuousAt f2 G := by rw [hf2_eq]; exact continuousAt_hillFn hK2 hG
    have hc3 : ContinuousAt f3 G := by
      change ContinuousAt (fun u ↦ u / (C3 * Vg)) G
      exact continuousAt_id.div_const _
    have hc4 : ContinuousAt f4 (IofG G) := by
      have : f4 = fun I ↦ U0 + hillFn (Um - U0) ((1 / Vi + 1 / (E * ti))⁻¹ * k4) h4 I :=
        funext hf4_eq
      rw [this]
      exact continuousAt_const.add (continuousAt_hillFn hK4 hIG)
    have hc5 : ContinuousAt f5 (IofG G) := by rw [hf5_eq]; exact continuousAt_hillFn hK5 hIG
    exact (((continuousAt_const.sub hc2).sub (hc3.mul (hc4.comp hcI))).add
      (hc5.comp hcI)).continuousWithinAt
  let Itop := (Iin + Rm) / d
  have hItop : 0 < Itop := div_pos (by linarith) hd
  let c5 := f5 Itop
  have hc5_pos : 0 < c5 := by simp only [c5, hf5_eq]; exact hillFn_pos hRg hK5 hItop
  let g1 := (Vg * k2) * (c5 / (2 * Ub)) ^ (1 / h2)
  let g2 := (c5 / 2) * (C3 * Vg) / Um
  have hg1_pos : 0 < g1 := mul_pos hK2 (Real.rpow_pos_of_pos (by positivity) _)
  have hg2_pos : 0 < g2 := by positivity
  let Glow := min g1 g2
  have hGlow_pos : 0 < Glow := lt_min hg1_pos hg2_pos
  have hΦ_low : 0 < Φ Glow := by
    have hf2_low : f2 Glow < c5 / 2 := by
      rw [hf2_eq]
      have hlt1 : hillFn Ub (Vg * k2) h2 Glow < Ub * (Glow / (Vg * k2)) ^ h2 :=
        hillFn_lt_mul_div_rpow hUb hK2 hGlow_pos
      have hdiv_le : Glow / (Vg * k2) ≤ (c5 / (2 * Ub)) ^ (1 / h2) := by
        rw [div_le_iff₀ hK2]
        have : Glow ≤ g1 := min_le_left _ _
        linarith
      have hpow_le : (Glow / (Vg * k2)) ^ h2 ≤ ((c5 / (2 * Ub)) ^ (1 / h2)) ^ h2 :=
        Real.rpow_le_rpow (by positivity) hdiv_le hh2.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hh2.ne', Real.rpow_one] at hpow_le
      have : Ub * (Glow / (Vg * k2)) ^ h2 ≤ c5 / 2 := by
        have := mul_le_mul_of_nonneg_left hpow_le hUb.le
        have heq : Ub * (c5 / (2 * Ub)) = c5 / 2 := by field_simp [hUb.ne']
        linarith
      linarith
    have hf34_low : f3 Glow * f4 (IofG Glow) < c5 / 2 := by
      have hf4_lt : f4 (IofG Glow) < Um := by
        rw [hf4_eq]
        linarith [hillFn_lt_top_val (h := h4) hUm0 hK4 (hIofG_pos hGlow_pos)]
      have hf3_pos : 0 < f3 Glow := by
        simp only [f3, glucoseUtilLinearFactor_def]; positivity
      have hf3_le : f3 Glow ≤ g2 / (C3 * Vg) := by
        simp only [f3, glucoseUtilLinearFactor_def]
        exact div_le_div_of_nonneg_right (min_le_right _ _) hCV.le
      have hg2_eq : g2 / (C3 * Vg) * Um = c5 / 2 := by
        simp only [g2]; field_simp [hCV.ne', hUmpos.ne']
      nlinarith
    have hf5_gt : c5 < f5 (IofG Glow) := by
      rw [hf5_eq]
      exact strictAntiOn_hillFn hRg hK5 hh5 (hIofG_pos hGlow_pos) hItop (hIofG_lt hGlow_pos)
    simp only [Φ]
    linarith
  let Ghigh := max (Glow + 1) ((Gin + Rg + 1) * (C3 * Vg) / U0)
  have hGlow_lt : Glow < Ghigh := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hGhigh_pos : 0 < Ghigh := lt_trans hGlow_pos hGlow_lt
  have hΦ_high : Φ Ghigh < 0 := by
    have hf2_pos : 0 < f2 Ghigh := by rw [hf2_eq]; exact hillFn_pos hUb hK2 hGhigh_pos
    have hf4_gt : U0 < f4 (IofG Ghigh) := by
      rw [hf4_eq]; linarith [hillFn_pos (h := h4) hUm0 hK4 (hIofG_pos hGhigh_pos)]
    have hf5_lt : f5 (IofG Ghigh) < Rg := by
      rw [hf5_eq]; exact hillFn_lt_top_val hRg hK5 (hIofG_pos hGhigh_pos)
    have hf3_pos : 0 < f3 Ghigh := by
      simp only [f3, glucoseUtilLinearFactor_def]; positivity
    have hge : Gin + Rg + 1 ≤ f3 Ghigh * U0 := by
      simp only [f3, glucoseUtilLinearFactor_def]
      have hmax : (Gin + Rg + 1) * (C3 * Vg) / U0 ≤ Ghigh := le_max_right _ _
      rw [div_le_iff₀ hU0] at hmax
      rw [div_mul_eq_mul_div, le_div_iff₀ hCV]
      linarith
    simp only [Φ]
    nlinarith
  have hsub : Icc Glow Ghigh ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le hGlow_pos hx.1
  obtain ⟨Gstar, hGstar_mem, hΦ_zero⟩ := intermediate_value_Icc' hGlow_lt.le
    (hΦ_cont.mono hsub) ⟨hΦ_high.le, hΦ_low.le⟩
  have hGstar_pos : 0 < Gstar := hsub hGstar_mem
  refine ⟨(Gstar, IofG Gstar), ?_, ?_⟩
  · refine ⟨hGstar_pos, hIofG_pos hGstar_pos, hΦ_zero, ?_⟩
    simp only [IofG]
    field_simp [hd.ne']
    ring
  · rintro ⟨G1, I1⟩ ⟨hG1, _hI1, hEqG1, hEqI1⟩
    have hI1_eq : I1 = IofG G1 := by
      simp only [IofG]
      rw [eq_div_iff hd.ne']
      linarith
    have hΦ1 : Φ G1 = 0 := by simp only [Φ, ← hI1_eq]; exact hEqG1
    have hGeq : G1 = Gstar := hΦ_anti.injOn hG1 hGstar_pos (hΦ1.trans hΦ_zero.symm)
    subst hGeq
    exact Prod.ext rfl hI1_eq

/-- Scalar glucose steady-state residual for constant glucose infusion `Gin` and zero exogenous
insulin infusion (`Iin = 0`) under the standard physiological pathways. -/
noncomputable def stdEquilibriumResidual (Gin G : ℝ) : ℝ :=
  Gin - stdF2 G - stdF3 G * stdF4 (stdF1 G / stdD) + stdF5 (stdF1 G / stdD)

theorem stdEquilibriumResidual_def (Gin G : ℝ) :
    stdEquilibriumResidual Gin G =
      Gin - stdF2 G - stdF3 G * stdF4 (stdF1 G / stdD) + stdF5 (stdF1 G / stdD) := by
  rfl

/-- Strict antitonicity of `stdEquilibriumResidual Gin` on `(0, ∞)`. -/
theorem strictAntiOn_stdEquilibriumResidual (Gin : ℝ) :
    StrictAntiOn (stdEquilibriumResidual Gin) (Ioi 0) := by
  have h := strictAntiOn_residual_aux (f1 := stdF1) (f2 := stdF2) (f3 := stdF3)
    (f4 := stdF4) (f5 := stdF5) (d := stdD) (Gin := Gin) (Iin := 0)
    (by rw [stdD_def]; norm_num) le_rfl (fun hx ↦ stdF1_pos hx) strictMonoOn_stdF1
    strictMonoOn_stdF2 (fun hx ↦ stdF3_pos hx)
    (fun x _ y _ hxy ↦ by rw [stdF3_def, stdF3_def]; linarith)
    (fun hu ↦ stdF4_pos hu) strictMonoOn_stdF4 strictAntiOn_stdF5
  refine fun x hx y hy hxy ↦ ?_
  rw [stdEquilibriumResidual_def, stdEquilibriumResidual_def]
  simpa [zero_add] using h hx hy hxy

/-- Existence and uniqueness of the positive steady state for the standard physiological model
under nonnegative constant infusions `0 ≤ Gin` and `0 ≤ Iin`. -/
theorem existsUnique_stdConstantInfusionEquilibrium {Gin Iin : ℝ}
    (hGin : 0 ≤ Gin) (hIin : 0 ≤ Iin) :
    ∃! p : ℝ × ℝ,
      IsConstantInfusionEquilibrium stdF1 stdF2 stdF3 stdF4 stdF5 stdD Gin Iin p.1 p.2 :=
  existsUnique_constantInfusionEquilibrium
    (by rw [stdRm_def]; norm_num) (by rw [stdUb_def]; norm_num)
    (by rw [stdC3_def]; norm_num) (by rw [stdVg_def]; norm_num)
    (by rw [stdU0_def]; norm_num) (by rw [stdU0_def, stdUm_def]; norm_num)
    (by rw [stdVi_def]; norm_num) (by rw [stdE_def]; norm_num) (by rw [stdTi_def]; norm_num)
    (by rw [stdRg_def]; norm_num) (by rw [stdVp_def]; norm_num)
    (by rw [stdH1_def]; norm_num) (by rw [stdK1_def]; norm_num)
    (by rw [stdH2_def]; norm_num) (by rw [stdK2_def]; norm_num)
    (by rw [stdH4_def]; norm_num) (by rw [stdK4_def]; norm_num)
    (by rw [stdH5_def]; norm_num) (by rw [stdK5_def]; norm_num)
    (by rw [stdD_def]; norm_num) hGin hIin

/-- Unique positive steady state `(G*(Gin), I*(Gin))` of the standard physiological model under
constant glucose infusion `Gin ≥ 0` and zero exogenous insulin infusion (`Iin = 0`). -/
noncomputable def constInfusionEquilibrium (Gin : ℝ) (hGin : 0 ≤ Gin) : ℝ × ℝ :=
  Classical.choose (existsUnique_stdConstantInfusionEquilibrium hGin le_rfl)

theorem constInfusionEquilibrium_spec {Gin : ℝ} (hGin : 0 ≤ Gin) :
    IsConstantInfusionEquilibrium stdF1 stdF2 stdF3 stdF4 stdF5 stdD Gin 0
      (constInfusionEquilibrium Gin hGin).1 (constInfusionEquilibrium Gin hGin).2 :=
  (Classical.choose_spec (existsUnique_stdConstantInfusionEquilibrium hGin le_rfl)).1

theorem constInfusionEquilibrium_unique {Gin Gstar Istar : ℝ} (hGin : 0 ≤ Gin)
    (h : IsConstantInfusionEquilibrium stdF1 stdF2 stdF3 stdF4 stdF5 stdD Gin 0 Gstar Istar) :
    (Gstar, Istar) = constInfusionEquilibrium Gin hGin :=
  (Classical.choose_spec (existsUnique_stdConstantInfusionEquilibrium hGin le_rfl)).2
    (Gstar, Istar) h

theorem constInfusionEquilibrium_fst_pos {Gin : ℝ} (hGin : 0 ≤ Gin) :
    0 < (constInfusionEquilibrium Gin hGin).1 :=
  (constInfusionEquilibrium_spec hGin).1

theorem constInfusionEquilibrium_snd_pos {Gin : ℝ} (hGin : 0 ≤ Gin) :
    0 < (constInfusionEquilibrium Gin hGin).2 :=
  (constInfusionEquilibrium_spec hGin).2.1

theorem constInfusionEquilibrium_snd_eq {Gin : ℝ} (hGin : 0 ≤ Gin) :
    (constInfusionEquilibrium Gin hGin).2 =
      stdF1 (constInfusionEquilibrium Gin hGin).1 / stdD := by
  have h := (constInfusionEquilibrium_spec hGin).2.2.2
  have hd : stdD ≠ 0 := by rw [stdD_def]; norm_num
  rw [eq_div_iff hd]
  linarith

theorem stdEquilibriumResidual_constInfusionEquilibrium {Gin : ℝ} (hGin : 0 ≤ Gin) :
    stdEquilibriumResidual Gin (constInfusionEquilibrium Gin hGin).1 = 0 := by
  rw [stdEquilibriumResidual_def, ← constInfusionEquilibrium_snd_eq hGin]
  exact (constInfusionEquilibrium_spec hGin).2.2.1

/-- Equilibrium glucose component `G*` in the physiological fasting state (`Gin = 0, Iin = 0`). -/
noncomputable def fastingGStar : ℝ := (constInfusionEquilibrium 0 le_rfl).1

/-- Equilibrium insulin component `I*` in the physiological fasting state (`Gin = 0, Iin = 0`). -/
noncomputable def fastingIStar : ℝ := (constInfusionEquilibrium 0 le_rfl).2

theorem fastingGStar_def : fastingGStar = (constInfusionEquilibrium 0 le_rfl).1 := by rfl
theorem fastingIStar_def : fastingIStar = (constInfusionEquilibrium 0 le_rfl).2 := by rfl

/-- `(fastingGStar, fastingIStar)` satisfies `IsConstantInfusionEquilibrium` at `Gin = 0,
Iin = 0`. -/
theorem isConstantInfusionEquilibrium_fasting :
    IsConstantInfusionEquilibrium stdF1 stdF2 stdF3 stdF4 stdF5 stdD 0 0
      fastingGStar fastingIStar :=
  constInfusionEquilibrium_spec le_rfl

theorem fastingGStar_pos : 0 < fastingGStar := constInfusionEquilibrium_fst_pos le_rfl
theorem fastingIStar_pos : 0 < fastingIStar := constInfusionEquilibrium_snd_pos le_rfl
theorem fastingIStar_eq : fastingIStar = stdF1 fastingGStar / stdD :=
  constInfusionEquilibrium_snd_eq le_rfl
theorem stdEquilibriumResidual_fastingGStar : stdEquilibriumResidual 0 fastingGStar = 0 :=
  stdEquilibriumResidual_constInfusionEquilibrium le_rfl

private lemma stdEquilibriumResidual_zero_8400_pos : 0 < stdEquilibriumResidual 0 8400 := by
  rw [stdEquilibriumResidual_def]
  have hI : stdF1 8400 / stdD = 171500 / 2549 := by
    rw [stdF1_eq_sq, stdD_def]; norm_num
  rw [hI]
  have hf2 : stdF2 8400 < 72 := stdF2_lt (by norm_num)
  have hf3 : stdF3 8400 = 21 / 25 := by rw [stdF3_def]; norm_num
  have hf4 : stdF4 (171500 / 2549) < 84 := by
    rw [stdF4_eq_add_hillFn, stdK4Eff_def]
    have hlt1 : hillFn 900 (17600 / 31) (3 / 2) (171500 / 2549) <
        900 * ((171500 / 2549 : ℝ) / (17600 / 31)) ^ (3 / 2 : ℝ) :=
      hillFn_lt_mul_div_rpow (by norm_num) (by norm_num) (by norm_num)
    have hrat : (171500 / 2549 : ℝ) / (17600 / 31) < (4 / 11 : ℝ) ^ (2 : ℝ) := by
      norm_num [Real.rpow_two]
    have hpow : ((171500 / 2549 : ℝ) / (17600 / 31)) ^ (3 / 2 : ℝ) <
        ((4 / 11 : ℝ) ^ (2 : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) hrat (by norm_num)
    have heq : ((4 / 11 : ℝ) ^ (2 : ℝ)) ^ (3 / 2 : ℝ) = 64 / 1331 := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hf5 : 144 < stdF5 (171500 / 2549) := by
    rw [stdF5_eq_hillFn, hillFn_eq_div_one_add_rpow (by norm_num) (by norm_num)]
    have hneg : -(-427 / 50 : ℝ) = 427 / 50 := by norm_num
    rw [hneg]
    have hrat : (171500 / 2549 : ℝ) / (801 / 10) < 21 / 25 := by norm_num
    have hp1 : ((171500 / 2549 : ℝ) / (801 / 10)) ^ (427 / 50 : ℝ) <
        ((171500 / 2549 : ℝ) / (801 / 10)) ^ (8 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by linarith) (by norm_num)
    have hp2 : ((171500 / 2549 : ℝ) / (801 / 10)) ^ (8 : ℝ) < (21 / 25 : ℝ) ^ (8 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) hrat (by norm_num)
    have hp3 : (21 / 25 : ℝ) ^ (8 : ℝ) < 1 / 4 := by norm_num
    have hden_pos : 0 < 1 + ((171500 / 2549 : ℝ) / (801 / 10)) ^ (427 / 50 : ℝ) := by
      positivity
    rw [lt_div_iff₀ hden_pos]
    linarith
  rw [hf3]
  linarith

private lemma stdEquilibriumResidual_zero_8800_neg : stdEquilibriumResidual 0 8800 < 0 := by
  rw [stdEquilibriumResidual_def]
  have hI : stdF1 8800 / stdD = 211750 / 2873 := by
    rw [stdF1_eq_sq, stdD_def]; norm_num
  rw [hI]
  have hf2 : 768 / 11 < stdF2 8800 := by
    rw [stdF2_eq_hillFn, hillFn_eq_div_one_add_rpow (by norm_num) (by norm_num)]
    have hp1 : (8 : ℝ) ^ (5 / 3 : ℝ) < (8 : ℝ) ^ (9 / 5 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have hp2 : (8 : ℝ) ^ (9 / 5 : ℝ) < (8800 / 1035 : ℝ) ^ (9 / 5 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    have hp0 : (8 : ℝ) ^ (5 / 3 : ℝ) = 32 := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [h8, ← Real.rpow_mul (by norm_num)]; norm_num
    have hgt32 : (32 : ℝ) < (8800 / 1035 : ℝ) ^ (9 / 5 : ℝ) := by linarith
    have hinv : (8800 / 1035 : ℝ) ^ (-(9 / 5 : ℝ)) < 1 / 32 := by
      rw [Real.rpow_neg (by norm_num), inv_lt_iff_one_lt_mul₀ (by linarith)]
      linarith
    have hden_pos : 0 < 1 + (8800 / 1035 : ℝ) ^ (-(9 / 5 : ℝ)) := by positivity
    rw [lt_div_iff₀ hden_pos]
    linarith
  have hf3 : stdF3 8800 = 22 / 25 := by rw [stdF3_def]; norm_num
  have hf4 : 76 < stdF4 (211750 / 2873) := by
    rw [stdF4_eq_add_hillFn,
      hillFn_eq_div_one_add_rpow (by rw [stdK4Eff_def]; norm_num) (by norm_num), stdK4Eff_def]
    have hrat : (8 / 23 : ℝ) ^ (2 : ℝ) < (211750 / 2873 : ℝ) / (17600 / 31) := by
      norm_num [Real.rpow_two]
    have hp : ((8 / 23 : ℝ) ^ (2 : ℝ)) ^ (3 / 2 : ℝ) <
        ((211750 / 2873 : ℝ) / (17600 / 31)) ^ (3 / 2 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hrat (by norm_num)
    have hp0 : ((8 / 23 : ℝ) ^ (2 : ℝ)) ^ (3 / 2 : ℝ) = 512 / 12167 := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    have hgt : (512 / 12167 : ℝ) < ((211750 / 2873 : ℝ) / (17600 / 31)) ^ (3 / 2 : ℝ) := by
      linarith
    have hinv : ((211750 / 2873 : ℝ) / (17600 / 31)) ^ (-(3 / 2 : ℝ)) < 12167 / 512 := by
      rw [Real.rpow_neg (by norm_num)]
      rw [inv_lt_iff_one_lt_mul₀ (by linarith)]
      linarith
    have hden_pos : 0 < 1 + ((211750 / 2873 : ℝ) / (17600 / 31)) ^ (-(3 / 2 : ℝ)) := by
      positivity
    have hdiv : 36 < 900 / (1 + ((211750 / 2873 : ℝ) / (17600 / 31)) ^ (-(3 / 2 : ℝ))) := by
      rw [lt_div_iff₀ hden_pos]
      linarith
    linarith
  have hf5 : stdF5 (211750 / 2873) < 133 := by
    rw [stdF5_eq_hillFn, hillFn_eq_div_one_add_rpow (by norm_num) (by norm_num)]
    have hneg : -(-427 / 50 : ℝ) = 427 / 50 := by norm_num
    rw [hneg]
    have hp1 : (9 / 10 : ℝ) ^ (9 : ℝ) < (9 / 10 : ℝ) ^ (427 / 50 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) (by norm_num)
    have hp2 : (9 / 10 : ℝ) ^ (427 / 50 : ℝ) <
        ((211750 / 2873 : ℝ) / (801 / 10)) ^ (427 / 50 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    have hp0 : (9 / 25 : ℝ) < (9 / 10 : ℝ) ^ (9 : ℝ) := by norm_num
    have hden_pos : 0 < 1 + ((211750 / 2873 : ℝ) / (801 / 10)) ^ (427 / 50 : ℝ) := by
      positivity
    rw [div_lt_iff₀ hden_pos]
    linarith
  have hf4_pos : 0 < stdF4 (211750 / 2873) := by linarith
  rw [hf3]
  nlinarith

/-- Rigorous enclosure `8400 < fastingGStar ∧ fastingGStar < 8800` for the fasting plasma glucose
steady state. -/
theorem fastingGStar_bounds : 8400 < fastingGStar ∧ fastingGStar < 8800 := by
  have h0 := stdEquilibriumResidual_fastingGStar
  have h8400 := stdEquilibriumResidual_zero_8400_pos
  have h8800 := stdEquilibriumResidual_zero_8800_neg
  have hanti := strictAntiOn_stdEquilibriumResidual 0
  have hpos : (0 : ℝ) < fastingGStar := fastingGStar_pos
  constructor
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [hEq] at h0; linarith
    · have := hanti hpos (by norm_num : (0 : ℝ) < 8400) hlt
      linarith
  · by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hgt
    · rw [← hEq] at h0; linarith
    · have := hanti (by norm_num : (0 : ℝ) < 8800) hpos hgt
      linarith

theorem fastingGStar_gt : 8400 < fastingGStar :=
  fastingGStar_bounds.1

theorem fastingGStar_lt : fastingGStar < 8800 :=
  fastingGStar_bounds.2

/-- Tight rational lower bound `336 / 5 < fastingIStar` (`67.2 < I*`) for the fasting plasma
insulin steady state. -/
theorem fastingIStar_gt_rat : 336 / 5 < fastingIStar := by
  rw [fastingIStar_eq]
  have hd : 0 < stdD := by rw [stdD_def]; norm_num
  have hlt : stdF1 8400 / stdD < stdF1 fastingGStar / stdD :=
    div_lt_div_of_pos_right
      (strictMonoOn_stdF1 (by norm_num) fastingGStar_pos fastingGStar_gt) hd
  have hI8400 : (336 / 5 : ℝ) < stdF1 8400 / stdD := by
    rw [stdF1_eq_sq, stdD_def]; norm_num
  linarith

/-- Rigorous enclosure `67 < fastingIStar ∧ fastingIStar < 74` for the fasting plasma insulin
steady state. -/
theorem fastingIStar_bounds : 67 < fastingIStar ∧ fastingIStar < 74 := by
  refine ⟨lt_trans (by norm_num) fastingIStar_gt_rat, ?_⟩
  rw [fastingIStar_eq]
  have hd : 0 < stdD := by rw [stdD_def]; norm_num
  have hlt : stdF1 fastingGStar / stdD < stdF1 8800 / stdD :=
    div_lt_div_of_pos_right
      (strictMonoOn_stdF1 fastingGStar_pos (by norm_num) fastingGStar_lt) hd
  have hI8800 : stdF1 8800 / stdD < 74 := by
    rw [stdF1_eq_sq, stdD_def]; norm_num
  linarith

theorem fastingIStar_gt : 67 < fastingIStar :=
  fastingIStar_bounds.1

theorem fastingIStar_lt : fastingIStar < 74 :=
  fastingIStar_bounds.2

/-- Witness that the constant fasting equilibrium `(fun _ ↦ fastingGStar, fun _ ↦ fastingIStar)`
is a global solution of `IsGlucoseInsulinSolOn` on any set `s : Set ℝ` for arbitrary delays
`tauI, tauG : ℝ`. -/
theorem isGlucoseInsulinSolOn_fasting (tauI tauG : ℝ) (s : Set ℝ) :
    IsGlucoseInsulinSolOn stdF1 stdF2 stdF3 stdF4 stdF5 stdD tauI tauG
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ fastingGStar) (fun _ ↦ fastingIStar) s := by
  obtain ⟨_, _, hG, hI⟩ := isConstantInfusionEquilibrium_fasting
  have hsol := (isGlucoseInsulinSol_const_iff stdF1 stdF2 stdF3 stdF4 stdF5 stdD tauI tauG 0 0
    fastingGStar fastingIStar).mpr ⟨hG, hI⟩
  exact fun t _ ↦ hsol t

/-- Witness that the constant fasting equilibrium `(fun _ ↦ fastingGStar, fun _ ↦ fastingIStar)`
is a global solution of `IsStdGlucoseInsulinSolOn` on any set `s : Set ℝ` for arbitrary delays
`tauI, tauG : ℝ`. -/
theorem isStdGlucoseInsulinSolOn_fasting (tauI tauG : ℝ) (s : Set ℝ) :
    IsStdGlucoseInsulinSolOn tauI tauG
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ fastingGStar) (fun _ ↦ fastingIStar) s :=
  isGlucoseInsulinSolOn_fasting tauI tauG s

end Papers.arxiv_2310_02697
