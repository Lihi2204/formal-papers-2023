module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Khartov, I. A. Limar, "Asymptotic
   analysis in multivariate worst case approximation with Gaussian kernels", arXiv:2306.14239
   (v1), https://arxiv.org/abs/2306.14239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14239.Constants
public import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
public import TauCeti.Probability.Distributions.Sums
public import TauCeti.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.Function.Floor

/-!
# Moment Generating Functions and Exponential Tilting for Gaussian Kernel Complexity

This module develops the moment generating function calculus (`expTiltMgf`, Lemma 2), the
optimal exponential tilting parameters (`nuAlpha` and `nuOpt`), the distributional bridges from
atom PMFs to scaled geometric and negative-binomial laws (`hasLaw_scaledGeometric_of_pmf`,
`hasLaw_of_geomPMF`, `hasLaw_of_tiltedPMF`, `hasLaw_sum_of_tiltedPMF`), the exact stars-and-bars
mass, mean, variance, and characteristic function of tilted sums, and the canonical infinite
product probability space witness (`geomInfSpace`, `canonicalGeomRV`).

## Main declarations

- `Papers.«arxiv-2306.14239».expTiltMgf`, `Papers.«arxiv-2306.14239».expTiltMgf_eq`,
  `Papers.«arxiv-2306.14239».expTiltMgf_zero`, `Papers.«arxiv-2306.14239».hasDerivAt_expTiltMgf`,
  `Papers.«arxiv-2306.14239».deriv_expTiltMgf`,
  `Papers.«arxiv-2306.14239».hasDerivAt_deriv_expTiltMgf`,
  `Papers.«arxiv-2306.14239».iteratedDeriv_two_expTiltMgf`: MGF series, closed form, and
  derivatives.
- `Papers.«arxiv-2306.14239».nuAlpha`, `Papers.«arxiv-2306.14239».expTiltMgf_nuAlpha`,
  `Papers.«arxiv-2306.14239».deriv_expTiltMgf_div_expTiltMgf_nuAlpha`,
  `Papers.«arxiv-2306.14239».deriv_expTiltMgf_div_expTiltMgf_eq_iff`,
  `Papers.«arxiv-2306.14239».variance_expTiltMgf_nuAlpha`,
  `Papers.«arxiv-2306.14239».lemma_second_step`: unique saddlepoint tilting parameter and bundled
  MGF calculus.
- `Papers.«arxiv-2306.14239».nuOpt`, `Papers.«arxiv-2306.14239».rpow_omega_one_sub_nuOpt`,
  `Papers.«arxiv-2306.14239».rpow_omega_one_sub_nuOpt_pow`,
  `Papers.«arxiv-2306.14239».expTiltMgf_nuOpt`,
  `Papers.«arxiv-2306.14239».exp_mul_abs_log_one_sub_omega_mul_expTiltMgf_nuOpt_pow`,
  `Papers.«arxiv-2306.14239».one_sub_omega_pow_div_expTiltMgf_nuOpt_pow`: optimal tilting
  `ν_{d, ε}`.
- `Papers.«arxiv-2306.14239».geomSuccessProb`, `Papers.«arxiv-2306.14239».tiltedAtomPMF`,
  `Papers.«arxiv-2306.14239».tiltedAtomPMF_zero`, `Papers.«arxiv-2306.14239».tiltedSuccessProbVal`,
  `Papers.«arxiv-2306.14239».tiltedSuccessProb`, `Papers.«arxiv-2306.14239».tiltedSuccessProb_zero`,
  `Papers.«arxiv-2306.14239».baseMeasure`, `Papers.«arxiv-2306.14239».tiltedMeasure`,
  `Papers.«arxiv-2306.14239».tiltedMeasure_zero`,
  `Papers.«arxiv-2306.14239».hasLaw_scaledGeometric_of_pmf`,
  `Papers.«arxiv-2306.14239».hasLaw_of_geomPMF`, `Papers.«arxiv-2306.14239».hasLaw_of_tiltedPMF`,
  `Papers.«arxiv-2306.14239».expTiltMgf_eq_integral`: distributional bridges between PMF hypotheses
  and scaled geometric laws.
- `Papers.«arxiv-2306.14239».hasLaw_sum_of_tiltedPMF`,
  `Papers.«arxiv-2306.14239».hasLaw_sum_of_geomPMF`,
  `Papers.«arxiv-2306.14239».tiltedSum_eq_a_e_natMul`,
  `Papers.«arxiv-2306.14239».prob_sum_eq_mul_abs_log_omega`,
  `Papers.«arxiv-2306.14239».prob_tiltedSum_eq`,
  `Papers.«arxiv-2306.14239».prob_tiltedSum_nuOpt_eq`,
  `Papers.«arxiv-2306.14239».integral_tiltedSum`,
  `Papers.«arxiv-2306.14239».integral_tiltedSum_nuOpt`,
  `Papers.«arxiv-2306.14239».variance_tiltedSum`,
  `Papers.«arxiv-2306.14239».variance_tiltedSum_nuOpt`,
  `Papers.«arxiv-2306.14239».charFun_tiltedSum`,
  `Papers.«arxiv-2306.14239».charFun_tiltedSum_nuOpt`:
  laws, exact masses, moments, and characteristic functions of i.i.d. tilted sums.
- `Papers.«arxiv-2306.14239».geomInfSpace`, `Papers.«arxiv-2306.14239».canonicalGeomRV`: canonical
  infinite product probability space witness.

## Source correspondence

- `main.tex` (`arXiv:2306.14239v1`):
  - Section 3 (`M(ν)`, line 316; `\label{lem_second_step}`, lines 320–332): `lemma_second_step`.
  - Section 3 (`\eqref{eq_nu_d_eps}`, line 431; `\eqref{conc_Mnude1minusomega}`, line 435;
    `\eqref{conc_omegam1nu}`, line 480; `\eqref{conc_1omegaM}`, line 484).
  - Section 3 (Lemmas 1 and 3, Propositions 1 and 2, lines 278–490, 522–572).
-/

public section

namespace Papers.arxiv_2306_14239

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Exponentially Tilted Moment Generating Function -/

/-- The moment generating function
`M(ν) = ∑' k, exp (ν * |ln ω| * k) * ((1 - ω) * ω ^ k)`. -/
noncomputable def expTiltMgf (γ ν : ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (ν * |Real.log (omega γ)| * (k : ℝ)) * ((1 - omega γ) * omega γ ^ k)

/-- Defining equation for `expTiltMgf`. -/
lemma expTiltMgf_def (γ ν : ℝ) :
    expTiltMgf γ ν =
      ∑' k : ℕ, Real.exp (ν * |Real.log (omega γ)| * (k : ℝ)) * ((1 - omega γ) * omega γ ^ k) :=
  expTiltMgf.eq_1 γ ν

/-- For `γ > 0`, `exp (ν * |ln ω|) * ω = ω ^ (1 - ν)`. -/
theorem exp_mul_abs_log_omega_mul_omega {γ : ℝ} (hγ : 0 < γ) (ν : ℝ) :
    Real.exp (ν * |Real.log (omega γ)|) * omega γ = (omega γ) ^ (1 - ν) := by
  rw [abs_log_omega hγ, Real.rpow_def_of_pos (omega_pos hγ)]
  conv_lhs =>
    rhs
    rw [← Real.exp_log (omega_pos hγ)]
  rw [← Real.exp_add]
  congr 1
  ring

/-- For `γ > 0`, `ω ^ (1 - ν)` is strictly positive. -/
theorem rpow_omega_one_sub_pos {γ : ℝ} (hγ : 0 < γ) (ν : ℝ) :
    0 < (omega γ) ^ (1 - ν) :=
  Real.rpow_pos_of_pos (omega_pos hγ) (1 - ν)

/-- For `γ > 0` and `ν < 1`, `ω ^ (1 - ν) < 1`. -/
theorem rpow_omega_one_sub_lt_one {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) :
    (omega γ) ^ (1 - ν) < 1 :=
  Real.rpow_lt_one (omega_pos hγ).le (omega_lt_one γ) (sub_pos.mpr hν)

/-- For `γ > 0` and `ν < 1`, `ω ^ (1 - ν) ∈ Set.Ioo 0 1`. -/
theorem rpow_omega_one_sub_mem_Ioo {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) :
    (omega γ) ^ (1 - ν) ∈ Ioo 0 1 :=
  ⟨rpow_omega_one_sub_pos hγ ν, rpow_omega_one_sub_lt_one hγ hν⟩

private lemma expTiltMgf_term_eq {γ : ℝ} (hγ : 0 < γ) (ν : ℝ) (k : ℕ) :
    Real.exp (ν * |Real.log (omega γ)| * (k : ℝ)) * ((1 - omega γ) * omega γ ^ k) =
      (1 - omega γ) * ((omega γ) ^ (1 - ν)) ^ k := by
  calc
    Real.exp (ν * |Real.log (omega γ)| * (k : ℝ)) * ((1 - omega γ) * omega γ ^ k)
        = (1 - omega γ) *
            (Real.exp ((k : ℝ) * (ν * |Real.log (omega γ)|)) * omega γ ^ k) := by
          rw [show ν * |Real.log (omega γ)| * (k : ℝ) = (k : ℝ) * (ν * |Real.log (omega γ)|)
            by ring]
          ring
    _ = (1 - omega γ) * ((Real.exp (ν * |Real.log (omega γ)|) * omega γ) ^ k) := by
        rw [Real.exp_nat_mul, mul_pow]
    _ = (1 - omega γ) * ((omega γ) ^ (1 - ν)) ^ k := by
        rw [exp_mul_abs_log_omega_mul_omega hγ ν]

/-- For `γ > 0` and `ν < 1`, the defining series of `expTiltMgf γ ν` sums to
`(1 - ω) / (1 - ω ^ (1 - ν))`. -/
theorem hasSum_expTiltMgf {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) :
    HasSum
      (fun k : ℕ ↦
        Real.exp (ν * |Real.log (omega γ)| * (k : ℝ)) * ((1 - omega γ) * omega γ ^ k))
      ((1 - omega γ) / (1 - (omega γ) ^ (1 - ν))) := by
  have hgeom := (hasSum_geometric_of_lt_one (rpow_omega_one_sub_pos hγ ν).le
    (rpow_omega_one_sub_lt_one hγ hν)).mul_left (1 - omega γ)
  rw [← div_eq_mul_inv] at hgeom
  exact hgeom.congr_fun fun k ↦ expTiltMgf_term_eq hγ ν k

/-- For `γ > 0` and `ν < 1`, the defining series of `expTiltMgf γ ν` is summable. -/
theorem summable_expTiltMgf {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) :
    Summable fun k : ℕ ↦
      Real.exp (ν * |Real.log (omega γ)| * (k : ℝ)) * ((1 - omega γ) * omega γ ^ k) :=
  (hasSum_expTiltMgf hγ hν).summable

/-- Closed-form expression `M(ν) = (1 - ω) / (1 - ω ^ (1 - ν))` for `γ > 0` and `ν < 1`. -/
theorem expTiltMgf_eq {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) :
    expTiltMgf γ ν = (1 - omega γ) / (1 - (omega γ) ^ (1 - ν)) := by
  rw [expTiltMgf_def]
  exact (hasSum_expTiltMgf hγ hν).tsum_eq

/-- For `γ > 0` and `ν < 1`, `0 < expTiltMgf γ ν`. -/
theorem expTiltMgf_pos {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) :
    0 < expTiltMgf γ ν := by
  rw [expTiltMgf_eq hγ hν]
  exact div_pos (one_sub_omega_pos γ) (sub_pos.mpr (rpow_omega_one_sub_lt_one hγ hν))

/-- At zero tilt (`ν = 0`), `M(0) = 1` for every `γ > 0`. -/
@[simp]
theorem expTiltMgf_zero {γ : ℝ} (hγ : 0 < γ) : expTiltMgf γ 0 = 1 := by
  rw [expTiltMgf_eq hγ zero_lt_one, sub_zero, Real.rpow_one,
    div_self (one_sub_omega_pos γ).ne']

private lemma hasDerivAt_rpow_omega_one_sub {γ : ℝ} (hγ : 0 < γ) (ν : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (omega γ) ^ (1 - u))
      (|Real.log (omega γ)| * (omega γ) ^ (1 - ν)) ν := by
  have hfun : (fun u : ℝ ↦ (omega γ) ^ (1 - u)) =
      fun u : ℝ ↦ Real.exp (Real.log (omega γ) * (1 - u)) := by
    funext u
    exact Real.rpow_def_of_pos (omega_pos hγ) (1 - u)
  rw [hfun]
  have hlin : HasDerivAt (fun u : ℝ ↦ Real.log (omega γ) * (1 - u))
      (-Real.log (omega γ)) ν :=
    (((hasDerivAt_id ν).const_sub 1).const_mul (Real.log (omega γ))).congr_deriv (by ring)
  refine hlin.exp.congr_deriv ?_
  rw [abs_log_omega hγ, ← Real.rpow_def_of_pos (omega_pos hγ) (1 - ν)]
  ring

private lemma expTiltMgf_eventuallyEq {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) :
    expTiltMgf γ =ᶠ[𝓝 ν] fun u : ℝ ↦ (1 - omega γ) / (1 - (omega γ) ^ (1 - u)) := by
  filter_upwards [isOpen_Iio.mem_nhds hν] with u hu
  exact expTiltMgf_eq hγ hu

/-- Derivative of `expTiltMgf γ` at `ν < 1`. -/
theorem hasDerivAt_expTiltMgf {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) :
    HasDerivAt (expTiltMgf γ)
      ((1 - omega γ) * |Real.log (omega γ)| * (omega γ) ^ (1 - ν) /
        (1 - (omega γ) ^ (1 - ν)) ^ 2) ν := by
  have hden : 1 - (omega γ) ^ (1 - ν) ≠ 0 :=
    (sub_pos.mpr (rpow_omega_one_sub_lt_one hγ hν)).ne'
  have hd : HasDerivAt (fun u : ℝ ↦ (1 - omega γ) / (1 - (omega γ) ^ (1 - u)))
      ((1 - omega γ) * |Real.log (omega γ)| * (omega γ) ^ (1 - ν) /
        (1 - (omega γ) ^ (1 - ν)) ^ 2) ν := by
    have hdenom := (hasDerivAt_rpow_omega_one_sub hγ ν).const_sub 1
    have hquot := (hasDerivAt_const ν (1 - omega γ)).div hdenom hden
    convert hquot using 1
    ring
  exact hd.congr_of_eventuallyEq (expTiltMgf_eventuallyEq hγ hν)

/-- Closed form of the first derivative `M'(ν)` for `γ > 0` and `ν < 1`. -/
theorem deriv_expTiltMgf {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) :
    deriv (expTiltMgf γ) ν =
      (1 - omega γ) * |Real.log (omega γ)| * (omega γ) ^ (1 - ν) /
        (1 - (omega γ) ^ (1 - ν)) ^ 2 :=
  (hasDerivAt_expTiltMgf hγ hν).deriv

/-- Derivative of `deriv (expTiltMgf γ)` at `ν < 1`. -/
theorem hasDerivAt_deriv_expTiltMgf {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) :
    HasDerivAt (deriv (expTiltMgf γ))
      ((1 - omega γ) * |Real.log (omega γ)| ^ 2 * (1 + (omega γ) ^ (1 - ν)) *
        (omega γ) ^ (1 - ν) / (1 - (omega γ) ^ (1 - ν)) ^ 3) ν := by
  have hev : deriv (expTiltMgf γ) =ᶠ[𝓝 ν]
      fun u : ℝ ↦ (1 - omega γ) * |Real.log (omega γ)| * (omega γ) ^ (1 - u) /
        (1 - (omega γ) ^ (1 - u)) ^ 2 := by
    filter_upwards [isOpen_Iio.mem_nhds hν] with u hu
    exact deriv_expTiltMgf hγ hu
  have hden1 : 1 - (omega γ) ^ (1 - ν) ≠ 0 :=
    (sub_pos.mpr (rpow_omega_one_sub_lt_one hγ hν)).ne'
  have hden2 : (1 - (omega γ) ^ (1 - ν)) ^ 2 ≠ 0 := pow_ne_zero 2 hden1
  have hnum : HasDerivAt
      (fun u : ℝ ↦ (1 - omega γ) * |Real.log (omega γ)| * (omega γ) ^ (1 - u))
      ((1 - omega γ) * |Real.log (omega γ)| *
        (|Real.log (omega γ)| * (omega γ) ^ (1 - ν))) ν :=
    (hasDerivAt_rpow_omega_one_sub hγ ν).const_mul ((1 - omega γ) * |Real.log (omega γ)|)
  have hden : HasDerivAt (fun u : ℝ ↦ (1 - (omega γ) ^ (1 - u)) ^ 2)
      (2 * (1 - (omega γ) ^ (1 - ν)) ^ (2 - 1) *
        (-(|Real.log (omega γ)| * (omega γ) ^ (1 - ν)))) ν :=
    ((hasDerivAt_rpow_omega_one_sub hγ ν).const_sub 1).pow 2
  have hquot := hnum.div hden hden2
  refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hden1]
  ring

/-- Closed form of the second derivative `M''(ν)` for `γ > 0` and `ν < 1`. -/
theorem iteratedDeriv_two_expTiltMgf {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) :
    iteratedDeriv 2 (expTiltMgf γ) ν =
      (1 - omega γ) * |Real.log (omega γ)| ^ 2 * (1 + (omega γ) ^ (1 - ν)) *
        (omega γ) ^ (1 - ν) / (1 - (omega γ) ^ (1 - ν)) ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_expTiltMgf hγ hν).deriv

/-- Log-derivative `M'(ν) / M(ν)` for `γ > 0` and `ν < 1`. -/
theorem deriv_expTiltMgf_div_expTiltMgf {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) :
    deriv (expTiltMgf γ) ν / expTiltMgf γ ν =
      |Real.log (omega γ)| * (omega γ) ^ (1 - ν) / (1 - (omega γ) ^ (1 - ν)) := by
  rw [deriv_expTiltMgf hγ hν, expTiltMgf_eq hγ hν]
  have h1 : 1 - omega γ ≠ 0 := (one_sub_omega_pos γ).ne'
  have h2 : 1 - (omega γ) ^ (1 - ν) ≠ 0 :=
    (sub_pos.mpr (rpow_omega_one_sub_lt_one hγ hν)).ne'
  field_simp

/-! ### Saddlepoint Parameter `nuAlpha` and Optimal Tilting `nuOpt` -/

/-- The saddlepoint parameter `ν_α = 1 - c_ω ln (1 + 1 / (c_ω α))`. -/
noncomputable def nuAlpha (γ α : ℝ) : ℝ :=
  1 - cOmega γ * Real.log (1 + 1 / (cOmega γ * α))

/-- Defining equation for `nuAlpha`. -/
lemma nuAlpha_def (γ α : ℝ) :
    nuAlpha γ α = 1 - cOmega γ * Real.log (1 + 1 / (cOmega γ * α)) :=
  nuAlpha.eq_1 γ α

/-- For `γ > 0` and `α > 0`, `nuAlpha γ α < 1`. -/
theorem nuAlpha_lt_one {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) :
    nuAlpha γ α < 1 := by
  rw [nuAlpha_def]
  have hc := cOmega_pos hγ
  have hlog : 0 < Real.log (1 + 1 / (cOmega γ * α)) :=
    Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  linarith [mul_pos hc hlog]

/-- Evaluation of `ω ^ (1 - ν_α)` in terms of `c_ω * α`. -/
theorem rpow_omega_one_sub_nuAlpha {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) :
    (omega γ) ^ (1 - nuAlpha γ α) = cOmega γ * α / (1 + cOmega γ * α) := by
  have hc := cOmega_pos hγ
  have hmul : 1 - nuAlpha γ α = cOmega γ * Real.log (1 + 1 / (cOmega γ * α)) := by
    rw [nuAlpha_def]; ring
  rw [hmul, Real.rpow_def_of_pos (omega_pos hγ)]
  have harg : Real.log (omega γ) * (cOmega γ * Real.log (1 + 1 / (cOmega γ * α))) =
      -Real.log (1 + 1 / (cOmega γ * α)) := by
    calc
      Real.log (omega γ) * (cOmega γ * Real.log (1 + 1 / (cOmega γ * α)))
          = (cOmega γ * Real.log (omega γ)) * Real.log (1 + 1 / (cOmega γ * α)) := by ring
      _ = -Real.log (1 + 1 / (cOmega γ * α)) := by rw [cOmega_mul_log_omega hγ, neg_one_mul]
  rw [harg, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp
  ring

/-- Evaluation of `ω ^ (1 - ν_α)` as `α / (|ln ω| + α)`. -/
theorem rpow_omega_one_sub_nuAlpha_eq_div {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) :
    (omega γ) ^ (1 - nuAlpha γ α) = α / (|Real.log (omega γ)| + α) := by
  rw [rpow_omega_one_sub_nuAlpha hγ hα]
  have hlog := abs_log_omega_pos hγ
  rw [cOmega_def]
  field_simp

/-- Evaluation of `M(ν_α)` as `(1 - ω) (1 + c_ω α)`. -/
theorem expTiltMgf_nuAlpha {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) :
    expTiltMgf γ (nuAlpha γ α) = (1 - omega γ) * (1 + cOmega γ * α) := by
  rw [expTiltMgf_eq hγ (nuAlpha_lt_one hγ hα), rpow_omega_one_sub_nuAlpha hγ hα]
  have hc := cOmega_pos hγ
  field_simp
  ring

/-- The saddlepoint equation `M'(ν_α) / M(ν_α) = α`. -/
theorem deriv_expTiltMgf_div_expTiltMgf_nuAlpha {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) :
    deriv (expTiltMgf γ) (nuAlpha γ α) / expTiltMgf γ (nuAlpha γ α) = α := by
  rw [deriv_expTiltMgf_div_expTiltMgf hγ (nuAlpha_lt_one hγ hα),
    rpow_omega_one_sub_nuAlpha_eq_div hγ hα]
  have hlog := abs_log_omega_pos hγ
  field_simp [hlog.ne']
  ring

/-- Uniqueness of the saddlepoint solution: for `γ > 0`, `α > 0`, and `ν < 1`,
`M'(ν) / M(ν) = α ↔ ν = ν_α`. -/
theorem deriv_expTiltMgf_div_expTiltMgf_eq_iff {γ α ν : ℝ}
    (hγ : 0 < γ) (hα : 0 < α) (hν : ν < 1) :
    deriv (expTiltMgf γ) ν / expTiltMgf γ ν = α ↔ ν = nuAlpha γ α := by
  constructor
  · intro h
    rw [deriv_expTiltMgf_div_expTiltMgf hγ hν] at h
    have hpos : 0 < 1 - (omega γ) ^ (1 - ν) :=
      sub_pos.mpr (rpow_omega_one_sub_lt_one hγ hν)
    have hlog := abs_log_omega_pos hγ
    have hrpow : (omega γ) ^ (1 - ν) = α / (|Real.log (omega γ)| + α) := by
      rw [div_eq_iff hpos.ne'] at h
      apply eq_div_of_mul_eq (by positivity)
      linarith
    have hlogeq := congrArg Real.log hrpow
    rw [Real.log_rpow (omega_pos hγ)] at hlogeq
    have hrhs : Real.log (α / (|Real.log (omega γ)| + α)) =
        -Real.log (1 + 1 / (cOmega γ * α)) := by
      have hc := cOmega_pos hγ
      have h1 : 1 + 1 / (cOmega γ * α) = (|Real.log (omega γ)| + α) / α := by
        rw [cOmega_def]
        field_simp
        ring
      rw [h1, Real.log_div (by positivity) hα.ne', Real.log_div hα.ne' (by positivity)]
      ring
    rw [hrhs] at hlogeq
    have hmul := congrArg (cOmega γ * ·) hlogeq
    have hlhs : cOmega γ * ((1 - ν) * Real.log (omega γ)) = -(1 - ν) := by
      calc
        cOmega γ * ((1 - ν) * Real.log (omega γ))
            = (1 - ν) * (cOmega γ * Real.log (omega γ)) := by ring
        _ = -(1 - ν) := by rw [cOmega_mul_log_omega hγ, mul_neg_one]
    rw [hlhs, mul_neg, neg_inj] at hmul
    rw [nuAlpha_def]
    linarith
  · rintro rfl
    exact deriv_expTiltMgf_div_expTiltMgf_nuAlpha hγ hα

/-- Variance identity `M''(ν_α)/M(ν_α) - (M'(ν_α)/M(ν_α))² = |ln ω| (1 + c_ω α) α`. -/
theorem variance_expTiltMgf_nuAlpha {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) :
    iteratedDeriv 2 (expTiltMgf γ) (nuAlpha γ α) / expTiltMgf γ (nuAlpha γ α) -
        (deriv (expTiltMgf γ) (nuAlpha γ α) / expTiltMgf γ (nuAlpha γ α)) ^ 2 =
      |Real.log (omega γ)| * (1 + cOmega γ * α) * α := by
  have hlt := nuAlpha_lt_one hγ hα
  rw [deriv_expTiltMgf_div_expTiltMgf_nuAlpha hγ hα, iteratedDeriv_two_expTiltMgf hγ hlt,
    expTiltMgf_eq hγ hlt, rpow_omega_one_sub_nuAlpha_eq_div hγ hα, cOmega_def]
  have h1ω := (one_sub_omega_pos γ).ne'
  have hlog := abs_log_omega_pos hγ
  field_simp [h1ω, hlog.ne']
  ring

/-- Bundled analytic and saddlepoint properties of `expTiltMgf γ` for `γ > 0`: closed forms and
derivatives for `ν < 1`, together with existence, uniqueness, value, and variance identities at
the saddlepoint parameter `nuAlpha γ α` for `α > 0`. -/
theorem lemma_second_step {γ : ℝ} (hγ : 0 < γ) :
    (∀ ν < 1,
      Summable (fun k : ℕ ↦
        Real.exp (ν * |Real.log (omega γ)| * (k : ℝ)) * ((1 - omega γ) * omega γ ^ k)) ∧
      expTiltMgf γ ν = (1 - omega γ) / (1 - (omega γ) ^ (1 - ν)) ∧
      deriv (expTiltMgf γ) ν =
        (1 - omega γ) * |Real.log (omega γ)| * (omega γ) ^ (1 - ν) /
          (1 - (omega γ) ^ (1 - ν)) ^ 2 ∧
      iteratedDeriv 2 (expTiltMgf γ) ν =
        (1 - omega γ) * |Real.log (omega γ)| ^ 2 * (1 + (omega γ) ^ (1 - ν)) *
          (omega γ) ^ (1 - ν) / (1 - (omega γ) ^ (1 - ν)) ^ 3) ∧
    (∀ α > 0,
      nuAlpha γ α < 1 ∧
      (∀ ν < 1, deriv (expTiltMgf γ) ν / expTiltMgf γ ν = α ↔ ν = nuAlpha γ α) ∧
      expTiltMgf γ (nuAlpha γ α) = (1 - omega γ) * (1 + cOmega γ * α) ∧
      deriv (expTiltMgf γ) (nuAlpha γ α) / expTiltMgf γ (nuAlpha γ α) = α ∧
      iteratedDeriv 2 (expTiltMgf γ) (nuAlpha γ α) / expTiltMgf γ (nuAlpha γ α) -
          (deriv (expTiltMgf γ) (nuAlpha γ α) / expTiltMgf γ (nuAlpha γ α)) ^ 2 =
        |Real.log (omega γ)| * (1 + cOmega γ * α) * α) :=
  ⟨fun _ hν ↦ ⟨summable_expTiltMgf hγ hν, expTiltMgf_eq hγ hν,
      deriv_expTiltMgf hγ hν, iteratedDeriv_two_expTiltMgf hγ hν⟩,
   fun _ hα ↦ ⟨nuAlpha_lt_one hγ hα,
      fun _ hν ↦ deriv_expTiltMgf_div_expTiltMgf_eq_iff hγ hα hν,
      expTiltMgf_nuAlpha hγ hα, deriv_expTiltMgf_div_expTiltMgf_nuAlpha hγ hα,
      variance_expTiltMgf_nuAlpha hγ hα⟩⟩

private lemma abs_log_sq_pos {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    0 < |Real.log (ε ^ 2)| := by
  have hsq : ε ^ 2 ∈ Ioo 0 1 :=
    ⟨sq_pos_of_pos hε.1, pow_lt_one₀ hε.1.le hε.2 (by norm_num)⟩
  exact abs_pos.mpr (Real.log_neg hsq.1 hsq.2).ne

/-- Optimal tilting parameter `ν_{d, ε} = 1 - c_ω ln (1 + d / (c_ω |ln ε²|))`. -/
noncomputable def nuOpt (d : ℕ) (γ ε : ℝ) : ℝ :=
  1 - cOmega γ * Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|))

/-- Defining equation for `nuOpt`. -/
lemma nuOpt_def (d : ℕ) (γ ε : ℝ) :
    nuOpt d γ ε = 1 - cOmega γ * Real.log (1 + (d : ℝ) / (cOmega γ * |Real.log (ε ^ 2)|)) :=
  nuOpt.eq_1 d γ ε

/-- Expressing `nuOpt d γ ε` as `nuAlpha γ (|ln ε²| / d)`. -/
theorem nuOpt_eq_nuAlpha {d : ℕ} {γ ε : ℝ} (hd : 0 < d) (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1) :
    nuOpt d γ ε = nuAlpha γ (|Real.log (ε ^ 2)| / d) := by
  have hc := (cOmega_pos hγ).ne'
  have hl := (abs_log_sq_pos hε).ne'
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [nuOpt_def, nuAlpha_def]
  congr 3
  field_simp

/-- For `d > 0`, `γ > 0`, and `ε ∈ (0, 1)`, `nuOpt d γ ε < 1`. -/
theorem nuOpt_lt_one {d : ℕ} {γ ε : ℝ} (hd : 0 < d) (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1) :
    nuOpt d γ ε < 1 := by
  rw [nuOpt_eq_nuAlpha hd hγ hε]
  exact nuAlpha_lt_one hγ (div_pos (abs_log_sq_pos hε) (Nat.cast_pos.mpr hd))

/-- Evaluation of `ω ^ (1 - ν_{d, ε})` in terms of `d`, `c_ω`, and `|ln ε²|`. -/
theorem rpow_omega_one_sub_nuOpt {d : ℕ} {γ ε : ℝ}
    (hd : 0 < d) (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1) :
    (omega γ) ^ (1 - nuOpt d γ ε) =
      cOmega γ * |Real.log (ε ^ 2)| / ((d : ℝ) + cOmega γ * |Real.log (ε ^ 2)|) := by
  have hc := (cOmega_pos hγ).ne'
  have hl := (abs_log_sq_pos hε).ne'
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [nuOpt_eq_nuAlpha hd hγ hε,
    rpow_omega_one_sub_nuAlpha hγ (div_pos (abs_log_sq_pos hε) (Nat.cast_pos.mpr hd))]
  field_simp

/-- Evaluation of `ω ^ (m (1 - ν_{d, ε}))` in terms of `d`, `c_ω`, and `|ln ε²|`. -/
theorem rpow_omega_one_sub_nuOpt_pow {d m : ℕ} {γ ε : ℝ}
    (hd : 0 < d) (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1) :
    (omega γ) ^ ((m : ℝ) * (1 - nuOpt d γ ε)) =
      (cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) ^ m *
        (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) ^ (-(m : ℤ)) := by
  have hc := cOmega_pos hγ
  have hl := abs_log_sq_pos hε
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [mul_comm, Real.rpow_mul_natCast (omega_pos hγ).le, rpow_omega_one_sub_nuOpt hd hγ hε,
    zpow_neg, zpow_natCast, div_pow]
  have hden : 1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ) =
      ((d : ℝ) + cOmega γ * |Real.log (ε ^ 2)|) / (d : ℝ) := by
    field_simp
  rw [hden]
  simp_rw [div_pow, inv_div]
  field_simp

/-- Evaluation of `M(ν_{d, ε})`. -/
theorem expTiltMgf_nuOpt {d : ℕ} {γ ε : ℝ} (hd : 0 < d) (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1) :
    expTiltMgf γ (nuOpt d γ ε) =
      (1 - omega γ) * (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) := by
  rw [nuOpt_eq_nuAlpha hd hγ hε,
    expTiltMgf_nuAlpha hγ (div_pos (abs_log_sq_pos hε) (Nat.cast_pos.mpr hd)), mul_div_assoc']

/-- Identity `exp (d * |ln (1 - ω)|) * M(ν_{d, ε}) ^ d = (1 + c_ω |ln ε²| / d) ^ d`. -/
theorem exp_mul_abs_log_one_sub_omega_mul_expTiltMgf_nuOpt_pow {d : ℕ} {γ ε : ℝ}
    (hd : 0 < d) (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1) :
    Real.exp ((d : ℝ) * |Real.log (1 - omega γ)|) * (expTiltMgf γ (nuOpt d γ ε)) ^ d =
      (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) ^ d := by
  have h1ω_pos := one_sub_omega_pos γ
  have h1ω_lt : 1 - omega γ < 1 := sub_lt_self 1 (omega_pos hγ)
  have habs : |Real.log (1 - omega γ)| = -Real.log (1 - omega γ) :=
    abs_of_neg (Real.log_neg h1ω_pos h1ω_lt)
  rw [habs, Real.exp_nat_mul, Real.exp_neg, Real.exp_log h1ω_pos,
    expTiltMgf_nuOpt hd hγ hε, mul_pow, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero d h1ω_pos.ne')]

/-- Reciprocal identity `(1 - ω) ^ d / M(ν_{d, ε}) ^ d = (1 + c_ω |ln ε²| / d) ^ (-d)`. -/
theorem one_sub_omega_pow_div_expTiltMgf_nuOpt_pow {d : ℕ} {γ ε : ℝ}
    (hd : 0 < d) (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1) :
    (1 - omega γ) ^ d / (expTiltMgf γ (nuOpt d γ ε)) ^ d =
      (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) ^ (-(d : ℤ)) := by
  have h1ω := (one_sub_omega_pos γ).ne'
  rw [expTiltMgf_nuOpt hd hγ hε, mul_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
  field_simp

/-! ### Success Probabilities and Distributional Bridges -/

private lemma omega_nonneg (γ : ℝ) : 0 ≤ omega γ := by
  rw [omega_def]
  positivity

/-- The geometric success probability `1 - ω` as a `unitInterval` element. -/
noncomputable def geomSuccessProb (γ : ℝ) : unitInterval :=
  ⟨1 - omega γ, sub_nonneg.mpr (omega_lt_one γ).le, sub_le_self 1 (omega_nonneg γ)⟩

/-- Coercion of `geomSuccessProb γ` to `ℝ`. -/
@[simp]
theorem coe_geomSuccessProb (γ : ℝ) : (geomSuccessProb γ : ℝ) = 1 - omega γ := by
  rw [geomSuccessProb.eq_1]

/-- For every real `γ`, `geomSuccessProb γ ≠ 0`. -/
theorem geomSuccessProb_ne_zero (γ : ℝ) : geomSuccessProb γ ≠ 0 := by
  intro h
  have hcoe := congrArg Subtype.val h
  change (geomSuccessProb γ : ℝ) = (0 : ℝ) at hcoe
  rw [coe_geomSuccessProb] at hcoe
  exact (one_sub_omega_pos γ).ne' hcoe

/-- The tilted atom probability mass `(1 - ω) * ω ^ ((1 - ν) * k) / M(ν)`. -/
noncomputable def tiltedAtomPMF (γ ν : ℝ) (k : ℕ) : ℝ :=
  (1 - omega γ) * (omega γ) ^ ((1 - ν) * (k : ℝ)) / expTiltMgf γ ν

/-- Defining equation for `tiltedAtomPMF`. -/
lemma tiltedAtomPMF_def (γ ν : ℝ) (k : ℕ) :
    tiltedAtomPMF γ ν k = (1 - omega γ) * (omega γ) ^ ((1 - ν) * (k : ℝ)) / expTiltMgf γ ν :=
  tiltedAtomPMF.eq_1 γ ν k

/-- The real value `1 - ω ^ (1 - ν)` of the tilted geometric success probability. -/
noncomputable def tiltedSuccessProbVal (γ ν : ℝ) : ℝ :=
  1 - (omega γ) ^ (1 - ν)

/-- Defining equation for `tiltedSuccessProbVal`. -/
lemma tiltedSuccessProbVal_def (γ ν : ℝ) :
    tiltedSuccessProbVal γ ν = 1 - (omega γ) ^ (1 - ν) :=
  tiltedSuccessProbVal.eq_1 γ ν

/-- The tilted geometric success probability `1 - ω ^ (1 - ν)` as a `unitInterval` element,
defaulting to `1` outside `[0, 1]`. -/
noncomputable def tiltedSuccessProb (γ ν : ℝ) : unitInterval :=
  if h : tiltedSuccessProbVal γ ν ∈ Icc (0 : ℝ) 1 then
    ⟨tiltedSuccessProbVal γ ν, h⟩
  else 1

/-- For `γ > 0` and `ν < 1`, `(tiltedSuccessProb γ ν : ℝ) = tiltedSuccessProbVal γ ν`. -/
theorem coe_tiltedSuccessProb {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) :
    (tiltedSuccessProb γ ν : ℝ) = tiltedSuccessProbVal γ ν := by
  have hmem : tiltedSuccessProbVal γ ν ∈ Icc (0 : ℝ) 1 := by
    rw [tiltedSuccessProbVal_def]
    exact ⟨sub_nonneg.mpr (rpow_omega_one_sub_lt_one hγ hν).le,
      sub_le_self 1 (rpow_omega_one_sub_pos hγ ν).le⟩
  rw [tiltedSuccessProb.eq_1]
  split_ifs
  rfl

/-- For `γ > 0` and `ν < 1`, `tiltedSuccessProb γ ν ≠ 0`. -/
theorem tiltedSuccessProb_ne_zero {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) :
    tiltedSuccessProb γ ν ≠ 0 := by
  intro h
  have hcoe := congrArg Subtype.val h
  change (tiltedSuccessProb γ ν : ℝ) = (0 : ℝ) at hcoe
  rw [coe_tiltedSuccessProb hγ hν, tiltedSuccessProbVal_def] at hcoe
  exact (sub_pos.mpr (rpow_omega_one_sub_lt_one hγ hν)).ne' hcoe

/-- For `γ > 0` and `ν < 1`, `tiltedSuccessProb γ ν ≠ 1`. -/
theorem tiltedSuccessProb_ne_one {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) :
    tiltedSuccessProb γ ν ≠ 1 := by
  intro h
  have hcoe := congrArg Subtype.val h
  change (tiltedSuccessProb γ ν : ℝ) = (1 : ℝ) at hcoe
  rw [coe_tiltedSuccessProb hγ hν, tiltedSuccessProbVal_def] at hcoe
  have hpos := rpow_omega_one_sub_pos hγ ν
  linarith

/-- For `γ > 0` and `ν < 1`, `tiltedAtomPMF γ ν k` equals the geometric PMF
`p * (1 - p) ^ k` with `p = tiltedSuccessProbVal γ ν`. -/
theorem tiltedAtomPMF_eq {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1) (k : ℕ) :
    tiltedAtomPMF γ ν k = tiltedSuccessProbVal γ ν * (1 - tiltedSuccessProbVal γ ν) ^ k := by
  rw [tiltedAtomPMF_def, expTiltMgf_eq hγ hν, tiltedSuccessProbVal_def,
    Real.rpow_mul_natCast (omega_pos hγ).le]
  have h1ω := (one_sub_omega_pos γ).ne'
  have h1p : 1 - (omega γ) ^ (1 - ν) ≠ 0 := (sub_pos.mpr (rpow_omega_one_sub_lt_one hγ hν)).ne'
  field_simp
  ring

/-- At zero tilt (`ν = 0`), `tiltedAtomPMF γ 0 k` reduces to `(1 - ω) * ω ^ k`. -/
@[simp]
theorem tiltedAtomPMF_zero {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    tiltedAtomPMF γ 0 k = (1 - omega γ) * omega γ ^ k := by
  rw [tiltedAtomPMF_def, expTiltMgf_zero hγ, div_one, sub_zero, one_mul, Real.rpow_natCast]

/-- At zero tilt (`ν = 0`), `tiltedSuccessProb γ 0 = geomSuccessProb γ`. -/
@[simp]
theorem tiltedSuccessProb_zero (γ : ℝ) : tiltedSuccessProb γ 0 = geomSuccessProb γ := by
  have hval : tiltedSuccessProbVal γ 0 = 1 - omega γ := by
    rw [tiltedSuccessProbVal_def, sub_zero, Real.rpow_one]
  have hmem : tiltedSuccessProbVal γ 0 ∈ Icc (0 : ℝ) 1 := by
    rw [hval]
    exact ⟨sub_nonneg.mpr (omega_lt_one γ).le, sub_le_self 1 (omega_nonneg γ)⟩
  ext
  rw [tiltedSuccessProb.eq_1]
  split_ifs
  dsimp only
  rw [hval, coe_geomSuccessProb]

/-- The base scaled geometric probability measure on `ℝ` supported on `{k * |ln ω| | k ∈ ℕ}`. -/
noncomputable def baseMeasure (γ : ℝ) : Measure ℝ :=
  (geometricMeasure (geomSuccessProb γ)).map (fun k : ℕ ↦ (k : ℝ) * |Real.log (omega γ)|)

/-- Defining equation for `baseMeasure`. -/
lemma baseMeasure_def (γ : ℝ) :
    baseMeasure γ =
      (geometricMeasure (geomSuccessProb γ)).map (fun k : ℕ ↦ (k : ℝ) * |Real.log (omega γ)|) :=
  baseMeasure.eq_1 γ

/-- The exponentially tilted scaled geometric probability measure on `ℝ` with parameter `ν`. -/
noncomputable def tiltedMeasure (γ ν : ℝ) : Measure ℝ :=
  (geometricMeasure (tiltedSuccessProb γ ν)).map (fun k : ℕ ↦ (k : ℝ) * |Real.log (omega γ)|)

/-- Defining equation for `tiltedMeasure`. -/
lemma tiltedMeasure_def (γ ν : ℝ) :
    tiltedMeasure γ ν =
      (geometricMeasure (tiltedSuccessProb γ ν)).map
        (fun k : ℕ ↦ (k : ℝ) * |Real.log (omega γ)|) :=
  tiltedMeasure.eq_1 γ ν

/-- At zero tilt (`ν = 0`), `tiltedMeasure γ 0 = baseMeasure γ`. -/
@[simp]
theorem tiltedMeasure_zero (γ : ℝ) : tiltedMeasure γ 0 = baseMeasure γ := by
  rw [tiltedMeasure_def, baseMeasure_def, tiltedSuccessProb_zero]

/-- `baseMeasure γ` is a probability measure. -/
instance isProbabilityMeasure_baseMeasure (γ : ℝ) : IsProbabilityMeasure (baseMeasure γ) := by
  rw [baseMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- `tiltedMeasure γ ν` is a probability measure. -/
instance isProbabilityMeasure_tiltedMeasure (γ ν : ℝ) :
    IsProbabilityMeasure (tiltedMeasure γ ν) := by
  rw [tiltedMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    Measurable.of_discrete.aemeasurable).mpr inferInstance

/-- General distributional bridge: a measurable real random variable whose singleton probabilities
on `{k * c}` match a scaled geometric PMF (`c ≠ 0`, `p ≠ 0`) has that scaled geometric law. -/
theorem hasLaw_scaledGeometric_of_pmf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hUm : Measurable U) {c : ℝ} (hc : c ≠ 0)
    {p : unitInterval} (hp : p ≠ 0)
    (hpmf : ∀ k : ℕ, P.real {x | U x = (k : ℝ) * c} = (p : ℝ) * (1 - (p : ℝ)) ^ k) :
    HasLaw U ((geometricMeasure p).map (fun k : ℕ ↦ (k : ℝ) * c)) P where
  aemeasurable := hUm.aemeasurable
  map_eq := by
    let f : ℕ → ℝ := fun k ↦ (k : ℝ) * c
    have hfinj : Function.Injective f := fun i j hij ↦
      Nat.cast_injective (mul_right_cancel₀ hc hij)
    let μ : Measure ℝ := P.map U
    let ν : Measure ℝ := (geometricMeasure p).map f
    have hsing (k : ℕ) : μ {f k} = ν {f k} := by
      have hpre_U : U ⁻¹' {f k} = {x | U x = (k : ℝ) * c} := rfl
      have hpre_f : f ⁻¹' {f k} = {k} := by
        ext n
        simp [f, hfinj.eq_iff]
      rw [Measure.map_apply hUm (measurableSet_singleton _), hpre_U,
        ← MeasureTheory.ofReal_measureReal, hpmf k,
        Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hpre_f,
        geometricMeasure_singleton hp]
      congr 1
      ring
    let S : Set ℝ := Set.range f
    have hS_meas : MeasurableSet S := (Set.countable_range f).measurableSet
    have hS_union : S = ⋃ k : ℕ, {f k} := by
      ext y
      simp [S]
    have hdisj : Pairwise (fun i j : ℕ ↦ Disjoint ({f i} : Set ℝ) {f j}) :=
      fun _ _ hij ↦ disjoint_singleton.mpr (hfinj.ne hij)
    have hμS : μ S = ν S := by
      rw [hS_union, measure_iUnion hdisj fun _ ↦ measurableSet_singleton _,
        measure_iUnion hdisj fun _ ↦ measurableSet_singleton _]
      simp_rw [hsing]
    have hνS : ν S = 1 := by
      rw [Measure.map_apply Measurable.of_discrete hS_meas]
      have hpre : f ⁻¹' S = Set.univ := Set.preimage_range f
      rw [hpre, measure_univ]
    have hμ_prob : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hUm.aemeasurable).mpr inferInstance
    have hν_prob : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
    have hμSc : μ Sᶜ = 0 := by
      rw [measure_compl hS_meas (measure_ne_top μ S), hμS, hνS, measure_univ, tsub_self]
    have hνSc : ν Sᶜ = 0 := by
      rw [measure_compl hS_meas (measure_ne_top ν S), hνS, measure_univ, tsub_self]
    refine Measure.ext fun A hA ↦ ?_
    rw [← measure_inter_add_sdiff A hS_meas, ← measure_inter_add_sdiff (μ := ν) A hS_meas]
    have hμ0 : μ (A \ S) = 0 := measure_mono_null (Set.sdiff_subset_compl A S) hμSc
    have hν0 : ν (A \ S) = 0 := measure_mono_null (Set.sdiff_subset_compl A S) hνSc
    rw [hμ0, hν0, add_zero, add_zero]
    have hAS : A ∩ S = ⋃ k : ℕ, A ∩ {f k} := by
      rw [hS_union, Set.inter_iUnion]
    have hdisjA : Pairwise (fun i j : ℕ ↦ Disjoint (A ∩ ({f i} : Set ℝ)) (A ∩ {f j})) :=
      fun _ _ hij ↦ (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right
    have hmeasA (k : ℕ) : MeasurableSet (A ∩ ({f k} : Set ℝ)) :=
      hA.inter (measurableSet_singleton _)
    rw [hAS, measure_iUnion hdisjA hmeasA, measure_iUnion hdisjA hmeasA]
    refine tsum_congr fun k ↦ ?_
    by_cases hfk : f k ∈ A
    · have hinter : A ∩ {f k} = {f k} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hfk)
      rw [hinter, hsing k]
    · have hinter : A ∩ {f k} = ∅ := Set.inter_singleton_eq_empty.mpr hfk
      simp [hinter]

/-- Distributional bridge for the un-tilted geometric law. -/
theorem hasLaw_of_geomPMF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hUm : Measurable U) {γ : ℝ} (hγ : 0 < γ)
    (hpmf : ∀ k : ℕ,
      P.real {x | U x = (k : ℝ) * |Real.log (omega γ)|} = (1 - omega γ) * omega γ ^ k) :
    HasLaw U (baseMeasure γ) P := by
  rw [baseMeasure_def]
  refine hasLaw_scaledGeometric_of_pmf hUm (abs_log_omega_pos hγ).ne'
    (geomSuccessProb_ne_zero γ) fun k ↦ ?_
  rw [hpmf k, coe_geomSuccessProb, sub_sub_cancel]

/-- Distributional bridge for the exponentially tilted law. -/
theorem hasLaw_of_tiltedPMF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hUm : Measurable U) {γ ν : ℝ}
    (hγ : 0 < γ) (hν : ν < 1)
    (hpmf : ∀ k : ℕ,
      P.real {x | U x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ ν k) :
    HasLaw U (tiltedMeasure γ ν) P := by
  rw [tiltedMeasure_def]
  refine hasLaw_scaledGeometric_of_pmf hUm (abs_log_omega_pos hγ).ne'
    (tiltedSuccessProb_ne_zero hγ hν) fun k ↦ ?_
  rw [hpmf k, tiltedAtomPMF_eq hγ hν k, coe_tiltedSuccessProb hγ hν]

/-- Identification of `expTiltMgf γ ν` with `∫ x, exp (ν * U x) ∂P` from
`HasLaw U (baseMeasure γ) P`. -/
theorem expTiltMgf_eq_integral_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {γ ν : ℝ} (hU : HasLaw U (baseMeasure γ) P) :
    expTiltMgf γ ν = ∫ x, Real.exp (ν * U x) ∂P := by
  have h1 : ∫ x, Real.exp (ν * U x) ∂P = ∫ y, Real.exp (ν * y) ∂(baseMeasure γ) := by
    rw [← hU.map_eq, integral_map hU.aemeasurable (by fun_prop)]
  rw [h1, baseMeasure_def, integral_map Measurable.of_discrete.aemeasurable (by fun_prop),
    integral_geometricMeasure (geomSuccessProb_ne_zero γ), expTiltMgf_def]
  refine tsum_congr fun k ↦ ?_
  rw [coe_geomSuccessProb, sub_sub_cancel, smul_eq_mul]
  have hterm : Real.exp (ν * ((k : ℝ) * |Real.log (omega γ)|)) =
      Real.exp (ν * |Real.log (omega γ)| * (k : ℝ)) := by ring_nf
  rw [hterm]
  ring

/-- Identification of `expTiltMgf γ ν` with `∫ x, exp (ν * U x) ∂P` directly from the geometric
PMF hypothesis. -/
theorem expTiltMgf_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hUm : Measurable U) {γ ν : ℝ} (hγ : 0 < γ)
    (hpmf : ∀ k : ℕ,
      P.real {x | U x = (k : ℝ) * |Real.log (omega γ)|} = (1 - omega γ) * omega γ ^ k) :
    expTiltMgf γ ν = ∫ x, Real.exp (ν * U x) ∂P :=
  expTiltMgf_eq_integral_of_hasLaw (hasLaw_of_geomPMF hUm hγ hpmf)

/-! ### Finite Independent Sums of Tilted Variables -/

private lemma natFloor_scaled_eq_self {c : ℝ} (hc : c ≠ 0) (k : ℕ) :
    Nat.floor ((k : ℝ) * c / c + 1 / 2) = k := by
  rw [mul_div_cancel_right₀ _ hc, Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

private lemma hasLaw_sum_and_ae_of_tiltedPMF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ ν k) :
    HasLaw (fun x ↦ ∑ j : Fin d, U j x)
      (((negativeBinomialMeasure d (tiltedSuccessProb γ ν)).map (Nat.cast : ℕ → ℝ)).map
        (fun y : ℝ ↦ y * |Real.log (omega γ)|)) P ∧
      ∀ᵐ x ∂P, ∃ m : ℕ, ∑ j : Fin d, U j x = (m : ℝ) * |Real.log (omega γ)| := by
  let _ : IsProbabilityMeasure P := hU_indep.isProbabilityMeasure
  let c : ℝ := |Real.log (omega γ)|
  have hc : c ≠ 0 := (abs_log_omega_pos hγ).ne'
  let p : unitInterval := tiltedSuccessProb γ ν
  have hp : p ≠ 0 := tiltedSuccessProb_ne_zero hγ hν
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) * c
  let g : ℝ → ℕ := fun y ↦ Nat.floor (y / c + 1 / 2)
  have hg : Measurable g :=
    (measurable_id.div_const c |>.add_const (1 / 2)).nat_floor
  let N : Fin d → Ω → ℕ := fun j x ↦ g (U j x)
  have hN_indep : iIndepFun N P := hU_indep.comp (fun _ ↦ g) (fun _ ↦ hg)
  have hUj_law (j : Fin d) : HasLaw (U j) ((geometricMeasure p).map f) P := by
    simpa only [tiltedMeasure_def] using hasLaw_of_tiltedPMF (hU_meas j) hγ hν (hU_pmf j)
  have hgf : g ∘ f = id := by
    funext k
    exact natFloor_scaled_eq_self hc k
  have hN_law (j : Fin d) : HasLaw (N j) (geometricMeasure p) P := by
    have hcomp : HasLaw (g ∘ U j) (((geometricMeasure p).map f).map g) P :=
      (hasLaw_map hg.aemeasurable).comp (hUj_law j)
    rw [Measure.map_map hg Measurable.of_discrete, hgf, Measure.map_id] at hcomp
    exact hcomp
  have hN_sum : HasLaw (fun x ↦ ∑ j : Fin d, N j x) (negativeBinomialMeasure d p) P := by
    simpa only [Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_geometricMeasure hN_indep hp hN_law
  have hN_scaled : HasLaw (fun x ↦ ((∑ j : Fin d, N j x : ℕ) : ℝ) * c)
      (((negativeBinomialMeasure d p).map (Nat.cast : ℕ → ℝ)).map (fun y : ℝ ↦ y * c)) P := by
    have hm1 : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
    have hm2 : Measurable (fun y : ℝ ↦ y * c) := measurable_id.mul_const c
    exact (hasLaw_map hm2.aemeasurable).fun_comp ((hasLaw_map hm1.aemeasurable).comp hN_sum)
  have hS_mem (j : Fin d) : ∀ᵐ x ∂P, U j x ∈ Set.range f := by
    rw [ae_iff, show {x | ¬ U j x ∈ Set.range f} = U j ⁻¹' (Set.range f)ᶜ from rfl,
      ← Measure.map_apply (hU_meas j) (Set.countable_range f).measurableSet.compl,
      (hUj_law j).map_eq,
      Measure.map_apply Measurable.of_discrete (Set.countable_range f).measurableSet.compl]
    have hpre : f ⁻¹' (Set.range f)ᶜ = ∅ := by
      ext k
      simp
    simp [hpre]
  have hae_all : ∀ᵐ x ∂P, ∀ j : Fin d, (N j x : ℝ) * c = U j x := by
    rw [ae_all_iff]
    intro j
    filter_upwards [hS_mem j] with x hx
    rcases hx with ⟨k, hk⟩
    have hNk : N j x = k := by
      dsimp only [N]
      rw [← hk]
      exact natFloor_scaled_eq_self hc k
    rw [hNk]
    exact hk
  have hae_sum : (fun x ↦ ∑ j : Fin d, U j x) =ᵐ[P]
      (fun x ↦ ((∑ j : Fin d, N j x : ℕ) : ℝ) * c) := by
    filter_upwards [hae_all] with x hx
    rw [Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ (hx j).symm
  refine ⟨hN_scaled.congr hae_sum, ?_⟩
  filter_upwards [hae_sum] with x hx
  exact ⟨∑ j : Fin d, N j x, hx⟩

/-- Distributional bridge for a finite sum of independent identically tilted random variables
(`HasLaw (fun x ↦ ∑ j, U j x) ... P`). -/
theorem hasLaw_sum_of_tiltedPMF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ ν k) :
    HasLaw (fun x ↦ ∑ j : Fin d, U j x)
      (((negativeBinomialMeasure d (tiltedSuccessProb γ ν)).map (Nat.cast : ℕ → ℝ)).map
        (fun y : ℝ ↦ y * |Real.log (omega γ)|)) P :=
  (hasLaw_sum_and_ae_of_tiltedPMF hU_indep hU_meas hγ hν hU_pmf).1

/-- Distributional bridge for a finite sum of independent un-tilted geometric random variables. -/
theorem hasLaw_sum_of_geomPMF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ : ℝ} (hγ : 0 < γ)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} = (1 - omega γ) * omega γ ^ k) :
    HasLaw (fun x ↦ ∑ j : Fin d, U j x)
      (((negativeBinomialMeasure d (geomSuccessProb γ)).map (Nat.cast : ℕ → ℝ)).map
        (fun y : ℝ ↦ y * |Real.log (omega γ)|)) P := by
  have hpmf' : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ 0 k := fun j k ↦ by
    rw [hU_pmf j k, tiltedAtomPMF_zero hγ k]
  simpa only [tiltedSuccessProb_zero] using
    hasLaw_sum_of_tiltedPMF hU_indep hU_meas hγ zero_lt_one hpmf'

/-- Almost everywhere, `∑ j, U j x` is a natural multiple of `|ln ω|`. -/
theorem tiltedSum_eq_a_e_natMul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ ν k) :
    ∀ᵐ x ∂P, ∃ m : ℕ, ∑ j : Fin d, U j x = (m : ℝ) * |Real.log (omega γ)| :=
  (hasLaw_sum_and_ae_of_tiltedPMF hU_indep hU_meas hγ hν hU_pmf).2

/-- Exact stars-and-bars mass for any variable with a scaled negative-binomial law of positive
integer shape `d > 0` and nonzero success probability `p`. -/
theorem prob_sum_eq_mul_abs_log_omega {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ : 0 < γ) {p : unitInterval} (hp : p ≠ 0)
    {S : Ω → ℝ}
    (hS : HasLaw S (((negativeBinomialMeasure d p).map (Nat.cast : ℕ → ℝ)).map
      (fun y : ℝ ↦ y * |Real.log (omega γ)|)) P) (m : ℕ) :
    P.real {x | S x = (m : ℝ) * |Real.log (omega γ)|} =
      (Nat.choose (m + d - 1) m : ℝ) * (p : ℝ) ^ d * (1 - (p : ℝ)) ^ m := by
  have hc : |Real.log (omega γ)| ≠ 0 := (abs_log_omega_pos hγ).ne'
  have hset :
      {x : ℝ | x = (m : ℝ) * |Real.log (omega γ)|} = {(m : ℝ) * |Real.log (omega γ)|} := by
    ext x
    simp
  have hsing : MeasurableSet {(m : ℝ) * |Real.log (omega γ)|} := measurableSet_singleton _
  rw [hS.measureReal_eq (p := fun y ↦ y = (m : ℝ) * |Real.log (omega γ)|)
    (by rw [hset]; exact hsing), hset]
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) * |Real.log (omega γ)|
  have hfinj : Function.Injective f := fun i j hij ↦
    Nat.cast_injective (mul_right_cancel₀ hc hij)
  have hmap : ((negativeBinomialMeasure d p).map (Nat.cast : ℕ → ℝ)).map
      (fun y : ℝ ↦ y * |Real.log (omega γ)|) =
      (negativeBinomialMeasure d p).map f :=
    Measure.map_map (by fun_prop : Measurable fun y : ℝ ↦ y * |Real.log (omega γ)|)
      Measurable.of_discrete
  rw [hmap, map_measureReal_apply Measurable.of_discrete hsing]
  have hpre : f ⁻¹' {(m : ℝ) * |Real.log (omega γ)|} = {m} := by
    ext k
    simp [f, hfinj.eq_iff]
  have hpR : (0 : ℝ) < p := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  rw [hpre, TauCeti.Probability.negativeBinomialMeasure_real_singleton (Nat.cast_nonneg d)
    hpR p.2.2 m, TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (Nat.cast_nonneg d) m,
    show (p : ℝ).rpow (d : ℝ) = (p : ℝ) ^ (d : ℝ) from rfl,
    Real.rpow_natCast, Ring.multichoose_eq]
  have hcast : (d : ℝ) + (m : ℝ) - 1 = ((m + d - 1 : ℕ) : ℝ) := by
    have h1 : 1 ≤ m + d := by omega
    rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
    ring
  rw [hcast, Ring.choose_natCast]

/-- Exact stars-and-bars probability `ℙ(∑ j, U_j = m |ln ω|)` for independent tilted variables. -/
theorem prob_tiltedSum_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 0 < d) {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ ν k)
    (m : ℕ) :
    P.real {x | ∑ j : Fin d, U j x = (m : ℝ) * |Real.log (omega γ)|} =
      (Nat.choose (m + d - 1) m : ℝ) *
        ((1 - omega γ) ^ d * (omega γ) ^ ((m : ℝ) * (1 - ν)) / (expTiltMgf γ ν) ^ d) := by
  have hS := hasLaw_sum_of_tiltedPMF hU_indep hU_meas hγ hν hU_pmf
  rw [prob_sum_eq_mul_abs_log_omega hd hγ (tiltedSuccessProb_ne_zero hγ hν) hS m,
    coe_tiltedSuccessProb hγ hν, tiltedSuccessProbVal_def, sub_sub_cancel, expTiltMgf_eq hγ hν,
    ← Real.rpow_mul_natCast (omega_pos hγ).le, mul_comm (1 - ν) (m : ℝ)]
  have h1ω := (one_sub_omega_pos γ).ne'
  have h1p : 1 - (omega γ) ^ (1 - ν) ≠ 0 := (sub_pos.mpr (rpow_omega_one_sub_lt_one hγ hν)).ne'
  rw [div_pow]
  field_simp [h1ω, h1p]

/-- Exact stars-and-bars probability at the optimal tilting parameter `ν_{d, ε}`. -/
theorem prob_tiltedSum_nuOpt_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 0 < d) {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} =
        tiltedAtomPMF γ (nuOpt d γ ε) k)
    (m : ℕ) :
    P.real {x | ∑ j : Fin d, U j x = (m : ℝ) * |Real.log (omega γ)|} =
      (Nat.choose (m + d - 1) m : ℝ) *
        (cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) ^ m *
        (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) ^ (-(m : ℤ)) *
        (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) ^ (-(d : ℤ)) := by
  rw [prob_tiltedSum_eq hd hU_indep hU_meas hγ (nuOpt_lt_one hd hγ hε) hU_pmf m,
    show (1 - omega γ) ^ d * (omega γ) ^ ((m : ℝ) * (1 - nuOpt d γ ε)) /
          (expTiltMgf γ (nuOpt d γ ε)) ^ d =
        ((1 - omega γ) ^ d / (expTiltMgf γ (nuOpt d γ ε)) ^ d) *
          (omega γ) ^ ((m : ℝ) * (1 - nuOpt d γ ε)) by ring,
    rpow_omega_one_sub_nuOpt_pow hd hγ hε,
    one_sub_omega_pow_div_expTiltMgf_nuOpt_pow hd hγ hε]
  ring

/-- Mean of a finite sum of independent tilted variables. -/
theorem integral_tiltedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ ν k) :
    ∫ x, ∑ j : Fin d, U j x ∂P =
      (d : ℝ) * |Real.log (omega γ)| * (omega γ) ^ (1 - ν) /
        (1 - (omega γ) ^ (1 - ν)) := by
  have hS := hasLaw_sum_of_tiltedPMF hU_indep hU_meas hγ hν hU_pmf
  have hpR : (0 : ℝ) < (tiltedSuccessProb γ ν : ℝ) :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr (tiltedSuccessProb_ne_zero hγ hν))
  rw [hS.integral_eq,
    integral_map (by fun_prop : Measurable fun y : ℝ ↦ y * |Real.log (omega γ)|).aemeasurable
      (by fun_prop),
    integral_mul_const, TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure
      (Nat.cast_nonneg d) hpR (tiltedSuccessProb γ ν).2.2,
    coe_tiltedSuccessProb hγ hν, tiltedSuccessProbVal_def, sub_sub_cancel]
  ring

/-- At the optimal tilting parameter `ν_{d, ε}`, the tilted sum has mean `|ln ε²|`. -/
theorem integral_tiltedSum_nuOpt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 0 < d) {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} =
        tiltedAtomPMF γ (nuOpt d γ ε) k) :
    ∫ x, ∑ j : Fin d, U j x ∂P = |Real.log (ε ^ 2)| := by
  rw [integral_tiltedSum hU_indep hU_meas hγ (nuOpt_lt_one hd hγ hε) hU_pmf,
    rpow_omega_one_sub_nuOpt hd hγ hε]
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hlog := abs_log_omega_pos hγ
  have hl := abs_log_sq_pos hε
  rw [cOmega_def]
  have hden : (d : ℝ) + |Real.log (omega γ)|⁻¹ * |Real.log (ε ^ 2)| ≠ 0 := by positivity
  field_simp [hdR, hlog.ne', hl.ne', hden]
  ring

/-- Variance of a finite sum of independent tilted variables. -/
theorem variance_tiltedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ ν k) :
    variance (fun x ↦ ∑ j : Fin d, U j x) P =
      (d : ℝ) * |Real.log (omega γ)| ^ 2 * (omega γ) ^ (1 - ν) /
        (1 - (omega γ) ^ (1 - ν)) ^ 2 := by
  have hS := hasLaw_sum_of_tiltedPMF hU_indep hU_meas hγ hν hU_pmf
  have hpR : (0 : ℝ) < (tiltedSuccessProb γ ν : ℝ) :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr (tiltedSuccessProb_ne_zero hγ hν))
  rw [hS.variance_eq,
    variance_map aemeasurable_id
      (by fun_prop : Measurable fun y : ℝ ↦ y * |Real.log (omega γ)|).aemeasurable,
    Function.id_comp, variance_mul_const]
  change variance id _ * _ = _
  rw [TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure
      (Nat.cast_nonneg d) hpR (tiltedSuccessProb γ ν).2.2,
    coe_tiltedSuccessProb hγ hν, tiltedSuccessProbVal_def, sub_sub_cancel]
  ring

/-- At the optimal tilting parameter `ν_{d, ε}`, the tilted sum has variance
`|ln ω| (1 + c_ω |ln ε²| / d) |ln ε²|`. -/
theorem variance_tiltedSum_nuOpt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 0 < d) {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} =
        tiltedAtomPMF γ (nuOpt d γ ε) k) :
    variance (fun x ↦ ∑ j : Fin d, U j x) P =
      |Real.log (omega γ)| * (1 + cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)) *
        |Real.log (ε ^ 2)| := by
  rw [variance_tiltedSum hU_indep hU_meas hγ (nuOpt_lt_one hd hγ hε) hU_pmf,
    rpow_omega_one_sub_nuOpt hd hγ hε]
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hlog := abs_log_omega_pos hγ
  have hl := abs_log_sq_pos hε
  rw [cOmega_def]
  have hden : (d : ℝ) + |Real.log (omega γ)|⁻¹ * |Real.log (ε ^ 2)| ≠ 0 := by positivity
  field_simp [hdR, hlog.ne', hl.ne', hden]
  ring

/-- Characteristic function of a finite sum of independent tilted variables. -/
theorem charFun_tiltedSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} = tiltedAtomPMF γ ν k)
    (t : ℝ) :
    charFun (P.map (fun x ↦ ∑ j : Fin d, U j x)) t =
      ((1 - (((omega γ) ^ (1 - ν) : ℝ) : ℂ)) /
        (1 - (((omega γ) ^ (1 - ν) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * |Real.log (omega γ)|))) ^ d := by
  have hS := hasLaw_sum_of_tiltedPMF hU_indep hU_meas hγ hν hU_pmf
  have hpR : (0 : ℝ) < (tiltedSuccessProb γ ν : ℝ) :=
    unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr (tiltedSuccessProb_ne_zero hγ hν))
  have hmul_eq : (fun y : ℝ ↦ y * |Real.log (omega γ)|) = (|Real.log (omega γ)| * ·) := by
    funext y
    ring
  rw [hS.map_eq, hmul_eq, charFun_map_mul,
    TauCeti.Probability.charFun_map_cast_negativeBinomialMeasure (Nat.cast_nonneg d)
      hpR (tiltedSuccessProb γ ν).2.2 (|Real.log (omega γ)| * t)]
  have hcpow : (((d : ℝ) : ℂ)) = (d : ℂ) := by norm_cast
  rw [hcpow, Complex.cpow_natCast, coe_tiltedSuccessProb hγ hν, tiltedSuccessProbVal_def]
  have harg : Complex.I * ((|Real.log (omega γ)| * t : ℝ) : ℂ) =
      Complex.I * (t : ℂ) * |Real.log (omega γ)| := by
    push_cast
    ring
  rw [harg]
  push_cast
  ring_nf

/-- Characteristic function of a finite sum of independent tilted variables at the optimal
tilting parameter `ν_{d, ε}`. -/
theorem charFun_tiltedSum_nuOpt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 0 < d) {U : Fin d → Ω → ℝ} (hU_indep : iIndepFun U P)
    (hU_meas : ∀ j, Measurable (U j)) {γ ε : ℝ} (hγ : 0 < γ) (hε : ε ∈ Ioo 0 1)
    (hU_pmf : ∀ (j : Fin d) (k : ℕ),
      P.real {x | U j x = (k : ℝ) * |Real.log (omega γ)|} =
        tiltedAtomPMF γ (nuOpt d γ ε) k)
    (t : ℝ) :
    charFun (P.map (fun x ↦ ∑ j : Fin d, U j x)) t =
      ((1 : ℂ) - ((cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * (t : ℂ) * |Real.log (omega γ)|) - 1)) ^ (-(d : ℤ)) := by
  rw [charFun_tiltedSum hU_indep hU_meas hγ (nuOpt_lt_one hd hγ hε) hU_pmf t,
    rpow_omega_one_sub_nuOpt hd hγ hε, zpow_neg, zpow_natCast, ← inv_pow]
  congr 1
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hc := cOmega_pos hγ
  have hl := abs_log_sq_pos hε
  let r : ℝ := cOmega γ * |Real.log (ε ^ 2)| / (d : ℝ)
  have hr_eq : cOmega γ * |Real.log (ε ^ 2)| / ((d : ℝ) + cOmega γ * |Real.log (ε ^ 2)|) =
      r / (1 + r) := by
    dsimp only [r]
    field_simp
  rw [hr_eq]
  have h1r_pos : (0 : ℝ) < 1 + r := by positivity
  have h1rC : (1 : ℂ) + (r : ℂ) ≠ 0 := by exact_mod_cast h1r_pos.ne'
  push_cast
  have hnum : (1 : ℂ) - (r : ℂ) / (1 + (r : ℂ)) = (1 + (r : ℂ))⁻¹ := by
    field_simp [h1rC]
    ring
  have hden : (1 : ℂ) - (r : ℂ) / (1 + (r : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * |Real.log (omega γ)|) =
      ((1 : ℂ) - (r : ℂ) * (Complex.exp (Complex.I * (t : ℂ) * |Real.log (omega γ)|) - 1)) /
        (1 + (r : ℂ)) := by
    field_simp [h1rC]
    ring
  rw [hnum, hden, ← one_div, div_div_div_cancel_right₀ h1rC, one_div]
  dsimp only [r]
  push_cast
  rfl

/-! ### Canonical Infinite Product Probability Space Witness -/

/-- The canonical infinite product probability space `(ℕ → ℕ, ⨂ geometricMeasure p)`. -/
noncomputable def geomInfSpace (p : unitInterval) : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ ↦ geometricMeasure p

/-- Defining equation for `geomInfSpace`. -/
lemma geomInfSpace_def (p : unitInterval) :
    geomInfSpace p = Measure.infinitePi fun _ ↦ geometricMeasure p :=
  geomInfSpace.eq_1 p

/-- `geomInfSpace p` is a probability measure. -/
instance isProbabilityMeasure_geomInfSpace (p : unitInterval) :
    IsProbabilityMeasure (geomInfSpace p) := by
  rw [geomInfSpace_def]
  infer_instance

/-- The `j`-th canonical scaled geometric coordinate `(ω j : ℝ) * |ln ω|` on `ℕ → ℕ`. -/
noncomputable def canonicalGeomRV (_p : unitInterval) (γ : ℝ) (j : ℕ) (ω : ℕ → ℕ) : ℝ :=
  (ω j : ℝ) * |Real.log (omega γ)|

/-- Defining equation for `canonicalGeomRV`. -/
lemma canonicalGeomRV_def (p : unitInterval) (γ : ℝ) (j : ℕ) (ω : ℕ → ℕ) :
    canonicalGeomRV p γ j ω = (ω j : ℝ) * |Real.log (omega γ)| :=
  canonicalGeomRV.eq_1 p γ j ω

/-- Each coordinate `canonicalGeomRV p γ j` is measurable. -/
theorem measurable_canonicalGeomRV (p : unitInterval) (γ : ℝ) (j : ℕ) :
    Measurable (canonicalGeomRV p γ j) := by
  have hfun : canonicalGeomRV p γ j =
      fun ω : ℕ → ℕ ↦ ((ω j : ℝ) * |Real.log (omega γ)|) := by
    funext ω
    exact canonicalGeomRV_def p γ j ω
  rw [hfun]
  exact (Measurable.of_discrete.comp (measurable_pi_apply j)).mul_const _

/-- The sequence `canonicalGeomRV p γ` is mutually independent under `geomInfSpace p`. -/
theorem iIndepFun_canonicalGeomRV (p : unitInterval) (γ : ℝ) :
    iIndepFun (canonicalGeomRV p γ) (geomInfSpace p) := by
  rw [geomInfSpace_def]
  have hfun : canonicalGeomRV p γ =
      fun j (ω : ℕ → ℕ) ↦ ((ω j : ℝ) * |Real.log (omega γ)|) := by
    funext j ω
    exact canonicalGeomRV_def p γ j ω
  rw [hfun]
  exact iIndepFun_infinitePi (X := fun (_ : ℕ) (k : ℕ) ↦ (k : ℝ) * |Real.log (omega γ)|)
    fun _ ↦ Measurable.of_discrete

/-- Any finite prefix `Fin d` of `canonicalGeomRV p γ` is mutually independent under
`geomInfSpace p`. -/
theorem iIndepFun_canonicalGeomRV_fin (p : unitInterval) (γ : ℝ) (d : ℕ) :
    iIndepFun (fun j : Fin d ↦ canonicalGeomRV p γ j) (geomInfSpace p) :=
  (iIndepFun_canonicalGeomRV p γ).precomp Fin.val_injective

/-- Each coordinate `canonicalGeomRV p γ j` has the scaled geometric law under `geomInfSpace p`. -/
theorem hasLaw_canonicalGeomRV (p : unitInterval) (γ : ℝ) (j : ℕ) :
    HasLaw (canonicalGeomRV p γ j)
      ((geometricMeasure p).map (fun k : ℕ ↦ (k : ℝ) * |Real.log (omega γ)|))
      (geomInfSpace p) where
  aemeasurable := (measurable_canonicalGeomRV p γ j).aemeasurable
  map_eq := by
    have hfun : canonicalGeomRV p γ j =
        (fun k : ℕ ↦ (k : ℝ) * |Real.log (omega γ)|) ∘ (fun ω : ℕ → ℕ ↦ ω j) := by
      funext ω
      exact canonicalGeomRV_def p γ j ω
    rw [geomInfSpace_def, hfun,
      ← Measure.map_map (f := fun ω : ℕ → ℕ ↦ ω j)
        (g := fun k : ℕ ↦ (k : ℝ) * |Real.log (omega γ)|)
        Measurable.of_discrete (measurable_pi_apply j),
      Measure.infinitePi_map_eval]

/-- Singleton probability of `canonicalGeomRV p γ j` under `geomInfSpace p` for `p ≠ 0` and
`γ > 0`. -/
theorem geomInfSpace_real_canonicalGeomRV_eq {p : unitInterval} (hp : p ≠ 0) {γ : ℝ} (hγ : 0 < γ)
    (j k : ℕ) :
    (geomInfSpace p).real {ω | canonicalGeomRV p γ j ω = (k : ℝ) * |Real.log (omega γ)|} =
      (p : ℝ) * (1 - (p : ℝ)) ^ k := by
  have hc : |Real.log (omega γ)| ≠ 0 := (abs_log_omega_pos hγ).ne'
  have hset : {x : ℝ | x = (k : ℝ) * |Real.log (omega γ)|} = {(k : ℝ) * |Real.log (omega γ)|} := by
    ext x
    simp
  have hsing : MeasurableSet {(k : ℝ) * |Real.log (omega γ)|} := measurableSet_singleton _
  rw [(hasLaw_canonicalGeomRV p γ j).measureReal_eq
      (p := fun y ↦ y = (k : ℝ) * |Real.log (omega γ)|) (by rw [hset]; exact hsing), hset,
    map_measureReal_apply Measurable.of_discrete hsing]
  have hpre : (fun n : ℕ ↦ (n : ℝ) * |Real.log (omega γ)|) ⁻¹'
      {(k : ℝ) * |Real.log (omega γ)|} = {k} := by
    ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mul_eq_mul_right_iff, Nat.cast_inj]
    exact or_iff_left hc
  rw [hpre, geometricMeasure_real_singleton hp k]
  ring

/-- The canonical sequence at `p = geomSuccessProb γ` satisfies the un-tilted geometric PMF
hypothesis. -/
theorem geomInfSpace_real_canonicalGeomRV_geomPMF {γ : ℝ} (hγ : 0 < γ) (j k : ℕ) :
    (geomInfSpace (geomSuccessProb γ)).real
        {ω | canonicalGeomRV (geomSuccessProb γ) γ j ω = (k : ℝ) * |Real.log (omega γ)|} =
      (1 - omega γ) * omega γ ^ k := by
  rw [geomInfSpace_real_canonicalGeomRV_eq (geomSuccessProb_ne_zero γ) hγ j k,
    coe_geomSuccessProb, sub_sub_cancel]

/-- The canonical sequence at `p = tiltedSuccessProb γ ν` satisfies the tilted PMF hypothesis for
`γ > 0` and `ν < 1`. -/
theorem geomInfSpace_real_canonicalGeomRV_tiltedPMF {γ ν : ℝ} (hγ : 0 < γ) (hν : ν < 1)
    (j k : ℕ) :
    (geomInfSpace (tiltedSuccessProb γ ν)).real
        {ω | canonicalGeomRV (tiltedSuccessProb γ ν) γ j ω =
          (k : ℝ) * |Real.log (omega γ)|} =
      tiltedAtomPMF γ ν k := by
  rw [geomInfSpace_real_canonicalGeomRV_eq (tiltedSuccessProb_ne_zero hγ hν) hγ j k,
    coe_tiltedSuccessProb hγ hν, ← tiltedAtomPMF_eq hγ hν k]

end Papers.arxiv_2306_14239
