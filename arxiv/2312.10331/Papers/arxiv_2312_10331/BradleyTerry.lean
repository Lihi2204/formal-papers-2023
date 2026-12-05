module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David J. Aldous, F. Thomas Bruss, "Gambling under unknown probabilities as a proxy for real
world decisions under uncertainty", arXiv:2312.10331, https://arxiv.org/abs/2312.10331.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Bradley-Terry Games under Unknown Skills

This module formalizes Section 4 (`\label{sec:skill}`) of Aldous and Bruss,
*Gambling under unknown probabilities as a proxy for real world decisions under uncertainty*
(`arXiv:2312.10331`).

In a two-player Bradley-Terry game at even odds, player `A` of skill `xA` defeats player `B` of
skill `xB` with logistic probability `L(xA - xB) = exp (xA - xB) / (1 + exp (xA - xB))`. If both
players know their true skills, no bet occurs. Under additive perception errors
`ξAA, ξAB, ξBA, ξBB`, a bet occurs if and only if
`ξBB - ξBA > xA - xB > ξAB - ξAA`. When `ξAA - ξAB = σA * ζA` and `ξBB - ξBA = σB * ζB` with
independent standardized symmetric errors `ζA, ζB`, the expected gain to player `A` at fixed skill
difference `u = xA - xB` is `P(σA ζA < u) P(u < σB ζB) (2 L(u) - 1)` (Eq. `\label{xiAB}`),
and integrating over `u ∈ ℝ` gives the rate of gain `bradleyTerryGainRate μ σA σB`
(Eq. `\label{xiAB2}`).

By folding the integral onto `(0, ∞)` using negation invariance of `μ`, we show that
`bradleyTerryGainRate μ σA σB = ∫_{u > 0} (μ(u < σB z) - μ(u < σA z)) (2 L(u) - 1) du`. This
yields antisymmetry, strict positivity whenever `0 ≤ σA < σB` and `μ (Ioi 0) ≠ 0`, the quadratic
upper bound `(1 / 8) (σB² - σA²) Var(μ)`, and the exact small-noise quadratic limit
`bradleyTerryGainRate μ (ε σA) (ε σB) / ε² → (1 / 8) (σB² - σA²) Var(μ)` as `ε → 0⁺`.

## Main declarations

* `Papers.«arxiv-2312.10331».bradleyTerryWinProb` — logistic win probability
  `L(u) = exp u / (1 + exp u)` (Eq. `\label{B-T2}`).
* `Papers.«arxiv-2312.10331».bradleyTerryWinProb_eq_sigmoid` and
  `Papers.«arxiv-2312.10331».two_mul_bradleyTerryWinProb_sub_one_eq_tanh` —
  identities `L(u) = Real.sigmoid u` and `2 L(u) - 1 = Real.tanh (u / 2)`.
* `Papers.«arxiv-2312.10331».no_bet_of_known_skills` — no mutually agreeable bet
  when skills are known.
* `Papers.«arxiv-2312.10331».willing_to_bet_iff` — willingness equivalence for
  additive perception errors.
* `Papers.«arxiv-2312.10331».expected_gain_fixed_skill_diff` — expected gain to `A`
  at fixed skill difference `xA - xB` (Eq. `\label{xiAB}`).
* `Papers.«arxiv-2312.10331».bradleyTerryGainRate` — integrated rate of gain over
  `u ∈ ℝ` (Eq. `\label{xiAB2}`).
* `Papers.«arxiv-2312.10331».bradleyTerryGainRate_eq_integral_Ioi` — exact folded
  integral identity on `(0, ∞)`.
* `Papers.«arxiv-2312.10331».bradleyTerryGainRate_swap` and
  `Papers.«arxiv-2312.10331».bradleyTerryGainRate_self` — antisymmetry and vanishing
  at equal noise scales.
* `Papers.«arxiv-2312.10331».bradleyTerryGainRate_pos` — strict positivity whenever
  `0 ≤ σA < σB` and `μ (Set.Ioi 0) ≠ 0`.
* `Papers.«arxiv-2312.10331».bradleyTerryGainRate_le_variance` and
  `Papers.«arxiv-2312.10331».tendsto_bradleyTerryGainRate_div_sq` — error-squared
  upper bound and small-noise quadratic limit `(1 / 8) (σB² - σA²) Var(μ)`.

## Source correspondence

* Section 4 (`\label{sec:skill}`), Eqs. `\label{B-T1}`–`\label{B-T2}` (lines 477–486):
  `bradleyTerryWinProb`, `bradleyTerryWinProb_eq_sigmoid`,
  `two_mul_bradleyTerryWinProb_sub_one_eq_tanh`, `odd_two_mul_bradleyTerryWinProb_sub_one`,
  `bradleyTerryWinProb_strictMono`, `bradleyTerryWinProb_pos`, `bradleyTerryWinProb_lt_one`.
* Section 4, lines 490–492: `no_bet_of_known_skills`.
* Section 4, lines 502–504: `willing_to_bet_iff`.
* Section 4, Eq. `\label{xiAB}` (lines 505–514): `expected_gain_fixed_skill_diff`.
* Section 4, Eq. `\label{xiAB2}` and lines 515–529: `bradleyTerryGainRate`,
  `bradleyTerryGainRate_eq_integral_Ioi`, `bradleyTerryGainRate_swap`,
  `bradleyTerryGainRate_self`, `bradleyTerryGainRate_pos`, `bradleyTerryGainRate_le_variance`,
  `tendsto_bradleyTerryGainRate_div_sq`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_10331

/-! ### Logistic win probability -/

/-- The Bradley-Terry logistic win probability `L(u) = exp u / (1 + exp u)` as a function of
skill difference `u = xA - xB` (Eq. `\label{B-T2}`). -/
noncomputable def bradleyTerryWinProb (u : ℝ) : ℝ :=
  Real.exp u / (1 + Real.exp u)

lemma bradleyTerryWinProb_def (u : ℝ) :
    bradleyTerryWinProb u = Real.exp u / (1 + Real.exp u) := rfl

/-- The Bradley-Terry win probability coincides with Mathlib's `Real.sigmoid`. -/
theorem bradleyTerryWinProb_eq_sigmoid (u : ℝ) :
    bradleyTerryWinProb u = Real.sigmoid u := by
  rw [bradleyTerryWinProb, Real.sigmoid_def, Real.exp_neg]
  have hexp : 0 < Real.exp u := Real.exp_pos u
  field_simp [hexp.ne']
  ring

@[simp]
lemma bradleyTerryWinProb_zero : bradleyTerryWinProb 0 = 1 / 2 := by
  rw [bradleyTerryWinProb_eq_sigmoid, Real.sigmoid_zero, one_div]

/-- Positivity of the Bradley-Terry win probability. -/
theorem bradleyTerryWinProb_pos (u : ℝ) : 0 < bradleyTerryWinProb u := by
  rw [bradleyTerryWinProb_eq_sigmoid]
  exact Real.sigmoid_pos u

/-- Strict upper bound `L(u) < 1`. -/
theorem bradleyTerryWinProb_lt_one (u : ℝ) : bradleyTerryWinProb u < 1 := by
  rw [bradleyTerryWinProb_eq_sigmoid]
  exact Real.sigmoid_lt_one u

/-- Reflection symmetry `L(-u) = 1 - L(u)`. -/
theorem bradleyTerryWinProb_neg (u : ℝ) :
    bradleyTerryWinProb (-u) = 1 - bradleyTerryWinProb u := by
  simp only [bradleyTerryWinProb_eq_sigmoid, Real.sigmoid_neg]

/-- Strict monotonicity of the Bradley-Terry win probability. -/
theorem bradleyTerryWinProb_strictMono : StrictMono bradleyTerryWinProb := by
  intro a b hab
  simp only [bradleyTerryWinProb_eq_sigmoid]
  exact Real.sigmoid_strictMono hab

@[fun_prop]
lemma continuous_bradleyTerryWinProb : Continuous bradleyTerryWinProb := by
  have h : bradleyTerryWinProb = Real.sigmoid := funext bradleyTerryWinProb_eq_sigmoid
  rw [h]
  exact continuous_sigmoid

/-- The expected payoff `2 L(u) - 1` of an even-odds unit bet equals `Real.tanh (u / 2)`. -/
theorem two_mul_bradleyTerryWinProb_sub_one_eq_tanh (u : ℝ) :
    2 * bradleyTerryWinProb u - 1 = Real.tanh (u / 2) := by
  rw [bradleyTerryWinProb, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h2 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden1 : 0 < 1 + Real.exp u := by positivity
  have hden2 : 0 < Real.exp (u / 2) + Real.exp (-(u / 2)) := by positivity
  have hden3 : (Real.exp (u / 2) + Real.exp (-(u / 2))) / 2 ≠ 0 := by positivity
  field_simp [hden1.ne', hden2.ne', hden3]
  calc (2 * Real.exp u - (1 + Real.exp u)) * (Real.exp (u / 2) + Real.exp (-(u / 2)))
      = (Real.exp u - 1) * (Real.exp (u / 2) + Real.exp (-(u / 2))) := by ring
    _ = (Real.exp (u / 2) * Real.exp (u / 2) - Real.exp (u / 2) * Real.exp (-(u / 2))) *
          (Real.exp (u / 2) + Real.exp (-(u / 2))) := by rw [h1, h2]
    _ = (Real.exp (u / 2) - Real.exp (-(u / 2))) *
          (Real.exp (u / 2) * Real.exp (u / 2) + Real.exp (u / 2) * Real.exp (-(u / 2))) := by
        ring
    _ = (1 + Real.exp u) * (Real.exp (u / 2) - Real.exp (-(u / 2))) := by
        rw [h1, h2]
        ring

/-- Oddness of the even-odds expected payoff `u ↦ 2 L(u) - 1`. -/
theorem odd_two_mul_bradleyTerryWinProb_sub_one :
    Function.Odd (fun u : ℝ ↦ 2 * bradleyTerryWinProb u - 1) := by
  intro u
  dsimp only
  rw [bradleyTerryWinProb_neg]
  ring

/-- On `u ≥ 0`, the payoff `2 L(u) - 1` is nonnegative. -/
lemma two_mul_bradleyTerryWinProb_sub_one_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ 2 * bradleyTerryWinProb u - 1 := by
  have h : bradleyTerryWinProb 0 ≤ bradleyTerryWinProb u :=
    bradleyTerryWinProb_strictMono.monotone hu
  rw [bradleyTerryWinProb_zero] at h
  linarith

/-- On `u > 0`, the payoff `2 L(u) - 1` is strictly positive. -/
lemma two_mul_bradleyTerryWinProb_sub_one_pos {u : ℝ} (hu : 0 < u) :
    0 < 2 * bradleyTerryWinProb u - 1 := by
  have h : bradleyTerryWinProb 0 < bradleyTerryWinProb u := bradleyTerryWinProb_strictMono hu
  rw [bradleyTerryWinProb_zero] at h
  linarith

/-- Uniform bound `|2 L(u) - 1| ≤ 1` for all `u ∈ ℝ`. -/
lemma abs_two_mul_bradleyTerryWinProb_sub_one_le_one (u : ℝ) :
    |2 * bradleyTerryWinProb u - 1| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [bradleyTerryWinProb_pos u, bradleyTerryWinProb_lt_one u]

/-- Linear upper bound `2 L(u) - 1 ≤ u / 2` for `u ≥ 0` (i.e. `tanh(u / 2) ≤ u / 2`). -/
theorem two_mul_bradleyTerryWinProb_sub_one_le_half {u : ℝ} (hu : 0 ≤ u) :
    2 * bradleyTerryWinProb u - 1 ≤ u / 2 := by
  set g : ℝ → ℝ := fun t ↦ t / 2 - (2 * bradleyTerryWinProb t - 1)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t : ℝ,
      HasDerivAt g (1 / 2 - 2 * (Real.sigmoid t * (1 - Real.sigmoid t))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * bradleyTerryWinProb s - 1)
        (2 * (Real.sigmoid t * (1 - Real.sigmoid t))) t := by
      have hsig : HasDerivAt (fun s : ℝ ↦ 2 * Real.sigmoid s - 1)
          (2 * (Real.sigmoid t * (1 - Real.sigmoid t))) t :=
        ((Real.hasDerivAt_sigmoid t).const_mul 2).sub_const 1
      have hfun : (fun s : ℝ ↦ 2 * bradleyTerryWinProb s - 1) =
          (fun s : ℝ ↦ 2 * Real.sigmoid s - 1) := by
        ext s
        rw [bradleyTerryWinProb_eq_sigmoid]
      rwa [hfun]
    exact h1.sub h2
  have hmono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
    rw [(hderiv t).deriv]
    nlinarith [sq_nonneg (Real.sigmoid t - 1 / 2)]
  have hle : g 0 ≤ g u := hmono hu
  rw [hg0] at hle
  simp only [g] at hle
  linarith

/-- Derivative at `0`: `(2 L(u) - 1) / u → 1 / 2` as `u → 0`. -/
private lemma tendsto_two_mul_bradleyTerryWinProb_sub_one_div :
    Tendsto (fun u : ℝ ↦ (2 * bradleyTerryWinProb u - 1) / u) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hderiv : HasDerivAt (fun s : ℝ ↦ 2 * bradleyTerryWinProb s - 1) (1 / 2) 0 := by
    have hsig : HasDerivAt (fun s : ℝ ↦ 2 * Real.sigmoid s - 1)
        (2 * (Real.sigmoid 0 * (1 - Real.sigmoid 0))) 0 :=
      ((Real.hasDerivAt_sigmoid 0).const_mul 2).sub_const 1
    have hfun : (fun s : ℝ ↦ 2 * bradleyTerryWinProb s - 1) =
        (fun s : ℝ ↦ 2 * Real.sigmoid s - 1) := by
      ext s
      rw [bradleyTerryWinProb_eq_sigmoid]
    rw [hfun]
    convert hsig using 1
    norm_num [Real.sigmoid_zero]
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
  simp [slope_def_field, bradleyTerryWinProb_zero]

/-! ### Known-skill no-betting and willingness equivalence -/

/-- Under known skills, two players never mutually agree to bet at even odds (lines 490–492). -/
theorem no_bet_of_known_skills (xA xB : ℝ) : ¬ (xA > xB ∧ xB > xA) := by
  intro ⟨h1, h2⟩
  linarith

/-- Willingness equivalence under additive perception errors (lines 502–504): both players
perceive themselves as strictly more skilled if and only if
`ξBB - ξBA > xA - xB ∧ xA - xB > ξAB - ξAA`. -/
theorem willing_to_bet_iff (xA xB ξAA ξAB ξBA ξBB : ℝ) :
    (xA + ξAA > xB + ξAB ∧ xB + ξBB > xA + ξBA) ↔
      (ξBB - ξBA > xA - xB ∧ xA - xB > ξAB - ξAA) := by
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ### Expected gain at fixed skill difference -/

/-- Expected gain to player `A` at fixed skill difference `u = xA - xB` (Eq. `\label{xiAB}`):
when `ξAA - ξAB = σA * ζA` and `ξBB - ξBA = σB * ζB` with `ζA ⟂ᵢ[P] ζB` and negation-invariant
law `(P.map ζA).IsNegInvariant`, the expected gain equals
`P(σA ζA < xA - xB) P(xA - xB < σB ζB) (2 L(xA - xB) - 1)`. -/
theorem expected_gain_fixed_skill_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {xA xB σA σB : ℝ} {ξAA ξAB ξBA ξBB ζA ζB : Ω → ℝ}
    (hA_eq : ∀ ω, ξAA ω - ξAB ω = σA * ζA ω)
    (hB_eq : ∀ ω, ξBB ω - ξBA ω = σB * ζB ω)
    (hζA_meas : Measurable ζA) (hζB_meas : Measurable ζB)
    (hindep : IndepFun ζA ζB P)
    (hsym : (P.map ζA).IsNegInvariant) :
    P[fun ω ↦ Set.indicator
        {ω | xA + ξAA ω > xB + ξAB ω ∧ xB + ξBB ω > xA + ξBA ω}
        (fun _ ↦ 2 * bradleyTerryWinProb (xA - xB) - 1) ω] =
      P.real {ω | σA * ζA ω < xA - xB} * P.real {ω | xA - xB < σB * ζB ω} *
        (2 * bradleyTerryWinProb (xA - xB) - 1) := by
  set u : ℝ := xA - xB
  set sA : Set ℝ := {z | -(σA * z) < u}
  set sB : Set ℝ := {z | u < σB * z}
  have hsA : MeasurableSet sA :=
    measurableSet_lt (measurable_const.mul measurable_id).neg measurable_const
  have hsB : MeasurableSet sB :=
    measurableSet_lt measurable_const (measurable_const.mul measurable_id)
  have hEvent : {ω | xA + ξAA ω > xB + ξAB ω ∧ xB + ξBB ω > xA + ξBA ω} =
      ζA ⁻¹' sA ∩ ζB ⁻¹' sB := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, sA, sB, u]
    rw [willing_to_bet_iff]
    have h1 : ξAB ω - ξAA ω = -(σA * ζA ω) := by linarith [hA_eq ω]
    rw [h1, hB_eq ω, and_comm]
  have hEvent_meas : MeasurableSet (ζA ⁻¹' sA ∩ ζB ⁻¹' sB) :=
    (hζA_meas hsA).inter (hζB_meas hsB)
  rw [hEvent, integral_indicator_const _ hEvent_meas, smul_eq_mul]
  have hmul : P (ζA ⁻¹' sA ∩ ζB ⁻¹' sB) = P (ζA ⁻¹' sA) * P (ζB ⁻¹' sB) :=
    hindep.measure_inter_preimage_eq_mul sA sB hsA hsB
  have hmul_real : P.real (ζA ⁻¹' sA ∩ ζB ⁻¹' sB) =
      P.real (ζA ⁻¹' sA) * P.real (ζB ⁻¹' sB) := by
    rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  have hsymA : P.real (ζA ⁻¹' sA) = P.real {ω | σA * ζA ω < u} := by
    set sA' : Set ℝ := {z | σA * z < u}
    have hsA' : MeasurableSet sA' :=
      measurableSet_lt (measurable_const.mul measurable_id) measurable_const
    have hpre : Neg.neg ⁻¹' sA' = sA := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, sA, sA', mul_neg]
    have hmap1 : P.real (ζA ⁻¹' sA) = (P.map ζA).real sA :=
      (map_measureReal_apply hζA_meas hsA).symm
    have hmap2 : P.real {ω | σA * ζA ω < u} = (P.map ζA).real sA' := by
      change P.real (ζA ⁻¹' sA') = (P.map ζA).real sA'
      exact (map_measureReal_apply hζA_meas hsA').symm
    rw [hmap1, hmap2, ← hpre, measureReal_def, ← Measure.map_apply measurable_neg hsA']
    change ((P.map ζA).neg sA').toReal = (P.map ζA).real sA'
    rw [hsym.neg_eq_self, ← measureReal_def]
  rw [hmul_real, hsymA]
  rfl

/-! ### Integrated gain rate and folded representation -/

/-- The integrated rate of gain to player `A` over skill differences `u ∈ ℝ` for a common
standardized error distribution `μ` and noise scales `σA, σB` (Eq. `\label{xiAB2}`). -/
noncomputable def bradleyTerryGainRate (μ : Measure ℝ) (σA σB : ℝ) : ℝ :=
  ∫ u : ℝ, μ.real {z | σA * z < u} * μ.real {z | u < σB * z} *
    (2 * bradleyTerryWinProb u - 1)

lemma bradleyTerryGainRate_def (μ : Measure ℝ) (σA σB : ℝ) :
    bradleyTerryGainRate μ σA σB =
      ∫ u : ℝ, μ.real {z | σA * z < u} * μ.real {z | u < σB * z} *
        (2 * bradleyTerryWinProb u - 1) := rfl

/-- Measurability of `u ↦ μ.real {z | σ * z < u}` for a finite measure `μ` and any `σ : ℝ`. -/
private lemma measurable_measureReal_lt (μ : Measure ℝ) [IsFiniteMeasure μ] (σ : ℝ) :
    Measurable (fun u : ℝ ↦ μ.real {z | σ * z < u}) := by
  have hmono : Monotone (fun u : ℝ ↦ μ.real {z | σ * z < u}) := fun a b hab ↦
    measureReal_mono fun z hz ↦ lt_of_lt_of_le hz hab
  exact hmono.measurable

/-- Measurability of `u ↦ μ.real {z | u < σ * z}` for a finite measure `μ` and any `σ : ℝ`. -/
private lemma measurable_measureReal_gt (μ : Measure ℝ) [IsFiniteMeasure μ] (σ : ℝ) :
    Measurable (fun u : ℝ ↦ μ.real {z | u < σ * z}) := by
  have hanti : Antitone (fun u : ℝ ↦ μ.real {z | u < σ * z}) := fun a b hab ↦
    measureReal_mono fun z hz ↦ lt_of_le_of_lt hab hz
  exact hanti.measurable

/-- Monotonicity of upper-tail sets in the nonnegative scale parameter `σA ≤ σB` at `u > 0`. -/
private lemma tail_subset_of_le {u σA σB : ℝ} (hu : 0 < u) (hσA : 0 ≤ σA) (hAB : σA ≤ σB) :
    {z : ℝ | u < σA * z} ⊆ {z : ℝ | u < σB * z} := by
  intro z hz
  change u < σA * z at hz
  change u < σB * z
  have hz_pos : 0 < z := by
    by_contra hle
    have hmul : σA * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hσA (not_lt.mp hle)
    linarith
  exact lt_of_lt_of_le hz (mul_le_mul_of_nonneg_right hAB hz_pos.le)

/-- For a probability measure `μ` with finite first moment and any `σ : ℝ`, the upper-tail
function `u ↦ μ.real {z | u < σ * z}` is integrable on `(0, ∞)`. -/
private lemma integrableOn_tail_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ1 : Integrable id μ) (σ : ℝ) :
    IntegrableOn (fun u : ℝ ↦ μ.real {z | u < σ * z}) (Set.Ioi 0) volume := by
  have hf_int : Integrable (fun z : ℝ ↦ max 0 (σ * z)) μ :=
    (integrable_const (0 : ℝ)).sup (hμ1.const_mul σ)
  have hf_nn : 0 ≤ᵐ[μ] (fun z : ℝ ↦ max 0 (σ * z)) := ae_of_all _ fun z ↦ le_max_left _ _
  have hcake := lintegral_eq_lintegral_meas_lt μ hf_nn hf_int.aemeasurable
  have hlhs_lt : ∫⁻ z, ENNReal.ofReal (max 0 (σ * z)) ∂μ < ∞ := hf_int.lintegral_lt_top
  have hrhs_lt : ∫⁻ u in Set.Ioi (0 : ℝ), μ {z | u < max 0 (σ * z)} < ∞ := hcake ▸ hlhs_lt
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ μ.real {z | u < σ * z})
      (volume.restrict (Set.Ioi 0)) :=
    (measurable_measureReal_gt μ σ).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : (fun u : ℝ ↦ ‖μ.real {z | u < σ * z}‖ₑ) =ᵐ[volume.restrict (Set.Ioi 0)]
      (fun u : ℝ ↦ μ {z | u < max 0 (σ * z)}) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hset : {z : ℝ | u < σ * z} = {z : ℝ | u < max 0 (σ * z)} := by
      ext z
      simp only [Set.mem_ofPred_eq, lt_max_iff, not_lt.mpr hu.le, false_or]
    rw [hset, Real.eNorm_eq_ofReal measureReal_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [lintegral_congr_ae hcongr]
  exact hrhs_lt

/-- For a negation-invariant probability measure `μ` with finite first moment and any `σ : ℝ`,
`u ↦ μ.real {z | σ * z < u}` is integrable on `(-∞, 0)`. -/
private lemma integrableOn_lowerTail_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (hμ1 : Integrable id μ) (σ : ℝ) :
    IntegrableOn (fun u : ℝ ↦ μ.real {z | σ * z < u}) (Set.Iio 0) volume := by
  have htail := integrableOn_tail_Ioi μ hμ1 σ
  have hcomp : IntegrableOn (fun u : ℝ ↦ μ.real {z | -u < σ * z}) (Set.Iio 0) volume := by
    have h1 := htail.comp_neg
    simpa [Set.neg_Ioi] using h1
  refine hcomp.congr_fun (fun u _ ↦ ?_) measurableSet_Iio
  change μ.real {z | -u < σ * z} = μ.real {z | σ * z < u}
  have hmeas : MeasurableSet {z : ℝ | σ * z < u} :=
    measurableSet_lt (measurable_const.mul measurable_id) measurable_const
  have hset : Neg.neg ⁻¹' {z : ℝ | σ * z < u} = {z : ℝ | -u < σ * z} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_neg]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [← hset, measureReal_def, ← Measure.map_apply measurable_neg hmeas]
  change (μ.neg {z | σ * z < u}).toReal = μ.real {z | σ * z < u}
  rw [Measure.IsNegInvariant.neg_eq_self, ← measureReal_def]

/-- Integrability of the Bradley-Terry gain-rate integrand on `ℝ` for a symmetric probability
measure with finite first moment and any `σA, σB : ℝ`. -/
theorem integrable_bradleyTerryGainRate_integrand (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (hμ1 : Integrable id μ) (σA σB : ℝ) :
    Integrable
      (fun u : ℝ ↦ μ.real {z | σA * z < u} * μ.real {z | u < σB * z} *
        (2 * bradleyTerryWinProb u - 1)) volume := by
  set f : ℝ → ℝ := fun u ↦ μ.real {z | σA * z < u} * μ.real {z | u < σB * z} *
    (2 * bradleyTerryWinProb u - 1)
  have hf_meas : AEStronglyMeasurable f volume :=
    (((measurable_measureReal_lt μ σA).mul (measurable_measureReal_gt μ σB)).mul
      ((continuous_bradleyTerryWinProb.measurable.const_mul 2).sub
        measurable_const)).aestronglyMeasurable
  have hpos : IntegrableOn f (Set.Ioi 0) volume := by
    refine (integrableOn_tail_Ioi μ hμ1 σB).mono' hf_meas.restrict ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg measureReal_nonneg]
    have hA : μ.real {z | σA * z < u} ≤ 1 := by
      calc μ.real {z | σA * z < u} ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
    have hL := abs_two_mul_bradleyTerryWinProb_sub_one_le_one u
    calc μ.real {z | σA * z < u} * μ.real {z | u < σB * z} * |2 * bradleyTerryWinProb u - 1|
        ≤ 1 * μ.real {z | u < σB * z} * 1 := by gcongr
      _ = μ.real {z | u < σB * z} := by ring
  have hneg : IntegrableOn f (Set.Iio 0) volume := by
    refine (integrableOn_lowerTail_Iio μ hμ1 σA).mono' hf_meas.restrict ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg measureReal_nonneg]
    have hB : μ.real {z | u < σB * z} ≤ 1 := by
      calc μ.real {z | u < σB * z} ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
    have hL := abs_two_mul_bradleyTerryWinProb_sub_one_le_one u
    calc μ.real {z | σA * z < u} * μ.real {z | u < σB * z} * |2 * bradleyTerryWinProb u - 1|
        ≤ μ.real {z | σA * z < u} * 1 * 1 := by gcongr
      _ = μ.real {z | σA * z < u} := by ring
  have hunion : IntegrableOn f (Set.Iio 0 ∪ Set.Ioi 0) volume := hneg.union hpos
  have hae : (Set.univ : Set ℝ) =ᵐ[volume] (Set.Iio (0 : ℝ) ∪ Set.Ioi 0 : Set ℝ) := by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · have hsub : Set.univ \ (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) ⊆ {0} := by
        intro x hx
        simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, true_and,
          not_or, not_lt] at hx
        exact le_antisymm hx.2 hx.1
      exact measure_mono_null hsub (measure_singleton 0)
    · exact measure_mono_null (Set.sdiff_subset_iff.mpr (by simp)) measure_empty
  exact integrableOn_univ.mp (hunion.congr_set_ae hae)

/-- For any probability measure `μ` on `ℝ` and any `σ : ℝ`, for Lebesgue-a.e. `u > 0` we have
`μ.real {z | σ * z < u} = 1 - μ.real {z | u < σ * z}`. -/
private lemma ae_measureReal_lt_eq_one_sub_gt (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ) :
    ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      μ.real {z | σ * z < u} = 1 - μ.real {z | u < σ * z} := by
  have hle_eq : ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)),
      μ {z | u ≤ σ * z} = μ {z | u < σ * z} :=
    meas_le_ae_eq_meas_lt μ (volume.restrict (Set.Ioi (0 : ℝ))) (fun z ↦ σ * z)
  filter_upwards [hle_eq] with u hu
  have hcompl : {z : ℝ | σ * z < u} = {z : ℝ | u ≤ σ * z}ᶜ := by
    ext z
    simp [not_le]
  have hmeas : MeasurableSet {z : ℝ | u ≤ σ * z} :=
    measurableSet_le measurable_const (measurable_const.mul measurable_id)
  rw [hcompl, probReal_compl_eq_one_sub hmeas, measureReal_def, hu, ← measureReal_def]

/-- Exact folded integral identity for the Bradley-Terry gain rate: for any symmetric probability
measure `μ` on `ℝ` with finite first moment and any `σA, σB : ℝ`,
`bradleyTerryGainRate μ σA σB =
  ∫ u in Ioi 0, (μ.real {z | u < σB * z} - μ.real {z | u < σA * z}) * (2 L(u) - 1)`. -/
theorem bradleyTerryGainRate_eq_integral_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (hμ1 : Integrable id μ) (σA σB : ℝ) :
    bradleyTerryGainRate μ σA σB =
      ∫ u in Set.Ioi (0 : ℝ),
        (μ.real {z | u < σB * z} - μ.real {z | u < σA * z}) *
          (2 * bradleyTerryWinProb u - 1) := by
  rw [bradleyTerryGainRate]
  set f : ℝ → ℝ := fun u ↦ μ.real {z | σA * z < u} * μ.real {z | u < σB * z} *
    (2 * bradleyTerryWinProb u - 1)
  have hf : Integrable f volume := integrable_bradleyTerryGainRate_integrand μ hμ1 σA σB
  have hsplit : ∫ u : ℝ, f u = (∫ u in Set.Ioi (0 : ℝ), f u) + ∫ u in Set.Iic (0 : ℝ), f u := by
    have h := integral_add_compl (μ := volume) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hf
    rw [Set.compl_Ioi] at h
    exact h.symm
  have hIic : ∫ u in Set.Iic (0 : ℝ), f u = ∫ u in Set.Ioi (0 : ℝ), f (-u) := by
    have h := _root_.integral_comp_neg_Ioi (c := (0 : ℝ)) (f := f)
    rw [neg_zero] at h
    exact h.symm
  have hf_neg_int : IntegrableOn (fun u : ℝ ↦ f (-u)) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn f (Set.Iio 0) volume := hf.integrableOn
    simpa [Set.neg_Iio] using h1.comp_neg
  rw [hsplit, hIic, ← integral_add hf.integrableOn hf_neg_int]
  refine integral_congr_ae ?_
  filter_upwards [ae_measureReal_lt_eq_one_sub_gt μ σA,
    ae_measureReal_lt_eq_one_sub_gt μ σB] with u hA hB
  have hsym1 : μ.real {z | σA * z < -u} = μ.real {z | u < σA * z} := by
    have hmeas : MeasurableSet {z : ℝ | σA * z < -u} :=
      measurableSet_lt (measurable_const.mul measurable_id) measurable_const
    have hpre : Neg.neg ⁻¹' {z : ℝ | σA * z < -u} = {z : ℝ | u < σA * z} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_neg]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [← hpre, measureReal_def, measureReal_def, ← Measure.map_apply measurable_neg hmeas]
    change (μ {z | σA * z < -u}).toReal = (μ.neg {z | σA * z < -u}).toReal
    rw [Measure.IsNegInvariant.neg_eq_self]
  have hsym2 : μ.real {z | -u < σB * z} = μ.real {z | σB * z < u} := by
    have hmeas : MeasurableSet {z : ℝ | -u < σB * z} :=
      measurableSet_lt measurable_const (measurable_const.mul measurable_id)
    have hpre : Neg.neg ⁻¹' {z : ℝ | -u < σB * z} = {z : ℝ | σB * z < u} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_neg]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [← hpre, measureReal_def, measureReal_def, ← Measure.map_apply measurable_neg hmeas]
    change (μ {z | -u < σB * z}).toReal = (μ.neg {z | -u < σB * z}).toReal
    rw [Measure.IsNegInvariant.neg_eq_self]
  have hodd : 2 * bradleyTerryWinProb (-u) - 1 = -(2 * bradleyTerryWinProb u - 1) :=
    odd_two_mul_bradleyTerryWinProb_sub_one u
  simp only [f, hsym1, hsym2, hA, hB, hodd]
  ring

/-- Antisymmetry of the Bradley-Terry gain rate under swapping the two players' noise scales. -/
theorem bradleyTerryGainRate_swap (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (hμ1 : Integrable id μ) (σA σB : ℝ) :
    bradleyTerryGainRate μ σA σB = -bradleyTerryGainRate μ σB σA := by
  rw [bradleyTerryGainRate_eq_integral_Ioi μ hμ1 σA σB,
    bradleyTerryGainRate_eq_integral_Ioi μ hμ1 σB σA, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  ring

/-- When both players have equal error scale `σ`, the Bradley-Terry gain rate is `0`. -/
theorem bradleyTerryGainRate_self (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (hμ1 : Integrable id μ) (σ : ℝ) :
    bradleyTerryGainRate μ σ σ = 0 := by
  have h := bradleyTerryGainRate_swap μ hμ1 σ σ
  linarith

/-- Strict positivity of the Bradley-Terry gain rate when `0 ≤ σA < σB` and `μ` is non-degenerate
(`μ (Ioi 0) ≠ 0`, i.e., `μ ≠ Measure.dirac 0` for symmetric `μ`) (lines 525–527). -/
theorem bradleyTerryGainRate_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] [μ.IsNegInvariant]
    (hμ1 : Integrable id μ) {σA σB : ℝ} (hσA : 0 ≤ σA) (hAB : σA < σB)
    (hμ_pos : μ (Set.Ioi (0 : ℝ)) ≠ 0) :
    0 < bradleyTerryGainRate μ σA σB := by
  have hσB : 0 < σB := lt_of_le_of_lt hσA hAB
  rw [bradleyTerryGainRate_eq_integral_Ioi μ hμ1 σA σB]
  set g : ℝ → ℝ := fun u ↦ (μ.real {z | u < σB * z} - μ.real {z | u < σA * z}) *
    (2 * bradleyTerryWinProb u - 1)
  have hg_m : Measurable g :=
    ((measurable_measureReal_gt μ σB).sub (measurable_measureReal_gt μ σA)).mul
      ((continuous_bradleyTerryWinProb.measurable.const_mul 2).sub measurable_const)
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := by
    have h1 := integrableOn_tail_Ioi μ hμ1 σB
    have h2 := integrableOn_tail_Ioi μ hμ1 σA
    refine (h1.add h2).mono' hg_m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hsub := tail_subset_of_le hu hσA hAB.le
    have hdiff_nn : 0 ≤ μ.real {z | u < σB * z} - μ.real {z | u < σA * z} :=
      sub_nonneg.mpr (measureReal_mono hsub)
    have hL_nn := two_mul_bradleyTerryWinProb_sub_one_nonneg hu.le
    have hL_le := abs_two_mul_bradleyTerryWinProb_sub_one_le_one u
    rw [abs_of_nonneg hL_nn] at hL_le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdiff_nn hL_nn)]
    change (μ.real {z | u < σB * z} - μ.real {z | u < σA * z}) *
        (2 * bradleyTerryWinProb u - 1) ≤
      μ.real {z | u < σB * z} + μ.real {z | u < σA * z}
    have hA_nn : 0 ≤ μ.real {z | u < σA * z} := measureReal_nonneg
    nlinarith
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact mul_nonneg (sub_nonneg.mpr (measureReal_mono (tail_subset_of_le hu hσA hAB.le)))
      (two_mul_bradleyTerryWinProb_sub_one_nonneg hu.le)
  rw [integral_pos_iff_support_of_nonneg_ae hg_nn hg_int]
  have hcover : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioi (1 / ((n : ℝ) + 1)) := by
    ext z
    simp only [Set.mem_Ioi, Set.mem_iUnion]
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hz
      exact ⟨n, hn⟩
    · rintro ⟨n, hn⟩
      exact lt_trans (by positivity) hn
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ μ (Set.Ioi ε) ≠ 0 := by
    by_contra h
    push Not at h
    apply hμ_pos
    rw [hcover]
    exact measure_iUnion_null fun n ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨ε, hε, hμε⟩ := hex_eps
  obtain ⟨r, hr1, hrB⟩ : ∃ r : ℝ, 1 < r ∧ σA * r < σB := by
    by_cases hA0 : σA = 0
    · exact ⟨2, by norm_num, by simpa [hA0] using hσB⟩
    · have hApos : 0 < σA := lt_of_le_of_ne hσA (Ne.symm hA0)
      refine ⟨(1 + σB / σA) / 2, ?_, ?_⟩
      · have : 1 < σB / σA := (one_lt_div hApos).mpr hAB
        linarith
      · have h1 : σA * ((1 + σB / σA) / 2) = (σA + σB) / 2 := by field_simp [hApos.ne']
        linarith
  have hcover2 : Set.Ioi ε ⊆ ⋃ k : ℕ, Set.Ioc (ε * r ^ k) (ε * r ^ (k + 1)) := by
    intro z hz
    have hgrow : Tendsto (fun k : ℕ ↦ ε * r ^ k) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hε (tendsto_pow_atTop_atTop_of_one_lt hr1)
    have hex : ∃ k : ℕ, z ≤ ε * r ^ k := by
      obtain ⟨k, hk⟩ := (hgrow.eventually (eventually_ge_atTop z)).exists
      exact ⟨k, hk⟩
    classical
    have hm : z ≤ ε * r ^ (Nat.find hex) := Nat.find_spec hex
    have hm_ne : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0, pow_zero, mul_one] at hm
      exact not_lt.mpr hm hz
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hk_lt : ε * r ^ k < z := by
      by_contra hle
      have hlt_find : k < Nat.find hex := by omega
      exact Nat.find_min hex hlt_find (not_lt.mp hle)
    rw [hk_eq] at hm
    exact Set.mem_iUnion.mpr ⟨k, hk_lt, hm⟩
  have hex_k : ∃ k : ℕ, μ (Set.Ioc (ε * r ^ k) (ε * r ^ (k + 1))) ≠ 0 := by
    by_contra h
    push Not at h
    exact hμε (measure_mono_null hcover2 (measure_iUnion_null h))
  obtain ⟨k, hk⟩ := hex_k
  set a : ℝ := ε * r ^ k
  set b : ℝ := ε * r ^ (k + 1)
  have ha_pos : 0 < a := mul_pos hε (pow_pos (lt_trans zero_lt_one hr1) k)
  have hb_eq : b = a * r := by
    simp only [a, b, pow_succ]
    ring
  have hlt : σA * b < σB * a := by
    rw [hb_eq]
    have hmul : σA * (a * r) = a * (σA * r) := by ring
    rw [hmul, mul_comm σB a]
    exact mul_lt_mul_of_pos_left hrB ha_pos
  have hsub_supp : Set.Ioo (σA * b) (σB * a) ⊆ Function.support g ∩ Set.Ioi 0 := by
    intro u hu
    have hu_pos : 0 < u := lt_of_le_of_lt (mul_nonneg hσA (by positivity)) hu.1
    refine ⟨?_, hu_pos⟩
    rw [Function.mem_support]
    have hsub1 : Set.Ioc a b ⊆ {z : ℝ | u < σB * z} \ {z : ℝ | u < σA * z} := by
      intro z hz
      refine ⟨?_, ?_⟩
      · exact lt_of_lt_of_le hu.2 (mul_le_mul_of_nonneg_left hz.1.le hσB.le)
      · exact not_lt.mpr ((mul_le_mul_of_nonneg_left hz.2 hσA).trans hu.1.le)
    have hsub2 := tail_subset_of_le hu_pos hσA hAB.le
    have hmeasA : MeasurableSet {z : ℝ | u < σA * z} :=
      measurableSet_lt measurable_const (measurable_const.mul measurable_id)
    have hpos_diff : 0 < μ.real {z | u < σB * z} - μ.real {z | u < σA * z} := by
      rw [← measureReal_sdiff hsub2 hmeasA]
      have hpos_ab : 0 < μ.real (Set.Ioc a b) :=
        ENNReal.toReal_pos hk (measure_ne_top μ _)
      exact lt_of_lt_of_le hpos_ab (measureReal_mono hsub1)
    exact (mul_pos hpos_diff (two_mul_bradleyTerryWinProb_sub_one_pos hu_pos)).ne'
  have hsupp_meas : MeasurableSet (Function.support g) :=
    hg_m (measurableSet_singleton (0 : ℝ)).compl
  rw [Measure.restrict_apply hsupp_meas]
  have hIoo_pos : 0 < volume (Set.Ioo (σA * b) (σB * a)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
  exact lt_of_lt_of_le hIoo_pos (measure_mono hsub_supp)

/-! ### Error-squared behavior and small-noise quadratic limit -/

/-- Integrability of `z ↦ (max 0 (σ * z))² / 2` under `μ` when `MemLp id 2 μ`. -/
private lemma integrable_posPart_sq_div_two (μ : Measure ℝ) (hμ2 : MemLp id 2 μ) (σ : ℝ) :
    Integrable (fun z : ℝ ↦ (max 0 (σ * z)) ^ 2 / 2) μ := by
  have hsq : Integrable (fun z : ℝ ↦ z ^ 2) μ := hμ2.integrable_sq
  refine (hsq.const_mul (σ ^ 2 / 2)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hz : 0 ≤ σ * z
  · simp only [max_eq_right hz]
    nlinarith [sq_nonneg (σ * z)]
  · simp only [max_eq_left (le_of_not_ge hz), zero_pow two_ne_zero, zero_div]
    positivity

/-- Layer-cake lintegral identity for `max 0 (σ * z)`. -/
private lemma lintegral_posPart_sq_div_two (μ : Measure ℝ) (σ : ℝ) :
    ∫⁻ z, ENNReal.ofReal ((max 0 (σ * z)) ^ 2 / 2) ∂μ =
      ∫⁻ u in Set.Ioi (0 : ℝ), μ {z | u < max 0 (σ * z)} * ENNReal.ofReal u := by
  set f : ℝ → ℝ := fun z ↦ max 0 (σ * z)
  have hf_nn : 0 ≤ᵐ[μ] f := ae_of_all _ fun z ↦ le_max_left _ _
  have hf_meas : Measurable f := measurable_const.max (measurable_const.mul measurable_id)
  have hcake := lintegral_comp_eq_lintegral_meas_lt_mul μ hf_nn hf_meas.aemeasurable
    (g := fun t : ℝ ↦ t)
    (fun t _ ↦ continuous_id.intervalIntegrable 0 t)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ht.le)
  have hlhs_eval : ∀ z : ℝ, ∫ t in (0 : ℝ)..f z, t = (f z) ^ 2 / 2 := fun z ↦ by
    simp [integral_id]
  simp_rw [hlhs_eval] at hcake
  exact hcake

/-- Layer-cake identity for the weighted upper tail of a nonnegative multiple `σ ≥ 0`:
`∫ u in Ioi 0, u * μ.real {z | u < σ * z} = (1 / 2) * σ² * ∫ z in Ioi 0, z² ∂μ`. -/
private lemma integral_mul_tail_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∫ u in Set.Ioi (0 : ℝ), u * μ.real {z | u < σ * z} =
      (1 / 2) * σ ^ 2 * ∫ z in Set.Ioi (0 : ℝ), z ^ 2 ∂μ := by
  set f : ℝ → ℝ := fun z ↦ max 0 (σ * z)
  have hcake := lintegral_posPart_sq_div_two μ σ
  have hf2_int := integrable_posPart_sq_div_two μ hμ2 σ
  have hf2_nn : 0 ≤ᵐ[μ] fun z : ℝ ↦ (f z) ^ 2 / 2 := ae_of_all _ fun z ↦ by positivity
  have htoReal : (∫⁻ z, ENNReal.ofReal ((f z) ^ 2 / 2) ∂μ).toReal =
      (∫⁻ u in Set.Ioi (0 : ℝ), μ {z | u < f z} * ENNReal.ofReal u).toReal :=
    congrArg ENNReal.toReal hcake
  have hlhs_eq : (∫⁻ z, ENNReal.ofReal ((f z) ^ 2 / 2) ∂μ).toReal =
      ∫ z, (f z) ^ 2 / 2 ∂μ :=
    (integral_eq_lintegral_of_nonneg_ae hf2_nn hf2_int.aestronglyMeasurable).symm
  have hrhs_eq : (∫⁻ u in Set.Ioi (0 : ℝ), μ {z | u < f z} * ENNReal.ofReal u).toReal =
      ∫ u in Set.Ioi (0 : ℝ), u * μ.real {z | u < σ * z} := by
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u * μ.real {z | u < σ * z})
        (volume.restrict (Set.Ioi 0)) :=
      (measurable_id.mul (measurable_measureReal_gt μ σ)).aestronglyMeasurable
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        (fun u : ℝ ↦ u * μ.real {z | u < σ * z}) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact mul_nonneg hu.le measureReal_nonneg
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hset : {z : ℝ | u < σ * z} = {z : ℝ | u < f z} := by
      ext z
      simp only [Set.mem_ofPred_eq, f, lt_max_iff, not_lt.mpr hu.le, false_or]
    rw [hset, ENNReal.ofReal_mul hu.le, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _), mul_comm]
  rw [hlhs_eq, hrhs_eq] at htoReal
  rw [← htoReal]
  have hInd : (fun z : ℝ ↦ (f z) ^ 2 / 2) =
      (Set.Ioi (0 : ℝ)).indicator (fun z : ℝ ↦ (1 / 2) * σ ^ 2 * z ^ 2) := by
    ext z
    by_cases hz : 0 < z
    · rw [Set.indicator_of_mem hz]
      simp only [f, max_eq_right (mul_nonneg hσ hz.le)]
      ring
    · rw [Set.indicator_of_notMem hz]
      have hle : σ * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hσ (le_of_not_gt hz)
      simp [f, max_eq_left hle]
  rw [hInd, integral_indicator measurableSet_Ioi, integral_const_mul]

/-- For a symmetric probability measure `μ` with finite second moment,
`∫ z in Ioi 0, z² ∂μ = (1 / 2) * variance id μ`. -/
private lemma integral_Ioi_sq_eq_half_variance (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (hμ2 : MemLp id 2 μ) :
    ∫ z in Set.Ioi (0 : ℝ), z ^ 2 ∂μ = (1 / 2) * variance id μ := by
  have hmean : ∫ z, z ∂μ = 0 := integral_eq_zero_of_odd (g := id) fun _ ↦ rfl
  have hvar : variance id μ = ∫ z, z ^ 2 ∂μ := by
    rw [variance_eq_sub hμ2]
    simp only [Pi.pow_apply, id_eq, hmean, zero_pow two_ne_zero, sub_zero]
  have hsq_int : Integrable (fun z : ℝ ↦ z ^ 2) μ := hμ2.integrable_sq
  have hsplit := integral_add_compl (μ := μ) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hsq_int
  rw [Set.compl_Ioi] at hsplit
  have hIic : ∫ z in Set.Iic (0 : ℝ), z ^ 2 ∂μ = ∫ z in Set.Iio (0 : ℝ), z ^ 2 ∂μ := by
    have hdiff : (Set.Iic (0 : ℝ)) = Set.Iio 0 ∪ {0} := Set.Iio_union_right.symm
    rw [hdiff, setIntegral_union (Set.disjoint_singleton_right.mpr (by simp))
      (measurableSet_singleton 0) hsq_int.integrableOn hsq_int.integrableOn,
      integral_singleton]
    simp
  have hsym : ∫ z in Set.Iio (0 : ℝ), z ^ 2 ∂μ = ∫ z in Set.Ioi (0 : ℝ), z ^ 2 ∂μ := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_neg_eq_self _ μ]
    congr 1
    ext z
    by_cases hz : 0 < z
    · have hneg : -z ∈ Set.Iio (0 : ℝ) := by simpa using hz
      rw [Set.indicator_of_mem hneg, Set.indicator_of_mem hz, neg_sq]
    · have hneg : -z ∉ Set.Iio (0 : ℝ) := by simpa using hz
      rw [Set.indicator_of_notMem hneg, Set.indicator_of_notMem hz]
  rw [hvar, ← hsplit, hIic, hsym]
  ring

/-- Integrability of `u ↦ u * μ.real {z | u < σ * z}` on `(0, ∞)` when `MemLp id 2 μ`. -/
private lemma integrableOn_mul_tail_Ioi (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (σ : ℝ) :
    IntegrableOn (fun u : ℝ ↦ u * μ.real {z | u < σ * z}) (Set.Ioi 0) volume := by
  have hrhs_lt : ∫⁻ u in Set.Ioi (0 : ℝ), μ {z | u < max 0 (σ * z)} * ENNReal.ofReal u < ∞ :=
    (lintegral_posPart_sq_div_two μ σ) ▸ (integrable_posPart_sq_div_two μ hμ2 σ).lintegral_lt_top
  refine ⟨(measurable_id.mul (measurable_measureReal_gt μ σ)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hcongr : (fun u : ℝ ↦ ‖u * μ.real {z | u < σ * z}‖ₑ) =ᵐ[volume.restrict (Set.Ioi 0)]
      (fun u : ℝ ↦ μ {z | u < max 0 (σ * z)} * ENNReal.ofReal u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hset : {z : ℝ | u < σ * z} = {z : ℝ | u < max 0 (σ * z)} := by
      ext z
      simp only [Set.mem_ofPred_eq, lt_max_iff, not_lt.mpr hu.le, false_or]
    rw [hset, Real.eNorm_eq_ofReal (mul_nonneg hu.le measureReal_nonneg),
      ENNReal.ofReal_mul hu.le, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
      mul_comm]
  rw [lintegral_congr_ae hcongr]
  exact hrhs_lt

/-- Error-squared upper bound for the Bradley-Terry gain rate (line 529): for any symmetric
probability measure `μ` with finite second moment and `0 ≤ σA ≤ σB`,
`bradleyTerryGainRate μ σA σB ≤ (1 / 8) * (σB² - σA²) * variance id μ`. -/
theorem bradleyTerryGainRate_le_variance (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (hμ2 : MemLp id 2 μ) {σA σB : ℝ} (hσA : 0 ≤ σA) (hAB : σA ≤ σB) :
    bradleyTerryGainRate μ σA σB ≤ (1 / 8) * (σB ^ 2 - σA ^ 2) * variance id μ := by
  have hσB : 0 ≤ σB := le_trans hσA hAB
  have hμ1 : Integrable id μ := memLp_one_iff_integrable.mp (hμ2.mono_exponent one_le_two)
  rw [bradleyTerryGainRate_eq_integral_Ioi μ hμ1 σA σB]
  have hintB := integrableOn_mul_tail_Ioi μ hμ2 σB
  have hintA := integrableOn_mul_tail_Ioi μ hμ2 σA
  have hdom_int : IntegrableOn
      (fun u : ℝ ↦ (μ.real {z | u < σB * z} - μ.real {z | u < σA * z}) * (u / 2))
      (Set.Ioi 0) volume := by
    have hsub_int : IntegrableOn
        (fun u : ℝ ↦ (1 / 2 : ℝ) * (u * μ.real {z | u < σB * z} - u * μ.real {z | u < σA * z}))
        (Set.Ioi 0) volume := (hintB.sub hintA).const_mul (1 / 2)
    refine hsub_int.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    ring
  have hfg_int : IntegrableOn
      (fun u : ℝ ↦ (μ.real {z | u < σB * z} - μ.real {z | u < σA * z}) *
        (2 * bradleyTerryWinProb u - 1))
      (Set.Ioi 0) volume := by
    refine hdom_int.mono'
      ((((measurable_measureReal_gt μ σB).sub (measurable_measureReal_gt μ σA)).mul
        ((continuous_bradleyTerryWinProb.measurable.const_mul 2).sub
          measurable_const)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hdiff_nn : 0 ≤ μ.real {z | u < σB * z} - μ.real {z | u < σA * z} :=
      sub_nonneg.mpr (measureReal_mono (tail_subset_of_le hu hσA hAB))
    have hL_nn := two_mul_bradleyTerryWinProb_sub_one_nonneg hu.le
    have hL_le := two_mul_bradleyTerryWinProb_sub_one_le_half hu.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hdiff_nn hL_nn)]
    exact mul_le_mul_of_nonneg_left hL_le hdiff_nn
  have hpt : (fun u : ℝ ↦ (μ.real {z | u < σB * z} - μ.real {z | u < σA * z}) *
        (2 * bradleyTerryWinProb u - 1)) ≤ᵐ[volume.restrict (Set.Ioi 0)]
      (fun u : ℝ ↦ (μ.real {z | u < σB * z} - μ.real {z | u < σA * z}) * (u / 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    exact mul_le_mul_of_nonneg_left (two_mul_bradleyTerryWinProb_sub_one_le_half hu.le)
      (sub_nonneg.mpr (measureReal_mono (tail_subset_of_le hu hσA hAB)))
  calc ∫ u in Set.Ioi (0 : ℝ),
          (μ.real {z | u < σB * z} - μ.real {z | u < σA * z}) * (2 * bradleyTerryWinProb u - 1)
      ≤ ∫ u in Set.Ioi (0 : ℝ),
          (μ.real {z | u < σB * z} - μ.real {z | u < σA * z}) * (u / 2) :=
        integral_mono_ae hfg_int hdom_int hpt
    _ = (1 / 2) * ((∫ u in Set.Ioi (0 : ℝ), u * μ.real {z | u < σB * z}) -
          ∫ u in Set.Ioi (0 : ℝ), u * μ.real {z | u < σA * z}) := by
        rw [← integral_sub hintB hintA, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
    _ = (1 / 8) * (σB ^ 2 - σA ^ 2) * variance id μ := by
        rw [integral_mul_tail_eq μ hμ2 hσB, integral_mul_tail_eq μ hμ2 hσA,
          integral_Ioi_sq_eq_half_variance μ hμ2]
        ring

/-- Exact small-noise error-squared asymptotic (line 529): for any symmetric probability measure
`μ` with finite second moment and `0 ≤ σA`, `0 ≤ σB`,
`bradleyTerryGainRate μ (ε * σA) (ε * σB) / ε² → (1 / 8) * (σB² - σA²) * variance id μ` as
`ε → 0⁺`. -/
theorem tendsto_bradleyTerryGainRate_div_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [μ.IsNegInvariant] (hμ2 : MemLp id 2 μ) {σA σB : ℝ} (hσA : 0 ≤ σA) (hσB : 0 ≤ σB) :
    Tendsto (fun ε : ℝ ↦ bradleyTerryGainRate μ (ε * σA) (ε * σB) / ε ^ 2)
      (𝓝[>] 0) (𝓝 ((1 / 8) * (σB ^ 2 - σA ^ 2) * variance id μ)) := by
  have hμ1 : Integrable id μ := memLp_one_iff_integrable.mp (hμ2.mono_exponent one_le_two)
  have hrew : ∀ ε : ℝ, 0 < ε →
      bradleyTerryGainRate μ (ε * σA) (ε * σB) / ε ^ 2 =
        ∫ v in Set.Ioi (0 : ℝ),
          (μ.real {z | v < σB * z} - μ.real {z | v < σA * z}) *
            ((2 * bradleyTerryWinProb (ε * v) - 1) / ε) := by
    intro ε hε
    rw [bradleyTerryGainRate_eq_integral_Ioi μ hμ1 (ε * σA) (ε * σB)]
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ (μ.real {z | u < ε * σB * z} - μ.real {z | u < ε * σA * z}) *
        (2 * bradleyTerryWinProb u - 1)) 0 hε
    rw [mul_zero, smul_eq_mul] at hchg
    have hmul : ∫ u in Set.Ioi (0 : ℝ),
        (μ.real {z | u < ε * σB * z} - μ.real {z | u < ε * σA * z}) *
          (2 * bradleyTerryWinProb u - 1) =
        ε * ∫ v in Set.Ioi (0 : ℝ),
          (μ.real {z | ε * v < ε * σB * z} - μ.real {z | ε * v < ε * σA * z}) *
            (2 * bradleyTerryWinProb (ε * v) - 1) := by
      have h' := congrArg (ε * ·) hchg
      rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at h'
      exact h'.symm
    rw [hmul, div_eq_inv_mul, ← mul_assoc]
    have hsimp : (ε ^ 2)⁻¹ * ε = ε⁻¹ := by field_simp [hε.ne']
    rw [hsimp, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    have hsetA : {z : ℝ | ε * v < ε * σA * z} = {z : ℝ | v < σA * z} := by
      ext z
      simp only [Set.mem_ofPred_eq, mul_assoc, mul_lt_mul_iff_right₀ hε]
    have hsetB : {z : ℝ | ε * v < ε * σB * z} = {z : ℝ | v < σB * z} := by
      ext z
      simp only [Set.mem_ofPred_eq, mul_assoc, mul_lt_mul_iff_right₀ hε]
    rw [hsetA, hsetB]
    ring
  set F : ℝ → ℝ → ℝ := fun ε v ↦
    (μ.real {z | v < σB * z} - μ.real {z | v < σA * z}) *
      ((2 * bradleyTerryWinProb (ε * v) - 1) / ε)
  set bound : ℝ → ℝ := fun v ↦
    (1 / 2) * (v * μ.real {z | v < σB * z} + v * μ.real {z | v < σA * z})
  have hbound_int : IntegrableOn bound (Set.Ioi 0) volume :=
    ((integrableOn_mul_tail_Ioi μ hμ2 σB).add (integrableOn_mul_tail_Ioi μ hμ2 σA)).const_mul
      (1 / 2)
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F ε) (volume.restrict (Set.Ioi 0)) := by
    filter_upwards [self_mem_nhdsWithin] with ε _
    have hL_cont : Continuous (fun v : ℝ ↦ bradleyTerryWinProb (ε * v)) :=
      continuous_bradleyTerryWinProb.comp (continuous_const.mul continuous_id)
    have hL_meas : Measurable (fun v : ℝ ↦ 2 * bradleyTerryWinProb (ε * v) - 1) :=
      (hL_cont.measurable.const_mul 2).sub measurable_const
    exact (((measurable_measureReal_gt μ σB).sub (measurable_measureReal_gt μ σA)).mul
      (hL_meas.div_const ε)).aestronglyMeasurable
  have hF_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᵐ v ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖F ε v‖ ≤ bound v := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hε,
      abs_of_nonneg (two_mul_bradleyTerryWinProb_sub_one_nonneg (mul_nonneg hε.le hv.le))]
    have hL : (2 * bradleyTerryWinProb (ε * v) - 1) / ε ≤ v / 2 := by
      rw [div_le_iff₀ hε]
      calc 2 * bradleyTerryWinProb (ε * v) - 1
          ≤ (ε * v) / 2 := two_mul_bradleyTerryWinProb_sub_one_le_half (mul_nonneg hε.le hv.le)
        _ = v / 2 * ε := by ring
    have hdiff : |μ.real {z | v < σB * z} - μ.real {z | v < σA * z}| ≤
        μ.real {z | v < σB * z} + μ.real {z | v < σA * z} := by
      calc |μ.real {z | v < σB * z} - μ.real {z | v < σA * z}|
          ≤ |μ.real {z | v < σB * z}| + |μ.real {z | v < σA * z}| := abs_sub _ _
        _ = μ.real {z | v < σB * z} + μ.real {z | v < σA * z} := by
            rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
    calc |μ.real {z | v < σB * z} - μ.real {z | v < σA * z}| *
            ((2 * bradleyTerryWinProb (ε * v) - 1) / ε)
        ≤ (μ.real {z | v < σB * z} + μ.real {z | v < σA * z}) * (v / 2) :=
          mul_le_mul hdiff hL
            (div_nonneg (two_mul_bradleyTerryWinProb_sub_one_nonneg (mul_nonneg hε.le hv.le)) hε.le)
            (add_nonneg measureReal_nonneg measureReal_nonneg)
      _ = bound v := by
          simp only [bound]
          ring
  have hF_lim : ∀ᵐ v ∂volume.restrict (Set.Ioi (0 : ℝ)),
      Tendsto (fun ε ↦ F ε v) (𝓝[>] 0)
        (𝓝 ((μ.real {z | v < σB * z} - μ.real {z | v < σA * z}) * (v / 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    have hmul_tend : Tendsto (fun ε : ℝ ↦ ε * v) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
        simpa using h0.mul_const v
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact mul_ne_zero hε.ne' hv.ne'
    have hcomp := (tendsto_two_mul_bradleyTerryWinProb_sub_one_div.comp hmul_tend).mul_const v
    have hlim_ratio : Tendsto (fun ε : ℝ ↦ (2 * bradleyTerryWinProb (ε * v) - 1) / ε)
        (𝓝[>] 0) (𝓝 (v / 2)) := by
      have heq : (1 / 2 : ℝ) * v = v / 2 := by ring
      rw [heq] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [Function.comp_apply]
      field_simp [hε.ne', hv.ne']
    exact hlim_ratio.const_mul _
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    hF_meas hF_bound hbound_int hF_lim
  have hlim_val : ∫ v in Set.Ioi (0 : ℝ),
      (μ.real {z | v < σB * z} - μ.real {z | v < σA * z}) * (v / 2) =
      (1 / 8) * (σB ^ 2 - σA ^ 2) * variance id μ := by
    have hintB := integrableOn_mul_tail_Ioi μ hμ2 σB
    have hintA := integrableOn_mul_tail_Ioi μ hμ2 σA
    calc ∫ v in Set.Ioi (0 : ℝ),
            (μ.real {z | v < σB * z} - μ.real {z | v < σA * z}) * (v / 2)
        = (1 / 2) * ((∫ v in Set.Ioi (0 : ℝ), v * μ.real {z | v < σB * z}) -
            ∫ v in Set.Ioi (0 : ℝ), v * μ.real {z | v < σA * z}) := by
          rw [← integral_sub hintB hintA, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by ring
      _ = (1 / 8) * (σB ^ 2 - σA ^ 2) * variance id μ := by
          rw [integral_mul_tail_eq μ hμ2 hσB, integral_mul_tail_eq μ hμ2 hσA,
            integral_Ioi_sq_eq_half_variance μ hμ2]
          ring
  rw [hlim_val] at hdct
  refine hdct.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (hrew ε hε).symm

/-! ### Intended-domain Gaussian witness -/

/-- Concrete intended-domain witness with `μ = gaussianReal 0 1` at `σA = 1`, `σB = 2`:
the gain rate is strictly positive and satisfies the quadratic upper bound `3 / 8`. -/
theorem bradleyTerryGainRate_stdGaussian_witness :
    0 < bradleyTerryGainRate (gaussianReal 0 1) 1 2 ∧
      bradleyTerryGainRate (gaussianReal 0 1) 1 2 ≤ 3 / 8 := by
  have hsym : (gaussianReal 0 1).IsNegInvariant :=
    ⟨IsGaussian.map_neg_eq_self (gaussianReal 0 1) (by simp [integral_id_gaussianReal])⟩
  have hμ2 : MemLp id 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top
  have hμ1 : Integrable id (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (hμ2.mono_exponent one_le_two)
  have hpos_meas : (gaussianReal 0 1) (Set.Ioi (0 : ℝ)) ≠ 0 := by
    have hreal : (gaussianReal 0 1).real (Set.Ioi (0 : ℝ)) = 1 / 2 := by
      rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 0]
      simp [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    intro h0
    rw [measureReal_def, h0] at hreal
    norm_num at hreal
  refine ⟨bradleyTerryGainRate_pos (gaussianReal 0 1) hμ1 (σA := 1) (σB := 2)
    zero_le_one (by norm_num) hpos_meas, ?_⟩
  have hle := bradleyTerryGainRate_le_variance (gaussianReal 0 1) hμ2 (σA := 1) (σB := 2)
    zero_le_one (by norm_num)
  rw [variance_id_gaussianReal] at hle
  norm_num at hle
  exact hle

end Papers.arxiv_2312_10331
