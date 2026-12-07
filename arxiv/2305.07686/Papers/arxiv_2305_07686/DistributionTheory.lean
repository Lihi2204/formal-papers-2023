module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Tyrovolas, Sotiris A. Tegos,
   Vasilis K. Papanikolaou, Yue Xiao, Prodromos-Vasileios Mekikis, Panagiotis D. Diamantoulakis,
   Sotiris Ioannidis, Christos K. Liaskos, George K. Karagiannidis, "Zero-Energy Reconfigurable
   Intelligent Surfaces (zeRIS)", arXiv:2305.07686 (v3), https://arxiv.org/abs/2305.07686.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.GaussianMomentMatching
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.MeasureTheory.Measure.AtomMixture
public import TauCeti.Probability.Distributions.FoldedNormal.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.VonMises.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.ExpCos
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.AtomMixture
import TauCeti.Probability.Distributions.FoldedNormal.Quantile
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Nakagami.Moments
import TauCeti.Probability.HasLaw

/-!
# Zero-Energy Reconfigurable Intelligent Surfaces: Distribution Theory and Moment Matching

This module formalizes the circular phase distribution, folded-normal reduction, and Gamma /
Nakagami-`m` moment-matching approximations used in the theoretical outage analysis of zero-energy
reconfigurable intelligent surfaces (zeRIS) under standard Lean axioms.

## Main declarations

- Rice factor approximation: `riceFactorApprox`, `riceFactorApprox_def`,
  `riceFactorApprox_nonneg`, and `riceFactorApprox_div_add_one`.
- Abdi circular phase mixture and trigonometric moments: `abdiAtomWeight`, `abdiPhaseMeasure`,
  `isProbabilityMeasure_abdiPhaseMeasure`, `abdiTrigMoment`, `abdiTrigMoment_def`,
  `abdiTrigMoment_zero`, `abdiTrigMoment_nonneg`, `abdiTrigMoment_le_one`,
  `integral_fourier_abdiPhaseMeasure`, `integral_cos_abdiPhaseMeasure`, `abdiPhasorMean`,
  `abdiPhasorVar`, `abdiPhasorVarPaperEq21`, `abdiPhasorVarPaperEq21_sub_abdiPhasorVar`,
  `abdiPhasorVar_nonneg`, `abdiPhasorVar_pos`, `abdiPhasorMean_nonneg`,
  `integral_sum_cos_abdiPhase`, `variance_sum_cos_abdiPhase`,
  `integral_normSq_sum_phasor_abdiPhase`, `foldedNormalCdfExpr`, and
  `cdf_foldedNormalMeasure_eq_foldedNormalCdfExpr`.
- Nakagami-`m` sum two-moment Gamma matching: `nakagamiSumShape`, `nakagamiSumScale`,
  `gamma_add_half_div_gamma_sq_lt`, `nakagamiSumShape_pos`, `nakagamiSumScale_pos`,
  `nakagamiSumShape_mul_nakagamiSumScale`, `nakagamiSumShape_mul_nakagamiSumScale_sq`,
  `matchesRealMomentsUpTo_two_nakagami_sum`, and `cdf_gammaMeasure_eq_div_Gamma`.
- Yacoub fourth-order Nakagami-`m` sum moment matching: `esSecondMoment`, `esFourthMoment`,
  `esShape`, `integral_sum_sq_nakagami`, `integral_sum_pow_four_nakagami`, `esSecondMoment_pos`,
  `esSecondMoment_sq_lt_esFourthMoment`, `esShape_pos`, `esSecondMoment_one`, `esShape_one`,
  `matchesRealMomentsUpTo_two_nakagami_sum_sq`, `integral_sq_and_pow_four_nakagamiMeasure_es`,
  `nakagamiCdfExpr`, and `cdf_nakagamiMeasure_eq_regularizedGamma`.

## Source correspondence

- Section III.A and Appendix A: Abdi circular phase distribution `f_p(θ)` modeled as
  `(vonMisesMeasure 0 κ).atomMixture 0 (abdiAtomWeight K)`, Rice factor approximation
  `K ≈ √(m² - m) / (m - √(m² - m))`, trigonometric moments `φ_n`, folded-normal mean
  `μ = N φ₁` and variance `σ² = (N / 2)(1 + φ₂ - 2 φ₁²)` (contrasted with the omitted
  `1 - 2 φ₁²` term in Proposition 1 via `abdiPhasorVarPaperEq21`), folded-normal CDF expression,
  and second-order Gamma moment matching for `∑ i, |h_{ui}|`.
- Section III.A, Proposition 3 and Proposition 6: Yacoub fourth-order Nakagami-`m` sum moment
  matching via `esSecondMoment`, `esFourthMoment`, and `esShape`, exactness at `N = 1`, and
  regularized incomplete Gamma CDF representation.

## Formalization Notes

- Proposition 1 omits `1 - 2 φ₁²` inside the parentheses of `σ²` compared with Appendix A, where
  `σ² = (N / 2)(1 + φ₂ - 2 φ₁²)`. Both expressions are formalized here (`abdiPhasorVar` and
  `abdiPhasorVarPaperEq21`) together with `abdiPhasorVarPaperEq21_sub_abdiPhasorVar`.
- Proposition 1 prints `(Γ(m + 1/2) / m)²` inside `k_PS` in place of `(Γ(m + 1/2) / Γ(m))²`
  as derived in Appendix A and used in `θ_PS`; `nakagamiSumShape` uses `Γ(m + 1/2) / Γ(m)`.
- Appendix A swaps the prose labels "scale parameter" (`k_PS`) and "shape parameter" (`θ_PS`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2305_07686

private local instance factTwoPiPos_distributionTheory : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-! ### Private Measure-Theoretic and Variance Helpers -/

private lemma measure_pos_of_mem_support_of_isOpen {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {U : Set X} {x : X}
    (hU : IsOpen U) (hxU : x ∈ U) (hxSupp : x ∈ μ.support) :
    0 < μ U :=
  (Measure.mem_support_iff_forall x).mp hxSupp U (hU.mem_nhds hxU)

private lemma variance_pos_of_continuous_of_ne {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Continuous f) (hf2 : MemLp f 2 P) {x₁ x₂ : Ω} (hne : f x₁ ≠ f x₂)
    (hpos : ∀ U : Set Ω, IsOpen U → (x₁ ∈ U ∨ x₂ ∈ U) → 0 < P U) :
    0 < variance f P := by
  refine lt_of_le_of_ne (variance_nonneg f P) (fun h0 ↦ ?_)
  have hae := ae_eq_integral_of_variance_eq_zero hf2 h0.symm
  set c : ℝ := P[f]
  have hopen : IsOpen {x : Ω | f x ≠ c} :=
    ((isClosed_singleton (x := c)).preimage hf).isOpen_compl
  have hmem : x₁ ∈ {x : Ω | f x ≠ c} ∨ x₂ ∈ {x : Ω | f x ≠ c} := by
    by_contra h
    push Not at h
    exact hne ((not_not.mp h.1).trans (not_not.mp h.2).symm)
  have hPU : 0 < P {x : Ω | f x ≠ c} := hpos {x : Ω | f x ≠ c} hopen hmem
  have hzero : P {x : Ω | f x ≠ c} = 0 := ae_iff.mp hae
  exact hPU.ne' hzero

/-! ### 1. Rice Factor Approximation -/

/-- Rice factor approximation `K ≈ √(m² - m) / (m - √(m² - m))` for Nakagami shape parameter
`m ≥ 1`. -/
@[expose]
noncomputable def riceFactorApprox (m : ℝ) : ℝ :=
  √(m ^ 2 - m) / (m - √(m ^ 2 - m))

/-- Definitional unfolding lemma for `riceFactorApprox`. -/
theorem riceFactorApprox_def (m : ℝ) :
    riceFactorApprox m = √(m ^ 2 - m) / (m - √(m ^ 2 - m)) :=
  rfl

private lemma sqrt_sq_sub_lt_self {m : ℝ} (hm : 1 ≤ m) : √(m ^ 2 - m) < m := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  conv_rhs => rw [← Real.sqrt_sq hm_pos.le]
  exact Real.sqrt_lt_sqrt (by nlinarith) (by linarith)

/-- Nonnegativity of `riceFactorApprox m` for `1 ≤ m`. -/
theorem riceFactorApprox_nonneg {m : ℝ} (hm : 1 ≤ m) : 0 ≤ riceFactorApprox m :=
  div_nonneg (Real.sqrt_nonneg _) (sub_pos.mpr (sqrt_sq_sub_lt_self hm)).le

/-- LoS power fraction identity `K / (K + 1) = √(1 - 1 / m)` for `K = riceFactorApprox m` when
`1 ≤ m`. -/
theorem riceFactorApprox_div_add_one {m : ℝ} (hm : 1 ≤ m) :
    riceFactorApprox m / (riceFactorApprox m + 1) = √(1 - 1 / m) := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hsub_pos : 0 < m - √(m ^ 2 - m) := sub_pos.mpr (sqrt_sq_sub_lt_self hm)
  have hsq_nonneg : 0 ≤ m ^ 2 - m := by nlinarith
  rw [riceFactorApprox_def, div_add_one hsub_pos.ne', add_sub_cancel,
    div_div_div_cancel_right₀ hsub_pos.ne']
  conv_lhs =>
    rhs
    rw [← Real.sqrt_sq hm_pos.le]
  rw [← Real.sqrt_div hsq_nonneg]
  congr 1
  field_simp [hm_pos.ne']

/-! ### 2. Abdi Circular Phase Distribution and Folded-Normal Reduction -/

/-- Specular atom weight `w = K / (K + 1)` clamped to `[0, 1]` for the Abdi phase mixture. -/
@[expose]
noncomputable def abdiAtomWeight (K : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (K / (K + 1))), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩

/-- Definitional unfolding lemma for `abdiAtomWeight`. -/
theorem abdiAtomWeight_def (K : ℝ) :
    (abdiAtomWeight K : ℝ) = max 0 (min 1 (K / (K + 1))) :=
  rfl

/-- For `0 ≤ K`, the real value of `abdiAtomWeight K` is `K / (K + 1)`. -/
@[simp]
theorem coe_abdiAtomWeight_of_nonneg {K : ℝ} (hK : 0 ≤ K) :
    (abdiAtomWeight K : ℝ) = K / (K + 1) := by
  have h0 : 0 ≤ K / (K + 1) := div_nonneg hK (by linarith)
  have h1 : K / (K + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  rw [abdiAtomWeight_def, min_eq_right h1, max_eq_right h0]

/-- For `0 ≤ K`, the diffuse von Mises weight `1 - abdiAtomWeight K` equals `1 / (K + 1)`. -/
theorem one_sub_coe_abdiAtomWeight_of_nonneg {K : ℝ} (hK : 0 ≤ K) :
    1 - (abdiAtomWeight K : ℝ) = 1 / (K + 1) := by
  rw [coe_abdiAtomWeight_of_nonneg hK]
  field_simp
  ring

/-- Abdi circular phase distribution on `AddCircle (2 * π)` with Rice factor `K` and von Mises
concentration `kappa`, defined as an atom mixture of `vonMisesMeasure 0 kappa` and a Dirac mass
at `0`. -/
@[expose]
noncomputable def abdiPhaseMeasure (K kappa : ℝ) : Measure (AddCircle (2 * π)) :=
  (TauCeti.Probability.vonMisesMeasure 0 kappa).atomMixture 0 (abdiAtomWeight K)

/-- Definitional unfolding lemma for `abdiPhaseMeasure`. -/
theorem abdiPhaseMeasure_def (K kappa : ℝ) :
    abdiPhaseMeasure K kappa =
      (TauCeti.Probability.vonMisesMeasure 0 kappa).atomMixture 0 (abdiAtomWeight K) :=
  rfl

/-- For `0 ≤ K` and `0 ≤ kappa`, `abdiPhaseMeasure K kappa` is a probability measure. -/
theorem isProbabilityMeasure_abdiPhaseMeasure {K kappa : ℝ} (hK : 0 ≤ K) (hkappa : 0 ≤ kappa) :
    IsProbabilityMeasure (abdiPhaseMeasure K kappa) := by
  have hvm := TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure 0 hkappa
  refine ⟨?_⟩
  rw [abdiPhaseMeasure_def, Measure.atomMixture_apply _ _ _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, measure_univ, mul_one,
    one_sub_coe_abdiAtomWeight_of_nonneg hK, coe_abdiAtomWeight_of_nonneg hK,
    ← ENNReal.ofReal_add (div_nonneg hK (by linarith)) (div_nonneg zero_le_one (by linarith))]
  have hsum : K / (K + 1) + 1 / (K + 1) = 1 := by
    field_simp
  rw [hsum, ENNReal.ofReal_one]

private lemma abdiPhaseMeasure_pos_of_isOpen {K kappa : ℝ} (hK : 0 ≤ K) (hkappa : 0 ≤ kappa)
    {U : Set (AddCircle (2 * π))} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < abdiPhaseMeasure K kappa U := by
  rcases hne with ⟨θ, hθ⟩
  have hvm : 0 < TauCeti.Probability.vonMisesMeasure 0 kappa U :=
    measure_pos_of_mem_support_of_isOpen hU hθ
      (by simp [TauCeti.Probability.support_vonMisesMeasure 0 hkappa])
  rw [abdiPhaseMeasure_def, Measure.atomMixture_apply _ _ _ hU.measurableSet]
  have h1 : ENNReal.ofReal (1 - (abdiAtomWeight K : ℝ)) ≠ 0 := by
    rw [one_sub_coe_abdiAtomWeight_of_nonneg hK, ENNReal.ofReal_ne_zero_iff]
    positivity
  exact lt_of_lt_of_le (ENNReal.mul_pos h1 hvm.ne') le_add_self

/-- `n`-th trigonometric moment `φ_n = I_n(κ) / (I₀(κ)(K + 1)) + K / (K + 1)` of the Abdi phase
distribution. -/
@[expose]
noncomputable def abdiTrigMoment (K kappa : ℝ) (n : ℕ) : ℝ :=
  Real.besselI n kappa / (Real.besselI 0 kappa * (K + 1)) + K / (K + 1)

/-- Definitional unfolding lemma for `abdiTrigMoment`. -/
theorem abdiTrigMoment_def (K kappa : ℝ) (n : ℕ) :
    abdiTrigMoment K kappa n =
      Real.besselI n kappa / (Real.besselI 0 kappa * (K + 1)) + K / (K + 1) :=
  rfl

/-- Zeroth trigonometric moment `φ₀ = 1` for `0 ≤ K`. -/
@[simp]
theorem abdiTrigMoment_zero {K : ℝ} (hK : 0 ≤ K) (kappa : ℝ) :
    abdiTrigMoment K kappa 0 = 1 := by
  have hI0 : Real.besselI 0 kappa ≠ 0 := (Real.besselI_zero_left_pos kappa).ne'
  rw [abdiTrigMoment_def, Nat.cast_zero]
  field_simp [hI0]
  ring

private lemma besselI_natCast_nonneg (n : ℕ) {kappa : ℝ} (hkappa : 0 ≤ kappa) :
    0 ≤ Real.besselI n kappa :=
  (Real.hasSum_besselI_natCast n kappa).nonneg fun _ ↦ by positivity

/-- Nonnegativity of `abdiTrigMoment K kappa n` for `0 ≤ K` and `0 ≤ kappa`. -/
theorem abdiTrigMoment_nonneg {K kappa : ℝ} (hK : 0 ≤ K) (hkappa : 0 ≤ kappa) (n : ℕ) :
    0 ≤ abdiTrigMoment K kappa n := by
  have hI0 : 0 < Real.besselI 0 kappa := Real.besselI_zero_left_pos kappa
  have hIn : 0 ≤ Real.besselI n kappa := besselI_natCast_nonneg n hkappa
  rw [abdiTrigMoment_def]
  positivity

/-- Integer Fourier moments of `abdiPhaseMeasure K kappa`: for `0 ≤ K`, `0 ≤ kappa`, and `n : ℤ`,
`∫ θ, fourier n θ ∂abdiPhaseMeasure K kappa = abdiTrigMoment K kappa n.natAbs`. -/
theorem integral_fourier_abdiPhaseMeasure {K kappa : ℝ} (hK : 0 ≤ K) (hkappa : 0 ≤ kappa)
    (n : ℤ) :
    ∫ θ, fourier n θ ∂abdiPhaseMeasure K kappa = (abdiTrigMoment K kappa n.natAbs : ℂ) := by
  have hvm := TauCeti.Probability.isProbabilityMeasure_vonMisesMeasure 0 hkappa
  have hint : Integrable (fourier n) (TauCeti.Probability.vonMisesMeasure 0 kappa) :=
    (fourier n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [abdiPhaseMeasure_def, Measure.integral_atomMixture _ 0 (abdiAtomWeight K) (fourier n) hint,
    fourier_eval_zero, TauCeti.Probability.integral_fourier_vonMisesMeasure 0 hkappa n,
    fourier_eval_zero, one_mul, one_sub_coe_abdiAtomWeight_of_nonneg hK,
    coe_abdiAtomWeight_of_nonneg hK, Complex.real_smul, Complex.real_smul, abdiTrigMoment_def]
  have hI0 : (Real.besselI 0 kappa : ℂ) ≠ 0 := by
    exact_mod_cast (Real.besselI_zero_left_pos kappa).ne'
  have hK1 : (K + 1 : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : K + 1 ≠ 0)
  push_cast
  field_simp [hI0, hK1]
  ring

/-- Cosine moments of `abdiPhaseMeasure K kappa`: for `0 ≤ K`, `0 ≤ kappa`, and `n : ℤ`,
`∫ θ, (fourier n θ).re ∂abdiPhaseMeasure K kappa = abdiTrigMoment K kappa n.natAbs`. -/
theorem integral_cos_abdiPhaseMeasure {K kappa : ℝ} (hK : 0 ≤ K) (hkappa : 0 ≤ kappa) (n : ℤ) :
    ∫ θ, (fourier n θ).re ∂abdiPhaseMeasure K kappa = abdiTrigMoment K kappa n.natAbs := by
  have hp := isProbabilityMeasure_abdiPhaseMeasure hK hkappa
  have hint : Integrable (fourier n) (abdiPhaseMeasure K kappa) :=
    (fourier n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : ∫ θ, RCLike.re (fourier n θ) ∂abdiPhaseMeasure K kappa =
      RCLike.re (∫ θ, fourier n θ ∂abdiPhaseMeasure K kappa) :=
    integral_re hint
  simpa only [RCLike.re_to_complex, integral_fourier_abdiPhaseMeasure hK hkappa n,
    Complex.ofReal_re] using hre

/-- Upper bound `abdiTrigMoment K kappa n ≤ 1` for `0 ≤ K` and `0 ≤ kappa`. -/
theorem abdiTrigMoment_le_one {K kappa : ℝ} (hK : 0 ≤ K) (hkappa : 0 ≤ kappa) (n : ℕ) :
    abdiTrigMoment K kappa n ≤ 1 := by
  have hp := isProbabilityMeasure_abdiPhaseMeasure hK hkappa
  have hint1 : Integrable (fun θ : AddCircle (2 * π) ↦ (fourier (n : ℤ) θ).re)
      (abdiPhaseMeasure K kappa) :=
    (Complex.continuous_re.comp (fourier (n : ℤ)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun _ : AddCircle (2 * π) ↦ (1 : ℝ)) (abdiPhaseMeasure K kappa) :=
    integrable_const 1
  rw [← Int.natAbs_natCast n, ← integral_cos_abdiPhaseMeasure hK hkappa (n : ℤ)]
  calc
    ∫ θ, (fourier (n : ℤ) θ).re ∂abdiPhaseMeasure K kappa
      ≤ ∫ _θ, (1 : ℝ) ∂abdiPhaseMeasure K kappa := by
        refine integral_mono hint1 hint2 fun θ ↦ ?_
        have hnorm : ‖fourier (n : ℤ) θ‖ = 1 := by simp
        exact (Complex.re_le_norm (fourier (n : ℤ) θ)).trans_eq hnorm
    _ = 1 := by simp

/-- Folded-normal mean parameter `μ = N φ₁` for the sum of `N` Abdi-distributed unit phasors. -/
@[expose]
noncomputable def abdiPhasorMean (N : ℕ) (K kappa : ℝ) : ℝ :=
  (N : ℝ) * abdiTrigMoment K kappa 1

/-- Definitional unfolding lemma for `abdiPhasorMean`. -/
theorem abdiPhasorMean_def (N : ℕ) (K kappa : ℝ) :
    abdiPhasorMean N K kappa = (N : ℝ) * abdiTrigMoment K kappa 1 :=
  rfl

/-- Folded-normal variance parameter `σ² = (N / 2)(1 + φ₂ - 2 φ₁²)` for the sum of `N`
Abdi-distributed unit phasors. -/
@[expose]
noncomputable def abdiPhasorVar (N : ℕ) (K kappa : ℝ) : ℝ :=
  (N : ℝ) / 2 * (1 + abdiTrigMoment K kappa 2 - 2 * abdiTrigMoment K kappa 1 ^ 2)

/-- Definitional unfolding lemma for `abdiPhasorVar`. -/
theorem abdiPhasorVar_def (N : ℕ) (K kappa : ℝ) :
    abdiPhasorVar N K kappa =
      (N : ℝ) / 2 * (1 + abdiTrigMoment K kappa 2 - 2 * abdiTrigMoment K kappa 1 ^ 2) :=
  rfl

/-- Paper Proposition 1 expression `(N / 2) φ₂` omitting the `1 - 2 φ₁²` term present in
Appendix A. -/
@[expose]
noncomputable def abdiPhasorVarPaperEq21 (N : ℕ) (K kappa : ℝ) : ℝ :=
  (N : ℝ) / 2 * abdiTrigMoment K kappa 2

/-- Definitional unfolding lemma for `abdiPhasorVarPaperEq21`. -/
theorem abdiPhasorVarPaperEq21_def (N : ℕ) (K kappa : ℝ) :
    abdiPhasorVarPaperEq21 N K kappa = (N : ℝ) / 2 * abdiTrigMoment K kappa 2 :=
  rfl

/-- Exact algebraic difference between `abdiPhasorVarPaperEq21` and `abdiPhasorVar`. -/
theorem abdiPhasorVarPaperEq21_sub_abdiPhasorVar (N : ℕ) (K kappa : ℝ) :
    abdiPhasorVarPaperEq21 N K kappa - abdiPhasorVar N K kappa =
      (N : ℝ) / 2 * (2 * abdiTrigMoment K kappa 1 ^ 2 - 1) := by
  rw [abdiPhasorVarPaperEq21_def, abdiPhasorVar_def]
  ring

private lemma fourier_natCast_coe_eq (n : ℕ) (x : ℝ) :
    fourier (n : ℤ) (x : AddCircle (2 * π)) = Complex.exp (((n * x : ℝ) : ℂ) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

private lemma fourier_one_re_sq (θ : AddCircle (2 * π)) :
    (fourier 1 θ).re ^ 2 = (1 + (fourier 2 θ).re) / 2 := by
  induction θ using QuotientAddGroup.induction_on with | H x =>
  have h1 : fourier 1 (x : AddCircle (2 * π)) = Complex.exp ((x : ℂ) * Complex.I) := by
    simpa using fourier_natCast_coe_eq 1 x
  have h2 : fourier 2 (x : AddCircle (2 * π)) = Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I) := by
    simpa using fourier_natCast_coe_eq 2 x
  rw [h1, h2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul]
  ring

private lemma aestronglyMeasurable_fourier_one_re {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {Θ : Ω₀ → AddCircle (2 * π)}
    (hΘ : AEMeasurable Θ P) :
    AEStronglyMeasurable (fun ω ↦ (fourier 1 (Θ ω)).re) P :=
  ((Complex.continuous_re.comp (fourier 1).continuous).measurable.comp_aemeasurable
    hΘ).aestronglyMeasurable

private lemma norm_fourier_one_re_le (θ : AddCircle (2 * π)) : ‖(fourier 1 θ).re‖ ≤ 1 :=
  (Complex.abs_re_le_norm (fourier 1 θ)).trans_eq (by simp)

private lemma integrable_fourier_one_proj_mul {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsFiniteMeasure P] {Θ₁ Θ₂ : Ω₀ → AddCircle (2 * π)}
    (h₁ : AEMeasurable Θ₁ P) (h₂ : AEMeasurable Θ₂ P)
    {proj : ℂ → ℝ} (hc : Continuous proj) (hb : ∀ z : ℂ, ‖proj z‖ ≤ ‖z‖) :
    Integrable (fun ω ↦ proj (fourier 1 (Θ₁ ω)) * proj (fourier 1 (Θ₂ ω))) P :=
  Integrable.of_bound
    (((hc.comp (fourier 1).continuous).measurable.comp_aemeasurable h₁).aestronglyMeasurable.mul
      ((hc.comp (fourier 1).continuous).measurable.comp_aemeasurable h₂).aestronglyMeasurable)
    1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hp1 : |proj (fourier 1 (Θ₁ ω))| ≤ 1 := (hb _).trans_eq (by simp)
      have hp2 : |proj (fourier 1 (Θ₂ ω))| ≤ 1 := (hb _).trans_eq (by simp)
      exact (mul_le_mul hp1 hp2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))

private lemma integral_cos_sq_abdiPhaseMeasure {K kappa : ℝ} (hK : 0 ≤ K) (hkappa : 0 ≤ kappa) :
    ∫ θ : AddCircle (2 * π), (fourier 1 θ).re ^ 2 ∂abdiPhaseMeasure K kappa =
      (1 + abdiTrigMoment K kappa 2) / 2 := by
  have hp := isProbabilityMeasure_abdiPhaseMeasure hK hkappa
  have hint1 : Integrable (fun _ : AddCircle (2 * π) ↦ (1 : ℝ)) (abdiPhaseMeasure K kappa) :=
    integrable_const 1
  have hint2 : Integrable (fun θ : AddCircle (2 * π) ↦ (fourier 2 θ).re)
      (abdiPhaseMeasure K kappa) :=
    (Complex.continuous_re.comp (fourier 2).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsq_eq : (fun θ : AddCircle (2 * π) ↦ (fourier 1 θ).re ^ 2) =
      fun θ ↦ ((1 : ℝ) + (fourier 2 θ).re) / 2 := funext fourier_one_re_sq
  rw [hsq_eq, integral_div, integral_add hint1 hint2, integral_const, probReal_univ, one_smul,
    show ∫ θ, (fourier 2 θ).re ∂abdiPhaseMeasure K kappa = abdiTrigMoment K kappa 2 from
      integral_cos_abdiPhaseMeasure hK hkappa 2]

private lemma variance_fourier_one_re_abdiPhaseMeasure {K kappa : ℝ} (hK : 0 ≤ K)
    (hkappa : 0 ≤ kappa) :
    variance (fun θ : AddCircle (2 * π) ↦ (fourier 1 θ).re) (abdiPhaseMeasure K kappa) =
      (1 + abdiTrigMoment K kappa 2 - 2 * abdiTrigMoment K kappa 1 ^ 2) / 2 := by
  have hp := isProbabilityMeasure_abdiPhaseMeasure hK hkappa
  set f : AddCircle (2 * π) → ℝ := fun θ ↦ (fourier 1 θ).re
  have hf_cont : Continuous f := Complex.continuous_re.comp (fourier 1).continuous
  have hf2 : MemLp f 2 (abdiPhaseMeasure K kappa) :=
    (memLp_two_iff_integrable_sq hf_cont.aestronglyMeasurable).mpr
      ((hf_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hE1 : ∫ θ, f θ ∂abdiPhaseMeasure K kappa = abdiTrigMoment K kappa 1 :=
    integral_cos_abdiPhaseMeasure hK hkappa 1
  have hE2 : ∫ θ, (f ^ 2) θ ∂abdiPhaseMeasure K kappa = (1 + abdiTrigMoment K kappa 2) / 2 :=
    integral_cos_sq_abdiPhaseMeasure hK hkappa
  rw [variance_eq_sub hf2]
  change (∫ θ, (f ^ 2) θ ∂abdiPhaseMeasure K kappa) -
    (∫ θ, f θ ∂abdiPhaseMeasure K kappa) ^ 2 = _
  rw [hE1, hE2]
  ring

/-- Nonnegativity of `abdiPhasorVar N K kappa` for `0 ≤ K` and `0 ≤ kappa`. -/
theorem abdiPhasorVar_nonneg (N : ℕ) {K kappa : ℝ} (hK : 0 ≤ K) (hkappa : 0 ≤ kappa) :
    0 ≤ abdiPhasorVar N K kappa := by
  have hvar := variance_fourier_one_re_abdiPhaseMeasure hK hkappa
  have hv_nn : 0 ≤ (1 + abdiTrigMoment K kappa 2 - 2 * abdiTrigMoment K kappa 1 ^ 2) / 2 :=
    hvar ▸ variance_nonneg _ _
  rw [abdiPhasorVar_def]
  have h2 : 0 ≤ 1 + abdiTrigMoment K kappa 2 - 2 * abdiTrigMoment K kappa 1 ^ 2 := by linarith
  positivity

/-- Strict positivity of `abdiPhasorVar N K kappa` for `0 < N`, `0 ≤ K`, and `0 ≤ kappa`. -/
theorem abdiPhasorVar_pos {N : ℕ} {K kappa : ℝ} (hN : 0 < N) (hK : 0 ≤ K) (hkappa : 0 ≤ kappa) :
    0 < abdiPhasorVar N K kappa := by
  have hp := isProbabilityMeasure_abdiPhaseMeasure hK hkappa
  set f : AddCircle (2 * π) → ℝ := fun θ ↦ (fourier 1 θ).re
  have hf_cont : Continuous f := Complex.continuous_re.comp (fourier 1).continuous
  have hf2 : MemLp f 2 (abdiPhaseMeasure K kappa) :=
    (memLp_two_iff_integrable_sq hf_cont.aestronglyMeasurable).mpr
      ((hf_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hf0 : f (0 : AddCircle (2 * π)) = 1 := by
    simp [f]
  have hfpi : f ((π : ℝ) : AddCircle (2 * π)) = -1 := by
    have h1 : fourier 1 ((π : ℝ) : AddCircle (2 * π)) = Complex.exp ((π : ℂ) * Complex.I) := by
      simpa using fourier_natCast_coe_eq 1 π
    change (fourier 1 ((π : ℝ) : AddCircle (2 * π))).re = -1
    rw [h1, Complex.exp_ofReal_mul_I_re, Real.cos_pi]
  have hvar_pos : 0 < variance f (abdiPhaseMeasure K kappa) :=
    variance_pos_of_continuous_of_ne hf_cont hf2 (x₁ := 0) (x₂ := (π : ℝ))
      (by rw [hf0, hfpi]; norm_num)
      fun U hU hmem ↦ abdiPhaseMeasure_pos_of_isOpen hK hkappa hU
        (by rcases hmem with h | h <;> exact ⟨_, h⟩)
  rw [variance_fourier_one_re_abdiPhaseMeasure hK hkappa] at hvar_pos
  rw [abdiPhasorVar_def]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  nlinarith

/-- Nonnegativity of `abdiPhasorMean N K kappa` for `0 ≤ K` and `0 ≤ kappa`. -/
theorem abdiPhasorMean_nonneg (N : ℕ) {K kappa : ℝ} (hK : 0 ≤ K) (hkappa : 0 ≤ kappa) :
    0 ≤ abdiPhasorMean N K kappa := by
  rw [abdiPhasorMean_def]
  exact mul_nonneg (Nat.cast_nonneg N) (abdiTrigMoment_nonneg hK hkappa 1)

/-- Exact expectation of the real part of a sum of `N` independent Abdi-distributed unit phasors:
`E[∑ i, Re(exp(j Θ_i))] = abdiPhasorMean N K kappa`. -/
theorem integral_sum_cos_abdiPhase {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (N : ℕ) {K kappa : ℝ} (hK : 0 ≤ K) (hkappa : 0 ≤ kappa)
    {Θ : Fin N → Ω₀ → AddCircle (2 * π)} (hindep : iIndepFun Θ P)
    (hΘ : ∀ i, HasLaw (Θ i) (abdiPhaseMeasure K kappa) P) :
    ∫ ω, (∑ i, (fourier 1 (Θ i ω)).re) ∂P = abdiPhasorMean N K kappa := by
  have hp := hindep.isProbabilityMeasure
  have hint : ∀ i : Fin N, Integrable (fun ω ↦ (fourier 1 (Θ i ω)).re) P := fun i ↦
    Integrable.of_bound (aestronglyMeasurable_fourier_one_re (hΘ i).aemeasurable) 1
      (ae_of_all _ fun ω ↦ norm_fourier_one_re_le (Θ i ω))
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  have hterm : ∀ i : Fin N, ∫ ω, (fourier 1 (Θ i ω)).re ∂P = abdiTrigMoment K kappa 1 := fun i ↦
    ((hΘ i).integral_comp
      (Continuous.aestronglyMeasurable (Complex.continuous_re.comp (fourier 1).continuous))).trans
      (integral_cos_abdiPhaseMeasure hK hkappa 1)
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, abdiPhasorMean_def]

/-- Exact variance of the real part of a sum of `N` independent Abdi-distributed unit phasors:
`Var(∑ i, Re(exp(j Θ_i))) = abdiPhasorVar N K kappa`. -/
theorem variance_sum_cos_abdiPhase {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (N : ℕ) {K kappa : ℝ} (hK : 0 ≤ K) (hkappa : 0 ≤ kappa)
    {Θ : Fin N → Ω₀ → AddCircle (2 * π)} (hindep : iIndepFun Θ P)
    (hΘ : ∀ i, HasLaw (Θ i) (abdiPhaseMeasure K kappa) P) :
    variance (fun ω ↦ ∑ i, (fourier 1 (Θ i ω)).re) P = abdiPhasorVar N K kappa := by
  have hp := hindep.isProbabilityMeasure
  set Y : Fin N → Ω₀ → ℝ := fun i ω ↦ (fourier 1 (Θ i ω)).re
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin N)), MemLp (Y i) 2 P := fun i _ ↦
    MemLp.of_bound (aestronglyMeasurable_fourier_one_re (hΘ i).aemeasurable) (1 : ℝ)
      (ae_of_all _ fun ω ↦ norm_fourier_one_re_le (Θ i ω))
  have hpair : Set.Pairwise ↑(Finset.univ : Finset (Fin N)) fun i j ↦ Y i ⟂ᵢ[P] Y j :=
    fun i _ j _ hij ↦ (hindep.indepFun hij).comp
      (Complex.continuous_re.comp (fourier 1).continuous).measurable
      (Complex.continuous_re.comp (fourier 1).continuous).measurable
  have hvar_sum : variance (fun ω ↦ ∑ i, Y i ω) P = ∑ i : Fin N, variance (Y i) P := by
    convert IndepFun.variance_sum hmem hpair
    simp [Y]
  have hvar_i : ∀ i : Fin N, variance (Y i) P =
      (1 + abdiTrigMoment K kappa 2 - 2 * abdiTrigMoment K kappa 1 ^ 2) / 2 := by
    intro i
    have hE1 : ∫ ω, Y i ω ∂P = abdiTrigMoment K kappa 1 :=
      ((hΘ i).integral_comp
        (Continuous.aestronglyMeasurable (Complex.continuous_re.comp (fourier 1).continuous))).trans
        (integral_cos_abdiPhaseMeasure hK hkappa 1)
    have hE2 : ∫ ω, (Y i ^ 2) ω ∂P = (1 + abdiTrigMoment K kappa 2) / 2 := by
      simpa only [Pi.pow_apply, Function.comp_def, Y] using
        ((hΘ i).integral_comp (Continuous.aestronglyMeasurable
          ((Complex.continuous_re.comp (fourier 1).continuous).pow 2))).trans
          (integral_cos_sq_abdiPhaseMeasure hK hkappa)
    rw [variance_eq_sub (hmem i (Finset.mem_univ i))]
    change (∫ ω, (Y i ^ 2) ω ∂P) - (∫ ω, Y i ω ∂P) ^ 2 = _
    rw [hE1, hE2]
    ring
  rw [hvar_sum, Finset.sum_congr rfl fun i _ ↦ hvar_i i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, abdiPhasorVar_def]
  ring

/-- Exact second moment `E[‖∑ i, exp(j Θ_i)‖²] = N + N (N - 1) φ₁²` of the complex phasor sum
for `N` independent Abdi-distributed phase variables. -/
theorem integral_normSq_sum_phasor_abdiPhase {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (N : ℕ) {K kappa : ℝ} (hK : 0 ≤ K) (hkappa : 0 ≤ kappa)
    {Θ : Fin N → Ω₀ → AddCircle (2 * π)} (hindep : iIndepFun Θ P)
    (hΘ : ∀ i, HasLaw (Θ i) (abdiPhaseMeasure K kappa) P) :
    ∫ ω, ‖∑ i, fourier 1 (Θ i ω)‖ ^ 2 ∂P =
      (N : ℝ) + (N : ℝ) * ((N : ℝ) - 1) * abdiTrigMoment K kappa 1 ^ 2 := by
  have hp := hindep.isProbabilityMeasure
  have hpμ := isProbabilityMeasure_abdiPhaseMeasure hK hkappa
  have him0 : ∫ θ, (fourier 1 θ).im ∂abdiPhaseMeasure K kappa = 0 := by
    have hint : Integrable (fourier 1) (abdiPhaseMeasure K kappa) :=
      (fourier 1).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have him : ∫ θ, RCLike.im (fourier 1 θ) ∂abdiPhaseMeasure K kappa =
        RCLike.im (∫ θ, fourier 1 θ ∂abdiPhaseMeasure K kappa) :=
      integral_im hint
    simpa only [RCLike.im_to_complex, integral_fourier_abdiPhaseMeasure hK hkappa 1,
      Complex.ofReal_im] using him
  have hexpand : ∀ ω : Ω₀, ‖∑ i : Fin N, fourier 1 (Θ i ω)‖ ^ 2 =
      (∑ i : Fin N, ∑ j : Fin N, (fourier 1 (Θ i ω)).re * (fourier 1 (Θ j ω)).re) +
        (∑ i : Fin N, ∑ j : Fin N, (fourier 1 (Θ i ω)).im * (fourier 1 (Θ j ω)).im) := by
    intro ω
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
      Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum Finset.univ _ _
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum Finset.univ _ _
  have hint_re : ∀ i j : Fin N,
      Integrable (fun ω ↦ (fourier 1 (Θ i ω)).re * (fourier 1 (Θ j ω)).re) P := fun i j ↦
    integrable_fourier_one_proj_mul (hΘ i).aemeasurable (hΘ j).aemeasurable
      Complex.continuous_re Complex.abs_re_le_norm
  have hint_im : ∀ i j : Fin N,
      Integrable (fun ω ↦ (fourier 1 (Θ i ω)).im * (fourier 1 (Θ j ω)).im) P := fun i j ↦
    integrable_fourier_one_proj_mul (hΘ i).aemeasurable (hΘ j).aemeasurable
      Complex.continuous_im Complex.abs_im_le_norm
  simp_rw [hexpand]
  rw [integral_add
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_re i j)
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_im i j),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_re i j,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_im i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint_re _ j,
    integral_finsetSum _ fun j _ ↦ hint_im _ j, ← Finset.sum_add_distrib]
  have hterm : ∀ i j : Fin N,
      (∫ ω, (fourier 1 (Θ i ω)).re * (fourier 1 (Θ j ω)).re ∂P) +
        (∫ ω, (fourier 1 (Θ i ω)).im * (fourier 1 (Θ j ω)).im ∂P) =
      if i = j then 1 else abdiTrigMoment K kappa 1 ^ 2 := by
    intro i j
    split_ifs with hij
    · subst hij
      rw [← integral_add (hint_re i i) (hint_im i i)]
      have h1 : ∀ ω : Ω₀,
          (fourier 1 (Θ i ω)).re * (fourier 1 (Θ i ω)).re +
            (fourier 1 (Θ i ω)).im * (fourier 1 (Θ i ω)).im = 1 := fun ω ↦ by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
        simp
      simp_rw [h1, integral_const, probReal_univ, smul_eq_mul, mul_one]
    · have hind_re := (hindep.indepFun hij).comp
        (Complex.continuous_re.comp (fourier 1).continuous).measurable
        (Complex.continuous_re.comp (fourier 1).continuous).measurable
      have hind_im := (hindep.indepFun hij).comp
        (Complex.continuous_im.comp (fourier 1).continuous).measurable
        (Complex.continuous_im.comp (fourier 1).continuous).measurable
      have hre_prod := hind_re.integral_fun_mul_eq_mul_integral
        (aestronglyMeasurable_fourier_one_re (hΘ i).aemeasurable)
        (aestronglyMeasurable_fourier_one_re (hΘ j).aemeasurable)
      have him_prod := hind_im.integral_fun_mul_eq_mul_integral
        ((Complex.continuous_im.comp (fourier 1).continuous).measurable.comp_aemeasurable
          (hΘ i).aemeasurable).aestronglyMeasurable
        ((Complex.continuous_im.comp (fourier 1).continuous).measurable.comp_aemeasurable
          (hΘ j).aemeasurable).aestronglyMeasurable
      simp only [Function.comp_def] at hre_prod him_prod
      have hre_i : (∫ ω, (fourier 1 (Θ i ω)).re ∂P) = abdiTrigMoment K kappa 1 :=
        ((hΘ i).integral_comp (Continuous.aestronglyMeasurable
          (Complex.continuous_re.comp (fourier 1).continuous))).trans
          (integral_cos_abdiPhaseMeasure hK hkappa 1)
      have hre_j : (∫ ω, (fourier 1 (Θ j ω)).re ∂P) = abdiTrigMoment K kappa 1 :=
        ((hΘ j).integral_comp (Continuous.aestronglyMeasurable
          (Complex.continuous_re.comp (fourier 1).continuous))).trans
          (integral_cos_abdiPhaseMeasure hK hkappa 1)
      have him_i : (∫ ω, (fourier 1 (Θ i ω)).im ∂P) = 0 :=
        ((hΘ i).integral_comp (Continuous.aestronglyMeasurable
          (Complex.continuous_im.comp (fourier 1).continuous))).trans him0
      change (∫ ω, (fourier 1 (Θ i ω)).re * (fourier 1 (Θ j ω)).re ∂P) +
        (∫ ω, (fourier 1 (Θ i ω)).im * (fourier 1 (Θ j ω)).im ∂P) = _
      rw [hre_prod, him_prod, hre_i, hre_j, him_i, zero_mul, add_zero, sq]
  simp_rw [hterm]
  have hinner : ∀ i : Fin N,
      (∑ j : Fin N, if i = j then (1 : ℝ) else abdiTrigMoment K kappa 1 ^ 2) =
        1 + ((N : ℝ) - 1) * abdiTrigMoment K kappa 1 ^ 2 := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl]
    have hconst : ∑ x ∈ Finset.univ.erase i,
        (if i = x then (1 : ℝ) else abdiTrigMoment K kappa 1 ^ 2) =
        ∑ _x ∈ Finset.univ.erase i, abdiTrigMoment K kappa 1 ^ 2 :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx).symm
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Nat.pos_of_ne_zero (Fin.pos i).ne'), Nat.cast_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Error-function expression `(erf((x + μ) / √(2 σ²)) + erf((x - μ) / √(2 σ²))) / 2` for the
folded-normal CDF with mean `mu` and variance `sigma2`. -/
@[expose]
noncomputable def foldedNormalCdfExpr (mu sigma2 x : ℝ) : ℝ :=
  (TauCeti.Real.erf ((x + mu) / √(2 * sigma2)) +
    TauCeti.Real.erf ((x - mu) / √(2 * sigma2))) / 2

/-- Definitional unfolding lemma for `foldedNormalCdfExpr`. -/
theorem foldedNormalCdfExpr_def (mu sigma2 x : ℝ) :
    foldedNormalCdfExpr mu sigma2 x =
      (TauCeti.Real.erf ((x + mu) / √(2 * sigma2)) +
        TauCeti.Real.erf ((x - mu) / √(2 * sigma2))) / 2 :=
  rfl

/-- For `0 < sigma2` and `0 ≤ x`, the CDF of `foldedNormalMeasure mu √sigma2` equals
`foldedNormalCdfExpr mu sigma2 x`. -/
theorem cdf_foldedNormalMeasure_eq_foldedNormalCdfExpr {mu sigma2 x : ℝ}
    (hsigma2 : 0 < sigma2) (hx : 0 ≤ x) :
    cdf (TauCeti.Probability.foldedNormalMeasure mu √sigma2) x =
      foldedNormalCdfExpr mu sigma2 x := by
  rw [TauCeti.Probability.cdf_foldedNormalMeasure_eq_erf_of_nonneg (Real.sqrt_pos.mpr hsigma2) hx,
    foldedNormalCdfExpr_def, ← Real.sqrt_mul zero_le_two sigma2, add_comm]

/-! ### 3. Nakagami-m Sum Two-Moment Gamma Matching -/

/-- Gamma shape parameter `k_PS = N (Γ(m + 1/2) / Γ(m))² / (m - (Γ(m + 1/2) / Γ(m))²)` for the
sum of `N` i.i.d. Nakagami-`m` random variables. -/
@[expose]
noncomputable def nakagamiSumShape (N : ℕ) (m : ℝ) : ℝ :=
  (N : ℝ) * (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 /
    (m - (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2)

/-- Definitional unfolding lemma for `nakagamiSumShape`. -/
theorem nakagamiSumShape_def (N : ℕ) (m : ℝ) :
    nakagamiSumShape N m =
      (N : ℝ) * (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 /
        (m - (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2) :=
  rfl

/-- Gamma scale parameter `θ_PS = √(Ω Γ(m)²) (√m - (Γ(m + 1/2) / Γ(m))² / √m) / Γ(m + 1/2)` for
the sum of i.i.d. Nakagami-`(m, Ω)` random variables. -/
@[expose]
noncomputable def nakagamiSumScale (m Omega : ℝ) : ℝ :=
  √(Omega * Real.Gamma m ^ 2) *
    (√m - (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 / √m) / Real.Gamma (m + 1 / 2)

/-- Definitional unfolding lemma for `nakagamiSumScale`. -/
theorem nakagamiSumScale_def (m Omega : ℝ) :
    nakagamiSumScale m Omega =
      √(Omega * Real.Gamma m ^ 2) *
        (√m - (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 / √m) / Real.Gamma (m + 1 / 2) :=
  rfl

/-- Strict Gamma ratio inequality `(Γ(m + 1/2) / Γ(m))² < m` for `0 < m`, deduced from strict
positivity of the variance of `nakagamiMeasure m 1`. -/
theorem gamma_add_half_div_gamma_sq_lt {m : ℝ} (hm : 0 < m) :
    (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 < m := by
  have hp := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm zero_lt_one
  have hid2 : MemLp id 2 (TauCeti.Probability.nakagamiMeasure m 1) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (TauCeti.Probability.integrable_pow_nakagamiMeasure m 1 2)
  have hvar_pos : 0 < variance id (TauCeti.Probability.nakagamiMeasure m 1) := by
    refine variance_pos_of_continuous_of_ne continuous_id hid2 (x₁ := 0) (x₂ := 1) zero_ne_one
      fun U hU hmem ↦ ?_
    rcases hmem with h0 | h1
    · exact measure_pos_of_mem_support_of_isOpen hU h0
        (by simp [TauCeti.Probability.support_nakagamiMeasure m 1, hm])
    · exact measure_pos_of_mem_support_of_isOpen hU h1
        (by simp [TauCeti.Probability.support_nakagamiMeasure m 1, hm])
  rw [TauCeti.Probability.variance_id_nakagamiMeasure hm zero_lt_one, one_mul, sub_pos,
    div_lt_one hm] at hvar_pos
  exact hvar_pos

/-- Positivity of `nakagamiSumShape N m` for `0 < N` and `0 < m`. -/
theorem nakagamiSumShape_pos {N : ℕ} {m : ℝ} (hN : 0 < N) (hm : 0 < m) :
    0 < nakagamiSumShape N m := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hG1 : 0 < Real.Gamma (m + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG0 : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
  have hsub : 0 < m - (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 :=
    sub_pos.mpr (gamma_add_half_div_gamma_sq_lt hm)
  rw [nakagamiSumShape_def]
  positivity

/-- Positivity of `nakagamiSumScale m Omega` for `0 < m` and `0 < Omega`. -/
theorem nakagamiSumScale_pos {m Omega : ℝ} (hm : 0 < m) (hOmega : 0 < Omega) :
    0 < nakagamiSumScale m Omega := by
  have hG1 : 0 < Real.Gamma (m + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG0 : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
  have hsqrtm : 0 < √m := Real.sqrt_pos.mpr hm
  have hsub : (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 / √m < √m := by
    rw [div_lt_iff₀ hsqrtm, ← sq, Real.sq_sqrt hm.le]
    exact gamma_add_half_div_gamma_sq_lt hm
  rw [nakagamiSumScale_def]
  exact div_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos hOmega (sq_pos_of_pos hG0)))
    (sub_pos.mpr hsub)) hG1

private lemma nakagamiSumScale_eq {m Omega : ℝ} (hm : 0 < m) (hOmega : 0 < Omega) :
    nakagamiSumScale m Omega =
      √(Omega / m) * (m - (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2) /
        (Real.Gamma (m + 1 / 2) / Real.Gamma m) := by
  have hG0 : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hG1 : Real.Gamma (m + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsqrtm : √m ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  rw [nakagamiSumScale_def, Real.sqrt_mul hOmega.le, Real.sqrt_sq (Real.Gamma_pos_of_pos hm).le,
    Real.sqrt_div hOmega.le]
  have hm_sq : √m ^ 2 = m := Real.sq_sqrt hm.le
  calc
    √Omega * Real.Gamma m * (√m - (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 / √m) /
        Real.Gamma (m + 1 / 2)
      = √Omega / √m * (√m ^ 2 - (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2) /
          (Real.Gamma (m + 1 / 2) / Real.Gamma m) := by
        field_simp [hG0, hG1, hsqrtm]
    _ = √Omega / √m * (m - (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2) /
          (Real.Gamma (m + 1 / 2) / Real.Gamma m) := by
        rw [hm_sq]

/-- First-moment matching identity `k_PS * θ_PS = N √(Ω / m) Γ(m + 1/2) / Γ(m)`. -/
theorem nakagamiSumShape_mul_nakagamiSumScale (N : ℕ) {m Omega : ℝ} (hm : 0 < m)
    (hOmega : 0 < Omega) :
    nakagamiSumShape N m * nakagamiSumScale m Omega =
      (N : ℝ) * √(Omega / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m := by
  have hr : Real.Gamma (m + 1 / 2) / Real.Gamma m ≠ 0 :=
    div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne' (Real.Gamma_pos_of_pos hm).ne'
  have hsub : m - (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 ≠ 0 :=
    (sub_pos.mpr (gamma_add_half_div_gamma_sq_lt hm)).ne'
  rw [nakagamiSumShape_def, nakagamiSumScale_eq hm hOmega,
    mul_div_assoc ((N : ℝ) * √(Omega / m))]
  generalize Real.Gamma (m + 1 / 2) / Real.Gamma m = r at hr hsub ⊢
  field_simp [hr, hsub]

/-- Second central-moment matching identity
`k_PS * θ_PS² = N Ω (1 - (Γ(m + 1/2) / Γ(m))² / m)`. -/
theorem nakagamiSumShape_mul_nakagamiSumScale_sq (N : ℕ) {m Omega : ℝ} (hm : 0 < m)
    (hOmega : 0 < Omega) :
    nakagamiSumShape N m * nakagamiSumScale m Omega ^ 2 =
      (N : ℝ) * Omega * (1 - (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 / m) := by
  have hr : Real.Gamma (m + 1 / 2) / Real.Gamma m ≠ 0 :=
    div_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne' (Real.Gamma_pos_of_pos hm).ne'
  have hsub : m - (Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 ≠ 0 :=
    (sub_pos.mpr (gamma_add_half_div_gamma_sq_lt hm)).ne'
  rw [nakagamiSumShape_def, nakagamiSumScale_eq hm hOmega, Real.sqrt_div hOmega.le]
  generalize Real.Gamma (m + 1 / 2) / Real.Gamma m = r at hr hsub ⊢
  rw [div_pow, mul_pow, div_pow, Real.sq_sqrt hOmega.le, Real.sq_sqrt hm.le]
  field_simp [hr, hsub, hm.ne']

/-- Regularized and lower incomplete Gamma CDF identity
`cdf (gammaMeasure a r) x = γ(a, r x) / Γ(a)` for `0 < a` and `0 < r`. -/
theorem cdf_gammaMeasure_eq_div_Gamma {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    cdf (gammaMeasure a r) x =
      TauCeti.lowerIncompleteGamma a (r * x) / Real.Gamma a := by
  rw [TauCeti.Probability.cdf_gammaMeasure_eq ha hr, TauCeti.regularizedGamma_eq_div]

/-! ### 4. Yacoub Fourth-Order Nakagami-m Sum Moment Matching -/

/-- Second moment `Ω_es(N) = N (Ω + (N - 1) (√(Ω / m) Γ(m + 1/2) / Γ(m))²)` of the sum of `N`
i.i.d. Nakagami-`(m, Ω)` random variables. -/
@[expose]
noncomputable def esSecondMoment (N : ℕ) (m Omega : ℝ) : ℝ :=
  (N : ℝ) * (Omega + ((N : ℝ) - 1) * (√(Omega / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2)

/-- Definitional unfolding lemma for `esSecondMoment`. -/
theorem esSecondMoment_def (N : ℕ) (m Omega : ℝ) :
    esSecondMoment N m Omega =
      (N : ℝ) *
        (Omega + ((N : ℝ) - 1) * (√(Omega / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2) :=
  rfl

/-- Fourth moment `f(u, N)` of the sum of `N` i.i.d. Nakagami-`(m, Ω)` random variables. -/
@[expose]
noncomputable def esFourthMoment (N : ℕ) (m Omega : ℝ) : ℝ :=
  let mu1 := √(Omega / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m
  let mu2 := Omega
  let mu3 := (Omega / m) ^ ((3 : ℝ) / 2) * Real.Gamma (m + 3 / 2) / Real.Gamma m
  let mu4 := (Omega / m) ^ 2 * Real.Gamma (m + 2) / Real.Gamma m
  (N : ℝ) * (mu4 + 4 * ((N : ℝ) - 1) * mu3 * mu1 + 3 * ((N : ℝ) - 1) * mu2 ^ 2 +
    6 * ((N : ℝ) - 1) * ((N : ℝ) - 2) * mu2 * mu1 ^ 2 +
    ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) * mu1 ^ 4)

/-- Definitional unfolding lemma for `esFourthMoment`. -/
theorem esFourthMoment_def (N : ℕ) (m Omega : ℝ) :
    esFourthMoment N m Omega =
      let mu1 := √(Omega / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m
      let mu2 := Omega
      let mu3 := (Omega / m) ^ ((3 : ℝ) / 2) * Real.Gamma (m + 3 / 2) / Real.Gamma m
      let mu4 := (Omega / m) ^ 2 * Real.Gamma (m + 2) / Real.Gamma m
      (N : ℝ) * (mu4 + 4 * ((N : ℝ) - 1) * mu3 * mu1 + 3 * ((N : ℝ) - 1) * mu2 ^ 2 +
        6 * ((N : ℝ) - 1) * ((N : ℝ) - 2) * mu2 * mu1 ^ 2 +
        ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) * mu1 ^ 4) :=
  rfl

/-- Yacoub shape parameter `m_es = Ω_es(N)² / (f(u, N) - Ω_es(N)²)` for the fourth-order
Nakagami-`m` sum approximation. -/
@[expose]
noncomputable def esShape (N : ℕ) (m Omega : ℝ) : ℝ :=
  esSecondMoment N m Omega ^ 2 / (esFourthMoment N m Omega - esSecondMoment N m Omega ^ 2)

/-- Definitional unfolding lemma for `esShape`. -/
theorem esShape_def (N : ℕ) (m Omega : ℝ) :
    esShape N m Omega =
      esSecondMoment N m Omega ^ 2 / (esFourthMoment N m Omega - esSecondMoment N m Omega ^ 2) :=
  rfl

private lemma integrable_nakagami_pow {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {m Omega : ℝ} {Y : Ω₀ → ℝ} (hY : HasLaw Y (TauCeti.Probability.nakagamiMeasure m Omega) P)
    (k : ℕ) :
    Integrable (fun ω ↦ Y ω ^ k) P :=
  hY.integrable_fun_comp (TauCeti.Probability.integrable_pow_nakagamiMeasure m Omega k)

private lemma integrable_nakagami_mul₂ {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {m Omega : ℝ} {Y₁ Y₂ : Ω₀ → ℝ}
    (hY₁ : HasLaw Y₁ (TauCeti.Probability.nakagamiMeasure m Omega) P)
    (hY₂ : HasLaw Y₂ (TauCeti.Probability.nakagamiMeasure m Omega) P) :
    Integrable (fun ω ↦ Y₁ ω * Y₂ ω) P := by
  refine ((integrable_nakagami_pow hY₁ 2).add (integrable_nakagami_pow hY₂ 2)).mono'
    ((hY₁.aemeasurable.mul hY₂.aemeasurable).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|Y₁ ω| - |Y₂ ω|), abs_mul (Y₁ ω) (Y₂ ω),
    sq_abs (Y₁ ω), sq_abs (Y₂ ω)]

private lemma integrable_nakagami_mul₄ {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {m Omega : ℝ} {Y₁ Y₂ Y₃ Y₄ : Ω₀ → ℝ}
    (hY₁ : HasLaw Y₁ (TauCeti.Probability.nakagamiMeasure m Omega) P)
    (hY₂ : HasLaw Y₂ (TauCeti.Probability.nakagamiMeasure m Omega) P)
    (hY₃ : HasLaw Y₃ (TauCeti.Probability.nakagamiMeasure m Omega) P)
    (hY₄ : HasLaw Y₄ (TauCeti.Probability.nakagamiMeasure m Omega) P) :
    Integrable (fun ω ↦ Y₁ ω * Y₂ ω * Y₃ ω * Y₄ ω) P := by
  have hm : AEMeasurable (fun ω ↦ Y₁ ω * Y₂ ω * Y₃ ω * Y₄ ω) P :=
    ((hY₁.aemeasurable.mul hY₂.aemeasurable).mul hY₃.aemeasurable).mul hY₄.aemeasurable
  refine ((((integrable_nakagami_pow hY₁ 4).add (integrable_nakagami_pow hY₂ 4)).add
    (integrable_nakagami_pow hY₃ 4)).add (integrable_nakagami_pow hY₄ 4)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply, Pi.add_apply, Pi.add_apply]
  set a := Y₁ ω
  set b := Y₂ ω
  set c := Y₃ ω
  set d := Y₄ ω
  have h1 : |a * b * c * d| = |a * b| * |c * d| := by
    rw [mul_assoc (a * b) c d, abs_mul]
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2),
    sq_nonneg (|a * b| - |c * d|), sq_abs (a * b), sq_abs (c * d)]

private lemma finset_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, f i * f j := by
  rw [sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum s (fun j ↦ f j) (f i)

private lemma finset_sum_pow_four {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 4 =
      ∑ i₁ ∈ s, ∑ i₂ ∈ s, ∑ i₃ ∈ s, ∑ i₄ ∈ s, f i₁ * f i₂ * f i₃ * f i₄ := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, finset_sum_sq, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₄ _ ↦ ?_
  ring

/-- Exact second moment of the sum of `N` independent Nakagami-`(m, Ω)` random variables. -/
theorem integral_sum_sq_nakagami {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (N : ℕ) {m Omega : ℝ} (hm : 0 < m) (hOmega : 0 < Omega)
    {X : Fin N → Ω₀ → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (TauCeti.Probability.nakagamiMeasure m Omega) P) :
    ∫ ω, (∑ i, X i ω) ^ 2 ∂P = esSecondMoment N m Omega := by
  have hp := hindep.isProbabilityMeasure
  have hsq_eq : (fun ω ↦ (∑ i, X i ω) ^ 2) =
      fun ω ↦ ∑ i : Fin N, ∑ j : Fin N, X i ω * X j ω := by
    ext ω
    exact finset_sum_sq Finset.univ (fun i ↦ X i ω)
  rw [hsq_eq, integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ integrable_nakagami_mul₂ (hX i) (hX j)]
  have hterm : ∀ i j : Fin N, ∫ ω, X i ω * X j ω ∂P =
      if i = j then Omega
      else (√(Omega / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 := by
    intro i j
    split_ifs with hij
    · subst hij
      simpa only [Function.comp_def, sq] using (hX i).integral_comp
        (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2))
        |>.trans (TauCeti.Probability.integral_sq_nakagamiMeasure hm hOmega)
    · rw [(hindep.indepFun hij).integral_fun_mul_eq_mul_integral
        (hX i).aemeasurable.aestronglyMeasurable (hX j).aemeasurable.aestronglyMeasurable]
      change (∫ ω, X i ω ∂P) * (∫ ω, X j ω ∂P) = _
      rw [(hX i).integral_eq, (hX j).integral_eq,
        TauCeti.Probability.integral_id_nakagamiMeasure hm hOmega, sq]
  simp_rw [integral_finsetSum _ fun j _ ↦ integrable_nakagami_mul₂ (hX _) (hX j), hterm]
  have hinner : ∀ i : Fin N,
      (∑ j : Fin N, if i = j then Omega
        else (√(Omega / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2) =
      Omega + ((N : ℝ) - 1) *
        (√(Omega / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl]
    have hconst : ∑ x ∈ Finset.univ.erase i,
        (if i = x then Omega
          else (√(Omega / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2) =
        ∑ _x ∈ Finset.univ.erase i,
          (√(Omega / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m) ^ 2 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hx).symm]
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Nat.pos_of_ne_zero (Fin.pos i).ne'), Nat.cast_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    esSecondMoment_def]

private lemma sum_four_partition_eval (N : ℕ) (mu1 mu2 mu3 mu4 : ℝ)
    (M : Fin N → Fin N → Fin N → Fin N → ℝ)
    (h4 : ∀ a, M a a a a = mu4)
    (h31_1 : ∀ a b, a ≠ b → M a a a b = mu3 * mu1)
    (h31_2 : ∀ a b, a ≠ b → M a a b a = mu3 * mu1)
    (h31_3 : ∀ a b, a ≠ b → M a b a a = mu3 * mu1)
    (h31_4 : ∀ a b, a ≠ b → M b a a a = mu3 * mu1)
    (h22_1 : ∀ a b, a ≠ b → M a a b b = mu2 ^ 2)
    (h22_2 : ∀ a b, a ≠ b → M a b a b = mu2 ^ 2)
    (h22_3 : ∀ a b, a ≠ b → M a b b a = mu2 ^ 2)
    (h211_1 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → M a a b c = mu2 * mu1 ^ 2)
    (h211_2 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → M a b a c = mu2 * mu1 ^ 2)
    (h211_3 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → M a b c a = mu2 * mu1 ^ 2)
    (h211_4 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → M b a a c = mu2 * mu1 ^ 2)
    (h211_5 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → M b a c a = mu2 * mu1 ^ 2)
    (h211_6 : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → M b c a a = mu2 * mu1 ^ 2)
    (h1111 : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      M a b c d = mu1 ^ 4) :
    (∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N, ∑ i₄ : Fin N, M i₁ i₂ i₃ i₄) =
      (N : ℝ) * (mu4 + 4 * ((N : ℝ) - 1) * mu3 * mu1 + 3 * ((N : ℝ) - 1) * mu2 ^ 2 +
        6 * ((N : ℝ) - 1) * ((N : ℝ) - 2) * mu2 * mu1 ^ 2 +
        ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) * mu1 ^ 4) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hsum_sdiff : ∀ s : Finset (Fin N),
      (∑ _x ∈ Finset.univ \ s, (1 : ℝ)) = (N : ℝ) - s.card := fun s ↦ by
    rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_sub (s.card_le_univ.trans_eq (Fintype.card_fin N))]
  have hsum1 : ∀ a : Fin N, (∑ _x ∈ Finset.univ.erase a, (1 : ℝ)) = (N : ℝ) - 1 := fun a ↦ by
    rw [← Finset.sdiff_singleton_eq_erase, hsum_sdiff {a}, Finset.card_singleton, Nat.cast_one]
  have hsum2 : ∀ a b : Fin N, a ≠ b →
      (∑ _x ∈ (Finset.univ.erase a).erase b, (1 : ℝ)) = (N : ℝ) - 2 := fun a b hab ↦ by
    have hset : (Finset.univ.erase a).erase b = Finset.univ \ {a, b} := by
      ext x
      simp [Finset.mem_erase, Finset.mem_sdiff, not_or, and_comm]
    rw [hset, hsum_sdiff {a, b}, Finset.card_pair hab]
    norm_num
  have hsum3 : ∀ a b c : Fin N, a ≠ b → a ≠ c → b ≠ c →
      (∑ _x ∈ ((Finset.univ.erase a).erase b).erase c, (1 : ℝ)) = (N : ℝ) - 3 :=
    fun a b c hab hac hbc ↦ by
      have hset : ((Finset.univ.erase a).erase b).erase c = Finset.univ \ {a, b, c} := by
        ext x
        simp [Finset.mem_erase, Finset.mem_sdiff, not_or, and_comm, and_assoc]
      rw [hset, hsum_sdiff {a, b, c}, Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_pair hbc]
      norm_num
  have hconst_mul : ∀ {s : Finset (Fin N)} {c : ℝ} {g : Fin N → ℝ},
      (∀ x ∈ s, g x = c) → (∑ x ∈ s, g x) = (∑ _x ∈ s, (1 : ℝ)) * c := by
    intro s c g hg
    rw [Finset.sum_congr rfl hg, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_one]
  have houter : ∀ i₁ : Fin N,
      (∑ i₂ : Fin N, ∑ i₃ : Fin N, ∑ i₄ : Fin N, M i₁ i₂ i₃ i₄) =
        mu4 + 4 * ((N : ℝ) - 1) * mu3 * mu1 + 3 * ((N : ℝ) - 1) * mu2 ^ 2 +
          6 * ((N : ℝ) - 1) * ((N : ℝ) - 2) * mu2 * mu1 ^ 2 +
          ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) * mu1 ^ 4 := by
    intro i₁
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
    have hc11 : (∑ i₄ : Fin N, M i₁ i₁ i₁ i₄) = mu4 + ((N : ℝ) - 1) * (mu3 * mu1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁), h4 i₁,
        hconst_mul (fun x hx ↦ h31_1 i₁ x (Finset.ne_of_mem_erase hx).symm), hsum1 i₁]
    have hc12_term : ∀ i₃ ∈ Finset.univ.erase i₁,
        (∑ i₄ : Fin N, M i₁ i₁ i₃ i₄) =
          mu3 * mu1 + mu2 ^ 2 + ((N : ℝ) - 2) * (mu2 * mu1 ^ 2) := by
      intro i₃ hi₃
      have hne13 : i₁ ≠ i₃ := (Finset.ne_of_mem_erase hi₃).symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase (Finset.univ.erase i₁) _ hi₃,
        h31_2 i₁ i₃ hne13, h22_1 i₁ i₃ hne13,
        hconst_mul (fun x hx ↦ h211_1 i₁ i₃ x hne13
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)).symm
          (Finset.ne_of_mem_erase hx).symm),
        hsum2 i₁ i₃ hne13]
      ring
    have hc12 : (∑ i₃ ∈ Finset.univ.erase i₁, ∑ i₄ : Fin N, M i₁ i₁ i₃ i₄) =
        ((N : ℝ) - 1) * (mu3 * mu1 + mu2 ^ 2 + ((N : ℝ) - 2) * (mu2 * mu1 ^ 2)) := by
      rw [hconst_mul hc12_term, hsum1 i₁]
    have hc2_term : ∀ i₂ ∈ Finset.univ.erase i₁,
        (∑ i₃ : Fin N, ∑ i₄ : Fin N, M i₁ i₂ i₃ i₄) =
          2 * (mu3 * mu1 + mu2 ^ 2 + ((N : ℝ) - 2) * (mu2 * mu1 ^ 2)) +
            ((N : ℝ) - 2) * (3 * (mu2 * mu1 ^ 2) + ((N : ℝ) - 3) * mu1 ^ 4) := by
      intro i₂ hi₂
      have hne12 : i₁ ≠ i₂ := (Finset.ne_of_mem_erase hi₂).symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
        ← Finset.add_sum_erase (Finset.univ.erase i₁) _ hi₂]
      have h21 : (∑ i₄ : Fin N, M i₁ i₂ i₁ i₄) =
          mu3 * mu1 + mu2 ^ 2 + ((N : ℝ) - 2) * (mu2 * mu1 ^ 2) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase (Finset.univ.erase i₁) _ hi₂,
          h31_3 i₁ i₂ hne12, h22_2 i₁ i₂ hne12,
          hconst_mul (fun x hx ↦ h211_2 i₁ i₂ x hne12
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)).symm
            (Finset.ne_of_mem_erase hx).symm),
          hsum2 i₁ i₂ hne12]
        ring
      have h22 : (∑ i₄ : Fin N, M i₁ i₂ i₂ i₄) =
          mu2 ^ 2 + mu3 * mu1 + ((N : ℝ) - 2) * (mu2 * mu1 ^ 2) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase (Finset.univ.erase i₁) _ hi₂,
          h22_3 i₁ i₂ hne12, h31_4 i₂ i₁ hne12.symm,
          hconst_mul (fun x hx ↦ h211_4 i₂ i₁ x hne12.symm
            (Finset.ne_of_mem_erase hx).symm
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)).symm),
          hsum2 i₁ i₂ hne12]
        ring
      have h23_term : ∀ i₃ ∈ (Finset.univ.erase i₁).erase i₂,
          (∑ i₄ : Fin N, M i₁ i₂ i₃ i₄) =
            3 * (mu2 * mu1 ^ 2) + ((N : ℝ) - 3) * mu1 ^ 4 := by
        intro i₃ hi₃
        have hne23 : i₂ ≠ i₃ := (Finset.ne_of_mem_erase hi₃).symm
        have hi₃' : i₃ ∈ Finset.univ.erase i₁ := Finset.mem_of_mem_erase hi₃
        have hne13 : i₁ ≠ i₃ := (Finset.ne_of_mem_erase hi₃').symm
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase (Finset.univ.erase i₁) _ hi₂,
          ← Finset.add_sum_erase ((Finset.univ.erase i₁).erase i₂) _ hi₃,
          h211_3 i₁ i₂ i₃ hne12 hne13 hne23, h211_5 i₂ i₁ i₃ hne12.symm hne23 hne13,
          h211_6 i₃ i₁ i₂ hne13.symm hne23.symm hne12,
          hconst_mul (fun x hx ↦ h1111 i₁ i₂ i₃ x hne12 hne13
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))).symm
            hne23 (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)).symm
            (Finset.ne_of_mem_erase hx).symm),
          hsum3 i₁ i₂ i₃ hne12 hne13 hne23]
        ring
      have h23 : (∑ i₃ ∈ (Finset.univ.erase i₁).erase i₂, ∑ i₄ : Fin N, M i₁ i₂ i₃ i₄) =
          ((N : ℝ) - 2) * (3 * (mu2 * mu1 ^ 2) + ((N : ℝ) - 3) * mu1 ^ 4) := by
        rw [hconst_mul h23_term, hsum2 i₁ i₂ hne12]
      rw [h21, h22, h23]
      ring
    have hc2 : (∑ i₂ ∈ Finset.univ.erase i₁, ∑ i₃ : Fin N, ∑ i₄ : Fin N, M i₁ i₂ i₃ i₄) =
        ((N : ℝ) - 1) * (2 * (mu3 * mu1 + mu2 ^ 2 + ((N : ℝ) - 2) * (mu2 * mu1 ^ 2)) +
          ((N : ℝ) - 2) * (3 * (mu2 * mu1 ^ 2) + ((N : ℝ) - 3) * mu1 ^ 4)) := by
      rw [hconst_mul hc2_term, hsum1 i₁]
    rw [hc11, hc12, hc2]
    ring
  simp_rw [houter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma prod_nakagami_pow_count {N : ℕ} (μ : ℕ → ℝ) (h0 : μ 0 = 1)
    (i₁ i₂ i₃ i₄ : Fin N) :
    (∏ i : Fin N,
      μ ((if i = i₁ then 1 else 0) + (if i = i₂ then 1 else 0) +
        (if i = i₃ then 1 else 0) + (if i = i₄ then 1 else 0))) =
      if i₁ = i₂ then
        if i₁ = i₃ then
          if i₁ = i₄ then μ 4 else μ 3 * μ 1
        else
          if i₁ = i₄ then μ 3 * μ 1 else if i₃ = i₄ then μ 2 * μ 2 else μ 2 * μ 1 * μ 1
      else
        if i₁ = i₃ then
          if i₁ = i₄ then μ 3 * μ 1 else if i₂ = i₄ then μ 2 * μ 2 else μ 2 * μ 1 * μ 1
        else if i₂ = i₃ then
          if i₁ = i₄ then μ 2 * μ 2 else if i₂ = i₄ then μ 3 * μ 1 else μ 2 * μ 1 * μ 1
        else
          if i₁ = i₄ ∨ i₂ = i₄ ∨ i₃ = i₄ then μ 2 * μ 1 * μ 1 else μ 1 * μ 1 * μ 1 * μ 1 := by
  let g : Fin N → ℝ := fun i ↦
    μ ((if i = i₁ then 1 else 0) + (if i = i₂ then 1 else 0) +
      (if i = i₃ then 1 else 0) + (if i = i₄ then 1 else 0))
  change (∏ i ∈ Finset.univ, g i) = _
  have hsub : ∀ s : Finset (Fin N), (i₁ ∈ s ∧ i₂ ∈ s ∧ i₃ ∈ s ∧ i₄ ∈ s) →
      (∏ i ∈ Finset.univ, g i) = ∏ i ∈ s, g i := fun s ⟨h1, h2, h3, h4⟩ ↦
    (Finset.prod_subset (Finset.subset_univ s) fun i _ hi ↦ by
      have hi1 : i ≠ i₁ := fun h ↦ hi (h ▸ h1)
      have hi2 : i ≠ i₂ := fun h ↦ hi (h ▸ h2)
      have hi3 : i ≠ i₃ := fun h ↦ hi (h ▸ h3)
      have hi4 : i ≠ i₄ := fun h ↦ hi (h ▸ h4)
      simp [g, hi1, hi2, hi3, hi4, h0]).symm
  have hsub2 : ∀ a b : Fin N, a ≠ b →
      (i₁ ∈ ({a, b} : Finset (Fin N)) ∧ i₂ ∈ ({a, b} : Finset (Fin N)) ∧
        i₃ ∈ ({a, b} : Finset (Fin N)) ∧ i₄ ∈ ({a, b} : Finset (Fin N))) →
      (∏ i ∈ Finset.univ, g i) = g a * g b := fun a b hab hs ↦ by
    rw [hsub {a, b} hs, Finset.prod_pair hab]
  have hsub3 : ∀ a b c : Fin N, a ≠ b → a ≠ c → b ≠ c →
      (i₁ ∈ ({a, b, c} : Finset (Fin N)) ∧ i₂ ∈ ({a, b, c} : Finset (Fin N)) ∧
        i₃ ∈ ({a, b, c} : Finset (Fin N)) ∧ i₄ ∈ ({a, b, c} : Finset (Fin N))) →
      (∏ i ∈ Finset.univ, g i) = g a * g b * g c := fun a b c hab hac hbc hs ↦ by
    rw [hsub {a, b, c} hs, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc,
      mul_assoc]
  split_ifs with h12 h13 h14 h14' h34 h13' h14'' h24 h23 h14''' h24' h14_or
  · subst h12 h13 h14; rw [hsub {i₁} (by simp), Finset.prod_singleton]; simp [g]
  · subst h12 h13; rw [hsub2 i₁ i₄ h14 (by simp)]; simp [g, h14, Ne.symm h14]
  · subst h12 h14'; rw [hsub2 i₁ i₃ h13 (by simp)]; simp [g, h13, Ne.symm h13]
  · subst h12 h34; rw [hsub2 i₁ i₃ h13 (by simp)]; simp [g, h13, Ne.symm h13]
  · subst h12; rw [hsub3 i₁ i₃ i₄ h13 h14' h34 (by simp)]
    simp [g, h13, h14', h34, Ne.symm h13, Ne.symm h14', Ne.symm h34]
  · subst h13' h14''; rw [hsub2 i₁ i₂ h12 (by simp)]; simp [g, h12, Ne.symm h12]
  · subst h13' h24; rw [hsub2 i₁ i₂ h12 (by simp)]; simp [g, h12, Ne.symm h12]
  · subst h13'; rw [hsub3 i₁ i₂ i₄ h12 h14'' h24 (by simp)]
    simp [g, h12, h14'', h24, Ne.symm h12, Ne.symm h14'', Ne.symm h24]
  · subst h23 h14'''; rw [hsub2 i₁ i₂ h12 (by simp)]; simp [g, h12, Ne.symm h12]
  · subst h23 h24'; rw [hsub2 i₁ i₂ h12 (by simp)]; simp [g, h12, Ne.symm h12]; ring
  · subst h23; rw [hsub3 i₁ i₂ i₄ h12 h14''' h24' (by simp)]
    simp only [g, h12, h14''', h24', Ne.symm h12, Ne.symm h14''', Ne.symm h24', ↓reduceIte]; ring
  · rcases h14_or with h | h | h
    · subst h; rw [hsub3 i₁ i₂ i₃ h12 h13' h23 (by simp)]
      simp only [g, h12, h13', h23, Ne.symm h12, Ne.symm h13', Ne.symm h23, ↓reduceIte]
    · subst h; rw [hsub3 i₁ i₂ i₃ h12 h13' h23 (by simp)]
      simp only [g, h12, h13', h23, Ne.symm h12, Ne.symm h13', Ne.symm h23, ↓reduceIte]; ring
    · subst h; rw [hsub3 i₁ i₂ i₃ h12 h13' h23 (by simp)]
      simp only [g, h12, h13', h23, Ne.symm h12, Ne.symm h13', Ne.symm h23, ↓reduceIte]; ring
  · push Not at h14_or
    rcases h14_or with ⟨h14_n, h24_n, h34_n⟩
    rw [hsub {i₁, i₂, i₃, i₄} (by simp), Finset.prod_insert (by simp [h12, h13', h14_n]),
      Finset.prod_insert (by simp [h23, h24_n]), Finset.prod_pair h34_n]
    simp only [g, h12, h13', h14_n, h23, h24_n, h34_n, Ne.symm h12, Ne.symm h13', Ne.symm h14_n,
      Ne.symm h23, Ne.symm h24_n, Ne.symm h34_n, ↓reduceIte]
    ring

/-- Exact fourth moment of the sum of `N` independent Nakagami-`(m, Ω)` random variables. -/
theorem integral_sum_pow_four_nakagami {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (N : ℕ) {m Omega : ℝ} (hm : 0 < m) (hOmega : 0 < Omega)
    {X : Fin N → Ω₀ → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (TauCeti.Probability.nakagamiMeasure m Omega) P) :
    ∫ ω, (∑ i, X i ω) ^ 4 ∂P = esFourthMoment N m Omega := by
  have hp := hindep.isProbabilityMeasure
  have hp4 : (fun ω ↦ (∑ i, X i ω) ^ 4) =
      fun ω ↦ ∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N, ∑ i₄ : Fin N,
        X i₁ ω * X i₂ ω * X i₃ ω * X i₄ ω := by
    ext ω
    exact finset_sum_pow_four Finset.univ (fun i ↦ X i ω)
  rw [hp4, integral_finsetSum _ fun i₁ _ ↦
    integrable_finsetSum _ fun i₂ _ ↦
      integrable_finsetSum _ fun i₃ _ ↦
        integrable_finsetSum _ fun i₄ _ ↦ integrable_nakagami_mul₄ (hX i₁) (hX i₂) (hX i₃) (hX i₄)]
  simp_rw [integral_finsetSum _ fun i₂ _ ↦
    integrable_finsetSum _ fun i₃ _ ↦
      integrable_finsetSum _ fun i₄ _ ↦ integrable_nakagami_mul₄ (hX _) (hX i₂) (hX i₃) (hX i₄)]
  simp_rw [integral_finsetSum _ fun i₃ _ ↦
    integrable_finsetSum _ fun i₄ _ ↦ integrable_nakagami_mul₄ (hX _) (hX _) (hX i₃) (hX i₄)]
  simp_rw [integral_finsetSum _ fun i₄ _ ↦
    integrable_nakagami_mul₄ (hX _) (hX _) (hX _) (hX i₄)]
  let ν := TauCeti.Probability.nakagamiMeasure m Omega
  have hpν := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hOmega
  let μ : ℕ → ℝ := fun k ↦ ∫ x, x ^ k ∂ν
  have hμ0 : μ 0 = 1 := by simp [μ]
  have hint_eq : ∀ i₁ i₂ i₃ i₄ : Fin N,
      (∫ ω, X i₁ ω * X i₂ ω * X i₃ ω * X i₄ ω ∂P) =
        ∏ i : Fin N, μ ((if i = i₁ then 1 else 0) + (if i = i₂ then 1 else 0) +
          (if i = i₃ then 1 else 0) + (if i = i₄ then 1 else 0)) := by
    intro i₁ i₂ i₃ i₄
    let c : Fin N → ℕ := fun i ↦
      (if i = i₁ then 1 else 0) + (if i = i₂ then 1 else 0) +
        (if i = i₃ then 1 else 0) + (if i = i₄ then 1 else 0)
    have hprod_eq : (fun ω ↦ X i₁ ω * X i₂ ω * X i₃ ω * X i₄ ω) =
        fun ω ↦ ∏ i : Fin N, (X i ω) ^ (c i) := by
      ext ω
      have hsingle : ∀ k : Fin N, (∏ i : Fin N, (X i ω) ^ (if i = k then 1 else 0)) = X k ω :=
        fun k ↦ (Finset.prod_eq_single k (fun i _ hik ↦ by simp [hik])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans (by simp)
      conv_lhs => rw [← hsingle i₁, ← hsingle i₂, ← hsingle i₃, ← hsingle i₄]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← pow_add, ← pow_add, ← pow_add]
    rw [hprod_eq, hindep.integral_fun_prod_comp (fun i ↦ (hX i).aemeasurable)
      (fun i ↦ Continuous.aestronglyMeasurable (by fun_prop : Continuous fun x : ℝ ↦ x ^ (c i)))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (hX i).integral_comp
      (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun x : ℝ ↦ x ^ (c i)))
  simp_rw [hint_eq, prod_nakagami_pow_count μ hμ0]
  rw [esFourthMoment_def]
  have h1 : μ 1 = √(Omega / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m := by
    simpa [μ] using TauCeti.Probability.integral_id_nakagamiMeasure hm hOmega
  have h2 : μ 2 = Omega := TauCeti.Probability.integral_sq_nakagamiMeasure hm hOmega
  have h3 : μ 3 = (Omega / m) ^ ((3 : ℝ) / 2) * Real.Gamma (m + 3 / 2) / Real.Gamma m := by
    simpa [μ, ν] using TauCeti.Probability.integral_pow_nakagamiMeasure hm hOmega 3
  have h4 : μ 4 = (Omega / m) ^ 2 * Real.Gamma (m + 2) / Real.Gamma m := by
    have h4raw := TauCeti.Probability.integral_pow_nakagamiMeasure hm hOmega 4
    have h42 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
    rw [h42, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at h4raw
    exact h4raw
  rw [← h1, ← h3, ← h4, ← h2]
  refine sum_four_partition_eval N (μ 1) (μ 2) (μ 3) (μ 4) _ (fun a ↦ by simp)
    (fun a b hab ↦ by simp [hab]) (fun a b hab ↦ by simp [hab]) (fun a b hab ↦ by simp [hab])
    (fun a b hab ↦ by simp [Ne.symm hab]) (fun a b hab ↦ by simp [hab]; ring)
    (fun a b hab ↦ by simp [hab]; ring) (fun a b hab ↦ by simp [hab]; ring)
    (fun a b c hab hac hbc ↦ by simp [hab, hac, hbc]; ring)
    (fun a b c hab hac hbc ↦ by simp [hab, hac, hbc]; ring)
    (fun a b c hab hac hbc ↦ by simp [hab, hac, hbc]; ring)
    (fun a b c hab hac hbc ↦ by simp [hac, hbc, Ne.symm hab]; ring)
    (fun a b c hab hac hbc ↦ by simp [hac, hbc, Ne.symm hab]; ring)
    (fun a b c hab hac hbc ↦ by simp [hbc, Ne.symm hab, Ne.symm hac]; ring)
    (fun a b c d hab hac had hbc hbd hcd ↦ by simp [hab, hac, had, hbc, hbd, hcd]; ring)

/-- Second-order Gamma moment matching for the sum of `N` i.i.d. Nakagami-`(m, Ω)` random
variables: `∑ i, X i` matches real moments up to order `2` with
`gammaMeasure (nakagamiSumShape N m) (1 / nakagamiSumScale m Omega)`. -/
theorem matchesRealMomentsUpTo_two_nakagami_sum
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {N : ℕ} {m Omega : ℝ} (hN : 0 < N) (hm : 0 < m) (hOmega : 0 < Omega)
    {X : Fin N → Ω₀ → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (TauCeti.Probability.nakagamiMeasure m Omega) P) :
    ProbabilityTheory.MatchesRealMomentsUpTo 2
      (P.map (fun ω ↦ ∑ i, X i ω))
      (gammaMeasure (nakagamiSumShape N m) (1 / nakagamiSumScale m Omega)) := by
  have hp := hindep.isProbabilityMeasure
  have ha : 0 < nakagamiSumShape N m := nakagamiSumShape_pos hN hm
  have hθ : 0 < nakagamiSumScale m Omega := nakagamiSumScale_pos hm hOmega
  have hr : 0 < 1 / nakagamiSumScale m Omega := one_div_pos.mpr hθ
  have hpg := isProbabilityMeasure_gammaMeasure ha hr
  have hmeas : AEMeasurable (fun ω ↦ ∑ i : Fin N, X i ω) P := by
    convert Finset.aemeasurable_sum Finset.univ fun i _ ↦ (hX i).aemeasurable
    simp
  intro j hj
  interval_cases j
  · simp only [pow_zero, integral_const, smul_eq_mul, mul_one]
    rw [Measure.real, Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ,
      Set.preimage_univ]
    change P.real Set.univ = (gammaMeasure _ _).real Set.univ
    rw [probReal_univ, @probReal_univ _ _ _ hpg]
  · rw [integral_map hmeas
      (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun x : ℝ ↦ x ^ 1))]
    simp_rw [pow_one]
    rw [integral_finsetSum _ fun i _ ↦ (integrable_nakagami_pow (hX i) 1).congr
      (ae_of_all _ fun ω ↦ by simp)]
    have hterm : ∀ i : Fin N, ∫ ω, X i ω ∂P =
        √(Omega / m) * Real.Gamma (m + 1 / 2) / Real.Gamma m := fun i ↦
      (hX i).integral_eq.trans (TauCeti.Probability.integral_id_nakagamiMeasure hm hOmega)
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, TauCeti.Probability.integral_id_gammaMeasure ha hr,
      div_div_eq_mul_div, div_one, nakagamiSumShape_mul_nakagamiSumScale N hm hOmega,
      mul_div_assoc ((N : ℝ) * √(Omega / m)), mul_div_assoc √(Omega / m), mul_assoc]
  · rw [integral_map hmeas
      (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2)),
      integral_sum_sq_nakagami N hm hOmega hindep hX,
      TauCeti.Probability.integral_sq_gammaMeasure ha hr]
    set k := nakagamiSumShape N m
    set θ := nakagamiSumScale m Omega
    have hring : k * (k + 1) / (1 / θ) ^ 2 = (k * θ) ^ 2 + k * θ ^ 2 := by
      field_simp [hθ.ne']
    rw [hring, nakagamiSumShape_mul_nakagamiSumScale N hm hOmega,
      nakagamiSumShape_mul_nakagamiSumScale_sq N hm hOmega, esSecondMoment_def,
      mul_div_assoc ((N : ℝ) * √(Omega / m)), mul_div_assoc √(Omega / m)]
    generalize Real.Gamma (m + 1 / 2) / Real.Gamma m = r
    simp_rw [mul_pow, Real.sq_sqrt (div_nonneg hOmega.le hm.le)]
    field_simp [hm.ne']
    ring

/-- Positivity of `esSecondMoment N m Omega` for `0 < N`, `0 < m`, and `0 < Omega`. -/
theorem esSecondMoment_pos {N : ℕ} {m Omega : ℝ} (hN : 0 < N) (hm : 0 < m) (hOmega : 0 < Omega) :
    0 < esSecondMoment N m Omega := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hN)
  rw [esSecondMoment_def]
  positivity

/-- Strict fourth-moment inequality `Ω_es(N)² < f(u, N)` for `0 < N`, `0 < m`, and `0 < Omega`. -/
theorem esSecondMoment_sq_lt_esFourthMoment {N : ℕ} {m Omega : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hOmega : 0 < Omega) :
    esSecondMoment N m Omega ^ 2 < esFourthMoment N m Omega := by
  set ν := TauCeti.Probability.nakagamiMeasure m Omega
  have hpν := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hOmega
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ ν
  have hpP : IsProbabilityMeasure P := inferInstance
  set X : Fin N → (Fin N → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun X P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hX : ∀ i, HasLaw (X i) ν P := fun i ↦ (measurePreserving_eval (fun _ : Fin N ↦ ν) i).hasLaw
  set S : (Fin N → ℝ) → ℝ := fun ω ↦ (∑ i : Fin N, ω i) ^ 2
  have hS_cont : Continuous S :=
    (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i).pow 2
  have hS4 : Integrable (fun ω ↦ S ω ^ 2) P := by
    have heq : (fun ω ↦ S ω ^ 2) = fun ω ↦ (∑ i : Fin N, X i ω) ^ 4 := by
      ext ω
      simp [S, X, ← pow_mul]
    rw [heq]
    have hp4 : (fun ω ↦ (∑ i, X i ω) ^ 4) =
        fun ω ↦ ∑ i₁ : Fin N, ∑ i₂ : Fin N, ∑ i₃ : Fin N, ∑ i₄ : Fin N,
          X i₁ ω * X i₂ ω * X i₃ ω * X i₄ ω := by
      ext ω
      exact finset_sum_pow_four Finset.univ (fun i ↦ X i ω)
    rw [hp4]
    exact integrable_finsetSum _ fun i₁ _ ↦
      integrable_finsetSum _ fun i₂ _ ↦
        integrable_finsetSum _ fun i₃ _ ↦
          integrable_finsetSum _ fun i₄ _ ↦
            integrable_nakagami_mul₄ (hX i₁) (hX i₂) (hX i₃) (hX i₄)
  have hS2 : MemLp S 2 P := (memLp_two_iff_integrable_sq hS_cont.aestronglyMeasurable).mpr hS4
  set ω₁ : Fin N → ℝ := fun _ ↦ 1
  set ω₂ : Fin N → ℝ := fun _ ↦ 2
  have hne : S ω₁ ≠ S ω₂ := by
    have h1 : S ω₁ = (N : ℝ) ^ 2 := by simp [S, ω₁]
    have h2 : S ω₂ = (2 * (N : ℝ)) ^ 2 := by simp [S, ω₂, mul_comm]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [h1, h2]
    nlinarith
  have hvar_pos : 0 < variance S P := by
    refine variance_pos_of_continuous_of_ne hS_cont hS2 hne fun U hU hmem ↦ ?_
    have hsupp : ∀ ω₀ : Fin N → ℝ, (∀ i, ω₀ i ∈ Set.Ici (0 : ℝ)) → ω₀ ∈ P.support := by
      intro ω₀ hω₀
      rw [Measure.support_pi]
      simp only [ν, TauCeti.Probability.support_nakagamiMeasure m Omega, hm, hOmega,
        Set.mem_univ_pi]
      exact hω₀
    rcases hmem with h1 | h2
    · exact measure_pos_of_mem_support_of_isOpen hU h1
        (hsupp ω₁ fun _ ↦ Set.mem_Ici.mpr zero_le_one)
    · exact measure_pos_of_mem_support_of_isOpen hU h2
        (hsupp ω₂ fun _ ↦ Set.mem_Ici.mpr (by norm_num))
  rw [variance_eq_sub hS2] at hvar_pos
  have hES2 : ∫ ω, S ω ∂P = esSecondMoment N m Omega :=
    integral_sum_sq_nakagami N hm hOmega hindep hX
  have hES4 : ∫ ω, (S ^ 2) ω ∂P = esFourthMoment N m Omega := by
    simpa only [Pi.pow_apply, S, X, ← pow_mul] using
      integral_sum_pow_four_nakagami N hm hOmega hindep hX
  change 0 < (∫ ω, (S ^ 2) ω ∂P) - (∫ ω, S ω ∂P) ^ 2 at hvar_pos
  rw [hES2, hES4] at hvar_pos
  linarith

/-- Positivity of `esShape N m Omega` for `0 < N`, `0 < m`, and `0 < Omega`. -/
theorem esShape_pos {N : ℕ} {m Omega : ℝ} (hN : 0 < N) (hm : 0 < m) (hOmega : 0 < Omega) :
    0 < esShape N m Omega := by
  rw [esShape_def]
  exact div_pos (sq_pos_of_pos (esSecondMoment_pos hN hm hOmega))
    (sub_pos.mpr (esSecondMoment_sq_lt_esFourthMoment hN hm hOmega))

/-- Exactness of `esSecondMoment` at `N = 1`: `Ω_es(1) = Ω`. -/
@[simp]
theorem esSecondMoment_one (m Omega : ℝ) : esSecondMoment 1 m Omega = Omega := by
  simp [esSecondMoment_def]

/-- Exactness of `esShape` at `N = 1`: `m_es(1) = m` for `0 < m` and `0 < Omega`. -/
@[simp]
theorem esShape_one {m Omega : ℝ} (hm : 0 < m) (hOmega : 0 < Omega) :
    esShape 1 m Omega = m := by
  have hm0 : m ≠ 0 := hm.ne'
  have hm1 : m + 1 ≠ 0 := by linarith
  have hGm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hG2 : Real.Gamma (m + 2) = (m + 1) * m * Real.Gamma m := by
    rw [show m + 2 = (m + 1) + 1 by ring, Real.Gamma_add_one hm1, Real.Gamma_add_one hm0]
    ring
  rw [esShape_def, esSecondMoment_one, esFourthMoment_def]
  simp only [Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero, one_mul]
  rw [hG2]
  have hdiff : (Omega / m) ^ 2 * ((m + 1) * m * Real.Gamma m) / Real.Gamma m - Omega ^ 2 =
      Omega ^ 2 / m := by
    field_simp [hm0, hGm]
    ring
  rw [hdiff]
  field_simp [hm0, hOmega.ne']

/-- Fourth-order moment matching of the squared sum `(∑ i, X i)²` with
`gammaMeasure (esShape N m Omega) (esShape N m Omega / esSecondMoment N m Omega)`. -/
theorem matchesRealMomentsUpTo_two_nakagami_sum_sq
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {N : ℕ} {m Omega : ℝ} (hN : 0 < N) (hm : 0 < m) (hOmega : 0 < Omega)
    {X : Fin N → Ω₀ → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (TauCeti.Probability.nakagamiMeasure m Omega) P) :
    ProbabilityTheory.MatchesRealMomentsUpTo 2
      (P.map (fun ω ↦ (∑ i, X i ω) ^ 2))
      (gammaMeasure (esShape N m Omega) (esShape N m Omega / esSecondMoment N m Omega)) := by
  have hp := hindep.isProbabilityMeasure
  have ha : 0 < esShape N m Omega := esShape_pos hN hm hOmega
  have hS2 : 0 < esSecondMoment N m Omega := esSecondMoment_pos hN hm hOmega
  have hr : 0 < esShape N m Omega / esSecondMoment N m Omega := div_pos ha hS2
  have hpg := isProbabilityMeasure_gammaMeasure ha hr
  have hmeas : AEMeasurable (fun ω ↦ (∑ i : Fin N, X i ω) ^ 2) P := by
    convert (Finset.aemeasurable_sum Finset.univ fun i _ ↦ (hX i).aemeasurable).pow_const 2
    simp
  intro j hj
  interval_cases j
  · simp only [pow_zero, integral_const, smul_eq_mul, mul_one]
    rw [Measure.real, Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ,
      Set.preimage_univ]
    change P.real Set.univ = (gammaMeasure _ _).real Set.univ
    rw [probReal_univ, @probReal_univ _ _ _ hpg]
  · rw [integral_map hmeas
      (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun x : ℝ ↦ x ^ 1))]
    simp only [pow_one]
    rw [integral_sum_sq_nakagami N hm hOmega hindep hX,
      TauCeti.Probability.integral_id_gammaMeasure ha hr, div_div_cancel₀ ha.ne']
  · rw [integral_map hmeas
      (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2))]
    have h4eq : (fun ω ↦ ((∑ i : Fin N, X i ω) ^ 2) ^ 2) = fun ω ↦ (∑ i : Fin N, X i ω) ^ 4 := by
      ext ω
      rw [← pow_mul]
    rw [h4eq, integral_sum_pow_four_nakagami N hm hOmega hindep hX,
      TauCeti.Probability.integral_sq_gammaMeasure ha hr, esShape_def]
    have hdiff : esFourthMoment N m Omega - esSecondMoment N m Omega ^ 2 ≠ 0 :=
      (sub_pos.mpr (esSecondMoment_sq_lt_esFourthMoment hN hm hOmega)).ne'
    field_simp [hS2.ne', hdiff]
    ring

/-- Equivalent Nakagami-`m` formulation:
`nakagamiMeasure (esShape N m Omega) (esSecondMoment N m Omega)` matches the second and fourth
moments of `∑ i, X i`. -/
theorem integral_sq_and_pow_four_nakagamiMeasure_es
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {N : ℕ} {m Omega : ℝ} (hN : 0 < N) (hm : 0 < m) (hOmega : 0 < Omega)
    {X : Fin N → Ω₀ → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (TauCeti.Probability.nakagamiMeasure m Omega) P) :
    ∫ ω, (∑ i, X i ω) ^ 2 ∂P =
      ∫ x, x ^ 2 ∂TauCeti.Probability.nakagamiMeasure
        (esShape N m Omega) (esSecondMoment N m Omega) ∧
    ∫ ω, (∑ i, X i ω) ^ 4 ∂P =
      ∫ x, x ^ 4 ∂TauCeti.Probability.nakagamiMeasure
        (esShape N m Omega) (esSecondMoment N m Omega) := by
  have ha : 0 < esShape N m Omega := esShape_pos hN hm hOmega
  have hS2 : 0 < esSecondMoment N m Omega := esSecondMoment_pos hN hm hOmega
  refine ⟨?_, ?_⟩
  · rw [integral_sum_sq_nakagami N hm hOmega hindep hX,
      TauCeti.Probability.integral_sq_nakagamiMeasure ha hS2]
  · rw [integral_sum_pow_four_nakagami N hm hOmega hindep hX,
      TauCeti.Probability.integral_pow_nakagamiMeasure ha hS2 4]
    have ha1 : esShape N m Omega + 1 ≠ 0 := by linarith
    have hGa : Real.Gamma (esShape N m Omega) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hG2 : Real.Gamma (esShape N m Omega + ((4 : ℕ) : ℝ) / 2) =
        (esShape N m Omega + 1) * esShape N m Omega * Real.Gamma (esShape N m Omega) := by
      rw [show esShape N m Omega + ((4 : ℕ) : ℝ) / 2 = (esShape N m Omega + 1) + 1 by ring,
        Real.Gamma_add_one ha1, Real.Gamma_add_one ha.ne']
      ring
    rw [hG2, show ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hmul : (esSecondMoment N m Omega / esShape N m Omega) ^ 2 *
        ((esShape N m Omega + 1) * esShape N m Omega * Real.Gamma (esShape N m Omega)) /
        Real.Gamma (esShape N m Omega) =
        esSecondMoment N m Omega ^ 2 * (esShape N m Omega + 1) / esShape N m Omega := by
      field_simp [ha.ne', hGa]
    rw [hmul, esShape_def]
    have hdiff : esFourthMoment N m Omega - esSecondMoment N m Omega ^ 2 ≠ 0 :=
      (sub_pos.mpr (esSecondMoment_sq_lt_esFourthMoment hN hm hOmega)).ne'
    field_simp [hS2.ne', hdiff]
    ring

/-- Regularized incomplete Gamma expression `P(m, m x² / Ω)` for the Nakagami-`m` CDF on
`[0, ∞)`. -/
@[expose]
noncomputable def nakagamiCdfExpr (m Omega x : ℝ) : ℝ :=
  TauCeti.regularizedGamma m (m * x ^ 2 / Omega)

/-- Definitional unfolding lemma for `nakagamiCdfExpr`. -/
theorem nakagamiCdfExpr_def (m Omega x : ℝ) :
    nakagamiCdfExpr m Omega x = TauCeti.regularizedGamma m (m * x ^ 2 / Omega) :=
  rfl

/-- For `0 < m`, `0 < Omega`, and `0 ≤ x`, the CDF of `nakagamiMeasure m Omega` equals
`nakagamiCdfExpr m Omega x`. -/
theorem cdf_nakagamiMeasure_eq_regularizedGamma {m Omega x : ℝ} (hm : 0 < m) (hOmega : 0 < Omega)
    (hx : 0 ≤ x) :
    cdf (TauCeti.Probability.nakagamiMeasure m Omega) x = nakagamiCdfExpr m Omega x := by
  rw [TauCeti.Probability.cdf_nakagamiMeasure_eq hm hOmega, ite_eq_right (not_lt.mpr hx),
    nakagamiCdfExpr_def, div_mul_eq_mul_div]

end Papers.arxiv_2305_07686
