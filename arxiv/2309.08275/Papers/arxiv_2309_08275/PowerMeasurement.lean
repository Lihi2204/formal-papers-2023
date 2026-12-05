module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Sun, Weidong Mei, Lipeng Zhu, Rui Zhang,
   "User Power Measurement Based IRS Channel Estimation via Single-Layer Neural Network",
   arXiv:2309.08275 (v1), https://arxiv.org/abs/2309.08275v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Received Signal and RSRP User Power Measurement Model

Formalizes the downlink baseband received signal model and reference signal received power
(RSRP) user power measurement model for intelligent reflecting surface (IRS) aided multiuser
communications from Sun, Mei, Zhu, and Zhang (`arXiv:2309.08275v1`), under standard Lean axioms.

## Main declarations

- Circularly symmetric complex Gaussian noise:
  `Papers.arxiv_2309_08275.IsCircularComplexGaussian`, `isCircularComplexGaussian_def`,
  `IsCircularComplexGaussian.nonneg_var`, `IsCircularComplexGaussian.measurable`,
  `IsCircularComplexGaussian.indepFun_re_im`, `IsCircularComplexGaussian.map_re`,
  `IsCircularComplexGaussian.map_im`, `IsCircularComplexGaussian.integrable_re`,
  `IsCircularComplexGaussian.integrable_im`, `IsCircularComplexGaussian.integrable`,
  `IsCircularComplexGaussian.integrable_sq_re`, `IsCircularComplexGaussian.integrable_sq_im`,
  `IsCircularComplexGaussian.integrable_normSq`,
  `IsCircularComplexGaussian.integral_re_eq_zero`,
  `IsCircularComplexGaussian.integral_im_eq_zero`, `IsCircularComplexGaussian.integral_eq_zero`,
  `IsCircularComplexGaussian.integral_normSq_eq`.
- Received signal and instantaneous power expectation:
  `Papers.arxiv_2309_08275.receivedSignal`, `receivedSignal_def`, `receivedSignal_apply`,
  `normSq_receivedSignal_eq`, `integrable_normSq_receivedSignal`,
  `integral_normSq_receivedSignal`, `integral_normSq_receivedSignal_of_normSq_eq_one`.
- RSRP user power measurement, exact expectation, variance, and Chebyshev concentration:
  `Papers.arxiv_2309_08275.rsrpMeasurement`, `rsrpMeasurement_def`, `rsrpMeasurement_apply`,
  `rsrpMeasurement_nonneg`, `integrable_rsrpMeasurement`, `memLp_rsrpMeasurement`,
  `integral_rsrpMeasurement_eq_general`, `integral_rsrpMeasurement_eq`,
  `variance_rsrpMeasurement_eq_general`, `variance_rsrpMeasurement_eq`,
  `prob_abs_rsrpMeasurement_sub_ge`, `tendsto_prob_abs_rsrpMeasurement_sub_ge`,
  `exists_iIndepFun_isCircularComplexGaussian`.

## Source correspondence

- Section II (received signal model): `receivedSignal`, `IsCircularComplexGaussian`,
  `normSq_receivedSignal_eq`, `integral_normSq_receivedSignal`,
  `integral_normSq_receivedSignal_of_normSq_eq_one`.
- Section III-A (user RSRP power measurement model and large-sample behavior as `Q → ∞`):
  `rsrpMeasurement`, `rsrpMeasurement_nonneg`, `integral_rsrpMeasurement_eq`,
  `variance_rsrpMeasurement_eq`, `prob_abs_rsrpMeasurement_sub_ge`,
  `tendsto_prob_abs_rsrpMeasurement_sub_ge`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Polynomial
open scoped ENNReal NNReal Real Complex

namespace Papers.arxiv_2309_08275

/-! ### Circularly symmetric complex Gaussian random variables -/

section CircularComplexGaussian

variable {Ω : Type*} [MeasureSpace Ω]

/-- A complex random variable `Z` is circularly symmetric complex Gaussian with zero mean and
variance `σSq` (`Z ∼ \mathcal{CN}(0, σ^2)`) if `0 ≤ σSq`, `Z` is measurable, its real and
imaginary parts are independent, and each coordinate has real Gaussian law with mean `0` and
variance `σSq / 2`. -/
def IsCircularComplexGaussian (σSq : ℝ) (Z : Ω → ℂ) : Prop :=
  0 ≤ σSq ∧
  Measurable Z ∧
  ProbabilityTheory.IndepFun (fun ω ↦ (Z ω).re) (fun ω ↦ (Z ω).im) ℙ ∧
  MeasureTheory.Measure.map (fun ω ↦ (Z ω).re) ℙ =
    ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σSq / 2)) ∧
  MeasureTheory.Measure.map (fun ω ↦ (Z ω).im) ℙ =
    ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σSq / 2))

/-- Definitional unfolding of `IsCircularComplexGaussian`. -/
theorem isCircularComplexGaussian_def (σSq : ℝ) (Z : Ω → ℂ) :
    IsCircularComplexGaussian σSq Z ↔
      0 ≤ σSq ∧
      Measurable Z ∧
      ProbabilityTheory.IndepFun (fun ω ↦ (Z ω).re) (fun ω ↦ (Z ω).im) ℙ ∧
      MeasureTheory.Measure.map (fun ω ↦ (Z ω).re) ℙ =
        ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σSq / 2)) ∧
      MeasureTheory.Measure.map (fun ω ↦ (Z ω).im) ℙ =
        ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σSq / 2)) :=
  Iff.rfl

namespace IsCircularComplexGaussian

variable {σSq : ℝ} {Z : Ω → ℂ}

/-- The variance parameter of a circularly symmetric complex Gaussian variable is nonnegative. -/
theorem nonneg_var (hZ : IsCircularComplexGaussian σSq Z) : 0 ≤ σSq :=
  hZ.1

/-- A circularly symmetric complex Gaussian random variable is measurable. -/
theorem measurable (hZ : IsCircularComplexGaussian σSq Z) : Measurable Z :=
  hZ.2.1

/-- The real and imaginary parts of a circularly symmetric complex Gaussian variable are
independent. -/
theorem indepFun_re_im (hZ : IsCircularComplexGaussian σSq Z) :
    ProbabilityTheory.IndepFun (fun ω ↦ (Z ω).re) (fun ω ↦ (Z ω).im) ℙ :=
  hZ.2.2.1

/-- The real part of a circularly symmetric complex Gaussian variable has centered real Gaussian
law with half the total variance. -/
theorem map_re (hZ : IsCircularComplexGaussian σSq Z) :
    MeasureTheory.Measure.map (fun ω ↦ (Z ω).re) ℙ =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σSq / 2)) :=
  hZ.2.2.2.1

/-- The imaginary part of a circularly symmetric complex Gaussian variable has centered real
Gaussian law with half the total variance. -/
theorem map_im (hZ : IsCircularComplexGaussian σSq Z) :
    MeasureTheory.Measure.map (fun ω ↦ (Z ω).im) ℙ =
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σSq / 2)) :=
  hZ.2.2.2.2

private theorem measurable_re (hZ : IsCircularComplexGaussian σSq Z) :
    Measurable (fun ω ↦ (Z ω).re) :=
  Complex.continuous_re.measurable.comp hZ.measurable

private theorem measurable_im (hZ : IsCircularComplexGaussian σSq Z) :
    Measurable (fun ω ↦ (Z ω).im) :=
  Complex.continuous_im.measurable.comp hZ.measurable

private theorem measurePreserving_re (hZ : IsCircularComplexGaussian σSq Z) :
    MeasurePreserving (fun ω ↦ (Z ω).re) ℙ
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σSq / 2))) :=
  ⟨hZ.measurable_re, hZ.map_re⟩

private theorem measurePreserving_im (hZ : IsCircularComplexGaussian σSq Z) :
    MeasurePreserving (fun ω ↦ (Z ω).im) ℙ
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σSq / 2))) :=
  ⟨hZ.measurable_im, hZ.map_im⟩

/-- The real part of a circularly symmetric complex Gaussian variable lies in `Lᵖ` for every
finite `p`. -/
theorem memLp_re (hZ : IsCircularComplexGaussian σSq Z) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (Z ω).re) p ℙ :=
  (memLp_map_measure_iff (g := id) (by fun_prop) hZ.measurable_re.aemeasurable).mp
    (hZ.map_re ▸ ProbabilityTheory.memLp_id_gaussianReal' p hp)

/-- The imaginary part of a circularly symmetric complex Gaussian variable lies in `Lᵖ` for every
finite `p`. -/
theorem memLp_im (hZ : IsCircularComplexGaussian σSq Z) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun ω ↦ (Z ω).im) p ℙ :=
  (memLp_map_measure_iff (g := id) (by fun_prop) hZ.measurable_im.aemeasurable).mp
    (hZ.map_im ▸ ProbabilityTheory.memLp_id_gaussianReal' p hp)

/-- The real part of a circularly symmetric complex Gaussian variable is integrable. -/
theorem integrable_re (hZ : IsCircularComplexGaussian σSq Z) :
    Integrable (fun ω ↦ (Z ω).re) ℙ :=
  memLp_one_iff_integrable.mp (hZ.memLp_re 1 (by simp))

/-- The imaginary part of a circularly symmetric complex Gaussian variable is integrable. -/
theorem integrable_im (hZ : IsCircularComplexGaussian σSq Z) :
    Integrable (fun ω ↦ (Z ω).im) ℙ :=
  memLp_one_iff_integrable.mp (hZ.memLp_im 1 (by simp))

/-- A circularly symmetric complex Gaussian random variable is Bochner integrable. -/
theorem integrable (hZ : IsCircularComplexGaussian σSq Z) : Integrable Z ℙ := by
  have hre : Integrable (fun ω ↦ ((Z ω).re : ℂ)) ℙ :=
    Complex.ofRealCLM.integrable_comp hZ.integrable_re
  have him : Integrable (fun ω ↦ ((Z ω).im : ℂ) * Complex.I) ℙ :=
    (Complex.ofRealCLM.integrable_comp hZ.integrable_im).mul_const Complex.I
  exact (hre.add him).congr (ae_of_all _ fun ω ↦ Complex.re_add_im (Z ω))

/-- The square of the real part of a circularly symmetric complex Gaussian variable is
integrable. -/
theorem integrable_sq_re (hZ : IsCircularComplexGaussian σSq Z) :
    Integrable (fun ω ↦ (Z ω).re ^ 2) ℙ :=
  (hZ.memLp_re 2 (by simp)).integrable_sq

/-- The square of the imaginary part of a circularly symmetric complex Gaussian variable is
integrable. -/
theorem integrable_sq_im (hZ : IsCircularComplexGaussian σSq Z) :
    Integrable (fun ω ↦ (Z ω).im ^ 2) ℙ :=
  (hZ.memLp_im 2 (by simp)).integrable_sq

/-- The squared modulus `‖Z‖^2` of a circularly symmetric complex Gaussian variable is
integrable. -/
theorem integrable_normSq (hZ : IsCircularComplexGaussian σSq Z) :
    Integrable (fun ω ↦ ‖Z ω‖ ^ 2) ℙ := by
  refine (hZ.integrable_sq_re.add hZ.integrable_sq_im).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- The real part of a circularly symmetric complex Gaussian variable has zero mean. -/
theorem integral_re_eq_zero (hZ : IsCircularComplexGaussian σSq Z) :
    ∫ ω, (Z ω).re ∂ℙ = 0 := by
  rw [← integral_map (f := fun x : ℝ ↦ x) hZ.measurable_re.aemeasurable (by fun_prop),
    hZ.map_re]
  exact ProbabilityTheory.integral_id_gaussianReal

/-- The imaginary part of a circularly symmetric complex Gaussian variable has zero mean. -/
theorem integral_im_eq_zero (hZ : IsCircularComplexGaussian σSq Z) :
    ∫ ω, (Z ω).im ∂ℙ = 0 := by
  rw [← integral_map (f := fun x : ℝ ↦ x) hZ.measurable_im.aemeasurable (by fun_prop),
    hZ.map_im]
  exact ProbabilityTheory.integral_id_gaussianReal

/-- A circularly symmetric complex Gaussian random variable has zero mean. -/
theorem integral_eq_zero (hZ : IsCircularComplexGaussian σSq Z) :
    ∫ ω, Z ω ∂ℙ = 0 := by
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re hZ.integrable, RCLike.re_eq_complex_re]
    exact hZ.integral_re_eq_zero
  · rw [← RCLike.im_eq_complex_im, ← integral_im hZ.integrable, RCLike.im_eq_complex_im]
    exact hZ.integral_im_eq_zero

/-- The second moment of the real part of a circularly symmetric complex Gaussian variable is
`σSq / 2`. -/
theorem integral_sq_re_eq (hZ : IsCircularComplexGaussian σSq Z) :
    ∫ ω, (Z ω).re ^ 2 ∂ℙ = σSq / 2 := by
  rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) hZ.measurable_re.aemeasurable (by fun_prop),
    hZ.map_re, TauCeti.Probability.integral_sq_gaussianReal,
    Real.coe_toNNReal _ (div_nonneg hZ.nonneg_var two_pos.le)]
  ring

/-- The second moment of the imaginary part of a circularly symmetric complex Gaussian variable is
`σSq / 2`. -/
theorem integral_sq_im_eq (hZ : IsCircularComplexGaussian σSq Z) :
    ∫ ω, (Z ω).im ^ 2 ∂ℙ = σSq / 2 := by
  rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) hZ.measurable_im.aemeasurable (by fun_prop),
    hZ.map_im, TauCeti.Probability.integral_sq_gaussianReal,
    Real.coe_toNNReal _ (div_nonneg hZ.nonneg_var two_pos.le)]
  ring

/-- The expected squared modulus `𝔼[‖Z‖^2]` of a circularly symmetric complex Gaussian variable is
`σSq`. -/
theorem integral_normSq_eq (hZ : IsCircularComplexGaussian σSq Z) :
    ∫ ω, ‖Z ω‖ ^ 2 ∂ℙ = σSq := by
  have h_eq : (fun ω ↦ ‖Z ω‖ ^ 2) = fun ω ↦ (Z ω).re ^ 2 + (Z ω).im ^ 2 := by
    ext ω
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [h_eq, integral_add hZ.integrable_sq_re hZ.integrable_sq_im, hZ.integral_sq_re_eq,
    hZ.integral_sq_im_eq]
  ring

end IsCircularComplexGaussian

end CircularComplexGaussian

/-! ### Received signal model and instantaneous power expectation -/

section ReceivedSignal

/-- Baseband received signal `y = g * s + n` at a user terminal for effective channel `g`,
transmitted symbol `s`, and additive complex Gaussian noise `n`. -/
def receivedSignal {Ω : Type*} (g s : ℂ) (n : Ω → ℂ) (ω : Ω) : ℂ :=
  g * s + n ω

/-- Definitional unfolding of `receivedSignal`. -/
theorem receivedSignal_def {Ω : Type*} (g s : ℂ) (n : Ω → ℂ) :
    receivedSignal g s n = fun ω ↦ g * s + n ω :=
  rfl

/-- Pointwise evaluation of `receivedSignal`. -/
@[simp, grind =]
theorem receivedSignal_apply {Ω : Type*} (g s : ℂ) (n : Ω → ℂ) (ω : Ω) :
    receivedSignal g s n ω = g * s + n ω :=
  rfl

/-- Measurability of the received signal when the additive noise is measurable. -/
@[fun_prop]
theorem measurable_receivedSignal {Ω : Type*} [MeasurableSpace Ω] (g s : ℂ) {n : Ω → ℂ}
    (hn : Measurable n) : Measurable (receivedSignal g s n) := by
  unfold receivedSignal
  fun_prop

/-- Algebraic expansion of the squared modulus `‖g * s + z‖^2` into signal power, cross term,
and noise power. -/
theorem normSq_receivedSignal_eq (g s z : ℂ) :
    ‖g * s + z‖ ^ 2 = ‖g‖ ^ 2 * ‖s‖ ^ 2 + 2 * ((star (g * s)) * z).re + ‖z‖ ^ 2 := by
  have hgs : ‖g * s‖ ^ 2 = ‖g‖ ^ 2 * ‖s‖ ^ 2 := by
    rw [norm_mul, mul_pow]
  rw [← hgs, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]

/-- The instantaneous received signal power `‖receivedSignal g s n ω‖^2` is integrable when `n` is
circularly symmetric complex Gaussian. -/
theorem integrable_normSq_receivedSignal {σSq : ℝ} (g s : ℂ) {n : Ω → ℂ}
    (hn : IsCircularComplexGaussian σSq n) :
    Integrable (fun ω ↦ ‖receivedSignal g s n ω‖ ^ 2) ℙ := by
  have h_eq : (fun ω ↦ ‖receivedSignal g s n ω‖ ^ 2) =
      fun ω ↦ ‖g‖ ^ 2 * ‖s‖ ^ 2 + 2 * ((star (g * s)) * n ω).re + ‖n ω‖ ^ 2 := by
    ext ω
    exact normSq_receivedSignal_eq g s (n ω)
  rw [h_eq]
  have h_cross : Integrable (fun ω ↦ 2 * ((star (g * s)) * n ω).re) ℙ := by
    have h_re_im : (fun ω ↦ 2 * ((star (g * s)) * n ω).re) =
        fun ω ↦ (2 * (star (g * s)).re) * (n ω).re - (2 * (star (g * s)).im) * (n ω).im := by
      ext ω
      simp only [Complex.mul_re]
      ring
    rw [h_re_im]
    exact (hn.integrable_re.const_mul _).sub (hn.integrable_im.const_mul _)
  exact ((integrable_const _).add h_cross).add hn.integrable_normSq

/-- Expected instantaneous received signal power `𝔼[‖g * s + n‖^2] = ‖g‖^2 * ‖s‖^2 + σSq` for
arbitrary symbol `s` and circularly symmetric complex Gaussian noise `n`. -/
theorem integral_normSq_receivedSignal {σSq : ℝ} (g s : ℂ) {n : Ω → ℂ}
    (hn : IsCircularComplexGaussian σSq n) :
    ∫ ω, ‖receivedSignal g s n ω‖ ^ 2 ∂ℙ = ‖g‖ ^ 2 * ‖s‖ ^ 2 + σSq := by
  have h_eq : (fun ω ↦ ‖receivedSignal g s n ω‖ ^ 2) =
      fun ω ↦ (‖g‖ ^ 2 * ‖s‖ ^ 2 + 2 * ((star (g * s)) * n ω).re) + ‖n ω‖ ^ 2 := by
    ext ω
    exact normSq_receivedSignal_eq g s (n ω)
  have h_cross : Integrable (fun ω ↦ 2 * ((star (g * s)) * n ω).re) ℙ := by
    have h_re_im : (fun ω ↦ 2 * ((star (g * s)) * n ω).re) =
        fun ω ↦ (2 * (star (g * s)).re) * (n ω).re - (2 * (star (g * s)).im) * (n ω).im := by
      ext ω
      simp only [Complex.mul_re]
      ring
    rw [h_re_im]
    exact (hn.integrable_re.const_mul _).sub (hn.integrable_im.const_mul _)
  have h_add1 : Integrable (fun ω ↦ ‖g‖ ^ 2 * ‖s‖ ^ 2 + 2 * ((star (g * s)) * n ω).re) ℙ :=
    (integrable_const _).add h_cross
  have h_int_cross : ∫ ω, 2 * ((star (g * s)) * n ω).re ∂ℙ = 0 := by
    have h_re_im : (fun ω ↦ 2 * ((star (g * s)) * n ω).re) =
        fun ω ↦ (2 * (star (g * s)).re) * (n ω).re - (2 * (star (g * s)).im) * (n ω).im := by
      ext ω
      simp only [Complex.mul_re]
      ring
    rw [h_re_im, integral_sub (hn.integrable_re.const_mul _) (hn.integrable_im.const_mul _),
      integral_const_mul, integral_const_mul, hn.integral_re_eq_zero, hn.integral_im_eq_zero]
    ring
  rw [h_eq, integral_add h_add1 hn.integrable_normSq, integral_add (integrable_const _) h_cross,
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
    h_int_cross, add_zero, hn.integral_normSq_eq]

/-- Expected instantaneous received signal power `𝔼[‖g * s + n‖^2] = ‖g‖^2 + σSq` under the
unit-energy transmitted symbol assumption `‖s‖^2 = 1`. -/
theorem integral_normSq_receivedSignal_of_normSq_eq_one {σSq : ℝ} (g s : ℂ) {n : Ω → ℂ}
    (hs : ‖s‖ ^ 2 = 1) (hn : IsCircularComplexGaussian σSq n) :
    ∫ ω, ‖receivedSignal g s n ω‖ ^ 2 ∂ℙ = ‖g‖ ^ 2 + σSq := by
  rw [integral_normSq_receivedSignal g s hn, hs, mul_one]

end ReceivedSignal

/-! ### RSRP user power measurement, expectation, variance, and Chebyshev concentration -/

section RSRPMeasurement

/-- Reference signal received power (RSRP) measurement formed by averaging `Q` instantaneous
received power samples: `rsrpMeasurement Q g s noise ω = (∑ q, ‖g * s + noise q ω‖^2) / Q`. -/
def rsrpMeasurement {Ω : Type*} (Q : ℕ) (g s : ℂ) (noise : Fin Q → Ω → ℂ) (ω : Ω) : ℝ :=
  (∑ q : Fin Q, ‖receivedSignal g s (noise q) ω‖ ^ 2) / (Q : ℝ)

/-- Definitional unfolding of `rsrpMeasurement`. -/
theorem rsrpMeasurement_def {Ω : Type*} (Q : ℕ) (g s : ℂ) (noise : Fin Q → Ω → ℂ) :
    rsrpMeasurement Q g s noise =
      fun ω ↦ (∑ q : Fin Q, ‖receivedSignal g s (noise q) ω‖ ^ 2) / (Q : ℝ) :=
  rfl

/-- Pointwise evaluation of `rsrpMeasurement`. -/
@[simp, grind =]
theorem rsrpMeasurement_apply {Ω : Type*} (Q : ℕ) (g s : ℂ) (noise : Fin Q → Ω → ℂ) (ω : Ω) :
    rsrpMeasurement Q g s noise ω =
      (∑ q : Fin Q, ‖receivedSignal g s (noise q) ω‖ ^ 2) / (Q : ℝ) :=
  rfl

/-- Every RSRP power measurement sample average is nonnegative. -/
theorem rsrpMeasurement_nonneg {Ω : Type*} (Q : ℕ) (g s : ℂ) (noise : Fin Q → Ω → ℂ) (ω : Ω) :
    0 ≤ rsrpMeasurement Q g s noise ω := by
  unfold rsrpMeasurement
  positivity

/-- Measurability of the RSRP measurement when each noise sample is measurable. -/
@[fun_prop]
theorem measurable_rsrpMeasurement {Ω : Type*} [MeasurableSpace Ω] (Q : ℕ) (g s : ℂ)
    {noise : Fin Q → Ω → ℂ} (h_meas : ∀ q : Fin Q, Measurable (noise q)) :
    Measurable (rsrpMeasurement Q g s noise) := by
  unfold rsrpMeasurement
  fun_prop

private lemma memLp_const_add_sq_of_measurePreserving {Ω : Type*} [MeasureSpace Ω]
    {X : Ω → ℝ} {v : ℝ≥0} (hmp : MeasurePreserving X ℙ (ProbabilityTheory.gaussianReal 0 v))
    (c : ℝ) : MemLp (fun ω ↦ (c + X ω) ^ 2) 2 ℙ := by
  let q : Polynomial ℝ := (Polynomial.C c + Polynomial.X) ^ 2
  have hq : MemLp (fun x : ℝ ↦ q.eval x) 2 (ProbabilityTheory.gaussianReal 0 v) :=
    TauCeti.memLp_two_eval_gaussianReal 0 v q
  have h_comp : MemLp (fun ω ↦ q.eval (X ω)) 2 ℙ :=
    (memLp_map_measure_iff (g := fun x : ℝ ↦ q.eval x) (by fun_prop)
      hmp.aemeasurable).mp (hmp.map_eq ▸ hq)
  simpa [q] using h_comp

private lemma variance_const_add_sq_of_measurePreserving {Ω : Type*} [MeasureSpace Ω]
    {X : Ω → ℝ} {v : ℝ≥0} (hmp : MeasurePreserving X ℙ (ProbabilityTheory.gaussianReal 0 v))
    (c : ℝ) :
    ProbabilityTheory.variance (fun ω ↦ (c + X ω) ^ 2) ℙ =
      4 * c ^ 2 * (v : ℝ) + 2 * (v : ℝ) ^ 2 := by
  let μ : Measure ℝ := ProbabilityTheory.gaussianReal 0 v
  rw [hmp.variance_fun_comp (f := fun x : ℝ ↦ (c + x) ^ 2) (by fun_prop)]
  let q : Polynomial ℝ := (Polynomial.C c + Polynomial.X) ^ 2
  have h_memLp : MemLp (fun x : ℝ ↦ (c + x) ^ 2) 2 μ := by
    simpa [q] using TauCeti.memLp_two_eval_gaussianReal 0 v q
  rw [ProbabilityTheory.variance_eq_sub h_memLp]
  have hp1 : Integrable (fun x : ℝ ↦ x) μ := by
    simpa using TauCeti.integrable_pow_gaussianReal 0 v 1
  have hp2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := TauCeti.integrable_pow_gaussianReal 0 v 2
  have hp3 : Integrable (fun x : ℝ ↦ x ^ 3) μ := TauCeti.integrable_pow_gaussianReal 0 v 3
  have hp4 : Integrable (fun x : ℝ ↦ x ^ 4) μ := TauCeti.integrable_pow_gaussianReal 0 v 4
  have hi1 : ∫ x : ℝ, x ∂μ = 0 := ProbabilityTheory.integral_id_gaussianReal
  have hi2 : ∫ x : ℝ, x ^ 2 ∂μ = (v : ℝ) := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v
  have hi3 : ∫ x : ℝ, x ^ 3 ∂μ = 0 := by
    simpa [ProbabilityTheory.centralMoment] using
      TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v 1
  have hi4 : ∫ x : ℝ, x ^ 4 ∂μ = 3 * (v : ℝ) ^ 2 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
  have h_int2 : ∫ x : ℝ, (c + x) ^ 2 ∂μ = c ^ 2 + (v : ℝ) := by
    have h_exp : (fun x : ℝ ↦ (c + x) ^ 2) = fun x : ℝ ↦ c ^ 2 + 2 * c * x + x ^ 2 := by
      ext x; ring
    have ha2 : Integrable (fun x : ℝ ↦ c ^ 2 + 2 * c * x) μ :=
      (integrable_const _).add (hp1.const_mul _)
    rw [h_exp, integral_add ha2 hp2, integral_add (integrable_const _) (hp1.const_mul _),
      integral_const, integral_const_mul, smul_eq_mul, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul, hi1, hi2]
    ring
  have h_int4 : ∫ x : ℝ, ((c + x) ^ 2) ^ 2 ∂μ =
      c ^ 4 + 6 * c ^ 2 * (v : ℝ) + 3 * (v : ℝ) ^ 2 := by
    have h_exp : (fun x : ℝ ↦ ((c + x) ^ 2) ^ 2) =
        fun x : ℝ ↦ c ^ 4 + 4 * c ^ 3 * x + 6 * c ^ 2 * x ^ 2 + 4 * c * x ^ 3 + x ^ 4 := by
      ext x; ring
    have ha : Integrable (fun x : ℝ ↦ c ^ 4 + 4 * c ^ 3 * x) μ :=
      (integrable_const _).add (hp1.const_mul _)
    have hb : Integrable (fun x : ℝ ↦ c ^ 4 + 4 * c ^ 3 * x + 6 * c ^ 2 * x ^ 2) μ :=
      ha.add (hp2.const_mul _)
    have hc : Integrable
        (fun x : ℝ ↦ c ^ 4 + 4 * c ^ 3 * x + 6 * c ^ 2 * x ^ 2 + 4 * c * x ^ 3) μ :=
      hb.add (hp3.const_mul _)
    rw [h_exp, integral_add hc hp4, integral_add hb (hp3.const_mul _),
      integral_add ha (hp2.const_mul _), integral_add (integrable_const _) (hp1.const_mul _),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, hi1, hi2, hi3, hi4]
    ring
  simp only [Pi.pow_apply] at h_int4 ⊢
  rw [h_int4, h_int2]
  ring

private lemma memLp_normSq_receivedSignal {Ω : Type*} [MeasureSpace Ω] {σSq : ℝ} (g s : ℂ)
    {n : Ω → ℂ} (hn : IsCircularComplexGaussian σSq n) :
    MemLp (fun ω ↦ ‖receivedSignal g s n ω‖ ^ 2) 2 ℙ := by
  have h_eq : (fun ω ↦ ‖receivedSignal g s n ω‖ ^ 2) =
      fun ω ↦ ((g * s).re + (n ω).re) ^ 2 + ((g * s).im + (n ω).im) ^ 2 := by
    ext ω
    rw [receivedSignal_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im]
    ring
  rw [h_eq]
  exact (memLp_const_add_sq_of_measurePreserving hn.measurePreserving_re (g * s).re).add
    (memLp_const_add_sq_of_measurePreserving hn.measurePreserving_im (g * s).im)

private lemma variance_normSq_receivedSignal_eq {Ω : Type*} [MeasureSpace Ω] {σSq : ℝ} (g s : ℂ)
    {n : Ω → ℂ} (hn : IsCircularComplexGaussian σSq n) :
    ProbabilityTheory.variance (fun ω ↦ ‖receivedSignal g s n ω‖ ^ 2) ℙ =
      2 * ‖g‖ ^ 2 * ‖s‖ ^ 2 * σSq + σSq ^ 2 := by
  let a : ℂ := g * s
  have h_eq : (fun ω ↦ ‖receivedSignal g s n ω‖ ^ 2) =
      fun ω ↦ (a.re + (n ω).re) ^ 2 + (a.im + (n ω).im) ^ 2 := by
    ext ω
    rw [receivedSignal_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [a, Complex.add_re, Complex.add_im]
    ring
  have h_indep : ProbabilityTheory.IndepFun
      (fun ω ↦ (a.re + (n ω).re) ^ 2) (fun ω ↦ (a.im + (n ω).im) ^ 2) ℙ :=
    hn.indepFun_re_im.comp (φ := fun x : ℝ ↦ (a.re + x) ^ 2)
      (ψ := fun y : ℝ ↦ (a.im + y) ^ 2) (by fun_prop) (by fun_prop)
  rw [h_eq, ProbabilityTheory.IndepFun.variance_fun_add
    (memLp_const_add_sq_of_measurePreserving hn.measurePreserving_re a.re)
    (memLp_const_add_sq_of_measurePreserving hn.measurePreserving_im a.im) h_indep,
    variance_const_add_sq_of_measurePreserving hn.measurePreserving_re a.re,
    variance_const_add_sq_of_measurePreserving hn.measurePreserving_im a.im]
  have ha_sq : a.re ^ 2 + a.im ^ 2 = ‖g‖ ^ 2 * ‖s‖ ^ 2 := by
    have h1 : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [h1]
    simp [a, mul_pow]
  have hv : ((Real.toNNReal (σSq / 2) : ℝ≥0) : ℝ) = σSq / 2 :=
    Real.coe_toNNReal _ (div_nonneg hn.nonneg_var two_pos.le)
  rw [hv]
  calc
    4 * a.re ^ 2 * (σSq / 2) + 2 * (σSq / 2) ^ 2 +
        (4 * a.im ^ 2 * (σSq / 2) + 2 * (σSq / 2) ^ 2)
      = 4 * (a.re ^ 2 + a.im ^ 2) * (σSq / 2) + 4 * (σSq / 2) ^ 2 := by ring
    _ = 4 * (‖g‖ ^ 2 * ‖s‖ ^ 2) * (σSq / 2) + 4 * (σSq / 2) ^ 2 := by rw [ha_sq]
    _ = 2 * ‖g‖ ^ 2 * ‖s‖ ^ 2 * σSq + σSq ^ 2 := by ring

/-- The RSRP power measurement lies in `L²` when all `Q` noise samples are circularly symmetric
complex Gaussian. -/
theorem memLp_rsrpMeasurement {Ω : Type*} [MeasureSpace Ω] (Q : ℕ) {σSq : ℝ} (g s : ℂ)
    {noise : Fin Q → Ω → ℂ} (h_gauss : ∀ q : Fin Q, IsCircularComplexGaussian σSq (noise q)) :
    MemLp (rsrpMeasurement Q g s noise) 2 ℙ := by
  have h_sum : MemLp (∑ q : Fin Q, fun ω ↦ ‖receivedSignal g s (noise q) ω‖ ^ 2) 2 ℙ :=
    memLp_finsetSum' Finset.univ fun q _ ↦ memLp_normSq_receivedSignal g s (h_gauss q)
  have h_eq : rsrpMeasurement Q g s noise =
      (Q : ℝ)⁻¹ • ∑ q : Fin Q, fun ω ↦ ‖receivedSignal g s (noise q) ω‖ ^ 2 := by
    ext ω
    simp [rsrpMeasurement, Finset.sum_apply, div_eq_inv_mul]
  rw [h_eq]
  exact h_sum.const_smul (Q : ℝ)⁻¹

/-- Exact variance of the RSRP power measurement for general symbol energy:
`Var[rsrpMeasurement Q g s noise] = (2 * ‖g‖^2 * ‖s‖^2 * σSq + σSq^2) / Q` when `Q > 0` and
the `Q` noise samples are mutually independent circularly symmetric complex Gaussian variables. -/
theorem variance_rsrpMeasurement_eq_general {Ω : Type*} [MeasureSpace Ω] (Q : ℕ) [NeZero Q]
    {σSq : ℝ} (g s : ℂ) {noise : Fin Q → Ω → ℂ} (h_indep : ProbabilityTheory.iIndepFun noise ℙ)
    (h_gauss : ∀ q : Fin Q, IsCircularComplexGaussian σSq (noise q)) :
    ProbabilityTheory.variance (rsrpMeasurement Q g s noise) ℙ =
      (2 * ‖g‖ ^ 2 * ‖s‖ ^ 2 * σSq + σSq ^ 2) / (Q : ℝ) := by
  let X : Fin Q → Ω → ℝ := fun q ω ↦ ‖receivedSignal g s (noise q) ω‖ ^ 2
  have h_eq : rsrpMeasurement Q g s noise = fun ω ↦ (Q : ℝ)⁻¹ * (∑ q : Fin Q, X q) ω := by
    ext ω
    simp [rsrpMeasurement, X, Finset.sum_apply, div_eq_inv_mul]
  have h_pair : Set.Pairwise (↑(Finset.univ : Finset (Fin Q))) fun i j ↦ X i ⟂ᵢ[ℙ] X j := by
    intro i _ j _ hij
    have h_meas : Measurable (fun z : ℂ ↦ ‖g * s + z‖ ^ 2) := by fun_prop
    exact (h_indep.indepFun hij).comp h_meas h_meas
  rw [h_eq, ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.IndepFun.variance_sum
      (fun q _ ↦ memLp_normSq_receivedSignal g s (h_gauss q)) h_pair]
  rw [Finset.sum_congr rfl fun q _ ↦ variance_normSq_receivedSignal_eq g s (h_gauss q)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hQ' : (Q : ℝ) ≠ 0 := NeZero.natCast_ne Q ℝ
  field_simp

/-- Exact variance of the RSRP power measurement under unit-energy symbol transmission
(`‖s‖^2 = 1`) for `Q > 0`:
`Var[rsrpMeasurement Q g s noise] = (2 * ‖g‖^2 * σSq + σSq^2) / Q`. -/
theorem variance_rsrpMeasurement_eq {Ω : Type*} [MeasureSpace Ω] (Q : ℕ) [NeZero Q] {σSq : ℝ}
    (g s : ℂ) (hs : ‖s‖ ^ 2 = 1) {noise : Fin Q → Ω → ℂ}
    (h_indep : ProbabilityTheory.iIndepFun noise ℙ)
    (h_gauss : ∀ q : Fin Q, IsCircularComplexGaussian σSq (noise q)) :
    ProbabilityTheory.variance (rsrpMeasurement Q g s noise) ℙ =
      (2 * ‖g‖ ^ 2 * σSq + σSq ^ 2) / (Q : ℝ) := by
  rw [variance_rsrpMeasurement_eq_general Q g s h_indep h_gauss, hs, mul_one]

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]

/-- The RSRP power measurement is integrable when all `Q` noise samples are circularly symmetric
complex Gaussian. -/
theorem integrable_rsrpMeasurement (Q : ℕ) {σSq : ℝ} (g s : ℂ) {noise : Fin Q → Ω → ℂ}
    (h_gauss : ∀ q : Fin Q, IsCircularComplexGaussian σSq (noise q)) :
    Integrable (rsrpMeasurement Q g s noise) ℙ := by
  unfold rsrpMeasurement
  exact (integrable_finsetSum Finset.univ fun q _ ↦
    integrable_normSq_receivedSignal g s (h_gauss q)).div_const (Q : ℝ)

/-- Exact expectation of the RSRP measurement for general symbol energy:
`𝔼[rsrpMeasurement Q g s noise] = ‖g‖^2 * ‖s‖^2 + σSq` for `Q > 0`. -/
theorem integral_rsrpMeasurement_eq_general (Q : ℕ) [NeZero Q] {σSq : ℝ} (g s : ℂ)
    {noise : Fin Q → Ω → ℂ} (h_gauss : ∀ q : Fin Q, IsCircularComplexGaussian σSq (noise q)) :
    ∫ ω, rsrpMeasurement Q g s noise ω ∂ℙ = ‖g‖ ^ 2 * ‖s‖ ^ 2 + σSq := by
  unfold rsrpMeasurement
  rw [integral_div, integral_finsetSum Finset.univ fun q _ ↦
    integrable_normSq_receivedSignal g s (h_gauss q)]
  rw [Finset.sum_congr rfl fun q _ ↦ integral_normSq_receivedSignal g s (h_gauss q)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hQ : (Q : ℝ) ≠ 0 := NeZero.natCast_ne Q ℝ
  field_simp

/-- Exact expectation of the RSRP measurement under unit-energy symbol transmission (`‖s‖^2 = 1`):
`𝔼[rsrpMeasurement Q g s noise] = ‖g‖^2 + σSq` for `Q > 0`. -/
theorem integral_rsrpMeasurement_eq (Q : ℕ) [NeZero Q] {σSq : ℝ} (g s : ℂ)
    (hs : ‖s‖ ^ 2 = 1) {noise : Fin Q → Ω → ℂ}
    (h_gauss : ∀ q : Fin Q, IsCircularComplexGaussian σSq (noise q)) :
    ∫ ω, rsrpMeasurement Q g s noise ω ∂ℙ = ‖g‖ ^ 2 + σSq := by
  rw [integral_rsrpMeasurement_eq_general Q g s h_gauss, hs, mul_one]

/-- Chebyshev concentration inequality for the RSRP user power measurement: for `Q > 0`, unit-energy
symbol `‖s‖^2 = 1`, mutually independent circularly symmetric complex Gaussian noise samples, and
any deviation threshold `ε > 0`,
`ℙ {ω | ε ≤ |rsrpMeasurement Q g s noise ω - (‖g‖^2 + σSq)|} ≤`
`ENNReal.ofReal ((2 * ‖g‖^2 * σSq + σSq^2) / (Q * ε^2))`. -/
theorem prob_abs_rsrpMeasurement_sub_ge (Q : ℕ) [NeZero Q] {σSq : ℝ} (g s : ℂ)
    (hs : ‖s‖ ^ 2 = 1) {noise : Fin Q → Ω → ℂ} (h_indep : ProbabilityTheory.iIndepFun noise ℙ)
    (h_gauss : ∀ q : Fin Q, IsCircularComplexGaussian σSq (noise q)) {ε : ℝ} (hε : 0 < ε) :
    ℙ {ω | ε ≤ |rsrpMeasurement Q g s noise ω - (‖g‖ ^ 2 + σSq)|} ≤
      ENNReal.ofReal ((2 * ‖g‖ ^ 2 * σSq + σSq ^ 2) / ((Q : ℝ) * ε ^ 2)) := by
  have h_cheb := ProbabilityTheory.meas_ge_le_variance_div_sq
    (memLp_rsrpMeasurement Q g s h_gauss) hε
  have h_mean : ℙ[rsrpMeasurement Q g s noise] = ‖g‖ ^ 2 + σSq :=
    integral_rsrpMeasurement_eq Q g s hs h_gauss
  have h_var : ProbabilityTheory.variance (rsrpMeasurement Q g s noise) ℙ =
      (2 * ‖g‖ ^ 2 * σSq + σSq ^ 2) / (Q : ℝ) :=
    variance_rsrpMeasurement_eq Q g s hs h_indep h_gauss
  rw [h_mean, h_var, div_div] at h_cheb
  exact h_cheb

/-- Asymptotic convergence in probability of the RSRP user power measurement to `‖g‖^2 + σSq` as
the number of samples `Q → ∞`. -/
theorem tendsto_prob_abs_rsrpMeasurement_sub_ge {σSq : ℝ} (g s : ℂ) (hs : ‖s‖ ^ 2 = 1)
    (Ω : ℕ → Type*) [∀ Q, MeasureSpace (Ω Q)]
    [∀ Q, IsProbabilityMeasure (ℙ : Measure (Ω Q))]
    (noise : ∀ Q : ℕ, Fin Q → Ω Q → ℂ)
    (h_indep : ∀ Q : ℕ, ProbabilityTheory.iIndepFun (noise Q) (ℙ : Measure (Ω Q)))
    (h_gauss : ∀ (Q : ℕ) (q : Fin Q), IsCircularComplexGaussian σSq (noise Q q))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun Q : ℕ ↦ (ℙ : Measure (Ω Q))
        {ω | ε ≤ |rsrpMeasurement Q g s (noise Q) ω - (‖g‖ ^ 2 + σSq)|})
      Filter.atTop (nhds 0) := by
  have h_bound_tendsto : Filter.Tendsto
      (fun Q : ℕ ↦ ENNReal.ofReal ((2 * ‖g‖ ^ 2 * σSq + σSq ^ 2) / ((Q : ℝ) * ε ^ 2)))
      Filter.atTop (nhds 0) := by
    have h_real : Filter.Tendsto
        (fun Q : ℕ ↦ (2 * ‖g‖ ^ 2 * σSq + σSq ^ 2) / ((Q : ℝ) * ε ^ 2))
        Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hε))
    simpa using ENNReal.tendsto_ofReal h_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_bound_tendsto
    (Eventually.of_forall fun _ ↦ by simp) ?_
  rw [eventually_atTop]
  refine ⟨1, fun Q hQ ↦ ?_⟩
  have hne : NeZero Q := ⟨by omega⟩
  exact prob_abs_rsrpMeasurement_sub_ge Q g s hs (h_indep Q) (h_gauss Q) hε

/-- Joint non-vacuity witness: for every sample count `Q : ℕ` and variance `σSq ≥ 0`, there exists
a probability space carrying `Q` mutually independent circularly symmetric complex Gaussian noise
random variables with variance `σSq`. -/
theorem exists_iIndepFun_isCircularComplexGaussian (Q : ℕ) {σSq : ℝ} (hσ : 0 ≤ σSq) :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (noise : Fin Q → Ω → ℂ),
      ProbabilityTheory.iIndepFun noise ℙ ∧
      ∀ q : Fin Q, IsCircularComplexGaussian σSq (noise q) := by
  let v : ℝ≥0 := Real.toNNReal (σSq / 2)
  let μ₀ : Measure (ℝ × ℝ) :=
    (ProbabilityTheory.gaussianReal 0 v).prod (ProbabilityTheory.gaussianReal 0 v)
  let Ω : Type := Fin Q → ℝ × ℝ
  let μ : Measure Ω := Measure.pi (fun _ : Fin Q ↦ μ₀)
  let _ : MeasureSpace Ω := ⟨μ⟩
  have _ : IsProbabilityMeasure (ℙ : Measure Ω) := Measure.pi.instIsProbabilityMeasure _
  let coord : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  let noise : Fin Q → Ω → ℂ := fun q ω ↦ coord (ω q)
  have h_coord_meas : Measurable coord := by fun_prop
  have h_eval_indep : ProbabilityTheory.iIndepFun (fun (q : Fin Q) (ω : Ω) ↦ ω q) ℙ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have h_noise_indep : ProbabilityTheory.iIndepFun noise ℙ :=
    h_eval_indep.comp (fun _ ↦ coord) (fun _ ↦ h_coord_meas)
  refine ⟨Ω, inferInstance, inferInstance, noise, h_noise_indep, fun q ↦ ?_⟩
  have h_mp_q : MeasurePreserving (fun ω : Ω ↦ ω q) ℙ μ₀ :=
    measurePreserving_eval (fun _ : Fin Q ↦ μ₀) q
  have h_re_eq : (fun ω : Ω ↦ (noise q ω).re) = Prod.fst ∘ (fun ω : Ω ↦ ω q) := by
    ext ω
    simp [noise, coord]
  have h_im_eq : (fun ω : Ω ↦ (noise q ω).im) = Prod.snd ∘ (fun ω : Ω ↦ ω q) := by
    ext ω
    simp [noise, coord]
  have h_re_map : Measure.map (fun ω : Ω ↦ (noise q ω).re) ℙ =
      ProbabilityTheory.gaussianReal 0 v := by
    rw [h_re_eq, ← Measure.map_map measurable_fst h_mp_q.measurable, h_mp_q.map_eq]
    simp [μ₀, Measure.map_fst_prod]
  have h_im_map : Measure.map (fun ω : Ω ↦ (noise q ω).im) ℙ =
      ProbabilityTheory.gaussianReal 0 v := by
    rw [h_im_eq, ← Measure.map_map measurable_snd h_mp_q.measurable, h_mp_q.map_eq]
    simp [μ₀, Measure.map_snd_prod]
  refine ⟨hσ, h_coord_meas.comp h_mp_q.measurable, ?_, h_re_map, h_im_map⟩
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop),
    h_re_map, h_im_map]
  have h_pair_eq : (fun ω : Ω ↦ ((noise q ω).re, (noise q ω).im)) = fun ω : Ω ↦ ω q := by
    ext ω <;> simp [noise, coord]
  rw [h_pair_eq]
  exact h_mp_q.map_eq

end RSRPMeasurement

end Papers.arxiv_2309_08275
