module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven D Miller, "A Stochastic Differential
   Equation For Laser Propagation In Medias With Random Gaussian Absorption Coefficients: A
   Modified Beer's Law Solution Via A Van Kampen Cluster Expansion", arXiv:2301.12752 (v2),
   https://arxiv.org/abs/2301.12752. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Moments

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Gaussian Random Fields, Correlation Kernels, and Stochastic Absorption

This module formalizes the one-dimensional spatial Gaussian random field framework and stochastic
absorption coefficient of `arXiv:2301.12752v2` (Section 2 and Appendix A). Using Mathlib's
`ProbabilityTheory.IsGaussianProcess`, `ProbabilityTheory.gaussianReal`, and
`ProbabilityTheory.multivariateGaussian`, it defines:

- Power-exponential correlation kernels `correlationAnsatz C ζ κ` and the Gaussian correlation
  kernel `gaussianCorrelationKernel C ζ`, including symmetry, diagonal value, stationarity under
  spatial shifts, positivity, and the off-diagonal white-noise limit as `ζ → 0⁺`.
- `IsCenteredGaussianField G corr P` for a sample-continuous centered Gaussian random field on
  `ℝ` with two-point covariance kernel `corr`, together with marginal and finite-dimensional
  multivariate Gaussian laws, sample-path boundedness on compact subsets (and general compact
  boundedness for continuous functions `bddAbove_abs_isCompact_of_continuous`), vanishing of
  one-point and multivariate linear-combination cumulants of order `≥ 3` (via
  `PaperLib.Probability.Moments.Cumulant`), the joint cumulant-generating function `jointCGF`
  with its quadratic formula, second-order covariance identity, and vanishing iterated Fréchet
  derivatives of order `≥ 3`, and the uncorrelatedness criterion `AreUncorrelatedFields`.
- The stochastic absorption coefficient
  `stochasticAbsorption sigmaA α G Z ω = sigmaA + α * sigmaA * G Z ω`, proving that its expectation
  is `sigmaA`, its two-point correlation is `sigmaA ^ 2 + α ^ 2 * sigmaA ^ 2 * corr Z₁ Z₂`, its
  two-point correlation is shift-invariant when `corr` is stationary, and its diagonal variance
  has vanishing derivative.
- The stochastic mean free path
  `stochasticMFP sigmaA α G Z ω = |stochasticAbsorption sigmaA α G Z ω|⁻¹`, its geometric series
  expansion on `{|α * G Z ω| < 1}`, and the exact expectation of the `2N`-term Taylor
  approximation in terms of double factorials `(2k - 1)‼`.

## Main declarations

- `correlationAnsatz`, `correlationAnsatz_comm`, `correlationAnsatz_self`,
  `correlationAnsatz_shift`, `correlationAnsatz_nonneg`, `correlationAnsatz_pos`,
  `tendsto_correlationAnsatz_zero`, `gaussianCorrelationKernel`,
  `gaussianCorrelationKernel_comm`, `gaussianCorrelationKernel_self`,
  `gaussianCorrelationKernel_shift`, `tendsto_gaussianCorrelationKernel_zero`: correlation kernels
  and white-noise limit.
- `IsCenteredGaussianField`, `AreUncorrelatedFields`, `bddAbove_abs_isCompact_of_continuous`,
  `jointCGF`, `jointCGF_def`: centered sample-continuous Gaussian random fields on `ℝ`, pairwise
  uncorrelatedness, general compact boundedness, and joint CGF.
- `IsCenteredGaussianField.hasGaussianLaw_eval`,
  `IsCenteredGaussianField.hasGaussianLaw_finset_sum`, `IsCenteredGaussianField.variance_eval`,
  `IsCenteredGaussianField.law_eval`, `IsCenteredGaussianField.bddAbove_abs_isCompact`,
  `IsCenteredGaussianField.bddAbove_abs_Icc`, `IsCenteredGaussianField.covMatrix_posSemidef`,
  `IsCenteredGaussianField.law_fin`,
  `IsCenteredGaussianField.cumulant_eval_of_three_le`,
  `IsCenteredGaussianField.cumulant_finset_sum_of_three_le`,
  `IsCenteredGaussianField.jointCGF_eq`,
  `IsCenteredGaussianField.iteratedFDeriv_two_jointCGF_eq`,
  `IsCenteredGaussianField.iteratedFDeriv_jointCGF_eq_zero_of_three_le`: marginal and
  finite-dimensional Gaussian laws, compact sample-path boundedness, higher-order cumulant
  vanishing, and quadratic joint CGF with second-order covariance identity and vanishing
  derivatives of order `≥ 3`.
- `stochasticAbsorption`, `integral_stochasticAbsorption`, `integral_stochasticAbsorption_mul`,
  `integral_stochasticAbsorption_mul_shift`, `deriv_integral_stochasticAbsorption_sq`:
  first and second moments and stationarity of the stochastic absorption coefficient.
- `deterministicMFP`, `stochasticMFP`, `stochasticMFP_eq_tsum`,
  `integral_stochasticMFP_taylor_even`: stochastic mean free path series and truncated Gaussian
  expectation.

## Source correspondence

- `LASERTEXNTNUPDATE.tex` (`arXiv:2301.12752v2`, Section 2 &
  Appendix A):
  - Definition 2.1, Equations (2.1)–(2.10) (`LASERTEXNTNUPDATE.tex:182-236`): `correlationAnsatz`,
    `correlationAnsatz_comm`, `correlationAnsatz_self`, `correlationAnsatz_shift`,
    `correlationAnsatz_nonneg`, `correlationAnsatz_pos`, `tendsto_correlationAnsatz_zero`,
    `gaussianCorrelationKernel`, `tendsto_gaussianCorrelationKernel_zero`,
    `IsCenteredGaussianField`, `IsCenteredGaussianField.hasGaussianLaw_finset_sum`,
    `IsCenteredGaussianField.cumulant_eval_of_three_le`,
    `IsCenteredGaussianField.cumulant_finset_sum_of_three_le`, `jointCGF`,
    `IsCenteredGaussianField.jointCGF_eq`,
    `IsCenteredGaussianField.iteratedFDeriv_two_jointCGF_eq` (Eq. (2.9)),
    `IsCenteredGaussianField.iteratedFDeriv_jointCGF_eq_zero_of_three_le`.
  - Proposition 2.2, Equations (2.16)–(2.20) (`LASERTEXNTNUPDATE.tex:270-297`):
    `stochasticAbsorption`, `integral_stochasticAbsorption`, `integral_stochasticAbsorption_mul`,
    `integral_stochasticAbsorption_mul_shift`, `deriv_integral_stochasticAbsorption_sq`.
  - Lemma 2.3, Equations (2.21)–(2.25) (`LASERTEXNTNUPDATE.tex:304-336`): `deterministicMFP`,
    `stochasticMFP`, `stochasticMFP_eq_tsum`, `integral_stochasticMFP_taylor_even`.
  - Appendix A, Definitions A.1, A.3, A.4, A.5, Equations (A.1)–(A.12)
    (`LASERTEXNTNUPDATE.tex:654-735`): `IsCenteredGaussianField`,
    `bddAbove_abs_isCompact_of_continuous`, `IsCenteredGaussianField.bddAbove_abs_isCompact`,
    `IsCenteredGaussianField.bddAbove_abs_Icc`, `AreUncorrelatedFields` (together with
    `IsCenteredGaussianField.covMatrix_posSemidef` and `IsCenteredGaussianField.law_fin` for
    finite-dimensional covariance positivity and multivariate Gaussian marginals).

## Formalization notes

- In Lemma 2.3 (Equations (2.22)–(2.25)), the full expectation `E[|A(Z)|⁻¹]` diverges for a
  non-degenerate Gaussian random variable `G(Z) ~ N(0, C)` (`C > 0, α > 0`), and the formal
  even-moment coefficient `R(α, C, Q)` omits the Gaussian double factorial `(2k - 1)‼`; see
  `Papers/arxiv-2301.12752/README.md` (`## Formalization Notes`) and `WitnessesAndErrata.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Nat NNReal ENNReal Matrix

namespace Papers.arxiv_2301_12752

/-! ### 1. Correlation Kernels and White-Noise Limit -/

/-- Power-exponential spatial correlation kernel
`corr(Z₁, Z₂; ζ) = C * exp(-|Z₁ - Z₂|^κ * ζ^(-κ))` with amplitude `C`, correlation length `ζ`,
and exponent `κ` (`κ = 1` for exponential colored noise, `κ = 2` for Gaussian decay). -/
def correlationAnsatz (C ζ κ Z₁ Z₂ : ℝ) : ℝ :=
  C * Real.exp (-|Z₁ - Z₂| ^ κ * ζ ^ (-κ))

theorem correlationAnsatz_def (C ζ κ Z₁ Z₂ : ℝ) :
    correlationAnsatz C ζ κ Z₁ Z₂ = C * Real.exp (-|Z₁ - Z₂| ^ κ * ζ ^ (-κ)) := rfl

/-- The power-exponential correlation kernel is symmetric in its spatial arguments. -/
theorem correlationAnsatz_comm (C ζ κ Z₁ Z₂ : ℝ) :
    correlationAnsatz C ζ κ Z₁ Z₂ = correlationAnsatz C ζ κ Z₂ Z₁ := by
  simp [correlationAnsatz, abs_sub_comm]

/-- On the diagonal `Z₁ = Z₂`, the power-exponential correlation kernel equals `C` for `κ > 0`. -/
theorem correlationAnsatz_self (C ζ : ℝ) {κ : ℝ} (hκ : 0 < κ) (Z : ℝ) :
    correlationAnsatz C ζ κ Z Z = C := by
  simp [correlationAnsatz, Real.zero_rpow hκ.ne']

/-- The power-exponential correlation kernel is invariant under simultaneous spatial
translations. -/
theorem correlationAnsatz_shift (C ζ κ Z₁ Z₂ d : ℝ) :
    correlationAnsatz C ζ κ (Z₁ + d) (Z₂ + d) = correlationAnsatz C ζ κ Z₁ Z₂ := by
  simp [correlationAnsatz]

/-- For `0 ≤ C`, the power-exponential correlation kernel is everywhere nonnegative. -/
theorem correlationAnsatz_nonneg {C : ℝ} (hC : 0 ≤ C) (ζ κ Z₁ Z₂ : ℝ) :
    0 ≤ correlationAnsatz C ζ κ Z₁ Z₂ := by
  rw [correlationAnsatz]
  positivity

/-- For `0 < C`, the power-exponential correlation kernel is everywhere strictly positive. -/
theorem correlationAnsatz_pos {C : ℝ} (hC : 0 < C) (ζ κ Z₁ Z₂ : ℝ) :
    0 < correlationAnsatz C ζ κ Z₁ Z₂ := by
  rw [correlationAnsatz]
  positivity

/-- Off the diagonal (`Z₁ ≠ Z₂`), the power-exponential correlation kernel with `κ > 0` vanishes
in the white-noise limit `ζ → 0⁺`. -/
theorem tendsto_correlationAnsatz_zero (C : ℝ) {κ : ℝ} (hκ : 0 < κ) {Z₁ Z₂ : ℝ} (hZ : Z₁ ≠ Z₂) :
    Tendsto (fun ζ ↦ correlationAnsatz C ζ κ Z₁ Z₂) (𝓝[>] 0) (𝓝 0) := by
  have hd : 0 < |Z₁ - Z₂| ^ κ := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hZ)) κ
  have hrpow : Tendsto (fun ζ : ℝ ↦ ζ ^ κ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun ζ : ℝ ↦ ζ ^ κ) 0 :=
        Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)
      simpa [Real.zero_rpow hκ.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
      exact Real.rpow_pos_of_pos hζ κ
  have hinv : Tendsto (fun ζ : ℝ ↦ ζ ^ (-κ)) (𝓝[>] 0) atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp hrpow).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
    simp [Real.rpow_neg hζ.le]
  have harg : Tendsto (fun ζ : ℝ ↦ -|Z₁ - Z₂| ^ κ * ζ ^ (-κ)) (𝓝[>] 0) atBot := by
    have hmul : Tendsto (fun ζ : ℝ ↦ |Z₁ - Z₂| ^ κ * ζ ^ (-κ)) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hd hinv
    have hneg := tendsto_neg_atTop_atBot.comp hmul
    refine hneg.congr fun ζ ↦ ?_
    simp only [Function.comp_apply, neg_mul]
  simpa [correlationAnsatz] using (Real.tendsto_exp_atBot.comp harg).const_mul C

/-- Gaussian spatial correlation kernel
`corr(Z₁, Z₂; ζ) = C * exp(-|Z₁ - Z₂|^2 / ζ^2)` (`κ = 2` case of `correlationAnsatz`). -/
def gaussianCorrelationKernel (C ζ Z₁ Z₂ : ℝ) : ℝ :=
  C * Real.exp (-|Z₁ - Z₂| ^ (2 : ℕ) / ζ ^ (2 : ℕ))

theorem gaussianCorrelationKernel_def (C ζ Z₁ Z₂ : ℝ) :
    gaussianCorrelationKernel C ζ Z₁ Z₂ =
      C * Real.exp (-|Z₁ - Z₂| ^ (2 : ℕ) / ζ ^ (2 : ℕ)) := rfl

/-- For positive correlation length `ζ > 0`, `gaussianCorrelationKernel C ζ` agrees with
`correlationAnsatz C ζ 2`. -/
theorem gaussianCorrelationKernel_eq_correlationAnsatz (C : ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (Z₁ Z₂ : ℝ) :
    gaussianCorrelationKernel C ζ Z₁ Z₂ = correlationAnsatz C ζ 2 Z₁ Z₂ := by
  simp only [gaussianCorrelationKernel, correlationAnsatz]
  congr 2
  rw [Real.rpow_neg hζ.le, ← div_eq_mul_inv]
  norm_cast

/-- The Gaussian correlation kernel is symmetric in its spatial arguments. -/
theorem gaussianCorrelationKernel_comm (C ζ Z₁ Z₂ : ℝ) :
    gaussianCorrelationKernel C ζ Z₁ Z₂ = gaussianCorrelationKernel C ζ Z₂ Z₁ := by
  simp [gaussianCorrelationKernel, abs_sub_comm]

/-- On the diagonal `Z₁ = Z₂`, the Gaussian correlation kernel equals `C`. -/
@[simp]
theorem gaussianCorrelationKernel_self (C ζ Z : ℝ) :
    gaussianCorrelationKernel C ζ Z Z = C := by
  simp [gaussianCorrelationKernel]

/-- The Gaussian correlation kernel is invariant under simultaneous spatial translations. -/
@[simp]
theorem gaussianCorrelationKernel_shift (C ζ Z₁ Z₂ d : ℝ) :
    gaussianCorrelationKernel C ζ (Z₁ + d) (Z₂ + d) =
      gaussianCorrelationKernel C ζ Z₁ Z₂ := by
  simp [gaussianCorrelationKernel]

/-- The Gaussian correlation kernel is continuous in both spatial variables. -/
@[fun_prop]
theorem continuous_gaussianCorrelationKernel (C ζ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ gaussianCorrelationKernel C ζ p.1 p.2) := by
  unfold gaussianCorrelationKernel
  fun_prop

/-- For `0 ≤ C`, the Gaussian correlation kernel is everywhere nonnegative. -/
theorem gaussianCorrelationKernel_nonneg {C : ℝ} (hC : 0 ≤ C) (ζ Z₁ Z₂ : ℝ) :
    0 ≤ gaussianCorrelationKernel C ζ Z₁ Z₂ := by
  rw [gaussianCorrelationKernel]
  positivity

/-- For `0 < C`, the Gaussian correlation kernel is everywhere strictly positive. -/
theorem gaussianCorrelationKernel_pos {C : ℝ} (hC : 0 < C) (ζ Z₁ Z₂ : ℝ) :
    0 < gaussianCorrelationKernel C ζ Z₁ Z₂ := by
  rw [gaussianCorrelationKernel]
  positivity

/-- Off the diagonal (`Z₁ ≠ Z₂`), the Gaussian correlation kernel vanishes in the white-noise
limit `ζ → 0⁺`. -/
theorem tendsto_gaussianCorrelationKernel_zero (C : ℝ) {Z₁ Z₂ : ℝ} (hZ : Z₁ ≠ Z₂) :
    Tendsto (fun ζ ↦ gaussianCorrelationKernel C ζ Z₁ Z₂) (𝓝[>] 0) (𝓝 0) := by
  have hd : 0 < |Z₁ - Z₂| ^ (2 : ℕ) := sq_pos_of_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr hZ))
  have hsq : Tendsto (fun ζ : ℝ ↦ ζ ^ (2 : ℕ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun ζ : ℝ ↦ ζ ^ (2 : ℕ)) := by fun_prop
      simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ζ (hζ : 0 < ζ)
      exact sq_pos_of_pos hζ
  have hinv : Tendsto (fun ζ : ℝ ↦ (ζ ^ (2 : ℕ))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsq
  have harg : Tendsto (fun ζ : ℝ ↦ -|Z₁ - Z₂| ^ (2 : ℕ) / ζ ^ (2 : ℕ)) (𝓝[>] 0) atBot := by
    have hmul : Tendsto (fun ζ : ℝ ↦ |Z₁ - Z₂| ^ (2 : ℕ) * (ζ ^ (2 : ℕ))⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hd hinv
    have hneg := tendsto_neg_atTop_atBot.comp hmul
    refine hneg.congr fun ζ ↦ ?_
    simp only [Function.comp_apply, div_eq_mul_inv, neg_mul]
  have hexp : Tendsto (fun ζ : ℝ ↦ C * Real.exp (-|Z₁ - Z₂| ^ (2 : ℕ) / ζ ^ (2 : ℕ)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul C
  exact hexp

/-! ### 2. Centered Spatial Gaussian Random Fields -/

/-- A sample-continuous, centered one-dimensional spatial Gaussian random field `G : ℝ → Ω → ℝ`
over a probability space `(Ω, mΩ, P)` with two-point covariance kernel `corr : ℝ → ℝ → ℝ`. -/
structure IsCenteredGaussianField {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (G : ℝ → Ω → ℝ) (corr : ℝ → ℝ → ℝ) (P : Measure Ω) : Prop where
  /-- All finite-dimensional marginals of `G` are jointly Gaussian. -/
  isGaussianProcess : IsGaussianProcess G P
  /-- The first moment `E[G(Z)]` vanishes identically. -/
  mean_zero : ∀ Z : ℝ, ∫ ω, G Z ω ∂P = 0
  /-- The two-point correlation `E[G(Z₁) G(Z₂)]` is given by `corr Z₁ Z₂`. -/
  cov_eq : ∀ Z₁ Z₂ : ℝ, ∫ ω, G Z₁ ω * G Z₂ ω ∂P = corr Z₁ Z₂
  /-- Every realization `Z ↦ G Z ω` is continuous. -/
  continuous_sample : ∀ ω : Ω, Continuous (fun Z ↦ G Z ω)

/-- Two random variables `G x` and `G y` in a random field are uncorrelated when their
cross-expectation `E[G(x) G(y)]` vanishes. -/
def AreUncorrelatedFields {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    (G : ι → Ω → ℝ) (P : Measure Ω) (x y : ι) : Prop :=
  ∫ ω, G x ω * G y ω ∂P = 0

theorem areUncorrelatedFields_def {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    (G : ι → Ω → ℝ) (P : Measure Ω) (x y : ι) :
    AreUncorrelatedFields G P x y = (∫ ω, G x ω * G y ω ∂P = 0) := rfl

/-- Any continuous real-valued function on a topological space is bounded in absolute value on any
compact subset `K`. -/
theorem bddAbove_abs_isCompact_of_continuous {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {K : Set X} (hK : IsCompact K) :
    BddAbove (Set.range fun x : K ↦ |f x.1|) := by
  have himg : BddAbove ((fun x : X ↦ |f x|) '' K) :=
    hK.bddAbove_image hf.abs.continuousOn
  simpa [Set.image_eq_range] using himg

/-- Joint cumulant-generating function `t ↦ cgf (fun ω ↦ ∑ i, t i * G (z i) ω) P 1` at sample
points `z : Fin n → ℝ`. -/
def jointCGF {Ω : Type*} {mΩ : MeasurableSpace Ω} (G : ℝ → Ω → ℝ) (P : Measure Ω)
    {n : ℕ} (z t : Fin n → ℝ) : ℝ :=
  cgf (fun ω ↦ ∑ i : Fin n, t i * G (z i) ω) P 1

theorem jointCGF_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (G : ℝ → Ω → ℝ) (P : Measure Ω)
    {n : ℕ} (z t : Fin n → ℝ) :
    jointCGF G P z t = cgf (fun ω ↦ ∑ i : Fin n, t i * G (z i) ω) P 1 := rfl

namespace IsCenteredGaussianField

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : ℝ → Ω → ℝ}
  {corr : ℝ → ℝ → ℝ} {P : Measure Ω}

/-- The underlying measure `P` of a centered Gaussian field is a probability measure. -/
theorem isProbabilityMeasure (hG : IsCenteredGaussianField G corr P) : IsProbabilityMeasure P :=
  hG.isGaussianProcess.isProbabilityMeasure

/-- Each single-point evaluation `G Z` has a Gaussian law. -/
theorem hasGaussianLaw_eval (hG : IsCenteredGaussianField G corr P) (Z : ℝ) :
    HasGaussianLaw (G Z) P :=
  hG.isGaussianProcess.hasGaussianLaw_eval Z

/-- Each single-point evaluation `G Z` belongs to `Lᵖ(P)` for every finite `p`. -/
theorem memLp_eval (hG : IsCenteredGaussianField G corr P) (Z : ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (G Z) p P :=
  (hG.hasGaussianLaw_eval Z).memLp hp

/-- Each single-point evaluation `G Z` is integrable. -/
theorem integrable_eval (hG : IsCenteredGaussianField G corr P) (Z : ℝ) :
    Integrable (G Z) P :=
  (hG.hasGaussianLaw_eval Z).integrable

/-- The product `G Z₁ * G Z₂` is integrable for any two depths `Z₁, Z₂`. -/
theorem integrable_mul (hG : IsCenteredGaussianField G corr P) (Z₁ Z₂ : ℝ) :
    Integrable (fun ω ↦ G Z₁ ω * G Z₂ ω) P :=
  (hG.memLp_eval Z₁ (p := 2) (by simp)).integrable_mul (hG.memLp_eval Z₂ (p := 2) (by simp))

/-- Every realization of a centered Gaussian field is bounded in absolute value on any compact
subset `K ⊆ ℝ`. -/
theorem bddAbove_abs_isCompact (hG : IsCenteredGaussianField G corr P) {K : Set ℝ}
    (hK : IsCompact K) (ω : Ω) :
    BddAbove (Set.range fun z : K ↦ |G z.1 ω|) := by
  have himg : BddAbove ((fun z : ℝ ↦ |G z ω|) '' K) :=
    hK.bddAbove_image (hG.continuous_sample ω).abs.continuousOn
  simpa [Set.image_eq_range] using himg

/-- Every realization of a centered Gaussian field is bounded in absolute value on any closed
slab `[a, b]`. -/
theorem bddAbove_abs_Icc (hG : IsCenteredGaussianField G corr P) (a b : ℝ) (ω : Ω) :
    BddAbove (Set.range fun z : Set.Icc a b ↦ |G z.1 ω|) :=
  hG.bddAbove_abs_isCompact isCompact_Icc ω

private theorem integral_linComb_sq (hG : IsCenteredGaussianField G corr P) {N : ℕ}
    (x v : Fin N → ℝ) :
    ∫ ω, (∑ i : Fin N, v i * G (x i) ω) ^ 2 ∂P =
      v ⬝ᵥ ((Matrix.of fun i j : Fin N ↦ corr (x i) (x j)) *ᵥ v) := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun ω ↦ ∑ j : Fin N, v i * v j * (G (x i) ω * G (x j) ω)) P := by
    intro i _
    exact integrable_finsetSum _ fun j _ ↦ (hG.integrable_mul (x i) (x j)).const_mul _
  have hsq : (fun ω ↦ (∑ i : Fin N, v i * G (x i) ω) ^ 2) =
      fun ω ↦ ∑ i : Fin N, ∑ j : Fin N, v i * v j * (G (x i) ω * G (x j) ω) := by
    ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsq, integral_finsetSum _ hint]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hG.integrable_mul (x i) (x j)).const_mul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, hG.cov_eq]
  ring

/-- The finite-dimensional covariance matrix `(corr (x i) (x j))_{i, j}` of a centered Gaussian
field is positive semidefinite for every tuple of sample points `x : Fin N → ℝ`. -/
theorem covMatrix_posSemidef (hG : IsCenteredGaussianField G corr P) {N : ℕ} (x : Fin N → ℝ) :
    (Matrix.of fun i j : Fin N ↦ corr (x i) (x j)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [← hG.cov_eq (x j) (x i), ← hG.cov_eq (x i) (x j)]
    congr 1 with ω
    exact mul_comm _ _
  · intro v
    simp only [star_trivial]
    rw [← hG.integral_linComb_sq x v]
    exact integral_nonneg fun ω ↦ sq_nonneg _

/-- The `N`-point finite-dimensional distribution of a centered Gaussian field at `x : Fin N → ℝ`
is the centered multivariate Gaussian law `multivariateGaussian 0 S` with covariance matrix
`S i j = corr (x i) (x j)`. -/
theorem law_fin (hG : IsCenteredGaussianField G corr P) {N : ℕ} (x : Fin N → ℝ) :
    P.map (fun ω ↦ WithLp.toLp 2 (fun i : Fin N ↦ G (x i) ω)) =
      ProbabilityTheory.multivariateGaussian 0 (Matrix.of fun i j : Fin N ↦ corr (x i) (x j)) := by
  have := hG.isProbabilityMeasure
  set S : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j : Fin N ↦ corr (x i) (x j)
  set X : Ω → EuclideanSpace ℝ (Fin N) := fun ω ↦ WithLp.toLp 2 (fun i : Fin N ↦ G (x i) ω)
  have hX_meas : AEMeasurable X P :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ hG.isGaussianProcess.aemeasurable (x i))
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas).mpr hG.isProbabilityMeasure
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  let Y : Ω → ℝ := fun ω ↦ ∑ i : Fin N, t.ofLp i * G (x i) ω
  have hinner : (fun ω ↦ inner ℝ (X ω) t) = Y := by
    ext ω
    simp [X, Y, PiLp.inner_apply, mul_comm]
  have hGP : IsGaussianProcess (fun i : Fin N ↦ fun ω ↦ t.ofLp i • G (x i) ω) P :=
    (hG.isGaussianProcess.comp_right x).smul (fun i ↦ t.ofLp i)
  have hY : HasGaussianLaw Y P := by
    simpa [Y, smul_eq_mul] using hGP.hasGaussianLaw_fun_sum (I := Finset.univ)
  have hmeanY : P[Y] = 0 := by
    change ∫ ω, ∑ i : Fin N, t.ofLp i * G (x i) ω ∂P = 0
    rw [integral_finsetSum _ fun i _ ↦ (hG.integrable_eval (x i)).const_mul _]
    simp [integral_const_mul, hG.mean_zero]
  have hvarY : Var[Y; P] = t.ofLp ⬝ᵥ (S *ᵥ t.ofLp) := by
    rw [variance_eq_integral hY.memLp_two.aemeasurable]
    simp only [hmeanY, sub_zero]
    exact hG.integral_linComb_sq x t.ofLp
  rw [charFun_map_eq_charFun_map_inner_one hX_meas t, hinner, hY.charFun_map_eq 1,
    charFun_multivariateGaussian (hG.covMatrix_posSemidef x) t]
  simp only [RCLike.inner_apply, conj_trivial, mul_one, hmeanY, Complex.ofReal_zero, zero_mul,
    zero_sub, hvarY, PiLp.inner_apply, WithLp.ofLp_zero, Pi.zero_apply, Finset.sum_const_zero]
  rfl

/-- The variance of `G Z` equals the diagonal covariance `corr Z Z`. -/
theorem variance_eval (hG : IsCenteredGaussianField G corr P) (Z : ℝ) :
    Var[G Z; P] = corr Z Z := by
  have hmem : MemLp (G Z) 2 P := (hG.hasGaussianLaw_eval Z).memLp_two
  rw [variance_eq_integral hmem.aemeasurable, hG.mean_zero Z]
  simpa [sq] using hG.cov_eq Z Z

/-- The diagonal covariance `corr Z Z` of a centered Gaussian field is always nonnegative. -/
theorem diag_nonneg (hG : IsCenteredGaussianField G corr P) (Z : ℝ) :
    0 ≤ corr Z Z := by
  rw [← hG.variance_eval Z]
  exact variance_nonneg _ _

/-- The marginal distribution of `G Z` is `gaussianReal 0 ⟨corr Z Z, hG.diag_nonneg Z⟩`. -/
theorem law_eval (hG : IsCenteredGaussianField G corr P) (Z : ℝ) :
    P.map (G Z) = gaussianReal 0 ⟨corr Z Z, hG.diag_nonneg Z⟩ := by
  rw [(hG.hasGaussianLaw_eval Z).map_eq_gaussianReal, hG.mean_zero Z, hG.variance_eval Z]
  congr 1
  exact Real.toNNReal_of_nonneg (hG.diag_nonneg Z)

/-- The first cumulant of `G Z` vanishes. -/
theorem cumulant_eval_one (hG : IsCenteredGaussianField G corr P) (Z : ℝ) :
    cumulant (G Z) 1 P = 0 := by
  have hlaw : HasLaw (G Z) (gaussianReal 0 ⟨corr Z Z, hG.diag_nonneg Z⟩) P :=
    ⟨(hG.hasGaussianLaw_eval Z).aemeasurable, hG.law_eval Z⟩
  simpa using cumulant_gaussianReal_one hlaw

/-- The second cumulant of `G Z` equals the variance `corr Z Z`. -/
theorem cumulant_eval_two (hG : IsCenteredGaussianField G corr P) (Z : ℝ) :
    cumulant (G Z) 2 P = corr Z Z := by
  have hlaw : HasLaw (G Z) (gaussianReal 0 ⟨corr Z Z, hG.diag_nonneg Z⟩) P :=
    ⟨(hG.hasGaussianLaw_eval Z).aemeasurable, hG.law_eval Z⟩
  exact cumulant_gaussianReal_two hlaw

/-- Every cumulant of `G Z` of order `m ≥ 3` vanishes identically (Gaussian dominance). -/
theorem cumulant_eval_of_three_le (hG : IsCenteredGaussianField G corr P) (Z : ℝ)
    {m : ℕ} (hm : 3 ≤ m) :
    cumulant (G Z) m P = 0 := by
  have hlaw : HasLaw (G Z) (gaussianReal 0 ⟨corr Z Z, hG.diag_nonneg Z⟩) P :=
    ⟨(hG.hasGaussianLaw_eval Z).aemeasurable, hG.law_eval Z⟩
  exact cumulant_gaussianReal_of_three_le hlaw hm

/-- Any finite real linear combination `∑ i, t i * G (z i)` of a centered Gaussian field has a
Gaussian law. -/
theorem hasGaussianLaw_finset_sum (hG : IsCenteredGaussianField G corr P) {n : ℕ}
    (z t : Fin n → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ i : Fin n, t i * G (z i) ω) P := by
  have hGP : IsGaussianProcess (fun i : Fin n ↦ fun ω ↦ t i • G (z i) ω) P :=
    (hG.isGaussianProcess.comp_right z).smul t
  simpa [smul_eq_mul] using hGP.hasGaussianLaw_fun_sum (I := Finset.univ)

/-- Every cumulant of order `m ≥ 3` of a finite linear combination `∑ i, t i * G (z i)` of a
centered Gaussian field vanishes identically. -/
theorem cumulant_finset_sum_of_three_le (hG : IsCenteredGaussianField G corr P) {n : ℕ}
    (z t : Fin n → ℝ) {m : ℕ} (hm : 3 ≤ m) :
    cumulant (fun ω ↦ ∑ i : Fin n, t i * G (z i) ω) m P = 0 := by
  have hGsum := hG.hasGaussianLaw_finset_sum z t
  have hlaw : HasLaw (fun ω ↦ ∑ i : Fin n, t i * G (z i) ω)
      (gaussianReal P[fun ω ↦ ∑ i : Fin n, t i * G (z i) ω]
        Var[fun ω ↦ ∑ i : Fin n, t i * G (z i) ω; P].toNNReal) P :=
    ⟨hGsum.aemeasurable, hGsum.map_eq_gaussianReal⟩
  exact cumulant_gaussianReal_of_three_le hlaw hm

/-- For a centered Gaussian field, the joint cumulant-generating function at sample points
`z : Fin n → ℝ` is the quadratic form `(1 / 2) * ∑ i, ∑ j, t i * t j * corr (z i) (z j)`. -/
theorem jointCGF_eq (hG : IsCenteredGaussianField G corr P) {n : ℕ} (z t : Fin n → ℝ) :
    jointCGF G P z t = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, t i * t j * corr (z i) (z j) := by
  have := hG.isProbabilityMeasure
  let Y : Ω → ℝ := fun ω ↦ ∑ i : Fin n, t i * G (z i) ω
  have hGsum : HasGaussianLaw Y P := hG.hasGaussianLaw_finset_sum z t
  have hmean : P[Y] = 0 := by
    change ∫ ω, ∑ i : Fin n, t i * G (z i) ω ∂P = 0
    rw [integral_finsetSum _ fun i _ ↦ (hG.integrable_eval (z i)).const_mul _]
    simp [integral_const_mul, hG.mean_zero]
  have hvar : Var[Y; P] = ∑ i : Fin n, ∑ j : Fin n, t i * t j * corr (z i) (z j) := by
    rw [variance_eq_integral hGsum.memLp_two.aemeasurable, hmean]
    simp only [sub_zero]
    rw [hG.integral_linComb_sq z t]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hvar_nonneg : 0 ≤ Var[Y; P] := variance_nonneg Y P
  have hlaw : HasLaw Y (gaussianReal 0 Var[Y; P].toNNReal) P := by
    refine ⟨hGsum.aemeasurable, ?_⟩
    rw [hGsum.map_eq_gaussianReal, hmean]
  rw [jointCGF, cgf_gaussianReal hlaw 1, zero_mul, zero_add, one_pow, mul_one,
    Real.coe_toNNReal _ hvar_nonneg, hvar]
  ring

/-- Every iterated Fréchet derivative of order `k ≥ 3` of the joint cumulant-generating function
`jointCGF G P z` of a centered Gaussian field vanishes identically. -/
theorem iteratedFDeriv_jointCGF_eq_zero_of_three_le (hG : IsCenteredGaussianField G corr P)
    {n : ℕ} (z : Fin n → ℝ) {k : ℕ} (hk : 3 ≤ k) (t : Fin n → ℝ) :
    iteratedFDeriv ℝ k (jointCGF G P z) t = 0 := by
  let proj : Fin n → ((Fin n → ℝ) →L[ℝ] ℝ) := fun i ↦ ContinuousLinearMap.proj i
  let B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin n, ∑ j : Fin n, ((1 / 2 : ℝ) * corr (z i) (z j)) • (proj i).smulRight (proj j)
  have hB : ∀ u v : Fin n → ℝ,
      B u v = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, u i * v j * corr (z i) (z j) := by
    intro u v
    simp only [B, proj, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hjoint : jointCGF G P z = fun y ↦ B y y := by
    ext y
    rw [hG.jointCGF_eq z y, hB y y]
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ := B + B.flip
  have hfderiv : fderiv ℝ (jointCGF G P z) = ⇑L := by
    ext y v
    rw [hjoint]
    have hf := B.fderiv_of_bilinear (x := y) differentiableAt_fun_id differentiableAt_fun_id
    rw [hf, fderiv_fun_id]
    simp [L]
  have hfderivL : fderiv ℝ (⇑L) = fun _ : Fin n → ℝ ↦ L := by
    funext y
    exact L.fderiv
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  rw [show m + 3 = (m + 2) + 1 by omega, iteratedFDeriv_succ_eq_comp_right,
    Function.comp_apply, hfderiv, show m + 2 = (m + 1) + 1 by omega,
    iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfderivL,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m) L, Pi.zero_apply, map_zero, map_zero]

/-- The second iterated Fréchet derivative of the joint cumulant-generating function
`jointCGF G P z` of a centered Gaussian field along the `i`-th and `j`-th coordinate directions
equals the two-point covariance `E[G(z i) G(z j)] - E[G(z i)] E[G(z j)]`. -/
theorem iteratedFDeriv_two_jointCGF_eq (hG : IsCenteredGaussianField G corr P)
    {n : ℕ} (z : Fin n → ℝ) (t : Fin n → ℝ) (i j : Fin n) :
    iteratedFDeriv ℝ 2 (jointCGF G P z) t ![Pi.single i (1 : ℝ), Pi.single j (1 : ℝ)] =
      (∫ ω, G (z i) ω * G (z j) ω ∂P) -
        (∫ ω, G (z i) ω ∂P) * (∫ ω, G (z j) ω ∂P) := by
  let proj : Fin n → ((Fin n → ℝ) →L[ℝ] ℝ) := fun k ↦ ContinuousLinearMap.proj k
  let B : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
    ∑ a : Fin n, ∑ b : Fin n, ((1 / 2 : ℝ) * corr (z a) (z b)) • (proj a).smulRight (proj b)
  have hB : ∀ u v : Fin n → ℝ,
      B u v = (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, u a * v b * corr (z a) (z b) := by
    intro u v
    simp only [B, proj, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hjoint : jointCGF G P z = fun y ↦ B y y := by
    ext y
    rw [hG.jointCGF_eq z y, hB y y]
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ := B + B.flip
  have hfderiv : fderiv ℝ (jointCGF G P z) = ⇑L := by
    ext y v
    rw [hjoint]
    have hf := B.fderiv_of_bilinear (x := y) differentiableAt_fun_id differentiableAt_fun_id
    rw [hf, fderiv_fun_id]
    simp [L]
  have hB_single : ∀ a b : Fin n,
      B (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) = (1 / 2 : ℝ) * corr (z a) (z b) := by
    intro a b
    rw [hB]
    congr 1
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
    · rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
      · rw [Pi.single_eq_same a, Pi.single_eq_same b, one_mul, one_mul]
      · intro k _ hk
        rw [Pi.single_eq_of_ne hk, mul_zero, zero_mul]
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [Pi.single_eq_of_ne hk, zero_mul, zero_mul]
  have hL : ∀ u v : Fin n → ℝ, L u v = B u v + B v u := fun u v ↦ by
    dsimp only [L]
    rw [add_apply, add_apply, ContinuousLinearMap.flip_apply]
  have hsymm : corr (z j) (z i) = corr (z i) (z j) := by
    rw [← hG.cov_eq (z j) (z i), ← hG.cov_eq (z i) (z j)]
    congr 1 with ω
    exact mul_comm _ _
  rw [iteratedFDeriv_two_apply, hfderiv, L.fderiv, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, hL, hB_single i j, hB_single j i, hsymm, hG.cov_eq (z i) (z j),
    hG.mean_zero (z i), hG.mean_zero (z j)]
  ring

/-- For a centered Gaussian field, `G Z₁` and `G Z₂` are uncorrelated iff `corr Z₁ Z₂ = 0`. -/
theorem areUncorrelatedFields_iff (hG : IsCenteredGaussianField G corr P) (Z₁ Z₂ : ℝ) :
    AreUncorrelatedFields G P Z₁ Z₂ ↔ corr Z₁ Z₂ = 0 := by
  rw [areUncorrelatedFields_def, hG.cov_eq Z₁ Z₂]

end IsCenteredGaussianField

/-! ### 3. Stochastic Absorption Coefficient (Proposition 2.2) -/

/-- Stochastic absorption coefficient `A(Z) = sigmaA + α * sigmaA * G(Z)` with mean `sigmaA` and
relative fluctuation amplitude `α`. -/
def stochasticAbsorption {Ω : Type*} (sigmaA α : ℝ) (G : ℝ → Ω → ℝ) (Z : ℝ) (ω : Ω) : ℝ :=
  sigmaA + α * sigmaA * G Z ω

theorem stochasticAbsorption_def {Ω : Type*} (sigmaA α : ℝ) (G : ℝ → Ω → ℝ) (Z : ℝ) (ω : Ω) :
    stochasticAbsorption sigmaA α G Z ω = sigmaA + α * sigmaA * G Z ω := rfl

/-- When `α = 0`, the stochastic absorption coefficient reduces to the deterministic value
`sigmaA`. -/
@[simp]
theorem stochasticAbsorption_zero_alpha {Ω : Type*} (sigmaA : ℝ) (G : ℝ → Ω → ℝ)
    (Z : ℝ) (ω : Ω) :
    stochasticAbsorption sigmaA 0 G Z ω = sigmaA := by
  simp [stochasticAbsorption]

/-- For a sample-continuous Gaussian field `G`, every realization
`Z ↦ stochasticAbsorption sigmaA α G Z ω` is continuous. -/
theorem continuous_stochasticAbsorption {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P) (sigmaA α : ℝ) (ω : Ω) :
    Continuous (fun Z ↦ stochasticAbsorption sigmaA α G Z ω) := by
  unfold stochasticAbsorption
  have hcont := hG.continuous_sample ω
  fun_prop

/-- The expectation of the stochastic absorption coefficient equals its deterministic mean
`sigmaA`. -/
theorem integral_stochasticAbsorption {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P) (sigmaA α Z : ℝ) :
    ∫ ω, stochasticAbsorption sigmaA α G Z ω ∂P = sigmaA := by
  have := hG.isProbabilityMeasure
  unfold stochasticAbsorption
  rw [integral_add (integrable_const _) ((hG.integrable_eval Z).const_mul _),
    integral_const, integral_const_mul, hG.mean_zero Z]
  simp

/-- The two-point correlation of the stochastic absorption coefficient is
`E[A(Z₁) A(Z₂)] = sigmaA^2 + α^2 * sigmaA^2 * corr(Z₁, Z₂)`. -/
theorem integral_stochasticAbsorption_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P) (sigmaA α Z₁ Z₂ : ℝ) :
    ∫ ω, stochasticAbsorption sigmaA α G Z₁ ω * stochasticAbsorption sigmaA α G Z₂ ω ∂P =
      sigmaA ^ 2 + α ^ 2 * sigmaA ^ 2 * corr Z₁ Z₂ := by
  have := hG.isProbabilityMeasure
  have h1 : Integrable (fun _ : Ω ↦ sigmaA ^ 2) P := integrable_const _
  have h2 : Integrable (fun ω ↦ sigmaA * (α * sigmaA * G Z₂ ω)) P :=
    ((hG.integrable_eval Z₂).const_mul _).const_mul _
  have h3 : Integrable (fun ω ↦ α * sigmaA * G Z₁ ω * sigmaA) P :=
    ((hG.integrable_eval Z₁).const_mul _).mul_const _
  have h4 : Integrable (fun ω ↦ α ^ 2 * sigmaA ^ 2 * (G Z₁ ω * G Z₂ ω)) P :=
    (hG.integrable_mul Z₁ Z₂).const_mul _
  have hint12 : Integrable (fun ω ↦ sigmaA ^ 2 + sigmaA * (α * sigmaA * G Z₂ ω)) P := h1.add h2
  have hint123 : Integrable (fun ω ↦ (sigmaA ^ 2 + sigmaA * (α * sigmaA * G Z₂ ω)) +
      α * sigmaA * G Z₁ ω * sigmaA) P := hint12.add h3
  have hrew :
      ∫ ω, stochasticAbsorption sigmaA α G Z₁ ω * stochasticAbsorption sigmaA α G Z₂ ω ∂P =
        ∫ ω, ((sigmaA ^ 2 + sigmaA * (α * sigmaA * G Z₂ ω)) +
          α * sigmaA * G Z₁ ω * sigmaA) +
          α ^ 2 * sigmaA ^ 2 * (G Z₁ ω * G Z₂ ω) ∂P := by
    congr 1 with ω
    simp only [stochasticAbsorption]
    ring
  rw [hrew, integral_add hint123 h4, integral_add hint12 h3, integral_add h1 h2]
  simp [integral_const_mul, integral_mul_const, hG.mean_zero, hG.cov_eq]

/-- When the correlation kernel `corr` is translation-invariant, the two-point correlation of
`stochasticAbsorption` is stationary under spatial shifts `Z ↦ Z + d`. -/
theorem integral_stochasticAbsorption_mul_shift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P)
    (hshift : ∀ Z₁ Z₂ d : ℝ, corr (Z₁ + d) (Z₂ + d) = corr Z₁ Z₂)
    (sigmaA α Z₁ Z₂ d : ℝ) :
    ∫ ω, stochasticAbsorption sigmaA α G (Z₁ + d) ω *
        stochasticAbsorption sigmaA α G (Z₂ + d) ω ∂P =
      ∫ ω, stochasticAbsorption sigmaA α G Z₁ ω *
        stochasticAbsorption sigmaA α G Z₂ ω ∂P := by
  rw [integral_stochasticAbsorption_mul hG, integral_stochasticAbsorption_mul hG, hshift]

/-- When the diagonal variance `corr Z Z = C` is independent of `Z`, the spatial derivative of the
second moment `E[A(Z)^2]` vanishes identically. -/
theorem deriv_integral_stochasticAbsorption_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P) {C : ℝ} (hdiag : ∀ Z : ℝ, corr Z Z = C)
    (sigmaA α Z : ℝ) :
    deriv (fun z ↦ ∫ ω, stochasticAbsorption sigmaA α G z ω *
      stochasticAbsorption sigmaA α G z ω ∂P) Z = 0 := by
  have hconst : (fun z ↦ ∫ ω, stochasticAbsorption sigmaA α G z ω *
      stochasticAbsorption sigmaA α G z ω ∂P) = fun _ ↦ sigmaA ^ 2 + α ^ 2 * sigmaA ^ 2 * C := by
    ext z
    rw [integral_stochasticAbsorption_mul hG, hdiag]
  rw [hconst, deriv_const]

/-! ### 4. Stochastic Mean Free Path (Lemma 2.3) -/

/-- Deterministic mean free path `M_A = sigmaA⁻¹` for a constant absorption coefficient
`sigmaA`. -/
def deterministicMFP (sigmaA : ℝ) : ℝ :=
  sigmaA⁻¹

theorem deterministicMFP_def (sigmaA : ℝ) :
    deterministicMFP sigmaA = sigmaA⁻¹ := rfl

/-- Stochastic mean free path `M_A(Z) = |A(Z)|⁻¹` associated with the fluctuating absorption
coefficient `A(Z) = sigmaA + α * sigmaA * G(Z)`. -/
def stochasticMFP {Ω : Type*} (sigmaA α : ℝ) (G : ℝ → Ω → ℝ) (Z : ℝ) (ω : Ω) : ℝ :=
  |stochasticAbsorption sigmaA α G Z ω|⁻¹

theorem stochasticMFP_def {Ω : Type*} (sigmaA α : ℝ) (G : ℝ → Ω → ℝ) (Z : ℝ) (ω : Ω) :
    stochasticMFP sigmaA α G Z ω = |stochasticAbsorption sigmaA α G Z ω|⁻¹ := rfl

/-- On the event `|α * G Z ω| < 1` with `0 < sigmaA`, the stochastic mean free path expands as the
convergent geometric series `sigmaA⁻¹ * ∑' Q : ℕ, (-1)^Q * α^Q * G(Z)^Q`. -/
theorem stochasticMFP_eq_tsum {Ω : Type*} {sigmaA α : ℝ} (hSigma : 0 < sigmaA)
    {G : ℝ → Ω → ℝ} {Z : ℝ} {ω : Ω} (hsmall : |α * G Z ω| < 1) :
    stochasticMFP sigmaA α G Z ω =
      deterministicMFP sigmaA * ∑' Q : ℕ, (-1 : ℝ) ^ Q * α ^ Q * G Z ω ^ Q := by
  have hpos1 : 0 < 1 + α * G Z ω := by
    linarith [(abs_lt.mp hsmall).1]
  have hposA : 0 < stochasticAbsorption sigmaA α G Z ω := by
    have : stochasticAbsorption sigmaA α G Z ω = sigmaA * (1 + α * G Z ω) := by
      simp [stochasticAbsorption]; ring
    rw [this]
    exact mul_pos hSigma hpos1
  have hgeom : (1 + α * G Z ω)⁻¹ = ∑' Q : ℕ, (-1 : ℝ) ^ Q * α ^ Q * G Z ω ^ Q := by
    have hnorm : ‖-(α * G Z ω)‖ < 1 := by simpa [Real.norm_eq_abs] using hsmall
    have htsum := tsum_geometric_of_norm_lt_one hnorm
    have hsub : (1 - -(α * G Z ω))⁻¹ = (1 + α * G Z ω)⁻¹ := by ring_nf
    rw [← hsub, ← htsum]
    congr 1 with Q
    ring
  calc
    stochasticMFP sigmaA α G Z ω = (sigmaA * (1 + α * G Z ω))⁻¹ := by
      rw [stochasticMFP, abs_of_pos hposA, stochasticAbsorption]
      ring_nf
    _ = deterministicMFP sigmaA * (1 + α * G Z ω)⁻¹ := by
      rw [deterministicMFP, mul_inv]
    _ = deterministicMFP sigmaA * ∑' Q : ℕ, (-1 : ℝ) ^ Q * α ^ Q * G Z ω ^ Q := by
      rw [hgeom]

/-- Exact expectation of the `2N`-term Taylor approximation to `(1 + α * G(Z))⁻¹` for a
centered Gaussian field with variance `C = corr Z Z`: odd terms vanish and even terms contribute
`α^(2k) * C^k * (2k - 1)‼`. -/
theorem integral_stochasticMFP_taylor_even {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℝ → Ω → ℝ} {corr : ℝ → ℝ → ℝ} {P : Measure Ω}
    (hG : IsCenteredGaussianField G corr P) (sigmaA α Z : ℝ) (N : ℕ) :
    deterministicMFP sigmaA *
        ∫ ω, (∑ Q ∈ Finset.range (2 * N), (-1 : ℝ) ^ Q * α ^ Q * G Z ω ^ Q) ∂P =
      deterministicMFP sigmaA *
        ∑ k ∈ Finset.range N, α ^ (2 * k) * corr Z Z ^ k * (2 * k - 1 : ℕ)‼ := by
  have := hG.isProbabilityMeasure
  have hint : ∀ Q ∈ Finset.range (2 * N),
      Integrable (fun ω ↦ (-1 : ℝ) ^ Q * α ^ Q * G Z ω ^ Q) P := by
    intro Q _
    have habs : Integrable (fun ω ↦ |G Z ω| ^ Q) P := by
      simpa using (hG.memLp_eval Z (p := (Q : ℝ≥0∞)) (by simp)).integrable_norm_rpow'
    have hpow : Integrable (fun ω ↦ G Z ω ^ Q) P :=
      habs.mono' ((hG.hasGaussianLaw_eval Z).aemeasurable.pow_const Q).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by simp)
    exact hpow.const_mul _
  rw [integral_finsetSum _ hint]
  clear hint
  congr 1
  let v : ℝ≥0 := ⟨corr Z Z, hG.diag_nonneg Z⟩
  have hv : (v : ℝ) = corr Z Z := rfl
  have hlaw : P.map (G Z) = gaussianReal 0 v := hG.law_eval Z
  have hmom : ∀ Q : ℕ, ∫ ω, G Z ω ^ Q ∂P = ∫ x : ℝ, x ^ Q ∂gaussianReal 0 v := by
    intro Q
    rw [← hlaw, integral_map (hG.hasGaussianLaw_eval Z).aemeasurable (by fun_prop)]
  have hterm : ∀ Q : ℕ,
      ∫ ω, (-1 : ℝ) ^ Q * α ^ Q * G Z ω ^ Q ∂P =
        if Even Q then α ^ Q * corr Z Z ^ (Q / 2) * (Q - 1 : ℕ)‼ else 0 := by
    intro Q
    rw [integral_const_mul, hmom Q]
    rcases Nat.even_or_odd Q with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have h2k : k + k = 2 * k := by ring
      rw [h2k]
      have hev : Even (2 * k) := even_two_mul k
      simp only [hev, ↓reduceIte]
      have hgauss := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v k
      simp only [sub_zero, hv] at hgauss
      rw [hgauss]
      have hneg : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
      have hdiv : 2 * k / 2 = k := Nat.mul_div_right k (by decide)
      rw [hneg, one_mul, hdiv]
      ring
    · subst hk
      have hodd : ¬ Even (2 * k + 1) := by simp
      simp only [hodd, ↓reduceIte]
      have hgauss := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v k
      simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
        sub_zero] at hgauss
      rw [hgauss, mul_zero]
  simp_rw [hterm]
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : 2 * (N + 1) = 2 * N + 2 := by ring
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hev : Even (2 * N) := even_two_mul N
    have hodd : ¬ Even (2 * N + 1) := by simp
    have hdiv : 2 * N / 2 = N := Nat.mul_div_right N (by decide)
    simp only [hev, hodd, ↓reduceIte, hdiv]
    ring

end Papers.arxiv_2301_12752
