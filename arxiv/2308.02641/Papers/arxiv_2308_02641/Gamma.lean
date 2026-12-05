module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. B. Kologrivova, E. A. Pchelintsev,
   "Improved parameter estimation for a family of exponential distributions", arXiv:2308.02641,
   https://arxiv.org/abs/2308.02641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Estimation.HudsonIdentity.GammaLogMoments
public import Papers.arxiv_2308_02641.Basic
public import Papers.arxiv_2308_02641.GammaPaperBound
public import TauCeti.Probability.Distributions.Gamma.Measurability

import PaperLib.InformationTheory.Entropy.Gamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Kernel.Composition.CompMap
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.Pi

/-!
# Unit-Rate Gamma Shrinkage Estimation (Example 2 and Corollary 3.4)

This module formalizes Example 2 (`\label{delex3}`, `main.tex:284–407`) and Corollary 3.4
(`main.tex:408–415`) of S. B. Kologrivova and E. A. Pchelintsev, *Improved parameter estimation for
a family of exponential distributions* (`arXiv:2308.02641`, `v1`), together with counterexamples
and sharp repairs for the log-partition sign, shape-parameter MLE equation, small-shape second
logarithmic moment envelope `M(\mu)`, norm-vs.-coordinate lower bound `\mu^*`, and bounded-domain
minimaxity claim. (See `Papers.arxiv_2308_02641.GammaPaperBound` for `gammaLogSqPaperBound`,
`existsUnique_isMinOn_gammaLogSqPaperBound_Ioi`, and `gammaLogSqRationalEnvelope`.)

## Main declarations

- **Definitions (`Papers.arxiv_2308_02641`)**: `gammaShrinkageEstimator`,
  `gammaShrinkageEstimator_def`, `gammaShrinkageEstimator_apply`,
  `gammaShrinkageEstimator_eq_shrinkageEstimator`.
- **Main results & errata (`Papers.arxiv_2308_02641`)**:
  `example_2_log_partition_sign_counterexample`, `example_2_gamma_shape_mle_counterexample`,
  `example_2_mle_risk`, `example_2_small_shape_bound_counterexample`,
  `example_2_paper_bound_valid_ge_two`, `example_2_norm_vs_coord_counterexample`,
  `example_2_universal_condition_c`, `corollary_3_4_a`, `corollary_3_4_b`, `corollary_3_4_c`,
  `corollary_3_4_minimax_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2308.02641`, `v1`):
  - Example 2 (`\label{delex3}`, lines 284–407): `gammaShrinkageEstimator`,
    `example_2_log_partition_sign_counterexample`, `example_2_gamma_shape_mle_counterexample`,
    `example_2_mle_risk`, `example_2_small_shape_bound_counterexample`,
    `example_2_paper_bound_valid_ge_two`, `existsUnique_isMinOn_gammaLogSqPaperBound_Ioi`,
    `example_2_norm_vs_coord_counterexample`, `example_2_universal_condition_c`.
  - Corollary 3.4 (lines 408–415): `corollary_3_4_a`, `corollary_3_4_b`, `corollary_3_4_c`,
    `corollary_3_4_minimax_counterexample`.

## Formalization Notes

- **Log-partition sign (`main.tex:290`)**: Example 2 writes `\psi(\theta_i) = -\ln \Gamma(\theta_i)`
  in `\eqref{den}` `f_{\theta_i}(x) = \exp\{\theta_i b(x) - \psi(\theta_i)\} k(x)` with
  `b(x) = \ln x`, `k(x) = x^{-1} e^{-x}`. With `-\ln\Gamma(\theta_i)` at `\theta_i = 3`, the
  density integrates to `\Gamma(3)^2 = 4 \ne 1` (`example_2_log_partition_sign_counterexample`);
  the normalizing log-partition is `+\ln\Gamma(\theta_i)` (`unitGammaHudsonFamily`).
- **Shape-parameter MLE equation (`main.tex:298–311`)**: Example 2 differentiates the
  two-parameter Gamma log-likelihood with respect to the rate `\lambda` instead of the shape `\mu`,
  concluding that `X` is the MLE of `\theta`. Differentiating w.r.t. `\mu` at `\lambda = 1` gives
  score `\ln x - \psi(\mu) > \frac{1}{2x} > 0` at `\mu = x`
  (`example_2_gamma_shape_mle_counterexample`), and at `x = 1`, `gammaPDFReal 1 1 1 < gammaPDFReal
  (3/2) 1 1`.
- **Second logarithmic moment envelope (`main.tex:379–406`)**: For `0 < \mu < \sqrt{e}`,
  `\psi(\mu) < \ln\mu - \frac{1}{2\mu} < 0`, reversing the squaring inequality
  `\psi(\mu)^2 < (\ln\mu - \frac{1}{2\mu})^2`; at `\mu = 1`,
  `M(1) = 23/12 < \pi^2/6 + \gamma^2 = \mathbf{E}_1[(\ln X)^2]`
  (`example_2_small_shape_bound_counterexample`), though `M(\mu)` holds for `\mu \ge 2`
  (`example_2_paper_bound_valid_ge_two`). Furthermore, `\mu^* = \inf \|\theta\|_2` (`main.tex:396`)
  fails to bound individual coordinates `\theta_i` (`example_2_norm_vs_coord_counterexample`).
  Replacing `M` with `gammaLogSqRationalEnvelope` and bounding coordinates
  `\theta_i \in [\mu^*, \mu^{**}]` (`0 < \mu^*`) yields the unconditional Condition `C` constant
  `a^* = (d \max(\widetilde{M}(\mu^*), \widetilde{M}(\mu^{**})))^{-1/2}`
  (`example_2_universal_condition_c`).
- **Minimaxity on bounded `\Theta` (`main.tex:412`)**: Corollary 3.4(b) claims `\delta^*_2` is
  minimax on `\Theta`; on `\Theta = [8, 10]^2`, the constant estimator `(9, 9)` has worst-case
  risk `\le 2` whereas `mleEstimator` has risk `20` and `gammaShrinkageEstimator c` has risk
  `> 2` at `(10, 10)` for every `c : ℝ` (`corollary_3_4_minimax_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib PaperLib.ProbabilityTheory PaperLib.Real ProbabilityTheory Set
  TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_02641

/-! ### Private helpers for unit-rate Gamma coordinates -/

private lemma integrable_sub_sq_gammaMeasure_one {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ ↦ (u - a) ^ 2) (gammaMeasure a 1) := by
  have : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  have h2 := integrable_pow_gammaMeasure ha zero_lt_one 2
  have h1 : Integrable (fun u : ℝ ↦ u) (gammaMeasure a 1) := by
    simpa [pow_one] using integrable_pow_gammaMeasure ha zero_lt_one 1
  have hrew : (fun u : ℝ ↦ (u - a) ^ 2) = fun u ↦ u ^ 2 - (2 * a * u - a ^ 2) := by
    ext u; ring
  rw [hrew]
  exact h2.sub ((h1.const_mul (2 * a)).sub (integrable_const (a ^ 2)))

private lemma integral_sub_sq_gammaMeasure_one {a : ℝ} (ha : 0 < a) :
    ∫ u : ℝ, (u - a) ^ 2 ∂(gammaMeasure a 1) = a := by
  have : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha zero_lt_one
  have h2 := integrable_pow_gammaMeasure ha zero_lt_one 2
  have h1 : Integrable (fun u : ℝ ↦ u) (gammaMeasure a 1) := by
    simpa [pow_one] using integrable_pow_gammaMeasure ha zero_lt_one 1
  have hlin : Integrable (fun u : ℝ ↦ 2 * a * u - a ^ 2) (gammaMeasure a 1) :=
    (h1.const_mul (2 * a)).sub (integrable_const (a ^ 2))
  have hrew : (fun u : ℝ ↦ (u - a) ^ 2) = fun u ↦ u ^ 2 - (2 * a * u - a ^ 2) := by
    ext u; ring
  have hstep1 : ∫ u : ℝ, (u - a) ^ 2 ∂(gammaMeasure a 1) =
      (∫ u : ℝ, u ^ 2 ∂(gammaMeasure a 1)) - ∫ u : ℝ, (2 * a * u - a ^ 2) ∂(gammaMeasure a 1) := by
    rw [hrew]; exact integral_sub h2 hlin
  have hstep2 : ∫ u : ℝ, (2 * a * u - a ^ 2) ∂(gammaMeasure a 1) =
      (∫ u : ℝ, 2 * a * u ∂(gammaMeasure a 1)) - ∫ _ : ℝ, a ^ 2 ∂(gammaMeasure a 1) :=
    integral_sub (h1.const_mul (2 * a)) (integrable_const (a ^ 2))
  rw [hstep1, hstep2, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_sq_gammaMeasure ha zero_lt_one, integral_id_gammaMeasure ha zero_lt_one]
  ring

/-! ### Section 3 (Example 2 & Corollary 3.4): Unit-Rate Gamma Shrinkage -/

/-- Shrinkage estimator `δ*_2(x) = x - (c / ‖ln x‖) ln x` for the unit-rate Gamma family
(`Example 2`). -/
@[expose] def gammaShrinkageEstimator {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  x i - (c / Real.sqrt (canonNormSq Real.log x)) * Real.log (x i)

/-- Unfolding formula for `gammaShrinkageEstimator`. -/
theorem gammaShrinkageEstimator_def {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    gammaShrinkageEstimator c x =
      fun i ↦ x i - (c / Real.sqrt (canonNormSq Real.log x)) * Real.log (x i) := rfl

/-- Coordinatewise evaluation of `gammaShrinkageEstimator`. -/
@[simp, grind =] theorem gammaShrinkageEstimator_apply {ι : Type*} [Fintype ι] (c : ℝ)
    (x : ι → ℝ) (i : ι) :
    gammaShrinkageEstimator c x i =
      x i - (c / Real.sqrt (canonNormSq Real.log x)) * Real.log (x i) := rfl

/-- Identification of `gammaShrinkageEstimator c` with `shrinkageEstimator Real.log c`. -/
theorem gammaShrinkageEstimator_eq_shrinkageEstimator {ι : Type*} [Fintype ι] (c : ℝ) :
    gammaShrinkageEstimator (ι := ι) c = shrinkageEstimator Real.log c := rfl

/-- **Erratum counterexample (Example 2 log-partition sign, `main.tex:290`)**: in `\eqref{den}`,
`f_{\theta_i}(x) = \exp\{\theta_i b(x) - \psi(\theta_i)\} k(x)` with `b(x) = \ln x` and
`k(x) = x^{-1} e^{-x}`, taking `\psi(\theta_i) = -\ln \Gamma(\theta_i)` at `\theta_i = 3` yields an
unnormalized density whose integral over `(0, \infty)` equals `\Gamma(3)^2 = 4 \ne 1` (the
normalizing log-partition is `+\ln \Gamma(\theta_i)`, as in `unitGammaHudsonFamily`). -/
theorem example_2_log_partition_sign_counterexample :
    (∫ x : ℝ in Ioi 0,
        Real.exp (3 * Real.log x - (-Real.log (Real.Gamma 3))) * (x⁻¹ * Real.exp (-x))) =
      Real.Gamma 3 ^ 2 ∧
    (∫ x : ℝ in Ioi 0,
        Real.exp (3 * Real.log x - (-Real.log (Real.Gamma 3))) * (x⁻¹ * Real.exp (-x))) ≠ 1 := by
  have : IsProbabilityMeasure (gammaMeasure 3 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
  have hpdf : EqOn
      (fun x : ℝ ↦ Real.exp (3 * Real.log x - (-Real.log (Real.Gamma 3))) * (x⁻¹ * Real.exp (-x)))
      (fun x : ℝ ↦ Real.Gamma 3 ^ 2 * gammaPDFReal 3 1 x) (Ioi 0) := by
    intro x (hx : 0 < x)
    dsimp only
    rw [gammaPDFReal_of_nonneg hx.le, Real.one_rpow, one_div,
      Real.rpow_def_of_pos hx, sub_neg_eq_add, Real.exp_add,
      Real.exp_log (Real.Gamma_pos_of_pos (by norm_num)),
      show Real.log x * (3 - 1) = 3 * Real.log x - Real.log x by ring,
      Real.exp_sub, Real.exp_log hx]
    field_simp [hx.ne', (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3)).ne']
  have hint_pdf : ∫ x : ℝ in Ioi 0, gammaPDFReal 3 1 x = 1 := by
    have h2 : ∫ x : ℝ in Ioi 0, gammaPDFReal 3 1 x =
        ∫ x : ℝ, (1 : ℝ) ∂(volume.withDensity (gammaPDF 3 1)) := by
      rw [integral_withDensity_eq_integral_toReal_smul
          (measurable_gammaPDF 3 1) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · have hx0 : 0 ≤ x := le_of_lt hx
        have h1 : gammaPDFReal 3 1 x = (gammaPDF 3 1 x).toReal := by
          rw [gammaPDFReal_of_nonneg hx0, gammaPDF_eq, ite_eq_left hx0,
            ENNReal.toReal_ofReal (by positivity)]
        rw [Set.indicator_of_mem hx, smul_eq_mul, mul_one, ← h1]
      · have hx' : x ≤ 0 := not_lt.mp hx
        rw [Set.indicator_of_notMem hx, smul_eq_mul, mul_one, gammaPDF_eq]
        split_ifs with h0
        · have hx0 : x = 0 := le_antisymm hx' h0
          subst hx0; norm_num
        · simp
    have h3 : (volume.withDensity (gammaPDF 3 1)) = gammaMeasure 3 1 :=
      (gammaMeasure_eq_withDensity_ofReal 3 1).symm
    rw [h3] at h2; simpa using h2
  have hval : (∫ x : ℝ in Ioi 0,
      Real.exp (3 * Real.log x - (-Real.log (Real.Gamma 3))) * (x⁻¹ * Real.exp (-x))) =
      Real.Gamma 3 ^ 2 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpdf, integral_const_mul, hint_pdf, mul_one]
  have hg3 : Real.Gamma 3 = 2 := by
    have h : Real.Gamma ((2 : ℕ) + 1) = (2 : ℕ).factorial := Real.Gamma_nat_eq_factorial 2
    rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num, Nat.factorial_two, Nat.cast_ofNat] at h
    exact h
  refine ⟨hval, ?_⟩
  rw [hval, hg3]; norm_num

/-- **Erratum counterexample (Example 2 shape-parameter MLE, `main.tex:298–311`)**:
differentiating the unit-rate Gamma log-likelihood `\mathfrak{L}(\mu, 1)` with respect to the
shape parameter `\mu` yields score `\ln x - \psi(\mu)`. At `\mu = x > 0`,
`\ln x - \psi(x) > \frac{1}{2x} > 0`, so `\mu = x` is never a stationary point of the shape
log-likelihood, and at `x = 1`, `gammaPDFReal 1 1 1 < gammaPDFReal (3 / 2) 1 1`. -/
theorem example_2_gamma_shape_mle_counterexample :
    (∀ {x : ℝ}, 0 < x →
      HasDerivAt (fun μ : ℝ ↦ (μ - 1) * Real.log x - Real.log (Real.Gamma μ))
        (Real.log x - Real.digamma x) x ∧
      0 < Real.log x - Real.digamma x ∧
      deriv (fun μ : ℝ ↦ (μ - 1) * Real.log x - Real.log (Real.Gamma μ)) x ≠ 0) ∧
    gammaPDFReal 1 1 1 < gammaPDFReal (3 / 2) 1 1 := by
  refine ⟨fun {x} hx ↦ ?_, ?_⟩
  · have hd1 : HasDerivAt (fun μ : ℝ ↦ (μ - 1) * Real.log x) (Real.log x) x := by
      simpa using ((hasDerivAt_id x).sub_const (1 : ℝ)).mul_const (Real.log x)
    have hd2 : HasDerivAt (fun μ : ℝ ↦ Real.log (Real.Gamma μ)) (Real.digamma x) x :=
      Real.hasDerivAt_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd : HasDerivAt (fun μ : ℝ ↦ (μ - 1) * Real.log x - Real.log (Real.Gamma μ))
        (Real.log x - Real.digamma x) x :=
      (hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hpos : 0 < Real.log x - Real.digamma x :=
      (by positivity : (0 : ℝ) < 1 / (2 * x)).trans (Real.one_div_two_mul_lt_log_sub_digamma hx)
    refine ⟨hd, hpos, ?_⟩
    rw [hd.deriv]
    exact hpos.ne'
  · rw [gammaPDFReal_of_nonneg zero_le_one, gammaPDFReal_of_nonneg zero_le_one]
    have hg32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
    have hsqrt_pi : Real.sqrt Real.pi < 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (Real.pi_lt_d2.trans (by norm_num))
    have hg_pos : 0 < Real.Gamma (3 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have hg_lt : Real.Gamma (3 / 2 : ℝ) < 1 := by rw [hg32]; linarith
    have hinv : (1 : ℝ) < (Real.Gamma (3 / 2 : ℝ))⁻¹ := (one_lt_inv₀ hg_pos).mpr hg_lt
    simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, one_mul]
    rw [one_div]
    simpa using mul_lt_mul_of_pos_right hinv (Real.exp_pos (-1))

/-- **Example 2 MLE quadratic risk (`main.tex:313`)**: for
`X \sim \bigotimes_{i=1}^d \mathrm{Gamma}(\theta_i, 1)` with `\theta_i > 0`,
`\mathcal{R}(\theta, \delta^0) = \sum_{i=1}^d \theta_i`. -/
theorem example_2_mle_risk {ι : Type*} [Fintype ι] {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) :
    quadRisk (Measure.pi fun i ↦ gammaMeasure (θ i) 1) θ mleEstimator = ∑ i : ι, θ i := by
  have hmeas : (Measure.pi fun i ↦ gammaMeasure (θ i) 1) =
      Measure.pi fun i ↦ unitGammaHudsonFamily.measure (θ i) := by
    congr 1; funext i; exact (unitGammaHudsonFamily_measure (hθ i)).symm
  have hmem : ∀ i, θ i ∈ unitGammaHudsonFamily.paramSet := fun i ↦ by
    rw [unitGammaHudsonFamily_paramSet]; exact hθ i
  rw [hmeas, quadRisk_mle_pi_eq unitGammaHudsonFamily θ hmem
    (fun i ↦ by rw [unitGammaHudsonFamily_measure (hθ i)]
                exact integrable_sub_sq_gammaMeasure_one (hθ i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [unitGammaHudsonFamily_measure (hθ i)]
  exact integral_sub_sq_gammaMeasure_one (hθ i)

/-- **Erratum counterexample (Example 2 small-shape bound `M(\mu)`, `main.tex:379–380`)**: at
`\mu = 1`, the paper's bound `M(1) = 23/12` strictly underestimates
`\mathbf{E}_1[(\ln X)^2] = \psi^{(1)}(1) + \psi(1)^2 = \pi^2/6 + \gamma^2`. -/
theorem example_2_small_shape_bound_counterexample :
    gammaLogSqPaperBound 1 < ∫ u : ℝ, Real.log u ^ 2 ∂(gammaMeasure 1 1) := by
  rw [ProbabilityTheory.integral_sq_log_gammaMeasure_one zero_lt_one]
  exact gammaLogSqPaperBound_one_lt_polygamma_one_add_sq_digamma_one

/-- **Example 2 large-shape regime (`\mu \ge 2`)**: the paper's rational-logarithmic bound
`\mathbf{E}_\mu[(\ln X)^2] < M(\mu)` holds unconditionally for all `\mu \ge 2`. -/
theorem example_2_paper_bound_valid_ge_two {μ : ℝ} (hμ : 2 ≤ μ) :
    ∫ u : ℝ, Real.log u ^ 2 ∂(gammaMeasure μ 1) < gammaLogSqPaperBound μ := by
  rw [ProbabilityTheory.integral_sq_log_gammaMeasure_one (by linarith)]
  exact polygamma_one_add_sq_digamma_lt_gammaLogSqPaperBound hμ

/-- **Erratum counterexample (Example 2 norm-vs.-coordinate bound `\mu^*`, `main.tex:396–406`)**:
on `Fin 2`, `\theta = ![1 / 10, 1]` has Euclidean norm `1 < \|\theta\|_2 < 2`, yet its first
coordinate `\theta 0 = 1 / 10 < 1` violates both `max (M(1)) (M(2))` and
`max (\widetilde{M}(1)) (\widetilde{M}(2))`, showing that `\mu^* = \inf_{\theta \in \Theta}
\|\theta\|_2` does not bound coordinatewise expectations `\mathbf{E}_{\theta_i}[(\ln X_i)^2]`. -/
theorem example_2_norm_vs_coord_counterexample :
    let θ : Fin 2 → ℝ := ![1 / 10, 1]
    (∀ i : Fin 2, 0 < θ i) ∧
    (1 < Real.sqrt (∑ i : Fin 2, θ i ^ 2) ∧ Real.sqrt (∑ i : Fin 2, θ i ^ 2) < 2) ∧
    θ 0 < 1 ∧
    max (gammaLogSqPaperBound 1) (gammaLogSqPaperBound 2) <
      ∫ u : ℝ, Real.log u ^ 2 ∂(gammaMeasure (θ 0) 1) ∧
    max (gammaLogSqRationalEnvelope 1) (gammaLogSqRationalEnvelope 2) <
      ∫ u : ℝ, Real.log u ^ 2 ∂(gammaMeasure (θ 0) 1) := by
  dsimp only
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 :=
    (by norm_num : (69 / 100 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (70 / 100 : ℝ) :=
    Real.log_two_lt_d9.trans (by norm_num)
  have hE : (60 : ℝ) < ∫ u : ℝ, Real.log u ^ 2 ∂(gammaMeasure (1 / 10) 1) := by
    rw [ProbabilityTheory.integral_sq_log_gammaMeasure_one (by norm_num)]
    have h1 := Real.inv_add_inv_two_mul_sq_lt_polygamma_one (by norm_num : (0 : ℝ) < 1 / 10)
    have h2 : (60 : ℝ) ≤ 1 / (1 / 10 : ℝ) + 1 / (2 * (1 / 10 : ℝ) ^ 2) := by norm_num
    linarith [sq_nonneg (Real.digamma (1 / 10 : ℝ))]
  have hP1 : gammaLogSqPaperBound 1 < 8 / 3 := by
    rw [gammaLogSqPaperBound_def, Real.log_one]; norm_num
  have hP2 : gammaLogSqPaperBound 2 < 8 / 3 := by
    rw [gammaLogSqPaperBound_def]
    have hsq : (Real.log 2 - 1 / (2 * (2 : ℝ))) ^ 2 < 1 / 4 := by
      have : |Real.log 2 - 1 / (2 * (2 : ℝ))| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs (Real.log 2 - 1 / (2 * (2 : ℝ)))]
    linarith
  have hR1 : gammaLogSqRationalEnvelope 1 ≤ 8 / 3 := by
    rw [gammaLogSqRationalEnvelope_def, Real.log_one]; norm_num
  have hR2 : gammaLogSqRationalEnvelope 2 ≤ 8 / 3 := by
    rw [gammaLogSqRationalEnvelope_def]
    have h1 : (Real.log 2 - 1 / (2 * (2 : ℝ))) ^ 2 ≤ 1 / 4 := by
      have : |Real.log 2 - 1 / (2 * (2 : ℝ))| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs (Real.log 2 - 1 / (2 * (2 : ℝ)))]
    have h2 : (Real.log 2 - 1 / (2 : ℝ)) ^ 2 ≤ 1 / 4 := by
      have : |Real.log 2 - 1 / (2 : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs (Real.log 2 - 1 / (2 : ℝ))]
    linarith [max_le h1 h2]
  refine ⟨fun i ↦ ?_, ⟨?_, ?_⟩, by norm_num, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_two]; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Fin.sum_univ_two]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  · dsimp; linarith [max_lt hP1 hP2]
  · dsimp; linarith [max_le hR1 hR2]

/-- **Example 2 unconditional Condition `C` (`main.tex:394–406`, repaired)**: for any compact
positive coordinate box `[\mu^*, \mu^{**}]^d` (`0 < \mu^* \le \mu^{**}`), setting
`m = \max(\widetilde{M}(\mu^*), \widetilde{M}(\mu^{**}))` with the universal envelope
`\widetilde{M} = \mathrm{gammaLogSqRationalEnvelope}` yields a strictly positive uniform
Condition `C` constant `a^* = (d m)^{-1/2}` valid for every `\theta \in [\mu^*, \mu^{**}]^d`. -/
theorem example_2_universal_condition_c {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {μ_star μ_star2 : ℝ} (hμ_pos : 0 < μ_star) (hμ_le : μ_star ≤ μ_star2) :
    let m : ℝ := max (gammaLogSqRationalEnvelope μ_star)
      (gammaLogSqRationalEnvelope μ_star2)
    let a_star : ℝ := ((Fintype.card ι : ℝ) * m) ^ (-(1 / 2 : ℝ))
    0 < a_star ∧
      ∀ θ : ι → ℝ, (∀ i, θ i ∈ Icc μ_star μ_star2) →
        a_star ≤ ∫ x : ι → ℝ, (canonNormSq Real.log x) ^ (-(1 / 2 : ℝ))
          ∂(Measure.pi fun i ↦ gammaMeasure (θ i) 1) := by
  dsimp only
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  inhabit ι
  obtain ⟨i₀, i₁, h01⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let m : ℝ := max (gammaLogSqRationalEnvelope μ_star)
    (gammaLogSqRationalEnvelope μ_star2)
  have hm_pos : 0 < m := by
    have h1 := polygamma_one_add_sq_digamma_lt_gammaLogSqRationalEnvelope hμ_pos
    have h2 := Real.inv_add_inv_two_mul_sq_lt_polygamma_one hμ_pos
    have h3 : (0 : ℝ) < 1 / μ_star + 1 / (2 * μ_star ^ 2) := by positivity
    have h4 : 0 < gammaLogSqRationalEnvelope μ_star := by
      nlinarith [sq_nonneg (Real.digamma μ_star)]
    exact h4.trans_le (le_max_left _ _)
  have hd_pos : (0 : ℝ) < Fintype.card ι := by
    have : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard; linarith
  refine ⟨Real.rpow_pos_of_pos (mul_pos hd_pos hm_pos) _, fun θ hθ_box ↦ ?_⟩
  have hθ : ∀ i, 0 < θ i := fun i ↦ hμ_pos.trans_le (hθ_box i).1
  have hlow := (integral_rpow_neg_half_canonNormSq_pi_gammaMeasure_one_bounds hcard hθ h01).1
  have hsum_le : ∑ i : ι, (Real.polygamma 1 (θ i) + Real.digamma (θ i) ^ 2) ≤
      (Fintype.card ι : ℝ) * m := by
    calc ∑ i : ι, (Real.polygamma 1 (θ i) + Real.digamma (θ i) ^ 2)
        ≤ ∑ _ : ι, m := Finset.sum_le_sum fun i _ ↦
            ((polygamma_one_add_sq_digamma_lt_gammaLogSqRationalEnvelope (hθ i)).le).trans
              (gammaLogSqRationalEnvelope_le_max_endpoints hμ_pos hμ_le (hθ_box i))
      _ = (Fintype.card ι : ℝ) * m := by simp
  have hsum_pos : 0 < ∑ i : ι, (Real.polygamma 1 (θ i) + Real.digamma (θ i) ^ 2) := by
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    have h2 := Real.inv_add_inv_two_mul_sq_lt_polygamma_one (hθ i)
    have h3 : (0 : ℝ) < 1 / θ i + 1 / (2 * θ i ^ 2) := by have := hθ i; positivity
    nlinarith [sq_nonneg (Real.digamma (θ i))]
  exact (Real.rpow_le_rpow_of_nonpos hsum_pos hsum_le (by norm_num)).trans hlow

/-- **Corollary 3.4 (a) (`main.tex:411`)**: for `d = |\iota| \ge 2` and `\theta_i > 0`,
`\mathcal{R}(\theta, \delta^*_2) = \mathcal{R}(\theta, \delta^0) + c^2 - 2 c (d - 1)`
`\cdot \mathbf{E}_\theta[\|\ln X\|^{-1}]`. -/
theorem corollary_3_4_a {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {θ : ι → ℝ} (hθ : ∀ i, 0 < θ i) (c : ℝ) :
    quadRisk (Measure.pi fun i ↦ gammaMeasure (θ i) 1) θ (gammaShrinkageEstimator c) =
      quadRisk (Measure.pi fun i ↦ gammaMeasure (θ i) 1) θ mleEstimator + c ^ 2 -
        2 * c * ((Fintype.card ι : ℝ) - 1) *
          ∫ x : ι → ℝ, (canonNormSq Real.log x) ^ (-(1 / 2 : ℝ))
            ∂(Measure.pi fun i ↦ gammaMeasure (θ i) 1) := by
  obtain ⟨i₀, i₁, h01⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let E := gammaHudsonFamily zero_lt_one
  have hmeas : (Measure.pi fun i ↦ gammaMeasure (θ i) 1) =
      Measure.pi fun i ↦ E.measure (θ i) := by
    congr 1; funext i
    simpa [E, one_mul] using (gammaHudsonFamily_measure zero_lt_one (hθ i)).symm
  have hmem : ∀ i, θ i ∈ E.paramSet := fun i ↦ by
    simpa [E] using hθ i
  have hcanon : E.canonStat = Real.log := by
    ext x; simp [E]
  rw [hmeas, gammaShrinkageEstimator_eq_shrinkageEstimator, ← hcanon]
  exact theorem_2_1_risk_eq E hcard θ hmem
    (fun i ↦ by
      have hm : E.measure (θ i) = gammaMeasure (θ i) 1 := by
        simpa [E, one_mul] using gammaHudsonFamily_measure zero_lt_one (hθ i)
      rw [hm]; exact integrable_sub_sq_gammaMeasure_one (hθ i))
    h01
    (by
      have hm : E.measure (θ i₀) = gammaMeasure (θ i₀) 1 := by
        simpa [E, one_mul] using gammaHudsonFamily_measure zero_lt_one (hθ i₀)
      rw [hm, hcanon]
      exact integrable_abs_log_rpow_neg_half_gammaMeasure (hθ i₀) zero_lt_one)
    (by
      have hm : E.measure (θ i₁) = gammaMeasure (θ i₁) 1 := by
        simpa [E, one_mul] using gammaHudsonFamily_measure zero_lt_one (hθ i₁)
      rw [hm, hcanon]
      exact integrable_abs_log_rpow_neg_half_gammaMeasure (hθ i₁) zero_lt_one)
    (fun i ↦ (tendsto_weight_mul_density_gammaHudsonFamily zero_lt_one (hθ i)).1)
    (fun i ↦ (tendsto_weight_mul_density_gammaHudsonFamily zero_lt_one (hθ i)).2) c

/-- **Corollary 3.4 (b) (`main.tex:412`)**: on `[\mu^*, \mu^{**}]^d` (`0 < \mu^* \le \mu^{**}`) with
`a^* = (d m)^{-1/2}`, `gammaShrinkageEstimator c` strictly dominates `mleEstimator` for all
`0 < c < 2 (d - 1) a^*`. -/
theorem corollary_3_4_b {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {μ_star μ_star2 c : ℝ} (hμ_pos : 0 < μ_star) (hμ_le : μ_star ≤ μ_star2)
    (hc_pos : 0 < c)
    (hc_hi :
      let m : ℝ := (max (gammaLogSqRationalEnvelope μ_star)
        (gammaLogSqRationalEnvelope μ_star2))
      c < 2 * ((Fintype.card ι : ℝ) - 1) * (((Fintype.card ι : ℝ) * m) ^ (-(1 / 2 : ℝ)))) :
    DominatesUnderQuadRisk (fun θ ↦ Measure.pi fun i ↦ gammaMeasure (θ i) 1)
      {θ : ι → ℝ | ∀ i, θ i ∈ Icc μ_star μ_star2}
      (gammaShrinkageEstimator c) mleEstimator := by
  dsimp only at hc_hi
  rw [dominatesUnderQuadRisk_iff]
  obtain ⟨_, ha_star⟩ := example_2_universal_condition_c hcard hμ_pos hμ_le
  intro θ hθ_box
  have hθ : ∀ i, 0 < θ i := fun i ↦ hμ_pos.trans_le (hθ_box i).1
  rw [corollary_3_4_a hcard hθ c]
  have hd : (1 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard; linarith
  have hlow := ha_star θ hθ_box
  have hpos_coeff : 0 < 2 * c * ((Fintype.card ι : ℝ) - 1) := by positivity
  have hprod : 2 * c * ((Fintype.card ι : ℝ) - 1) *
      (((Fintype.card ι : ℝ) *
        max (gammaLogSqRationalEnvelope μ_star)
          (gammaLogSqRationalEnvelope μ_star2)) ^ (-(1 / 2 : ℝ))) ≤
      2 * c * ((Fintype.card ι : ℝ) - 1) *
        ∫ x : ι → ℝ, (canonNormSq Real.log x) ^ (-(1 / 2 : ℝ))
          ∂(Measure.pi fun i ↦ gammaMeasure (θ i) 1) :=
    mul_le_mul_of_nonneg_left hlow hpos_coeff.le
  have hc2 : c ^ 2 < 2 * c * ((Fintype.card ι : ℝ) - 1) *
      (((Fintype.card ι : ℝ) *
        max (gammaLogSqRationalEnvelope μ_star)
          (gammaLogSqRationalEnvelope μ_star2)) ^ (-(1 / 2 : ℝ))) := by
    have hmul := mul_lt_mul_of_pos_left hc_hi hc_pos
    nlinarith
  linarith

/-- **Corollary 3.4 (c) (`main.tex:413–414`)**: `c_* = (d - 1) a^*` uniquely minimizes the uniform
risk upper bound and achieves a risk reduction of at least `((d - 1) a^*)^2`. -/
theorem corollary_3_4_c {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {μ_star μ_star2 : ℝ} (hμ_pos : 0 < μ_star) (hμ_le : μ_star ≤ μ_star2) :
    let m : ℝ := max (gammaLogSqRationalEnvelope μ_star)
      (gammaLogSqRationalEnvelope μ_star2)
    let a_star : ℝ := ((Fintype.card ι : ℝ) * m) ^ (-(1 / 2 : ℝ))
    let c_opt : ℝ := ((Fintype.card ι : ℝ) - 1) * a_star
    (∀ c : ℝ, c ≠ c_opt → c_opt ^ 2 - 2 * c_opt * ((Fintype.card ι : ℝ) - 1) * a_star <
      c ^ 2 - 2 * c * ((Fintype.card ι : ℝ) - 1) * a_star) ∧
    ∀ θ : ι → ℝ, (∀ i, θ i ∈ Icc μ_star μ_star2) →
      quadRisk (Measure.pi fun i ↦ gammaMeasure (θ i) 1) θ (gammaShrinkageEstimator c_opt) ≤
        (∑ i : ι, θ i) - c_opt ^ 2 := by
  dsimp only
  obtain ⟨ha_pos, ha_star⟩ := example_2_universal_condition_c hcard hμ_pos hμ_le
  set m : ℝ := max (gammaLogSqRationalEnvelope μ_star)
    (gammaLogSqRationalEnvelope μ_star2)
  set a_star : ℝ := ((Fintype.card ι : ℝ) * m) ^ (-(1 / 2 : ℝ))
  set d1 : ℝ := (Fintype.card ι : ℝ) - 1
  have hd1 : 0 < d1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hcard; dsimp [d1]; linarith
  refine ⟨fun c hc ↦ ?_, fun θ hθ_box ↦ ?_⟩
  · have hne_sub : c - d1 * a_star ≠ 0 := sub_ne_zero.mpr hc
    have hsq : 0 < (c - d1 * a_star) ^ 2 := sq_pos_of_ne_zero hne_sub
    linarith [show c ^ 2 - 2 * c * d1 * a_star -
        ((d1 * a_star) ^ 2 - 2 * (d1 * a_star) * d1 * a_star) = (c - d1 * a_star) ^ 2 by ring]
  · have hθ : ∀ i, 0 < θ i := fun i ↦ hμ_pos.trans_le (hθ_box i).1
    rw [corollary_3_4_a hcard hθ (d1 * a_star), example_2_mle_risk hθ]
    have hlow := ha_star θ hθ_box
    nlinarith [mul_pos hd1 ha_pos]

/-- **Erratum counterexample for bounded-domain minimaxity in Corollary 3.4(b) (`main.tex:412`)**:
on `\Theta = \{\theta : \mathrm{Fin}\,2 \to \mathbb{R} \mid \forall i,\, \theta_i \in [8, 10]\}`,
the constant estimator `(9, 9)` achieves worst-case quadratic risk `\le 2` (so
`minimaxRisk \le \mathrm{ENNReal.ofReal}\,2`), whereas at `\theta = (10, 10) \in \Theta`, both
`mleEstimator` (risk `20`) and `gammaShrinkageEstimator c` (risk `> 2` for every `c : \mathbb{R}`)
violate `IsMinimaxEstimator`. -/
theorem corollary_3_4_minimax_counterexample :
    let Θ : Set (Fin 2 → ℝ) := {θ : Fin 2 → ℝ | ∀ i, θ i ∈ Icc 8 10}
    let P : (Fin 2 → ℝ) → Measure (Fin 2 → ℝ) := fun θ ↦ Measure.pi fun i ↦ gammaMeasure (θ i) 1
    let ℓ : Θ → (Fin 2 → ℝ) → ℝ≥0∞ := fun θ y ↦ ENNReal.ofReal (∑ i : Fin 2, (y i - θ.1 i) ^ 2)
    let PK_base : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ) :=
      { toFun := fun θ ↦ (volume : Measure (Fin 2 → ℝ)).withDensity fun x ↦
          ∏ i : Fin 2, gammaPDF (θ i) 1 (x i)
        measurable' := MeasureTheory.measurable_withDensity
          (Finset.univ.measurable_prod fun i _ ↦
            TauCeti.Probability.measurable_uncurry_gammaPDF.comp
              (Measurable.prodMk
                (Measurable.prodMk
                  ((@measurable_pi_apply (Fin 2) (fun _ ↦ ℝ) _ i).comp measurable_fst)
                  (measurable_const :
                    Measurable fun _ : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (1 : ℝ)))
                ((@measurable_pi_apply (Fin 2) (fun _ ↦ ℝ) _ i).comp measurable_snd))) }
    let PK : Kernel Θ (Fin 2 → ℝ) := Kernel.comap PK_base Subtype.val measurable_subtype_coe
    (∀ θ ∈ Θ, quadRisk (P θ) θ (fun _ _ ↦ 9) ≤ 2) ∧
    (quadRisk (P (fun _ ↦ 10)) (fun _ ↦ 10) mleEstimator = 20) ∧
    (∀ c : ℝ, 2 < quadRisk (P (fun _ ↦ 10)) (fun _ ↦ 10) (gammaShrinkageEstimator c)) ∧
    minimaxRisk ℓ PK ≤ ENNReal.ofReal 2 ∧
    (∀ h : Measurable (mleEstimator : (Fin 2 → ℝ) → Fin 2 → ℝ),
      ¬ IsMinimaxEstimator ℓ PK (Kernel.deterministic mleEstimator h)) ∧
    (∀ c : ℝ, ∀ h : Measurable (gammaShrinkageEstimator (ι := Fin 2) c),
      ¬ IsMinimaxEstimator ℓ PK (Kernel.deterministic (gammaShrinkageEstimator c) h)) := by
  dsimp only
  let Θ : Set (Fin 2 → ℝ) := {θ : Fin 2 → ℝ | ∀ i, θ i ∈ Icc 8 10}
  let P : (Fin 2 → ℝ) → Measure (Fin 2 → ℝ) := fun θ ↦ Measure.pi fun i ↦ gammaMeasure (θ i) 1
  let ℓ : Θ → (Fin 2 → ℝ) → ℝ≥0∞ := fun θ y ↦ ENNReal.ofReal (∑ i : Fin 2, (y i - θ.1 i) ^ 2)
  let PK_base : Kernel (Fin 2 → ℝ) (Fin 2 → ℝ) :=
    { toFun := fun θ ↦ (volume : Measure (Fin 2 → ℝ)).withDensity fun x ↦
        ∏ i : Fin 2, gammaPDF (θ i) 1 (x i)
      measurable' := MeasureTheory.measurable_withDensity
        (Finset.univ.measurable_prod fun i _ ↦
          TauCeti.Probability.measurable_uncurry_gammaPDF.comp
            (Measurable.prodMk
              (Measurable.prodMk
                ((@measurable_pi_apply (Fin 2) (fun _ ↦ ℝ) _ i).comp measurable_fst)
                (measurable_const :
                  Measurable fun _ : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ (1 : ℝ)))
              ((@measurable_pi_apply (Fin 2) (fun _ ↦ ℝ) _ i).comp measurable_snd))) }
  let PK : Kernel Θ (Fin 2 → ℝ) := Kernel.comap PK_base Subtype.val measurable_subtype_coe
  have hPK_eq (θ : Θ) : PK θ = P θ.1 := by
    rw [Kernel.comap_apply]
    exact (TauCeti.Probability.pi_gammaMeasure_eq_withDensity θ.1 (fun _ ↦ 1)).symm
  have hPK_markov : IsMarkovKernel PK := by
    refine ⟨fun θ ↦ ?_⟩
    rw [hPK_eq θ]
    have : ∀ i : Fin 2, IsProbabilityMeasure (gammaMeasure (θ.1 i) 1) := fun i ↦
      isProbabilityMeasure_gammaMeasure (by linarith [(θ.2 i).1]) zero_lt_one
    have : IsProbabilityMeasure (P θ.1) := inferInstance
    exact this
  have hconst_risk (θ : Θ) : quadRisk (P θ.1) θ.1 (fun _ _ ↦ 9) ≤ 2 := by
    have : ∀ i : Fin 2, IsProbabilityMeasure (gammaMeasure (θ.1 i) 1) := fun i ↦
      isProbabilityMeasure_gammaMeasure (by linarith [(θ.2 i).1]) zero_lt_one
    have : IsProbabilityMeasure (P θ.1) := inferInstance
    rw [quadRisk_def, integral_const, probReal_univ, one_smul, Fin.sum_univ_two]
    have h0 : (9 - θ.1 0) ^ 2 ≤ 1 := by nlinarith [(θ.2 0).1, (θ.2 0).2]
    have h1 : (9 - θ.1 1) ^ 2 ≤ 1 := by nlinarith [(θ.2 1).1, (θ.2 1).2]
    linarith
  have hmle_risk : quadRisk (P (fun _ ↦ 10)) (fun _ ↦ 10) mleEstimator = 20 := by
    rw [example_2_mle_risk fun _ ↦ (by norm_num : (0 : ℝ) < 10), Fin.sum_univ_two]
    norm_num
  have hlog_moment_10 :
      ∫ u : ℝ, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure 10 1) < 3 / 2 := by
    have : IsProbabilityMeasure (gammaMeasure 10 1) :=
      isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
    have hint : Integrable (fun u : ℝ ↦ |Real.log u| ^ (-(1 / 2 : ℝ))) (gammaMeasure 10 1) :=
      integrable_abs_log_rpow_neg_half_gammaMeasure (by norm_num) zero_lt_one
    have hsplit : (∫ u in Ioc (1 / 2) 2, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure 10 1)) +
        (∫ u in (Ioc (1 / 2) 2)ᶜ, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure 10 1)) =
        ∫ u : ℝ, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure 10 1) :=
      integral_add_compl measurableSet_Ioc hint
    have hout :
        ∫ u in (Ioc (1 / 2) 2)ᶜ, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure 10 1) ≤ 5 / 4 := by
      have hbd : ∫ u in (Ioc (1 / 2) 2)ᶜ, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure 10 1) ≤
          ∫ _ in (Ioc (1 / 2) 2)ᶜ, (5 / 4 : ℝ) ∂(gammaMeasure 10 1) := by
        refine setIntegral_mono_ae_restrict hint.integrableOn integrableOn_const ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc.compl,
          ae_restrict_of_ae (TauCeti.Probability.ae_pos_gammaMeasure 10 1)] with u hu hu0
        simp only [mem_compl_iff, mem_Ioc, not_and_or, not_le, not_lt] at hu
        have hlog2 : Real.log 2 ≤ |Real.log u| := by
          rcases hu with h1 | h2
          · rw [abs_of_nonpos (Real.log_nonpos hu0.le (by linarith)), ← Real.log_inv]
            have hu_inv : (2 : ℝ) ≤ u⁻¹ := by rw [le_inv_comm₀ (by norm_num) hu0]; linarith
            linarith [Real.log_le_log (by norm_num) hu_inv]
          · rw [abs_of_pos (Real.log_pos (by linarith))]
            exact Real.log_le_log (by norm_num) h2.le
        have h16 : (16 / 25 : ℝ) ≤ |Real.log u| := by
          have := Real.log_two_gt_d9
          linarith
        have hpow_eq : (16 / 25 : ℝ) ^ (-(1 / 2 : ℝ)) = 5 / 4 := by
          rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
          have hsq : Real.sqrt (16 / 25 : ℝ) = 4 / 5 := by
            rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
          rw [hsq]; norm_num
        exact (Real.rpow_le_rpow_of_nonpos (by norm_num) h16 (by norm_num)).trans_eq hpow_eq
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def] at hbd
      have hm_le : ((gammaMeasure 10 1) (Ioc (1 / 2) 2)ᶜ).toReal ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top
          ((measure_mono (subset_univ _)).trans_eq measure_univ)).trans_eq (by simp)
      exact hbd.trans (mul_le_of_le_one_right (by norm_num) hm_le)
    have hin :
        ∫ u in Ioc (1 / 2) 2, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure 10 1) < 1 / 4 := by
      have hgm : gammaMeasure 10 1 = volume.withDensity (gammaPDF 10 1) :=
        gammaMeasure_eq_withDensity_ofReal 10 1
      have hdens : ∫ u in Ioc (1 / 2) 2, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure 10 1) =
          ∫ u in Ioc (1 / 2) 2, gammaPDFReal 10 1 u * |Real.log u| ^ (-(1 / 2 : ℝ)) := by
        rw [hgm, setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gammaPDF 10 1)
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
            (fun u : ℝ ↦ |Real.log u| ^ (-(1 / 2 : ℝ))) measurableSet_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        rw [gammaPDF_eq, ENNReal.toReal_ofReal (by
            by_cases hu : 0 ≤ u
            · rw [ite_eq_left hu]; exact mul_nonneg (mul_nonneg (div_nonneg (by positivity)
                (Real.Gamma_pos_of_pos (by norm_num)).le) (Real.rpow_nonneg hu _))
                (Real.exp_pos _).le
            · rw [ite_eq_right hu]),
          gammaPDFReal, smul_eq_mul]
      have hint_l : IntegrableOn (fun u : ℝ ↦ gammaPDFReal 10 1 u * |Real.log u| ^ (-(1 / 2 : ℝ)))
          (Ioc (1 / 2) 2) := by
        have h1 : Integrable (fun u : ℝ ↦ |Real.log u| ^ (-(1 / 2 : ℝ)))
            ((gammaMeasure 10 1).restrict (Ioc (1 / 2) 2)) := hint.integrableOn
        rw [hgm, MeasureTheory.restrict_withDensity measurableSet_Ioc,
          integrable_withDensity_iff_integrable_smul' (measurable_gammaPDF 10 1)
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
        refine h1.congr (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [gammaPDF_eq, ENNReal.toReal_ofReal (by
            by_cases hu : 0 ≤ u
            · rw [ite_eq_left hu]; exact mul_nonneg (mul_nonneg (div_nonneg (by positivity)
                (Real.Gamma_pos_of_pos (by norm_num)).le) (Real.rpow_nonneg hu _))
                (Real.exp_pos _).le
            · rw [ite_eq_right hu]),
          gammaPDFReal, smul_eq_mul]
      have hcomp_ball : IntegrableOn (fun u : ℝ ↦ |u - 1| ^ (-(1 / 2 : ℝ)))
          (Metric.ball (1 : ℝ) 2) := by
        have hb : IntegrableOn (fun u : ℝ ↦ |1 - u| ^ (-(1 / 2 : ℝ)))
            (Metric.ball (1 : ℝ) 2) := by
          simpa [Real.norm_eq_abs] using
            TauCeti.integrableOn_norm_sub_rpow_ball (s := -(1 / 2 : ℝ)) (E := ℝ) (mu := volume)
              (by norm_num) (x := 1) (R := 2)
        exact hb.congr_fun (fun u _ ↦ by dsimp only; rw [abs_sub_comm]) measurableSet_ball
      have hcomp_02 : IntegrableOn (fun u : ℝ ↦ |u - 1| ^ (-(1 / 2 : ℝ))) (Ioc 0 2) :=
        hcomp_ball.mono_set fun u hu ↦ by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
      have hcomp_ioc : IntegrableOn (fun u : ℝ ↦ |u - 1| ^ (-(1 / 2 : ℝ))) (Ioc (1 / 2) 2) :=
        hcomp_02.mono_set (Ioc_subset_Ioc_left (by norm_num))
      have hpt : ∀ u ∈ Ioc (1 / 2 : ℝ) 2,
          gammaPDFReal 10 1 u * |Real.log u| ^ (-(1 / 2 : ℝ)) ≤
            ((1 / 700 : ℝ) * Real.sqrt 2) * |u - 1| ^ (-(1 / 2 : ℝ)) := by
        intro u hu
        have hu0 : 0 < u := by linarith [hu.1]
        have hpdf_le : gammaPDFReal 10 1 u ≤ 1 / 700 := by
          have hnat := TauCeti.Probability.gammaPDFReal_nat_eq (k := 10) (by norm_num) (r := 1)
            hu0.le
          norm_num [Nat.factorial] at hnat
          rw [hnat]
          have hpow : u ^ 9 ≤ (2 : ℝ) ^ 9 := pow_le_pow_left₀ hu0.le hu.2 9
          have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have h1 : 1 / (362880 : ℝ) * u ^ 9 * Real.exp (-u) ≤ 1 / 362880 * 2 ^ 9 * 1 := by
            gcongr
          linarith
        have hlog_ge : (1 / 2 : ℝ) * |u - 1| ≤ |Real.log u| := by
          rcases le_total u 1 with hu1 | hu1
          · rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1), abs_of_nonpos (by linarith)]
            linarith [Real.log_le_sub_one_of_pos hu0]
          · rw [abs_of_nonneg (Real.log_nonneg hu1), abs_of_nonneg (by linarith)]
            have hu_inv : (1 / 2 : ℝ) * (u - 1) ≤ 1 - u⁻¹ := by
              rw [le_sub_iff_add_le, ← mul_le_mul_iff_of_pos_right hu0, add_mul,
                inv_mul_cancel₀ hu0.ne', one_mul]
              nlinarith [hu1, hu.2]
            linarith [Real.one_sub_inv_le_log_of_pos hu0]
        have hpow_le : |Real.log u| ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 * |u - 1| ^ (-(1 / 2 : ℝ)) := by
          by_cases hu1 : u = 1
          · subst hu1; simp
          · refine (Real.rpow_le_rpow_of_nonpos
              (mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr hu1)))
              hlog_ge (by norm_num : -(1 / 2 : ℝ) ≤ 0)).trans_eq ?_
            rw [Real.mul_rpow (by norm_num) (abs_nonneg _), one_div,
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num),
              inv_inv, Real.sqrt_eq_rpow]
            norm_num
        rw [mul_assoc]
        exact mul_le_mul hpdf_le hpow_le (Real.rpow_nonneg (abs_nonneg _) _) (by norm_num)
      have h01_val : ∫ u in Ioc (0 : ℝ) 1, |u - 1| ^ (-(1 / 2 : ℝ)) = 2 := by
        have hcon : ∫ u in Ioc (0 : ℝ) 1, |u - 1| ^ (-(1 / 2 : ℝ)) =
            ∫ u in (0 : ℝ)..1, (1 - u) ^ (-(1 / 2 : ℝ)) := by
          rw [intervalIntegral.integral_of_le zero_le_one]
          refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
          rw [abs_of_nonpos (by linarith [hu.2]), neg_sub]
        have hsub := intervalIntegral.integral_comp_sub_left
          (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
        simp only [sub_self, sub_zero] at hsub
        have hi : ∫ u in (0 : ℝ)..1, u ^ (-(1 / 2 : ℝ)) = 2 := by
          rw [integral_rpow (Or.inl (by norm_num))]; norm_num
        linarith
      have h12_val : ∫ u in Ioc (1 : ℝ) 2, |u - 1| ^ (-(1 / 2 : ℝ)) = 2 := by
        have hcon : ∫ u in Ioc (1 : ℝ) 2, |u - 1| ^ (-(1 / 2 : ℝ)) =
            ∫ u in (1 : ℝ)..2, (u - 1) ^ (-(1 / 2 : ℝ)) := by
          rw [intervalIntegral.integral_of_le (by norm_num)]
          refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
          rw [abs_of_nonneg (by linarith [hu.1])]
        have hsub := intervalIntegral.integral_comp_sub_right
          (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (1 : ℝ) (a := (1 : ℝ)) (b := 2)
        simp only [sub_self, show (2 : ℝ) - 1 = 1 by norm_num] at hsub
        have hi : ∫ u in (0 : ℝ)..1, u ^ (-(1 / 2 : ℝ)) = 2 := by
          rw [integral_rpow (Or.inl (by norm_num))]; norm_num
        linarith
      have h02_val : ∫ u in Ioc (0 : ℝ) 2, |u - 1| ^ (-(1 / 2 : ℝ)) = 4 := by
        have hunion : Ioc (0 : ℝ) 1 ∪ Ioc (1 : ℝ) 2 = Ioc (0 : ℝ) 2 := by
          ext u; simp only [mem_union, mem_Ioc]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
          · intro ⟨h1, h2⟩
            rcases le_or_gt u 1 with h | h
            · exact Or.inl ⟨h1, h⟩
            · exact Or.inr ⟨h, h2⟩
        have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioc (1 : ℝ) 2) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
        have hi1 : IntegrableOn (fun u : ℝ ↦ |u - 1| ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
          hcomp_02.mono_set (Ioc_subset_Ioc_right (by norm_num))
        have hi2 : IntegrableOn (fun u : ℝ ↦ |u - 1| ^ (-(1 / 2 : ℝ))) (Ioc 1 2) :=
          hcomp_02.mono_set (Ioc_subset_Ioc_left (by norm_num))
        rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hi1 hi2, h01_val, h12_val]
        norm_num
      have hioc_le : ∫ u in Ioc (1 / 2 : ℝ) 2, |u - 1| ^ (-(1 / 2 : ℝ)) ≤ 4 := by
        rw [← h02_val]
        exact setIntegral_mono_set hcomp_02
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (Eventually.of_forall fun _ hu ↦ ⟨by linarith [hu.1], hu.2⟩)
      have hcalc : ∫ u in Ioc (1 / 2) 2, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure 10 1) ≤
          ((1 / 700 : ℝ) * Real.sqrt 2) * 4 := by
        rw [hdens]
        calc ∫ u in Ioc (1 / 2) 2, gammaPDFReal 10 1 u * |Real.log u| ^ (-(1 / 2 : ℝ))
            ≤ ∫ u in Ioc (1 / 2) 2, ((1 / 700 : ℝ) * Real.sqrt 2) * |u - 1| ^ (-(1 / 2 : ℝ)) :=
              setIntegral_mono_on hint_l (hcomp_ioc.const_mul _) measurableSet_Ioc hpt
          _ = ((1 / 700 : ℝ) * Real.sqrt 2) *
                ∫ u in Ioc (1 / 2) 2, |u - 1| ^ (-(1 / 2 : ℝ)) :=
              integral_const_mul _ _
          _ ≤ ((1 / 700 : ℝ) * Real.sqrt 2) * 4 :=
              mul_le_mul_of_nonneg_left hioc_le (by positivity)
      have hsqrt2 : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      nlinarith
    linarith
  have hshr_risk (c : ℝ) :
      2 < quadRisk (P (fun _ ↦ 10)) (fun _ ↦ 10) (gammaShrinkageEstimator c) := by
    rw [corollary_3_4_a (by simp : 2 ≤ Fintype.card (Fin 2))
      (fun _ ↦ (by norm_num : (0 : ℝ) < 10)) c]
    change quadRisk (P (fun _ ↦ 10)) (fun _ ↦ 10) mleEstimator + c ^ 2 -
        2 * c * ((Fintype.card (Fin 2) : ℝ) - 1) *
          ∫ x : Fin 2 → ℝ, (canonNormSq Real.log x) ^ (-(1 / 2 : ℝ))
            ∂(P (fun _ ↦ 10)) > 2
    rw [hmle_risk]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
    have hup := (integral_rpow_neg_half_canonNormSq_pi_gammaMeasure_one_bounds
      (by simp : 2 ≤ Fintype.card (Fin 2)) (fun _ : Fin 2 ↦ (by norm_num : (0 : ℝ) < 10))
      h01).2
    let I : ℝ := ∫ x : Fin 2 → ℝ, (canonNormSq Real.log x) ^ (-(1 / 2 : ℝ)) ∂(P (fun _ ↦ 10))
    have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ Real.rpow_nonneg (canonNormSq_nonneg _ _) _
    have hI_le : I < 2 := by
      have hlog_nn : 0 ≤ ∫ u : ℝ, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure 10 1) :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hprod_lt :
          (1 / Real.sqrt 2) *
            (∫ u : ℝ, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure 10 1)) *
            (∫ u : ℝ, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure 10 1)) ≤
          (1 / Real.sqrt 2) * (3 / 2) * (3 / 2) := by
        have hmul :
            (∫ u : ℝ, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure 10 1)) *
              (∫ u : ℝ, |Real.log u| ^ (-(1 / 2 : ℝ)) ∂(gammaMeasure 10 1)) ≤
            (3 / 2 : ℝ) * (3 / 2) :=
          mul_le_mul hlog_moment_10.le hlog_moment_10.le hlog_nn (by norm_num)
        nlinarith [show 0 ≤ 1 / Real.sqrt 2 by positivity]
      have hr2_gt : (13 / 10 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
      have hnum : (1 / Real.sqrt 2) * (3 / 2 : ℝ) * (3 / 2) < 2 := by
        have h1 : 1 / Real.sqrt 2 < 10 / 13 := by
          rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]; linarith
        linarith
      exact hup.trans_lt (hprod_lt.trans_lt hnum)
    have hI_sq : I ^ 2 < 4 := by nlinarith
    nlinarith [sq_nonneg (c - I)]
  have hest_le (f : (Fin 2 → ℝ) → Fin 2 → ℝ) (hf : Measurable f) (θ : Θ) :
      ENNReal.ofReal (quadRisk (P θ.1) θ.1 f) ≤
        estimatorRisk ℓ PK (Kernel.deterministic f hf) θ := by
    rw [estimatorRisk_def, Kernel.deterministic_comp_eq_map, Kernel.map_apply _ hf, hPK_eq θ]
    have hmeas_y : Measurable (fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, (y i - θ.1 i) ^ 2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).sub measurable_const).pow_const 2
    change ENNReal.ofReal (∫ x : Fin 2 → ℝ, ∑ i : Fin 2, (f x i - θ.1 i) ^ 2 ∂P θ.1) ≤
      ∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (∑ i : Fin 2, (y i - θ.1 i) ^ 2) ∂((P θ.1).map f)
    rw [lintegral_map hmeas_y.ennreal_ofReal hf]
    exact TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
  have hest_const (θ : Θ) :
      estimatorRisk ℓ PK (Kernel.deterministic (fun _ _ ↦ 9) measurable_const) θ ≤
        ENNReal.ofReal 2 := by
    rw [estimatorRisk_def, Kernel.deterministic_comp_eq_map, Kernel.map_apply _ measurable_const,
      hPK_eq θ]
    have hmeas_y : Measurable (fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, (y i - θ.1 i) ^ 2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).sub measurable_const).pow_const 2
    change ∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (∑ i : Fin 2, (y i - θ.1 i) ^ 2)
        ∂((P θ.1).map (fun _ _ ↦ (9 : ℝ))) ≤
      ENNReal.ofReal 2
    rw [lintegral_map hmeas_y.ennreal_ofReal measurable_const]
    have hconst :
        (fun _ : Fin 2 → ℝ ↦ ENNReal.ofReal (∑ i : Fin 2, ((9 : ℝ) - θ.1 i) ^ 2)) =
          fun _ ↦ ENNReal.ofReal (∑ i : Fin 2, (9 - θ.1 i) ^ 2) := rfl
    have : ∀ i : Fin 2, IsProbabilityMeasure (gammaMeasure (θ.1 i) 1) := fun i ↦
      isProbabilityMeasure_gammaMeasure (by linarith [(θ.2 i).1]) zero_lt_one
    have : IsProbabilityMeasure (P θ.1) := inferInstance
    rw [hconst, lintegral_const, measure_univ, mul_one]
    have h0 : (9 - θ.1 0) ^ 2 ≤ 1 := by nlinarith [(θ.2 0).1, (θ.2 0).2]
    have h1 : (9 - θ.1 1) ^ 2 ≤ 1 := by nlinarith [(θ.2 1).1, (θ.2 1).2]
    exact ENNReal.ofReal_le_ofReal (by rw [Fin.sum_univ_two]; linarith)
  have hmin_le : minimaxRisk ℓ PK ≤ ENNReal.ofReal 2 :=
    (minimaxRisk_le_iSup_estimatorRisk ℓ PK
      (Kernel.deterministic (fun _ _ ↦ 9) measurable_const)).trans
      (iSup_le fun θ ↦ hest_const θ)
  let θ10 : Θ := ⟨fun _ ↦ 10, fun _ ↦ ⟨by norm_num, le_rfl⟩⟩
  refine ⟨fun θ hθ_mem ↦ hconst_risk ⟨θ, hθ_mem⟩, hmle_risk, hshr_risk, hmin_le, ?_, ?_⟩
  · intro h hm
    have hsup := hm.iSup_estimatorRisk_eq
    have hle1 : ENNReal.ofReal 20 ≤ minimaxRisk ℓ PK := by
      have h1 : ENNReal.ofReal (quadRisk (P (fun _ ↦ 10)) (fun _ ↦ 10) mleEstimator) ≤
          estimatorRisk ℓ PK (Kernel.deterministic mleEstimator h) θ10 :=
        hest_le mleEstimator h θ10
      rw [hmle_risk] at h1
      exact h1.trans
        ((le_iSup (estimatorRisk ℓ PK (Kernel.deterministic mleEstimator h)) θ10).trans_eq hsup)
    have hlt : ENNReal.ofReal (2 : ℝ) < ENNReal.ofReal 20 :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    exact not_lt_of_ge (hle1.trans hmin_le) hlt
  · intro c h hm
    have hsup := hm.iSup_estimatorRisk_eq
    have h1 : ENNReal.ofReal (quadRisk (P (fun _ ↦ 10)) (fun _ ↦ 10)
          (gammaShrinkageEstimator c)) ≤
        estimatorRisk ℓ PK (Kernel.deterministic (gammaShrinkageEstimator c) h) θ10 :=
      hest_le (gammaShrinkageEstimator c) h θ10
    have hlt : ENNReal.ofReal (2 : ℝ) <
        ENNReal.ofReal (quadRisk (P (fun _ ↦ 10)) (fun _ ↦ 10) (gammaShrinkageEstimator c)) :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith [hshr_risk c])).mpr (hshr_risk c)
    have hle1 : ENNReal.ofReal (quadRisk (P (fun _ ↦ 10)) (fun _ ↦ 10)
          (gammaShrinkageEstimator c)) ≤ minimaxRisk ℓ PK :=
      h1.trans ((le_iSup
        (estimatorRisk ℓ PK (Kernel.deterministic (gammaShrinkageEstimator c) h)) θ10).trans_eq
        hsup)
    exact not_lt_of_ge (hle1.trans hmin_le) hlt

end Papers.arxiv_2308_02641
