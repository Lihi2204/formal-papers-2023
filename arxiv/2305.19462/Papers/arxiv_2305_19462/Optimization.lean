module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Sardellitti, Glen Takahara, Fady
   Alajaji, "Optimized Constellation Design for Two User Binary Sensor Networks Using NOMA",
   arXiv:2305.19462 (v1), https://arxiv.org/abs/2305.19462. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19462.PlanarBound
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Optimizing the Planar Error Upper Bound

This module formalizes Section III-D (`Optimizing the Planar Error Bound`, Eqs. (11)–(13)) and
Section III-E (`Least Planar Upper Bound`, Eqs. (14)–(15)) of Sardellitti, Takahara, and Alajaji,
*Optimized Constellation Design for Two User Binary Sensor Networks Using NOMA*
(`arXiv:2305.19462v1`).

## Main declarations

* `planarErrorBound_add_two_pi`, `planarErrorBound_neg`, `planarErrorBound_two_pi_sub`,
  `exists_mem_Icc_pi_planarErrorBound_eq`: periodicity and evenness of $P_e^{\mathrm{ub}}(\theta)$,
  reducing global optimization on $\mathbb{R}$ to $[0, \pi]$.
* `hasDerivAt_planarErrorBound`, `deriv_planarErrorBound`, `deriv_planarErrorBound_factor`:
  derivative $\frac{d}{d\theta} P_e^{\mathrm{ub}}(\theta)$ in Eq. (11)
  and its exact exponential factorization.
* `erratum_deriv_factor_counterexample`: concrete counterexample demonstrating the sign and
  $(2\pi)^{-1/2}$ normalization discrepancy in the unnumbered factored display of Section III-D.
* `deriv_planarErrorBound_zero`, `deriv_planarErrorBound_pi`, `deriv_planarErrorBound_eq_zero_iff`,
  `deriv_planarErrorBound_eq_zero_iff_eq_arccos`: critical point classification on $[0, \pi]$ in
  Eq. (12).
* `planarErrorBound_zero_sub_pi`, `planarErrorBound_zero_lt_pi`: endpoint comparison
  $P_e^{\mathrm{ub}}(0) < P_e^{\mathrm{ub}}(\pi)$.
* `deriv_planarErrorBound_neg_of_lt_arccos_pcf`, `deriv_planarErrorBound_pos_of_gt_arccos_pcf`,
  `deriv_planarErrorBound_pos_of_one_lt_pcf`, `strictAntiOn_planarErrorBound`,
  `strictMonoOn_planarErrorBound`: derivative sign (Eq. (13)) and
  piecewise strict monotonicity on $[0, \pi]$.
* `optimalPlanarAngle`, `planarErrorBound_optimalPlanarAngle_le`,
  `planarErrorBound_optimalPlanarAngle_eq`, `mlErrorProb_optimalPlanarAngle_eq`,
  `mlErrorProb_optimalPlanarAngle_le_planarErrorBound`: global minimizer
  $\theta_{\mathrm{ub}}^* = \arccos(\min(\mathrm{pcf}, 1))$ (Eq. (14)) and
  least planar upper bound (Eq. (15)).

## Source correspondence

* `arXiv:2305.19462v1`, Section III-D, Eqs. (11)–(13).
* `arXiv:2305.19462v1`, Section III-E, Eqs. (14)–(15).

## Formalization Notes

* In Section III-D, the unnumbered factored rewrite immediately following Eq. (13) omits the
  Gaussian normalization constant $(2\pi)^{-1/2}$ and prints $\exp(+(P_1 + \cos^2(\theta) P_2)/N_0)$
  with a positive exponent instead of $\exp(-(P_1 + \cos^2(\theta) P_2)/N_0)$
  (`erratum_deriv_factor_counterexample`). Because both omitted/altered factors are strictly
  positive, the sign inequality Eq. (13) and all subsequent results remain unaffected.
-/

public section

namespace Papers.arxiv_2305_19462

open ProbabilityTheory Set

/-! ### Symmetry and Periodicity of the Planar Error Bound -/

/-- Periodicity of $P_e^{\mathrm{ub}}(\theta)$ with period $2\pi$. -/
theorem planarErrorBound_add_two_pi (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    planarErrorBound ε₁ ε₂ P₁ P₂ N₀ (θ + 2 * Real.pi) =
      planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ := by
  simp only [planarErrorBound_def, Real.cos_add_two_pi]

/-- Evenness of $P_e^{\mathrm{ub}}(\theta)$:
$P_e^{\mathrm{ub}}(-\theta) = P_e^{\mathrm{ub}}(\theta)$. -/
theorem planarErrorBound_neg (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    planarErrorBound ε₁ ε₂ P₁ P₂ N₀ (-θ) = planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ := by
  simp only [planarErrorBound_def, Real.cos_neg]

/-- Reflection symmetry $P_e^{\mathrm{ub}}(2\pi - \theta) = P_e^{\mathrm{ub}}(\theta)$. -/
theorem planarErrorBound_two_pi_sub (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    planarErrorBound ε₁ ε₂ P₁ P₂ N₀ (2 * Real.pi - θ) =
      planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ := by
  simp only [planarErrorBound_def, Real.cos_two_pi_sub]

/-- Reduction of $\mathbb{R}$ to $[0, \pi]$: every angle $\theta \in \mathbb{R}$ has a
representative $\theta' \in [0, \pi]$ with the same planar error bound. -/
theorem exists_mem_Icc_pi_planarErrorBound_eq (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    ∃ θ' ∈ Icc 0 Real.pi,
      planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ' = planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ := by
  refine ⟨Real.arccos (Real.cos θ),
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  simp only [planarErrorBound_def,
    Real.cos_arccos (Real.neg_one_le_cos θ) (Real.cos_le_one θ)]

/-! ### Derivative Formula (Eq. 11) and Exponential Factorization -/

/-- Equation (11) of `arXiv:2305.19462v1`: derivative of the planar
error bound $P_e^{\mathrm{ub}}(\theta)$ with respect to $\theta$. -/
theorem hasDerivAt_planarErrorBound (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    HasDerivAt (planarErrorBound ε₁ ε₂ P₁ P₂ N₀)
      ((1 - ε₁ - ε₂) *
          gaussianPDFReal 0 1 ((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) *
          (Real.sin θ * Real.sqrt P₂ / noiseStdDev N₀) -
        (ε₂ - ε₁) *
          gaussianPDFReal 0 1 ((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) *
          (Real.sin θ * Real.sqrt P₂ / noiseStdDev N₀))
      θ := by
  have hcos : HasDerivAt Real.cos (-Real.sin θ) θ := Real.hasDerivAt_cos θ
  have hu₁ :
      HasDerivAt (fun t ↦ (Real.sqrt P₁ + Real.sqrt P₂ * Real.cos t) / noiseStdDev N₀)
        (-(Real.sin θ * Real.sqrt P₂ / noiseStdDev N₀)) θ := by
    convert (((hasDerivAt_const θ (Real.sqrt P₁)).add
      ((hasDerivAt_const θ (Real.sqrt P₂)).mul hcos)).div_const (noiseStdDev N₀)) using 1
    ring
  have hu₂ :
      HasDerivAt (fun t ↦ (Real.sqrt P₁ - Real.sqrt P₂ * Real.cos t) / noiseStdDev N₀)
        (Real.sin θ * Real.sqrt P₂ / noiseStdDev N₀) θ := by
    convert (((hasDerivAt_const θ (Real.sqrt P₁)).sub
      ((hasDerivAt_const θ (Real.sqrt P₂)).mul hcos)).div_const (noiseStdDev N₀)) using 1
    ring
  have hq₁ :
      HasDerivAt
        (fun t ↦ qFunction ((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos t) / noiseStdDev N₀))
        (gaussianPDFReal 0 1 ((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) *
          (Real.sin θ * Real.sqrt P₂ / noiseStdDev N₀)) θ := by
    have hcomp := HasDerivAt.comp θ
      (hasDerivAt_qFunction ((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀)) hu₁
    have hval :
        -gaussianPDFReal 0 1 ((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) *
            -(Real.sin θ * Real.sqrt P₂ / noiseStdDev N₀) =
          gaussianPDFReal 0 1 ((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) *
            (Real.sin θ * Real.sqrt P₂ / noiseStdDev N₀) := by ring
    rwa [hval] at hcomp
  have hq₂ :
      HasDerivAt
        (fun t ↦ qFunction ((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos t) / noiseStdDev N₀))
        (-gaussianPDFReal 0 1 ((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) *
          (Real.sin θ * Real.sqrt P₂ / noiseStdDev N₀)) θ :=
    HasDerivAt.comp θ
      (hasDerivAt_qFunction ((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀)) hu₂
  have hfun :
      planarErrorBound ε₁ ε₂ P₁ P₂ N₀ = fun t ↦
        ε₁ +
          (1 - ε₁ - ε₂) *
            qFunction ((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos t) / noiseStdDev N₀) +
          (ε₂ - ε₁) *
            qFunction ((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos t) / noiseStdDev N₀) :=
    funext (planarErrorBound_def ε₁ ε₂ P₁ P₂ N₀)
  rw [hfun]
  convert ((hasDerivAt_const θ ε₁).add ((hasDerivAt_const θ (1 - ε₁ - ε₂)).mul hq₁)).add
    ((hasDerivAt_const θ (ε₂ - ε₁)).mul hq₂) using 1
  ring

/-- `deriv` form of Eq. (11). -/
theorem deriv_planarErrorBound (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) :
    deriv (planarErrorBound ε₁ ε₂ P₁ P₂ N₀) θ =
      (1 - ε₁ - ε₂) *
          gaussianPDFReal 0 1 ((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) *
          (Real.sin θ * Real.sqrt P₂ / noiseStdDev N₀) -
        (ε₂ - ε₁) *
          gaussianPDFReal 0 1 ((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) *
          (Real.sin θ * Real.sqrt P₂ / noiseStdDev N₀) :=
  (hasDerivAt_planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ).deriv

/-- Global differentiability of $\theta \mapsto P_e^{\mathrm{ub}}(\theta)$ on $\mathbb{R}$. -/
theorem differentiable_planarErrorBound (ε₁ ε₂ P₁ P₂ N₀ : ℝ) :
    Differentiable ℝ (planarErrorBound ε₁ ε₂ P₁ P₂ N₀) :=
  fun θ ↦ (hasDerivAt_planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ).differentiableAt

/-- Continuity of $\theta \mapsto P_e^{\mathrm{ub}}(\theta)$ on $\mathbb{R}$. -/
theorem continuous_planarErrorBound (ε₁ ε₂ P₁ P₂ N₀ : ℝ) :
    Continuous (planarErrorBound ε₁ ε₂ P₁ P₂ N₀) :=
  (differentiable_planarErrorBound ε₁ ε₂ P₁ P₂ N₀).continuous

private noncomputable def bracketFactor (ε₁ ε₂ P₁ P₂ N₀ θ : ℝ) : ℝ :=
  (1 - ε₁ - ε₂) * Real.exp (-2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀) -
    (ε₂ - ε₁) * Real.exp (2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀)

/-- Corrected exponential factorization of $\frac{d}{d\theta} P_e^{\mathrm{ub}}(\theta)$ in
Section III-D of `arXiv:2305.19462v1`. -/
theorem deriv_planarErrorBound_factor {P₁ P₂ N₀ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hN₀ : 0 < N₀) (ε₁ ε₂ θ : ℝ) :
    deriv (planarErrorBound ε₁ ε₂ P₁ P₂ N₀) θ =
      (Real.sin θ * Real.sqrt P₂ / noiseStdDev N₀) * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (-(P₁ + P₂ * Real.cos θ ^ 2) / N₀) *
        ((1 - ε₁ - ε₂) * Real.exp (-2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀) -
          (ε₂ - ε₁) * Real.exp (2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀)) := by
  have hσ2 : noiseStdDev N₀ ^ 2 = N₀ / 2 := sq_noiseStdDev hN₀.le
  have hsqrt : Real.sqrt P₁ * Real.sqrt P₂ = Real.sqrt (P₁ * P₂) :=
    (Real.sqrt_mul hP₁ P₂).symm
  have hexp_plus :
      Real.exp (-(((Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) ^ 2 / 2)) =
        Real.exp (-(P₁ + P₂ * Real.cos θ ^ 2) / N₀) *
          Real.exp (-2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀) := by
    rw [← Real.exp_add]
    congr 1
    rw [div_pow, div_div, hσ2]
    have hnum : (Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) ^ 2 =
        P₁ + P₂ * Real.cos θ ^ 2 + 2 * Real.cos θ * Real.sqrt (P₁ * P₂) := by
      calc
        (Real.sqrt P₁ + Real.sqrt P₂ * Real.cos θ) ^ 2
          = Real.sqrt P₁ ^ 2 + Real.sqrt P₂ ^ 2 * Real.cos θ ^ 2 +
              2 * Real.cos θ * (Real.sqrt P₁ * Real.sqrt P₂) := by ring
        _ = P₁ + P₂ * Real.cos θ ^ 2 + 2 * Real.cos θ * Real.sqrt (P₁ * P₂) := by
              rw [Real.sq_sqrt hP₁, Real.sq_sqrt hP₂, hsqrt]
    rw [hnum]
    field_simp [hN₀.ne']
    ring
  have hexp_minus :
      Real.exp (-(((Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) / noiseStdDev N₀) ^ 2 / 2)) =
        Real.exp (-(P₁ + P₂ * Real.cos θ ^ 2) / N₀) *
          Real.exp (2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀) := by
    rw [← Real.exp_add]
    congr 1
    rw [div_pow, div_div, hσ2]
    have hnum : (Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) ^ 2 =
        P₁ + P₂ * Real.cos θ ^ 2 - 2 * Real.cos θ * Real.sqrt (P₁ * P₂) := by
      calc
        (Real.sqrt P₁ - Real.sqrt P₂ * Real.cos θ) ^ 2
          = Real.sqrt P₁ ^ 2 + Real.sqrt P₂ ^ 2 * Real.cos θ ^ 2 -
              2 * Real.cos θ * (Real.sqrt P₁ * Real.sqrt P₂) := by ring
        _ = P₁ + P₂ * Real.cos θ ^ 2 - 2 * Real.cos θ * Real.sqrt (P₁ * P₂) := by
              rw [Real.sq_sqrt hP₁, Real.sq_sqrt hP₂, hsqrt]
    rw [hnum]
    field_simp [hN₀.ne']
    ring
  rw [deriv_planarErrorBound, TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one, hexp_plus, hexp_minus]
  ring

/-- Counterexample to the unnumbered factored display after Eq. (13) in Section III-D of
`arXiv:2305.19462v1`, which omits $(2\pi)^{-1/2}$ and prints
$\exp(+(P_1 + \cos^2(\theta) P_2)/N_0)$ instead of $\exp(-(P_1 + \cos^2(\theta) P_2)/N_0)$. -/
theorem erratum_deriv_factor_counterexample :
    let ε₁ : ℝ := 1 / 10
    let ε₂ : ℝ := 1 / 5
    let P₁ : ℝ := 1
    let P₂ : ℝ := 1
    let N₀ : ℝ := 1
    let θ : ℝ := Real.pi / 3
    deriv (planarErrorBound ε₁ ε₂ P₁ P₂ N₀) θ ≠
      (Real.sin θ * Real.sqrt P₂ / noiseStdDev N₀) *
        Real.exp ((P₁ + Real.cos θ ^ 2 * P₂) / N₀) *
        ((1 - ε₁ - ε₂) * Real.exp (-2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀) -
          (ε₂ - ε₁) * Real.exp (2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀)) := by
  intro ε₁ ε₂ P₁ P₂ N₀ θ
  rw [deriv_planarErrorBound_factor zero_le_one zero_le_one zero_lt_one ε₁ ε₂ θ]
  have hsin : 0 < Real.sin θ := by
    dsimp only [θ]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hσ : 0 < noiseStdDev N₀ := noiseStdDev_pos zero_lt_one
  have hpref_ne : Real.sin θ * Real.sqrt P₂ / noiseStdDev N₀ ≠ 0 := by
    have hP₂ : Real.sqrt P₂ = 1 := by simp [P₂]
    rw [hP₂, mul_one]
    exact div_ne_zero hsin.ne' hσ.ne'
  have hcos : Real.cos θ = 1 / 2 := Real.cos_pi_div_three
  have hbracket_neg :
      (1 - ε₁ - ε₂) * Real.exp (-2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀) -
        (ε₂ - ε₁) * Real.exp (2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀) < 0 := by
    have harg1 : -2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀ = -1 := by
      simp [P₁, P₂, N₀, hcos]
    have harg2 : 2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀ = 1 := by
      simp [P₁, P₂, N₀, hcos]
    rw [harg1, harg2, Real.exp_neg]
    have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he_inv : (Real.exp 1)⁻¹ < (2.7182818283 : ℝ)⁻¹ :=
      (inv_lt_inv₀ (by positivity) (by norm_num)).mpr he_gt
    dsimp only [ε₁, ε₂]
    linarith
  intro heq
  have hmid :
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(P₁ + P₂ * Real.cos θ ^ 2) / N₀) =
        Real.exp ((P₁ + Real.cos θ ^ 2 * P₂) / N₀) := by
    apply mul_left_cancel₀ hpref_ne
    apply mul_right_cancel₀ hbracket_neg.ne
    linarith [heq]
  have hsqrt_gt : (1 : ℝ) < Real.sqrt (2 * Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.two_le_pi])
  have hinv_lt : (Real.sqrt (2 * Real.pi))⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ hsqrt_gt
  have hexp_neg_lt : Real.exp (-(P₁ + P₂ * Real.cos θ ^ 2) / N₀) < 1 := by
    rw [Real.exp_lt_one_iff]
    simp [P₁, P₂, N₀, hcos]
    norm_num
  have hexp_pos_gt : (1 : ℝ) < Real.exp ((P₁ + Real.cos θ ^ 2 * P₂) / N₀) := by
    rw [Real.one_lt_exp_iff]
    simp [P₁, P₂, N₀, hcos]
    norm_num
  have hprod_lt :
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(P₁ + P₂ * Real.cos θ ^ 2) / N₀) < 1 := by
    nlinarith [Real.exp_pos (-(P₁ + P₂ * Real.cos θ ^ 2) / N₀)]
  linarith

/-! ### Critical Points and Endpoint Comparison (Eq. 12) -/

/-- Endpoint critical point at $\theta = 0$: $\frac{d}{d\theta} P_e^{\mathrm{ub}}(0) = 0$. -/
theorem deriv_planarErrorBound_zero (ε₁ ε₂ P₁ P₂ N₀ : ℝ) :
    deriv (planarErrorBound ε₁ ε₂ P₁ P₂ N₀) 0 = 0 := by
  simp [deriv_planarErrorBound, Real.sin_zero]

/-- Endpoint critical point at $\theta = \pi$: $\frac{d}{d\theta} P_e^{\mathrm{ub}}(\pi) = 0$. -/
theorem deriv_planarErrorBound_pi (ε₁ ε₂ P₁ P₂ N₀ : ℝ) :
    deriv (planarErrorBound ε₁ ε₂ P₁ P₂ N₀) Real.pi = 0 := by
  simp [deriv_planarErrorBound, Real.sin_pi]

private lemma bracketFactor_eq_mul_sub {ε₁ ε₂ : ℝ} (hε₁₂ : ε₁ < ε₂) (P₁ P₂ N₀ θ : ℝ) :
    bracketFactor ε₁ ε₂ P₁ P₂ N₀ θ =
      (ε₂ - ε₁) * Real.exp (-2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀) *
        ((1 - ε₂ - ε₁) / (ε₂ - ε₁) -
          Real.exp (4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀)) := by
  have hb : ε₂ - ε₁ ≠ 0 := (sub_pos.mpr hε₁₂).ne'
  set c := 2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀
  have hc_neg : -2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀ = -c := by
    dsimp only [c]
    ring
  have hexp :
      Real.exp (-c) * Real.exp (4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀) = Real.exp c := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [c]
    ring
  have hterm1 :
      (ε₂ - ε₁) * Real.exp (-c) * ((1 - ε₂ - ε₁) / (ε₂ - ε₁)) =
        (1 - ε₂ - ε₁) * Real.exp (-c) := by
    calc
      (ε₂ - ε₁) * Real.exp (-c) * ((1 - ε₂ - ε₁) / (ε₂ - ε₁))
        = ((ε₂ - ε₁) * ((1 - ε₂ - ε₁) / (ε₂ - ε₁))) * Real.exp (-c) := by ring
      _ = (1 - ε₂ - ε₁) * Real.exp (-c) := by rw [mul_div_cancel₀ _ hb]
  have hterm2 :
      (ε₂ - ε₁) * Real.exp (-c) * Real.exp (4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀) =
        (ε₂ - ε₁) * Real.exp c := by
    rw [mul_assoc, hexp]
  calc
    bracketFactor ε₁ ε₂ P₁ P₂ N₀ θ
      = (1 - ε₂ - ε₁) * Real.exp (-c) - (ε₂ - ε₁) * Real.exp c := by
          dsimp only [bracketFactor]
          rw [hc_neg]
          ring
    _ = (ε₂ - ε₁) * Real.exp (-c) *
          ((1 - ε₂ - ε₁) / (ε₂ - ε₁) -
            Real.exp (4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀)) := by
          rw [mul_sub, hterm1, hterm2]
    _ = (ε₂ - ε₁) * Real.exp (-2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀) *
          ((1 - ε₂ - ε₁) / (ε₂ - ε₁) -
            Real.exp (4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀)) := by
          rw [hc_neg]

private lemma bracketFactor_eq_zero_iff {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (θ : ℝ) :
    bracketFactor ε₁ ε₂ P₁ P₂ N₀ θ = 0 ↔ Real.cos θ = pcf ε₁ ε₂ P₁ P₂ N₀ := by
  have hb_pos : 0 < ε₂ - ε₁ := sub_pos.mpr hε₁₂
  have hratio_pos : 0 < (1 - ε₂ - ε₁) / (ε₂ - ε₁) := div_pos (by linarith) hb_pos
  have hc_pos : 0 < 4 * Real.sqrt (P₁ * P₂) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hP₁ hP₂))
  have hpre_ne :
      (ε₂ - ε₁) * Real.exp (-2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀) ≠ 0 :=
    mul_ne_zero hb_pos.ne' (Real.exp_ne_zero _)
  rw [bracketFactor_eq_mul_sub hε₁₂ P₁ P₂ N₀ θ, mul_eq_zero, or_iff_right hpre_ne,
    sub_eq_zero, ← Real.log_injOn_pos.eq_iff hratio_pos (Real.exp_pos _), Real.log_exp, pcf_def]
  constructor
  · intro h
    calc
      Real.cos θ = (N₀ / (4 * Real.sqrt (P₁ * P₂))) *
          (4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀) := by
            field_simp [hN₀.ne', hc_pos.ne']
      _ = (N₀ / (4 * Real.sqrt (P₁ * P₂))) * Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁)) := by
            rw [← h]
  · intro h
    calc
      Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁))
        = (4 * Real.sqrt (P₁ * P₂) / N₀) *
            ((N₀ / (4 * Real.sqrt (P₁ * P₂))) * Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁))) := by
              field_simp [hN₀.ne', hc_pos.ne']
      _ = (4 * Real.sqrt (P₁ * P₂) / N₀) * Real.cos θ := by rw [← h]
      _ = 4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀ := by ring

private lemma bracketFactor_neg_iff {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (θ : ℝ) :
    bracketFactor ε₁ ε₂ P₁ P₂ N₀ θ < 0 ↔ pcf ε₁ ε₂ P₁ P₂ N₀ < Real.cos θ := by
  have hb_pos : 0 < ε₂ - ε₁ := sub_pos.mpr hε₁₂
  have hratio_pos : 0 < (1 - ε₂ - ε₁) / (ε₂ - ε₁) := div_pos (by linarith) hb_pos
  have hc_pos : 0 < 4 * Real.sqrt (P₁ * P₂) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hP₁ hP₂))
  have hpre_pos :
      0 < (ε₂ - ε₁) * Real.exp (-2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀) :=
    mul_pos hb_pos (Real.exp_pos _)
  rw [bracketFactor_eq_mul_sub hε₁₂ P₁ P₂ N₀ θ]
  have hsub_iff :
      (1 - ε₂ - ε₁) / (ε₂ - ε₁) -
          Real.exp (4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀) < 0 ↔
        pcf ε₁ ε₂ P₁ P₂ N₀ < Real.cos θ := by
    rw [sub_neg, ← Real.log_lt_log_iff hratio_pos (Real.exp_pos _), Real.log_exp, pcf_def]
    constructor
    · intro h
      calc
        (N₀ / (4 * Real.sqrt (P₁ * P₂))) * Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁))
          < (N₀ / (4 * Real.sqrt (P₁ * P₂))) *
              (4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀) :=
                mul_lt_mul_of_pos_left h (div_pos hN₀ hc_pos)
        _ = Real.cos θ := by field_simp [hN₀.ne', hc_pos.ne']
    · intro h
      calc
        Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁))
          = (4 * Real.sqrt (P₁ * P₂) / N₀) *
              ((N₀ / (4 * Real.sqrt (P₁ * P₂))) * Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁))) := by
                field_simp [hN₀.ne', hc_pos.ne']
        _ < (4 * Real.sqrt (P₁ * P₂) / N₀) * Real.cos θ :=
              mul_lt_mul_of_pos_left h (div_pos hc_pos hN₀)
        _ = 4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀ := by ring
  constructor
  · intro hmul
    exact hsub_iff.mp (neg_of_mul_neg_right hmul hpre_pos.le)
  · intro hlt
    exact mul_neg_of_pos_of_neg hpre_pos (hsub_iff.mpr hlt)

private lemma bracketFactor_pos_iff {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (θ : ℝ) :
    0 < bracketFactor ε₁ ε₂ P₁ P₂ N₀ θ ↔ Real.cos θ < pcf ε₁ ε₂ P₁ P₂ N₀ := by
  have hb_pos : 0 < ε₂ - ε₁ := sub_pos.mpr hε₁₂
  have hratio_pos : 0 < (1 - ε₂ - ε₁) / (ε₂ - ε₁) := div_pos (by linarith) hb_pos
  have hc_pos : 0 < 4 * Real.sqrt (P₁ * P₂) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hP₁ hP₂))
  have hpre_pos :
      0 < (ε₂ - ε₁) * Real.exp (-2 * Real.cos θ * Real.sqrt (P₁ * P₂) / N₀) :=
    mul_pos hb_pos (Real.exp_pos _)
  rw [bracketFactor_eq_mul_sub hε₁₂ P₁ P₂ N₀ θ, mul_pos_iff_of_pos_left hpre_pos, sub_pos,
    ← Real.log_lt_log_iff (Real.exp_pos _) hratio_pos, Real.log_exp, pcf_def]
  constructor
  · intro h
    calc
      Real.cos θ = (N₀ / (4 * Real.sqrt (P₁ * P₂))) *
          (4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀) := by
            field_simp [hN₀.ne', hc_pos.ne']
      _ < (N₀ / (4 * Real.sqrt (P₁ * P₂))) * Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁)) :=
            mul_lt_mul_of_pos_left h (div_pos hN₀ hc_pos)
  · intro h
    calc
      4 * Real.sqrt (P₁ * P₂) * Real.cos θ / N₀
        = (4 * Real.sqrt (P₁ * P₂) / N₀) * Real.cos θ := by ring
      _ < (4 * Real.sqrt (P₁ * P₂) / N₀) *
            ((N₀ / (4 * Real.sqrt (P₁ * P₂))) * Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁))) :=
              mul_lt_mul_of_pos_left h (div_pos hc_pos hN₀)
      _ = Real.log ((1 - ε₂ - ε₁) / (ε₂ - ε₁)) := by
            field_simp [hN₀.ne', hc_pos.ne']

private lemma interior_prefactor_pos {P₂ N₀ θ : ℝ}
    (hP₂ : 0 < P₂) (hN₀ : 0 < N₀) (hθ : θ ∈ Ioo 0 Real.pi) (P₁ : ℝ) :
    0 < (Real.sin θ * Real.sqrt P₂ / noiseStdDev N₀) * (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(P₁ + P₂ * Real.cos θ ^ 2) / N₀) := by
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have h1 : 0 < Real.sin θ * Real.sqrt P₂ / noiseStdDev N₀ :=
    div_pos (mul_pos hsin (Real.sqrt_pos.mpr hP₂)) (noiseStdDev_pos hN₀)
  have h2 : 0 < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos))
  exact mul_pos (mul_pos h1 h2) (Real.exp_pos _)

/-- Interior critical point characterization (Eq. 12): for
$\theta \in (0, \pi)$, $\frac{d}{d\theta} P_e^{\mathrm{ub}}(\theta) = 0$ if and only if
$\cos\theta = \mathrm{pcf}$. -/
theorem deriv_planarErrorBound_eq_zero_iff {ε₁ ε₂ P₁ P₂ N₀ θ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (hθ : θ ∈ Ioo 0 Real.pi) :
    deriv (planarErrorBound ε₁ ε₂ P₁ P₂ N₀) θ = 0 ↔
      Real.cos θ = pcf ε₁ ε₂ P₁ P₂ N₀ := by
  rw [deriv_planarErrorBound_factor hP₁.le hP₂.le hN₀ ε₁ ε₂ θ]
  change _ * bracketFactor ε₁ ε₂ P₁ P₂ N₀ θ = 0 ↔ _
  rw [mul_eq_zero, or_iff_right (interior_prefactor_pos hP₂ hN₀ hθ P₁).ne',
    bracketFactor_eq_zero_iff hε₁₂ hε₂ hP₁ hP₂ hN₀ θ]

/-- When $\mathrm{pcf} \le 1$, $\theta = \arccos(\mathrm{pcf})$ is the unique critical point of
$P_e^{\mathrm{ub}}(\theta)$ in $(0, \pi)$ (Eq. 12). -/
theorem deriv_planarErrorBound_eq_zero_iff_eq_arccos {ε₁ ε₂ P₁ P₂ N₀ θ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (hpc : pcf ε₁ ε₂ P₁ P₂ N₀ ≤ 1) (hθ : θ ∈ Ioo 0 Real.pi) :
    deriv (planarErrorBound ε₁ ε₂ P₁ P₂ N₀) θ = 0 ↔
      θ = Real.arccos (pcf ε₁ ε₂ P₁ P₂ N₀) := by
  rw [deriv_planarErrorBound_eq_zero_iff hε₁₂ hε₂ hP₁ hP₂ hN₀ hθ]
  have hpc_pos : 0 < pcf ε₁ ε₂ P₁ P₂ N₀ := pcf_pos hε₁₂ hε₂ hP₁ hP₂ hN₀
  constructor
  · intro hcos
    rw [← hcos, Real.arccos_cos hθ.1.le hθ.2.le]
  · intro h
    rw [h, Real.cos_arccos (by linarith) hpc]

/-- Closed-form difference $P_e^{\mathrm{ub}}(0) - P_e^{\mathrm{ub}}(\pi)$ in Section III-D of
`arXiv:2305.19462v1`. -/
theorem planarErrorBound_zero_sub_pi (ε₁ ε₂ P₁ P₂ N₀ : ℝ) :
    planarErrorBound ε₁ ε₂ P₁ P₂ N₀ 0 - planarErrorBound ε₁ ε₂ P₁ P₂ N₀ Real.pi =
      (1 - 2 * ε₂) *
        (qFunction ((Real.sqrt P₁ + Real.sqrt P₂) / noiseStdDev N₀) -
          qFunction ((Real.sqrt P₁ - Real.sqrt P₂) / noiseStdDev N₀)) := by
  simp only [planarErrorBound_def, Real.cos_zero, Real.cos_pi, mul_one, mul_neg_one,
    sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- Endpoint comparison in Section III-D: $P_e^{\mathrm{ub}}(0) < P_e^{\mathrm{ub}}(\pi)$. -/
theorem planarErrorBound_zero_lt_pi {ε₂ P₂ N₀ : ℝ}
    (hε₂ : ε₂ < 1 / 2) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀) (ε₁ P₁ : ℝ) :
    planarErrorBound ε₁ ε₂ P₁ P₂ N₀ 0 < planarErrorBound ε₁ ε₂ P₁ P₂ N₀ Real.pi := by
  rw [← sub_neg, planarErrorBound_zero_sub_pi]
  have h1 : 0 < 1 - 2 * ε₂ := by linarith
  have harg :
      (Real.sqrt P₁ - Real.sqrt P₂) / noiseStdDev N₀ <
        (Real.sqrt P₁ + Real.sqrt P₂) / noiseStdDev N₀ := by
    apply div_lt_div_of_pos_right _ (noiseStdDev_pos hN₀)
    linarith [Real.sqrt_pos.mpr hP₂]
  have hq :
      qFunction ((Real.sqrt P₁ + Real.sqrt P₂) / noiseStdDev N₀) -
        qFunction ((Real.sqrt P₁ - Real.sqrt P₂) / noiseStdDev N₀) < 0 :=
    sub_neg.mpr (strictAnti_qFunction harg)
  exact mul_neg_of_pos_of_neg h1 hq

/-! ### Derivative Sign (Eq. 13) and Piecewise Monotonicity -/

/-- Equation (13) of `arXiv:2305.19462v1`: when $\mathrm{pcf} \le 1$,
$\frac{d}{d\theta} P_e^{\mathrm{ub}}(\theta) < 0$ for
$\theta \in (0, \arccos(\mathrm{pcf}))$. -/
theorem deriv_planarErrorBound_neg_of_lt_arccos_pcf {ε₁ ε₂ P₁ P₂ N₀ θ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (hpc : pcf ε₁ ε₂ P₁ P₂ N₀ ≤ 1)
    (hθ : θ ∈ Ioo 0 (Real.arccos (pcf ε₁ ε₂ P₁ P₂ N₀))) :
    deriv (planarErrorBound ε₁ ε₂ P₁ P₂ N₀) θ < 0 := by
  set θ₀ := Real.arccos (pcf ε₁ ε₂ P₁ P₂ N₀)
  have hpc_pos : 0 < pcf ε₁ ε₂ P₁ P₂ N₀ := pcf_pos hε₁₂ hε₂ hP₁ hP₂ hN₀
  have hθ₀_le : θ₀ ≤ Real.pi := Real.arccos_le_pi _
  have hθ_pi : θ ∈ Ioo 0 Real.pi := ⟨hθ.1, lt_of_lt_of_le hθ.2 hθ₀_le⟩
  have hcos_gt : pcf ε₁ ε₂ P₁ P₂ N₀ < Real.cos θ := by
    have hanti := Real.strictAntiOn_cos ⟨hθ.1.le, hθ_pi.2.le⟩
      ⟨Real.arccos_nonneg _, hθ₀_le⟩ hθ.2
    rwa [Real.cos_arccos (by linarith) hpc] at hanti
  rw [deriv_planarErrorBound_factor hP₁.le hP₂.le hN₀ ε₁ ε₂ θ]
  change _ * bracketFactor ε₁ ε₂ P₁ P₂ N₀ θ < 0
  exact mul_neg_of_pos_of_neg (interior_prefactor_pos hP₂ hN₀ hθ_pi P₁)
    ((bracketFactor_neg_iff hε₁₂ hε₂ hP₁ hP₂ hN₀ θ).mpr hcos_gt)

/-- When $\mathrm{pcf} \le 1$, $\frac{d}{d\theta} P_e^{\mathrm{ub}}(\theta) > 0$ for all
$\theta \in (\arccos(\mathrm{pcf}), \pi)$. -/
theorem deriv_planarErrorBound_pos_of_gt_arccos_pcf {ε₁ ε₂ P₁ P₂ N₀ θ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (hpc : pcf ε₁ ε₂ P₁ P₂ N₀ ≤ 1)
    (hθ : θ ∈ Ioo (Real.arccos (pcf ε₁ ε₂ P₁ P₂ N₀)) Real.pi) :
    0 < deriv (planarErrorBound ε₁ ε₂ P₁ P₂ N₀) θ := by
  set θ₀ := Real.arccos (pcf ε₁ ε₂ P₁ P₂ N₀)
  have hpc_pos : 0 < pcf ε₁ ε₂ P₁ P₂ N₀ := pcf_pos hε₁₂ hε₂ hP₁ hP₂ hN₀
  have hθ₀_nonneg : 0 ≤ θ₀ := Real.arccos_nonneg _
  have hθ_pi : θ ∈ Ioo 0 Real.pi := ⟨lt_of_le_of_lt hθ₀_nonneg hθ.1, hθ.2⟩
  have hcos_lt : Real.cos θ < pcf ε₁ ε₂ P₁ P₂ N₀ := by
    have hanti := Real.strictAntiOn_cos ⟨hθ₀_nonneg, Real.arccos_le_pi _⟩
      ⟨hθ_pi.1.le, hθ.2.le⟩ hθ.1
    rwa [Real.cos_arccos (by linarith) hpc] at hanti
  rw [deriv_planarErrorBound_factor hP₁.le hP₂.le hN₀ ε₁ ε₂ θ]
  change 0 < _ * bracketFactor ε₁ ε₂ P₁ P₂ N₀ θ
  exact mul_pos (interior_prefactor_pos hP₂ hN₀ hθ_pi P₁)
    ((bracketFactor_pos_iff hε₁₂ hε₂ hP₁ hP₂ hN₀ θ).mpr hcos_lt)

/-- When $\mathrm{pcf} > 1$, $\frac{d}{d\theta} P_e^{\mathrm{ub}}(\theta) > 0$ on all of
$(0, \pi)$, so there are no interior critical points and $P_e^{\mathrm{ub}}$ increases
strictly from $\theta = 0$ to $\theta = \pi$. -/
theorem deriv_planarErrorBound_pos_of_one_lt_pcf {ε₁ ε₂ P₁ P₂ N₀ θ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (hpc : 1 < pcf ε₁ ε₂ P₁ P₂ N₀) (hθ : θ ∈ Ioo 0 Real.pi) :
    0 < deriv (planarErrorBound ε₁ ε₂ P₁ P₂ N₀) θ := by
  have hcos_lt : Real.cos θ < pcf ε₁ ε₂ P₁ P₂ N₀ := lt_of_le_of_lt (Real.cos_le_one θ) hpc
  rw [deriv_planarErrorBound_factor hP₁.le hP₂.le hN₀ ε₁ ε₂ θ]
  change 0 < _ * bracketFactor ε₁ ε₂ P₁ P₂ N₀ θ
  exact mul_pos (interior_prefactor_pos hP₂ hN₀ hθ P₁)
    ((bracketFactor_pos_iff hε₁₂ hε₂ hP₁ hP₂ hN₀ θ).mpr hcos_lt)

/-- When $\mathrm{pcf} > 1$, $P_e^{\mathrm{ub}}(\theta)$ has no critical points in $(0, \pi)$. -/
theorem deriv_planarErrorBound_ne_zero_of_one_lt_pcf {ε₁ ε₂ P₁ P₂ N₀ θ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (hpc : 1 < pcf ε₁ ε₂ P₁ P₂ N₀) (hθ : θ ∈ Ioo 0 Real.pi) :
    deriv (planarErrorBound ε₁ ε₂ P₁ P₂ N₀) θ ≠ 0 :=
  (deriv_planarErrorBound_pos_of_one_lt_pcf hε₁₂ hε₂ hP₁ hP₂ hN₀ hpc hθ).ne'

/-- $P_e^{\mathrm{ub}}(\theta)$ is strictly decreasing on
$[0, \arccos(\min(\mathrm{pcf}, 1))]$. -/
theorem strictAntiOn_planarErrorBound {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀) :
    StrictAntiOn (planarErrorBound ε₁ ε₂ P₁ P₂ N₀)
      (Icc 0 (Real.arccos (min (pcf ε₁ ε₂ P₁ P₂ N₀) 1))) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (continuous_planarErrorBound ε₁ ε₂ P₁ P₂ N₀).continuousOn
  rw [interior_Icc]
  intro θ hθ
  by_cases hpc : pcf ε₁ ε₂ P₁ P₂ N₀ ≤ 1
  · have hmin : min (pcf ε₁ ε₂ P₁ P₂ N₀) 1 = pcf ε₁ ε₂ P₁ P₂ N₀ := min_eq_left hpc
    rw [hmin] at hθ
    exact deriv_planarErrorBound_neg_of_lt_arccos_pcf hε₁₂ hε₂ hP₁ hP₂ hN₀ hpc hθ
  · push Not at hpc
    have hmin : min (pcf ε₁ ε₂ P₁ P₂ N₀) 1 = 1 := min_eq_right hpc.le
    rw [hmin, Real.arccos_one] at hθ
    linarith [hθ.1, hθ.2]

/-- $P_e^{\mathrm{ub}}(\theta)$ is strictly increasing on
$[\arccos(\min(\mathrm{pcf}, 1)), \pi]$. -/
theorem strictMonoOn_planarErrorBound {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀) :
    StrictMonoOn (planarErrorBound ε₁ ε₂ P₁ P₂ N₀)
      (Icc (Real.arccos (min (pcf ε₁ ε₂ P₁ P₂ N₀) 1)) Real.pi) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_planarErrorBound ε₁ ε₂ P₁ P₂ N₀).continuousOn
  rw [interior_Icc]
  intro θ hθ
  by_cases hpc : pcf ε₁ ε₂ P₁ P₂ N₀ ≤ 1
  · have hmin : min (pcf ε₁ ε₂ P₁ P₂ N₀) 1 = pcf ε₁ ε₂ P₁ P₂ N₀ := min_eq_left hpc
    rw [hmin] at hθ
    exact deriv_planarErrorBound_pos_of_gt_arccos_pcf hε₁₂ hε₂ hP₁ hP₂ hN₀ hpc hθ
  · push Not at hpc
    have hmin : min (pcf ε₁ ε₂ P₁ P₂ N₀) 1 = 1 := min_eq_right hpc.le
    rw [hmin, Real.arccos_one] at hθ
    exact deriv_planarErrorBound_pos_of_one_lt_pcf hε₁₂ hε₂ hP₁ hP₂ hN₀ hpc hθ

/-! ### Global Minimizer and Least Planar Upper Bound (Eqs. 14–15) -/

/-- Equation (14) of `arXiv:2305.19462v1`: optimal constellation rotation
angle $\theta_{\mathrm{ub}}^* = \arccos(\min(\mathrm{pcf}, 1))$. -/
noncomputable def optimalPlanarAngle (ε₁ ε₂ P₁ P₂ N₀ : ℝ) : ℝ :=
  Real.arccos (min (pcf ε₁ ε₂ P₁ P₂ N₀) 1)

/-- Definitional unfolding of `optimalPlanarAngle`. -/
theorem optimalPlanarAngle_def (ε₁ ε₂ P₁ P₂ N₀ : ℝ) :
    optimalPlanarAngle ε₁ ε₂ P₁ P₂ N₀ =
      Real.arccos (min (pcf ε₁ ε₂ P₁ P₂ N₀) 1) := by
  unfold optimalPlanarAngle; rfl

/-- The optimal planar rotation angle lies in $[0, \pi/2]$. -/
theorem optimalPlanarAngle_mem_Icc {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀) :
    optimalPlanarAngle ε₁ ε₂ P₁ P₂ N₀ ∈ Icc 0 (Real.pi / 2) := by
  rw [optimalPlanarAngle_def]
  exact (planar_decisionRegion_at_arccos_min_pcf hε₁₂ hε₂ hP₁ hP₂ hN₀).1

/-- Cosine of the optimal planar rotation angle:
$\cos(\theta_{\mathrm{ub}}^*) = \min(\mathrm{pcf}, 1)$. -/
theorem cos_optimalPlanarAngle {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀) :
    Real.cos (optimalPlanarAngle ε₁ ε₂ P₁ P₂ N₀) = min (pcf ε₁ ε₂ P₁ P₂ N₀) 1 := by
  have hpc_pos : 0 < pcf ε₁ ε₂ P₁ P₂ N₀ := pcf_pos hε₁₂ hε₂ hP₁ hP₂ hN₀
  rw [optimalPlanarAngle_def, Real.cos_arccos]
  · linarith [le_min hpc_pos.le zero_le_one]
  · exact min_le_right _ _

/-- Global optimality of $\theta_{\mathrm{ub}}^*$ over all $\theta \in \mathbb{R}$:
$P_e^{\mathrm{ub}}(\theta_{\mathrm{ub}}^*) \le P_e^{\mathrm{ub}}(\theta)$. -/
theorem planarErrorBound_optimalPlanarAngle_le {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (θ : ℝ) :
    planarErrorBound ε₁ ε₂ P₁ P₂ N₀ (optimalPlanarAngle ε₁ ε₂ P₁ P₂ N₀) ≤
      planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ := by
  obtain ⟨θ', hθ', heq⟩ := exists_mem_Icc_pi_planarErrorBound_eq ε₁ ε₂ P₁ P₂ N₀ θ
  rw [← heq]
  set θ₀ := optimalPlanarAngle ε₁ ε₂ P₁ P₂ N₀
  have hθ₀_mem : θ₀ ∈ Icc 0 (Real.pi / 2) :=
    optimalPlanarAngle_mem_Icc hε₁₂ hε₂ hP₁ hP₂ hN₀
  have hθ₀_le_pi : θ₀ ≤ Real.pi := le_trans hθ₀_mem.2 (half_le_self Real.pi_pos.le)
  rcases le_total θ' θ₀ with hle | hge
  · have hanti := (strictAntiOn_planarErrorBound hε₁₂ hε₂ hP₁ hP₂ hN₀).antitoneOn
    rw [← optimalPlanarAngle_def] at hanti
    exact hanti ⟨hθ'.1, hle⟩ ⟨hθ₀_mem.1, le_rfl⟩ hle
  · have hmono := (strictMonoOn_planarErrorBound hε₁₂ hε₂ hP₁ hP₂ hN₀).monotoneOn
    rw [← optimalPlanarAngle_def] at hmono
    exact hmono ⟨le_rfl, hθ₀_le_pi⟩ ⟨hge, hθ'.2⟩ hge

/-- Equation (15) of `arXiv:2305.19462v1`: closed-form value of the
least planar upper bound $P_e^{\mathrm{ub}}(\theta_{\mathrm{ub}}^*)$. -/
theorem planarErrorBound_optimalPlanarAngle_eq {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀) :
    planarErrorBound ε₁ ε₂ P₁ P₂ N₀ (optimalPlanarAngle ε₁ ε₂ P₁ P₂ N₀) =
      ε₁ +
        (1 - ε₁ - ε₂) *
          qFunction ((Real.sqrt P₁ + Real.sqrt P₂ * min (pcf ε₁ ε₂ P₁ P₂ N₀) 1) /
            noiseStdDev N₀) +
        (ε₂ - ε₁) *
          qFunction ((Real.sqrt P₁ - Real.sqrt P₂ * min (pcf ε₁ ε₂ P₁ P₂ N₀) 1) /
            noiseStdDev N₀) := by
  rw [planarErrorBound_def, cos_optimalPlanarAngle hε₁₂ hε₂ hP₁ hP₂ hN₀]

/-- At $\theta = \theta_{\mathrm{ub}}^*$, the exact ML error probability coincides with the least
planar upper bound: $P_e(\theta_{\mathrm{ub}}^*) = P_e^{\mathrm{ub}}(\theta_{\mathrm{ub}}^*)$. -/
theorem mlErrorProb_optimalPlanarAngle_eq {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀) :
    mlErrorProb ε₁ ε₂ P₁ P₂ N₀ (optimalPlanarAngle ε₁ ε₂ P₁ P₂ N₀) =
      planarErrorBound ε₁ ε₂ P₁ P₂ N₀ (optimalPlanarAngle ε₁ ε₂ P₁ P₂ N₀) := by
  rw [optimalPlanarAngle_def]
  exact (planar_decisionRegion_at_arccos_min_pcf hε₁₂ hε₂ hP₁ hP₂ hN₀).2.2.2

/-- Global upper bound on the ML error probability at $\theta_{\mathrm{ub}}^*$:
$P_e(\theta_{\mathrm{ub}}^*) \le P_e^{\mathrm{ub}}(\theta)$ for every $\theta \in \mathbb{R}$. -/
theorem mlErrorProb_optimalPlanarAngle_le_planarErrorBound {ε₁ ε₂ P₁ P₂ N₀ : ℝ}
    (hε₁₂ : ε₁ < ε₂) (hε₂ : ε₂ < 1 / 2) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hN₀ : 0 < N₀)
    (θ : ℝ) :
    mlErrorProb ε₁ ε₂ P₁ P₂ N₀ (optimalPlanarAngle ε₁ ε₂ P₁ P₂ N₀) ≤
      planarErrorBound ε₁ ε₂ P₁ P₂ N₀ θ := by
  rw [mlErrorProb_optimalPlanarAngle_eq hε₁₂ hε₂ hP₁ hP₂ hN₀]
  exact planarErrorBound_optimalPlanarAngle_le hε₁₂ hε₂ hP₁ hP₂ hN₀ θ

end Papers.arxiv_2305_19462
