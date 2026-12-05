module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tong Wu, Zhiyong Chen, Dazhi He, Liang
   Qian, Yin Xu, Meixia Tao, Wenjun Zhang, "CDDM: Channel Denoising Diffusion Models for
   Wireless Semantic Communications", arXiv:2309.08895 (v1), https://arxiv.org/abs/2309.08895.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import Papers.arxiv_2309_08895.ChannelModel

import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Conditional Entropy Analysis of Channel Denoising Diffusion Models

This module formalizes the conditional differential entropy analysis of the reverse sampling
process in channel denoising diffusion models (CDDM), including the reparameterized reverse
coordinate distribution, element-wise prediction error and zero-mean assumptions, the Gaussian
maximum-entropy upper bound, the conditional entropy reduction theorem for `t ≥ 2`, the sharp
boundary condition `τ ≤ α 1` at `t = 1`, and a compiling counterexample showing that entropy
reduction can fail at `t = 1` when `τ > α 1`.

## Main declarations

* `Papers.«arxiv-2309.08895».betaCoeff` and `Papers.«arxiv-2309.08895».gammaCoeff`: the reverse
  sampling noise-to-signal scale and forward noise standard deviation coefficients, together with
  positivity and strict ordering inequalities.
* `Papers.«arxiv-2309.08895».forwardCoordLaw` and
  `Papers.«arxiv-2309.08895».forward_coord_diffEntropy`: the marginal conditional Gaussian law of
  the `i`-th forward diffusion coordinate and its closed-form differential entropy.
* `Papers.«arxiv-2309.08895».reverseSampleReparam` and
  `Papers.«arxiv-2309.08895».reverseCoordLaw`: the noise-reparameterized one-step reverse
  diffusion sample and its induced coordinate distribution.
* `Papers.«arxiv-2309.08895».HasCoordLossBound` and
  `Papers.«arxiv-2309.08895».HasZeroMeanNoisePred`: the element-wise mean-squared noise
  prediction bound and unbiasedness assumptions.
* `Papers.«arxiv-2309.08895».cross_correlation_lower_bound`,
  `Papers.«arxiv-2309.08895».reverse_coord_variance_bound`,
  `Papers.«arxiv-2309.08895».entropyUpperBound`, and
  `Papers.«arxiv-2309.08895».reverse_coord_diffEntropy_le_upperBound`: the cross-correlation
  lower bound, coordinate variance upper bound, and Gaussian maximum-entropy bound.
* `Papers.«arxiv-2309.08895».entropyThreshold`,
  `Papers.«arxiv-2309.08895».conditional_entropy_reduction_of_ge_two`,
  `Papers.«arxiv-2309.08895».conditional_entropy_reduction_at_one_of_tau_le`, and
  `Papers.«arxiv-2309.08895».theorem1_at_one_counterexample`: the conditional entropy reduction
  theorem for `t ≥ 2`, the sharp boundary condition at `t = 1`, and the `t = 1` counterexample.

## Source correspondence

Formalized from `CDDM.tex` (`arXiv:2309.08895v1`), Section III-C
(analysis on the conditional entropy). All results are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2309_08895

/-! ### Diffusion entropy coefficients -/

/-- Noise-to-signal scale coefficient `\beta_t = \sqrt{1 - \bar{\alpha}_t} / \sqrt{\alpha_t}`
in the reparameterized reverse diffusion step. -/
def betaCoeff (α : ℕ → ℝ) (t : ℕ) : ℝ :=
  Real.sqrt (1 - cumAlpha α t) / Real.sqrt (α t)

/-- Unfolding formula for `betaCoeff`. -/
theorem betaCoeff_def (α : ℕ → ℝ) (t : ℕ) :
    betaCoeff α t = Real.sqrt (1 - cumAlpha α t) / Real.sqrt (α t) :=
  rfl

/-- At `t = 0`, `betaCoeff α 0` vanishes because `cumAlpha α 0 = 1`. -/
@[simp]
theorem betaCoeff_zero (α : ℕ → ℝ) : betaCoeff α 0 = 0 := by
  simp [betaCoeff_def]

/-- Forward noise standard deviation scale `\gamma_t = \sqrt{1 - \bar{\alpha}_t}` at step `t`. -/
def gammaCoeff (α : ℕ → ℝ) (t : ℕ) : ℝ :=
  Real.sqrt (1 - cumAlpha α t)

/-- Unfolding formula for `gammaCoeff`. -/
theorem gammaCoeff_def (α : ℕ → ℝ) (t : ℕ) :
    gammaCoeff α t = Real.sqrt (1 - cumAlpha α t) :=
  rfl

/-- At `t = 0`, `gammaCoeff α 0` vanishes because `cumAlpha α 0 = 1`. -/
@[simp]
theorem gammaCoeff_zero (α : ℕ → ℝ) : gammaCoeff α 0 = 0 := by
  simp [gammaCoeff_def]

/-- Nonnegativity of `gammaCoeff α t`. -/
theorem gammaCoeff_nonneg (α : ℕ → ℝ) (t : ℕ) : 0 ≤ gammaCoeff α t :=
  Real.sqrt_nonneg _

/-- Strict positivity of `gammaCoeff α (t - 1)` for `t ≥ 2` when `α_s ∈ (0, 1)`. -/
theorem gammaCoeff_pos (α : ℕ → ℝ) (hpos : ∀ s, 0 < α s) (hlt : ∀ s, α s < 1)
    {t : ℕ} (ht : 2 ≤ t) : 0 < gammaCoeff α (t - 1) := by
  rw [gammaCoeff_def]
  exact Real.sqrt_pos.mpr (one_sub_cumAlpha_pos α hpos hlt (by omega))

/-- Strict positivity of `betaCoeff α t` for `t ≥ 1` when `α_s ∈ (0, 1)`. -/
theorem betaCoeff_pos (α : ℕ → ℝ) (hpos : ∀ s, 0 < α s) (hlt : ∀ s, α s < 1)
    {t : ℕ} (ht : 1 ≤ t) : 0 < betaCoeff α t := by
  rw [betaCoeff_def]
  exact div_pos (Real.sqrt_pos.mpr (one_sub_cumAlpha_pos α hpos hlt ht))
    (Real.sqrt_pos.mpr (hpos t))

/-- Strict ordering `\gamma_{t - 1} < \beta_t` for `t ≥ 1` when `α_s ∈ (0, 1)`. -/
theorem gammaCoeff_lt_betaCoeff (α : ℕ → ℝ) (hpos : ∀ s, 0 < α s) (hlt : ∀ s, α s < 1)
    {t : ℕ} (ht : 1 ≤ t) : gammaCoeff α (t - 1) < betaCoeff α t := by
  have hle : cumAlpha α (t - 1) ≤ 1 := by
    rcases Nat.eq_zero_or_pos (t - 1) with h0 | h1
    · rw [h0, cumAlpha_zero]
    · exact (cumAlpha_lt_one α hpos hlt h1).le
  have hsub : 0 ≤ 1 - cumAlpha α (t - 1) := sub_nonneg.mpr hle
  have hsucc : cumAlpha α t = cumAlpha α (t - 1) * α t := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simpa using cumAlpha_succ α s
  have hsq : gammaCoeff α (t - 1) ^ 2 < betaCoeff α t ^ 2 := by
    rw [gammaCoeff_def, betaCoeff_def, div_pow, Real.sq_sqrt hsub,
      Real.sq_sqrt (one_sub_cumAlpha_pos α hpos hlt ht).le, Real.sq_sqrt (hpos t).le, hsucc,
      lt_div_iff₀ (hpos t)]
    have hαlt : α t < 1 := hlt t
    have hring : (1 - cumAlpha α (t - 1)) * α t = α t - cumAlpha α (t - 1) * α t := by ring
    linarith
  exact (sq_lt_sq₀ (gammaCoeff_nonneg α (t - 1)) (betaCoeff_pos α hpos hlt ht).le).mp hsq

/-- Negative denominator sign `\gamma_{t - 1}^2 - \beta_t \gamma_{t - 1} < 0` for `t ≥ 2` when
`α_s ∈ (0, 1)`. -/
theorem gamma_sq_sub_beta_mul_gamma_neg (α : ℕ → ℝ) (hpos : ∀ s, 0 < α s)
    (hlt : ∀ s, α s < 1) {t : ℕ} (ht : 2 ≤ t) :
    gammaCoeff α (t - 1) ^ 2 - betaCoeff α t * gammaCoeff α (t - 1) < 0 := by
  have hfactor : gammaCoeff α (t - 1) ^ 2 - betaCoeff α t * gammaCoeff α (t - 1) =
      gammaCoeff α (t - 1) * (gammaCoeff α (t - 1) - betaCoeff α t) := by ring
  rw [hfactor]
  exact mul_neg_of_pos_of_neg (gammaCoeff_pos α hpos hlt ht)
    (sub_neg.mpr (gammaCoeff_lt_betaCoeff α hpos hlt (by omega)))

/-- Vanishing of `\gamma_0^2 - \beta_1 \gamma_0` at the boundary step `t = 1`. -/
theorem gamma_sq_sub_beta_mul_gamma_one (α : ℕ → ℝ) :
    gammaCoeff α 0 ^ 2 - betaCoeff α 1 * gammaCoeff α 0 = 0 := by
  simp

private theorem betaCoeff_one_sq (α : ℕ → ℝ) (hpos : 0 < α 1) (hlt : α 1 < 1) :
    betaCoeff α 1 ^ 2 = (1 - α 1) / α 1 := by
  rw [betaCoeff_def, cumAlpha_one, div_pow, Real.sq_sqrt (sub_nonneg.mpr hlt.le),
    Real.sq_sqrt hpos.le]

/-! ### Forward coordinate law and differential entropy -/

/-- Marginal conditional Gaussian distribution of the `i`-th coordinate of the forward
diffusion state `x_t` given `x_0` and `W_n`:
`N(\sqrt{\bar{\alpha}_t} x_{0,i}, W_{n,ii}^2 (1 - \bar{\alpha}_t))`. -/
def forwardCoordLaw {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k))) (t : ℕ) (i : Fin (2 * k)) : Measure ℝ :=
  ProbabilityTheory.gaussianReal (Real.sqrt (cumAlpha α t) * x₀ i)
    ((W_n i i ^ 2 * (1 - cumAlpha α t)).toNNReal)

/-- Unfolding formula for `forwardCoordLaw`. -/
theorem forwardCoordLaw_def {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k))) (t : ℕ) (i : Fin (2 * k)) :
    forwardCoordLaw α W_n x₀ t i =
      ProbabilityTheory.gaussianReal (Real.sqrt (cumAlpha α t) * x₀ i)
        ((W_n i i ^ 2 * (1 - cumAlpha α t)).toNNReal) :=
  rfl

/-- At `t = 0`, `forwardCoordLaw` reduces to the point mass at `x₀ i`. -/
@[simp]
theorem forwardCoordLaw_zero {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k))) (i : Fin (2 * k)) :
    forwardCoordLaw α W_n x₀ 0 i = ProbabilityTheory.gaussianReal (x₀ i) 0 := by
  simp [forwardCoordLaw_def]

/-- Closed-form differential entropy of the `i`-th forward diffusion coordinate at step `t ≥ 1`:
`h(x_{t,i} | x_0, h) = 2^{-1} \log(W_{n,ii}^2 (1 - \bar{\alpha}_t)) + 2^{-1} \log(2\pi e)`. -/
theorem forward_coord_diffEntropy {k : ℕ} (α : ℕ → ℝ) (hpos : ∀ s, 0 < α s)
    (hlt : ∀ s, α s < 1) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k))) {t : ℕ} (ht : 1 ≤ t) (i : Fin (2 * k))
    (hW : W_n i i ≠ 0) :
    InformationTheory.diffEntropy (forwardCoordLaw α W_n x₀ t i) =
      (((2⁻¹ * Real.log (W_n i i ^ 2 * (1 - cumAlpha α t)) +
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)) : ℝ) : EReal) := by
  have h1m : 0 < 1 - cumAlpha α t := one_sub_cumAlpha_pos α hpos hlt ht
  have hvpos : 0 < W_n i i ^ 2 * (1 - cumAlpha α t) :=
    mul_pos (sq_pos_of_ne_zero hW) h1m
  have hvne : (W_n i i ^ 2 * (1 - cumAlpha α t)).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr hvpos).ne'
  rw [forwardCoordLaw_def, InformationTheory.diffEntropy_gaussianReal _ hvne,
    Real.coe_toNNReal _ hvpos.le,
    show 2 * Real.pi * Real.exp 1 * (W_n i i ^ 2 * (1 - cumAlpha α t)) =
      (W_n i i ^ 2 * (1 - cumAlpha α t)) * (2 * Real.pi * Real.exp 1) by ring,
    Real.log_mul hvpos.ne' (by positivity), mul_add]

/-! ### Reparameterized reverse sample, reverse law, and assumptions -/

/-- Reparameterized one-step reverse diffusion sample `x_{t-1}` expressed in terms of standard
Gaussian noise `\epsilon`, source `x_0`, and noise gain matrix `W_n`. -/
def reverseSampleReparam {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (ε : EuclideanSpace ℝ (Fin (2 * k))) : EuclideanSpace ℝ (Fin (2 * k)) :=
  Real.sqrt (cumAlpha α (t - 1)) • x₀ + betaCoeff α t • W_n.toEuclideanLin ε -
    betaCoeff α t • W_n.toEuclideanLin
      (epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
        Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t) +
    gammaCoeff α (t - 1) • W_n.toEuclideanLin
      (epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
        Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t)

/-- Unfolding formula for `reverseSampleReparam`. -/
theorem reverseSampleReparam_def {k : ℕ} (α : ℕ → ℝ)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (ε : EuclideanSpace ℝ (Fin (2 * k))) :
    reverseSampleReparam α W_n x₀ epsTheta t ε =
      Real.sqrt (cumAlpha α (t - 1)) • x₀ + betaCoeff α t • W_n.toEuclideanLin ε -
        betaCoeff α t • W_n.toEuclideanLin
          (epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
            Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t) +
        gammaCoeff α (t - 1) • W_n.toEuclideanLin
          (epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
            Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t) :=
  rfl

/-- Coordinate evaluation of `reverseSampleReparam`. -/
@[simp]
theorem reverseSampleReparam_apply {k : ℕ} (α : ℕ → ℝ)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (ε : EuclideanSpace ℝ (Fin (2 * k))) (i : Fin (2 * k)) :
    reverseSampleReparam α W_n x₀ epsTheta t ε i =
      Real.sqrt (cumAlpha α (t - 1)) * x₀ i +
        betaCoeff α t * (W_n.toEuclideanLin ε i) -
        betaCoeff α t * (W_n.toEuclideanLin
          (epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
            Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t) i) +
        gammaCoeff α (t - 1) * (W_n.toEuclideanLin
          (epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
            Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t) i) := by
  simp [reverseSampleReparam_def]

/-- Induced marginal law of the `i`-th coordinate of `reverseSampleReparam` under the standard
multivariate Gaussian noise distribution. -/
def reverseCoordLaw {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (i : Fin (2 * k)) : Measure ℝ :=
  (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))).map
    (fun ε ↦ reverseSampleReparam α W_n x₀ epsTheta t ε i)

/-- Unfolding formula for `reverseCoordLaw`. -/
theorem reverseCoordLaw_def {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (i : Fin (2 * k)) :
    reverseCoordLaw α W_n x₀ epsTheta t i =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))).map
        (fun ε ↦ reverseSampleReparam α W_n x₀ epsTheta t ε i) :=
  rfl

/-- Element-wise noise prediction mean-squared error bound:
`\mathbb{E}[(\epsilon_i - \epsilon_{\theta,i}(\sqrt{\bar{\alpha}_t} x_0 +`
`\sqrt{1 - \bar{\alpha}_t} W_n \epsilon))^2] \le \tau`. -/
def HasCoordLossBound {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (i : Fin (2 * k)) (τ : ℝ) : Prop :=
  (∫ ε : EuclideanSpace ℝ (Fin (2 * k)),
    (ε i - epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
      Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i) ^ 2
    ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) ≤ τ

/-- Unfolding formula for `HasCoordLossBound`. -/
theorem hasCoordLossBound_def {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (i : Fin (2 * k)) (τ : ℝ) :
    HasCoordLossBound α W_n x₀ epsTheta t i τ =
      ((∫ ε : EuclideanSpace ℝ (Fin (2 * k)),
        (ε i - epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
          Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i) ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) ≤ τ) :=
  rfl

/-- Characterization of `HasCoordLossBound`. -/
theorem hasCoordLossBound_iff {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (i : Fin (2 * k)) (τ : ℝ) :
    HasCoordLossBound α W_n x₀ epsTheta t i τ ↔
      (∫ ε : EuclideanSpace ℝ (Fin (2 * k)),
        (ε i - epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
          Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i) ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) ≤ τ :=
  Iff.rfl

/-- Zero-mean noise prediction assumption:
`\mathbb{E}[\epsilon_{\theta,i}(\sqrt{\bar{\alpha}_t} x_0 +`
`\sqrt{1 - \bar{\alpha}_t} W_n \epsilon)] = 0`. -/
def HasZeroMeanNoisePred {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (i : Fin (2 * k)) : Prop :=
  (∫ ε : EuclideanSpace ℝ (Fin (2 * k)),
    epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
      Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i
    ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) = 0

/-- Unfolding formula for `HasZeroMeanNoisePred`. -/
theorem hasZeroMeanNoisePred_def {k : ℕ} (α : ℕ → ℝ)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (i : Fin (2 * k)) :
    HasZeroMeanNoisePred α W_n x₀ epsTheta t i =
      ((∫ ε : EuclideanSpace ℝ (Fin (2 * k)),
        epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
          Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) = 0) :=
  rfl

/-- Characterization of `HasZeroMeanNoisePred`. -/
theorem hasZeroMeanNoisePred_iff {k : ℕ} (α : ℕ → ℝ)
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (i : Fin (2 * k)) :
    HasZeroMeanNoisePred α W_n x₀ epsTheta t i ↔
      (∫ ε : EuclideanSpace ℝ (Fin (2 * k)),
        epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
          Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) = 0 :=
  Iff.rfl

/-! ### Cross-correlation, variance bound, and maximum-entropy upper bound -/

private theorem coord_eq_inner_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (ε : EuclideanSpace ℝ ι) :
    ε i = ⟪EuclideanSpace.single i (1 : ℝ), ε⟫ := by
  rw [EuclideanSpace.inner_single_left]
  simp

private theorem memLp_coord_stdGaussian {ι : Type*} [Fintype ι] (i : ι) :
    MeasureTheory.MemLp (fun ε : EuclideanSpace ℝ ι ↦ ε i) 2
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  simpa only [coord_eq_inner_single i] using
    TauCeti.Probability.memLp_inner_stdGaussian (EuclideanSpace.single i (1 : ℝ)) 2 (by simp)

private theorem integral_coord_stdGaussian {ι : Type*} [Fintype ι] (i : ι) :
    (∫ ε : EuclideanSpace ℝ ι, ε i ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  classical
  have hstd : ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι) =
      ProbabilityTheory.multivariateGaussian 0 (1 : Matrix ι ι ℝ) := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
    simp
  have hmap : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map
      (fun ε : EuclideanSpace ℝ ι ↦ ε i) = ProbabilityTheory.gaussianReal 0 1 := by
    rw [show (fun ε : EuclideanSpace ℝ ι ↦ ε i) =
        fun ε ↦ ⟪EuclideanSpace.single i (1 : ℝ), ε⟫ from
        funext fun ε ↦ coord_eq_inner_single i ε,
      hstd, TauCeti.Probability.map_inner_multivariateGaussian 0
        (EuclideanSpace.single i (1 : ℝ)) Matrix.PosSemidef.one]
    simp
  have hint_map : (∫ x : ℝ, x ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map
      (fun ε : EuclideanSpace ℝ ι ↦ ε i)) =
      ∫ ε : EuclideanSpace ℝ ι, ε i ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι) :=
    integral_map (by fun_prop) (by fun_prop)
  rw [← hint_map, hmap, integral_id_gaussianReal]

private theorem integral_coord_sq_stdGaussian {ι : Type*} [Fintype ι] (i : ι) :
    (∫ ε : EuclideanSpace ℝ ι, (ε i) ^ 2
      ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)) = 1 := by
  classical
  have h := TauCeti.Probability.integral_sq_inner_stdGaussian (EuclideanSpace.single i (1 : ℝ))
  have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  simpa [coord_eq_inner_single i, hnorm] using h

private theorem toEuclideanLin_diagonal_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (v : EuclideanSpace ℝ ι) (i : ι) :
    (Matrix.diagonal d).toEuclideanLin v i = d i * v i := by
  change Matrix.mulVec (Matrix.diagonal d) v.ofLp i = d i * v i
  rw [Matrix.mulVec_diagonal]

/-- Cross-correlation lower bound derived from the coordinate mean-squared error bound:
`1 - \tau + \mathbb{E}[\mathrm{pred}^2] \le 2 \mathbb{E}[\epsilon_i \, \mathrm{pred}]`. -/
theorem cross_correlation_lower_bound {k : ℕ} (i : Fin (2 * k))
    (pred : EuclideanSpace ℝ (Fin (2 * k)) → ℝ) (τ : ℝ)
    (hpred : MeasureTheory.MemLp pred 2
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))))
    (hbound : (∫ ε : EuclideanSpace ℝ (Fin (2 * k)), (ε i - pred ε) ^ 2
      ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) ≤ τ) :
    1 - τ + (∫ ε : EuclideanSpace ℝ (Fin (2 * k)), (pred ε) ^ 2
      ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) ≤
      2 * (∫ ε : EuclideanSpace ℝ (Fin (2 * k)), ε i * pred ε
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) := by
  let P₀ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))
  have hcoord : MeasureTheory.MemLp (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦ ε i) 2 P₀ :=
    memLp_coord_stdGaussian i
  have hi_sq : Integrable (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦ (ε i) ^ 2) P₀ :=
    hcoord.integrable_sq
  have hp_sq : Integrable (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦ (pred ε) ^ 2) P₀ :=
    hpred.integrable_sq
  have hip : Integrable (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦ ε i * pred ε) P₀ :=
    hcoord.integrable_mul hpred
  have hexpand : (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦ (ε i - pred ε) ^ 2) =
      fun ε ↦ ((ε i) ^ 2 - 2 * (ε i * pred ε)) + (pred ε) ^ 2 :=
    funext fun ε ↦ by ring
  rw [hexpand, integral_add (by exact hi_sq.sub (hip.const_mul 2)) hp_sq,
    integral_sub hi_sq (by exact hip.const_mul 2), integral_const_mul,
    integral_coord_sq_stdGaussian i] at hbound
  linarith

private theorem reverse_coord_memLp_and_variance {k : ℕ} (α : ℕ → ℝ)
    {d : Fin (2 * k) → ℝ} (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (hW : W_n = Matrix.diagonal d) (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (i : Fin (2 * k))
    (hmem : MeasureTheory.MemLp
      (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦
        epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
          Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i)
      2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))))
    (hmean : HasZeroMeanNoisePred α W_n x₀ epsTheta t i) :
    IsProbabilityMeasure (reverseCoordLaw α W_n x₀ epsTheta t i) ∧
      MeasureTheory.MemLp id 2 (reverseCoordLaw α W_n x₀ epsTheta t i) ∧
      ProbabilityTheory.variance id (reverseCoordLaw α W_n x₀ epsTheta t i) =
        d i ^ 2 * (betaCoeff α t ^ 2 +
          (betaCoeff α t - gammaCoeff α (t - 1)) ^ 2 *
            (∫ ε : EuclideanSpace ℝ (Fin (2 * k)),
              (epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
                Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i) ^ 2
              ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) -
          betaCoeff α t * (betaCoeff α t - gammaCoeff α (t - 1)) *
            (2 * (∫ ε : EuclideanSpace ℝ (Fin (2 * k)),
              ε i * epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
                Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i
              ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))))) := by
  subst hW
  let P₀ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))
  let pred : EuclideanSpace ℝ (Fin (2 * k)) → ℝ := fun ε ↦
    epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
      Real.sqrt (1 - cumAlpha α t) • (Matrix.diagonal d).toEuclideanLin ε) t i
  let a : ℝ := Real.sqrt (cumAlpha α (t - 1)) * x₀ i
  let b : ℝ := betaCoeff α t * d i
  let c : ℝ := (betaCoeff α t - gammaCoeff α (t - 1)) * d i
  let f : EuclideanSpace ℝ (Fin (2 * k)) → ℝ :=
    fun ε ↦ reverseSampleReparam α (Matrix.diagonal d) x₀ epsTheta t ε i
  have hf_eq : f = fun ε ↦ (a + b * ε i) - c * pred ε := by
    ext ε
    simp only [f, reverseSampleReparam_apply, toEuclideanLin_diagonal_apply, a, b, c, pred]
    ring
  have hcoord : MeasureTheory.MemLp (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦ ε i) 2 P₀ :=
    memLp_coord_stdGaussian i
  have hf_mem : MeasureTheory.MemLp f 2 P₀ := by
    rw [hf_eq]
    exact ((memLp_const a).add (hcoord.const_mul b)).sub (hmem.const_mul c)
  have hf_aem : AEMeasurable f P₀ := hf_mem.aestronglyMeasurable.aemeasurable
  have hprob : IsProbabilityMeasure (P₀.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf_aem).mpr inferInstance
  have hmap_mem : MeasureTheory.MemLp id 2 (P₀.map f) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hf_aem).mpr hf_mem
  have hint_f : (∫ ε, f ε ∂P₀) = a := by
    rw [hf_eq,
      integral_sub (by exact (integrable_const a).add ((hcoord.integrable one_le_two).const_mul b))
        (by exact (hmem.integrable one_le_two).const_mul c),
      integral_add (integrable_const a) (by exact (hcoord.integrable one_le_two).const_mul b),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_coord_stdGaussian i,
      mul_zero, add_zero, integral_const_mul, (hasZeroMeanNoisePred_iff _ _ _ _ _ _).mp hmean,
      mul_zero, sub_zero]
  have hvar_map : ProbabilityTheory.variance id (P₀.map f) = ProbabilityTheory.variance f P₀ :=
    ProbabilityTheory.variance_map aemeasurable_id hf_aem
  have hi_sq : Integrable (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦ (ε i) ^ 2) P₀ :=
    hcoord.integrable_sq
  have hp_sq : Integrable (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦ (pred ε) ^ 2) P₀ :=
    hmem.integrable_sq
  have hip : Integrable (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦ ε i * pred ε) P₀ :=
    hcoord.integrable_mul hmem
  have hvar_f : ProbabilityTheory.variance f P₀ =
      b ^ 2 * (∫ ε, (ε i) ^ 2 ∂P₀) + c ^ 2 * (∫ ε, (pred ε) ^ 2 ∂P₀) -
        2 * b * c * (∫ ε, ε i * pred ε ∂P₀) := by
    rw [ProbabilityTheory.variance_eq_integral hf_aem, hint_f]
    have hsub_sq : (fun ε ↦ (f ε - a) ^ 2) =
        fun ε ↦ (b ^ 2 * (ε i) ^ 2 + c ^ 2 * (pred ε) ^ 2) - 2 * b * c * (ε i * pred ε) := by
      ext ε
      rw [hf_eq]
      ring
    rw [hsub_sq,
      integral_sub (by exact (hi_sq.const_mul (b ^ 2)).add (hp_sq.const_mul (c ^ 2)))
        (by exact hip.const_mul (2 * b * c)),
      integral_add (by exact hi_sq.const_mul (b ^ 2)) (by exact hp_sq.const_mul (c ^ 2)),
      integral_const_mul, integral_const_mul, integral_const_mul]
  refine ⟨hprob, hmap_mem, ?_⟩
  rw [reverseCoordLaw_def]
  change ProbabilityTheory.variance id (P₀.map f) = _
  rw [hvar_map, hvar_f, integral_coord_sq_stdGaussian i]
  dsimp only [b, c, pred, P₀]
  ring

/-- Upper bound on the variance of the `i`-th coordinate of the reparameterized reverse sample
`x_{t-1}` under the element-wise loss bound and zero-mean assumptions. -/
def reverseVarBound {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (i : Fin (2 * k)) (τ : ℝ) : ℝ :=
  W_n i i ^ 2 *
    ((gammaCoeff α (t - 1) ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)) *
      (∫ ε : EuclideanSpace ℝ (Fin (2 * k)),
        (epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
          Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i) ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) +
    betaCoeff α t * gammaCoeff α (t - 1) +
    (betaCoeff α t ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)) * τ)

/-- Unfolding formula for `reverseVarBound`. -/
theorem reverseVarBound_def {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (i : Fin (2 * k)) (τ : ℝ) :
    reverseVarBound α W_n x₀ epsTheta t i τ =
      W_n i i ^ 2 *
        ((gammaCoeff α (t - 1) ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)) *
          (∫ ε : EuclideanSpace ℝ (Fin (2 * k)),
            (epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
              Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i) ^ 2
            ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) +
        betaCoeff α t * gammaCoeff α (t - 1) +
        (betaCoeff α t ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)) * τ) :=
  rfl

/-- Coordinate variance upper bound for the reparameterized reverse diffusion sample `x_{t-1}`
at step `t ≥ 1`. -/
theorem reverse_coord_variance_bound {k : ℕ} (α : ℕ → ℝ) (hpos : ∀ s, 0 < α s)
    (hlt : ∀ s, α s < 1) {d : Fin (2 * k) → ℝ}
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (hW : W_n = Matrix.diagonal d)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    {t : ℕ} (ht : 1 ≤ t) (i : Fin (2 * k)) (τ : ℝ)
    (hmem : MeasureTheory.MemLp
      (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦
        epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
          Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i)
      2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))))
    (hloss : HasCoordLossBound α W_n x₀ epsTheta t i τ)
    (hmean : HasZeroMeanNoisePred α W_n x₀ epsTheta t i) :
    ProbabilityTheory.variance id (reverseCoordLaw α W_n x₀ epsTheta t i) ≤
      W_n i i ^ 2 *
        ((gammaCoeff α (t - 1) ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)) *
          (∫ ε : EuclideanSpace ℝ (Fin (2 * k)),
            (epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
              Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i) ^ 2
            ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) +
        betaCoeff α t * gammaCoeff α (t - 1) +
        (betaCoeff α t ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)) * τ) := by
  obtain ⟨_, _, hvar⟩ := reverse_coord_memLp_and_variance α W_n hW x₀ epsTheta t i hmem hmean
  let pred : EuclideanSpace ℝ (Fin (2 * k)) → ℝ := fun ε ↦
    epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
      Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i
  have hcross :=
    cross_correlation_lower_bound i pred τ hmem ((hasCoordLossBound_iff _ _ _ _ _ _ _).mp hloss)
  have hcoeff_nonneg : 0 ≤ betaCoeff α t * (betaCoeff α t - gammaCoeff α (t - 1)) :=
    mul_nonneg (betaCoeff_pos α hpos hlt ht).le
      (sub_nonneg.mpr (gammaCoeff_lt_betaCoeff α hpos hlt ht).le)
  have hmul_le := mul_le_mul_of_nonneg_left hcross hcoeff_nonneg
  have hW_diag : W_n i i = d i := by rw [hW, Matrix.diagonal_apply_eq]
  rw [hvar, hW_diag]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (d i))
  dsimp only [pred] at hmul_le
  linarith

/-- Gaussian maximum-entropy upper bound `u_\tau(t, \mathbf{h})` on the differential entropy
of the `i`-th coordinate of the reverse diffusion sample `x_{t-1}`. -/
def entropyUpperBound {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (i : Fin (2 * k)) (τ : ℝ) : EReal :=
  (((2⁻¹ * Real.log (reverseVarBound α W_n x₀ epsTheta t i τ) +
    2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)) : ℝ) : EReal)

/-- Unfolding formula for `entropyUpperBound`. -/
theorem entropyUpperBound_def {k : ℕ} (α : ℕ → ℝ) (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (t : ℕ) (i : Fin (2 * k)) (τ : ℝ) :
    entropyUpperBound α W_n x₀ epsTheta t i τ =
      (((2⁻¹ * Real.log (reverseVarBound α W_n x₀ epsTheta t i τ) +
        2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)) : ℝ) : EReal) :=
  rfl

/-- Gaussian maximum-entropy upper bound on the differential entropy of `reverseCoordLaw` when
the coordinate variance bound is strictly positive. -/
theorem reverse_coord_diffEntropy_le_upperBound {k : ℕ} (α : ℕ → ℝ) (hpos : ∀ s, 0 < α s)
    (hlt : ∀ s, α s < 1) {d : Fin (2 * k) → ℝ}
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (hW : W_n = Matrix.diagonal d)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    {t : ℕ} (ht : 1 ≤ t) (i : Fin (2 * k)) (τ : ℝ)
    (hmem : MeasureTheory.MemLp
      (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦
        epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
          Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i)
      2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))))
    (hloss : HasCoordLossBound α W_n x₀ epsTheta t i τ)
    (hmean : HasZeroMeanNoisePred α W_n x₀ epsTheta t i)
    (hvpos : 0 < reverseVarBound α W_n x₀ epsTheta t i τ) :
    InformationTheory.diffEntropy (reverseCoordLaw α W_n x₀ epsTheta t i) ≤
      entropyUpperBound α W_n x₀ epsTheta t i τ := by
  obtain ⟨hprob, hmap_mem, _⟩ :=
    reverse_coord_memLp_and_variance α W_n hW x₀ epsTheta t i hmem hmean
  have hvar_le : ProbabilityTheory.variance id (reverseCoordLaw α W_n x₀ epsTheta t i) ≤
      reverseVarBound α W_n x₀ epsTheta t i τ := by
    rw [reverseVarBound_def]
    exact reverse_coord_variance_bound α hpos hlt W_n hW x₀ epsTheta ht i τ hmem hloss hmean
  have hle := InformationTheory.diffEntropy_le_of_variance_le hmap_mem hvpos hvar_le
  rw [show 2 * Real.pi * Real.exp 1 * reverseVarBound α W_n x₀ epsTheta t i τ =
      reverseVarBound α W_n x₀ epsTheta t i τ * (2 * Real.pi * Real.exp 1) by ring,
    Real.log_mul hvpos.ne' (by positivity), mul_add] at hle
  rw [entropyUpperBound_def]
  exact hle

/-- Degenerate zero-variance case: when the reverse coordinate variance bound vanishes, the
differential entropy of `reverseCoordLaw` equals `⊥`. -/
theorem reverse_coord_diffEntropy_eq_bot {k : ℕ} (α : ℕ → ℝ) (hpos : ∀ s, 0 < α s)
    (hlt : ∀ s, α s < 1) {d : Fin (2 * k) → ℝ}
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (hW : W_n = Matrix.diagonal d)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    {t : ℕ} (ht : 1 ≤ t) (i : Fin (2 * k)) (τ : ℝ)
    (hmem : MeasureTheory.MemLp
      (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦
        epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
          Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i)
      2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))))
    (hloss : HasCoordLossBound α W_n x₀ epsTheta t i τ)
    (hmean : HasZeroMeanNoisePred α W_n x₀ epsTheta t i)
    (hvzero : reverseVarBound α W_n x₀ epsTheta t i τ = 0) :
    InformationTheory.diffEntropy (reverseCoordLaw α W_n x₀ epsTheta t i) = ⊥ := by
  obtain ⟨hprob, hmap_mem, _⟩ :=
    reverse_coord_memLp_and_variance α W_n hW x₀ epsTheta t i hmem hmean
  have hvar_le : ProbabilityTheory.variance id (reverseCoordLaw α W_n x₀ epsTheta t i) ≤ 0 := by
    rw [← hvzero, reverseVarBound_def]
    exact reverse_coord_variance_bound α hpos hlt W_n hW x₀ epsTheta ht i τ hmem hloss hmean
  have hvar_eq : ProbabilityTheory.variance id (reverseCoordLaw α W_n x₀ epsTheta t i) = 0 :=
    le_antisymm hvar_le (variance_nonneg id _)
  exact InformationTheory.diffEntropy_of_variance_id_eq_zero hmap_mem hvar_eq

private theorem reverse_coord_diffEntropy_le_forward_of_varBound_le {k : ℕ} (α : ℕ → ℝ)
    (hpos : ∀ s, 0 < α s) (hlt : ∀ s, α s < 1) {d : Fin (2 * k) → ℝ}
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (hW : W_n = Matrix.diagonal d)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    {t : ℕ} (ht : 1 ≤ t) (i : Fin (2 * k)) (hd : d i ≠ 0) (τ : ℝ)
    (hmem : MeasureTheory.MemLp
      (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦
        epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
          Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i)
      2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))))
    (hloss : HasCoordLossBound α W_n x₀ epsTheta t i τ)
    (hmean : HasZeroMeanNoisePred α W_n x₀ epsTheta t i)
    (hv_le : reverseVarBound α W_n x₀ epsTheta t i τ ≤ W_n i i ^ 2 * (1 - cumAlpha α t)) :
    InformationTheory.diffEntropy (reverseCoordLaw α W_n x₀ epsTheta t i) ≤
      InformationTheory.diffEntropy (forwardCoordLaw α W_n x₀ t i) := by
  have hv_nonneg : 0 ≤ reverseVarBound α W_n x₀ epsTheta t i τ := by
    refine le_trans (variance_nonneg id (reverseCoordLaw α W_n x₀ epsTheta t i)) ?_
    rw [reverseVarBound_def]
    exact reverse_coord_variance_bound α hpos hlt W_n hW x₀ epsTheta ht i τ hmem hloss hmean
  rcases hv_nonneg.eq_or_lt with hv0 | hvpos
  · rw [reverse_coord_diffEntropy_eq_bot α hpos hlt W_n hW x₀ epsTheta ht i τ hmem hloss hmean
      hv0.symm]
    exact bot_le
  · have hW_ne : W_n i i ≠ 0 := by rw [hW, Matrix.diagonal_apply_eq]; exact hd
    have hrev :=
      reverse_coord_diffEntropy_le_upperBound α hpos hlt W_n hW x₀ epsTheta ht i τ hmem hloss hmean
        hvpos
    have hfwd := forward_coord_diffEntropy α hpos hlt W_n x₀ ht i hW_ne
    refine hrev.trans ?_
    rw [entropyUpperBound_def, hfwd, EReal.coe_le_coe_iff]
    gcongr

/-! ### Conditional entropy reduction theorem and boundary analysis at `t = 1` -/

/-- Second-moment threshold `f_\tau(t)` on the predicted noise coordinate ensuring reduction of
the conditional differential entropy at sampling step `t ≥ 2`. -/
def entropyThreshold (α : ℕ → ℝ) (t : ℕ) (τ : ℝ) : ℝ :=
  (1 - cumAlpha α t - betaCoeff α t * gammaCoeff α (t - 1)) /
      (gammaCoeff α (t - 1) ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)) -
    ((betaCoeff α t ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)) /
      (gammaCoeff α (t - 1) ^ 2 - betaCoeff α t * gammaCoeff α (t - 1))) * τ

/-- Unfolding formula for `entropyThreshold`. -/
theorem entropyThreshold_def (α : ℕ → ℝ) (t : ℕ) (τ : ℝ) :
    entropyThreshold α t τ =
      (1 - cumAlpha α t - betaCoeff α t * gammaCoeff α (t - 1)) /
          (gammaCoeff α (t - 1) ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)) -
        ((betaCoeff α t ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)) /
          (gammaCoeff α (t - 1) ^ 2 - betaCoeff α t * gammaCoeff α (t - 1))) * τ :=
  rfl

/-- At `t = 1`, `entropyThreshold α 1 τ` collapses to `0` because `gammaCoeff α 0 = 0`. -/
@[simp]
theorem entropyThreshold_one (α : ℕ → ℝ) (τ : ℝ) : entropyThreshold α 1 τ = 0 := by
  simp [entropyThreshold_def]

/-- Sufficient condition for conditional differential entropy reduction along a reverse diffusion
step for all `t ≥ 2`: if the predicted noise second moment is at least `entropyThreshold α t τ`,
then `h(x_{t-1,i} | x_0, h) ≤ h(x_{t,i} | x_0, h)`. -/
theorem conditional_entropy_reduction_of_ge_two {k : ℕ} (α : ℕ → ℝ) (hpos : ∀ s, 0 < α s)
    (hlt : ∀ s, α s < 1) {d : Fin (2 * k) → ℝ}
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (hW : W_n = Matrix.diagonal d)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    {t : ℕ} (ht : 2 ≤ t) (i : Fin (2 * k)) (hd : d i ≠ 0) {τ : ℝ}
    (hmem : MeasureTheory.MemLp
      (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦
        epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
          Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i)
      2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))))
    (hloss : HasCoordLossBound α W_n x₀ epsTheta t i τ)
    (hmean : HasZeroMeanNoisePred α W_n x₀ epsTheta t i)
    (hthresh : (∫ ε : EuclideanSpace ℝ (Fin (2 * k)),
      (epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
        Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i) ^ 2
      ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))) ≥
      entropyThreshold α t τ) :
    InformationTheory.diffEntropy (reverseCoordLaw α W_n x₀ epsTheta t i) ≤
      InformationTheory.diffEntropy (forwardCoordLaw α W_n x₀ t i) := by
  let D : ℝ := gammaCoeff α (t - 1) ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)
  have hDneg : D < 0 := gamma_sq_sub_beta_mul_gamma_neg α hpos hlt ht
  have hDne : D ≠ 0 := hDneg.ne
  let predSq : ℝ := ∫ ε : EuclideanSpace ℝ (Fin (2 * k)),
    (epsTheta (Real.sqrt (cumAlpha α t) • x₀ +
      Real.sqrt (1 - cumAlpha α t) • W_n.toEuclideanLin ε) t i) ^ 2
    ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))
  have hmul : D * predSq ≤ D * entropyThreshold α t τ :=
    mul_le_mul_of_nonpos_left hthresh hDneg.le
  have hD_rhs : D * entropyThreshold α t τ =
      (1 - cumAlpha α t - betaCoeff α t * gammaCoeff α (t - 1)) -
        (betaCoeff α t ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)) * τ := by
    rw [entropyThreshold_def]
    change D * ((1 - cumAlpha α t - betaCoeff α t * gammaCoeff α (t - 1)) / D -
      ((betaCoeff α t ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)) / D) * τ) = _
    field_simp [hDne]
  have hv_le : reverseVarBound α W_n x₀ epsTheta t i τ ≤ W_n i i ^ 2 * (1 - cumAlpha α t) := by
    rw [reverseVarBound_def]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    change D * predSq + betaCoeff α t * gammaCoeff α (t - 1) +
      (betaCoeff α t ^ 2 - betaCoeff α t * gammaCoeff α (t - 1)) * τ ≤ 1 - cumAlpha α t
    linarith
  exact reverse_coord_diffEntropy_le_forward_of_varBound_le α hpos hlt W_n hW x₀ epsTheta
    (by omega) i hd τ hmem hloss hmean hv_le

/-- Sharp boundary condition at `t = 1`: conditional differential entropy reduction holds at
step `t = 1` whenever the coordinate loss bound satisfies `τ ≤ α 1`. -/
theorem conditional_entropy_reduction_at_one_of_tau_le {k : ℕ} (α : ℕ → ℝ)
    (hpos : ∀ s, 0 < α s) (hlt : ∀ s, α s < 1) {d : Fin (2 * k) → ℝ}
    (W_n : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (hW : W_n = Matrix.diagonal d)
    (x₀ : EuclideanSpace ℝ (Fin (2 * k)))
    (epsTheta : EuclideanSpace ℝ (Fin (2 * k)) → ℕ → EuclideanSpace ℝ (Fin (2 * k)))
    (i : Fin (2 * k)) (hd : d i ≠ 0) {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ α 1)
    (hmem : MeasureTheory.MemLp
      (fun ε : EuclideanSpace ℝ (Fin (2 * k)) ↦
        epsTheta (Real.sqrt (cumAlpha α 1) • x₀ +
          Real.sqrt (1 - cumAlpha α 1) • W_n.toEuclideanLin ε) 1 i)
      2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin (2 * k)))))
    (hloss : HasCoordLossBound α W_n x₀ epsTheta 1 i τ)
    (hmean : HasZeroMeanNoisePred α W_n x₀ epsTheta 1 i) :
    InformationTheory.diffEntropy (reverseCoordLaw α W_n x₀ epsTheta 1 i) ≤
      InformationTheory.diffEntropy (forwardCoordLaw α W_n x₀ 1 i) := by
  have h1m : 0 < 1 - α 1 := sub_pos.mpr (hlt 1)
  have hW_ne : W_n i i ≠ 0 := by rw [hW, Matrix.diagonal_apply_eq]; exact hd
  have hv_eq : reverseVarBound α W_n x₀ epsTheta 1 i τ =
      W_n i i ^ 2 * (((1 - α 1) / α 1) * τ) := by
    rw [reverseVarBound_def, Nat.sub_self, gammaCoeff_zero, cumAlpha_one,
      betaCoeff_one_sq α (hpos 1) (hlt 1)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      sub_self, zero_add, sub_zero]
  have hvpos : 0 < reverseVarBound α W_n x₀ epsTheta 1 i τ := by
    rw [hv_eq]
    exact mul_pos (sq_pos_of_ne_zero hW_ne) (mul_pos (div_pos h1m (hpos 1)) hτ_pos)
  have hv_le : reverseVarBound α W_n x₀ epsTheta 1 i τ ≤ W_n i i ^ 2 * (1 - cumAlpha α 1) := by
    rw [hv_eq, cumAlpha_one]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [div_mul_eq_mul_div, div_le_iff₀ (hpos 1)]
    exact mul_le_mul_of_nonneg_left hτ_le h1m.le
  have hrev :=
    reverse_coord_diffEntropy_le_upperBound α hpos hlt W_n hW x₀ epsTheta le_rfl i τ hmem hloss
      hmean hvpos
  have hfwd := forward_coord_diffEntropy α hpos hlt W_n x₀ le_rfl i hW_ne
  refine hrev.trans ?_
  rw [entropyUpperBound_def, hfwd, EReal.coe_le_coe_iff]
  gcongr

private theorem reverseCoordLaw_counterexample_eq :
    let h_c : Fin 1 → ℂ := fun _ ↦ (1 : ℂ)
    let σ : ℝ := 1
    let α : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let epsTheta : EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2))
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    reverseCoordLaw α (mmseNoiseMatrix h_c σ) x₀ epsTheta 1 0 =
      ProbabilityTheory.gaussianReal 0 ((1 / 9 : ℝ).toNNReal) := by
  intro h_c σ α epsTheta x₀
  let P₀ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))
  have hW0 : mmseNoiseMatrix h_c σ 0 0 = 1 / 3 := by
    rw [mmseNoiseMatrix_apply_lt h_c σ 0 (by decide)]
    norm_num [h_c, σ]
  have hbeta1 : betaCoeff α 1 = 1 := by
    rw [betaCoeff_def, cumAlpha_one]
    norm_num [α]
  have hsample : (fun ε : EuclideanSpace ℝ (Fin 2) ↦
      reverseSampleReparam α (mmseNoiseMatrix h_c σ) x₀ epsTheta 1 ε 0) =
      fun ε ↦ ⟪EuclideanSpace.single (0 : Fin 2) (1 / 3 : ℝ), ε⟫ := by
    ext ε
    rw [reverseSampleReparam_apply, mmseNoiseMatrix_def, toEuclideanLin_diagonal_apply]
    have hdiag0 : (channelModulusVec h_c 0 / ((channelModulusVec h_c 0) ^ 2 + 2 * σ ^ 2)) =
        1 / 3 := by
      simpa [mmseNoiseMatrix_def] using hW0
    simp only [epsTheta, map_zero, PiLp.zero_apply, mul_zero, sub_zero, add_zero, zero_add, x₀,
      hbeta1, hdiag0, one_mul, EuclideanSpace.inner_single_left]
    simp
  have hstd : P₀ = ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]
    simp [P₀]
  rw [reverseCoordLaw_def]
  change P₀.map (fun ε : EuclideanSpace ℝ (Fin 2) ↦
    reverseSampleReparam α (mmseNoiseMatrix h_c σ) x₀ epsTheta 1 ε 0) = _
  rw [hsample, hstd,
    TauCeti.Probability.map_inner_multivariateGaussian 0
      (EuclideanSpace.single (0 : Fin 2) (1 / 3 : ℝ)) Matrix.PosSemidef.one]
  congr 1
  · simp
  · congr 1
    simp
    norm_num

/-- Counterexample at the boundary step `t = 1`: when `τ > α 1` (`τ = 1`, `α_s = 1/2`), all
standing hypotheses and the threshold inequality hold at `t = 1`, yet the reverse coordinate
differential entropy strictly exceeds the forward coordinate differential entropy. -/
theorem theorem1_at_one_counterexample :
    let h_c : Fin 1 → ℂ := fun _ ↦ (1 : ℂ)
    let σ : ℝ := 1
    let α : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let τ : ℝ := (1 : ℝ)
    let epsTheta : EuclideanSpace ℝ (Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2))
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    (∀ s, 0 < α s ∧ α s < 1) ∧
      mmseNoiseMatrix h_c σ 0 0 ≠ 0 ∧
      0 < τ ∧
      MeasureTheory.MemLp
        (fun ε : EuclideanSpace ℝ (Fin 2) ↦
          epsTheta (Real.sqrt (cumAlpha α 1) • x₀ +
            Real.sqrt (1 - cumAlpha α 1) • (mmseNoiseMatrix h_c σ).toEuclideanLin ε) 1 0)
        2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) ∧
      HasCoordLossBound α (mmseNoiseMatrix h_c σ) x₀ epsTheta 1 0 τ ∧
      HasZeroMeanNoisePred α (mmseNoiseMatrix h_c σ) x₀ epsTheta 1 0 ∧
      (∫ ε : EuclideanSpace ℝ (Fin 2),
        (epsTheta (Real.sqrt (cumAlpha α 1) • x₀ +
          Real.sqrt (1 - cumAlpha α 1) • (mmseNoiseMatrix h_c σ).toEuclideanLin ε) 1 0) ^ 2
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) ≥
        entropyThreshold α 1 τ ∧
      InformationTheory.diffEntropy (forwardCoordLaw α (mmseNoiseMatrix h_c σ) x₀ 1 0) <
        InformationTheory.diffEntropy
          (reverseCoordLaw α (mmseNoiseMatrix h_c σ) x₀ epsTheta 1 0) := by
  intro h_c σ α τ epsTheta x₀
  have hα : ∀ s, 0 < α s ∧ α s < 1 := fun _ ↦ ⟨by norm_num [α], by norm_num [α]⟩
  have hW0 : mmseNoiseMatrix h_c σ 0 0 = 1 / 3 := by
    rw [mmseNoiseMatrix_apply_lt h_c σ 0 (by decide)]
    norm_num [h_c, σ]
  have hWne : mmseNoiseMatrix h_c σ 0 0 ≠ 0 := by rw [hW0]; norm_num
  have hτ : 0 < τ := by norm_num [τ]
  have hmem : MeasureTheory.MemLp
      (fun ε : EuclideanSpace ℝ (Fin 2) ↦
        epsTheta (Real.sqrt (cumAlpha α 1) • x₀ +
          Real.sqrt (1 - cumAlpha α 1) • (mmseNoiseMatrix h_c σ).toEuclideanLin ε) 1 0)
      2 (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
    simp [epsTheta]
  have hloss : HasCoordLossBound α (mmseNoiseMatrix h_c σ) x₀ epsTheta 1 0 τ := by
    rw [hasCoordLossBound_iff]
    simp only [epsTheta, PiLp.zero_apply, sub_zero, integral_coord_sq_stdGaussian]
    norm_num [τ]
  have hmean : HasZeroMeanNoisePred α (mmseNoiseMatrix h_c σ) x₀ epsTheta 1 0 := by
    rw [hasZeroMeanNoisePred_iff]
    simp [epsTheta]
  have hthresh : (∫ ε : EuclideanSpace ℝ (Fin 2),
      (epsTheta (Real.sqrt (cumAlpha α 1) • x₀ +
        Real.sqrt (1 - cumAlpha α 1) • (mmseNoiseMatrix h_c σ).toEuclideanLin ε) 1 0) ^ 2
      ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 2))) ≥
      entropyThreshold α 1 τ := by
    simp [epsTheta]
  refine ⟨hα, hWne, hτ, hmem, hloss, hmean, hthresh, ?_⟩
  have hfwd := forward_coord_diffEntropy α (fun s ↦ (hα s).1) (fun s ↦ (hα s).2)
    (mmseNoiseMatrix h_c σ) x₀ le_rfl 0 hWne
  have hfwd_val : mmseNoiseMatrix h_c σ 0 0 ^ 2 * (1 - cumAlpha α 1) = 1 / 18 := by
    rw [hW0, cumAlpha_one]
    norm_num [α]
  rw [hfwd_val] at hfwd
  have hrev_law : reverseCoordLaw α (mmseNoiseMatrix h_c σ) x₀ epsTheta 1 0 =
      ProbabilityTheory.gaussianReal 0 ((1 / 9 : ℝ).toNNReal) :=
    reverseCoordLaw_counterexample_eq
  have hrev_ne : (1 / 9 : ℝ).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (by norm_num)).ne'
  have hrev : InformationTheory.diffEntropy
      (reverseCoordLaw α (mmseNoiseMatrix h_c σ) x₀ epsTheta 1 0) =
      (((2⁻¹ * Real.log (1 / 9) + 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)) : ℝ) : EReal) := by
    rw [hrev_law, InformationTheory.diffEntropy_gaussianReal _ hrev_ne,
      Real.coe_toNNReal _ (by norm_num),
      show 2 * Real.pi * Real.exp 1 * (1 / 9 : ℝ) =
        (1 / 9 : ℝ) * (2 * Real.pi * Real.exp 1) by ring,
      Real.log_mul (by norm_num) (by positivity), mul_add]
  rw [hfwd, hrev, EReal.coe_lt_coe_iff]
  have hlog : Real.log (1 / 18) < Real.log (1 / 9) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end Papers.arxiv_2309_08895
