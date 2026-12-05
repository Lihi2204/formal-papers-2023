module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Gomez Llorente, I. Gomez-Ojeda, J.
   Plata, "Decoherence reduction via continuous dynamical decoupling: Analytical study of the
   role of the noise spectrum", arXiv:2311.08508, https://arxiv.org/abs/2311.08508, DOI:
   https://doi.org/10.1103/PhysRevA.108.052412. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08508.SpectralDephasing
public import TauCeti.Probability.Distributions.Cauchy.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.ExpNegAbs

/-!
# Ornstein–Uhlenbeck Noise, Purity Decay, and Stochastic Witness

This module formalizes Section II.B of Gomez Llorente, Gomez-Ojeda, and Plata,
*Decoherence reduction via continuous dynamical decoupling: Analytical study of the role of the
noise spectrum* (`arXiv:2311.08508`), together with a concrete bounded continuous-time stochastic
process on $\mathrm{Cauchy}(0, \alpha) \otimes \mathrm{Unif}(0, 2\pi)$ realizing the exact
stationary Ornstein–Uhlenbeck autocorrelation $\sigma^2 e^{-\alpha |\tau|}$.

## Main definitions

* `Papers.arxiv_2311_08508.ouAutocorr`, `ouSpectrum`, `ouPhaseVariance`: the stationary
  Ornstein–Uhlenbeck autocorrelation (Eq. (16)), Lorentzian spectral density (Eq. (17)), and
  closed-form integrated-phase variance (Eqs. (19)–(20)).
* `Papers.arxiv_2311_08508.ouDephasedDensityMatrix`, `purity`: exact Gaussian reduced density
  matrix (Eq. (21)) and quantum purity $\mathrm{Tr}(\rho^2)$.
* `Papers.arxiv_2311_08508.ouWitnessMeasure`, `ouCosineProcess`: a concrete non-degenerate
  zero-mean stationary stochastic process inhabiting all Ornstein–Uhlenbeck hypotheses.

## Main results

* Exact Wiener–Khinchin forward and inverse transforms relating `ouAutocorr` and `ouSpectrum`
  (reusing `TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs` and
  `TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc`).
* Exact closed-form evaluation of the Ornstein–Uhlenbeck integrated-phase variance
  `triangle_kernel_ouAutocorr` (Eq. (19)), spectrum rewrite (Eq. (20)), and all three consistency
  limits ($t \to 0^+$, $\alpha \to 0^+$, $t \to \infty$).
* Monotonicity (`purity_ouDephased_le`) and strict decay (`purity_ouDephased_lt`) of quantum
  purity under Ornstein–Uhlenbeck dephasing.
* Unconditional joint-hypothesis witness `ouCosineProcess_witness`.
-/

public section

noncomputable section

open Complex Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology
open scoped NNReal

namespace Papers.arxiv_2311_08508

/-! ### Section II.B: Ornstein–Uhlenbeck autocorrelation, Lorentzian spectrum, and phase variance -/

/-- Stationary Ornstein–Uhlenbeck autocorrelation function
$G(\tau) = \sigma^2 e^{-\alpha |\tau|}$ (Eq. `eq:OUautoCorrelation`, `main.tex:426`),
where $\sigma^2 = \mathrm{var}[\delta\omega_0]$ and $\alpha = \tau_c^{-1} > 0$. -/
def ouAutocorr (σSq α τ : ℝ) : ℝ :=
  σSq * Real.exp (-(α * |τ|))

/-- Continuity of `ouAutocorr σSq α`. -/
@[fun_prop] theorem continuous_ouAutocorr (σSq α : ℝ) : Continuous (ouAutocorr σSq α) := by
  unfold ouAutocorr; fun_prop

/-- Even symmetry of `ouAutocorr`. -/
theorem ouAutocorr_neg (σSq α τ : ℝ) : ouAutocorr σSq α (-τ) = ouAutocorr σSq α τ := by
  simp [ouAutocorr, abs_neg]

/-- Closed form of `ouAutocorr` for $\tau \ge 0$. -/
theorem ouAutocorr_of_nonneg (σSq α : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ouAutocorr σSq α τ = σSq * Real.exp (-(α * τ)) := by
  simp [ouAutocorr, abs_of_nonneg hτ]

/-- Nonnegativity of `ouAutocorr` for $\sigma^2 \ge 0$. -/
theorem ouAutocorr_nonneg {σSq : ℝ} (hσ : 0 ≤ σSq) (α τ : ℝ) : 0 ≤ ouAutocorr σSq α τ := by
  unfold ouAutocorr; positivity

/-- Strict positivity of `ouAutocorr` for $\sigma^2 > 0$. -/
theorem ouAutocorr_pos {σSq : ℝ} (hσ : 0 < σSq) (α τ : ℝ) : 0 < ouAutocorr σSq α τ := by
  unfold ouAutocorr; positivity

/-- Lorentzian spectral density of the stationary Ornstein–Uhlenbeck process,
$S(\omega) = \frac{\alpha \sigma^2}{\pi(\alpha^2 + \omega^2)}$
(Eq. `eq:SpectralDensity`, `main.tex:433`). -/
def ouSpectrum (σSq α ω : ℝ) : ℝ :=
  α * σSq / (Real.pi * (α ^ 2 + ω ^ 2))

/-- Explicit rational formula for `ouSpectrum`. -/
theorem ouSpectrum_eq_div (σSq α ω : ℝ) :
    ouSpectrum σSq α ω = α * σSq / (Real.pi * (α ^ 2 + ω ^ 2)) := by
  unfold ouSpectrum; rfl

/-- Nonnegativity of `ouSpectrum` for $\sigma^2 \ge 0$ and $\alpha \ge 0$. -/
theorem ouSpectrum_nonneg {σSq α : ℝ} (hσ : 0 ≤ σSq) (hα : 0 ≤ α) (ω : ℝ) :
    0 ≤ ouSpectrum σSq α ω := by
  unfold ouSpectrum; positivity

/-- The Lorentzian spectral density `ouSpectrum σSq α` is integrable on $\mathbb{R}$ for every
$\alpha > 0$. -/
theorem integrable_ouSpectrum (σSq : ℝ) {α : ℝ} (hα : 0 < α) :
    Integrable (ouSpectrum σSq α) := by
  let γ : ℝ≥0 := NNReal.mk α hα.le
  have hγ_coe : (γ : ℝ) = α := rfl
  have hpdf : ouSpectrum σSq α = fun ω => σSq * ProbabilityTheory.cauchyPDFReal 0 γ ω := by
    funext ω
    rw [ouSpectrum, ProbabilityTheory.cauchyPDFReal_def, sub_zero, hγ_coe]
    have hpos : 0 < α ^ 2 + ω ^ 2 := by positivity
    field_simp [Real.pi_ne_zero, hα.ne', hpos.ne']
    ring
  rw [hpdf]
  exact (ProbabilityTheory.integrable_cauchyPDFReal 0).const_mul σSq

/-- Exact Wiener–Khinchin forward transform of `ouAutocorr` (Eq. (10) $\to$ Eq. (17),
`main.tex:433`), reusing `TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs`. -/
theorem spectralDensityC_ouAutocorr (σSq : ℝ) {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    spectralDensityC (ouAutocorr σSq α) ω = (ouSpectrum σSq α ω : ℂ) := by
  rw [spectralDensityC_eq_integral]
  unfold ouAutocorr ouSpectrum
  have hrew :
      (∫ τ : ℝ, Complex.exp (-(Complex.I * (ω : ℂ) * (τ : ℂ))) *
        ((σSq * Real.exp (-(α * |τ|)) : ℝ) : ℂ)) =
        (σSq : ℂ) *
          ∫ τ : ℝ, Complex.exp (((-ω : ℝ) : ℂ) * (τ : ℂ) * Complex.I) *
            (Real.exp (-(α * |τ|)) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all volume fun τ => ?_)
    push_cast
    have hexp : -(Complex.I * (ω : ℂ) * (τ : ℂ)) = -(ω : ℂ) * (τ : ℂ) * Complex.I := by ring
    rw [hexp]; ring
  rw [hrew, TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs hα (-ω)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hden : ((α : ℂ) ^ 2 + (ω : ℂ) ^ 2) ≠ 0 := by
    have hpos : 0 < α ^ 2 + ω ^ 2 := by positivity
    have hne : ((α ^ 2 + ω ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    simpa using hne
  push_cast
  field_simp [hpi, hden]

/-- Real-valued spectral density of `ouAutocorr` equals `ouSpectrum`. -/
theorem spectralDensity_ouAutocorr (σSq : ℝ) {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    spectralDensity (ouAutocorr σSq α) ω = ouSpectrum σSq α ω := by
  rw [spectralDensity_eq_re, spectralDensityC_ouAutocorr σSq hα ω, Complex.ofReal_re]

/-- Exact Wiener–Khinchin inverse transform of the Lorentzian `ouSpectrum` recovers `ouAutocorr`
(reusing `TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc`). -/
theorem autocorrFromSpectrum_ouSpectrum (σSq : ℝ) {α : ℝ} (hα : 0 < α) (τ : ℝ) :
    autocorrFromSpectrum (ouSpectrum σSq α) τ = (ouAutocorr σSq α τ : ℂ) := by
  let γ : ℝ≥0 := NNReal.mk α hα.le
  have hγ_coe : (γ : ℝ) = α := rfl
  have hγ : γ ≠ 0 := by
    intro h; exact hα.ne' (congrArg NNReal.toReal h)
  have hpdf : ∀ ω : ℝ, ouSpectrum σSq α ω = σSq * ProbabilityTheory.cauchyPDFReal 0 γ ω := by
    intro ω
    rw [ouSpectrum, ProbabilityTheory.cauchyPDFReal_def, sub_zero, hγ_coe]
    have hpos : 0 < α ^ 2 + ω ^ 2 := by positivity
    field_simp [Real.pi_ne_zero, hα.ne', hpos.ne']
    ring
  rw [autocorrFromSpectrum_eq_integral, ouAutocorr]
  have hrew :
      (∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (ouSpectrum σSq α ω : ℂ)) =
        (σSq : ℂ) *
          ∫ ω : ℝ, Complex.exp ((τ : ℂ) * (ω : ℂ) * Complex.I) *
            (ProbabilityTheory.cauchyPDFReal 0 γ ω : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all volume fun ω => ?_)
    dsimp only
    rw [hpdf ω]
    have hexp : Complex.I * (ω : ℂ) * (τ : ℂ) = (τ : ℂ) * (ω : ℂ) * Complex.I := by ring
    rw [hexp]; push_cast; ring
  rw [hrew, TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc hγ τ]
  push_cast; rfl

/-- Exact closed-form Ornstein–Uhlenbeck integrated-phase variance
$\langle \zeta^2(t) \rangle = \frac{2\sigma^2}{\alpha^2}(\alpha t + e^{-\alpha t} - 1)$
(Eq. `eq:OU2`, `main.tex:453`). -/
def ouPhaseVariance (σSq α t : ℝ) : ℝ :=
  2 * σSq / α ^ 2 * (α * t + Real.exp (-(α * t)) - 1)

/-- Closed-form expression for `ouPhaseVariance`. -/
theorem ouPhaseVariance_eq_formula (σSq α t : ℝ) :
    ouPhaseVariance σSq α t = 2 * σSq / α ^ 2 * (α * t + Real.exp (-(α * t)) - 1) := by
  unfold ouPhaseVariance; rfl

/-- `ouPhaseVariance` is nonnegative for $\sigma^2 \ge 0$, $\alpha > 0$,
and all $t \in \mathbb{R}$. -/
theorem ouPhaseVariance_nonneg {σSq α : ℝ} (hσ : 0 ≤ σSq) (hα : 0 < α) (t : ℝ) :
    0 ≤ ouPhaseVariance σSq α t := by
  unfold ouPhaseVariance
  have hexp : 1 - α * t ≤ Real.exp (-(α * t)) := by
    linarith [Real.add_one_le_exp (-(α * t))]
  have hbr : 0 ≤ α * t + Real.exp (-(α * t)) - 1 := by linarith
  positivity

/-- `ouPhaseVariance` is strictly positive for $\sigma^2 > 0$, $\alpha > 0$, $t > 0$. -/
theorem ouPhaseVariance_pos {σSq α t : ℝ} (hσ : 0 < σSq) (hα : 0 < α) (ht : 0 < t) :
    0 < ouPhaseVariance σSq α t := by
  unfold ouPhaseVariance
  have hneg : -(α * t) ≠ 0 := neg_ne_zero.mpr (mul_pos hα ht).ne'
  have hexp : 1 - α * t < Real.exp (-(α * t)) := by
    linarith [Real.add_one_lt_exp hneg]
  have hbr : 0 < α * t + Real.exp (-(α * t)) - 1 := by linarith
  positivity

/-- **Eq. (`eq:OU2`, `main.tex:453`)**: exact evaluation of the Ornstein–Uhlenbeck integrated-phase
variance integral $\int_{-t}^t (t - |\tau|) \sigma^2 e^{-\alpha|\tau|}\,d\tau =
\frac{2\sigma^2}{\alpha^2}(\alpha t + e^{-\alpha t} - 1)$ for $\alpha > 0$ and $t \ge 0$. -/
theorem triangle_kernel_ouAutocorr (σSq : ℝ) {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    (∫ τ in (-t)..t, (t - |τ|) * ouAutocorr σSq α τ) = ouPhaseVariance σSq α t := by
  have hcont : Continuous (fun τ : ℝ => (t - |τ|) * ouAutocorr σSq α τ) := by
    unfold ouAutocorr; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-t) 0) (hcont.intervalIntegrable 0 t)]
  have hneg : (∫ τ in (-t)..(0 : ℝ), (t - |τ|) * ouAutocorr σSq α τ) =
      ∫ τ in (0 : ℝ)..t, (t - |τ|) * ouAutocorr σSq α τ := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun τ : ℝ => (t - |τ|) * ouAutocorr σSq α τ) (a := 0) (b := t)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp [ouAutocorr, abs_neg]
  rw [hneg, ← two_mul]
  have hpos : (∫ τ in (0 : ℝ)..t, (t - |τ|) * ouAutocorr σSq α τ) =
      σSq * ∫ τ in (0 : ℝ)..t, (t - τ) * Real.exp (-(α * τ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_le ht] at hτ
    simp only [ouAutocorr, abs_of_nonneg hτ.1]
    ring
  rw [hpos]
  let F : ℝ → ℝ := fun τ => ((τ - t) / α + 1 / α ^ 2) * Real.exp ((-α) * τ)
  have hF : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt F ((t - τ) * Real.exp (-(α * τ))) τ := by
    intro τ _
    have h1 : HasDerivAt (fun x : ℝ => (x - t) / α + 1 / α ^ 2) (1 / α) τ :=
      (((hasDerivAt_id τ).sub_const t).div_const α).add_const (1 / α ^ 2)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp ((-α) * x))
        (Real.exp ((-α) * τ) * (-α)) τ := by
      have hb : HasDerivAt (fun x : ℝ => (-α) * x) (-α) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-α)
      exact hb.exp
    convert h1.mul h2 using 1
    rw [show -(α * τ) = (-α) * τ by ring]
    field_simp [hα.ne']
    ring
  have hcont_int : Continuous fun τ : ℝ => (t - τ) * Real.exp (-(α * τ)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_int.intervalIntegrable 0 t)]
  simp only [F, sub_self, zero_div, zero_add, zero_sub, mul_zero, ouPhaseVariance, neg_mul]
  rw [neg_zero, Real.exp_zero]
  field_simp [hα.ne']
  ring

/-- **Line 454 of `main.tex`**: rewriting `ouPhaseVariance` in terms of the zero-frequency spectral
density $S(0)$:
$\langle \zeta^2(t) \rangle = 2\pi S(0) \left(t + \frac{e^{-\alpha t} - 1}{\alpha}\right)$. -/
theorem ouPhaseVariance_eq_spectrum_form (σSq : ℝ) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    ouPhaseVariance σSq α t =
      2 * Real.pi * ouSpectrum σSq α 0 * (t + (Real.exp (-(α * t)) - 1) / α) := by
  unfold ouPhaseVariance ouSpectrum
  field_simp [Real.pi_ne_zero, hα.ne']
  ring

/-- Short-time consistency limit ($t \to 0^+$, lines 456–459):
$\lim_{t\to 0^+} \frac{\langle \zeta^2(t) \rangle}{t^2} = \mathrm{var}[\delta\omega_0]$,
recovering the quadratic slow-noise regime. -/
theorem tendsto_ouPhaseVariance_div_sq_zero (σSq : ℝ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ => ouPhaseVariance σSq α t / t ^ 2) (𝓝[>] 0) (𝓝 σSq) := by
  have hlim_exp : Tendsto (fun x : ℝ => (x + Real.exp (-x) - 1) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have hbound : ∀ᶠ x : ℝ in 𝓝[≠] 0,
        |(x + Real.exp (-x) - 1) / x ^ 2 - 1 / 2| ≤ |x| := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx (hx0 : x ≠ 0)
      have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
      have hneg : |-x| ≤ 1 := by rwa [abs_neg]
      have htb := Real.exp_bound (x := -x) hneg (n := 3) (by norm_num)
      have hsum3 : (∑ m ∈ Finset.range 3, (-x) ^ m / (m.factorial : ℝ)) = 1 - x + x ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]; ring
      rw [hsum3] at htb
      have hnum : |x + Real.exp (-x) - 1 - x ^ 2 / 2| ≤ |x| ^ 3 := by
        have hconst : (3 : ℕ).succ / ((3 : ℕ).factorial * (3 : ℕ) : ℝ) ≤ 1 := by
          norm_num [Nat.factorial]
        have hle1 : |x + Real.exp (-x) - 1 - x ^ 2 / 2| ≤
            |-x| ^ 3 * ((3 : ℕ).succ / ((3 : ℕ).factorial * (3 : ℕ) : ℝ)) := by
          convert htb using 2; ring
        calc
          |x + Real.exp (-x) - 1 - x ^ 2 / 2|
              ≤ |-x| ^ 3 * ((3 : ℕ).succ / ((3 : ℕ).factorial * (3 : ℕ) : ℝ)) := hle1
          _ ≤ |-x| ^ 3 * 1 := mul_le_mul_of_nonneg_left hconst (pow_nonneg (abs_nonneg _) 3)
          _ = |x| ^ 3 := by rw [abs_neg, mul_one]
      have hdiv : |(x + Real.exp (-x) - 1) / x ^ 2 - 1 / 2| =
          |x + Real.exp (-x) - 1 - x ^ 2 / 2| / x ^ 2 := by
        rw [show (x + Real.exp (-x) - 1) / x ^ 2 - 1 / 2 =
          (x + Real.exp (-x) - 1 - x ^ 2 / 2) / x ^ 2 by field_simp [hx0],
          abs_div, abs_of_pos (sq_pos_of_ne_zero hx0)]
      rw [hdiv, div_le_iff₀ (sq_pos_of_ne_zero hx0)]
      calc
        |x + Real.exp (-x) - 1 - x ^ 2 / 2| ≤ |x| ^ 3 := hnum
        _ = |x| * x ^ 2 := by rw [pow_succ, sq_abs]; ring
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hbound, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε)] with x hbx hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hball
    rw [Real.dist_eq]
    exact hbx.trans_lt hball
  have hcomp : Tendsto (fun t : ℝ => (α * t + Real.exp (-(α * t)) - 1) / (α * t) ^ 2)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    refine hlim_exp.comp ?_
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun t : ℝ => α * t) 0 :=
        (continuous_const.mul continuous_id).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (mul_pos hα ht).ne'
  have hscaled := hcomp.const_mul (2 * σSq)
  rw [show 2 * σSq * (1 / 2) = σSq by ring] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  unfold ouPhaseVariance
  field_simp [hα.ne', ht.ne']

/-- Static-noise correlation-time limit ($\alpha \to 0^+$, lines 457–459):
$\lim_{\alpha \to 0^+} \langle \zeta^2(t) \rangle = \sigma^2 t^2$. -/
theorem tendsto_ouPhaseVariance_alpha_zero (σSq t : ℝ) :
    Tendsto (fun α : ℝ => ouPhaseVariance σSq α t) (𝓝[>] 0) (𝓝 (σSq * t ^ 2)) := by
  by_cases ht : t = 0
  · subst ht
    have h0 : ∀ α : ℝ, ouPhaseVariance σSq α 0 = 0 := fun α => by simp [ouPhaseVariance]
    simp [h0]
  · have hbound : ∀ᶠ α : ℝ in 𝓝[>] 0,
        |ouPhaseVariance σSq α t - σSq * t ^ 2| ≤ 2 * |σSq| * |t| ^ 3 * α := by
      have hmem : Set.Ioo (-(|t|⁻¹) : ℝ) (|t|⁻¹) ∈ 𝓝 (0 : ℝ) :=
        Ioo_mem_nhds (neg_lt_zero.mpr (inv_pos.mpr (abs_pos.mpr ht)))
          (inv_pos.mpr (abs_pos.mpr ht))
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with α hαb (hα : 0 < α)
      have hαt : |-(α * t)| ≤ 1 := by
        rw [abs_neg, abs_mul, abs_of_pos hα]
        exact (mul_le_mul_of_nonneg_right hαb.2.le (abs_nonneg t)).trans
          (by rw [inv_mul_cancel₀ (abs_pos.mpr ht).ne'])
      have htb := Real.exp_bound (x := -(α * t)) hαt (n := 3) (by norm_num)
      have hsum3 : (∑ m ∈ Finset.range 3, (-(α * t)) ^ m / (m.factorial : ℝ)) =
          1 - α * t + (α * t) ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]; ring
      rw [hsum3] at htb
      have hdiff : ouPhaseVariance σSq α t - σSq * t ^ 2 =
          2 * σSq / α ^ 2 * (Real.exp (-(α * t)) - (1 - α * t + (α * t) ^ 2 / 2)) := by
        unfold ouPhaseVariance; field_simp [hα.ne']; ring
      rw [hdiff, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (sq_pos_of_pos hα)]
      have hle1 : |Real.exp (-(α * t)) - (1 - α * t + (α * t) ^ 2 / 2)| ≤ |α * t| ^ 3 := by
        have hconst : (3 : ℕ).succ / ((3 : ℕ).factorial * (3 : ℕ) : ℝ) ≤ 1 := by
          norm_num [Nat.factorial]
        calc
          |Real.exp (-(α * t)) - (1 - α * t + (α * t) ^ 2 / 2)|
              ≤ |-(α * t)| ^ 3 * ((3 : ℕ).succ / ((3 : ℕ).factorial * (3 : ℕ) : ℝ)) := htb
          _ ≤ |-(α * t)| ^ 3 * 1 := mul_le_mul_of_nonneg_left hconst (pow_nonneg (abs_nonneg _) 3)
          _ = |α * t| ^ 3 := by rw [abs_neg, mul_one]
      calc
        2 * |σSq| / α ^ 2 * |Real.exp (-(α * t)) - (1 - α * t + (α * t) ^ 2 / 2)|
            ≤ 2 * |σSq| / α ^ 2 * |α * t| ^ 3 :=
              mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = 2 * |σSq| * |t| ^ 3 * α := by
              rw [abs_mul, abs_of_pos hα, mul_pow]
              field_simp [hα.ne']
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hid0 : Tendsto (fun α : ℝ => α) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
    have hlin : Tendsto (fun α : ℝ => 2 * |σSq| * |t| ^ 3 * α) (𝓝[>] 0) (𝓝 0) := by
      simpa using hid0.const_mul (2 * |σSq| * |t| ^ 3)
    filter_upwards [hbound, hlin.eventually (gt_mem_nhds hε)] with α h1 h2
    rw [Real.dist_eq]
    exact h1.trans_lt h2

/-- Long-time consistency limit ($t \to \infty$, lines 460–462):
$\lim_{t \to \infty} \frac{\langle \zeta^2(t) \rangle}{t} =
\frac{2\sigma^2}{\alpha} = 2\pi S(0)$. -/
theorem tendsto_ouPhaseVariance_div_atTop (σSq : ℝ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ => ouPhaseVariance σSq α t / t) atTop
      (𝓝 (2 * Real.pi * ouSpectrum σSq α 0)) := by
  have h1 : Tendsto (fun t : ℝ => Real.exp (-(α * t)) - 1) atTop (𝓝 (-1)) := by
    have hexp : Tendsto (fun t : ℝ => Real.exp (-(α * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα))
    simpa using hexp.sub_const 1
  have h2 : Tendsto (fun t : ℝ => (Real.exp (-(α * t)) - 1) / (α * t)) atTop (𝓝 0) :=
    h1.div_atTop (tendsto_id.const_mul_atTop hα)
  have h3 : Tendsto (fun t : ℝ => 2 * Real.pi * ouSpectrum σSq α 0 *
      (1 + (Real.exp (-(α * t)) - 1) / (α * t))) atTop
      (𝓝 (2 * Real.pi * ouSpectrum σSq α 0)) := by
    simpa using (h2.const_add 1).const_mul (2 * Real.pi * ouSpectrum σSq α 0)
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [ouPhaseVariance_eq_spectrum_form σSq hα t]
  field_simp [hα.ne', ht.ne']

/-! ### Exact Gaussian reduced density matrix and quantum purity decay -/

/-- Exact Gaussian Ornstein–Uhlenbeck reduced density matrix at arbitrary time $t \ge 0$
(Eq. (21), `main.tex:472`):
$\rho_{m_F, m_F'}(t) = \rho_{m_F, m_F'}(0)
e^{-\frac{1}{2}(m_F - m_F')^2 \langle \zeta^2(t) \rangle}$. -/
def ouDephasedDensityMatrix (ρ₀ : Matrix Spin1State Spin1State ℂ) (σSq α t : ℝ) :
    Matrix Spin1State Spin1State ℂ :=
  Matrix.of fun i j =>
    ρ₀ i j * (Real.exp (-((i.mF - j.mF) ^ 2 * ouPhaseVariance σSq α t / 2)) : ℂ)

/-- When $\zeta(t) \sim \mathcal{N}(0, \mathrm{ouPhaseVariance}(\sigma^2, \alpha, t))$,
`reducedDensityMatrix` agrees identically with `ouDephasedDensityMatrix`. -/
theorem reducedDensityMatrix_ou_eq (ρ₀ : Matrix Spin1State Spin1State ℂ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) {ζt : Ω → ℝ} {σSq α : ℝ} (t : ℝ)
    (hσ : 0 ≤ σSq) (hα : 0 < α)
    (hζ : HasLaw ζt
      (ProbabilityTheory.gaussianReal 0
        (NNReal.mk (ouPhaseVariance σSq α t) (ouPhaseVariance_nonneg hσ hα t)))
      P) :
    reducedDensityMatrix ρ₀ P ζt = ouDephasedDensityMatrix ρ₀ σSq α t := by
  ext i j
  rw [reducedDensityMatrix_gaussian ρ₀ P hζ]
  unfold ouDephasedDensityMatrix
  rfl

/-- Quantum purity $\mathrm{Tr}(\rho^2) \in \mathbb{R}$ of a Hermitian density matrix on
`Spin1State`. -/
def purity (ρ : Matrix Spin1State Spin1State ℂ) : ℝ :=
  (ρ * ρ).trace.re

/-- For any Hermitian matrix $\rho$, $\mathrm{Tr}(\rho^2) = \sum_{i, j} \|\rho_{ij}\|^2$. -/
theorem purity_eq_sum_norm_sq {ρ : Matrix Spin1State Spin1State ℂ} (hρ : ρ.IsHermitian) :
    purity ρ = ∑ i : Spin1State, ∑ j : Spin1State, ‖ρ i j‖ ^ 2 := by
  unfold purity
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hji : ρ j i = star (ρ i j) := by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hρ.eq j) i).symm
  rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Dephasing monotonically reduces quantum purity (Section II.B, lines 476–484):
$\mathrm{Tr}(\rho(t)^2) \le \mathrm{Tr}(\rho(0)^2)$ for all $\sigma^2 \ge 0$, $\alpha > 0$,
and $t \in \mathbb{R}$. -/
theorem purity_ouDephased_le {ρ₀ : Matrix Spin1State Spin1State ℂ} (hρ₀ : ρ₀.IsHermitian)
    {σSq α : ℝ} (hσ : 0 ≤ σSq) (hα : 0 < α) (t : ℝ) :
    purity (ouDephasedDensityMatrix ρ₀ σSq α t) ≤ purity ρ₀ := by
  have hHerm : (ouDephasedDensityMatrix ρ₀ σSq α t).IsHermitian := by
    ext i j
    simp only [ouDephasedDensityMatrix, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.star_def, map_mul, Complex.conj_ofReal]
    have hji : (starRingEnd ℂ) (ρ₀ j i) = ρ₀ i j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hρ₀.eq i) j
    rw [hji, show (j.mF - i.mF) ^ 2 = (i.mF - j.mF) ^ 2 by ring]
  rw [purity_eq_sum_norm_sq hHerm, purity_eq_sum_norm_sq hρ₀]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [ouDephasedDensityMatrix, Matrix.of_apply, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
  have hv := ouPhaseVariance_nonneg hσ hα t
  have hexp : Real.exp (-((i.mF - j.mF) ^ 2 * ouPhaseVariance σSq α t / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h0 : 0 ≤ (i.mF - j.mF) ^ 2 * ouPhaseVariance σSq α t / 2 := by positivity
    linarith
  have hexp_sq : Real.exp (-((i.mF - j.mF) ^ 2 * ouPhaseVariance σSq α t / 2)) ^ 2 ≤ 1 := by
    nlinarith [Real.exp_pos (-((i.mF - j.mF) ^ 2 * ouPhaseVariance σSq α t / 2))]
  nlinarith [sq_nonneg ‖ρ₀ i j‖]

/-- Strict loss of purity under Ornstein–Uhlenbeck dephasing whenever $\sigma^2 > 0$, $\alpha > 0$,
$t > 0$, and at least one off-diagonal coherence $\rho_0(i, j)$ ($i \neq j$) is nonzero. -/
theorem purity_ouDephased_lt {ρ₀ : Matrix Spin1State Spin1State ℂ} (hρ₀ : ρ₀.IsHermitian)
    {σSq α t : ℝ} (hσ : 0 < σSq) (hα : 0 < α) (ht : 0 < t)
    {i₀ j₀ : Spin1State} (hne : i₀ ≠ j₀) (hcoh : ρ₀ i₀ j₀ ≠ 0) :
    purity (ouDephasedDensityMatrix ρ₀ σSq α t) < purity ρ₀ := by
  have hHerm : (ouDephasedDensityMatrix ρ₀ σSq α t).IsHermitian := by
    ext i j
    simp only [ouDephasedDensityMatrix, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.star_def, map_mul, Complex.conj_ofReal]
    have hji : (starRingEnd ℂ) (ρ₀ j i) = ρ₀ i j := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hρ₀.eq i) j
    rw [hji, show (j.mF - i.mF) ^ 2 = (i.mF - j.mF) ^ 2 by ring]
  rw [purity_eq_sum_norm_sq hHerm, purity_eq_sum_norm_sq hρ₀]
  have hterm_le : ∀ i j : Spin1State,
      ‖ouDephasedDensityMatrix ρ₀ σSq α t i j‖ ^ 2 ≤ ‖ρ₀ i j‖ ^ 2 := by
    intro i j
    simp only [ouDephasedDensityMatrix, Matrix.of_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
    have hv := ouPhaseVariance_nonneg hσ.le hα t
    have hexp : Real.exp (-((i.mF - j.mF) ^ 2 * ouPhaseVariance σSq α t / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (i.mF - j.mF)]
    have hexp_sq : Real.exp (-((i.mF - j.mF) ^ 2 * ouPhaseVariance σSq α t / 2)) ^ 2 ≤ 1 := by
      nlinarith [Real.exp_pos (-((i.mF - j.mF) ^ 2 * ouPhaseVariance σSq α t / 2))]
    nlinarith [sq_nonneg ‖ρ₀ i j‖]
  have hterm_lt : ‖ouDephasedDensityMatrix ρ₀ σSq α t i₀ j₀‖ ^ 2 < ‖ρ₀ i₀ j₀‖ ^ 2 := by
    simp only [ouDephasedDensityMatrix, Matrix.of_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
    have hdiff : i₀.mF - j₀.mF ≠ 0 := by
      cases i₀ <;> cases j₀ <;>
        simp only [Spin1State.mF_plus, Spin1State.mF_zero, Spin1State.mF_minus] <;>
        first | exact (hne rfl).elim | norm_num
    have hv := ouPhaseVariance_pos hσ hα ht
    have hexp_lt : Real.exp (-((i₀.mF - j₀.mF) ^ 2 * ouPhaseVariance σSq α t / 2)) < 1 := by
      rw [Real.exp_lt_one_iff]
      have hpos : 0 < (i₀.mF - j₀.mF) ^ 2 * ouPhaseVariance σSq α t / 2 := by positivity
      linarith
    have hexp_sq_lt :
        Real.exp (-((i₀.mF - j₀.mF) ^ 2 * ouPhaseVariance σSq α t / 2)) ^ 2 < 1 := by
      nlinarith [Real.exp_pos (-((i₀.mF - j₀.mF) ^ 2 * ouPhaseVariance σSq α t / 2))]
    have hnorm_pos : 0 < ‖ρ₀ i₀ j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hcoh)
    nlinarith
  refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => hterm_le i j) ?_
  exact ⟨i₀, Finset.mem_univ i₀,
    Finset.sum_lt_sum (fun j _ => hterm_le i₀ j) ⟨j₀, Finset.mem_univ j₀, hterm_lt⟩⟩

/-! ### Non-degenerate intended-domain stochastic witness with exact OU autocorrelation -/

/-- Product probability measure $\mathrm{Cauchy}(0, \alpha) \otimes \mathrm{Unif}(0, 2\pi)$
on $\mathbb{R} \times \mathbb{R}$, supporting a bounded continuous-time stationary zero-mean
process with exact Ornstein–Uhlenbeck autocorrelation $\sigma^2 e^{-\alpha |\tau|}$. -/
def ouWitnessMeasure (α : ℝ≥0) : Measure (ℝ × ℝ) :=
  (ProbabilityTheory.cauchyMeasure 0 α).prod (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))

/-- `ouWitnessMeasure α` is a probability measure. -/
instance instIsProbabilityMeasure_ouWitnessMeasure (α : ℝ≥0) :
    IsProbabilityMeasure (ouWitnessMeasure α) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure h2pi
  unfold ouWitnessMeasure
  infer_instance

/-- Random-phase Cauchy-frequency cosine process
$\delta\omega_0((W, \Phi), t) = \sqrt{2\sigma^2} \cos(W t + \Phi)$ on
$(\mathbb{R} \times \mathbb{R}, \mathrm{ouWitnessMeasure}\,\alpha)$. -/
def ouCosineProcess (σSq : ℝ) (ω : ℝ × ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (2 * σSq) * Real.cos (ω.1 * t + ω.2)

/-- Unconditional joint-hypothesis witness: for every $\sigma^2 \ge 0$ and $\alpha \ge 0$,
`ouCosineProcess` is bounded, jointly measurable, zero-mean at every time $s$, integrable on
$[0, t]^2 \times \Omega$, and has exact Ornstein–Uhlenbeck autocorrelation
$\langle \delta\omega_0(s) \delta\omega_0(s') \rangle = \sigma^2 e^{-\alpha |s - s'|}$ —
simultaneously satisfying every stochastic hypothesis of `integral_integratedPhase_eq_zero` and
`integral_sq_integratedPhase_eq_triangle`. -/
theorem ouCosineProcess_witness {σSq : ℝ} (hσ : 0 ≤ σSq) (α : ℝ≥0) (t : ℝ) :
    (∀ s, ∫ ω, ouCosineProcess σSq ω s ∂ouWitnessMeasure α = 0) ∧
    (∀ s s', ∫ ω, ouCosineProcess σSq ω s * ouCosineProcess σSq ω s' ∂ouWitnessMeasure α =
      ouAutocorr σSq (α : ℝ) (s - s')) ∧
    Integrable (Function.uncurry fun s ω => ouCosineProcess σSq ω s)
      ((volume.restrict (Set.uIoc 0 t)).prod (ouWitnessMeasure α)) ∧
    Integrable (Function.uncurry fun (p : ℝ × ℝ) ω =>
      ouCosineProcess σSq ω p.1 * ouCosineProcess σSq ω p.2)
      (((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))).prod
        (ouWitnessMeasure α)) := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure h2pi
  have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 t)) := ⟨by simp [Set.uIoc]⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 t)) := ⟨by simp⟩
  have hcos_int : ∀ a : ℝ,
      (∫ φ, Real.cos (a + φ) ∂TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) = 0 := by
    intro a
    rw [TauCeti.Probability.integral_uniformMeasure h2pi.le, smul_eq_mul,
      intervalIntegral.integral_comp_add_left Real.cos a, integral_cos]
    have hper : Real.sin (a + 2 * Real.pi) = Real.sin a := Real.sin_add_two_pi a
    simp [hper]
  have hcos2_int : ∀ a : ℝ,
      (∫ φ, Real.cos (a + 2 * φ) ∂TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) = 0 := by
    intro a
    rw [TauCeti.Probability.integral_uniformMeasure h2pi.le, smul_eq_mul]
    have hsub : (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (a + 2 * φ)) = 0 := by
      have hF : ∀ φ ∈ Set.uIcc 0 (2 * Real.pi),
          HasDerivAt (fun x => Real.sin (a + 2 * x) / 2) (Real.cos (a + 2 * φ)) φ := by
        intro φ _
        have h1 : HasDerivAt (fun x => a + 2 * x) 2 φ := by
          simpa using ((hasDerivAt_id φ).const_mul 2).const_add a
        convert (h1.sin).div_const 2 using 1; ring
      have hcont_c2 : Continuous fun φ : ℝ => Real.cos (a + 2 * φ) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (hcont_c2.intervalIntegrable 0 (2 * Real.pi))]
      have h4pi : Real.sin (a + 2 * (2 * Real.pi)) = Real.sin a := by
        rw [show a + 2 * (2 * Real.pi) = (a + 2 * Real.pi) + 2 * Real.pi by ring,
          Real.sin_add_two_pi, Real.sin_add_two_pi]
      simp [h4pi]
    rw [hsub, mul_zero]
  have hmean : ∀ s, ∫ ω, ouCosineProcess σSq ω s ∂ouWitnessMeasure α = 0 := by
    intro s
    unfold ouCosineProcess ouWitnessMeasure
    rw [MeasureTheory.integral_prod]
    · simp only [integral_const_mul, hcos_int, mul_zero, integral_zero]
    · refine Integrable.of_bound (by fun_prop : Continuous fun p : ℝ × ℝ =>
        Real.sqrt (2 * σSq) * Real.cos (p.1 * s + p.2)).aestronglyMeasurable
        (Real.sqrt (2 * σSq)) (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
  have hcorr : ∀ s s',
      ∫ ω, ouCosineProcess σSq ω s * ouCosineProcess σSq ω s' ∂ouWitnessMeasure α =
        ouAutocorr σSq (α : ℝ) (s - s') := by
    intro s s'
    have hprod_trig : ∀ w φ : ℝ,
        ouCosineProcess σSq (w, φ) s * ouCosineProcess σSq (w, φ) s' =
          σSq * (Real.cos (w * (s - s')) + Real.cos (w * (s + s') + 2 * φ)) := by
      intro w φ
      unfold ouCosineProcess
      have hsq : Real.sqrt (2 * σSq) * Real.sqrt (2 * σSq) = 2 * σSq :=
        Real.mul_self_sqrt (by positivity)
      have hcos : 2 * (Real.cos (w * s + φ) * Real.cos (w * s' + φ)) =
          Real.cos (w * (s - s')) + Real.cos (w * (s + s') + 2 * φ) := by
        have h1 := Real.cos_add (w * s + φ) (w * s' + φ)
        have h2 := Real.cos_sub (w * s + φ) (w * s' + φ)
        have ha : (w * s + φ) + (w * s' + φ) = w * (s + s') + 2 * φ := by ring
        have hb : (w * s + φ) - (w * s' + φ) = w * (s - s') := by ring
        rw [ha] at h1
        rw [hb] at h2
        linarith
      calc
        Real.sqrt (2 * σSq) * Real.cos (w * s + φ) *
            (Real.sqrt (2 * σSq) * Real.cos (w * s' + φ))
            = (Real.sqrt (2 * σSq) * Real.sqrt (2 * σSq)) *
                (Real.cos (w * s + φ) * Real.cos (w * s' + φ)) := by ring
        _ = σSq * (2 * (Real.cos (w * s + φ) * Real.cos (w * s' + φ))) := by rw [hsq]; ring
        _ = _ := by rw [hcos]
    unfold ouWitnessMeasure
    rw [MeasureTheory.integral_prod]
    · have hinner : ∀ w : ℝ,
          (∫ φ, ouCosineProcess σSq (w, φ) s * ouCosineProcess σSq (w, φ) s'
            ∂TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) =
            σSq * Real.cos (w * (s - s')) := by
        intro w
        simp_rw [hprod_trig w]
        have hcont_w : Continuous fun φ : ℝ => Real.cos (w * (s + s') + 2 * φ) := by fun_prop
        have hint_w : Integrable (fun φ : ℝ => Real.cos (w * (s + s') + 2 * φ))
            (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) :=
          Integrable.of_bound hcont_w.aestronglyMeasurable 1
            (ae_of_all _ fun φ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
        rw [integral_const_mul, integral_add (integrable_const _) hint_w, integral_const, hcos2_int]
        simp
      simp_rw [hinner, integral_const_mul]
      have hchar := TauCeti.Probability.charFun_cauchyMeasure 0 α (s - s')
      rw [MeasureTheory.charFun_apply_real] at hchar
      have hint_exp : Integrable (fun w : ℝ => Complex.exp (↑(s - s') * (w : ℂ) * Complex.I))
          (ProbabilityTheory.cauchyMeasure 0 α) := by
        refine Integrable.of_bound
          (by fun_prop : Continuous fun w : ℝ =>
            Complex.exp (↑(s - s') * (w : ℂ) * Complex.I)).aestronglyMeasurable
          1 (ae_of_all _ fun w => ?_)
        rw [show ↑(s - s') * (w : ℂ) * Complex.I = (((s - s') * w : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      have hre := congrArg Complex.re hchar
      have hre_comm : (∫ w : ℝ, (Complex.exp (↑(s - s') * (w : ℂ) * Complex.I)).re
          ∂ProbabilityTheory.cauchyMeasure 0 α) =
          (∫ w : ℝ, Complex.exp (↑(s - s') * (w : ℂ) * Complex.I)
            ∂ProbabilityTheory.cauchyMeasure 0 α).re := by
        simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm hint_exp
      rw [← hre_comm] at hre
      have heq_cos :
          (∫ w : ℝ, Real.cos (w * (s - s')) ∂ProbabilityTheory.cauchyMeasure 0 α) =
            Real.exp (-((α : ℝ) * |s - s'|)) := by
        have hl :
            (∫ w : ℝ, (Complex.exp (↑(s - s') * (w : ℂ) * Complex.I)).re
              ∂ProbabilityTheory.cauchyMeasure 0 α) =
              ∫ w : ℝ, Real.cos (w * (s - s')) ∂ProbabilityTheory.cauchyMeasure 0 α := by
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          dsimp only
          rw [show (↑(s - s') * (w : ℂ) * Complex.I) = (((w * (s - s') : ℝ) : ℂ) * Complex.I) by
            push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im]
          ring
        have hr : (Complex.exp (↑(s - s') * ((0 : ℝ) : ℂ) * Complex.I -
            ((α : ℝ) : ℂ) * |(s - s' : ℝ)|)).re = Real.exp (-((α : ℝ) * |s - s'|)) := by
          simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
          rw [show -(((α : ℝ) : ℂ) * ((|s - s'| : ℝ) : ℂ)) =
            ((-((α : ℝ) * |s - s'|) : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_exp, Complex.ofReal_re]
        rw [← hl, hre, hr]
      rw [heq_cos, ouAutocorr]
    · refine Integrable.of_bound (by unfold ouCosineProcess; fun_prop : Continuous fun p : ℝ × ℝ =>
        ouCosineProcess σSq p s * ouCosineProcess σSq p s').aestronglyMeasurable
        (2 * σSq) (ae_of_all _ fun p => ?_)
      have hsq : Real.sqrt (2 * σSq) * Real.sqrt (2 * σSq) = 2 * σSq :=
        Real.mul_self_sqrt (by positivity)
      unfold ouCosineProcess
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : Real.sqrt (2 * σSq) * |Real.cos (p.1 * s + p.2)| ≤ Real.sqrt (2 * σSq) :=
        mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
      have h2 : Real.sqrt (2 * σSq) * |Real.cos (p.1 * s' + p.2)| ≤ Real.sqrt (2 * σSq) :=
        mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
      exact (mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)).trans_eq hsq
  have hint1 : Integrable (Function.uncurry fun s ω => ouCosineProcess σSq ω s)
      ((volume.restrict (Set.uIoc 0 t)).prod (ouWitnessMeasure α)) := by
    refine Integrable.of_bound
      (by unfold ouCosineProcess; fun_prop : Continuous fun p : ℝ × (ℝ × ℝ) =>
        ouCosineProcess σSq p.2 p.1).aestronglyMeasurable
      (Real.sqrt (2 * σSq)) (ae_of_all _ fun p => ?_)
    dsimp only [Function.uncurry]
    unfold ouCosineProcess
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
  have hint2 : Integrable (Function.uncurry fun (p : ℝ × ℝ) ω =>
      ouCosineProcess σSq ω p.1 * ouCosineProcess σSq ω p.2)
      (((volume.restrict (Set.Ioc 0 t)).prod (volume.restrict (Set.Ioc 0 t))).prod
        (ouWitnessMeasure α)) := by
    refine Integrable.of_bound
      (by unfold ouCosineProcess; fun_prop : Continuous fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
        ouCosineProcess σSq q.2 q.1.1 * ouCosineProcess σSq q.2 q.1.2).aestronglyMeasurable
      (2 * σSq) (ae_of_all _ fun q => ?_)
    have hsq : Real.sqrt (2 * σSq) * Real.sqrt (2 * σSq) = 2 * σSq :=
      Real.mul_self_sqrt (by positivity)
    dsimp only [Function.uncurry]
    unfold ouCosineProcess
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : Real.sqrt (2 * σSq) * |Real.cos (q.2.1 * q.1.1 + q.2.2)| ≤ Real.sqrt (2 * σSq) :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
    have h2 : Real.sqrt (2 * σSq) * |Real.cos (q.2.1 * q.1.2 + q.2.2)| ≤ Real.sqrt (2 * σSq) :=
      mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
    exact (mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)).trans_eq hsq
  exact ⟨hmean, hcorr, hint1, hint2⟩

end Papers.arxiv_2311_08508
