module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, "Convex Environmental
   Contours for Non-Stationary Processes", arXiv:2305.09239, https://arxiv.org/abs/2305.09239.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Standardized One-Dimensional Ornstein–Uhlenbeck Process and i.i.d. Contour Comparison

Formalization of the theoretical example from Section 6 (`\label{sec:thex}`) of Åsmund Hausken
Sande, *Convex Environmental Contours for Non-Stationary Processes* (`arXiv:2305.09239`),
comparing exact return-period environmental contours for a standardized one-dimensional
Ornstein–Uhlenbeck process against discrete i.i.d. standard normal contours.

## Main declarations

* `ouMeanHittingTime`: the mean first-exit time
  $\mathbb{E}[\tau_{\Pi^+(u, b)}] = \frac{\sqrt{\pi}}{\theta\sqrt{2}}
  \int_0^b (1 + \mathrm{erf}(t / \sqrt{2})) e^{t^2 / 2}\,dt$
  of a standardized one-dimensional Ornstein–Uhlenbeck process starting at $V_0 = 0$ with
  mean-reversion rate $\theta > 0$ across the barrier level $b$.
* `ouMeanHittingTime_zero`, `hasDerivAt_ouMeanHittingTime`, `continuous_ouMeanHittingTime`,
  `strictMono_ouMeanHittingTime`, `strictMonoOn_ouMeanHittingTime`,
  `tendsto_ouMeanHittingTime_atTop`, and `existsUnique_ouMeanHittingTime_eq`: analytic properties
  of `ouMeanHittingTime` and unique inversion on $(0, \infty)$ for any target return period
  $t_r > 0$.
* `ouMeanHittingTime_eq_tsum_gamma`: equivalence between the integral formula for
  `ouMeanHittingTime` and the infinite gamma-function series
  $\frac{1}{2\theta} \sum_{k=1}^\infty \frac{(\sqrt{2}\,b)^k}{k!} \Gamma(k/2)$ for every
  $\theta > 0$ and $b \in \mathbb{R}$.
* `iidNormalContourRadius` and `one_sub_cdf_gaussianReal_iidNormalContourRadius`:
  discrete i.i.d. contour radius $C_e(u) = \Phi^{-1}(1 - \Delta t / t_r)$ expressed using the
  canonical standard normal cumulative distribution function `cdf (gaussianReal 0 1)` and exact
  return-period identity $\Delta t / (1 - \Phi(C_e(u))) = t_r$.
* `asymptoticIIDReturnPeriod`, `asymptoticOUReturnPeriod`, `asymptoticCrossRadius`, and
  `asymptoticCrossReturnPeriod`: large-radius asymptotic return-period approximations and their
  crossing radius $R^* = (\theta \Delta t)^{-1/2}$ and crossing return period
  $t_r^* = \sqrt{2\pi \Delta t / \theta}\,\exp(1 / (2 \theta \Delta t))$.
* `asymptoticIIDReturnPeriod_eq_asymptoticOUReturnPeriod_iff`,
  `asymptoticIIDReturnPeriod_asymptoticCrossRadius`,
  `asymptoticOUReturnPeriod_asymptoticCrossRadius`,
  `tendsto_asymptoticCrossReturnPeriod_nhdsGT_zero`, `hasDerivAt_asymptoticCrossReturnPeriod`,
  `hasDerivAt_asymptoticCrossReturnPeriod_neg`, and `strictAntiOn_asymptoticCrossReturnPeriod`:
  characterization of the crossing regime, divergence of $t_r^*$ as $\Delta t \to 0^+$, and
  strict decrease of $t_r^*$ as a function of $\theta > 0$.

## Source correspondence

* Section 6, standardized Ornstein–Uhlenbeck process and integral representation of
  $\mathbb{E}[\tau_{\Pi^+(u, b)}]$: `ouMeanHittingTime`, `ouMeanHittingTime_def`,
  `ouMeanHittingTime_zero`, `hasDerivAt_ouMeanHittingTime`, `continuous_ouMeanHittingTime`,
  `strictMono_ouMeanHittingTime`, `strictMonoOn_ouMeanHittingTime`,
  `tendsto_ouMeanHittingTime_atTop`, `existsUnique_ouMeanHittingTime_eq`.
* Section 6, gamma-function series expansion of $\mathbb{E}[\tau_{\Pi^+(u, b)}]$:
  `ouMeanHittingTime_eq_tsum_gamma`.
* Section 6, discrete i.i.d. standard normal contour radius
  $C_e(u) = \Phi^{-1}(1 - \Delta t / t_r)$:
  `iidNormalContourRadius`, `one_sub_cdf_gaussianReal_iidNormalContourRadius`.
* Section 6, equation `\eqref{eq:crossR}`, asymptotic approximations, and equation
  `\eqref{eq:crosstime}`: `asymptoticIIDReturnPeriod`, `asymptoticOUReturnPeriod`,
  `asymptoticCrossRadius`, `asymptoticCrossReturnPeriod`,
  `asymptoticIIDReturnPeriod_eq_asymptoticOUReturnPeriod_iff`,
  `asymptoticIIDReturnPeriod_asymptoticCrossRadius`,
  `asymptoticOUReturnPeriod_asymptoticCrossRadius`.
* Section 6, limiting behavior $\lim_{\Delta t \to 0^+} t_r^* = \infty$ and sensitivity
  $\partial t_r^* / \partial \theta < 0$: `tendsto_asymptoticCrossReturnPeriod_nhdsGT_zero`,
  `hasDerivAt_asymptoticCrossReturnPeriod`, `hasDerivAt_asymptoticCrossReturnPeriod_neg`,
  `strictAntiOn_asymptoticCrossReturnPeriod`.

## Formalization notes

* In Section 6, line 903 of `arXiv:2305.09239`, the text writes
  $\theta = -\log(AC_{24})/24 \approx 0.16\text{ hours}^{-1}$ for $AC_{24} \approx 68\%$, which is a
  decimal-point misprint for $0.016\text{ hours}^{-1}$ consistent with the subsequent crossing
  return period $t_r^* \approx 130$ years at $\Delta t = 3$ hours and the comparison values
  $\theta \in \{0.01, 0.025\}$ in the following remark; all general mathematical formulas and
  derivations in Section 6 are exact.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2305_09239

/-! ### Internal helpers -/

section Internal

private def ouIntegrand (t : ℝ) : ℝ :=
  (1 + TauCeti.Real.erf (t / Real.sqrt 2)) * Real.exp (t ^ 2 / 2)

private lemma continuous_ouIntegrand : Continuous ouIntegrand :=
  (continuous_const.add (TauCeti.Real.continuous_erf.comp (continuous_id.div_const _))).mul
    (Real.continuous_exp.comp ((continuous_pow 2).div_const _))

private lemma ouIntegrand_pos (t : ℝ) : 0 < ouIntegrand t := by
  unfold ouIntegrand
  have herf : 0 < 1 + TauCeti.Real.erf (t / Real.sqrt 2) := by
    linarith [TauCeti.Real.neg_one_lt_erf (t / Real.sqrt 2)]
  exact mul_pos herf (Real.exp_pos _)

private lemma one_le_ouIntegrand {t : ℝ} (ht : 0 ≤ t) : 1 ≤ ouIntegrand t := by
  unfold ouIntegrand
  have h1 : 1 ≤ 1 + TauCeti.Real.erf (t / Real.sqrt 2) := by
    linarith [TauCeti.Real.erf_nonneg (div_nonneg ht (Real.sqrt_nonneg 2))]
  have h2 : 1 ≤ Real.exp (t ^ 2 / 2) := Real.one_le_exp (by positivity)
  nlinarith

private def gammaSeriesTerm (b : ℝ) (i : ℕ) : ℝ :=
  ((Real.sqrt 2 * b) ^ (i + 1) / ((i + 1).factorial : ℝ)) *
    Real.Gamma (((i + 1 : ℕ) : ℝ) / 2)

private def oddSeriesTerm (b : ℝ) (m : ℕ) : ℝ :=
  b ^ (2 * m + 1) / (2 ^ m * (m.factorial : ℝ) * (2 * m + 1))

private def evenSeriesTerm (b : ℝ) (m : ℕ) : ℝ :=
  (2 ^ m * (m.factorial : ℝ) / ((2 * m + 2).factorial : ℝ)) * b ^ (2 * m + 2)

private def evenDerivSeriesTerm (b : ℝ) (m : ℕ) : ℝ :=
  (2 ^ m * (m.factorial : ℝ) / ((2 * m + 1).factorial : ℝ)) * b ^ (2 * m + 1)

private def evenSecondDerivTerm (b : ℝ) (m : ℕ) : ℝ :=
  (2 ^ m * (m.factorial : ℝ) / ((2 * m).factorial : ℝ)) * b ^ (2 * m)

private lemma two_pow_mul_factorial_sq_le_two_mul_factorial (m : ℕ) :
    2 ^ m * m.factorial * m.factorial ≤ (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * (m + 1) * (m + 1) ≤ (2 * m + 2) * (2 * m + 1) := by nlinarith
    calc
      2 ^ (m + 1) * (m + 1).factorial * (m + 1).factorial
        = (2 * (m + 1) * (m + 1)) * (2 ^ m * m.factorial * m.factorial) := by
            simp [pow_succ, Nat.factorial_succ]
            ring
      _ ≤ ((2 * m + 2) * (2 * m + 1)) * (2 * m).factorial :=
            Nat.mul_le_mul hstep ih
      _ = (2 * (m + 1)).factorial := by
            have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
            rw [h2m, Nat.factorial_succ, Nat.factorial_succ, mul_assoc]

private lemma coeff_two_mul_le_inv_factorial (m : ℕ) :
    (2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m).factorial : ℝ) ≤ 1 / (m.factorial : ℝ) := by
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have h2m_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [div_le_div_iff₀ h2m_pos hm_pos, one_mul]
  exact_mod_cast two_pow_mul_factorial_sq_le_two_mul_factorial m

private lemma coeff_two_mul_add_one_le_inv_factorial (m : ℕ) :
    (2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m + 1).factorial : ℝ) ≤ 1 / (m.factorial : ℝ) := by
  have h2m_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hle : ((2 * m).factorial : ℝ) ≤ ((2 * m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  calc
    (2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m + 1).factorial : ℝ)
      ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m).factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) h2m_pos hle
    _ ≤ 1 / (m.factorial : ℝ) := coeff_two_mul_le_inv_factorial m

private lemma coeff_two_mul_add_two_le_inv_factorial (m : ℕ) :
    (2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m + 2).factorial : ℝ) ≤ 1 / (m.factorial : ℝ) := by
  have h2m1_pos : (0 : ℝ) < ((2 * m + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hle : ((2 * m + 1).factorial : ℝ) ≤ ((2 * m + 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  calc
    (2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m + 2).factorial : ℝ)
      ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) h2m1_pos hle
    _ ≤ 1 / (m.factorial : ℝ) := coeff_two_mul_add_one_le_inv_factorial m

private lemma norm_oddSeriesTerm_le {R y : ℝ} (hy : ‖y‖ ≤ R) (m : ℕ) :
    ‖oddSeriesTerm y m‖ ≤ R * ((R ^ 2 / 2) ^ m / (m.factorial : ℝ)) := by
  have hR : 0 ≤ R := (norm_nonneg y).trans hy
  have hden_pos : (0 : ℝ) < 2 ^ m * (m.factorial : ℝ) * (2 * m + 1) := by positivity
  rw [oddSeriesTerm, Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, abs_pow]
  have hpow : |y| ^ (2 * m + 1) ≤ R ^ (2 * m + 1) :=
    pow_le_pow_left₀ (abs_nonneg y) hy (2 * m + 1)
  have h1 : R ^ (2 * m + 1) / (2 ^ m * (m.factorial : ℝ) * (2 * m + 1)) ≤
      R ^ (2 * m + 1) / (2 ^ m * (m.factorial : ℝ)) := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hm1 : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith [show (0 : ℝ) < 2 ^ m * (m.factorial : ℝ) by positivity]
  have h2 : R ^ (2 * m + 1) / (2 ^ m * (m.factorial : ℝ)) =
      R * ((R ^ 2 / 2) ^ m / (m.factorial : ℝ)) := by
    rw [pow_succ, pow_mul, div_pow]
    ring
  exact (div_le_div_of_nonneg_right hpow hden_pos.le).trans (h1.trans_eq h2)

private lemma summable_oddSeriesTerm (b : ℝ) : Summable (oddSeriesTerm b) := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (|b| ^ 2 / 2)).mul_left |b|) fun m ↦ ?_
  exact norm_oddSeriesTerm_le le_rfl m

private lemma norm_evenSecondDerivTerm_le {R y : ℝ} (hy : ‖y‖ ≤ R) (m : ℕ) :
    ‖evenSecondDerivTerm y m‖ ≤ (R ^ 2) ^ m / (m.factorial : ℝ) := by
  have hR : 0 ≤ R := (norm_nonneg y).trans hy
  have hc_nonneg : 0 ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m).factorial : ℝ) := by positivity
  rw [evenSecondDerivTerm, norm_mul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg,
    Real.norm_eq_abs, abs_pow]
  have hsq : |y| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hpow : |y| ^ (2 * m) ≤ (R ^ 2) ^ m := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hsq m
  calc
    ((2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m).factorial : ℝ)) * |y| ^ (2 * m)
      ≤ (1 / (m.factorial : ℝ)) * (R ^ 2) ^ m :=
          mul_le_mul (coeff_two_mul_le_inv_factorial m) hpow (by positivity) (by positivity)
    _ = (R ^ 2) ^ m / (m.factorial : ℝ) := one_div_mul_eq_div _ _

private lemma norm_evenDerivSeriesTerm_le {R y : ℝ} (hy : ‖y‖ ≤ R) (m : ℕ) :
    ‖evenDerivSeriesTerm y m‖ ≤ R * ((R ^ 2) ^ m / (m.factorial : ℝ)) := by
  have hR : 0 ≤ R := (norm_nonneg y).trans hy
  have hc_nonneg : 0 ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m + 1).factorial : ℝ) := by
    positivity
  rw [evenDerivSeriesTerm, norm_mul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg,
    Real.norm_eq_abs, abs_pow]
  have hsq : |y| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hpow : |y| ^ (2 * m + 1) ≤ R * (R ^ 2) ^ m := by
    rw [pow_succ', pow_mul]
    exact mul_le_mul hy (pow_le_pow_left₀ (by positivity) hsq m) (by positivity) hR
  calc
    ((2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m + 1).factorial : ℝ)) * |y| ^ (2 * m + 1)
      ≤ (1 / (m.factorial : ℝ)) * (R * (R ^ 2) ^ m) :=
          mul_le_mul (coeff_two_mul_add_one_le_inv_factorial m) hpow (by positivity) (by positivity)
    _ = R * ((R ^ 2) ^ m / (m.factorial : ℝ)) := by ring

private lemma summable_evenDerivSeriesTerm (b : ℝ) : Summable (evenDerivSeriesTerm b) := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (|b| ^ 2)).mul_left |b|) fun m ↦ ?_
  exact norm_evenDerivSeriesTerm_le le_rfl m

private lemma summable_evenSeriesTerm (b : ℝ) : Summable (evenSeriesTerm b) := by
  refine Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (|b| ^ 2)).mul_left (|b| ^ 2)) fun m ↦ ?_
  have hc_nonneg : 0 ≤ (2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m + 2).factorial : ℝ) := by
    positivity
  rw [evenSeriesTerm, norm_mul, Real.norm_eq_abs, abs_of_nonneg hc_nonneg,
    Real.norm_eq_abs, abs_pow]
  have hpow : |b| ^ (2 * m + 2) = |b| ^ 2 * (|b| ^ 2) ^ m := by
    rw [pow_add, pow_mul]
    ring
  calc
    ((2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m + 2).factorial : ℝ)) * |b| ^ (2 * m + 2)
      ≤ (1 / (m.factorial : ℝ)) * (|b| ^ 2 * (|b| ^ 2) ^ m) := by
          rw [hpow]
          exact mul_le_mul (coeff_two_mul_add_two_le_inv_factorial m) le_rfl
            (by positivity) (by positivity)
    _ = |b| ^ 2 * ((|b| ^ 2) ^ m / (m.factorial : ℝ)) := by ring

private lemma gammaSeriesTerm_even {θ : ℝ} (hθ : θ ≠ 0) (b : ℝ) (m : ℕ) :
    (1 / (2 * θ)) * gammaSeriesTerm b (2 * m) =
      (Real.sqrt Real.pi / (θ * Real.sqrt 2)) * oddSeriesTerm b m := by
  have harg : (((2 * m + 1 : ℕ) : ℝ) / 2) = (m : ℝ) + 1 / 2 := by
    push_cast
    ring
  rw [gammaSeriesTerm, harg, Real.Gamma_nat_add_half_eq_factorial m]
  have hsqrt2_pow : (Real.sqrt 2) ^ (2 * m + 1) = (2 : ℝ) ^ m * Real.sqrt 2 := by
    rw [pow_succ, pow_mul, Real.sq_sqrt (by norm_num)]
  have hfact : (((2 * m + 1).factorial : ℕ) : ℝ) =
      ((2 * (m : ℝ) + 1) * ((2 * m).factorial : ℝ)) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  have h2m_ne : ((2 * m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2pow_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [mul_pow, hsqrt2_pow, hfact, h4, oddSeriesTerm]
  field_simp [hθ, h2m_ne, h2pow_ne, hsqrt2_ne]
  rw [Real.sq_sqrt (by norm_num)]

private lemma gammaSeriesTerm_odd {θ : ℝ} (hθ : θ ≠ 0) (b : ℝ) (m : ℕ) :
    (1 / (2 * θ)) * gammaSeriesTerm b (2 * m + 1) = (1 / θ) * evenSeriesTerm b m := by
  have harg : (((2 * m + 1 + 1 : ℕ) : ℝ) / 2) = (m : ℝ) + 1 := by
    push_cast
    ring
  rw [gammaSeriesTerm, harg, Real.Gamma_nat_eq_factorial m]
  have hsqrt2_pow : (Real.sqrt 2) ^ (2 * m + 2) = 2 * (2 : ℝ) ^ m := by
    rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, Real.sq_sqrt (by norm_num), pow_succ']
  have hidx : 2 * m + 1 + 1 = 2 * m + 2 := by omega
  rw [hidx, mul_pow, hsqrt2_pow, evenSeriesTerm]
  field_simp [hθ]

private def natEvenOddEquiv : ℕ ⊕ ℕ ≃ ℕ where
  toFun := Sum.elim (fun m ↦ 2 * m) (fun m ↦ 2 * m + 1)
  invFun n := if Even n then Sum.inl (n / 2) else Sum.inr (n / 2)
  left_inv x := by
    rcases x with m | m
    · simp
    · have hodd : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
      simp [hodd]
      omega
  right_inv n := by
    by_cases hn : Even n
    · simp [hn, Nat.two_mul_div_two_of_even hn]
    · obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hn
      simp [Nat.not_even_two_mul_add_one m]
      omega

private lemma hasSum_even_add_odd {f : ℕ → ℝ}
    (h0 : Summable fun m ↦ f (2 * m)) (h1 : Summable fun m ↦ f (2 * m + 1)) :
    HasSum f ((∑' m : ℕ, f (2 * m)) + ∑' m : ℕ, f (2 * m + 1)) := by
  rw [← natEvenOddEquiv.hasSum_iff]
  exact h0.hasSum.sum h1.hasSum

private lemma tsum_nat_zero_add_of_nonneg {f : ℕ → ℝ} (hf_nonneg : ∀ m : ℕ, 0 ≤ f m)
    (hf : Summable fun m ↦ f (m + 1)) :
    (∑' m : ℕ, f m) = f 0 + ∑' m : ℕ, f (m + 1) := by
  have h1 : Tendsto (fun n ↦ (∑ i ∈ Finset.range n, f (i + 1)) + f 0) atTop
      (𝓝 ((∑' m : ℕ, f (m + 1)) + f 0)) :=
    hf.hasSum.tendsto_sum_nat.add_const (f 0)
  have h2 : Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), f i) atTop
      (𝓝 ((∑' m : ℕ, f (m + 1)) + f 0)) := by
    simpa [Finset.sum_range_succ'] using h1
  have h3 : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i) atTop
      (𝓝 (f 0 + ∑' m : ℕ, f (m + 1))) := by
    rw [add_comm]
    exact (tendsto_add_atTop_iff_nat 1).mp h2
  exact ((hasSum_iff_tendsto_nat_of_nonneg hf_nonneg _).mpr h3).tsum_eq

private def oddPowerSum (x : ℝ) : ℝ :=
  ∑' m : ℕ, oddSeriesTerm x m

private lemma oddPowerSum_zero : oddPowerSum 0 = 0 := by
  simp [oddPowerSum, oddSeriesTerm]

private lemma hasDerivAt_oddPowerSum (x : ℝ) :
    HasDerivAt oddPowerSum (Real.exp (x ^ 2 / 2)) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  have hx : x ∈ Metric.ball (0 : ℝ) R := by simp [R]
  have hderiv_term : ∀ (m : ℕ) (y : ℝ),
      HasDerivAt (fun z ↦ oddSeriesTerm z m) ((y ^ 2 / 2) ^ m / (m.factorial : ℝ)) y := by
    intro m y
    change HasDerivAt (fun z ↦ z ^ (2 * m + 1) / ((2 : ℝ) ^ m * (m.factorial : ℝ) * (2 * m + 1)))
      ((y ^ 2 / 2) ^ m / (m.factorial : ℝ)) y
    have hpow := (hasDerivAt_pow (2 * m + 1) y).div_const
      ((2 : ℝ) ^ m * (m.factorial : ℝ) * (2 * m + 1))
    convert hpow using 1
    have hne : (2 : ℝ) * (m : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [Nat.add_sub_cancel, pow_mul, div_pow]
    push_cast
    field_simp [hne]
  have hsum := hasDerivAt_tsum_of_isPreconnected
    (u := fun m ↦ (R ^ 2 / 2) ^ m / (m.factorial : ℝ))
    (Real.summable_pow_div_factorial (R ^ 2 / 2))
    Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected
    (fun m y _ ↦ hderiv_term m y)
    (fun m y hy ↦ by
      have hyR : |y| ≤ R := (by simpa [Real.dist_eq] using Metric.mem_ball.mp hy : |y| < R).le
      have hnum_nonneg : 0 ≤ (y ^ 2 / 2) ^ m := by positivity
      have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnum_nonneg, abs_of_pos hfact_pos]
      refine div_le_div_of_nonneg_right ?_ hfact_pos.le
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have hsq : |y| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg y) hyR 2
      rw [← sq_abs y]
      exact div_le_div_of_nonneg_right hsq two_pos.le)
    hx
    (summable_oddSeriesTerm x)
    hx
  have hexp : (∑' m : ℕ, (x ^ 2 / 2) ^ m / (m.factorial : ℝ)) = Real.exp (x ^ 2 / 2) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp] at hsum
  exact hsum

private lemma tsum_oddSeriesTerm_eq_integral (b : ℝ) :
    (∑' m : ℕ, oddSeriesTerm b m) = ∫ t in (0 : ℝ)..b, Real.exp (t ^ 2 / 2) := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_oddPowerSum t)
    ((Real.continuous_exp.comp ((continuous_pow 2).div_const 2)).intervalIntegrable 0 b)
  rw [hint, oddPowerSum_zero, sub_zero]
  rfl

private def evenPowerSum (x : ℝ) : ℝ :=
  ∑' m : ℕ, evenSeriesTerm x m

private def evenDerivPowerSum (x : ℝ) : ℝ :=
  ∑' m : ℕ, evenDerivSeriesTerm x m

private lemma evenPowerSum_zero : evenPowerSum 0 = 0 := by
  simp [evenPowerSum, evenSeriesTerm]

private lemma evenDerivPowerSum_zero : evenDerivPowerSum 0 = 0 := by
  simp [evenDerivPowerSum, evenDerivSeriesTerm]

private lemma hasDerivAt_evenPowerSum (x : ℝ) :
    HasDerivAt evenPowerSum (evenDerivPowerSum x) x := by
  let R : ℝ := |x| + 1
  have hx : x ∈ Metric.ball (0 : ℝ) R := by simp [R]
  have hderiv_term : ∀ (m : ℕ) (y : ℝ),
      HasDerivAt (fun z ↦ evenSeriesTerm z m) (evenDerivSeriesTerm y m) y := by
    intro m y
    change HasDerivAt
      (fun z ↦ ((2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m + 2).factorial : ℝ)) * z ^ (2 * m + 2))
      (evenDerivSeriesTerm y m) y
    have hpow := (hasDerivAt_pow (2 * m + 2) y).const_mul
      ((2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m + 2).factorial : ℝ))
    convert hpow using 1
    rw [evenDerivSeriesTerm, show 2 * m + 2 - 1 = 2 * m + 1 by omega,
      show (2 * m + 2).factorial = (2 * m + 2) * (2 * m + 1).factorial from Nat.factorial_succ _]
    have hne : 2 * (m : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    push_cast
    field_simp [hne]
  exact hasDerivAt_tsum_of_isPreconnected
    (u := fun m ↦ R * ((R ^ 2) ^ m / (m.factorial : ℝ)))
    ((Real.summable_pow_div_factorial (R ^ 2)).mul_left R)
    Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected
    (fun m y _ ↦ hderiv_term m y)
    (fun m y hy ↦ by
      have hyR : ‖y‖ ≤ R := (by simpa [Real.dist_eq] using Metric.mem_ball.mp hy : |y| < R).le
      exact norm_evenDerivSeriesTerm_le hyR m)
    hx
    (summable_evenSeriesTerm x)
    hx

private lemma hasDerivAt_evenDerivPowerSum (x : ℝ) :
    HasDerivAt evenDerivPowerSum (1 + x * evenDerivPowerSum x) x := by
  let R : ℝ := |x| + 1
  have hx : x ∈ Metric.ball (0 : ℝ) R := by simp [R]
  have hderiv_term : ∀ (m : ℕ) (y : ℝ),
      HasDerivAt (fun z ↦ evenDerivSeriesTerm z m) (evenSecondDerivTerm y m) y := by
    intro m y
    change HasDerivAt
      (fun z ↦ ((2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m + 1).factorial : ℝ)) * z ^ (2 * m + 1))
      (evenSecondDerivTerm y m) y
    have hpow := (hasDerivAt_pow (2 * m + 1) y).const_mul
      ((2 : ℝ) ^ m * (m.factorial : ℝ) / ((2 * m + 1).factorial : ℝ))
    convert hpow using 1
    rw [evenSecondDerivTerm, Nat.add_sub_cancel, Nat.factorial_succ]
    have hne : 2 * (m : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    push_cast
    field_simp [hne]
  have hsum := hasDerivAt_tsum_of_isPreconnected
    (u := fun m ↦ (R ^ 2) ^ m / (m.factorial : ℝ))
    (Real.summable_pow_div_factorial (R ^ 2))
    Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected
    (fun m y _ ↦ hderiv_term m y)
    (fun m y hy ↦ by
      have hyR : ‖y‖ ≤ R := (by simpa [Real.dist_eq] using Metric.mem_ball.mp hy : |y| < R).le
      exact norm_evenSecondDerivTerm_le hyR m)
    hx
    (summable_evenDerivSeriesTerm x)
    hx
  have hstep_eq : ∀ m : ℕ, evenSecondDerivTerm x (m + 1) = x * evenDerivSeriesTerm x m := by
    intro m
    have hfact2 : (((2 * (m + 1)).factorial : ℕ) : ℝ) =
        (2 * (m : ℝ) + 2) * (((2 * m + 1).factorial : ℕ) : ℝ) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
    have hfact1 : (((m + 1).factorial : ℕ) : ℝ) = ((m : ℝ) + 1) * ((m.factorial : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hpowx : x ^ (2 * (m + 1)) = x * x ^ (2 * m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ']
    have hm1 : (m : ℝ) + 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [evenSecondDerivTerm, evenDerivSeriesTerm, hfact2, hfact1, pow_succ, hpowx]
    field_simp [hm1]
  have hshift : Summable fun m ↦ evenSecondDerivTerm x (m + 1) :=
    ((summable_evenDerivSeriesTerm x).mul_left x).congr fun m ↦ (hstep_eq m).symm
  have hnonneg : ∀ m : ℕ, 0 ≤ evenSecondDerivTerm x m := by
    intro m
    unfold evenSecondDerivTerm
    rw [pow_mul]
    positivity
  have hval : (∑' m : ℕ, evenSecondDerivTerm x m) = 1 + x * evenDerivPowerSum x := by
    rw [tsum_nat_zero_add_of_nonneg hnonneg hshift]
    have h0 : evenSecondDerivTerm x 0 = 1 := by simp [evenSecondDerivTerm]
    have htail : (∑' m : ℕ, evenSecondDerivTerm x (m + 1)) = x * evenDerivPowerSum x := by
      rw [evenDerivPowerSum, ← tsum_mul_left]
      exact tsum_congr hstep_eq
    rw [h0, htail]
  rw [hval] at hsum
  exact hsum

private def erfExpAux (x : ℝ) : ℝ :=
  (Real.sqrt Real.pi / Real.sqrt 2) * TauCeti.Real.erf (x / Real.sqrt 2) * Real.exp (x ^ 2 / 2)

private lemma erfExpAux_zero : erfExpAux 0 = 0 := by
  simp [erfExpAux, zero_div, TauCeti.Real.erf_zero]

private lemma hasDerivAt_erfExpAux (x : ℝ) :
    HasDerivAt erfExpAux (1 + x * erfExpAux x) x := by
  have herf : HasDerivAt (fun y : ℝ ↦ TauCeti.Real.erf (y / Real.sqrt 2))
      ((2 / Real.sqrt Real.pi * Real.exp (-(x / Real.sqrt 2) ^ 2)) * (1 / Real.sqrt 2)) x := by
    have hdiv : HasDerivAt (fun y : ℝ ↦ y / Real.sqrt 2) (1 / Real.sqrt 2) x := by
      simpa using (hasDerivAt_id x).div_const (Real.sqrt 2)
    exact (TauCeti.Real.hasDerivAt_erf (x / Real.sqrt 2)).comp x hdiv
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (y ^ 2 / 2))
      (Real.exp (x ^ 2 / 2) * x) x := by
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      convert (hasDerivAt_pow 2 x).div_const 2 using 1
      simp
    exact (Real.hasDerivAt_exp (x ^ 2 / 2)).comp x hsq
  have hprod := (herf.const_mul (Real.sqrt Real.pi / Real.sqrt 2)).mul hexp
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsqrt_two : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hexp_cancel : Real.exp (-(x / Real.sqrt 2) ^ 2) * Real.exp (x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    have hzero : -(x / Real.sqrt 2) ^ 2 + x ^ 2 / 2 = 0 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [hzero, Real.exp_zero]
  convert hprod using 1
  · ext y
    rfl
  calc
    1 + x * ((Real.sqrt Real.pi / Real.sqrt 2) * TauCeti.Real.erf (x / Real.sqrt 2) *
        Real.exp (x ^ 2 / 2))
      = ((Real.sqrt Real.pi / Real.sqrt 2) *
          ((2 / Real.sqrt Real.pi) * (1 / Real.sqrt 2))) *
          (Real.exp (-(x / Real.sqrt 2) ^ 2) * Real.exp (x ^ 2 / 2)) +
        (Real.sqrt Real.pi / Real.sqrt 2) * TauCeti.Real.erf (x / Real.sqrt 2) *
          (Real.exp (x ^ 2 / 2) * x) := by
          rw [hexp_cancel]
          field_simp [hsqrt_pi, hsqrt_two]
          rw [mul_add, Real.mul_self_sqrt (by norm_num)]
          ring
    _ = (Real.sqrt Real.pi / Real.sqrt 2) *
          (2 / Real.sqrt Real.pi * Real.exp (-(x / Real.sqrt 2) ^ 2) * (1 / Real.sqrt 2)) *
          Real.exp (x ^ 2 / 2) +
        (Real.sqrt Real.pi / Real.sqrt 2) * TauCeti.Real.erf (x / Real.sqrt 2) *
          (Real.exp (x ^ 2 / 2) * x) := by
          ring

private lemma evenDerivPowerSum_eq_erfExpAux (x : ℝ) :
    evenDerivPowerSum x = erfExpAux x := by
  let phi : ℝ → ℝ := fun y ↦ (evenDerivPowerSum y - erfExpAux y) * Real.exp (-y ^ 2 / 2)
  have hderiv : ∀ y : ℝ, HasDerivAt phi 0 y := by
    intro y
    have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2 / 2))
        (Real.exp (-y ^ 2 / 2) * (-y)) y := by
      have harg : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / 2) (-y) y := by
        convert ((hasDerivAt_pow 2 y).neg).div_const 2 using 1
        simp
        ring
      exact (Real.hasDerivAt_exp (-y ^ 2 / 2)).comp y harg
    have hmul := ((hasDerivAt_evenDerivPowerSum y).sub (hasDerivAt_erfExpAux y)).mul hexp
    dsimp only [Pi.sub_apply] at hmul
    have hzero : ((1 + y * evenDerivPowerSum y) - (1 + y * erfExpAux y)) * Real.exp (-y ^ 2 / 2) +
        (evenDerivPowerSum y - erfExpAux y) * (Real.exp (-y ^ 2 / 2) * -y) = 0 := by
      ring
    rwa [hzero] at hmul
  have hconst : phi x = phi 0 := is_const_of_deriv_eq_zero
    (fun y ↦ (hderiv y).differentiableAt) (fun y ↦ (hderiv y).deriv) x 0
  have hphi0 : phi 0 = 0 := by simp [phi, evenDerivPowerSum_zero, erfExpAux_zero]
  rw [hphi0] at hconst
  have hexp_ne : Real.exp (-x ^ 2 / 2) ≠ 0 := Real.exp_ne_zero _
  exact sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_right hexp_ne)

private lemma continuous_erfExpAux : Continuous erfExpAux :=
  (continuous_const.mul (TauCeti.Real.continuous_erf.comp (continuous_id.div_const _))).mul
    (Real.continuous_exp.comp ((continuous_pow 2).div_const _))

private lemma tsum_evenSeriesTerm_eq_integral (b : ℝ) :
    (∑' m : ℕ, evenSeriesTerm b m) =
      (Real.sqrt Real.pi / Real.sqrt 2) *
        ∫ t in (0 : ℝ)..b, TauCeti.Real.erf (t / Real.sqrt 2) * Real.exp (t ^ 2 / 2) := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ by
      rw [← evenDerivPowerSum_eq_erfExpAux t]
      exact hasDerivAt_evenPowerSum t)
    (continuous_erfExpAux.intervalIntegrable 0 b)
  rw [evenPowerSum_zero, sub_zero] at hint
  have hconst : (∫ t in (0 : ℝ)..b, erfExpAux t) =
      (Real.sqrt Real.pi / Real.sqrt 2) *
        ∫ t in (0 : ℝ)..b, TauCeti.Real.erf (t / Real.sqrt 2) * Real.exp (t ^ 2 / 2) := by
    simp only [erfExpAux, mul_assoc, intervalIntegral.integral_const_mul]
  rw [← hconst, hint]
  rfl

private lemma tsum_gammaSeriesTerm_eq {θ : ℝ} (hθ : θ ≠ 0) (b : ℝ) :
    (1 / (2 * θ)) * ∑' i : ℕ, gammaSeriesTerm b i =
      (Real.sqrt Real.pi / (θ * Real.sqrt 2)) *
        ∫ t in (0 : ℝ)..b, (1 + TauCeti.Real.erf (t / Real.sqrt 2)) * Real.exp (t ^ 2 / 2) := by
  have heven_fun : (fun m : ℕ ↦ (1 / (2 * θ)) * gammaSeriesTerm b (2 * m)) =
      fun m : ℕ ↦ (Real.sqrt Real.pi / (θ * Real.sqrt 2)) * oddSeriesTerm b m :=
    funext (gammaSeriesTerm_even hθ b)
  have hodd_fun : (fun m : ℕ ↦ (1 / (2 * θ)) * gammaSeriesTerm b (2 * m + 1)) =
      fun m : ℕ ↦ (1 / θ) * evenSeriesTerm b m :=
    funext (gammaSeriesTerm_odd hθ b)
  have heven_sum : Summable fun m : ℕ ↦ (1 / (2 * θ)) * gammaSeriesTerm b (2 * m) := by
    rw [heven_fun]
    exact (summable_oddSeriesTerm b).mul_left (Real.sqrt Real.pi / (θ * Real.sqrt 2))
  have hodd_sum : Summable fun m : ℕ ↦ (1 / (2 * θ)) * gammaSeriesTerm b (2 * m + 1) := by
    rw [hodd_fun]
    exact (summable_evenSeriesTerm b).mul_left (1 / θ)
  have hsplit : (∑' i : ℕ, (1 / (2 * θ)) * gammaSeriesTerm b i) =
      (∑' m : ℕ, (1 / (2 * θ)) * gammaSeriesTerm b (2 * m)) +
        ∑' m : ℕ, (1 / (2 * θ)) * gammaSeriesTerm b (2 * m + 1) :=
    (hasSum_even_add_odd heven_sum hodd_sum).tsum_eq
  have hodd_eval : (∑' m : ℕ, (1 / (2 * θ)) * gammaSeriesTerm b (2 * m)) =
      (Real.sqrt Real.pi / (θ * Real.sqrt 2)) * ∫ t in (0 : ℝ)..b, Real.exp (t ^ 2 / 2) := by
    rw [heven_fun, tsum_mul_left, tsum_oddSeriesTerm_eq_integral]
  have heven_eval : (∑' m : ℕ, (1 / (2 * θ)) * gammaSeriesTerm b (2 * m + 1)) =
      (Real.sqrt Real.pi / (θ * Real.sqrt 2)) *
        ∫ t in (0 : ℝ)..b, TauCeti.Real.erf (t / Real.sqrt 2) * Real.exp (t ^ 2 / 2) := by
    rw [hodd_fun, tsum_mul_left, tsum_evenSeriesTerm_eq_integral, ← mul_assoc,
      show (1 / θ) * (Real.sqrt Real.pi / Real.sqrt 2) =
        Real.sqrt Real.pi / (θ * Real.sqrt 2) by ring]
  have hint_exp : IntervalIntegrable (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) volume 0 b :=
    (Real.continuous_exp.comp ((continuous_pow 2).div_const 2)).intervalIntegrable 0 b
  have hint_erf : IntervalIntegrable
      (fun t : ℝ ↦ TauCeti.Real.erf (t / Real.sqrt 2) * Real.exp (t ^ 2 / 2)) volume 0 b :=
    ((TauCeti.Real.continuous_erf.comp (continuous_id.div_const _)).mul
      (Real.continuous_exp.comp ((continuous_pow 2).div_const 2))).intervalIntegrable 0 b
  have hsum_int :
      (∫ t in (0 : ℝ)..b, Real.exp (t ^ 2 / 2)) +
        ∫ t in (0 : ℝ)..b, TauCeti.Real.erf (t / Real.sqrt 2) * Real.exp (t ^ 2 / 2) =
        ∫ t in (0 : ℝ)..b, (1 + TauCeti.Real.erf (t / Real.sqrt 2)) * Real.exp (t ^ 2 / 2) := by
    rw [← intervalIntegral.integral_add hint_exp hint_erf]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  calc
    (1 / (2 * θ)) * ∑' i : ℕ, gammaSeriesTerm b i
      = ∑' i : ℕ, (1 / (2 * θ)) * gammaSeriesTerm b i :=
        (tsum_mul_left (a := 1 / (2 * θ)) (f := gammaSeriesTerm b)).symm
    _ = (∑' m : ℕ, (1 / (2 * θ)) * gammaSeriesTerm b (2 * m)) +
          ∑' m : ℕ, (1 / (2 * θ)) * gammaSeriesTerm b (2 * m + 1) := hsplit
    _ = (Real.sqrt Real.pi / (θ * Real.sqrt 2)) *
          ((∫ t in (0 : ℝ)..b, Real.exp (t ^ 2 / 2)) +
            ∫ t in (0 : ℝ)..b, TauCeti.Real.erf (t / Real.sqrt 2) * Real.exp (t ^ 2 / 2)) := by
          rw [hodd_eval, heven_eval, mul_add]
    _ = (Real.sqrt Real.pi / (θ * Real.sqrt 2)) *
          ∫ t in (0 : ℝ)..b, (1 + TauCeti.Real.erf (t / Real.sqrt 2)) * Real.exp (t ^ 2 / 2) := by
          rw [hsum_int]

end Internal

public section

/-! ### 1. Standardized 1D Ornstein–Uhlenbeck mean hitting time -/

section OUMeanHittingTime

/-- Mean first-exit time of a standardized one-dimensional Ornstein–Uhlenbeck process starting at
the origin with mean-reversion rate `θ` across a barrier at level `b`, given in integral form via
the error function `TauCeti.Real.erf`. -/
def ouMeanHittingTime (θ b : ℝ) : ℝ :=
  (Real.sqrt Real.pi / (θ * Real.sqrt 2)) *
    ∫ t in (0 : ℝ)..b, (1 + TauCeti.Real.erf (t / Real.sqrt 2)) * Real.exp (t ^ 2 / 2)

/-- Defining integral formula for `ouMeanHittingTime`. -/
theorem ouMeanHittingTime_def (θ b : ℝ) :
    ouMeanHittingTime θ b =
      (Real.sqrt Real.pi / (θ * Real.sqrt 2)) *
        ∫ t in (0 : ℝ)..b, (1 + TauCeti.Real.erf (t / Real.sqrt 2)) * Real.exp (t ^ 2 / 2) := by
  rfl

/-- At barrier level `b = 0`, the standardized Ornstein–Uhlenbeck mean hitting time vanishes. -/
@[simp, grind =]
theorem ouMeanHittingTime_zero (θ : ℝ) : ouMeanHittingTime θ 0 = 0 := by
  simp [ouMeanHittingTime]

/-- Derivative of `b ↦ ouMeanHittingTime θ b` with respect to the barrier level `b`. -/
theorem hasDerivAt_ouMeanHittingTime (θ b : ℝ) :
    HasDerivAt (ouMeanHittingTime θ)
      ((Real.sqrt Real.pi / (θ * Real.sqrt 2)) *
        ((1 + TauCeti.Real.erf (b / Real.sqrt 2)) * Real.exp (b ^ 2 / 2))) b := by
  have hint := intervalIntegral.integral_hasDerivAt_right
    (continuous_ouIntegrand.intervalIntegrable 0 b)
    (continuous_ouIntegrand.stronglyMeasurableAtFilter _ _)
    continuous_ouIntegrand.continuousAt
  have hmul := hint.const_mul (Real.sqrt Real.pi / (θ * Real.sqrt 2))
  change HasDerivAt (fun y ↦ ouMeanHittingTime θ y) _ b
  simpa only [ouMeanHittingTime, ouIntegrand] using hmul

/-- Continuity of the mean hitting time `b ↦ ouMeanHittingTime θ b`. -/
theorem continuous_ouMeanHittingTime (θ : ℝ) : Continuous (ouMeanHittingTime θ) :=
  continuous_iff_continuousAt.mpr fun b ↦ (hasDerivAt_ouMeanHittingTime θ b).continuousAt

/-- Strict monotonicity of `b ↦ ouMeanHittingTime θ b` on `ℝ` for positive mean-reversion rate
`θ > 0`. -/
theorem strictMono_ouMeanHittingTime {θ : ℝ} (hθ : 0 < θ) :
    StrictMono (ouMeanHittingTime θ) := by
  refine strictMono_of_deriv_pos fun b ↦ ?_
  rw [(hasDerivAt_ouMeanHittingTime θ b).deriv]
  have hc : 0 < Real.sqrt Real.pi / (θ * Real.sqrt 2) := by positivity
  exact mul_pos hc (ouIntegrand_pos b)

/-- Strict monotonicity of `b ↦ ouMeanHittingTime θ b` on `[0, ∞)` for positive mean-reversion
rate `θ > 0`. -/
theorem strictMonoOn_ouMeanHittingTime {θ : ℝ} (hθ : 0 < θ) :
    StrictMonoOn (ouMeanHittingTime θ) (Set.Ici 0) :=
  (strictMono_ouMeanHittingTime hθ).strictMonoOn (Set.Ici 0)

/-- Positivity of `ouMeanHittingTime θ b` for `θ > 0` and positive barrier level `b > 0`. -/
theorem ouMeanHittingTime_pos {θ b : ℝ} (hθ : 0 < θ) (hb : 0 < b) :
    0 < ouMeanHittingTime θ b := by
  simpa using strictMono_ouMeanHittingTime hθ hb

/-- Linear lower bound on `ouMeanHittingTime θ b` for `θ > 0` and `b ≥ 0`. -/
theorem linear_le_ouMeanHittingTime {θ b : ℝ} (hθ : 0 < θ) (hb : 0 ≤ b) :
    (Real.sqrt Real.pi / (θ * Real.sqrt 2)) * b ≤ ouMeanHittingTime θ b := by
  have hint : b ≤ ∫ t in (0 : ℝ)..b, ouIntegrand t := by
    have hmono := intervalIntegral.integral_mono_on hb
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      (continuous_ouIntegrand.intervalIntegrable 0 b)
      fun t ht ↦ one_le_ouIntegrand ht.1
    simpa using hmono
  have hc : 0 < Real.sqrt Real.pi / (θ * Real.sqrt 2) := by positivity
  calc
    (Real.sqrt Real.pi / (θ * Real.sqrt 2)) * b
      ≤ (Real.sqrt Real.pi / (θ * Real.sqrt 2)) * ∫ t in (0 : ℝ)..b, ouIntegrand t :=
        mul_le_mul_of_nonneg_left hint hc.le
    _ = ouMeanHittingTime θ b := by rfl

/-- Divergence of `ouMeanHittingTime θ b` to `+∞` as `b → +∞` for `θ > 0`. -/
theorem tendsto_ouMeanHittingTime_atTop {θ : ℝ} (hθ : 0 < θ) :
    Filter.Tendsto (ouMeanHittingTime θ) Filter.atTop Filter.atTop := by
  have hc : 0 < Real.sqrt Real.pi / (θ * Real.sqrt 2) := by positivity
  have hlin : Filter.Tendsto (fun b : ℝ ↦ (Real.sqrt Real.pi / (θ * Real.sqrt 2)) * b)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop hc
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with b hb
  exact linear_le_ouMeanHittingTime hθ hb

/-- Existence and uniqueness of a positive contour barrier radius `b > 0` achieving any target
return period `t_r > 0` for `θ > 0`. -/
theorem existsUnique_ouMeanHittingTime_eq {θ t_r : ℝ} (hθ : 0 < θ) (ht_r : 0 < t_r) :
    ∃! b : ℝ, 0 < b ∧ ouMeanHittingTime θ b = t_r := by
  have hmem : t_r ∈ Set.Ici (ouMeanHittingTime θ 0) := by
    rw [ouMeanHittingTime_zero]
    exact ht_r.le
  obtain ⟨b, hb_nonneg, hb_eq⟩ :=
    intermediate_value_Ici (continuous_ouMeanHittingTime θ).continuousOn
      (tendsto_ouMeanHittingTime_atTop hθ) hmem
  have hb_pos : 0 < b := by
    refine lt_of_le_of_ne hb_nonneg ?_
    rintro rfl
    rw [ouMeanHittingTime_zero] at hb_eq
    linarith
  refine ⟨b, ⟨hb_pos, hb_eq⟩, ?_⟩
  rintro b' ⟨_, hb'_eq⟩
  exact (strictMono_ouMeanHittingTime hθ).injective (hb'_eq.trans hb_eq.symm)

end OUMeanHittingTime

/-! ### 2. Gamma-function series representation of `ouMeanHittingTime` -/

section GammaSeries

/-- Gamma-function series representation of the standardized one-dimensional Ornstein–Uhlenbeck
mean hitting time for any `θ > 0` and `b : ℝ`. -/
theorem ouMeanHittingTime_eq_tsum_gamma {θ : ℝ} (hθ : 0 < θ) (b : ℝ) :
    ouMeanHittingTime θ b =
      (1 / (2 * θ)) * ∑' i : ℕ, ((Real.sqrt 2 * b) ^ (i + 1) / ((i + 1).factorial : ℝ)) *
        Real.Gamma (((i + 1 : ℕ) : ℝ) / 2) := by
  simpa only [ouMeanHittingTime, gammaSeriesTerm] using (tsum_gammaSeriesTerm_eq hθ.ne' b).symm

end GammaSeries

/-! ### 3. Comparison with discrete i.i.d. normal contours and crossing return period -/

section IIDComparison

/-- Contour radius $C_e(u) = \Phi^{-1}(1 - \Delta t / t_r)$ for the discrete i.i.d. standard
normal model with time step `dt` and target return period `tr`. -/
def iidNormalContourRadius (dt tr : ℝ) : ℝ :=
  Real.sqrt 2 * Real.erfInv (1 - 2 * dt / tr)

/-- Defining formula for `iidNormalContourRadius`. -/
theorem iidNormalContourRadius_def (dt tr : ℝ) :
    iidNormalContourRadius dt tr = Real.sqrt 2 * Real.erfInv (1 - 2 * dt / tr) := by
  rfl

/-- For `0 < dt` and `2 * dt < tr`, the discrete i.i.d. normal contour radius is strictly
positive. -/
theorem iidNormalContourRadius_pos {dt tr : ℝ} (hdt : 0 < dt) (htr : 2 * dt < tr) :
    0 < iidNormalContourRadius dt tr := by
  have htr_pos : 0 < tr := by linarith
  have hmem : 1 - 2 * dt / tr ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · rw [sub_pos, div_lt_one htr_pos]
      exact htr
    · have : 0 < 2 * dt / tr := by positivity
      linarith
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.erfInv_pos_iff.mpr hmem)

/-- Standard normal upper tail evaluation
$Q(C_e(u)) = 1 - \Phi(C_e(u)) = \Delta t / t_r$ for `0 < dt` and `2 * dt < tr`. -/
theorem gaussianQ_iidNormalContourRadius {dt tr : ℝ} (hdt : 0 < dt) (htr : 2 * dt < tr) :
    ProbabilityTheory.gaussianQ (iidNormalContourRadius dt tr) = dt / tr := by
  have htr_pos : 0 < tr := by linarith
  have hmem : 1 - 2 * dt / tr ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨?_, ?_⟩
    · have : 2 * dt / tr < 1 := (div_lt_one htr_pos).mpr htr
      linarith
    · have : 0 < 2 * dt / tr := by positivity
      linarith
  have hsqrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have herf : TauCeti.Real.erf (iidNormalContourRadius dt tr / Real.sqrt 2) = 1 - 2 * dt / tr := by
    rw [iidNormalContourRadius, mul_div_cancel_left₀ _ hsqrt2, Real.erf_erfInv hmem]
  rw [ProbabilityTheory.gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def, herf]
  ring

/-- Exact exceedance return-period identity
`dt / (1 - cdf (gaussianReal 0 1) (iidNormalContourRadius dt tr)) = tr` for `0 < dt` and
`2 * dt < tr`. -/
theorem one_sub_cdf_gaussianReal_iidNormalContourRadius {dt tr : ℝ}
    (hdt : 0 < dt) (htr : 2 * dt < tr) :
    dt / (1 - ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
      (iidNormalContourRadius dt tr)) = tr := by
  have htr_pos : 0 < tr := by linarith
  rw [← ProbabilityTheory.gaussianQ_eq_one_sub_cdf, gaussianQ_iidNormalContourRadius hdt htr]
  field_simp [hdt.ne', htr_pos.ne']

/-- Large-radius asymptotic approximation $\Delta t \sqrt{2\pi}\,R\,e^{R^2 / 2}$ to the discrete
i.i.d. return period $\Delta t / (1 - \Phi(R))$. -/
def asymptoticIIDReturnPeriod (dt R : ℝ) : ℝ :=
  dt * Real.sqrt (2 * Real.pi) * R * Real.exp (R ^ 2 / 2)

/-- Defining formula for `asymptoticIIDReturnPeriod`. -/
theorem asymptoticIIDReturnPeriod_def (dt R : ℝ) :
    asymptoticIIDReturnPeriod dt R =
      dt * Real.sqrt (2 * Real.pi) * R * Real.exp (R ^ 2 / 2) := by
  rfl

/-- Large-radius asymptotic approximation $\frac{\sqrt{2\pi}\,e^{R^2 / 2}}{\theta R}$ to the
standardized Ornstein–Uhlenbeck mean hitting time $\mathbb{E}[\tau_{\Pi^+(u, R)}]$. -/
def asymptoticOUReturnPeriod (θ R : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * Real.exp (R ^ 2 / 2) / (θ * R)

/-- Defining formula for `asymptoticOUReturnPeriod`. -/
theorem asymptoticOUReturnPeriod_def (θ R : ℝ) :
    asymptoticOUReturnPeriod θ R =
      Real.sqrt (2 * Real.pi) * Real.exp (R ^ 2 / 2) / (θ * R) := by
  rfl

/-- Asymptotic crossing contour radius $R^* = (\theta \Delta t)^{-1/2}$ where the i.i.d. and
Ornstein–Uhlenbeck asymptotic return-period curves intersect. -/
def asymptoticCrossRadius (θ dt : ℝ) : ℝ :=
  1 / Real.sqrt (θ * dt)

/-- Defining formula for `asymptoticCrossRadius`. -/
theorem asymptoticCrossRadius_def (θ dt : ℝ) :
    asymptoticCrossRadius θ dt = 1 / Real.sqrt (θ * dt) := by
  rfl

/-- Positivity of the asymptotic crossing radius `asymptoticCrossRadius θ dt` for `θ > 0` and
`dt > 0`. -/
theorem asymptoticCrossRadius_pos {θ dt : ℝ} (hθ : 0 < θ) (hdt : 0 < dt) :
    0 < asymptoticCrossRadius θ dt := by
  rw [asymptoticCrossRadius]
  positivity

/-- Asymptotic crossing return period
$t_r^* = \sqrt{\frac{2\pi \Delta t}{\theta}} \exp\bigl(\frac{1}{2 \theta \Delta t}\bigr)$. -/
def asymptoticCrossReturnPeriod (θ dt : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * dt / θ) * Real.exp (1 / (2 * θ * dt))

/-- Defining formula for `asymptoticCrossReturnPeriod`. -/
theorem asymptoticCrossReturnPeriod_def (θ dt : ℝ) :
    asymptoticCrossReturnPeriod θ dt =
      Real.sqrt (2 * Real.pi * dt / θ) * Real.exp (1 / (2 * θ * dt)) := by
  rfl

/-- Positivity of `asymptoticCrossReturnPeriod θ dt` for `θ > 0` and `dt > 0`. -/
theorem asymptoticCrossReturnPeriod_pos {θ dt : ℝ} (hθ : 0 < θ) (hdt : 0 < dt) :
    0 < asymptoticCrossReturnPeriod θ dt := by
  rw [asymptoticCrossReturnPeriod]
  positivity

/-- Quadratic characterization of equality between the asymptotic i.i.d. and Ornstein–Uhlenbeck
return periods for `θ > 0` and `R > 0`. -/
theorem asymptoticIIDReturnPeriod_eq_asymptoticOUReturnPeriod_iff_sq
    {θ dt R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    asymptoticIIDReturnPeriod dt R = asymptoticOUReturnPeriod θ R ↔ θ * dt * R ^ 2 = 1 := by
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have hexp : Real.exp (R ^ 2 / 2) ≠ 0 := Real.exp_ne_zero _
  rw [asymptoticIIDReturnPeriod, asymptoticOUReturnPeriod, eq_div_iff (by positivity)]
  constructor
  · intro h
    have h1 : (Real.sqrt (2 * Real.pi) * Real.exp (R ^ 2 / 2)) * (θ * dt * R ^ 2) =
        (Real.sqrt (2 * Real.pi) * Real.exp (R ^ 2 / 2)) * 1 := by
      linarith [show dt * Real.sqrt (2 * Real.pi) * R * Real.exp (R ^ 2 / 2) * (θ * R) =
        (Real.sqrt (2 * Real.pi) * Real.exp (R ^ 2 / 2)) * (θ * dt * R ^ 2) by ring]
    exact mul_left_cancel₀ (mul_ne_zero hpi hexp) h1
  · intro h
    calc
      dt * Real.sqrt (2 * Real.pi) * R * Real.exp (R ^ 2 / 2) * (θ * R)
        = (Real.sqrt (2 * Real.pi) * Real.exp (R ^ 2 / 2)) * (θ * dt * R ^ 2) := by ring
      _ = Real.sqrt (2 * Real.pi) * Real.exp (R ^ 2 / 2) := by rw [h, mul_one]

/-- Equivalence between equality of the asymptotic i.i.d. and Ornstein–Uhlenbeck return periods
and `R = asymptoticCrossRadius θ dt` for `θ > 0`, `dt > 0`, and `R > 0`. -/
theorem asymptoticIIDReturnPeriod_eq_asymptoticOUReturnPeriod_iff
    {θ dt R : ℝ} (hθ : 0 < θ) (hdt : 0 < dt) (hR : 0 < R) :
    asymptoticIIDReturnPeriod dt R = asymptoticOUReturnPeriod θ R ↔
      R = asymptoticCrossRadius θ dt := by
  rw [asymptoticIIDReturnPeriod_eq_asymptoticOUReturnPeriod_iff_sq hθ hR,
    asymptoticCrossRadius]
  have hsqrt : 0 < Real.sqrt (θ * dt) := Real.sqrt_pos.mpr (by positivity)
  constructor
  · intro h
    have hsq : (R * Real.sqrt (θ * dt)) ^ 2 = (1 : ℝ) ^ 2 := by
      calc
        (R * Real.sqrt (θ * dt)) ^ 2 = R ^ 2 * Real.sqrt (θ * dt) ^ 2 := by ring
        _ = R ^ 2 * (θ * dt) := by rw [Real.sq_sqrt (by positivity)]
        _ = θ * dt * R ^ 2 := by ring
        _ = 1 ^ 2 := by rw [h, one_pow]
    have hprod : R * Real.sqrt (θ * dt) = 1 :=
      (sq_eq_sq₀ (by positivity) zero_le_one).mp hsq
    exact eq_one_div_of_mul_eq_one_left hprod
  · rintro rfl
    rw [one_div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hθ.ne', hdt.ne']

/-- Evaluation of `asymptoticIIDReturnPeriod` at `R = asymptoticCrossRadius θ dt`. -/
theorem asymptoticIIDReturnPeriod_asymptoticCrossRadius
    {θ dt : ℝ} (hθ : 0 < θ) (hdt : 0 < dt) :
    asymptoticIIDReturnPeriod dt (asymptoticCrossRadius θ dt) =
      asymptoticCrossReturnPeriod θ dt := by
  rw [asymptoticIIDReturnPeriod, asymptoticCrossRadius, asymptoticCrossReturnPeriod]
  have hexp_arg : (1 / Real.sqrt (θ * dt)) ^ 2 / 2 = 1 / (2 * θ * dt) := by
    rw [one_div_pow, Real.sq_sqrt (by positivity)]
    ring
  have hcoeff : dt * Real.sqrt (2 * Real.pi) * (1 / Real.sqrt (θ * dt)) =
      Real.sqrt (2 * Real.pi * dt / θ) := by
    have hlhs_nonneg : 0 ≤ dt * Real.sqrt (2 * Real.pi) * (1 / Real.sqrt (θ * dt)) := by positivity
    have hrhs_nonneg : 0 ≤ Real.sqrt (2 * Real.pi * dt / θ) := Real.sqrt_nonneg _
    refine (sq_eq_sq₀ hlhs_nonneg hrhs_nonneg).mp ?_
    rw [mul_pow, mul_pow, one_div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    field_simp [hθ.ne', hdt.ne']
  rw [hexp_arg, hcoeff]

/-- Evaluation of `asymptoticOUReturnPeriod` at `R = asymptoticCrossRadius θ dt`. -/
theorem asymptoticOUReturnPeriod_asymptoticCrossRadius
    {θ dt : ℝ} (hθ : 0 < θ) (hdt : 0 < dt) :
    asymptoticOUReturnPeriod θ (asymptoticCrossRadius θ dt) =
      asymptoticCrossReturnPeriod θ dt := by
  have heq := (asymptoticIIDReturnPeriod_eq_asymptoticOUReturnPeriod_iff hθ hdt
    (asymptoticCrossRadius_pos hθ hdt)).mpr rfl
  exact heq.symm.trans (asymptoticIIDReturnPeriod_asymptoticCrossRadius hθ hdt)

private lemma lowerBound_asymptoticCrossReturnPeriod
    {θ dt : ℝ} (hθ : 0 < θ) (hdt_pos : 0 < dt) (hdt_le : dt ≤ 1) :
    Real.sqrt (Real.pi / (128 * θ ^ 5)) * (Real.sqrt dt)⁻¹ ≤
      asymptoticCrossReturnPeriod θ dt := by
  have hexp_half : 1 / (4 * θ * dt) ≤ Real.exp (1 / (4 * θ * dt)) := by
    linarith [Real.add_one_le_exp (1 / (4 * θ * dt))]
  have hexp : 1 / (16 * θ ^ 2 * dt ^ 2) ≤ Real.exp (1 / (2 * θ * dt)) := by
    have hsq : (1 / (4 * θ * dt)) ^ 2 ≤ Real.exp (1 / (4 * θ * dt)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hexp_half 2
    rw [← Real.exp_nat_mul] at hsq
    have hlhs : (1 / (4 * θ * dt)) ^ 2 = 1 / (16 * θ ^ 2 * dt ^ 2) := by ring
    have hrhs : (2 : ℕ) * (1 / (4 * θ * dt)) = 1 / (2 * θ * dt) := by
      push_cast
      field_simp [hθ.ne', hdt_pos.ne']
      ring
    rwa [hlhs, hrhs] at hsq
  have hmul : Real.sqrt (2 * Real.pi * dt / θ) * (1 / (16 * θ ^ 2 * dt ^ 2)) ≤
      asymptoticCrossReturnPeriod θ dt :=
    mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)
  refine le_trans ?_ hmul
  have hlhs_nonneg : 0 ≤ Real.sqrt (Real.pi / (128 * θ ^ 5)) * (Real.sqrt dt)⁻¹ := by positivity
  have hrhs_nonneg : 0 ≤ Real.sqrt (2 * Real.pi * dt / θ) * (1 / (16 * θ ^ 2 * dt ^ 2)) := by
    positivity
  refine (sq_le_sq₀ hlhs_nonneg hrhs_nonneg).mp ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hdt_pos.le,
    mul_pow, Real.sq_sqrt (by positivity), one_div_pow]
  have hdt_cube : dt ^ 3 ≤ dt := by
    calc
      dt ^ 3 = dt * dt ^ 2 := by ring
      _ ≤ dt * 1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdt_pos.le hdt_le 2) hdt_pos.le
      _ = dt := by ring
  have hrew1 : Real.pi / (128 * θ ^ 5) * dt⁻¹ = Real.pi / (128 * θ ^ 5 * dt) := by ring
  have hrew2 : 2 * Real.pi * dt / θ * (1 / (16 * θ ^ 2 * dt ^ 2) ^ 2) =
      Real.pi / (128 * θ ^ 5 * dt ^ 3) := by
    field_simp [hθ.ne', hdt_pos.ne']
    ring
  rw [hrew1, hrew2]
  exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
    (mul_le_mul_of_nonneg_left hdt_cube (by positivity))

/-- Divergence of the crossing return period $t_r^*$ to $+\infty$ as the sampling interval
$\Delta t \to 0^+$ for any fixed $\theta > 0$. -/
theorem tendsto_asymptoticCrossReturnPeriod_nhdsGT_zero {θ : ℝ} (hθ : 0 < θ) :
    Filter.Tendsto (asymptoticCrossReturnPeriod θ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hsqrt_tendsto : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Filter.Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using hcont
    · filter_upwards [self_mem_nhdsWithin] with dt hdt
      exact Real.sqrt_pos.mpr hdt
  have hinv_tendsto : Filter.Tendsto (fun dt : ℝ ↦ (Real.sqrt dt)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    hsqrt_tendsto.inv_tendsto_nhdsGT_zero
  have hlow_tendsto : Filter.Tendsto
      (fun dt : ℝ ↦ Real.sqrt (Real.pi / (128 * θ ^ 5)) * (Real.sqrt dt)⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
    hinv_tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by positivity))
  refine Filter.tendsto_atTop_mono' (nhdsWithin 0 (Set.Ioi 0)) ?_ hlow_tendsto
  have hIio : Set.Iio (1 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hIio] with dt hdt_pos hdt_lt
  exact lowerBound_asymptoticCrossReturnPeriod hθ hdt_pos hdt_lt.le

/-- Derivative of `θ ↦ asymptoticCrossReturnPeriod θ dt` with respect to `θ > 0` for `dt > 0`. -/
theorem hasDerivAt_asymptoticCrossReturnPeriod {θ dt : ℝ} (hθ : 0 < θ) (hdt : 0 < dt) :
    HasDerivAt (fun θ' ↦ asymptoticCrossReturnPeriod θ' dt)
      (-((1 / (2 * θ) + 1 / (2 * θ ^ 2 * dt)) * asymptoticCrossReturnPeriod θ dt)) θ := by
  have hsqrt : HasDerivAt (fun θ' : ℝ ↦ (Real.sqrt θ')⁻¹)
      (-(1 / (2 * θ)) * (Real.sqrt θ)⁻¹) θ := by
    have h1 := (Real.hasDerivAt_sqrt hθ.ne').inv (Real.sqrt_ne_zero'.mpr hθ)
    convert h1 using 1
    rw [Real.sq_sqrt hθ.le]
    field_simp [hθ.ne', Real.sqrt_ne_zero'.mpr hθ]
  have hexp : HasDerivAt (fun θ' : ℝ ↦ Real.exp (1 / (2 * θ' * dt)))
      (Real.exp (1 / (2 * θ * dt)) * (-(1 / (2 * θ ^ 2 * dt)))) θ := by
    have hlin : HasDerivAt (fun θ' : ℝ ↦ 2 * θ' * dt) (2 * dt) θ := by
      have heq : (fun θ' : ℝ ↦ 2 * θ' * dt) = fun θ' ↦ (2 * dt) * θ' := by
        ext θ'
        ring
      rw [heq]
      simpa using (hasDerivAt_id θ).const_mul (2 * dt)
    have hinv : HasDerivAt (fun θ' : ℝ ↦ 1 / (2 * θ' * dt)) (-(1 / (2 * θ ^ 2 * dt))) θ := by
      have h1 := hlin.inv (by positivity : 2 * θ * dt ≠ 0)
      convert h1 using 1
      · ext θ'
        exact one_div (2 * θ' * dt)
      · field_simp [hθ.ne', hdt.ne']
    exact (Real.hasDerivAt_exp (1 / (2 * θ * dt))).comp θ hinv
  have hprod := (hsqrt.const_mul (Real.sqrt (2 * Real.pi * dt))).mul hexp
  have hcongr : (fun θ' ↦ asymptoticCrossReturnPeriod θ' dt) =
      fun θ' ↦ (Real.sqrt (2 * Real.pi * dt) * (Real.sqrt θ')⁻¹) *
        Real.exp (1 / (2 * θ' * dt)) := by
    ext θ'
    rw [asymptoticCrossReturnPeriod, Real.sqrt_div (by positivity), div_eq_mul_inv]
  rw [hcongr]
  convert hprod using 1
  rw [asymptoticCrossReturnPeriod, Real.sqrt_div (by positivity), div_eq_mul_inv]
  ring

/-- Strictly negative derivative of `θ ↦ asymptoticCrossReturnPeriod θ dt` for `θ > 0` and
`dt > 0` ($\partial t_r^* / \partial \theta < 0$). -/
theorem hasDerivAt_asymptoticCrossReturnPeriod_neg {θ dt : ℝ} (hθ : 0 < θ) (hdt : 0 < dt) :
    deriv (fun θ' ↦ asymptoticCrossReturnPeriod θ' dt) θ < 0 := by
  rw [(hasDerivAt_asymptoticCrossReturnPeriod hθ hdt).deriv]
  have hpos1 : 0 < 1 / (2 * θ) + 1 / (2 * θ ^ 2 * dt) := by positivity
  have hpos2 : 0 < asymptoticCrossReturnPeriod θ dt :=
    asymptoticCrossReturnPeriod_pos hθ hdt
  linarith [mul_pos hpos1 hpos2]

/-- Strict antitonicity of `θ ↦ asymptoticCrossReturnPeriod θ dt` on `(0, ∞)` for `dt > 0`. -/
theorem strictAntiOn_asymptoticCrossReturnPeriod {dt : ℝ} (hdt : 0 < dt) :
    StrictAntiOn (fun θ ↦ asymptoticCrossReturnPeriod θ dt) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro θ hθ
    exact (hasDerivAt_asymptoticCrossReturnPeriod hθ hdt).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Ioi] at hθ
    exact hasDerivAt_asymptoticCrossReturnPeriod_neg hθ hdt

end IIDComparison

end

end Papers.arxiv_2305_09239

end

