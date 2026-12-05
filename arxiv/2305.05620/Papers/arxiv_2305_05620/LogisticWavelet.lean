module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Rządkowski, "Normalized logistic
   wavelets: Applications to COVID-19 data in Italy", arXiv:2305.05620 (v1),
   https://arxiv.org/abs/2305.05620v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SechBernoulliIntegral
public import Papers.arxiv_2305_05620.RiccatiLogistic
public import Papers.arxiv_2305_05620.WaveletTransform

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Logistic Wavelets and Admissibility

This module formalizes Section 2.2 ("Logistic wavelets", `logist_norm_gr.tex:131-212`) of
Grzegorz Rządkowski, "Normalized logistic wavelets: Applications to COVID-19 data in Italy"
(`arXiv:2305.05620v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2305_05620.stdLogistic`: the standard logistic function
  $x(t) = (1 + e^{-t})^{-1}$.
* `Papers.arxiv_2305_05620.iteratedDeriv_stdLogistic` and
  `Papers.arxiv_2305_05620.iteratedDeriv_stdLogistic_eq_sum`: Eulerian-number expansions for
  $x^{(n)}(t)$ ($n \ge 1$).
* `Papers.arxiv_2305_05620.bernoulli_odd_eq_zero`,
  `Papers.arxiv_2305_05620.bernoulli_even_values`,
  `Papers.arxiv_2305_05620.bernoulli_generating_powerSeries`, and
  `Papers.arxiv_2305_05620.hasSum_zeta_two_mul`: odd vanishing, explicit values, generating
  power series, and Euler's zeta identity for Bernoulli numbers.
* `Papers.arxiv_2305_05620.iteratedDeriv_inv_cosh_sq_eq_stdLogistic` and
  `Papers.arxiv_2305_05620.integral_sq_iteratedDeriv_stdLogistic`: Grosset--Veselov identity
  $\int_{\mathbb{R}} (x^{(n)}(t))^2\,dt = (-1)^{n-1} B_{2n} = |B_{2n}|$ for $n \ge 1$.
* `Papers.arxiv_2305_05620.logisticWavelet`,
  `Papers.arxiv_2305_05620.logisticWavelet_two`,
  `Papers.arxiv_2305_05620.integral_sq_logisticWavelet_eq_one`, and
  `Papers.arxiv_2305_05620.isAdmissibleWavelet_logisticWavelet`: the $L^2$-normalized logistic
  mother wavelets $\psi_n$ ($n \ge 2$), the explicit formula for $\psi_2$, unit $L^2$ norm,
  zero mean, exponential decay, and wavelet admissibility (contrasted with
  `Papers.arxiv_2305_05620.not_isAdmissibleWavelet_logisticWavelet_one`).
* `Papers.arxiv_2305_05620.logisticWaveletChild` and
  `Papers.arxiv_2305_05620.integral_sq_logisticWaveletChild_eq_one`: the dilated and
  translated family $\psi_n^{a,b}$ and preservation of unit $L^2$ normalization.

## Source correspondence

* Section 2.2 (`logist_norm_gr.tex:131-212`, `arXiv:2305.05620v1`):
  * Equation `(3b)` and `(3c)`: `stdLogistic`, `deriv_stdLogistic`, `iteratedDeriv_stdLogistic`,
    `iteratedDeriv_stdLogistic_eq_sum`.
  * Bernoulli properties and zeta values (`logist_norm_gr.tex:146-156`): `bernoulli_odd_eq_zero`,
    `bernoulli_even_values`, `bernoulli_generating_powerSeries`, `hasSum_zeta_two_mul`,
    `tsum_zeta_two_mul`.
  * Equations `(3d)`--`(3f)`: `iteratedDeriv_inv_cosh_sq_eq_stdLogistic`,
    `integral_sq_iteratedDeriv_stdLogistic`, `integral_sq_iteratedDeriv_stdLogistic_eq_abs`.
  * Equations `(3g)`--`(3h)` and admissibility: `logisticWavelet`, `logisticWavelet_two`,
    `logisticWavelet_two_eq_stdLogistic`, `integral_sq_logisticWavelet_eq_one`,
    `integral_logisticWavelet_eq_zero`, `integrable_weighted_logisticWavelet`,
    `isAdmissibleWavelet_logisticWavelet`.
  * Children wavelets (`logist_norm_gr.tex:191-194`): `logisticWaveletChild`,
    `integral_sq_logisticWaveletChild_eq_one`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2305_05620

/-! ### Standard logistic function and higher derivatives -/

/-- The standard logistic function $x(t) = (1 + e^{-t})^{-1}$, obtained by specializing
`logisticFun` to saturation level `1`, steepness `1`, and inflection time `0`. -/
noncomputable def stdLogistic (t : ℝ) : ℝ :=
  logisticFun 1 1 0 t

/-- Unapplied defining equation for `stdLogistic`. -/
theorem stdLogistic_def : stdLogistic = fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹ := by
  ext t
  simp [stdLogistic, logisticFun_apply]

/-- Pointwise defining equation for `stdLogistic`. -/
@[simp, grind =]
theorem stdLogistic_apply (t : ℝ) : stdLogistic t = (1 + Real.exp (-t))⁻¹ := by
  simp [stdLogistic, logisticFun_apply]

/-- Identification of `stdLogistic` with `logisticFun 1 1 0`. -/
theorem stdLogistic_eq_logisticFun : stdLogistic = logisticFun 1 1 0 := by
  rfl

/-- The standard logistic function is strictly positive everywhere on `ℝ`. -/
theorem stdLogistic_pos (t : ℝ) : 0 < stdLogistic t := by
  rw [stdLogistic_eq_logisticFun]
  exact logisticFun_pos one_pos 1 0 t

/-- The standard logistic function is strictly bounded above by `1` everywhere on `ℝ`. -/
theorem stdLogistic_lt_one (t : ℝ) : stdLogistic t < 1 := by
  rw [stdLogistic_eq_logisticFun]
  exact logisticFun_lt one_pos 1 0 t

private lemma one_sub_stdLogistic (t : ℝ) :
    1 - stdLogistic t = Real.exp (-t) * stdLogistic t := by
  rw [stdLogistic_apply]
  have hne : 1 + Real.exp (-t) ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- The standard logistic function is smooth (`ContDiff`) of every order on `ℝ`. -/
theorem contDiff_stdLogistic {m : WithTop ℕ∞} : ContDiff ℝ m stdLogistic := by
  rw [stdLogistic_eq_logisticFun]
  exact contDiff_logisticFun 1 1 0

/-- Derivative of `stdLogistic` via `HasDerivAt`: $x'(t) = x(t)(1 - x(t))$. -/
theorem hasDerivAt_stdLogistic (t : ℝ) :
    HasDerivAt stdLogistic (stdLogistic t * (1 - stdLogistic t)) t := by
  simpa [stdLogistic_eq_logisticFun] using hasDerivAt_logisticFun one_ne_zero 1 0 t

/-- First-order logistic differential equation $x'(t) = x(t)(1 - x(t))$ for `stdLogistic`. -/
theorem deriv_stdLogistic (t : ℝ) :
    deriv stdLogistic t = stdLogistic t * (1 - stdLogistic t) :=
  (hasDerivAt_stdLogistic t).deriv

/-- Hyperbolic secant identity $x'(2t) = \frac{1}{4}\mathrm{sech}^2 t$ for the
standard logistic function. -/
theorem deriv_stdLogistic_eq_quarter_inv_cosh_sq (t : ℝ) :
    deriv stdLogistic (2 * t) = (Real.cosh t)⁻¹ ^ 2 / 4 := by
  rw [deriv_stdLogistic, one_sub_stdLogistic, stdLogistic_apply, Real.cosh_eq]
  have hexp1 : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp2 : Real.exp t * Real.exp t = Real.exp (2 * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp3 : Real.exp (-(2 * t)) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp4 : Real.exp (-(2 * t)) * Real.exp (-t) * Real.exp (-t) =
      Real.exp (-(2 * t)) * Real.exp (-(2 * t)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hc : (Real.exp t + Real.exp (-t)) / 2 ≠ 0 := by positivity
  have hd : 1 + Real.exp (-(2 * t)) ≠ 0 := by positivity
  field_simp [hc, hd]
  calc
    Real.exp (-(2 * t)) * (Real.exp t + Real.exp (-t)) ^ 2 * 4
        = 4 * (Real.exp (-(2 * t)) * (Real.exp t * Real.exp t + 2 * (Real.exp t * Real.exp (-t)) +
            Real.exp (-t) * Real.exp (-t))) := by ring
    _ = 4 * (Real.exp (-(2 * t)) * Real.exp (2 * t) + 2 * Real.exp (-(2 * t)) +
          Real.exp (-(2 * t)) * Real.exp (-t) * Real.exp (-t)) := by
        rw [hexp2, hexp1]
        ring
    _ = 4 * (1 + 2 * Real.exp (-(2 * t)) + Real.exp (-(2 * t)) * Real.exp (-(2 * t))) := by
        rw [hexp3, hexp4]
    _ = 2 ^ 2 * (1 + Real.exp (-(2 * t))) ^ 2 := by ring

/-- Higher-order derivatives of `stdLogistic` in terms of Eulerian numbers: for $n \ge 1$,
$$x^{(n)}(t) = (-1)^n \sum_{k=0}^{n-1} \left\langle \begin{matrix} n \\ k \end{matrix}
\right\rangle x(t)^{k+1} (x(t) - 1)^{n-k}.$$ -/
theorem iteratedDeriv_stdLogistic {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    iteratedDeriv n stdLogistic t =
      (-1 : ℝ) ^ n * ∑ k ∈ Finset.range n,
        (Nat.eulerian n k : ℝ) * stdLogistic t ^ (k + 1) * (stdLogistic t - 1) ^ (n - k) := by
  simpa [stdLogistic_eq_logisticFun] using iteratedDeriv_logisticFun one_ne_zero 1 0 hn t

/-- Equivalent positive-factor Eulerian-number form for higher derivatives of `stdLogistic`: for
$n \ge 1$,
$$x^{(n)}(t) = \sum_{k=0}^{n-1} (-1)^k \left\langle \begin{matrix} n \\ k \end{matrix}
\right\rangle x(t)^{k+1} (1 - x(t))^{n-k}.$$ -/
theorem iteratedDeriv_stdLogistic_eq_sum {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    iteratedDeriv n stdLogistic t =
      ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * (Nat.eulerian n k : ℝ) * stdLogistic t ^ (k + 1) *
          (1 - stdLogistic t) ^ (n - k) := by
  rw [iteratedDeriv_stdLogistic hn t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have hsub : stdLogistic t - 1 = -(1 - stdLogistic t) := by ring
  rw [hsub, neg_pow (1 - stdLogistic t)]
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ k := by
    have hsum : n + (n - k) = 2 * (n - k) + k := by omega
    rw [← pow_add, hsum, pow_add, pow_mul]
    norm_num
  calc
    (-1 : ℝ) ^ n *
        ((Nat.eulerian n k : ℝ) * stdLogistic t ^ (k + 1) *
          ((-1 : ℝ) ^ (n - k) * (1 - stdLogistic t) ^ (n - k)))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k)) * (Nat.eulerian n k : ℝ) *
            stdLogistic t ^ (k + 1) * (1 - stdLogistic t) ^ (n - k) := by ring
    _ = (-1 : ℝ) ^ k * (Nat.eulerian n k : ℝ) * stdLogistic t ^ (k + 1) *
          (1 - stdLogistic t) ^ (n - k) := by rw [hpow]

/-- Explicit second derivative of `stdLogistic`: $x''(t) = x(t)(1 - x(t))(1 - 2x(t))$. -/
theorem iteratedDeriv_two_stdLogistic (t : ℝ) :
    iteratedDeriv 2 stdLogistic t =
      stdLogistic t * (1 - stdLogistic t) * (1 - 2 * stdLogistic t) := by
  rw [iteratedDeriv_stdLogistic_eq_sum (by omega : 1 ≤ 2) t, Finset.sum_range_succ,
    Finset.sum_range_one]
  have he0 : Nat.eulerian 2 0 = 1 := Nat.eulerian_succ_zero 1
  have he1 : Nat.eulerian 2 1 = 1 := Nat.eulerian_diag (by omega : 0 < 2)
  rw [he0, he1]
  simp only [pow_zero, pow_one, Nat.cast_one, one_mul, Nat.sub_zero, Nat.reduceSub]
  ring

private lemma stdLogistic_mul_one_sub_le_exp_neg_abs (t : ℝ) :
    stdLogistic t * (1 - stdLogistic t) ≤ Real.exp (-|t|) := by
  rw [one_sub_stdLogistic, stdLogistic_apply]
  have hsq_pos : 0 < (1 + Real.exp (-t)) ^ 2 := by positivity
  have heq : (1 + Real.exp (-t))⁻¹ * (Real.exp (-t) * (1 + Real.exp (-t))⁻¹) =
      Real.exp (-t) / (1 + Real.exp (-t)) ^ 2 := by
    rw [div_eq_mul_inv, sq, mul_inv]
    ring
  rw [heq, div_le_iff₀ hsq_pos]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have hge1 : 1 ≤ (1 + Real.exp (-t)) ^ 2 := by nlinarith [Real.exp_pos (-t)]
    nlinarith [Real.exp_pos (-t)]
  · rw [abs_of_nonpos ht, neg_neg]
    have hsq : Real.exp (-2 * t) ≤ (1 + Real.exp (-t)) ^ 2 := by
      have hprod : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      nlinarith [Real.exp_pos (-t)]
    have hmul : Real.exp t * Real.exp (-2 * t) = Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    nlinarith [Real.exp_pos t]

/-- Exponential decay bound for all derivatives of `stdLogistic` of order $m \ge 1$:
$|x^{(m)}(t)| \le m! \, e^{-|t|}$. -/
theorem abs_iteratedDeriv_stdLogistic_le {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    |iteratedDeriv m stdLogistic t| ≤ (m ! : ℝ) * Real.exp (-|t|) := by
  rw [iteratedDeriv_stdLogistic_eq_sum hm t]
  have hx0 : 0 ≤ stdLogistic t := (stdLogistic_pos t).le
  have hx1 : stdLogistic t ≤ 1 := (stdLogistic_lt_one t).le
  have h1x0 : 0 ≤ 1 - stdLogistic t := sub_nonneg.mpr hx1
  have h1x1 : 1 - stdLogistic t ≤ 1 := by linarith
  calc
    |∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.eulerian m k : ℝ) *
        stdLogistic t ^ (k + 1) * (1 - stdLogistic t) ^ (m - k)|
        ≤ ∑ k ∈ Finset.range m, |(-1 : ℝ) ^ k * (Nat.eulerian m k : ℝ) *
            stdLogistic t ^ (k + 1) * (1 - stdLogistic t) ^ (m - k)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range m, (Nat.eulerian m k : ℝ) * Real.exp (-|t|) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkn : k < m := Finset.mem_range.mp hk
        have habs : |(-1 : ℝ) ^ k * (Nat.eulerian m k : ℝ) *
            stdLogistic t ^ (k + 1) * (1 - stdLogistic t) ^ (m - k)| =
            (Nat.eulerian m k : ℝ) *
              (stdLogistic t ^ (k + 1) * (1 - stdLogistic t) ^ (m - k)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (pow_nonneg hx0 _),
            abs_of_nonneg (pow_nonneg h1x0 _), mul_assoc]
        rw [habs]
        have hp1 : stdLogistic t ^ (k + 1) ≤ stdLogistic t := by
          calc
            stdLogistic t ^ (k + 1) = stdLogistic t * stdLogistic t ^ k := by rw [pow_succ']
            _ ≤ stdLogistic t * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ hx0 hx1) hx0
            _ = stdLogistic t := mul_one _
        have hp2 : (1 - stdLogistic t) ^ (m - k) ≤ 1 - stdLogistic t := by
          have hsub : m - k = (m - k - 1) + 1 := by omega
          calc
            (1 - stdLogistic t) ^ (m - k)
                = (1 - stdLogistic t) * (1 - stdLogistic t) ^ (m - k - 1) := by
                  conv_lhs => rw [hsub, pow_succ']
            _ ≤ (1 - stdLogistic t) * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ h1x0 h1x1) h1x0
            _ = 1 - stdLogistic t := mul_one _
        have hprod : stdLogistic t ^ (k + 1) * (1 - stdLogistic t) ^ (m - k) ≤
            stdLogistic t * (1 - stdLogistic t) :=
          mul_le_mul hp1 hp2 (pow_nonneg h1x0 _) hx0
        exact mul_le_mul_of_nonneg_left
          (hprod.trans (stdLogistic_mul_one_sub_le_exp_neg_abs t)) (Nat.cast_nonneg _)
    _ = (∑ k ∈ Finset.range m, (Nat.eulerian m k : ℝ)) * Real.exp (-|t|) := by
        rw [← Finset.sum_mul]
    _ = (m ! : ℝ) * Real.exp (-|t|) := by
        have hsum : ∑ k ∈ Finset.range m, Nat.eulerian m k = m ! :=
          Nat.sum_eulerian_eq_factorial (by omega)
        exact_mod_cast congrArg (fun a : ℕ ↦ (a : ℝ) * Real.exp (-|t|)) hsum

private lemma integrableOn_singleton_zero (f : ℝ → ℝ) : IntegrableOn f {0} :=
  integrableOn_singleton (x := 0) (μ := volume)
    (hx := by rw [measure_singleton]; exact ENNReal.zero_lt_top)
    (hfx := eNorm_ne_top)

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ Real.exp (-c * |t|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hpos : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Ioi 0) :=
      exp_neg_integrableOn_Ioi 0 hc
    have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (s := Ioi 0) |>.mpr hpos
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
    rw [hpre] at hneg
    rw [← Iio_union_right, integrableOn_union]
    refine ⟨hneg.congr_fun (fun t ht ↦ ?_) measurableSet_Iio,
      integrableOn_singleton_zero _⟩
    simp only [Function.comp_apply, abs_of_neg ht, mul_neg]
  · exact (exp_neg_integrableOn_Ioi 0 hc).congr_fun
      (fun t ht ↦ by dsimp only; rw [abs_of_pos ht]) measurableSet_Ioi

/-- Every derivative of `stdLogistic` of order $m \ge 1$ is integrable on `ℝ`. -/
theorem integrable_iteratedDeriv_stdLogistic {m : ℕ} (hm : 1 ≤ m) :
    Integrable (iteratedDeriv m stdLogistic) := by
  have hcd : ContDiff ℝ (m : WithTop ℕ∞) stdLogistic := contDiff_stdLogistic
  have hmeas : AEStronglyMeasurable (iteratedDeriv m stdLogistic) volume :=
    (hcd.continuous_iteratedDeriv m le_rfl).aestronglyMeasurable
  refine ((integrable_exp_neg_mul_abs zero_lt_one).const_mul (m ! : ℝ)).mono' hmeas
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_iteratedDeriv_stdLogistic_le hm t

/-- For order $n = 1$, the first derivative of `stdLogistic` has unit integral
$\int_{\mathbb{R}} x'(t)\,dt = 1$ (and hence is not zero-mean). -/
theorem integral_deriv_stdLogistic_eq_one : ∫ t : ℝ, deriv stdLogistic t = 1 := by
  have hcd : ContDiff ℝ (1 : WithTop ℕ∞) stdLogistic := contDiff_stdLogistic
  have hderiv : ∀ t : ℝ, HasDerivAt stdLogistic (deriv stdLogistic t) t := fun t ↦
    (hcd.differentiable (by simp) t).hasDerivAt
  have hint : Integrable (deriv stdLogistic) := by
    refine (integrable_iteratedDeriv_stdLogistic le_rfl).congr
      (Filter.Eventually.of_forall fun t ↦ ?_)
    exact congrFun iteratedDeriv_one t
  have hbot : Tendsto stdLogistic atBot (𝓝 0) := by
    have hfun : stdLogistic = fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹ := stdLogistic_def
    rw [hfun]
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atBot atTop :=
      Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
    have hden : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-t)) atBot atTop :=
      tendsto_const_nhds.add_atTop hexp
    exact tendsto_inv_atTop_zero.comp hden
  have htop : Tendsto stdLogistic atTop (𝓝 1) := by
    have hfun : stdLogistic = fun t : ℝ ↦ (1 + Real.exp (-t))⁻¹ := stdLogistic_def
    rw [hfun]
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hden : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-t)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hexp
    simpa using hden.inv₀ (by norm_num)
  simpa using integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop

/-- For every order $n \ge 2$, the $n$-th derivative of `stdLogistic` has vanishing integral
$\int_{\mathbb{R}} x^{(n)}(t)\,dt = 0$. -/
theorem integral_iteratedDeriv_stdLogistic_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∫ t : ℝ, iteratedDeriv n stdLogistic t = 0 := by
  set m : ℕ := n - 1
  have hm : 1 ≤ m := by omega
  have hmn : m + 1 = n := by omega
  have hcd : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) stdLogistic := contDiff_stdLogistic
  have hderiv : ∀ t : ℝ,
      HasDerivAt (iteratedDeriv m stdLogistic) (iteratedDeriv n stdLogistic t) t := by
    intro t
    have hdiff : DifferentiableAt ℝ (iteratedDeriv m stdLogistic) t :=
      hcd.differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_self m) t
    have hval : deriv (iteratedDeriv m stdLogistic) t = iteratedDeriv n stdLogistic t := by
      rw [← hmn, iteratedDeriv_succ]
    rw [← hval]
    exact hdiff.hasDerivAt
  exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (integrable_iteratedDeriv_stdLogistic (by omega : 1 ≤ n))
    (integrable_iteratedDeriv_stdLogistic hm)

/-! ### Bernoulli numbers and Euler zeta identity -/

/-- Odd Bernoulli numbers above index `1` vanish: $B_n = 0$ for odd $n > 1$. -/
theorem bernoulli_odd_eq_zero {n : ℕ} (hn : Odd n) (hlt : 1 < n) : bernoulli n = 0 :=
  bernoulli_eq_zero_of_odd hn hlt

private lemma bernoulli_four_val : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four]

private lemma bernoulli_six_val : bernoulli 6 = 1 / 42 := by
  have hsum := sum_bernoulli 7
  simp only [show (7 : ℕ) ≠ 1 by decide, ite_false, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at hsum
  have h3 : bernoulli 3 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have h5 : bernoulli 5 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hc0 : (7 : ℕ).choose 0 = 1 := by decide
  have hc1 : (7 : ℕ).choose 1 = 7 := by decide
  have hc2 : (7 : ℕ).choose 2 = 21 := by decide
  have hc4 : (7 : ℕ).choose 4 = 35 := by decide
  have hc6 : (7 : ℕ).choose 6 = 7 := by decide
  rw [hc0, hc1, hc2, hc4, hc6, bernoulli_zero, bernoulli_one, bernoulli_two, h3,
    bernoulli_four_val, h5] at hsum
  linarith

private lemma bernoulli_eight_val : bernoulli 8 = -1 / 30 := by
  have hsum := sum_bernoulli 9
  simp only [show (9 : ℕ) ≠ 1 by decide, ite_false, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at hsum
  have h3 : bernoulli 3 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have h5 : bernoulli 5 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have h7 : bernoulli 7 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hc0 : (9 : ℕ).choose 0 = 1 := by decide
  have hc1 : (9 : ℕ).choose 1 = 9 := by decide
  have hc2 : (9 : ℕ).choose 2 = 36 := by decide
  have hc4 : (9 : ℕ).choose 4 = 126 := by decide
  have hc6 : (9 : ℕ).choose 6 = 84 := by decide
  have hc8 : (9 : ℕ).choose 8 = 9 := by decide
  rw [hc0, hc1, hc2, hc4, hc6, hc8, bernoulli_zero, bernoulli_one, bernoulli_two, h3,
    bernoulli_four_val, h5, bernoulli_six_val, h7] at hsum
  linarith

private lemma bernoulli_ten_val : bernoulli 10 = 5 / 66 := by
  have hsum := sum_bernoulli 11
  simp only [show (11 : ℕ) ≠ 1 by decide, ite_false, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at hsum
  have h3 : bernoulli 3 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have h5 : bernoulli 5 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have h7 : bernoulli 7 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have h9 : bernoulli 9 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hc0 : (11 : ℕ).choose 0 = 1 := by decide
  have hc1 : (11 : ℕ).choose 1 = 11 := by decide
  have hc2 : (11 : ℕ).choose 2 = 55 := by decide
  have hc4 : (11 : ℕ).choose 4 = 330 := by decide
  have hc6 : (11 : ℕ).choose 6 = 462 := by decide
  have hc8 : (11 : ℕ).choose 8 = 165 := by decide
  have hc10 : (11 : ℕ).choose 10 = 11 := by decide
  rw [hc0, hc1, hc2, hc4, hc6, hc8, hc10, bernoulli_zero, bernoulli_one, bernoulli_two, h3,
    bernoulli_four_val, h5, bernoulli_six_val, h7, bernoulli_eight_val, h9] at hsum
  linarith

private lemma bernoulli_twelve_val : bernoulli 12 = -691 / 2730 := by
  have hsum := sum_bernoulli 13
  simp only [show (13 : ℕ) ≠ 1 by decide, ite_false, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at hsum
  have h3 : bernoulli 3 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have h5 : bernoulli 5 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have h7 : bernoulli 7 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have h9 : bernoulli 9 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have h11 : bernoulli 11 = 0 := bernoulli_odd_eq_zero (by decide) (by decide)
  have hc0 : (13 : ℕ).choose 0 = 1 := by decide
  have hc1 : (13 : ℕ).choose 1 = 13 := by decide
  have hc2 : (13 : ℕ).choose 2 = 78 := by decide
  have hc4 : (13 : ℕ).choose 4 = 715 := by decide
  have hc6 : (13 : ℕ).choose 6 = 1716 := by decide
  have hc8 : (13 : ℕ).choose 8 = 1287 := by decide
  have hc10 : (13 : ℕ).choose 10 = 286 := by decide
  have hc12 : (13 : ℕ).choose 12 = 13 := by decide
  rw [hc0, hc1, hc2, hc4, hc6, hc8, hc10, hc12, bernoulli_zero, bernoulli_one, bernoulli_two, h3,
    bernoulli_four_val, h5, bernoulli_six_val, h7, bernoulli_eight_val, h9, bernoulli_ten_val,
    h11] at hsum
  linarith

/-- Classical Bernoulli numbers $B_0 = 1$, $B_1 = -1/2$, $B_2 = 1/6$, $B_4 = -1/30$,
$B_6 = 1/42$, $B_8 = -1/30$, $B_{10} = 5/66$, and $B_{12} = -691/2730$. -/
theorem bernoulli_even_values :
    bernoulli 0 = 1 ∧ bernoulli 1 = -1 / 2 ∧ bernoulli 2 = 1 / 6 ∧ bernoulli 4 = -1 / 30 ∧
      bernoulli 6 = 1 / 42 ∧ bernoulli 8 = -1 / 30 ∧ bernoulli 10 = 5 / 66 ∧
        bernoulli 12 = -691 / 2730 := by
  refine ⟨bernoulli_zero, bernoulli_one, ?_, bernoulli_four_val, bernoulli_six_val,
    bernoulli_eight_val, bernoulli_ten_val, bernoulli_twelve_val⟩
  rw [bernoulli_two]
  norm_num

/-- Exponential generating function identity for the Bernoulli numbers: as formal power series
over any commutative `ℚ`-algebra `A`,
$\left(\sum_{n=0}^{\infty} B_n \frac{\xi^n}{n!}\right)(e^{\xi} - 1) = \xi$. -/
theorem bernoulli_generating_powerSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    bernoulliPowerSeries A * (PowerSeries.exp A - 1) = PowerSeries.X :=
  bernoulliPowerSeries_mul_exp_sub_one A

/-- Euler's zeta identity as a `HasSum` statement for every integer $n \ge 1$. -/
theorem hasSum_zeta_two_mul {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦ 1 / (k : ℝ) ^ (2 * n))
      ((-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n) *
        (bernoulli (2 * n) : ℝ) / ((2 * n)! : ℝ)) :=
  hasSum_zeta_nat (by omega)

/-- Euler's zeta identity relating $\sum_{k=1}^{\infty} k^{-2n}$ to $B_{2n}$ for every integer
$n \ge 1$. -/
theorem tsum_zeta_two_mul {n : ℕ} (hn : 1 ≤ n) :
    ∑' k : ℕ, 1 / (k : ℝ) ^ (2 * n) =
      (-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (2 * n - 1) * Real.pi ^ (2 * n) *
        (bernoulli (2 * n) : ℝ) / ((2 * n)! : ℝ) :=
  (hasSum_zeta_two_mul hn).tsum_eq

/-! ### Grosset--Veselov normalization of logistic derivatives -/

/-- Relates the $(n - 1)$-th derivative of $u \mapsto (\cosh u)^{-2}$ to the $n$-th derivative
of `stdLogistic` at $2t$: for every $n \ge 1$,
$$\frac{d^{n-1}}{dt^{n-1}} (\cosh t)^{-2} = 2^{n+1} x^{(n)}(2t).$$ -/
theorem iteratedDeriv_inv_cosh_sq_eq_stdLogistic {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    iteratedDeriv (n - 1) (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2) t =
      (2 : ℝ) ^ (n + 1) * iteratedDeriv n stdLogistic (2 * t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
  have hfun : (fun u : ℝ ↦ (Real.cosh u)⁻¹ ^ 2) = fun u : ℝ ↦ 4 * deriv stdLogistic (2 * u) := by
    ext u
    rw [deriv_stdLogistic_eq_quarter_inv_cosh_sq]
    ring
  rw [hfun, iteratedDeriv_const_mul_field]
  have hd_cd : ContDiff ℝ k (deriv stdLogistic) := by
    have hcd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) stdLogistic := contDiff_stdLogistic
    exact (contDiff_succ_iff_deriv.mp hcd).2.2
  rw [iteratedDeriv_comp_const_mul hd_cd (2 : ℝ)]
  dsimp only
  simp only [iteratedDeriv_succ']
  have hpow : (4 : ℝ) * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1 + 1) := by
    rw [pow_add, pow_add]
    norm_num
    ring
  calc
    4 * ((2 : ℝ) ^ k * iteratedDeriv k (deriv stdLogistic) (2 * t))
        = (4 * (2 : ℝ) ^ k) * iteratedDeriv k (deriv stdLogistic) (2 * t) := by ring
    _ = (2 : ℝ) ^ (k + 1 + 1) * iteratedDeriv k (deriv stdLogistic) (2 * t) := by rw [hpow]

/-- Square-integrability of $x^{(n)}$ on `ℝ` for every order $n \ge 1$. -/
theorem integrable_sq_iteratedDeriv_stdLogistic {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun t : ℝ ↦ (iteratedDeriv n stdLogistic t) ^ 2) := by
  have hcosh := Real.integrable_sq_iteratedDeriv_inv_cosh_sq (n - 1)
  have hcongr : Integrable (fun t : ℝ ↦
      (2 : ℝ) ^ (2 * n + 2) * (iteratedDeriv n stdLogistic (2 * t)) ^ 2) := by
    refine hcosh.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [iteratedDeriv_inv_cosh_sq_eq_stdLogistic hn, mul_pow, ← pow_mul]
    congr 2
    ring
  have hscale : Integrable (fun t : ℝ ↦ (iteratedDeriv n stdLogistic (2 * t)) ^ 2) := by
    simpa [inv_mul_cancel_left₀ (pow_ne_zero (2 * n + 2) (two_ne_zero : (2 : ℝ) ≠ 0))] using
      hcongr.const_mul ((2 : ℝ) ^ (2 * n + 2))⁻¹
  exact (integrable_comp_mul_left_iff
    (g := fun t : ℝ ↦ (iteratedDeriv n stdLogistic t) ^ 2) two_ne_zero).mp hscale

/-- $L^2(\mathbb{R})$ norm identity for derivatives of `stdLogistic` via the Grosset--Veselov
formula: for every $n \ge 1$,
$$\int_{\mathbb{R}} (x^{(n)}(t))^2\,dt = (-1)^{n-1} B_{2n}.$$ -/
theorem integral_sq_iteratedDeriv_stdLogistic {n : ℕ} (hn : 1 ≤ n) :
    ∫ t : ℝ, (iteratedDeriv n stdLogistic t) ^ 2 =
      (-1 : ℝ) ^ (n - 1) * (bernoulli (2 * n) : ℝ) := by
  have hgv := Real.integral_sq_iteratedDeriv_inv_cosh_sq n hn
  have hcongr : (fun t : ℝ ↦ (iteratedDeriv (n - 1) (fun u ↦ (Real.cosh u)⁻¹ ^ 2) t) ^ 2) =
      fun t : ℝ ↦ (2 : ℝ) ^ (2 * n + 2) * (iteratedDeriv n stdLogistic (2 * t)) ^ 2 := by
    ext t
    rw [iteratedDeriv_inv_cosh_sq_eq_stdLogistic hn, mul_pow, ← pow_mul]
    congr 2
    ring
  rw [hcongr, integral_const_mul] at hgv
  have hcomp := Measure.integral_comp_mul_left
    (fun τ : ℝ ↦ (iteratedDeriv n stdLogistic τ) ^ 2) (2 : ℝ)
  rw [abs_of_pos (inv_pos.mpr (two_pos (α := ℝ))), smul_eq_mul] at hcomp
  rw [hcomp] at hgv
  have hpow : (2 : ℝ) ^ (2 * n + 2) * (2 : ℝ)⁻¹ = (2 : ℝ) ^ (2 * n + 1) := by
    rw [pow_add, mul_assoc, show (2 : ℝ) ^ 2 * (2 : ℝ)⁻¹ = 2 by norm_num, ← pow_succ]
  have hlhs : (2 : ℝ) ^ (2 * n + 1) * ∫ τ : ℝ, (iteratedDeriv n stdLogistic τ) ^ 2 =
      (2 : ℝ) ^ (2 * n + 1) * ((-1 : ℝ) ^ (n - 1) * (bernoulli (2 * n) : ℝ)) := by
    calc
      (2 : ℝ) ^ (2 * n + 1) * ∫ τ : ℝ, (iteratedDeriv n stdLogistic τ) ^ 2
          = (2 : ℝ) ^ (2 * n + 2) *
              ((2 : ℝ)⁻¹ * ∫ τ : ℝ, (iteratedDeriv n stdLogistic τ) ^ 2) := by
            rw [← mul_assoc, hpow]
      _ = (-1 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (2 * n + 1) * (bernoulli (2 * n) : ℝ) := hgv
      _ = (2 : ℝ) ^ (2 * n + 1) * ((-1 : ℝ) ^ (n - 1) * (bernoulli (2 * n) : ℝ)) := by ring
  exact mul_left_cancel₀ (pow_ne_zero (2 * n + 1) two_ne_zero) hlhs

/-- Absolute-value form of the $L^2(\mathbb{R})$ norm identity for derivatives of `stdLogistic`:
$$\int_{\mathbb{R}} (x^{(n)}(t))^2\,dt = |B_{2n}|$$
for every $n \ge 1$. -/
theorem integral_sq_iteratedDeriv_stdLogistic_eq_abs {n : ℕ} (hn : 1 ≤ n) :
    ∫ t : ℝ, (iteratedDeriv n stdLogistic t) ^ 2 = |(bernoulli (2 * n) : ℝ)| :=
  (integral_sq_iteratedDeriv_stdLogistic hn).trans (Real.abs_bernoulli_even_eq hn).symm

/-! ### Normalized logistic mother wavelets and children wavelets -/

/-- The $L^2(\mathbb{R})$-normalized logistic mother wavelet of order $n$, defined by
$\psi_n(t) = |B_{2n}|^{-1/2} x^{(n)}(t)$. -/
noncomputable def logisticWavelet (n : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt |(bernoulli (2 * n) : ℝ)|)⁻¹ * iteratedDeriv n stdLogistic t

/-- Unapplied defining equation for `logisticWavelet`. -/
theorem logisticWavelet_def (n : ℕ) :
    logisticWavelet n =
      fun t : ℝ ↦ (Real.sqrt |(bernoulli (2 * n) : ℝ)|)⁻¹ * iteratedDeriv n stdLogistic t := by
  rfl

/-- Pointwise defining equation for `logisticWavelet`. -/
@[simp, grind =]
theorem logisticWavelet_apply (n : ℕ) (t : ℝ) :
    logisticWavelet n t =
      (Real.sqrt |(bernoulli (2 * n) : ℝ)|)⁻¹ * iteratedDeriv n stdLogistic t := by
  rfl

/-- Representation of the second-order logistic mother wavelet $\psi_2$ in terms of
`stdLogistic`: $\psi_2(t) = \sqrt{30}\, x(t)(1 - x(t))(1 - 2x(t))$. -/
theorem logisticWavelet_two_eq_stdLogistic (t : ℝ) :
    logisticWavelet 2 t =
      Real.sqrt 30 * stdLogistic t * (1 - stdLogistic t) * (1 - 2 * stdLogistic t) := by
  rw [logisticWavelet_apply, iteratedDeriv_two_stdLogistic]
  have hb4 : (bernoulli 4 : ℝ) = -1 / 30 := by
    exact_mod_cast bernoulli_four_val
  have hsqrt : (Real.sqrt |(bernoulli (2 * 2) : ℝ)|)⁻¹ = Real.sqrt 30 := by
    rw [show 2 * 2 = 4 by norm_num, hb4]
    norm_num [Real.sqrt_inv]
  rw [hsqrt]
  ring

/-- Explicit exponential formula for the second-order logistic mother wavelet:
$$\psi_2(t) = \frac{\sqrt{30}\,(e^{-2t} - e^{-t})}{(1 + e^{-t})^3}.$$ -/
theorem logisticWavelet_two (t : ℝ) :
    logisticWavelet 2 t =
      Real.sqrt 30 * (Real.exp (-2 * t) - Real.exp (-t)) / (1 + Real.exp (-t)) ^ 3 := by
  rw [logisticWavelet_two_eq_stdLogistic, one_sub_stdLogistic, stdLogistic_apply]
  have hd : 1 + Real.exp (-t) ≠ 0 := by positivity
  have hexp : Real.exp (-t) * Real.exp (-t) = Real.exp (-(t * 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  field_simp [hd]
  calc
    Real.exp (-t) * (1 + Real.exp (-t) - 2)
        = Real.exp (-t) * Real.exp (-t) - Real.exp (-t) := by ring
    _ = Real.exp (-(t * 2)) - Real.exp (-t) := by rw [hexp]

/-- Every normalized logistic wavelet $\psi_n$ ($n \ge 1$) belongs to $L^2(\mathbb{R})$. -/
theorem memLp_two_logisticWavelet {n : ℕ} (hn : 1 ≤ n) :
    MemLp (logisticWavelet n) 2 volume := by
  have hcd : ContDiff ℝ (n : WithTop ℕ∞) stdLogistic := contDiff_stdLogistic
  have hcont : Continuous (logisticWavelet n) := by
    rw [logisticWavelet_def]
    exact continuous_const.mul (hcd.continuous_iteratedDeriv n le_rfl)
  rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
  have hfun : (fun t : ℝ ↦ logisticWavelet n t ^ 2) =
      fun t : ℝ ↦ |(bernoulli (2 * n) : ℝ)|⁻¹ * (iteratedDeriv n stdLogistic t) ^ 2 := by
    ext t
    rw [logisticWavelet_apply, mul_pow, inv_pow, Real.sq_sqrt (abs_nonneg _)]
  rw [hfun]
  exact (integrable_sq_iteratedDeriv_stdLogistic hn).const_mul _

/-- Unit $L^2(\mathbb{R})$ normalization $\int_{\mathbb{R}} \psi_n(t)^2\,dt = 1$ for every
$n \ge 1$. -/
theorem integral_sq_logisticWavelet_eq_one {n : ℕ} (hn : 1 ≤ n) :
    ∫ t : ℝ, logisticWavelet n t ^ 2 = 1 := by
  have hfun : (fun t : ℝ ↦ logisticWavelet n t ^ 2) =
      fun t : ℝ ↦ |(bernoulli (2 * n) : ℝ)|⁻¹ * (iteratedDeriv n stdLogistic t) ^ 2 := by
    ext t
    rw [logisticWavelet_apply, mul_pow, inv_pow, Real.sq_sqrt (abs_nonneg _)]
  rw [hfun, integral_const_mul, integral_sq_iteratedDeriv_stdLogistic_eq_abs hn]
  have hpos : 0 < |(bernoulli (2 * n) : ℝ)| := by
    rw [Real.abs_bernoulli_even_eq hn]
    exact Real.neg_one_pow_mul_bernoulli_even_pos hn
  exact inv_mul_cancel₀ hpos.ne'

/-- Zero mean $\int_{\mathbb{R}} \psi_n(t)\,dt = 0$ for every order $n \ge 2$. -/
theorem integral_logisticWavelet_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∫ t : ℝ, logisticWavelet n t = 0 := by
  have hfun : logisticWavelet n =
      fun t : ℝ ↦ (Real.sqrt |(bernoulli (2 * n) : ℝ)|)⁻¹ * iteratedDeriv n stdLogistic t :=
    logisticWavelet_def n
  rw [hfun, integral_const_mul, integral_iteratedDeriv_stdLogistic_eq_zero hn, mul_zero]

/-- Weighted $L^1$ integrability $\int_{\mathbb{R}} |\psi_n(t)|(1 + |t|)\,dt < \infty$ for
every $n \ge 1$. -/
theorem integrable_weighted_logisticWavelet {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun t : ℝ ↦ |logisticWavelet n t| * (1 + |t|) ^ (1 : ℝ)) := by
  have hcd : ContDiff ℝ (n : WithTop ℕ∞) stdLogistic := contDiff_stdLogistic
  have hcont : Continuous (fun t : ℝ ↦ |logisticWavelet n t| * (1 + |t|) ^ (1 : ℝ)) := by
    have hpsi : Continuous (logisticWavelet n) := by
      rw [logisticWavelet_def]
      exact continuous_const.mul (hcd.continuous_iteratedDeriv n le_rfl)
    exact hpsi.abs.mul
      ((continuous_const.add continuous_abs).rpow_const (fun _ ↦ Or.inr (by norm_num)))
  set C : ℝ := (Real.sqrt |(bernoulli (2 * n) : ℝ)|)⁻¹ * (n ! : ℝ) * 2
  refine ((integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  have hnn : 0 ≤ |logisticWavelet n t| * (1 + |t|) ^ (1 : ℝ) :=
    mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith [abs_nonneg t]) _)
  rw [Real.norm_of_nonneg hnn, Real.rpow_one, logisticWavelet_apply, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hdecay := abs_iteratedDeriv_stdLogistic_le hn t
  have hlin : 1 + |t| ≤ 2 * Real.exp (|t| / 2) := by
    have hexp := Real.add_one_le_exp (|t| / 2)
    linarith
  have hexp_mul : Real.exp (-|t|) * Real.exp (|t| / 2) = Real.exp (-(1 / 2 : ℝ) * |t|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (Real.sqrt |(bernoulli (2 * n) : ℝ)|)⁻¹ * |iteratedDeriv n stdLogistic t| * (1 + |t|)
        ≤ (Real.sqrt |(bernoulli (2 * n) : ℝ)|)⁻¹ * ((n ! : ℝ) * Real.exp (-|t|)) *
            (2 * Real.exp (|t| / 2)) := by
          gcongr
    _ = C * Real.exp (-(1 / 2 : ℝ) * |t|) := by
          dsimp [C]
          rw [← hexp_mul]
          ring

/-- Every normalized logistic wavelet $\psi_n$ of order $n \ge 2$ satisfies the wavelet
admissibility condition. -/
theorem isAdmissibleWavelet_logisticWavelet {n : ℕ} (hn : 2 ≤ n) :
    IsAdmissibleWavelet (logisticWavelet n) :=
  isAdmissibleWavelet_of_weighted_integrable
    (integral_logisticWavelet_eq_zero hn)
    (memLp_two_logisticWavelet (by omega))
    zero_lt_one
    (integrable_weighted_logisticWavelet (by omega))

/-- For order $n = 1$, `logisticWavelet 1` has strictly positive mean $\sqrt{6}$ and is
therefore not an admissible mother wavelet. -/
theorem not_isAdmissibleWavelet_logisticWavelet_one :
    ¬ IsAdmissibleWavelet (logisticWavelet 1) := by
  intro hadm
  have hzero : ∫ t : ℝ, logisticWavelet 1 t = 0 :=
    (integral_eq_zero_of_isAdmissibleWavelet hadm).2
  have hb2 : (bernoulli 2 : ℝ) = 1 / 6 := by
    rw [bernoulli_two]
    norm_num
  have hval : ∫ t : ℝ, logisticWavelet 1 t = Real.sqrt 6 := by
    have hfun : logisticWavelet 1 = fun t : ℝ ↦ Real.sqrt 6 * deriv stdLogistic t := by
      ext t
      rw [logisticWavelet_apply, iteratedDeriv_one, mul_one, hb2]
      norm_num [Real.sqrt_inv]
    rw [hfun, integral_const_mul, integral_deriv_stdLogistic_eq_one, mul_one]
  have hpos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- The dilated and translated logistic child wavelet
$\psi_n^{a,b}(t) = |a|^{-1/2} \psi_n((t - b)/a)$. -/
noncomputable def logisticWaveletChild (n : ℕ) (a b t : ℝ) : ℝ :=
  waveletChild (logisticWavelet n) a b t

/-- Unapplied defining equation for `logisticWaveletChild`. -/
theorem logisticWaveletChild_def (n : ℕ) (a b : ℝ) :
    logisticWaveletChild n a b = waveletChild (logisticWavelet n) a b := by
  rfl

/-- Pointwise defining equation for `logisticWaveletChild`. -/
@[simp, grind =]
theorem logisticWaveletChild_apply (n : ℕ) (a b t : ℝ) :
    logisticWaveletChild n a b t = waveletChild (logisticWavelet n) a b t := by
  rfl

/-- Explicit dilation-translation formula for `logisticWaveletChild`. -/
theorem logisticWaveletChild_eq (n : ℕ) (a b t : ℝ) :
    logisticWaveletChild n a b t = (Real.sqrt |a|)⁻¹ * logisticWavelet n ((t - b) / a) := by
  rw [logisticWaveletChild_apply, waveletChild_def]

/-- Every dilated and translated logistic child wavelet $\psi_n^{a,b}$ ($n \ge 1$, $a \neq 0$)
belongs to $L^2(\mathbb{R})$. -/
theorem memLp_two_logisticWaveletChild {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    MemLp (logisticWaveletChild n a b) 2 volume := by
  rw [logisticWaveletChild_def]
  exact memLp_two_waveletChild (memLp_two_logisticWavelet hn) ha b

/-- Unit $L^2(\mathbb{R})$ normalization $\int_{\mathbb{R}} (\psi_n^{a,b}(t))^2\,dt = 1$ for
every $n \ge 1$, $a \neq 0$, and $b \in \mathbb{R}$. -/
theorem integral_sq_logisticWaveletChild_eq_one {n : ℕ} (hn : 1 ≤ n)
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∫ t : ℝ, logisticWaveletChild n a b t ^ 2 = 1 := by
  have hfun : (fun t : ℝ ↦ logisticWaveletChild n a b t ^ 2) =
      fun t : ℝ ↦ waveletChild (logisticWavelet n) a b t ^ 2 := by
    ext t
    rw [logisticWaveletChild_apply]
  rw [hfun]
  exact integral_sq_waveletChild_eq_one (integral_sq_logisticWavelet_eq_one hn) ha b

end Papers.arxiv_2305_05620
