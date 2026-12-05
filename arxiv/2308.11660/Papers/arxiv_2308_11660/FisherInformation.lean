module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. K. Anakha, V. M. Chacko, "Type I-Type II
   Mixture Censoring Scheme for Lifetime Data Analysis", arXiv:2308.11660 (v1),
   https://arxiv.org/abs/2308.11660, DOI: https://doi.org/10.1080/03610918.2025.2531153.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2308_11660.FailureCountDistribution
public import Papers.arxiv_2308_11660.MaximumLikelihood
public import TauCeti.Probability.Distributions.Weibull.Hazard

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fisher Information under T1–T2 Mixture Censoring

Formalizes Section 4 of K. K. Anakha and V. M. Chacko, *Type I-Type II Mixture Censoring Scheme
for Lifetime Data Analysis* (`arXiv:2308.11660v1`, `mixture.tex:205-224`), together with exact
integrability, positive definiteness, and the T1–T2 random-stopping Fisher information note
(`README.md#formalization-notes` Item 3):

1. **Weibull hazard representation (`mixture.tex:206, 215-221`)**:
   - Rate-parameterized hazard `weibullRateHazard γ δ t`, bridged to
     `TauCeti.Probability.Distributions.Weibull.Hazard` (`weibullPDFReal_div_one_sub_cdf` and
     `integral_weibullPDFReal_div_one_sub_cdf`), plus exact logarithmic partial derivatives
     (`hasDerivAt_log_weibullRateHazard_gamma`, `hasDerivAt_log_weibullRateHazard_delta`).
2. **Order statistic densities (`mixture.tex:222`)**:
   - Guarded order statistic density `weibullOrderStatPDF n i γ δ t`, bridged directly to
     `ProbabilityTheory.orderStatMarginalPDFReal`
     (`PaperLib.Probability.Density.OrderStatistic`), yielding exact pushforward law
     `map_orderStatistic_pi_weibullRateMeasure_eq_withDensity`, global integrability
     `integrable_weibullOrderStatPDF`, unit total integral
     `integral_weibullOrderStatPDF_eq_one`, and complete-sample sum `sum_weibullOrderStatPDF_eq`.
3. **Fisher information matrix (`mixture.tex:208-221`)**:
   - Entries `weibullFisherI11`, `weibullFisherI12`, `weibullFisherI21`, `weibullFisherI22`, and
     $2 \times 2$ matrix `weibullCensoredFisherMatrix`.
   - `IntegrableOn` on $(0, \infty)$ for all four integrand functions via Weibull $r$-power
     integrability (`TauCeti.Probability.integrable_rpow_weibullMeasure_iff`), closed form
     $I_{22} = r / \delta^2$ for all $r \le n$ (`weibullFisherI22_eq`), positive semidefiniteness
     (`posSemidef_weibullCensoredFisherMatrix`), and positive definiteness for $1 \le r \le n$
     (`posDef_weibullCensoredFisherMatrix`).
4. **Random-stopping T1–T2 expected observed information note (`README.md#formalization-notes` Item
   3)**:
   - Exact second derivative $-\partial^2_\delta \ell = w / \delta^2$, proof that the true T1–T2
     expected observed information on $2$ i.i.d. $\mathrm{Exp}(1)$ lifetimes ($m = 1, S = 1$)
     equals $E[K] = 2 - e^{-1} \in (1, 2)$, which is non-integer and distinct from
     `weibullFisherI22 2 r 1 1` for every fixed integer $r \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2308_11660.weibullRateHazard`,
  `Papers.arxiv_2308_11660.integral_weibullRateHazard_eq`
- `Papers.arxiv_2308_11660.weibullOrderStatPDF`,
  `Papers.arxiv_2308_11660.weibullOrderStatPDF_eq_orderStatMarginalPDFReal`,
  `Papers.arxiv_2308_11660.integral_weibullOrderStatPDF_eq_one`
- `Papers.arxiv_2308_11660.weibullFisherI11`,
  `Papers.arxiv_2308_11660.weibullFisherI12`,
  `Papers.arxiv_2308_11660.weibullFisherI21`,
  `Papers.arxiv_2308_11660.weibullFisherI22`,
  `Papers.arxiv_2308_11660.weibullCensoredFisherMatrix`
- `Papers.arxiv_2308_11660.weibullFisherI22_eq`,
  `Papers.arxiv_2308_11660.posSemidef_weibullCensoredFisherMatrix`,
  `Papers.arxiv_2308_11660.posDef_weibullCensoredFisherMatrix`
- `Papers.arxiv_2308_11660.expectedObservedFailureCount_fin2_unit_eq`,
  `Papers.arxiv_2308_11660.expectedNegSecondDerivDelta_fin2_ne_weibullFisherI22`

## Source correspondence

- `mixture.tex:206-223` (Section 4, hazard derivatives, order statistic density, Fisher matrix):
  `weibullRateHazard`, `weibullRatePDFReal_div_survivalFun_eq`, `integral_weibullRateHazard_eq`,
  `hasDerivAt_log_weibullRateHazard_gamma`, `hasDerivAt_log_weibullRateHazard_delta`,
  `weibullOrderStatPDF`, `weibullOrderStatPDF_eq_orderStatMarginalPDFReal`,
  `map_orderStatistic_pi_weibullRateMeasure_eq_withDensity`, `integral_weibullOrderStatPDF_eq_one`,
  `weibullFisherI11`, `weibullFisherI12`, `weibullFisherI21`, `weibullFisherI22`,
  `weibullCensoredFisherMatrix`, `weibullFisherI22_eq`, `posDef_weibullCensoredFisherMatrix`.

## Formalization Notes

- `mixture.tex:208-223` (`README.md#formalization-notes` Item 3): Section 4 writes the Fisher
  information matrix using
  a fixed truncation index $\sum_{i=1}^r f_{i:n}(t; \gamma, \delta)$ (giving $I_{22} = r/\delta^2$),
  whereas under T1–T2 censoring the observed failure count $K$ is random, so
  $-E[\partial^2_\delta \ell] = E[K] / \delta^2$. On $2$ i.i.d. $\mathrm{Exp}(1)$ lifetimes with
  $m = 1, S = 1$, $E[K] = 2 - e^{-1} \in (1, 2)$, which matches `weibullFisherI22 2 r 1 1` for
  no $r \in \mathbb{N}$ (`expectedNegSecondDerivDelta_fin2_ne_weibullFisherI22`).
-/

public section

namespace Papers.arxiv_2308_11660

open Filter Finset Function Matrix MeasureTheory ProbabilityTheory Real Set TauCeti
open TauCeti.Probability
open scoped ENNReal Topology

/-! ### 1. Weibull Hazard Function and Log-Hazard Derivatives -/

section WeibullHazard

/-- The Weibull hazard function $h(t; \gamma, \delta) = \gamma \delta t^{\gamma - 1}$ for $t > 0$
(and $0$ for $t \le 0$) in the shape-rate parameterization (`mixture.tex:206, 215-221`). -/
@[expose] noncomputable def weibullRateHazard (γ δ t : ℝ) : ℝ :=
  if 0 < t then γ * δ * t ^ (γ - 1) else 0

/-- Definitional expansion of `weibullRateHazard`. -/
theorem weibullRateHazard_def (γ δ t : ℝ) :
    weibullRateHazard γ δ t = if 0 < t then γ * δ * t ^ (γ - 1) else 0 := rfl

/-- Evaluation of `weibullRateHazard` on $t > 0$. -/
theorem weibullRateHazard_of_pos (γ δ : ℝ) {t : ℝ} (ht : 0 < t) :
    weibullRateHazard γ δ t = γ * δ * t ^ (γ - 1) :=
  ite_eq_left ht

/-- Evaluation of `weibullRateHazard` on $t \le 0$. -/
theorem weibullRateHazard_of_nonpos (γ δ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    weibullRateHazard γ δ t = 0 :=
  ite_eq_right (not_lt.mpr ht)

/-- For $\gamma, \delta, t > 0$, `weibullRateHazard γ δ t` is strictly positive. -/
theorem weibullRateHazard_pos {γ δ t : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (ht : 0 < t) :
    0 < weibullRateHazard γ δ t := by
  rw [weibullRateHazard_of_pos γ δ ht]
  exact mul_pos (mul_pos hγ hδ) (Real.rpow_pos_of_pos ht (γ - 1))

/-- Direct bridge to `TauCeti.Probability.weibullPDFReal_div_one_sub_cdf` for
$\gamma, \delta, t > 0$. -/
theorem weibullRateHazard_eq_weibullPDFReal_div_one_sub_cdf {γ δ t : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (ht : 0 < t) :
    weibullRateHazard γ δ t =
      weibullPDFReal γ (δ ^ (-1 / γ)) t / (1 - cdf (weibullMeasure γ (δ ^ (-1 / γ))) t) := by
  have hs : 0 < δ ^ (-1 / γ) := Real.rpow_pos_of_pos hδ (-1 / γ)
  rw [weibullPDFReal_div_one_sub_cdf hγ hs ht, weibullRateHazard_of_pos γ δ ht,
    Real.div_rpow ht.le hs.le]
  have hpow : (δ ^ (-1 / γ)) ^ (γ - 1) = δ ^ (-1 + 1 / γ) := by
    rw [← Real.rpow_mul hδ.le]
    congr 1
    field_simp [hγ.ne']
    ring
  have h1 : -(-1 / γ) = 1 / γ := by ring
  have h2 : δ ^ (-1 + 1 / γ) = δ⁻¹ * δ ^ (1 / γ) := by
    rw [Real.rpow_add hδ, Real.rpow_neg_one]
  rw [hpow, div_eq_mul_inv, ← Real.rpow_neg hδ.le, h1, h2]
  field_simp [(Real.rpow_pos_of_pos hδ (1 / γ)).ne', hδ.ne']

/-- For $\gamma, \delta, t > 0$, the ratio of the Weibull density `weibullRatePDFReal` to the
survival function `survivalFun (weibullRateMeasure γ δ)` equals `weibullRateHazard γ δ t`. -/
theorem weibullRatePDFReal_div_survivalFun_eq {γ δ t : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (ht : 0 < t) :
    weibullRatePDFReal γ δ t / survivalFun (weibullRateMeasure γ δ) t =
      weibullRateHazard γ δ t := by
  rw [weibullRatePDFReal_eq hγ hδ ht, survivalFun_weibullRateMeasure_eq hγ hδ ht,
    weibullRateHazard_of_pos γ δ ht, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

/-- Interval integrability of the Weibull rate hazard on $[a, b]$ via
`TauCeti.Probability.intervalIntegrable_weibullPDFReal_div_one_sub_cdf`. -/
theorem intervalIntegrable_weibullRateHazard {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (a b : ℝ) :
    IntervalIntegrable (weibullRateHazard γ δ) volume a b := by
  have hs : 0 < δ ^ (-1 / γ) := Real.rpow_pos_of_pos hδ (-1 / γ)
  have hint := intervalIntegrable_weibullPDFReal_div_one_sub_cdf hγ hs a b
  refine hint.congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : 0 < t
  · exact (weibullRateHazard_eq_weibullPDFReal_div_one_sub_cdf hγ hδ ht).symm
  · have hle : t ≤ 0 := not_lt.mp ht
    dsimp only
    rw [weibullPDFReal_of_nonpos hle, zero_div, weibullRateHazard_of_nonpos γ δ hle]

/-- **Cumulative Weibull hazard integral**
(`TauCeti.Probability.integral_weibullPDFReal_div_one_sub_cdf`):
for $\gamma, \delta > 0$ and $x \ge 0$, $\int_0^x h(t; \gamma, \delta)\,dt = \delta x^\gamma$. -/
theorem integral_weibullRateHazard_eq {γ δ x : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, weibullRateHazard γ δ t = δ * x ^ γ := by
  have hs : 0 < δ ^ (-1 / γ) := Real.rpow_pos_of_pos hδ (-1 / γ)
  have hcongr : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) x →
      weibullRateHazard γ δ t =
        weibullPDFReal γ (δ ^ (-1 / γ)) t / (1 - cdf (weibullMeasure γ (δ ^ (-1 / γ))) t) := by
    refine ae_of_all _ fun t ht ↦ ?_
    rw [uIoc_of_le hx, Set.mem_Ioc] at ht
    exact weibullRateHazard_eq_weibullPDFReal_div_one_sub_cdf hγ hδ ht.1
  rw [intervalIntegral.integral_congr_ae hcongr,
    integral_weibullPDFReal_div_one_sub_cdf hγ hs hx, Real.div_rpow hx hs.le,
    ← Real.rpow_mul hδ.le]
  have hmul : -1 / γ * γ = -1 := by field_simp [hγ.ne']
  rw [hmul, Real.rpow_neg_one, div_inv_eq_mul, mul_comm]

/-- Log-hazard expansion
$\log h(t; \gamma, \delta) = \log \gamma + \log \delta + (\gamma - 1)\log t$
for $\gamma, \delta, t > 0$. -/
theorem log_weibullRateHazard_eq {γ δ t : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (ht : 0 < t) :
    Real.log (weibullRateHazard γ δ t) =
      Real.log γ + Real.log δ + (γ - 1) * Real.log t := by
  rw [weibullRateHazard_of_pos γ δ ht,
    Real.log_mul (mul_pos hγ hδ).ne' (Real.rpow_pos_of_pos ht (γ - 1)).ne',
    Real.log_mul hγ.ne' hδ.ne', Real.log_rpow ht]

/-- **Partial derivative of $\log h(t; \gamma, \delta)$ with respect to $\gamma$
(`mixture.tex:215-218`)**: for $\gamma, \delta, t > 0$,
$\frac{\partial}{\partial \gamma}\log h(t; \gamma, \delta) = \frac{1}{\gamma} + \log t$. -/
theorem hasDerivAt_log_weibullRateHazard_gamma {γ δ t : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (ht : 0 < t) :
    HasDerivAt (fun γ' ↦ Real.log (weibullRateHazard γ' δ t)) (1 / γ + Real.log t) γ := by
  have hfun : (fun γ' ↦ Real.log (weibullRateHazard γ' δ t)) =ᶠ[𝓝 γ]
      fun γ' ↦ Real.log γ' + Real.log δ + (γ' - 1) * Real.log t := by
    filter_upwards [eventually_gt_nhds hγ] with γ' hγ'
    exact log_weibullRateHazard_eq hγ' hδ ht
  have hd : HasDerivAt (fun γ' ↦ Real.log γ' + Real.log δ + (γ' - 1) * Real.log t)
      (1 / γ + Real.log t) γ := by
    have h1 : HasDerivAt (fun γ' : ℝ ↦ Real.log γ' + Real.log δ) (γ⁻¹ + 0) γ :=
      (Real.hasDerivAt_log hγ.ne').add (hasDerivAt_const γ (Real.log δ))
    have h2 : HasDerivAt (fun γ' : ℝ ↦ (γ' - 1) * Real.log t) (1 * Real.log t) γ :=
      ((hasDerivAt_id γ).sub_const 1).mul_const (Real.log t)
    convert h1.add h2 using 1
    ring
  exact hd.congr_of_eventuallyEq hfun

/-- Evaluation of `deriv` of $\gamma' \mapsto \log h(t; \gamma', \delta)$ at $\gamma > 0$. -/
theorem deriv_log_weibullRateHazard_gamma {γ δ t : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (ht : 0 < t) :
    deriv (fun γ' ↦ Real.log (weibullRateHazard γ' δ t)) γ = 1 / γ + Real.log t :=
  (hasDerivAt_log_weibullRateHazard_gamma hγ hδ ht).deriv

/-- **Partial derivative of $\log h(t; \gamma, \delta)$ with respect to $\delta$
(`mixture.tex:217-221`)**: for $\gamma, \delta, t > 0$,
$\frac{\partial}{\partial \delta}\log h(t; \gamma, \delta) = \frac{1}{\delta}$. -/
theorem hasDerivAt_log_weibullRateHazard_delta {γ δ t : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (ht : 0 < t) :
    HasDerivAt (fun δ' ↦ Real.log (weibullRateHazard γ δ' t)) (1 / δ) δ := by
  have hfun : (fun δ' ↦ Real.log (weibullRateHazard γ δ' t)) =ᶠ[𝓝 δ]
      fun δ' ↦ Real.log γ + Real.log δ' + (γ - 1) * Real.log t := by
    filter_upwards [eventually_gt_nhds hδ] with δ' hδ'
    exact log_weibullRateHazard_eq hγ hδ' ht
  have hd : HasDerivAt (fun δ' ↦ Real.log γ + Real.log δ' + (γ - 1) * Real.log t)
      (1 / δ) δ := by
    have h1 : HasDerivAt (fun δ' : ℝ ↦ Real.log γ + Real.log δ') (0 + δ⁻¹) δ :=
      (hasDerivAt_const δ (Real.log γ)).add (Real.hasDerivAt_log hδ.ne')
    have h2 : HasDerivAt (fun _ : ℝ ↦ (γ - 1) * Real.log t) 0 δ :=
      hasDerivAt_const δ ((γ - 1) * Real.log t)
    convert h1.add h2 using 1
    ring
  exact hd.congr_of_eventuallyEq hfun

/-- Evaluation of `deriv` of $\delta' \mapsto \log h(t; \gamma, \delta')$ at $\delta > 0$. -/
theorem deriv_log_weibullRateHazard_delta {γ δ t : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (ht : 0 < t) :
    deriv (fun δ' ↦ Real.log (weibullRateHazard γ δ' t)) δ = 1 / δ :=
  (hasDerivAt_log_weibullRateHazard_delta hγ hδ ht).deriv

end WeibullHazard

/-! ### 2. Weibull Order Statistic Densities and Marginal Distribution Bridge -/

section OrderStatisticDensity

/-- The density $f_{i:n}(t; \gamma, \delta)$ of the $i$-th order statistic ($1 \le i \le n$) from an
i.i.d. Weibull($\gamma, \delta$) sample of size $n$, guarded to $0$ outside $1 \le i \le n$ and
$t > 0$ (`mixture.tex:222`):
$f_{i:n}(t; \gamma, \delta) = i \binom{n}{i} \gamma \delta t^{\gamma - 1}
e^{-\delta t^\gamma (n - i + 1)} \left(1 - e^{-\delta t^\gamma}\right)^{i - 1}$. -/
@[expose] noncomputable def weibullOrderStatPDF (n i : ℕ) (γ δ t : ℝ) : ℝ :=
  if 1 ≤ i ∧ i ≤ n ∧ 0 < t then
    (i : ℝ) * (n.choose i : ℝ) * γ * δ * t ^ (γ - 1) *
      Real.exp (-δ * t ^ γ * ((n : ℝ) - (i : ℝ) + 1)) * (1 - Real.exp (-δ * t ^ γ)) ^ (i - 1)
  else 0

/-- Definitional expansion of `weibullOrderStatPDF`. -/
theorem weibullOrderStatPDF_def (n i : ℕ) (γ δ t : ℝ) :
    weibullOrderStatPDF n i γ δ t =
      if 1 ≤ i ∧ i ≤ n ∧ 0 < t then
        (i : ℝ) * (n.choose i : ℝ) * γ * δ * t ^ (γ - 1) *
          Real.exp (-δ * t ^ γ * ((n : ℝ) - (i : ℝ) + 1)) *
          (1 - Real.exp (-δ * t ^ γ)) ^ (i - 1)
      else 0 := rfl

/-- Evaluation of `weibullOrderStatPDF` on $1 \le i \le n$ and $t > 0$ matching
`mixture.tex:222`. -/
theorem weibullOrderStatPDF_of_mem {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) {γ δ t : ℝ}
    (ht : 0 < t) :
    weibullOrderStatPDF n i γ δ t =
      (i : ℝ) * (n.choose i : ℝ) * γ * δ * t ^ (γ - 1) *
        Real.exp (-δ * t ^ γ * (n - i + 1 : ℕ)) * (1 - Real.exp (-δ * t ^ γ)) ^ (i - 1) := by
  have hcast : ((n - i + 1 : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hin, Nat.cast_one]
  rw [weibullOrderStatPDF_def, ite_eq_left ⟨hi, hin, ht⟩, hcast]

/-- Vanishing of `weibullOrderStatPDF` outside $1 \le i \le n$ and $t > 0$. -/
theorem weibullOrderStatPDF_of_not_mem {n i : ℕ} {t : ℝ} (h : ¬ (1 ≤ i ∧ i ≤ n ∧ 0 < t))
    (γ δ : ℝ) :
    weibullOrderStatPDF n i γ δ t = 0 :=
  ite_eq_right h

/-- Vanishing of `weibullOrderStatPDF` for $t \le 0$. -/
theorem weibullOrderStatPDF_of_nonpos (n i : ℕ) (γ δ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    weibullOrderStatPDF n i γ δ t = 0 :=
  weibullOrderStatPDF_of_not_mem (fun h ↦ (not_lt.mpr ht) h.2.2) γ δ

/-- Measurability of `weibullOrderStatPDF n i γ δ`. -/
theorem measurable_weibullOrderStatPDF (n i : ℕ) (γ δ : ℝ) :
    Measurable (weibullOrderStatPDF n i γ δ) := by
  by_cases hi : 1 ≤ i ∧ i ≤ n
  · have hfun : weibullOrderStatPDF n i γ δ = fun t ↦ if 0 < t then
        (i : ℝ) * (n.choose i : ℝ) * γ * δ * t ^ (γ - 1) *
          Real.exp (-δ * t ^ γ * ((n : ℝ) - (i : ℝ) + 1)) *
          (1 - Real.exp (-δ * t ^ γ)) ^ (i - 1) else 0 := by
      ext t
      by_cases ht : 0 < t
      · simp [weibullOrderStatPDF_def, hi.1, hi.2, ht]
      · simp [weibullOrderStatPDF_def, ht]
    rw [hfun]
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (((((measurable_id.pow_const (γ - 1)).const_mul _).mul
      ((Real.measurable_exp.comp
        (((measurable_id.pow_const γ).const_mul (-δ)).mul_const _))))).mul
      ((measurable_const.sub (Real.measurable_exp.comp
        ((measurable_id.pow_const γ).const_mul (-δ)))).pow_const (i - 1)))
  · have hfun : weibullOrderStatPDF n i γ δ = fun _ ↦ 0 := by
      ext t
      exact weibullOrderStatPDF_of_not_mem (fun h ↦ hi ⟨h.1, h.2.1⟩) γ δ
    rw [hfun]
    exact measurable_const

/-- Exact identification of `weibullOrderStatPDF n i γ δ t` with PaperLib's canonical
`ProbabilityTheory.orderStatMarginalPDFReal n (i - 1) (cdf (weibullRateMeasure γ δ))
(weibullRatePDFReal γ δ) t` everywhere on $\mathbb{R}$ when $1 \le i \le n$ and
$\gamma, \delta > 0$. -/
theorem weibullOrderStatPDF_eq_orderStatMarginalPDFReal {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (t : ℝ) :
    weibullOrderStatPDF n i γ δ t =
      orderStatMarginalPDFReal n (i - 1) (cdf (weibullRateMeasure γ δ))
        (weibullRatePDFReal γ δ) t := by
  have hlt : i - 1 < n := by omega
  have hi1 : i - 1 + 1 = i := Nat.sub_add_cancel hi
  have hsub : n - (i - 1) - 1 = n - i := by omega
  rw [orderStatMarginalPDFReal_of_lt hlt, hi1, hsub]
  by_cases ht : 0 < t
  · rw [weibullOrderStatPDF_of_mem hi hin ht, cdf_weibullRateMeasure_eq hγ hδ ht,
      weibullRatePDFReal_eq hγ hδ ht]
    have hexp : Real.exp (-δ * t ^ γ) ^ (n - i) * Real.exp (-δ * t ^ γ) =
        Real.exp (-δ * t ^ γ * (n - i + 1 : ℕ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hcast : ((n - i + 1 : ℕ) : ℝ) = ((n - i : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      ring
    rw [sub_sub_cancel, ← hexp]
    ring
  · have hle : t ≤ 0 := not_lt.mp ht
    rw [weibullOrderStatPDF_of_nonpos n i γ δ hle, weibullRatePDFReal_of_nonpos hle γ δ]
    ring

/-- For $\gamma, \delta > 0$, `weibullOrderStatPDF` coincides with the canonical
PDF/survival/CDF product $i \binom{n}{i} f(t) S(t)^{n - i} F(t)^{i - 1}$ for all
$t \in \mathbb{R}$. -/
theorem weibullOrderStatPDF_eq_pdf_mul_survival_cdf (n i : ℕ)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (t : ℝ) :
    weibullOrderStatPDF n i γ δ t =
      (i : ℝ) * (n.choose i : ℝ) * weibullRatePDFReal γ δ t *
        survivalFun (weibullRateMeasure γ δ) t ^ (n - i) *
        cdf (weibullRateMeasure γ δ) t ^ (i - 1) := by
  by_cases hi : 1 ≤ i ∧ i ≤ n
  · rw [weibullOrderStatPDF_eq_orderStatMarginalPDFReal hi.1 hi.2 hγ hδ t,
      orderStatMarginalPDFReal_of_lt (by omega : i - 1 < n),
      Nat.sub_add_cancel hi.1, show n - (i - 1) - 1 = n - i by omega, survivalFun_def]
    ring
  · rw [weibullOrderStatPDF_of_not_mem (fun h ↦ hi ⟨h.1, h.2.1⟩)]
    rcases not_and_or.mp hi with hi0 | hin
    · have hi0' : i = 0 := by omega
      simp [hi0']
    · have hch : n.choose i = 0 := Nat.choose_eq_zero_of_lt (not_le.mp hin)
      simp [hch]

/-- Pushforward distribution of the `k`-th order statistic (`0`-indexed) of $n$ i.i.d.
Weibull($\gamma, \delta$) lifetimes equals `volume.withDensity` of `weibullOrderStatPDF`. -/
theorem map_orderStatistic_pi_weibullRateMeasure_eq_withDensity {n : ℕ} (k : Fin n)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ weibullRateMeasure γ δ).map (TauCeti.orderStatistic k) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (weibullOrderStatPDF n (k.1 + 1) γ δ t)) := by
  let _ : IsProbabilityMeasure (weibullRateMeasure γ δ) :=
    isProbabilityMeasure_weibullRateMeasure hγ hδ
  rw [map_orderStatistic_pi_eq_withDensity k (weibullRateMeasure_eq_withDensity γ δ)
    (measurable_weibullRatePDFReal γ δ).aemeasurable
    (ae_of_all _ fun t ↦ weibullRatePDFReal_nonneg γ δ t)]
  congr 1
  funext t
  have hk_eq := weibullOrderStatPDF_eq_orderStatMarginalPDFReal (by omega : 1 ≤ k.1 + 1)
    k.isLt hγ hδ t
  simp only [Nat.add_sub_cancel] at hk_eq
  rw [orderStatMarginalPDF_def, ← hk_eq]

/-- Global Lebesgue integrability of `weibullOrderStatPDF n i γ δ` on $\mathbb{R}$. -/
theorem integrable_weibullOrderStatPDF (n i : ℕ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    Integrable (weibullOrderStatPDF n i γ δ) := by
  by_cases hi : 1 ≤ i ∧ i ≤ n
  · let k : Fin n := ⟨i - 1, by omega⟩
    let _ : IsProbabilityMeasure (weibullRateMeasure γ δ) :=
      isProbabilityMeasure_weibullRateMeasure hγ hδ
    have hfun : weibullOrderStatPDF n i γ δ =
        orderStatMarginalPDFReal n k.1 (cdf (weibullRateMeasure γ δ))
          (weibullRatePDFReal γ δ) := by
      ext t
      exact weibullOrderStatPDF_eq_orderStatMarginalPDFReal hi.1 hi.2 hγ hδ t
    rw [hfun]
    exact integrable_orderStatMarginalPDFReal k (weibullRateMeasure_eq_withDensity γ δ)
      (measurable_weibullRatePDFReal γ δ).aemeasurable
      (ae_of_all _ fun t ↦ weibullRatePDFReal_nonneg γ δ t)
  · have hfun : weibullOrderStatPDF n i γ δ = fun _ ↦ 0 := by
      ext t
      exact weibullOrderStatPDF_of_not_mem (fun h ↦ hi ⟨h.1, h.2.1⟩) γ δ
    rw [hfun]
    exact integrable_zero _ _ _

/-- Integrability of `weibullOrderStatPDF n i γ δ` on $(0, \infty)$. -/
theorem integrableOn_weibullOrderStatPDF (n i : ℕ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    IntegrableOn (weibullOrderStatPDF n i γ δ) (Ioi (0 : ℝ)) :=
  (integrable_weibullOrderStatPDF n i hγ hδ).integrableOn

/-- **Unit integral of `weibullOrderStatPDF` over $(0, \infty)$**: for $1 \le i \le n$ and
$\gamma, \delta > 0$, $\int_0^\infty f_{i:n}(t; \gamma, \delta)\,dt = 1$. -/
theorem integral_weibullOrderStatPDF_eq_one {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    ∫ t in Ioi (0 : ℝ), weibullOrderStatPDF n i γ δ t = 1 := by
  let k : Fin n := ⟨i - 1, by omega⟩
  let _ : IsProbabilityMeasure (weibullRateMeasure γ δ) :=
    isProbabilityMeasure_weibullRateMeasure hγ hδ
  have hcompl : ∀ t ∉ Ioi (0 : ℝ), weibullOrderStatPDF n i γ δ t = 0 := fun t ht ↦
    weibullOrderStatPDF_of_nonpos n i γ δ (not_lt.mp ht)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hfun : weibullOrderStatPDF n i γ δ =
      orderStatMarginalPDFReal n k.1 (cdf (weibullRateMeasure γ δ))
        (weibullRatePDFReal γ δ) := by
    ext t
    exact weibullOrderStatPDF_eq_orderStatMarginalPDFReal hi hin hγ hδ t
  rw [hfun]
  exact integral_orderStatMarginalPDFReal_eq_one k (weibullRateMeasure_eq_withDensity γ δ)
    (measurable_weibullRatePDFReal γ δ).aemeasurable
    (ae_of_all _ fun t ↦ weibullRatePDFReal_nonneg γ δ t)

/-- Nonnegativity of `weibullOrderStatPDF n i γ δ t` for $\gamma, \delta > 0$ at all
$t \in \mathbb{R}$. -/
theorem weibullOrderStatPDF_nonneg (n i : ℕ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (t : ℝ) :
    0 ≤ weibullOrderStatPDF n i γ δ t := by
  by_cases hi : 1 ≤ i ∧ i ≤ n ∧ 0 < t
  · rw [weibullOrderStatPDF_of_mem hi.1 hi.2.1 hi.2.2]
    have hpow : 0 ≤ t ^ (γ - 1) := Real.rpow_nonneg hi.2.2.le (γ - 1)
    have h1m : 0 ≤ 1 - Real.exp (-δ * t ^ γ) := by
      have hneg : -δ * t ^ γ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (Real.rpow_nonneg hi.2.2.le γ)
      linarith [Real.exp_le_one_iff.mpr hneg]
    positivity
  · rw [weibullOrderStatPDF_of_not_mem hi]

/-- Strict positivity of `weibullOrderStatPDF n i γ δ t` for $1 \le i \le n$ and
$\gamma, \delta, t > 0$. -/
theorem weibullOrderStatPDF_pos {n i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) {γ δ t : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (ht : 0 < t) :
    0 < weibullOrderStatPDF n i γ δ t := by
  rw [weibullOrderStatPDF_of_mem hi hin ht]
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hchoose_pos : (0 : ℝ) < (n.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hin
  have hpow : 0 < t ^ (γ - 1) := Real.rpow_pos_of_pos ht (γ - 1)
  have h1m_pos : 0 < 1 - Real.exp (-δ * t ^ γ) := by
    have hneg : -δ * t ^ γ < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos hδ) (Real.rpow_pos_of_pos ht γ)
    linarith [Real.exp_lt_one_iff.mpr hneg]
  positivity

/-- **Sum of order-statistic densities over all $1 \le i \le n$**: for $\gamma, \delta > 0$ and
$t \in \mathbb{R}$, $\sum_{i=1}^n f_{i:n}(t; \gamma, \delta) = n f(t; \gamma, \delta)$. -/
theorem sum_weibullOrderStatPDF_eq (n : ℕ) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (t : ℝ) :
    ∑ i ∈ Finset.Icc 1 n, weibullOrderStatPDF n i γ δ t =
      (n : ℝ) * weibullRatePDFReal γ δ t := by
  by_cases ht : 0 < t
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hcongr : ∑ i ∈ Finset.Icc 1 (d + 1), weibullOrderStatPDF (d + 1) i γ δ t =
          ((d + 1 : ℕ) : ℝ) * weibullRatePDFReal γ δ t *
            ∑ j ∈ Finset.range (d + 1),
              (d.choose j : ℝ) * cdf (weibullRateMeasure γ δ) t ^ j *
                survivalFun (weibullRateMeasure γ δ) t ^ (d - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Icc] at hi
          rw [Finset.mem_range]
          omega
        · intro i₁ hi₁ i₂ hi₂ heq
          rw [Finset.mem_Icc] at hi₁ hi₂
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.add_sub_cancel j 1⟩
        · intro i hi
          rw [Finset.mem_Icc] at hi
          rw [weibullOrderStatPDF_eq_pdf_mul_survival_cdf (d + 1) i hγ hδ t]
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi.1
          simp only [Nat.succ_sub_succ_eq_sub]
          have hchoose : ((j + 1) * (d + 1).choose (j + 1) : ℕ) = (d + 1) * d.choose j := by
            rw [mul_comm (j + 1), ← Nat.add_one_mul_choose_eq d j]
          have hchoose_cast :
              ((j + 1 : ℕ) : ℝ) * ((d + 1).choose (j + 1) : ℝ) =
                ((d + 1 : ℕ) : ℝ) * (d.choose j : ℝ) := by
            exact_mod_cast hchoose
          calc ((j + 1 : ℕ) : ℝ) * ((d + 1).choose (j + 1) : ℝ) * weibullRatePDFReal γ δ t *
                survivalFun (weibullRateMeasure γ δ) t ^ (d - j) *
                cdf (weibullRateMeasure γ δ) t ^ j
              = (((d + 1 : ℕ) : ℝ) * (d.choose j : ℝ)) * weibullRatePDFReal γ δ t *
                  survivalFun (weibullRateMeasure γ δ) t ^ (d - j) *
                  cdf (weibullRateMeasure γ δ) t ^ j := by rw [hchoose_cast]
            _ = ((d + 1 : ℕ) : ℝ) * weibullRatePDFReal γ δ t *
                  ((d.choose j : ℝ) * cdf (weibullRateMeasure γ δ) t ^ j *
                    survivalFun (weibullRateMeasure γ δ) t ^ (d - j)) := by ring
      rw [hcongr]
      have hrange : Finset.range (d + 1) = Finset.Icc 0 d := by
        ext j
        simp
      have hbinom : ∑ j ∈ Finset.range (d + 1),
          (d.choose j : ℝ) * cdf (weibullRateMeasure γ δ) t ^ j *
            survivalFun (weibullRateMeasure γ δ) t ^ (d - j) = 1 := by
        simp_rw [survivalFun_def, hrange]
        exact sum_paperFailureMass_zero_eq_one d (cdf (weibullRateMeasure γ δ) t)
      rw [hbinom, mul_one]
  · have hle : t ≤ 0 := not_lt.mp ht
    simp [weibullOrderStatPDF_of_nonpos _ _ _ _ hle, weibullRatePDFReal_of_nonpos hle]

/-- Censored order-statistic density sum $\sum_{i=1}^r f_{i:n}(t; \gamma, \delta)$ appearing in the
Fisher information integrals (`mixture.tex:215-221`). -/
@[expose] noncomputable def weibullCensoredDensitySum (n r : ℕ) (γ δ t : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 r, weibullOrderStatPDF n i γ δ t

/-- Definitional expansion of `weibullCensoredDensitySum`. -/
theorem weibullCensoredDensitySum_def (n r : ℕ) (γ δ t : ℝ) :
    weibullCensoredDensitySum n r γ δ t =
      ∑ i ∈ Finset.Icc 1 r, weibullOrderStatPDF n i γ δ t := rfl

/-- Measurability of `weibullCensoredDensitySum n r γ δ`. -/
theorem measurable_weibullCensoredDensitySum (n r : ℕ) (γ δ : ℝ) :
    Measurable (weibullCensoredDensitySum n r γ δ) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_weibullOrderStatPDF n i γ δ

/-- Nonnegativity of `weibullCensoredDensitySum n r γ δ t` for $\gamma, \delta > 0$. -/
theorem weibullCensoredDensitySum_nonneg (n r : ℕ) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (t : ℝ) :
    0 ≤ weibullCensoredDensitySum n r γ δ t :=
  Finset.sum_nonneg fun i _ ↦ weibullOrderStatPDF_nonneg n i hγ hδ t

/-- Pointwise dominance of `weibullCensoredDensitySum` by $n f(t; \gamma, \delta)$ for all
$n, r \in \mathbb{N}$ and $t > 0$. -/
theorem weibullCensoredDensitySum_le_mul_weibullRatePDFReal (n r : ℕ) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (t : ℝ) :
    weibullCensoredDensitySum n r γ δ t ≤ (n : ℝ) * weibullRatePDFReal γ δ t := by
  have hle : weibullCensoredDensitySum n r γ δ t ≤
      ∑ i ∈ Finset.Icc 1 n, weibullOrderStatPDF n i γ δ t := by
    rw [weibullCensoredDensitySum_def]
    have hsplit : ∑ i ∈ Finset.Icc 1 r, weibullOrderStatPDF n i γ δ t =
        ∑ i ∈ Finset.Icc 1 (min r n), weibullOrderStatPDF n i γ δ t := by
      have hsub : Finset.Icc 1 (min r n) ⊆ Finset.Icc 1 r := by
        intro i hi
        rw [Finset.mem_Icc] at hi ⊢
        exact ⟨hi.1, hi.2.trans (min_le_left r n)⟩
      symm
      refine Finset.sum_subset hsub fun i hi hni ↦ ?_
      rw [Finset.mem_Icc] at hi hni
      have hin : n < i := by omega
      exact weibullOrderStatPDF_of_not_mem (fun h ↦ (not_le.mpr hin) h.2.1) γ δ
    rw [hsplit]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; exact ⟨hi.1, hi.2.trans (min_le_right r n)⟩)
      (fun i _ _ ↦ weibullOrderStatPDF_nonneg n i hγ hδ t)
  exact hle.trans_eq (sum_weibullOrderStatPDF_eq n hγ hδ t)

end OrderStatisticDensity

/-! ### 3. Fisher Information Matrix, Integrability, and Positive Definiteness -/

section FisherMatrix

/-- The $(1, 1)$ Fisher information entry
$I_{11}(\gamma, \delta) = \int_0^\infty \left(\frac{1}{\gamma} + \log t\right)^2
\sum_{i=1}^r f_{i:n}(t; \gamma, \delta)\,dt$ (`mixture.tex:215-216`). -/
noncomputable def weibullFisherI11 (n r : ℕ) (γ δ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (1 / γ + Real.log t) ^ 2 * weibullCensoredDensitySum n r γ δ t

/-- The $(1, 2)$ Fisher information entry
$I_{12}(\gamma, \delta) = \frac{1}{\delta} \int_0^\infty \left(\frac{1}{\gamma} + \log t\right)
\sum_{i=1}^r f_{i:n}(t; \gamma, \delta)\,dt$ (`mixture.tex:217-218`). -/
noncomputable def weibullFisherI12 (n r : ℕ) (γ δ : ℝ) : ℝ :=
  (1 / δ) * ∫ t in Ioi (0 : ℝ), (1 / γ + Real.log t) * weibullCensoredDensitySum n r γ δ t

/-- The $(2, 1)$ Fisher information entry
$I_{21}(\gamma, \delta) = \int_0^\infty \left(\frac{1}{\gamma} + \log t\right) \frac{1}{\delta}
\sum_{i=1}^r f_{i:n}(t; \gamma, \delta)\,dt$ (`mixture.tex:217-219`). -/
noncomputable def weibullFisherI21 (n r : ℕ) (γ δ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (1 / γ + Real.log t) * (1 / δ) * weibullCensoredDensitySum n r γ δ t

/-- The $(2, 2)$ Fisher information entry
$I_{22}(\gamma, \delta) = \int_0^\infty \left(\frac{1}{\delta}\right)^2
\sum_{i=1}^r f_{i:n}(t; \gamma, \delta)\,dt$ (`mixture.tex:220-221`). -/
noncomputable def weibullFisherI22 (n r : ℕ) (γ δ : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (1 / δ) ^ 2 * weibullCensoredDensitySum n r γ δ t

/-- The $2 \times 2$ Fisher information matrix
$I(\gamma, \delta) = \begin{bmatrix} I_{11} & I_{12} \\ I_{21} & I_{22} \end{bmatrix}$ under the
T1–T2 mixture censoring scheme (`mixture.tex:208-212`). -/
noncomputable def weibullCensoredFisherMatrix (n r : ℕ) (γ δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => weibullFisherI11 n r γ δ
    | 0, 1 => weibullFisherI12 n r γ δ
    | 1, 0 => weibullFisherI21 n r γ δ
    | 1, 1 => weibullFisherI22 n r γ δ

private lemma integrableOn_rpow_mul_weibullRatePDFReal {γ δ q : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hq : -γ < q) :
    IntegrableOn (fun t : ℝ ↦ t ^ q * weibullRatePDFReal γ δ t) (Ioi (0 : ℝ)) := by
  have hlam : 0 < δ ^ (-1 / γ) := Real.rpow_pos_of_pos hδ (-1 / γ)
  have hint := (TauCeti.Probability.integrable_rpow_weibullMeasure_iff hγ hlam q).mpr hq
  rw [integrable_weibullMeasure_iff] at hint
  have hint' : Integrable (fun t : ℝ ↦ t ^ q * weibullRatePDFReal γ δ t) volume := by
    refine hint.congr (ae_of_all _ fun t ↦ ?_)
    simp only [smul_eq_mul]
    exact mul_comm _ _
  exact hint'.integrableOn

private lemma abs_log_le_rpow_sum {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    |Real.log t| ≤ (1 / ε) * (t ^ ε + t ^ (-ε)) := by
  have h1 : Real.log t ≤ (1 / ε) * t ^ ε := by
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht ε)
    rw [Real.log_rpow ht] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg zero_le_one hε.le)
    have hcancel : (1 / ε) * (ε * Real.log t) = Real.log t := by field_simp [hε.ne']
    rw [hcancel] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
      (div_nonneg zero_le_one hε.le))
  have h2 : -Real.log t ≤ (1 / ε) * t ^ (-ε) := by
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (-ε))
    rw [Real.log_rpow ht] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg zero_le_one hε.le)
    have hcancel : (1 / ε) * (-ε * Real.log t) = -Real.log t := by field_simp [hε.ne']
    rw [hcancel] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one)
      (div_nonneg zero_le_one hε.le))
  rw [abs_le]
  have htp : 0 ≤ t ^ ε := Real.rpow_nonneg ht.le ε
  have htm : 0 ≤ t ^ (-ε) := Real.rpow_nonneg ht.le (-ε)
  constructor
  · nlinarith [div_nonneg zero_le_one hε.le]
  · nlinarith [div_nonneg zero_le_one hε.le]

/-- **Integrability of the Fisher $(1, 1)$ integrand on $(0, \infty)$** for all
$n, r \in \mathbb{N}$ and $\gamma, \delta > 0$. -/
theorem integrableOn_weibullFisherI11_integrand (n r : ℕ) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) :
    IntegrableOn
      (fun t ↦ (1 / γ + Real.log t) ^ 2 * weibullCensoredDensitySum n r γ δ t) (Ioi (0 : ℝ)) := by
  let ε : ℝ := γ / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have h2ε : 2 * ε = γ / 2 := by dsimp [ε]; ring
  let C : ℝ := 2 * (1 / γ) ^ 2 + 4 * (1 / ε) ^ 2
  let bound : ℝ → ℝ := fun t ↦
    ((n : ℝ) * C) * ((1 : ℝ) * weibullRatePDFReal γ δ t +
      t ^ (γ / 2) * weibullRatePDFReal γ δ t + t ^ (-(γ / 2)) * weibullRatePDFReal γ δ t)
  have h0 : IntegrableOn (fun t ↦ (1 : ℝ) * weibullRatePDFReal γ δ t) (Ioi (0 : ℝ)) := by
    simp only [one_mul, weibullRatePDFReal_def]
    exact (integrable_weibullPDFReal γ _).integrableOn
  have hp : IntegrableOn (fun t ↦ t ^ (γ / 2) * weibullRatePDFReal γ δ t) (Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_weibullRatePDFReal hγ hδ (by linarith)
  have hm : IntegrableOn (fun t ↦ t ^ (-(γ / 2)) * weibullRatePDFReal γ δ t) (Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_weibullRatePDFReal hγ hδ (by linarith)
  have hbound : IntegrableOn bound (Ioi (0 : ℝ)) := ((h0.add hp).add hm).const_mul ((n : ℝ) * C)
  have hmeas : AEStronglyMeasurable
      (fun t ↦ (1 / γ + Real.log t) ^ 2 * weibullCensoredDensitySum n r γ δ t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((measurable_const.add Real.measurable_log).pow_const 2).mul
      (measurable_weibullCensoredDensitySum n r γ δ)).aestronglyMeasurable
  refine Integrable.mono hbound hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine ae_of_all _ fun t ht ↦ ?_
  have ht_pos : 0 < t := ht
  have hsum_nn := weibullCensoredDensitySum_nonneg n r hγ hδ t
  have hsum_le := weibullCensoredDensitySum_le_mul_weibullRatePDFReal n r hγ hδ t
  have hpdf_nn := weibullRatePDFReal_nonneg γ δ t
  have hlog_sq : (Real.log t) ^ 2 ≤ 2 * (1 / ε) ^ 2 * (t ^ (γ / 2) + t ^ (-(γ / 2))) := by
    have hlog := abs_log_le_rpow_sum hε ht_pos
    have hsq : |Real.log t| ^ 2 ≤ ((1 / ε) * (t ^ ε + t ^ (-ε))) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hlog 2
    rw [sq_abs, mul_pow] at hsq
    have h2 : (t ^ ε + t ^ (-ε)) ^ 2 ≤ 2 * ((t ^ ε) ^ 2 + (t ^ (-ε)) ^ 2) := by
      nlinarith [sq_nonneg (t ^ ε - t ^ (-ε))]
    have htp : (t ^ ε) ^ 2 = t ^ (γ / 2) := by
      rw [← Real.rpow_natCast (t ^ ε) 2, ← Real.rpow_mul ht_pos.le, Nat.cast_ofNat, mul_comm, h2ε]
    have htm : (t ^ (-ε)) ^ 2 = t ^ (-(γ / 2)) := by
      rw [← Real.rpow_natCast (t ^ (-ε)) 2, ← Real.rpow_mul ht_pos.le, Nat.cast_ofNat]
      congr 1
      dsimp [ε]
      ring
    rw [htp, htm] at h2
    calc (Real.log t) ^ 2
        ≤ (1 / ε) ^ 2 * (t ^ ε + t ^ (-ε)) ^ 2 := hsq
      _ ≤ (1 / ε) ^ 2 * (2 * (t ^ (γ / 2) + t ^ (-(γ / 2)))) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = 2 * (1 / ε) ^ 2 * (t ^ (γ / 2) + t ^ (-(γ / 2))) := by ring
  have hterm_le : (1 / γ + Real.log t) ^ 2 ≤
      C * (1 + t ^ (γ / 2) + t ^ (-(γ / 2))) := by
    have hq : (1 / γ + Real.log t) ^ 2 ≤ 2 * (1 / γ) ^ 2 + 2 * (Real.log t) ^ 2 := by
      nlinarith [sq_nonneg (1 / γ - Real.log t)]
    have htp := (Real.rpow_pos_of_pos ht_pos (γ / 2)).le
    have htm := (Real.rpow_pos_of_pos ht_pos (-(γ / 2))).le
    have hC1 : 0 ≤ 2 * (1 / γ) ^ 2 := by positivity
    have hC2 : 0 ≤ 4 * (1 / ε) ^ 2 := by positivity
    dsimp [C]
    nlinarith
  have hnorm_lhs : ‖(1 / γ + Real.log t) ^ 2 * weibullCensoredDensitySum n r γ δ t‖ =
      (1 / γ + Real.log t) ^ 2 * weibullCensoredDensitySum n r γ δ t :=
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hsum_nn)
  have hbound_nn : 0 ≤ bound t := by
    have htp := (Real.rpow_pos_of_pos ht_pos (γ / 2)).le
    have htm := (Real.rpow_pos_of_pos ht_pos (-(γ / 2))).le
    dsimp [bound, C]
    positivity
  rw [hnorm_lhs, Real.norm_of_nonneg hbound_nn]
  calc (1 / γ + Real.log t) ^ 2 * weibullCensoredDensitySum n r γ δ t
      ≤ (C * (1 + t ^ (γ / 2) + t ^ (-(γ / 2)))) * ((n : ℝ) * weibullRatePDFReal γ δ t) :=
        mul_le_mul hterm_le hsum_le hsum_nn (by dsimp [C]; positivity)
    _ = bound t := by dsimp [bound]; ring

/-- Integrability of `weibullCensoredDensitySum n r γ δ` on $(0, \infty)$. -/
theorem integrableOn_weibullCensoredDensitySum (n r : ℕ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    IntegrableOn (weibullCensoredDensitySum n r γ δ) (Ioi (0 : ℝ)) := by
  have hsum : weibullCensoredDensitySum n r γ δ =
      fun t ↦ ∑ i ∈ Finset.Icc 1 r, weibullOrderStatPDF n i γ δ t := by
    ext t
    exact weibullCensoredDensitySum_def n r γ δ t
  rw [hsum]
  exact integrable_finsetSum _ fun i _ ↦ integrableOn_weibullOrderStatPDF n i hγ hδ

/-- **Integrability of the Fisher $(1, 2)$ integrand on $(0, \infty)$** for all
$n, r \in \mathbb{N}$ and $\gamma, \delta > 0$. -/
theorem integrableOn_weibullFisherI12_integrand (n r : ℕ) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) :
    IntegrableOn
      (fun t ↦ (1 / γ + Real.log t) * weibullCensoredDensitySum n r γ δ t) (Ioi (0 : ℝ)) := by
  have h0 := integrableOn_weibullCensoredDensitySum n r hγ hδ
  have h2 := integrableOn_weibullFisherI11_integrand n r hγ hδ
  have hbound : IntegrableOn (fun t ↦ weibullCensoredDensitySum n r γ δ t +
      (1 / γ + Real.log t) ^ 2 * weibullCensoredDensitySum n r γ δ t) (Ioi (0 : ℝ)) := h0.add h2
  have hmeas : AEStronglyMeasurable
      (fun t ↦ (1 / γ + Real.log t) * weibullCensoredDensitySum n r γ δ t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((measurable_const.add Real.measurable_log).mul
      (measurable_weibullCensoredDensitySum n r γ δ)).aestronglyMeasurable
  refine Integrable.mono hbound hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine ae_of_all _ fun t _ ↦ ?_
  have hsum_nn := weibullCensoredDensitySum_nonneg n r hγ hδ t
  have habs : |1 / γ + Real.log t| ≤ 1 + (1 / γ + Real.log t) ^ 2 := by
    rw [abs_le]
    constructor <;>
      nlinarith [sq_nonneg (1 + (1 / γ + Real.log t)), sq_nonneg (1 - (1 / γ + Real.log t))]
  have hbound_nn : 0 ≤ weibullCensoredDensitySum n r γ δ t +
      (1 / γ + Real.log t) ^ 2 * weibullCensoredDensitySum n r γ δ t :=
    add_nonneg hsum_nn (mul_nonneg (sq_nonneg _) hsum_nn)
  rw [norm_mul, Real.norm_of_nonneg hsum_nn, Real.norm_of_nonneg hbound_nn, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right habs hsum_nn).trans_eq (by ring)

/-- **Efron–Johnstone hazard-derivative representation of $I_{11}$ (`mixture.tex:215-216`)**. -/
theorem weibullFisherI11_eq_hazard_deriv_integral (n r : ℕ) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) :
    weibullFisherI11 n r γ δ =
      ∫ t in Ioi (0 : ℝ),
        deriv (fun γ' ↦ Real.log (weibullRateHazard γ' δ t)) γ *
          deriv (fun γ' ↦ Real.log (weibullRateHazard γ' δ t)) γ *
          weibullCensoredDensitySum n r γ δ t := by
  rw [weibullFisherI11]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [deriv_log_weibullRateHazard_gamma hγ hδ ht, sq]

/-- **Efron–Johnstone hazard-derivative representation of $I_{12}$ (`mixture.tex:217-218`)**. -/
theorem weibullFisherI12_eq_hazard_deriv_integral (n r : ℕ) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) :
    weibullFisherI12 n r γ δ =
      ∫ t in Ioi (0 : ℝ),
        deriv (fun γ' ↦ Real.log (weibullRateHazard γ' δ t)) γ *
          deriv (fun δ' ↦ Real.log (weibullRateHazard γ δ' t)) δ *
          weibullCensoredDensitySum n r γ δ t := by
  rw [weibullFisherI12, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [deriv_log_weibullRateHazard_gamma hγ hδ ht,
    deriv_log_weibullRateHazard_delta hγ hδ ht]
  ring

/-- **Symmetry of the cross-information entries $I_{12} = I_{21}$ (`mixture.tex:219`)**. -/
theorem weibullFisherI12_eq_weibullFisherI21 (n r : ℕ) (γ δ : ℝ) :
    weibullFisherI12 n r γ δ = weibullFisherI21 n r γ δ := by
  rw [weibullFisherI12, weibullFisherI21, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  ring

/-- **Efron–Johnstone hazard-derivative representation of $I_{22}$ (`mixture.tex:220-221`)**. -/
theorem weibullFisherI22_eq_hazard_deriv_integral (n r : ℕ) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) :
    weibullFisherI22 n r γ δ =
      ∫ t in Ioi (0 : ℝ),
        deriv (fun δ' ↦ Real.log (weibullRateHazard γ δ' t)) δ *
          deriv (fun δ' ↦ Real.log (weibullRateHazard γ δ' t)) δ *
          weibullCensoredDensitySum n r γ δ t := by
  rw [weibullFisherI22]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [deriv_log_weibullRateHazard_delta hγ hδ ht, sq]

/-- The $2 \times 2$ Fisher information matrix `weibullCensoredFisherMatrix` is symmetric. -/
@[simp]
theorem weibullCensoredFisherMatrix_transpose (n r : ℕ) (γ δ : ℝ) :
    (weibullCensoredFisherMatrix n r γ δ)ᵀ = weibullCensoredFisherMatrix n r γ δ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weibullCensoredFisherMatrix, weibullFisherI12_eq_weibullFisherI21]

/-- **General closed form for $I_{22}(\gamma, \delta)$**: for any $n, r \in \mathbb{N}$ and
$\gamma, \delta > 0$, $I_{22}(\gamma, \delta) = \min(r, n) / \delta^2$. -/
theorem weibullFisherI22_eq_min (n r : ℕ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    weibullFisherI22 n r γ δ = ((min r n : ℕ) : ℝ) / δ ^ 2 := by
  rw [weibullFisherI22, integral_const_mul]
  simp_rw [weibullCensoredDensitySum_def]
  rw [integral_finsetSum _ fun i _ ↦ integrableOn_weibullOrderStatPDF n i hγ hδ]
  have hsum_val : ∑ i ∈ Finset.Icc 1 r, ∫ t in Ioi (0 : ℝ), weibullOrderStatPDF n i γ δ t =
      ((min r n : ℕ) : ℝ) := by
    have hsplit : ∑ i ∈ Finset.Icc 1 r, ∫ t in Ioi (0 : ℝ), weibullOrderStatPDF n i γ δ t =
        ∑ _i ∈ Finset.Icc 1 (min r n), (1 : ℝ) := by
      have hsub : Finset.Icc 1 (min r n) ⊆ Finset.Icc 1 r := by
        intro i hi
        rw [Finset.mem_Icc] at hi ⊢
        exact ⟨hi.1, hi.2.trans (min_le_left r n)⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        exact integral_weibullOrderStatPDF_eq_one hi.1 (hi.2.trans (min_le_right r n)) hγ hδ
      · intro i hi hni
        rw [Finset.mem_Icc] at hi hni
        have hin : n < i := by omega
        have hzero : ∀ t, weibullOrderStatPDF n i γ δ t = 0 := fun t ↦
          weibullOrderStatPDF_of_not_mem (fun h ↦ (not_le.mpr hin) h.2.1) γ δ
        simp [hzero]
    rw [hsplit, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [hsum_val]
  ring

/-- **Closed form for $I_{22}(\gamma, \delta)$ whenever $r \le n$**:
$I_{22}(\gamma, \delta) = r / \delta^2$. -/
theorem weibullFisherI22_eq {n r : ℕ} (hr : r ≤ n) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    weibullFisherI22 n r γ δ = (r : ℝ) / δ ^ 2 := by
  rw [weibullFisherI22_eq_min n r hγ hδ, min_eq_left hr]

/-- Exact quadratic-form integral identity for `weibullCensoredFisherMatrix`:
$v^\top I(\gamma, \delta) v = \int_0^\infty \left(v_0 \left(\frac{1}{\gamma} + \log t\right) +
v_1 \frac{1}{\delta}\right)^2 \sum_{i=1}^r f_{i:n}(t; \gamma, \delta)\,dt$. -/
theorem weibullCensoredFisherMatrix_quadForm (n r : ℕ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    (v : Fin 2 → ℝ) :
    v ⬝ᵥ (weibullCensoredFisherMatrix n r γ δ *ᵥ v) =
      ∫ t in Ioi (0 : ℝ),
        (v 0 * (1 / γ + Real.log t) + v 1 * (1 / δ)) ^ 2 *
          weibullCensoredDensitySum n r γ δ t := by
  let f1 : ℝ → ℝ := fun t ↦
    (v 0) ^ 2 * ((1 / γ + Real.log t) ^ 2 * weibullCensoredDensitySum n r γ δ t)
  let f2 : ℝ → ℝ := fun t ↦
    (2 * v 0 * v 1 * (1 / δ)) * ((1 / γ + Real.log t) * weibullCensoredDensitySum n r γ δ t)
  let f3 : ℝ → ℝ := fun t ↦
    (v 1) ^ 2 * ((1 / δ) ^ 2 * weibullCensoredDensitySum n r γ δ t)
  have h1 : IntegrableOn f1 (Ioi (0 : ℝ)) :=
    (integrableOn_weibullFisherI11_integrand n r hγ hδ).const_mul _
  have h2 : IntegrableOn f2 (Ioi (0 : ℝ)) :=
    (integrableOn_weibullFisherI12_integrand n r hγ hδ).const_mul _
  have h3 : IntegrableOn f3 (Ioi (0 : ℝ)) :=
    ((integrableOn_weibullCensoredDensitySum n r hγ hδ).const_mul _).const_mul _
  have h12 : IntegrableOn (fun t ↦ f1 t + f2 t) (Ioi (0 : ℝ)) :=
    (h1.add h2).congr (ae_of_all _ fun _ ↦ rfl)
  have hcongr : EqOn
      (fun t ↦ (v 0 * (1 / γ + Real.log t) + v 1 * (1 / δ)) ^ 2 *
        weibullCensoredDensitySum n r γ δ t)
      (fun t ↦ (f1 t + f2 t) + f3 t) (Ioi (0 : ℝ)) := fun t _ ↦ by dsimp [f1, f2, f3]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    MeasureTheory.integral_add h12 h3, MeasureTheory.integral_add h1 h2]
  simp only [f1, f2, f3, integral_const_mul]
  have hdot : v ⬝ᵥ (weibullCensoredFisherMatrix n r γ δ *ᵥ v) =
      v 0 * (weibullFisherI11 n r γ δ * v 0 + weibullFisherI12 n r γ δ * v 1) +
      v 1 * (weibullFisherI21 n r γ δ * v 0 + weibullFisherI22 n r γ δ * v 1) := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, weibullCensoredFisherMatrix]
  rw [hdot, ← weibullFisherI12_eq_weibullFisherI21, weibullFisherI11, weibullFisherI12,
    weibullFisherI22]
  simp_rw [integral_const_mul]
  ring

/-- **Positive semidefiniteness of `weibullCensoredFisherMatrix`** for all $n, r \in \mathbb{N}$
and $\gamma, \delta > 0$. -/
theorem posSemidef_weibullCensoredFisherMatrix (n r : ℕ) {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    (weibullCensoredFisherMatrix n r γ δ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · exact weibullCensoredFisherMatrix_transpose n r γ δ
  · rw [star_trivial, weibullCensoredFisherMatrix_quadForm n r hγ hδ v]
    exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦
      mul_nonneg (sq_nonneg _) (weibullCensoredDensitySum_nonneg n r hγ hδ t)

/-- **Positive definiteness of `weibullCensoredFisherMatrix`** for $1 \le r \le n$ and
$\gamma, \delta > 0$. -/
theorem posDef_weibullCensoredFisherMatrix {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n)
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    (weibullCensoredFisherMatrix n r γ δ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (weibullCensoredFisherMatrix_transpose n r γ δ) fun v hv ↦ ?_
  rw [star_trivial, weibullCensoredFisherMatrix_quadForm n r hγ hδ v]
  let φ : ℝ → ℝ := fun t ↦
    (v 0 * (1 / γ + Real.log t) + v 1 * (1 / δ)) ^ 2 * weibullCensoredDensitySum n r γ δ t
  have hφ_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] φ :=
    ae_of_all _ fun t ↦ mul_nonneg (sq_nonneg _) (weibullCensoredDensitySum_nonneg n r hγ hδ t)
  have h1 := integrableOn_weibullFisherI11_integrand n r hγ hδ
  have h12 := integrableOn_weibullFisherI12_integrand n r hγ hδ
  have h0 := integrableOn_weibullCensoredDensitySum n r hγ hδ
  have hφ_int : IntegrableOn φ (Ioi (0 : ℝ)) := by
    have hadd : IntegrableOn
        (fun t ↦ (v 0) ^ 2 * ((1 / γ + Real.log t) ^ 2 * weibullCensoredDensitySum n r γ δ t) +
          (2 * v 0 * v 1 * (1 / δ)) *
            ((1 / γ + Real.log t) * weibullCensoredDensitySum n r γ δ t) +
          (v 1) ^ 2 * ((1 / δ) ^ 2 * weibullCensoredDensitySum n r γ δ t))
        (Ioi (0 : ℝ)) :=
      (((h1.const_mul _).add (h12.const_mul _)).add
        ((h0.const_mul _).const_mul _)).congr (ae_of_all _ fun _ ↦ rfl)
    refine hadd.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp [φ]
    ring
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hφ_nn hφ_int]
  have ht₀ : ∃ t₀ ∈ Ioi (0 : ℝ), v 0 * (1 / γ + Real.log t₀) + v 1 * (1 / δ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have ha := hall 1 one_pos
    have hb := hall (Real.exp 1) (Real.exp_pos 1)
    simp only [Real.log_one, add_zero, Real.log_exp] at ha hb
    have hv0 : v 0 = 0 := by linarith
    have hv1 : v 1 = 0 := by
      rw [hv0, zero_mul, zero_add] at ha
      exact (mul_eq_zero.mp ha).resolve_right (one_div_ne_zero hδ.ne')
    exact hv (by ext i; fin_cases i <;> assumption)
  obtain ⟨t₀, ht₀_pos, hlin_ne⟩ := ht₀
  have hpdf_pos : 0 < weibullCensoredDensitySum n r γ δ t₀ := by
    rw [weibullCensoredDensitySum_def]
    have hmem : 1 ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨le_rfl, hr1⟩
    have hge := Finset.single_le_sum
      (f := fun i ↦ weibullOrderStatPDF n i γ δ t₀)
      (fun i _ ↦ weibullOrderStatPDF_nonneg n i hγ hδ t₀) hmem
    exact lt_of_lt_of_le (weibullOrderStatPDF_pos le_rfl (le_trans hr1 hrn) hγ hδ ht₀_pos) hge
  have hφ_pos : 0 < φ t₀ := mul_pos (sq_pos_of_ne_zero hlin_ne) hpdf_pos
  have hsum_cont : ContinuousAt (weibullCensoredDensitySum n r γ δ) t₀ := by
    have hfun : ∀ i ∈ Finset.Icc 1 r, ContinuousAt (weibullOrderStatPDF n i γ δ) t₀ := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hcongr : weibullOrderStatPDF n i γ δ =ᶠ[𝓝 t₀] fun t ↦
          (i : ℝ) * (n.choose i : ℝ) * γ * δ * t ^ (γ - 1) *
            Real.exp (-δ * t ^ γ * ((n : ℝ) - (i : ℝ) + 1)) *
            (1 - Real.exp (-δ * t ^ γ)) ^ (i - 1) := by
        filter_upwards [eventually_gt_nhds ht₀_pos] with t ht
        rw [weibullOrderStatPDF_def, ite_eq_left ⟨hi.1, hi.2.trans hrn, ht⟩]
      refine ContinuousAt.congr ?_ hcongr.symm
      exact (((((continuousAt_id.rpow continuousAt_const (Or.inl ht₀_pos.ne')).const_mul _).mul
        (Real.continuous_exp.continuousAt.comp
          (((continuousAt_id.rpow continuousAt_const (Or.inl ht₀_pos.ne')).const_mul
            (-δ)).mul_const _)))).mul
        ((continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
          ((continuousAt_id.rpow continuousAt_const (Or.inl ht₀_pos.ne')).const_mul
            (-δ)))).pow (i - 1)))
    have hsum_fn : weibullCensoredDensitySum n r γ δ =
        fun t ↦ ∑ i ∈ Finset.Icc 1 r, weibullOrderStatPDF n i γ δ t := by
      ext t
      exact weibullCensoredDensitySum_def n r γ δ t
    rw [hsum_fn]
    have hsum_cont_aux : ∀ s : Finset ℕ,
        (∀ i ∈ s, ContinuousAt (weibullOrderStatPDF n i γ δ) t₀) →
        ContinuousAt (fun t ↦ ∑ i ∈ s, weibullOrderStatPDF n i γ δ t) t₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simpa using continuousAt_const
      | insert a s ha ih =>
        intro hs
        have h1 := hs a (Finset.mem_insert_self a s)
        have h2 := ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
        convert h1.add h2 using 1
        ext t
        exact Finset.sum_insert ha
    exact hsum_cont_aux _ hfun
  have hlin_cont : ContinuousAt (fun t ↦ (v 0 * (1 / γ + Real.log t) + v 1 * (1 / δ)) ^ 2) t₀ :=
    (((continuousAt_const.add (Real.continuousAt_log ht₀_pos.ne')).const_mul _).add
      continuousAt_const).pow 2
  have hφ_cont : ContinuousAt φ t₀ := hlin_cont.mul hsum_cont
  have hev : ∀ᶠ t in 𝓝 t₀, 0 < φ t ∧ t ∈ Ioi (0 : ℝ) :=
    (hφ_cont.eventually (Ioi_mem_nhds hφ_pos)).and (Ioi_mem_nhds ht₀_pos)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hsub : Metric.ball t₀ ε ⊆ Function.support φ ∩ Ioi (0 : ℝ) := by
    intro t ht
    have hpt := hball ht
    exact ⟨Function.mem_support.mpr hpt.1.ne', hpt.2⟩
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume t₀ hε) (measure_mono hsub)

end FisherMatrix

/-! ### 4. T1–T2 Random-Stopping Expected Observed Information Note (`README.md#formalization-notes`
Item 3) -/

section T1T2FisherDiscrepancy

/-- **Exact second partial derivative of $\ell(\gamma, \delta)$ with respect to $\delta$**:
for $\delta > 0$, $\frac{\partial^2 \ell}{\partial \delta^2} = -\frac{w}{\delta^2}$. -/
theorem hasDerivAt_scoreDelta (n w : ℕ) (x : Fin w → ℝ) (U γ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (fun δ' ↦ (w : ℝ) / δ' - weibullQ n w x U γ) (-(w : ℝ) / δ ^ 2) δ := by
  have hinv : HasDerivAt (fun δ' : ℝ ↦ (w : ℝ) * δ'⁻¹) ((w : ℝ) * (-(δ ^ 2)⁻¹)) δ :=
    (hasDerivAt_inv hδ.ne').const_mul (w : ℝ)
  convert hinv.sub (hasDerivAt_const δ (weibullQ n w x U γ)) using 1
  · ext δ'
    simp [div_eq_mul_inv]
  · ring

/-- **Expected observed failure count on $2$ i.i.d. $\mathrm{Exp}(1)$ units ($m = 1, S = 1$)**:
under `Measure.pi fun _ : Fin 2 ↦ weibullRateMeasure 1 1`, $E[K] = 2 - e^{-1}$. -/
theorem expectedObservedFailureCount_fin2_unit_eq :
    ∫ x : Fin 2 → ℝ, (observedFailureCount (0 : Fin 2) 1 x : ℝ)
        ∂(Measure.pi fun _ : Fin 2 ↦ weibullRateMeasure 1 1) =
      2 - Real.exp (-1) := by
  let μ₁ := weibullRateMeasure 1 1
  let P₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ₁
  let _ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_weibullRateMeasure one_pos one_pos
  let _ : IsProbabilityMeasure (weibullRateMeasure 1 2) :=
    isProbabilityMeasure_weibullRateMeasure one_pos (by norm_num)
  let S2 : Set (Fin 2 → ℝ) := {x | observedFailureCount (0 : Fin 2) 1 x = 2}
  have hK_meas : Measurable (fun x : Fin 2 → ℝ ↦ observedFailureCount (0 : Fin 2) 1 x) := by
    have hsub : ∀ x : Fin 2 → ℝ,
        observedFailureCount (0 : Fin 2) 1 x =
          ∑ i : Fin 2, if x i ≤ t1t2StoppingTime (0 : Fin 2) 1 x then 1 else 0 := fun x ↦ by
      rw [observedFailureCount_def, Finset.card_filter]
    simp_rw [hsub]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le (measurable_pi_apply i)
      ((measurable_orderStatistic (Fin.last 1)).min
        ((measurable_orderStatistic (0 : Fin 2)).add_const 1))
  have hS2 : MeasurableSet S2 := hK_meas (measurableSet_singleton 2)
  have hfun : (fun x : Fin 2 → ℝ ↦ (observedFailureCount (0 : Fin 2) 1 x : ℝ)) =
      fun x ↦ 1 + S2.indicator (fun _ ↦ (1 : ℝ)) x := by
    ext x
    have h1 := le_observedFailureCount (0 : Fin 2) (by norm_num : (0 : ℝ) ≤ 1) x
    have h2 := observedFailureCount_le (0 : Fin 2) (1 : ℝ) x
    dsimp [S2]
    by_cases hx : observedFailureCount (0 : Fin 2) 1 x = 2
    · simp [hx]
      norm_num
    · have hk1 : observedFailureCount (0 : Fin 2) 1 x = 1 := by omega
      simp [hk1]
  have hint1 : Integrable (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) P₂ := integrable_const 1
  have hint2 : Integrable (S2.indicator (fun _ ↦ (1 : ℝ))) P₂ :=
    (integrable_const (1 : ℝ)).indicator hS2
  rw [hfun, integral_add hint1 hint2, integral_const, probReal_univ, one_smul,
    integral_indicator hS2, setIntegral_const, smul_eq_mul, mul_one]
  have hp2 : P₂.real S2 = 1 - Real.exp (-1) := by
    have hS2_eq : S2 = ({x : Fin 2 → ℝ | x 1 + 1 < x 0} ∪
        {x : Fin 2 → ℝ | x 0 + 1 < x 1})ᶜ := by
      ext x
      have hT : t1t2StoppingTime (0 : Fin 2) 1 x = min (max (x 0) (x 1)) (min (x 0) (x 1) + 1) := by
        rw [t1t2StoppingTime_def, orderStatistic_last, orderStatistic_zero]
        have hmax : Finset.univ.sup' Finset.univ_nonempty x = max (x 0) (x 1) := by
          apply le_antisymm
          · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> simp
          · exact max_le (Finset.le_sup' x (Finset.mem_univ 0))
              (Finset.le_sup' x (Finset.mem_univ 1))
        have hmin : Finset.univ.inf' Finset.univ_nonempty x = min (x 0) (x 1) := by
          apply le_antisymm
          · exact le_min (Finset.inf'_le x (Finset.mem_univ 0))
              (Finset.inf'_le x (Finset.mem_univ 1))
          · exact Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> simp
        rw [hmax, hmin]
      have hcard_eq : observedFailureCount (0 : Fin 2) 1 x = 2 ↔
          (x 0 ≤ t1t2StoppingTime (0 : Fin 2) 1 x ∧ x 1 ≤ t1t2StoppingTime (0 : Fin 2) 1 x) := by
        rw [observedFailureCount_def, Finset.card_eq_two]
        constructor
        · rintro ⟨a, b, hab, hset⟩
          have ha : a ∈ Finset.univ.filter fun i : Fin 2 ↦ x i ≤ t1t2StoppingTime 0 1 x := by
            rw [hset]; simp
          have hb : b ∈ Finset.univ.filter fun i : Fin 2 ↦ x i ≤ t1t2StoppingTime 0 1 x := by
            rw [hset]; simp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          fin_cases a <;> fin_cases b <;>
            first | exact absurd rfl hab | exact ⟨ha, hb⟩ | exact ⟨hb, ha⟩
        · rintro ⟨h0, h1⟩
          refine ⟨0, 1, by decide, ?_⟩
          ext i
          fin_cases i <;> simp [h0, h1]
      simp only [S2, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, not_or, not_lt, hcard_eq,
        hT, le_min_iff]
      constructor
      · rintro ⟨⟨_, h0'⟩, ⟨_, h1'⟩⟩
        have hm0 : min (x 0) (x 1) ≤ x 0 := min_le_left _ _
        have hm1 : min (x 0) (x 1) ≤ x 1 := min_le_right _ _
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h01, h10⟩
        rcases le_total (x 0) (x 1) with hle | hle
        · rw [min_eq_left hle]
          exact ⟨⟨le_max_left _ _, by linarith⟩, ⟨le_max_right _ _, h10⟩⟩
        · rw [min_eq_right hle]
          exact ⟨⟨le_max_left _ _, h01⟩, ⟨le_max_right _ _, by linarith⟩⟩
    let A : Set (Fin 2 → ℝ) := {x | x 1 + 1 < x 0}
    let B : Set (Fin 2 → ℝ) := {x | x 0 + 1 < x 1}
    have hA : MeasurableSet A :=
      measurableSet_lt ((measurable_pi_apply 1).add_const 1) (measurable_pi_apply 0)
    have hB : MeasurableSet B :=
      measurableSet_lt ((measurable_pi_apply 0).add_const 1) (measurable_pi_apply 1)
    have hAB : Disjoint A B := Set.disjoint_left.mpr fun x h1 h2 ↦ by
      dsimp [A, B] at h1 h2; linarith
    have hA_pre : A = (MeasurableEquiv.piFinTwo fun _ ↦ ℝ) ⁻¹' {p : ℝ × ℝ | p.2 + 1 < p.1} := by
      ext x; simp [A]
    have hB_pre : B = (MeasurableEquiv.piFinTwo fun _ ↦ ℝ) ⁻¹' {p : ℝ × ℝ | p.1 + 1 < p.2} := by
      ext x; simp [B]
    have hmeas1 : MeasurableSet {p : ℝ × ℝ | p.2 + 1 < p.1} :=
      measurableSet_lt (measurable_snd.add_const 1) measurable_fst
    have hmeas2 : MeasurableSet {p : ℝ × ℝ | p.1 + 1 < p.2} :=
      measurableSet_lt (measurable_fst.add_const 1) measurable_snd
    have h_exp_int : ∫ t : ℝ, Real.exp (-t) ∂μ₁ = 1 / 2 := by
      have hcongr2 : (fun t : ℝ ↦ weibullPDFReal 1 ((1 : ℝ) ^ (-1 / (1 : ℝ))) t * Real.exp (-t)) =
          fun t : ℝ ↦ (1 / 2 : ℝ) * weibullRatePDFReal 1 2 t := by
        ext t
        by_cases ht : 0 < t
        · have h1 : weibullPDFReal 1 ((1 : ℝ) ^ (-1 / (1 : ℝ))) t = weibullRatePDFReal 1 1 t := rfl
          rw [h1, weibullRatePDFReal_eq one_pos one_pos ht,
            weibullRatePDFReal_eq one_pos (by norm_num) ht, Real.rpow_one, sub_self, Real.rpow_zero]
          have hexp : Real.exp (-1 * t) * Real.exp (-t) = Real.exp (-2 * t) := by
            rw [← Real.exp_add]; ring_nf
          linarith [hexp]
        · simp [weibullPDFReal_of_nonpos (not_lt.mp ht),
            weibullRatePDFReal_of_nonpos (not_lt.mp ht)]
      rw [show μ₁ = weibullMeasure 1 ((1 : ℝ) ^ (-1 / (1 : ℝ))) from weibullRateMeasure_def 1 1,
        integral_weibullMeasure_eq]
      simp_rw [smul_eq_mul, hcongr2]
      rw [integral_const_mul, integral_weibullRatePDFReal_eq_one one_pos (by norm_num), mul_one]
    have hslice : ∀ y : ℝ, 0 ≤ y →
        μ₁ (Ioi (y + 1)) = ENNReal.ofReal (Real.exp (-1) * Real.exp (-y)) := fun y hy ↦ by
      have hy1 : 0 < y + 1 := by linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ _), ← Measure.real,
        Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_weibullRateMeasure_eq one_pos one_pos hy1]
      simp only [Real.rpow_one, sub_sub_cancel]
      have hexp : Real.exp (-1 * (y + 1)) = Real.exp (-1) * Real.exp (-y) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]
    have hPA : P₂ A = ENNReal.ofReal (Real.exp (-1) / 2) := by
      have hπ := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ₁)
      rw [hA_pre, hπ.measure_preimage hmeas1.nullMeasurableSet,
        Measure.prod_apply_symm hmeas1]
      have hae : (fun y : ℝ ↦ μ₁ ((fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.2 + 1 < p.1})) =ᵐ[μ₁]
          fun y : ℝ ↦ ENNReal.ofReal (Real.exp (-1) * Real.exp (-y)) := by
        filter_upwards [ae_pos_weibullMeasure 1 _] with y hy
        have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.2 + 1 < p.1} = Ioi (y + 1) := by
          ext x; simp
        rw [hpre, hslice y hy.le]
      rw [lintegral_congr_ae hae]
      have hint : Integrable (fun y : ℝ ↦ Real.exp (-1) * Real.exp (-y)) μ₁ := by
        have hcongr2 :
            (fun t : ℝ ↦ weibullPDFReal 1 ((1 : ℝ) ^ (-1 / (1 : ℝ))) t * Real.exp (-t)) =
            fun t : ℝ ↦ (1 / 2 : ℝ) * weibullRatePDFReal 1 2 t := by
          ext t
          by_cases ht : 0 < t
          · have h1 : weibullPDFReal 1 ((1 : ℝ) ^ (-1 / (1 : ℝ))) t =
                weibullRatePDFReal 1 1 t := rfl
            rw [h1, weibullRatePDFReal_eq one_pos one_pos ht,
              weibullRatePDFReal_eq one_pos (by norm_num) ht, Real.rpow_one, sub_self,
              Real.rpow_zero]
            have hexp : Real.exp (-1 * t) * Real.exp (-t) = Real.exp (-2 * t) := by
              rw [← Real.exp_add]; ring_nf
            linarith [hexp]
          · simp [weibullPDFReal_of_nonpos (not_lt.mp ht),
              weibullRatePDFReal_of_nonpos (not_lt.mp ht)]
        have hi : Integrable (fun y : ℝ ↦ Real.exp (-y)) μ₁ := by
          rw [show μ₁ = weibullMeasure 1 ((1 : ℝ) ^ (-1 / (1 : ℝ))) from
            weibullRateMeasure_def 1 1, integrable_weibullMeasure_iff]
          simp_rw [smul_eq_mul, hcongr2]
          exact (integrable_weibullPDFReal 1 _).const_mul (1 / 2)
        exact hi.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun y ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
        integral_const_mul, h_exp_int]
      congr 1
      ring
    have hPB : P₂ B = ENNReal.ofReal (Real.exp (-1) / 2) := by
      have hπ := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ₁)
      rw [hB_pre, hπ.measure_preimage hmeas2.nullMeasurableSet, Measure.prod_apply hmeas2]
      have hae : (fun x : ℝ ↦ μ₁ (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + 1 < p.2})) =ᵐ[μ₁]
          fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-1) * Real.exp (-x)) := by
        filter_upwards [ae_pos_weibullMeasure 1 _] with x hx
        have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + 1 < p.2} = Ioi (x + 1) := by
          ext y; simp
        rw [hpre, hslice x hx.le]
      rw [lintegral_congr_ae hae]
      have hint : Integrable (fun y : ℝ ↦ Real.exp (-1) * Real.exp (-y)) μ₁ := by
        have hcongr2 :
            (fun t : ℝ ↦ weibullPDFReal 1 ((1 : ℝ) ^ (-1 / (1 : ℝ))) t * Real.exp (-t)) =
            fun t : ℝ ↦ (1 / 2 : ℝ) * weibullRatePDFReal 1 2 t := by
          ext t
          by_cases ht : 0 < t
          · have h1 : weibullPDFReal 1 ((1 : ℝ) ^ (-1 / (1 : ℝ))) t =
                weibullRatePDFReal 1 1 t := rfl
            rw [h1, weibullRatePDFReal_eq one_pos one_pos ht,
              weibullRatePDFReal_eq one_pos (by norm_num) ht, Real.rpow_one, sub_self,
              Real.rpow_zero]
            have hexp : Real.exp (-1 * t) * Real.exp (-t) = Real.exp (-2 * t) := by
              rw [← Real.exp_add]; ring_nf
            linarith [hexp]
          · simp [weibullPDFReal_of_nonpos (not_lt.mp ht),
              weibullRatePDFReal_of_nonpos (not_lt.mp ht)]
        have hi : Integrable (fun y : ℝ ↦ Real.exp (-y)) μ₁ := by
          rw [show μ₁ = weibullMeasure 1 ((1 : ℝ) ^ (-1 / (1 : ℝ))) from
            weibullRateMeasure_def 1 1, integrable_weibullMeasure_iff]
          simp_rw [smul_eq_mul, hcongr2]
          exact (integrable_weibullPDFReal 1 _).const_mul (1 / 2)
        exact hi.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun y ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
        integral_const_mul, h_exp_int]
      congr 1
      ring
    rw [hS2_eq, measureReal_compl (hA.union hB), probReal_univ, Measure.real,
      measure_union hAB hB, hPA, hPB,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [hp2]
  ring

/-- **Formal counterexample to identifying the fixed-`r` Section 4 formula with T1–T2 expected
observed information (`mixture.tex:208-223`, `README.md#formalization-notes` Item 3)**:
under $2$ i.i.d. $\mathrm{Exp}(1)$ lifetimes with $m = 1, S = 1$, the expected negative second
derivative of the T1–T2 log-likelihood equals $E[K] = 2 - e^{-1} \in (1, 2)$, which differs from
the fixed-`r` Section 4 formula `weibullFisherI22 2 r 1 1` for every $r \in \mathbb{N}$. -/
theorem expectedNegSecondDerivDelta_fin2_ne_weibullFisherI22 (r : ℕ) :
    (∫ x : Fin 2 → ℝ,
        (-(deriv^[2] (fun δ' ↦
          weibullCensoredLogLikelihood 2 (observedFailureCount (0 : Fin 2) 1 x)
            (observedOrderStats (0 : Fin 2) 1 x) (t1t2StoppingTime (0 : Fin 2) 1 x) 1 δ') 1))
        ∂(Measure.pi fun _ : Fin 2 ↦ weibullRateMeasure 1 1)) ≠
      weibullFisherI22 2 r 1 1 := by
  have hintegrand : (fun x : Fin 2 → ℝ ↦
      -(deriv^[2] (fun δ' ↦
        weibullCensoredLogLikelihood 2 (observedFailureCount (0 : Fin 2) 1 x)
          (observedOrderStats (0 : Fin 2) 1 x) (t1t2StoppingTime (0 : Fin 2) 1 x) 1 δ') 1)) =
      fun x : Fin 2 → ℝ ↦ (observedFailureCount (0 : Fin 2) 1 x : ℝ) := by
    ext x
    let w := observedFailureCount (0 : Fin 2) 1 x
    let xs := observedOrderStats (0 : Fin 2) 1 x
    let U := t1t2StoppingTime (0 : Fin 2) 1 x
    have hd1 : (fun δ' ↦ deriv (fun d ↦ weibullCensoredLogLikelihood 2 w xs U 1 d) δ') =ᶠ[𝓝 1]
        fun δ' ↦ (w : ℝ) / δ' - weibullQ 2 w xs U 1 := by
      filter_upwards [eventually_gt_nhds one_pos] with δ' hδ'
      exact (hasDerivAt_weibullCensoredLogLikelihood_delta 2 w xs U 1 hδ').deriv
    have hd2 : deriv (deriv (fun d ↦ weibullCensoredLogLikelihood 2 w xs U 1 d)) 1 =
        -(w : ℝ) / (1 : ℝ) ^ 2 := by
      rw [hd1.deriv_eq]
      exact (hasDerivAt_scoreDelta 2 w xs U 1 one_pos).deriv
    change -(deriv (deriv (fun d ↦ weibullCensoredLogLikelihood 2 w xs U 1 d)) 1) = (w : ℝ)
    rw [hd2]
    ring
  rw [hintegrand, expectedObservedFailureCount_fin2_unit_eq,
    weibullFisherI22_eq_min 2 r one_pos one_pos]
  simp only [one_pow, div_one]
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlt1 : (1 : ℝ) < 2 - Real.exp (-1) := by linarith
  have hlt2 : 2 - Real.exp (-1) < 2 := by linarith
  rcases Nat.lt_trichotomy r 2 with hr01 | rfl | hr2
  · have hm : min r 2 ≤ 1 := by omega
    have hm_real : ((min r 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hm
    linarith
  · simp
  · rw [min_eq_right hr2.le]
    exact hlt2.ne

end T1T2FisherDiscrepancy

end Papers.arxiv_2308_11660
