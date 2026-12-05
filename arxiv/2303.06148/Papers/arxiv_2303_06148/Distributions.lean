/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "Probabilistic Overview
   of Probabilities of Default for Low Default Portfolios by K. Pluto and D. Tasche",
   arXiv:2303.06148 (v1), https://arxiv.org/abs/2303.06148v1, DOI:
   https://doi.org/10.17721/1812-5409.2023/2.7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_06148/README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Quantile

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Distributions and Factor-Model Quantities for Low Default Portfolios

Formalizes the foundational probability distributions, log-return factor standardization,
Vasicek conditional default transformation, and mixture cumulative distribution functions from
Sections 1 and 2 of Andrius Grigutis, *Probabilistic Overview of Probabilities of Default for
Low Default Portfolios by K. Pluto and D. Tasche* (`arXiv:2303.06148v1`).

## Main declarations

- `Papers.arxiv_2303_06148.binomPMF`, `Papers.arxiv_2303_06148.binomCDF`,
  `Papers.arxiv_2303_06148.binomPMF_eq_binomial_singleton`,
  `Papers.arxiv_2303_06148.binomCDF_eq_binomial_Iic`,
  `Papers.arxiv_2303_06148.sum_bernoulli_hasLaw_binomial`,
  `Papers.arxiv_2303_06148.binomCDF_zero`, `Papers.arxiv_2303_06148.binomCDF_self`:
  binomial probability mass and cumulative distribution functions (`\eqref{binom_m}`,
  `\eqref{binom_d}`) and their connection to sums of independent Bernoulli obligors.
- `Papers.arxiv_2303_06148.stdNormPDF`, `Papers.arxiv_2303_06148.stdNormCDF`,
  `Papers.arxiv_2303_06148.stdNormInvCDF`, `Papers.arxiv_2303_06148.normCDF_symm`:
  standard normal density, cumulative distribution function, quantile inverse, and normal symmetry.
- `Papers.arxiv_2303_06148.logReturn`, `Papers.arxiv_2303_06148.assetCorrelation`,
  `Papers.arxiv_2303_06148.standardizedFactor_hasLaw`,
  `Papers.arxiv_2303_06148.continuousCompounding_tendsto`,
  `Papers.arxiv_2303_06148.capm_expectation_sub`:
  continuously compounded log-return (`\eqref{log_return}`), asset correlation (`\eqref{rho}`),
  and standardization of the Gaussian factor model (`\eqref{log_r_rand}`).
- `Papers.arxiv_2303_06148.vasicekTransform`, `Papers.arxiv_2303_06148.vasicekMeasure`,
  `Papers.arxiv_2303_06148.vasicekBinomialCondCDF`,
  `Papers.arxiv_2303_06148.vasicekBinomialPMF`,
  `Papers.arxiv_2303_06148.vasicekBinomialCDF`:
  Vasicek conditional default probability (`\eqref{PD}`, `\eqref{Vasicek}`) and the
  Vasicek–binomial mixture PMF/CDF (`\eqref{dist_bin_s1}`, `\eqref{main_ineq}`).
- `Papers.arxiv_2303_06148.plutoTascheMixCDF`, `Papers.arxiv_2303_06148.plutoTaschePDCDF`,
  `Papers.arxiv_2303_06148.plutoTascheMixInvCDF`:
  Pluto–Tasche mixture cumulative distribution functions (`\eqref{cum_dist}`, `\eqref{dist_f}`)
  and inverse quantile function (`\eqref{p_est_syst}`).

## Source correspondence

`elsarticle-template-harv.tex` (`arXiv:2303.06148v1`):
- Section 1: binomial PMF/CDF, normal CDF symmetry.
- Section 2.1 (`\label{sub1}`, `\eqref{binom_m}`, `\eqref{binom_d}`): `binomPMF`, `binomCDF`,
  `binomPMF_eq_binomial_singleton`, `binomCDF_eq_binomial_Iic`, `sum_bernoulli_hasLaw_binomial`,
  `binomCDF_zero`, `binomCDF_self`.
- Section 2.2 (`\label{sub2}`, `\eqref{log_return}`, `\eqref{rho}`, `\eqref{PD}`, `\eqref{PD0}`,
  `\eqref{Vasicek}`, `\eqref{bin_dist_s}`, `\eqref{main_ineq}`, `\eqref{cum_dist}`,
  `\eqref{dist_f}`, `\eqref{p_est_syst}`): `logReturn`, `assetCorrelation`, `vasicekTransform`,
  `vasicekMeasure`, `vasicekBinomialCondCDF`, `vasicekBinomialPMF`, `vasicekBinomialCDF`,
  `plutoTascheMixCDF`, `plutoTaschePDCDF`, `plutoTascheMixInvCDF`.

## Formalization Notes

In Section 1 (`elsarticle-template-harv.tex`, line 169), the Beta density $b_{\alpha,\beta}(x)$
is printed with exponents $x^\alpha (1-x)^\beta$ instead of $x^{\alpha-1}(1-x)^{\beta-1}$;
we use the canonical Mathlib `ProbabilityTheory.betaPDFReal` with exponents $\alpha-1$ and
$\beta-1$, matching Section 3 and Section 4 (lines 504 and 534). See
`README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2303_06148

/-! ### Binomial and Normal Distribution Functions -/

/-- Binomial probability mass function $\binom{n}{k} p^k (1 - p)^{n - k}$ (`\eqref{binom_m}`). -/
def binomPMF (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Definitional unfolding of `binomPMF`. -/
theorem binomPMF_def (n k : ℕ) (p : ℝ) :
    binomPMF n k p = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by rfl

/-- Pointwise evaluation of `binomPMF`. -/
@[simp, grind =]
theorem binomPMF_apply (n k : ℕ) (p : ℝ) :
    binomPMF n k p = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by rfl

/-- Agreement of `binomPMF` with `ProbabilityTheory.binomial` for `p ∈ [0, 1]`. -/
theorem binomPMF_eq_binomial_singleton (n k : ℕ) (p : unitInterval) :
    ENNReal.ofReal (binomPMF n k p) = ProbabilityTheory.binomial n p {k} := by
  rw [binomPMF_apply, ProbabilityTheory.binomial_singleton]

/-- Cumulative distribution function
$\mathcal{B}in_{n,p}(k) = \sum_{i=0}^k \binom{n}{i} p^i (1-p)^{n-i}$ (`\eqref{binom_d}`). -/
def binomCDF (n k : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), binomPMF n i p

/-- Definitional unfolding of `binomCDF`. -/
theorem binomCDF_def (n k : ℕ) (p : ℝ) :
    binomCDF n k p = ∑ i ∈ Finset.range (k + 1), binomPMF n i p := by rfl

/-- Pointwise evaluation of `binomCDF`. -/
@[simp, grind =]
theorem binomCDF_apply (n k : ℕ) (p : ℝ) :
    binomCDF n k p = ∑ i ∈ Finset.range (k + 1), binomPMF n i p := by rfl

/-- At `k = 0`, the binomial cumulative distribution function equals `(1 - p) ^ n`
(`Section 2.1`). -/
theorem binomCDF_zero (n : ℕ) (p : ℝ) : binomCDF n 0 p = (1 - p) ^ n := by
  simp [binomCDF_apply, binomPMF_apply]

/-- At `k = n`, the binomial cumulative distribution function equals `1` (`Section 2.1`). -/
theorem binomCDF_self (n : ℕ) (p : ℝ) : binomCDF n n p = 1 := by
  rw [binomCDF_apply]
  have hbin := add_pow p (1 - p) n
  have hsum : ∑ i ∈ Finset.range (n + 1), p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) = 1 := by
    rw [← hbin]
    simp
  calc
    ∑ i ∈ Finset.range (n + 1), binomPMF n i p
      = ∑ i ∈ Finset.range (n + 1), p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [binomPMF_apply]
          ring
    _ = 1 := hsum

/-- Agreement of `binomCDF` with `(ProbabilityTheory.binomial n p).real (Iic k)` for
`p ∈ [0, 1]` (`\eqref{binom_d}`). -/
theorem binomCDF_eq_binomial_Iic (n k : ℕ) (p : unitInterval) :
    binomCDF n k p = (ProbabilityTheory.binomial n p).real (Iic k) := by
  have hIic : (Iic k : Set ℕ) = ⋃ i ∈ Finset.range (k + 1), ({i} : Set ℕ) := by
    ext i
    simp
  rw [hIic, measureReal_biUnion_finset
    (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
    (fun i _ ↦ measurableSet_singleton i), binomCDF_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.real, ← binomPMF_eq_binomial_singleton n i p, ENNReal.toReal_ofReal]
  rw [binomPMF_apply]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _))
    (pow_nonneg (sub_nonneg.mpr p.2.2) _)

/-- The sum $Y = \sum_{i=1}^n X_i$ of $n$ independent Bernoulli($p$) obligor default indicators
follows the binomial distribution $\mathcal{B}in(n, p)$ (`Section 2.1`, `\eqref{binom_m}`). -/
theorem sum_bernoulli_hasLaw_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {p : unitInterval} {X : Fin n → Ω → ℕ} (hIndep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p) P) :
    HasLaw (fun ω ↦ ∑ i, X i ω) (ProbabilityTheory.binomial n p) P := by
  simpa [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hIndep hX

/-- Standard normal probability density function $\varphi(x)$. -/
noncomputable def stdNormPDF (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x

/-- Definitional unfolding of `stdNormPDF`. -/
theorem stdNormPDF_def : stdNormPDF = gaussianPDFReal 0 1 := by rfl

/-- Pointwise evaluation of `stdNormPDF`. -/
@[simp, grind =]
theorem stdNormPDF_apply (x : ℝ) : stdNormPDF x = gaussianPDFReal 0 1 x := by rfl

/-- Standard normal cumulative distribution function $\Phi(x)$. -/
noncomputable def stdNormCDF (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- Definitional unfolding of `stdNormCDF`. -/
theorem stdNormCDF_def : stdNormCDF = fun x ↦ cdf (gaussianReal 0 1) x := by rfl

/-- Pointwise evaluation of `stdNormCDF`. -/
@[simp, grind =]
theorem stdNormCDF_apply (x : ℝ) : stdNormCDF x = cdf (gaussianReal 0 1) x := by rfl

/-- Inverse standard normal cumulative distribution function $\Phi^{-1}(u)$. -/
noncomputable def stdNormInvCDF (u : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile u

/-- Definitional unfolding of `stdNormInvCDF`. -/
theorem stdNormInvCDF_def : stdNormInvCDF = (gaussianReal 0 1).quantile := by rfl

/-- Pointwise evaluation of `stdNormInvCDF`. -/
@[simp, grind =]
theorem stdNormInvCDF_apply (u : ℝ) : stdNormInvCDF u = (gaussianReal 0 1).quantile u := by rfl

/-- Symmetry of the general normal cumulative distribution function:
$\Phi_{\mu,\sigma^2}(x) = 1 - \Phi_{\mu,\sigma^2}(-x + 2\mu)$ (`Section 1`). -/
theorem normCDF_symm (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    cdf (gaussianReal μ v) x = 1 - cdf (gaussianReal μ v) (-x + 2 * μ) := by
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv x,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv (-x + 2 * μ)]
  have harg : (-x + 2 * μ - μ) / √(v : ℝ) = -((x - μ) / √(v : ℝ)) := by ring
  rw [harg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- Standard normal symmetry $\Phi(-x) = 1 - \Phi(x)$. -/
theorem stdNormCDF_neg (x : ℝ) : stdNormCDF (-x) = 1 - stdNormCDF x :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

/-- Strict positivity `0 < stdNormCDF x`. -/
theorem stdNormCDF_pos (x : ℝ) : 0 < stdNormCDF x :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- Strict upper bound `stdNormCDF x < 1`. -/
theorem stdNormCDF_lt_one (x : ℝ) : stdNormCDF x < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- Strict monotonicity of `stdNormCDF`. -/
theorem strictMono_stdNormCDF : StrictMono stdNormCDF :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- Continuity of `stdNormCDF`. -/
theorem continuous_stdNormCDF : Continuous stdNormCDF := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)

/-- Right inverse identity `stdNormCDF (stdNormInvCDF u) = u` for `u ∈ (0, 1)`. -/
theorem stdNormCDF_stdNormInvCDF {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    stdNormCDF (stdNormInvCDF u) = u :=
  (gaussianReal 0 1).cdf_quantile continuous_stdNormCDF hu0 hu1

/-- Left inverse identity `stdNormInvCDF (stdNormCDF x) = x` for all `x : ℝ`. -/
theorem stdNormInvCDF_stdNormCDF (x : ℝ) : stdNormInvCDF (stdNormCDF x) = x := by
  have hx : stdNormCDF x ∈ Ioo (0 : ℝ) 1 := ⟨stdNormCDF_pos x, stdNormCDF_lt_one x⟩
  exact (gaussianReal 0 1).quantile_cdf (fun _ _ _ _ hxy ↦ strictMono_stdNormCDF hxy) hx

/-- Galois equivalence `stdNormInvCDF u ≤ x ↔ u ≤ stdNormCDF x` for `u ∈ (0, 1)`. -/
theorem stdNormInvCDF_le_iff {u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    stdNormInvCDF u ≤ x ↔ u ≤ stdNormCDF x :=
  (gaussianReal 0 1).quantile_le_iff hu0 hu1

/-- Strict Galois equivalence `x < stdNormInvCDF u ↔ stdNormCDF x < u` for `u ∈ (0, 1)`. -/
theorem lt_stdNormInvCDF_iff {u x : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    x < stdNormInvCDF u ↔ stdNormCDF x < u :=
  (gaussianReal 0 1).lt_quantile_iff hu0 hu1

/-- Antisymmetry of the standard normal quantile: `stdNormInvCDF (1 - p) = -stdNormInvCDF p` for
`p ∈ (0, 1)`. -/
theorem stdNormInvCDF_one_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    stdNormInvCDF (1 - p) = -stdNormInvCDF p := by
  have h1 : stdNormCDF (-stdNormInvCDF p) = 1 - p := by
    rw [stdNormCDF_neg, stdNormCDF_stdNormInvCDF hp0 hp1]
  rw [← h1, stdNormInvCDF_stdNormCDF]

/-! ### Log-Return Factor Standardization and Asset Correlation -/

/-- Continuously compounded logarithmic return $r_{\log} = \ln(V_F / V_I)$
(`\eqref{log_return}`). -/
noncomputable def logReturn (vF vI : ℝ) : ℝ :=
  Real.log (vF / vI)

/-- Definitional unfolding of `logReturn`. -/
theorem logReturn_def (vF vI : ℝ) : logReturn vF vI = Real.log (vF / vI) := by rfl

/-- Difference-of-logarithms identity $\ln(V_F / V_I) = \ln V_F - \ln V_I$ for $V_F, V_I > 0$. -/
theorem logReturn_eq_sub {vF vI : ℝ} (hvF : 0 < vF) (hvI : 0 < vI) :
    logReturn vF vI = Real.log vF - Real.log vI :=
  Real.log_div hvF.ne' hvI.ne'

/-- Asset correlation $\varrho = \frac{\beta^2 \sigma_S^2}{\beta^2 \sigma_S^2 + \sigma_\xi^2}$
(`\eqref{rho}`). -/
noncomputable def assetCorrelation (β σS σξ : ℝ) : ℝ :=
  (β * σS) ^ 2 / ((β * σS) ^ 2 + σξ ^ 2)

/-- Definitional unfolding of `assetCorrelation`. -/
theorem assetCorrelation_def (β σS σξ : ℝ) :
    assetCorrelation β σS σξ = (β * σS) ^ 2 / ((β * σS) ^ 2 + σξ ^ 2) := by rfl

/-- Nonnegativity of `assetCorrelation`. -/
theorem assetCorrelation_nonneg (β σS σξ : ℝ) : 0 ≤ assetCorrelation β σS σξ := by
  rw [assetCorrelation_def]
  exact div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Strict upper bound `assetCorrelation β σS σξ < 1` whenever the idiosyncratic volatility
`σξ` is nonzero (`Section 2.2`). -/
theorem assetCorrelation_lt_one (β σS : ℝ) {σξ : ℝ} (hσξ : σξ ≠ 0) :
    assetCorrelation β σS σξ < 1 := by
  rw [assetCorrelation_def]
  have hpos : 0 < (β * σS) ^ 2 + σξ ^ 2 := by positivity
  rw [div_lt_one hpos]
  linarith [sq_pos_of_ne_zero hσξ]

/-- Standardized combination $\sqrt{\varrho}\tilde{S} + \sqrt{1-\varrho}\tilde{\xi}$ of two
independent standard normal random variables is again standard normal (`Section 2.2`). -/
theorem standardizedFactor_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S ξ : Ω → ℝ} (hIndep : IndepFun S ξ P)
    (hS : HasLaw S (gaussianReal 0 1) P) (hξ : HasLaw ξ (gaussianReal 0 1) P)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    HasLaw (fun ω ↦ √ρ * S ω + √(1 - ρ) * ξ ω) (gaussianReal 0 1) P := by
  have h1 : HasLaw (fun ω ↦ √ρ * S ω)
      (gaussianReal (√ρ * 0) (⟨(√ρ) ^ 2, sq_nonneg _⟩ * 1)) P :=
    gaussianReal_const_mul hS (√ρ)
  have h2 : HasLaw (fun ω ↦ √(1 - ρ) * ξ ω)
      (gaussianReal (√(1 - ρ) * 0) (⟨(√(1 - ρ)) ^ 2, sq_nonneg _⟩ * 1)) P :=
    gaussianReal_const_mul hξ (√(1 - ρ))
  have hIndep' : IndepFun (fun ω ↦ √ρ * S ω) (fun ω ↦ √(1 - ρ) * ξ ω) P :=
    hIndep.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hIndep' h1 h2
  refine ⟨h1.aemeasurable.add h2.aemeasurable, hsum.trans ?_⟩
  congr 1
  · ring
  · ext
    change (√ρ) ^ 2 * 1 + (√(1 - ρ)) ^ 2 * 1 = 1
    rw [Real.sq_sqrt hρ0, Real.sq_sqrt (sub_nonneg.mpr hρ1)]
    ring

/-! ### Vasicek Transformation and Mixture Distribution Functions -/

/-- Conditional default probability given systematic factor $x$:
$\Phi\left(\frac{\Phi^{-1}(p) - \sqrt{\varrho} x}{\sqrt{1 - \varrho}}\right)$ (`\eqref{PD}`,
`\eqref{Vasicek}`). -/
noncomputable def vasicekTransform (p ρ x : ℝ) : ℝ :=
  stdNormCDF ((stdNormInvCDF p - √ρ * x) / √(1 - ρ))

/-- Definitional unfolding of `vasicekTransform`. -/
theorem vasicekTransform_def (p ρ x : ℝ) :
    vasicekTransform p ρ x = stdNormCDF ((stdNormInvCDF p - √ρ * x) / √(1 - ρ)) := by rfl

/-- Pointwise evaluation of `vasicekTransform`. -/
@[simp, grind =]
theorem vasicekTransform_apply (p ρ x : ℝ) :
    vasicekTransform p ρ x = stdNormCDF ((stdNormInvCDF p - √ρ * x) / √(1 - ρ)) := by rfl

/-- Complement identity
$1 - \Phi\left(\frac{\Phi^{-1}(p) - \sqrt{\varrho} x}{\sqrt{1-\varrho}}\right)
= \Phi\left(\sqrt{\frac{\varrho}{1-\varrho}} x - \frac{\Phi^{-1}(p)}{\sqrt{1-\varrho}}\right)$
(`\eqref{PD0}`). -/
theorem one_sub_vasicekTransform {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (p x : ℝ) :
    1 - vasicekTransform p ρ x =
      stdNormCDF (√(ρ / (1 - ρ)) * x - stdNormInvCDF p / √(1 - ρ)) := by
  rw [vasicekTransform_apply, ← stdNormCDF_neg]
  congr 1
  have h1m : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1.le
  rw [Real.sqrt_div hρ0]
  ring

/-- The Vasicek distribution on $\mathbb{R}$, defined as the pushforward of `gaussianReal 0 1`
under `vasicekTransform p ρ` (`\eqref{Vasicek}`). -/
noncomputable def vasicekMeasure (p ρ : ℝ) : Measure ℝ :=
  (gaussianReal 0 1).map (vasicekTransform p ρ)

/-- Definitional unfolding of `vasicekMeasure`. -/
theorem vasicekMeasure_def (p ρ : ℝ) :
    vasicekMeasure p ρ = (gaussianReal 0 1).map (vasicekTransform p ρ) := by rfl

/-- Conditional binomial cumulative distribution function
$\mathbb{P}(\mathcal{D} \le k \mid \tilde{S} = x)$ (`\eqref{bin_dist_s}`). -/
noncomputable def vasicekBinomialCondCDF (n k : ℕ) (p ρ x : ℝ) : ℝ :=
  binomCDF n k (vasicekTransform p ρ x)

/-- Definitional unfolding of `vasicekBinomialCondCDF`. -/
theorem vasicekBinomialCondCDF_def (n k : ℕ) (p ρ x : ℝ) :
    vasicekBinomialCondCDF n k p ρ x = binomCDF n k (vasicekTransform p ρ x) := by rfl

/-- Pointwise evaluation of `vasicekBinomialCondCDF`. -/
@[simp, grind =]
theorem vasicekBinomialCondCDF_apply (n k : ℕ) (p ρ x : ℝ) :
    vasicekBinomialCondCDF n k p ρ x = binomCDF n k (vasicekTransform p ρ x) := by rfl

/-- Unconditional Vasicek–binomial mixture probability $\mathbb{P}(\mathcal{D} \le k)$ appearing
on the left-hand side of `\eqref{main_ineq}`. -/
noncomputable def vasicekBinomialCDF (n k : ℕ) (p ρ : ℝ) : ℝ :=
  ∫ x, stdNormPDF x * vasicekBinomialCondCDF n k p ρ x

/-- Definitional unfolding of `vasicekBinomialCDF`. -/
theorem vasicekBinomialCDF_def (n k : ℕ) (p ρ : ℝ) :
    vasicekBinomialCDF n k p ρ = ∫ x, stdNormPDF x * vasicekBinomialCondCDF n k p ρ x := by rfl

/-- When `k = n`, the Vasicek–binomial mixture probability equals `1` (`Section 2.2`). -/
theorem vasicekBinomialCDF_self (n : ℕ) (p ρ : ℝ) :
    vasicekBinomialCDF n n p ρ = 1 := by
  rw [vasicekBinomialCDF_def]
  simp only [vasicekBinomialCondCDF_apply, binomCDF_self, mul_one, stdNormPDF_apply]
  exact integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- When `ρ = 0`, the Vasicek–binomial mixture probability reduces to the independent binomial
cumulative distribution function `binomCDF n k p` (`Section 2.2`). -/
theorem vasicekBinomialCDF_zero_rho (n k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    vasicekBinomialCDF n k p 0 = binomCDF n k p := by
  rw [vasicekBinomialCDF_def]
  have htr : ∀ x, vasicekBinomialCondCDF n k p 0 x = binomCDF n k p := by
    intro x
    rw [vasicekBinomialCondCDF_apply, vasicekTransform_apply]
    simp only [Real.sqrt_zero, zero_mul, sub_zero, Real.sqrt_one, div_one,
      stdNormCDF_stdNormInvCDF hp0 hp1]
  simp_rw [htr, stdNormPDF_apply]
  rw [MeasureTheory.integral_mul_const, integral_gaussianPDFReal_eq_one 0 one_ne_zero, one_mul]

/-- Probability mass function of the Vasicek–binomial mixture distribution at `i` defaults
(`\eqref{dist_bin_s1}`). -/
noncomputable def vasicekBinomialPMF (n i : ℕ) (p ρ : ℝ) : ℝ :=
  ∫ x, stdNormPDF x * binomPMF n i (vasicekTransform p ρ x)

/-- Definitional unfolding of `vasicekBinomialPMF`. -/
theorem vasicekBinomialPMF_def (n i : ℕ) (p ρ : ℝ) :
    vasicekBinomialPMF n i p ρ =
      ∫ x, stdNormPDF x * binomPMF n i (vasicekTransform p ρ x) := by rfl

/-- The Pluto–Tasche mixture cumulative distribution function $F_{\alpha,\beta,\varrho}(y)$
defined in `\eqref{cum_dist}`:
$$F_{\alpha,\beta,\varrho}(y) =
\int_0^1 \mathcal{B}_{\alpha,\beta}\!\left(
\Phi\!\left(\sqrt{\frac{\varrho}{1-\varrho}}\Phi^{-1}(x) + y\right)\right) dx.$$ -/
noncomputable def plutoTascheMixCDF (a b ρ y : ℝ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1,
    TauCeti.regularizedIncompleteBeta a b
      (stdNormCDF (√(ρ / (1 - ρ)) * stdNormInvCDF x + y))

/-- Definitional unfolding of `plutoTascheMixCDF`. -/
theorem plutoTascheMixCDF_def (a b ρ y : ℝ) :
    plutoTascheMixCDF a b ρ y =
      ∫ x in Ioo (0 : ℝ) 1,
        TauCeti.regularizedIncompleteBeta a b
          (stdNormCDF (√(ρ / (1 - ρ)) * stdNormInvCDF x + y)) := by rfl

/-- The transformed cumulative distribution function $\tilde{F}_{\alpha,\beta,\varrho}(p)$ in
terms of the default probability $p \in (0, 1)$ (`\eqref{dist_f}`):
$$\tilde{F}_{\alpha,\beta,\varrho}(p) =
1 - F_{\alpha,\beta,\varrho}\!\left(-\frac{\Phi^{-1}(p)}{\sqrt{1-\varrho}}\right).$$ -/
noncomputable def plutoTaschePDCDF (a b ρ p : ℝ) : ℝ :=
  1 - plutoTascheMixCDF a b ρ (-stdNormInvCDF p / √(1 - ρ))

/-- Definitional unfolding of `plutoTaschePDCDF`. -/
theorem plutoTaschePDCDF_def (a b ρ p : ℝ) :
    plutoTaschePDCDF a b ρ p =
      1 - plutoTascheMixCDF a b ρ (-stdNormInvCDF p / √(1 - ρ)) := by rfl

/-- Continuous compounding limit $\lim_{n \to \infty} (1 + r / n)^n = e^r$ (`Section 2.2`). -/
theorem continuousCompounding_tendsto (r : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (1 + r / (n : ℝ)) ^ n) Filter.atTop (𝓝 (Real.exp r)) := by
  by_cases hr : r = 0
  · simp [hr]
  have hlog : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 + r / (n : ℝ)))
      Filter.atTop (𝓝 r) := by
    have hd := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero
    have hdiv : Filter.Tendsto (fun n : ℕ ↦ r / (n : ℝ)) Filter.atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      exact div_ne_zero hr (Nat.cast_ne_zero.mpr hn.ne')
    have hcomp := (hd.comp hdiv).const_mul r
    have hlim : Filter.Tendsto (fun n : ℕ ↦ r * ((r / (n : ℝ))⁻¹ •
        (Real.log (1 + r / (n : ℝ)) - Real.log 1))) Filter.atTop (𝓝 r) := by
      simpa using hcomp
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [Real.log_one, sub_zero, smul_eq_mul, inv_div]
    field_simp [hr, hn0]
  refine (Real.continuous_exp.tendsto r |>.comp hlog).congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt |r|
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_right N 1) hn)
  have hnr : |r| < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast (le_trans (le_max_left N 1) hn))
  have hpos : 0 < 1 + r / (n : ℝ) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
    have habs : |r / (n : ℝ)| < 1 := by
      rw [abs_div, abs_of_pos hnpos, div_lt_one hnpos]
      exact hnr
    linarith [(abs_lt.mp habs).1]
  simp only [Function.comp_apply]
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]

/-- Linear expectation identity $\mathbb{E}(r_{\log} - \xi) = \beta \mathbb{E} S$ for the
factor model $r_{\log} = \beta S + \xi$ (`Section 2.2`). -/
theorem capm_expectation_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {rLog S ξ : Ω → ℝ} (β : ℝ) (hr : ∀ ω, rLog ω = β * S ω + ξ ω) :
    ∫ ω, (rLog ω - ξ ω) ∂P = β * ∫ ω, S ω ∂P := by
  have heq : (fun ω ↦ rLog ω - ξ ω) = fun ω ↦ β * S ω := by
    ext ω
    rw [hr ω]
    ring
  rw [heq, integral_const_mul]

private lemma integrableOn_plutoTascheIntegrand (a b ρ y : ℝ) :
    IntegrableOn
      (fun x ↦ TauCeti.regularizedIncompleteBeta a b
        (stdNormCDF (√(ρ / (1 - ρ)) * stdNormInvCDF x + y)))
      (Ioo (0 : ℝ) 1) volume := by
  have hmeas : Measurable (fun x ↦ TauCeti.regularizedIncompleteBeta a b
      (stdNormCDF (√(ρ / (1 - ρ)) * stdNormInvCDF x + y))) :=
    (TauCeti.regularizedIncompleteBeta_monotone a b).measurable.comp
      (continuous_stdNormCDF.measurable.comp
        ((measurable_const.mul (gaussianReal 0 1).measurable_quantile).add measurable_const))
  exact Integrable.of_mem_Icc 0 1 hmeas.aemeasurable
    (ae_of_all _ fun _ ↦ ⟨TauCeti.regularizedIncompleteBeta_nonneg _ _ _,
      TauCeti.regularizedIncompleteBeta_le_one _ _ _⟩)

/-- Strict positivity `0 < plutoTascheMixCDF a b ρ y` for `a > 0` and `b > 0`. -/
theorem plutoTascheMixCDF_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ρ y : ℝ) :
    0 < plutoTascheMixCDF a b ρ y := by
  rw [plutoTascheMixCDF_def,
    integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun _ ↦ TauCeti.regularizedIncompleteBeta_nonneg a b _)
      (integrableOn_plutoTascheIntegrand a b ρ y)]
  have hsupp : Function.support (fun x ↦ TauCeti.regularizedIncompleteBeta a b
      (stdNormCDF (√(ρ / (1 - ρ)) * stdNormInvCDF x + y))) = univ := by
    ext x
    simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
    exact ((TauCeti.regularizedIncompleteBeta_pos_iff ha hb).mpr (stdNormCDF_pos _)).ne'
  rw [hsupp]
  simp [Real.volume_Ioo]

/-- Strict upper bound `plutoTascheMixCDF a b ρ y < 1` for `a > 0` and `b > 0`. -/
theorem plutoTascheMixCDF_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ρ y : ℝ) :
    plutoTascheMixCDF a b ρ y < 1 := by
  rw [plutoTascheMixCDF_def]
  have h1 : ∫ _x in Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by simp [Measure.real, Real.volume_Ioo]
  conv_rhs => rw [← h1]
  rw [← sub_pos, ← integral_sub
    (integrableOn_const (by simp [Real.volume_Ioo]))
    (integrableOn_plutoTascheIntegrand a b ρ y)]
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun _ ↦ sub_nonneg.mpr (TauCeti.regularizedIncompleteBeta_le_one a b _))
    ((integrableOn_const (by simp [Real.volume_Ioo])).sub
      (integrableOn_plutoTascheIntegrand a b ρ y))]
  have hsupp : Function.support (fun x ↦ (1 : ℝ) - TauCeti.regularizedIncompleteBeta a b
      (stdNormCDF (√(ρ / (1 - ρ)) * stdNormInvCDF x + y))) = univ := by
    ext x
    simp only [Function.mem_support, ne_eq, mem_univ, iff_true, sub_ne_zero]
    exact ((TauCeti.regularizedIncompleteBeta_lt_one_iff ha hb).mpr (stdNormCDF_lt_one _)).ne'
  rw [hsupp]
  simp [Real.volume_Ioo]

/-- Strict monotonicity of `y ↦ plutoTascheMixCDF a b ρ y` for `a > 0` and `b > 0`. -/
theorem strictMono_plutoTascheMixCDF {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ρ : ℝ) :
    StrictMono (plutoTascheMixCDF a b ρ) := by
  intro y₁ y₂ hy
  rw [plutoTascheMixCDF_def, plutoTascheMixCDF_def, ← sub_pos, ← integral_sub
    (integrableOn_plutoTascheIntegrand a b ρ y₂)
    (integrableOn_plutoTascheIntegrand a b ρ y₁)]
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x ↦ sub_nonneg.mpr (TauCeti.regularizedIncompleteBeta_monotone a b
      (strictMono_stdNormCDF.monotone (by linarith))))
    ((integrableOn_plutoTascheIntegrand a b ρ y₂).sub
      (integrableOn_plutoTascheIntegrand a b ρ y₁))]
  have hsupp : Function.support (fun x ↦
      TauCeti.regularizedIncompleteBeta a b
        (stdNormCDF (√(ρ / (1 - ρ)) * stdNormInvCDF x + y₂)) -
      TauCeti.regularizedIncompleteBeta a b
        (stdNormCDF (√(ρ / (1 - ρ)) * stdNormInvCDF x + y₁))) = univ := by
    ext x
    simp only [Function.mem_support, ne_eq, mem_univ, iff_true, sub_ne_zero]
    refine (TauCeti.strictMonoOn_regularizedIncompleteBeta ha hb
      ⟨(stdNormCDF_pos _).le, (stdNormCDF_lt_one _).le⟩
      ⟨(stdNormCDF_pos _).le, (stdNormCDF_lt_one _).le⟩ ?_).ne'
    exact strictMono_stdNormCDF (by linarith)
  rw [hsupp]
  simp [Real.volume_Ioo]

/-- Continuity of `y ↦ plutoTascheMixCDF a b ρ y` for `a > 0` and `b > 0`. -/
theorem continuous_plutoTascheMixCDF {a b : ℝ} (ha : 0 < a) (_hb : 0 < b) (ρ : ℝ) :
    Continuous (plutoTascheMixCDF a b ρ) := by
  rw [continuous_iff_seqContinuous]
  intro u y huy
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (integrableOn_plutoTascheIntegrand a b ρ (u n)).1)
    (integrableOn_const (by simp [Real.volume_Ioo]))
    (fun n ↦ ae_of_all _ fun x ↦ ?_)
    (ae_of_all _ fun x ↦ ?_)
  · rw [Real.norm_of_nonneg (TauCeti.regularizedIncompleteBeta_nonneg a b _)]
    exact TauCeti.regularizedIncompleteBeta_le_one a b _
  · have hlim : Filter.Tendsto (fun n ↦ √(ρ / (1 - ρ)) * stdNormInvCDF x + u n)
        Filter.atTop (𝓝 (√(ρ / (1 - ρ)) * stdNormInvCDF x + y)) :=
      ((continuous_const.add continuous_id).tendsto y).comp huy
    exact ((TauCeti.continuous_regularizedIncompleteBeta ha.ne' b).continuousAt.comp
      continuous_stdNormCDF.continuousAt).tendsto.comp hlim

/-- Upper tail limit $\lim_{y \to +\infty} F_{a,b,\varrho}(y) = 1$ for `a > 0` and `b > 0`. -/
theorem tendsto_plutoTascheMixCDF_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ρ : ℝ) :
    Filter.Tendsto (plutoTascheMixCDF a b ρ) Filter.atTop (nhds 1) := by
  have h1 : ∫ _x in Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by simp [Measure.real, Real.volume_Ioo]
  conv_rhs => rw [← h1]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Filter.Eventually.of_forall fun y ↦ (integrableOn_plutoTascheIntegrand a b ρ y).1)
    (Filter.Eventually.of_forall fun y ↦ ae_of_all _ fun x ↦ ?_)
    (integrableOn_const (by simp [Real.volume_Ioo]))
    (ae_of_all _ fun x ↦ ?_)
  · rw [Real.norm_of_nonneg (TauCeti.regularizedIncompleteBeta_nonneg a b _)]
    exact TauCeti.regularizedIncompleteBeta_le_one a b _
  · have hlim1 : Filter.Tendsto (fun y : ℝ ↦ stdNormCDF (√(ρ / (1 - ρ)) * stdNormInvCDF x + y))
        Filter.atTop (nhds 1) := by
      have harg : Filter.Tendsto (fun y : ℝ ↦ √(ρ / (1 - ρ)) * stdNormInvCDF x + y)
          Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left Filter.atTop _ Filter.tendsto_id
      exact (tendsto_cdf_atTop (gaussianReal 0 1)).comp harg
    have hcont : ContinuousAt (TauCeti.regularizedIncompleteBeta a b) 1 :=
      (TauCeti.continuous_regularizedIncompleteBeta ha.ne' b).continuousAt
    have h1eq : TauCeti.regularizedIncompleteBeta a b 1 = 1 :=
      TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le hb le_rfl
    conv_rhs => rw [← h1eq]
    exact hcont.tendsto.comp hlim1

/-- Lower tail limit $\lim_{y \to -\infty} F_{a,b,\varrho}(y) = 0$ for `a > 0` and `b > 0`. -/
theorem tendsto_plutoTascheMixCDF_atBot {a b : ℝ} (ha : 0 < a) (_hb : 0 < b) (ρ : ℝ) :
    Filter.Tendsto (plutoTascheMixCDF a b ρ) Filter.atBot (nhds 0) := by
  have h0 : ∫ _x in Ioo (0 : ℝ) 1, (0 : ℝ) = 0 := by simp
  conv_rhs => rw [← h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Filter.Eventually.of_forall fun y ↦ (integrableOn_plutoTascheIntegrand a b ρ y).1)
    (Filter.Eventually.of_forall fun y ↦ ae_of_all _ fun x ↦ ?_)
    (integrableOn_const (by simp [Real.volume_Ioo]))
    (ae_of_all _ fun x ↦ ?_)
  · rw [Real.norm_of_nonneg (TauCeti.regularizedIncompleteBeta_nonneg a b _)]
    exact TauCeti.regularizedIncompleteBeta_le_one a b _
  · have hlim0 : Filter.Tendsto (fun y : ℝ ↦ stdNormCDF (√(ρ / (1 - ρ)) * stdNormInvCDF x + y))
        Filter.atBot (nhds 0) := by
      have harg : Filter.Tendsto (fun y : ℝ ↦ √(ρ / (1 - ρ)) * stdNormInvCDF x + y)
          Filter.atBot Filter.atBot :=
        Filter.tendsto_atBot_add_const_left Filter.atBot _ Filter.tendsto_id
      exact (tendsto_cdf_atBot (gaussianReal 0 1)).comp harg
    have hcont : ContinuousAt (TauCeti.regularizedIncompleteBeta a b) 0 :=
      (TauCeti.continuous_regularizedIncompleteBeta ha.ne' b).continuousAt
    have hz : TauCeti.regularizedIncompleteBeta a b 0 = 0 :=
      TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' b le_rfl
    conv_rhs => rw [← hz]
    exact hcont.tendsto.comp hlim0

/-- Inverse cumulative distribution function $F_{a,b,\varrho}^{-1}(u)$ (`\eqref{p_est_syst}`). -/
noncomputable def plutoTascheMixInvCDF (a b ρ u : ℝ) : ℝ :=
  sSup {y : ℝ | plutoTascheMixCDF a b ρ y ≤ u}

/-- Definitional unfolding of `plutoTascheMixInvCDF`. -/
theorem plutoTascheMixInvCDF_def (a b ρ u : ℝ) :
    plutoTascheMixInvCDF a b ρ u = sSup {y : ℝ | plutoTascheMixCDF a b ρ y ≤ u} := by rfl

/-- Right-inverse identity $F_{a,b,\varrho}(F_{a,b,\varrho}^{-1}(u)) = u$ for $u \in (0, 1)$. -/
theorem plutoTascheMixCDF_plutoTascheMixInvCDF {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ρ : ℝ)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    plutoTascheMixCDF a b ρ (plutoTascheMixInvCDF a b ρ u) = u := by
  have hrange : range (plutoTascheMixCDF a b ρ) = Ioo 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      exact ⟨plutoTascheMixCDF_pos ha hb ρ y, plutoTascheMixCDF_lt_one ha hb ρ y⟩
    · intro w hw
      have hbot := (tendsto_plutoTascheMixCDF_atBot ha hb ρ).eventually (eventually_lt_nhds hw.1)
      have htop := (tendsto_plutoTascheMixCDF_atTop ha hb ρ).eventually (eventually_gt_nhds hw.2)
      obtain ⟨y₁, hy₁⟩ := hbot.exists
      obtain ⟨y₂, hy₂⟩ := htop.exists
      have hle : y₁ ≤ y₂ := by
        by_contra hlt
        push Not at hlt
        linarith [strictMono_plutoTascheMixCDF ha hb ρ hlt]
      have hmem := intermediate_value_Icc hle (continuous_plutoTascheMixCDF ha hb ρ).continuousOn
        ⟨hy₁.le, hy₂.le⟩
      obtain ⟨y, _, rfl⟩ := hmem
      exact ⟨y, rfl⟩
  have hmem_u : u ∈ range (plutoTascheMixCDF a b ρ) := hrange.symm ▸ (⟨hu0, hu1⟩ : u ∈ Ioo 0 1)
  obtain ⟨y₀, hy₀⟩ := hmem_u
  have hset : {y : ℝ | plutoTascheMixCDF a b ρ y ≤ u} = Iic y₀ := by
    ext y
    simp only [mem_ofPred_eq, mem_Iic, ← hy₀]
    exact (strictMono_plutoTascheMixCDF ha hb ρ).le_iff_le
  rw [plutoTascheMixInvCDF_def, hset, csSup_Iic, hy₀]

/-- Left-inverse identity $F_{a,b,\varrho}^{-1}(F_{a,b,\varrho}(y)) = y$ for all $y \in \mathbb{R}$.
-/
theorem plutoTascheMixInvCDF_plutoTascheMixCDF {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ρ y : ℝ) :
    plutoTascheMixInvCDF a b ρ (plutoTascheMixCDF a b ρ y) = y := by
  have hset : {z : ℝ | plutoTascheMixCDF a b ρ z ≤ plutoTascheMixCDF a b ρ y} = Iic y := by
    ext z
    simp only [mem_ofPred_eq, mem_Iic]
    exact (strictMono_plutoTascheMixCDF ha hb ρ).le_iff_le
  rw [plutoTascheMixInvCDF_def, hset, csSup_Iic]

/-- Galois connection $y \le F_{a,b,\varrho}^{-1}(u) \iff F_{a,b,\varrho}(y) \le u$ for
$u \in (0, 1)$. -/
theorem le_plutoTascheMixInvCDF_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ρ : ℝ)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (y : ℝ) :
    y ≤ plutoTascheMixInvCDF a b ρ u ↔ plutoTascheMixCDF a b ρ y ≤ u := by
  conv_rhs => rw [← plutoTascheMixCDF_plutoTascheMixInvCDF ha hb ρ hu0 hu1]
  exact ((strictMono_plutoTascheMixCDF ha hb ρ).le_iff_le).symm

end Papers.arxiv_2303_06148
