module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Óscar Ciaurri, Luis M. Navas, Francisco J.
   Ruiz, Juan L. Varona, "The computation of $\zeta(2k)$, $\beta(2k+1)$ and beyond by using
   telescoping series", arXiv:2307.08063, https://arxiv.org/abs/2307.08063, DOI:
   https://doi.org/10.1007/978-3-031-69646-6_3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.BernoulliPolynomial.DiscreteAntidifference
import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import PaperLib.NumberTheory.LSeries.DirichletEta.Series
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Telescoping-Series Evaluation of $\zeta(2k)$ and $\zeta(2k+1)$ via Bernoulli Polynomials

This module formalizes Sections 1–3 of Óscar Ciaurri, Luis M. Navas, Francisco J. Ruiz, and
Juan L. Varona, *"The computation of $\zeta(2k)$, $\beta(2k+1)$ and beyond by using telescoping
series"* (`arXiv:2307.08063v1`) under standard Lean axioms:
* exponential generating series of the Bernoulli polynomials on $\{z \in \mathbb{C} : \|z\| <
  2\pi\}$ and on $(-2\pi, 2\pi) \subset \mathbb{R}$, monicity and degree of $B_k(x)$, and the
  convergent Dirichlet series and multiplicative relations for $\zeta(s)$, $\eta(s)$, and
  $\lambda(s)$ on $\mathrm{Re}(s) > 1$;
* basic polynomial, derivative, reflection symmetry, odd-index endpoint vanishing, and unit-interval
  integral properties of `bernoulliFun`;
* the cosine and sine Fourier-type integrals $I_{k,m}$ and $J_{k,m}$ via integration by parts,
  the $C^1$ Riemann–Lebesgue lemma on $[0, 1]$, the telescoping-series proof of Euler's formula for
  $\zeta(2k)$ (and resulting evaluations of $\eta(2k)$ and $\lambda(2k)$), and the integral formula
  for $\zeta(2k+1)$.

## Main declarations

- `Papers.«arxiv-2307.08063».bernoulli_generating_hasSum`,
  `Papers.«arxiv-2307.08063».bernoulliFun_generating_hasSum`,
  `Papers.«arxiv-2307.08063».monic_and_natDegree_bernoulli`: complex and real exponential
  generating series, monicity, and degree of Bernoulli polynomials
- `Papers.«arxiv-2307.08063».dirichletLambda`,
  `Papers.«arxiv-2307.08063».zeta_hasSum_of_one_lt_re`,
  `Papers.«arxiv-2307.08063».eta_hasSum_of_one_lt_re`,
  `Papers.«arxiv-2307.08063».lambda_hasSum_of_one_lt_re`,
  `Papers.«arxiv-2307.08063».eta_series_eq`,
  `Papers.«arxiv-2307.08063».lambda_series_eq`: Dirichlet $\zeta$, $\eta$, and $\lambda$ series
  and algebraic reductions for $\mathrm{Re}(s) > 1$ and real $\sigma > 1$
- `Papers.«arxiv-2307.08063».x_pow_eq_sum_bernoulliFun`,
  `Papers.«arxiv-2307.08063».bernoulliFun_low_degree`,
  `Papers.«arxiv-2307.08063».bernoulliFun_deriv_of_pos`,
  `Papers.«arxiv-2307.08063».bernoulliFun_symm`,
  `Papers.«arxiv-2307.08063».bernoulliFun_odd_eval_endpoints`,
  `Papers.«arxiv-2307.08063».integral_bernoulliFun_unit`: Bernoulli polynomial properties
- `Papers.«arxiv-2307.08063».bernoulliCosIntegral`,
  `Papers.«arxiv-2307.08063».lem_Ikm_counterexample_k0`,
  `Papers.«arxiv-2307.08063».lem_Ikm`: evaluation of $I_{k,m}$, $k = 0$ counterexample, and
  repaired theorem for $k \ge 1$
- `Papers.«arxiv-2307.08063».cos_mul_eq_sin_sub_sin_div`,
  `Papers.«arxiv-2307.08063».lemma_riemannLebesgue_c1`,
  `Papers.«arxiv-2307.08063».teo_zeta2k`,
  `Papers.«arxiv-2307.08063».riemannZeta_two_mul_eq`: telescoping-series proof of Euler's
  $\zeta(2k)$ formula
- `Papers.«arxiv-2307.08063».bernoulliSinIntegral`,
  `Papers.«arxiv-2307.08063».bernoulliSinIntegral_eq`,
  `Papers.«arxiv-2307.08063».sin_mul_eq_neg_cos_sub_cos_div`,
  `Papers.«arxiv-2307.08063».intervalIntegrable_bernoulliFun_odd_mul_cot`,
  `Papers.«arxiv-2307.08063».zeta_two_mul_add_one_hasSum`: integral representation for
  $\zeta(2k + 1)$

## Source correspondence (`main.tex`)

- Section 1 (`\label{sec:intro}`):
  - `\label{eq:polBerEu}`: `bernoulli_generating_hasSum`, `bernoulliFun_generating_hasSum`,
    `bernoulliFun_generating_hasSum_of_abs_lt`, `monic_and_natDegree_bernoulli`
  - `\label{eq:dosseries}` and Dirichlet $\eta, \lambda$ remark: `dirichletLambda`,
    `zeta_hasSum_of_one_lt_re`, `eta_hasSum_of_one_lt_re`, `eta_series_eq`, `eta_series_real_eq`,
    `lambda_hasSum_of_one_lt_re`, `lambda_series_eq`, `lambda_series_real_eq`
  - `\label{eq:sumber}`: `teo_zeta2k`, `zeta_two_mul_tsum_eq`, `riemannZeta_two_mul_eq`,
    `dirichletEta_two_mul_eq`, `dirichletLambda_two_mul_eq`
- Section 2 (`\label{sec:propBE}`):
  - `x_pow_eq_sum_bernoulliFun`, `bernoulliFun_low_degree`, `bernoulliFun_one_endpoints`
  - `\label{eq:derivBer}`: `bernoulliFun_deriv_of_pos`
  - `\label{eq:simetriaBer}`: `bernoulliFun_symm`
  - `\label{eq:odd0}`: `bernoulliFun_odd_eval_endpoints`, `bernoulliFun_even_eval_endpoints`
  - `\label{eq:intBer}`: `integral_bernoulliFun_unit`
- Section 3 (`\label{sec:sumB}`):
  - `\label{lem:Ikm}`, `\label{eq:evalInt}`: `bernoulliCosIntegral`,
    `bernoulliCosIntegral_zero_left`, `lem_Ikm_counterexample_k0`,
    `bernoulliCosIntegral_one_left`, `bernoulliCosIntegral_recurrence`, `lem_Ikm`
  - `\label{eq:idtrig}`: `cos_mul_eq_sin_sub_sin_div`
  - `\label{lem:RL}`: `tendsto_integral_mul_sin_of_hasDerivWithinAt`, `lemma_riemannLebesgue_c1`,
    `tendsto_integral_mul_cos_of_hasDerivWithinAt`, `lemma_riemannLebesgue_cos_c1`
  - `\label{teo:zeta2k}`, `\label{eq:zeta2k}`, `\label{eq:limBer0}`: `teo_zeta2k`,
    `zeta_two_mul_tsum_eq`, `riemannZeta_two_mul_eq`
  - Odd-zeta remark: `bernoulliSinIntegral`, `bernoulliSinIntegral_eq`,
    `sin_mul_eq_neg_cos_sub_cos_div`, `intervalIntegrable_bernoulliFun_odd_mul_cot`,
    `zeta_two_mul_add_one_hasSum`, `riemannZeta_two_mul_add_one_eq`
-/

@[expose] public section

namespace Papers.arxiv_2307_08063

section IntroAndDirichlet

open Complex Filter MeasureTheory Set
open scoped Topology

/-- Exponential generating series for the Bernoulli polynomials on the punctured open disk
$0 < \|z\| < 2\pi$ in $\mathbb{C}$:
$\sum_{k=0}^\infty B_k(x) \frac{z^k}{k!} = \frac{z e^{xz}}{e^z - 1}$. -/
theorem bernoulli_generating_hasSum (x : ℂ) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 2 * Real.pi) :
    HasSum (fun k : ℕ ↦ Polynomial.aeval x (Polynomial.bernoulli k) * z ^ k / (k.factorial : ℂ))
      (z * Complex.exp (x * z) / (Complex.exp z - 1)) := by
  simpa [Bernoulli.bernoulliGenKernel_of_ne_zero x hz0] using
    Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial x hz

/-- Real exponential generating series for `bernoulliFun` on $(-2\pi, 2\pi) \setminus \{0\}$:
$\sum_{k=0}^\infty B_k(x) \frac{z^k}{k!} = \frac{z e^{xz}}{e^z - 1}$. -/
theorem bernoulliFun_generating_hasSum (x : ℝ) {z : ℝ} (hz0 : z ≠ 0) (hz : |z| < 2 * Real.pi) :
    HasSum (fun k : ℕ ↦ bernoulliFun k x * z ^ k / (k.factorial : ℝ))
      (z * Real.exp (x * z) / (Real.exp z - 1)) := by
  have hzC0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0
  have hzC : ‖(z : ℂ)‖ < 2 * Real.pi := by simpa [Complex.norm_real] using hz
  have hC := bernoulli_generating_hasSum (x : ℂ) hzC0 hzC
  have hre : HasSum
      (fun k : ℕ ↦
        (Polynomial.aeval (x : ℂ) (Polynomial.bernoulli k) * (z : ℂ) ^ k /
          (k.factorial : ℂ)).re)
      ((z : ℂ) * Complex.exp ((x : ℂ) * (z : ℂ)) / (Complex.exp (z : ℂ) - 1)).re :=
    Complex.reCLM.hasSum hC
  refine hre.congr_fun (fun k ↦ ?_) |>.trans_eq ?_
  · rw [← ofReal_bernoulliFun_eq_aeval]
    have hcast :
        (bernoulliFun k x : ℂ) * (z : ℂ) ^ k / (k.factorial : ℂ) =
          ((bernoulliFun k x * z ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  · have hcast :
        (z : ℂ) * Complex.exp ((x : ℂ) * (z : ℂ)) / (Complex.exp (z : ℂ) - 1) =
          ((z * Real.exp (x * z) / (Real.exp z - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]

/-- Real exponential generating series for `bernoulliFun` on the full interval $|z| < 2\pi$,
taking the value $1$ at $z = 0$. -/
theorem bernoulliFun_generating_hasSum_of_abs_lt (x : ℝ) {z : ℝ} (hz : |z| < 2 * Real.pi) :
    HasSum (fun k : ℕ ↦ bernoulliFun k x * z ^ k / (k.factorial : ℝ))
      (if z = 0 then 1 else z * Real.exp (x * z) / (Real.exp z - 1)) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [↓reduceIte, zero_pow_eq]
    have hsingle : HasSum (fun k : ℕ ↦ if k = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
    refine hsingle.congr_fun fun k ↦ ?_
    cases k with
    | zero => simp [bernoulliFun_zero]
    | succ k => simp
  · simpa [hz0] using bernoulliFun_generating_hasSum x hz0 hz

/-- Every Bernoulli polynomial $B_k(X) \in \mathbb{Q}[X]$ is monic of degree $k$. -/
theorem monic_and_natDegree_bernoulli (k : ℕ) :
    (Polynomial.bernoulli k).Monic ∧ (Polynomial.bernoulli k).natDegree = k :=
  ⟨Polynomial.monic_bernoulli k, Polynomial.natDegree_bernoulli k⟩

/-- The Dirichlet lambda function $\lambda(s) = (1 - 2^{-s}) \zeta(s)$. -/
noncomputable def dirichletLambda (s : ℂ) : ℂ :=
  (1 - (2 : ℂ) ^ (-s)) * riemannZeta s

/-- Definitional formula for `dirichletLambda`. -/
theorem dirichletLambda_def (s : ℂ) :
    dirichletLambda s = (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := rfl

private lemma summable_one_div_nat_add_one_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun m : ℕ ↦ 1 / (m + 1 : ℂ) ^ s) := by
  have h := (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective Nat.succ_injective
  refine h.congr fun m ↦ ?_
  simp [Nat.cast_add, Nat.cast_one]

/-- Convergent Dirichlet series for the Riemann zeta function on $\mathrm{Re}(s) > 1$:
$\sum_{m=0}^\infty \frac{1}{(m + 1)^s} = \zeta(s)$. -/
theorem zeta_hasSum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ ↦ 1 / (m + 1 : ℂ) ^ s) (riemannZeta s) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  exact (summable_one_div_nat_add_one_cpow hs).hasSum

/-- The Dirichlet eta function $\eta(s) = (1 - 2^{1 - s}) \zeta(s)$ for $s \ne 1$ (and $\log 2$
at $s = 1$). -/
noncomputable def dirichletEta (s : ℂ) : ℂ :=
  if s = 1 then (Real.log 2 : ℂ) else (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s

/-- For $s \ne 1$, `dirichletEta s = (1 - 2^(1 - s)) * riemannZeta s`. -/
theorem dirichletEta_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    dirichletEta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  simp [dirichletEta, hs]

private lemma one_div_two_mul_add_two_cpow (s : ℂ) (m : ℕ) :
    1 / (2 * (m : ℂ) + 2) ^ s = (2 : ℂ) ^ (-s) * (1 / (m + 1 : ℂ) ^ s) := by
  have h1 : 2 * (m : ℂ) + 2 = (2 : ℝ) * ((m + 1 : ℝ) : ℂ) := by push_cast; ring
  have hm : 0 ≤ (m + 1 : ℝ) := by positivity
  rw [h1, Complex.mul_cpow_ofReal_nonneg zero_le_two hm s, Complex.ofReal_ofNat,
    show ((m + 1 : ℝ) : ℂ) = (m + 1 : ℂ) by push_cast; rfl, Complex.cpow_neg]
  ring

/-- Convergent alternating Dirichlet series for the Dirichlet eta function on $\mathrm{Re}(s) > 1$:
$\sum_{m=0}^\infty \frac{(-1)^m}{(m + 1)^s} = \eta(s)$. -/
theorem eta_hasSum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m + 1 : ℂ) ^ s) (dirichletEta s) := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [dirichletEta_eq_of_ne_one hs1]
  have hsum : Summable (fun m : ℕ ↦ 1 / (m + 1 : ℂ) ^ s) :=
    summable_one_div_nat_add_one_cpow hs
  have heta : Summable (fun m : ℕ ↦ (-1 : ℂ) ^ m / (m + 1 : ℂ) ^ s) := by
    refine Summable.of_norm_bounded hsum.norm fun m ↦ ?_
    simp
  have hpart : ∀ K : ℕ,
      (∑ m ∈ Finset.range (2 * K), (-1 : ℂ) ^ m / (m + 1 : ℂ) ^ s) +
        2 * ((2 : ℂ) ^ (-s) * ∑ j ∈ Finset.range K, 1 / (j + 1 : ℂ) ^ s) =
      ∑ m ∈ Finset.range (2 * K), 1 / (m + 1 : ℂ) ^ s := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hb1 : ((2 * K : ℕ) + 1 : ℂ) = 2 * (K : ℂ) + 1 := by push_cast; ring
      have hb2 : ((2 * K + 1 : ℕ) + 1 : ℂ) = 2 * (K : ℂ) + 2 := by push_cast; ring
      have hp1 : (-1 : ℂ) ^ (2 * K) = 1 := by simp [pow_mul]
      have hp2 : (-1 : ℂ) ^ (2 * K + 1) = -1 := by simp [pow_succ, pow_mul]
      rw [hb1, hb2, hp1, hp2, neg_div, one_div_two_mul_add_two_cpow]
      linear_combination ih
  have h2K : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
    tendsto_atTop_mono (fun K ↦ Nat.le_mul_of_pos_left K two_pos) tendsto_id
  have htL : Tendsto
      (fun K : ℕ ↦ (∑ m ∈ Finset.range (2 * K), (-1 : ℂ) ^ m / (m + 1 : ℂ) ^ s) +
        2 * ((2 : ℂ) ^ (-s) * ∑ j ∈ Finset.range K, 1 / (j + 1 : ℂ) ^ s))
      atTop (𝓝 ((∑' m : ℕ, (-1 : ℂ) ^ m / (m + 1 : ℂ) ^ s) +
        2 * ((2 : ℂ) ^ (-s) * riemannZeta s))) :=
    (heta.hasSum.tendsto_sum_nat.comp h2K).add
      (((zeta_hasSum_of_one_lt_re hs).tendsto_sum_nat.const_mul _).const_mul 2)
  have htR : Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.range (2 * K), 1 / (m + 1 : ℂ) ^ s)
      atTop (𝓝 (riemannZeta s)) :=
    (zeta_hasSum_of_one_lt_re hs).tendsto_sum_nat.comp h2K
  have heq : (∑' m : ℕ, (-1 : ℂ) ^ m / (m + 1 : ℂ) ^ s) +
      2 * ((2 : ℂ) ^ (-s) * riemannZeta s) = riemannZeta s :=
    tendsto_nhds_unique (htL.congr hpart) htR
  have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  have hval : (∑' m : ℕ, (-1 : ℂ) ^ m / (m + 1 : ℂ) ^ s) =
      (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    rw [h2pow]
    linear_combination heq
  rw [← hval]
  exact heta.hasSum

/-- Reduction of the Dirichlet eta series to the Riemann zeta series for $\mathrm{Re}(s) > 1$:
$\sum_{m=0}^\infty \frac{(-1)^m}{(m + 1)^s} =
(1 - 2^{1 - s}) \sum_{m=0}^\infty \frac{1}{(m + 1)^s}$. -/
theorem eta_series_eq {s : ℂ} (hs : 1 < s.re) :
    (∑' m : ℕ, (-1 : ℂ) ^ m / (m + 1 : ℂ) ^ s) =
      (1 - (2 : ℂ) ^ (1 - s)) * ∑' m : ℕ, 1 / (m + 1 : ℂ) ^ s := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  rw [(eta_hasSum_of_one_lt_re hs).tsum_eq, (zeta_hasSum_of_one_lt_re hs).tsum_eq,
    dirichletEta_eq_of_ne_one hs1]

/-- Real-variable reduction of the Dirichlet eta series for $\sigma > 1$:
$\sum_{m=0}^\infty \frac{(-1)^m}{(m + 1)^\sigma} =
(1 - 2^{1 - \sigma}) \sum_{m=0}^\infty \frac{1}{(m + 1)^\sigma}$. -/
theorem eta_series_real_eq {σ : ℝ} (hσ : 1 < σ) :
    (∑' m : ℕ, (-1 : ℝ) ^ m / (m + 1 : ℝ) ^ σ) =
      (1 - (2 : ℝ) ^ (1 - σ)) * ∑' m : ℕ, 1 / (m + 1 : ℝ) ^ σ := by
  have hC := eta_series_eq (s := (σ : ℂ)) (by simpa using hσ)
  have hre := congrArg Complex.re hC
  have hL : (∑' m : ℕ, (-1 : ℂ) ^ m / ((m : ℂ) + 1) ^ (σ : ℂ)).re =
      ∑' m : ℕ, (-1 : ℝ) ^ m / (m + 1 : ℝ) ^ σ := by
    have heq : (fun m : ℕ ↦ (-1 : ℂ) ^ m / ((m : ℂ) + 1) ^ (σ : ℂ)) =
        fun m : ℕ ↦ (((-1 : ℝ) ^ m / (m + 1 : ℝ) ^ σ : ℝ) : ℂ) := by
      ext m
      have hm : 0 ≤ (m + 1 : ℝ) := by positivity
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_cpow hm]
      push_cast; rfl
    rw [heq, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hR1 : (1 - (2 : ℂ) ^ (1 - (σ : ℂ))) = ((1 - (2 : ℝ) ^ (1 - σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow zero_le_two, ← Complex.ofReal_sub]
  have hR2 : (∑' m : ℕ, 1 / ((m : ℂ) + 1) ^ (σ : ℂ)) =
      ((∑' m : ℕ, 1 / (m + 1 : ℝ) ^ σ : ℝ) : ℂ) := by
    have heq : (fun m : ℕ ↦ 1 / ((m : ℂ) + 1) ^ (σ : ℂ)) =
        fun m : ℕ ↦ ((1 / (m + 1 : ℝ) ^ σ : ℝ) : ℂ) := by
      ext m
      have hm : 0 ≤ (m + 1 : ℝ) := by positivity
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_cpow hm]
      push_cast; rfl
    rw [heq, Complex.ofReal_tsum]
  rw [hL, hR1, hR2, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  exact hre

/-- Convergent Dirichlet series for the Dirichlet lambda function on $\mathrm{Re}(s) > 1$:
$\sum_{m=0}^\infty \frac{1}{(2m + 1)^s} = \lambda(s)$. -/
theorem lambda_hasSum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun m : ℕ ↦ 1 / (2 * (m : ℂ) + 1) ^ s) (dirichletLambda s) := by
  have hsum : Summable (fun n : ℕ ↦ 1 / (n + 1 : ℂ) ^ s) :=
    summable_one_div_nat_add_one_cpow hs
  have hodd : Summable (fun m : ℕ ↦ 1 / (2 * (m : ℂ) + 1) ^ s) := by
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b hab ↦ by
      dsimp only at hab; omega
    refine (hsum.comp_injective hinj).congr fun m ↦ ?_
    simp [Nat.cast_mul, Nat.cast_ofNat]
  have hpart : ∀ K : ℕ,
      (∑ n ∈ Finset.range (2 * K), 1 / (n + 1 : ℂ) ^ s) =
        (∑ m ∈ Finset.range K, 1 / (2 * (m : ℂ) + 1) ^ s) +
          (2 : ℂ) ^ (-s) * ∑ m ∈ Finset.range K, 1 / (m + 1 : ℂ) ^ s := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hb1 : ((2 * K : ℕ) + 1 : ℂ) = 2 * (K : ℂ) + 1 := by push_cast; ring
      have hb2 : ((2 * K + 1 : ℕ) + 1 : ℂ) = 2 * (K : ℂ) + 2 := by push_cast; ring
      rw [hb1, hb2, one_div_two_mul_add_two_cpow]
      ring
  have h2K : Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop :=
    tendsto_atTop_mono (fun K ↦ Nat.le_mul_of_pos_left K two_pos) tendsto_id
  have htL : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range (2 * K), 1 / (n + 1 : ℂ) ^ s)
      atTop (𝓝 (riemannZeta s)) :=
    (zeta_hasSum_of_one_lt_re hs).tendsto_sum_nat.comp h2K
  have htR : Tendsto
      (fun K : ℕ ↦ (∑ m ∈ Finset.range K, 1 / (2 * (m : ℂ) + 1) ^ s) +
        (2 : ℂ) ^ (-s) * ∑ m ∈ Finset.range K, 1 / (m + 1 : ℂ) ^ s)
      atTop (𝓝 ((∑' m : ℕ, 1 / (2 * (m : ℂ) + 1) ^ s) + (2 : ℂ) ^ (-s) * riemannZeta s)) :=
    hodd.hasSum.tendsto_sum_nat.add
      ((zeta_hasSum_of_one_lt_re hs).tendsto_sum_nat.const_mul _)
  have heq : riemannZeta s =
      (∑' m : ℕ, 1 / (2 * (m : ℂ) + 1) ^ s) + (2 : ℂ) ^ (-s) * riemannZeta s :=
    tendsto_nhds_unique htL (by simpa only [hpart] using htR)
  have hlam : (∑' m : ℕ, 1 / (2 * (m : ℂ) + 1) ^ s) = dirichletLambda s := by
    rw [dirichletLambda]
    linear_combination -heq
  rw [← hlam]
  exact hodd.hasSum

/-- Reduction of the Dirichlet lambda series to the Riemann zeta series for $\mathrm{Re}(s) > 1$:
$\sum_{m=0}^\infty \frac{1}{(2m + 1)^s} = (1 - 2^{-s}) \sum_{m=0}^\infty \frac{1}{(m + 1)^s}$. -/
theorem lambda_series_eq {s : ℂ} (hs : 1 < s.re) :
    (∑' m : ℕ, 1 / (2 * (m : ℂ) + 1) ^ s) =
      (1 - (2 : ℂ) ^ (-s)) * ∑' m : ℕ, 1 / (m + 1 : ℂ) ^ s := by
  rw [(lambda_hasSum_of_one_lt_re hs).tsum_eq, (zeta_hasSum_of_one_lt_re hs).tsum_eq,
    dirichletLambda]

/-- Real-variable reduction of the Dirichlet lambda series for $\sigma > 1$:
$\sum_{m=0}^\infty \frac{1}{(2m + 1)^\sigma} =
(1 - 2^{-\sigma}) \sum_{m=0}^\infty \frac{1}{(m + 1)^\sigma}$. -/
theorem lambda_series_real_eq {σ : ℝ} (hσ : 1 < σ) :
    (∑' m : ℕ, 1 / (2 * (m : ℝ) + 1) ^ σ) =
      (1 - (2 : ℝ) ^ (-σ)) * ∑' m : ℕ, 1 / (m + 1 : ℝ) ^ σ := by
  have hC := lambda_series_eq (s := (σ : ℂ)) (by simpa using hσ)
  have hre := congrArg Complex.re hC
  have hL : (∑' m : ℕ, 1 / (2 * (m : ℂ) + 1) ^ (σ : ℂ)) =
      ((∑' m : ℕ, 1 / (2 * (m : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
    have heq : (fun m : ℕ ↦ 1 / (2 * (m : ℂ) + 1) ^ (σ : ℂ)) =
        fun m : ℕ ↦ ((1 / (2 * (m : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
      ext m
      have hm : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_one,
        ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_cpow hm]
      push_cast; rfl
    rw [heq, Complex.ofReal_tsum]
  have hR1 : (1 - (2 : ℂ) ^ (-(σ : ℂ))) = ((1 - (2 : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_neg, ← Complex.ofReal_cpow zero_le_two,
      ← Complex.ofReal_one, ← Complex.ofReal_sub]
  have hR2 : (∑' m : ℕ, 1 / ((m : ℂ) + 1) ^ (σ : ℂ)) =
      ((∑' m : ℕ, 1 / (m + 1 : ℝ) ^ σ : ℝ) : ℂ) := by
    have heq : (fun m : ℕ ↦ 1 / ((m : ℂ) + 1) ^ (σ : ℂ)) =
        fun m : ℕ ↦ ((1 / (m + 1 : ℝ) ^ σ : ℝ) : ℂ) := by
      ext m
      have hm : 0 ≤ (m + 1 : ℝ) := by positivity
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_cpow hm]
      push_cast; rfl
    rw [heq, Complex.ofReal_tsum]
  rw [hL, hR1, hR2, Complex.ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  exact hre

end IntroAndDirichlet

section BernoulliProperties

open Finset intervalIntegral

/-- Binomial power identity expressing $x^n$ in terms of the Bernoulli polynomials $B_0(x), \dots,
B_n(x)$: $x^n = \frac{1}{n + 1} \sum_{k=0}^n \binom{n + 1}{k} B_k(x)$. -/
theorem x_pow_eq_sum_bernoulliFun (n : ℕ) (x : ℝ) :
    x ^ n =
      (1 / (n + 1 : ℝ)) *
        ∑ k ∈ range (n + 1), ((n + 1).choose k : ℝ) * bernoulliFun k x := by
  have h := congr_arg (Polynomial.aeval x) (Polynomial.sum_bernoulli n)
  rw [map_sum, Polynomial.aeval_monomial] at h
  have hsum :
      (∑ k ∈ range (n + 1), ((n + 1).choose k : ℝ) * bernoulliFun k x) =
        (n + 1 : ℝ) * x ^ n := by
    calc
      (∑ k ∈ range (n + 1), ((n + 1).choose k : ℝ) * bernoulliFun k x)
          = ∑ k ∈ range (n + 1),
              Polynomial.aeval x (((n + 1).choose k : ℚ) • Polynomial.bernoulli k) := by
            refine sum_congr rfl fun k _ ↦ ?_
            rw [Algebra.smul_def, map_mul, Polynomial.algebraMap_eq, Polynomial.aeval_C,
              ← bernoulliFun_eq_aeval]
            simp
      _ = (n + 1 : ℝ) * x ^ n := by rw [h]; simp [mul_comm]
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [hsum]
  field_simp [hn]

/-- Explicit formulas for the first three real Bernoulli polynomials:
$B_0(x) = 1$, $B_1(x) = x - \frac{1}{2}$, and $B_2(x) = x^2 - x + \frac{1}{6}$. -/
theorem bernoulliFun_low_degree (x : ℝ) :
    bernoulliFun 0 x = 1 ∧ bernoulliFun 1 x = x - 1 / 2 ∧ bernoulliFun 2 x = x ^ 2 - x + 1 / 6 := by
  refine ⟨bernoulliFun_zero x, bernoulliFun_one x, ?_⟩
  rw [bernoulliFun_two]
  norm_num

/-- Endpoint evaluations of $B_1(x) = x - 1/2$: $B_1(0) = -1/2$ and $B_1(1) = 1/2$. -/
theorem bernoulliFun_one_endpoints :
    bernoulliFun 1 0 = -1 / 2 ∧ bernoulliFun 1 1 = 1 / 2 := by
  simp only [bernoulliFun_one]
  norm_num

/-- Derivative identity for Bernoulli polynomials of positive index $k \ge 1$:
$B_k'(x) = k B_{k - 1}(x)$. -/
theorem bernoulliFun_deriv_of_pos {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    HasDerivAt (bernoulliFun k) (k * bernoulliFun (k - 1) x) x ∧
      deriv (bernoulliFun k) x = k * bernoulliFun (k - 1) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  exact ⟨hasDerivAt_bernoulliFun (m + 1) x, (hasDerivAt_bernoulliFun (m + 1) x).deriv⟩

/-- Reflection symmetry for Bernoulli polynomials: $B_k(1 - x) = (-1)^k B_k(x)$ for all
$k \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem bernoulliFun_symm (k : ℕ) (x : ℝ) :
    bernoulliFun k (1 - x) = (-1) ^ k * bernoulliFun k x :=
  bernoulliFun_eval_one_sub

/-- Endpoint vanishing of odd-index Bernoulli polynomials ($k \ge 1$):
$B_{2k+1}(1) = B_{2k+1}(0) = 0$. -/
theorem bernoulliFun_odd_eval_endpoints {k : ℕ} (hk : 1 ≤ k) :
    bernoulliFun (2 * k + 1) 1 = 0 ∧ bernoulliFun (2 * k + 1) 0 = 0 := by
  have hodd : bernoulliFun (2 * k + 1) 0 = 0 := by
    rw [bernoulliFun_eval_zero, bernoulli_eq_zero_of_odd ⟨k, rfl⟩ (by omega), Rat.cast_zero]
  have h1 : bernoulliFun (2 * k + 1) 1 = 0 := by
    rw [← sub_zero (1 : ℝ), bernoulliFun_symm, hodd, mul_zero]
  exact ⟨h1, hodd⟩

/-- Endpoint agreement of even-index Bernoulli polynomials ($k \in \mathbb{N}$):
$B_{2k}(1) = B_{2k}(0) = B_{2k}$. -/
theorem bernoulliFun_even_eval_endpoints (k : ℕ) :
    bernoulliFun (2 * k) 1 = bernoulliFun (2 * k) 0 ∧
      bernoulliFun (2 * k) 0 = (_root_.bernoulli (2 * k) : ℝ) := by
  refine ⟨?_, bernoulliFun_eval_zero (2 * k)⟩
  rw [← sub_zero (1 : ℝ), bernoulliFun_symm, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Unit-interval integral of $B_k(x)$ for $k \ge 1$, obtained from
$\int_0^1 B_k(x)\,dx = \frac{1}{k+1}(B_{k+1}(1) - B_{k+1}(0)) = 0$. -/
theorem integral_bernoulliFun_unit {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..1, bernoulliFun k x =
        (bernoulliFun (k + 1) 1 - bernoulliFun (k + 1) 0) / (k + 1) ∧
      ∫ x in (0 : ℝ)..1, bernoulliFun k x = 0 := by
  have hftc :
      ∫ x in (0 : ℝ)..1, bernoulliFun k x =
        bernoulliFun (k + 1) 1 / (k + 1) - bernoulliFun (k + 1) 0 / (k + 1) :=
    integral_eq_sub_of_hasDerivAt (fun x _ ↦ antideriv_bernoulliFun k x)
      (intervalIntegrable_bernoulliFun k 0 1)
  rw [← sub_div] at hftc
  have hend : bernoulliFun (k + 1) 1 = bernoulliFun (k + 1) 0 :=
    bernoulliFun_endpoints_eq_of_ne_one (by omega)
  refine ⟨hftc, ?_⟩
  rw [hftc, hend, sub_self, zero_div]

end BernoulliProperties

section ZetaEvenAndOdd

open Finset intervalIntegral MeasureTheory Set
open scoped Topology

/-- The cosine integral $I_{k,m} = \int_0^1 B_{2k}(x) \cos(m \pi x)\,dx$. -/
noncomputable def bernoulliCosIntegral (k m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, bernoulliFun (2 * k) x * Real.cos (m * Real.pi * x)

/-- Definitional formula for `bernoulliCosIntegral`. -/
theorem bernoulliCosIntegral_def (k m : ℕ) :
    bernoulliCosIntegral k m =
      ∫ x in (0 : ℝ)..1, bernoulliFun (2 * k) x * Real.cos (m * Real.pi * x) := rfl

private lemma integral_cos_nat_mul_pi_eq_zero {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in (0 : ℝ)..1, Real.cos (m * Real.pi * x) = 0 := by
  have hmπ : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sin (m * Real.pi * t) / (m * Real.pi))
        (Real.cos (m * Real.pi * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * Real.pi * t) (m * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((m : ℝ) * Real.pi)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (m * Real.pi * t))
        (Real.cos (m * Real.pi * x) * (m * Real.pi)) x := (Real.hasDerivAt_sin _).comp x h1
    simpa [mul_div_cancel_right₀ _ hmπ] using h2.div_const (m * Real.pi)
  have hint : IntervalIntegrable (fun x ↦ Real.cos (m * Real.pi * x)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.sin_nat_mul_pi]

/-- For $k = 0$ and every $m \ge 1$, $I_{0,m} = \int_0^1 \cos(m\pi x)\,dx = 0$. -/
theorem bernoulliCosIntegral_zero_left {m : ℕ} (hm : 1 ≤ m) :
    bernoulliCosIntegral 0 m = 0 := by
  simp only [bernoulliCosIntegral, mul_zero, bernoulliFun_zero, one_mul]
  exact integral_cos_nat_mul_pi_eq_zero hm

/-- Counterexample refuting the $k = 0$ case of the paper's formula for $I_{k,m}$: at $(k, m) =
(0, 2)$, $I_{0,2} = 0$, whereas $(-1)^{0 - 1} \frac{0!}{(2\pi)^0} = -1 \neq 0$ (and under truncated
natural subtraction, $(-1)^{0 - 1} \frac{0!}{(2\pi)^0} = 1 \neq 0$). -/
theorem lem_Ikm_counterexample_k0 :
    bernoulliCosIntegral 0 2 = 0 ∧
      bernoulliCosIntegral 0 2 ≠
        (-1 : ℝ) ^ ((0 : ℤ) - 1) * ((2 * 0).factorial : ℝ) / ((2 * Real.pi) ^ (2 * 0)) ∧
      bernoulliCosIntegral 0 2 ≠
        (-1 : ℝ) ^ (0 - 1 : ℕ) * ((2 * 0).factorial : ℝ) / ((2 * Real.pi) ^ (2 * 0)) := by
  have h0 : bernoulliCosIntegral 0 2 = 0 := bernoulliCosIntegral_zero_left (by omega)
  rw [h0]
  refine ⟨rfl, ?_, ?_⟩
  · norm_num
  · norm_num

private lemma integral_bernoulliFun_mul_cos_ibp (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in (0 : ℝ)..1, bernoulliFun (n + 1) x * Real.cos (m * Real.pi * x) =
      -((n + 1 : ℝ) / (m * Real.pi)) *
        ∫ x in (0 : ℝ)..1, bernoulliFun n x * Real.sin (m * Real.pi * x) := by
  have hmπ : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (bernoulliFun (n + 1)) ((n + 1 : ℝ) * bernoulliFun n x) x := fun x _ ↦ by
    simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_bernoulliFun (n + 1) x
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sin (m * Real.pi * t) / (m * Real.pi))
        (Real.cos (m * Real.pi * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * Real.pi * t) (m * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((m : ℝ) * Real.pi)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (m * Real.pi * t))
        (Real.cos (m * Real.pi * x) * (m * Real.pi)) x := (Real.hasDerivAt_sin _).comp x h1
    simpa [mul_div_cancel_right₀ _ hmπ] using h2.div_const (m * Real.pi)
  have hu' : IntervalIntegrable (fun x ↦ (n + 1 : ℝ) * bernoulliFun n x) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hv' : IntervalIntegrable (fun x ↦ Real.cos (m * Real.pi * x)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hibp := integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simp only [mul_one, Real.sin_nat_mul_pi, zero_div, mul_zero, Real.sin_zero, sub_zero] at hibp
  rw [hibp, zero_sub]
  have hrew :
      (∫ x in (0 : ℝ)..1, (n + 1 : ℝ) * bernoulliFun n x *
          (Real.sin (m * Real.pi * x) / (m * Real.pi))) =
        ((n + 1 : ℝ) / (m * Real.pi)) *
          ∫ x in (0 : ℝ)..1, bernoulliFun n x * Real.sin (m * Real.pi * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hrew]
  ring

private lemma integral_bernoulliFun_mul_sin_ibp (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in (0 : ℝ)..1, bernoulliFun (n + 1) x * Real.sin (m * Real.pi * x) =
      -(((-1 : ℝ) ^ m * bernoulliFun (n + 1) 1 - bernoulliFun (n + 1) 0) / (m * Real.pi)) +
        ((n + 1 : ℝ) / (m * Real.pi)) *
          ∫ x in (0 : ℝ)..1, bernoulliFun n x * Real.cos (m * Real.pi * x) := by
  have hmπ : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (bernoulliFun (n + 1)) ((n + 1 : ℝ) * bernoulliFun n x) x := fun x _ ↦ by
    simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_bernoulliFun (n + 1) x
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.cos (m * Real.pi * t) / (-(m * Real.pi)))
        (Real.sin (m * Real.pi * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * Real.pi * t) (m * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((m : ℝ) * Real.pi)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (m * Real.pi * t))
        (-Real.sin (m * Real.pi * x) * (m * Real.pi)) x := (Real.hasDerivAt_cos _).comp x h1
    have hderiv : (-Real.sin (m * Real.pi * x) * (m * Real.pi)) / (-(m * Real.pi)) =
        Real.sin (m * Real.pi * x) := by
      field_simp [hmπ]
    exact hderiv ▸ h2.div_const (-(m * Real.pi))
  have hu' : IntervalIntegrable (fun x ↦ (n + 1 : ℝ) * bernoulliFun n x) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hv' : IntervalIntegrable (fun x ↦ Real.sin (m * Real.pi * x)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hibp := integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simp only [mul_one, Real.cos_nat_mul_pi, mul_zero, Real.cos_zero] at hibp
  rw [hibp]
  have hrew :
      (∫ x in (0 : ℝ)..1, (n + 1 : ℝ) * bernoulliFun n x *
          (Real.cos (m * Real.pi * x) / (-(m * Real.pi)))) =
        -((n + 1 : ℝ) / (m * Real.pi)) *
          ∫ x in (0 : ℝ)..1, bernoulliFun n x * Real.cos (m * Real.pi * x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  rw [hrew]
  ring

/-- Base case $k = 1$ of the cosine integral $I_{1,m}$ ($m \ge 1$): $0$ if $m$ is odd, and
$2 / (m\pi)^2$ if $m$ is even. -/
theorem bernoulliCosIntegral_one_left {m : ℕ} (hm : 1 ≤ m) :
    bernoulliCosIntegral 1 m = if Odd m then 0 else 2 / (m * Real.pi) ^ 2 := by
  have hmπ : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
  rw [bernoulliCosIntegral]
  change (∫ x in (0 : ℝ)..1, bernoulliFun (1 + 1) x * Real.cos (m * Real.pi * x)) = _
  rw [integral_bernoulliFun_mul_cos_ibp 1 hm, integral_bernoulliFun_mul_sin_ibp 0 hm]
  have h0 : (∫ x in (0 : ℝ)..1, bernoulliFun 0 x * Real.cos (m * Real.pi * x)) = 0 := by
    simpa [bernoulliCosIntegral] using bernoulliCosIntegral_zero_left hm
  rw [h0, mul_zero, add_zero]
  have h1 := bernoulliFun_one_endpoints
  rw [show (0 + 1 : ℕ) = 1 from rfl, h1.1, h1.2]
  split_ifs with hodd
  · rw [Odd.neg_one_pow hodd]
    push_cast
    field_simp [hmπ]
    ring
  · have heven : Even m := Nat.not_odd_iff_even.mp hodd
    rw [Even.neg_one_pow heven]
    push_cast
    field_simp [hmπ]
    ring

/-- Two-step integration-by-parts recurrence for $I_{k,m}$ ($k \ge 2$, $m \ge 1$):
$I_{k,m} = -\frac{2k(2k - 1)}{m^2 \pi^2} I_{k - 1, m}$. -/
theorem bernoulliCosIntegral_recurrence {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    bernoulliCosIntegral k m =
      -(((2 * (k : ℝ)) * (2 * (k : ℝ) - 1)) / (m * Real.pi) ^ 2) *
        bernoulliCosIntegral (k - 1) m := by
  have hmπ : (m : ℝ) * Real.pi ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
  have hk1 : 1 ≤ k - 1 := by omega
  have hidx1 : 2 * k = (2 * k - 1) + 1 := by omega
  have hidx2 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  rw [bernoulliCosIntegral, hidx1, integral_bernoulliFun_mul_cos_ibp (2 * k - 1) hm]
  rw [hidx2, integral_bernoulliFun_mul_sin_ibp (2 * (k - 1)) hm]
  have hend := bernoulliFun_odd_eval_endpoints hk1
  rw [hend.1, hend.2, mul_zero, sub_zero, zero_div, neg_zero, zero_add]
  rw [← bernoulliCosIntegral]
  have hcast1 : ((2 * (k - 1) + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) := by
    have : (2 * (k - 1) + 1) + 1 = 2 * k := by omega
    exact_mod_cast this
  have hcast2 : ((2 * (k - 1) : ℕ) : ℝ) + 1 = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  rw [hcast1, hcast2]
  field_simp [hmπ]

/-- Repaired evaluation of $I_{k,m} = \int_0^1 B_{2k}(x)\cos(m\pi x)\,dx$ for all $k \ge 1$ and
$m \ge 1$: $0$ if $m$ is odd, and $\frac{(-1)^{k - 1}(2k)!}{(m\pi)^{2k}}$ if $m$ is even. -/
theorem lem_Ikm {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    bernoulliCosIntegral k m =
      if Odd m then 0
      else (-1 : ℝ) ^ (k - 1) * ((2 * k).factorial : ℝ) / ((m * Real.pi) ^ (2 * k)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simpa [Nat.factorial] using bernoulliCosIntegral_one_left hm
    · have hk_ge2 : 2 ≤ k := hk2
      have hk1 : 1 ≤ k - 1 := by omega
      have hrec := bernoulliCosIntegral_recurrence hk_ge2 hm
      have ih' := ih (k - 1) (by omega) hk1
      rw [hrec, ih']
      split_ifs with hodd
      · simp
      · have hfac : (2 * k).factorial =
            (2 * (k - 1) + 2) * (2 * (k - 1) + 1) * (2 * (k - 1)).factorial := by
          rw [show 2 * k = 2 * (k - 1) + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
          ring
        have hfacR : ((2 * k).factorial : ℝ) =
            (2 * (k : ℝ)) * (2 * (k : ℝ) - 1) * ((2 * (k - 1)).factorial : ℝ) := by
          rw [hfac, Nat.cast_mul, Nat.cast_mul]
          have hkR : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          push_cast [hkR]
          ring
        have hmπ : (m : ℝ) * Real.pi ≠ 0 :=
          mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
        have hpow_mπ : (m * Real.pi) ^ (2 * k) =
            (m * Real.pi) ^ 2 * (m * Real.pi) ^ (2 * (k - 1)) := by
          rw [← pow_add, show 2 + 2 * (k - 1) = 2 * k by omega]
        have hsign : (-1 : ℝ) ^ (k - 1) = -((-1 : ℝ) ^ (k - 1 - 1)) := by
          have hkm : k - 1 = (k - 1 - 1) + 1 := by omega
          conv_lhs => rw [hkm, pow_succ]
          ring
        rw [hfacR, hpow_mπ, hsign]
        field_simp [hmπ]

/-- Trigonometric telescoping identity for cosine: for $\sin(t / 2) \neq 0$,
$\cos(mt) = \frac{\sin\bigl(\frac{2m + 1}{2} t\bigr) - \sin\bigl(\frac{2m - 1}{2} t\bigr)}
{2 \sin(t / 2)}$. -/
theorem cos_mul_eq_sin_sub_sin_div (m : ℕ) (t : ℝ) (hs : Real.sin (t / 2) ≠ 0) :
    Real.cos (m * t) =
      (Real.sin (((2 * (m : ℝ) + 1) / 2) * t) - Real.sin (((2 * (m : ℝ) - 1) / 2) * t)) /
        (2 * Real.sin (t / 2)) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hs)]
  have h1 : ((2 * (m : ℝ) + 1) / 2) * t = (m : ℝ) * t + t / 2 := by ring
  have h2 : ((2 * (m : ℝ) - 1) / 2) * t = (m : ℝ) * t - t / 2 := by ring
  rw [h1, h2, Real.sin_add, Real.sin_sub]
  ring

private lemma exists_bound_continuousOn_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖g x‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ⟨max M 0, le_max_right M 0, fun x hx ↦ (hM x hx).trans (le_max_left M 0)⟩

/-- Riemann–Lebesgue lemma on $[0, 1]$ for functions with a continuous derivative within $[0, 1]$:
$\lim_{R \to \infty} \int_0^1 f(x) \sin(Rx)\,dx = 0$. -/
theorem tendsto_integral_mul_sin_of_hasDerivWithinAt {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Icc 0 1) x)
    (hf' : ContinuousOn f' (Set.Icc 0 1)) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..1, f x * Real.sin (R * x))
      Filter.atTop (nhds 0) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_continuousOn_Icc hf'
  let C : ℝ := |f 1| + |f 0| + M
  have hbound : ∀ᶠ R : ℝ in Filter.atTop,
      ‖∫ x in (0 : ℝ)..1, f x * Real.sin (R * x)‖ ≤ C / R := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    have hRne : R ≠ 0 := hR.ne'
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivWithinAt f (f' x) (Set.uIcc (0 : ℝ) 1) x := by
      simpa only [Set.uIcc_of_le zero_le_one] using hf
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ ↦ Real.cos (R * t) / (-R)) (Real.sin (R * x))
          (Set.uIcc (0 : ℝ) 1) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ R * t) R x := by
        simpa using (hasDerivAt_id x).const_mul R
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (R * t)) (-Real.sin (R * x) * R) x :=
        (Real.hasDerivAt_cos _).comp x h1
      have hderiv : (-Real.sin (R * x) * R) / (-R) = Real.sin (R * x) := by
        field_simp [hRne]
      exact (hderiv ▸ h2.div_const (-R)).hasDerivWithinAt
    have hu' : IntervalIntegrable f' volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      simpa only [Set.uIcc_of_le zero_le_one] using hf'
    have hv' : IntervalIntegrable (fun x ↦ Real.sin (R * x)) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv hu' hv'
    rw [hibp]
    simp only [mul_one, mul_zero, Real.cos_zero]
    have hnorm_int :
        ‖∫ x in (0 : ℝ)..1, f' x * (Real.cos (R * x) / (-R))‖ ≤ M / R := by
      have hint_norm :
          ‖∫ x in (0 : ℝ)..1, f' x * (Real.cos (R * x) / (-R))‖ ≤
            ∫ x in (0 : ℝ)..1, ‖f' x * (Real.cos (R * x) / (-R))‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      have hcont_norm : ContinuousOn (fun x ↦ ‖f' x * (Real.cos (R * x) / (-R))‖)
          (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact continuous_norm.comp_continuousOn
          (hf'.mul (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).div_const
            (-R)).continuousOn))
      have hint_le :
          (∫ x in (0 : ℝ)..1, ‖f' x * (Real.cos (R * x) / (-R))‖) ≤
            ∫ _ in (0 : ℝ)..1, M / R := by
        refine intervalIntegral.integral_mono_on zero_le_one hcont_norm.intervalIntegrable
          intervalIntegrable_const fun x hx ↦ ?_
        rw [norm_mul, norm_div, norm_neg, Real.norm_eq_abs (Real.cos (R * x)),
          Real.norm_eq_abs R, abs_of_pos hR]
        have hle1 : |Real.cos (R * x)| / R ≤ 1 / R :=
          div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hR.le
        calc
          ‖f' x‖ * (|Real.cos (R * x)| / R) ≤ M * (1 / R) :=
            mul_le_mul (hM x hx) hle1 (by positivity) hM0
          _ = M / R := by ring
      simpa using hint_norm.trans hint_le
    have htri :
        ‖f 1 * (Real.cos R / (-R)) - f 0 * (1 / (-R)) -
            ∫ x in (0 : ℝ)..1, f' x * (Real.cos (R * x) / (-R))‖ ≤
          ‖f 1 * (Real.cos R / (-R))‖ + ‖f 0 * (1 / (-R))‖ +
            ‖∫ x in (0 : ℝ)..1, f' x * (Real.cos (R * x) / (-R))‖ := by
      linarith [norm_sub_le (f 1 * (Real.cos R / (-R)) - f 0 * (1 / (-R)))
        (∫ x in (0 : ℝ)..1, f' x * (Real.cos (R * x) / (-R))),
        norm_sub_le (f 1 * (Real.cos R / (-R))) (f 0 * (1 / (-R)))]
    have hterm1 : ‖f 1 * (Real.cos R / (-R))‖ ≤ |f 1| / R := by
      rw [norm_mul, norm_div, norm_neg, Real.norm_eq_abs (f 1), Real.norm_eq_abs (Real.cos R),
        Real.norm_eq_abs R, abs_of_pos hR, mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one R)) hR.le
    have hterm2 : ‖f 0 * (1 / (-R))‖ = |f 0| / R := by
      rw [norm_mul, norm_div, norm_neg, norm_one, Real.norm_eq_abs (f 0), Real.norm_eq_abs R,
        abs_of_pos hR, mul_one_div]
    calc
      ‖f 1 * (Real.cos R / (-R)) - f 0 * (1 / (-R)) -
            ∫ x in (0 : ℝ)..1, f' x * (Real.cos (R * x) / (-R))‖
          ≤ |f 1| / R + |f 0| / R + M / R := by linarith
      _ = C / R := by dsimp only [C]; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
  exact Filter.tendsto_id.const_div_atTop C

/-- Riemann–Lebesgue lemma on $[0, 1]$ for $C^1$ functions: for `ContDiffOn ℝ 1 f (Set.Icc 0 1)`,
$\lim_{R \to \infty} \int_0^1 f(x) \sin(Rx)\,dx = 0$. -/
theorem lemma_riemannLebesgue_c1 {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..1, f x * Real.sin (R * x))
      Filter.atTop (nhds 0) := by
  have h1 := (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hf
  exact tendsto_integral_mul_sin_of_hasDerivWithinAt
    (fun x hx ↦ (h1.1 x hx).hasDerivWithinAt) h1.2

/-- Cosine Riemann–Lebesgue lemma on $[0, 1]$ for functions with a continuous derivative within
$[0, 1]$: $\lim_{R \to \infty} \int_0^1 f(x) \cos(Rx)\,dx = 0$. -/
theorem tendsto_integral_mul_cos_of_hasDerivWithinAt {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Icc 0 1) x)
    (hf' : ContinuousOn f' (Set.Icc 0 1)) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..1, f x * Real.cos (R * x))
      Filter.atTop (nhds 0) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_continuousOn_Icc hf'
  let C : ℝ := |f 1| + M
  have hbound : ∀ᶠ R : ℝ in Filter.atTop,
      ‖∫ x in (0 : ℝ)..1, f x * Real.cos (R * x)‖ ≤ C / R := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    have hRne : R ≠ 0 := hR.ne'
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivWithinAt f (f' x) (Set.uIcc (0 : ℝ) 1) x := by
      simpa only [Set.uIcc_of_le zero_le_one] using hf
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ ↦ Real.sin (R * t) / R) (Real.cos (R * x))
          (Set.uIcc (0 : ℝ) 1) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ R * t) R x := by
        simpa using (hasDerivAt_id x).const_mul R
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (R * t)) (Real.cos (R * x) * R) x :=
        (Real.hasDerivAt_sin _).comp x h1
      have hderiv : (Real.cos (R * x) * R) / R = Real.cos (R * x) :=
        mul_div_cancel_right₀ _ hRne
      exact (hderiv ▸ h2.div_const R).hasDerivWithinAt
    have hu' : IntervalIntegrable f' volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      simpa only [Set.uIcc_of_le zero_le_one] using hf'
    have hv' : IntervalIntegrable (fun x ↦ Real.cos (R * x)) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv hu' hv'
    rw [hibp]
    simp only [mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero]
    have hnorm_int :
        ‖∫ x in (0 : ℝ)..1, f' x * (Real.sin (R * x) / R)‖ ≤ M / R := by
      have hint_norm :
          ‖∫ x in (0 : ℝ)..1, f' x * (Real.sin (R * x) / R)‖ ≤
            ∫ x in (0 : ℝ)..1, ‖f' x * (Real.sin (R * x) / R)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      have hcont_norm : ContinuousOn (fun x ↦ ‖f' x * (Real.sin (R * x) / R)‖)
          (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact continuous_norm.comp_continuousOn
          (hf'.mul (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const
            R).continuousOn))
      have hint_le :
          (∫ x in (0 : ℝ)..1, ‖f' x * (Real.sin (R * x) / R)‖) ≤
            ∫ _ in (0 : ℝ)..1, M / R := by
        refine intervalIntegral.integral_mono_on zero_le_one hcont_norm.intervalIntegrable
          intervalIntegrable_const fun x hx ↦ ?_
        rw [norm_mul, norm_div, Real.norm_eq_abs (Real.sin (R * x)), Real.norm_eq_abs R,
          abs_of_pos hR]
        have hle1 : |Real.sin (R * x)| / R ≤ 1 / R :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hR.le
        calc
          ‖f' x‖ * (|Real.sin (R * x)| / R) ≤ M * (1 / R) :=
            mul_le_mul (hM x hx) hle1 (by positivity) hM0
          _ = M / R := by ring
      simpa using hint_norm.trans hint_le
    have htri :
        ‖f 1 * (Real.sin R / R) - ∫ x in (0 : ℝ)..1, f' x * (Real.sin (R * x) / R)‖ ≤
          ‖f 1 * (Real.sin R / R)‖ + ‖∫ x in (0 : ℝ)..1, f' x * (Real.sin (R * x) / R)‖ :=
      norm_sub_le _ _
    have hterm1 : ‖f 1 * (Real.sin R / R)‖ ≤ |f 1| / R := by
      rw [norm_mul, norm_div, Real.norm_eq_abs (f 1), Real.norm_eq_abs (Real.sin R),
        Real.norm_eq_abs R, abs_of_pos hR, mul_div_assoc']
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one R)) hR.le
    calc
      ‖f 1 * (Real.sin R / R) - ∫ x in (0 : ℝ)..1, f' x * (Real.sin (R * x) / R)‖
          ≤ |f 1| / R + M / R := by linarith
      _ = C / R := by dsimp only [C]; ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
  exact Filter.tendsto_id.const_div_atTop C

/-- Cosine Riemann–Lebesgue lemma on $[0, 1]$ for $C^1$ functions: for `ContDiffOn ℝ 1 f (Set.Icc
0 1)`, $\lim_{R \to \infty} \int_0^1 f(x) \cos(Rx)\,dx = 0$. -/
theorem lemma_riemannLebesgue_cos_c1 {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..1, f x * Real.cos (R * x))
      Filter.atTop (nhds 0) := by
  have h1 := (contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one).mp hf
  exact tendsto_integral_mul_cos_of_hasDerivWithinAt
    (fun x hx ↦ (h1.1 x hx).hasDerivWithinAt) h1.2

private noncomputable def divTwoSinHalfPi (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  dslope g 0 x / (Real.pi * Real.sinc (Real.pi * x / 2))

private lemma analyticOnNhd_bernoulliFun (k : ℕ) :
    AnalyticOnNhd ℝ (bernoulliFun k) Set.univ := by
  have h : bernoulliFun k = fun x ↦ Polynomial.aeval x (Polynomial.bernoulli k) := by
    ext x; exact bernoulliFun_eq_aeval k x
  rw [h]
  exact analyticOnNhd_id.aeval_polynomial (Polynomial.bernoulli k)

private lemma divTwoSinHalfPi_contDiffOn {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ) :
    ContDiffOn ℝ 1 (divTwoSinHalfPi g) (Set.Icc 0 1) := by
  have hnum : AnalyticOnNhd ℝ (dslope g 0) (Set.Icc 0 1) :=
    (hg.dslope 0).mono (Set.subset_univ _)
  have hsinc : AnalyticOnNhd ℝ Real.sinc Set.univ := by
    rw [Real.sinc_eq_dslope]
    exact Real.analyticOnNhd_sin.dslope 0
  have hlin : AnalyticOnNhd ℝ (fun x : ℝ ↦ Real.pi * x / 2) (Set.Icc 0 1) := by
    rw [show (fun x : ℝ ↦ Real.pi * x / 2) = fun x : ℝ ↦ (Real.pi / 2) * x by ext x; ring]
    exact analyticOnNhd_const.mul analyticOnNhd_id
  have hden : AnalyticOnNhd ℝ (fun x : ℝ ↦ Real.pi * Real.sinc (Real.pi * x / 2)) (Set.Icc 0 1) :=
    analyticOnNhd_const.mul (hsinc.comp hlin fun _ _ ↦ Set.mem_univ _)
  have hden_ne : ∀ x ∈ Set.Icc (0 : ℝ) 1, Real.pi * Real.sinc (Real.pi * x / 2) ≠ 0 := by
    intro x hx
    have hlt : |Real.pi * x / 2| < Real.pi := by
      have hnn : 0 ≤ Real.pi * x / 2 := by positivity [Real.pi_pos, hx.1]
      rw [abs_of_nonneg hnn]
      nlinarith [Real.pi_pos, hx.2]
    exact mul_ne_zero Real.pi_ne_zero (Real.sinc_pos hlt).ne'
  exact (hnum.div hden hden_ne).contDiffOn_of_completeSpace

private lemma divTwoSinHalfPi_eq_of_ne_zero {g : ℝ → ℝ} (hg0 : g 0 = 0) {x : ℝ} (hx : x ≠ 0) :
    divTwoSinHalfPi g x = g x / (2 * Real.sin (Real.pi * x / 2)) := by
  have harg : Real.pi * x / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero Real.pi_ne_zero hx) two_ne_zero
  rw [divTwoSinHalfPi, dslope_of_ne g hx, slope_def_field, hg0, sub_zero, sub_zero,
    Real.sinc_of_ne_zero harg]
  field_simp [Real.pi_ne_zero, hx]

private lemma sin_half_pi_mul_pos {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    0 < Real.sin (Real.pi * x / 2) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos Real.pi_pos hx.1) two_pos
  · nlinarith [Real.pi_pos, hx.2]

/-- Euler's formula for even zeta values ($k \ge 1$) proved by telescoping series:
$\sum_{n=0}^\infty \frac{1}{(n + 1)^{2k}} =
\frac{(-1)^{k - 1} (2\pi)^{2k}}{2 (2k)!} B_{2k}$. -/
theorem teo_zeta2k {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ (2 * k)))
      ((-1 : ℝ) ^ (k - 1) * (2 * Real.pi) ^ (2 * k) / (2 * ((2 * k).factorial : ℝ)) *
        _root_.bernoulli (2 * k)) := by
  let b : ℝ → ℝ := fun x ↦ bernoulliFun (2 * k) x - bernoulliFun (2 * k) 0
  have hb0 : b 0 = 0 := sub_self _
  let f : ℝ → ℝ := divTwoSinHalfPi b
  have hb_ana : AnalyticOnNhd ℝ b Set.univ :=
    (analyticOnNhd_bernoulliFun (2 * k)).sub analyticOnNhd_const
  have hf_c1 : ContDiffOn ℝ 1 f (Set.Icc 0 1) := divTwoSinHalfPi_contDiffOn hb_ana
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := hf_c1.continuousOn
  let a : ℕ → ℝ :=
    fun j ↦ ∫ x in (0 : ℝ)..1, f x * Real.sin (((2 * (j : ℝ) + 1) / 2) * Real.pi * x)
  have ha_lim : Filter.Tendsto a Filter.atTop (nhds 0) := by
    have hrl := lemma_riemannLebesgue_c1 hf_c1
    have hR : Filter.Tendsto (fun j : ℕ ↦ ((2 * (j : ℝ) + 1) / 2) * Real.pi)
        Filter.atTop Filter.atTop := by
      have hj : Filter.Tendsto (fun j : ℕ ↦ (j : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop
      have hj1 : Filter.Tendsto (fun j : ℕ ↦ 2 * (j : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 1 (hj.const_mul_atTop zero_lt_two)
      exact (hj1.atTop_div_const zero_lt_two).atTop_mul_const Real.pi_pos
    exact (hrl.comp hR).congr fun j ↦ by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring_nf
  have ha0 : a 0 = -(_root_.bernoulli (2 * k) : ℝ) / 2 := by
    have heq : Set.EqOn
        (fun x ↦ f x * Real.sin (((2 * (0 : ℝ) + 1) / 2) * Real.pi * x))
        (fun x ↦ (1 / 2 : ℝ) * b x) (Set.Icc 0 1) := by
      intro x hx
      dsimp only
      by_cases hx0 : x = 0
      · subst hx0
        simp [b]
      · have hxIoc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
        have hsin_ne : Real.sin (Real.pi * x / 2) ≠ 0 := (sin_half_pi_mul_pos hxIoc).ne'
        have hfx : f x = b x / (2 * Real.sin (Real.pi * x / 2)) :=
          divTwoSinHalfPi_eq_of_ne_zero hb0 hx0
        rw [show ((2 * (0 : ℝ) + 1) / 2) * Real.pi * x = Real.pi * x / 2 by ring, hfx]
        field_simp [hsin_ne]
    have ha0_def : a 0 =
        ∫ x in (0 : ℝ)..1, f x * Real.sin (((2 * (0 : ℝ) + 1) / 2) * Real.pi * x) := by
      dsimp only [a]
      simp only [Nat.cast_zero]
    rw [ha0_def,
      intervalIntegral.integral_congr (by simpa only [Set.uIcc_of_le zero_le_one] using heq),
      intervalIntegral.integral_const_mul]
    have hint_b : ∫ x in (0 : ℝ)..1, b x = -(_root_.bernoulli (2 * k) : ℝ) := by
      have hint_B : ∫ x in (0 : ℝ)..1, bernoulliFun (2 * k) x = 0 :=
        integral_bernoulliFun_eq_zero (by omega)
      have hint_sub : ∫ x in (0 : ℝ)..1, b x =
          (∫ x in (0 : ℝ)..1, bernoulliFun (2 * k) x) -
            ∫ _ in (0 : ℝ)..1, bernoulliFun (2 * k) 0 :=
        intervalIntegral.integral_sub (intervalIntegrable_bernoulliFun (2 * k) 0 1)
          intervalIntegrable_const
      rw [hint_sub, hint_B, intervalIntegral.integral_const, sub_zero, one_smul, zero_sub,
        bernoulliFun_eval_zero]
    rw [hint_b]
    ring
  have htele : ∀ j : ℕ, bernoulliCosIntegral k (j + 1) = a (j + 1) - a j := by
    intro j
    have hm1 : 1 ≤ j + 1 := Nat.succ_pos j
    have hcos_shift : bernoulliCosIntegral k (j + 1) =
        ∫ x in (0 : ℝ)..1, b x * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * x) := by
      rw [bernoulliCosIntegral]
      have hsub : ∫ x in (0 : ℝ)..1, b x * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * x) =
          (∫ x in (0 : ℝ)..1, bernoulliFun (2 * k) x *
              Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * x)) -
            ∫ x in (0 : ℝ)..1, bernoulliFun (2 * k) 0 *
              Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * x) := by
        have h1 : IntervalIntegrable
            (fun x ↦ bernoulliFun (2 * k) x * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * x))
            volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
        have h2 : IntervalIntegrable
            (fun x ↦ bernoulliFun (2 * k) 0 * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * x))
            volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
        rw [← intervalIntegral.integral_sub h1 h2]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp only [b]; ring
      rw [hsub, intervalIntegral.integral_const_mul, integral_cos_nat_mul_pi_eq_zero hm1, mul_zero,
        sub_zero]
    rw [hcos_shift]
    have heq_sin : Set.EqOn
        (fun x ↦ b x * Real.cos (((j + 1 : ℕ) : ℝ) * Real.pi * x))
        (fun x ↦ f x * Real.sin (((2 * ((j + 1 : ℕ) : ℝ) + 1) / 2) * Real.pi * x) -
          f x * Real.sin (((2 * ((j : ℝ)) + 1) / 2) * Real.pi * x))
        (Set.Icc 0 1) := by
      intro x hx
      dsimp only
      by_cases hx0 : x = 0
      · subst hx0
        simp [b]
      · have hxIoc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
        have hsin_ne : Real.sin (Real.pi * x / 2) ≠ 0 := (sin_half_pi_mul_pos hxIoc).ne'
        have htrig := cos_mul_eq_sin_sub_sin_div (j + 1) (Real.pi * x) (by simpa using hsin_ne)
        have hfx : f x = b x / (2 * Real.sin (Real.pi * x / 2)) :=
          divTwoSinHalfPi_eq_of_ne_zero hb0 hx0
        rw [show ((j + 1 : ℕ) : ℝ) * Real.pi * x = ((j + 1 : ℕ) : ℝ) * (Real.pi * x) by ring]
        rw [htrig, hfx]
        have harg1 : ((2 * ((j + 1 : ℕ) : ℝ) + 1) / 2) * (Real.pi * x) =
            ((2 * ((j + 1 : ℕ) : ℝ) + 1) / 2) * Real.pi * x := by ring
        have harg2 : ((2 * ((j + 1 : ℕ) : ℝ) - 1) / 2) * (Real.pi * x) =
            ((2 * (j : ℝ) + 1) / 2) * Real.pi * x := by push_cast; ring
        rw [harg1, harg2]
        ring
    have hint1 : IntervalIntegrable
        (fun x ↦ f x * Real.sin (((2 * ((j + 1 : ℕ) : ℝ) + 1) / 2) * Real.pi * x))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact hf_cont.mul (Continuous.continuousOn (by fun_prop))
    have hint2 : IntervalIntegrable
        (fun x ↦ f x * Real.sin (((2 * (j : ℝ) + 1) / 2) * Real.pi * x))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact hf_cont.mul (Continuous.continuousOn (by fun_prop))
    rw [intervalIntegral.integral_congr (by simpa only [Set.uIcc_of_le zero_le_one] using heq_sin),
      intervalIntegral.integral_sub hint1 hint2]
  have hsum_even : ∀ N : ℕ,
      (∑ n ∈ range N, bernoulliCosIntegral k (2 * (n + 1))) = a (2 * N) - a 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hodd : bernoulliCosIntegral k (2 * N + 1) = 0 := by
        have h := lem_Ikm hk (m := 2 * N + 1) (by omega)
        have hm_odd : Odd (2 * N + 1) := ⟨N, rfl⟩
        simpa [hm_odd] using h
      have h1 := htele (2 * N)
      have h2 := htele (2 * N + 1)
      rw [hodd] at h1
      have hidx : 2 * (N + 1) = 2 * N + 2 := by ring
      rw [hidx]
      linarith
  let c : ℝ := (-1 : ℝ) ^ (k - 1) * ((2 * k).factorial : ℝ) / (2 * Real.pi) ^ (2 * k)
  have hc_ne : c ≠ 0 := by
    have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2pi_ne : (2 * Real.pi) ^ (2 * k) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    have hsign_ne : (-1 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact div_ne_zero (mul_ne_zero hsign_ne hfac_ne) h2pi_ne
  have hsum_eq : ∀ N : ℕ,
      c * (∑ n ∈ range N, 1 / ((n + 1 : ℝ) ^ (2 * k))) = a (2 * N) - a 0 := by
    intro N
    rw [Finset.mul_sum, ← hsum_even N]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have heven : ¬ Odd (2 * (n + 1)) := Nat.not_odd_iff_even.mpr ⟨n + 1, by ring⟩
    have hI := lem_Ikm hk (m := 2 * (n + 1)) (by omega)
    simp only [heven, ↓reduceIte] at hI
    rw [hI]
    dsimp only [c]
    have hpow : ((2 * (n + 1) : ℕ) * Real.pi) ^ (2 * k) =
        (2 * Real.pi) ^ (2 * k) * ((n + 1 : ℝ) ^ (2 * k)) := by
      push_cast
      rw [← mul_pow]
      congr 1
      ring
    rw [hpow, div_mul_div_comm, mul_one]
  have hlim_c : Filter.Tendsto (fun N : ℕ ↦ c * ∑ n ∈ range N, 1 / ((n + 1 : ℝ) ^ (2 * k)))
      Filter.atTop (nhds ((_root_.bernoulli (2 * k) : ℝ) / 2)) := by
    simp_rw [hsum_eq]
    have h2N : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N two_pos) Filter.tendsto_id
    have hlim' := (ha_lim.comp h2N).sub_const (a 0)
    have h0 : 0 - a 0 = (_root_.bernoulli (2 * k) : ℝ) / 2 := by rw [ha0]; ring
    rw [h0] at hlim'
    exact hlim'
  have hlim : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, 1 / ((n + 1 : ℝ) ^ (2 * k)))
      Filter.atTop
      (nhds (((-1 : ℝ) ^ (k - 1) * (2 * Real.pi) ^ (2 * k) / (2 * ((2 * k).factorial : ℝ))) *
        (_root_.bernoulli (2 * k) : ℝ))) := by
    have hmul := hlim_c.const_mul c⁻¹
    have hcongr : (fun N : ℕ ↦ c⁻¹ * (c * ∑ n ∈ range N, 1 / ((n + 1 : ℝ) ^ (2 * k)))) =
        fun N : ℕ ↦ ∑ n ∈ range N, 1 / ((n + 1 : ℝ) ^ (2 * k)) := by
      ext N
      rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    rw [hcongr] at hmul
    refine hmul.trans_eq ?_
    congr 1
    dsimp only [c]
    have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2pi_ne : (2 * Real.pi) ^ (2 * k) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    rcases Nat.even_or_odd (k - 1) with he | ho
    · rw [he.neg_one_pow]
      field_simp [hfac_ne, h2pi_ne]
    · rw [ho.neg_one_pow]
      field_simp [hfac_ne, h2pi_ne]
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity) _).mpr hlim

/-- Euler's formula for $\sum_{n=0}^\infty \frac{1}{(n + 1)^{2k}}$ ($k \ge 1$) deduced from
`teo_zeta2k`: $\sum_{n=0}^\infty \frac{1}{(n + 1)^{2k}} =
\frac{(-1)^{k - 1} 2^{2k - 1} \pi^{2k} B_{2k}}{(2k)!}$. -/
theorem zeta_two_mul_tsum_eq {k : ℕ} (hk : 1 ≤ k) :
    (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (2 * k)) =
      (-1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
        (_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) := by
  rw [(teo_zeta2k hk).tsum_eq, mul_pow]
  have hpow2 : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hpow2]
  have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hfac_ne]

/-- Euler's formula for `riemannZeta (2 * k)` ($k \ge 1$) deduced directly from `teo_zeta2k`. -/
theorem riemannZeta_two_mul_eq {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta (2 * k) =
      (((-1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
          (_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) := by
  have hk_re : 1 < (2 * (k : ℂ)).re := by
    have : 2 * (k : ℂ) = ((2 * (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hk_re
  have heq : (fun m : ℕ ↦ 1 / (m + 1 : ℂ) ^ (2 * (k : ℂ))) =
      fun m : ℕ ↦ ((1 / ((m + 1 : ℝ) ^ (2 * k)) : ℝ) : ℂ) := by
    ext m
    have hpow : (2 * (k : ℂ)) = ((2 * k : ℕ) : ℂ) := by push_cast; rfl
    rw [hpow, Complex.cpow_natCast]
    push_cast; rfl
  rw [hzeta, heq, ← Complex.ofReal_tsum, zeta_two_mul_tsum_eq hk]

/-- Explicit evaluation of `dirichletEta (2 * k)` for $k \ge 1$, deduced from the multiplicative
series reduction and Euler's $\zeta(2k)$ formula. -/
theorem dirichletEta_two_mul_eq {k : ℕ} (hk : 1 ≤ k) :
    dirichletEta (2 * k) =
      (1 - (2 : ℂ) ^ (1 - 2 * (k : ℂ))) *
        (((-1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
            (_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) := by
  have hne : 2 * (k : ℂ) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    have hcast : 2 * (k : ℂ) = ((2 * (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re, Complex.one_re] at hre
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [dirichletEta_eq_of_ne_one hne, riemannZeta_two_mul_eq hk]

/-- Explicit evaluation of `dirichletLambda (2 * k)` for $k \ge 1$, deduced from the multiplicative
series reduction and Euler's $\zeta(2k)$ formula. -/
theorem dirichletLambda_two_mul_eq {k : ℕ} (hk : 1 ≤ k) :
    dirichletLambda (2 * k) =
      (1 - (2 : ℂ) ^ (-2 * (k : ℂ))) *
        (((-1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
            (_root_.bernoulli (2 * k) : ℝ) / ((2 * k).factorial : ℝ) : ℝ) : ℂ) := by
  rw [dirichletLambda, neg_mul, riemannZeta_two_mul_eq hk]

/-- The sine integral $J_{k,m} = \int_0^1 B_{2k + 1}(x) \sin(m \pi x)\,dx$. -/
noncomputable def bernoulliSinIntegral (k m : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, bernoulliFun (2 * k + 1) x * Real.sin (m * Real.pi * x)

/-- Definitional formula for `bernoulliSinIntegral`. -/
theorem bernoulliSinIntegral_def (k m : ℕ) :
    bernoulliSinIntegral k m =
      ∫ x in (0 : ℝ)..1, bernoulliFun (2 * k + 1) x * Real.sin (m * Real.pi * x) := rfl

/-- Evaluation of $J_{k,m} = \int_0^1 B_{2k + 1}(x) \sin(m\pi x)\,dx$ for $k \ge 1$ and $m \ge 1$:
$0$ if $m$ is odd, and $\frac{(-1)^{k - 1}(2k + 1)!}{(m\pi)^{2k + 1}}$ if $m$ is even. -/
theorem bernoulliSinIntegral_eq {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    bernoulliSinIntegral k m =
      if Odd m then 0
      else (-1 : ℝ) ^ (k - 1) * ((2 * k + 1).factorial : ℝ) / ((m * Real.pi) ^ (2 * k + 1)) := by
  rw [bernoulliSinIntegral, integral_bernoulliFun_mul_sin_ibp (2 * k) hm]
  have hend := bernoulliFun_odd_eval_endpoints hk
  rw [hend.1, hend.2, mul_zero, sub_zero, zero_div, neg_zero, zero_add]
  rw [← bernoulliCosIntegral, Nat.cast_mul, Nat.cast_ofNat, lem_Ikm hk hm]
  split_ifs with hodd
  · simp
  · have hfac : ((2 * k + 1).factorial : ℝ) = (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ (2 * k)
    have hpow : (m * Real.pi) ^ (2 * k + 1) = (m * Real.pi) * (m * Real.pi) ^ (2 * k) := by
      rw [pow_succ']
    have hmπ : (m : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) Real.pi_ne_zero
    rw [hfac, hpow]
    field_simp [hmπ]

/-- Trigonometric telescoping identity for sine: for $\sin(t / 2) \neq 0$,
$\sin(mt) = -\frac{\cos\bigl(\frac{2m + 1}{2} t\bigr) - \cos\bigl(\frac{2m - 1}{2} t\bigr)}
{2 \sin(t / 2)}$. -/
theorem sin_mul_eq_neg_cos_sub_cos_div (m : ℕ) (t : ℝ) (hs : Real.sin (t / 2) ≠ 0) :
    Real.sin (m * t) =
      -(Real.cos (((2 * (m : ℝ) + 1) / 2) * t) - Real.cos (((2 * (m : ℝ) - 1) / 2) * t)) /
        (2 * Real.sin (t / 2)) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hs)]
  have h1 : ((2 * (m : ℝ) + 1) / 2) * t = (m : ℝ) * t + t / 2 := by ring
  have h2 : ((2 * (m : ℝ) - 1) / 2) * t = (m : ℝ) * t - t / 2 := by ring
  rw [h1, h2, Real.cos_add, Real.cos_sub]
  ring

/-- Interval integrability on $[0, 1]$ of $x \mapsto B_{2k+1}(x) \frac{\cos(\pi x / 2)}
{\sin(\pi x / 2)}$ for every $k \ge 1$, via removable-singularity extension at $x = 0$. -/
theorem intervalIntegrable_bernoulliFun_odd_mul_cot {k : ℕ} (hk : 1 ≤ k) :
    IntervalIntegrable
      (fun x ↦ bernoulliFun (2 * k + 1) x * Real.cos (Real.pi * x / 2) /
        Real.sin (Real.pi * x / 2))
      volume 0 1 := by
  have hb0 : bernoulliFun (2 * k + 1) 0 = 0 := (bernoulliFun_odd_eval_endpoints hk).2
  let f : ℝ → ℝ := divTwoSinHalfPi (bernoulliFun (2 * k + 1))
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (divTwoSinHalfPi_contDiffOn (analyticOnNhd_bernoulliFun (2 * k + 1))).continuousOn
  have hcont_g : ContinuousOn (fun x ↦ 2 * f x * Real.cos (Real.pi * x / 2)) (Set.Icc 0 1) :=
    (continuousOn_const.mul hf_cont).mul (Continuous.continuousOn (by fun_prop))
  have hg_int : IntervalIntegrable (fun x ↦ 2 * f x * Real.cos (Real.pi * x / 2)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    simpa only [Set.uIcc_of_le zero_le_one] using hcont_g
  refine hg_int.congr ?_
  rw [Set.uIoc_of_le zero_le_one]
  intro x hx
  dsimp only
  have hx0 : x ≠ 0 := hx.1.ne'
  have hsin_ne : Real.sin (Real.pi * x / 2) ≠ 0 := (sin_half_pi_mul_pos hx).ne'
  have hfx : f x = bernoulliFun (2 * k + 1) x / (2 * Real.sin (Real.pi * x / 2)) :=
    divTwoSinHalfPi_eq_of_ne_zero hb0 hx0
  rw [hfx]
  field_simp [hsin_ne]

/-- Telescoping-series integral formula for odd zeta values ($k \ge 1$):
$\sum_{n=0}^\infty \frac{1}{(n + 1)^{2k + 1}} =
\frac{(-1)^{k - 1} 2^{2k} \pi^{2k + 1}}{(2k + 1)!}
\int_0^1 B_{2k + 1}(x) \frac{\cos(\pi x / 2)}{\sin(\pi x / 2)}\,dx$. -/
theorem zeta_two_mul_add_one_hasSum {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ (2 * k + 1)))
      ((-1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (2 * k) * Real.pi ^ (2 * k + 1) /
          ((2 * k + 1).factorial : ℝ) *
        ∫ x in (0 : ℝ)..1,
          bernoulliFun (2 * k + 1) x *
            (Real.cos (Real.pi * x / 2) / Real.sin (Real.pi * x / 2))) := by
  have hb0 : bernoulliFun (2 * k + 1) 0 = 0 := (bernoulliFun_odd_eval_endpoints hk).2
  let f : ℝ → ℝ := divTwoSinHalfPi (bernoulliFun (2 * k + 1))
  have hf_c1 : ContDiffOn ℝ 1 f (Set.Icc 0 1) :=
    divTwoSinHalfPi_contDiffOn (analyticOnNhd_bernoulliFun (2 * k + 1))
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := hf_c1.continuousOn
  let cseq : ℕ → ℝ :=
    fun j ↦ ∫ x in (0 : ℝ)..1, f x * Real.cos (((2 * (j : ℝ) + 1) / 2) * Real.pi * x)
  have hc_lim : Filter.Tendsto cseq Filter.atTop (nhds 0) := by
    have hrl := lemma_riemannLebesgue_cos_c1 hf_c1
    have hR : Filter.Tendsto (fun j : ℕ ↦ ((2 * (j : ℝ) + 1) / 2) * Real.pi)
        Filter.atTop Filter.atTop := by
      have hj : Filter.Tendsto (fun j : ℕ ↦ (j : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop
      have hj1 : Filter.Tendsto (fun j : ℕ ↦ 2 * (j : ℝ) + 1) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 1 (hj.const_mul_atTop zero_lt_two)
      exact (hj1.atTop_div_const zero_lt_two).atTop_mul_const Real.pi_pos
    exact (hrl.comp hR).congr fun j ↦ by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring_nf
  have hc0 :
      2 * cseq 0 =
        ∫ x in (0 : ℝ)..1,
          bernoulliFun (2 * k + 1) x *
            (Real.cos (Real.pi * x / 2) / Real.sin (Real.pi * x / 2)) := by
    have hc0_def : cseq 0 =
        ∫ x in (0 : ℝ)..1, f x * Real.cos (((2 * (0 : ℝ) + 1) / 2) * Real.pi * x) := by
      dsimp only [cseq]
      simp only [Nat.cast_zero]
    rw [hc0_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hsin_ne : Real.sin (Real.pi * x / 2) ≠ 0 := (sin_half_pi_mul_pos hx).ne'
    have hfx : f x = bernoulliFun (2 * k + 1) x / (2 * Real.sin (Real.pi * x / 2)) :=
      divTwoSinHalfPi_eq_of_ne_zero hb0 hx0
    rw [show ((2 * (0 : ℝ) + 1) / 2) * Real.pi * x = Real.pi * x / 2 by ring, hfx]
    field_simp [hsin_ne]
  have htele : ∀ j : ℕ, bernoulliSinIntegral k (j + 1) = cseq j - cseq (j + 1) := by
    intro j
    rw [bernoulliSinIntegral]
    have heq : Set.EqOn
        (fun x ↦ bernoulliFun (2 * k + 1) x * Real.sin (((j + 1 : ℕ) : ℝ) * Real.pi * x))
        (fun x ↦ f x * Real.cos (((2 * (j : ℝ) + 1) / 2) * Real.pi * x) -
          f x * Real.cos (((2 * ((j + 1 : ℕ) : ℝ) + 1) / 2) * Real.pi * x))
        (Set.Icc 0 1) := by
      intro x hx
      dsimp only
      by_cases hx0 : x = 0
      · subst hx0
        simp [hb0]
      · have hxIoc : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), hx.2⟩
        have hsin_ne : Real.sin (Real.pi * x / 2) ≠ 0 := (sin_half_pi_mul_pos hxIoc).ne'
        have htrig := sin_mul_eq_neg_cos_sub_cos_div (j + 1) (Real.pi * x) (by simpa using hsin_ne)
        have hfx : f x = bernoulliFun (2 * k + 1) x / (2 * Real.sin (Real.pi * x / 2)) :=
          divTwoSinHalfPi_eq_of_ne_zero hb0 hx0
        rw [show ((j + 1 : ℕ) : ℝ) * Real.pi * x = ((j + 1 : ℕ) : ℝ) * (Real.pi * x) by ring]
        rw [htrig, hfx]
        have harg1 : ((2 * ((j + 1 : ℕ) : ℝ) + 1) / 2) * (Real.pi * x) =
            ((2 * ((j + 1 : ℕ) : ℝ) + 1) / 2) * Real.pi * x := by ring
        have harg2 : ((2 * ((j + 1 : ℕ) : ℝ) - 1) / 2) * (Real.pi * x) =
            ((2 * (j : ℝ) + 1) / 2) * Real.pi * x := by push_cast; ring
        rw [harg1, harg2]
        ring
    have hint1 : IntervalIntegrable
        (fun x ↦ f x * Real.cos (((2 * (j : ℝ) + 1) / 2) * Real.pi * x))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact hf_cont.mul (Continuous.continuousOn (by fun_prop))
    have hint2 : IntervalIntegrable
        (fun x ↦ f x * Real.cos (((2 * ((j + 1 : ℕ) : ℝ) + 1) / 2) * Real.pi * x))
        volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact hf_cont.mul (Continuous.continuousOn (by fun_prop))
    rw [intervalIntegral.integral_congr (by simpa only [Set.uIcc_of_le zero_le_one] using heq),
      intervalIntegral.integral_sub hint1 hint2]
  have hsum_even : ∀ N : ℕ,
      (∑ n ∈ range N, bernoulliSinIntegral k (2 * (n + 1))) = cseq 0 - cseq (2 * N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hodd : bernoulliSinIntegral k (2 * N + 1) = 0 := by
        have h := bernoulliSinIntegral_eq hk (m := 2 * N + 1) (by omega)
        have hm_odd : Odd (2 * N + 1) := ⟨N, rfl⟩
        simpa [hm_odd] using h
      have h1 := htele (2 * N)
      have h2 := htele (2 * N + 1)
      rw [hodd] at h1
      have hidx : 2 * (N + 1) = 2 * N + 2 := by ring
      rw [hidx]
      linarith
  let c : ℝ := (-1 : ℝ) ^ (k - 1) * ((2 * k + 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * k + 1)
  have hc_ne : c ≠ 0 := by
    have hfac_ne : ((2 * k + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2pi_ne : (2 * Real.pi) ^ (2 * k + 1) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    have hsign_ne : (-1 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact div_ne_zero (mul_ne_zero hsign_ne hfac_ne) h2pi_ne
  have hsum_eq : ∀ N : ℕ,
      c * (∑ n ∈ range N, 1 / ((n + 1 : ℝ) ^ (2 * k + 1))) = cseq 0 - cseq (2 * N) := by
    intro N
    rw [Finset.mul_sum, ← hsum_even N]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have heven : ¬ Odd (2 * (n + 1)) := Nat.not_odd_iff_even.mpr ⟨n + 1, by ring⟩
    have hJ := bernoulliSinIntegral_eq hk (m := 2 * (n + 1)) (by omega)
    simp only [heven, ↓reduceIte] at hJ
    rw [hJ]
    dsimp only [c]
    have hpow : ((2 * (n + 1) : ℕ) * Real.pi) ^ (2 * k + 1) =
        (2 * Real.pi) ^ (2 * k + 1) * ((n + 1 : ℝ) ^ (2 * k + 1)) := by
      push_cast
      rw [← mul_pow]
      congr 1
      ring
    rw [hpow, div_mul_div_comm, mul_one]
  have hlim_c : Filter.Tendsto (fun N : ℕ ↦ c * ∑ n ∈ range N, 1 / ((n + 1 : ℝ) ^ (2 * k + 1)))
      Filter.atTop (nhds (cseq 0)) := by
    simp_rw [hsum_eq]
    have h2N : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun N ↦ Nat.le_mul_of_pos_left N two_pos) Filter.tendsto_id
    simpa using (tendsto_const_nhds (x := cseq 0)).sub (hc_lim.comp h2N)
  have hlim : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, 1 / ((n + 1 : ℝ) ^ (2 * k + 1)))
      Filter.atTop
      (nhds ((-1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (2 * k) * Real.pi ^ (2 * k + 1) /
          ((2 * k + 1).factorial : ℝ) *
        ∫ x in (0 : ℝ)..1,
          bernoulliFun (2 * k + 1) x *
            (Real.cos (Real.pi * x / 2) / Real.sin (Real.pi * x / 2)))) := by
    have hmul := hlim_c.const_mul c⁻¹
    have hcongr : (fun N : ℕ ↦ c⁻¹ * (c * ∑ n ∈ range N, 1 / ((n + 1 : ℝ) ^ (2 * k + 1)))) =
        fun N : ℕ ↦ ∑ n ∈ range N, 1 / ((n + 1 : ℝ) ^ (2 * k + 1)) := by
      ext N
      rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    rw [hcongr] at hmul
    refine hmul.trans_eq ?_
    congr 1
    rw [← hc0]
    dsimp only [c]
    have hfac_ne : ((2 * k + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2pi_ne : (2 * Real.pi) ^ (2 * k + 1) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    rcases Nat.even_or_odd (k - 1) with he | ho
    · rw [he.neg_one_pow, mul_pow, pow_succ (2 : ℝ) (2 * k)]
      field_simp [hfac_ne, h2pi_ne]
    · rw [ho.neg_one_pow, mul_pow, pow_succ (2 : ℝ) (2 * k)]
      field_simp [hfac_ne, h2pi_ne]
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity) _).mpr hlim

/-- Integral formula for `riemannZeta (2 * k + 1)` ($k \ge 1$) deduced from
`zeta_two_mul_add_one_hasSum`. -/
theorem riemannZeta_two_mul_add_one_eq {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta (2 * k + 1) =
      (((-1 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (2 * k) * Real.pi ^ (2 * k + 1) /
          ((2 * k + 1).factorial : ℝ) *
        ∫ x in (0 : ℝ)..1,
          bernoulliFun (2 * k + 1) x *
            (Real.cos (Real.pi * x / 2) / Real.sin (Real.pi * x / 2)) : ℝ) : ℂ) := by
  have hk_re : 1 < (2 * (k : ℂ) + 1).re := by
    have : 2 * (k : ℂ) + 1 = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hk_re
  have heq : (fun m : ℕ ↦ 1 / (m + 1 : ℂ) ^ (2 * (k : ℂ) + 1)) =
      fun m : ℕ ↦ ((1 / ((m + 1 : ℝ) ^ (2 * k + 1)) : ℝ) : ℂ) := by
    ext m
    have hpow : 2 * (k : ℂ) + 1 = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [hpow, Complex.cpow_natCast]
    push_cast; rfl
  rw [hzeta, heq, ← Complex.ofReal_tsum, (zeta_two_mul_add_one_hasSum hk).tsum_eq]

end ZetaEvenAndOdd

end Papers.arxiv_2307_08063
