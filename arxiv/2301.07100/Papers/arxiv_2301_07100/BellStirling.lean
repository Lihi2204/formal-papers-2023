/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Nick Laskin, "A New Family of Fractional Counting Probability Distributions",
   arXiv:2301.07100 (v2), https://arxiv.org/abs/2301.07100. Copyright (c) 2023 Nick Laskin
   (retained under CC BY 4.0), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint; no endorsement by
   the original author is implied. See README.md.
-/
public import PaperLib.Analysis.SpecialFunctions.PrabhakarMonotonicity
public import PaperLib.Combinatorics.Enumerative.Twelvefold

import PaperLib.Combinatorics.Enumerative.StirlingAsymptotics
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Fractional Generalized Bell Polynomials, Bell Numbers, and Stirling Numbers of the Second Kind

Formalization of Sections 6.2 and 6.3 (Eqs. (65)–(90)) of Nick Laskin,
*A New Family of Fractional Counting Probability Distributions* (`arXiv:2301.07100v2`,
`main.tex`).

## Main declarations

- `frGenStirlingSecond`, `frGenStirlingSecond_zero_right`,
  `frGenStirlingSecond_eq_zero_of_lt`,
  `frGenStirlingSecond_one_one_one`: fractional generalized Stirling numbers of the
  second kind $S_{\mu,\nu}^\gamma(m, l)$, boundary vanishing, and classical reduction.
- `frGenBellPoly`, `coeff_frGenBellPoly`,
  `frGenBellPoly_zero`, `frGenBellPoly_one`,
  `frGenBellPoly_two`: fractional generalized Bell polynomials
  $B_{\mu,\nu}^\gamma(x, m)$ as genuine elements of `Polynomial ℝ`.
- `frGenBellNumber`, `frGenBellNumber_eq_sum`,
  `frGenBellNumber_zero`, `frGenBellNumber_one`,
  `frGenBellNumber_two`, `frGenBellNumber_one_one_one`: fractional
  generalized Bell numbers $B_{\mu,\nu}^\gamma(m)$ and classical reduction to `Nat.bell`.
- `hasSum_frGenBellPoly_eval`, `hasSum_frGenBellPoly_double`,
  `hasSum_frGenBellNumber`, `hasSum_frGenBellNumber_double`,
  `hasSum_frBellPoly_eval`, `hasSum_frBellNumber`,
  `hasSum_classicalBellPoly_eval`, `hasSum_dobinski`:
  Dobiński-type infinite-series and double-series representations for fractional generalized,
  one-parameter fractional, and classical Bell polynomials and numbers.
- `frGenBellEGF`, `frGenBellNumberEGF`,
  `hasSum_frGenBellPoly_egf`, `iteratedDeriv_frGenBellEGF_zero`,
  `hasSum_frGenBellNumber_egf`,
  `iteratedDeriv_frGenBellNumberEGF_zero`: exponential generating functions
  $F_{\mu,\nu}^\gamma(s, x)$ and $\mathcal{F}_{\mu,\nu}^\gamma(s)$ and iterated-derivative
  recovery.
- `frGenStirlingGenFun`, `hasSum_frGenStirlingSecond_egf`,
  `hasSum_frGenStirlingSecond_egf_shifted`,
  `iteratedDeriv_frGenStirlingGenFun_zero`,
  `hasSum_frGenStirlingGenFun_mul_pow`,
  `hasSum_frGenBellEGF_bivariate`,
  `iteratedDeriv_bivariate_frGenBellEGF_zero`,
  `hasSum_stirlingSecond_egf_shifted`, `hasSum_classicalBellEGF`:
  column and bivariate exponential generating functions for fractional generalized Stirling numbers
  and classical reductions.
- `frGenBellStirling_witness_half_two_three`: concrete intended-domain witness at
  $\mu = 1/2$, $\nu = 2$, $\gamma = 3$.

## Source correspondence

Source file: `main.tex` (`arXiv:2301.07100v2`):

- Eqs. (65), (66): `hasSum_frGenBellPoly_eval`.
- Eq. (67): `hasSum_classicalBellPoly_eval`.
- Eq. (68): `hasSum_frBellPoly_eval`.
- Eq. (69) (with $x = 1$ substituted; see `README.md`): `hasSum_frGenBellNumber`.
- Eq. (70): `hasSum_dobinski`.
- Eq. (71): `hasSum_frBellNumber`.
- Unnumbered displays following Eq. (71): `frGenBellPoly_one`, `frGenBellPoly_two`,
  `frGenBellNumber_one`, `frGenBellNumber_two`.
- Eq. (72): `hasSum_frGenBellPoly_double`.
- Eq. (73): `hasSum_frGenBellNumber_double`.
- Eqs. (74), (76): `frGenBellEGF`,
  `hasSum_frGenBellPoly_egf`.
- Eq. (75): `iteratedDeriv_frGenBellEGF_zero`.
- Eq. (77): `frGenBellNumberEGF`,
  `hasSum_frGenBellNumber_egf`, `hasSum_classicalBellNumberEGF`.
- Eq. (78): `iteratedDeriv_frGenBellNumberEGF_zero`.
- Eq. (79): `frGenStirlingSecond`,
  `frGenStirlingSecond_zero_right`,
  `frGenStirlingSecond_eq_zero_of_lt`,
  `frGenStirlingSecond_one_one_one`, `frGenBellPoly`,
  `coeff_frGenBellPoly`, `frGenBellPoly_zero`.
- Eq. (80): `frGenBellNumber`, `frGenBellNumber_eq_sum`,
  `frGenBellNumber_one_one_one`.
- Eqs. (81)–(85): `frGenStirlingGenFun`,
  `hasSum_frGenStirlingSecond_egf`,
  `hasSum_frGenStirlingSecond_egf_shifted`.
- Eqs. (86) (with proper summation domains; see `README.md`), (83):
  `hasSum_frGenStirlingGenFun_mul_pow`,
  `hasSum_frGenBellEGF_bivariate`,
  `hasSum_frGenBellEGF_bivariate_shifted`.
- Eq. (87): `iteratedDeriv_frGenStirlingGenFun_zero`,
  `frGenStirlingSecond_eq_mul_iteratedDeriv_exp_sub_one`.
- Eq. (88): `iteratedDeriv_bivariate_frGenBellEGF_zero`.
- Eq. (89): `hasSum_stirlingSecond_egf_shifted`.
- Eq. (90): `hasSum_classicalBellEGF`.
-/

@[expose] public section

namespace Papers.arxiv_2301_07100

open Filter Finset Polynomial
open scoped Nat Topology

/-! ### Fractional Generalized Stirling Numbers of the Second Kind -/

/-- Fractional generalized Stirling number of the second kind
$S_{\mu,\nu}^\gamma(m, l) = \Gamma(\nu) \frac{(\gamma)_l}{\Gamma(\mu l + \nu)}
\genfrac{\{}{\}}{0pt}{}{m}{l}$. -/
noncomputable def frGenStirlingSecond (μ ν γ : ℝ) (m l : ℕ) : ℝ :=
  Real.Gamma ν * ((ascPochhammer ℝ l).eval γ / Real.Gamma (μ * l + ν)) *
    (Nat.stirlingSecond m l : ℝ)

/-- Definitional unfolding of `frGenStirlingSecond`. -/
theorem frGenStirlingSecond_def (μ ν γ : ℝ) (m l : ℕ) :
    frGenStirlingSecond μ ν γ m l =
      Real.Gamma ν * ((ascPochhammer ℝ l).eval γ / Real.Gamma (μ * l + ν)) *
        (Nat.stirlingSecond m l : ℝ) :=
  rfl

/-- Boundary evaluation $S_{\mu,\nu}^\gamma(m, 0) = \delta_{m, 0}$ when $\Gamma(\nu) \ne 0$. -/
theorem frGenStirlingSecond_zero_right {μ ν γ : ℝ} (hν : Real.Gamma ν ≠ 0) (m : ℕ) :
    frGenStirlingSecond μ ν γ m 0 = if m = 0 then 1 else 0 := by
  rw [frGenStirlingSecond_def]
  cases m with
  | zero =>
    simp [mul_inv_cancel₀ hν]
  | succ m =>
    simp

/-- Boundary vanishing $S_{\mu,\nu}^\gamma(m + 1, 0) = 0$. -/
@[simp]
theorem frGenStirlingSecond_succ_zero (μ ν γ : ℝ) (m : ℕ) :
    frGenStirlingSecond μ ν γ (m + 1) 0 = 0 := by
  simp [frGenStirlingSecond_def]

/-- Vanishing above the main diagonal: $S_{\mu,\nu}^\gamma(m, l) = 0$ for $m < l$. -/
theorem frGenStirlingSecond_eq_zero_of_lt (μ ν γ : ℝ) {m l : ℕ} (h : m < l) :
    frGenStirlingSecond μ ν γ m l = 0 := by
  simp [frGenStirlingSecond_def, Nat.stirlingSecond_eq_zero_of_lt h]

/-- Classical specialization $S_{1,1}^1(m, l) = \genfrac{\{}{\}}{0pt}{}{m}{l}$. -/
@[simp]
theorem frGenStirlingSecond_one_one_one (m l : ℕ) :
    frGenStirlingSecond 1 1 1 m l = (Nat.stirlingSecond m l : ℝ) := by
  rw [frGenStirlingSecond_def, Real.Gamma_one, one_mul, one_mul, ascPochhammer_eval_one,
    Real.Gamma_nat_eq_factorial]
  have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  rw [div_self hfac, one_mul]

/-- Fixed-column upper bound on $|S_{\mu,\nu}^\gamma(m, l)|$ via the surjection bound
$\genfrac{\{}{\}}{0pt}{}{m}{l} \le l^m / l!$. -/
theorem abs_frGenStirlingSecond_le (μ ν γ : ℝ) (m l : ℕ) :
    |frGenStirlingSecond μ ν γ m l| ≤
      |Real.Gamma ν * ((ascPochhammer ℝ l).eval γ / Real.Gamma (μ * l + ν))| *
        ((l : ℝ) ^ m / (l.factorial : ℝ)) := by
  rw [frGenStirlingSecond_def, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (Nat.stirlingSecond_le_pow_div_factorial m l) (abs_nonneg _)

/-! ### Fractional Generalized Bell Polynomials and Numbers -/

/-- Fractional generalized Bell polynomial
$B_{\mu,\nu}^\gamma(x, m) = \sum_{l=0}^m S_{\mu,\nu}^\gamma(m, l) x^l$ in $\mathbb{R}[X]$. -/
noncomputable def frGenBellPoly (μ ν γ : ℝ) (m : ℕ) : Polynomial ℝ :=
  ∑ l ∈ Finset.range (m + 1), Polynomial.C (frGenStirlingSecond μ ν γ m l) * Polynomial.X ^ l

/-- Definitional unfolding of `frGenBellPoly`. -/
theorem frGenBellPoly_def (μ ν γ : ℝ) (m : ℕ) :
    frGenBellPoly μ ν γ m =
      ∑ l ∈ Finset.range (m + 1),
        Polynomial.C (frGenStirlingSecond μ ν γ m l) * Polynomial.X ^ l :=
  rfl

/-- Coefficient extraction for `frGenBellPoly`: the $l$-th coefficient of
$B_{\mu,\nu}^\gamma(X, m)$ is $S_{\mu,\nu}^\gamma(m, l)$ for all $l \in \mathbb{N}$. -/
@[simp, grind =]
theorem coeff_frGenBellPoly (μ ν γ : ℝ) (m l : ℕ) :
    (frGenBellPoly μ ν γ m).coeff l = frGenStirlingSecond μ ν γ m l := by
  rw [frGenBellPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hl
  · rfl
  · symm
    exact frGenStirlingSecond_eq_zero_of_lt μ ν γ (by omega)

/-- Degree-$0$ fractional generalized Bell polynomial $B_{\mu,\nu}^\gamma(X, 0) = 1$ when
$\Gamma(\nu) \ne 0$. -/
theorem frGenBellPoly_zero {μ ν γ : ℝ} (hν : Real.Gamma ν ≠ 0) :
    frGenBellPoly μ ν γ 0 = 1 := by
  simp [frGenBellPoly_def, frGenStirlingSecond_zero_right hν 0]

/-- Degree-$1$ fractional generalized Bell polynomial
$B_{\mu,\nu}^\gamma(X, 1) = \frac{\gamma \Gamma(\nu)}{\Gamma(\mu + \nu)} X$. -/
theorem frGenBellPoly_one (μ ν γ : ℝ) :
    frGenBellPoly μ ν γ 1 =
      Polynomial.C (γ * Real.Gamma ν / Real.Gamma (μ + ν)) * Polynomial.X := by
  rw [frGenBellPoly_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one,
    frGenStirlingSecond_succ_zero, map_zero, zero_add, pow_one]
  congr 1
  rw [frGenStirlingSecond_def, Nat.cast_one, mul_one, ascPochhammer_one, Polynomial.eval_X,
    Nat.stirlingSecond_self, Nat.cast_one, mul_one, mul_div_assoc', mul_comm (Real.Gamma ν) γ]

/-- Degree-$2$ fractional generalized Bell polynomial
$B_{\mu,\nu}^\gamma(X, 2) = \frac{\gamma(\gamma + 1)\Gamma(\nu)}{\Gamma(2\mu + \nu)} X^2 +
\frac{\gamma \Gamma(\nu)}{\Gamma(\mu + \nu)} X$. -/
theorem frGenBellPoly_two (μ ν γ : ℝ) :
    frGenBellPoly μ ν γ 2 =
      Polynomial.C (γ * (γ + 1) * Real.Gamma ν / Real.Gamma (2 * μ + ν)) * Polynomial.X ^ 2 +
        Polynomial.C (γ * Real.Gamma ν / Real.Gamma (μ + ν)) * Polynomial.X := by
  rw [frGenBellPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, mul_one, frGenStirlingSecond_succ_zero, map_zero, zero_add, pow_one, add_comm]
  have h1 : frGenStirlingSecond μ ν γ 2 1 = γ * Real.Gamma ν / Real.Gamma (μ + ν) := by
    rw [frGenStirlingSecond_def, Nat.cast_one, mul_one, ascPochhammer_one, Polynomial.eval_X,
      show Nat.stirlingSecond 2 1 = 1 by decide, Nat.cast_one, mul_one, mul_div_assoc',
      mul_comm (Real.Gamma ν) γ]
  have h2 : frGenStirlingSecond μ ν γ 2 2 =
      γ * (γ + 1) * Real.Gamma ν / Real.Gamma (2 * μ + ν) := by
    rw [frGenStirlingSecond_def, ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X,
      Nat.stirlingSecond_self, Nat.cast_one, mul_one,
      show μ * ((2 : ℕ) : ℝ) + ν = 2 * μ + ν by push_cast; ring]
    ring
  rw [h1, h2]

/-- Classical specialization $B_{1,1}^1(X, m) = \sum_{l=0}^m \genfrac{\{}{\}}{0pt}{}{m}{l} X^l$. -/
theorem frGenBellPoly_one_one_one (m : ℕ) :
    frGenBellPoly 1 1 1 m =
      ∑ l ∈ Finset.range (m + 1), Polynomial.C (Nat.stirlingSecond m l : ℝ) * Polynomial.X ^ l := by
  rw [frGenBellPoly_def]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [frGenStirlingSecond_one_one_one]

/-- Fractional generalized Bell number $B_{\mu,\nu}^\gamma(m) = B_{\mu,\nu}^\gamma(1, m)$. -/
noncomputable def frGenBellNumber (μ ν γ : ℝ) (m : ℕ) : ℝ :=
  (frGenBellPoly μ ν γ m).eval 1

/-- Definitional unfolding of `frGenBellNumber`. -/
theorem frGenBellNumber_def (μ ν γ : ℝ) (m : ℕ) :
    frGenBellNumber μ ν γ m = (frGenBellPoly μ ν γ m).eval 1 :=
  rfl

/-- Expansion of the fractional generalized Bell number as a finite row sum of fractional
generalized Stirling numbers of the second kind:
$B_{\mu,\nu}^\gamma(m) = \sum_{l=0}^m S_{\mu,\nu}^\gamma(m, l)$. -/
theorem frGenBellNumber_eq_sum (μ ν γ : ℝ) (m : ℕ) :
    frGenBellNumber μ ν γ m = ∑ l ∈ Finset.range (m + 1), frGenStirlingSecond μ ν γ m l := by
  rw [frGenBellNumber_def, frGenBellPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp

/-- Base fractional generalized Bell number $B_{\mu,\nu}^\gamma(0) = 1$ when
$\Gamma(\nu) \ne 0$. -/
theorem frGenBellNumber_zero {μ ν γ : ℝ} (hν : Real.Gamma ν ≠ 0) :
    frGenBellNumber μ ν γ 0 = 1 := by
  rw [frGenBellNumber_def, frGenBellPoly_zero hν, Polynomial.eval_one]

/-- First fractional generalized Bell number
$B_{\mu,\nu}^\gamma(1) = \frac{\gamma \Gamma(\nu)}{\Gamma(\mu + \nu)}$. -/
theorem frGenBellNumber_one (μ ν γ : ℝ) :
    frGenBellNumber μ ν γ 1 = γ * Real.Gamma ν / Real.Gamma (μ + ν) := by
  rw [frGenBellNumber_def, frGenBellPoly_one]
  simp

/-- Second fractional generalized Bell number
$B_{\mu,\nu}^\gamma(2) = \frac{\gamma(\gamma + 1)\Gamma(\nu)}{\Gamma(2\mu + \nu)} +
\frac{\gamma \Gamma(\nu)}{\Gamma(\mu + \nu)}$. -/
theorem frGenBellNumber_two (μ ν γ : ℝ) :
    frGenBellNumber μ ν γ 2 =
      γ * (γ + 1) * Real.Gamma ν / Real.Gamma (2 * μ + ν) +
        γ * Real.Gamma ν / Real.Gamma (μ + ν) := by
  rw [frGenBellNumber_def, frGenBellPoly_two]
  simp

/-- Classical specialization $B_{1,1}^1(m) = B_m$ recovering the standard Bell numbers. -/
@[simp]
theorem frGenBellNumber_one_one_one (m : ℕ) :
    frGenBellNumber 1 1 1 m = (Nat.bell m : ℝ) := by
  rw [frGenBellNumber_eq_sum, Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum]
  exact Finset.sum_congr rfl fun l _ ↦ frGenStirlingSecond_one_one_one m l

/-! ### Dobiński-Type Infinite-Series Representations -/

private lemma iteratedDeriv_add_prabhakar {μ : ℝ} (hμ : 0 < μ) (ν γ x : ℝ) (l k : ℕ) :
    iteratedDeriv (l + k) (Real.prabhakar μ ν γ) x =
      (ascPochhammer ℝ l).eval γ *
        iteratedDeriv k (Real.prabhakar μ (ν + l * μ) (γ + l)) x := by
  rw [Real.iteratedDeriv_prabhakar hμ, Real.iteratedDeriv_prabhakar hμ]
  have hpoch : (ascPochhammer ℝ (l + k)).eval γ =
      (ascPochhammer ℝ l).eval γ * (ascPochhammer ℝ k).eval (γ + (l : ℝ)) := by
    have hmul := congrArg (Polynomial.eval γ) (ascPochhammer_mul ℝ l k)
    simpa [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_natCast] using hmul.symm
  have hν : ν + ((l + k : ℕ) : ℝ) * μ = ν + (l : ℝ) * μ + (k : ℝ) * μ := by
    push_cast
    ring
  have hγ : γ + ((l + k : ℕ) : ℝ) = γ + (l : ℝ) + (k : ℝ) := by
    push_cast
    ring
  rw [hpoch, hν, hγ, mul_assoc]

private lemma hasSum_descFactorial_mul_taylor_prabhakar {μ : ℝ} (hμ : 0 < μ) (ν γ x : ℝ)
    (l : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (n.descFactorial l : ℝ) *
          (x ^ n / (n.factorial : ℝ) * iteratedDeriv n (Real.prabhakar μ ν γ) (-x)))
      ((ascPochhammer ℝ l).eval γ / Real.Gamma (μ * l + ν) * x ^ l) := by
  let f : ℕ → ℝ := fun n ↦
    (n.descFactorial l : ℝ) *
      (x ^ n / (n.factorial : ℝ) * iteratedDeriv n (Real.prabhakar μ ν γ) (-x))
  have htaylor := Real.hasSum_taylor_prabhakar hμ (ν + l * μ) (γ + l) (-x) 0
  have hzero : Real.prabhakar μ (ν + l * μ) (γ + l) 0 = (Real.Gamma (μ * l + ν))⁻¹ := by
    rw [Real.prabhakar_zero, add_comm ν (l * μ), mul_comm (l : ℝ) μ]
  rw [hzero] at htaylor
  have hmul := htaylor.mul_left ((ascPochhammer ℝ l).eval γ * x ^ l)
  have hlim : (ascPochhammer ℝ l).eval γ * x ^ l * (Real.Gamma (μ * l + ν))⁻¹ =
      (ascPochhammer ℝ l).eval γ / Real.Gamma (μ * l + ν) * x ^ l := by
    ring
  rw [hlim] at hmul
  have hshift : HasSum (fun k : ℕ ↦ f (k + l))
      ((ascPochhammer ℝ l).eval γ / Real.Gamma (μ * l + ν) * x ^ l) := by
    refine hmul.congr_fun fun k ↦ ?_
    dsimp only [f]
    have hdesc : ((k + l).descFactorial l : ℝ) * (k.factorial : ℝ) = ((k + l).factorial : ℝ) := by
      have hnat : k.factorial * (k + l).descFactorial l = (k + l).factorial := by
        simpa [Nat.add_sub_cancel] using
          Nat.factorial_mul_descFactorial (n := k + l) (k := l) (Nat.le_add_left l k)
      exact_mod_cast (mul_comm k.factorial ((k + l).descFactorial l) ▸ hnat)
    have hfac_kl : ((k + l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfac_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hderiv : iteratedDeriv (k + l) (Real.prabhakar μ ν γ) (-x) =
        (ascPochhammer ℝ l).eval γ *
          iteratedDeriv k (Real.prabhakar μ (ν + l * μ) (γ + l)) (-x) := by
      rw [add_comm k l]
      exact iteratedDeriv_add_prabhakar hμ ν γ (-x) l k
    have h1 : ((k + l).descFactorial l : ℝ) / ((k + l).factorial : ℝ) = (k.factorial : ℝ)⁻¹ := by
      field_simp [hfac_kl, hfac_k]
      linarith
    rw [hderiv, zero_sub, neg_neg, pow_add]
    calc
      ((k + l).descFactorial l : ℝ) *
          (x ^ k * x ^ l / ((k + l).factorial : ℝ) *
            ((ascPochhammer ℝ l).eval γ *
              iteratedDeriv k (Real.prabhakar μ (ν + l * μ) (γ + l)) (-x)))
          = ((k + l).descFactorial l : ℝ) / ((k + l).factorial : ℝ) *
              ((ascPochhammer ℝ l).eval γ * x ^ l *
                (x ^ k *
                  iteratedDeriv k (Real.prabhakar μ (ν + l * μ) (γ + l)) (-x))) := by
            ring
      _ = (ascPochhammer ℝ l).eval γ * x ^ l *
            (x ^ k / (k.factorial : ℝ) *
              iteratedDeriv k (Real.prabhakar μ (ν + l * μ) (γ + l)) (-x)) := by
            rw [h1]
            ring
  have hvanish : ∑ i ∈ Finset.range l, f i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    dsimp only [f]
    rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul]
  rw [← hasSum_nat_add_iff' l, hvanish, sub_zero]
  exact hshift

/-- Dobiński-type infinite-series representation of the fractional generalized Bell polynomial:
$B_{\mu,\nu}^\gamma(x, m) = \Gamma(\nu) \sum_{n=0}^\infty n^m \frac{x^n}{n!}
\frac{\mathrm{d}^n}{\mathrm{d}z^n} E_{\mu,\nu}^\gamma(z)\big|_{z=-x}$. -/
theorem hasSum_frGenBellPoly_eval {μ : ℝ} (hμ : 0 < μ) (ν γ x : ℝ) (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (n : ℝ) ^ m *
          (Real.Gamma ν *
            (x ^ n / (n.factorial : ℝ) * iteratedDeriv n (Real.prabhakar μ ν γ) (-x))))
      ((frGenBellPoly μ ν γ m).eval x) := by
  have hterm : ∀ l ∈ Finset.range (m + 1),
      HasSum
        (fun n : ℕ ↦
          Real.Gamma ν * (Nat.stirlingSecond m l : ℝ) *
            ((n.descFactorial l : ℝ) *
              (x ^ n / (n.factorial : ℝ) * iteratedDeriv n (Real.prabhakar μ ν γ) (-x))))
        (frGenStirlingSecond μ ν γ m l * x ^ l) := by
    intro l _
    have hs := (hasSum_descFactorial_mul_taylor_prabhakar hμ ν γ x l).mul_left
      (Real.Gamma ν * (Nat.stirlingSecond m l : ℝ))
    have hr :
        Real.Gamma ν * (Nat.stirlingSecond m l : ℝ) *
            ((ascPochhammer ℝ l).eval γ / Real.Gamma (μ * l + ν) * x ^ l) =
          frGenStirlingSecond μ ν γ m l * x ^ l := by
      rw [frGenStirlingSecond_def]
      ring
    rw [← hr]
    exact hs
  have hsum := hasSum_sum hterm
  have hrhs : ∑ l ∈ Finset.range (m + 1), frGenStirlingSecond μ ν γ m l * x ^ l =
      (frGenBellPoly μ ν γ m).eval x := by
    rw [frGenBellPoly_def, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp
  rw [hrhs] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hpow : (n : ℝ) ^ m =
      ∑ l ∈ Finset.range (m + 1), (Nat.stirlingSecond m l : ℝ) * (n.descFactorial l : ℝ) := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n m
  calc
    (n : ℝ) ^ m *
        (Real.Gamma ν *
          (x ^ n / (n.factorial : ℝ) * iteratedDeriv n (Real.prabhakar μ ν γ) (-x)))
        = (∑ l ∈ Finset.range (m + 1),
            (Nat.stirlingSecond m l : ℝ) * (n.descFactorial l : ℝ)) *
          (Real.Gamma ν *
            (x ^ n / (n.factorial : ℝ) * iteratedDeriv n (Real.prabhakar μ ν γ) (-x))) := by
          rw [hpow]
    _ = ∑ l ∈ Finset.range (m + 1),
          Real.Gamma ν * (Nat.stirlingSecond m l : ℝ) *
            ((n.descFactorial l : ℝ) *
              (x ^ n / (n.factorial : ℝ) * iteratedDeriv n (Real.prabhakar μ ν γ) (-x))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring

/-- Double-series Dobiński representation of the fractional generalized Bell polynomial:
$B_{\mu,\nu}^\gamma(x, m) = \Gamma(\nu) \sum_{n=0}^\infty (\gamma)_n n^m \frac{x^n}{n!}
\sum_{k=0}^\infty \frac{(\gamma + n)_k}{k!\,\Gamma(\mu(n + k) + \nu)} (-x)^k$. -/
theorem hasSum_frGenBellPoly_double {μ : ℝ} (hμ : 0 < μ) (ν γ x : ℝ) (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        Real.Gamma ν * (ascPochhammer ℝ n).eval γ * (n : ℝ) ^ m * (x ^ n / (n.factorial : ℝ)) *
          ∑' k : ℕ,
            (ascPochhammer ℝ k).eval (γ + n) /
              ((k.factorial : ℝ) * Real.Gamma (μ * (n + k) + ν)) * (-x) ^ k)
      ((frGenBellPoly μ ν γ m).eval x) := by
  refine (hasSum_frGenBellPoly_eval hμ ν γ x m).congr_fun fun n ↦ ?_
  have hprab := (Real.hasSum_prabhakar hμ (ν + n * μ) (γ + n) (-x)).tsum_eq
  rw [Real.iteratedDeriv_prabhakar hμ, ← hprab]
  have htsum :
      (∑' k : ℕ,
        (ascPochhammer ℝ k).eval (γ + n) /
          ((k.factorial : ℝ) * Real.Gamma (μ * k + (ν + n * μ))) * (-x) ^ k) =
      ∑' k : ℕ,
        (ascPochhammer ℝ k).eval (γ + n) /
          ((k.factorial : ℝ) * Real.Gamma (μ * (n + k) + ν)) * (-x) ^ k := by
    refine tsum_congr fun k ↦ ?_
    rw [show μ * (k : ℝ) + (ν + (n : ℝ) * μ) = μ * ((n : ℝ) + (k : ℝ)) + ν by ring]
  rw [htsum]
  ring

/-- Repaired Dobiński-type infinite-series representation of the fractional generalized Bell number
at $x = 1$:
$B_{\mu,\nu}^\gamma(m) = \Gamma(\nu) \sum_{n=0}^\infty \frac{n^m}{n!}
\frac{\mathrm{d}^n}{\mathrm{d}z^n} E_{\mu,\nu}^\gamma(z)\big|_{z=-1}$. -/
theorem hasSum_frGenBellNumber {μ : ℝ} (hμ : 0 < μ) (ν γ : ℝ) (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (n : ℝ) ^ m *
          (Real.Gamma ν *
            ((n.factorial : ℝ)⁻¹ * iteratedDeriv n (Real.prabhakar μ ν γ) (-1))))
      (frGenBellNumber μ ν γ m) := by
  simpa only [frGenBellNumber_def, one_pow, one_div] using hasSum_frGenBellPoly_eval hμ ν γ 1 m

/-- Double-series Dobiński representation of the fractional generalized Bell number at $x = 1$:
$B_{\mu,\nu}^\gamma(m) = \Gamma(\nu) \sum_{n=0}^\infty (\gamma)_n \frac{n^m}{n!}
\sum_{k=0}^\infty \frac{(-1)^k (\gamma + n)_k}{k!\,\Gamma(\mu(n + k) + \nu)}$. -/
theorem hasSum_frGenBellNumber_double {μ : ℝ} (hμ : 0 < μ) (ν γ : ℝ) (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        Real.Gamma ν * (ascPochhammer ℝ n).eval γ * ((n : ℝ) ^ m / (n.factorial : ℝ)) *
          ∑' k : ℕ,
            (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (γ + n) /
              ((k.factorial : ℝ) * Real.Gamma (μ * (n + k) + ν)))
      (frGenBellNumber μ ν γ m) := by
  rw [frGenBellNumber_def]
  refine (hasSum_frGenBellPoly_double hμ ν γ 1 m).congr_fun fun n ↦ ?_
  simp only [one_pow, one_div]
  have htsum :
      (∑' k : ℕ,
        (ascPochhammer ℝ k).eval (γ + n) /
          ((k.factorial : ℝ) * Real.Gamma (μ * (n + k) + ν)) * (-1 : ℝ) ^ k) =
      ∑' k : ℕ,
        (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (γ + n) /
          ((k.factorial : ℝ) * Real.Gamma (μ * (n + k) + ν)) :=
    tsum_congr fun k ↦ by ring
  rw [htsum]
  ring

/-- Fractional Bell polynomial Dobiński representation at $\nu = \gamma = 1$:
$B_{\mu,1}^1(x, m) = \sum_{n=0}^\infty n^m \frac{x^n}{n!} E_\mu^{(n)}(-x)$. -/
theorem hasSum_frBellPoly_eval {μ : ℝ} (hμ : 0 < μ) (x : ℝ) (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (n : ℝ) ^ m * (x ^ n / (n.factorial : ℝ) * iteratedDeriv n (Real.mittagLefflerOne μ) (-x)))
      ((frGenBellPoly μ 1 1 m).eval x) := by
  have hfun : Real.prabhakar μ 1 1 = Real.mittagLefflerOne μ :=
    funext fun z ↦ by rw [Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]
  simpa only [Real.Gamma_one, one_mul, hfun] using hasSum_frGenBellPoly_eval hμ 1 1 x m

/-- Fractional Bell number Dobiński representation at $\nu = \gamma = 1$:
$B_{\mu,1}^1(m) = \sum_{n=0}^\infty \frac{n^m}{n!} E_\mu^{(n)}(-1)$. -/
theorem hasSum_frBellNumber {μ : ℝ} (hμ : 0 < μ) (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (n : ℝ) ^ m / (n.factorial : ℝ) * iteratedDeriv n (Real.mittagLefflerOne μ) (-1))
      (frGenBellNumber μ 1 1 m) := by
  rw [frGenBellNumber_def]
  refine (hasSum_frBellPoly_eval hμ 1 m).congr_fun fun n ↦ ?_
  rw [one_pow]
  ring

private lemma iteratedDeriv_exp_apply (n : ℕ) (z : ℝ) :
    iteratedDeriv n Real.exp z = Real.exp z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hfun : deriv Real.exp = Real.exp := funext fun t ↦ Real.hasDerivAt_exp t |>.deriv
    rw [hfun, ih]

/-- Classical Bell polynomial Dobiński representation at $\mu = \nu = \gamma = 1$:
$B_{1,1}^1(x, m) = \mathrm{e}^{-x} \sum_{n=0}^\infty n^m \frac{x^n}{n!}$. -/
theorem hasSum_classicalBellPoly_eval (x : ℝ) (m : ℕ) :
    HasSum
      (fun n : ℕ ↦ Real.exp (-x) * ((n : ℝ) ^ m * x ^ n / (n.factorial : ℝ)))
      ((frGenBellPoly 1 1 1 m).eval x) := by
  have hfun : Real.prabhakar 1 1 1 = Real.exp :=
    funext fun z ↦ by rw [Real.prabhakar_one_gamma, Real.mittagLeffler_one_one]
  refine (hasSum_frGenBellPoly_eval zero_lt_one 1 1 x m).congr_fun fun n ↦ ?_
  rw [hfun, iteratedDeriv_exp_apply, Real.Gamma_one, one_mul]
  ring

/-- Classical Dobiński formula for the standard Bell numbers:
$\sum_{n=0}^\infty \frac{n^m}{n!} = \mathrm{e}\, B_m$. -/
theorem hasSum_dobinski (m : ℕ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ m / (n.factorial : ℝ)) (Real.exp 1 * (Nat.bell m : ℝ)) := by
  have h1 := (hasSum_classicalBellPoly_eval 1 m).mul_left (Real.exp 1)
  rw [show (frGenBellPoly 1 1 1 m).eval 1 = frGenBellNumber 1 1 1 m from rfl,
    frGenBellNumber_one_one_one] at h1
  refine h1.congr_fun fun n ↦ ?_
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    (n : ℝ) ^ m / (n.factorial : ℝ)
        = (Real.exp 1 * Real.exp (-1)) * ((n : ℝ) ^ m / (n.factorial : ℝ)) := by
          rw [hexp, one_mul]
    _ = Real.exp 1 * (Real.exp (-1) * ((n : ℝ) ^ m * (1 : ℝ) ^ n / (n.factorial : ℝ))) := by
          rw [one_pow, mul_one]
          ring

/-! ### Exponential Generating Functions and Derivative Recovery -/

/-- Exponential generating function of the fractional generalized Bell polynomials:
$F_{\mu,\nu}^\gamma(s, x) = \Gamma(\nu) E_{\mu,\nu}^\gamma(x(\mathrm{e}^s - 1))$. -/
noncomputable def frGenBellEGF (μ ν γ s x : ℝ) : ℝ :=
  Real.Gamma ν * Real.prabhakar μ ν γ (x * (Real.exp s - 1))

/-- Definitional unfolding of `frGenBellEGF`. -/
theorem frGenBellEGF_def (μ ν γ s x : ℝ) :
    frGenBellEGF μ ν γ s x = Real.Gamma ν * Real.prabhakar μ ν γ (x * (Real.exp s - 1)) :=
  rfl

/-- Evaluation at $s = 0$: $F_{\mu,\nu}^\gamma(0, x) = 1$ when $\Gamma(\nu) \ne 0$. -/
theorem frGenBellEGF_zero_left {μ ν γ : ℝ} (hν : Real.Gamma ν ≠ 0) (x : ℝ) :
    frGenBellEGF μ ν γ 0 x = 1 := by
  rw [frGenBellEGF_def, Real.exp_zero, sub_self, mul_zero, Real.prabhakar_zero,
    mul_inv_cancel₀ hν]

/-- Classical specialization $F_{1,1}^1(s, x) = \exp(x(\mathrm{e}^s - 1))$. -/
@[simp]
theorem frGenBellEGF_one_one_one (s x : ℝ) :
    frGenBellEGF 1 1 1 s x = Real.exp (x * (Real.exp s - 1)) := by
  rw [frGenBellEGF_def, Real.Gamma_one, one_mul, Real.prabhakar_one_gamma,
    Real.mittagLeffler_one_one]

/-- Exponential generating function of the fractional generalized Bell numbers:
$\mathcal{F}_{\mu,\nu}^\gamma(s) = F_{\mu,\nu}^\gamma(s, 1) =
\Gamma(\nu) E_{\mu,\nu}^\gamma(\mathrm{e}^s - 1)$. -/
noncomputable def frGenBellNumberEGF (μ ν γ s : ℝ) : ℝ :=
  frGenBellEGF μ ν γ s 1

/-- Definitional unfolding of `frGenBellNumberEGF`. -/
theorem frGenBellNumberEGF_def (μ ν γ s : ℝ) :
    frGenBellNumberEGF μ ν γ s = frGenBellEGF μ ν γ s 1 :=
  rfl

/-- Explicit Prabhakar form $\mathcal{F}_{\mu,\nu}^\gamma(s) =
\Gamma(\nu) E_{\mu,\nu}^\gamma(\mathrm{e}^s - 1)$. -/
theorem frGenBellNumberEGF_eq (μ ν γ s : ℝ) :
    frGenBellNumberEGF μ ν γ s = Real.Gamma ν * Real.prabhakar μ ν γ (Real.exp s - 1) := by
  rw [frGenBellNumberEGF_def, frGenBellEGF_def, one_mul]

/-- Classical specialization $\mathcal{F}_{1,1}^1(s) = \exp(\mathrm{e}^s - 1)$. -/
@[simp]
theorem frGenBellNumberEGF_one_one_one (s : ℝ) :
    frGenBellNumberEGF 1 1 1 s = Real.exp (Real.exp s - 1) := by
  rw [frGenBellNumberEGF_def, frGenBellEGF_one_one_one, one_mul]

/-- Exponential generating function of a fixed column $l \in \mathbb{N}$ of the fractional
generalized Stirling numbers of the second kind:
$\mathcal{G}_{\mu,\nu}^\gamma(s, l) =
\Gamma(\nu) \frac{(\gamma)_l (\mathrm{e}^s - 1)^l}{l!\,\Gamma(\mu l + \nu)}$. -/
noncomputable def frGenStirlingGenFun (μ ν γ s : ℝ) (l : ℕ) : ℝ :=
  Real.Gamma ν *
    ((ascPochhammer ℝ l).eval γ * (Real.exp s - 1) ^ l /
      ((l.factorial : ℝ) * Real.Gamma (μ * l + ν)))

/-- Definitional unfolding of `frGenStirlingGenFun`. -/
theorem frGenStirlingGenFun_def (μ ν γ s : ℝ) (l : ℕ) :
    frGenStirlingGenFun μ ν γ s l =
      Real.Gamma ν *
        ((ascPochhammer ℝ l).eval γ * (Real.exp s - 1) ^ l /
          ((l.factorial : ℝ) * Real.Gamma (μ * l + ν))) :=
  rfl

/-- Classical specialization $\mathcal{G}_{1,1}^1(s, l) = \frac{(\mathrm{e}^s - 1)^l}{l!}$. -/
@[simp]
theorem frGenStirlingGenFun_one_one_one (s : ℝ) (l : ℕ) :
    frGenStirlingGenFun 1 1 1 s l = (Real.exp s - 1) ^ l / (l.factorial : ℝ) := by
  rw [frGenStirlingGenFun_def, Real.Gamma_one, one_mul, one_mul, ascPochhammer_eval_one,
    Real.Gamma_nat_eq_factorial]
  have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  field_simp [hfac]

/-- Column exponential generating series of the fractional generalized Stirling numbers of the
second kind:
$\sum_{m=0}^\infty S_{\mu,\nu}^\gamma(m, l) \frac{s^m}{m!} =
\mathcal{G}_{\mu,\nu}^\gamma(s, l)$. -/
theorem hasSum_frGenStirlingSecond_egf (μ ν γ s : ℝ) (l : ℕ) :
    HasSum
      (fun m : ℕ ↦ frGenStirlingSecond μ ν γ m l * s ^ m / (m.factorial : ℝ))
      (frGenStirlingGenFun μ ν γ s l) := by
  have hst := (Real.hasSum_stirlingSecond_div_factorial l s).mul_left
    (Real.Gamma ν * ((ascPochhammer ℝ l).eval γ / Real.Gamma (μ * l + ν)))
  have hlim :
      Real.Gamma ν * ((ascPochhammer ℝ l).eval γ / Real.Gamma (μ * l + ν)) *
          ((Real.exp s - 1) ^ l / (l.factorial : ℝ)) =
        frGenStirlingGenFun μ ν γ s l := by
    rw [frGenStirlingGenFun_def]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [← hlim]
  refine hst.congr_fun fun m ↦ ?_
  rw [frGenStirlingSecond_def]
  ring

/-- Shifted column exponential generating series starting at $m = l$:
$\sum_{k=0}^\infty S_{\mu,\nu}^\gamma(l + k, l) \frac{s^{l+k}}{(l+k)!} =
\mathcal{G}_{\mu,\nu}^\gamma(s, l)$. -/
theorem hasSum_frGenStirlingSecond_egf_shifted (μ ν γ s : ℝ) (l : ℕ) :
    HasSum
      (fun k : ℕ ↦
        frGenStirlingSecond μ ν γ (l + k) l * s ^ (l + k) / ((l + k).factorial : ℝ))
      (frGenStirlingGenFun μ ν γ s l) := by
  have hsum := hasSum_frGenStirlingSecond_egf μ ν γ s l
  have hvanish :
      ∑ m ∈ Finset.range l, frGenStirlingSecond μ ν γ m l * s ^ m / (m.factorial : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [frGenStirlingSecond_eq_zero_of_lt μ ν γ (Finset.mem_range.mp hm), zero_mul, zero_div]
  rw [← hasSum_nat_add_iff' l, hvanish, sub_zero] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [add_comm l k]

/-- Shifted `tsum` form $\sum_{k=0}^\infty S_{\mu,\nu}^\gamma(l + k, l) \frac{s^{l+k}}{(l+k)!} =
\mathcal{G}_{\mu,\nu}^\gamma(s, l)$. -/
theorem tsum_frGenStirlingSecond_egf_shifted (μ ν γ s : ℝ) (l : ℕ) :
    ∑' k : ℕ, frGenStirlingSecond μ ν γ (l + k) l * s ^ (l + k) / ((l + k).factorial : ℝ) =
      frGenStirlingGenFun μ ν γ s l :=
  (hasSum_frGenStirlingSecond_egf_shifted μ ν γ s l).tsum_eq

private lemma iteratedDeriv_zero_eq_of_hasSum_div_factorial {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hf : ∀ s : ℝ, HasSum (fun m : ℕ ↦ c m * s ^ m / (m.factorial : ℝ)) (f s)) (m : ℕ) :
    iteratedDeriv m f 0 = c m := by
  let a : ℕ → ℝ := fun n ↦ c n / (n.factorial : ℝ)
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ a
  have hsum_a : ∀ s : ℝ, HasSum (fun n : ℕ ↦ a n * s ^ n) (f s) := by
    intro s
    refine (hf s).congr_fun fun n ↦ ?_
    dsimp only [a]
    ring
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ p.le_radius_of_tendsto (l := 0) ?_
    have htend : Tendsto (fun n : ℕ ↦ ‖a n * (r : ℝ) ^ n‖) atTop (𝓝 0) :=
      (hsum_a (r : ℝ)).summable.tendsto_atTop_zero.norm.trans_eq (by simp)
    refine htend.congr fun n ↦ ?_
    dsimp only [p]
    simp only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Real.norm_eq_abs,
      abs_of_nonneg (NNReal.coe_nonneg r)]
  have hp : HasFPowerSeriesOnBall f p 0 ⊤ :=
    { r_le := hrad.symm.le
      r_pos := by simp
      hasSum := fun {y} _ ↦ by
        rw [zero_add]
        refine (hsum_a y).congr_fun fun n ↦ ?_
        dsimp only [p]
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] }
  have hsmul := hp.factorial_smul (1 : ℝ) m
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hsmul]
  dsimp only [p, a]
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul]
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hfac]

/-- Recovery of the fractional generalized Stirling numbers by repeated differentiation of
$\mathcal{G}_{\mu,\nu}^\gamma(s, l)$ at $s = 0$:
$S_{\mu,\nu}^\gamma(m, l) = \frac{\partial^m}{\partial s^m}\mathcal{G}_{\mu,\nu}^\gamma(s, l)
\big|_{s=0} = \Gamma(\nu)\frac{(\gamma)_l}{l!\,\Gamma(\mu l + \nu)}
\frac{\partial^m}{\partial s^m}(\mathrm{e}^s - 1)^l\big|_{s=0}$. -/
theorem iteratedDeriv_frGenStirlingGenFun_zero (μ ν γ : ℝ) (m l : ℕ) :
    frGenStirlingSecond μ ν γ m l =
      iteratedDeriv m (fun s ↦ frGenStirlingGenFun μ ν γ s l) 0 :=
  (iteratedDeriv_zero_eq_of_hasSum_div_factorial
    (fun s ↦ hasSum_frGenStirlingSecond_egf μ ν γ s l) m).symm

/-- Alternate form of derivative recovery for $S_{\mu,\nu}^\gamma(m, l)$ via
$(\mathrm{e}^s - 1)^l$. -/
theorem frGenStirlingSecond_eq_mul_iteratedDeriv_exp_sub_one (μ ν γ : ℝ) (m l : ℕ) :
    frGenStirlingSecond μ ν γ m l =
      Real.Gamma ν * ((ascPochhammer ℝ l).eval γ / ((l.factorial : ℝ) * Real.Gamma (μ * l + ν))) *
        iteratedDeriv m (fun s : ℝ ↦ (Real.exp s - 1) ^ l) 0 := by
  have hfun : (fun s ↦ frGenStirlingGenFun μ ν γ s l) =
      fun s ↦ Real.Gamma ν *
        ((ascPochhammer ℝ l).eval γ / ((l.factorial : ℝ) * Real.Gamma (μ * l + ν))) *
          (Real.exp s - 1) ^ l := by
    ext s
    rw [frGenStirlingGenFun_def]
    ring
  rw [iteratedDeriv_frGenStirlingGenFun_zero μ ν γ m l, hfun, iteratedDeriv_const_mul_field]

/-- Expansion of the bivariate generating function $F_{\mu,\nu}^\gamma(s, t)$ in powers of $t$:
$\sum_{l=0}^\infty \mathcal{G}_{\mu,\nu}^\gamma(s, l) t^l = F_{\mu,\nu}^\gamma(s, t)$. -/
theorem hasSum_frGenStirlingGenFun_mul_pow {μ : ℝ} (hμ : 0 < μ) (ν γ s t : ℝ) :
    HasSum (fun l : ℕ ↦ frGenStirlingGenFun μ ν γ s l * t ^ l) (frGenBellEGF μ ν γ s t) := by
  have hprab := (Real.hasSum_prabhakar hμ ν γ (t * (Real.exp s - 1))).mul_left (Real.Gamma ν)
  refine hprab.congr_fun fun l ↦ ?_
  rw [frGenStirlingGenFun_def, mul_pow]
  ring

/-- Exponential generating series of the fractional generalized Bell polynomials:
$\sum_{m=0}^\infty B_{\mu,\nu}^\gamma(x, m) \frac{s^m}{m!} = F_{\mu,\nu}^\gamma(s, x)$ for all
$s, x \in \mathbb{R}$. -/
theorem hasSum_frGenBellPoly_egf {μ : ℝ} (hμ : 0 < μ) (ν γ s x : ℝ) :
    HasSum
      (fun m : ℕ ↦ (frGenBellPoly μ ν γ m).eval x * s ^ m / (m.factorial : ℝ))
      (frGenBellEGF μ ν γ s x) := by
  let F : ℕ × ℕ → ℝ := fun p ↦
    frGenStirlingSecond μ ν γ p.1 p.2 * x ^ p.2 * s ^ p.1 / (p.1.factorial : ℝ)
  have hcol_hasSum : ∀ l : ℕ,
      HasSum (fun m : ℕ ↦ |F (m, l)|)
        (|Real.Gamma ν * ((ascPochhammer ℝ l).eval γ / Real.Gamma (μ * l + ν))| * |x| ^ l *
          ((Real.exp |s| - 1) ^ l / (l.factorial : ℝ))) := by
    intro l
    have hst := (Real.hasSum_stirlingSecond_div_factorial l |s|).mul_left
      (|Real.Gamma ν * ((ascPochhammer ℝ l).eval γ / Real.Gamma (μ * l + ν))| * |x| ^ l)
    refine hst.congr_fun fun m ↦ ?_
    dsimp only [F]
    simp only [frGenStirlingSecond_def, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    ring
  have hcol_abs : ∀ l : ℕ, Summable (fun m : ℕ ↦ |F (m, l)|) := fun l ↦
    (hcol_hasSum l).summable
  have hcol_tsum : ∀ l : ℕ, ∑' m : ℕ, |F (m, l)| =
      |Real.Gamma ν| *
        |(ascPochhammer ℝ l).eval γ / ((l.factorial : ℝ) * Real.Gamma (μ * l + ν)) *
          (|x| * (Real.exp |s| - 1)) ^ l| := by
    intro l
    rw [(hcol_hasSum l).tsum_eq]
    have hexp_nn : 0 ≤ Real.exp |s| - 1 := sub_nonneg.mpr (Real.one_le_exp (abs_nonneg s))
    rw [mul_pow (|x|) (Real.exp |s| - 1) l]
    simp only [abs_div, abs_mul, abs_pow, Nat.abs_cast, abs_abs, abs_of_nonneg hexp_nn]
    ring
  have houter : Summable (fun l : ℕ ↦ ∑' m : ℕ, |F (m, l)|) := by
    simp_rw [hcol_tsum]
    have hpr := (Real.summable_norm_prabhakar_term hμ ν γ (|x| * (Real.exp |s| - 1))).mul_left
      |Real.Gamma ν|
    simpa only [Real.norm_eq_abs] using hpr
  have hswap_abs : Summable (fun q : ℕ × ℕ ↦ |F (q.2, q.1)|) :=
    (summable_prod_of_nonneg (fun q ↦ abs_nonneg _)).mpr ⟨hcol_abs, houter⟩
  have hF_abs : Summable (fun p : ℕ × ℕ ↦ ‖F p‖) := by
    simpa only [Real.norm_eq_abs] using
      ((Equiv.prodComm ℕ ℕ).summable_iff (f := fun p : ℕ × ℕ ↦ |F p|)).mp hswap_abs
  have hF : Summable F := hF_abs.of_norm
  have hrow : ∀ m : ℕ, ∑' l : ℕ, F (m, l) =
      (frGenBellPoly μ ν γ m).eval x * s ^ m / (m.factorial : ℝ) := by
    intro m
    rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · rw [frGenBellPoly_def, Polynomial.eval_finsetSum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      dsimp only [F]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    · intro l hl
      have hml : m < l := by
        simp only [Finset.mem_range, not_lt] at hl
        omega
      dsimp only [F]
      rw [frGenStirlingSecond_eq_zero_of_lt μ ν γ hml, zero_mul, zero_mul, zero_div]
  have hcol : ∀ l : ℕ, ∑' m : ℕ, F (m, l) = frGenStirlingGenFun μ ν γ s l * x ^ l := by
    intro l
    have hs := (hasSum_frGenStirlingSecond_egf μ ν γ s l).mul_right (x ^ l)
    refine (hs.congr_fun fun m ↦ ?_).tsum_eq
    dsimp only [F]
    ring
  have hcomm := hF.tsum_comm (f := fun m l ↦ F (m, l))
  have hs_left : Summable (fun m : ℕ ↦ ∑' l : ℕ, F (m, l)) := hF.prod
  have hsum_left : HasSum (fun m : ℕ ↦ ∑' l : ℕ, F (m, l)) (∑' l : ℕ, ∑' m : ℕ, F (m, l)) := by
    rw [hcomm]
    exact hs_left.hasSum
  have hrhs_eq : ∑' l : ℕ, ∑' m : ℕ, F (m, l) = frGenBellEGF μ ν γ s x := by
    simp_rw [hcol]
    exact (hasSum_frGenStirlingGenFun_mul_pow hμ ν γ s x).tsum_eq
  rw [hrhs_eq] at hsum_left
  exact hsum_left.congr_fun (fun m ↦ (hrow m).symm)

/-- Derivative recovery of the fractional generalized Bell polynomials from $F_{\mu,\nu}^\gamma$:
$B_{\mu,\nu}^\gamma(x, m) = \frac{\partial^m}{\partial s^m} F_{\mu,\nu}^\gamma(s, x)\big|_{s=0}$. -/
theorem iteratedDeriv_frGenBellEGF_zero {μ : ℝ} (hμ : 0 < μ) (ν γ x : ℝ) (m : ℕ) :
    (frGenBellPoly μ ν γ m).eval x = iteratedDeriv m (fun s ↦ frGenBellEGF μ ν γ s x) 0 :=
  (iteratedDeriv_zero_eq_of_hasSum_div_factorial
    (fun s ↦ hasSum_frGenBellPoly_egf hμ ν γ s x) m).symm

/-- Exponential generating series of the fractional generalized Bell numbers:
$\sum_{m=0}^\infty B_{\mu,\nu}^\gamma(m) \frac{s^m}{m!} = \mathcal{F}_{\mu,\nu}^\gamma(s)$. -/
theorem hasSum_frGenBellNumber_egf {μ : ℝ} (hμ : 0 < μ) (ν γ s : ℝ) :
    HasSum
      (fun m : ℕ ↦ frGenBellNumber μ ν γ m * s ^ m / (m.factorial : ℝ))
      (frGenBellNumberEGF μ ν γ s) := by
  simpa only [frGenBellNumber_def, frGenBellNumberEGF_def] using
    hasSum_frGenBellPoly_egf hμ ν γ s 1

/-- Derivative recovery of the fractional generalized Bell numbers from
$\mathcal{F}_{\mu,\nu}^\gamma$:
$B_{\mu,\nu}^\gamma(m) = \frac{\partial^m}{\partial s^m}\mathcal{F}_{\mu,\nu}^\gamma(s)\big|_{s=0}$.
-/
theorem iteratedDeriv_frGenBellNumberEGF_zero {μ : ℝ} (hμ : 0 < μ) (ν γ : ℝ) (m : ℕ) :
    frGenBellNumber μ ν γ m = iteratedDeriv m (frGenBellNumberEGF μ ν γ) 0 := by
  have hfun : frGenBellNumberEGF μ ν γ = fun s ↦ frGenBellEGF μ ν γ s 1 :=
    funext (frGenBellNumberEGF_def μ ν γ)
  rw [frGenBellNumber_def, hfun, iteratedDeriv_frGenBellEGF_zero hμ ν γ 1 m]

/-- Bivariate row-sum generating series of the fractional generalized Stirling numbers of the
second kind:
$\sum_{m=0}^\infty \left(\sum_{l=0}^m S_{\mu,\nu}^\gamma(m, l) t^l\right) \frac{s^m}{m!} =
F_{\mu,\nu}^\gamma(s, t)$. -/
theorem hasSum_frGenBellEGF_bivariate {μ : ℝ} (hμ : 0 < μ) (ν γ s t : ℝ) :
    HasSum
      (fun m : ℕ ↦
        ∑ l ∈ Finset.range (m + 1),
          frGenStirlingSecond μ ν γ m l * s ^ m * t ^ l / (m.factorial : ℝ))
      (frGenBellEGF μ ν γ s t) := by
  refine (hasSum_frGenBellPoly_egf hμ ν γ s t).congr_fun fun m ↦ ?_
  rw [frGenBellPoly_def, Polynomial.eval_finsetSum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- Shifted column-by-column bivariate generating series for $F_{\mu,\nu}^\gamma(s, t)$:
$\sum_{l=0}^\infty \left(\sum_{k=0}^\infty S_{\mu,\nu}^\gamma(l + k, l)
\frac{s^{l+k}}{(l+k)!}\right) t^l = F_{\mu,\nu}^\gamma(s, t)$. -/
theorem hasSum_frGenBellEGF_bivariate_shifted {μ : ℝ} (hμ : 0 < μ) (ν γ s t : ℝ) :
    HasSum
      (fun l : ℕ ↦
        (∑' k : ℕ,
          frGenStirlingSecond μ ν γ (l + k) l * s ^ (l + k) / ((l + k).factorial : ℝ)) * t ^ l)
      (frGenBellEGF μ ν γ s t) := by
  refine (hasSum_frGenStirlingGenFun_mul_pow hμ ν γ s t).congr_fun fun l ↦ ?_
  rw [tsum_frGenStirlingSecond_egf_shifted]

/-- Mixed partial derivative recovery of the fractional generalized Stirling numbers from the
bivariate generating function $F_{\mu,\nu}^\gamma(s, t)$:
$\frac{1}{l!} \frac{\partial^m}{\partial s^m}\left(\frac{\partial^l}{\partial t^l}
F_{\mu,\nu}^\gamma(s, t)\big|_{t=0}\right)\Big|_{s=0} = S_{\mu,\nu}^\gamma(m, l)$. -/
theorem iteratedDeriv_bivariate_frGenBellEGF_zero {μ : ℝ} (hμ : 0 < μ) (ν γ : ℝ) (m l : ℕ) :
    (l.factorial : ℝ)⁻¹ *
        iteratedDeriv m (fun s ↦ iteratedDeriv l (fun t ↦ frGenBellEGF μ ν γ s t) 0) 0 =
      frGenStirlingSecond μ ν γ m l := by
  have hinner : ∀ s : ℝ,
      iteratedDeriv l (fun t ↦ frGenBellEGF μ ν γ s t) 0 =
        (l.factorial : ℝ) * frGenStirlingGenFun μ ν γ s l := by
    intro s
    refine iteratedDeriv_zero_eq_of_hasSum_div_factorial
      (f := fun t ↦ frGenBellEGF μ ν γ s t)
      (c := fun k ↦ (k.factorial : ℝ) * frGenStirlingGenFun μ ν γ s k) (fun t ↦ ?_) l
    refine (hasSum_frGenStirlingGenFun_mul_pow hμ ν γ s t).congr_fun fun k ↦ ?_
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfac]
  simp_rw [hinner, iteratedDeriv_const_mul_field]
  rw [← iteratedDeriv_frGenStirlingGenFun_zero μ ν γ m l]
  have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  field_simp [hfac]

/-- Classical column exponential generating series for standard Stirling numbers of the second
kind: $\sum_{k=0}^\infty \genfrac{\{}{\}}{0pt}{}{l + k}{l} \frac{s^{l+k}}{(l+k)!} =
\frac{(\mathrm{e}^s - 1)^l}{l!}$. -/
theorem hasSum_stirlingSecond_egf_shifted (s : ℝ) (l : ℕ) :
    HasSum
      (fun k : ℕ ↦ (Nat.stirlingSecond (l + k) l : ℝ) * s ^ (l + k) / ((l + k).factorial : ℝ))
      ((Real.exp s - 1) ^ l / (l.factorial : ℝ)) := by
  simpa only [frGenStirlingSecond_one_one_one, frGenStirlingGenFun_one_one_one] using
    hasSum_frGenStirlingSecond_egf_shifted 1 1 1 s l

/-- Classical bivariate exponential generating series for Stirling numbers of the second kind:
$\sum_{m=0}^\infty \sum_{l=0}^m \genfrac{\{}{\}}{0pt}{}{m}{l} \frac{s^m t^l}{m!} =
\exp(t(\mathrm{e}^s - 1))$. -/
theorem hasSum_classicalBellEGF (s t : ℝ) :
    HasSum
      (fun m : ℕ ↦
        ∑ l ∈ Finset.range (m + 1),
          (Nat.stirlingSecond m l : ℝ) * s ^ m * t ^ l / (m.factorial : ℝ))
      (Real.exp (t * (Real.exp s - 1))) := by
  simpa only [frGenStirlingSecond_one_one_one, frGenBellEGF_one_one_one] using
    hasSum_frGenBellEGF_bivariate zero_lt_one 1 1 s t

/-- Classical exponential generating series for standard Bell numbers:
$\sum_{m=0}^\infty B_m \frac{s^m}{m!} = \exp(\mathrm{e}^s - 1)$. -/
theorem hasSum_classicalBellNumberEGF (s : ℝ) :
    HasSum (fun m : ℕ ↦ (Nat.bell m : ℝ) * s ^ m / (m.factorial : ℝ))
      (Real.exp (Real.exp s - 1)) := by
  simpa only [frGenBellNumber_one_one_one, frGenBellNumberEGF_one_one_one] using
    hasSum_frGenBellNumber_egf zero_lt_one 1 1 s

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Concrete intended-domain witness at $\mu = \tfrac{1}{2}$, $\nu = 2$, $\gamma = 3$ (satisfying
$0 < \mu \le 1$, $\gamma > 0$, $\nu \ge \mu \gamma$): evaluates $S_{1/2, 2}^3$,
$B_{1/2, 2}^3(X, 2)$, and $B_{1/2, 2}^3(2)$, and verifies the generating-series identity and
iterated-derivative recovery. -/
theorem frGenBellStirling_witness_half_two_three (s x : ℝ) :
    frGenStirlingSecond (1 / 2) 2 3 0 0 = 1 ∧
      frGenStirlingSecond (1 / 2) 2 3 2 1 = 4 / √Real.pi ∧
      frGenStirlingSecond (1 / 2) 2 3 2 2 = 6 ∧
      frGenBellPoly (1 / 2) 2 3 2 =
        Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C (4 / √Real.pi) * Polynomial.X ∧
      frGenBellNumber (1 / 2) 2 3 2 = 6 + 4 / √Real.pi ∧
      iteratedDeriv 2 (frGenBellNumberEGF (1 / 2) 2 3) 0 = 6 + 4 / √Real.pi ∧
      HasSum
        (fun m : ℕ ↦ (frGenBellPoly (1 / 2) 2 3 m).eval x * s ^ m / (m.factorial : ℝ))
        (frGenBellEGF (1 / 2) 2 3 s x) ∧
      HasSum
        (fun m : ℕ ↦ frGenStirlingSecond (1 / 2) 2 3 m 2 * s ^ m / (m.factorial : ℝ))
        (3 * (Real.exp s - 1) ^ 2) := by
  have hG2 : Real.Gamma 2 = 1 := Real.Gamma_two
  have hG3 : Real.Gamma (2 * (1 / 2 : ℝ) + 2) = 2 := by
    rw [show 2 * (1 / 2 : ℝ) + 2 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hG3' : Real.Gamma ((1 / 2 : ℝ) * ((2 : ℕ) : ℝ) + 2) = 2 := by
    rw [show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) + 2 = 2 * (1 / 2 : ℝ) + 2 by ring]
    exact hG3
  have hG52 : Real.Gamma (1 / 2 + 2 : ℝ) = 3 * √Real.pi / 4 := by
    have h := Real.Gamma_nat_add_half_eq_factorial 2
    rw [show ((2 : ℕ) : ℝ) + 1 / 2 = 1 / 2 + 2 by norm_num] at h
    rw [h]
    norm_num
    ring
  have hs00 : frGenStirlingSecond (1 / 2) 2 3 0 0 = 1 :=
    frGenStirlingSecond_zero_right (by rw [hG2]; norm_num) 0
  have hs21 : frGenStirlingSecond (1 / 2) 2 3 2 1 = 4 / √Real.pi := by
    rw [frGenStirlingSecond_def, Nat.cast_one, mul_one, ascPochhammer_one, Polynomial.eval_X,
      hG2, hG52, show Nat.stirlingSecond 2 1 = 1 by decide, Nat.cast_one]
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi]
  have hs22 : frGenStirlingSecond (1 / 2) 2 3 2 2 = 6 := by
    rw [frGenStirlingSecond_def, ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X,
      Nat.cast_one, hG2, hG3', Nat.stirlingSecond_self, Nat.cast_one]
    norm_num
  have hpoly : frGenBellPoly (1 / 2) 2 3 2 =
      Polynomial.C 6 * Polynomial.X ^ 2 + Polynomial.C (4 / √Real.pi) * Polynomial.X := by
    rw [frGenBellPoly_two, hG2, hG3, hG52]
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    congr 2
    · congr 1; norm_num
    · congr 1
      field_simp [hpi]
  have hnum : frGenBellNumber (1 / 2) 2 3 2 = 6 + 4 / √Real.pi := by
    rw [frGenBellNumber_def, hpoly]
    simp
  have hderiv : iteratedDeriv 2 (frGenBellNumberEGF (1 / 2) 2 3) 0 = 6 + 4 / √Real.pi := by
    rw [← iteratedDeriv_frGenBellNumberEGF_zero (by norm_num) 2 3 2, hnum]
  have hg2 : frGenStirlingGenFun (1 / 2) 2 3 s 2 = 3 * (Real.exp s - 1) ^ 2 := by
    rw [frGenStirlingGenFun_def, ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X,
      Nat.cast_one, hG2, hG3']
    ring
  refine ⟨hs00, hs21, hs22, hpoly, hnum, hderiv,
    hasSum_frGenBellPoly_egf (by norm_num) 2 3 s x, ?_⟩
  simpa only [hg2] using hasSum_frGenStirlingSecond_egf (1 / 2) 2 3 s 2

end Papers.arxiv_2301_07100
