module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Phase transition in percolation games on rooted Galton-Watson
   trees", arXiv:2303.11402, https://arxiv.org/abs/2303.11402. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2303_11402.Recurrence
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Negative Binomial, Geometric, and Two-Point Galton–Watson Percolation Phase Transitions

This module formalizes the exact zero-draw phase-transition criteria for bond and site
percolation games on rooted Galton–Watson trees whose offspring distributions are negative
binomial, geometric, or supported on $\{0, d\}$ for $d \ge 2$, together with concrete
intended-domain benchmarks on both sides of the phase boundary, in Lean under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2303_11402.negBinInflection`, `Papers.arxiv_2303_11402.negBinAuxF4`,
  `Papers.arxiv_2303_11402.negBinAuxF5`,
  `Papers.arxiv_2303_11402.negativeBinomial_deriv_gwGameMap_iter_two`,
  `Papers.arxiv_2303_11402.negativeBinomial_gwGameMap_iter_two_inflection_le`,
  `Papers.arxiv_2303_11402.negativeBinomial_bondDrawProb_eq_zero_iff`,
  `Papers.arxiv_2303_11402.negativeBinomial_siteDrawProb_eq_zero_iff`: inflection point
  $x_{p,q}$, auxiliary functions $f_4$ and $f_5$, derivative maximization, fixed-point order
  inequalities, and exact zero-draw criterion for $\mathrm{NegativeBinomial}(r, \pi)$
  Galton–Watson trees across all $r \ge 1$ and $0 < \pi \le 1$.
- `Papers.arxiv_2303_11402.geometric_bondDrawProb_eq_zero`,
  `Papers.arxiv_2303_11402.geometric_siteDrawProb_eq_zero`: zero draw probability across all
  admissible parameters $(p, q) \in I$ for $\mathrm{Geometric}(\pi)$ Galton–Watson trees
  ($\pi > 0$).
- `Papers.arxiv_2303_11402.twoPointOffspringMeasure`,
  `Papers.arxiv_2303_11402.pgf_eq_of_twoPoint_support`,
  `Papers.arxiv_2303_11402.twoPointInflection`, `Papers.arxiv_2303_11402.twoPointAuxF6`,
  `Papers.arxiv_2303_11402.twoPointAuxF7`,
  `Papers.arxiv_2303_11402.twoPoint_bondDrawProb_eq_zero_iff`,
  `Papers.arxiv_2303_11402.twoPoint_siteDrawProb_eq_zero_iff`,
  `Papers.arxiv_2303_11402.twoPointOffspringMeasure_bondDrawProb_eq_zero_iff`: probability
  generating function, inflection point, auxiliary functions $f_6$ and $f_7$, and exact zero-draw
  phase-transition criterion for $\{0, d\}$-supported offspring laws ($d \ge 2$, $0 < \pi < 1$).
- `Papers.arxiv_2303_11402.negativeBinomial_two_bondDrawProb_eq_zero_example`,
  `Papers.arxiv_2303_11402.negativeBinomial_two_bondDrawProb_pos_example`,
  `Papers.arxiv_2303_11402.twoPointOffspringMeasure_two_bondDrawProb_eq_zero_example`,
  `Papers.arxiv_2303_11402.twoPointOffspringMeasure_two_bondDrawProb_pos_example`: concrete
  parameter witnesses exhibiting both zero and strictly positive draw probabilities.

## Source correspondence

- `Paper_draft_4.tex`:
  - §1.3, Theorem 1.5 and §4.4 (`\label{sec:negative_binomial_bond}`,
    `\label{derivative_g_{p,q,pi,r}^{(2)}_negative_binomial}`,
    `\label{g_{p,q,pi,r}(x_{p,q,pi,r})}`):
    `negBinInflection`, `negBinAuxF4`, `negBinAuxF5`, `negativeBinomial_deriv_gwGameMap_iter_two`,
    `deriv_negBinAuxF4_pos_iff`, `negativeBinomial_gwGameMap_inflection`, `negBinAuxF5_le_one`,
    `negativeBinomial_gwGameMap_iter_two_inflection_le`,
    `negativeBinomial_bondDrawProb_eq_zero_iff`.
  - §4.4, Remark 4.4 (line 626): `geometric_bondDrawProb_eq_zero`, `geometric_siteDrawProb_eq_zero`.
  - §1.3, Theorem 1.6 and §4.5 (`\label{sec:0_d_bond}`,
    `\label{x_{p,q,pi,d}}`):
    `pgf_eq_of_twoPoint_support`, `twoPointInflection`, `twoPointAuxF6`, `twoPointAuxF7`,
    `deriv_twoPointAuxF6_pos_iff`, `one_le_twoPointAuxF7`,
    `twoPoint_gwGameMap_iter_two_inflection_le`, `twoPoint_bondDrawProb_eq_zero_iff`,
    `twoPointOffspringMeasure_bondDrawProb_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11402

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

/-! ### 1. Elementary polynomial inequality helper -/

private lemma pow_sub_mul_add_nonneg {t : ℝ} (ht : 0 ≤ t) {r : ℕ} (hr : 1 ≤ r) :
    0 ≤ t ^ r - (r : ℝ) * t + ((r : ℝ) - 1) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r _ ih =>
    calc
      0 ≤ t * (t ^ r - (r : ℝ) * t + ((r : ℝ) - 1)) + (r : ℝ) * (t - 1) ^ 2 :=
        add_nonneg (mul_nonneg ht ih) (mul_nonneg (Nat.cast_nonneg r) (sq_nonneg _))
      _ = t ^ (r + 1) - ((r + 1 : ℕ) : ℝ) * t + (((r + 1 : ℕ) : ℝ) - 1) := by
        push_cast; ring

/-! ### 2. Negative binomial offspring distribution -/

section NegativeBinomial

/-- Inflection point $x_{p,q}$ associated with the $\mathrm{NegativeBinomial}(r, \pi)$ bond
percolation game. -/
noncomputable def negBinInflection (r : ℕ) (π p q : ℝ) : ℝ :=
  (1 - π)⁻¹ *
    (1 - (((r : ℝ) - 1) * (1 - π) * (1 - p - q) * π ^ r / (q + π - q * π)) ^
      ((1 : ℝ) / (r : ℝ)))

/-- Definitional unfolding of `negBinInflection`. -/
theorem negBinInflection_def :
    negBinInflection = fun (r : ℕ) (π p q : ℝ) ↦
      (1 - π)⁻¹ *
        (1 - (((r : ℝ) - 1) * (1 - π) * (1 - p - q) * π ^ r / (q + π - q * π)) ^
          ((1 : ℝ) / (r : ℝ))) := by rfl

/-- Pointwise evaluation of `negBinInflection`. -/
@[simp, grind =]
theorem negBinInflection_apply (r : ℕ) (π p q : ℝ) :
    negBinInflection r π p q =
      (1 - π)⁻¹ *
        (1 - (((r : ℝ) - 1) * (1 - π) * (1 - p - q) * π ^ r / (q + π - q * π)) ^
          ((1 : ℝ) / (r : ℝ))) := by rfl

/-- Auxiliary denominator base function $f_4(x)$ governing the derivative of $g_{p,q}^{(2)}$ for
$\mathrm{NegativeBinomial}(r, \pi)$. -/
noncomputable def negBinAuxF4 (r : ℕ) (π p q x : ℝ) : ℝ :=
  (q + π - q * π) * (1 - (1 - π) * x) +
    (1 - π) * (1 - p - q) * π ^ r / (1 - (1 - π) * x) ^ (r - 1)

/-- Definitional unfolding of `negBinAuxF4`. -/
theorem negBinAuxF4_def (r : ℕ) (π p q : ℝ) :
    negBinAuxF4 r π p q = fun x ↦
      (q + π - q * π) * (1 - (1 - π) * x) +
        (1 - π) * (1 - p - q) * π ^ r / (1 - (1 - π) * x) ^ (r - 1) := by rfl

/-- Pointwise evaluation of `negBinAuxF4`. -/
@[simp, grind =]
theorem negBinAuxF4_apply (r : ℕ) (π p q x : ℝ) :
    negBinAuxF4 r π p q x =
      (q + π - q * π) * (1 - (1 - π) * x) +
        (1 - π) * (1 - p - q) * π ^ r / (1 - (1 - π) * x) ^ (r - 1) := by rfl

/-- Auxiliary polynomial $f_5(x) = (r - 1)^{1/r} x - (r - 1)^r r^{-r} x^r$ used to bound
$g_{p,q}^{(2)}(x_{p,q}) \le x_{p,q}$ in the negative binomial analysis. -/
noncomputable def negBinAuxF5 (r : ℕ) (x : ℝ) : ℝ :=
  ((r : ℝ) - 1) ^ ((1 : ℝ) / (r : ℝ)) * x - ((r : ℝ) - 1) ^ r * ((r : ℝ) ^ r)⁻¹ * x ^ r

/-- Definitional unfolding of `negBinAuxF5`. -/
theorem negBinAuxF5_def (r : ℕ) :
    negBinAuxF5 r = fun x ↦
      ((r : ℝ) - 1) ^ ((1 : ℝ) / (r : ℝ)) * x -
        ((r : ℝ) - 1) ^ r * ((r : ℝ) ^ r)⁻¹ * x ^ r := by rfl

/-- Pointwise evaluation of `negBinAuxF5`. -/
@[simp, grind =]
theorem negBinAuxF5_apply (r : ℕ) (x : ℝ) :
    negBinAuxF5 r x =
      ((r : ℝ) - 1) ^ ((1 : ℝ) / (r : ℝ)) * x -
        ((r : ℝ) - 1) ^ r * ((r : ℝ) ^ r)⁻¹ * x ^ r := by rfl

private lemma q_add_pi_sub_pos {π p q : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hpq : MemGameParams p q) : 0 < q + π - q * π := by
  nlinarith [mul_nonneg hpq.q_nonneg (sub_pos.mpr hπ1).le]

private lemma abs_one_sub_pi_mul_lt_one_of_mem_Icc {π x : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : |(1 - π) * x| < 1 := by
  rw [abs_of_nonneg (mul_nonneg (sub_pos.mpr hπ1).le hx.1)]
  nlinarith [hx.2]

/-- Closed-form probability generating function of `negativeBinomialMeasure (r : ℝ) π` for
natural-number shape $r \ge 1$. -/
theorem pgf_negativeBinomialMeasure_eq_pow (r : ℕ) (hr : 1 ≤ r) {π : ℝ} (hπ0 : 0 < π)
    (hπ1 : π ≤ 1) {x : ℝ} (hx : |(1 - π) * x| < 1) :
    TauCeti.Probability.pgf id (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) π) x =
      (π / (1 - (1 - π) * x)) ^ r := by
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [TauCeti.Probability.pgf_negativeBinomialMeasure hrR hπ0 hπ1 hx, Real.rpow_eq_pow,
    Real.rpow_natCast]

/-- Explicit generating-function recurrence map $g_{p,q}(x)$ for
`negativeBinomialMeasure (r : ℝ) π` on $\{x \mid |(1 - \pi)x| < 1\}$. -/
theorem negativeBinomial_gwGameMap_eq (r : ℕ) (hr : 1 ≤ r) {π : ℝ} (hπ0 : 0 < π)
    (hπ1 : π ≤ 1) (p q : ℝ) {x : ℝ} (hx : |(1 - π) * x| < 1) :
    gwGameMap (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) π) p q x =
      (1 - q) - (1 - p - q) * (π / (1 - (1 - π) * x)) ^ r := by
  rw [gwGameMap_apply, pgf_negativeBinomialMeasure_eq_pow r hr hπ0 hπ1 hx]

private lemma hasDerivAt_negativeBinomial_gwGameMap (r : ℕ) (hr : 1 ≤ r) {π : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1) (p q : ℝ) {x : ℝ} (hx : |(1 - π) * x| < 1) :
    HasDerivAt (gwGameMap (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) π) p q)
      (-(r : ℝ) * (1 - p - q) * (1 - π) * π ^ r / (1 - (1 - π) * x) ^ (r + 1)) x := by
  have hu_ne : 1 - (1 - π) * x ≠ 0 := (by linarith [(abs_lt.mp hx).2] : 0 < 1 - (1 - π) * x).ne'
  have h_open : IsOpen {t : ℝ | |(1 - π) * t| < 1} :=
    isOpen_lt (continuous_abs.comp (continuous_const.mul continuous_id)) continuous_const
  have heq :
      (fun t : ℝ ↦ (1 - q) - (1 - p - q) * π ^ r * ((1 - (1 - π) * t) ^ r)⁻¹) =ᶠ[𝓝 x]
        gwGameMap (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) π) p q := by
    filter_upwards [h_open.mem_nhds hx] with t ht
    rw [negativeBinomial_gwGameMap_eq r hr hπ0 hπ1.le p q ht, div_pow, div_eq_mul_inv, mul_assoc]
  have hu : HasDerivAt (fun t : ℝ ↦ 1 - (1 - π) * t) (-(1 - π)) x := by
    simpa using (hasDerivAt_id x).const_mul (1 - π) |>.const_sub 1
  have hupow : HasDerivAt (fun t : ℝ ↦ (1 - (1 - π) * t) ^ r)
      ((r : ℝ) * (1 - (1 - π) * x) ^ (r - 1) * (-(1 - π))) x :=
    (hasDerivAt_pow r (1 - (1 - π) * x)).comp x hu
  have hmain := ((hupow.inv (pow_ne_zero r hu_ne)).const_mul ((1 - p - q) * π ^ r)).const_sub
    (1 - q)
  refine (hmain.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have hpow : ((1 - (1 - π) * x) ^ r) ^ 2 =
      (1 - (1 - π) * x) ^ (r - 1) * (1 - (1 - π) * x) ^ (r + 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hpow]
  field_simp [pow_ne_zero (r - 1) hu_ne, pow_ne_zero (r + 1) hu_ne]

/-- Derivative of `gwGameMap` for `negativeBinomialMeasure (r : ℝ) π` when $r \ge 1$ and
$0 < \pi < 1$. -/
theorem negativeBinomial_deriv_gwGameMap (r : ℕ) (hr : 1 ≤ r) {π : ℝ} (hπ0 : 0 < π)
    (hπ1 : π < 1) (p q : ℝ) {x : ℝ} (hx : |(1 - π) * x| < 1) :
    deriv (gwGameMap (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) π) p q) x =
      -(r : ℝ) * (1 - p - q) * (1 - π) * π ^ r / (1 - (1 - π) * x) ^ (r + 1) :=
  (hasDerivAt_negativeBinomial_gwGameMap r hr hπ0 hπ1 p q hx).deriv

/-- Derivative of `(gwGameMap ...)^[2]` on $(0, 1)$ for `negativeBinomialMeasure (r : ℝ) π` when
$r \ge 1$ and $0 < \pi < 1$. -/
theorem negativeBinomial_deriv_gwGameMap_iter_two (r : ℕ) (hr : 1 ≤ r) {π : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1) {p q : ℝ} (hpq : MemGameParams p q) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv ((gwGameMap (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) π) p q)^[2]) x =
      (r : ℝ) ^ 2 * (1 - p - q) ^ 2 * (1 - π) ^ 2 * π ^ (2 * r) /
        (negBinAuxF4 r π p q x) ^ (r + 1) := by
  let χ := TauCeti.Probability.negativeBinomialMeasure (r : ℝ) π
  have : IsProbabilityMeasure χ :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (Nat.cast_nonneg r) hπ0 hπ1.le
  have hχ0 : χ.real {0} < 1 := by
    rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero
      (Nat.cast_nonneg r) hπ0 hπ1.le, Real.rpow_natCast]
    exact pow_lt_one₀ hπ0.le hπ1 (by omega)
  have hx_abs := abs_one_sub_pi_mul_lt_one_of_mem_Icc hπ0 hπ1 (Ioo_subset_Icc_self hx)
  have hgx_abs := abs_one_sub_pi_mul_lt_one_of_mem_Icc hπ0 hπ1
    (Ioo_subset_Icc_self (mapsTo_gwGameMap_Ioo χ hχ0 hpq hx))
  have hcomp : HasDerivAt ((gwGameMap χ p q)^[2]) _ x :=
    (hasDerivAt_negativeBinomial_gwGameMap r hr hπ0 hπ1 p q hgx_abs).comp x
      (hasDerivAt_negativeBinomial_gwGameMap r hr hπ0 hπ1 p q hx_abs)
  rw [hcomp.deriv]
  set u : ℝ := 1 - (1 - π) * x
  have hu_ne : u ≠ 0 := (by linarith [(abs_lt.mp hx_abs).2] : 0 < u).ne'
  have hprod : (1 - (1 - π) * gwGameMap χ p q x) * u = negBinAuxF4 r π p q x := by
    rw [negativeBinomial_gwGameMap_eq r hr hπ0 hπ1.le p q hx_abs, negBinAuxF4_apply]
    change (1 - (1 - π) * ((1 - q) - (1 - p - q) * (π / u) ^ r)) * u =
      (q + π - q * π) * u + (1 - π) * (1 - p - q) * π ^ r / u ^ (r - 1)
    have hur : u ^ r = u ^ (r - 1) * u := by rw [← pow_succ]; congr 1; omega
    rw [div_pow, hur]
    field_simp [hu_ne, pow_ne_zero (r - 1) hu_ne]
    ring
  rw [div_mul_div_comm, ← mul_pow, hprod]
  congr 1
  rw [show π ^ (2 * r) = π ^ r * π ^ r by rw [← pow_add, two_mul]]
  ring

private lemma negBinRadicand_pos {r : ℕ} (hr : 2 ≤ r) {π p q : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hpq : MemGameParams p q) :
    0 < ((r : ℝ) - 1) * (1 - π) * (1 - p - q) * π ^ r / (q + π - q * π) := by
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    linarith
  exact div_pos (mul_pos (mul_pos (mul_pos hr1 (sub_pos.mpr hπ1)) hpq.safe_pos) (pow_pos hπ0 r))
    (q_add_pi_sub_pos hπ0 hπ1 hpq)

private lemma one_sub_mul_negBinInflection (r : ℕ) {π : ℝ} (hπ1 : π < 1) (p q : ℝ) :
    1 - (1 - π) * negBinInflection r π p q =
      (((r : ℝ) - 1) * (1 - π) * (1 - p - q) * π ^ r / (q + π - q * π)) ^
        ((1 : ℝ) / (r : ℝ)) := by
  rw [negBinInflection_apply, ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hπ1).ne', one_mul]
  ring

private lemma one_sub_mul_negBinInflection_pos {r : ℕ} (hr : 2 ≤ r) {π p q : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1) (hpq : MemGameParams p q) :
    0 < 1 - (1 - π) * negBinInflection r π p q := by
  rw [one_sub_mul_negBinInflection r hπ1]
  exact Real.rpow_pos_of_pos (negBinRadicand_pos hr hπ0 hπ1 hpq) _

private lemma one_sub_mul_negBinInflection_pow {r : ℕ} (hr : 2 ≤ r) {π p q : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1) (hpq : MemGameParams p q) :
    (1 - (1 - π) * negBinInflection r π p q) ^ r =
      ((r : ℝ) - 1) * (1 - π) * (1 - p - q) * π ^ r / (q + π - q * π) := by
  have hpos := negBinRadicand_pos hr hπ0 hπ1 hpq
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [one_sub_mul_negBinInflection r hπ1, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
    one_div_mul_cancel hr_ne, Real.rpow_one]

private lemma hasDerivAt_negBinAuxF4 (r : ℕ) (hr : 2 ≤ r) {π : ℝ} (p q : ℝ) {x : ℝ}
    (hu : 0 < 1 - (1 - π) * x) :
    HasDerivAt (negBinAuxF4 r π p q)
      (-(q + π - q * π) * (1 - π) +
        ((r : ℝ) - 1) * (1 - π) ^ 2 * (1 - p - q) * π ^ r / (1 - (1 - π) * x) ^ r) x := by
  have hu_ne : 1 - (1 - π) * x ≠ 0 := hu.ne'
  have hd_u : HasDerivAt (fun t : ℝ ↦ 1 - (1 - π) * t) (-(1 - π)) x := by
    simpa using (hasDerivAt_id x).const_mul (1 - π) |>.const_sub 1
  have hd_pow : HasDerivAt (fun t : ℝ ↦ (1 - (1 - π) * t) ^ (r - 1))
      (((r - 1 : ℕ) : ℝ) * (1 - (1 - π) * x) ^ (r - 2) * (-(1 - π))) x :=
    (hasDerivAt_pow (r - 1) (1 - (1 - π) * x)).comp x hd_u
  have hd_sum := (hd_u.const_mul (q + π - q * π)).add
    ((hd_pow.inv (pow_ne_zero (r - 1) hu_ne)).const_mul ((1 - π) * (1 - p - q) * π ^ r))
  have hfun : ((fun t : ℝ ↦ (q + π - q * π) * (1 - (1 - π) * t)) +
      fun t : ℝ ↦ (1 - π) * (1 - p - q) * π ^ r * ((1 - (1 - π) * t) ^ (r - 1))⁻¹) =
      negBinAuxF4 r π p q := by ext t; simp only [Pi.add_apply, negBinAuxF4_apply, div_eq_mul_inv]
  refine (hd_sum.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun)).congr_deriv ?_
  have hpow : ((1 - (1 - π) * x) ^ (r - 1)) ^ 2 =
      (1 - (1 - π) * x) ^ (r - 2) * (1 - (1 - π) * x) ^ r := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hpow, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  field_simp [pow_ne_zero (r - 2) hu_ne, pow_ne_zero r hu_ne]

/-- Derivative formula for the auxiliary function $f_4$ when $r \ge 2$ and
$1 - (1 - \pi)x > 0$. -/
theorem deriv_negBinAuxF4 (r : ℕ) (hr : 2 ≤ r) {π : ℝ} (p q : ℝ) {x : ℝ}
    (hu : 0 < 1 - (1 - π) * x) :
    deriv (negBinAuxF4 r π p q) x =
      -(q + π - q * π) * (1 - π) +
        ((r : ℝ) - 1) * (1 - π) ^ 2 * (1 - p - q) * π ^ r / (1 - (1 - π) * x) ^ r :=
  (hasDerivAt_negBinAuxF4 r hr p q hu).deriv

/-- Sign characterization of $f_4'(x)$: for $r \ge 2$, $0 < \pi < 1$, and $1 - (1 - \pi)x > 0$,
$f_4'(x) > 0$ if and only if $x > x_{p,q}$. -/
theorem deriv_negBinAuxF4_pos_iff (r : ℕ) (hr : 2 ≤ r) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    {p q : ℝ} (hpq : MemGameParams p q) {x : ℝ} (hu : 0 < 1 - (1 - π) * x) :
    0 < deriv (negBinAuxF4 r π p q) x ↔ negBinInflection r π p q < x := by
  rw [deriv_negBinAuxF4 r hr p q hu]
  have h1π : 0 < 1 - π := sub_pos.mpr hπ1
  have hA : 0 < q + π - q * π := q_add_pi_sub_pos hπ0 hπ1 hpq
  have hu0 := one_sub_mul_negBinInflection_pos hr hπ0 hπ1 hpq
  have hur_pos : 0 < (1 - (1 - π) * x) ^ r := pow_pos hu r
  have hstep1 :
      0 < -(q + π - q * π) * (1 - π) +
          ((r : ℝ) - 1) * (1 - π) ^ 2 * (1 - p - q) * π ^ r / (1 - (1 - π) * x) ^ r ↔
        (1 - (1 - π) * x) ^ r < (1 - (1 - π) * negBinInflection r π p q) ^ r := by
    rw [one_sub_mul_negBinInflection_pow hr hπ0 hπ1 hpq, lt_div_iff₀ hA]
    constructor <;> intro h
    · have h' : (q + π - q * π) * (1 - π) <
          ((r : ℝ) - 1) * (1 - π) ^ 2 * (1 - p - q) * π ^ r / (1 - (1 - π) * x) ^ r := by
        linarith
      have hmul := (lt_div_iff₀ hur_pos).mp h'
      exact lt_of_mul_lt_mul_left (a := 1 - π) (by linarith) h1π.le
    · have h' : (q + π - q * π) * (1 - π) <
          ((r : ℝ) - 1) * (1 - π) ^ 2 * (1 - p - q) * π ^ r / (1 - (1 - π) * x) ^ r :=
        (lt_div_iff₀ hur_pos).mpr (by nlinarith)
      linarith
  rw [hstep1, pow_lt_pow_iff_left₀ hu.le hu0.le (by omega : r ≠ 0)]
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left (a := 1 - π) (by linarith) h1π.le, fun h ↦ by nlinarith⟩

/-- Global minimum of $f_4$ on $\{x \mid 1 - (1 - \pi)x > 0\}$ is attained at
`negBinInflection r π p q`. -/
theorem negBinAuxF4_inflection_le (r : ℕ) (hr : 2 ≤ r) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    {p q : ℝ} (hpq : MemGameParams p q) {x : ℝ} (hu : 0 < 1 - (1 - π) * x) :
    negBinAuxF4 r π p q (negBinInflection r π p q) ≤ negBinAuxF4 r π p q x := by
  let x₀ := negBinInflection r π p q
  have h1π : 0 < 1 - π := sub_pos.mpr hπ1
  have hu0 : 0 < 1 - (1 - π) * x₀ := one_sub_mul_negBinInflection_pos hr hπ0 hπ1 hpq
  rcases le_total x x₀ with hle | hge
  · have hsub : ∀ t ∈ Icc x x₀, 0 < 1 - (1 - π) * t := fun t ht ↦ by nlinarith [ht.2]
    have hdiff : ∀ t ∈ Icc x x₀, DifferentiableAt ℝ (negBinAuxF4 r π p q) t :=
      fun t ht ↦ (hasDerivAt_negBinAuxF4 r hr p q (hsub t ht)).differentiableAt
    exact antitoneOn_of_deriv_nonpos (convex_Icc x x₀)
      (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdiff t (interior_subset ht)).differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact not_lt.mp fun hpos ↦ not_lt_of_gt ht.2
          ((deriv_negBinAuxF4_pos_iff r hr hπ0 hπ1 hpq
            (hsub t (Ioo_subset_Icc_self ht))).mp hpos)) ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  · have hsub : ∀ t ∈ Icc x₀ x, 0 < 1 - (1 - π) * t := fun t ht ↦ by nlinarith [ht.2]
    have hdiff : ∀ t ∈ Icc x₀ x, DifferentiableAt ℝ (negBinAuxF4 r π p q) t :=
      fun t ht ↦ (hasDerivAt_negBinAuxF4 r hr p q (hsub t ht)).differentiableAt
    exact monotoneOn_of_deriv_nonneg (convex_Icc x₀ x)
      (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdiff t (interior_subset ht)).differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact ((deriv_negBinAuxF4_pos_iff r hr hπ0 hπ1 hpq
          (hsub t (Ioo_subset_Icc_self ht))).mpr ht.1).le) ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge

/-- When $(r - 1)^{r+1}(1 - \pi)(1 - p - q)\pi^r \le (q + \pi - q\pi)^{r+1} r^r$, the derivative
of `(gwGameMap ...)^[2]` for $\mathrm{NegativeBinomial}(r, \pi)$ is bounded above by $1$ across
$(0, 1)$. -/
theorem negativeBinomial_deriv_iter_two_le_one (r : ℕ) (hr : 2 ≤ r) {π : ℝ} (hπ0 : 0 < π)
    (hπ1 : π < 1) {p q : ℝ} (hpq : MemGameParams p q)
    (hcond : ((r : ℝ) - 1) ^ (r + 1) * (1 - π) * (1 - p - q) * π ^ r ≤
      (q + π - q * π) ^ (r + 1) * (r : ℝ) ^ r) :
    ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv ((gwGameMap (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) π) p q)^[2]) x ≤
        1 := by
  intro x hx
  rw [negativeBinomial_deriv_gwGameMap_iter_two r (by omega) hπ0 hπ1 hpq hx]
  have h1π : 0 < 1 - π := sub_pos.mpr hπ1
  have hA : 0 < q + π - q * π := q_add_pi_sub_pos hπ0 hπ1 hpq
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu₀ : 0 < 1 - (1 - π) * negBinInflection r π p q :=
    one_sub_mul_negBinInflection_pos hr hπ0 hπ1 hpq
  have hu₀_pow := one_sub_mul_negBinInflection_pow hr hπ0 hπ1 hpq
  set u₀ : ℝ := 1 - (1 - π) * negBinInflection r π p q
  set B : ℝ := (1 - π) * (1 - p - q) * π ^ r
  have hB : 0 < B := mul_pos (mul_pos h1π hpq.safe_pos) (pow_pos hπ0 r)
  have hu₀_B : u₀ ^ r = ((r : ℝ) - 1) * B / (q + π - q * π) := by
    rw [hu₀_pow]; dsimp only [B]; ring
  have hf4_x₀ : negBinAuxF4 r π p q (negBinInflection r π p q) =
      (r : ℝ) * B / u₀ ^ (r - 1) := by
    rw [negBinAuxF4_apply]
    change (q + π - q * π) * u₀ + B / u₀ ^ (r - 1) = (r : ℝ) * B / u₀ ^ (r - 1)
    have hmul_u : (q + π - q * π) * (u₀ * u₀ ^ (r - 1)) = ((r : ℝ) - 1) * B := by
      have hur : u₀ * u₀ ^ (r - 1) = u₀ ^ r := by rw [mul_comm, ← pow_succ]; congr 1; omega
      rw [hur, hu₀_B, mul_div_cancel₀ _ hA.ne']
    field_simp [pow_ne_zero (r - 1) hu₀.ne']
    linarith
  have hu_x : 0 < 1 - (1 - π) * x := by
    linarith [(abs_lt.mp (abs_one_sub_pi_mul_lt_one_of_mem_Icc hπ0 hπ1
      (Ioo_subset_Icc_self hx))).2]
  have hf4_min := negBinAuxF4_inflection_le r hr hπ0 hπ1 hpq hu_x
  have hf4_pos : 0 < negBinAuxF4 r π p q (negBinInflection r π p q) := by
    rw [hf4_x₀]; exact div_pos (mul_pos hr_pos hB) (pow_pos hu₀ _)
  have hcondB : ((r : ℝ) - 1) ^ (r + 1) * B ≤ (q + π - q * π) ^ (r + 1) * (r : ℝ) ^ r := by
    have : ((r : ℝ) - 1) ^ (r + 1) * B =
        ((r : ℝ) - 1) ^ (r + 1) * (1 - π) * (1 - p - q) * π ^ r := by dsimp only [B]; ring
    linarith
  have hu₀_bound_r : (u₀ ^ (r + 1)) ^ r ≤ ((r : ℝ) * B) ^ r := by
    rw [← pow_mul u₀, mul_comm (r + 1) r, pow_mul u₀, hu₀_B, div_pow,
      div_le_iff₀ (pow_pos hA _)]
    calc
      (((r : ℝ) - 1) * B) ^ (r + 1)
          = (((r : ℝ) - 1) ^ (r + 1) * B) * B ^ r := by rw [mul_pow, pow_succ]; ring
      _ ≤ ((q + π - q * π) ^ (r + 1) * (r : ℝ) ^ r) * B ^ r :=
          mul_le_mul_of_nonneg_right hcondB (pow_nonneg hB.le r)
      _ = ((r : ℝ) * B) ^ r * (q + π - q * π) ^ (r + 1) := by rw [mul_pow (r : ℝ) B]; ring
  have hu₀_bound : u₀ ^ (r + 1) ≤ (r : ℝ) * B :=
    (pow_le_pow_iff_left₀ (pow_nonneg hu₀.le _) (mul_pos hr_pos hB).le (by omega : r ≠ 0)).mp
      hu₀_bound_r
  have hnum_le_x₀ :
      (r : ℝ) ^ 2 * (1 - p - q) ^ 2 * (1 - π) ^ 2 * π ^ (2 * r) ≤
        (negBinAuxF4 r π p q (negBinInflection r π p q)) ^ (r + 1) := by
    have hnum_eq : (r : ℝ) ^ 2 * (1 - p - q) ^ 2 * (1 - π) ^ 2 * π ^ (2 * r) =
        ((r : ℝ) * B) ^ 2 := by
      dsimp only [B]; rw [show π ^ (2 * r) = (π ^ r) ^ 2 by rw [← pow_mul, mul_comm]]; ring
    rw [hnum_eq, hf4_x₀, div_pow, le_div_iff₀ (pow_pos (pow_pos hu₀ _) _),
      ← pow_mul u₀, mul_comm (r - 1) (r + 1), pow_mul u₀]
    calc
      ((r : ℝ) * B) ^ 2 * (u₀ ^ (r + 1)) ^ (r - 1)
          ≤ ((r : ℝ) * B) ^ 2 * ((r : ℝ) * B) ^ (r - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg hu₀.le _) hu₀_bound (r - 1))
          (sq_nonneg _)
      _ = ((r : ℝ) * B) ^ (r + 1) := by rw [← pow_add]; congr 1; omega
  exact (div_le_one (pow_pos (hf4_pos.trans_le hf4_min) _)).mpr
    (hnum_le_x₀.trans (pow_le_pow_left₀ hf4_pos.le hf4_min (r + 1)))

/-- Derivative formula for the auxiliary polynomial $f_5$ when $r \ge 1$. -/
theorem deriv_negBinAuxF5 (r : ℕ) (hr : 1 ≤ r) (x : ℝ) :
    deriv (negBinAuxF5 r) x =
      ((r : ℝ) - 1) ^ ((1 : ℝ) / (r : ℝ)) -
        ((r : ℝ) - 1) ^ r * ((r : ℝ) ^ (r - 1))⁻¹ * x ^ (r - 1) := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ ((r : ℝ) - 1) ^ ((1 : ℝ) / (r : ℝ)) * t)
      (((r : ℝ) - 1) ^ ((1 : ℝ) / (r : ℝ))) x := by
    simpa using (hasDerivAt_id x).const_mul (((r : ℝ) - 1) ^ ((1 : ℝ) / (r : ℝ)))
  have hd2 := (hasDerivAt_pow r x).const_mul (((r : ℝ) - 1) ^ r * ((r : ℝ) ^ r)⁻¹)
  have hfun : ((fun t : ℝ ↦ ((r : ℝ) - 1) ^ ((1 : ℝ) / (r : ℝ)) * t) -
      fun t : ℝ ↦ ((r : ℝ) - 1) ^ r * ((r : ℝ) ^ r)⁻¹ * t ^ r) = negBinAuxF5 r := by
    ext t; rfl
  rw [((hd1.sub hd2).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun.symm)).deriv]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_pow : (r : ℝ) ^ r = (r : ℝ) ^ (r - 1) * (r : ℝ) := by
    rw [← pow_succ]; congr 1; omega
  rw [hr_pow, mul_inv]
  field_simp [hr_ne, pow_ne_zero (r - 1) hr_ne]

/-- Sharp upper bound $f_5(x) \le 1$ for all $x \ge 0$ and $r \ge 2$. -/
theorem negBinAuxF5_le_one (r : ℕ) (hr : 2 ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    negBinAuxF5 r x ≤ 1 := by
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let a : ℝ := ((r : ℝ) - 1) ^ ((1 : ℝ) / (r : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hr1 _
  have ha_pow : a ^ r = (r : ℝ) - 1 := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr1.le, one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  let t : ℝ := a * x * ((r : ℝ) - 1) / (r : ℝ)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (mul_nonneg ha_pos.le hx) hr1.le) hr_pos.le
  have hpoly := pow_sub_mul_add_nonneg ht (show 1 ≤ r by omega)
  have htr : t ^ r = ((r : ℝ) - 1) * (((r : ℝ) - 1) ^ r * ((r : ℝ) ^ r)⁻¹ * x ^ r) := by
    dsimp only [t]; rw [div_pow, mul_pow, mul_pow, ha_pow]
    field_simp [hr_pos.ne', pow_ne_zero r hr_pos.ne']
  have hax : a * x = (r : ℝ) * t / ((r : ℝ) - 1) := by
    dsimp only [t]; field_simp [hr1.ne', hr_pos.ne']
  rw [negBinAuxF5_apply]
  change a * x - ((r : ℝ) - 1) ^ r * ((r : ℝ) ^ r)⁻¹ * x ^ r ≤ 1
  have hid : 1 - (a * x - ((r : ℝ) - 1) ^ r * ((r : ℝ) ^ r)⁻¹ * x ^ r) =
      (t ^ r - (r : ℝ) * t + ((r : ℝ) - 1)) / ((r : ℝ) - 1) := by
    rw [htr, hax]; field_simp [hr1.ne']; ring
  linarith [div_nonneg hpoly hr1.le]

/-- Strict positivity $0 < x_{p,q}$ of `negBinInflection r π p q` for all $r \ge 2$,
$0 < \pi < 1$, and admissible $(p, q)$. -/
theorem negBinInflection_pos (r : ℕ) (hr : 2 ≤ r) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    {p q : ℝ} (hpq : MemGameParams p q) : 0 < negBinInflection r π p q := by
  have h1π : 0 < 1 - π := sub_pos.mpr hπ1
  have hA : 0 < q + π - q * π := q_add_pi_sub_pos hπ0 hπ1 hpq
  have hbinom : (r : ℝ) * (1 - π) * π ^ (r - 1) ≤ 1 := by
    have hsum := add_pow π (1 - π) r
    have hle := Finset.single_le_sum
      (f := fun m ↦ π ^ m * (1 - π) ^ (r - m) * (r.choose m : ℝ))
      (fun m _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hπ0.le m) (pow_nonneg h1π.le _))
        (Nat.cast_nonneg _)) (Finset.mem_range.mpr (by omega : r - 1 < r + 1))
    rw [← hsum, add_sub_cancel, one_pow] at hle
    have hsub_r : r - (r - 1) = 1 := by omega
    have hchoose : r.choose (r - 1) = r := by
      rw [← Nat.choose_symm (by omega : r - 1 ≤ r), hsub_r, Nat.choose_one_right]
    rw [hsub_r, pow_one, hchoose] at hle
    linarith
  have hr1_lt : ((r : ℝ) - 1) * (1 - π) * π ^ (r - 1) < 1 := by
    nlinarith [mul_pos h1π (pow_pos hπ0 (r - 1))]
  have hnum_lt : ((r : ℝ) - 1) * (1 - π) * (1 - p - q) * π ^ r < q + π - q * π := by
    have hpow : π ^ r = π ^ (r - 1) * π := by rw [← pow_succ]; congr 1; omega
    have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
      linarith
    have h1 := mul_lt_mul'' hr1_lt hpq.safe_lt_one
      (mul_nonneg (mul_nonneg hr1_nn h1π.le) (pow_nonneg hπ0.le _)) hpq.safe_nonneg
    rw [hpow]
    nlinarith [hpq.q_nonneg]
  have hrpow_lt :
      (((r : ℝ) - 1) * (1 - π) * (1 - p - q) * π ^ r / (q + π - q * π)) ^
        ((1 : ℝ) / (r : ℝ)) < 1 :=
    Real.rpow_lt_one (negBinRadicand_pos hr hπ0 hπ1 hpq).le ((div_lt_one hA).mpr hnum_lt)
      (one_div_pos.mpr (Nat.cast_pos.mpr (by omega)))
  rw [negBinInflection_apply]
  exact mul_pos (inv_pos.mpr h1π) (sub_pos.mpr hrpow_lt)

private lemma abs_one_sub_pi_mul_negBinInflection_lt_one {r : ℕ} (hr : 2 ≤ r) {π p q : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1) (hpq : MemGameParams p q) :
    |(1 - π) * negBinInflection r π p q| < 1 := by
  rw [abs_of_pos (mul_pos (sub_pos.mpr hπ1) (negBinInflection_pos r hr hπ0 hπ1 hpq))]
  linarith [one_sub_mul_negBinInflection_pos hr hπ0 hπ1 hpq]

/-- Evaluation $g_{p,q}(x_{p,q}) = \frac{r(1 - q)(1 - \pi) - 1}{(1 - \pi)(r - 1)}$ at the
negative binomial inflection point. -/
theorem negativeBinomial_gwGameMap_inflection (r : ℕ) (hr : 2 ≤ r) {π : ℝ} (hπ0 : 0 < π)
    (hπ1 : π < 1) {p q : ℝ} (hpq : MemGameParams p q) :
    gwGameMap (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) π) p q
        (negBinInflection r π p q) =
      ((r : ℝ) * (1 - q) * (1 - π) - 1) / ((1 - π) * ((r : ℝ) - 1)) := by
  have habs := abs_one_sub_pi_mul_negBinInflection_lt_one hr hπ0 hπ1 hpq
  rw [negativeBinomial_gwGameMap_eq r (by omega) hπ0 hπ1.le p q habs, div_pow,
    one_sub_mul_negBinInflection_pow hr hπ0 hπ1 hpq]
  have hr1 : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    linarith
  field_simp [(sub_pos.mpr hπ1).ne', hr1, hpq.safe_pos.ne', pow_ne_zero r hπ0.ne',
    (q_add_pi_sub_pos hπ0 hπ1 hpq).ne']
  ring

/-- Inequality $g_{p,q}^{(2)}(x_{p,q}) \le x_{p,q}$ for all admissible $(p, q) \in I$ in the
$\mathrm{NegativeBinomial}(r, \pi)$ bond percolation game with $r \ge 2$ and $0 < \pi < 1$. -/
theorem negativeBinomial_gwGameMap_iter_two_inflection_le (r : ℕ) (hr : 2 ≤ r) {π : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1) {p q : ℝ} (hpq : MemGameParams p q) :
    (gwGameMap (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) π) p q)^[2]
        (negBinInflection r π p q) ≤
      negBinInflection r π p q := by
  have h1π : 0 < 1 - π := sub_pos.mpr hπ1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hA : 0 < q + π - q * π := q_add_pi_sub_pos hπ0 hπ1 hpq
  rw [gwGameMap_iter_two_apply, negativeBinomial_gwGameMap_inflection r hr hπ0 hπ1 hpq]
  have hmul_eq :
      (1 - π) * (((r : ℝ) * (1 - q) * (1 - π) - 1) / ((1 - π) * ((r : ℝ) - 1))) =
        ((r : ℝ) * (1 - q) * (1 - π) - 1) / ((r : ℝ) - 1) := by
    field_simp [h1π.ne', hr1.ne']
  have hgx_abs :
      |(1 - π) * (((r : ℝ) * (1 - q) * (1 - π) - 1) / ((1 - π) * ((r : ℝ) - 1)))| < 1 := by
    rw [hmul_eq, abs_lt]
    have hrs_pos : 0 < (r : ℝ) * (1 - q) * (1 - π) :=
      mul_pos (mul_pos hr_pos hpq.one_sub_q_pos) h1π
    have hs_lt : (1 - q) * (1 - π) < 1 := by nlinarith [hpq.q_nonneg]
    have hrs_lt : (r : ℝ) * ((1 - q) * (1 - π)) < (r : ℝ) * 1 :=
      mul_lt_mul_of_pos_left hs_lt hr_pos
    exact ⟨(lt_div_iff₀ hr1).mpr (by linarith), (div_lt_one hr1).mpr (by linarith)⟩
  rw [negativeBinomial_gwGameMap_eq r (by omega) hπ0 hπ1.le p q hgx_abs, hmul_eq]
  have hden_eq : 1 - ((r : ℝ) * (1 - q) * (1 - π) - 1) / ((r : ℝ) - 1) =
      (r : ℝ) * (q + π - q * π) / ((r : ℝ) - 1) := by field_simp [hr1.ne']; ring
  rw [hden_eq, div_div_eq_mul_div]
  let z : ℝ := ((1 - π) * (1 - p - q) * π ^ r / (q + π - q * π) ^ (r + 1)) ^ ((1 : ℝ) / (r : ℝ))
  have hz_base_pos : 0 < (1 - π) * (1 - p - q) * π ^ r / (q + π - q * π) ^ (r + 1) :=
    div_pos (mul_pos (mul_pos h1π hpq.safe_pos) (pow_pos hπ0 r)) (pow_pos hA _)
  have hz_pow : z ^ r = (1 - π) * (1 - p - q) * π ^ r / (q + π - q * π) ^ (r + 1) := by
    dsimp only [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz_base_pos.le, one_div_mul_cancel hr_pos.ne',
      Real.rpow_one]
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hz_base_pos _
  have hf5 := negBinAuxF5_le_one r hr hz_pos.le
  rw [negBinAuxF5_apply, hz_pow] at hf5
  have hprod_rpow :
      ((r : ℝ) - 1) ^ ((1 : ℝ) / (r : ℝ)) * z =
        (((r : ℝ) - 1) * (1 - π) * (1 - p - q) * π ^ r / (q + π - q * π)) ^
          ((1 : ℝ) / (r : ℝ)) / (q + π - q * π) := by
    dsimp only [z]
    have hsplit :
        ((r : ℝ) - 1) * ((1 - π) * (1 - p - q) * π ^ r / (q + π - q * π) ^ (r + 1)) =
          (((r : ℝ) - 1) * (1 - π) * (1 - p - q) * π ^ r / (q + π - q * π)) /
            (q + π - q * π) ^ r := by rw [pow_succ, div_div]; ring
    rw [← Real.mul_rpow hr1.le hz_base_pos.le, hsplit,
      Real.div_rpow (negBinRadicand_pos hr hπ0 hπ1 hpq).le (pow_pos hA r).le,
      ← Real.rpow_natCast (q + π - q * π) r, ← Real.rpow_mul hA.le,
      mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  rw [hprod_rpow] at hf5
  rw [negBinInflection_apply]
  set u₀ : ℝ :=
    (((r : ℝ) - 1) * (1 - π) * (1 - p - q) * π ^ r / (q + π - q * π)) ^ ((1 : ℝ) / (r : ℝ))
  have hmul := mul_le_mul_of_nonneg_right hf5 hA.le
  have hterm :
      (((r : ℝ) - 1) ^ r * ((r : ℝ) ^ r)⁻¹ *
          ((1 - π) * (1 - p - q) * π ^ r / (q + π - q * π) ^ (r + 1))) *
        (q + π - q * π) =
        (1 - π) * (1 - p - q) * (π * ((r : ℝ) - 1) / ((r : ℝ) * (q + π - q * π))) ^ r := by
    calc (((r : ℝ) - 1) ^ r * ((r : ℝ) ^ r)⁻¹ *
            ((1 - π) * (1 - p - q) * π ^ r / (q + π - q * π) ^ (r + 1))) *
          (q + π - q * π)
        = (1 - π) * (1 - p - q) * (π ^ r * ((r : ℝ) - 1) ^ r) * ((r : ℝ) ^ r)⁻¹ *
            ((q + π - q * π) ^ r)⁻¹ * ((q + π - q * π) * (q + π - q * π)⁻¹) := by
          rw [pow_succ, div_eq_mul_inv, mul_inv]; ring
      _ = (1 - π) * (1 - p - q) * (π * ((r : ℝ) - 1) / ((r : ℝ) * (q + π - q * π))) ^ r := by
          rw [mul_inv_cancel₀ hA.ne', mul_one, div_pow, mul_pow, mul_pow, div_eq_mul_inv, mul_inv]
          ring
  have hu₀_div : u₀ / (q + π - q * π) * (q + π - q * π) = u₀ := div_mul_cancel₀ u₀ hA.ne'
  have hgoal_mul :
      (1 - π) * ((1 - q) - (1 - p - q) * (π * ((r : ℝ) - 1) / ((r : ℝ) * (q + π - q * π))) ^ r) ≤
        1 - u₀ := by linarith
  calc
    (1 - q) - (1 - p - q) * (π * ((r : ℝ) - 1) / ((r : ℝ) * (q + π - q * π))) ^ r
        = (1 - π)⁻¹ * ((1 - π) *
            ((1 - q) - (1 - p - q) *
              (π * ((r : ℝ) - 1) / ((r : ℝ) * (q + π - q * π))) ^ r)) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1π.ne', one_mul]
    _ ≤ (1 - π)⁻¹ * (1 - u₀) := mul_le_mul_of_nonneg_left hgoal_mul (inv_pos.mpr h1π).le

/-- Equivalence $x_{p,q} < g_{p,q}(x_{p,q}) \iff
(q + \pi - q\pi)^{r+1} r^r < (r - 1)^{r+1}(1 - \pi)(1 - p - q)\pi^r$ for $r \ge 2$ and
$0 < \pi < 1$. -/
theorem negBinInflection_lt_gwGameMap_iff (r : ℕ) (hr : 2 ≤ r) {π : ℝ} (hπ0 : 0 < π)
    (hπ1 : π < 1) {p q : ℝ} (hpq : MemGameParams p q) :
    negBinInflection r π p q <
        gwGameMap (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) π) p q
          (negBinInflection r π p q) ↔
      (q + π - q * π) ^ (r + 1) * (r : ℝ) ^ r <
        ((r : ℝ) - 1) ^ (r + 1) * (1 - π) * (1 - p - q) * π ^ r := by
  rw [negativeBinomial_gwGameMap_inflection r hr hπ0 hπ1 hpq]
  have h1π : 0 < 1 - π := sub_pos.mpr hπ1
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA : 0 < q + π - q * π := q_add_pi_sub_pos hπ0 hπ1 hpq
  have hu₀ : 0 < 1 - (1 - π) * negBinInflection r π p q :=
    one_sub_mul_negBinInflection_pos hr hπ0 hπ1 hpq
  have hu₀_pow := one_sub_mul_negBinInflection_pow hr hπ0 hπ1 hpq
  have hsub_u₀ := one_sub_mul_negBinInflection r hπ1 p q
  set u₀ : ℝ := 1 - (1 - π) * negBinInflection r π p q
  have hAu : (q + π - q * π) * u₀ ^ r = ((r : ℝ) - 1) * (1 - π) * (1 - p - q) * π ^ r := by
    rw [hu₀_pow, mul_div_cancel₀ _ hA.ne']
  rw [show negBinInflection r π p q = (1 - u₀) / (1 - π) by
    rw [negBinInflection_apply, ← hsub_u₀]; ring]
  have hstep1 :
      (1 - u₀) / (1 - π) < ((r : ℝ) * (1 - q) * (1 - π) - 1) / ((1 - π) * ((r : ℝ) - 1)) ↔
        (q + π - q * π) * (r : ℝ) < ((r : ℝ) - 1) * u₀ := by
    rw [div_lt_div_iff₀ h1π (mul_pos h1π hr1)]
    exact ⟨fun h ↦ lt_of_mul_lt_mul_left (a := 1 - π) (by nlinarith) h1π.le, fun h ↦ by nlinarith⟩
  have hLHS : (q + π - q * π) ^ (r + 1) * (r : ℝ) ^ r =
      (q + π - q * π) * ((q + π - q * π) * (r : ℝ)) ^ r := by rw [mul_pow, pow_succ']; ring
  have hRHS : ((r : ℝ) - 1) ^ (r + 1) * (1 - π) * (1 - p - q) * π ^ r =
      (q + π - q * π) * (((r : ℝ) - 1) * u₀) ^ r := by
    calc ((r : ℝ) - 1) ^ (r + 1) * (1 - π) * (1 - p - q) * π ^ r
        = ((r : ℝ) - 1) ^ r * (((r : ℝ) - 1) * (1 - π) * (1 - p - q) * π ^ r) := by
          rw [pow_succ]; ring
      _ = ((r : ℝ) - 1) ^ r * ((q + π - q * π) * u₀ ^ r) := by rw [← hAu]
      _ = (q + π - q * π) * (((r : ℝ) - 1) * u₀) ^ r := by rw [mul_pow]; ring
  rw [hstep1, ← pow_lt_pow_iff_left₀ (mul_pos hA hr_pos).le (mul_pos hr1 hu₀).le
    (by omega : r ≠ 0), hLHS, hRHS, mul_lt_mul_iff_right₀ hA]

/-- When $(q + \pi - q\pi)^{r+1} r^r < (r - 1)^{r+1}(1 - \pi)(1 - p - q)\pi^r$, the inflection
point `negBinInflection r π p q` lies strictly in $(0, 1)$. -/
theorem negBinInflection_mem_Ioo_of_gt (r : ℕ) (hr : 2 ≤ r) {π : ℝ} (hπ0 : 0 < π)
    (hπ1 : π < 1) {p q : ℝ} (hpq : MemGameParams p q)
    (hgt : (q + π - q * π) ^ (r + 1) * (r : ℝ) ^ r <
      ((r : ℝ) - 1) ^ (r + 1) * (1 - π) * (1 - p - q) * π ^ r) :
    negBinInflection r π p q ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨negBinInflection_pos r hr hπ0 hπ1 hpq, ?_⟩
  have hlt := (negBinInflection_lt_gwGameMap_iff r hr hπ0 hπ1 hpq).mpr hgt
  rw [negativeBinomial_gwGameMap_inflection r hr hπ0 hπ1 hpq] at hlt
  have h1π : 0 < 1 - π := sub_pos.mpr hπ1
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    linarith
  have hle1 : ((r : ℝ) * (1 - q) * (1 - π) - 1) / ((1 - π) * ((r : ℝ) - 1)) ≤ 1 := by
    rw [div_le_one (mul_pos h1π hr1)]
    have hq1 : 1 - q ≤ 1 := by linarith [hpq.q_nonneg]
    have hmul : (r : ℝ) * ((1 - q) * (1 - π)) ≤ (r : ℝ) * (1 * (1 - π)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq1 h1π.le) (Nat.cast_nonneg r)
    linarith
  exact hlt.trans_le hle1

/-- Necessary and sufficient condition for the bond percolation game on a
$\mathrm{NegativeBinomial}(r, \pi)$ Galton–Watson tree ($r \ge 1$, $0 < \pi \le 1$) to result in a
draw with probability $0$. -/
theorem negativeBinomial_bondDrawProb_eq_zero_iff (r : ℕ) (hr : 1 ≤ r) {π : ℝ}
    (hπ0 : 0 < π) (hπ1 : π ≤ 1) {p q : ℝ} (hpq : MemGameParams p q) :
    bondDrawProb (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) π) p q = 0 ↔
      ((r : ℝ) - 1) ^ (r + 1) * (1 - π) * (1 - p - q) * π ^ r ≤
        (q + π - q * π) ^ (r + 1) * (r : ℝ) ^ r := by
  let χ := TauCeti.Probability.negativeBinomialMeasure (r : ℝ) π
  have : IsProbabilityMeasure χ :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (Nat.cast_nonneg r) hπ0 hπ1
  rcases eq_or_lt_of_le hπ1 with rfl | hπ_lt
  · have hχ0 : χ.real {0} = 1 := by
      rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero
        (Nat.cast_nonneg r) zero_lt_one le_rfl, Real.one_rpow]
    have hrhs : ((r : ℝ) - 1) ^ (r + 1) * (1 - (1 : ℝ)) * (1 - p - q) * (1 : ℝ) ^ r ≤
        (q + 1 - q * 1) ^ (r + 1) * (r : ℝ) ^ r := by
      simp only [sub_self, mul_zero, zero_mul, mul_one, add_sub_cancel_left, one_pow, one_mul]
      exact pow_nonneg (Nat.cast_nonneg r) r
    exact iff_of_true (bondWinProb_eq_zero_of_zero_eq_one χ hχ0 hpq).2.2 hrhs
  · have hχ0 : χ.real {0} < 1 := by
      rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero
        (Nat.cast_nonneg r) hπ0 hπ_lt.le, Real.rpow_natCast]
      exact pow_lt_one₀ hπ0.le hπ_lt (by omega)
    rcases eq_or_lt_of_le hr with hr_eq | hr2
    · subst hr_eq
      have hrhs : (((1 : ℕ) : ℝ) - 1) ^ (1 + 1) * (1 - π) * (1 - p - q) * π ^ 1 ≤
          (q + π - q * π) ^ (1 + 1) * ((1 : ℕ) : ℝ) ^ 1 := by
        norm_num; exact sq_nonneg _
      have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, deriv ((gwGameMap χ p q)^[2]) x ≤ 1 := by
        intro x hx
        rw [negativeBinomial_deriv_gwGameMap_iter_two 1 le_rfl hπ0 hπ_lt hpq hx,
          negBinAuxF4_apply]
        norm_num
        have hA : 0 < q + π - q * π := q_add_pi_sub_pos hπ0 hπ_lt hpq
        have hu : 0 < 1 - (1 - π) * x := by
          linarith [(abs_lt.mp (abs_one_sub_pi_mul_lt_one_of_mem_Icc hπ0 hπ_lt
            (Ioo_subset_Icc_self hx))).2]
        have hB : 0 < (1 - π) * (1 - p - q) * π :=
          mul_pos (mul_pos (sub_pos.mpr hπ_lt) hpq.safe_pos) hπ0
        have hden : (1 - π) * (1 - p - q) * π <
            (q + π - q * π) * (1 - (1 - π) * x) + (1 - π) * (1 - p - q) * π :=
          lt_add_of_pos_left _ (mul_pos hA hu)
        have hsq : (1 - p - q) ^ 2 * (1 - π) ^ 2 * π ^ 2 <
            ((q + π - q * π) * (1 - (1 - π) * x) + (1 - π) * (1 - p - q) * π) ^ 2 := by
          calc
            (1 - p - q) ^ 2 * (1 - π) ^ 2 * π ^ 2
                = ((1 - π) * (1 - p - q) * π) ^ 2 := by ring
            _ < ((q + π - q * π) * (1 - (1 - π) * x) + (1 - π) * (1 - p - q) * π) ^ 2 :=
                pow_lt_pow_left₀ hden hB.le (by omega)
        exact ((div_lt_one (pow_pos (hB.trans hden) 2)).mpr hsq).le
      exact iff_of_true (bondDrawProb_eq_zero_of_deriv_le_one χ hχ0 hpq hderiv) hrhs
    · have hr2' : 2 ≤ r := hr2
      have hden_pos : 0 < (q + π - q * π) ^ (r + 1) * (r : ℝ) ^ r :=
        mul_pos (pow_pos (q_add_pi_sub_pos hπ0 hπ_lt hpq) _)
          (pow_pos (Nat.cast_pos.mpr (by omega)) _)
      let M : ℝ := (((r : ℝ) - 1) ^ (r + 1) * (1 - π) * (1 - p - q) * π ^ r) /
        ((q + π - q * π) ^ (r + 1) * (r : ℝ) ^ r)
      refine (bondDrawProb_eq_zero_iff_of_inflection χ hχ0 hpq M (negBinInflection r π p q)
        (fun hle ↦ negativeBinomial_deriv_iter_two_le_one r hr2' hπ0 hπ_lt hpq
          ((div_le_one hden_pos).mp hle))
        (fun hgt ↦ ⟨negBinInflection_mem_Ioo_of_gt r hr2' hπ0 hπ_lt hpq
            ((one_lt_div hden_pos).mp hgt),
          negativeBinomial_gwGameMap_iter_two_inflection_le r hr2' hπ0 hπ_lt hpq,
          (negBinInflection_lt_gwGameMap_iff r hr2' hπ0 hπ_lt hpq).mpr
            ((one_lt_div hden_pos).mp hgt)⟩)).trans (div_le_one hden_pos)

/-- Necessary and sufficient condition for the site percolation game on a
$\mathrm{NegativeBinomial}(r, \pi)$ Galton–Watson tree ($r \ge 1$, $0 < \pi \le 1$) to result in a
draw with probability $0$. -/
theorem negativeBinomial_siteDrawProb_eq_zero_iff (r : ℕ) (hr : 1 ≤ r) {π : ℝ}
    (hπ0 : 0 < π) (hπ1 : π ≤ 1) {p q : ℝ} (hpq : MemGameParams p q) :
    siteDrawProb (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) π) p q = 0 ↔
      ((r : ℝ) - 1) ^ (r + 1) * (1 - π) * (1 - p - q) * π ^ r ≤
        (q + π - q * π) ^ (r + 1) * (r : ℝ) ^ r := by
  have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) π) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (Nat.cast_nonneg r) hπ0 hπ1
  exact (siteDrawProb_eq_zero_iff_bondDrawProb_eq_zero _ hpq).trans
    (negativeBinomial_bondDrawProb_eq_zero_iff r hr hπ0 hπ1 hpq)

end NegativeBinomial

/-! ### 3. Geometric offspring distribution -/

section Geometric

/-- For any $\mathrm{Geometric}(\pi)$ offspring distribution with $\pi > 0$, the bond percolation
game draws with probability $0$ across all admissible parameter pairs $(p, q) \in I$. -/
theorem geometric_bondDrawProb_eq_zero (π : unitInterval) (hπ : 0 < (π : ℝ)) {p q : ℝ}
    (hpq : MemGameParams p q) :
    bondDrawProb (ProbabilityTheory.geometricMeasure π) p q = 0 := by
  have hπ_ne : π ≠ 0 := fun h ↦ by simp [h] at hπ
  rw [TauCeti.Probability.geometricMeasure_eq_negativeBinomialMeasure_one π hπ_ne,
    ← Nat.cast_one (R := ℝ), negativeBinomial_bondDrawProb_eq_zero_iff 1 le_rfl hπ π.2.2 hpq]
  norm_num
  exact sq_nonneg _

/-- For any $\mathrm{Geometric}(\pi)$ offspring distribution with $\pi > 0$, the site percolation
game draws with probability $0$ across all admissible parameter pairs $(p, q) \in I$. -/
theorem geometric_siteDrawProb_eq_zero (π : unitInterval) (hπ : 0 < (π : ℝ)) {p q : ℝ}
    (hpq : MemGameParams p q) :
    siteDrawProb (ProbabilityTheory.geometricMeasure π) p q = 0 :=
  (siteDrawProb_eq_zero_iff_bondDrawProb_eq_zero (ProbabilityTheory.geometricMeasure π) hpq).mpr
    (geometric_bondDrawProb_eq_zero π hπ hpq)

end Geometric

/-! ### 4. Offspring distributions supported on `{0, d}` -/

section TwoPointSupport

/-- Canonical $\{0, d\}$-supported offspring measure $(1 - \pi)\delta_0 + \pi \delta_d$ on
$\mathbb{N}$. -/
noncomputable def twoPointOffspringMeasure (d : ℕ) (π : ℝ) : Measure ℕ :=
  ENNReal.ofReal (1 - π) • Measure.dirac 0 + ENNReal.ofReal π • Measure.dirac d

/-- Definitional unfolding of `twoPointOffspringMeasure`. -/
theorem twoPointOffspringMeasure_def (d : ℕ) (π : ℝ) :
    twoPointOffspringMeasure d π =
      ENNReal.ofReal (1 - π) • Measure.dirac 0 + ENNReal.ofReal π • Measure.dirac d := by rfl

/-- `twoPointOffspringMeasure d π` is a probability measure whenever $0 \le \pi \le 1$. -/
theorem isProbabilityMeasure_twoPointOffspringMeasure (d : ℕ) {π : ℝ} (hπ0 : 0 ≤ π)
    (hπ1 : π ≤ 1) : IsProbabilityMeasure (twoPointOffspringMeasure d π) := by
  refine ⟨?_⟩
  rw [twoPointOffspringMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ 0), Measure.dirac_apply_of_mem (mem_univ d),
    smul_eq_mul, mul_one, smul_eq_mul, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hπ1) hπ0,
    sub_add_cancel, ENNReal.ofReal_one]

/-- Mass at $0$ of `twoPointOffspringMeasure d π` when $d \ge 1$ and $0 \le \pi \le 1$. -/
@[simp, grind =]
theorem twoPointOffspringMeasure_real_zero {d : ℕ} (hd : 1 ≤ d) {π : ℝ} (hπ1 : π ≤ 1) :
    (twoPointOffspringMeasure d π).real {0} = 1 - π := by
  have hd0 : d ∉ ({0} : Set ℕ) := by simp [Nat.ne_of_gt hd]
  rw [Measure.real, twoPointOffspringMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_singleton 0),
    Measure.dirac_apply' d (measurableSet_singleton 0), Set.indicator_of_notMem hd0]
  simp [sub_nonneg.mpr hπ1]

/-- Mass at $d$ of `twoPointOffspringMeasure d π` when $d \ge 1$ and $0 \le \pi \le 1$. -/
@[simp, grind =]
theorem twoPointOffspringMeasure_real_d {d : ℕ} (hd : 1 ≤ d) {π : ℝ} (hπ0 : 0 ≤ π) :
    (twoPointOffspringMeasure d π).real {d} = π := by
  have h0d : (0 : ℕ) ∉ ({d} : Set ℕ) := by simp [(Nat.ne_of_gt hd).symm]
  rw [Measure.real, twoPointOffspringMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' 0 (measurableSet_singleton d),
    Measure.dirac_apply_of_mem (mem_singleton d), Set.indicator_of_notMem h0d]
  simp [hπ0]

/-- Any probability measure $\chi$ on $\mathbb{N}$ satisfying $\chi(\{0\}) = 1 - \pi$ and
$\chi(\{d\}) = \pi$ (with $d \ge 1$ and $0 \le \pi \le 1$) equals
`twoPointOffspringMeasure d π`. -/
theorem eq_twoPointOffspringMeasure_of_real_singletons (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {d : ℕ} (hd : 1 ≤ d) {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hχ0 : χ.real {0} = 1 - π) (hχd : χ.real {d} = π) :
    χ = twoPointOffspringMeasure d π := by
  have : IsProbabilityMeasure (twoPointOffspringMeasure d π) :=
    isProbabilityMeasure_twoPointOffspringMeasure d hπ0 hπ1
  have hsum : HasSum (fun m : ℕ ↦ χ.real {m}) 1 := by
    simpa [TauCeti.Probability.pgf_one] using
      TauCeti.Probability.hasSum_pgf χ (t := 1) (by norm_num)
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  by_cases hk0 : k = 0
  · subst hk0; rw [hχ0, twoPointOffspringMeasure_real_zero hd hπ1]
  · by_cases hkd : k = d
    · subst hkd; rw [hχd, twoPointOffspringMeasure_real_d hd hπ0]
    · have hk_zero : χ.real {k} = 0 := by
        have hdisj1 : (0 : ℕ) ∉ ({d, k} : Finset ℕ) := by simp [(Nat.ne_of_gt hd).symm, Ne.symm hk0]
        have hdisj2 : d ∉ ({k} : Finset ℕ) := by simp [Ne.symm hkd]
        have hle := hsum.summable.sum_le_tsum ({0, d, k} : Finset ℕ) fun _ _ ↦ measureReal_nonneg
        rw [Finset.sum_insert hdisj1, Finset.sum_insert hdisj2, Finset.sum_singleton,
          hχ0, hχd, hsum.tsum_eq] at hle
        exact le_antisymm (by linarith) measureReal_nonneg
      have htwo_zero : (twoPointOffspringMeasure d π).real {k} = 0 := by
        have hn0 : (0 : ℕ) ∉ ({k} : Set ℕ) := by simp [Ne.symm hk0]
        have hnd : d ∉ ({k} : Set ℕ) := by simp [Ne.symm hkd]
        rw [Measure.real, twoPointOffspringMeasure_def, add_apply, smul_apply, smul_apply,
          Measure.dirac_apply' 0 (measurableSet_singleton k),
          Measure.dirac_apply' d (measurableSet_singleton k),
          Set.indicator_of_notMem hn0, Set.indicator_of_notMem hnd]
        simp
      rw [hk_zero, htwo_zero]

/-- Probability generating function $G_\chi(x) = (1 - \pi) + \pi x^d$ for any probability measure
$\chi$ on $\mathbb{N}$ with $\chi(\{0\}) = 1 - \pi$ and $\chi(\{d\}) = \pi$. -/
theorem pgf_eq_of_twoPoint_support (χ : Measure ℕ) [IsProbabilityMeasure χ] {d : ℕ}
    (hd : 1 ≤ d) {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hχ0 : χ.real {0} = 1 - π) (hχd : χ.real {d} = π) (x : ℝ) :
    TauCeti.Probability.pgf id χ x = (1 - π) + π * x ^ d := by
  rw [eq_twoPointOffspringMeasure_of_real_singletons χ hd hπ0 hπ1 hχ0 hχd,
    TauCeti.Probability.pgf_def, twoPointOffspringMeasure_def]
  simp only [id_eq]
  have hint0 : Integrable (fun ω : ℕ ↦ x ^ ω) (ENNReal.ofReal (1 - π) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hintd : Integrable (fun ω : ℕ ↦ x ^ ω) (ENNReal.ofReal π • Measure.dirac d) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hint0 hintd, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hπ1), ENNReal.toReal_ofReal hπ0]

/-- Inflection point $x_{p,q}$ for the $\{0, d\}$-supported bond percolation game. -/
noncomputable def twoPointInflection (d : ℕ) (π p q : ℝ) : ℝ :=
  ((π * (1 - q) + p * (1 - π)) / ((1 - p - q) * π * (d + 1 : ℝ))) ^ ((1 : ℝ) / (d : ℝ))

/-- Definitional unfolding of `twoPointInflection`. -/
theorem twoPointInflection_def :
    twoPointInflection = fun (d : ℕ) (π p q : ℝ) ↦
      ((π * (1 - q) + p * (1 - π)) / ((1 - p - q) * π * (d + 1 : ℝ))) ^
        ((1 : ℝ) / (d : ℝ)) := by rfl

/-- Pointwise evaluation of `twoPointInflection`. -/
@[simp, grind =]
theorem twoPointInflection_apply (d : ℕ) (π p q : ℝ) :
    twoPointInflection d π p q =
      ((π * (1 - q) + p * (1 - π)) / ((1 - p - q) * π * (d + 1 : ℝ))) ^
        ((1 : ℝ) / (d : ℝ)) := by rfl

/-- Auxiliary polynomial $f_6(x) = (\pi(1 - q) + p(1 - \pi)) x - (1 - p - q)\pi x^{d+1}$ governing
the derivative of $g_{p,q}^{(2)}$ for $\{0, d\}$-supported offspring distributions. -/
def twoPointAuxF6 (d : ℕ) (π p q x : ℝ) : ℝ :=
  (π * (1 - q) + p * (1 - π)) * x - (1 - p - q) * π * x ^ (d + 1)

/-- Definitional unfolding of `twoPointAuxF6`. -/
theorem twoPointAuxF6_def (d : ℕ) (π p q : ℝ) :
    twoPointAuxF6 d π p q = fun x ↦
      (π * (1 - q) + p * (1 - π)) * x - (1 - p - q) * π * x ^ (d + 1) := by rfl

/-- Pointwise evaluation of `twoPointAuxF6`. -/
@[simp, grind =]
theorem twoPointAuxF6_apply (d : ℕ) (π p q x : ℝ) :
    twoPointAuxF6 d π p q x =
      (π * (1 - q) + p * (1 - π)) * x - (1 - p - q) * π * x ^ (d + 1) := by rfl

/-- Auxiliary function $f_7(x)$ used to establish $g_{p,q}^{(2)}(x_{p,q}) \le x_{p,q}$ in the
$\{0, d\}$-supported analysis. -/
noncomputable def twoPointAuxF7 (d : ℕ) (π p q x : ℝ) : ℝ :=
  x ^ (-(1 : ℝ) / (d : ℝ)) * (1 - p - q) ^ (-(1 : ℝ) / (d : ℝ)) *
    π ^ (-(1 : ℝ) / (d : ℝ)) * (d + 1 : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) +
    (1 - p - q) * π * (d : ℝ) ^ d * x * ((d + 1 : ℝ) ^ d)⁻¹

/-- Definitional unfolding of `twoPointAuxF7`. -/
theorem twoPointAuxF7_def (d : ℕ) (π p q : ℝ) :
    twoPointAuxF7 d π p q = fun x ↦
      x ^ (-(1 : ℝ) / (d : ℝ)) * (1 - p - q) ^ (-(1 : ℝ) / (d : ℝ)) *
        π ^ (-(1 : ℝ) / (d : ℝ)) * (d + 1 : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) +
        (1 - p - q) * π * (d : ℝ) ^ d * x * ((d + 1 : ℝ) ^ d)⁻¹ := by rfl

/-- Pointwise evaluation of `twoPointAuxF7`. -/
@[simp, grind =]
theorem twoPointAuxF7_apply (d : ℕ) (π p q x : ℝ) :
    twoPointAuxF7 d π p q x =
      x ^ (-(1 : ℝ) / (d : ℝ)) * (1 - p - q) ^ (-(1 : ℝ) / (d : ℝ)) *
        π ^ (-(1 : ℝ) / (d : ℝ)) * (d + 1 : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) +
        (1 - p - q) * π * (d : ℝ) ^ d * x * ((d + 1 : ℝ) ^ d)⁻¹ := by rfl

private lemma twoPointConst_pos {π p q : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hpq : MemGameParams p q) : 0 < π * (1 - q) + p * (1 - π) := by
  nlinarith [mul_pos hπ0 hpq.one_sub_q_pos, mul_nonneg hpq.p_nonneg (sub_pos.mpr hπ1).le]

private lemma twoPointConst_lt_one {π p q : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hpq : MemGameParams p q) : π * (1 - q) + p * (1 - π) < 1 := by
  nlinarith [mul_pos hpq.one_sub_p_pos (sub_pos.mpr hπ1), mul_nonneg hπ0.le hpq.q_nonneg]

private lemma twoPointInflection_pos (d : ℕ) {π p q : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hpq : MemGameParams p q) : 0 < twoPointInflection d π p q := by
  rw [twoPointInflection_apply]
  have hd1 : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  exact Real.rpow_pos_of_pos
    (div_pos (twoPointConst_pos hπ0 hπ1 hpq) (mul_pos (mul_pos hpq.safe_pos hπ0) hd1)) _

private lemma twoPointInflection_pow (d : ℕ) (hd : 1 ≤ d) {π p q : ℝ} (hπ0 : 0 < π)
    (hπ1 : π < 1) (hpq : MemGameParams p q) :
    (twoPointInflection d π p q) ^ d =
      (π * (1 - q) + p * (1 - π)) / ((1 - p - q) * π * (d + 1 : ℝ)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hpos : 0 < (π * (1 - q) + p * (1 - π)) / ((1 - p - q) * π * (d + 1 : ℝ)) :=
    div_pos (twoPointConst_pos hπ0 hπ1 hpq) (mul_pos (mul_pos hpq.safe_pos hπ0) hd1)
  rw [twoPointInflection_apply, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
    one_div_mul_cancel hd_ne, Real.rpow_one]

/-- Explicit polynomial formula $g_{p,q}(x) = \pi(1 - q) + p(1 - \pi) - (1 - p - q)\pi x^d$ for
any $\{0, d\}$-supported offspring distribution. -/
theorem twoPoint_gwGameMap_eq (χ : Measure ℕ) [IsProbabilityMeasure χ] {d : ℕ} (hd : 1 ≤ d)
    {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hχ0 : χ.real {0} = 1 - π) (hχd : χ.real {d} = π)
    (p q x : ℝ) :
    gwGameMap χ p q x = π * (1 - q) + p * (1 - π) - (1 - p - q) * π * x ^ d := by
  rw [gwGameMap_apply, pgf_eq_of_twoPoint_support χ hd hπ0 hπ1 hχ0 hχd x]; ring

private lemma hasDerivAt_twoPoint_gwGameMap (χ : Measure ℕ) [IsProbabilityMeasure χ] {d : ℕ}
    (hd : 1 ≤ d) {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hχ0 : χ.real {0} = 1 - π) (hχd : χ.real {d} = π) (p q x : ℝ) :
    HasDerivAt (gwGameMap χ p q) (-(1 - p - q) * π * (d : ℝ) * x ^ (d - 1)) x := by
  rw [funext (twoPoint_gwGameMap_eq χ hd hπ0 hπ1 hχ0 hχd p q)]
  refine (((hasDerivAt_pow d x).const_mul ((1 - p - q) * π)).const_sub
    (π * (1 - q) + p * (1 - π))).congr_deriv (by ring)

/-- Derivative $g'_{p,q}(x) = -(1 - p - q)\pi d x^{d - 1}$ for any $\{0, d\}$-supported offspring
distribution. -/
theorem twoPoint_deriv_gwGameMap (χ : Measure ℕ) [IsProbabilityMeasure χ] {d : ℕ} (hd : 1 ≤ d)
    {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hχ0 : χ.real {0} = 1 - π) (hχd : χ.real {d} = π)
    (p q x : ℝ) :
    deriv (gwGameMap χ p q) x = -(1 - p - q) * π * (d : ℝ) * x ^ (d - 1) :=
  (hasDerivAt_twoPoint_gwGameMap χ hd hπ0 hπ1 hχ0 hχd p q x).deriv

/-- Derivative of `(gwGameMap χ p q)^[2]` for any $\{0, d\}$-supported offspring distribution. -/
theorem twoPoint_deriv_gwGameMap_iter_two (χ : Measure ℕ) [IsProbabilityMeasure χ] {d : ℕ}
    (hd : 2 ≤ d) {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (hχ0 : χ.real {0} = 1 - π) (hχd : χ.real {d} = π) (p q x : ℝ) :
    deriv ((gwGameMap χ p q)^[2]) x =
      (1 - p - q) ^ 2 * π ^ 2 * (d : ℝ) ^ 2 * (twoPointAuxF6 d π p q x) ^ (d - 1) := by
  have hcomp : HasDerivAt ((gwGameMap χ p q)^[2]) _ x :=
    (hasDerivAt_twoPoint_gwGameMap χ (by omega) hπ0 hπ1 hχ0 hχd p q (gwGameMap χ p q x)).comp x
      (hasDerivAt_twoPoint_gwGameMap χ (by omega) hπ0 hπ1 hχ0 hχd p q x)
  rw [hcomp.deriv, twoPoint_gwGameMap_eq χ (by omega) hπ0 hπ1 hχ0 hχd p q x, twoPointAuxF6_apply]
  have hmul : (π * (1 - q) + p * (1 - π) - (1 - p - q) * π * x ^ d) * x =
      (π * (1 - q) + p * (1 - π)) * x - (1 - p - q) * π * x ^ (d + 1) := by rw [pow_succ]; ring
  rw [← hmul, mul_pow]; ring

private lemma hasDerivAt_twoPointAuxF6 (d : ℕ) (π p q x : ℝ) :
    HasDerivAt (twoPointAuxF6 d π p q)
      (π * (1 - q) + p * (1 - π) - (1 - p - q) * π * (d + 1 : ℝ) * x ^ d) x := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ (π * (1 - q) + p * (1 - π)) * t)
      (π * (1 - q) + p * (1 - π)) x := by
    simpa using (hasDerivAt_id x).const_mul (π * (1 - q) + p * (1 - π))
  have hd2 := (hasDerivAt_pow (d + 1) x).const_mul ((1 - p - q) * π)
  have hfun : (fun t : ℝ ↦ (π * (1 - q) + p * (1 - π)) * t -
      (1 - p - q) * π * t ^ (d + 1)) = twoPointAuxF6 d π p q := by ext t; rfl
  refine ((hd1.sub hd2).congr_deriv ?_).congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun.symm)
  push_cast; ring

/-- Derivative formula for $f_6$. -/
theorem deriv_twoPointAuxF6 (d : ℕ) (π p q x : ℝ) :
    deriv (twoPointAuxF6 d π p q) x =
      π * (1 - q) + p * (1 - π) - (1 - p - q) * π * (d + 1 : ℝ) * x ^ d :=
  (hasDerivAt_twoPointAuxF6 d π p q x).deriv

/-- Sign characterization of $f_6'(x)$ on $[0, \infty)$: $f_6'(x) > 0 \iff x < x_{p,q}$. -/
theorem deriv_twoPointAuxF6_pos_iff (d : ℕ) (hd : 2 ≤ d) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    {p q : ℝ} (hpq : MemGameParams p q) {x : ℝ} (hx : 0 ≤ x) :
    0 < deriv (twoPointAuxF6 d π p q) x ↔ x < twoPointInflection d π p q := by
  rw [deriv_twoPointAuxF6]
  have hden : 0 < (1 - p - q) * π * (d + 1 : ℝ) :=
    mul_pos (mul_pos hpq.safe_pos hπ0) (by positivity)
  have hx0_pos := twoPointInflection_pos d hπ0 hπ1 hpq
  have hstep :
      0 < π * (1 - q) + p * (1 - π) - (1 - p - q) * π * (d + 1 : ℝ) * x ^ d ↔
        x ^ d < (twoPointInflection d π p q) ^ d := by
    rw [twoPointInflection_pow d (by omega) hπ0 hπ1 hpq, lt_div_iff₀ hden]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hstep, pow_lt_pow_iff_left₀ hx hx0_pos.le (by omega : d ≠ 0)]

/-- Maximum of $f_6$ on $[0, \infty)$ is attained at `twoPointInflection d π p q`. -/
theorem twoPointAuxF6_le_inflection (d : ℕ) (hd : 2 ≤ d) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    {p q : ℝ} (hpq : MemGameParams p q) {x : ℝ} (hx : 0 ≤ x) :
    twoPointAuxF6 d π p q x ≤ twoPointAuxF6 d π p q (twoPointInflection d π p q) := by
  let x₀ := twoPointInflection d π p q
  have hx0_pos := twoPointInflection_pos d hπ0 hπ1 hpq
  have hdiff : ∀ t : ℝ, DifferentiableAt ℝ (twoPointAuxF6 d π p q) t :=
    fun t ↦ (hasDerivAt_twoPointAuxF6 d π p q t).differentiableAt
  rcases le_total x x₀ with hle | hge
  · exact monotoneOn_of_deriv_nonneg (convex_Icc x x₀)
      (fun t _ ↦ (hdiff t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdiff t).differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact ((deriv_twoPointAuxF6_pos_iff d hd hπ0 hπ1 hpq (hx.trans ht.1.le)).mpr ht.2).le)
      ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  · exact antitoneOn_of_deriv_nonpos (convex_Icc x₀ x)
      (fun t _ ↦ (hdiff t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hdiff t).differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact not_lt.mp fun hpos ↦ not_lt_of_gt ht.1
          ((deriv_twoPointAuxF6_pos_iff d hd hπ0 hπ1 hpq
            (hx0_pos.le.trans ht.1.le)).mp hpos))
      ⟨le_rfl, hge⟩ ⟨hge, le_rfl⟩ hge

private lemma twoPoint_iter_two_pow_le {d : ℕ} (hd : 2 ≤ d) {C S x₀ : ℝ} (hC : 0 < C)
    (hS : 0 < S) (hx₀ : x₀ ^ d = C / (S * (d + 1 : ℝ)))
    (hcond : S * (d : ℝ) ^ d * C ^ (d - 1) ≤ (d + 1 : ℝ) ^ (d - 1)) :
    (S ^ 2 * (d : ℝ) ^ 2 * ((d : ℝ) / (d + 1 : ℝ) * C * x₀) ^ (d - 1)) ^ d ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hx₀_d : ((d : ℝ) / (d + 1 : ℝ) * C * x₀) ^ d =
      (d : ℝ) ^ d * C ^ (d + 1) / (S * (d + 1 : ℝ) ^ (d + 1)) := by
    rw [mul_pow, mul_pow, div_pow, hx₀, pow_succ C d, pow_succ (d + 1 : ℝ) d]
    field_simp [hS.ne', hd1_pos.ne', pow_ne_zero d hd1_pos.ne']
  have hS_e : (S ^ 2) ^ d = S ^ (d - 1) * S ^ (d + 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hd_e : ((d : ℝ) ^ 2) ^ d * ((d : ℝ) ^ d) ^ (d - 1) = ((d : ℝ) ^ d) ^ (d + 1) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]; congr 1
    have : 2 * d + d * (d - 1) = d * (2 + (d - 1)) := by ring
    rw [this]; congr 1; omega
  have hC_e : (C ^ (d + 1)) ^ (d - 1) = (C ^ (d - 1)) ^ (d + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]
  have hd1_e : ((d + 1 : ℝ) ^ (d + 1)) ^ (d - 1) = ((d + 1 : ℝ) ^ (d - 1)) ^ (d + 1) := by
    rw [← pow_mul, mul_comm, pow_mul]
  rw [mul_pow, mul_pow, ← pow_mul (_ : ℝ) (d - 1) d, mul_comm (d - 1) d, pow_mul, hx₀_d,
    div_pow, mul_pow ((d : ℝ) ^ d) (C ^ (d + 1)), mul_pow S ((d + 1 : ℝ) ^ (d + 1)),
    hS_e, hC_e, hd1_e]
  have hrearr :
      S ^ (d - 1) * S ^ (d + 1) * ((d : ℝ) ^ 2) ^ d *
          (((d : ℝ) ^ d) ^ (d - 1) * (C ^ (d - 1)) ^ (d + 1) /
            (S ^ (d - 1) * ((d + 1 : ℝ) ^ (d - 1)) ^ (d + 1))) =
        (S ^ (d + 1) * (((d : ℝ) ^ 2) ^ d * ((d : ℝ) ^ d) ^ (d - 1)) * (C ^ (d - 1)) ^ (d + 1)) /
          ((d + 1 : ℝ) ^ (d - 1)) ^ (d + 1) := by
    calc
      _ = (S ^ (d - 1) * (S ^ (d + 1) * (((d : ℝ) ^ 2) ^ d * ((d : ℝ) ^ d) ^ (d - 1)) *
            (C ^ (d - 1)) ^ (d + 1))) /
            (S ^ (d - 1) * ((d + 1 : ℝ) ^ (d - 1)) ^ (d + 1)) := by ring
      _ = (S ^ (d + 1) * (((d : ℝ) ^ 2) ^ d * ((d : ℝ) ^ d) ^ (d - 1)) *
            (C ^ (d - 1)) ^ (d + 1)) / ((d + 1 : ℝ) ^ (d - 1)) ^ (d + 1) :=
          mul_div_mul_left _ _ (pow_ne_zero _ hS.ne')
  rw [hrearr, hd_e, ← mul_pow, ← mul_pow, div_le_one (pow_pos (pow_pos hd1_pos _) _)]
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg hS.le (pow_nonneg hd_pos.le d))
    (pow_nonneg hC.le _)) hcond (d + 1)

/-- When $(1 - p - q)\pi (\pi(1 - q) + p(1 - \pi))^{d-1} \le (d + 1)^{d-1} / d^d$, the derivative
of `(gwGameMap χ p q)^[2]` is bounded above by $1$ across $(0, 1)$. -/
theorem twoPoint_deriv_iter_two_le_one (χ : Measure ℕ) [IsProbabilityMeasure χ] {d : ℕ}
    (hd : 2 ≤ d) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hχ0 : χ.real {0} = 1 - π) (hχd : χ.real {d} = π) {p q : ℝ} (hpq : MemGameParams p q)
    (hcond : (1 - p - q) * π * (π * (1 - q) + p * (1 - π)) ^ (d - 1) ≤
      (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d) :
    ∀ x ∈ Ioo (0 : ℝ) 1, deriv ((gwGameMap χ p q)^[2]) x ≤ 1 := by
  intro x hx
  rw [twoPoint_deriv_gwGameMap_iter_two χ hd hπ0.le hπ1.le hχ0 hχd p q x]
  have hgx_pos : 0 < gwGameMap χ p q x := (mapsTo_gwGameMap_Ioo χ (by linarith) hpq hx).1
  rw [twoPoint_gwGameMap_eq χ (by omega) hπ0.le hπ1.le hχ0 hχd p q x] at hgx_pos
  have hf6_pos : 0 < twoPointAuxF6 d π p q x := by
    rw [twoPointAuxF6_apply,
      show (π * (1 - q) + p * (1 - π)) * x - (1 - p - q) * π * x ^ (d + 1) =
        (π * (1 - q) + p * (1 - π) - (1 - p - q) * π * x ^ d) * x by rw [pow_succ]; ring]
    exact mul_pos hgx_pos hx.1
  have hf6_le := twoPointAuxF6_le_inflection d hd hπ0 hπ1 hpq hx.1.le
  let C : ℝ := π * (1 - q) + p * (1 - π)
  let S : ℝ := (1 - p - q) * π
  have hC : 0 < C := twoPointConst_pos hπ0 hπ1 hpq
  have hS : 0 < S := mul_pos hpq.safe_pos hπ0
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  let x₀ := twoPointInflection d π p q
  have hx₀_pow : x₀ ^ d = C / (S * (d + 1 : ℝ)) :=
    twoPointInflection_pow d (by omega) hπ0 hπ1 hpq
  have hf6_x₀ : twoPointAuxF6 d π p q x₀ = (d : ℝ) / (d + 1 : ℝ) * C * x₀ := by
    rw [twoPointAuxF6_apply, pow_succ]
    change C * x₀ - S * (x₀ ^ d * x₀) = (d : ℝ) / (d + 1 : ℝ) * C * x₀
    rw [hx₀_pow]; field_simp [hS.ne', hd1_pos.ne']; ring
  have hcond' : S * (d : ℝ) ^ d * C ^ (d - 1) ≤ (d + 1 : ℝ) ^ (d - 1) := by
    have h := (le_div_iff₀ (pow_pos hd_pos d)).mp hcond
    dsimp only [S, C]; linarith
  have hpow_d :
      ((1 - p - q) ^ 2 * π ^ 2 * (d : ℝ) ^ 2 * (twoPointAuxF6 d π p q x₀) ^ (d - 1)) ^ d ≤ 1 := by
    rw [show (1 - p - q) ^ 2 * π ^ 2 = S ^ 2 by dsimp only [S]; ring, hf6_x₀]
    exact twoPoint_iter_two_pow_le hd hC hS hx₀_pow hcond'
  have hnn : 0 ≤ (1 - p - q) ^ 2 * π ^ 2 * (d : ℝ) ^ 2 *
      (twoPointAuxF6 d π p q x₀) ^ (d - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      (pow_nonneg (hf6_pos.le.trans hf6_le) _)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf6_pos.le hf6_le (d - 1))
    (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))).trans
    ((pow_le_pow_iff_left₀ hnn zero_le_one (by omega : d ≠ 0)).mp (by simpa using hpow_d))

/-- Sharp lower bound $1 \le f_7(x)$ for all $x > 0$, $d \ge 2$, $0 < \pi < 1$, and admissible
$(p, q) \in I$. -/
theorem one_le_twoPointAuxF7 (d : ℕ) (hd : 2 ≤ d) {π : ℝ} (hπ0 : 0 < π) {p q : ℝ}
    (hpq : MemGameParams p q) {x : ℝ} (hx : 0 < x) :
    1 ≤ twoPointAuxF7 d π p q x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  let B : ℝ := x * (1 - p - q) * π * (d + 1 : ℝ)
  have hB : 0 < B := mul_pos (mul_pos (mul_pos hx hpq.safe_pos) hπ0) hd1_pos
  let w : ℝ := B ^ (-(1 : ℝ) / (d : ℝ))
  have hw_pos : 0 < w := Real.rpow_pos_of_pos hB _
  have hw_pow : w ^ d = B⁻¹ := by
    dsimp only [w]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le, neg_div, neg_mul,
      one_div_mul_cancel hd_pos.ne', Real.rpow_neg_one]
  let u : ℝ := (d + 1 : ℝ) / (d : ℝ) * w
  have hu_pos : 0 < u := mul_pos (div_pos hd1_pos hd_pos) hw_pos
  have hpoly := pow_sub_mul_add_nonneg (inv_pos.mpr hu_pos).le (show 1 ≤ d + 1 by omega)
  have hterm1 :
      x ^ (-(1 : ℝ) / (d : ℝ)) * (1 - p - q) ^ (-(1 : ℝ) / (d : ℝ)) *
        π ^ (-(1 : ℝ) / (d : ℝ)) * (d + 1 : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) =
      (d : ℝ) / (d + 1 : ℝ) * u := by
    rw [← Real.mul_rpow hx.le hpq.safe_pos.le,
      ← Real.mul_rpow (mul_pos hx hpq.safe_pos).le hπ0.le,
      ← Real.mul_rpow (mul_pos (mul_pos hx hpq.safe_pos) hπ0).le hd1_pos.le]
    dsimp only [u, w, B]
    field_simp [hd_pos.ne', hd1_pos.ne']
  have hterm2 :
      (1 - p - q) * π * (d : ℝ) ^ d * x * ((d + 1 : ℝ) ^ d)⁻¹ =
        ((d + 1 : ℝ) * u ^ d)⁻¹ := by
    have hud : u ^ d = (d + 1 : ℝ) ^ d / (d : ℝ) ^ d * B⁻¹ := by
      dsimp only [u]; rw [mul_pow, div_pow, hw_pow]
    rw [hud]; dsimp only [B]
    field_simp [hx.ne', hpq.safe_pos.ne', hπ0.ne', hd_pos.ne', hd1_pos.ne',
      pow_ne_zero d hd_pos.ne', pow_ne_zero d hd1_pos.ne']
  rw [twoPointAuxF7_apply, hterm1, hterm2]
  have hdiff_eq :
      (d : ℝ) / (d + 1 : ℝ) * u + ((d + 1 : ℝ) * u ^ d)⁻¹ - 1 =
        u ^ (d + 1) * ((u⁻¹) ^ (d + 1) - ((d + 1 : ℕ) : ℝ) * u⁻¹ + (((d + 1 : ℕ) : ℝ) - 1)) /
          ((d + 1 : ℝ) * u ^ d) := by
    push_cast; rw [inv_pow, pow_succ u d]
    field_simp [hu_pos.ne', pow_ne_zero d hu_pos.ne', hd1_pos.ne']
    ring
  linarith [show 0 ≤ (d : ℝ) / (d + 1 : ℝ) * u + ((d + 1 : ℝ) * u ^ d)⁻¹ - 1 from
    hdiff_eq ▸ div_nonneg (mul_nonneg (pow_nonneg hu_pos.le _) hpoly)
      (mul_nonneg hd1_pos.le (pow_nonneg hu_pos.le _))]

/-- Evaluation $g_{p,q}(x_{p,q}) = \frac{d(\pi(1 - q) + p(1 - \pi))}{d + 1}$ at
`twoPointInflection d π p q`. -/
theorem twoPoint_gwGameMap_inflection (χ : Measure ℕ) [IsProbabilityMeasure χ] {d : ℕ}
    (hd : 2 ≤ d) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hχ0 : χ.real {0} = 1 - π) (hχd : χ.real {d} = π) {p q : ℝ} (hpq : MemGameParams p q) :
    gwGameMap χ p q (twoPointInflection d π p q) =
      (d : ℝ) * (π * (1 - q) + p * (1 - π)) / (d + 1 : ℝ) := by
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  rw [twoPoint_gwGameMap_eq χ (by omega) hπ0.le hπ1.le hχ0 hχd p q,
    twoPointInflection_pow d (by omega) hπ0 hπ1 hpq]
  field_simp [hpq.safe_pos.ne', hπ0.ne', hd1_pos.ne']; ring

/-- Inequality $g_{p,q}^{(2)}(x_{p,q}) \le x_{p,q}$ for all admissible $(p, q) \in I$ in the
$\{0, d\}$-supported bond percolation game. -/
theorem twoPoint_gwGameMap_iter_two_inflection_le (χ : Measure ℕ) [IsProbabilityMeasure χ]
    {d : ℕ} (hd : 2 ≤ d) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hχ0 : χ.real {0} = 1 - π) (hχd : χ.real {d} = π) {p q : ℝ} (hpq : MemGameParams p q) :
    (gwGameMap χ p q)^[2] (twoPointInflection d π p q) ≤ twoPointInflection d π p q := by
  let C : ℝ := π * (1 - q) + p * (1 - π)
  have hC : 0 < C := twoPointConst_pos hπ0 hπ1 hpq
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  rw [gwGameMap_iter_two_apply, twoPoint_gwGameMap_inflection χ hd hπ0 hπ1 hχ0 hχd hpq,
    twoPoint_gwGameMap_eq χ (by omega) hπ0.le hπ1.le hχ0 hχd p q]
  have hf7 := one_le_twoPointAuxF7 d hd hπ0 hpq (pow_pos hC (d - 1))
  rw [twoPointAuxF7_apply] at hf7
  have hC1 : (C ^ (d - 1)) ^ (-(1 : ℝ) / (d : ℝ)) = C ^ ((1 : ℝ) / (d : ℝ)) / C := by
    rw [← Real.rpow_natCast C (d - 1), ← Real.rpow_mul hC.le,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hexp : ((d : ℝ) - 1) * (-(1 : ℝ) / (d : ℝ)) = (1 : ℝ) / (d : ℝ) - 1 := by
      field_simp [hd_pos.ne']; ring
    rw [hexp, Real.rpow_sub hC, Real.rpow_one]
  have hden_pos : 0 < (1 - p - q) * π * (d + 1 : ℝ) :=
    mul_pos (mul_pos hpq.safe_pos hπ0) hd1_pos
  have hden :
      (1 - p - q) ^ (-(1 : ℝ) / (d : ℝ)) * π ^ (-(1 : ℝ) / (d : ℝ)) *
        (d + 1 : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) =
      (((1 - p - q) * π * (d + 1 : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ := by
    rw [← Real.mul_rpow hpq.safe_pos.le hπ0.le,
      ← Real.mul_rpow (mul_pos hpq.safe_pos hπ0).le hd1_pos.le, neg_div,
      Real.rpow_neg hden_pos.le]
  have hpow_rpow :
      (C ^ (d - 1)) ^ (-(1 : ℝ) / (d : ℝ)) * (1 - p - q) ^ (-(1 : ℝ) / (d : ℝ)) *
        π ^ (-(1 : ℝ) / (d : ℝ)) * (d + 1 : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) =
      twoPointInflection d π p q / C := by
    calc
      _ = (C ^ ((1 : ℝ) / (d : ℝ)) /
            ((1 - p - q) * π * (d + 1 : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) / C := by
        linear_combination ((1 - p - q) ^ (-(1 : ℝ) / (d : ℝ)) * π ^ (-(1 : ℝ) / (d : ℝ)) *
          (d + 1 : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) * hC1 + (C ^ ((1 : ℝ) / (d : ℝ)) / C) * hden
      _ = twoPointInflection d π p q / C := by
        rw [← Real.div_rpow hC.le hden_pos.le, twoPointInflection_apply]
  rw [hpow_rpow] at hf7
  have hmulC := mul_le_mul_of_nonneg_right hf7 hC.le
  have hC_pow : C ^ (d - 1) * C = C ^ d := by rw [← pow_succ]; congr 1; omega
  have hrhs :
      (twoPointInflection d π p q / C +
        (1 - p - q) * π * (d : ℝ) ^ d * C ^ (d - 1) * ((d + 1 : ℝ) ^ d)⁻¹) * C =
      twoPointInflection d π p q +
        (1 - p - q) * π * ((d : ℝ) * C / (d + 1 : ℝ)) ^ d := by
    rw [add_mul, div_mul_cancel₀ _ hC.ne', div_pow, mul_pow]
    have h1 : (1 - p - q) * π * (d : ℝ) ^ d * C ^ (d - 1) * ((d + 1 : ℝ) ^ d)⁻¹ * C =
        (1 - p - q) * π * ((d : ℝ) ^ d * (C ^ (d - 1) * C)) * ((d + 1 : ℝ) ^ d)⁻¹ := by ring
    rw [h1, hC_pow, div_eq_mul_inv, mul_assoc]
  change C - (1 - p - q) * π * ((d : ℝ) * C / (d + 1 : ℝ)) ^ d ≤ twoPointInflection d π p q
  linarith

/-- When $(d + 1)^{d-1} / d^d < (1 - p - q)\pi (\pi(1 - q) + p(1 - \pi))^{d-1}$, the inflection
point `twoPointInflection d π p q` lies strictly in $(0, 1)$. -/
theorem twoPointInflection_mem_Ioo_of_gt {d : ℕ} (hd : 2 ≤ d) {π : ℝ} (hπ0 : 0 < π)
    (hπ1 : π < 1) {p q : ℝ} (hpq : MemGameParams p q)
    (hgt : (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d <
      (1 - p - q) * π * (π * (1 - q) + p * (1 - π)) ^ (d - 1)) :
    twoPointInflection d π p q ∈ Ioo (0 : ℝ) 1 := by
  have hx0_pos := twoPointInflection_pos d hπ0 hπ1 hpq
  refine ⟨hx0_pos, ?_⟩
  let C : ℝ := π * (1 - q) + p * (1 - π)
  have hC_pos : 0 < C := twoPointConst_pos hπ0 hπ1 hpq
  have hC_lt : C < 1 := twoPointConst_lt_one hπ0 hπ1 hpq
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have h1_lt : 1 < (d + 1 : ℝ) ^ d / (d : ℝ) ^ d :=
    (one_lt_div (pow_pos hd_pos d)).mpr (pow_lt_pow_left₀ (by linarith) hd_pos.le (by omega))
  have hCd_lt : C * C ^ (d - 1) < (1 - p - q) * π * (d + 1 : ℝ) * C ^ (d - 1) := by
    have hC_pow : C * C ^ (d - 1) = C ^ d := by rw [mul_comm, ← pow_succ]; congr 1; omega
    have hd1_pow : (d + 1 : ℝ) * (d + 1 : ℝ) ^ (d - 1) = (d + 1 : ℝ) ^ d := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    calc
      C * C ^ (d - 1) = C ^ d := hC_pow
      _ < 1 := pow_lt_one₀ hC_pos.le hC_lt (by omega)
      _ < (d + 1 : ℝ) ^ d / (d : ℝ) ^ d := h1_lt
      _ = (d + 1 : ℝ) * ((d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d) := by rw [← mul_div_assoc, hd1_pow]
      _ < (d + 1 : ℝ) * ((1 - p - q) * π * C ^ (d - 1)) := mul_lt_mul_of_pos_left hgt hd1_pos
      _ = (1 - p - q) * π * (d + 1 : ℝ) * C ^ (d - 1) := by ring
  have hC_lt_den : C < (1 - p - q) * π * (d + 1 : ℝ) :=
    lt_of_mul_lt_mul_right hCd_lt (pow_pos hC_pos (d - 1)).le
  have hx0_pow_lt : (twoPointInflection d π p q) ^ d < 1 ^ d := by
    rw [one_pow, twoPointInflection_pow d (by omega) hπ0 hπ1 hpq,
      div_lt_one (mul_pos (mul_pos hpq.safe_pos hπ0) hd1_pos)]
    exact hC_lt_den
  exact (pow_lt_pow_iff_left₀ hx0_pos.le zero_le_one (by omega : d ≠ 0)).mp hx0_pow_lt

/-- Equivalence $x_{p,q} < g_{p,q}(x_{p,q}) \iff
(d + 1)^{d-1} / d^d < (1 - p - q)\pi (\pi(1 - q) + p(1 - \pi))^{d-1}$ for $\{0, d\}$-supported
offspring distributions. -/
theorem twoPointInflection_lt_gwGameMap_iff (χ : Measure ℕ) [IsProbabilityMeasure χ] {d : ℕ}
    (hd : 2 ≤ d) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hχ0 : χ.real {0} = 1 - π) (hχd : χ.real {d} = π) {p q : ℝ} (hpq : MemGameParams p q) :
    twoPointInflection d π p q < gwGameMap χ p q (twoPointInflection d π p q) ↔
      (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d <
        (1 - p - q) * π * (π * (1 - q) + p * (1 - π)) ^ (d - 1) := by
  rw [twoPoint_gwGameMap_inflection χ hd hπ0 hπ1 hχ0 hχd hpq]
  let C : ℝ := π * (1 - q) + p * (1 - π)
  have hC : 0 < C := twoPointConst_pos hπ0 hπ1 hpq
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
  have hx0_pos := twoPointInflection_pos d hπ0 hπ1 hpq
  rw [← pow_lt_pow_iff_left₀ hx0_pos.le (div_pos (mul_pos hd_pos hC) hd1_pos).le
    (by omega : d ≠ 0), twoPointInflection_pow d (by omega) hπ0 hπ1 hpq, div_pow, mul_pow]
  have hC_pow : C ^ d = C * C ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
  have hd1_pow : (d + 1 : ℝ) ^ d = (d + 1 : ℝ) * (d + 1 : ℝ) ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  change C / ((1 - p - q) * π * (d + 1 : ℝ)) < (d : ℝ) ^ d * C ^ d / (d + 1 : ℝ) ^ d ↔
    (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d < (1 - p - q) * π * C ^ (d - 1)
  rw [hC_pow, hd1_pow, div_lt_div_iff₀ (mul_pos (mul_pos hpq.safe_pos hπ0) hd1_pos)
    (mul_pos hd1_pos (pow_pos hd1_pos _)), div_lt_iff₀ (pow_pos hd_pos d)]
  have hfactor : 0 < C * (d + 1 : ℝ) := mul_pos hC hd1_pos
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left (a := C * (d + 1 : ℝ)) (by linarith) hfactor.le,
    fun h ↦ by nlinarith⟩

/-- Necessary and sufficient condition for the bond percolation game on $T_\chi$ to draw with
probability $0$ when $\chi(\{0\}) = 1 - \pi$ and $\chi(\{d\}) = \pi$ ($d \ge 2$, $0 < \pi < 1$). -/
theorem twoPoint_bondDrawProb_eq_zero_iff (χ : Measure ℕ) [IsProbabilityMeasure χ] {d : ℕ}
    (hd : 2 ≤ d) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hχ0 : χ.real {0} = 1 - π) (hχd : χ.real {d} = π) {p q : ℝ}
    (hpq : MemGameParams p q) :
    bondDrawProb χ p q = 0 ↔
      (1 - p - q) * π * (π * (1 - q) + p * (1 - π)) ^ (d - 1) ≤
        (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d := by
  have hχ0_lt : χ.real {0} < 1 := by linarith
  have hrhs_pos : 0 < (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d :=
    div_pos (pow_pos (by positivity) _) (pow_pos (Nat.cast_pos.mpr (by omega)) _)
  let M : ℝ := ((1 - p - q) * π * (π * (1 - q) + p * (1 - π)) ^ (d - 1)) /
    ((d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d)
  exact (bondDrawProb_eq_zero_iff_of_inflection χ hχ0_lt hpq M (twoPointInflection d π p q)
    (fun hle ↦ twoPoint_deriv_iter_two_le_one χ hd hπ0 hπ1 hχ0 hχd hpq
      ((div_le_one hrhs_pos).mp hle))
    (fun hgt ↦ ⟨twoPointInflection_mem_Ioo_of_gt hd hπ0 hπ1 hpq ((one_lt_div hrhs_pos).mp hgt),
      twoPoint_gwGameMap_iter_two_inflection_le χ hd hπ0 hπ1 hχ0 hχd hpq,
      (twoPointInflection_lt_gwGameMap_iff χ hd hπ0 hπ1 hχ0 hχd hpq).mpr
        ((one_lt_div hrhs_pos).mp hgt)⟩)).trans (div_le_one hrhs_pos)

/-- Necessary and sufficient condition for the site percolation game on $T_\chi$ to draw with
probability $0$ when $\chi(\{0\}) = 1 - \pi$ and $\chi(\{d\}) = \pi$ ($d \ge 2$, $0 < \pi < 1$). -/
theorem twoPoint_siteDrawProb_eq_zero_iff (χ : Measure ℕ) [IsProbabilityMeasure χ] {d : ℕ}
    (hd : 2 ≤ d) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hχ0 : χ.real {0} = 1 - π) (hχd : χ.real {d} = π) {p q : ℝ}
    (hpq : MemGameParams p q) :
    siteDrawProb χ p q = 0 ↔
      (1 - p - q) * π * (π * (1 - q) + p * (1 - π)) ^ (d - 1) ≤
        (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d :=
  (siteDrawProb_eq_zero_iff_bondDrawProb_eq_zero χ hpq).trans
    (twoPoint_bondDrawProb_eq_zero_iff χ hd hπ0 hπ1 hχ0 hχd hpq)

/-- Zero-draw phase-transition criterion specialized directly to
`twoPointOffspringMeasure d π`. -/
theorem twoPointOffspringMeasure_bondDrawProb_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) {π : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1) {p q : ℝ} (hpq : MemGameParams p q) :
    bondDrawProb (twoPointOffspringMeasure d π) p q = 0 ↔
      (1 - p - q) * π * (π * (1 - q) + p * (1 - π)) ^ (d - 1) ≤
        (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d := by
  have : IsProbabilityMeasure (twoPointOffspringMeasure d π) :=
    isProbabilityMeasure_twoPointOffspringMeasure d hπ0.le hπ1.le
  exact twoPoint_bondDrawProb_eq_zero_iff (twoPointOffspringMeasure d π) hd hπ0 hπ1
    (twoPointOffspringMeasure_real_zero (by omega) hπ1.le)
    (twoPointOffspringMeasure_real_d (by omega) hπ0.le) hpq

/-- Site-game zero-draw phase-transition criterion specialized directly to
`twoPointOffspringMeasure d π`. -/
theorem twoPointOffspringMeasure_siteDrawProb_eq_zero_iff {d : ℕ} (hd : 2 ≤ d) {π : ℝ}
    (hπ0 : 0 < π) (hπ1 : π < 1) {p q : ℝ} (hpq : MemGameParams p q) :
    siteDrawProb (twoPointOffspringMeasure d π) p q = 0 ↔
      (1 - p - q) * π * (π * (1 - q) + p * (1 - π)) ^ (d - 1) ≤
        (d + 1 : ℝ) ^ (d - 1) / (d : ℝ) ^ d := by
  have : IsProbabilityMeasure (twoPointOffspringMeasure d π) :=
    isProbabilityMeasure_twoPointOffspringMeasure d hπ0.le hπ1.le
  exact (siteDrawProb_eq_zero_iff_bondDrawProb_eq_zero _ hpq).trans
    (twoPointOffspringMeasure_bondDrawProb_eq_zero_iff hd hπ0 hπ1 hpq)

end TwoPointSupport

/-! ### 5. Concrete intended-domain phase-transition benchmarks -/

section Benchmarks

/-- Concrete $\mathrm{NegativeBinomial}(2, 1/2)$ parameter benchmark in the zero-draw regime: at
$(p, q) = (1/4, 1/4)$, $(p, q)$ is admissible and the bond percolation game draws with probability
$0$. -/
theorem negativeBinomial_two_bondDrawProb_eq_zero_example :
    MemGameParams (1 / 4) (1 / 4) ∧
      bondDrawProb (TauCeti.Probability.negativeBinomialMeasure 2 (1 / 2)) (1 / 4) (1 / 4) =
        0 := by
  have hpq : MemGameParams (1 / 4) (1 / 4) := by rw [memGameParams_iff]; norm_num
  refine ⟨hpq, ?_⟩
  have h := (negativeBinomial_bondDrawProb_eq_zero_iff 2 (by omega)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hpq).mpr (by norm_num)
  simpa using h

/-- Concrete $\mathrm{NegativeBinomial}(2, 1/10)$ parameter benchmark in the positive-draw regime:
at $(p, q) = (1/100, 1/100)$, $(p, q)$ is admissible and the bond percolation game draws with
strictly positive probability. -/
theorem negativeBinomial_two_bondDrawProb_pos_example :
    MemGameParams (1 / 100) (1 / 100) ∧
      0 < bondDrawProb (TauCeti.Probability.negativeBinomialMeasure 2 (1 / 10))
        (1 / 100) (1 / 100) := by
  have hpq : MemGameParams (1 / 100) (1 / 100) := by rw [memGameParams_iff]; norm_num
  refine ⟨hpq, ?_⟩
  have hne : bondDrawProb (TauCeti.Probability.negativeBinomialMeasure 2 (1 / 10))
      (1 / 100) (1 / 100) ≠ 0 := fun h ↦ by
    have h' : bondDrawProb (TauCeti.Probability.negativeBinomialMeasure ((2 : ℕ) : ℝ) (1 / 10))
        (1 / 100) (1 / 100) = 0 := by simpa using h
    have hle := (negativeBinomial_bondDrawProb_eq_zero_iff 2 (by omega)
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) ≤ 1) hpq).mp h'
    norm_num at hle
  have hnn : 0 ≤ bondDrawProb (TauCeti.Probability.negativeBinomialMeasure 2 (1 / 10))
      (1 / 100) (1 / 100) := by rw [bondDrawProb_def]; exact measureReal_nonneg
  exact lt_of_le_of_ne hnn hne.symm

/-- Concrete $\{0, 2\}$-supported offspring benchmark in the zero-draw regime: for
`twoPointOffspringMeasure 2 (9 / 10)` at $(p, q) = (1/4, 1/4)$, the bond percolation game draws
with probability $0$. -/
theorem twoPointOffspringMeasure_two_bondDrawProb_eq_zero_example :
    MemGameParams (1 / 4) (1 / 4) ∧
      bondDrawProb (twoPointOffspringMeasure 2 (9 / 10)) (1 / 4) (1 / 4) = 0 := by
  have hpq : MemGameParams (1 / 4) (1 / 4) := by rw [memGameParams_iff]; norm_num
  refine ⟨hpq, ?_⟩
  exact (twoPointOffspringMeasure_bondDrawProb_eq_zero_iff (by omega : 2 ≤ 2)
    (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num : (9 / 10 : ℝ) < 1) hpq).mpr (by norm_num)

/-- Concrete $\{0, 2\}$-supported offspring benchmark in the positive-draw regime: for
`twoPointOffspringMeasure 2 (9 / 10)` at $(p, q) = (1/100, 1/100)$, the bond percolation game draws
with strictly positive probability. -/
theorem twoPointOffspringMeasure_two_bondDrawProb_pos_example :
    MemGameParams (1 / 100) (1 / 100) ∧
      0 < bondDrawProb (twoPointOffspringMeasure 2 (9 / 10)) (1 / 100) (1 / 100) := by
  have hpq : MemGameParams (1 / 100) (1 / 100) := by rw [memGameParams_iff]; norm_num
  refine ⟨hpq, ?_⟩
  have hne : bondDrawProb (twoPointOffspringMeasure 2 (9 / 10)) (1 / 100) (1 / 100) ≠ 0 :=
    fun h ↦ by
      have hle := (twoPointOffspringMeasure_bondDrawProb_eq_zero_iff (by omega : 2 ≤ 2)
        (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num : (9 / 10 : ℝ) < 1) hpq).mp h
      norm_num at hle
  have hnn : 0 ≤ bondDrawProb (twoPointOffspringMeasure 2 (9 / 10)) (1 / 100) (1 / 100) := by
    rw [bondDrawProb_def]; exact measureReal_nonneg
  exact lt_of_le_of_ne hnn hne.symm

end Benchmarks

end Papers.arxiv_2303_11402
