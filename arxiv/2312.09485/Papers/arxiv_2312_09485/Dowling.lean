module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Probabilistic
   degenerate Dowling polynomials associated with random variables", arXiv:2312.09485 (v1),
   https://arxiv.org/abs/2312.09485v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2312_09485.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Probabilistic Degenerate Dowling Polynomials: Identities, Recurrences, and Derivatives

Formalizations under standard Lean axioms of the main structural identities, Bell-polynomial
expansions, recurrences, non-binomial convolution laws, and higher-order derivatives for the
probabilistic degenerate Whitney numbers $W_{m, \lambda}^Y(n, k)$ and probabilistic degenerate
Dowling polynomials $D_{m, \lambda}^Y(n, x)$ associated with a random variable $Y$.

## Main declarations

- `completeBellPoly_eq_sum_partialBellPoly`: bridge expressing `Combinatorics.completeBellPoly` as
  the row sum of `partialBellPoly`.
- `probDegWhitney_eq_sum_partialBellPoly`: partial Bell polynomial representation of
  $W_{m, \lambda}^Y(n, k)$.
- `probDegDowling_eq_sum_completeBellPoly`, `probDegDowling_eq_sum_partialBellPoly`: complete and
  partial Bell polynomial expansions of $D_{m, \lambda}^Y(n, x)$.
- `exists_counterexample_thm_2_7_printed_index`: counterexample showing failure of the literal
  printed inner-sum index in Theorem 2.7.
- `probDegDowling_succ`: recurrence relation for $D_{m, \lambda}^Y(n + 1, x)$.
- `sum_choose_degenerateDescFactorial_probDegDowling_add`,
  `exists_probDegDowling_not_binomial_identity`: addition convolution identity and concrete failure
  of the standard binomial identity.
- `sum_choose_degenerateDescFactorial_probDegDowling_eq_sum_partialBellPoly`: binomial-coefficient
  partial Bell identity involving $D_{m, \lambda}^Y(j)$.
- `sum_choose_pow_probDegRWhitney_eq_partialBellPoly`: partial Bell identity relating
  $D_{m, \lambda}^Y(j, x)$ and $W_{m, \lambda}^{(Y, k)}(n - k, j)$.
- `partialBellPoly_probDegDowling_sub_eq_sum_stirlingSecond`: partial Bell expansion of
  $D_{m, \lambda}^Y(j, x) - (1)_{j, \lambda}$ via Stirling numbers of the second kind and
  $W_{m, \lambda}^{(Y, k)}(n, j)$.
- `iteratedDeriv_probDegDowling`, `deriv_probDegDowling`: $k$-th and first derivatives of
  $x \mapsto D_{m, \lambda}^Y(n, x)$.
- `exists_probDegDowling_separation_witness`: joint intended-domain witness on a symmetric
  Rademacher distribution separating $\lambda = 1$ from $\lambda = 0$ and non-constant $Y$ from
  $Y = 1$.

## Source correspondence

Source file: `main.tex` (`arXiv:2312.09485v1`):

- Section 1, Eq. (20) (line 165): `completeBellPoly_eq_sum_partialBellPoly`.
- Section 2, Theorem 2.15, Eq. (54) (lines 446–459): `probDegWhitney_eq_sum_partialBellPoly`.
- Section 2, Theorem 2.7, Eq. (40) (lines 297–314): `probDegDowling_eq_sum_completeBellPoly`,
  `probDegDowling_eq_sum_partialBellPoly`, `exists_counterexample_thm_2_7_printed_index`.
- Section 2, Theorem 2.8, Eq. (41) (lines 315–332): `probDegDowling_succ`.
- Section 2, Theorem 2.9, Eq. (42) (lines 333–345):
  `sum_choose_degenerateDescFactorial_probDegDowling_add`,
  `exists_probDegDowling_not_binomial_identity`.
- Section 2, Theorem 2.11, Eq. (45) (lines 364–378):
  `sum_choose_degenerateDescFactorial_probDegDowling_eq_sum_partialBellPoly`.
- Section 2, Theorem 2.12, Eqs. (46)–(48) (lines 379–403):
  `sum_choose_pow_probDegRWhitney_eq_partialBellPoly`.
- Section 2, Theorem 2.13, Eq. (49) (lines 404–420):
  `partialBellPoly_probDegDowling_sub_eq_sum_stirlingSecond`.
- Section 2, Theorem 2.14, Eqs. (50)–(52) (lines 421–445): `iteratedDeriv_probDegDowling`,
  `deriv_probDegDowling`.

## Formalization Notes

In `main.tex` (`arXiv:2312.09485v1`), line 311 (Theorem 2.7), the
inner summation index is printed as `\sum_{n=0}^{l}` instead of `\sum_{k=0}^{l}` (contrasting with
line 303 in Eq. (40)). `probDegDowling_eq_sum_partialBellPoly` formalizes the repaired formula with
inner summation variable `k`, and `exists_counterexample_thm_2_7_printed_index` demonstrates the
failure of the literal printed statement on a constant probability space.
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal PowerSeries ProbabilityTheory

namespace Papers.arxiv_2312_09485

/-! ### Private formal power-series and combinatorial helpers -/

section Helpers

private lemma factorial_mul_inv_factorial_mul_inv_factorial_sub {n l : ℕ} (hln : l ≤ n) :
    (n.factorial : ℝ) * (l.factorial : ℝ)⁻¹ * ((n - l).factorial : ℝ)⁻¹ =
      (n.choose l : ℝ) := by
  have hch : (n.choose l : ℝ) * (l.factorial : ℝ) * ((n - l).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hln
  have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hnl0 : ((n - l).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - l))
  field_simp [hl0, hnl0]
  linarith

private lemma factorial_mul_coeff_mul (f g : ℝ⟦X⟧) (n : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ k, PowerSeries.coeff k f = (k.factorial : ℝ)⁻¹ * a k)
    (hb : ∀ k, PowerSeries.coeff k g = (k.factorial : ℝ)⁻¹ * b k) :
    (n.factorial : ℝ) * PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a k * b (n - k) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [ha k, hb (n - k)]
  have hch := factorial_mul_inv_factorial_mul_inv_factorial_sub hkn
  linear_combination (a k * b (n - k)) * hch

private lemma coeff_pow_eq_zero_of_lt {u : ℝ⟦X⟧} (hu : PowerSeries.constantCoeff u = 0)
    {n k : ℕ} (h : n < k) : PowerSeries.coeff n (u ^ k) = 0 := by
  have hk : (n : ℕ∞) < k := Nat.cast_lt.mpr h
  exact PowerSeries.coeff_of_lt_order n
    (hk.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hu))

private lemma coeff_mul_subst_eq_sum (g f : ℝ⟦X⟧) {u : ℝ⟦X⟧}
    (hu : PowerSeries.constantCoeff u = 0) (n : ℕ) :
    PowerSeries.coeff n (g * f.subst u) =
      ∑ j ∈ Finset.range (n + 1),
        PowerSeries.coeff j f * PowerSeries.coeff n (u ^ j * g) := by
  rw [PowerSeries.coeff_mul]
  have hanti : ∑ p ∈ antidiagonal n,
        PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 (f.subst u) =
      ∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 g *
        ∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j f * PowerSeries.coeff p.2 (u ^ j) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≤ n := mem_antidiagonal.mp hp ▸ Nat.le_add_left p.2 p.1
    rw [PowerSeries.coeff_subst_eq_sum_range f hu p.2]
    congr 1
    simp_rw [smul_eq_mul]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp2)) fun j hj hjn ↦ ?_
    rw [Finset.mem_range] at hj hjn
    rw [coeff_pow_eq_zero_of_lt hu (by omega : p.2 < j), mul_zero]
  rw [hanti]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (u ^ j) g, PowerSeries.coeff_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma subst_exp_add {u v : ℝ⟦X⟧}
    (hu : PowerSeries.constantCoeff u = 0) (hv : PowerSeries.constantCoeff v = 0) :
    (PowerSeries.exp ℝ).subst (u + v) =
      (PowerSeries.exp ℝ).subst u * (PowerSeries.exp ℝ).subst v := by
  have huv : PowerSeries.constantCoeff (u + v) = 0 := by simp [hu, hv]
  have hprod : PowerSeries.constantCoeff
      ((PowerSeries.exp ℝ).subst u * (PowerSeries.exp ℝ).subst v) = 1 := by
    rw [map_mul, PowerSeries.constantCoeff_subst_exp hu,
      PowerSeries.constantCoeff_subst_exp hv, one_mul]
  rw [← PowerSeries.logOf_inj (PowerSeries.constantCoeff_subst_exp huv) hprod]
  rw [PowerSeries.logOf_subst_exp huv,
    PowerSeries.logOf_mul (PowerSeries.constantCoeff_subst_exp hu)
      (PowerSeries.constantCoeff_subst_exp hv),
    PowerSeries.logOf_subst_exp hu, PowerSeries.logOf_subst_exp hv]

private lemma degenerateDescFactorial_neg_self (lam : ℝ) (l : ℕ) :
    degenerateDescFactorial lam (-lam) l = (l.factorial : ℝ) * (-1 : ℝ) ^ l * lam ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [degenerateDescFactorial_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma coeff_degExp_neg_self (lam : ℝ) (l : ℕ) :
    PowerSeries.coeff l (PowerSeries.degExp lam (-lam)) = (-1 : ℝ) ^ l * lam ^ l := by
  rw [PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast,
    degenerateDescFactorial_neg_self]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)]

private lemma degenerateDescFactorial_one_succ (lam : ℝ) (l : ℕ) :
    degenerateDescFactorial lam 1 (l + 1) = degenerateDescFactorial lam (1 - lam) l := by
  rw [degenerateDescFactorial_def, Finset.prod_range_succ', degenerateDescFactorial_def]
  simp only [Nat.cast_zero, zero_mul, sub_zero, mul_one]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  push_cast
  ring

private lemma derivative_degExp_one (lam : ℝ) :
    d⁄dX (PowerSeries.degExp lam 1) =
      PowerSeries.degExp lam (-lam) * PowerSeries.degExp lam 1 := by
  have h1 : d⁄dX (PowerSeries.degExp lam 1) = PowerSeries.degExp lam (1 - lam) := by
    ext l
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_degExp, PowerSeries.coeff_degExp,
      Algebra.smul_def, Algebra.smul_def, eq_ratCast, eq_ratCast,
      degenerateDescFactorial_one_succ, Nat.factorial_succ]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)]
  rw [h1, sub_eq_neg_add, PowerSeries.degExp_add]

private lemma one_add_C_mul_X_mul_derivative_degExp (lam x : ℝ) :
    (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX (PowerSeries.degExp lam x) =
      PowerSeries.C x * PowerSeries.degExp lam x := by
  ext n
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, mul_comm (PowerSeries.C lam) PowerSeries.X, mul_assoc,
      PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_derivative,
      PowerSeries.coeff_degExp, PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp]
    simp
  | succ n =>
    rw [add_mul, one_mul, map_add, mul_comm (PowerSeries.C lam) PowerSeries.X, mul_assoc,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, PowerSeries.coeff_degExp, PowerSeries.coeff_degExp,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp]
    simp only [Algebra.smul_def, eq_ratCast, Rat.cast_inv, Rat.cast_natCast,
      degenerateDescFactorial_succ]
    have hn1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Nat.factorial_succ (n + 1)]
    push_cast
    field_simp [hn1]
    ring

private lemma one_add_C_mul_X_mul_derivative_degLog (lam : ℝ) :
    (1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX (PowerSeries.degLog lam) = 1 := by
  ext n
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, mul_comm (PowerSeries.C lam) PowerSeries.X, mul_assoc,
      PowerSeries.coeff_zero_X_mul, add_zero, PowerSeries.coeff_derivative,
      PowerSeries.coeff_degLog_succ]
    simp
  | succ n =>
    rw [add_mul, one_mul, map_add, mul_comm (PowerSeries.C lam) PowerSeries.X, mul_assoc,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, PowerSeries.coeff_degLog_succ,
      PowerSeries.coeff_degLog_succ, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
    have h1 : (n + 1 + 1 : ℚ) ≠ 0 := by positivity
    have h2 : (n + 1 : ℚ) ≠ 0 := by positivity
    simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    push_cast
    field_simp [hn1, hn2]
    ring

private lemma degExp_eq_subst_exp_C_mul_degLog (lam x : ℝ) :
    PowerSeries.degExp lam x =
      (PowerSeries.exp ℝ).subst (PowerSeries.C x * PowerSeries.degLog lam) := by
  have hlog : PowerSeries.logOf (PowerSeries.degExp lam x) =
      PowerSeries.C x * PowerSeries.degLog lam := by
    refine PowerSeries.derivative.ext ?_ ?_
    · have hld := PowerSeries.logDeriv_mul (PowerSeries.degExp lam x)
        (PowerSeries.constantCoeff_degExp lam x)
      have hdx := one_add_C_mul_X_mul_derivative_degExp lam x
      have hdl := one_add_C_mul_X_mul_derivative_degLog lam
      have hinv := PowerSeries.degExp_mul_neg lam x
      calc
        d⁄dX (PowerSeries.logOf (PowerSeries.degExp lam x))
            = PowerSeries.logDeriv (PowerSeries.degExp lam x) :=
              (PowerSeries.logDeriv_def (PowerSeries.degExp lam x)).symm
        _ = PowerSeries.logDeriv (PowerSeries.degExp lam x) *
              (PowerSeries.degExp lam x * PowerSeries.degExp lam (-x)) *
              ((1 + PowerSeries.C lam * PowerSeries.X) * d⁄dX (PowerSeries.degLog lam)) := by
            rw [hinv, hdl, mul_one, mul_one]
        _ = d⁄dX (PowerSeries.degLog lam) *
              ((1 + PowerSeries.C lam * PowerSeries.X) *
                (PowerSeries.logDeriv (PowerSeries.degExp lam x) * PowerSeries.degExp lam x)) *
              PowerSeries.degExp lam (-x) := by ring
        _ = d⁄dX (PowerSeries.degLog lam) *
              (PowerSeries.C x * PowerSeries.degExp lam x) * PowerSeries.degExp lam (-x) := by
            rw [hld, hdx]
        _ = PowerSeries.C x * d⁄dX (PowerSeries.degLog lam) *
              (PowerSeries.degExp lam x * PowerSeries.degExp lam (-x)) := by ring
        _ = d⁄dX (PowerSeries.C x * PowerSeries.degLog lam) := by
            rw [hinv, mul_one, Derivation.leibniz, PowerSeries.derivative_C, smul_zero,
              add_zero, smul_eq_mul]
    · rw [PowerSeries.constantCoeff_logOf (PowerSeries.constantCoeff_degExp lam x), map_mul,
        PowerSeries.constantCoeff_degLog, mul_zero]
  rw [← hlog, PowerSeries.subst_exp_logOf (PowerSeries.constantCoeff_degExp lam x)]

private lemma rescale_smul_eq (m c : ℝ) (f : ℝ⟦X⟧) :
    PowerSeries.rescale m (c • f) = c • PowerSeries.rescale m f := by
  ext n
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, smul_eq_mul]
  ring

private lemma degExp_pow_nat (lam : ℝ) (k : ℕ) :
    PowerSeries.degExp lam 1 ^ k = PowerSeries.degExp lam (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← PowerSeries.degExp_add, Nat.cast_succ]

private lemma subst_exp_pow_nat {u : ℝ⟦X⟧} (hu : PowerSeries.constantCoeff u = 0) (k : ℕ) :
    ((PowerSeries.exp ℝ).subst u) ^ k =
      (PowerSeries.exp ℝ).subst (PowerSeries.C (k : ℝ) * u) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, map_zero, zero_mul]
    ext m
    cases m with
    | zero =>
      simp [PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp ℝ)
        (by simp : PowerSeries.constantCoeff (0 : ℝ⟦X⟧) = 0)]
    | succ m =>
      rw [PowerSeries.coeff_one, ite_eq_right m.succ_ne_zero,
        PowerSeries.coeff_subst_eq_sum_range (PowerSeries.exp ℝ)
          (by simp : PowerSeries.constantCoeff (0 : ℝ⟦X⟧) = 0)]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      cases j <;> simp
  | succ k ih =>
    have hku : PowerSeries.constantCoeff (PowerSeries.C (k : ℝ) * u) = 0 := by simp [hu]
    rw [pow_succ, ih, ← subst_exp_add hku hu, Nat.cast_succ, map_add, map_one, add_mul, one_mul]

end Helpers

/-! ### Complete Bell polynomial bridge and Bell-polynomial expansions -/

section BellBridgeAndExpansions

/-- Relation expressing the $n$-th complete exponential Bell polynomial as the sum of the partial
exponential Bell polynomials $B_{n, k}(x)$ for $0 \le k \le n$. -/
theorem completeBellPoly_eq_sum_partialBellPoly (n : ℕ) (x : ℕ → ℝ) :
    Combinatorics.completeBellPoly n x =
      ∑ k ∈ Finset.range (n + 1), partialBellPoly n k x := by
  rw [Combinatorics.completeBellPoly_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Combinatorics.incompleteBellPoly_def, partialBellPoly_def]
  simp only [one_div]

/-- Partial Bell polynomial representation of the probabilistic degenerate Whitney numbers of the
second kind $W_{m, \lambda}^Y(n, k)$ ($m \neq 0$). -/
theorem probDegWhitney_eq_sum_partialBellPoly
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≠ 0) (n k : ℕ) :
    probDegWhitney m lam Y μ n k =
      1 / m ^ k *
        ∑ l ∈ Finset.Icc k n,
          (n.choose l : ℝ) *
            partialBellPoly l k
              (fun j ↦ (∫ ω, degenerateDescFactorial (lam / m) (Y ω) j ∂μ) * m ^ j) *
            degenerateDescFactorial lam 1 (n - l) := by
  let x : ℕ → ℝ := fun j ↦ (∫ ω, degenerateDescFactorial (lam / m) (Y ω) j ∂μ) * m ^ j
  have hres : PowerSeries.rescale m (probDegExpSeries 1 (lam / m) Y μ - 1) =
      PowerSeries.mk fun j ↦
        if j = 0 then 0 else algebraMap ℚ ℝ (1 / (j.factorial : ℚ)) * x j := by
    ext j
    cases j with
    | zero =>
      simp only [PowerSeries.coeff_rescale, pow_zero, one_mul, map_sub, PowerSeries.coeff_one,
        ↓reduceIte, PowerSeries.coeff_mk]
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_probDegExpSeries, sub_self]
    | succ j =>
      simp only [PowerSeries.coeff_rescale, map_sub, coeff_probDegExpSeries, one_mul,
        PowerSeries.coeff_one, PowerSeries.coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, mul_zero, sub_zero, one_div, map_inv₀, map_natCast]
      dsimp only [x]
      ring
  have hst : PowerSeries.rescale m (probDegStirlingSecondSeries (lam / m) Y μ k) =
      PowerSeries.mk fun l ↦ (l.factorial : ℝ)⁻¹ * partialBellPoly l k x := by
    rw [probDegStirlingSecondSeries_def, rescale_smul_eq, map_pow, hres]
    have hinv := PowerSeries.inv_factorial_smul_mk_pow_eq_mk_partialBellPoly (R := ℝ) k x
    simpa only [one_div, map_inv₀, map_natCast] using hinv
  have hser : probDegRWhitneySeries m lam Y μ 1 k =
      (m ^ k)⁻¹ •
        ((PowerSeries.mk fun l ↦ (l.factorial : ℝ)⁻¹ * partialBellPoly l k x) *
          PowerSeries.degExp lam 1) := by
    rw [probDegRWhitneySeries_eq_probDegStirlingSecondSeries hm lam Y μ 1 k, hst]
  rw [probDegWhitney_def, probDegRWhitney_def, hser, PowerSeries.coeff_smul, smul_eq_mul,
    one_div, mul_left_comm]
  congr 1
  rw [factorial_mul_coeff_mul _ _ n (fun l ↦ partialBellPoly l k x)
    (fun l ↦ degenerateDescFactorial lam 1 l) (fun _ ↦ PowerSeries.coeff_mk _ _)
    (fun j ↦ by simp [PowerSeries.coeff_degExp, Algebra.smul_def])]
  symm
  refine Finset.sum_subset (fun l hl ↦ ?_) fun l hl hln ↦ ?_
  · rw [Finset.mem_Icc] at hl
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hl.2)
  · rw [Finset.mem_range] at hl
    rw [Finset.mem_Icc, not_and] at hln
    have hlk : l < k := by omega
    rw [partialBellPoly_eq_zero_of_lt hlk, mul_zero, zero_mul]

/-- Complete Bell polynomial expansion of the probabilistic degenerate Dowling polynomials
$D_{m, \lambda}^Y(n, x)$ on a probability space. -/
theorem probDegDowling_eq_sum_completeBellPoly
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    probDegDowling m lam Y μ n x =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : ℝ) * degenerateDescFactorial lam 1 (n - l) *
          Combinatorics.completeBellPoly l
            (fun j ↦ x / m * ∫ ω, degenerateDescFactorial lam (m * Y ω) j ∂μ) := by
  let seq : ℕ → ℝ := fun j ↦ x / m * ∫ ω, degenerateDescFactorial lam (m * Y ω) j ∂μ
  have hgen : PowerSeries.C (x / m) * (probDegExpSeries m lam Y μ - 1) =
      PowerSeries.expGenSeries seq := by
    ext j
    cases j with
    | zero =>
      rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_one, ite_eq_left rfl,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_probDegExpSeries, sub_self,
        mul_zero, PowerSeries.coeff_expGenSeries_zero]
    | succ j =>
      rw [PowerSeries.coeff_C_mul, map_sub, coeff_probDegExpSeries, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero j), sub_zero, PowerSeries.coeff_expGenSeries_succ,
        eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
      dsimp only [seq]
      ring
  have hser : probDegDowlingSeries m lam Y μ x =
      PowerSeries.completeBellSeries seq * PowerSeries.degExp lam 1 := by
    rw [probDegDowlingSeries_eq_mul_subst_exp, hgen,
      PowerSeries.subst_exp_expGenSeries_eq_completeBellSeries, mul_comm]
  have hval : probDegDowling m lam Y μ n x =
      (n.factorial : ℝ) * PowerSeries.coeff n (probDegDowlingSeries m lam Y μ x) := by
    rw [coeff_probDegDowlingSeries,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  rw [hval, hser, factorial_mul_coeff_mul _ _ n (fun l ↦ Combinatorics.completeBellPoly l seq)
    (fun l ↦ degenerateDescFactorial lam 1 l)
    (fun k ↦ by simp [PowerSeries.coeff_completeBellSeries])
    (fun k ↦ by simp [PowerSeries.coeff_degExp, Algebra.smul_def])]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Partial Bell polynomial expansion of the probabilistic degenerate Dowling polynomials
$D_{m, \lambda}^Y(n, x)$ on a probability space. -/
theorem probDegDowling_eq_sum_partialBellPoly
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    probDegDowling m lam Y μ n x =
      ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (l + 1),
        (n.choose l : ℝ) * degenerateDescFactorial lam 1 (n - l) *
          partialBellPoly l k
            (fun j ↦ x / m * ∫ ω, degenerateDescFactorial lam (m * Y ω) j ∂μ) := by
  rw [probDegDowling_eq_sum_completeBellPoly]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [completeBellPoly_eq_sum_partialBellPoly, Finset.mul_sum]

/-- Counterexample showing that shadowing the inner summation index in the partial Bell expansion
of $D_{m, \lambda}^Y(n, x)$ disagrees with $D_{m, \lambda}^Y(n, x)$ on a probability space
satisfying all standing assumptions ($m = 2$, $\lambda = 1 \neq 0$, $n = 1$, $x = 1$). -/
theorem exists_counterexample_thm_2_7_printed_index :
    let μ : Measure Unit := Measure.dirac ()
    let Y : Unit → ℝ := fun _ ↦ 1
    IsProbabilityMeasure μ ∧ (2 : ℝ) ≠ 0 ∧ (1 : ℝ) ≠ 0 ∧
      (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y μ) ∧
      probDegDowling 2 1 Y μ 1 1 = 2 ∧
      ∀ k : ℕ,
        (∑ l ∈ Finset.range (1 + 1), ∑ n' ∈ Finset.range (l + 1),
          (n'.choose l : ℝ) * degenerateDescFactorial 1 1 (n' - l) *
            partialBellPoly l k
              (fun j ↦ (1 : ℝ) / 2 * ∫ ω, degenerateDescFactorial 1 (2 * Y ω) j ∂μ)) ≠
          probDegDowling 2 1 Y μ 1 1 := by
  dsimp only
  let μ : Measure Unit := Measure.dirac ()
  let Y : Unit → ℝ := fun _ ↦ 1
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hm : (2 : ℝ) ≠ 0 := by norm_num
  have hlam : (1 : ℝ) ≠ 0 := one_ne_zero
  have hint : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y μ) := by
    simp [Y, μ, ProbabilityTheory.integrableExpSet]
  have hseq : (fun j ↦ (1 : ℝ) / 2 * ∫ ω, degenerateDescFactorial 1 (2 * Y ω) j ∂μ) =
      fun j ↦ (1 : ℝ) / 2 * degenerateDescFactorial 1 2 j := by
    ext j
    simp [Y, μ]
  have hval : probDegDowling 2 1 Y μ 1 1 = 2 := by
    rw [probDegDowling_eq_sum_completeBellPoly, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hseq, Combinatorics.completeBellPoly_zero, Combinatorics.completeBellPoly_one]
    norm_num [degenerateDescFactorial_one]
  refine ⟨hprob, hm, hlam, hint, hval, fun k ↦ ?_⟩
  rw [hval, hseq, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, degenerateDescFactorial_zero,
    Nat.choose_zero_succ, Nat.cast_zero, zero_mul, zero_add, one_mul]
  have hbell0 : partialBellPoly 0 k (fun j ↦ (1 : ℝ) / 2 * degenerateDescFactorial 1 2 j) =
      if k = 0 then 1 else 0 := by
    cases k with
    | zero => simp
    | succ k => simp
  have hbell1 : partialBellPoly 1 k (fun j ↦ (1 : ℝ) / 2 * degenerateDescFactorial 1 2 j) =
      if k = 1 then 1 else 0 := by
    rcases k with _ | _ | k
    · simp
    · simp
    · simp [partialBellPoly_eq_zero_of_lt (by omega : 1 < k + 2)]
  rw [hbell0, hbell1]
  split_ifs <;> first | omega | norm_num

end BellBridgeAndExpansions

/-! ### Recurrence relation and non-binomial convolution identity -/

section RecurrenceAndConvolution

/-- Recurrence relation expressing $D_{m, \lambda}^Y(n + 1, x)$ in terms of lower-order
probabilistic degenerate Dowling polynomials $D_{m, \lambda}^Y(k, x)$ for $0 \le k \le n$. -/
theorem probDegDowling_succ
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    probDegDowling m lam Y μ (n + 1) x =
      (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) * lam ^ (n - k) *
          ((n.factorial : ℝ) / (k.factorial : ℝ)) * probDegDowling m lam Y μ k x) +
      x / m * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * probDegDowling m lam Y μ k x *
          ∫ ω, degenerateDescFactorial lam (m * Y ω) (n - k + 1) ∂μ := by
  let E : ℝ⟦X⟧ := probDegExpSeries m lam Y μ
  let u : ℝ⟦X⟧ := PowerSeries.C (x / m) * (E - 1)
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u, E])
  have hdE : d⁄dX E =
      PowerSeries.mk fun l ↦
        (l.factorial : ℝ)⁻¹ * ∫ ω, degenerateDescFactorial lam (m * Y ω) (l + 1) ∂μ := by
    ext l
    rw [PowerSeries.coeff_derivative, coeff_probDegExpSeries, PowerSeries.coeff_mk,
      Nat.factorial_succ]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)]
  have hdu : d⁄dX u = PowerSeries.C (x / m) * d⁄dX E := by
    dsimp only [u]
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
      map_sub, PowerSeries.derivative_one, sub_zero]
  have hdD : d⁄dX (probDegDowlingSeries m lam Y μ x) =
      probDegDowlingSeries m lam Y μ x * PowerSeries.degExp lam (-lam) +
        PowerSeries.C (x / m) * (probDegDowlingSeries m lam Y μ x * d⁄dX E) := by
    rw [probDegDowlingSeries_eq_mul_subst_exp, Derivation.leibniz, PowerSeries.derivative_subst hu,
      PowerSeries.derivative_exp, derivative_degExp_one, hdu, smul_eq_mul, smul_eq_mul]
    rw [← probDegDowlingSeries_eq_mul_subst_exp]
    have hmul1 : (PowerSeries.exp ℝ).subst u *
          (PowerSeries.degExp lam (-lam) * PowerSeries.degExp lam 1) =
        probDegDowlingSeries m lam Y μ x * PowerSeries.degExp lam (-lam) := by
      rw [probDegDowlingSeries_eq_mul_subst_exp]; ring
    have hmul2 : PowerSeries.degExp lam 1 *
          ((PowerSeries.exp ℝ).subst u * (PowerSeries.C (x / m) * d⁄dX E)) =
        PowerSeries.C (x / m) * (probDegDowlingSeries m lam Y μ x * d⁄dX E) := by
      rw [probDegDowlingSeries_eq_mul_subst_exp]; ring
    rw [hmul1, hmul2, add_comm]
  have hcoeff := congrArg (fun p : ℝ⟦X⟧ ↦ (n.factorial : ℝ) * PowerSeries.coeff n p) hdD
  have hlhs : (n.factorial : ℝ) * PowerSeries.coeff n (d⁄dX (probDegDowlingSeries m lam Y μ x)) =
      probDegDowling m lam Y μ (n + 1) x := by
    rw [PowerSeries.coeff_derivative, coeff_probDegDowlingSeries, Nat.factorial_succ]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  have hterm1 : (n.factorial : ℝ) * PowerSeries.coeff n
        (probDegDowlingSeries m lam Y μ x * PowerSeries.degExp lam (-lam)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) * lam ^ (n - k) *
          ((n.factorial : ℝ) / (k.factorial : ℝ)) * probDegDowling m lam Y μ k x := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_probDegDowlingSeries, coeff_degExp_neg_self]
    rw [div_eq_mul_inv]
    ring
  have hterm2 : (n.factorial : ℝ) * PowerSeries.coeff n
        (PowerSeries.C (x / m) * (probDegDowlingSeries m lam Y μ x * d⁄dX E)) =
      x / m * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * probDegDowling m lam Y μ k x *
          ∫ ω, degenerateDescFactorial lam (m * Y ω) (n - k + 1) ∂μ := by
    rw [PowerSeries.coeff_C_mul, mul_left_comm]
    congr 1
    exact factorial_mul_coeff_mul _ _ n (fun k ↦ probDegDowling m lam Y μ k x)
      (fun l ↦ ∫ ω, degenerateDescFactorial lam (m * Y ω) (l + 1) ∂μ)
      (fun k ↦ coeff_probDegDowlingSeries m lam Y μ x k)
      (fun l ↦ by rw [hdE, PowerSeries.coeff_mk])
  rw [hlhs, map_add, mul_add, hterm1, hterm2] at hcoeff
  exact hcoeff

/-- Non-binomial addition convolution identity for $D_{m, \lambda}^Y(n, x + y)$. -/
theorem sum_choose_degenerateDescFactorial_probDegDowling_add
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (x y : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateDescFactorial lam 1 (n - k) *
          probDegDowling m lam Y μ k (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * probDegDowling m lam Y μ (n - k) x *
          probDegDowling m lam Y μ k y := by
  let E : ℝ⟦X⟧ := probDegExpSeries m lam Y μ
  have hy0 : PowerSeries.constantCoeff (PowerSeries.C (y / m) * (E - 1)) = 0 := by simp [E]
  have hx0 : PowerSeries.constantCoeff (PowerSeries.C (x / m) * (E - 1)) = 0 := by simp [E]
  have hadd_arg : PowerSeries.C ((x + y) / m) * (E - 1) =
      PowerSeries.C (y / m) * (E - 1) + PowerSeries.C (x / m) * (E - 1) := by
    rw [add_div, add_comm (x / m) (y / m), map_add, add_mul]
  have hser : probDegDowlingSeries m lam Y μ (x + y) * PowerSeries.degExp lam 1 =
      probDegDowlingSeries m lam Y μ y * probDegDowlingSeries m lam Y μ x := by
    calc
      probDegDowlingSeries m lam Y μ (x + y) * PowerSeries.degExp lam 1
          = PowerSeries.degExp lam 1 *
              (PowerSeries.exp ℝ).subst (PowerSeries.C ((x + y) / m) * (E - 1)) *
              PowerSeries.degExp lam 1 := by
            rw [probDegDowlingSeries_eq_mul_subst_exp]
      _ = PowerSeries.degExp lam 1 *
            ((PowerSeries.exp ℝ).subst (PowerSeries.C (y / m) * (E - 1)) *
              (PowerSeries.exp ℝ).subst (PowerSeries.C (x / m) * (E - 1))) *
            PowerSeries.degExp lam 1 := by
          rw [hadd_arg, subst_exp_add hy0 hx0]
      _ = (PowerSeries.degExp lam 1 *
              (PowerSeries.exp ℝ).subst (PowerSeries.C (y / m) * (E - 1))) *
            (PowerSeries.degExp lam 1 *
              (PowerSeries.exp ℝ).subst (PowerSeries.C (x / m) * (E - 1))) := by ring
      _ = probDegDowlingSeries m lam Y μ y * probDegDowlingSeries m lam Y μ x := by
          rw [← probDegDowlingSeries_eq_mul_subst_exp, ← probDegDowlingSeries_eq_mul_subst_exp]
  have hcoeff := congrArg (fun p : ℝ⟦X⟧ ↦ (n.factorial : ℝ) * PowerSeries.coeff n p) hser
  have hlhs : (n.factorial : ℝ) *
        PowerSeries.coeff n (probDegDowlingSeries m lam Y μ (x + y) * PowerSeries.degExp lam 1) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateDescFactorial lam 1 (n - k) *
          probDegDowling m lam Y μ k (x + y) := by
    rw [factorial_mul_coeff_mul _ _ n (fun k ↦ probDegDowling m lam Y μ k (x + y))
      (fun l ↦ degenerateDescFactorial lam 1 l)
      (fun k ↦ coeff_probDegDowlingSeries m lam Y μ (x + y) k)
      (fun l ↦ by simp [PowerSeries.coeff_degExp, Algebra.smul_def])]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs : (n.factorial : ℝ) *
        PowerSeries.coeff n (probDegDowlingSeries m lam Y μ y * probDegDowlingSeries m lam Y μ x) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * probDegDowling m lam Y μ (n - k) x *
          probDegDowling m lam Y μ k y := by
    rw [factorial_mul_coeff_mul _ _ n (fun k ↦ probDegDowling m lam Y μ k y)
      (fun l ↦ probDegDowling m lam Y μ l x)
      (fun k ↦ coeff_probDegDowlingSeries m lam Y μ y k)
      (fun l ↦ coeff_probDegDowlingSeries m lam Y μ x l)]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

/-- Concrete witness showing that $D_{m, \lambda}^Y(n, x)$ fails the standard binomial
identity in general, even when $Y = 1$ on a unit probability space. -/
theorem exists_probDegDowling_not_binomial_identity :
    ∃ (m lam : ℝ) (Y : Unit → ℝ) (μ : Measure Unit) (n : ℕ) (x y : ℝ),
      IsProbabilityMeasure μ ∧ m ≠ 0 ∧
        (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y μ) ∧
        probDegDowling m lam Y μ n (x + y) ≠
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * probDegDowling m lam Y μ (n - k) x *
              probDegDowling m lam Y μ k y := by
  let μ : Measure Unit := Measure.dirac ()
  let Y : Unit → ℝ := fun _ ↦ 1
  refine ⟨1, 0, Y, μ, 1, 0, 0, inferInstance, one_ne_zero, ?_, ?_⟩
  · simp [Y, μ, ProbabilityTheory.integrableExpSet]
  · have h0 : probDegDowling 1 0 Y μ 1 0 = 1 := by
      rw [probDegDowling_eq_sum_completeBellPoly, Finset.sum_range_succ, Finset.sum_range_one]
      have hseq : (fun j ↦ (0 : ℝ) / 1 * ∫ ω, degenerateDescFactorial 0 (1 * Y ω) j ∂μ) =
          fun _ ↦ 0 := by ext j; simp
      rw [hseq, Combinatorics.completeBellPoly_zero, Combinatorics.completeBellPoly_one]
      norm_num
    rw [add_zero, Finset.sum_range_succ, Finset.sum_range_one, h0]
    simp

end RecurrenceAndConvolution

/-! ### Partial Bell identities and $r$-Whitney connections -/

section BellIdentities

/-- Binomial-coefficient partial Bell identity expressing the $(x - 1)_{n - k, \lambda}$
convolution of $D_{m, \lambda}^Y(k, x)$ in terms of the Dowling numbers $D_{m, \lambda}^Y(j)$. -/
theorem sum_choose_degenerateDescFactorial_probDegDowling_eq_sum_partialBellPoly
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateDescFactorial lam (x - 1) (n - k) *
          probDegDowling m lam Y μ k x =
      ∑ k ∈ Finset.range (n + 1),
        Ring.choose x k * (k.factorial : ℝ) *
          partialBellPoly n k (fun j ↦ probDegDowlingNum m lam Y μ j) := by
  let E : ℝ⟦X⟧ := probDegExpSeries m lam Y μ
  let U : ℝ⟦X⟧ := PowerSeries.C m⁻¹ * (E - 1)
  let W : ℝ⟦X⟧ := PowerSeries.degLog lam + U
  let V : ℝ⟦X⟧ := probDegDowlingSeries m lam Y μ 1 - 1
  have hU0 : PowerSeries.constantCoeff U = 0 := by simp [U, E]
  have hW0 : PowerSeries.constantCoeff W = 0 := by simp [W, hU0]
  have hW_sub : PowerSeries.HasSubst W := PowerSeries.HasSubst.of_constantCoeff_zero' hW0
  have hV_eq : V = (PowerSeries.exp ℝ - 1).subst W := by
    have hD1 : probDegDowlingSeries m lam Y μ 1 = (PowerSeries.exp ℝ).subst W := by
      rw [probDegDowlingSeries_eq_mul_subst_exp, degExp_eq_subst_exp_C_mul_degLog lam 1,
        map_one, one_mul, show PowerSeries.C (1 / m) * (E - 1) = U by
          simp only [U, one_div], ← subst_exp_add (PowerSeries.constantCoeff_degLog lam) hU0]
    rw [show V = probDegDowlingSeries m lam Y μ 1 - 1 from rfl, hD1, PowerSeries.subst_sub hW_sub,
      ← PowerSeries.coe_substAlgHom hW_sub, map_one]
  have hV0 : PowerSeries.constantCoeff V = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, coeff_probDegDowlingSeries]
    simp
  have hV_sub : PowerSeries.HasSubst V := PowerSeries.HasSubst.of_constantCoeff_zero' hV0
  have hLHS_series : probDegDowlingSeries m lam Y μ x * PowerSeries.degExp lam (x - 1) =
      (PowerSeries.binomialSeries ℝ x).subst V := by
    have h1 : probDegDowlingSeries m lam Y μ x * PowerSeries.degExp lam (x - 1) =
        (PowerSeries.exp ℝ).subst (PowerSeries.C x * W) := by
      calc
        probDegDowlingSeries m lam Y μ x * PowerSeries.degExp lam (x - 1)
            = (PowerSeries.degExp lam 1 * PowerSeries.degExp lam (x - 1)) *
                (PowerSeries.exp ℝ).subst (PowerSeries.C x * U) := by
              rw [probDegDowlingSeries_eq_mul_subst_exp,
                show PowerSeries.C (x / m) * (E - 1) = PowerSeries.C x * U by
                  simp only [U, div_eq_mul_inv, map_mul, mul_assoc]]
              ring
        _ = PowerSeries.degExp lam x * (PowerSeries.exp ℝ).subst (PowerSeries.C x * U) := by
            rw [← PowerSeries.degExp_add, add_sub_cancel]
        _ = (PowerSeries.exp ℝ).subst (PowerSeries.C x * PowerSeries.degLog lam) *
              (PowerSeries.exp ℝ).subst (PowerSeries.C x * U) := by
            rw [degExp_eq_subst_exp_C_mul_degLog]
        _ = (PowerSeries.exp ℝ).subst (PowerSeries.C x * W) := by
            rw [← subst_exp_add (by simp) (by simp [hU0]), ← mul_add]
    have hlog_sub : PowerSeries.HasSubst (PowerSeries.C x * PowerSeries.log ℝ) :=
      PowerSeries.HasSubst.log.mul_right
    have h2 : (PowerSeries.binomialSeries ℝ x).subst V =
        (PowerSeries.exp ℝ).subst (PowerSeries.C x * W) := by
      rw [← PowerSeries.subst_exp_C_mul_log (R := ℝ) x,
        PowerSeries.subst_comp_subst_apply hlog_sub hV_sub,
        ← PowerSeries.smul_eq_C_mul, PowerSeries.subst_smul hV_sub, hV_eq,
        ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hW_sub,
        PowerSeries.subst_log_exp_sub_one ℝ, PowerSeries.subst_X hW_sub,
        PowerSeries.smul_eq_C_mul]
    rw [h1, h2]
  have hLHS_coeff : (n.factorial : ℝ) *
        PowerSeries.coeff n (probDegDowlingSeries m lam Y μ x * PowerSeries.degExp lam (x - 1)) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degenerateDescFactorial lam (x - 1) (n - k) *
          probDegDowling m lam Y μ k x := by
    rw [factorial_mul_coeff_mul _ _ n (fun k ↦ probDegDowling m lam Y μ k x)
      (fun l ↦ degenerateDescFactorial lam (x - 1) l)
      (fun k ↦ coeff_probDegDowlingSeries m lam Y μ x k)
      (fun l ↦ by simp [PowerSeries.coeff_degExp, Algebra.smul_def])]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hV_mk : V = PowerSeries.mk fun j ↦
      if j = 0 then 0
      else algebraMap ℚ ℝ (1 / (j.factorial : ℚ)) * probDegDowlingNum m lam Y μ j := by
    ext j
    cases j with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hV0, PowerSeries.coeff_mk]
      rfl
    | succ j =>
      simp only [V, map_sub, coeff_probDegDowlingSeries, PowerSeries.coeff_one,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero, PowerSeries.coeff_mk,
        probDegDowlingNum_def, one_div, map_inv₀, map_natCast]
  have hRHS_coeff : (n.factorial : ℝ) *
        PowerSeries.coeff n ((PowerSeries.binomialSeries ℝ x).subst V) =
      ∑ k ∈ Finset.range (n + 1),
        Ring.choose x k * (k.factorial : ℝ) *
          partialBellPoly n k (fun j ↦ probDegDowlingNum m lam Y μ j) := by
    rw [PowerSeries.coeff_subst_eq_sum_range _ hV0 n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow := congrArg (PowerSeries.coeff n)
      (PowerSeries.inv_factorial_smul_mk_pow_eq_mk_partialBellPoly (R := ℝ) k
        (fun j ↦ probDegDowlingNum m lam Y μ j))
    rw [← hV_mk, PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul] at hpow
    simp only [one_div, map_inv₀, map_natCast] at hpow
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hVpow : PowerSeries.coeff n (V ^ k) =
        (k.factorial : ℝ) * (n.factorial : ℝ)⁻¹ *
          partialBellPoly n k (fun j ↦ probDegDowlingNum m lam Y μ j) := by
      calc
        PowerSeries.coeff n (V ^ k)
            = (k.factorial : ℝ) * ((k.factorial : ℝ)⁻¹ * PowerSeries.coeff n (V ^ k)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hk0, one_mul]
        _ = (k.factorial : ℝ) * (n.factorial : ℝ)⁻¹ *
              partialBellPoly n k (fun j ↦ probDegDowlingNum m lam Y μ j) := by
            rw [hpow, mul_assoc]
    rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, smul_eq_mul, mul_one, hVpow]
    field_simp [hn0]
  rw [← hLHS_coeff, ← hRHS_coeff, hLHS_series]

/-- Partial Bell polynomial identity relating $j\, D_{m, \lambda}^Y(j - 1, x)$ and the
probabilistic degenerate $k$-Whitney numbers $W_{m, \lambda}^{(Y, k)}(n - k, j)$ for $k \le n$. -/
theorem sum_choose_pow_probDegRWhitney_eq_partialBellPoly
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n k : ℕ} (hkn : k ≤ n) (x : ℝ) :
    ∑ j ∈ Finset.range (n - k + 1),
        (n.choose k : ℝ) * (k : ℝ) ^ j * x ^ j *
          probDegRWhitney m lam Y μ (k : ℝ) (n - k) j =
      partialBellPoly n k (fun j ↦ (j : ℝ) * probDegDowling m lam Y μ (j - 1) x) := by
  let seq : ℕ → ℝ := fun j ↦ (j : ℝ) * probDegDowling m lam Y μ (j - 1) x
  let E : ℝ⟦X⟧ := probDegExpSeries m lam Y μ
  have hXmul : PowerSeries.X * probDegDowlingSeries m lam Y μ x =
      PowerSeries.mk fun j ↦
        if j = 0 then 0 else algebraMap ℚ ℝ (1 / (j.factorial : ℚ)) * seq j := by
    ext j
    cases j with
    | zero => simp
    | succ j =>
      simp only [PowerSeries.coeff_succ_X_mul, coeff_probDegDowlingSeries, PowerSeries.coeff_mk,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, eq_ratCast, Rat.cast_div,
        Rat.cast_one, Rat.cast_natCast]
      dsimp only [seq]
      rw [Nat.add_sub_cancel, Nat.factorial_succ]
      push_cast
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
  have hDpow : probDegDowlingSeries m lam Y μ x ^ k =
      probDegRDowlingSeries m lam Y μ (k : ℝ) ((k : ℝ) * x) := by
    have hu0 : PowerSeries.constantCoeff (PowerSeries.C (x / m) * (E - 1)) = 0 := by simp [E]
    rw [probDegDowlingSeries_eq_mul_subst_exp, mul_pow, degExp_pow_nat, subst_exp_pow_nat hu0,
      probDegRDowlingSeries_eq_mul_subst_exp]
    congr 2
    rw [← mul_assoc, ← map_mul, mul_div_assoc']
  have hgen := congrArg (PowerSeries.coeff n)
    (PowerSeries.inv_factorial_smul_mk_pow_eq_mk_partialBellPoly (R := ℝ) k seq)
  rw [← hXmul, mul_pow, hDpow, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left hkn, coeff_probDegRDowlingSeries, PowerSeries.coeff_mk, smul_eq_mul] at hgen
  simp only [one_div, map_inv₀, map_natCast] at hgen
  have hmul := congrArg ((n.factorial : ℝ) * ·) hgen
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hL : (n.factorial : ℝ) *
        ((k.factorial : ℝ)⁻¹ *
          (((n - k).factorial : ℝ)⁻¹ * probDegRDowling m lam Y μ (k : ℝ) (n - k) ((k : ℝ) * x))) =
      (n.choose k : ℝ) * probDegRDowling m lam Y μ (k : ℝ) (n - k) ((k : ℝ) * x) := by
    have hch := factorial_mul_inv_factorial_mul_inv_factorial_sub hkn
    linear_combination probDegRDowling m lam Y μ (k : ℝ) (n - k) ((k : ℝ) * x) * hch
  have hR : (n.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * partialBellPoly n k seq) =
      partialBellPoly n k seq := by
    field_simp [hn0]
  rw [hL, hR, probDegRDowling_def, Finset.mul_sum] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow]
  ring

/-- Partial Bell polynomial expansion of the difference
$D_{m, \lambda}^Y(j, x) - (1)_{j, \lambda}$ in terms of classical Stirling numbers of the second
kind and $W_{m, \lambda}^{(Y, k)}(n, j)$. -/
theorem partialBellPoly_probDegDowling_sub_eq_sum_stirlingSecond
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n k : ℕ) (x : ℝ) :
    partialBellPoly n k
        (fun j ↦ probDegDowling m lam Y μ j x - degenerateDescFactorial lam 1 j) =
      ∑ j ∈ Finset.Icc k n,
        (j.stirlingSecond k : ℝ) * probDegRWhitney m lam Y μ (k : ℝ) n j * x ^ j := by
  let seq : ℕ → ℝ := fun j ↦ probDegDowling m lam Y μ j x - degenerateDescFactorial lam 1 j
  let E : ℝ⟦X⟧ := probDegExpSeries m lam Y μ
  let u : ℝ⟦X⟧ := PowerSeries.C (x / m) * (E - 1)
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [u, E]
  have hu_sub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hdiff : probDegDowlingSeries m lam Y μ x - PowerSeries.degExp lam 1 =
      PowerSeries.mk fun j ↦
        if j = 0 then 0 else algebraMap ℚ ℝ (1 / (j.factorial : ℚ)) * seq j := by
    ext j
    cases j with
    | zero =>
      simp only [map_sub, coeff_probDegDowlingSeries, probDegDowling_zero, Nat.factorial_zero,
        Nat.cast_one, inv_one, mul_one, PowerSeries.coeff_degExp, degenerateDescFactorial_zero,
        Algebra.smul_def, map_one, sub_self, PowerSeries.coeff_mk, ↓reduceIte]
    | succ j =>
      simp only [map_sub, coeff_probDegDowlingSeries, PowerSeries.coeff_degExp,
        Algebra.smul_def, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, PowerSeries.coeff_mk,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Rat.cast_div, Rat.cast_one]
      dsimp only [seq]
      ring
  have hfact : PowerSeries.degExp lam (k : ℝ) * (PowerSeries.stirlingSecondPow ℝ k).subst u =
      algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) •
        (probDegDowlingSeries m lam Y μ x - PowerSeries.degExp lam 1) ^ k := by
    have hmul : probDegDowlingSeries m lam Y μ x - PowerSeries.degExp lam 1 =
        PowerSeries.degExp lam 1 * ((PowerSeries.exp ℝ).subst u - 1) := by
      rw [probDegDowlingSeries_eq_mul_subst_exp]; ring
    rw [hmul, mul_pow, degExp_pow_nat,
      PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
      PowerSeries.subst_smul hu_sub, mul_smul_comm, PowerSeries.subst_pow hu_sub,
      PowerSeries.subst_sub hu_sub, ← PowerSeries.coe_substAlgHom hu_sub, map_one]
  have hgen := congrArg (PowerSeries.coeff n)
    (PowerSeries.inv_factorial_smul_mk_pow_eq_mk_partialBellPoly (R := ℝ) k seq)
  rw [← hdiff, ← hfact, coeff_mul_subst_eq_sum _ _ hu0 n, PowerSeries.coeff_mk] at hgen
  simp only [one_div, map_inv₀, map_natCast] at hgen
  have hmul := congrArg ((n.factorial : ℝ) * ·) hgen
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hR : (n.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * partialBellPoly n k seq) =
      partialBellPoly n k seq := by
    field_simp [hn0]
  rw [hR, Finset.mul_sum] at hmul
  have hsum : partialBellPoly n k seq =
      ∑ j ∈ Finset.range (n + 1),
        (j.stirlingSecond k : ℝ) * probDegRWhitney m lam Y μ (k : ℝ) n j * x ^ j := by
    rw [← hmul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have huj : u ^ j * PowerSeries.degExp lam (k : ℝ) =
        (x ^ j * (j.factorial : ℝ)) • probDegRWhitneySeries m lam Y μ (k : ℝ) j := by
      have hu_eq : u = PowerSeries.C x * (m⁻¹ • (E - 1)) := by
        simp only [u, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, div_eq_mul_inv]
      rw [hu_eq, mul_pow, ← map_pow, mul_assoc, ← PowerSeries.smul_eq_C_mul,
        probDegRWhitneySeries_def, smul_smul]
      have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [mul_assoc, mul_inv_cancel₀ hj0, mul_one]
    rw [PowerSeries.coeff_stirlingSecondPow, huj, PowerSeries.coeff_smul,
      coeff_probDegRWhitneySeries, smul_eq_mul, eq_ratCast]
    push_cast
    have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    field_simp [hj0, hn0]
  rw [hsum]
  symm
  refine Finset.sum_subset (fun j hj ↦ ?_) fun j hj hjn ↦ ?_
  · rw [Finset.mem_Icc] at hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc, not_and] at hjn
    have hjk : j < k := by omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hjk, Nat.cast_zero, zero_mul, zero_mul]

end BellIdentities

/-! ### Higher-order and first derivatives with respect to $x$ -/

section Derivatives

/-- Higher-order derivative formula for $x \mapsto D_{m, \lambda}^Y(n, x)$ of order $k \le n$
($m \neq 0$). -/
theorem iteratedDeriv_probDegDowling
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≠ 0) {n k : ℕ} (hkn : k ≤ n) (x : ℝ) :
    iteratedDeriv k (fun y ↦ probDegDowling m lam Y μ n y) x =
      (k.factorial : ℝ) *
        ∑ j ∈ Finset.range (n - k + 1),
          (n.choose j : ℝ) * probDegDowling m lam Y μ j x *
            probDegStirlingSecond (lam / m) Y μ (n - j) k * m ^ (n - k - j) := by
  let E : ℝ⟦X⟧ := probDegExpSeries m lam Y μ
  let w : ℝ⟦X⟧ := m⁻¹ • (E - 1)
  have hw0 : PowerSeries.constantCoeff w = 0 := by simp [w, E]
  let G : ℝ⟦X⟧ := PowerSeries.X ^ k * PowerSeries.rescale x (PowerSeries.exp ℝ)
  have hG_coeff : ∀ l : ℕ, PowerSeries.coeff l G =
      if k ≤ l then x ^ (l - k) * ((l - k).factorial : ℝ)⁻¹ else 0 := fun l ↦ by
    dsimp only [G]
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hl
    · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, eq_ratCast]
      push_cast; simp [one_div]
    · rfl
  have hG_subst : G.subst w = w ^ k * (PowerSeries.exp ℝ).subst (PowerSeries.C x * w) := by
    have hw_sub : PowerSeries.HasSubst w := PowerSeries.HasSubst.of_constantCoeff_zero' hw0
    have hcx_sub : PowerSeries.HasSubst (x • PowerSeries.X : ℝ⟦X⟧) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    dsimp only [G]
    rw [PowerSeries.subst_mul hw_sub, PowerSeries.subst_pow hw_sub, PowerSeries.subst_X hw_sub,
      PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply hcx_sub hw_sub,
      PowerSeries.subst_smul hw_sub, PowerSeries.subst_X hw_sub, PowerSeries.smul_eq_C_mul]
  have hway1 : (n.factorial : ℝ) * PowerSeries.coeff n (w ^ k * probDegDowlingSeries m lam Y μ x) =
      iteratedDeriv k (fun y ↦ probDegDowling m lam Y μ n y) x := by
    have hser : w ^ k * probDegDowlingSeries m lam Y μ x =
        PowerSeries.degExp lam 1 * G.subst w := by
      rw [probDegDowlingSeries_eq_mul_subst_exp, hG_subst,
        show PowerSeries.C (x / m) * (E - 1) = PowerSeries.C x * w by
          simp only [w, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, div_eq_mul_inv]]
      ring
    rw [hser, coeff_mul_subst_eq_sum _ _ hw0 n, Finset.mul_sum]
    have hterm_sum : ∑ l ∈ Finset.range (n + 1),
          (n.factorial : ℝ) *
            (PowerSeries.coeff l G * PowerSeries.coeff n (w ^ l * PowerSeries.degExp lam 1)) =
        ∑ l ∈ Finset.range (n + 1),
          probDegWhitney m lam Y μ n l * ((l.descFactorial k : ℝ) * x ^ (l - k)) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hwl : w ^ l * PowerSeries.degExp lam 1 =
          (l.factorial : ℝ) • probDegRWhitneySeries m lam Y μ 1 l := by
        rw [probDegRWhitneySeries_def, smul_smul]
        have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
        rw [mul_inv_cancel₀ hl0, one_smul]
      rw [hwl, PowerSeries.coeff_smul, coeff_probDegRWhitneySeries, smul_eq_mul,
        probDegRWhitney_one_eq_probDegWhitney, hG_coeff l]
      split_ifs with hl
      · have hdesc : ((l - k).factorial : ℝ) * (l.descFactorial k : ℝ) = (l.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_mul_descFactorial hl
        have hlk0 : ((l - k).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l - k))
        have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        rw [← hdesc]
        field_simp [hlk0, hn0]
      · have hlt : l < k := Nat.lt_of_not_ge hl
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, mul_zero,
          zero_mul, mul_zero]
    rw [hterm_sum]
    have hfun : (fun y ↦ probDegDowling m lam Y μ n y) =
        fun y ↦ ∑ l ∈ Finset.range (n + 1), probDegWhitney m lam Y μ n l * y ^ l := by
      ext y; exact probDegDowling_eq_sum_probDegWhitney m lam Y μ n y
    rw [hfun, iteratedDeriv_fun_sum (fun l _ ↦ by fun_prop)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  have hway2 : (n.factorial : ℝ) * PowerSeries.coeff n (w ^ k * probDegDowlingSeries m lam Y μ x) =
      (k.factorial : ℝ) *
        ∑ j ∈ Finset.range (n - k + 1),
          (n.choose j : ℝ) * probDegDowling m lam Y μ j x *
            probDegStirlingSecond (lam / m) Y μ (n - j) k * m ^ (n - k - j) := by
    have hwk : w ^ k =
        ((k.factorial : ℝ) * (m ^ k)⁻¹) •
          PowerSeries.rescale m (probDegStirlingSecondSeries (lam / m) Y μ k) := by
      have heq : w =
          PowerSeries.C m⁻¹ * PowerSeries.rescale m (probDegExpSeries 1 (lam / m) Y μ - 1) := by
        dsimp only [w, E]
        rw [probDegExpSeries_eq_rescale hm, PowerSeries.smul_eq_C_mul, map_sub, map_one]
      have hpow_res :
          PowerSeries.rescale m (probDegExpSeries 1 (lam / m) Y μ - 1) ^ k =
            PowerSeries.rescale m ((probDegExpSeries 1 (lam / m) Y μ - 1) ^ k) :=
        (map_pow _ _ _).symm
      rw [heq, mul_pow, ← map_pow, inv_pow, hpow_res, ← PowerSeries.smul_eq_C_mul,
        probDegStirlingSecondSeries_def, rescale_smul_eq, smul_smul,
        mul_comm (k.factorial : ℝ) (m ^ k)⁻¹, mul_assoc (m ^ k)⁻¹,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), mul_one]
    rw [hwk, smul_mul_assoc, mul_comm (PowerSeries.rescale m _), PowerSeries.coeff_smul,
      smul_eq_mul, ← mul_assoc, mul_comm (n.factorial : ℝ), mul_assoc ((k.factorial : ℝ) * _),
      factorial_mul_coeff_mul _ _ n (fun j ↦ probDegDowling m lam Y μ j x)
        (fun l ↦ m ^ l * probDegStirlingSecond (lam / m) Y μ l k)
        (fun j ↦ coeff_probDegDowlingSeries m lam Y μ x j)
        (fun l ↦ by rw [PowerSeries.coeff_rescale, coeff_probDegStirlingSecondSeries]; ring)]
    have htrunc : ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℝ) * probDegDowling m lam Y μ j x *
            (m ^ (n - j) * probDegStirlingSecond (lam / m) Y μ (n - j) k) =
        ∑ j ∈ Finset.range (n - k + 1),
          (n.choose j : ℝ) * probDegDowling m lam Y μ j x *
            (m ^ (n - j) * probDegStirlingSecond (lam / m) Y μ (n - j) k) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega : n - k + 1 ≤ n + 1))
        fun j hj hjn ↦ ?_
      rw [Finset.mem_range] at hj hjn
      rw [probDegStirlingSecond_eq_zero_of_lt (lam / m) Y μ (by omega : n - j < k),
        mul_zero, mul_zero]
    rw [htrunc, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjnk : j ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : m ^ (n - j) = m ^ k * m ^ (n - k - j) := by
      rw [← pow_add, show k + (n - k - j) = n - j by omega]
    rw [hpow]
    have hmk0 : m ^ k ≠ 0 := pow_ne_zero k hm
    field_simp [hmk0]
  rw [← hway1, hway2]

/-- First-derivative formula for $x \mapsto D_{m, \lambda}^Y(n, x)$ ($n \ge 1$, $m \neq 0$). -/
theorem deriv_probDegDowling
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (m lam : ℝ) (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hm : m ≠ 0) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    deriv (fun y ↦ probDegDowling m lam Y μ n y) x =
      ∑ j ∈ Finset.Icc 0 (n - 1),
        (n.choose j : ℝ) *
          (∫ ω, degenerateDescFactorial (lam / m) (Y ω) (n - j) ∂μ) *
          probDegDowling m lam Y μ j x * m ^ (n - j - 1) := by
  rw [← iteratedDeriv_one, iteratedDeriv_probDegDowling m lam Y μ hm hn x, Nat.factorial_one,
    Nat.cast_one, one_mul, show Finset.range (n - 1 + 1) = Finset.Icc 0 (n - 1) by ext; simp]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n - 1 := (Finset.mem_Icc.mp hj).2
  rw [probDegStirlingSecond_one_right (lam / m) Y μ (by omega : 1 ≤ n - j),
    show n - 1 - j = n - j - 1 by omega]
  ring

end Derivatives

/-! ### Non-vacuity and separation witness -/

section Witness

private lemma rademacher_prob_measure :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) := by
  refine ⟨?_⟩
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

private lemma integral_rademacher (f : Bool → ℝ) :
    ∫ b, f b ∂((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) =
      (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  let μ₁ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let μ₂ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hi₁ : Integrable f μ₁ := (integrable_dirac (by norm_num)).smul_measure (by norm_num)
  have hi₂ : Integrable f μ₂ := (integrable_dirac (by norm_num)).smul_measure (by norm_num)
  rw [integral_add_measure hi₁ hi₂, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

/-- Joint intended-domain non-vacuity and separation witness on a symmetric Rademacher
distribution ($Y = \pm 1$ with probability $1/2$ each): verifies all standing assumptions and
separates $\lambda = 1$ from $\lambda = 0$ as well as non-constant $Y$ from constant $1$. -/
theorem exists_probDegDowling_separation_witness :
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let Y : Bool → ℝ := fun b ↦ if b then 1 else -1
    IsProbabilityMeasure μ ∧ (2 : ℝ) ≠ 0 ∧
      (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y μ) ∧
      probDegDowling 2 1 Y μ 2 1 = 2 ∧
      probDegDowling 2 0 Y μ 2 1 = 3 ∧
      probDegDowling 2 1 (fun _ ↦ 1) μ 2 1 = 4 := by
  dsimp only
  let μ : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  let Y : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hprob : IsProbabilityMeasure μ := rademacher_prob_measure
  have hint : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y μ) := by
    refine zero_mem_interior_integrableExpSet_of_exists_integrable ⟨1, one_pos, fun t _ ↦ ?_⟩
    exact Integrable.add_measure
      ((integrable_dirac (by norm_num)).smul_measure (by norm_num))
      ((integrable_dirac (by norm_num)).smul_measure (by norm_num))
  have hY1 : ∀ lam : ℝ,
      ∫ ω, degenerateDescFactorial lam (2 * Y ω) 1 ∂μ = 0 := fun lam ↦ by
    dsimp only [μ]
    rw [integral_rademacher]
    simp [Y]
  have hY2 : ∀ lam : ℝ,
      ∫ ω, degenerateDescFactorial lam (2 * Y ω) 2 ∂μ = 4 := fun lam ↦ by
    dsimp only [μ]
    rw [integral_rademacher]
    simp only [Y, ↓reduceIte, Bool.false_eq_true, degenerateDescFactorial_two]
    ring
  have heval_Y : ∀ lam : ℝ, probDegDowling 2 lam Y μ 2 1 = 3 - lam := fun lam ↦ by
    rw [probDegDowling_eq_sum_completeBellPoly, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Combinatorics.completeBellPoly_zero, Combinatorics.completeBellPoly_one,
      Combinatorics.completeBellPoly_two]
    rw [hY1 lam, hY2 lam]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, degenerateDescFactorial_zero,
      degenerateDescFactorial_one, degenerateDescFactorial_two]
    ring
  have hconst : probDegDowling 2 1 (fun _ ↦ 1) μ 2 1 = 4 := by
    rw [probDegDowling_eq_sum_completeBellPoly, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    have hI1 : ∫ ω : Bool, degenerateDescFactorial 1 (2 * (fun _ : Bool ↦ (1 : ℝ)) ω) 1 ∂μ = 2 := by
      dsimp only [μ]; rw [integral_rademacher]; norm_num
    have hI2 : ∫ ω : Bool, degenerateDescFactorial 1 (2 * (fun _ : Bool ↦ (1 : ℝ)) ω) 2 ∂μ = 2 := by
      dsimp only [μ]; rw [integral_rademacher, degenerateDescFactorial_two]; norm_num
    simp only [Combinatorics.completeBellPoly_zero, Combinatorics.completeBellPoly_one,
      Combinatorics.completeBellPoly_two]
    rw [hI1, hI2]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, degenerateDescFactorial_zero,
      degenerateDescFactorial_one, degenerateDescFactorial_two]
    norm_num
  refine ⟨hprob, by norm_num, hint, ?_, ?_, hconst⟩
  · rw [heval_Y]; norm_num
  · rw [heval_Y]; norm_num

end Witness

end Papers.arxiv_2312_09485
