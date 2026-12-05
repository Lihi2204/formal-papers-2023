module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hye Kyung Kim,
   "Generalized degenerate stirling numbers arising from degenerate boson normal ordering",
   arXiv:2305.04302 (v1), https://arxiv.org/abs/2305.04302v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04302.GeneralizedDegenerateStirling
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Papers.arxiv_2305_04302.DegenerateLah
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Generalized Dobiński Formulas, Gamma-Ratio Identities, and Coherent-State Series

This module formalizes the real and complex Dobiński-type infinite series for generalized
degenerate $(r, s)$-Bell polynomials and numbers, the Gamma-ratio series representation for
classical $(r, s)$-Bell numbers, and the $n \ge 1$ Dobiński series at $x = \|z\|^2$ and
$\|z\| = 1$, under standard Lean axioms.

## Main declarations

- `hasSum_real_descPochhammer_div_factorial`, `hasSum_complex_descPochhammer_div_factorial`:
  falling-factorial exponential series $\sum_{k=0}^{\infty} \frac{(k)_l}{k!} x^k = x^l e^x$.
- `hasSum_eval_genDegFactPoly_div_factorial`, `hasSum_genDegBellEval_dobinski`,
  `tsum_eval_genDegFactPoly_div_factorial`, `tsum_eval_genDegFactPoly_div_factorial_div_exp`,
  `hasSum_genDegBellEval_dobinski_of_le`, `tsum_genDegBellEval_dobinski_of_le`,
  `hasSum_genDegBellNumber_dobinski`, `tsum_genDegBellNumber_dobinski`,
  `hasSum_genDegBellEval_self`, `tsum_genDegBellEval_self`,
  `hasSum_degenerateBellPoly_dobinski`, `tsum_degenerateBellPoly_dobinski`, and complex
  counterparts: real and complex Dobiński formulas for $\phi_{n, \lambda}^{(r, s)}(x)$,
  $\phi_{n, \lambda}^{(r, s)}$, $\phi_{n, \lambda}^{(r, r)}(x)$, and $\phi_{n, \lambda}(x)$.
- `prod_descPochhammer_eq_pow_mul_prod_add`, `prod_range_add_eq_Gamma_div`,
  `prod_descPochhammer_eq_pow_mul_prod_Gamma_div`, `gamma_shift_arg_pos`,
  `hasSum_genBellNumber_gamma_shift`, `hasSum_genBellNumber_gamma_shift_series`,
  `genBellNumber_eq_gamma_series_shift`, `eq_22_gamma_pole_witness`: pole-free Gamma-ratio
  Dobiński formula for $\phi_n^{(r, s)}$ indexed over $k = m + s$ and analytic blowup witness for
  the unshifted $\Gamma$ poles at $k < s$.
- `degenerateDescFactorial_descPochhammer_zero_eq_zero`,
  `hasSum_genDegBellEval_norm_sq_ite`, `tsum_genDegBellEval_norm_sq_ite`,
  `hasSum_genDegBellEval_norm_sq_succ`, `tsum_genDegBellEval_norm_sq_succ`,
  `hasSum_genDegBellNumber_self_ite`, `tsum_genDegBellNumber_self_ite`,
  `hasSum_genDegBellNumber_self_succ`, `tsum_genDegBellNumber_self_succ`, and complex
  counterparts: $n \ge 1$ Dobiński series for $\phi_{k, \lambda}^{(r, r)}(\|z\|^2)$ and
  $\phi_{k, \lambda}^{(r, r)}$.
- `exists_dobinskiGamma_witness`: non-vacuity evaluations, separation witnesses, and hypothesis
  sharpness counterexamples.

## Source correspondence

Source file: `main.tex` (`arXiv:2305.04302v1`):

- Section 2 Eqs. (16)–(20) and Theorem 2 (lines 286–328):
  `hasSum_real_descPochhammer_div_factorial`, `hasSum_eval_genDegFactPoly_div_factorial`,
  `hasSum_genDegBellEval_dobinski`, `tsum_eval_genDegFactPoly_div_factorial`,
  `tsum_eval_genDegFactPoly_div_factorial_div_exp`, `tsum_genDegBellEval_dobinski_of_le`,
  `tsum_genDegBellNumber_dobinski`, `tsum_genDegBellEval_self`, `tsum_degenerateBellPoly_dobinski`,
  and complex variants. Note that Theorem 2 is stated under Section 2's standing hypothesis
  $r \ge s \ge 1$ and $n \ge 1$; the $\mathbb{N}$-subtraction formula holds for all
  $r, s, n \in \mathbb{N}$ and the real/complex subtraction form holds whenever $s \le r$.
- Section 2 Eqs. (21)–(22) and Theorem 3 (lines 332–357):
  `prod_descPochhammer_eq_pow_mul_prod_add`, `prod_range_add_eq_Gamma_div`,
  `prod_descPochhammer_eq_pow_mul_prod_Gamma_div`, `gamma_shift_arg_pos`,
  `hasSum_genBellNumber_gamma_shift`, `hasSum_genBellNumber_gamma_shift_series`,
  `genBellNumber_eq_gamma_series_shift`, `eq_22_gamma_pole_witness`. While Theorem 3 is stated for
  $r > s \ge 1$ and $n \ge 1$, the shifted series starting at $k = m + s$ also holds at $s = 0$
  (where the empty product equals $1$), so $s < r$ and $1 \le n$ are the exact sharp hypotheses.
- Section 2 Eqs. (46)–(48) and Theorem 11 (lines 675–698):
  `degenerateDescFactorial_descPochhammer_zero_eq_zero`,
  `hasSum_genDegBellEval_norm_sq_ite`, `tsum_genDegBellEval_norm_sq_ite`,
  `hasSum_genDegBellEval_norm_sq_succ`, `tsum_genDegBellEval_norm_sq_succ`,
  `hasSum_genDegBellNumber_self_ite`, `tsum_genDegBellNumber_self_ite`,
  `hasSum_genDegBellNumber_self_succ`, `tsum_genDegBellNumber_self_succ`, and complex variants.

## Formalization Notes

- Eqs. (21)–(22) and Theorem 3 (`main.tex` lines 332–357) index the Gamma-ratio series starting at
  $k = 0$ for all $r > s \ge 1$ and $n \ge 1$; however, for every $0 \le k < s$, the factor at
  $l = k + 1 \in \{1, \dots, s\}$ has denominator argument $(k - l + 1)/(r - s) = 0$ (and for
  $s \ge 2, k = 0, l = 2, r = 3, n = 1$, both numerator and denominator hit nonpositive integers
  $0$ and $-1$), where $\lvert\Gamma(y)\rvert \to +\infty$ (`eq_22_gamma_pole_witness`).
  Restricting the sum to $k \ge s$ (reindexed as $k = m + s$ in `hasSum_genBellNumber_gamma_shift`
  and `genBellNumber_eq_gamma_series_shift`) keeps every Gamma argument strictly positive
  (`gamma_shift_arg_pos`).
-/

@[expose] public section

open Finset Polynomial
open scoped Topology

namespace Papers.arxiv_2305_04302

/-! ### Falling-factorial exponential series -/

section DescPochhammerSeries

private lemma hasSum_descPochhammer_div_factorial_normed {𝕜 : Type*} [NormedField 𝕜]
    [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜] (l : ℕ) (x : 𝕜) :
    HasSum (fun k : ℕ ↦ ((descPochhammer 𝕜 l).eval (k : 𝕜) / (k.factorial : 𝕜)) * x ^ k)
      (x ^ l * NormedSpace.exp x) := by
  rw [← hasSum_nat_add_iff' l]
  have hprefix : ∑ k ∈ Finset.range l,
      ((descPochhammer 𝕜 l).eval (k : 𝕜) / (k.factorial : 𝕜)) * x ^ k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk), Nat.cast_zero, zero_div,
        zero_mul]
  rw [hprefix, sub_zero]
  refine ((NormedSpace.expSeries_div_hasSum_exp x).mul_left (x ^ l)).congr_fun fun m ↦ ?_
  have hfac : ((m.factorial : 𝕜) * ((m + l).descFactorial l : 𝕜)) =
      (((m + l).factorial : ℕ) : 𝕜) := by
    have hnat := Nat.factorial_mul_descFactorial (Nat.le_add_left l m)
    rw [Nat.add_sub_cancel] at hnat
    exact_mod_cast hnat
  have hm_ne : (m.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hml_ne : (((m + l).factorial : ℕ) : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + l))
  have hratio : (m.factorial : 𝕜)⁻¹ =
      ((m + l).descFactorial l : 𝕜) * ((m + l).factorial : 𝕜)⁻¹ := by
    field_simp [hm_ne, hml_ne]; exact hfac.symm
  calc ((descPochhammer 𝕜 l).eval ((m + l : ℕ) : 𝕜) / ((m + l).factorial : 𝕜)) *
        x ^ (m + l)
      = (((m + l).descFactorial l : 𝕜) * ((m + l).factorial : 𝕜)⁻¹) * x ^ (m + l) := by
          rw [descPochhammer_eval_eq_descFactorial, div_eq_mul_inv]
    _ = (m.factorial : 𝕜)⁻¹ * (x ^ m * x ^ l) := by
          rw [← hratio, add_comm m l, pow_add, mul_comm (x ^ l)]
    _ = x ^ l * (x ^ m / (m.factorial : 𝕜)) := by
          rw [div_eq_mul_inv]; ring

/-- Real falling-factorial exponential series
$\sum_{k=0}^{\infty} \frac{(k)_l}{k!} x^k = x^l e^x$ for all $l \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem hasSum_real_descPochhammer_div_factorial (l : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ ((descPochhammer ℝ l).eval (k : ℝ) / (k.factorial : ℝ)) * x ^ k)
      (x ^ l * Real.exp x) := by
  simpa only [Real.exp_eq_exp_ℝ] using hasSum_descPochhammer_div_factorial_normed l x

/-- Complex falling-factorial exponential series
$\sum_{k=0}^{\infty} \frac{(k)_l}{k!} z^k = z^l e^z$ for all $l \in \mathbb{N}$ and
$z \in \mathbb{C}$. -/
theorem hasSum_complex_descPochhammer_div_factorial (l : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ ((descPochhammer ℂ l).eval (k : ℂ) / (k.factorial : ℂ)) * z ^ k)
      (z ^ l * Complex.exp z) := by
  simpa only [Complex.exp_eq_exp_ℂ] using hasSum_descPochhammer_div_factorial_normed l z

end DescPochhammerSeries

/-! ### Generalized Dobiński identities for (r, s)-Bell polynomials and numbers -/

section GeneralizedDobinski

private lemma hasSum_eval_genDegFactPoly_div_factorial_normed {𝕜 : Type*} [NormedField 𝕜]
    [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜] (lam x : 𝕜) (r s n : ℕ) :
    HasSum (fun k : ℕ ↦ (k.factorial : 𝕜)⁻¹ * (genDegFactPoly 𝕜 lam r s n).eval (k : 𝕜) * x ^ k)
      (NormedSpace.exp x * genDegBellEval lam x r s n) := by
  have hsum : HasSum (fun k : ℕ ↦ ∑ l ∈ Finset.range (n * s + 1),
        genDegStirlingSecond lam r s n l *
          (((descPochhammer 𝕜 l).eval (k : 𝕜) / (k.factorial : 𝕜)) * x ^ k))
      (∑ l ∈ Finset.range (n * s + 1),
        genDegStirlingSecond lam r s n l * (x ^ l * NormedSpace.exp x)) :=
    hasSum_sum fun l _ ↦ (hasSum_descPochhammer_div_factorial_normed l x).mul_left _
  have hrhs : ∑ l ∈ Finset.range (n * s + 1),
        genDegStirlingSecond lam r s n l * (x ^ l * NormedSpace.exp x) =
      NormedSpace.exp x * genDegBellEval lam x r s n := by
    rw [genDegBellEval_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
  rw [hrhs] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [genDegFactPoly_eq_sum_genDegStirlingSecond, Polynomial.eval_finsetSum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, div_eq_mul_inv]
  ring

private lemma hasSum_prod_Icc_genDegBellEval_normed {𝕜 : Type*} [NormedField 𝕜]
    [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜] (lam x : 𝕜) (r s n : ℕ) :
    HasSum (fun k : ℕ ↦ NormedSpace.exp (-x) * ((k.factorial : 𝕜)⁻¹ *
        (∏ j ∈ Finset.Icc 1 n, ((descPochhammer 𝕜 s).eval
          ((k : 𝕜) + (((j - 1) * (r - s) : ℕ) : 𝕜)) - ((n - j : ℕ) : 𝕜) * lam)) * x ^ k))
      (genDegBellEval lam x r s n) := by
  have h := (hasSum_eval_genDegFactPoly_div_factorial_normed lam x r s n).mul_left
    (NormedSpace.exp (-x))
  have hexp : NormedSpace.exp (-x) * (NormedSpace.exp x * genDegBellEval lam x r s n) =
      genDegBellEval lam x r s n := by
    rw [← mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl x)),
      neg_add_cancel, NormedSpace.exp_zero, one_mul]
  rw [hexp] at h
  refine h.congr_fun fun k ↦ ?_
  rw [eval_genDegFactPoly_eq_prod_Icc]

private lemma prod_Icc_nat_sub_eq_cast_sub {𝕜 : Type*} [CommRing 𝕜] (lam x : 𝕜) {r s : ℕ}
    (hsr : s ≤ r) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, ((descPochhammer 𝕜 s).eval (x + (((j - 1) * (r - s) : ℕ) : 𝕜)) -
        ((n - j : ℕ) : 𝕜) * lam) =
      ∏ j ∈ Finset.Icc 1 n, ((descPochhammer 𝕜 s).eval
        (x + ((j : 𝕜) - 1) * ((r : 𝕜) - s)) - ((n : 𝕜) - j) * lam) := by
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [Nat.cast_mul, Nat.cast_sub hj.1, Nat.cast_sub hsr, Nat.cast_sub hj.2, Nat.cast_one]

/-- Real Dobiński `HasSum` identity for `(genDegFactPoly ℝ lam r s n).eval` with target
`Real.exp x * genDegBellEval lam x r s n`. -/
theorem hasSum_eval_genDegFactPoly_div_factorial (lam x : ℝ) (r s n : ℕ) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (genDegFactPoly ℝ lam r s n).eval (k : ℝ) * x ^ k)
      (Real.exp x * genDegBellEval lam x r s n) := by
  simpa only [Real.exp_eq_exp_ℝ] using
    hasSum_eval_genDegFactPoly_div_factorial_normed lam x r s n

/-- Real Dobiński `HasSum` identity for `genDegBellEval lam x r s n` in `Finset.Icc 1 n` product
form with `Real.exp (-x)` inside the sum. -/
theorem hasSum_genDegBellEval_dobinski (lam x : ℝ) (r s n : ℕ) :
    HasSum (fun k : ℕ ↦ Real.exp (-x) * ((k.factorial : ℝ)⁻¹ *
        (∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℝ s).eval
          ((k : ℝ) + (((j - 1) * (r - s) : ℕ) : ℝ)) - ((n - j : ℕ) : ℝ) * lam)) * x ^ k))
      (genDegBellEval lam x r s n) := by
  simpa only [Real.exp_eq_exp_ℝ] using hasSum_prod_Icc_genDegBellEval_normed lam x r s n

/-- Real Dobiński `tsum` identity for generalized degenerate $(r, s)$-Bell polynomials with factor
`Real.exp (-x)`. -/
theorem tsum_eval_genDegFactPoly_div_factorial (lam x : ℝ) (r s n : ℕ) :
    genDegBellEval lam x r s n = Real.exp (-x) * ∑' k : ℕ, (k.factorial : ℝ)⁻¹ *
      (∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℝ s).eval
        ((k : ℝ) + (((j - 1) * (r - s) : ℕ) : ℝ)) - ((n - j : ℕ) : ℝ) * lam)) * x ^ k := by
  have h := hasSum_eval_genDegFactPoly_div_factorial lam x r s n
  have hts : ∑' k : ℕ, (k.factorial : ℝ)⁻¹ *
      (∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℝ s).eval
        ((k : ℝ) + (((j - 1) * (r - s) : ℕ) : ℝ)) - ((n - j : ℕ) : ℝ) * lam)) * x ^ k =
      Real.exp x * genDegBellEval lam x r s n := by
    simpa only [eval_genDegFactPoly_eq_prod_Icc] using h.tsum_eq
  rw [hts, ← mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero x), one_mul]

/-- Real Dobiński `tsum` identity for generalized degenerate $(r, s)$-Bell polynomials with
denominator `Real.exp x`. -/
theorem tsum_eval_genDegFactPoly_div_factorial_div_exp (lam x : ℝ) (r s n : ℕ) :
    genDegBellEval lam x r s n = (∑' k : ℕ, (k.factorial : ℝ)⁻¹ *
      (∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℝ s).eval
        ((k : ℝ) + (((j - 1) * (r - s) : ℕ) : ℝ)) - ((n - j : ℕ) : ℝ) * lam)) * x ^ k) /
      Real.exp x := by
  rw [tsum_eval_genDegFactPoly_div_factorial, Real.exp_neg, inv_mul_eq_div]

/-- Real Dobiński `HasSum` identity for `genDegBellEval lam x r s n` when $s \le r$, written with
real subtraction `(r : ℝ) - s`. -/
theorem hasSum_genDegBellEval_dobinski_of_le (lam x : ℝ) {r s : ℕ} (hsr : s ≤ r) (n : ℕ) :
    HasSum (fun k : ℕ ↦ Real.exp (-x) * ((k.factorial : ℝ)⁻¹ *
        (∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℝ s).eval
          ((k : ℝ) + ((j : ℝ) - 1) * ((r : ℝ) - s)) - ((n : ℝ) - j) * lam)) * x ^ k))
      (genDegBellEval lam x r s n) := by
  refine (hasSum_genDegBellEval_dobinski lam x r s n).congr_fun fun k ↦ ?_
  rw [prod_Icc_nat_sub_eq_cast_sub lam (k : ℝ) hsr n]

/-- Real Dobiński `tsum` identity for `genDegBellEval lam x r s n` when $s \le r$, with factor
`Real.exp (-x)`. -/
theorem tsum_genDegBellEval_dobinski_of_le (lam x : ℝ) {r s : ℕ} (hsr : s ≤ r) (n : ℕ) :
    genDegBellEval lam x r s n = Real.exp (-x) * ∑' k : ℕ, (k.factorial : ℝ)⁻¹ *
      (∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℝ s).eval
        ((k : ℝ) + ((j : ℝ) - 1) * ((r : ℝ) - s)) - ((n : ℝ) - j) * lam)) * x ^ k := by
  rw [tsum_eval_genDegFactPoly_div_factorial]
  congr 1; exact tsum_congr fun k ↦ by rw [prod_Icc_nat_sub_eq_cast_sub lam (k : ℝ) hsr n]

/-- Real Dobiński `tsum` identity for `genDegBellEval lam x r s n` when $s \le r$, with
denominator `Real.exp x`. -/
theorem tsum_genDegBellEval_dobinski_div_exp_of_le (lam x : ℝ) {r s : ℕ} (hsr : s ≤ r) (n : ℕ) :
    genDegBellEval lam x r s n = (∑' k : ℕ, (k.factorial : ℝ)⁻¹ *
      (∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℝ s).eval
        ((k : ℝ) + ((j : ℝ) - 1) * ((r : ℝ) - s)) - ((n : ℝ) - j) * lam)) * x ^ k) /
      Real.exp x := by
  rw [tsum_genDegBellEval_dobinski_of_le lam x hsr, Real.exp_neg, inv_mul_eq_div]

/-- Real Dobiński `HasSum` identity for generalized degenerate $(r, s)$-Bell numbers
$\phi_{n, \lambda}^{(r, s)}$. -/
theorem hasSum_genDegBellNumber_dobinski (lam : ℝ) (r s n : ℕ) :
    HasSum (fun k : ℕ ↦ Real.exp (-1) * ((k.factorial : ℝ)⁻¹ *
        ∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℝ s).eval
          ((k : ℝ) + (((j - 1) * (r - s) : ℕ) : ℝ)) - ((n - j : ℕ) : ℝ) * lam)))
      (genDegBellNumber lam r s n) := by
  simpa only [genDegBellNumber_def, one_pow, mul_one] using
    hasSum_genDegBellEval_dobinski lam 1 r s n

/-- Real Dobiński `tsum` identity for $\phi_{n, \lambda}^{(r, s)}$ with factor `Real.exp (-1)`. -/
theorem tsum_genDegBellNumber_dobinski (lam : ℝ) (r s n : ℕ) :
    genDegBellNumber lam r s n = Real.exp (-1) * ∑' k : ℕ, (k.factorial : ℝ)⁻¹ *
      ∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℝ s).eval
        ((k : ℝ) + (((j - 1) * (r - s) : ℕ) : ℝ)) - ((n - j : ℕ) : ℝ) * lam) := by
  simpa only [genDegBellNumber_def, one_pow, mul_one] using
    tsum_eval_genDegFactPoly_div_factorial lam 1 r s n

/-- Real Dobiński `tsum` identity for $\phi_{n, \lambda}^{(r, s)}$ with denominator `Real.exp 1`.
-/
theorem tsum_genDegBellNumber_dobinski_div_exp (lam : ℝ) (r s n : ℕ) :
    genDegBellNumber lam r s n = (∑' k : ℕ, (k.factorial : ℝ)⁻¹ *
      ∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℝ s).eval
        ((k : ℝ) + (((j - 1) * (r - s) : ℕ) : ℝ)) - ((n - j : ℕ) : ℝ) * lam)) /
      Real.exp 1 := by
  rw [tsum_genDegBellNumber_dobinski, Real.exp_neg, inv_mul_eq_div]

/-- Real Dobiński `HasSum` identity for $\phi_{n, \lambda}^{(r, s)}$ when $s \le r$. -/
theorem hasSum_genDegBellNumber_dobinski_of_le (lam : ℝ) {r s : ℕ} (hsr : s ≤ r) (n : ℕ) :
    HasSum (fun k : ℕ ↦ Real.exp (-1) * ((k.factorial : ℝ)⁻¹ *
        ∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℝ s).eval
          ((k : ℝ) + ((j : ℝ) - 1) * ((r : ℝ) - s)) - ((n : ℝ) - j) * lam)))
      (genDegBellNumber lam r s n) := by
  simpa only [genDegBellNumber_def, one_pow, mul_one] using
    hasSum_genDegBellEval_dobinski_of_le lam 1 hsr n

/-- Real Dobiński `tsum` identity for $\phi_{n, \lambda}^{(r, s)}$ when $s \le r$, with factor
`Real.exp (-1)`. -/
theorem tsum_genDegBellNumber_dobinski_of_le (lam : ℝ) {r s : ℕ} (hsr : s ≤ r) (n : ℕ) :
    genDegBellNumber lam r s n = Real.exp (-1) * ∑' k : ℕ, (k.factorial : ℝ)⁻¹ *
      ∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℝ s).eval
        ((k : ℝ) + ((j : ℝ) - 1) * ((r : ℝ) - s)) - ((n : ℝ) - j) * lam) := by
  simpa only [genDegBellNumber_def, one_pow, mul_one] using
    tsum_genDegBellEval_dobinski_of_le lam 1 hsr n

/-- Real Dobiński `tsum` identity for $\phi_{n, \lambda}^{(r, s)}$ when $s \le r$, with
denominator `Real.exp 1`. -/
theorem tsum_genDegBellNumber_dobinski_div_exp_of_le (lam : ℝ) {r s : ℕ} (hsr : s ≤ r) (n : ℕ) :
    genDegBellNumber lam r s n = (∑' k : ℕ, (k.factorial : ℝ)⁻¹ *
      ∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℝ s).eval
        ((k : ℝ) + ((j : ℝ) - 1) * ((r : ℝ) - s)) - ((n : ℝ) - j) * lam)) /
      Real.exp 1 := by
  rw [tsum_genDegBellNumber_dobinski_of_le lam hsr, Real.exp_neg, inv_mul_eq_div]

/-- Complex Dobiński `HasSum` identity for `(genDegFactPoly ℂ lam r s n).eval` with target
`Complex.exp x * genDegBellEval lam x r s n`. -/
theorem hasSum_complex_eval_genDegFactPoly_div_factorial (lam x : ℂ) (r s n : ℕ) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ * (genDegFactPoly ℂ lam r s n).eval (k : ℂ) * x ^ k)
      (Complex.exp x * genDegBellEval lam x r s n) := by
  simpa only [Complex.exp_eq_exp_ℂ] using
    hasSum_eval_genDegFactPoly_div_factorial_normed lam x r s n

/-- Complex Dobiński `HasSum` identity for `genDegBellEval lam x r s n` with `Complex.exp (-x)`
inside the sum. -/
theorem hasSum_complex_genDegBellEval_dobinski (lam x : ℂ) (r s n : ℕ) :
    HasSum (fun k : ℕ ↦ Complex.exp (-x) * ((k.factorial : ℂ)⁻¹ *
        (∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℂ s).eval
          ((k : ℂ) + (((j - 1) * (r - s) : ℕ) : ℂ)) - ((n - j : ℕ) : ℂ) * lam)) * x ^ k))
      (genDegBellEval lam x r s n) := by
  simpa only [Complex.exp_eq_exp_ℂ] using hasSum_prod_Icc_genDegBellEval_normed lam x r s n

/-- Complex Dobiński `tsum` identity for generalized degenerate $(r, s)$-Bell polynomials with
factor `Complex.exp (-x)`. -/
theorem tsum_complex_eval_genDegFactPoly_div_factorial (lam x : ℂ) (r s n : ℕ) :
    genDegBellEval lam x r s n = Complex.exp (-x) * ∑' k : ℕ, (k.factorial : ℂ)⁻¹ *
      (∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℂ s).eval
        ((k : ℂ) + (((j - 1) * (r - s) : ℕ) : ℂ)) - ((n - j : ℕ) : ℂ) * lam)) * x ^ k := by
  have h := hasSum_complex_eval_genDegFactPoly_div_factorial lam x r s n
  have hts : ∑' k : ℕ, (k.factorial : ℂ)⁻¹ *
      (∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℂ s).eval
        ((k : ℂ) + (((j - 1) * (r - s) : ℕ) : ℂ)) - ((n - j : ℕ) : ℂ) * lam)) * x ^ k =
      Complex.exp x * genDegBellEval lam x r s n := by
    simpa only [eval_genDegFactPoly_eq_prod_Icc] using h.tsum_eq
  rw [hts, ← mul_assoc, Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero x), one_mul]

/-- Complex Dobiński `tsum` identity for generalized degenerate $(r, s)$-Bell polynomials with
denominator `Complex.exp x`. -/
theorem tsum_complex_eval_genDegFactPoly_div_factorial_div_exp (lam x : ℂ) (r s n : ℕ) :
    genDegBellEval lam x r s n = (∑' k : ℕ, (k.factorial : ℂ)⁻¹ *
      (∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℂ s).eval
        ((k : ℂ) + (((j - 1) * (r - s) : ℕ) : ℂ)) - ((n - j : ℕ) : ℂ) * lam)) * x ^ k) /
      Complex.exp x := by
  rw [tsum_complex_eval_genDegFactPoly_div_factorial, Complex.exp_neg, inv_mul_eq_div]

/-- Complex Dobiński `HasSum` identity for `genDegBellEval lam x r s n` when $s \le r$. -/
theorem hasSum_complex_genDegBellEval_dobinski_of_le (lam x : ℂ) {r s : ℕ} (hsr : s ≤ r)
    (n : ℕ) :
    HasSum (fun k : ℕ ↦ Complex.exp (-x) * ((k.factorial : ℂ)⁻¹ *
        (∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℂ s).eval
          ((k : ℂ) + ((j : ℂ) - 1) * ((r : ℂ) - s)) - ((n : ℂ) - j) * lam)) * x ^ k))
      (genDegBellEval lam x r s n) := by
  refine (hasSum_complex_genDegBellEval_dobinski lam x r s n).congr_fun fun k ↦ ?_
  rw [prod_Icc_nat_sub_eq_cast_sub lam (k : ℂ) hsr n]

/-- Complex Dobiński `tsum` identity for `genDegBellEval lam x r s n` when $s \le r$, with factor
`Complex.exp (-x)`. -/
theorem tsum_complex_genDegBellEval_dobinski_of_le (lam x : ℂ) {r s : ℕ} (hsr : s ≤ r) (n : ℕ) :
    genDegBellEval lam x r s n = Complex.exp (-x) * ∑' k : ℕ, (k.factorial : ℂ)⁻¹ *
      (∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℂ s).eval
        ((k : ℂ) + ((j : ℂ) - 1) * ((r : ℂ) - s)) - ((n : ℂ) - j) * lam)) * x ^ k := by
  rw [tsum_complex_eval_genDegFactPoly_div_factorial]
  congr 1; exact tsum_congr fun k ↦ by rw [prod_Icc_nat_sub_eq_cast_sub lam (k : ℂ) hsr n]

/-- Complex Dobiński `tsum` identity for `genDegBellEval lam x r s n` when $s \le r$, with
denominator `Complex.exp x`. -/
theorem tsum_complex_genDegBellEval_dobinski_div_exp_of_le (lam x : ℂ) {r s : ℕ} (hsr : s ≤ r)
    (n : ℕ) :
    genDegBellEval lam x r s n = (∑' k : ℕ, (k.factorial : ℂ)⁻¹ *
      (∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℂ s).eval
        ((k : ℂ) + ((j : ℂ) - 1) * ((r : ℂ) - s)) - ((n : ℂ) - j) * lam)) * x ^ k) /
      Complex.exp x := by
  rw [tsum_complex_genDegBellEval_dobinski_of_le lam x hsr, Complex.exp_neg, inv_mul_eq_div]

/-- Complex Dobiński `HasSum` identity for $\phi_{n, \lambda}^{(r, s)}$. -/
theorem hasSum_complex_genDegBellNumber_dobinski (lam : ℂ) (r s n : ℕ) :
    HasSum (fun k : ℕ ↦ Complex.exp (-1) * ((k.factorial : ℂ)⁻¹ *
        ∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℂ s).eval
          ((k : ℂ) + (((j - 1) * (r - s) : ℕ) : ℂ)) - ((n - j : ℕ) : ℂ) * lam)))
      (genDegBellNumber lam r s n) := by
  simpa only [genDegBellNumber_def, one_pow, mul_one] using
    hasSum_complex_genDegBellEval_dobinski lam 1 r s n

/-- Complex Dobiński `tsum` identity for $\phi_{n, \lambda}^{(r, s)}$ with factor
`Complex.exp (-1)`. -/
theorem tsum_complex_genDegBellNumber_dobinski (lam : ℂ) (r s n : ℕ) :
    genDegBellNumber lam r s n = Complex.exp (-1) * ∑' k : ℕ, (k.factorial : ℂ)⁻¹ *
      ∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℂ s).eval
        ((k : ℂ) + (((j - 1) * (r - s) : ℕ) : ℂ)) - ((n - j : ℕ) : ℂ) * lam) := by
  simpa only [genDegBellNumber_def, one_pow, mul_one] using
    tsum_complex_eval_genDegFactPoly_div_factorial lam 1 r s n

/-- Complex Dobiński `tsum` identity for $\phi_{n, \lambda}^{(r, s)}$ with denominator
`Complex.exp 1`. -/
theorem tsum_complex_genDegBellNumber_dobinski_div_exp (lam : ℂ) (r s n : ℕ) :
    genDegBellNumber lam r s n = (∑' k : ℕ, (k.factorial : ℂ)⁻¹ *
      ∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℂ s).eval
        ((k : ℂ) + (((j - 1) * (r - s) : ℕ) : ℂ)) - ((n - j : ℕ) : ℂ) * lam)) /
      Complex.exp 1 := by
  rw [tsum_complex_genDegBellNumber_dobinski, Complex.exp_neg, inv_mul_eq_div]

/-- Complex Dobiński `HasSum` identity for $\phi_{n, \lambda}^{(r, s)}$ when $s \le r$. -/
theorem hasSum_complex_genDegBellNumber_dobinski_of_le (lam : ℂ) {r s : ℕ} (hsr : s ≤ r)
    (n : ℕ) :
    HasSum (fun k : ℕ ↦ Complex.exp (-1) * ((k.factorial : ℂ)⁻¹ *
        ∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℂ s).eval
          ((k : ℂ) + ((j : ℂ) - 1) * ((r : ℂ) - s)) - ((n : ℂ) - j) * lam)))
      (genDegBellNumber lam r s n) := by
  simpa only [genDegBellNumber_def, one_pow, mul_one] using
    hasSum_complex_genDegBellEval_dobinski_of_le lam 1 hsr n

/-- Complex Dobiński `tsum` identity for $\phi_{n, \lambda}^{(r, s)}$ when $s \le r$, with
factor `Complex.exp (-1)`. -/
theorem tsum_complex_genDegBellNumber_dobinski_of_le (lam : ℂ) {r s : ℕ} (hsr : s ≤ r)
    (n : ℕ) :
    genDegBellNumber lam r s n = Complex.exp (-1) * ∑' k : ℕ, (k.factorial : ℂ)⁻¹ *
      ∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℂ s).eval
        ((k : ℂ) + ((j : ℂ) - 1) * ((r : ℂ) - s)) - ((n : ℂ) - j) * lam) := by
  simpa only [genDegBellNumber_def, one_pow, mul_one] using
    tsum_complex_genDegBellEval_dobinski_of_le lam 1 hsr n

/-- Complex Dobiński `tsum` identity for $\phi_{n, \lambda}^{(r, s)}$ when $s \le r$, with
denominator `Complex.exp 1`. -/
theorem tsum_complex_genDegBellNumber_dobinski_div_exp_of_le (lam : ℂ) {r s : ℕ} (hsr : s ≤ r)
    (n : ℕ) :
    genDegBellNumber lam r s n = (∑' k : ℕ, (k.factorial : ℂ)⁻¹ *
      ∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℂ s).eval
        ((k : ℂ) + ((j : ℂ) - 1) * ((r : ℂ) - s)) - ((n : ℂ) - j) * lam)) /
      Complex.exp 1 := by
  rw [tsum_complex_genDegBellNumber_dobinski_of_le lam hsr, Complex.exp_neg, inv_mul_eq_div]

private lemma hasSum_genDegBellEval_self_normed {𝕜 : Type*} [NormedField 𝕜]
    [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜] (lam x : 𝕜) (r n : ℕ) :
    HasSum (fun k : ℕ ↦
        (degenerateDescFactorial lam ((descPochhammer 𝕜 r).eval (k : 𝕜)) n / (k.factorial : 𝕜)) *
          x ^ k)
      (NormedSpace.exp x * genDegBellEval lam x r r n) := by
  have h := hasSum_eval_genDegFactPoly_div_factorial_normed lam x r r n
  refine h.congr_fun fun k ↦ ?_
  rw [genDegFactPoly_self, Polynomial.eval_comp, eval_degenerateDescPochhammer, div_eq_mul_inv,
    mul_comm _ (k.factorial : 𝕜)⁻¹]

/-- Real diagonal Dobiński `HasSum` identity for $\phi_{n, \lambda}^{(r, r)}(x)$ with target
`Real.exp x * genDegBellEval lam x r r n`. -/
theorem hasSum_genDegBellEval_self (lam x : ℝ) (r n : ℕ) :
    HasSum (fun k : ℕ ↦
        (degenerateDescFactorial lam ((descPochhammer ℝ r).eval (k : ℝ)) n / (k.factorial : ℝ)) *
          x ^ k)
      (Real.exp x * genDegBellEval lam x r r n) := by
  simpa only [Real.exp_eq_exp_ℝ] using hasSum_genDegBellEval_self_normed lam x r n

/-- Real diagonal Dobiński `HasSum` identity for $\phi_{n, \lambda}^{(r, r)}(x)$ with factor
`Real.exp (-x)` inside the sum. -/
theorem hasSum_genDegBellEval_self_exp_neg (lam x : ℝ) (r n : ℕ) :
    HasSum (fun k : ℕ ↦ Real.exp (-x) *
        ((degenerateDescFactorial lam ((descPochhammer ℝ r).eval (k : ℝ)) n / (k.factorial : ℝ)) *
          x ^ k))
      (genDegBellEval lam x r r n) := by
  have h := (hasSum_genDegBellEval_self lam x r n).mul_left (Real.exp (-x))
  have hexp : Real.exp (-x) * (Real.exp x * genDegBellEval lam x r r n) =
      genDegBellEval lam x r r n := by
    rw [← mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero x), one_mul]
  rwa [hexp] at h

/-- Real diagonal Dobiński `tsum` identity
$\phi_{n, \lambda}^{(r, r)}(x) = e^{-x} \sum_{k=0}^{\infty} \frac{((k)_r)_{n, \lambda}}{k!}
x^k$. -/
theorem tsum_genDegBellEval_self (lam x : ℝ) (r n : ℕ) :
    genDegBellEval lam x r r n = Real.exp (-x) * ∑' k : ℕ,
      (degenerateDescFactorial lam ((descPochhammer ℝ r).eval (k : ℝ)) n / (k.factorial : ℝ)) *
        x ^ k := by
  rw [(hasSum_genDegBellEval_self lam x r n).tsum_eq, ← mul_assoc, Real.exp_neg,
    inv_mul_cancel₀ (Real.exp_ne_zero x), one_mul]

/-- Real diagonal Dobiński `tsum` identity with denominator `Real.exp x`. -/
theorem tsum_genDegBellEval_self_div_exp (lam x : ℝ) (r n : ℕ) :
    genDegBellEval lam x r r n = (∑' k : ℕ,
      (degenerateDescFactorial lam ((descPochhammer ℝ r).eval (k : ℝ)) n / (k.factorial : ℝ)) *
        x ^ k) / Real.exp x := by
  rw [tsum_genDegBellEval_self, Real.exp_neg, inv_mul_eq_div]

/-- Complex diagonal Dobiński `HasSum` identity for $\phi_{n, \lambda}^{(r, r)}(x)$. -/
theorem hasSum_complex_genDegBellEval_self (lam x : ℂ) (r n : ℕ) :
    HasSum (fun k : ℕ ↦
        (degenerateDescFactorial lam ((descPochhammer ℂ r).eval (k : ℂ)) n / (k.factorial : ℂ)) *
          x ^ k)
      (Complex.exp x * genDegBellEval lam x r r n) := by
  simpa only [Complex.exp_eq_exp_ℂ] using hasSum_genDegBellEval_self_normed lam x r n

/-- Complex diagonal Dobiński `HasSum` identity for $\phi_{n, \lambda}^{(r, r)}(x)$ with factor
`Complex.exp (-x)` inside the sum. -/
theorem hasSum_complex_genDegBellEval_self_exp_neg (lam x : ℂ) (r n : ℕ) :
    HasSum (fun k : ℕ ↦ Complex.exp (-x) *
        ((degenerateDescFactorial lam ((descPochhammer ℂ r).eval (k : ℂ)) n / (k.factorial : ℂ)) *
          x ^ k))
      (genDegBellEval lam x r r n) := by
  have h := (hasSum_complex_genDegBellEval_self lam x r n).mul_left (Complex.exp (-x))
  have hexp : Complex.exp (-x) * (Complex.exp x * genDegBellEval lam x r r n) =
      genDegBellEval lam x r r n := by
    rw [← mul_assoc, Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero x), one_mul]
  rwa [hexp] at h

/-- Complex diagonal Dobiński `tsum` identity
$\phi_{n, \lambda}^{(r, r)}(x) = e^{-x} \sum_{k=0}^{\infty} \frac{((k)_r)_{n, \lambda}}{k!}
x^k$. -/
theorem tsum_complex_genDegBellEval_self (lam x : ℂ) (r n : ℕ) :
    genDegBellEval lam x r r n = Complex.exp (-x) * ∑' k : ℕ,
      (degenerateDescFactorial lam ((descPochhammer ℂ r).eval (k : ℂ)) n / (k.factorial : ℂ)) *
        x ^ k := by
  rw [(hasSum_complex_genDegBellEval_self lam x r n).tsum_eq, ← mul_assoc, Complex.exp_neg,
    inv_mul_cancel₀ (Complex.exp_ne_zero x), one_mul]

/-- Complex diagonal Dobiński `tsum` identity with denominator `Complex.exp x`. -/
theorem tsum_complex_genDegBellEval_self_div_exp (lam x : ℂ) (r n : ℕ) :
    genDegBellEval lam x r r n = (∑' k : ℕ,
      (degenerateDescFactorial lam ((descPochhammer ℂ r).eval (k : ℂ)) n / (k.factorial : ℂ)) *
        x ^ k) / Complex.exp x := by
  rw [tsum_complex_genDegBellEval_self, Complex.exp_neg, inv_mul_eq_div]

/-- Real Dobiński `HasSum` identity for degenerate Bell polynomials $\phi_{n, \lambda}(x)$. -/
theorem hasSum_degenerateBellPoly_dobinski (lam x : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (degenerateDescFactorial lam (k : ℝ) n / (k.factorial : ℝ)) * x ^ k)
      (Real.exp x * degenerateBellPoly lam x n) := by
  simpa only [descPochhammer_one, Polynomial.eval_X, genDegBellEval_one_one] using
    hasSum_genDegBellEval_self lam x 1 n

/-- Real Dobiński `tsum` identity equating $\phi_{n, \lambda}^{(1, 1)}(x)$,
$e^{-x} \sum_{k=0}^{\infty} \frac{(k)_{n, \lambda}}{k!} x^k$, and $\phi_{n, \lambda}(x)$. -/
theorem tsum_genDegBellEval_one_one (lam x : ℝ) (n : ℕ) :
    genDegBellEval lam x 1 1 n = Real.exp (-x) * ∑' k : ℕ,
      (degenerateDescFactorial lam (k : ℝ) n / (k.factorial : ℝ)) * x ^ k := by
  simpa only [descPochhammer_one, Polynomial.eval_X] using tsum_genDegBellEval_self lam x 1 n

/-- Real Dobiński `tsum` identity for degenerate Bell polynomials $\phi_{n, \lambda}(x)$ with
factor `Real.exp (-x)`. -/
theorem tsum_degenerateBellPoly_dobinski (lam x : ℝ) (n : ℕ) :
    degenerateBellPoly lam x n = Real.exp (-x) * ∑' k : ℕ,
      (degenerateDescFactorial lam (k : ℝ) n / (k.factorial : ℝ)) * x ^ k := by
  rw [← genDegBellEval_one_one, tsum_genDegBellEval_one_one]

/-- Real Dobiński `tsum` identity for degenerate Bell polynomials $\phi_{n, \lambda}(x)$ with
denominator `Real.exp x`. -/
theorem tsum_degenerateBellPoly_dobinski_div_exp (lam x : ℝ) (n : ℕ) :
    degenerateBellPoly lam x n = (∑' k : ℕ,
      (degenerateDescFactorial lam (k : ℝ) n / (k.factorial : ℝ)) * x ^ k) / Real.exp x := by
  rw [tsum_degenerateBellPoly_dobinski, Real.exp_neg, inv_mul_eq_div]

/-- Complex Dobiński `HasSum` identity for degenerate Bell polynomials $\phi_{n, \lambda}(x)$. -/
theorem hasSum_complex_degenerateBellPoly_dobinski (lam x : ℂ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (degenerateDescFactorial lam (k : ℂ) n / (k.factorial : ℂ)) * x ^ k)
      (Complex.exp x * degenerateBellPoly lam x n) := by
  simpa only [descPochhammer_one, Polynomial.eval_X, genDegBellEval_one_one] using
    hasSum_complex_genDegBellEval_self lam x 1 n

/-- Complex Dobiński `tsum` identity for $\phi_{n, \lambda}^{(1, 1)}(x)$. -/
theorem tsum_complex_genDegBellEval_one_one (lam x : ℂ) (n : ℕ) :
    genDegBellEval lam x 1 1 n = Complex.exp (-x) * ∑' k : ℕ,
      (degenerateDescFactorial lam (k : ℂ) n / (k.factorial : ℂ)) * x ^ k := by
  simpa only [descPochhammer_one, Polynomial.eval_X] using
    tsum_complex_genDegBellEval_self lam x 1 n

/-- Complex Dobiński `tsum` identity for degenerate Bell polynomials $\phi_{n, \lambda}(x)$. -/
theorem tsum_complex_degenerateBellPoly_dobinski (lam x : ℂ) (n : ℕ) :
    degenerateBellPoly lam x n = Complex.exp (-x) * ∑' k : ℕ,
      (degenerateDescFactorial lam (k : ℂ) n / (k.factorial : ℂ)) * x ^ k := by
  rw [← genDegBellEval_one_one, tsum_complex_genDegBellEval_one_one]

/-- Complex Dobiński `tsum` identity for degenerate Bell polynomials $\phi_{n, \lambda}(x)$ with
denominator `Complex.exp x`. -/
theorem tsum_complex_degenerateBellPoly_dobinski_div_exp (lam x : ℂ) (n : ℕ) :
    degenerateBellPoly lam x n = (∑' k : ℕ,
      (degenerateDescFactorial lam (k : ℂ) n / (k.factorial : ℂ)) * x ^ k) / Complex.exp x := by
  rw [tsum_complex_degenerateBellPoly_dobinski, Complex.exp_neg, inv_mul_eq_div]

end GeneralizedDobinski

/-! ### Gamma-ratio Dobiński series for classical (r, s)-Bell numbers -/

section GammaDobinski

private lemma descPochhammer_eval_eq_prod_Icc {A : Type*} [CommRing A] (s : ℕ) (y : A) :
    (descPochhammer A s).eval y = ∏ l ∈ Finset.Icc 1 s, (y - ((l : A) - 1)) := by
  have hr : (descPochhammer A s).eval y = ∏ i ∈ Finset.range s, (y - (i : A)) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_natCast, ih, Finset.prod_range_succ]
  rw [hr]
  refine Finset.prod_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
  · intro i hi; exact Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hi)⟩
  · intro _ _ _ _ h; omega
  · intro l hl
    rw [Finset.mem_Icc] at hl
    exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _; simp

/-- Factor-extraction identity rewriting
$\prod_{j=0}^{n-1} (k + j(r - s))_s$ as
$(r - s)^{sn} \prod_{l=1}^s \prod_{j=0}^{n-1} \left(j + \frac{k - l + 1}{r - s}\right)$
for $s < r$. -/
theorem prod_descPochhammer_eq_pow_mul_prod_add {r s : ℕ} (hsr : s < r) (n k : ℕ) :
    ∏ j ∈ Finset.range n, (descPochhammer ℝ s).eval ((k : ℝ) + (j : ℝ) * ((r : ℝ) - s)) =
      ((r : ℝ) - s) ^ (s * n) *
        ∏ l ∈ Finset.Icc 1 s, ∏ j ∈ Finset.range n,
          ((j : ℝ) + ((k : ℝ) - l + 1) / ((r : ℝ) - s)) := by
  have hd_pos : (0 : ℝ) < (r : ℝ) - s := sub_pos.mpr (Nat.cast_lt.mpr hsr)
  have hd_ne : (r : ℝ) - s ≠ 0 := hd_pos.ne'
  have hfactor : ∀ j : ℕ, (descPochhammer ℝ s).eval ((k : ℝ) + (j : ℝ) * ((r : ℝ) - s)) =
      ((r : ℝ) - s) ^ s *
        ∏ l ∈ Finset.Icc 1 s, ((j : ℝ) + ((k : ℝ) - l + 1) / ((r : ℝ) - s)) := fun j ↦ by
    rw [descPochhammer_eval_eq_prod_Icc]
    have hterm : ∀ l ∈ Finset.Icc 1 s,
        ((k : ℝ) + (j : ℝ) * ((r : ℝ) - s)) - ((l : ℝ) - 1) =
          ((r : ℝ) - s) * ((j : ℝ) + ((k : ℝ) - l + 1) / ((r : ℝ) - s)) := fun l _ ↦ by
      field_simp [hd_ne]; ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul, Finset.prod_comm]

/-- Rising-factorial Gamma ratio identity
$\prod_{j=0}^{n-1} (j + a) = \frac{\Gamma(n + a)}{\Gamma(a)}$ for $0 < a$. -/
theorem prod_range_add_eq_Gamma_div {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∏ j ∈ Finset.range n, ((j : ℝ) + a) = Real.Gamma ((n : ℝ) + a) / Real.Gamma a := by
  have hgamma : Real.Gamma ((n : ℝ) + a) =
      (∏ j ∈ Finset.range n, ((j : ℝ) + a)) * Real.Gamma a := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hpos : (0 : ℝ) < (n : ℝ) + a := by positivity
      rw [Nat.cast_add, Nat.cast_one, add_right_comm, Real.Gamma_add_one hpos.ne', ih,
        Finset.prod_range_succ]
      ring
  have hga_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [hgamma, mul_div_cancel_right₀ _ hga_ne]

/-- Intermediate falling-factorial form
$\prod_{j=0}^{n-1} (k + j(r - s))_s =
(r - s)^{sn} \prod_{l=1}^s \left(n - 1 + \frac{k - l + 1}{r - s}\right)_n$
for $s < r$. -/
theorem prod_descPochhammer_eq_pow_mul_prod_descPochhammer {r s : ℕ} (hsr : s < r) (n k : ℕ) :
    ∏ j ∈ Finset.range n, (descPochhammer ℝ s).eval ((k : ℝ) + (j : ℝ) * ((r : ℝ) - s)) =
      ((r : ℝ) - s) ^ (s * n) * ∏ l ∈ Finset.Icc 1 s,
        (descPochhammer ℝ n).eval ((n : ℝ) - 1 + ((k : ℝ) - l + 1) / ((r : ℝ) - s)) := by
  rw [prod_descPochhammer_eq_pow_mul_prod_add hsr]
  congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  set a : ℝ := ((k : ℝ) - l + 1) / ((r : ℝ) - s)
  cases n with
  | zero => simp
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℝ) - 1 + a = (m : ℝ) + a by push_cast; ring]
    have hprod : (descPochhammer ℝ (m + 1)).eval ((m : ℝ) + a) =
        ∏ i ∈ Finset.range (m + 1), ((m : ℝ) + a - i) := by
      have heval : ∀ (t : ℕ) (y : ℝ),
          (descPochhammer ℝ t).eval y = ∏ i ∈ Finset.range t, (y - (i : ℝ)) := by
        intro t y; induction t with
        | zero => simp
        | succ t ih =>
          rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_natCast, ih, Finset.prod_range_succ]
      exact heval (m + 1) ((m : ℝ) + a)
    rw [hprod]
    symm
    refine Finset.prod_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    · intro j₁ hj₁ j₂ hj₂ h
      have := Finset.mem_range.mp hj₁
      have := Finset.mem_range.mp hj₂
      omega
    · intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact ⟨m - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.cast_sub hjm]
      ring

/-- Termwise Gamma-ratio identity for all $n \in \mathbb{N}$ and $k \ge s$ whenever $s < r$,
where every `Real.Gamma` argument is strictly positive:
$$\prod_{j=0}^{n-1} (k + j(r - s))_s =
(r - s)^{sn} \prod_{l=1}^s \frac{\Gamma\left(n + \frac{k - l + 1}{r - s}\right)}
{\Gamma\left(\frac{k - l + 1}{r - s}\right)}.$$ -/
theorem prod_descPochhammer_eq_pow_mul_prod_Gamma_div {r s n : ℕ} (hsr : s < r) {k : ℕ}
    (hk : s ≤ k) :
    ∏ j ∈ Finset.range n, (descPochhammer ℝ s).eval ((k : ℝ) + (j : ℝ) * ((r : ℝ) - s)) =
      ((r : ℝ) - s) ^ (s * n) * ∏ l ∈ Finset.Icc 1 s,
        Real.Gamma ((n : ℝ) + ((k : ℝ) - l + 1) / ((r : ℝ) - s)) /
          Real.Gamma (((k : ℝ) - l + 1) / ((r : ℝ) - s)) := by
  rw [prod_descPochhammer_eq_pow_mul_prod_add hsr]
  congr 1
  refine Finset.prod_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  have hnum : (0 : ℝ) < (k : ℝ) - l + 1 := by
    have hlk : (l : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_trans hl.2 hk)
    linarith
  have hden : (0 : ℝ) < (r : ℝ) - s := sub_pos.mpr (Nat.cast_lt.mpr hsr)
  exact prod_range_add_eq_Gamma_div (div_pos hnum hden) n

/-- Positivity of the shifted Gamma-denominator arguments $\frac{m + s - l + 1}{r - s} > 0$ for
$l \in [1, s]$, $s < r$, and $m \in \mathbb{N}$, ensuring every denominator Gamma value is strictly
positive. -/
theorem gamma_shift_arg_pos {r s : ℕ} (hsr : s < r) (m : ℕ) {l : ℕ} (hl : l ∈ Finset.Icc 1 s) :
    0 < (((m + s : ℕ) : ℝ) - l + 1) / ((r : ℝ) - s) ∧
      0 < Real.Gamma ((((m + s : ℕ) : ℝ) - l + 1) / ((r : ℝ) - s)) := by
  rw [Finset.mem_Icc] at hl
  have hnum : (0 : ℝ) < ((m + s : ℕ) : ℝ) - l + 1 := by
    have hle : (l : ℝ) ≤ ((m + s : ℕ) : ℝ) := Nat.cast_le.mpr (le_trans hl.2 (Nat.le_add_left s m))
    linarith
  have hden : (0 : ℝ) < (r : ℝ) - s := sub_pos.mpr (Nat.cast_lt.mpr hsr)
  have hpos := div_pos hnum hden
  exact ⟨hpos, Real.Gamma_pos_of_pos hpos⟩

/-- Pole-free shifted `HasSum` Gamma-ratio Dobiński formula starting at $k = m + s$, where every
`Real.Gamma` argument is strictly positive for $s < r$ and $1 \le n$. -/
theorem hasSum_genBellNumber_gamma_shift {r s n : ℕ} (hsr : s < r) (hn : 1 ≤ n) :
    HasSum (fun m : ℕ ↦ ((r : ℝ) - s) ^ (s * n) / Real.exp 1 *
        (((m + s).factorial : ℝ)⁻¹ * ∏ l ∈ Finset.Icc 1 s,
          Real.Gamma ((n : ℝ) + (((m + s : ℕ) : ℝ) - l + 1) / ((r : ℝ) - s)) /
            Real.Gamma ((((m + s : ℕ) : ℝ) - l + 1) / ((r : ℝ) - s))))
      (genBellNumber r s n : ℝ) := by
  have hdob := hasSum_genDegBellNumber_dobinski_of_le (0 : ℝ) hsr.le n
  rw [← cast_genBellNumber] at hdob
  have hcongr : ∀ k : ℕ, Real.exp (-1) * ((k.factorial : ℝ)⁻¹ *
      ∏ j ∈ Finset.range n, (descPochhammer ℝ s).eval
        ((k : ℝ) + (j : ℝ) * ((r : ℝ) - s))) =
      Real.exp (-1) * ((k.factorial : ℝ)⁻¹ *
        ∏ j ∈ Finset.Icc 1 n, ((descPochhammer ℝ s).eval
          ((k : ℝ) + ((j : ℝ) - 1) * ((r : ℝ) - s)) - ((n : ℝ) - j) * (0 : ℝ))) := fun k ↦ by
    congr 2
    simp only [mul_zero, sub_zero]
    symm
    refine Finset.prod_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      rw [Nat.cast_sub hj.1, Nat.cast_one]
  have hdob' := hdob.congr_fun hcongr
  rw [← hasSum_nat_add_iff' s] at hdob'
  have hprefix : ∑ k ∈ Finset.range s, Real.exp (-1) * ((k.factorial : ℝ)⁻¹ *
      ∏ j ∈ Finset.range n, (descPochhammer ℝ s).eval
        ((k : ℝ) + (j : ℝ) * ((r : ℝ) - s))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hlt : k < s := Finset.mem_range.mp hk
    have hprod : ∏ j ∈ Finset.range n, (descPochhammer ℝ s).eval
        ((k : ℝ) + (j : ℝ) * ((r : ℝ) - s)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hn) ?_
      rw [Nat.cast_zero, zero_mul, add_zero, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero]
    rw [hprod, mul_zero, mul_zero]
  rw [hprefix, sub_zero] at hdob'
  refine hdob'.congr_fun fun m ↦ ?_
  rw [prod_descPochhammer_eq_pow_mul_prod_Gamma_div hsr (Nat.le_add_left s m), Real.exp_neg,
    inv_eq_one_div]
  ring

/-- Unscaled pole-free shifted `HasSum` Gamma-ratio series for
$\frac{e\, \phi_n^{(r, s)}}{(r - s)^{s n}}$ indexed over $k = m + s$ when $s < r$ and
$1 \le n$. -/
theorem hasSum_genBellNumber_gamma_shift_series {r s n : ℕ} (hsr : s < r) (hn : 1 ≤ n) :
    HasSum (fun m : ℕ ↦ ((m + s).factorial : ℝ)⁻¹ * ∏ l ∈ Finset.Icc 1 s,
        Real.Gamma ((n : ℝ) + (((m + s : ℕ) : ℝ) - l + 1) / ((r : ℝ) - s)) /
          Real.Gamma ((((m + s : ℕ) : ℝ) - l + 1) / ((r : ℝ) - s)))
      (Real.exp 1 * (genBellNumber r s n : ℝ) / ((r : ℝ) - s) ^ (s * n)) := by
  have h := (hasSum_genBellNumber_gamma_shift hsr hn).div_const
    (((r : ℝ) - s) ^ (s * n) / Real.exp 1)
  have hpow_pos : (0 : ℝ) < ((r : ℝ) - s) ^ (s * n) :=
    pow_pos (sub_pos.mpr (Nat.cast_lt.mpr hsr)) (s * n)
  have hcoeff_ne : ((r : ℝ) - s) ^ (s * n) / Real.exp 1 ≠ 0 :=
    div_ne_zero hpow_pos.ne' (Real.exp_ne_zero 1)
  have hrhs : (genBellNumber r s n : ℝ) / (((r : ℝ) - s) ^ (s * n) / Real.exp 1) =
      Real.exp 1 * (genBellNumber r s n : ℝ) / ((r : ℝ) - s) ^ (s * n) := by
    field_simp [hpow_pos.ne', Real.exp_ne_zero 1]
  rw [hrhs] at h
  refine h.congr_fun fun m ↦ ?_
  rw [mul_div_cancel_left₀ _ hcoeff_ne]

/-- Pole-free shifted `tsum` Gamma-ratio Dobiński formula starting at $k = m + s$:
$$\phi_n^{(r, s)} = \frac{(r - s)^{sn}}{e} \sum_{m=0}^{\infty} \frac{1}{(m + s)!}
\prod_{l=1}^s \frac{\Gamma\left(n + \frac{m + s - l + 1}{r - s}\right)}
{\Gamma\left(\frac{m + s - l + 1}{r - s}\right)}.$$ -/
theorem genBellNumber_eq_gamma_series_shift {r s n : ℕ} (hsr : s < r) (hn : 1 ≤ n) :
    (genBellNumber r s n : ℝ) = ((r : ℝ) - s) ^ (s * n) / Real.exp 1 * ∑' m : ℕ,
      ((m + s).factorial : ℝ)⁻¹ * ∏ l ∈ Finset.Icc 1 s,
        Real.Gamma ((n : ℝ) + (((m + s : ℕ) : ℝ) - l + 1) / ((r : ℝ) - s)) /
          Real.Gamma ((((m + s : ℕ) : ℝ) - l + 1) / ((r : ℝ) - s)) := by
  have h := (hasSum_genBellNumber_gamma_shift hsr hn).tsum_eq
  rw [tsum_mul_left] at h
  exact h.symm

private lemma tendsto_abs_Gamma_neg_nat_nhdsNE (m : ℕ) :
    Filter.Tendsto (fun y : ℝ ↦ |Real.Gamma y|) (𝓝[≠] (-(m : ℝ))) Filter.atTop := by
  have hinv_cont : Filter.Tendsto (fun y : ℝ ↦ |(Real.Gamma y)⁻¹|) (𝓝 (-(m : ℝ))) (𝓝 0) := by
    have h0 : |(Real.Gamma (-(m : ℝ)))⁻¹| = 0 := by
      rw [Real.Gamma_neg_nat_eq_zero, inv_zero, abs_zero]
    rw [← h0]
    exact Continuous.tendsto (by fun_prop) (-(m : ℝ))
  have hmem : ∀ᶠ y in 𝓝[≠] (-(m : ℝ)), (0 : ℝ) < |(Real.Gamma y)⁻¹| := by
    rw [eventually_nhdsWithin_iff]
    refine Metric.eventually_nhds_iff.mpr ⟨1 / 2, by norm_num, fun y hy hne ↦ ?_⟩
    refine abs_pos.mpr (inv_ne_zero (Real.Gamma_ne_zero fun j hj ↦ ?_))
    rw [Real.dist_eq, hj, abs_lt] at hy
    have hne' : y ≠ -(m : ℝ) := Set.mem_compl_singleton_iff.mp hne
    have hne_mj : m ≠ j := fun hmj ↦ hne' (by rw [hj, hmj])
    rcases lt_or_gt_of_ne hne_mj with hlt | hgt
    · have : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hy.1]
    · have : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hy.2]
  have hnhds : Filter.Tendsto (fun y : ℝ ↦ |(Real.Gamma y)⁻¹|) (𝓝[≠] (-(m : ℝ))) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hinv_cont.mono_left nhdsWithin_le_nhds, hmem⟩
  exact (tendsto_inv_nhdsGT_zero.comp hnhds).congr fun y ↦ by simp [Function.comp_apply]

/-- Pole counterexample for the unshifted $k \ge 0$ Gamma-ratio indexing: whenever $1 \le s < r$
and $0 \le k < s$, the index $l = k + 1 \in [1, s]$ produces denominator argument $0$ where
$\lvert\Gamma(y)\rvert \to +\infty$ as $y \to 0$ ($y \ne 0$); and at $(r, s, n) = (3, 2, 1)$
($r > s \ge 1, n \ge 1$) with $k = 0, l = 2$, both numerator argument
$n + (k - l + 1)/(r - s) = 0$ and denominator argument $(k - l + 1)/(r - s) = -1$ lie at poles
of $\Gamma$ where $\lvert\Gamma\rvert \to +\infty$. -/
theorem eq_22_gamma_pole_witness :
    (∀ {r s k : ℕ}, 1 ≤ s → s < r → k < s →
      ∃ l ∈ Finset.Icc 1 s, (((k : ℝ) - l + 1) / ((r : ℝ) - s)) = 0 ∧
        Filter.Tendsto (fun y : ℝ ↦ |Real.Gamma y|)
          (𝓝[≠] (((k : ℝ) - l + 1) / ((r : ℝ) - s))) Filter.atTop) ∧
    (1 ≤ (2 : ℕ) ∧ (2 : ℕ) < 3 ∧ 1 ≤ (1 : ℕ) ∧ 2 ∈ Finset.Icc 1 2 ∧
      (((0 : ℝ) - ((2 : ℕ) : ℝ) + 1) / ((3 : ℝ) - 2) = -1) ∧
      ((1 : ℝ) + (((0 : ℝ) - ((2 : ℕ) : ℝ) + 1) / ((3 : ℝ) - 2)) = 0) ∧
      Filter.Tendsto (fun y : ℝ ↦ |Real.Gamma y|)
        (𝓝[≠] (((0 : ℝ) - ((2 : ℕ) : ℝ) + 1) / ((3 : ℝ) - 2))) Filter.atTop ∧
      Filter.Tendsto (fun y : ℝ ↦ |Real.Gamma y|)
        (𝓝[≠] ((1 : ℝ) + (((0 : ℝ) - ((2 : ℕ) : ℝ) + 1) / ((3 : ℝ) - 2)))) Filter.atTop) := by
  have hp0 : Filter.Tendsto (fun y : ℝ ↦ |Real.Gamma y|) (𝓝[≠] (0 : ℝ)) Filter.atTop := by
    simpa using tendsto_abs_Gamma_neg_nat_nhdsNE 0
  have hp1 : Filter.Tendsto (fun y : ℝ ↦ |Real.Gamma y|) (𝓝[≠] (-1 : ℝ)) Filter.atTop := by
    simpa using tendsto_abs_Gamma_neg_nat_nhdsNE 1
  refine ⟨fun {r s k} _ _ hlt ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hlt⟩, ?_⟩, ?_⟩
  · have harg : (((k : ℝ) - ((k + 1 : ℕ) : ℝ) + 1) / ((r : ℝ) - s)) = 0 := by push_cast; ring
    exact ⟨harg, by rw [harg]; exact hp0⟩
  · have ha1 : (((0 : ℝ) - ((2 : ℕ) : ℝ) + 1) / ((3 : ℝ) - 2)) = -1 := by norm_num
    have ha0 : ((1 : ℝ) + (((0 : ℝ) - ((2 : ℕ) : ℝ) + 1) / ((3 : ℝ) - 2))) = 0 := by norm_num
    exact ⟨by decide, by decide, by decide, Finset.mem_Icc.mpr ⟨by decide, by decide⟩,
      ha1, ha0, by rw [ha1]; exact hp1, by rw [ha0]; exact hp0⟩

end GammaDobinski

/-! ### Coherent-state analytic Dobiński series at x = ‖z‖^2 and ‖z‖ = 1 -/

section CoherentDobinski

/-- Vanishing of $((0)_r)_{k, \lambda} = 0$ over any commutative ring $A$ whenever $1 \le r$ and
$1 \le k$. -/
theorem degenerateDescFactorial_descPochhammer_zero_eq_zero {A : Type*} [CommRing A]
    (lam : A) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    degenerateDescFactorial lam ((descPochhammer A r).eval (0 : A)) k = 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hz : (descPochhammer A r).eval (0 : A) = 0 := by
    rw [show (0 : A) = ((0 : ℕ) : A) by simp, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_zero_iff_lt.mpr hr, Nat.cast_zero]
  rw [hz, degenerateDescFactorial_zero_arg_succ]

private lemma hasSum_genDegBellEval_self_ite_normed {𝕜 : Type*} [NormedField 𝕜]
    [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜] (lam x : 𝕜) {r k : ℕ} (hr : 1 ≤ r)
    (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ if n = 0 then (0 : 𝕜) else (x ^ n / (n.factorial : 𝕜)) *
        degenerateDescFactorial lam ((descPochhammer 𝕜 r).eval (n : 𝕜)) k)
      (NormedSpace.exp x * genDegBellEval lam x r r k) := by
  refine (hasSum_genDegBellEval_self_normed lam x r k).congr_fun fun n ↦ ?_
  cases n with
  | zero =>
    simp only [↓reduceIte, Nat.cast_zero,
      degenerateDescFactorial_descPochhammer_zero_eq_zero lam hr hk, zero_div, zero_mul]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    ring

private lemma hasSum_genDegBellEval_self_succ_normed {𝕜 : Type*} [NormedField 𝕜]
    [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜] (lam x : 𝕜) {r k : ℕ} (hr : 1 ≤ r)
    (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (x ^ (n + 1) / ((n + 1).factorial : 𝕜)) *
        degenerateDescFactorial lam ((descPochhammer 𝕜 r).eval ((n + 1 : ℕ) : 𝕜)) k)
      (NormedSpace.exp x * genDegBellEval lam x r r k) := by
  have h := hasSum_genDegBellEval_self_ite_normed lam x hr hk
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
    and_false] at h
  exact h

/-- `HasSum` form of the analytic Dobiński series at $x = \|z\|^2$ (zero-masked $n = 0$ term)
for $1 \le r$ and $1 \le k$. -/
theorem hasSum_genDegBellEval_norm_sq_ite (lam : ℝ) (z : ℂ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ Real.exp (-(‖z‖ ^ 2)) *
        (if n = 0 then 0 else ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) *
          degenerateDescFactorial lam ((descPochhammer ℝ r).eval (n : ℝ)) k))
      (genDegBellEval lam (‖z‖ ^ 2) r r k) := by
  have h := (hasSum_genDegBellEval_self_ite_normed lam (‖z‖ ^ 2) hr hk).mul_left
    (Real.exp (-(‖z‖ ^ 2)))
  have hexp : Real.exp (-(‖z‖ ^ 2)) *
      (NormedSpace.exp (‖z‖ ^ 2) * genDegBellEval lam (‖z‖ ^ 2) r r k) =
      genDegBellEval lam (‖z‖ ^ 2) r r k := by
    rw [← Real.exp_eq_exp_ℝ, ← mul_assoc, Real.exp_neg,
      inv_mul_cancel₀ (Real.exp_ne_zero (‖z‖ ^ 2)), one_mul]
  rwa [hexp] at h

/-- Unscaled `HasSum` form of the analytic Dobiński series at $x = \|z\|^2$ (zero-masked
$n = 0$ term) for $1 \le r$ and $1 \le k$. -/
theorem hasSum_genDegBellEval_norm_sq_ite_mul_exp (lam : ℝ) (z : ℂ) {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ if n = 0 then 0 else ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) *
        degenerateDescFactorial lam ((descPochhammer ℝ r).eval (n : ℝ)) k)
      (Real.exp (‖z‖ ^ 2) * genDegBellEval lam (‖z‖ ^ 2) r r k) := by
  simpa only [Real.exp_eq_exp_ℝ] using hasSum_genDegBellEval_self_ite_normed lam (‖z‖ ^ 2) hr hk

/-- Analytic Dobiński series (`tsum`, zero-masked $n = 0$ term) at $x = \|z\|^2$ for $1 \le r$
and $1 \le k$. -/
theorem tsum_genDegBellEval_norm_sq_ite (lam : ℝ) (z : ℂ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellEval lam (‖z‖ ^ 2) r r k = Real.exp (-(‖z‖ ^ 2)) * ∑' n : ℕ,
      if n = 0 then 0 else ((‖z‖ ^ 2) ^ n / (n.factorial : ℝ)) *
        degenerateDescFactorial lam ((descPochhammer ℝ r).eval (n : ℝ)) k := by
  rw [(hasSum_genDegBellEval_norm_sq_ite_mul_exp lam z hr hk).tsum_eq, ← mul_assoc, Real.exp_neg,
    inv_mul_cancel₀ (Real.exp_ne_zero (‖z‖ ^ 2)), one_mul]

/-- `HasSum` form of the $n + 1$-indexed analytic Dobiński series at $x = \|z\|^2$ starting at
$n = 1$ for $1 \le r$ and $1 \le k$. -/
theorem hasSum_genDegBellEval_norm_sq_succ (lam : ℝ) (z : ℂ) {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ Real.exp (-(‖z‖ ^ 2)) * (((‖z‖ ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        degenerateDescFactorial lam ((descPochhammer ℝ r).eval ((n + 1 : ℕ) : ℝ)) k))
      (genDegBellEval lam (‖z‖ ^ 2) r r k) := by
  have h := (hasSum_genDegBellEval_self_succ_normed lam (‖z‖ ^ 2) hr hk).mul_left
    (Real.exp (-(‖z‖ ^ 2)))
  have hexp : Real.exp (-(‖z‖ ^ 2)) *
      (NormedSpace.exp (‖z‖ ^ 2) * genDegBellEval lam (‖z‖ ^ 2) r r k) =
      genDegBellEval lam (‖z‖ ^ 2) r r k := by
    rw [← Real.exp_eq_exp_ℝ, ← mul_assoc, Real.exp_neg,
      inv_mul_cancel₀ (Real.exp_ne_zero (‖z‖ ^ 2)), one_mul]
  rwa [hexp] at h

/-- Unscaled `HasSum` form of the $n + 1$-indexed analytic Dobiński series at $x = \|z\|^2$ for
$1 \le r$ and $1 \le k$. -/
theorem hasSum_genDegBellEval_norm_sq_succ_mul_exp (lam : ℝ) (z : ℂ) {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ ((‖z‖ ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        degenerateDescFactorial lam ((descPochhammer ℝ r).eval ((n + 1 : ℕ) : ℝ)) k)
      (Real.exp (‖z‖ ^ 2) * genDegBellEval lam (‖z‖ ^ 2) r r k) := by
  simpa only [Real.exp_eq_exp_ℝ] using
    hasSum_genDegBellEval_self_succ_normed lam (‖z‖ ^ 2) hr hk

/-- Analytic Dobiński series (`tsum`, $n + 1$-indexed) at $x = \|z\|^2$ for $1 \le r$ and
$1 \le k$. -/
theorem tsum_genDegBellEval_norm_sq_succ (lam : ℝ) (z : ℂ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellEval lam (‖z‖ ^ 2) r r k = Real.exp (-(‖z‖ ^ 2)) * ∑' n : ℕ,
      ((‖z‖ ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        degenerateDescFactorial lam ((descPochhammer ℝ r).eval ((n + 1 : ℕ) : ℝ)) k := by
  rw [(hasSum_genDegBellEval_norm_sq_succ_mul_exp lam z hr hk).tsum_eq, ← mul_assoc,
    Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero (‖z‖ ^ 2)), one_mul]

/-- Complex `HasSum` form of the analytic Dobiński series at $x = \|z\|^2$ (zero-masked $n = 0$
term) for $1 \le r$ and $1 \le k$. -/
theorem hasSum_complex_genDegBellEval_norm_sq_ite (lam z : ℂ) {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)) *
        (if n = 0 then 0 else (((‖z‖ ^ 2 : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) *
          degenerateDescFactorial lam ((descPochhammer ℂ r).eval (n : ℂ)) k))
      (genDegBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r r k) := by
  have h := (hasSum_genDegBellEval_self_ite_normed lam ((‖z‖ ^ 2 : ℝ) : ℂ) hr hk).mul_left
    (Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)))
  have hexp : Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)) *
      (NormedSpace.exp ((‖z‖ ^ 2 : ℝ) : ℂ) * genDegBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r r k) =
      genDegBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r r k := by
    rw [← Complex.exp_eq_exp_ℂ, ← mul_assoc, Complex.exp_neg,
      inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
  rwa [hexp] at h

/-- Complex analytic Dobiński series (`tsum`, zero-masked $n = 0$ term) at $x = \|z\|^2$ for
$1 \le r$ and $1 \le k$. -/
theorem tsum_complex_genDegBellEval_norm_sq_ite (lam z : ℂ) {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r r k = Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)) *
      ∑' n : ℕ, if n = 0 then 0 else (((‖z‖ ^ 2 : ℝ) : ℂ) ^ n / (n.factorial : ℂ)) *
        degenerateDescFactorial lam ((descPochhammer ℂ r).eval (n : ℂ)) k := by
  have h := hasSum_genDegBellEval_self_ite_normed lam ((‖z‖ ^ 2 : ℝ) : ℂ) hr hk
  rw [h.tsum_eq, ← Complex.exp_eq_exp_ℂ, ← mul_assoc, Complex.exp_neg,
    inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]

/-- Complex `HasSum` form of the $n + 1$-indexed analytic Dobiński series at $x = \|z\|^2$ for
$1 \le r$ and $1 \le k$. -/
theorem hasSum_complex_genDegBellEval_norm_sq_succ (lam z : ℂ) {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)) *
        ((((‖z‖ ^ 2 : ℝ) : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)) *
          degenerateDescFactorial lam ((descPochhammer ℂ r).eval ((n + 1 : ℕ) : ℂ)) k))
      (genDegBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r r k) := by
  have h := (hasSum_genDegBellEval_self_succ_normed lam ((‖z‖ ^ 2 : ℝ) : ℂ) hr hk).mul_left
    (Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)))
  have hexp : Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)) *
      (NormedSpace.exp ((‖z‖ ^ 2 : ℝ) : ℂ) * genDegBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r r k) =
      genDegBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r r k := by
    rw [← Complex.exp_eq_exp_ℂ, ← mul_assoc, Complex.exp_neg,
      inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
  rwa [hexp] at h

/-- Complex analytic Dobiński series (`tsum`, $n + 1$-indexed) at $x = \|z\|^2$ for $1 \le r$ and
$1 \le k$. -/
theorem tsum_complex_genDegBellEval_norm_sq_succ (lam z : ℂ) {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellEval lam ((‖z‖ ^ 2 : ℝ) : ℂ) r r k = Complex.exp (-((‖z‖ ^ 2 : ℝ) : ℂ)) *
      ∑' n : ℕ, (((‖z‖ ^ 2 : ℝ) : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)) *
        degenerateDescFactorial lam ((descPochhammer ℂ r).eval ((n + 1 : ℕ) : ℂ)) k := by
  have h := hasSum_genDegBellEval_self_succ_normed lam ((‖z‖ ^ 2 : ℝ) : ℂ) hr hk
  rw [h.tsum_eq, ← Complex.exp_eq_exp_ℂ, ← mul_assoc, Complex.exp_neg,
    inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]

/-- Real `HasSum` specialization for $\phi_{k, \lambda}^{(r, r)}$ (zero-masked $n = 0$ term) when
$1 \le r$ and $1 \le k$. -/
theorem hasSum_genDegBellNumber_self_ite (lam : ℝ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ Real.exp (-1) * (if n = 0 then 0 else (n.factorial : ℝ)⁻¹ *
        degenerateDescFactorial lam ((descPochhammer ℝ r).eval (n : ℝ)) k))
      (genDegBellNumber lam r r k) := by
  simpa only [genDegBellNumber_def, norm_one, one_pow, one_div] using
    hasSum_genDegBellEval_norm_sq_ite lam (1 : ℂ) hr hk

/-- Real `tsum` specialization for $\phi_{k, \lambda}^{(r, r)}$ (zero-masked $n = 0$ term) with
factor `Real.exp (-1)`. -/
theorem tsum_genDegBellNumber_self_ite (lam : ℝ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellNumber lam r r k = Real.exp (-1) * ∑' n : ℕ,
      if n = 0 then 0 else (n.factorial : ℝ)⁻¹ *
        degenerateDescFactorial lam ((descPochhammer ℝ r).eval (n : ℝ)) k := by
  simpa only [genDegBellNumber_def, norm_one, one_pow, one_div] using
    tsum_genDegBellEval_norm_sq_ite lam (1 : ℂ) hr hk

/-- Real `tsum` specialization for $\phi_{k, \lambda}^{(r, r)}$ (zero-masked $n = 0$ term) with
denominator `Real.exp 1`. -/
theorem tsum_genDegBellNumber_self_ite_div_exp (lam : ℝ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellNumber lam r r k = (∑' n : ℕ, if n = 0 then 0 else (n.factorial : ℝ)⁻¹ *
        degenerateDescFactorial lam ((descPochhammer ℝ r).eval (n : ℝ)) k) / Real.exp 1 := by
  rw [tsum_genDegBellNumber_self_ite lam hr hk, Real.exp_neg, inv_mul_eq_div]

/-- Real `HasSum` specialization for $\phi_{k, \lambda}^{(r, r)}$ ($n + 1$-indexed starting at
$n = 1$) when $1 \le r$ and $1 \le k$. -/
theorem hasSum_genDegBellNumber_self_succ (lam : ℝ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ Real.exp (-1) * (((n + 1).factorial : ℝ)⁻¹ *
        degenerateDescFactorial lam ((descPochhammer ℝ r).eval ((n + 1 : ℕ) : ℝ)) k))
      (genDegBellNumber lam r r k) := by
  simpa only [genDegBellNumber_def, norm_one, one_pow, one_div] using
    hasSum_genDegBellEval_norm_sq_succ lam (1 : ℂ) hr hk

/-- Real `tsum` specialization for $\phi_{k, \lambda}^{(r, r)}$ ($n + 1$-indexed starting at
$n = 1$) with factor `Real.exp (-1)`. -/
theorem tsum_genDegBellNumber_self_succ (lam : ℝ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellNumber lam r r k = Real.exp (-1) * ∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ *
      degenerateDescFactorial lam ((descPochhammer ℝ r).eval ((n + 1 : ℕ) : ℝ)) k := by
  simpa only [genDegBellNumber_def, norm_one, one_pow, one_div] using
    tsum_genDegBellEval_norm_sq_succ lam (1 : ℂ) hr hk

/-- Real `tsum` specialization for $\phi_{k, \lambda}^{(r, r)}$ ($n + 1$-indexed starting at
$n = 1$) with denominator `Real.exp 1`. -/
theorem tsum_genDegBellNumber_self_succ_div_exp (lam : ℝ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellNumber lam r r k = (∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ *
      degenerateDescFactorial lam ((descPochhammer ℝ r).eval ((n + 1 : ℕ) : ℝ)) k) /
      Real.exp 1 := by
  rw [tsum_genDegBellNumber_self_succ lam hr hk, Real.exp_neg, inv_mul_eq_div]

/-- Unit-circle specialization ($\|z\| = 1$) equating $\phi_{k, \lambda}^{(r, r)}(\|z\|^2)$,
$\phi_{k, \lambda}^{(r, r)}$, and the zero-masked $n \ge 1$ Dobiński series. -/
theorem tsum_genDegBellEval_norm_sq_ite_of_norm_eq_one (lam : ℝ) {z : ℂ} (hz : ‖z‖ = 1)
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellEval lam (‖z‖ ^ 2) r r k = genDegBellNumber lam r r k ∧
      genDegBellNumber lam r r k = (∑' n : ℕ, if n = 0 then 0 else (n.factorial : ℝ)⁻¹ *
        degenerateDescFactorial lam ((descPochhammer ℝ r).eval (n : ℝ)) k) / Real.exp 1 := by
  rw [hz, one_pow, ← genDegBellNumber_def]
  exact ⟨rfl, tsum_genDegBellNumber_self_ite_div_exp lam hr hk⟩

/-- Unit-circle specialization ($\|z\| = 1$) equating $\phi_{k, \lambda}^{(r, r)}(\|z\|^2)$,
$\phi_{k, \lambda}^{(r, r)}$, and the $n + 1$-indexed Dobiński series. -/
theorem tsum_genDegBellEval_norm_sq_succ_of_norm_eq_one (lam : ℝ) {z : ℂ} (hz : ‖z‖ = 1)
    {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellEval lam (‖z‖ ^ 2) r r k = genDegBellNumber lam r r k ∧
      genDegBellNumber lam r r k = (∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ *
        degenerateDescFactorial lam ((descPochhammer ℝ r).eval ((n + 1 : ℕ) : ℝ)) k) /
        Real.exp 1 := by
  rw [hz, one_pow, ← genDegBellNumber_def]
  exact ⟨rfl, tsum_genDegBellNumber_self_succ_div_exp lam hr hk⟩

/-- Complex `HasSum` specialization for $\phi_{k, \lambda}^{(r, r)}$ (zero-masked $n = 0$ term).
-/
theorem hasSum_complex_genDegBellNumber_self_ite (lam : ℂ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ Complex.exp (-1) * (if n = 0 then 0 else (n.factorial : ℂ)⁻¹ *
        degenerateDescFactorial lam ((descPochhammer ℂ r).eval (n : ℂ)) k))
      (genDegBellNumber lam r r k) := by
  simpa only [genDegBellNumber_def, norm_one, one_pow, Complex.ofReal_one, one_div] using
    hasSum_complex_genDegBellEval_norm_sq_ite lam (1 : ℂ) hr hk

/-- Complex `tsum` specialization for $\phi_{k, \lambda}^{(r, r)}$ (zero-masked $n = 0$ term)
with factor `Complex.exp (-1)`. -/
theorem tsum_complex_genDegBellNumber_self_ite (lam : ℂ) {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellNumber lam r r k = Complex.exp (-1) * ∑' n : ℕ,
      if n = 0 then 0 else (n.factorial : ℂ)⁻¹ *
        degenerateDescFactorial lam ((descPochhammer ℂ r).eval (n : ℂ)) k := by
  have h := tsum_complex_genDegBellEval_norm_sq_ite lam (1 : ℂ) hr hk
  simpa only [genDegBellNumber_def, norm_one, one_pow, Complex.ofReal_one, one_div] using h

/-- Complex `tsum` specialization for $\phi_{k, \lambda}^{(r, r)}$ (zero-masked $n = 0$ term)
with denominator `Complex.exp 1`. -/
theorem tsum_complex_genDegBellNumber_self_ite_div_exp (lam : ℂ) {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellNumber lam r r k = (∑' n : ℕ, if n = 0 then 0 else (n.factorial : ℂ)⁻¹ *
        degenerateDescFactorial lam ((descPochhammer ℂ r).eval (n : ℂ)) k) / Complex.exp 1 := by
  rw [tsum_complex_genDegBellNumber_self_ite lam hr hk, Complex.exp_neg, inv_mul_eq_div]

/-- Complex `HasSum` specialization for $\phi_{k, \lambda}^{(r, r)}$ ($n + 1$-indexed starting
at $n = 1$). -/
theorem hasSum_complex_genDegBellNumber_self_succ (lam : ℂ) {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ Complex.exp (-1) * (((n + 1).factorial : ℂ)⁻¹ *
        degenerateDescFactorial lam ((descPochhammer ℂ r).eval ((n + 1 : ℕ) : ℂ)) k))
      (genDegBellNumber lam r r k) := by
  simpa only [genDegBellNumber_def, norm_one, one_pow, Complex.ofReal_one, one_div] using
    hasSum_complex_genDegBellEval_norm_sq_succ lam (1 : ℂ) hr hk

/-- Complex `tsum` specialization for $\phi_{k, \lambda}^{(r, r)}$ ($n + 1$-indexed starting at
$n = 1$) with factor `Complex.exp (-1)`. -/
theorem tsum_complex_genDegBellNumber_self_succ (lam : ℂ) {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellNumber lam r r k = Complex.exp (-1) * ∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ *
      degenerateDescFactorial lam ((descPochhammer ℂ r).eval ((n + 1 : ℕ) : ℂ)) k := by
  have h := tsum_complex_genDegBellEval_norm_sq_succ lam (1 : ℂ) hr hk
  simpa only [genDegBellNumber_def, norm_one, one_pow, Complex.ofReal_one, one_div] using h

/-- Complex `tsum` specialization for $\phi_{k, \lambda}^{(r, r)}$ ($n + 1$-indexed starting at
$n = 1$) with denominator `Complex.exp 1`. -/
theorem tsum_complex_genDegBellNumber_self_succ_div_exp (lam : ℂ) {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) :
    genDegBellNumber lam r r k = (∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ *
      degenerateDescFactorial lam ((descPochhammer ℂ r).eval ((n + 1 : ℕ) : ℂ)) k) /
      Complex.exp 1 := by
  rw [tsum_complex_genDegBellNumber_self_succ lam hr hk, Complex.exp_neg, inv_mul_eq_div]

end CoherentDobinski

/-! ### Non-vacuity, separation, and hypothesis-sharpness witnesses -/

private lemma genDegStirlingSecond_one_one_two_vals {A : Type*} [CommRing A] (lam : A) :
    genDegStirlingSecond lam 1 1 2 0 = 0 ∧
      genDegStirlingSecond lam 1 1 2 1 = 1 - lam ∧
      genDegStirlingSecond lam 1 1 2 2 = 1 := by
  have h0 : genDegStirlingSecond lam 1 1 2 0 = 0 := by
    rw [genDegStirlingSecond_one_one_eq]; simp
  have h1 : genDegStirlingSecond lam 1 1 2 1 = 1 - lam := by
    rw [genDegStirlingSecond_one_one_eq]
    simpa [Nat.cast_one] using degenerateStirlingSecond_succ_succ lam 1 0
  have h2 : genDegStirlingSecond lam 1 1 2 2 = 1 := genDegStirlingSecond_top lam 1 (by decide) 2
  exact ⟨h0, h1, h2⟩

private lemma tsum_inv_factorial_drop_zero :
    (∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹) = Real.exp 1 - 1 := by
  have h0 := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h0
  have h1 : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹) (Real.exp 1) :=
    h0.congr_fun fun n ↦ by simp
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at h1
  simpa using h1.tsum_eq

/-- Non-vacuity evaluations, separation between $\lambda = 2$ and $\lambda = 0$ Dobiński series,
explicit pole-free shifted Gamma-ratio series evaluation for $(r, s, n) = (2, 1, 2)$, strict
sharpness counterexamples showing $1 \le n$ in the shifted Gamma-ratio identity as well as $1 \le r$
and $1 \le k$ in the $n \ge 1$ coherent-state series cannot be dropped, and non-unit evaluation at
$z = 1 + i$. -/
theorem exists_dobinskiGamma_witness :
    Nontrivial ℝ ∧ Nontrivial ℂ ∧
      genBellNumber 2 1 2 = 3 ∧
      genDegBellEval (2 : ℝ) 2 1 1 2 = 2 ∧
      genDegBellEval (0 : ℝ) 2 1 1 2 = 6 ∧
      Real.exp (-2) * ∑' k : ℕ,
        (degenerateDescFactorial (2 : ℝ) (k : ℝ) 2 / (k.factorial : ℝ)) * (2 : ℝ) ^ k ≠
      Real.exp (-2) * ∑' k : ℕ,
        (degenerateDescFactorial (0 : ℝ) (k : ℝ) 2 / (k.factorial : ℝ)) * (2 : ℝ) ^ k ∧
      ((2 : ℝ) - 1) ^ (1 * 2) / Real.exp 1 * ∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ *
        ∏ l ∈ Finset.Icc (1 : ℕ) 1,
          Real.Gamma ((2 : ℝ) + (((m + 1 : ℕ) : ℝ) - l + 1) / ((2 : ℝ) - 1)) /
            Real.Gamma ((((m + 1 : ℕ) : ℝ) - l + 1) / ((2 : ℝ) - 1)) = 3 ∧
      (genBellNumber 2 1 0 : ℝ) ≠ ((2 : ℝ) - 1) ^ (1 * 0) / Real.exp 1 * ∑' m : ℕ,
        ((m + 1).factorial : ℝ)⁻¹ * ∏ l ∈ Finset.Icc (1 : ℕ) 1,
          Real.Gamma ((0 : ℝ) + (((m + 1 : ℕ) : ℝ) - l + 1) / ((2 : ℝ) - 1)) /
            Real.Gamma ((((m + 1 : ℕ) : ℝ) - l + 1) / ((2 : ℝ) - 1)) ∧
      genDegBellEval (0 : ℝ) (‖(1 : ℂ)‖ ^ 2) 0 0 1 ≠
        Real.exp (-(‖(1 : ℂ)‖ ^ 2)) * ∑' n : ℕ,
          ((‖(1 : ℂ)‖ ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
            degenerateDescFactorial (0 : ℝ) ((descPochhammer ℝ 0).eval ((n + 1 : ℕ) : ℝ)) 1 ∧
      genDegBellEval (0 : ℝ) (‖(1 : ℂ)‖ ^ 2) 1 1 0 ≠
        Real.exp (-(‖(1 : ℂ)‖ ^ 2)) * ∑' n : ℕ,
          ((‖(1 : ℂ)‖ ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
            degenerateDescFactorial (0 : ℝ) ((descPochhammer ℝ 1).eval ((n + 1 : ℕ) : ℝ)) 0 ∧
      Real.exp (-(‖(1 : ℂ) + Complex.I‖ ^ 2)) * ∑' n : ℕ,
        ((‖(1 : ℂ) + Complex.I‖ ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          degenerateDescFactorial (2 : ℝ) ((descPochhammer ℝ 1).eval ((n + 1 : ℕ) : ℝ)) 2 = 2 := by
  have hb212 : genBellNumber 2 1 2 = 3 := by
    have h0 : genStirlingSecond 2 1 2 0 = 0 :=
      genStirlingSecond_eq_zero_of_lt_s (by decide) (by decide)
    have h1 : genStirlingSecond 2 1 2 1 = 2 := by
      simp [genStirlingSecond_def, Finset.sum_range_succ, Nat.descFactorial]
    have h2 : genStirlingSecond 2 1 2 2 = 1 := by
      simp [genStirlingSecond_def, Finset.sum_range_succ, Nat.descFactorial]
    rw [genBellNumber_def, genBellEval_def, show 2 * 1 + 1 = 3 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
    norm_num
  have he2 : genDegBellEval (2 : ℝ) 2 1 1 2 = 2 := by
    obtain ⟨h0, h1, h2⟩ := genDegStirlingSecond_one_one_two_vals (2 : ℝ)
    rw [genDegBellEval_def, show 2 * 1 + 1 = 3 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
    norm_num
  have he0 : genDegBellEval (0 : ℝ) 2 1 1 2 = 6 := by
    obtain ⟨h0, h1, h2⟩ := genDegStirlingSecond_one_one_two_vals (0 : ℝ)
    rw [genDegBellEval_def, show 2 * 1 + 1 = 3 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, h2]
    norm_num
  have hsep : Real.exp (-2) * ∑' k : ℕ,
      (degenerateDescFactorial (2 : ℝ) (k : ℝ) 2 / (k.factorial : ℝ)) * (2 : ℝ) ^ k ≠
      Real.exp (-2) * ∑' k : ℕ,
      (degenerateDescFactorial (0 : ℝ) (k : ℝ) 2 / (k.factorial : ℝ)) * (2 : ℝ) ^ k := by
    rw [← tsum_genDegBellEval_one_one 2 2 2, ← tsum_genDegBellEval_one_one 0 2 2, he2, he0]
    norm_num
  have hgamma : ((2 : ℝ) - 1) ^ (1 * 2) / Real.exp 1 * ∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ *
      ∏ l ∈ Finset.Icc (1 : ℕ) 1,
        Real.Gamma ((2 : ℝ) + (((m + 1 : ℕ) : ℝ) - l + 1) / ((2 : ℝ) - 1)) /
          Real.Gamma ((((m + 1 : ℕ) : ℝ) - l + 1) / ((2 : ℝ) - 1)) = 3 := by
    simpa [hb212] using (genBellNumber_eq_gamma_series_shift (r := 2) (s := 1) (n := 2)
      (by decide) (by decide)).symm
  have hsharp_n : (genBellNumber 2 1 0 : ℝ) ≠ ((2 : ℝ) - 1) ^ (1 * 0) / Real.exp 1 * ∑' m : ℕ,
      ((m + 1).factorial : ℝ)⁻¹ * ∏ l ∈ Finset.Icc (1 : ℕ) 1,
        Real.Gamma ((0 : ℝ) + (((m + 1 : ℕ) : ℝ) - l + 1) / ((2 : ℝ) - 1)) /
          Real.Gamma ((((m + 1 : ℕ) : ℝ) - l + 1) / ((2 : ℝ) - 1)) := by
    have hb210 : genBellNumber 2 1 0 = 1 := by
      simp [genBellNumber_def, genBellEval_def, genStirlingSecond_def]
    have hts : ∑' m : ℕ, ((m + 1).factorial : ℝ)⁻¹ * ∏ l ∈ Finset.Icc (1 : ℕ) 1,
        Real.Gamma ((0 : ℝ) + (((m + 1 : ℕ) : ℝ) - l + 1) / ((2 : ℝ) - 1)) /
          Real.Gamma ((((m + 1 : ℕ) : ℝ) - l + 1) / ((2 : ℝ) - 1)) = Real.exp 1 - 1 := by
      have hterm : ∀ m : ℕ, ((m + 1).factorial : ℝ)⁻¹ * ∏ l ∈ Finset.Icc (1 : ℕ) 1,
          Real.Gamma ((0 : ℝ) + (((m + 1 : ℕ) : ℝ) - l + 1) / ((2 : ℝ) - 1)) /
            Real.Gamma ((((m + 1 : ℕ) : ℝ) - l + 1) / ((2 : ℝ) - 1)) =
          ((m + 1).factorial : ℝ)⁻¹ := fun m ↦ by
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hg0 : Real.Gamma ((m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
        have harg : (((m + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 1) / ((2 : ℝ) - 1) = (m : ℝ) + 1 := by
          push_cast; ring
        simp only [show Finset.Icc (1 : ℕ) 1 = {1} by decide, Finset.prod_singleton, harg,
          zero_add, div_self hg0, mul_one]
      simp_rw [hterm]
      exact tsum_inv_factorial_drop_zero
    rw [hb210, hts]
    norm_num
    intro heq
    have hmul := congrArg (Real.exp 1 * ·) heq
    rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero 1), mul_one, one_mul] at hmul
    linarith
  have hsharp_r : genDegBellEval (0 : ℝ) (‖(1 : ℂ)‖ ^ 2) 0 0 1 ≠
      Real.exp (-(‖(1 : ℂ)‖ ^ 2)) * ∑' n : ℕ,
        ((‖(1 : ℂ)‖ ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          degenerateDescFactorial (0 : ℝ) ((descPochhammer ℝ 0).eval ((n + 1 : ℕ) : ℝ)) 1 := by
    have hlhs : genDegBellEval (0 : ℝ) (‖(1 : ℂ)‖ ^ 2) 0 0 1 = 1 := by
      simp [genDegBellEval_def, genDegStirlingSecond_def, genDegFactPoly_def]
    rw [hlhs, norm_one, one_pow, Real.exp_neg]
    simp only [descPochhammer_zero, Polynomial.eval_one, degenerateDescFactorial_one, mul_one,
      one_pow, one_div, tsum_inv_factorial_drop_zero]
    intro heq
    have hmul := congrArg (Real.exp 1 * ·) heq
    rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero 1), mul_one, one_mul] at hmul
    linarith
  have hsharp_k : genDegBellEval (0 : ℝ) (‖(1 : ℂ)‖ ^ 2) 1 1 0 ≠
      Real.exp (-(‖(1 : ℂ)‖ ^ 2)) * ∑' n : ℕ,
        ((‖(1 : ℂ)‖ ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
          degenerateDescFactorial (0 : ℝ) ((descPochhammer ℝ 1).eval ((n + 1 : ℕ) : ℝ)) 0 := by
    have hlhs : genDegBellEval (0 : ℝ) (‖(1 : ℂ)‖ ^ 2) 1 1 0 = 1 := by
      simp [genDegBellEval_def]
    rw [hlhs, norm_one, one_pow, Real.exp_neg]
    simp only [degenerateDescFactorial_zero, mul_one, one_pow, one_div,
      tsum_inv_factorial_drop_zero]
    intro heq
    have hmul := congrArg (Real.exp 1 * ·) heq
    rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero 1), mul_one, one_mul] at hmul
    linarith
  have hnonunit : Real.exp (-(‖(1 : ℂ) + Complex.I‖ ^ 2)) * ∑' n : ℕ,
      ((‖(1 : ℂ) + Complex.I‖ ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
        degenerateDescFactorial (2 : ℝ) ((descPochhammer ℝ 1).eval ((n + 1 : ℕ) : ℝ)) 2 = 2 := by
    have hnorm : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; norm_num
    rw [← tsum_genDegBellEval_norm_sq_succ (2 : ℝ) (1 + Complex.I) (by decide) (by decide),
      hnorm, he2]
  exact ⟨inferInstance, inferInstance, hb212, he2, he0, hsep, hgamma, hsharp_n,
    hsharp_r, hsharp_k, hnonunit⟩

end Papers.arxiv_2305_04302
