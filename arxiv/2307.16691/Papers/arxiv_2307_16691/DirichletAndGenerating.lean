module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
T. M. A. Fink, "Number of ordered factorizations and recursive divisors", arXiv:2307.16691,
https://arxiv.org/abs/2307.16691. Original paper copyright (c) 2023 T. M. A. Fink, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2307_16691.HypergeometricForm
public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog

import Papers.arxiv_2307_16691.FiniteSums
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dirichlet Series, Polylogarithm Specialization, and Exponential Generating Function

This module formalizes the Dirichlet series, squarefree polylogarithm specialization, and
exponential generating function of `arXiv:2307.16691` (Table 1 and Section 5):

1. **Dirichlet series for $\tau_i$, $\upsilon_i$, $\kappa_0$, and $K$**:
   - $L(\tau_i, s) = \zeta(s)^i$ for all $i \in \mathbb{N}$ on $\mathrm{Re}(s) > 1$, with exact
     abscissa of absolute convergence $1$ when $i \ge 1$.
   - $L(\upsilon_{i+1}, s) = \zeta(s) (\zeta(s) - 1)^i$ for all $i \in \mathbb{N}$ on
     $\mathrm{Re}(s) > 1$, together with the recurrence
     $L(\upsilon_{i+2}, s) = (\zeta(s) - 1) L(\upsilon_{i+1}, s)$.
   - Exact domain of absolute convergence `1 < s.re ∧ (riemannZeta (s.re : ℂ)).re < 2` for
     $L(\kappa_0, s)$ and $L(K, s)$ (which holds unconditionally whenever $2 \le \mathrm{Re}(s)$
     since $\zeta(2) = \pi^2 / 6 < 2$), together with the series expansion
     $L(\kappa_0, s) = \sum_{i=0}^\infty \zeta(s)^{i+1} / 2^{i+1}$ and the closed forms
     $L(\kappa_0, s) = \zeta(s) / (2 - \zeta(s))$ and $L(K, s) = 1 / (2 - \zeta(s))$.
2. **Squarefree polylogarithm specialization**:
   - Agreement `Complex.polylog (-(r : ℤ)) w = TauCeti.Polylog.polylog (-(r : ℤ)) w` for all
     $r \in \mathbb{N}$ on the open unit disc $\|w\| < 1$.
   - Evaluation of $\kappa_0(p_1 \cdots p_\omega) = \mathrm{Li}_{-\omega}(1 / 2)$ for any $\omega$
     distinct primes (over both `Complex.polylog` and `TauCeti.Polylog.polylog`), together with the
     $2 K(p_1 \cdots p_\omega) = \mathrm{Li}_{-\omega}(1 / 2)$ form for $\omega \ge 1$ and the
     explicit values $1, 2, 6, 26, 150, 1082$ for $\omega = 0, 1, 2, 3, 4, 5$.
3. **Exponential generating function**:
   - Convergence on $\|x\| < \log 2$ of
     $\sum_{\omega=0}^\infty \frac{x^\omega}{\omega!} \mathrm{Li}_{-\omega}(1/2)$ and
     $\sum_{\omega=0}^\infty \frac{x^\omega}{\omega!} \kappa_0(p_0 \cdots p_{\omega-1})$ to
     $e^x / (2 - e^x)$ over $\mathbb{C}$ and $\mathbb{R}$, together with divergence at
     $x = \log 2$.

## Main declarations

* `ArithmeticFunction.coe_piltzTau_eq_divisorPow_complex`,
  `ArithmeticFunction.LSeriesSummable_piltzTau`,
  `ArithmeticFunction.LSeriesSummable_piltzTau_iff`,
  `ArithmeticFunction.LSeries_piltzTau_eq_riemannZeta_pow`,
  `ArithmeticFunction.LSeriesHasSum_piltzTau`.
* `ArithmeticFunction.coe_treeGenUpsilon_succ`,
  `ArithmeticFunction.LSeriesSummable_treeGenUpsilon_succ`,
  `ArithmeticFunction.LSeriesSummable_treeGenUpsilon`,
  `ArithmeticFunction.LSeries_treeGenUpsilon_succ_eq`,
  `ArithmeticFunction.LSeriesHasSum_treeGenUpsilon_succ`,
  `ArithmeticFunction.LSeries_treeGenUpsilon_rec`,
  `ArithmeticFunction.LSeries_treeGenUpsilon_add_eq`.
* `ArithmeticFunction.LSeriesSummable_kappaZero`,
  `ArithmeticFunction.LSeriesSummable_kappaZero_iff`,
  `ArithmeticFunction.LSeriesSummable_kappaZero_of_two_le`,
  `ArithmeticFunction.hasSum_LSeries_piltzTau_div_two_pow`,
  `ArithmeticFunction.LSeries_kappaZero_eq`,
  `ArithmeticFunction.LSeriesHasSum_kappaZero`,
  `ArithmeticFunction.LSeries_kappaZero_eq_of_two_le`,
  `ArithmeticFunction.LSeriesSummable_kalmarK`,
  `ArithmeticFunction.LSeriesSummable_kalmarK_iff`,
  `ArithmeticFunction.LSeriesSummable_kalmarK_of_two_le`,
  `ArithmeticFunction.two_mul_LSeries_kalmarK_eq`,
  `ArithmeticFunction.LSeries_kalmarK_eq`,
  `ArithmeticFunction.LSeriesHasSum_kalmarK`,
  `ArithmeticFunction.LSeries_kalmarK_eq_of_two_le`.
* `Complex.polylog_neg_nat_eq_tauCeti`,
  `ArithmeticFunction.kappaZero_prod_primes_eq_polylog`,
  `ArithmeticFunction.kappaZero_prod_primes_eq_tauCeti_polylog`,
  `ArithmeticFunction.kappaZero_prod_range_primes_eq_polylog`,
  `ArithmeticFunction.two_mul_kalmarK_prod_primes_eq_polylog`,
  `ArithmeticFunction.kappaZero_prod_primes_zero_to_five`,
  `ArithmeticFunction.kappaZero_prod_primes_one_to_five`,
  `Complex.polylog_neg_nat_half_zero_to_five`,
  `Complex.polylog_neg_nat_half_one_to_five`.
* `Complex.hasSum_exp_polylog_neg_nat_half`,
  `Complex.tsum_exp_polylog_neg_nat_half`,
  `ArithmeticFunction.hasSum_exp_kappaZero_prod_primes`,
  `ArithmeticFunction.tsum_exp_kappaZero_prod_primes`,
  `ArithmeticFunction.hasSum_exp_kappaZero_prod_primes_real`,
  `ArithmeticFunction.not_summable_exp_kappaZero_prod_primes_log_two`.

## Source correspondence

* `paper6.tex`:
  - Table 1 (lines 263–290): Dirichlet series for $K$, $\kappa_0$,
    $\tau_1\dots\tau_4$, and $\upsilon_1\dots\upsilon_4$.
  - Section 5 (lines 459–475, 505–516): Dirichlet series for $\kappa_0$, $K$, and $\upsilon_i$.
  - Section 5 (lines 476–486): squarefree polylogarithm specialization $\kappa_0(p_1 \dots
    p_\omega) = \mathrm{Li}_{-\omega}(1/2)$ and values $2, 6, 26, 150, 1082$.
  - Section 5 (lines 487–493): exponential generating function $e^x / (2 - e^x)$.
-/

@[expose] public section

open scoped ArithmeticFunction ArithmeticFunction.zeta LSeries.notation

namespace Papers.arxiv_2307_16691

namespace ArithmeticFunction

open _root_.ArithmeticFunction

/-! ### 1. Dirichlet Series for `τ_i`, `υ_i`, `κ₀`, and `K` -/

private lemma LSeriesSummable_const_smul {c : ℂ} {f : ℕ → ℂ} {s : ℂ}
    (hf : LSeriesSummable f s) : LSeriesSummable (fun n ↦ c * f n) s := by
  have hterm : LSeries.term (fun n ↦ c * f n) s = fun n ↦ c * LSeries.term f s n := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [LSeries.term_of_ne_zero hn, mul_div_assoc]
  rw [LSeriesSummable, hterm]
  exact hf.mul_left c

private lemma LSeries_const_smul (c : ℂ) (f : ℕ → ℂ) (s : ℂ) :
    LSeries (fun n ↦ c * f n) s = c * LSeries f s := by
  have hterm : LSeries.term (fun n ↦ c * f n) s = fun n ↦ c * LSeries.term f s n := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [LSeries.term_of_ne_zero hn, mul_div_assoc]
  rw [LSeries, hterm, tsum_mul_left, LSeries]

private lemma LSeriesSummable_add_fn {f g : ℕ → ℂ} {s : ℂ}
    (hf : LSeriesSummable f s) (hg : LSeriesSummable g s) :
    LSeriesSummable (fun n ↦ f n + g n) s := by
  have hterm : LSeries.term (fun n ↦ f n + g n) s =
      fun n ↦ LSeries.term f s n + LSeries.term g s n := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [LSeries.term_of_ne_zero hn, add_div]
  rw [LSeriesSummable, hterm]
  exact hf.add hg

private lemma LSeries_add_fn {f g : ℕ → ℂ} {s : ℂ}
    (hf : LSeriesSummable f s) (hg : LSeriesSummable g s) :
    LSeries (fun n ↦ f n + g n) s = LSeries f s + LSeries g s := by
  have hterm : LSeries.term (fun n ↦ f n + g n) s =
      fun n ↦ LSeries.term f s n + LSeries.term g s n := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [LSeries.term_of_ne_zero hn, add_div]
  rw [LSeries, hterm, hf.tsum_add hg, LSeries, LSeries]

private lemma LSeriesSummable_sub_fn {f g : ℕ → ℂ} {s : ℂ}
    (hf : LSeriesSummable f s) (hg : LSeriesSummable g s) :
    LSeriesSummable (fun n ↦ f n - g n) s := by
  have hterm : LSeries.term (fun n ↦ f n - g n) s =
      fun n ↦ LSeries.term f s n - LSeries.term g s n := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [LSeries.term_of_ne_zero hn, sub_div]
  rw [LSeriesSummable, hterm]
  exact hf.sub hg

private lemma LSeries_sub_fn {f g : ℕ → ℂ} {s : ℂ}
    (hf : LSeriesSummable f s) (hg : LSeriesSummable g s) :
    LSeries (fun n ↦ f n - g n) s = LSeries f s - LSeries g s := by
  have hterm : LSeries.term (fun n ↦ f n - g n) s =
      fun n ↦ LSeries.term f s n - LSeries.term g s n := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [LSeries.term_of_ne_zero hn, sub_div]
  rw [LSeries, hterm, hf.tsum_sub hg, LSeries, LSeries]

private lemma LSeriesSummable_one_arith (s : ℂ) :
    LSeriesSummable (fun n ↦ ((1 : ArithmeticFunction ℂ) n : ℂ)) s := by
  rw [LSeriesSummable, one_eq_delta]
  refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
  rw [LSeries.term_delta, ite_eq_right]
  exact Finset.mem_singleton.not.mp hn

private lemma LSeries_one_arith (s : ℂ) :
    LSeries (fun n ↦ ((1 : ArithmeticFunction ℂ) n : ℂ)) s = 1 := by
  rw [one_eq_delta, LSeries_delta, Pi.one_apply]

private lemma LSeriesSummable_zeta_complex {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ ((ζ : ArithmeticFunction ℂ) n)) s := by
  simpa [natCoe_apply] using LSeriesSummable_zeta_iff.mpr hs

private lemma LSeries_zeta_complex_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ ((ζ : ArithmeticFunction ℂ) n)) s = riemannZeta s := by
  simpa [natCoe_apply] using LSeries_zeta_eq_riemannZeta hs

/-- Cast of `piltzTau i` to `ArithmeticFunction ℂ` equals
`ArithmeticFunction.divisorPow (i : ℂ)`. -/
theorem coe_piltzTau_eq_divisorPow_complex (i : ℕ) :
    (piltzTau i : ArithmeticFunction ℂ) = divisorPow (i : ℂ) := by
  ext n
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ ((f n : ℤ) : ℂ))
    (coe_piltzTau_eq_divisorPow i)
  rw [natCoe_apply, Int.cast_natCast] at h
  have hmap := map_divisorPow (Int.castRingHom ℂ) (i : ℤ) n
  simpa only [eq_intCast, Int.cast_natCast, natCoe_apply] using h.trans hmap

/-- The Dirichlet series of `τ_i` converges absolutely for `1 < s.re`. -/
theorem LSeriesSummable_piltzTau (i : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (piltzTau i n : ℂ)) s := by
  have h : (fun n ↦ (piltzTau i n : ℂ)) = fun n ↦ divisorPow (i : ℂ) n := by
    ext n
    simpa [natCoe_apply] using DFunLike.congr_fun (coe_piltzTau_eq_divisorPow_complex i) n
  rw [h]
  exact LSeriesSummable_divisorPow (i : ℂ) hs

/-- Exact abscissa of absolute convergence of `L(τ_i, s)` for `1 ≤ i`:
`LSeriesSummable (fun n ↦ (piltzTau i n : ℂ)) s ↔ 1 < s.re`. -/
theorem LSeriesSummable_piltzTau_iff {i : ℕ} (hi : 1 ≤ i) {s : ℂ} :
    LSeriesSummable (fun n ↦ (piltzTau i n : ℂ)) s ↔ 1 < s.re := by
  have h : (fun n ↦ (piltzTau i n : ℂ)) = fun n ↦ divisorPow ((i : ℝ) : ℂ) n := by
    ext n
    simpa [natCoe_apply] using DFunLike.congr_fun (coe_piltzTau_eq_divisorPow_complex i) n
  rw [h]
  exact LSeriesSummable_divisorPow_iff (by exact_mod_cast hi : (0 : ℝ) < i)

private lemma riemannZetaPow_natCast (i : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Complex.riemannZetaPow (i : ℂ) s = riemannZeta s ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_add, Nat.cast_one, Complex.riemannZetaPow_add, ih,
      Complex.riemannZetaPow_one_left hs, pow_succ]

/-- Evaluation of the Dirichlet series of `τ_i`: `L(τ_i, s) = ζ(s) ^ i` for `1 < s.re`. -/
theorem LSeries_piltzTau_eq_riemannZeta_pow (i : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (piltzTau i n : ℂ)) s = riemannZeta s ^ i := by
  have h : (fun n ↦ (piltzTau i n : ℂ)) = fun n ↦ divisorPow (i : ℂ) n := by
    ext n
    simpa [natCoe_apply] using DFunLike.congr_fun (coe_piltzTau_eq_divisorPow_complex i) n
  rw [h, LSeries_divisorPow_eq_riemannZetaPow (i : ℂ) hs, riemannZetaPow_natCast i hs]

/-- `LSeriesHasSum` form for `τ_i`: `L(τ_i, s)` sums unconditionally to `ζ(s) ^ i` for
`1 < s.re`. -/
theorem LSeriesHasSum_piltzTau (i : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ (piltzTau i n : ℂ)) s (riemannZeta s ^ i) :=
  LSeries_piltzTau_eq_riemannZeta_pow i hs ▸ (LSeriesSummable_piltzTau i hs).LSeriesHasSum

private lemma intCoe_sub_fn (f g : ArithmeticFunction ℤ) :
    ((f - g : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) =
      (f : ArithmeticFunction ℂ) - (g : ArithmeticFunction ℂ) := by
  ext n
  simp

private lemma intCoe_pow_fn (f : ArithmeticFunction ℤ) (i : ℕ) :
    ((f ^ i : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) = (f : ArithmeticFunction ℂ) ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, intCoe_mul, ih, pow_succ]

/-- Over `ℂ`, `υ_{i+1} = ζ * (ζ - 1) ^ i` under Dirichlet convolution. -/
theorem coe_treeGenUpsilon_succ (i : ℕ) :
    (treeGenUpsilon (i + 1) : ArithmeticFunction ℂ) =
      (ζ : ArithmeticFunction ℂ) * ((ζ : ArithmeticFunction ℂ) - 1) ^ i := by
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ (f : ArithmeticFunction ℂ))
    (intCast_treeGenUpsilon_succ_eq_zeta_mul_sub_one_pow i)
  rwa [coe_coe, intCoe_mul, intCoe_pow_fn, intCoe_sub_fn, coe_coe, intCoe_one] at h

private lemma LSeriesSummable_zeta_sub_one_pow (i : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (((ζ : ArithmeticFunction ℂ) - 1) ^ i) n) s := by
  induction i with
  | zero =>
    simpa [pow_zero] using LSeriesSummable_one_arith s
  | succ i ih =>
    have hsub : LSeriesSummable (fun n ↦ ((ζ : ArithmeticFunction ℂ) - 1) n) s := by
      have hz : LSeriesSummable (fun n ↦ ((ζ : ArithmeticFunction ℂ) n)) s := by
        simpa [natCoe_apply] using LSeriesSummable_zeta_iff.mpr hs
      have h1 : LSeriesSummable (fun n ↦ ((1 : ArithmeticFunction ℂ) n)) s :=
        LSeriesSummable_one_arith s
      simpa [sub_apply] using LSeriesSummable_sub_fn hz h1
    rw [pow_succ]
    exact LSeriesSummable_mul ih hsub

private lemma LSeries_zeta_sub_one_pow (i : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (((ζ : ArithmeticFunction ℂ) - 1) ^ i) n) s = (riemannZeta s - 1) ^ i := by
  induction i with
  | zero =>
    simpa [pow_zero] using LSeries_one_arith s
  | succ i ih =>
    have hsub_sum : LSeriesSummable (fun n ↦ ((ζ : ArithmeticFunction ℂ) - 1) n) s := by
      have hz : LSeriesSummable (fun n ↦ ((ζ : ArithmeticFunction ℂ) n)) s := by
        simpa [natCoe_apply] using LSeriesSummable_zeta_iff.mpr hs
      simpa [sub_apply] using LSeriesSummable_sub_fn hz (LSeriesSummable_one_arith s)
    have hsub_val : LSeries (fun n ↦ ((ζ : ArithmeticFunction ℂ) - 1) n) s = riemannZeta s - 1 := by
      have hz_sum : LSeriesSummable (fun n ↦ ((ζ : ArithmeticFunction ℂ) n)) s := by
        simpa [natCoe_apply] using LSeriesSummable_zeta_iff.mpr hs
      have hz_val : LSeries (fun n ↦ ((ζ : ArithmeticFunction ℂ) n)) s = riemannZeta s := by
        simpa [natCoe_apply] using LSeries_zeta_eq_riemannZeta hs
      rw [show (fun n ↦ ((ζ : ArithmeticFunction ℂ) - 1) n) =
          fun n ↦ (ζ : ArithmeticFunction ℂ) n - (1 : ArithmeticFunction ℂ) n by ext n; simp]
      rw [LSeries_sub_fn hz_sum (LSeriesSummable_one_arith s), hz_val, LSeries_one_arith]
    rw [pow_succ, LSeries_mul' (LSeriesSummable_zeta_sub_one_pow i hs) hsub_sum, ih, hsub_val,
      pow_succ]

/-- The Dirichlet series of `υ_{i+1}` converges absolutely for `1 < s.re`. -/
theorem LSeriesSummable_treeGenUpsilon_succ (i : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (treeGenUpsilon (i + 1) n : ℂ)) s := by
  have h : (fun n ↦ (treeGenUpsilon (i + 1) n : ℂ)) =
      fun n ↦ ((ζ : ArithmeticFunction ℂ) * ((ζ : ArithmeticFunction ℂ) - 1) ^ i) n := by
    ext n
    simpa [natCoe_apply] using DFunLike.congr_fun (coe_treeGenUpsilon_succ i) n
  rw [h]
  have hz : LSeriesSummable (fun n ↦ ((ζ : ArithmeticFunction ℂ) n)) s := by
    simpa [natCoe_apply] using LSeriesSummable_zeta_iff.mpr hs
  exact LSeriesSummable_mul hz (LSeriesSummable_zeta_sub_one_pow i hs)

/-- The Dirichlet series of `υ_i` converges absolutely for all `i : ℕ` when `1 < s.re`. -/
theorem LSeriesSummable_treeGenUpsilon (i : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (treeGenUpsilon i n : ℂ)) s := by
  cases i with
  | zero =>
    have h0 : (fun n ↦ (treeGenUpsilon 0 n : ℂ)) = 0 := by
      ext n
      simp [treeGenUpsilon_zero]
    rw [h0]
    exact LSeriesSummable_zero
  | succ i => exact LSeriesSummable_treeGenUpsilon_succ i hs

/-- Evaluation of the Dirichlet series of `υ_{i+1}`:
`L(υ_{i+1}, s) = ζ(s) * (ζ(s) - 1) ^ i` for `1 < s.re`. -/
theorem LSeries_treeGenUpsilon_succ_eq (i : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (treeGenUpsilon (i + 1) n : ℂ)) s =
      riemannZeta s * (riemannZeta s - 1) ^ i := by
  have h : (fun n ↦ (treeGenUpsilon (i + 1) n : ℂ)) =
      fun n ↦ ((ζ : ArithmeticFunction ℂ) * ((ζ : ArithmeticFunction ℂ) - 1) ^ i) n := by
    ext n
    simpa [natCoe_apply] using DFunLike.congr_fun (coe_treeGenUpsilon_succ i) n
  rw [h]
  have hz_sum : LSeriesSummable (fun n ↦ ((ζ : ArithmeticFunction ℂ) n)) s := by
    simpa [natCoe_apply] using LSeriesSummable_zeta_iff.mpr hs
  have hz_val : LSeries (fun n ↦ ((ζ : ArithmeticFunction ℂ) n)) s = riemannZeta s := by
    simpa [natCoe_apply] using LSeries_zeta_eq_riemannZeta hs
  rw [LSeries_mul' hz_sum (LSeriesSummable_zeta_sub_one_pow i hs), hz_val,
    LSeries_zeta_sub_one_pow i hs]

/-- `LSeriesHasSum` form for `υ_{i+1}` on `1 < s.re`. -/
theorem LSeriesHasSum_treeGenUpsilon_succ (i : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ (treeGenUpsilon (i + 1) n : ℂ)) s
      (riemannZeta s * (riemannZeta s - 1) ^ i) :=
  LSeries_treeGenUpsilon_succ_eq i hs ▸ (LSeriesSummable_treeGenUpsilon_succ i hs).LSeriesHasSum

/-- Dirichlet-series recurrence for `υ`:
`L(υ_{i+2}, s) = (ζ(s) - 1) * L(υ_{i+1}, s)` for `1 < s.re`. -/
theorem LSeries_treeGenUpsilon_rec (i : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (treeGenUpsilon (i + 2) n : ℂ)) s =
      (riemannZeta s - 1) * LSeries (fun n ↦ (treeGenUpsilon (i + 1) n : ℂ)) s := by
  rw [LSeries_treeGenUpsilon_succ_eq (i + 1) hs, LSeries_treeGenUpsilon_succ_eq i hs, pow_succ']
  ring

/-- Additive convolution form of the Dirichlet-series recurrence for `υ`:
`L(υ_{i+2}, s) + L(υ_{i+1}, s) = ζ(s) * L(υ_{i+1}, s)` for `1 < s.re`. -/
theorem LSeries_treeGenUpsilon_add_eq (i : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (treeGenUpsilon (i + 2) n : ℂ)) s +
        LSeries (fun n ↦ (treeGenUpsilon (i + 1) n : ℂ)) s =
      riemannZeta s * LSeries (fun n ↦ (treeGenUpsilon (i + 1) n : ℂ)) s := by
  rw [LSeries_treeGenUpsilon_rec i hs]
  ring

private lemma norm_riemannZeta_le_re_ofReal {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ (riemannZeta (s.re : ℂ)).re := by
  have hσ : 1 < (s.re : ℂ).re := by simpa using hs
  have hz_sum : LSeriesSummable (fun n ↦ (ζ n : ℂ)) s := LSeriesSummable_zeta_iff.mpr hs
  have hσ_has : LSeriesHasSum (fun n ↦ (ζ n : ℂ)) (s.re : ℂ) (riemannZeta (s.re : ℂ)) :=
    LSeriesHasSum_zeta hσ
  have hre_has :
      HasSum (fun n : ℕ ↦ (LSeries.term (fun k ↦ (ζ k : ℂ)) (s.re : ℂ) n).re)
        (riemannZeta (s.re : ℂ)).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.hasSum hσ_has
  have hterm :
      (fun n : ℕ ↦ ‖LSeries.term (fun k ↦ (ζ k : ℂ)) s n‖) =
        fun n : ℕ ↦ (LSeries.term (fun k ↦ (ζ k : ℂ)) (s.re : ℂ) n).re := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.norm_term_eq, ite_eq_right hn, LSeries.term_of_ne_zero hn,
        zeta_apply_ne hn, Nat.cast_one, show ‖(1 : ℂ)‖ = 1 by norm_num]
      have hcpow : ((n : ℂ) ^ (s.re : ℂ)) = (((n : ℝ) ^ s.re : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow n.cast_nonneg]
      rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [← LSeries_zeta_eq_riemannZeta hs, LSeries]
  refine (norm_tsum_le_tsum_norm hz_sum.norm).trans_eq ?_
  rw [hterm, hre_has.tsum_eq]

private lemma re_riemannZeta_ofReal_anti {σ₁ σ₂ : ℝ} (h₁ : 1 < σ₁) (hle : σ₁ ≤ σ₂) :
    (riemannZeta (σ₂ : ℂ)).re ≤ (riemannZeta (σ₁ : ℂ)).re := by
  have h₂ : 1 < σ₂ := h₁.trans_le hle
  have h₁c : 1 < (σ₁ : ℂ).re := by simpa using h₁
  have h₂c : 1 < (σ₂ : ℂ).re := by simpa using h₂
  have h₁ :
      HasSum (fun n : ℕ ↦ (LSeries.term (fun k ↦ (ζ k : ℂ)) (σ₁ : ℂ) n).re)
        (riemannZeta (σ₁ : ℂ)).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.hasSum (LSeriesHasSum_zeta h₁c)
  have h₂ :
      HasSum (fun n : ℕ ↦ (LSeries.term (fun k ↦ (ζ k : ℂ)) (σ₂ : ℂ) n).re)
        (riemannZeta (σ₂ : ℂ)).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.hasSum (LSeriesHasSum_zeta h₂c)
  rw [← h₁.tsum_eq, ← h₂.tsum_eq]
  refine h₂.summable.tsum_le_tsum (fun n ↦ ?_) h₁.summable
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, zeta_apply_ne hn, Nat.cast_one]
    have hcp1 : ((n : ℂ) ^ (σ₁ : ℂ)) = (((n : ℝ) ^ σ₁ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow n.cast_nonneg]
    have hcp2 : ((n : ℂ) ^ (σ₂ : ℂ)) = (((n : ℝ) ^ σ₂ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow n.cast_nonneg]
    rw [hcp1, hcp2, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_div,
      Complex.ofReal_re, Complex.ofReal_re]
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
    have hrpow : (n : ℝ) ^ σ₁ ≤ (n : ℝ) ^ σ₂ := Real.rpow_le_rpow_of_exponent_le hn1 hle
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      _) hrpow

private lemma re_riemannZeta_lt_two_of_two_le {s : ℂ} (hs : 2 ≤ s.re) :
    (riemannZeta (s.re : ℂ)).re < 2 := by
  have hle : (riemannZeta (s.re : ℂ)).re ≤ (riemannZeta (2 : ℝ)).re := by
    simpa using re_riemannZeta_ofReal_anti (by norm_num) hs
  have hzeta2 : (riemannZeta (2 : ℝ)).re = Real.pi ^ 2 / 6 := by
    have h := congrArg Complex.re riemannZeta_two
    simpa [Complex.ofReal_ofNat, ← Complex.ofReal_pow] using h
  have hpi : Real.pi ^ 2 / 6 < 2 := by
    have hlt := Real.pi_lt_d2
    have hgt := Real.pi_gt_three
    nlinarith
  exact hle.trans_lt (hzeta2 ▸ hpi)

private lemma two_sub_riemannZeta_ne_zero {s : ℂ} (hs : 1 < s.re)
    (hζ : (riemannZeta (s.re : ℂ)).re < 2) : 2 - riemannZeta s ≠ 0 := by
  intro hzero
  have heq : riemannZeta s = 2 := (sub_eq_zero.mp hzero).symm
  have hnorm : ‖riemannZeta s‖ = 2 := by rw [heq]; norm_num
  linarith [norm_riemannZeta_le_re_ofReal hs]

private lemma hasSum_piltzTau_div_rpow (i : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n : ℕ ↦ (piltzTau i n : ℝ) / (n : ℝ) ^ σ) ((riemannZeta (σ : ℂ)).re ^ i) := by
  have hσc : 1 < (σ : ℂ).re := by simpa using hσ
  have hL :
      HasSum (fun n : ℕ ↦ (LSeries.term (fun k ↦ (piltzTau i k : ℂ)) (σ : ℂ) n).re)
        (riemannZeta (σ : ℂ) ^ i).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.hasSum (LSeriesHasSum_piltzTau i hσc)
  have him : (riemannZeta (σ : ℂ) ^ i).re = (riemannZeta (σ : ℂ)).re ^ i := by
    have him0 : (riemannZeta (σ : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hσ
    have hcoe : riemannZeta (σ : ℂ) = ((riemannZeta (σ : ℂ)).re : ℂ) :=
      Complex.ext rfl him0
    conv_lhs => rw [hcoe, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [him] at hL
  refine hL.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [piltzTau]
  · rw [LSeries.term_of_ne_zero hn]
    have hcp : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow n.cast_nonneg]
    rw [hcp, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Absolute convergence of the Dirichlet series `L(κ₀, s)` on
`1 < s.re ∧ (riemannZeta (s.re : ℂ)).re < 2`. -/
theorem LSeriesSummable_kappaZero {s : ℂ} (hs : 1 < s.re)
    (hζ : (riemannZeta (s.re : ℂ)).re < 2) :
    LSeriesSummable (fun n ↦ (kappaZero n : ℂ)) s := by
  let g : ℕ × ℕ → ℝ := fun p ↦
    if p.2 = 0 then 0 else ((piltzTau (p.1 + 1) p.2 : ℝ) / 2 ^ (p.1 + 1)) / (p.2 : ℝ) ^ s.re
  have hg_nonneg : 0 ≤ g := fun p ↦ by
    dsimp [g]
    split_ifs <;> positivity
  have hrow : ∀ i : ℕ, Summable fun n ↦ g (i, n) := fun i ↦ by
    have hbase := (hasSum_piltzTau_div_rpow (i + 1) hs).div_const ((2 : ℝ) ^ (i + 1))
    refine hbase.summable.congr fun n ↦ ?_
    dsimp [g]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [ite_eq_right hn, div_div, div_div, mul_comm ((2 : ℝ) ^ (i + 1))]
  have hrow_tsum : ∀ i : ℕ,
      (∑' n : ℕ, g (i, n)) = ((riemannZeta (s.re : ℂ)).re / 2) ^ (i + 1) := fun i ↦ by
    have hbase := (hasSum_piltzTau_div_rpow (i + 1) hs).div_const ((2 : ℝ) ^ (i + 1))
    have hts : (∑' n : ℕ, g (i, n)) = (riemannZeta (s.re : ℂ)).re ^ (i + 1) / 2 ^ (i + 1) := by
      rw [← hbase.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      dsimp [g]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [ite_eq_right hn, div_div, div_div, mul_comm ((2 : ℝ) ^ (i + 1))]
    rw [hts, div_pow]
  have hr_pos : 0 < (riemannZeta (s.re : ℂ)).re := riemannZeta_re_pos_of_one_lt hs
  have houter : Summable fun i : ℕ ↦ ∑' n : ℕ, g (i, n) := by
    simp_rw [hrow_tsum, pow_succ]
    exact (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_right _
  have hg_prod : Summable g := (summable_prod_of_nonneg hg_nonneg).mpr ⟨hrow, houter⟩
  have hg_swap : Summable (fun p : ℕ × ℕ ↦ g (p.2, p.1)) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hg_prod
  have hcol_nonneg : (0 : ℕ × ℕ → ℝ) ≤ fun p ↦ g (p.2, p.1) := fun p ↦ hg_nonneg (p.2, p.1)
  have hcol_sum : Summable fun n : ℕ ↦ ∑' i : ℕ, g (i, n) :=
    ((summable_prod_of_nonneg hcol_nonneg).mp hg_swap).2
  have hnorm : Summable fun n : ℕ ↦ ‖LSeries.term (fun k ↦ (kappaZero k : ℂ)) s n‖ := by
    refine hcol_sum.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g]
    · have hsum_i := (hasSum_piltzTau_div_two_pow n).div_const ((n : ℝ) ^ s.re)
      rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.norm_natCast, ← hsum_i.tsum_eq]
      refine tsum_congr fun i ↦ ?_
      dsimp [g]
      rw [ite_eq_right hn]
  exact hnorm.of_norm

private lemma two_mul_LSeries_kappaZero_eq {s : ℂ} (hs : 1 < s.re)
    (hk : LSeriesSummable (fun n ↦ (kappaZero n : ℂ)) s) :
    2 * LSeries (fun n ↦ (kappaZero n : ℂ)) s =
      riemannZeta s + riemannZeta s * LSeries (fun n ↦ (kappaZero n : ℂ)) s := by
  have hz : LSeriesSummable (fun n ↦ (ζ n : ℂ)) s := LSeriesSummable_zeta_iff.mpr hs
  have hcoe_zeta : (fun m ↦ (ζ m : ℂ)) = ⇑(ζ : ArithmeticFunction ℂ) := by
    ext m
    simp [natCoe_apply]
  have hcoe_kappa : (fun m ↦ (kappaZero m : ℂ)) = ⇑(kappaZero : ArithmeticFunction ℂ) := by
    ext m
    simp [natCoe_apply]
  have hconv :
      (fun n ↦ 2 * (kappaZero n : ℂ)) =
        fun n ↦ (ζ n : ℂ) + ((fun m ↦ (ζ m : ℂ)) ⍟ (fun m ↦ (kappaZero m : ℂ))) n := by
    rw [hcoe_zeta, hcoe_kappa,
      ArithmeticFunction.coe_mul (ζ : ArithmeticFunction ℂ) (kappaZero : ArithmeticFunction ℂ)]
    ext n
    have h := congrArg (Nat.cast (R := ℂ)) (DFunLike.congr_fun two_smul_kappaZero n)
    simp only [smul_apply, smul_eq_mul, add_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
    simpa [← natCoe_mul, natCoe_apply] using h
  have hmul_sum : LSeriesSummable ((fun m ↦ (ζ m : ℂ)) ⍟ (fun m ↦ (kappaZero m : ℂ))) s :=
    hz.convolution hk
  calc
    2 * LSeries (fun n ↦ (kappaZero n : ℂ)) s
      = LSeries (fun n ↦ 2 * (kappaZero n : ℂ)) s := (LSeries_const_smul 2 _ s).symm
    _ = LSeries (fun n ↦
          (ζ n : ℂ) + ((fun m ↦ (ζ m : ℂ)) ⍟ (fun m ↦ (kappaZero m : ℂ))) n) s := by
        rw [hconv]
    _ = LSeries (fun n ↦ (ζ n : ℂ)) s +
          LSeries ((fun m ↦ (ζ m : ℂ)) ⍟ (fun m ↦ (kappaZero m : ℂ))) s :=
        LSeries_add_fn hz hmul_sum
    _ = riemannZeta s + riemannZeta s * LSeries (fun n ↦ (kappaZero n : ℂ)) s := by
        rw [LSeries_zeta_eq_riemannZeta hs, LSeries_convolution' hz hk,
          LSeries_zeta_eq_riemannZeta hs]

/-- Exact abscissa and convergence domain of `L(κ₀, s)`:
`LSeriesSummable (fun n ↦ (kappaZero n : ℂ)) s ↔ 1 < s.re ∧ (riemannZeta (s.re : ℂ)).re < 2`. -/
theorem LSeriesSummable_kappaZero_iff {s : ℂ} :
    LSeriesSummable (fun n ↦ (kappaZero n : ℂ)) s ↔
      1 < s.re ∧ (riemannZeta (s.re : ℂ)).re < 2 := by
  constructor
  · intro hk
    have hzeta : LSeriesSummable (fun n ↦ (ζ n : ℂ)) s := by
      have hnorm : Summable fun n : ℕ ↦ ‖LSeries.term (fun k ↦ (ζ k : ℂ)) s n‖ := by
        refine hk.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [LSeries.norm_term_eq, ite_eq_right hn, LSeries.norm_term_eq, ite_eq_right hn,
            zeta_apply_ne hn, Nat.cast_one, show ‖(1 : ℂ)‖ = 1 by norm_num, Complex.norm_natCast]
          have h1le : (1 : ℝ) ≤ (kappaZero n : ℝ) := by
            have hrec : 1 ≤ kappaZero n := by
              rw [kappaZero_apply_of_ne_zero hn]
              omega
            exact_mod_cast hrec
          exact div_le_div_of_nonneg_right h1le (by positivity)
      exact hnorm.of_norm
    have hs : 1 < s.re := LSeriesSummable_zeta_iff.mp hzeta
    refine ⟨hs, ?_⟩
    let σ : ℝ := s.re
    have hσ : 1 < (σ : ℂ).re := by simpa [σ] using hs
    have hkσ : LSeriesSummable (fun n ↦ (kappaZero n : ℂ)) (σ : ℂ) :=
      (LSeriesSummable_iff_of_re_eq_re (s' := (σ : ℂ)) (by simp [σ])).mp hk
    have hL := two_mul_LSeries_kappaZero_eq hσ hkσ
    have him_k : (LSeries (fun n ↦ (kappaZero n : ℂ)) (σ : ℂ)).im = 0 := by
      have him_sum := Complex.imCLM.hasSum hkσ.LSeriesHasSum
      rw [Complex.imCLM_apply] at him_sum
      rw [← him_sum.tsum_eq]
      have hz0 :
          (fun n : ℕ ↦ Complex.imCLM (LSeries.term (fun k ↦ (kappaZero k : ℂ)) (σ : ℂ) n)) =
            fun _ ↦ (0 : ℝ) := by
        ext n
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [LSeries.term_of_ne_zero hn]
          have hcp : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast, Complex.ofReal_cpow n.cast_nonneg]
          rw [hcp, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.imCLM_apply,
            Complex.ofReal_im]
      rw [hz0, tsum_zero]
    have hre_k_nonneg : 0 ≤ (LSeries (fun n ↦ (kappaZero n : ℂ)) (σ : ℂ)).re := by
      have hre_sum := Complex.reCLM.hasSum hkσ.LSeriesHasSum
      rw [Complex.reCLM_apply] at hre_sum
      rw [← hre_sum.tsum_eq]
      refine tsum_nonneg fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.term_of_ne_zero hn]
        have hcp : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow n.cast_nonneg]
        rw [hcp, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.reCLM_apply,
          Complex.ofReal_re]
        positivity
    have him_z : (riemannZeta (σ : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hs
    have hre_eq := congrArg Complex.re hL
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero,
      Complex.add_re, him_k, him_z, mul_zero] at hre_eq
    have hfac : (2 - (riemannZeta (σ : ℂ)).re) *
        (LSeries (fun n ↦ (kappaZero n : ℂ)) (σ : ℂ)).re = (riemannZeta (σ : ℂ)).re := by
      linarith
    have hpos_z : 0 < (riemannZeta (σ : ℂ)).re := riemannZeta_re_pos_of_one_lt hs
    nlinarith
  · exact fun ⟨hs, hζ⟩ ↦ LSeriesSummable_kappaZero hs hζ

/-- Unconditional absolute convergence of `L(κ₀, s)` on the closed half-plane `2 ≤ s.re`. -/
theorem LSeriesSummable_kappaZero_of_two_le {s : ℂ} (hs : 2 ≤ s.re) :
    LSeriesSummable (fun n ↦ (kappaZero n : ℂ)) s :=
  LSeriesSummable_kappaZero (by linarith) (re_riemannZeta_lt_two_of_two_le hs)

/-- Closed-form Dirichlet series for `κ₀`:
`L(κ₀, s) = ζ(s) / (2 - ζ(s))` whenever `1 < s.re` and `(riemannZeta (s.re : ℂ)).re < 2`. -/
theorem LSeries_kappaZero_eq {s : ℂ} (hs : 1 < s.re)
    (hζ : (riemannZeta (s.re : ℂ)).re < 2) :
    LSeries (fun n ↦ (kappaZero n : ℂ)) s = riemannZeta s / (2 - riemannZeta s) := by
  have hk := LSeriesSummable_kappaZero hs hζ
  have hL := two_mul_LSeries_kappaZero_eq hs hk
  have hfac : LSeries (fun n ↦ (kappaZero n : ℂ)) s * (2 - riemannZeta s) = riemannZeta s := by
    linear_combination hL
  exact eq_div_of_mul_eq (two_sub_riemannZeta_ne_zero hs hζ) hfac

/-- `LSeriesHasSum` form for `κ₀` on `1 < s.re ∧ (riemannZeta (s.re : ℂ)).re < 2`. -/
theorem LSeriesHasSum_kappaZero {s : ℂ} (hs : 1 < s.re)
    (hζ : (riemannZeta (s.re : ℂ)).re < 2) :
    LSeriesHasSum (fun n ↦ (kappaZero n : ℂ)) s (riemannZeta s / (2 - riemannZeta s)) :=
  LSeries_kappaZero_eq hs hζ ▸ (LSeriesSummable_kappaZero hs hζ).LSeriesHasSum

/-- Geometric series identity `∑_{i=0}^\infty ζ(s)^{i+1} / 2^{i+1} = L(κ₀, s)`. -/
theorem hasSum_LSeries_piltzTau_div_two_pow {s : ℂ} (hs : 1 < s.re)
    (hζ : (riemannZeta (s.re : ℂ)).re < 2) :
    HasSum (fun i : ℕ ↦ riemannZeta s ^ (i + 1) / 2 ^ (i + 1))
      (LSeries (fun n ↦ (kappaZero n : ℂ)) s) := by
  have hnorm : ‖riemannZeta s / 2‖ < 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [norm_riemannZeta_le_re_ofReal hs]
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (riemannZeta s / 2)
  have hval : (riemannZeta s / 2) * (1 - riemannZeta s / 2)⁻¹ =
      riemannZeta s / (2 - riemannZeta s) := by
    have hne : 2 - riemannZeta s ≠ 0 := two_sub_riemannZeta_ne_zero hs hζ
    field_simp [hne]
  rw [LSeries_kappaZero_eq hs hζ, ← hval]
  refine hgeom.congr_fun fun i ↦ ?_
  rw [← pow_succ', div_pow]

/-- Closed-form Dirichlet series `L(κ₀, s) = ζ(s) / (2 - ζ(s))` unconditionally on `2 ≤ s.re`. -/
theorem LSeries_kappaZero_eq_of_two_le {s : ℂ} (hs : 2 ≤ s.re) :
    LSeries (fun n ↦ (kappaZero n : ℂ)) s = riemannZeta s / (2 - riemannZeta s) :=
  LSeries_kappaZero_eq (by linarith) (re_riemannZeta_lt_two_of_two_le hs)

/-- Exact equivalence of absolute convergence for `L(K, s)` and `L(κ₀, s)`:
`LSeriesSummable (fun n ↦ (kalmarK n : ℂ)) s ↔ 1 < s.re ∧ (riemannZeta (s.re : ℂ)).re < 2`. -/
theorem LSeriesSummable_kalmarK_iff {s : ℂ} :
    LSeriesSummable (fun n ↦ (kalmarK n : ℂ)) s ↔
      1 < s.re ∧ (riemannZeta (s.re : ℂ)).re < 2 := by
  rw [← LSeriesSummable_kappaZero_iff]
  constructor
  · intro hK
    have hnorm : Summable fun n : ℕ ↦ ‖LSeries.term (fun k ↦ (kappaZero k : ℂ)) s n‖ := by
      refine (hK.norm.mul_left 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.norm_term_eq, ite_eq_right hn, LSeries.norm_term_eq, ite_eq_right hn,
          Complex.norm_natCast, Complex.norm_natCast]
        have hle : kappaZero n ≤ 2 * kalmarK n := by
          have h := DFunLike.congr_fun two_smul_kalmarK_eq_one_add_kappaZero n
          simp only [smul_apply, smul_eq_mul, add_apply] at h
          omega
        have hleR : (kappaZero n : ℝ) ≤ 2 * (kalmarK n : ℝ) := by exact_mod_cast hle
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hleR (by positivity)
    exact hnorm.of_norm
  · intro hk
    have hnorm : Summable fun n : ℕ ↦ ‖LSeries.term (fun k ↦ (kalmarK k : ℂ)) s n‖ := by
      refine hk.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.norm_term_eq, ite_eq_right hn, LSeries.norm_term_eq, ite_eq_right hn,
          Complex.norm_natCast, Complex.norm_natCast]
        have hle : kalmarK n ≤ kappaZero n := by
          rcases eq_or_ne n 1 with rfl | hn1
          · simp [kappaZero_one]
          · have h2 : 2 ≤ n := by omega
            rw [kappaZero_eq_two_mul_kalmarK h2]
            omega
        have hleR : (kalmarK n : ℝ) ≤ (kappaZero n : ℝ) := by exact_mod_cast hle
        exact div_le_div_of_nonneg_right hleR (by positivity)
    exact hnorm.of_norm

/-- Absolute convergence of `L(K, s)` on `1 < s.re ∧ (riemannZeta (s.re : ℂ)).re < 2`. -/
theorem LSeriesSummable_kalmarK {s : ℂ} (hs : 1 < s.re)
    (hζ : (riemannZeta (s.re : ℂ)).re < 2) :
    LSeriesSummable (fun n ↦ (kalmarK n : ℂ)) s :=
  LSeriesSummable_kalmarK_iff.mpr ⟨hs, hζ⟩

/-- Unconditional absolute convergence of `L(K, s)` on the closed half-plane `2 ≤ s.re`. -/
theorem LSeriesSummable_kalmarK_of_two_le {s : ℂ} (hs : 2 ≤ s.re) :
    LSeriesSummable (fun n ↦ (kalmarK n : ℂ)) s :=
  LSeriesSummable_kalmarK (by linarith) (re_riemannZeta_lt_two_of_two_le hs)

/-- Identity `2 * L(K, s) = 1 + L(κ₀, s)` on `1 < s.re ∧ (riemannZeta (s.re : ℂ)).re < 2`. -/
theorem two_mul_LSeries_kalmarK_eq {s : ℂ} (hs : 1 < s.re)
    (hζ : (riemannZeta (s.re : ℂ)).re < 2) :
    2 * LSeries (fun n ↦ (kalmarK n : ℂ)) s = 1 + LSeries (fun n ↦ (kappaZero n : ℂ)) s := by
  have hk := LSeriesSummable_kappaZero hs hζ
  have hconv :
      (fun n ↦ 2 * (kalmarK n : ℂ)) =
        fun n ↦ ((1 : ArithmeticFunction ℂ) n : ℂ) + (kappaZero n : ℂ) := by
    ext n
    have h := congrArg (Nat.cast (R := ℂ))
      (DFunLike.congr_fun two_smul_kalmarK_eq_one_add_kappaZero n)
    simp only [smul_apply, smul_eq_mul, add_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h
    have hone : (((1 : ArithmeticFunction ℕ) n : ℕ) : ℂ) = (1 : ArithmeticFunction ℂ) n :=
      congrArg (fun f : ArithmeticFunction ℂ ↦ f n) (natCoe_one (R := ℂ))
    simpa only [hone] using h
  calc
    2 * LSeries (fun n ↦ (kalmarK n : ℂ)) s
      = LSeries (fun n ↦ 2 * (kalmarK n : ℂ)) s := (LSeries_const_smul 2 _ s).symm
    _ = LSeries (fun n ↦ ((1 : ArithmeticFunction ℂ) n : ℂ) + (kappaZero n : ℂ)) s := by rw [hconv]
    _ = LSeries (fun n ↦ ((1 : ArithmeticFunction ℂ) n : ℂ)) s +
          LSeries (fun n ↦ (kappaZero n : ℂ)) s := LSeries_add_fn (LSeriesSummable_one_arith s) hk
    _ = 1 + LSeries (fun n ↦ (kappaZero n : ℂ)) s := by rw [LSeries_one_arith]

/-- Closed-form Dirichlet series `L(K, s) = 1 / (2 - ζ(s))` on
`1 < s.re ∧ (riemannZeta (s.re : ℂ)).re < 2`. -/
theorem LSeries_kalmarK_eq {s : ℂ} (hs : 1 < s.re)
    (hζ : (riemannZeta (s.re : ℂ)).re < 2) :
    LSeries (fun n ↦ (kalmarK n : ℂ)) s = 1 / (2 - riemannZeta s) := by
  have h2 := two_mul_LSeries_kalmarK_eq hs hζ
  rw [LSeries_kappaZero_eq hs hζ] at h2
  have hne : 2 - riemannZeta s ≠ 0 := two_sub_riemannZeta_ne_zero hs hζ
  have hdiv : 2 * LSeries (fun n ↦ (kalmarK n : ℂ)) s = 2 / (2 - riemannZeta s) := by
    rw [h2]
    field_simp [hne]
    ring
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by rw [hdiv]; ring)

/-- `LSeriesHasSum` form for `K` on `1 < s.re ∧ (riemannZeta (s.re : ℂ)).re < 2`. -/
theorem LSeriesHasSum_kalmarK {s : ℂ} (hs : 1 < s.re)
    (hζ : (riemannZeta (s.re : ℂ)).re < 2) :
    LSeriesHasSum (fun n ↦ (kalmarK n : ℂ)) s (1 / (2 - riemannZeta s)) :=
  LSeries_kalmarK_eq hs hζ ▸ (LSeriesSummable_kalmarK hs hζ).LSeriesHasSum

/-- Closed-form Dirichlet series `L(K, s) = 1 / (2 - ζ(s))` unconditionally on `2 ≤ s.re`. -/
theorem LSeries_kalmarK_eq_of_two_le {s : ℂ} (hs : 2 ≤ s.re) :
    LSeries (fun n ↦ (kalmarK n : ℂ)) s = 1 / (2 - riemannZeta s) :=
  LSeries_kalmarK_eq (by linarith) (re_riemannZeta_lt_two_of_two_le hs)

end ArithmeticFunction

/-! ### 2. Squarefree Polylogarithm Specialization -/

namespace Complex

/-- For every `r : ℕ` and `w : ℂ` with `‖w‖ < 1`, `Complex.polylog (-(r : ℤ)) w` agrees with
`TauCeti.Polylog.polylog (-(r : ℤ)) w`. -/
theorem polylog_neg_nat_eq_tauCeti (r : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.polylog (-(r : ℤ)) w = TauCeti.Polylog.polylog (-(r : ℤ)) w := by
  induction r generalizing w with
  | zero =>
    have h0c : (-((0 : ℕ) : ℤ) : ℂ) = 0 := by simp
    have h0z : (-(0 : ℕ) : ℤ) = 0 := by simp
    rw [h0c, h0z]
    exact Complex.polylog_zero_weight_eq_tauCeti hw
  | succ r ih =>
    have hcast : (-(((r + 1 : ℕ) : ℤ) : ℂ)) = (-((r : ℕ) : ℤ) : ℂ) - 1 := by
      push_cast
      ring
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hw
    have hcongr : Complex.polylog (-(r : ℤ)) =ᶠ[nhds w] TauCeti.Polylog.polylog (-(r : ℤ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw_ball] with z hz
      exact ih (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    rw [hcast, ← Complex.mul_deriv_polylog (-((r : ℕ) : ℤ)) hw,
      TauCeti.Polylog.polylog_neg_nat_succ r w, hcongr.deriv_eq]

end Complex

namespace ArithmeticFunction

/-- Squarefree polylogarithm specialization: for any `ω` distinct primes `p : Fin ω → ℕ`,
`κ₀(∏ k, p k) = Li_{-ω}(1 / 2)`. -/
theorem kappaZero_prod_primes_eq_polylog {ω : ℕ} {p : Fin ω → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    (kappaZero (∏ k : Fin ω, p k) : ℂ) = Complex.polylog (-(ω : ℤ)) (1 / 2) := by
  have hk := Complex.hasSum_ofReal.mpr (hasSum_kappaZero_prod_primes hp_inj hp)
  have hli := Complex.hasSum_polylog (-(ω : ℤ)) (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
  refine hk.unique (hli.congr_fun fun i ↦ ?_)
  push_cast
  rw [Complex.cpow_neg, Complex.cpow_natCast, div_inv_eq_mul, one_div, inv_pow]
  ring

/-- `TauCeti.Polylog.polylog` form of the squarefree specialization:
`κ₀(∏ k, p k) = TauCeti.Polylog.polylog (-ω) (1 / 2)`. -/
theorem kappaZero_prod_primes_eq_tauCeti_polylog {ω : ℕ} {p : Fin ω → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    (kappaZero (∏ k : Fin ω, p k) : ℂ) = TauCeti.Polylog.polylog (-(ω : ℤ)) (1 / 2) :=
  (kappaZero_prod_primes_eq_polylog hp_inj hp).trans
    (Complex.polylog_neg_nat_eq_tauCeti ω (by norm_num))

/-- `Finset.range`-indexed form of the squarefree polylogarithm specialization for an injective
prime sequence `p : ℕ → ℕ`. -/
theorem kappaZero_prod_range_primes_eq_polylog (ω : ℕ) {p : ℕ → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    (kappaZero (∏ k ∈ Finset.range ω, p k) : ℂ) = Complex.polylog (-(ω : ℤ)) (1 / 2) := by
  have hp' : Function.Injective (fun k : Fin ω ↦ p k.1) :=
    hp_inj.comp Fin.val_injective
  rw [← Fin.prod_univ_eq_prod_range (fun k ↦ p k)]
  exact kappaZero_prod_primes_eq_polylog hp' fun k ↦ hp k.1

/-- Squarefree polylogarithm specialization for `2 * K(∏ k, p k)` when `1 ≤ ω`. -/
theorem two_mul_kalmarK_prod_primes_eq_polylog {ω : ℕ} (hω : 1 ≤ ω) {p : Fin ω → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    2 * (kalmarK (∏ k : Fin ω, p k) : ℂ) = Complex.polylog (-(ω : ℤ)) (1 / 2) := by
  have h2 : 2 ≤ ∏ k : Fin ω, p k := by
    let k₀ : Fin ω := ⟨0, hω⟩
    have hsplit := Finset.mul_prod_erase Finset.univ p (Finset.mem_univ k₀)
    have hpos : 1 ≤ ∏ k ∈ Finset.univ.erase k₀, p k :=
      Finset.one_le_prod fun k _ ↦ (hp k).pos
    have hp2 : 2 ≤ p k₀ := (hp k₀).two_le
    rw [← hsplit]
    nlinarith
  have hk : (kappaZero (∏ k : Fin ω, p k) : ℂ) = 2 * (kalmarK (∏ k : Fin ω, p k) : ℂ) := by
    exact_mod_cast kappaZero_eq_two_mul_kalmarK h2
  exact hk.symm.trans (kappaZero_prod_primes_eq_polylog hp_inj hp)

private lemma intCast_kappaZero_prod_range_primes {ω : ℕ} {p : ℕ → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    (kappaZero (∏ k ∈ Finset.range ω, p k) : ℤ) =
      ∑ i ∈ Finset.range (ω + 1), ∑ j ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * ((1 + j : ℕ) : ℤ) ^ ω := by
  have hp' : Function.Injective (fun k : Fin ω ↦ p k.1) := hp_inj.comp Fin.val_injective
  have h := intCast_kappaZero_prod_prime_pow (α := fun _ : Fin ω ↦ 1) hp' fun k ↦ hp k.1
  simpa [Fin.prod_univ_eq_prod_range] using h

private lemma kappaZero_prod_range_primes_eval {ω : ℕ} {p : ℕ → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) (v : ℕ)
    (hv : (∑ i ∈ Finset.range (ω + 1), ∑ j ∈ Finset.range (i + 1),
      (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * ((1 + j : ℕ) : ℤ) ^ ω) = v) :
    kappaZero (∏ k ∈ Finset.range ω, p k) = v := by
  have h := intCast_kappaZero_prod_range_primes (ω := ω) hp_inj hp
  rw [hv] at h
  exact Nat.cast_injective (R := ℤ) h

/-- Values of `κ₀(p_0 ⋯ p_{ω-1})` for `ω = 0..5`: `[1, 2, 6, 26, 150, 1082]`. -/
theorem kappaZero_prod_primes_zero_to_five {p : ℕ → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    [0, 1, 2, 3, 4, 5].map (fun ω ↦ kappaZero (∏ k ∈ Finset.range ω, p k)) =
      [1, 2, 6, 26, 150, 1082] := by
  simp only [List.map_cons, List.map_nil]
  rw [kappaZero_prod_range_primes_eval hp_inj hp 1 (by decide),
    kappaZero_prod_range_primes_eval hp_inj hp 2 (by decide),
    kappaZero_prod_range_primes_eval hp_inj hp 6 (by decide),
    kappaZero_prod_range_primes_eval hp_inj hp 26 (by decide),
    kappaZero_prod_range_primes_eval hp_inj hp 150 (by decide),
    kappaZero_prod_range_primes_eval hp_inj hp 1082 (by decide)]

/-- Values of `κ₀(p_0 ⋯ p_{ω-1})` for `ω = 1..5`: `[2, 6, 26, 150, 1082]`. -/
theorem kappaZero_prod_primes_one_to_five {p : ℕ → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    [1, 2, 3, 4, 5].map (fun ω ↦ kappaZero (∏ k ∈ Finset.range ω, p k)) =
      [2, 6, 26, 150, 1082] := by
  have h := kappaZero_prod_primes_zero_to_five hp_inj hp
  simpa using congrArg List.tail h

end ArithmeticFunction

namespace Complex

private lemma polylog_neg_nat_half_eq_of_eval {ω : ℕ} (hω : ω ≤ 5) (v : ℕ)
    (hv : (∑ i ∈ Finset.range (ω + 1), ∑ j ∈ Finset.range (i + 1),
      (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * ((1 + j : ℕ) : ℤ) ^ ω) = v) :
    Complex.polylog (-(ω : ℤ)) (1 / 2) = v := by
  let q : Fin 5 → ℕ := ![2, 3, 5, 7, 11]
  let p : Fin ω → ℕ := fun k ↦ q ⟨k.1, Nat.lt_of_lt_of_le k.2 hω⟩
  have hq_inj : Function.Injective q := by decide
  have hq_prime : ∀ k : Fin 5, (q k).Prime := by decide
  have hp_inj : Function.Injective p := fun a b hab ↦ by
    have h1 := hq_inj hab
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have hp_prime : ∀ k : Fin ω, (p k).Prime := fun k ↦ hq_prime _
  have hli := (ArithmeticFunction.kappaZero_prod_primes_eq_polylog hp_inj hp_prime).symm
  have hfin := ArithmeticFunction.intCast_kappaZero_prod_prime_pow (α := fun _ : Fin ω ↦ 1)
    hp_inj hp_prime
  have hnat : ArithmeticFunction.kappaZero (∏ k : Fin ω, p k) = v := by
    apply Nat.cast_injective (R := ℤ)
    have hfin' :
        (ArithmeticFunction.kappaZero (∏ k : Fin ω, p k) : ℤ) =
          ∑ i ∈ Finset.range (ω + 1), ∑ j ∈ Finset.range (i + 1),
            (-1 : ℤ) ^ (i - j) * (i.choose j : ℤ) * ((1 + j : ℕ) : ℤ) ^ ω := by
      simpa only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one, Finset.prod_const, Nat.choose_one_right, Nat.cast_add, Nat.cast_one] using hfin
    rw [hfin', hv]
  rw [hnat] at hli
  exact hli

/-- Values of `Li_{-ω}(1 / 2)` for `ω = 0..5`: `[1, 2, 6, 26, 150, 1082]`. -/
theorem polylog_neg_nat_half_zero_to_five :
    [0, 1, 2, 3, 4, 5].map (fun ω ↦ Complex.polylog (-(ω : ℤ)) (1 / 2)) =
      [1, 2, 6, 26, 150, 1082] := by
  have h0 : Complex.polylog (-((0 : ℕ) : ℤ)) (1 / 2) = (1 : ℕ) :=
    polylog_neg_nat_half_eq_of_eval (ω := 0) (by decide) 1 (by decide)
  have h1 : Complex.polylog (-((1 : ℕ) : ℤ)) (1 / 2) = (2 : ℕ) :=
    polylog_neg_nat_half_eq_of_eval (ω := 1) (by decide) 2 (by decide)
  have h2 : Complex.polylog (-((2 : ℕ) : ℤ)) (1 / 2) = (6 : ℕ) :=
    polylog_neg_nat_half_eq_of_eval (ω := 2) (by decide) 6 (by decide)
  have h3 : Complex.polylog (-((3 : ℕ) : ℤ)) (1 / 2) = (26 : ℕ) :=
    polylog_neg_nat_half_eq_of_eval (ω := 3) (by decide) 26 (by decide)
  have h4 : Complex.polylog (-((4 : ℕ) : ℤ)) (1 / 2) = (150 : ℕ) :=
    polylog_neg_nat_half_eq_of_eval (ω := 4) (by decide) 150 (by decide)
  have h5 : Complex.polylog (-((5 : ℕ) : ℤ)) (1 / 2) = (1082 : ℕ) :=
    polylog_neg_nat_half_eq_of_eval (ω := 5) (by decide) 1082 (by decide)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3 h4 h5
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3,
    by simpa using h4, by simpa using h5⟩

/-- Values of `Li_{-ω}(1 / 2)` for `ω = 1..5`: `[2, 6, 26, 150, 1082]`. -/
theorem polylog_neg_nat_half_one_to_five :
    [1, 2, 3, 4, 5].map (fun ω ↦ Complex.polylog (-(ω : ℤ)) (1 / 2)) =
      [2, 6, 26, 150, 1082] := by
  have h := polylog_neg_nat_half_zero_to_five
  simpa using congrArg List.tail h

/-! ### 3. Exponential Generating Function -/

private lemma hasSum_polylog_neg_nat_half_series (ω : ℕ) :
    HasSum (fun i : ℕ ↦ ((i + 1 : ℕ) : ℂ) ^ ω / (2 : ℂ) ^ (i + 1))
      (Complex.polylog (-(ω : ℤ)) (1 / 2)) := by
  have hli := Complex.hasSum_polylog (-(ω : ℤ)) (by norm_num : ‖(1 / 2 : ℂ)‖ < 1)
  refine hli.congr_fun fun i ↦ ?_
  push_cast
  rw [Complex.cpow_neg, Complex.cpow_natCast, div_inv_eq_mul, one_div, inv_pow]
  ring

private lemma hasSum_exp_div_two_geom {x : ℂ} (hx : ‖x‖ < Real.log 2) :
    HasSum (fun i : ℕ ↦ (Complex.exp x / 2) ^ (i + 1))
      (Complex.exp x / (2 - Complex.exp x)) := by
  have hexp_norm : ‖Complex.exp x / 2‖ < 1 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_exp]
    have hre : x.re < Real.log 2 := (Complex.re_le_norm x).trans_lt hx
    have hexp : Real.exp x.re < 2 := by
      simpa [Real.exp_log two_pos] using Real.exp_lt_exp.mpr hre
    linarith
  have hne : 2 - Complex.exp x ≠ 0 := by
    intro hzero
    have heq : Complex.exp x = 2 := (sub_eq_zero.mp hzero).symm
    have h1 : ‖Complex.exp x / 2‖ = 1 := by rw [heq]; norm_num
    linarith
  have hgeom := (hasSum_geometric_of_norm_lt_one hexp_norm).mul_left (Complex.exp x / 2)
  have hval : (Complex.exp x / 2) * (1 - Complex.exp x / 2)⁻¹ =
      Complex.exp x / (2 - Complex.exp x) := by
    field_simp [hne]
  rw [hval] at hgeom
  refine hgeom.congr_fun fun i ↦ ?_
  rw [← pow_succ']

/-- Complex exponential generating function for `Li_{-ω}(1 / 2)`: for `‖x‖ < Real.log 2`,
`∑_{ω=0}^\infty (x ^ ω / ω!) * Li_{-ω}(1 / 2) = e ^ x / (2 - e ^ x)`. -/
theorem hasSum_exp_polylog_neg_nat_half {x : ℂ} (hx : ‖x‖ < Real.log 2) :
    HasSum (fun ω : ℕ ↦ x ^ ω / (ω.factorial : ℂ) * Complex.polylog (-(ω : ℤ)) (1 / 2))
      (Complex.exp x / (2 - Complex.exp x)) := by
  let f : ℕ × ℕ → ℂ := fun p ↦
    (x ^ p.1 / (p.1.factorial : ℂ)) * (((p.2 + 1 : ℕ) : ℂ) ^ p.1 / (2 : ℂ) ^ (p.2 + 1))
  let g : ℕ × ℕ → ℝ := fun q ↦ ‖f (q.2, q.1)‖
  have hg_nonneg : 0 ≤ g := fun _ ↦ norm_nonneg _
  have hrow : ∀ i : ℕ, Summable fun ω ↦ g (i, ω) := fun i ↦ by
    have hexp : HasSum (fun ω : ℕ ↦ (((i + 1 : ℕ) : ℝ) * ‖x‖) ^ ω / (ω.factorial : ℝ))
        (Real.exp (((i + 1 : ℕ) : ℝ) * ‖x‖)) := by
      simpa only [← Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (((i + 1 : ℕ) : ℝ) * ‖x‖)
    refine (hexp.div_const ((2 : ℝ) ^ (i + 1))).summable.congr fun ω ↦ ?_
    dsimp [g, f]
    rw [norm_mul, norm_div, norm_pow, norm_div, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast, norm_pow, Complex.norm_ofNat, mul_pow]
    ring
  have hrow_tsum : ∀ i : ℕ, (∑' ω : ℕ, g (i, ω)) = (Real.exp ‖x‖ / 2) ^ (i + 1) := fun i ↦ by
    have hexp : HasSum (fun ω : ℕ ↦ (((i + 1 : ℕ) : ℝ) * ‖x‖) ^ ω / (ω.factorial : ℝ))
        (Real.exp (((i + 1 : ℕ) : ℝ) * ‖x‖)) := by
      simpa only [← Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (((i + 1 : ℕ) : ℝ) * ‖x‖)
    have hsum := (hexp.div_const ((2 : ℝ) ^ (i + 1))).tsum_eq
    have hcongr :
        (∑' ω : ℕ, g (i, ω)) = Real.exp (((i + 1 : ℕ) : ℝ) * ‖x‖) / (2 : ℝ) ^ (i + 1) := by
      rw [← hsum]
      refine tsum_congr fun ω ↦ ?_
      dsimp [g, f]
      rw [norm_mul, norm_div, norm_pow, norm_div, norm_pow, Complex.norm_natCast,
        Complex.norm_natCast, norm_pow, Complex.norm_ofNat, mul_pow]
      ring
    rw [hcongr, Real.exp_nat_mul, div_pow]
  have houter : Summable fun i : ℕ ↦ ∑' ω : ℕ, g (i, ω) := by
    have hexp_lt : Real.exp ‖x‖ < 2 := by
      simpa [Real.exp_log two_pos] using Real.exp_lt_exp.mpr hx
    simp_rw [hrow_tsum, pow_succ]
    exact (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_right _
  have hg_prod : Summable g := (summable_prod_of_nonneg hg_nonneg).mpr ⟨hrow, houter⟩
  have hf_norm : Summable fun p : ℕ × ℕ ↦ ‖f p‖ :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mp hg_prod
  have hf_sum : Summable f := hf_norm.of_norm
  have hfiber_row : ∀ ω : ℕ, HasSum (fun i : ℕ ↦ f (ω, i))
      (x ^ ω / (ω.factorial : ℂ) * Complex.polylog (-(ω : ℤ)) (1 / 2)) := fun ω ↦
    (hasSum_polylog_neg_nat_half_series ω).mul_left (x ^ ω / (ω.factorial : ℂ))
  have hfiber_col : ∀ i : ℕ, HasSum (fun ω : ℕ ↦ f (ω, i)) ((Complex.exp x / 2) ^ (i + 1)) := by
    intro i
    have hexp : HasSum (fun ω : ℕ ↦ (((i + 1 : ℕ) : ℂ) * x) ^ ω / (ω.factorial : ℂ))
        (Complex.exp (((i + 1 : ℕ) : ℂ) * x)) := by
      simpa only [← Complex.exp_eq_exp_ℂ] using
        NormedSpace.expSeries_div_hasSum_exp (((i + 1 : ℕ) : ℂ) * x)
    have hdiv := hexp.div_const ((2 : ℂ) ^ (i + 1))
    rw [Complex.exp_nat_mul, ← div_pow] at hdiv
    refine hdiv.congr_fun fun ω ↦ ?_
    dsimp [f]
    rw [mul_pow]
    ring
  have hf_swap : HasSum (fun q : ℕ × ℕ ↦ f (q.2, q.1)) (∑' p : ℕ × ℕ, f p) :=
    ((Equiv.prodComm ℕ ℕ).hasSum_iff).mpr hf_sum.hasSum
  have hS_eq : (∑' p : ℕ × ℕ, f p) = Complex.exp x / (2 - Complex.exp x) :=
    (hf_swap.prod_fiberwise hfiber_col).unique (hasSum_exp_div_two_geom hx)
  exact hS_eq ▸ hf_sum.hasSum.prod_fiberwise hfiber_row

/-- `tsum` form of the complex exponential generating function for `Li_{-ω}(1 / 2)`. -/
theorem tsum_exp_polylog_neg_nat_half {x : ℂ} (hx : ‖x‖ < Real.log 2) :
    (∑' ω : ℕ, x ^ ω / (ω.factorial : ℂ) * Complex.polylog (-(ω : ℤ)) (1 / 2)) =
      Complex.exp x / (2 - Complex.exp x) :=
  (hasSum_exp_polylog_neg_nat_half hx).tsum_eq

end Complex

namespace ArithmeticFunction

/-- Complex exponential generating function for squarefree prime products: for any injective
prime sequence `p : ℕ → ℕ` and `x : ℂ` with `‖x‖ < Real.log 2`,
`HasSum (fun ω ↦ (x ^ ω / ω!) * κ₀(∏ k < ω, p k)) (e ^ x / (2 - e ^ x))`. -/
theorem hasSum_exp_kappaZero_prod_primes {p : ℕ → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    {x : ℂ} (hx : ‖x‖ < Real.log 2) :
    HasSum
      (fun ω : ℕ ↦ x ^ ω / (ω.factorial : ℂ) * (kappaZero (∏ k ∈ Finset.range ω, p k) : ℂ))
      (Complex.exp x / (2 - Complex.exp x)) := by
  refine (Complex.hasSum_exp_polylog_neg_nat_half hx).congr_fun fun ω ↦ ?_
  rw [kappaZero_prod_range_primes_eq_polylog ω hp_inj hp]

/-- `tsum` form of the complex exponential generating function for squarefree prime products. -/
theorem tsum_exp_kappaZero_prod_primes {p : ℕ → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    {x : ℂ} (hx : ‖x‖ < Real.log 2) :
    (∑' ω : ℕ, x ^ ω / (ω.factorial : ℂ) * (kappaZero (∏ k ∈ Finset.range ω, p k) : ℂ)) =
      Complex.exp x / (2 - Complex.exp x) :=
  (hasSum_exp_kappaZero_prod_primes hp_inj hp hx).tsum_eq

/-- Real exponential generating function for squarefree prime products: for any injective
prime sequence `p : ℕ → ℕ` and `x : ℝ` with `|x| < Real.log 2`,
`HasSum (fun ω ↦ (x ^ ω / ω!) * κ₀(∏ k < ω, p k)) (e ^ x / (2 - e ^ x))`. -/
theorem hasSum_exp_kappaZero_prod_primes_real {p : ℕ → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime)
    {x : ℝ} (hx : |x| < Real.log 2) :
    HasSum
      (fun ω : ℕ ↦ x ^ ω / (ω.factorial : ℝ) * (kappaZero (∏ k ∈ Finset.range ω, p k) : ℝ))
      (Real.exp x / (2 - Real.exp x)) := by
  have hc := hasSum_exp_kappaZero_prod_primes hp_inj hp
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hx : ‖(x : ℂ)‖ < Real.log 2)
  rw [← Complex.hasSum_ofReal]
  simpa [Complex.ofReal_exp] using hc

/-- Exact radius of convergence witness: at `x = Real.log 2`, the exponential generating series
for `κ₀(∏ k < ω, p k)` diverges. -/
theorem not_summable_exp_kappaZero_prod_primes_log_two {p : ℕ → ℕ}
    (hp_inj : Function.Injective p) (hp : ∀ k, (p k).Prime) :
    ¬ Summable
      (fun ω : ℕ ↦
        (Real.log 2) ^ ω / (ω.factorial : ℝ) * (kappaZero (∏ k ∈ Finset.range ω, p k) : ℝ)) := by
  intro hsum
  let S : ℝ :=
    ∑' ω : ℕ,
      (Real.log 2) ^ ω / (ω.factorial : ℝ) * (kappaZero (∏ k ∈ Finset.range ω, p k) : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt S
  have hkappa_ge : ∀ ω : ℕ,
      (∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℝ) ^ ω / (2 : ℝ) ^ (i + 1)) ≤
        (kappaZero (∏ k ∈ Finset.range ω, p k) : ℝ) := fun ω ↦ by
    have hp' : Function.Injective (fun k : Fin ω ↦ p k.1) := hp_inj.comp Fin.val_injective
    have hk := hasSum_kappaZero_prod_primes hp' fun k ↦ hp k.1
    rw [Fin.prod_univ_eq_prod_range] at hk
    exact sum_le_hasSum (Finset.range N) (fun _ _ ↦ by positivity) hk
  have hlog_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hrow_eq : ∀ i : ℕ,
      HasSum (fun ω : ℕ ↦
          ((Real.log 2) ^ ω / (ω.factorial : ℝ)) *
            (((i + 1 : ℕ) : ℝ) ^ ω / (2 : ℝ) ^ (i + 1))) 1 := fun i ↦ by
    have hexp :
        HasSum (fun ω : ℕ ↦ (((i + 1 : ℕ) : ℝ) * Real.log 2) ^ ω / (ω.factorial : ℝ))
          (Real.exp (((i + 1 : ℕ) : ℝ) * Real.log 2)) := by
      simpa only [← Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (((i + 1 : ℕ) : ℝ) * Real.log 2)
    have hdiv := hexp.div_const ((2 : ℝ) ^ (i + 1))
    have h2 : Real.exp (((i + 1 : ℕ) : ℝ) * Real.log 2) / (2 : ℝ) ^ (i + 1) = 1 := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos, div_self (by positivity)]
    rw [h2] at hdiv
    refine hdiv.congr_fun fun ω ↦ ?_
    rw [mul_pow]
    ring
  have hfin_sum :
      HasSum
        (fun ω : ℕ ↦
          ∑ i ∈ Finset.range N,
            ((Real.log 2) ^ ω / (ω.factorial : ℝ)) *
              (((i + 1 : ℕ) : ℝ) ^ ω / (2 : ℝ) ^ (i + 1)))
        (N : ℝ) := by
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
      hasSum_sum (s := Finset.range N) fun i _ ↦ hrow_eq i
  have hle_N : (N : ℝ) ≤ S := by
    rw [← hfin_sum.tsum_eq]
    refine hfin_sum.summable.tsum_le_tsum (fun ω ↦ ?_) hsum
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hkappa_ge ω) (by positivity)
  linarith

end ArithmeticFunction

end Papers.arxiv_2307_16691
