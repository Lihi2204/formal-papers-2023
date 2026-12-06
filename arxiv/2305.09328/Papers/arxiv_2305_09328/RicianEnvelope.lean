module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tianwei Hou and Anna Li,
"Performance Analysis of NOMA-RIS aided Integrated Navigation and Communication (INAC) Networks",
arXiv:2305.09328 (v1), https://arxiv.org/abs/2305.09328.
Original paper copyright (c) 2023 Tianwei Hou and Anna Li, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Rice
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.Binomial
import TauCeti.Probability.Distributions.NoncentralChi.Moments

/-!
# Confluent Hypergeometric Function and Rician Envelope Moments

This module formalizes the confluent hypergeometric function `₁F₁(a; b; x)`, Kummer's first
transformation, and the exact first and second moments, variance, positivity, Rayleigh
specialization (`K = 0`), and strong-LoS (`K → ∞`) asymptotics of Rician fading channel
envelopes on proper complex Gaussian channels under standard Lean axioms:

1. **Confluent hypergeometric function `₁F₁(a; b; x)` and Kummer's transformation**: definition via
   `Complex.regularizedHGFun`, power-series representation, and proof of Kummer's first
   transformation `exp x * ₁F₁(a; b; -x) = ₁F₁(b - a; b; x)` via Cauchy product and the
   Pochhammer Chu–Vandermonde identity.
2. **Rician small-scale envelope moments**: exact mean
   `m(K) = √(π / (4 * (1 + K))) * ₁F₁(-1 / 2; 1; -K)` and variance `v(K) = 1 - m(K) ^ 2`
   derived from `properComplexGaussianMeasure` and `noncentralChiMeasure 2`, strict positivity
   `0 < m(K)` and nonnegativity `0 ≤ v(K)` for `K ≥ 0`, the Rayleigh specialization `K = 0`
   (`m(0) = √π / 2`, `v(0) = 1 - π / 4`), and the strong-LoS limit `m(K) → 1`, `v(K) → 0` as
   `K → ∞`.

## Main declarations

- `Papers.arxiv_2305_09328.hypergeometric1F1`,
  `Papers.arxiv_2305_09328.hasSum_hypergeometric1F1`,
  `Papers.arxiv_2305_09328.kummer_transformation`
- `Papers.arxiv_2305_09328.ricianEnvelopeMean`,
  `Papers.arxiv_2305_09328.ricianEnvelopeVar`,
  `Papers.arxiv_2305_09328.integral_rician_envelope`,
  `Papers.arxiv_2305_09328.variance_rician_envelope`,
  `Papers.arxiv_2305_09328.ricianEnvelopeMean_pos`,
  `Papers.arxiv_2305_09328.ricianEnvelopeVar_nonneg`,
  `Papers.arxiv_2305_09328.tendsto_ricianEnvelopeMean_atTop`,
  `Papers.arxiv_2305_09328.tendsto_ricianEnvelopeVar_atTop`

## Source correspondence

Formalizes `arXiv:2305.09328v1` (`NOMA_RIS_INAC_Arxiv.tex`):
- Section III-A, Lemma 1 (`NOMA_RIS_INAC_Arxiv.tex:328–345`), single-link moment definitions
  `m₁, m₂, v₁, v₂` (`NOMA_RIS_INAC_Arxiv.tex:336`), and Section III-C Remark 4
  (`NOMA_RIS_INAC_Arxiv.tex:459–461`).
- Appendix A, Eqs. (A.3)–(A.6) (`NOMA_RIS_INAC_Arxiv.tex:969–985`): single-element Rician
  envelope moments via `₁F₁`.

## Formalization Notes

In Lemma 1 (`NOMA_RIS_INAC_Arxiv.tex:336`) and Appendix A Eqs. (A.3)–(A.6)
(`NOMA_RIS_INAC_Arxiv.tex:969–985`), the third argument of `₁F₁` in `m₁, m₂, v₁, v₂` is printed as
`+K_{r,l}` / `+K_{g,l}` instead of `-K_{r,l}` / `-K_{g,l}` (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Complex MeasureTheory Filter ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexOrder Nat NNReal Topology

namespace Papers.arxiv_2305_09328

/-! ### Confluent Hypergeometric Function and Kummer's Transformation -/

/-- Confluent hypergeometric function `₁F₁(a; b; x)` defined via
`Real.Gamma b * (Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} (x : ℂ)).re`. For `b ∉ -ℕ`,
this equals `∑' n, ((a)_n / (b)_n) * x ^ n / n!`. -/
def hypergeometric1F1 (a b x : ℝ) : ℝ :=
  Real.Gamma b * (Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} (x : ℂ)).re

/-- Defining equation for `hypergeometric1F1`. -/
theorem hypergeometric1F1_def (a b x : ℝ) :
    hypergeometric1F1 a b x =
      Real.Gamma b * (Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} (x : ℂ)).re :=
  by rfl

private lemma ascPochhammer_ofReal (r : ℝ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (r : ℂ) = ((Polynomial.eval r (ascPochhammer ℝ n) : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, ih]
    push_cast
    rfl

private lemma ascPochhammer_ne_zero_of_not_neg_nat {b : ℝ} (hb : ∀ k : ℕ, b ≠ -k) (n : ℕ) :
    (ascPochhammer ℝ n).eval b ≠ 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast]
    exact mul_ne_zero ih (fun h => hb k (by linarith))

private lemma complex_gamma_add_nat_ofReal {b : ℝ} (hb : ∀ k : ℕ, b ≠ -k) (n : ℕ) :
    Complex.Gamma ((b : ℂ) + n) =
      ((Real.Gamma b * Polynomial.eval b (ascPochhammer ℝ n) : ℝ) : ℂ) := by
  have hdiv := Real.Gamma_add_nat_div_Gamma_eq (n := n) b hb
  rw [div_eq_iff (Real.Gamma_ne_zero hb)] at hdiv
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.Gamma_ofReal, hdiv, mul_comm]

private lemma regularizedHGFunCoeff_ofReal (a : ℝ) {b : ℝ} (hb : ∀ k : ℕ, b ≠ -k)
    (x : ℝ) (n : ℕ) :
    Complex.regularizedHGFunCoeff {(a : ℂ)} {(b : ℂ)} n * (x : ℂ) ^ n =
      ((((Real.Gamma b)⁻¹ *
        ((ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval b * (x ^ n / n !)) : ℝ)) : ℂ) := by
  rw [Complex.regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
    Multiset.map_singleton, Multiset.prod_singleton, ascPochhammer_ofReal,
    complex_gamma_add_nat_ofReal hb n]
  have hGb : (Real.Gamma b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_ne_zero hb)
  have hbn : ((Polynomial.eval b (ascPochhammer ℝ n) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ascPochhammer_ne_zero_of_not_neg_nat hb n)
  have hfn : ((n ! : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  push_cast
  field_simp

/-- At `x = 0`, `₁F₁(a; b; 0) = 1` whenever `b` is not a nonpositive integer. -/
@[simp]
theorem hypergeometric1F1_zero (a : ℝ) {b : ℝ} (hb : ∀ k : ℕ, b ≠ -k) :
    hypergeometric1F1 a b 0 = 1 := by
  have hsum := Complex.hasSum_regularizedHGFun (a := {(a : ℂ)}) (b := {(b : ℂ)}) (by simp) (0 : ℂ)
  have hsingle : HasSum (fun n : ℕ =>
      Complex.regularizedHGFunCoeff {(a : ℂ)} {(b : ℂ)} n * (0 : ℂ) ^ n)
      (Complex.regularizedHGFunCoeff {(a : ℂ)} {(b : ℂ)} 0 * (0 : ℂ) ^ 0) :=
    hasSum_single 0 fun n hn => by simp [hn]
  have h0 : Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} 0 =
      (((Real.Gamma b)⁻¹ : ℝ) : ℂ) := by
    rw [hsum.unique hsingle]
    simp [Complex.regularizedHGFunCoeff, Complex.Gamma_ofReal]
  rw [hypergeometric1F1_def, Complex.ofReal_zero, h0, Complex.ofReal_re]
  exact mul_inv_cancel₀ (Real.Gamma_ne_zero hb)

/-- Power-series `HasSum` representation of `hypergeometric1F1 a b x` for any `a, x : ℝ` and any
real `b ∉ -ℕ` (in particular for all `b > 0`). -/
theorem hasSum_hypergeometric1F1 (a : ℝ) {b : ℝ} (hb : ∀ k : ℕ, b ≠ -k) (x : ℝ) :
    HasSum (fun n : ℕ =>
      (ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval b * (x ^ n / n !))
      (hypergeometric1F1 a b x) := by
  have hsumC := Complex.hasSum_regularizedHGFun (a := {(a : ℂ)}) (b := {(b : ℂ)}) (by simp)
    (x : ℂ)
  have hsumR := (Complex.hasSum_re hsumC).mul_left (Real.Gamma b)
  rw [← hypergeometric1F1_def] at hsumR
  refine hsumR.congr_fun fun n => ?_
  rw [regularizedHGFunCoeff_ofReal a hb x n, Complex.ofReal_re, ← mul_assoc,
    mul_inv_cancel₀ (Real.Gamma_ne_zero hb), one_mul]

/-- Absolute summability of the `hypergeometric1F1` power series for `b ∉ -ℕ`. -/
theorem summable_norm_hypergeometric1F1 (a : ℝ) {b : ℝ} (hb : ∀ k : ℕ, b ≠ -k) (x : ℝ) :
    Summable fun n : ℕ =>
      ‖(ascPochhammer ℝ n).eval a / (ascPochhammer ℝ n).eval b * (x ^ n / n !)‖ := by
  have hC := Complex.summable_norm_regularizedHGFun (a := {(a : ℂ)}) (b := {(b : ℂ)})
    (by simp) (x : ℂ)
  have hR : Summable fun n : ℕ =>
      |Real.Gamma b| * ‖Complex.regularizedHGFunCoeff {(a : ℂ)} {(b : ℂ)} n * (x : ℂ) ^ n‖ :=
    hC.mul_left |Real.Gamma b|
  refine hR.congr fun n => ?_
  rw [regularizedHGFunCoeff_ofReal a hb x n, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, ← abs_mul, ← mul_assoc, mul_inv_cancel₀ (Real.Gamma_ne_zero hb), one_mul]

private lemma ascPochhammer_eval_add (b : ℝ) (k m : ℕ) :
    (ascPochhammer ℝ (k + m)).eval b =
      (ascPochhammer ℝ k).eval b * (ascPochhammer ℝ m).eval (b + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, ih, ascPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    push_cast
    ring

private lemma descPochhammer_int_smeval_eq_ascPochhammer (r : ℝ) (k : ℕ) :
    (descPochhammer ℤ k).smeval r = (ascPochhammer ℝ k).eval (r - k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, ih, ascPochhammer_succ_left,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have h1 : r - ((k + 1 : ℕ) : ℝ) + 1 = r - k := by push_cast; ring
    rw [h1]
    ring

private lemma descPochhammer_int_smeval_neg (a : ℝ) (k : ℕ) :
    (descPochhammer ℤ k).smeval (-a) = (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, ih, ascPochhammer_succ_right,
      Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    ring

private lemma chu_vandermonde_kummer (a : ℝ) {b : ℝ} (hb : ∀ k : ℕ, b ≠ -k) (n : ℕ) :
    (ascPochhammer ℝ n).eval (b - a) / (ascPochhammer ℝ n).eval b =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * (-1 : ℝ) ^ k *
          ((ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval b) := by
  have hbn : (ascPochhammer ℝ n).eval b ≠ 0 := ascPochhammer_ne_zero_of_not_neg_nat hb n
  have hcv := Ring.descPochhammer_smeval_add (R := ℝ) (r := -a) (s := b + n - 1) n
    (Commute.all _ _)
  have hlhs : (descPochhammer ℤ n).smeval (-a + (b + n - 1)) =
      (ascPochhammer ℝ n).eval (b - a) := by
    rw [descPochhammer_int_smeval_eq_ascPochhammer]
    congr 1
    ring
  rw [hlhs, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcv
  rw [div_eq_iff hbn, Finset.sum_mul]
  rw [hcv]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hbk : (ascPochhammer ℝ k).eval b ≠ 0 := ascPochhammer_ne_zero_of_not_neg_nat hb k
  have hprod : (ascPochhammer ℝ n).eval b =
      (ascPochhammer ℝ k).eval b * (ascPochhammer ℝ (n - k)).eval (b + k) := by
    have hkn : k + (n - k) = n := Nat.add_sub_cancel' hk_le
    conv_lhs => rw [← hkn, ascPochhammer_eval_add]
  have hdesc2 : (descPochhammer ℤ (n - k)).smeval (b + n - 1) =
      (ascPochhammer ℝ (n - k)).eval (b + k) := by
    rw [descPochhammer_int_smeval_eq_ascPochhammer]
    congr 1
    have hnk : ((n - k : ℕ) : ℝ) = n - k := Nat.cast_sub hk_le
    rw [hnk]
    ring
  rw [descPochhammer_int_smeval_neg, hdesc2, hprod]
  field_simp

private lemma hasSum_real_exp_local (x : ℝ) :
    HasSum (fun m : ℕ => x ^ m / (m ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) x).congr_fun fun m => ?_
  simp [NormedSpace.expSeries, div_eq_mul_inv, mul_comm]

/-- **Kummer's first transformation** for the confluent hypergeometric function:
for any `a, x : ℝ` and any `b ∉ -ℕ`, `exp x * ₁F₁(a; b; -x) = ₁F₁(b - a; b; x)`. -/
theorem kummer_transformation (a : ℝ) {b : ℝ} (hb : ∀ k : ℕ, b ≠ -k) (x : ℝ) :
    Real.exp x * hypergeometric1F1 a b (-x) = hypergeometric1F1 (b - a) b x := by
  have hexp : HasSum (fun m : ℕ => x ^ m / (m ! : ℝ)) (Real.exp x) := hasSum_real_exp_local x
  have h1F1 : HasSum (fun k : ℕ =>
      (ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval b * ((-x) ^ k / (k ! : ℝ)))
      (hypergeometric1F1 a b (-x)) :=
    hasSum_hypergeometric1F1 a hb (-x)
  have hnorm_exp : Summable fun m : ℕ => ‖x ^ m / (m ! : ℝ)‖ := by
    simpa [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using
      Real.summable_pow_div_factorial |x|
  have hnorm_1F1 : Summable fun k : ℕ =>
      ‖(ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval b * ((-x) ^ k / (k ! : ℝ))‖ :=
    summable_norm_hypergeometric1F1 a hb (-x)
  have htarget := hasSum_hypergeometric1F1 (b - a) hb x
  rw [← hexp.tsum_eq, ← h1F1.tsum_eq, ← htarget.tsum_eq, mul_comm,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hnorm_1F1 hnorm_exp]
  refine tsum_congr fun n => ?_
  rw [chu_vandermonde_kummer a hb n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : x ^ (n - k) * (-x) ^ k = (-1 : ℝ) ^ k * x ^ n := by
    rw [neg_pow x k]
    have hkn : n - k + k = n := Nat.sub_add_cancel hk_le
    calc x ^ (n - k) * ((-1 : ℝ) ^ k * x ^ k)
        = (-1 : ℝ) ^ k * (x ^ (n - k) * x ^ k) := by ring
      _ = (-1 : ℝ) ^ k * x ^ n := by rw [← pow_add, hkn]
  have hchoose_pos : (0 : ℝ) < (Nat.choose n k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk_le)
  have hchoose : (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) / (Nat.choose n k : ℝ) := by
    rw [eq_div_iff hchoose_pos.ne']
    have h : (Nat.choose n k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = n ! := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk_le
    linarith
  have hfac_ne : (k ! : ℝ) * ((n - k)! : ℝ) ≠ 0 := by positivity
  have hn_ne : (n ! : ℝ) ≠ 0 := by positivity
  calc ((ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval b * ((-x) ^ k / (k ! : ℝ))) *
        (x ^ (n - k) / ((n - k)! : ℝ))
      = (x ^ (n - k) * (-x) ^ k) / ((k ! : ℝ) * ((n - k)! : ℝ)) *
          ((ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval b) := by ring
    _ = ((-1 : ℝ) ^ k * x ^ n) / ((n ! : ℝ) / (Nat.choose n k : ℝ)) *
          ((ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval b) := by
        rw [hpow, hchoose]
    _ = (Nat.choose n k : ℝ) * (-1 : ℝ) ^ k *
          ((ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval b) * (x ^ n / (n ! : ℝ)) := by
        field_simp

/-! ### Rician Channel Envelope Mean and Variance -/

/-- Exact Rician envelope mean
`m(K) = √(π / (4 * (1 + K))) * ₁F₁(-1 / 2; 1; -K)` for Rician K-factor `K ≥ 0`. -/
def ricianEnvelopeMean (K : ℝ) : ℝ :=
  √(Real.pi / (4 * (1 + K))) * hypergeometric1F1 (-1 / 2) 1 (-K)

/-- Defining formula for `ricianEnvelopeMean`. -/
theorem ricianEnvelopeMean_def (K : ℝ) :
    ricianEnvelopeMean K =
      √(Real.pi / (4 * (1 + K))) * hypergeometric1F1 (-1 / 2) 1 (-K) :=
  by rfl

/-- Exact Rician envelope variance `v(K) = 1 - m(K) ^ 2` for unit-power Rician fading. -/
def ricianEnvelopeVar (K : ℝ) : ℝ :=
  1 - ricianEnvelopeMean K ^ 2

/-- Defining formula for `ricianEnvelopeVar`. -/
theorem ricianEnvelopeVar_def (K : ℝ) :
    ricianEnvelopeVar K = 1 - ricianEnvelopeMean K ^ 2 :=
  by rfl

private lemma one_not_neg_nat : ∀ k : ℕ, (1 : ℝ) ≠ -k := fun k => by
  linarith [k.cast_nonneg (α := ℝ)]

/-- At `K = 0` (Rayleigh fading), the envelope mean equals `√π / 2`. -/
@[simp]
theorem ricianEnvelopeMean_zero : ricianEnvelopeMean 0 = √Real.pi / 2 := by
  rw [ricianEnvelopeMean_def, neg_zero, hypergeometric1F1_zero (-1 / 2) one_not_neg_nat]
  rw [mul_one, add_zero, mul_one, Real.sqrt_div (by positivity),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]

/-- At `K = 0` (Rayleigh fading), the envelope variance equals `1 - π / 4`. -/
@[simp]
theorem ricianEnvelopeVar_zero : ricianEnvelopeVar 0 = 1 - Real.pi / 4 := by
  rw [ricianEnvelopeVar_def, ricianEnvelopeMean_zero, div_pow, Real.sq_sqrt Real.pi_pos.le]
  norm_num

private lemma gamma_nat_add_three_halves (j : ℕ) :
    Real.Gamma ((2 + 2 * (j : ℝ) + 1) / 2) =
      (√Real.pi / 2) * (ascPochhammer ℝ j).eval (3 / 2) := by
  have harg : (2 + 2 * (j : ℝ) + 1) / 2 = (3 / 2 : ℝ) + j := by ring
  rw [harg]
  have hdiv := Real.Gamma_add_nat_div_Gamma_eq (n := j) (3 / 2)
    (fun k => by linarith [k.cast_nonneg (α := ℝ)])
  have hG32 : Real.Gamma (3 / 2) = √Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [hG32, div_eq_iff (by positivity)] at hdiv
  linarith

private lemma gamma_nat_add_one_eq_ascPochhammer (j : ℕ) :
    Real.Gamma ((2 + 2 * (j : ℝ)) / 2) = (ascPochhammer ℝ j).eval 1 := by
  have harg : (2 + 2 * (j : ℝ)) / 2 = (1 : ℝ) + j := by ring
  rw [harg]
  have hdiv := Real.Gamma_add_nat_div_Gamma_eq (n := j) 1 one_not_neg_nat
  rw [Real.Gamma_one, div_one] at hdiv
  exact hdiv

/-- Exact Rician envelope first moment on a proper complex Gaussian channel: if `Z` has law
`properComplexGaussianMeasure m C` with `C.PosSemidef`, `‖m i‖ = √(K / (K + 1))`, and
`C i i = ((1 / (K + 1) : ℝ) : ℂ)` (`K ≥ 0`), then `∫ ω, ‖Z ω i‖ ∂P = ricianEnvelopeMean K`. -/
theorem integral_rician_envelope {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ι → ℂ} {m : ι → ℂ} {C : Matrix ι ι ℂ}
    {K : ℝ} (hK : 0 ≤ K) (hZ : HasLaw Z (properComplexGaussianMeasure m C) P)
    (hC : C.PosSemidef) (i : ι) (hm : ‖m i‖ = √(K / (K + 1)))
    (hCii : C i i = ((1 / (K + 1) : ℝ) : ℂ)) :
    ∫ ω, ‖Z ω i‖ ∂P = ricianEnvelopeMean K := by
  have hCre : (C i i).re = 1 / (K + 1) := by rw [hCii, Complex.ofReal_re]
  have hCre_pos : 0 < (C i i).re := by
    rw [hCre]
    exact div_pos zero_lt_one (by linarith)
  have hrice := hZ.norm_eval_properComplexGaussianMeasure hC i hCre_pos
  set s : ℝ := √((C i i).re / 2)
  set δ : ℝ≥0 := ‖m i‖₊ / s.toNNReal
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hint := integral_of_hasLaw_noncentralChiMeasure (k := 2) (by positivity) hs hrice
  have hδ2 : (δ : ℝ) ^ 2 / 2 = K := by
    simp only [δ, NNReal.coe_div, coe_nnNorm, div_pow, hm, s, hCre]
    rw [Real.coe_toNNReal _ (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    have hK1 : K + 1 ≠ 0 := by linarith
    field_simp
  have hs2 : s * √2 = 1 / √(K + 1) := by
    dsimp only [s]
    rw [hCre, ← Real.sqrt_mul (by positivity)]
    have hdiv : 1 / (K + 1) / 2 * 2 = 1 / (K + 1) := by ring
    rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hint, ricianEnvelopeMean_def]
  have hkummer := (kummer_transformation (3 / 2) one_not_neg_nat (-K)).symm
  rw [neg_neg, show (1 : ℝ) - 3 / 2 = -1 / 2 by norm_num] at hkummer
  rw [hkummer, ← mul_assoc]
  have hsum := (hasSum_hypergeometric1F1 (3 / 2) one_not_neg_nat K).mul_left
    (√(Real.pi / (4 * (1 + K))) * Real.exp (-K))
  rw [← hsum.tsum_eq]
  refine tsum_congr fun j => ?_
  have hδ2' : -(δ : ℝ) ^ 2 / 2 = -K := by linarith
  rw [hδ2', hδ2, hs2, gamma_nat_add_three_halves, gamma_nat_add_one_eq_ascPochhammer]
  have hsqrt4 : √(Real.pi / (4 * (1 + K))) = √Real.pi / (2 * √(K + 1)) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), add_comm 1 K]
  rw [hsqrt4]
  ring

/-- Exact second moment and variance of the Rician channel envelope on a proper complex Gaussian
channel: `∫ ω, ‖Z ω i‖ ^ 2 ∂P = 1` and `variance (fun ω => ‖Z ω i‖) P = ricianEnvelopeVar K`. -/
theorem variance_rician_envelope {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ι → ℂ} {m : ι → ℂ} {C : Matrix ι ι ℂ}
    {K : ℝ} (hK : 0 ≤ K) (hZ : HasLaw Z (properComplexGaussianMeasure m C) P)
    (hC : C.PosSemidef) (i : ι) (hm : ‖m i‖ = √(K / (K + 1)))
    (hCii : C i i = ((1 / (K + 1) : ℝ) : ℂ)) :
    ∫ ω, ‖Z ω i‖ ^ 2 ∂P = 1 ∧ variance (fun ω => ‖Z ω i‖) P = ricianEnvelopeVar K := by
  have hCre : (C i i).re = 1 / (K + 1) := by rw [hCii, Complex.ofReal_re]
  have hCre_pos : 0 < (C i i).re := by
    rw [hCre]
    exact div_pos zero_lt_one (by linarith)
  have hrice := hZ.norm_eval_properComplexGaussianMeasure hC i hCre_pos
  set s : ℝ := √((C i i).re / 2)
  set δ : ℝ≥0 := ‖m i‖₊ / s.toNNReal
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hδ2 : (δ : ℝ) ^ 2 = 2 * K := by
    simp only [δ, NNReal.coe_div, coe_nnNorm, div_pow, hm, s, hCre]
    rw [Real.coe_toNNReal _ (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    have hK1 : K + 1 ≠ 0 := by linarith
    field_simp
  have hs_sq : s ^ 2 = 1 / (2 * (K + 1)) := by
    dsimp only [s]
    rw [hCre, Real.sq_sqrt (by positivity)]
    have hK1 : K + 1 ≠ 0 := by linarith
    field_simp
  have hsq : ∫ ω, ‖Z ω i‖ ^ 2 ∂P = 1 := by
    rw [integral_sq_of_hasLaw_noncentralChiMeasure (k := 2) (by positivity) hs hrice,
      hs_sq, hδ2]
    have hK1 : K + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hmean := integral_rician_envelope hK hZ hC i hm hCii
  have hvar : variance (fun ω => ‖Z ω i‖) P = ricianEnvelopeVar K := by
    let _ := hZ.isProbabilityMeasure
    have hLp : MemLp (fun ω => ‖Z ω i‖) 2 P :=
      (memLp_two_iff_integrable_sq hrice.aemeasurable.aestronglyMeasurable).2
        (integrable_pow_of_hasLaw_noncentralChiMeasure hrice 2)
    rw [variance_eq_sub hLp]
    simp only [Pi.pow_apply, hsq, hmean, ricianEnvelopeVar_def]
  exact ⟨hsq, hvar⟩

private lemma posSemidef_unit_const {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.of fun _ _ : Unit => (c : ℂ)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp, fun x => ?_⟩
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_unique, Pi.star_apply]
  have h1 : star (x default) * ((c : ℂ) * x default) =
      ((c * Complex.normSq (x default) : ℝ) : ℂ) := by
    simp only [star_def]
    rw [mul_left_comm, mul_comm ((starRingEnd ℂ) (x default)) (x default),
      Complex.mul_conj, ← Complex.ofReal_mul]
  rw [h1]
  exact_mod_cast mul_nonneg hc (Complex.normSq_nonneg _)

/-- Strict positivity `0 < ricianEnvelopeMean K` for any Rician factor `K ≥ 0`. -/
theorem ricianEnvelopeMean_pos {K : ℝ} (hK : 0 ≤ K) : 0 < ricianEnvelopeMean K := by
  set μ := properComplexGaussianMeasure (fun _ : Unit => (√(K / (K + 1)) : ℂ))
    (Matrix.of fun _ _ : Unit => ((1 / (K + 1) : ℝ) : ℂ))
  have hC := posSemidef_unit_const (by positivity : 0 ≤ 1 / (K + 1))
  have hlaw : HasLaw (fun z : Unit → ℂ => z) μ μ := ⟨aemeasurable_id, Measure.map_id⟩
  let _ := hlaw.isProbabilityMeasure
  have hm : ‖(√(K / (K + 1)) : ℂ)‖ = √(K / (K + 1)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hmean := integral_rician_envelope hK hlaw hC default hm (by simp)
  have hrice := hlaw.norm_eval_properComplexGaussianMeasure hC default
    (by rw [Matrix.of_apply, Complex.ofReal_re]; exact div_pos zero_lt_one (by linarith))
  have hint : Integrable (fun z : Unit → ℂ => ‖z default‖) μ := by
    simpa using integrable_pow_of_hasLaw_noncentralChiMeasure hrice 1
  have hsq : ∫ z : Unit → ℂ, ‖z default‖ ^ 2 ∂μ = 1 :=
    (variance_rician_envelope hK hlaw hC default hm (by simp)).1
  have hne : ricianEnvelopeMean K ≠ 0 := by
    intro h0
    rw [← hmean] at h0
    have hpos_meas : ∀ᵐ z ∂μ, ‖z default‖ = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun z => norm_nonneg _) hint).mp h0
    have hsq_zero : ∫ z : Unit → ℂ, ‖z default‖ ^ 2 ∂μ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hpos_meas] with z hz
      simp [hz]
    linarith
  have hnn : 0 ≤ ricianEnvelopeMean K := by
    rw [← hmean]
    exact integral_nonneg fun z => norm_nonneg _
  exact lt_of_le_of_ne hnn hne.symm

/-- Nonnegativity `0 ≤ ricianEnvelopeVar K` for any Rician factor `K ≥ 0`. -/
theorem ricianEnvelopeVar_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ ricianEnvelopeVar K := by
  set μ := properComplexGaussianMeasure (fun _ : Unit => (√(K / (K + 1)) : ℂ))
    (Matrix.of fun _ _ : Unit => ((1 / (K + 1) : ℝ) : ℂ))
  have hC := posSemidef_unit_const (by positivity : 0 ≤ 1 / (K + 1))
  have hlaw : HasLaw (fun z : Unit → ℂ => z) μ μ := ⟨aemeasurable_id, Measure.map_id⟩
  have hm : ‖(√(K / (K + 1)) : ℂ)‖ = √(K / (K + 1)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [← (variance_rician_envelope hK hlaw hC default hm (by simp)).2]
  exact variance_nonneg _ _

/-- Strong-LoS asymptotic limit: as the Rician factor `K → ∞`, the Rician envelope mean
`ricianEnvelopeMean K` converges to `1`. -/
theorem tendsto_ricianEnvelopeMean_atTop :
    Tendsto ricianEnvelopeMean atTop (𝓝 1) := by
  have h_le : ∀ᶠ K : ℝ in atTop, ricianEnvelopeMean K ≤ 1 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with K hK
    have hv := ricianEnvelopeVar_nonneg hK
    rw [ricianEnvelopeVar_def] at hv
    have hsq_le : ricianEnvelopeMean K ^ 2 ≤ 1 ^ 2 := by linarith
    exact (abs_le_of_sq_le_sq' hsq_le zero_le_one).2
  have h_ge : ∀ᶠ K : ℝ in atTop,
      √(K / (K + 1)) - √(1 / (K + 1)) ≤ ricianEnvelopeMean K := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with K hK
    set μ := properComplexGaussianMeasure (fun _ : Unit => (0 : ℂ))
      (Matrix.of fun _ _ : Unit => ((1 : ℝ) : ℂ))
    have hC := posSemidef_unit_const zero_le_one
    have hlaw : HasLaw (fun z : Unit → ℂ => z) μ μ := ⟨aemeasurable_id, Measure.map_id⟩
    let _ := hlaw.isProbabilityMeasure
    obtain ⟨hsq0, _⟩ := variance_rician_envelope (K := 0) le_rfl hlaw hC default
      (by simp) (by simp)
    have hrice0 := hlaw.norm_eval_properComplexGaussianMeasure hC default (by simp)
    have hint_nlos : Integrable (fun z : Unit → ℂ => ‖z default‖) μ := by
      simpa using integrable_pow_of_hasLaw_noncentralChiMeasure hrice0 1
    have hmean_le_one : ∫ z : Unit → ℂ, ‖z default‖ ∂μ ≤ 1 := by
      have hLp : MemLp (fun z : Unit → ℂ => ‖z default‖) 2 μ :=
        (memLp_two_iff_integrable_sq hrice0.aemeasurable.aestronglyMeasurable).2
          (integrable_pow_of_hasLaw_noncentralChiMeasure hrice0 2)
      have hv := variance_eq_sub hLp
      have hv_nn : 0 ≤ variance (fun z : Unit → ℂ => ‖z default‖) μ := variance_nonneg _ _
      simp only [Pi.pow_apply, hsq0] at hv
      have hsq_le : (∫ z : Unit → ℂ, ‖z default‖ ∂μ) ^ 2 ≤ 1 ^ 2 := by linarith
      exact (abs_le_of_sq_le_sq' hsq_le zero_le_one).2
    set ν := properComplexGaussianMeasure (fun _ : Unit => (√(K / (K + 1)) : ℂ))
      (Matrix.of fun _ _ : Unit => ((1 / (K + 1) : ℝ) : ℂ))
    have hCν := posSemidef_unit_const (by positivity : 0 ≤ 1 / (K + 1))
    have hlawν : HasLaw (fun z : Unit → ℂ => z) ν ν := ⟨aemeasurable_id, Measure.map_id⟩
    have hm : ‖(√(K / (K + 1)) : ℂ)‖ = √(K / (K + 1)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hmeanK := integral_rician_envelope hK hlawν hCν default hm (by simp)
    let ψ : (Unit → ℂ) → (Unit → ℂ) := fun z i =>
      (√(K / (K + 1)) : ℂ) + (√(1 / (K + 1)) : ℂ) * z i
    have hψ_cont : Continuous ψ :=
      continuous_pi fun i => continuous_const.add (continuous_const.mul (continuous_apply i))
    have hmap : ν = μ.map ψ := by
      have haff := map_affine_properComplexGaussianMeasure
        (m := fun _ : Unit => (0 : ℂ)) (C := Matrix.of fun _ _ : Unit => ((1 : ℝ) : ℂ)) hC
        (Matrix.diagonal fun _ : Unit => (√(1 / (K + 1)) : ℂ))
        (fun _ : Unit => (√(K / (K + 1)) : ℂ))
      have hψ_eq : ψ = fun z =>
          (Matrix.diagonal fun _ : Unit => (√(1 / (K + 1)) : ℂ)).mulVec z +
            fun _ : Unit => (√(K / (K + 1)) : ℂ) := by
        ext z i
        simp [ψ, add_comm]
      have hm_eq : (Matrix.diagonal fun _ : Unit => (√(1 / (K + 1)) : ℂ)).mulVec
          (fun _ : Unit => (0 : ℂ)) + (fun _ : Unit => (√(K / (K + 1)) : ℂ)) =
          fun _ : Unit => (√(K / (K + 1)) : ℂ) := by
        ext i
        simp
      have hcov_eq : (Matrix.diagonal fun _ : Unit => (√(1 / (K + 1)) : ℂ)) *
          (Matrix.of fun _ _ : Unit => ((1 : ℝ) : ℂ)) *
          (Matrix.diagonal fun _ : Unit => (√(1 / (K + 1)) : ℂ)).conjTranspose =
          Matrix.of fun _ _ : Unit => ((1 / (K + 1) : ℝ) : ℂ) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply, Fintype.sum_unique, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        rw [Complex.ofReal_one, mul_one, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      rw [hψ_eq, haff, hm_eq, hcov_eq]
    have hriceK := hlawν.norm_eval_properComplexGaussianMeasure hCν default
      (by rw [Matrix.of_apply, Complex.ofReal_re]; exact div_pos zero_lt_one (by linarith))
    have hint_ν : Integrable (fun z : Unit → ℂ => ‖z default‖) ν := by
      simpa using integrable_pow_of_hasLaw_noncentralChiMeasure hriceK 1
    have hmeas_norm : AEStronglyMeasurable (fun z : Unit → ℂ => ‖z default‖) (μ.map ψ) :=
      hmap ▸ hriceK.aemeasurable.aestronglyMeasurable
    rw [hmap, integral_map hψ_cont.aemeasurable hmeas_norm] at hmeanK
    have hint_comp : Integrable (fun z : Unit → ℂ => ‖ψ z default‖) μ := by
      have h := (integrable_map_measure hmeas_norm hψ_cont.aemeasurable).mp (hmap ▸ hint_ν)
      simpa [Function.comp_def] using h
    have hpt : ∀ z : Unit → ℂ, √(K / (K + 1)) - √(1 / (K + 1)) * ‖z default‖ ≤
        ‖ψ z default‖ := by
      intro z
      have hrev := norm_sub_norm_le (√(K / (K + 1)) : ℂ)
        (-((√(1 / (K + 1)) : ℂ) * z default))
      rw [sub_neg_eq_add, norm_neg, norm_mul, hm, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hrev
      simpa [ψ] using hrev
    have hint_lb : Integrable (fun z : Unit → ℂ =>
        √(K / (K + 1)) - √(1 / (K + 1)) * ‖z default‖) μ :=
      (integrable_const _).sub (hint_nlos.const_mul _)
    have hineq := integral_mono hint_lb hint_comp hpt
    rw [integral_sub (integrable_const _) (hint_nlos.const_mul _), integral_const,
      smul_eq_mul, probReal_univ, one_mul, integral_const_mul, hmeanK] at hineq
    nlinarith [Real.sqrt_nonneg (1 / (K + 1))]
  have h_lim_lb : Tendsto (fun K : ℝ => √(K / (K + 1)) - √(1 / (K + 1))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun K : ℝ => K / (K + 1)) atTop (𝓝 1) := by
      have hrewrite : ∀ᶠ K : ℝ in atTop, 1 - (K + 1)⁻¹ = K / (K + 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with K hK
        have hK1 : K + 1 ≠ 0 := by linarith
        field_simp
        ring
      refine Tendsto.congr' hrewrite ?_
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds))
    have h2 : Tendsto (fun K : ℝ => (1 : ℝ) / (K + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    simpa using (h1.sqrt).sub (h2.sqrt)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lim_lb tendsto_const_nhds h_ge h_le

/-- Strong-LoS asymptotic limit: as `K → ∞`, the Rician envelope variance
`ricianEnvelopeVar K` converges to `0`. -/
theorem tendsto_ricianEnvelopeVar_atTop :
    Tendsto ricianEnvelopeVar atTop (𝓝 0) := by
  have h : Tendsto (fun K => 1 - ricianEnvelopeMean K ^ 2) atTop (𝓝 (1 - 1 ^ 2)) :=
    tendsto_const_nhds.sub (tendsto_ricianEnvelopeMean_atTop.pow 2)
  norm_num at h
  exact h.congr fun K => (ricianEnvelopeVar_def K).symm

end Papers.arxiv_2305_09328
