module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
   "Multivariate Meixner polynomials as Birth and Death polynomials",
   arXiv:2310.04968 (v1), https://arxiv.org/abs/2310.04968v1. Copyright (c) 2023
   Ryu Sasaki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2310_04968.BirthDeathHamiltonian
public import TauCeti.Probability.Distributions.NegativeMultinomial.Basic
public import TauCeti.Probability.Distributions.NegativeMultinomial.FactorialMoments
public import TauCeti.Probability.Distributions.NegativeMultinomial.Moments

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Real

/-!
# Multivariate Meixner Orthogonality Weight, Moments, and Detailed Balance

Lean 4 formalization of the normalized multivariate Meixner orthogonality weight
$W(\beta, \mathbf{c}; \mathbf{x})$ (`\label{IdefWG}`, `\eqref{nMeiWdef}`), its identification with
`TauCeti.Probability.negativeMultinomialWeightReal`, summability and exact first and second
coordinate moments (`main.tex` lines 611–618), and detailed balance and stationary zero-mode
properties for the Meixner Birth-and-Death process (`main.tex` lines 494–505) from Ryu Sasaki,
*Multivariate Meixner polynomials as Birth and Death polynomials* (`arXiv:2310.04968v1`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2310_04968.mvMeixnerWeight`, `Papers.arxiv_2310_04968.mvMeixnerWeight_def`,
  `Papers.arxiv_2310_04968.mvMeixnerWeight_zero`,
  `Papers.arxiv_2310_04968.mvMeixnerWeight_nonneg`,
  `Papers.arxiv_2310_04968.mvMeixnerWeight_pos`,
  `Papers.arxiv_2310_04968.mvMeixnerWeight_eq_negativeMultinomialWeightReal`,
  `Papers.arxiv_2310_04968.hasSum_mvMeixnerWeight`: normalized $n$-variate Meixner weight
  $W(\beta, \mathbf{c}; \mathbf{x})$ and its negative-multinomial probability bridge.
* `Papers.arxiv_2310_04968.summable_norm_mvMeixnerWeight_mul_eval`,
  `Papers.arxiv_2310_04968.summable_mvMeixnerWeight_mul_eval`,
  `Papers.arxiv_2310_04968.tsum_mvMeixnerWeight_mul_eval_eq_integral`,
  `Papers.arxiv_2310_04968.tsum_mvMeixnerWeight_mul_coord`,
  `Papers.arxiv_2310_04968.tsum_mvMeixnerWeight_mul_coord_mul_coord`: moment summability for
  arbitrary multivariate polynomials and exact first and second coordinate moments.
* `Papers.arxiv_2310_04968.satisfiesDetailedBalance_meixner`,
  `Papers.arxiv_2310_04968.mvMeixnerWeight_eq_bdStationaryWeight`,
  `Papers.arxiv_2310_04968.bdOperator_mvMeixnerWeight_eq_zero`,
  `Papers.arxiv_2310_04968.bdLadderOp_sqrt_mvMeixnerWeight_eq_zero`,
  `Papers.arxiv_2310_04968.bdHamiltonian_sqrt_mvMeixnerWeight_eq_zero`: detailed balance and
  stationary zero-mode characterizations for the Meixner Birth-and-Death rates.

## Source correspondence

* `\label{IdefWG}`, `\eqref{nMeiWdef}`, `\eqref{sumform}`, `\eqref{cjrange}`:
  `mvMeixnerWeight`, `mvMeixnerWeight_eq_negativeMultinomialWeightReal`, `hasSum_mvMeixnerWeight`.
* Section 5.2 detailed balance (`main.tex` lines 494–505): `satisfiesDetailedBalance_meixner`,
  `mvMeixnerWeight_eq_bdStationaryWeight`, `bdOperator_mvMeixnerWeight_eq_zero`,
  `bdLadderOp_sqrt_mvMeixnerWeight_eq_zero`, `bdHamiltonian_sqrt_mvMeixnerWeight_eq_zero`.
* Section 5.3 first and second moments (`main.tex` lines 611–618):
  `tsum_mvMeixnerWeight_mul_coord`, `tsum_mvMeixnerWeight_mul_coord_mul_coord`.

## Formalization Notes

None for the weight normalization, detailed-balance, and moment identities proved here (the
scalar summation formula `\eqref{sumform}` in `main.tex` line 508 prints `(1 - |z|)^{-\gamma}` in
place of `(1 - z)^{-\gamma}` and is recorded separately in `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2310_04968

open scoped Nat NNReal Topology
open Finset Filter MeasureTheory Polynomial TauCeti.Probability

/-! ### Multivariate Meixner Weight and Negative-Multinomial Moments -/

section Weight

variable {n : ℕ}

/-- Normalized $n$-variate Meixner orthogonality weight
$W(\beta, \mathbf{c}; \mathbf{x}) =
\frac{(\beta)_{|\mathbf{x}|} \mathbf{c}^{\mathbf{x}}}{\mathbf{x}!} (1 - |\mathbf{c}|)^\beta$. -/
noncomputable def mvMeixnerWeight (β : ℝ) (c : Fin n → ℝ) (x : Fin n → ℕ) : ℝ :=
  (ascPochhammer ℝ (∑ i : Fin n, x i)).eval β * (∏ i : Fin n, c i ^ x i) /
    (∏ i : Fin n, ((x i)! : ℝ)) * (1 - ∑ i : Fin n, c i) ^ β

/-- Defining formula for `mvMeixnerWeight`. -/
theorem mvMeixnerWeight_def (β : ℝ) (c : Fin n → ℝ) (x : Fin n → ℕ) :
    mvMeixnerWeight β c x =
      (ascPochhammer ℝ (∑ i : Fin n, x i)).eval β * (∏ i : Fin n, c i ^ x i) /
        (∏ i : Fin n, ((x i)! : ℝ)) * (1 - ∑ i : Fin n, c i) ^ β :=
  rfl

@[simp]
theorem mvMeixnerWeight_zero (β : ℝ) (c : Fin n → ℝ) :
    mvMeixnerWeight β c 0 = (1 - ∑ i : Fin n, c i) ^ β := by
  simp [mvMeixnerWeight]

/-- Nonnegativity of `mvMeixnerWeight β c x` when `0 < β`, `0 ≤ c i`, and `∑ i, c i ≤ 1`. -/
theorem mvMeixnerWeight_nonneg {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i ≤ 1) (x : Fin n → ℕ) :
    0 ≤ mvMeixnerWeight β c x := by
  rw [mvMeixnerWeight_def]
  have hpoch : 0 ≤ (ascPochhammer ℝ (∑ i : Fin n, x i)).eval β :=
    (ascPochhammer_pos _ β hβ).le
  have hprod : 0 ≤ ∏ i : Fin n, c i ^ x i :=
    Finset.prod_nonneg fun i _ ↦ pow_nonneg (hc0 i) (x i)
  have hfac : 0 ≤ ∏ i : Fin n, ((x i)! : ℝ) :=
    Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hpow : 0 ≤ (1 - ∑ i : Fin n, c i) ^ β := Real.rpow_nonneg (sub_nonneg.mpr hc_sum) β
  positivity

/-- Strict positivity of `mvMeixnerWeight β c x` when `0 < β`, `0 < c i`, and `∑ i, c i < 1`. -/
theorem mvMeixnerWeight_pos {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1) (x : Fin n → ℕ) :
    0 < mvMeixnerWeight β c x := by
  rw [mvMeixnerWeight_def]
  have hpoch : 0 < (ascPochhammer ℝ (∑ i : Fin n, x i)).eval β := ascPochhammer_pos _ β hβ
  have hprod : 0 < ∏ i : Fin n, c i ^ x i :=
    Finset.prod_pos fun i _ ↦ pow_pos (hc_pos i) (x i)
  have hfac : 0 < ∏ i : Fin n, ((x i)! : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpow : 0 < (1 - ∑ i : Fin n, c i) ^ β := Real.rpow_pos_of_pos (sub_pos.mpr hc_sum) β
  positivity

private lemma gamma_add_nat_eq_ascPochhammer_mul_gamma {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    Real.Gamma (β + (k : ℝ)) = (ascPochhammer ℝ k).eval β * Real.Gamma β := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      ascPochhammer_succ_eval]
    ring

/-- Coercion of a nonnegative real parameter vector `c : Fin n → ℝ` to `Fin n → ℝ≥0`. -/
abbrev toNNRealVec (c : Fin n → ℝ) (hc : ∀ i : Fin n, 0 ≤ c i) : Fin n → ℝ≥0 :=
  fun i ↦ ⟨c i, hc i⟩

@[simp]
theorem toNNRealVec_coe (c : Fin n → ℝ) (hc : ∀ i : Fin n, 0 ≤ c i) (i : Fin n) :
    ((toNNRealVec c hc i : ℝ≥0) : ℝ) = c i :=
  rfl

/-- Bridge identifying `mvMeixnerWeight β c x` with
`TauCeti.Probability.negativeMultinomialWeightReal` at shape `β`, success weight `1 - ∑ i, c i`,
and category weights `c`. -/
theorem mvMeixnerWeight_eq_negativeMultinomialWeightReal {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (x : Fin n → ℕ) :
    mvMeixnerWeight β c x =
      negativeMultinomialWeightReal β (1 - ∑ i : Fin n, c i) (toNNRealVec c hc0) x := by
  rw [mvMeixnerWeight_def, negativeMultinomialWeightReal_of_ne_zero hβ.ne']
  have hsum_cast : (∑ i : Fin n, (x i : ℝ)) = ((∑ i : Fin n, x i : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hsum_cast, gamma_add_nat_eq_ascPochhammer_mul_gamma hβ]
  have hG : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hfac : (∏ i : Fin n, ((x i)! : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  simp_rw [toNNRealVec_coe]
  field_simp [hG, hfac]

private lemma nnrealVec_sum_eq {c : Fin n → ℝ} (hc0 : ∀ i : Fin n, 0 ≤ c i) :
    (1 - ∑ i : Fin n, c i) + ∑ i : Fin n, (toNNRealVec c hc0 i : ℝ) = 1 := by
  simp_rw [toNNRealVec_coe]
  ring

/-- Bridge relating integrals against `negativeMultinomialMeasure` with sums weighted by
`mvMeixnerWeight`. -/
theorem tsum_mvMeixnerWeight_mul_eq_integral {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {f : (Fin n → ℕ) → ℝ}
    (hf : Integrable f (negativeMultinomialMeasure β (1 - ∑ i : Fin n, c i)
      (toNNRealVec c hc0))) :
    (∑' x : Fin n → ℕ, mvMeixnerWeight β c x * f x) =
      ∫ x : Fin n → ℕ, f x ∂negativeMultinomialMeasure β (1 - ∑ i : Fin n, c i)
        (toNNRealVec c hc0) := by
  have hp₀ : 0 < 1 - ∑ i : Fin n, c i := sub_pos.mpr hc_sum
  have hp : (1 - ∑ i : Fin n, c i) + ∑ i : Fin n, (toNNRealVec c hc0 i : ℝ) = 1 :=
    nnrealVec_sum_eq hc0
  have hmeas := negativeMultinomialMeasure_eq_sum_dirac hβ.le hp₀ hp
  rw [hmeas] at hf ⊢
  have hs := hasSum_integral_measure hf
  have hterm : ∀ x : Fin n → ℕ,
      (∫ y, f y ∂(negativeMultinomialWeight β (1 - ∑ i : Fin n, c i)
        (toNNRealVec c hc0) x • Measure.dirac x)) =
      mvMeixnerWeight β c x * f x := fun x ↦ by
    rw [integral_smul_measure, integral_dirac,
      negativeMultinomialWeight_toReal hβ.le hp₀.le (toNNRealVec c hc0) x,
      ← mvMeixnerWeight_eq_negativeMultinomialWeightReal hβ hc0 x, smul_eq_mul]
  simpa [hterm] using hs.tsum_eq

/-- Normalization of `mvMeixnerWeight`: for `0 < β`, `0 ≤ c i`, and `∑ i, c i < 1`,
$\sum_{\mathbf{x} \in \mathbb{N}_0^n} W(\beta, \mathbf{c}; \mathbf{x}) = 1$. -/
theorem hasSum_mvMeixnerWeight {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1) :
    HasSum (mvMeixnerWeight β c) 1 := by
  have hp₀ : 0 < 1 - ∑ i : Fin n, c i := sub_pos.mpr hc_sum
  have hp : (1 - ∑ i : Fin n, c i) + ∑ i : Fin n, (toNNRealVec c hc0 i : ℝ) = 1 :=
    nnrealVec_sum_eq hc0
  have hprob : IsProbabilityMeasure
      (negativeMultinomialMeasure β (1 - ∑ i : Fin n, c i) (toNNRealVec c hc0)) :=
    isProbabilityMeasure_negativeMultinomialMeasure hβ.le hp₀ hp
  have hint : Integrable (fun _ : Fin n → ℕ ↦ (1 : ℝ))
      (negativeMultinomialMeasure β (1 - ∑ i : Fin n, c i) (toNNRealVec c hc0)) :=
    integrable_const (1 : ℝ)
  have hmeas := negativeMultinomialMeasure_eq_sum_dirac hβ.le hp₀ hp
  rw [hmeas] at hint
  have hs := hasSum_integral_measure hint
  have hint1 : (∫ x : Fin n → ℕ, (1 : ℝ) ∂Measure.sum fun k ↦
      negativeMultinomialWeight β (1 - ∑ i : Fin n, c i) (toNNRealVec c hc0) k •
        Measure.dirac k) = 1 := by
    rw [← hmeas, integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [hint1] at hs
  refine hs.congr_fun fun x ↦ ?_
  rw [integral_smul_measure, integral_dirac,
    negativeMultinomialWeight_toReal hβ.le hp₀.le (toNNRealVec c hc0) x,
    ← mvMeixnerWeight_eq_negativeMultinomialWeightReal hβ hc0 x, smul_eq_mul, mul_one]

/-- Integrability of arbitrary polynomial evaluations against `negativeMultinomialMeasure`. -/
theorem integrable_eval_mvPolynomial_negativeMultinomialMeasure (r p₀ : ℝ) (p : Fin n → ℝ≥0)
    (P : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x : Fin n → ℕ ↦ MvPolynomial.eval (fun i ↦ (x i : ℝ)) P)
      (negativeMultinomialMeasure r p₀ p) := by
  classical
  have hfn : (fun x : Fin n → ℕ ↦ MvPolynomial.eval (fun i ↦ (x i : ℝ)) P) =
      fun x ↦ ∑ s ∈ P.support, P.coeff s * ∏ i : Fin n, (x i : ℝ) ^ s i := by
    ext x
    conv_lhs => rw [P.as_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i ↦ by simp)]
  rw [hfn]
  refine integrable_finsetSum P.support fun s _ ↦ ?_
  exact (integrable_prod_pow_negativeMultinomialMeasure r p₀ p (fun i ↦ s i)).const_mul (P.coeff s)

/-- Summability of `‖mvMeixnerWeight β c x * P.eval x * Q.eval x‖` over `x : Fin n → ℕ` for
`0 < β`, `0 ≤ c i`, and `∑ i, c i < 1`, and arbitrary multivariate polynomials `P Q`. -/
theorem summable_norm_mvMeixnerWeight_mul_eval {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (P Q : MvPolynomial (Fin n) ℝ) :
    Summable (fun x : Fin n → ℕ ↦
      ‖mvMeixnerWeight β c x * MvPolynomial.eval (fun i ↦ (x i : ℝ)) P *
        MvPolynomial.eval (fun i ↦ (x i : ℝ)) Q‖) := by
  have hp₀ : 0 < 1 - ∑ i : Fin n, c i := sub_pos.mpr hc_sum
  have hp : (1 - ∑ i : Fin n, c i) + ∑ i : Fin n, (toNNRealVec c hc0 i : ℝ) = 1 :=
    nnrealVec_sum_eq hc0
  have hint : Integrable (fun x : Fin n → ℕ ↦
      MvPolynomial.eval (fun i ↦ (x i : ℝ)) (P * Q))
      (negativeMultinomialMeasure β (1 - ∑ i : Fin n, c i) (toNNRealVec c hc0)) :=
    integrable_eval_mvPolynomial_negativeMultinomialMeasure _ _ _ (P * Q)
  have hmeas := negativeMultinomialMeasure_eq_sum_dirac hβ.le hp₀ hp
  rw [hmeas] at hint
  refine ((hasSum_integral_measure hint.norm).congr_fun fun x ↦ ?_).summable
  rw [integral_smul_measure, integral_dirac,
    negativeMultinomialWeight_toReal hβ.le hp₀.le (toNNRealVec c hc0) x,
    ← mvMeixnerWeight_eq_negativeMultinomialWeightReal hβ hc0 x, smul_eq_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (mvMeixnerWeight_nonneg hβ hc0 hc_sum.le x), map_mul, mul_assoc, ← abs_mul]

/-- Summability of `mvMeixnerWeight β c x * P.eval x * Q.eval x` over `x : Fin n → ℕ` for
`0 < β`, `0 ≤ c i`, and `∑ i, c i < 1`, and arbitrary multivariate polynomials `P Q`. -/
theorem summable_mvMeixnerWeight_mul_eval {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (P Q : MvPolynomial (Fin n) ℝ) :
    Summable (fun x : Fin n → ℕ ↦
      mvMeixnerWeight β c x * MvPolynomial.eval (fun i ↦ (x i : ℝ)) P *
        MvPolynomial.eval (fun i ↦ (x i : ℝ)) Q) :=
  (summable_norm_mvMeixnerWeight_mul_eval hβ hc0 hc_sum P Q).of_norm

/-- Exact evaluation of `∑' x, mvMeixnerWeight β c x * P(x)` via the negative-multinomial
integral. -/
theorem tsum_mvMeixnerWeight_mul_eval_eq_integral {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (P : MvPolynomial (Fin n) ℝ) :
    (∑' x : Fin n → ℕ, mvMeixnerWeight β c x * MvPolynomial.eval (fun i ↦ (x i : ℝ)) P) =
      ∫ x : Fin n → ℕ, MvPolynomial.eval (fun i ↦ (x i : ℝ)) P
        ∂negativeMultinomialMeasure β (1 - ∑ i : Fin n, c i) (toNNRealVec c hc0) :=
  tsum_mvMeixnerWeight_mul_eq_integral hβ hc0 hc_sum
    (integrable_eval_mvPolynomial_negativeMultinomialMeasure _ _ _ P)

/-- First coordinate moment under `mvMeixnerWeight`:
$\sum_{\mathbf{x} \in \mathbb{N}_0^n} W(\beta, \mathbf{c}; \mathbf{x}) x_j =
\frac{c_j \beta}{1 - |\mathbf{c}|}$. -/
theorem tsum_mvMeixnerWeight_mul_coord {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1) (j : Fin n) :
    (∑' x : Fin n → ℕ, mvMeixnerWeight β c x * (x j : ℝ)) =
      c j * β / (1 - ∑ i : Fin n, c i) := by
  have hp₀ : 0 < 1 - ∑ i : Fin n, c i := sub_pos.mpr hc_sum
  have hp : (1 - ∑ i : Fin n, c i) + ∑ i : Fin n, (toNNRealVec c hc0 i : ℝ) = 1 :=
    nnrealVec_sum_eq hc0
  have hint : Integrable (fun x : Fin n → ℕ ↦ (x j : ℝ))
      (negativeMultinomialMeasure β (1 - ∑ i : Fin n, c i) (toNNRealVec c hc0)) := by
    simpa [MvPolynomial.eval_X] using
      integrable_eval_mvPolynomial_negativeMultinomialMeasure β (1 - ∑ i : Fin n, c i)
        (toNNRealVec c hc0) (MvPolynomial.X j)
  rw [tsum_mvMeixnerWeight_mul_eq_integral hβ hc0 hc_sum hint,
    integral_cast_apply_negativeMultinomialMeasure hβ.le hp₀ hp j, toNNRealVec_coe]
  ring

/-- Second coordinate moment under `mvMeixnerWeight`:
$\sum_{\mathbf{x} \in \mathbb{N}_0^n} W(\beta, \mathbf{c}; \mathbf{x}) x_j x_k =
\frac{\beta(\beta + 1) c_j c_k}{(1 - |\mathbf{c}|)^2} +
\frac{\beta c_j}{1 - |\mathbf{c}|} \delta_{jk}$. -/
theorem tsum_mvMeixnerWeight_mul_coord_mul_coord {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1) (j k : Fin n) :
    (∑' x : Fin n → ℕ, mvMeixnerWeight β c x * ((x j : ℝ) * (x k : ℝ))) =
      β * (β + 1) * c j * c k / (1 - ∑ i : Fin n, c i) ^ 2 +
        (if j = k then β * c j / (1 - ∑ i : Fin n, c i) else 0) := by
  have hp₀ : 0 < 1 - ∑ i : Fin n, c i := sub_pos.mpr hc_sum
  have hp : (1 - ∑ i : Fin n, c i) + ∑ i : Fin n, (toNNRealVec c hc0 i : ℝ) = 1 :=
    nnrealVec_sum_eq hc0
  have hint : Integrable (fun x : Fin n → ℕ ↦ (x j : ℝ) * (x k : ℝ))
      (negativeMultinomialMeasure β (1 - ∑ i : Fin n, c i) (toNNRealVec c hc0)) := by
    have h0 := integrable_eval_mvPolynomial_negativeMultinomialMeasure β (1 - ∑ i : Fin n, c i)
      (toNNRealVec c hc0) (MvPolynomial.X j * MvPolynomial.X k)
    simpa only [map_mul, MvPolynomial.eval_X] using h0
  rw [tsum_mvMeixnerWeight_mul_eq_integral hβ hc0 hc_sum hint,
    integral_mul_cast_apply_negativeMultinomialMeasure hβ.le hp₀ hp j k,
    toNNRealVec_coe, toNNRealVec_coe]
  split_ifs <;> ring

end Weight

/-! ### Detailed Balance and Stationary Zero Modes for Meixner Rates -/

section DetailedBalance

variable {n : ℕ}

private lemma prod_factorial_add_single (j : Fin n) (x : Fin n → ℕ) :
    (∏ i : Fin n, (((x + (Pi.single j 1 : Fin n → ℕ)) i)! : ℝ)) =
      ((x j : ℝ) + 1) * ∏ i : Fin n, ((x i)! : ℝ) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ ((x i)! : ℝ)) (Finset.mem_univ j)]
  have hhead : (((x + (Pi.single j 1 : Fin n → ℕ)) j)! : ℝ) = ((x j : ℝ) + 1) * ((x j)! : ℝ) := by
    simp only [Pi.add_apply, Pi.single_eq_same, Nat.factorial_succ]
    push_cast; ring
  have htail : (∏ i ∈ Finset.univ.erase j, (((x + (Pi.single j 1 : Fin n → ℕ)) i)! : ℝ)) =
      ∏ i ∈ Finset.univ.erase j, ((x i)! : ℝ) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
  rw [hhead, htail, mul_assoc]

private lemma prod_pow_add_single (c : Fin n → ℝ) (j : Fin n) (x : Fin n → ℕ) :
    (∏ i : Fin n, c i ^ (x + (Pi.single j 1 : Fin n → ℕ)) i) =
      c j * ∏ i : Fin n, c i ^ x i := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ c i ^ x i) (Finset.mem_univ j)]
  have hhead : c j ^ (x + (Pi.single j 1 : Fin n → ℕ)) j = c j * c j ^ x j := by
    simp [pow_succ']
  have htail : (∏ i ∈ Finset.univ.erase j, c i ^ (x + (Pi.single j 1 : Fin n → ℕ)) i) =
      ∏ i ∈ Finset.univ.erase j, c i ^ x i := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
  rw [hhead, htail, mul_assoc]

/-- Multivariate Meixner weight `mvMeixnerWeight β c` satisfies detailed balance for the Meixner
birth and death rates `meixnerBirthRate β` and `meixnerDeathRate c`. -/
theorem satisfiesDetailedBalance_meixner (β : ℝ) {c : Fin n → ℝ} (hc : ∀ i : Fin n, c i ≠ 0) :
    SatisfiesDetailedBalance (meixnerBirthRate β) (meixnerDeathRate c)
      (mvMeixnerWeight β c) := by
  intro j x
  rw [meixnerBirthRate_apply, meixnerDeathRate_apply, mvMeixnerWeight_def, mvMeixnerWeight_def]
  have hsum : (∑ i : Fin n, (x + (Pi.single j 1 : Fin n → ℕ)) i) = (∑ i : Fin n, x i) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)]
    have hrest : ∑ i ∈ Finset.univ.erase j, (x + (Pi.single j 1 : Fin n → ℕ)) i =
        ∑ i ∈ Finset.univ.erase j, x i :=
      Finset.sum_congr rfl fun i hi ↦ by simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
    rw [hrest, Pi.add_apply, Pi.single_eq_same]; ring
  rw [hsum, ascPochhammer_succ_eval, prod_pow_add_single, prod_factorial_add_single]
  have hsum_cast : (∑ i : Fin n, (x i : ℝ)) = ((∑ i : Fin n, x i : ℕ) : ℝ) := by
    push_cast; rfl
  have hx1 : (x j : ℝ) + 1 ≠ 0 := by positivity
  have hfac : (∏ i : Fin n, ((x i)! : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have hcj : c j ≠ 0 := hc j
  have hxj : ((x + (Pi.single j 1 : Fin n → ℕ)) j : ℝ) = (x j : ℝ) + 1 := by simp
  rw [hxj, hsum_cast]
  field_simp [hx1, hfac, hcj]

/-- `mvMeixnerWeight β c` equals the canonical Birth-and-Death stationary weight
`bdStationaryWeight` initialized at `(1 - ∑ i, c i) ^ β`. -/
theorem mvMeixnerWeight_eq_bdStationaryWeight {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i : Fin n, 0 < c i) :
    mvMeixnerWeight β c =
      bdStationaryWeight (meixnerBirthRate β) (meixnerDeathRate c)
        ((1 - ∑ i : Fin n, c i) ^ β) := by
  have hEq := eq_bdStationaryWeight_of_satisfiesDetailedBalance
    (isBirthDeathRates_meixner hβ hc) (satisfiesBDCompatibility_meixner β hc)
    (satisfiesDetailedBalance_meixner β (fun i ↦ (hc i).ne'))
  simpa [mvMeixnerWeight_zero] using hEq

/-- Stationarity zero-mode property $L_{\mathrm{BD}} W = 0$ for `mvMeixnerWeight`. -/
theorem bdOperator_mvMeixnerWeight_eq_zero (β : ℝ) {c : Fin n → ℝ} (hc : ∀ i : Fin n, c i ≠ 0)
    (x : Fin n → ℕ) :
    bdOperator (meixnerBirthRate β) (meixnerDeathRate c) (mvMeixnerWeight β c) x = 0 :=
  bdOperator_eq_zero_of_satisfiesDetailedBalance
    (fun j y hy ↦ by simp [meixnerDeathRate_apply, hy])
    (satisfiesDetailedBalance_meixner β hc) x

/-- Ladder zero-mode property $\mathcal{A}_j \sqrt{W} = 0$ for `mvMeixnerWeight`. -/
theorem bdLadderOp_sqrt_mvMeixnerWeight_eq_zero {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i : Fin n, 0 < c i) (j : Fin n) (x : Fin n → ℕ) :
    bdLadderOp (meixnerBirthRate β) (meixnerDeathRate c) j
      (fun y ↦ Real.sqrt (mvMeixnerWeight β c y)) x = 0 :=
  bdLadderOp_sqrt_eq_zero (isBirthDeathRates_meixner hβ hc)
    (satisfiesDetailedBalance_meixner β (fun i ↦ (hc i).ne')) j x

/-- Hamiltonian zero-mode property $\mathcal{H} \sqrt{W} = 0$ for `mvMeixnerWeight`. -/
theorem bdHamiltonian_sqrt_mvMeixnerWeight_eq_zero {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc : ∀ i : Fin n, 0 < c i) (x : Fin n → ℕ) :
    bdHamiltonian (meixnerBirthRate β) (meixnerDeathRate c)
      (fun y ↦ Real.sqrt (mvMeixnerWeight β c y)) x = 0 :=
  bdHamiltonian_sqrt_eq_zero (isBirthDeathRates_meixner hβ hc)
    (satisfiesDetailedBalance_meixner β (fun i ↦ (hc i).ne')) x

end DetailedBalance

end Papers.arxiv_2310_04968
