module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard S. Cohl, Roberto S. Costas-Santos,
   "Orthogonality of the big $-1$ Jacobi polynomials for non-standard parameters",
   arXiv:2308.13583, https://arxiv.org/abs/2308.13583. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_13583/README.md.
-/

public import Papers.arxiv_2308_13583.Hypergeometric

/-!
# Factorization of Big $-1$ Jacobi Polynomials for Non-Standard Parameters

This module formalizes Lemma 3.3 (`\label{lem:3}`, factorization of the big $-1$ Jacobi polynomials
$Q_{2N + 1 + m}^{(0)}(x; \alpha, \beta, c)$ when $\alpha = -2N - 1$ or $\beta = -2N - 1$, Equations
(3.11)–(3.15)) and the errata counterexample for the odd-branch Pochhammer subscript in Equation
(3.2) from Section 3 of Cohl and Costas-Santos (`arXiv:2308.13583v1`).

## Main Results

- `bigMinusOneJacobiEval_alpha_neg_even_m_expansion`: Equation (3.15) (lines 597–605) in the proof
  of Lemma 3.3.
- `bigMinusOneJacobiEval_factor_alpha_neg_even_m`, `bigMinusOneJacobiEval_factor_alpha_neg_odd_m`,
  `bigMinusOneJacobiEval_factor_alpha_neg`, `bigMinusOneJacobiPoly_factor_alpha_neg`: Lemma 3.3
  Equation (3.13):
  $$Q_{2N + 1 + m}^{(0)}(x; -2N - 1, \beta, c) =
    (-1)^m (x^2 - 1)^N (x - 1) Q_m^{(0)}(-x; 2N + 1, \beta, -c).$$
- `bigMinusOneJacobiEval_two_mul_add_one_alpha_neg`,
  `bigMinusOneJacobiPoly_two_mul_add_one_alpha_neg`: Lemma 3.3 Equation (3.11):
  $$Q_{2N + 1}^{(0)}(x; -2N - 1, \beta, c) = (x^2 - 1)^N (x - 1).$$
- `bigMinusOneJacobiEval_factor_beta_neg_even_m`, `bigMinusOneJacobiEval_factor_beta_neg_odd_m`,
  `bigMinusOneJacobiEval_factor_beta_neg`, `bigMinusOneJacobiPoly_factor_beta_neg`: Lemma 3.3
  Equation (3.14):
  $$Q_{2N + 1 + m}^{(0)}(x; \alpha, -2N - 1, c) =
    (x^2 - c^2)^N (x + c) Q_m^{(0)}(x; \alpha, 2N + 1, -c).$$
- `bigMinusOneJacobiEval_two_mul_add_one_beta_neg`,
  `bigMinusOneJacobiPoly_two_mul_add_one_beta_neg`: Lemma 3.3 Equation (3.12):
  $$Q_{2N + 1}^{(0)}(x; \alpha, -2N - 1, c) = (x^2 - c^2)^N (x + c).$$
- `bigMinusOneJacobiKappaPaper_not_monic_counterexample`: errata counterexample for the verbatim
  odd-branch Pochhammer subscript $(n - 1)/2$ in Equation (3.2).
-/

public section

namespace Papers.arxiv_2308_13583

open Polynomial Finset
open scoped Nat

/-! ### Lemma 3.3: Factorization of Big $-1$ Jacobi Polynomials -/

/-- Equation (3.15) (lines 597–605) in the proof of Lemma 3.3: expanding
$Q_{2N + 1 + 2M}^{(0)}(x; -2N - 1, \beta, c)$ in terms of $\widehat{\beta} = (\beta + 1)/2$. -/
theorem bigMinusOneJacobiEval_alpha_neg_even_m_expansion (N M : ℕ) (β c x : ℂ) :
    bigMinusOneJacobiEval (-2 * (N : ℂ) - 1) β c (2 * N + 1 + 2 * M) x =
      let z := (1 - x ^ 2) / (1 - c ^ 2)
      let βhat := (β + 1) / 2
      let denom := (ascPochhammer ℂ (N + M + 1)).eval ((M : ℂ) + βhat)
      (c + 1) * (1 - c ^ 2) ^ (N + M) / denom *
        ((M : ℂ) * clearedHypergeometric (N + M) ((M : ℂ) + βhat) (-(N : ℂ)) z -
          ((M : ℂ) + βhat) * (1 - x) / (1 + c) *
            clearedHypergeometric (N + M) ((M : ℂ) + 1 + βhat) (-(N : ℂ) + 1) z) := by
  have hidx : 2 * N + 1 + 2 * M = 2 * (N + M) + 1 := by omega
  rw [hidx, bigMinusOneJacobiEval_two_mul_add_one]
  have h1 : (((2 * (N + M) + 1 : ℕ) : ℂ) + (-2 * (N : ℂ) - 1) + β + 1) / 2 =
      (M : ℂ) + (β + 1) / 2 := by push_cast; ring
  have h2 : (-2 * (N : ℂ) - 1 + 1) / 2 + ((N + M : ℕ) : ℂ) = (M : ℂ) := by push_cast; ring
  have h3 : (-2 * (N : ℂ) - 1 + 1) / 2 = -(N : ℂ) := by ring
  have h4 : ((-2 * (N : ℂ) - 1) + β + ((2 * (N + M) + 1 : ℕ) : ℂ) + 1) * (1 - x) /
      (2 * (1 + c)) = ((M : ℂ) + (β + 1) / 2) * (1 - x) / (1 + c) := by
    have hnum : ((-2 * (N : ℂ) - 1) + β + ((2 * (N + M) + 1 : ℕ) : ℂ) + 1) * (1 - x) =
        2 * (((M : ℂ) + (β + 1) / 2) * (1 - x)) := by push_cast; ring
    rw [hnum, mul_div_mul_left _ _ two_ne_zero]
  have h5 : (((2 * (N + M) + 1 : ℕ) : ℂ) + (-2 * (N : ℂ) - 1) + β + 3) / 2 =
      (M : ℂ) + 1 + (β + 1) / 2 := by push_cast; ring
  have h6 : (-2 * (N : ℂ) - 1 + 3) / 2 = -(N : ℂ) + 1 := by ring
  dsimp only
  rw [h1, h2, h3, h4, h5, h6]

/-- Even-$m$ case ($m = 2M$) of Lemma 3.3 Equation (3.13):
$$Q_{2N + 1 + 2M}^{(0)}(x; -2N - 1, \beta, c) =
  (x^2 - 1)^N (x - 1) Q_{2M}^{(0)}(-x; 2N + 1, \beta, -c).$$ -/
theorem bigMinusOneJacobiEval_factor_alpha_neg_even_m (N M : ℕ) (β c x : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hβ : ∀ k ≤ N, (M : ℂ) + (β + 1) / 2 + (k : ℂ) ≠ 0) :
    bigMinusOneJacobiEval (-2 * (N : ℂ) - 1) β c (2 * N + 1 + 2 * M) x =
      (x ^ 2 - 1) ^ N * (x - 1) *
        bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) (2 * M) (-x) := by
  set z := (1 - x ^ 2) / (1 - c ^ 2)
  set βhat := (β + 1) / 2
  set a := (M : ℂ) + βhat
  have hc_sub : 1 - c ^ 2 ≠ 0 := by
    have : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr hc1.symm) (by intro h; apply hcm1; linear_combination h)
  have hc_add : c + 1 ≠ 0 := by intro h; apply hcm1; linear_combination h
  have hc_one_sub : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  have haN1 : (ascPochhammer ℂ (N + 1)).eval a ≠ 0 := by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, hk, hkeq⟩
    apply hβ k (Nat.le_of_lt_succ hk)
    linear_combination hkeq
  have ha_split : a * (ascPochhammer ℂ N).eval (a + 1) = (ascPochhammer ℂ (N + 1)).eval a :=
    (ascPochhammer_eval_succ_left a N).symm
  have hden_split : (ascPochhammer ℂ (N + M + 1)).eval a =
      (ascPochhammer ℂ (N + 1)).eval a * (ascPochhammer ℂ M).eval (a + (N : ℂ) + 1) := by
    have hidx : N + M + 1 = (N + 1) + M := by omega
    rw [hidx, ascPochhammer_eval_add]
    push_cast
    ring_nf
  have hz_pow : (1 - c ^ 2) ^ (N + M) * (-z) ^ N = (1 - c ^ 2) ^ M * (x ^ 2 - 1) ^ N := by
    have h1 : (1 - c ^ 2) * (-z) = x ^ 2 - 1 := by
      dsimp [z]
      field_simp [hc_sub]
      ring
    rw [add_comm N M, pow_add, mul_assoc, ← mul_pow, h1]
  have hF2 : clearedHypergeometric (N + M) (a + 1) (-(N : ℂ) + 1) z =
      (ascPochhammer ℂ N).eval (a + 1) * (-z) ^ N *
        clearedHypergeometric M (a + (N : ℂ) + 1) ((N : ℂ) + 1) z := by
    rw [add_comm N M]
    have h := clearedHypergeometric_shift_neg_nat M N (a + 1) z
    have harg : a + 1 + (N : ℂ) = a + (N : ℂ) + 1 := by ring
    rwa [harg] at h
  have hF1 : (M : ℂ) * clearedHypergeometric (N + M) a (-(N : ℂ)) z =
      if M = 0 then 0
      else
        (M : ℂ) * (ascPochhammer ℂ (N + 1)).eval a * (-z) ^ (N + 1) *
          clearedHypergeometric (M - 1) (a + (N : ℂ) + 1) ((N : ℂ) + 2) z := by
    by_cases hM : M = 0
    · subst hM; simp
    · rw [ite_eq_right hM]
      have hidx : N + M = (M - 1) + (N + 1) := by omega
      have harg_c : (-(N : ℂ)) = -((N + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
      have harg_a : a + ((N + 1 : ℕ) : ℂ) = a + (N : ℂ) + 1 := by push_cast; ring
      have harg_N : ((N + 1 : ℕ) : ℂ) + 1 = (N : ℂ) + 2 := by push_cast; ring
      rw [hidx, harg_c, clearedHypergeometric_shift_neg_nat (M - 1) (N + 1) a z,
        harg_a, harg_N]
      ring
  rw [bigMinusOneJacobiEval_alpha_neg_even_m_expansion,
    bigMinusOneJacobiEval_two_mul]
  dsimp only
  have hrhs_arg : (1 - (-x) ^ 2) / (1 - (-c) ^ 2) = z := by
    dsimp [z]; ring
  have hrhs_b : (((2 * M : ℕ) : ℂ) + (2 * (N : ℂ) + 1) + β + 2) / 2 = a + (N : ℂ) + 1 := by
    dsimp [a, βhat]; push_cast; ring
  have hrhs_c1 : (2 * (N : ℂ) + 1 + 1) / 2 = (N : ℂ) + 1 := by ring
  have hrhs_c2 : (2 * (N : ℂ) + 1 + 3) / 2 = (N : ℂ) + 2 := by ring
  have hrhs_c_sq : (1 - (-c) ^ 2) = 1 - c ^ 2 := by ring
  have ha1_eq : (M : ℂ) + 1 + βhat = a + 1 := by dsimp [a]; ring
  rw [hrhs_arg, hrhs_b, hrhs_c1, hrhs_c2, hrhs_c_sq]
  change (c + 1) * (1 - c ^ 2) ^ (N + M) / (ascPochhammer ℂ (N + M + 1)).eval a *
      ((M : ℂ) * clearedHypergeometric (N + M) a (-(N : ℂ)) z -
        a * (1 - x) / (1 + c) *
          clearedHypergeometric (N + M) ((M : ℂ) + 1 + βhat) (-(N : ℂ) + 1) z) =
    (x ^ 2 - 1) ^ N * (x - 1) *
      ((1 - c ^ 2) ^ M / (ascPochhammer ℂ M).eval (a + (N : ℂ) + 1) *
        (clearedHypergeometric M (a + (N : ℂ) + 1) ((N : ℂ) + 1) z +
          if M = 0 then 0
          else (M : ℂ) * (1 - -x) / (-c + 1) *
            clearedHypergeometric (M - 1) (a + (N : ℂ) + 1) ((N : ℂ) + 2) z))
  rw [ha1_eq, hden_split, hF1, hF2]
  have hterm2_mul :
      a * (1 - x) / (1 + c) *
        ((ascPochhammer ℂ N).eval (a + 1) * (-z) ^ N *
          clearedHypergeometric M (a + (N : ℂ) + 1) ((N : ℂ) + 1) z) =
      (1 - x) / (1 + c) *
        ((ascPochhammer ℂ (N + 1)).eval a * (-z) ^ N *
          clearedHypergeometric M (a + (N : ℂ) + 1) ((N : ℂ) + 1) z) := by
    rw [← ha_split]
    ring
  rw [hterm2_mul]
  by_cases hM : M = 0
  · subst hM
    simp only [↓reduceIte, zero_sub, add_zero, ascPochhammer_zero, eval_one, mul_one,
      clearedHypergeometric_zero_left, pow_zero, div_one]
    have h1c : 1 + c ≠ 0 := by intro h; apply hcm1; linear_combination h
    have hzN : (1 - c ^ 2) ^ N * (-z) ^ N = (x ^ 2 - 1) ^ N := by linear_combination hz_pow
    calc
      (c + 1) * (1 - c ^ 2) ^ N / (ascPochhammer ℂ (N + 1)).eval a *
          -((1 - x) / (1 + c) * ((ascPochhammer ℂ (N + 1)).eval a * (-z) ^ N)) =
        ((1 - c ^ 2) ^ N * (-z) ^ N) * ((c + 1) / (1 + c)) *
          ((ascPochhammer ℂ (N + 1)).eval a / (ascPochhammer ℂ (N + 1)).eval a) *
          (x - 1) := by ring
      _ = (x ^ 2 - 1) ^ N * 1 * 1 * (x - 1) := by
          rw [hzN, div_self haN1, show c + 1 = 1 + c by ring, div_self h1c]
      _ = (x ^ 2 - 1) ^ N * (x - 1) := by ring
  · simp only [hM, ↓reduceIte]
    have hz1 : (-z) ^ (N + 1) = (-z) ^ N * ((x ^ 2 - 1) / (1 - c ^ 2)) := by
      rw [pow_succ]; dsimp [z]; ring
    rw [hz1]
    set D := (ascPochhammer ℂ M).eval (a + (N : ℂ) + 1)
    set T1 := clearedHypergeometric M (a + (N : ℂ) + 1) ((N : ℂ) + 1) z
    set T2 := clearedHypergeometric (M - 1) (a + (N : ℂ) + 1) ((N : ℂ) + 2) z
    have h1c : 1 + c ≠ 0 := by intro h; apply hcm1; linear_combination h
    have hm1c : -c + 1 ≠ 0 := by intro h; apply hc1; linear_combination -h
    have hdiv : (ascPochhammer ℂ (N + 1)).eval a / ((ascPochhammer ℂ (N + 1)).eval a * D) =
        1 / D := by
      field_simp [haN1]
    have hbracket :
        (c + 1) * ((M : ℂ) * ((x ^ 2 - 1) / (1 - c ^ 2)) * T2 - (1 - x) / (1 + c) * T1) =
        (x - 1) * (T1 + (M : ℂ) * (1 - -x) / (-c + 1) * T2) := by
      have h1c2 : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
      rw [h1c2]
      field_simp [h1c, hm1c, hc_one_sub]
      ring
    calc
      (c + 1) * (1 - c ^ 2) ^ (N + M) / ((ascPochhammer ℂ (N + 1)).eval a * D) *
          ((M : ℂ) * (ascPochhammer ℂ (N + 1)).eval a *
              ((-z) ^ N * ((x ^ 2 - 1) / (1 - c ^ 2))) * T2 -
            (1 - x) / (1 + c) * ((ascPochhammer ℂ (N + 1)).eval a * (-z) ^ N * T1))
          = ((1 - c ^ 2) ^ (N + M) * (-z) ^ N) *
              ((ascPochhammer ℂ (N + 1)).eval a / ((ascPochhammer ℂ (N + 1)).eval a * D)) *
              ((c + 1) * ((M : ℂ) * ((x ^ 2 - 1) / (1 - c ^ 2)) * T2 -
                (1 - x) / (1 + c) * T1)) := by ring
      _ = (1 - c ^ 2) ^ M * (x ^ 2 - 1) ^ N * (1 / D) *
            ((x - 1) * (T1 + (M : ℂ) * (1 - -x) / (-c + 1) * T2)) := by
            rw [hz_pow, hdiv, hbracket]
      _ = (x ^ 2 - 1) ^ N * (x - 1) *
            ((1 - c ^ 2) ^ M / D * (T1 + (M : ℂ) * (1 - -x) / (-c + 1) * T2)) := by ring

/-- Odd-$m$ case ($m = 2M + 1$) of Lemma 3.3 Equation (3.13):
$$Q_{2N + 1 + (2M + 1)}^{(0)}(x; -2N - 1, \beta, c) =
  -(x^2 - 1)^N (x - 1) Q_{2M + 1}^{(0)}(-x; 2N + 1, \beta, -c).$$ -/
theorem bigMinusOneJacobiEval_factor_alpha_neg_odd_m (N M : ℕ) (β c x : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hβ : ∀ k < N, (M : ℂ) + 1 + (β + 1) / 2 + (k : ℂ) ≠ 0) :
    bigMinusOneJacobiEval (-2 * (N : ℂ) - 1) β c (2 * N + 1 + (2 * M + 1)) x =
      -(x ^ 2 - 1) ^ N * (x - 1) *
        bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) (2 * M + 1) (-x) := by
  have hidx : 2 * N + 1 + (2 * M + 1) = 2 * (N + M + 1) := by omega
  rw [hidx, bigMinusOneJacobiEval_two_mul, bigMinusOneJacobiEval_two_mul_add_one]
  set z := (1 - x ^ 2) / (1 - c ^ 2)
  set a := (M : ℂ) + 1 + (β + 1) / 2
  have hc_sub : 1 - c ^ 2 ≠ 0 := by
    have : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr hc1.symm) (by intro h; apply hcm1; linear_combination h)
  have hc_add : c + 1 ≠ 0 := by intro h; apply hcm1; linear_combination h
  have h1mc : 1 + -c ≠ 0 := by intro h; apply hc1; linear_combination -h
  have haN : (ascPochhammer ℂ N).eval a ≠ 0 := by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, hk, hkeq⟩
    apply hβ k hk
    linear_combination hkeq
  have hden_split : (ascPochhammer ℂ (N + M + 1)).eval a =
      (ascPochhammer ℂ N).eval a * (ascPochhammer ℂ (M + 1)).eval (a + (N : ℂ)) :=
    ascPochhammer_eval_add a N (M + 1)
  have haN1 : (ascPochhammer ℂ (N + 1)).eval a =
      (ascPochhammer ℂ N).eval a * (a + (N : ℂ)) :=
    ascPochhammer_succ_eval N a
  have hz_pow : (1 - c ^ 2) ^ (N + M + 1) * (-z) ^ N =
      (1 - c ^ 2) ^ (M + 1) * (x ^ 2 - 1) ^ N := by
    have h1 : (1 - c ^ 2) * (-z) = x ^ 2 - 1 := by
      dsimp [z]; field_simp [hc_sub]; ring
    have hadd : N + M + 1 = (M + 1) + N := by omega
    rw [hadd, pow_add, mul_assoc, ← mul_pow, h1]
  have hF1 : clearedHypergeometric (N + M + 1) a (-(N : ℂ)) z =
      (ascPochhammer ℂ (N + 1)).eval a * (-z) ^ (N + 1) *
        clearedHypergeometric M (a + (N : ℂ) + 1) ((N : ℂ) + 2) z := by
    have h1 : N + M + 1 = M + (N + 1) := by omega
    have h2 : (-(N : ℂ)) = -((N + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
    have h3 : a + ((N + 1 : ℕ) : ℂ) = a + (N : ℂ) + 1 := by push_cast; ring
    have h4 : ((N + 1 : ℕ) : ℂ) + 1 = (N : ℂ) + 2 := by push_cast; ring
    rw [h1, h2, clearedHypergeometric_shift_neg_nat M (N + 1) a z, h3, h4]
  have hF2 : clearedHypergeometric (N + M) a (-(N : ℂ) + 1) z =
      (ascPochhammer ℂ N).eval a * (-z) ^ N *
        clearedHypergeometric M (a + (N : ℂ)) ((N : ℂ) + 1) z := by
    rw [add_comm N M]
    exact clearedHypergeometric_shift_neg_nat M N a z
  have hlhs_b : (((2 * (N + M + 1) : ℕ) : ℂ) + (-2 * (N : ℂ) - 1) + β + 2) / 2 = a := by
    dsimp [a]; push_cast; ring
  have hlhs_c1 : (-2 * (N : ℂ) - 1 + 1) / 2 = -(N : ℂ) := by ring
  have hlhs_c2 : (-2 * (N : ℂ) - 1 + 3) / 2 = -(N : ℂ) + 1 := by ring
  have hrhs_arg : (1 - (-x) ^ 2) / (1 - (-c) ^ 2) = z := by dsimp [z]; ring
  have hrhs_b1 : (((2 * M + 1 : ℕ) : ℂ) + (2 * (N : ℂ) + 1) + β + 1) / 2 = a + (N : ℂ) := by
    dsimp [a]; push_cast; ring
  have hrhs_b2 : (((2 * M + 1 : ℕ) : ℂ) + (2 * (N : ℂ) + 1) + β + 3) / 2 = a + (N : ℂ) + 1 := by
    dsimp [a]; push_cast; ring
  have hrhs_b3 : (2 * (N : ℂ) + 1) + β + ((2 * M + 1 : ℕ) : ℂ) + 1 = 2 * (a + (N : ℂ)) := by
    dsimp [a]; push_cast; ring
  have hrhs_c1 : (2 * (N : ℂ) + 1 + 1) / 2 = (N : ℂ) + 1 := by ring
  have hrhs_c2 : (2 * (N : ℂ) + 1 + 3) / 2 = (N : ℂ) + 2 := by ring
  have hrhs_c_sq : (1 - (-c) ^ 2) = 1 - c ^ 2 := by ring
  have hNM1 : ¬(N + M + 1 = 0) := by omega
  have hNM1_sub : N + M + 1 - 1 = N + M := by omega
  dsimp only
  rw [hlhs_b, hlhs_c1, hlhs_c2, hrhs_arg, hrhs_b1, hrhs_b2, hrhs_b3, hrhs_c1, hrhs_c2,
    hrhs_c_sq, ite_eq_right hNM1, hNM1_sub, hden_split, hF1, hF2, haN1]
  have hz1 : (-z) ^ (N + 1) = (-z) ^ N * ((x ^ 2 - 1) / (1 - c ^ 2)) := by
    rw [pow_succ]; dsimp [z]; ring
  rw [hz1]
  set D := (ascPochhammer ℂ (M + 1)).eval (a + (N : ℂ))
  set T1 := clearedHypergeometric M (a + (N : ℂ)) ((N : ℂ) + 1) z
  set T2 := clearedHypergeometric M (a + (N : ℂ) + 1) ((N : ℂ) + 2) z
  have hcast_NM1 : ((N + M + 1 : ℕ) : ℂ) = (N : ℂ) + 1 + (M : ℂ) := by push_cast; ring
  have hdiv : (ascPochhammer ℂ N).eval a / ((ascPochhammer ℂ N).eval a * D) = 1 / D := by
    field_simp [haN]
  rw [hcast_NM1]
  calc
    (1 - c ^ 2) ^ (N + M + 1) / ((ascPochhammer ℂ N).eval a * D) *
        ((ascPochhammer ℂ N).eval a * (a + (N : ℂ)) *
            ((-z) ^ N * ((x ^ 2 - 1) / (1 - c ^ 2))) * T2 +
          ((N : ℂ) + 1 + (M : ℂ)) * (1 - x) / (c + 1) *
            ((ascPochhammer ℂ N).eval a * (-z) ^ N * T1))
        = ((1 - c ^ 2) ^ (N + M + 1) * (-z) ^ N) *
            ((ascPochhammer ℂ N).eval a / ((ascPochhammer ℂ N).eval a * D)) *
            ((a + (N : ℂ)) * ((x ^ 2 - 1) / (1 - c ^ 2)) * T2 +
              ((N : ℂ) + 1 + (M : ℂ)) * (1 - x) / (c + 1) * T1) := by ring
    _ = (1 - c ^ 2) ^ (M + 1) * (x ^ 2 - 1) ^ N * (1 / D) *
          ((a + (N : ℂ)) * ((x ^ 2 - 1) / (1 - c ^ 2)) * T2 +
            ((N : ℂ) + 1 + (M : ℂ)) * (1 - x) / (c + 1) * T1) := by
          rw [hz_pow, hdiv]
    _ = -(x ^ 2 - 1) ^ N * (x - 1) *
          ((-c + 1) * (1 - c ^ 2) ^ M / D *
            (((N : ℂ) + 1 + (M : ℂ)) * T1 -
              2 * (a + (N : ℂ)) * (1 - -x) / (2 * (1 + -c)) * T2)) := by
          rw [pow_succ (1 - c ^ 2) M]
          have h1c2 : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
          field_simp [hc_sub, hc_add, h1mc]
          ring

/-- Lemma 3.3 Equation (3.13): for all $N, m \in \mathbb{N}_0$,
$$Q_{2N + 1 + m}^{(0)}(x; -2N - 1, \beta, c) =
  (-1)^m (x^2 - 1)^N (x - 1) Q_m^{(0)}(-x; 2N + 1, \beta, -c).$$ -/
theorem bigMinusOneJacobiEval_factor_alpha_neg (N m : ℕ) (β c x : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hβ : ∀ k ≤ N, ((m / 2 : ℕ) : ℂ) + (if Even m then 0 else 1) + (β + 1) / 2 + (k : ℂ) ≠ 0) :
    bigMinusOneJacobiEval (-2 * (N : ℂ) - 1) β c (2 * N + 1 + m) x =
      (-1 : ℂ) ^ m * (x ^ 2 - 1) ^ N * (x - 1) *
        bigMinusOneJacobiEval (2 * (N : ℂ) + 1) β (-c) m (-x) := by
  rcases Nat.even_or_odd' m with ⟨M, rfl | rfl⟩
  · have he : Even (2 * M) := even_two_mul M
    have hdiv : (2 * M) / 2 = M := Nat.mul_div_right M zero_lt_two
    have hpow : (-1 : ℂ) ^ (2 * M) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [hpow, one_mul]
    refine bigMinusOneJacobiEval_factor_alpha_neg_even_m N M β c x hc1 hcm1 fun k hk ↦ ?_
    have hk' := hβ k hk
    simpa [he, hdiv] using hk'
  · have ho : ¬Even (2 * M + 1) := Nat.not_even_two_mul_add_one M
    have hdiv : (2 * M + 1) / 2 = M := by omega
    have hpow : (-1 : ℂ) ^ (2 * M + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    rw [hpow, neg_one_mul]
    refine bigMinusOneJacobiEval_factor_alpha_neg_odd_m N M β c x hc1 hcm1 fun k hk ↦ ?_
    have hk' := hβ k (le_of_lt hk)
    simpa [ho, hdiv] using hk'

/-- Polynomial form in `ℂ[X]` of Lemma 3.3 Equation (3.13). -/
theorem bigMinusOneJacobiPoly_factor_alpha_neg (N m : ℕ) (β c : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hβ : ∀ k ≤ N, ((m / 2 : ℕ) : ℂ) + (if Even m then 0 else 1) + (β + 1) / 2 + (k : ℂ) ≠ 0) :
    bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c (2 * N + 1 + m) =
      C ((-1 : ℂ) ^ m) * (X ^ 2 - 1) ^ N * (X - 1) *
        (bigMinusOneJacobiPoly (2 * (N : ℂ) + 1) β (-c) m).comp (-X) := by
  apply Polynomial.funext
  intro x
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_C, eval_comp, eval_neg,
    eval_bigMinusOneJacobiPoly]
  exact bigMinusOneJacobiEval_factor_alpha_neg N m β c x hc1 hcm1 hβ

/-- Lemma 3.3 Equation (3.11), obtained by setting $m = 0$ in
Equation (3.13):
$$Q_{2N + 1}^{(0)}(x; -2N - 1, \beta, c) = (x^2 - 1)^N (x - 1).$$ -/
theorem bigMinusOneJacobiEval_two_mul_add_one_alpha_neg (N : ℕ) (β c x : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hβ : ∀ k ≤ N, (β + 1) / 2 + (k : ℂ) ≠ 0) :
    bigMinusOneJacobiEval (-2 * (N : ℂ) - 1) β c (2 * N + 1) x =
      (x ^ 2 - 1) ^ N * (x - 1) := by
  have h := bigMinusOneJacobiEval_factor_alpha_neg N 0 β c x hc1 hcm1 (by simpa using hβ)
  simpa using h

/-- Polynomial form in `ℂ[X]` of Lemma 3.3 Equation (3.11):
$$Q_{2N + 1}^{(0)}(X; -2N - 1, \beta, c) = (X^2 - 1)^N (X - 1).$$ -/
theorem bigMinusOneJacobiPoly_two_mul_add_one_alpha_neg (N : ℕ) (β c : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hβ : ∀ k ≤ N, (β + 1) / 2 + (k : ℂ) ≠ 0) :
    bigMinusOneJacobiPoly (-2 * (N : ℂ) - 1) β c (2 * N + 1) =
      (X ^ 2 - 1) ^ N * (X - 1) := by
  have h := bigMinusOneJacobiPoly_factor_alpha_neg N 0 β c hc1 hcm1 (by simpa using hβ)
  simpa using h

/-- Even-$m$ case ($m = 2M$) of Lemma 3.3 Equation (3.14):
$$Q_{2N + 1 + 2M}^{(0)}(x; \alpha, -2N - 1, c) =
  (x^2 - c^2)^N (x + c) Q_{2M}^{(0)}(x; \alpha, 2N + 1, -c).$$ -/
theorem bigMinusOneJacobiEval_factor_beta_neg_even_m (N M : ℕ) (α c x : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hα : ∀ k ≤ N, (α + 1) / 2 + (M : ℂ) + (k : ℂ) ≠ 0) :
    bigMinusOneJacobiEval α (-2 * (N : ℂ) - 1) c (2 * N + 1 + 2 * M) x =
      (x ^ 2 - c ^ 2) ^ N * (x + c) *
        bigMinusOneJacobiEval α (2 * (N : ℂ) + 1) (-c) (2 * M) x := by
  have hidx : 2 * N + 1 + 2 * M = 2 * (N + M) + 1 := by omega
  rw [hidx, bigMinusOneJacobiEval_two_mul_add_one, bigMinusOneJacobiEval_two_mul]
  set z := (1 - x ^ 2) / (1 - c ^ 2)
  set d := (α + 1) / 2
  set b := d + (M : ℂ)
  have hc_sub : 1 - c ^ 2 ≠ 0 := by
    have : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr hc1.symm) (by intro h; apply hcm1; linear_combination h)
  have hc_add : 1 + c ≠ 0 := by intro h; apply hcm1; linear_combination h
  have hbN1 : (ascPochhammer ℂ (N + 1)).eval b ≠ 0 := by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, hk, hkeq⟩
    apply hα k (Nat.le_of_lt_succ hk)
    dsimp [b, d] at hkeq
    linear_combination hkeq
  have hden_split : (ascPochhammer ℂ (N + M + 1)).eval b =
      (ascPochhammer ℂ (N + 1)).eval b * (ascPochhammer ℂ M).eval (b + (N : ℂ) + 1) := by
    have h1 : N + M + 1 = (N + 1) + M := by omega
    rw [h1, ascPochhammer_eval_add]
    push_cast
    ring_nf
  have hb1 : (b + (N : ℂ)) * (ascPochhammer ℂ N).eval b = (ascPochhammer ℂ (N + 1)).eval b := by
    rw [ascPochhammer_succ_eval, mul_comm]
  have hb2 : b * (ascPochhammer ℂ N).eval (b + 1) = (ascPochhammer ℂ (N + 1)).eval b :=
    (ascPochhammer_eval_succ_left b N).symm
  have hz_pow : (1 - c ^ 2) ^ (N + M) * (1 - z) ^ N = (1 - c ^ 2) ^ M * (x ^ 2 - c ^ 2) ^ N := by
    have h1 : (1 - c ^ 2) * (1 - z) = x ^ 2 - c ^ 2 := by
      dsimp [z]; field_simp [hc_sub]; ring
    rw [add_comm N M, pow_add, mul_assoc, ← mul_pow, h1]
  have hF1 : clearedHypergeometric (N + M) b d z =
      (ascPochhammer ℂ N).eval b * (1 - z) ^ N *
        clearedHypergeometric M (b + (N : ℂ)) d z :=
    clearedHypergeometric_add_eq_mul_one_sub_pow N M d z
  have hF2 : clearedHypergeometric (N + M) (b + 1) (d + 1) z =
      (ascPochhammer ℂ N).eval (b + 1) * (1 - z) ^ N *
        clearedHypergeometric M (b + (N : ℂ) + 1) (d + 1) z := by
    have h := clearedHypergeometric_add_eq_mul_one_sub_pow N M (d + 1) z
    have ha1 : d + 1 + (M : ℂ) = b + 1 := by dsimp [b]; ring
    have ha2 : b + 1 + (N : ℂ) = b + (N : ℂ) + 1 := by ring
    rw [ha1, ha2] at h
    exact h
  have hlhs_b1 : (((2 * (N + M) + 1 : ℕ) : ℂ) + α + (-2 * (N : ℂ) - 1) + 1) / 2 = b := by
    dsimp [b, d]; push_cast; ring
  have hlhs_b2 : (((2 * (N + M) + 1 : ℕ) : ℂ) + α + (-2 * (N : ℂ) - 1) + 3) / 2 = b + 1 := by
    dsimp [b, d]; push_cast; ring
  have hlhs_b3 : α + (-2 * (N : ℂ) - 1) + ((2 * (N + M) + 1 : ℕ) : ℂ) + 1 = 2 * b := by
    dsimp [b, d]; push_cast; ring
  have hlhs_c1 : (α + 1) / 2 + ((N + M : ℕ) : ℂ) = b + (N : ℂ) := by
    dsimp [b, d]; push_cast; ring
  have hlhs_c2 : (α + 3) / 2 = d + 1 := by dsimp [d]; ring
  have hrhs_arg : (1 - x ^ 2) / (1 - (-c) ^ 2) = z := by dsimp [z]; ring
  have hrhs_b : (((2 * M : ℕ) : ℂ) + α + (2 * (N : ℂ) + 1) + 2) / 2 = b + (N : ℂ) + 1 := by
    dsimp [b, d]; push_cast; ring
  have hrhs_c_sq : (1 - (-c) ^ 2) = 1 - c ^ 2 := by ring
  dsimp only
  rw [hlhs_b1, hlhs_b2, hlhs_b3, hlhs_c1, hlhs_c2, hrhs_arg, hrhs_b, hrhs_c_sq]
  change (c + 1) * (1 - c ^ 2) ^ (N + M) / (ascPochhammer ℂ (N + M + 1)).eval b *
      ((b + (N : ℂ)) * clearedHypergeometric (N + M) b d z -
        2 * b * (1 - x) / (2 * (1 + c)) * clearedHypergeometric (N + M) (b + 1) (d + 1) z) =
    (x ^ 2 - c ^ 2) ^ N * (x + c) *
      ((1 - c ^ 2) ^ M / (ascPochhammer ℂ M).eval (b + (N : ℂ) + 1) *
        (clearedHypergeometric M (b + (N : ℂ) + 1) d z +
          if M = 0 then 0
          else (M : ℂ) * (1 - x) / (-c + 1) *
            clearedHypergeometric (M - 1) (b + (N : ℂ) + 1) (d + 1) z))
  rw [hden_split, hF1, hF2]
  have hbracket :
      (c + 1) * (clearedHypergeometric M (b + (N : ℂ)) d z -
        (1 - x) / (1 + c) * clearedHypergeometric M (b + (N : ℂ) + 1) (d + 1) z) =
      (x + c) * (clearedHypergeometric M (b + (N : ℂ) + 1) d z +
        if M = 0 then 0
        else (M : ℂ) * (1 - x) / (-c + 1) *
          clearedHypergeometric (M - 1) (b + (N : ℂ) + 1) (d + 1) z) := by
    rcases M with _ | K
    · simp only [↓reduceIte, add_zero, clearedHypergeometric_zero_left]
      field_simp [hc_add]
      ring
    · have hK : ¬(K + 1 = 0) := Nat.succ_ne_zero K
      rw [ite_eq_right hK, Nat.add_sub_cancel]
      have hr1 := clearedHypergeometric_contiguous_r1 K (b + (N : ℂ)) d z
      have hr3 := clearedHypergeometric_contiguous_r3 K (b + (N : ℂ) + 1) d z
      have hcast : ((K + 1 : ℕ) : ℂ) = (K : ℂ) + 1 := by push_cast; ring
      rw [hcast, ← hr1]
      have hr3' : clearedHypergeometric (K + 1) (b + (N : ℂ) + 1) (d + 1) z =
          clearedHypergeometric (K + 1) (b + (N : ℂ) + 1) d z +
            ((K : ℂ) + 1) * clearedHypergeometric K (b + (N : ℂ) + 1) (d + 1) z := by
        linear_combination hr3
      rw [hr3']
      dsimp [z]
      have h1c2 : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
      have hm1c : -c + 1 ≠ 0 := by intro h; apply hc1; linear_combination -h
      field_simp [hc_sub, hc_add, hm1c]
      ring
  set D := (ascPochhammer ℂ M).eval (b + (N : ℂ) + 1)
  set F_a := clearedHypergeometric M (b + (N : ℂ)) d z
  set F_b := clearedHypergeometric M (b + (N : ℂ) + 1) (d + 1) z
  calc
    (c + 1) * (1 - c ^ 2) ^ (N + M) / ((ascPochhammer ℂ (N + 1)).eval b * D) *
        ((b + (N : ℂ)) * ((ascPochhammer ℂ N).eval b * (1 - z) ^ N * F_a) -
          2 * b * (1 - x) / (2 * (1 + c)) *
            ((ascPochhammer ℂ N).eval (b + 1) * (1 - z) ^ N * F_b))
        = ((1 - c ^ 2) ^ (N + M) * (1 - z) ^ N) /
            ((ascPochhammer ℂ (N + 1)).eval b * D) *
            ((c + 1) * (((b + (N : ℂ)) * (ascPochhammer ℂ N).eval b) * F_a -
              (1 - x) / (1 + c) * (b * (ascPochhammer ℂ N).eval (b + 1)) * F_b)) := by
          field_simp [hc_add]
    _ = (1 - c ^ 2) ^ M * (x ^ 2 - c ^ 2) ^ N *
          ((ascPochhammer ℂ (N + 1)).eval b / ((ascPochhammer ℂ (N + 1)).eval b * D)) *
          ((c + 1) * (F_a - (1 - x) / (1 + c) * F_b)) := by
          rw [hz_pow, hb1, hb2]
          ring
    _ = (1 - c ^ 2) ^ M * (x ^ 2 - c ^ 2) ^ N * (1 / D) *
          ((c + 1) * (F_a - (1 - x) / (1 + c) * F_b)) := by
          congr 2
          field_simp [hbN1]
    _ = _ := by
          rw [hbracket]
          ring

/-- Odd-$m$ case ($m = 2M + 1$) of Lemma 3.3 Equation (3.14):
$$Q_{2N + 1 + (2M + 1)}^{(0)}(x; \alpha, -2N - 1, c) =
  (x^2 - c^2)^N (x + c) Q_{2M + 1}^{(0)}(x; \alpha, 2N + 1, -c).$$ -/
theorem bigMinusOneJacobiEval_factor_beta_neg_odd_m (N M : ℕ) (α c x : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hα : ∀ k < N, (α + 1) / 2 + (M : ℂ) + 1 + (k : ℂ) ≠ 0) :
    bigMinusOneJacobiEval α (-2 * (N : ℂ) - 1) c (2 * N + 1 + (2 * M + 1)) x =
      (x ^ 2 - c ^ 2) ^ N * (x + c) *
        bigMinusOneJacobiEval α (2 * (N : ℂ) + 1) (-c) (2 * M + 1) x := by
  have hidx : 2 * N + 1 + (2 * M + 1) = 2 * (N + M + 1) := by omega
  rw [hidx, bigMinusOneJacobiEval_two_mul, bigMinusOneJacobiEval_two_mul_add_one]
  set z := (1 - x ^ 2) / (1 - c ^ 2)
  set d := (α + 1) / 2
  set b := d + (M : ℂ) + 1
  have hc_sub : 1 - c ^ 2 ≠ 0 := by
    have : 1 - c ^ 2 = (1 - c) * (1 + c) := by ring
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr hc1.symm) (by intro h; apply hcm1; linear_combination h)
  have hc_add : c + 1 ≠ 0 := by intro h; apply hcm1; linear_combination h
  have h1mc : 1 + -c ≠ 0 := by intro h; apply hc1; linear_combination -h
  have hbN : (ascPochhammer ℂ N).eval b ≠ 0 := by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, hk, hkeq⟩
    apply hα k hk
    dsimp [b, d] at hkeq
    linear_combination hkeq
  have hden_split : (ascPochhammer ℂ (N + M + 1)).eval b =
      (ascPochhammer ℂ N).eval b * (ascPochhammer ℂ (M + 1)).eval (b + (N : ℂ)) :=
    ascPochhammer_eval_add b N (M + 1)
  have hz_pow : (1 - c ^ 2) ^ (N + M + 1) * (1 - z) ^ N =
      (1 - c ^ 2) ^ (M + 1) * (x ^ 2 - c ^ 2) ^ N := by
    have h1 : (1 - c ^ 2) * (1 - z) = x ^ 2 - c ^ 2 := by
      dsimp [z]; field_simp [hc_sub]; ring
    have hadd : N + M + 1 = (M + 1) + N := by omega
    rw [hadd, pow_add, mul_assoc, ← mul_pow, h1]
  have hF1 : clearedHypergeometric (N + M + 1) b d z =
      (ascPochhammer ℂ N).eval b * (1 - z) ^ N *
        clearedHypergeometric (M + 1) (b + (N : ℂ)) d z := by
    have h := clearedHypergeometric_add_eq_mul_one_sub_pow N (M + 1) d z
    have ha1 : d + ((M + 1 : ℕ) : ℂ) = b := by dsimp [b]; push_cast; ring
    rwa [ha1] at h
  have hF2 : clearedHypergeometric (N + M) b (d + 1) z =
      (ascPochhammer ℂ N).eval b * (1 - z) ^ N *
        clearedHypergeometric M (b + (N : ℂ)) (d + 1) z := by
    have h := clearedHypergeometric_add_eq_mul_one_sub_pow N M (d + 1) z
    have ha1 : d + 1 + (M : ℂ) = b := by dsimp [b]; ring
    rwa [ha1] at h
  have hlhs_b : (((2 * (N + M + 1) : ℕ) : ℂ) + α + (-2 * (N : ℂ) - 1) + 2) / 2 = b := by
    dsimp [b, d]; push_cast; ring
  have hlhs_c2 : (α + 3) / 2 = d + 1 := by dsimp [d]; ring
  have hrhs_arg : (1 - x ^ 2) / (1 - (-c) ^ 2) = z := by dsimp [z]; ring
  have hrhs_b1 : (((2 * M + 1 : ℕ) : ℂ) + α + (2 * (N : ℂ) + 1) + 1) / 2 = b + (N : ℂ) := by
    dsimp [b, d]; push_cast; ring
  have hrhs_b2 : (((2 * M + 1 : ℕ) : ℂ) + α + (2 * (N : ℂ) + 1) + 3) / 2 = b + (N : ℂ) + 1 := by
    dsimp [b, d]; push_cast; ring
  have hrhs_b3 : α + (2 * (N : ℂ) + 1) + ((2 * M + 1 : ℕ) : ℂ) + 1 = 2 * (b + (N : ℂ)) := by
    dsimp [b, d]; push_cast; ring
  have hrhs_c_sq : (1 - (-c) ^ 2) = 1 - c ^ 2 := by ring
  have hNM1 : ¬(N + M + 1 = 0) := by omega
  have hNM1_sub : N + M + 1 - 1 = N + M := by omega
  dsimp only
  rw [hlhs_b, hlhs_c2, hrhs_arg, hrhs_b1, hrhs_b2, hrhs_b3, hrhs_c_sq,
    ite_eq_right hNM1, hNM1_sub]
  change (1 - c ^ 2) ^ (N + M + 1) / (ascPochhammer ℂ (N + M + 1)).eval b *
      (clearedHypergeometric (N + M + 1) b d z +
        ((N + M + 1 : ℕ) : ℂ) * (1 - x) / (c + 1) *
          clearedHypergeometric (N + M) b (d + 1) z) =
    (x ^ 2 - c ^ 2) ^ N * (x + c) *
      ((-c + 1) * (1 - c ^ 2) ^ M / (ascPochhammer ℂ (M + 1)).eval (b + (N : ℂ)) *
        ((d + (M : ℂ)) * clearedHypergeometric M (b + (N : ℂ)) d z -
          2 * (b + (N : ℂ)) * (1 - x) / (2 * (1 + -c)) *
            clearedHypergeometric M (b + (N : ℂ) + 1) (d + 1) z))
  rw [hden_split, hF1, hF2]
  have hr4 := clearedHypergeometric_contiguous_r4 M (b + (N : ℂ)) d z
  have hr5 := clearedHypergeometric_contiguous_r5 M (b + (N : ℂ)) d z
  have hbd : b + (N : ℂ) - d = ((N + M + 1 : ℕ) : ℂ) := by
    dsimp [b]; push_cast; ring
  rw [hbd] at hr4
  have hbracket :
      (1 - c ^ 2) * (clearedHypergeometric (M + 1) (b + (N : ℂ)) d z +
        ((N + M + 1 : ℕ) : ℂ) * (1 - x) / (c + 1) *
          clearedHypergeometric M (b + (N : ℂ)) (d + 1) z) =
      (x + c) * (-c + 1) *
        ((d + (M : ℂ)) * clearedHypergeometric M (b + (N : ℂ)) d z -
          2 * (b + (N : ℂ)) * (1 - x) / (2 * (1 + -c)) *
            clearedHypergeometric M (b + (N : ℂ) + 1) (d + 1) z) := by
    have hr4' : ((N + M + 1 : ℕ) : ℂ) * clearedHypergeometric M (b + (N : ℂ)) (d + 1) z =
        (b + (N : ℂ)) * clearedHypergeometric M (b + (N : ℂ) + 1) (d + 1) z -
          (d + (M : ℂ)) * clearedHypergeometric M (b + (N : ℂ)) d z := by
      linear_combination -hr4
    rw [hr5, show ((N + M + 1 : ℕ) : ℂ) * (1 - x) / (c + 1) *
        clearedHypergeometric M (b + (N : ℂ)) (d + 1) z =
        (1 - x) / (c + 1) * (((N + M + 1 : ℕ) : ℂ) *
          clearedHypergeometric M (b + (N : ℂ)) (d + 1) z) by ring, hr4']
    dsimp [z]
    field_simp [hc_sub, hc_add, h1mc]
    ring
  set D := (ascPochhammer ℂ (M + 1)).eval (b + (N : ℂ))
  set F_a := clearedHypergeometric (M + 1) (b + (N : ℂ)) d z
  set F_b := clearedHypergeometric M (b + (N : ℂ)) (d + 1) z
  calc
    (1 - c ^ 2) ^ (N + M + 1) / ((ascPochhammer ℂ N).eval b * D) *
        ((ascPochhammer ℂ N).eval b * (1 - z) ^ N * F_a +
          ((N + M + 1 : ℕ) : ℂ) * (1 - x) / (c + 1) *
            ((ascPochhammer ℂ N).eval b * (1 - z) ^ N * F_b))
        = ((1 - c ^ 2) ^ (N + M + 1) * (1 - z) ^ N) *
            ((ascPochhammer ℂ N).eval b / ((ascPochhammer ℂ N).eval b * D)) *
            (F_a + ((N + M + 1 : ℕ) : ℂ) * (1 - x) / (c + 1) * F_b) := by ring
    _ = (1 - c ^ 2) ^ M * (x ^ 2 - c ^ 2) ^ N * (1 / D) *
          ((1 - c ^ 2) * (F_a + ((N + M + 1 : ℕ) : ℂ) * (1 - x) / (c + 1) * F_b)) := by
          rw [hz_pow, pow_succ (1 - c ^ 2) M]
          have hdiv : (ascPochhammer ℂ N).eval b / ((ascPochhammer ℂ N).eval b * D) = 1 / D := by
            field_simp [hbN]
          rw [hdiv]
          ring
    _ = _ := by
          rw [hbracket]
          ring

/-- Lemma 3.3 Equation (3.14): for all $N, m \in \mathbb{N}_0$,
$$Q_{2N + 1 + m}^{(0)}(x; \alpha, -2N - 1, c) =
  (x^2 - c^2)^N (x + c) Q_m^{(0)}(x; \alpha, 2N + 1, -c).$$ -/
theorem bigMinusOneJacobiEval_factor_beta_neg (N m : ℕ) (α c x : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hα : ∀ k ≤ N, (α + 1) / 2 + ((m / 2 : ℕ) : ℂ) + (if Even m then 0 else 1) + (k : ℂ) ≠ 0) :
    bigMinusOneJacobiEval α (-2 * (N : ℂ) - 1) c (2 * N + 1 + m) x =
      (x ^ 2 - c ^ 2) ^ N * (x + c) *
        bigMinusOneJacobiEval α (2 * (N : ℂ) + 1) (-c) m x := by
  rcases Nat.even_or_odd' m with ⟨M, rfl | rfl⟩
  · have he : Even (2 * M) := even_two_mul M
    have hdiv : (2 * M) / 2 = M := Nat.mul_div_right M zero_lt_two
    refine bigMinusOneJacobiEval_factor_beta_neg_even_m N M α c x hc1 hcm1 fun k hk ↦ ?_
    have hk' := hα k hk
    simpa [he, hdiv] using hk'
  · have ho : ¬Even (2 * M + 1) := Nat.not_even_two_mul_add_one M
    have hdiv : (2 * M + 1) / 2 = M := by omega
    refine bigMinusOneJacobiEval_factor_beta_neg_odd_m N M α c x hc1 hcm1 fun k hk ↦ ?_
    have hk' := hα k (le_of_lt hk)
    simpa [ho, hdiv] using hk'

/-- Polynomial form in `ℂ[X]` of Lemma 3.3 Equation (3.14). -/
theorem bigMinusOneJacobiPoly_factor_beta_neg (N m : ℕ) (α c : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hα : ∀ k ≤ N, (α + 1) / 2 + ((m / 2 : ℕ) : ℂ) + (if Even m then 0 else 1) + (k : ℂ) ≠ 0) :
    bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c (2 * N + 1 + m) =
      (X ^ 2 - C c ^ 2) ^ N * (X + C c) *
        bigMinusOneJacobiPoly α (2 * (N : ℂ) + 1) (-c) m := by
  apply Polynomial.funext
  intro x
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_C, eval_bigMinusOneJacobiPoly]
  exact bigMinusOneJacobiEval_factor_beta_neg N m α c x hc1 hcm1 hα

/-- Lemma 3.3 Equation (3.12), obtained by setting $m = 0$ in
Equation (3.14):
$$Q_{2N + 1}^{(0)}(x; \alpha, -2N - 1, c) = (x^2 - c^2)^N (x + c).$$ -/
theorem bigMinusOneJacobiEval_two_mul_add_one_beta_neg (N : ℕ) (α c x : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hα : ∀ k ≤ N, (α + 1) / 2 + (k : ℂ) ≠ 0) :
    bigMinusOneJacobiEval α (-2 * (N : ℂ) - 1) c (2 * N + 1) x =
      (x ^ 2 - c ^ 2) ^ N * (x + c) := by
  have h := bigMinusOneJacobiEval_factor_beta_neg N 0 α c x hc1 hcm1 (by simpa using hα)
  simpa using h

/-- Polynomial form in `ℂ[X]` of Lemma 3.3 Equation (3.12):
$$Q_{2N + 1}^{(0)}(X; \alpha, -2N - 1, c) = (X^2 - c^2)^N (X + c).$$ -/
theorem bigMinusOneJacobiPoly_two_mul_add_one_beta_neg (N : ℕ) (α c : ℂ)
    (hc1 : c ≠ 1) (hcm1 : c ≠ -1)
    (hα : ∀ k ≤ N, (α + 1) / 2 + (k : ℂ) ≠ 0) :
    bigMinusOneJacobiPoly α (-2 * (N : ℂ) - 1) c (2 * N + 1) =
      (X ^ 2 - C c ^ 2) ^ N * (X + C c) := by
  have h := bigMinusOneJacobiPoly_factor_beta_neg N 0 α c hc1 hcm1 (by simpa using hα)
  simpa using h

/-! ### Errata Counterexample for Equation (3.2) -/

/-- Errata counterexample for Equation (3.2) (`\label{eq:kappan}`, line 427): using the verbatim
odd Pochhammer subscript $(n - 1)/2$ in `bigMinusOneJacobiKappaPaper` instead of $(n + 1)/2$ gives
for $n = 1, \alpha = 1, \beta = 1, c = 0$ the polynomial $2X - 1$ (whose leading coefficient is
$2 \ne 1$, hence not monic), whereas `bigMinusOneJacobiPoly 1 1 0 1 = X - 1 / 2` is monic. -/
theorem bigMinusOneJacobiKappaPaper_not_monic_counterexample :
    bigMinusOneJacobiKappaPaper 1 1 0 1 = 1 ∧
      bigMinusOneJacobiKappa 1 1 0 1 = (1 / 2 : ℂ) ∧
      ¬(C (bigMinusOneJacobiKappaPaper 1 1 0 1) *
        (1 - C ((1 + 1 + (1 : ℂ) + 1) / ((1 + 0) * (1 + 1))) * (1 - X))).Monic ∧
      (bigMinusOneJacobiPoly 1 1 0 1).Monic := by
  have hk_paper : bigMinusOneJacobiKappaPaper 1 1 0 1 = 1 := by
    simp [bigMinusOneJacobiKappaPaper_def]
  have hk_fixed : bigMinusOneJacobiKappa 1 1 0 1 = (1 / 2 : ℂ) := by
    simp [bigMinusOneJacobiKappa_def]
    norm_num
  refine ⟨hk_paper, hk_fixed, ?_, ?_⟩
  · rw [hk_paper]
    intro hmon
    have hpoly : C (1 : ℂ) *
        (1 - C ((1 + 1 + (1 : ℂ) + 1) / ((1 + 0) * (1 + 1))) * (1 - X)) =
        C 2 * X - C 1 := by
      apply Polynomial.funext
      intro x
      simp
      ring
    rw [hpoly] at hmon
    have hcoeff : (C (2 : ℂ) * X - C 1).coeff 1 = 2 := by
      simp [coeff_one]
    have hdeg : (C (2 : ℂ) * X - C 1).natDegree = 1 := by
      compute_degree!
    have hlead : (C (2 : ℂ) * X - C 1).leadingCoeff = 1 := hmon
    rw [leadingCoeff, hdeg, hcoeff] at hlead
    norm_num at hlead
  · have hQ1 : bigMinusOneJacobiPoly 1 1 0 1 = X - C (1 / 2 : ℂ) := by
      apply Polynomial.funext
      intro x
      rw [eval_bigMinusOneJacobiPoly, bigMinusOneJacobiEval_def]
      simp [clearedHypergeometric_def, clearedHypergeometricCoeff_def]
      ring
    rw [hQ1]
    exact monic_X_sub_C (1 / 2 : ℂ)

end Papers.arxiv_2308_13583
