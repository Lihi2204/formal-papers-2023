module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Boutiche, Mohamed Mechacha, and
Mourad Rahmani, "Recurrences for values of the Hurwitz type poly-Bernoulli numbers and
polynomials", arXiv:2310.02762 (v1, 2023-10-04), https://arxiv.org/abs/2310.02762v1.
Original paper copyright (c) 2023 Mohamed Amine Boutiche, Mohamed Mechacha, and Mourad Rahmani,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or licensor is
implied. See README.md. -/

public import Papers.arxiv_2310_02762.MHurwitzNumbers
public import Papers.arxiv_2310_02762.MStirlingNumbers

import Papers.arxiv_2310_02762.NegativeIndices
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The $m$-Hurwitz-Type Poly-Bernoulli Polynomials

This module formalizes Section 5 of Mohamed Amine Boutiche, Mohamed Mechacha, and Mourad Rahmani,
*Recurrences for values of the Hurwitz type poly-Bernoulli numbers and polynomials*
(`arXiv:2310.02762v1`). Building on the polynomial carrier $\mathbb{B}_{n,m}^{(k)}(X; a)$ and its
evaluation $\mathbb{B}_{n,m}^{(k)}(x; a)$ defined in `Papers.arxiv-2310.02762.MHurwitzNumbers`, it
develops:

1. Formal and complex analytic exponential generating series of $\mathbb{B}_{n,m}^{(k)}(x; a)$,
   including both the Cauchy-product factorization and the Rodrigues-type differential-operator
   formula.
2. The explicit representation of $\mathbb{B}_{n,m}^{(k)}(X; a)$ and $\mathbb{B}_{n,m}^{(k)}(x; a)$
   in terms of Carlitz's weighted Stirling polynomials and numbers $\mathcal{S}_n^i(x + m)$.
3. The Appell derivative identity, the three-term recurrence relation and initial condition for
   $\mathbb{B}_{n,m}^{(k)}(X; a)$ and $\mathbb{B}_{n,m}^{(k)}(x; a)$, and concrete rational and
   complex counterexamples documenting the two statement discrepancies in the printed recurrence.
4. The alternating binomial-transform identities for $\mathcal{R}_{i+1}^{l+1}(m)$ and
   $S(i + 1, l + 1)$ in terms of weighted $m$-Stirling numbers $\mathcal{R}_n^{l+1}(-x; m)$ and
   Carlitz's weighted Stirling numbers $\mathcal{S}_n^l(1 - x)$.
5. Explicit finite-sum formulas for $\mathbb{B}_{n,m}^{(-k)}(x; a)$ at nonpositive integer upper
   indices, concrete counterexamples showing why the upper summation limit is $\min(n + m, k)$ for
   $m \ge 1$ while $\min(n, k)$ holds at $m = 0$, the Cenkci–Young specialization at $m = 0$ and
   $a = 1$, and an evaluation check at non-integer parameter $a = 1 / 2$.

## Main declarations

- `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEvalSeries_eq_mul`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEvalSeries_eq`,
  `Papers.arxiv_2310_02762.hasSum_mHurwitzPolyBernoulliEval_div_factorial`,
  `Papers.arxiv_2310_02762.hasSum_mHurwitzPolyBernoulliEval_div_factorial_eq_mul`: formal and
  complex analytic
  exponential generating series of $\mathbb{B}_{n,m}^{(k)}(x; a)$.
- `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliPoly_eq_sum_weightedStirlingSecond`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_eq_sum_weightedStirlingSecond`: explicit
  expansion via
  Carlitz's weighted Stirling polynomials and numbers $\mathcal{S}_n^i(x + m)$.
- `Papers.arxiv_2310_02762.derivative_mHurwitzPolyBernoulliPoly`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliPoly_zero_index`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliPoly_succ_left`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_succ_left`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_recx_sign_discrepancy`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_recx_sign_discrepancy_complex`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_zero_m_init_discrepancy`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_zero_m_init_discrepancy_complex`: Appell
  derivative,
  repaired three-term recurrence and $n = 0$ initial condition, and concrete discrepancy witnesses
  over $\mathbb{Q}$ and $\mathbb{C}$.
- `Papers.arxiv_2310_02762.sum_neg_one_pow_choose_mStirlingSecond_mul_pow`,
  `Papers.arxiv_2310_02762.sum_neg_one_pow_choose_stirlingSecond_mul_pow`: alternating binomial
  transforms of
  $\mathcal{R}_{i+1}^{l+1}(m)$ and $S(i + 1, l + 1)$.
- `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_eq_sum_range`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_eq_sum`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_zero_m_eq_sum`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_min_discrepancy`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_min_discrepancy_complex`:
  negative-index
  explicit formula summed up to $\min(n + m, k)$ (or $k$), $m = 0$ specialization to $\min(n, k)$,
  and concrete counterexamples over $\mathbb{Q}$ and $\mathbb{C}$.
- `Papers.arxiv_2310_02762.hurwitzPolyBernoulliPoly_neg_natCast_eq_sum`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulliEval_neg_natCast_eq_sum`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulliPoly_neg_natCast_one_eq_sum`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulliEval_neg_natCast_one_eq_sum`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_zero_m_one_eq_sum`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_two_one_one_two_half`: Cenkci–Young
  negative-index
  poly-Bernoulli polynomial formulas and non-integer parameter evaluation at $a = 1 / 2$.

## Source correspondence

Corresponds to `main.tex` (Section 5, `lines 772–982`; the carrier
`\label{SSD}` on `lines 774–782` is defined in `Papers.arxiv-2310.02762.MHurwitzNumbers`):

- Generating function display (`lines 783–793`):
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEvalSeries_eq_mul`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEvalSeries_eq`,
  `Papers.arxiv_2310_02762.hasSum_mHurwitzPolyBernoulliEval_div_factorial`,
  `Papers.arxiv_2310_02762.hasSum_mHurwitzPolyBernoulliEval_div_factorial_eq_mul`.
- Theorem 5.1 (`lines 797–835`):
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliPoly_eq_sum_weightedStirlingSecond`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_eq_sum_weightedStirlingSecond`.
- Theorem 5.2 (`\label{Recx}`, `lines 837–891`):
  `Papers.arxiv_2310_02762.derivative_mHurwitzPolyBernoulliPoly`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliPoly_zero_index`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliPoly_succ_left`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_succ_left`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_recx_sign_discrepancy`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_recx_sign_discrepancy_complex`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_zero_m_init_discrepancy`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_zero_m_init_discrepancy_complex`.
- Lemma 5.3 (`\label{Lemm}`, `lines 895–931`):
  `Papers.arxiv_2310_02762.sum_neg_one_pow_choose_mStirlingSecond_mul_pow`,
  `Papers.arxiv_2310_02762.sum_neg_one_pow_choose_stirlingSecond_mul_pow`.
- Theorem 5.4 (`\label{Dual}`, `lines 933–966`):
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_eq_sum_range`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_eq_sum`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_zero_m_eq_sum`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_min_discrepancy`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_min_discrepancy_complex`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_two_one_one_two_half`.
- Corollary 5.5 (`\label{last}`, `lines 967–980`; where Equation `(5.3)` writes
  $\mathbb{B}_n^{(-k)}(x)$ for $\mathbb{B}_{n,0}^{(-k)}(x; 1) = \mathcal{HB}_n^{(-k)}(x; 1)$ and
  $\mathcal{S}(k + 1, l + 1)$ for $S(k + 1, l + 1)$):
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulliPoly_neg_natCast_eq_sum`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulliEval_neg_natCast_eq_sum`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulliPoly_neg_natCast_one_eq_sum`,
  `Papers.arxiv_2310_02762.hurwitzPolyBernoulliEval_neg_natCast_one_eq_sum`,
  `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_zero_m_one_eq_sum`.

## Formalization Notes

1. **Linear term and initial-value subscript in Theorem 5.2 (`\label{Recx}`, `lines 840–850`)**:
   - Equation `(5.2)` prints $+\,(x - m)\,\mathbb{B}_{n,m}^{(k)}(x; a)$ instead of
     $-\,(x + m)\,\mathbb{B}_{n,m}^{(k)}(x; a)$. Because definition `(5.1)`
     includes the alternating factor $(-1)^{n - i} x^{n - i}$, differentiating with respect to $x$
     gives $\frac{\mathrm{d}}{\mathrm{d}x}\mathbb{B}_{n,m}^{(k)}(x; a) =
     -n\,\mathbb{B}_{n-1,m}^{(k)}(x; a)$
     (`Papers.arxiv_2310_02762.derivative_mHurwitzPolyBernoulliPoly`),
     whereas simplifying `line 871` to `line 884` treated the left-hand side as
     $+\,n x\,\mathbb{B}_{n-1,m}^{(k)}(x; a)$. Dividing by $n$ yields
     $\mathbb{B}_{n+1,m}^{(k)}(x; a) = \frac{(m + 1)(m + a)^k}{(m + a + 1)^k}
     \mathbb{B}_{n,m+1}^{(k)}(x; a) - (x + m)\,\mathbb{B}_{n,m}^{(k)}(x; a)$
     (`Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_succ_left` and
     `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliPoly_succ_left`). At $(k, n, m, x, a) = (1, 0,
     1, 1, 1)$,
     $\mathbb{B}_{1,1}^{(1)}(1; 1) = -2 / 3$ whereas the literal `(5.2)` right-hand side evaluates
     to $4 / 3$ (`Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_recx_sign_discrepancy` and
     `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_recx_sign_discrepancy_complex`).
   - `Line 849` writes the initial condition of the recurrence in $n$ as
     $\mathbb{B}_{n,0}^{(k)}(x; a) = 1 / a^k$ rather than $\mathbb{B}_{0,m}^{(k)}(x; a) = 1 / a^k$
     (proved in `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_zero_index` and
     `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliPoly_zero_index`; compare `line 198` and `line
     760`). Indeed,
     $\mathbb{B}_{n,0}^{(k)}(x; a) = \mathcal{HB}_n^{(k)}(x; a)$ (`line 122`), and at
     $(k, n, x, a) = (1, 1, 1, 1)$ one has $\mathbb{B}_{1,0}^{(1)}(1; 1) = -1 / 2 \ne 1 / 1^1$
     (`Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_zero_m_init_discrepancy` and
     `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_zero_m_init_discrepancy_complex`).
2. **Upper summation bound in Theorem 5.4 (`\label{Dual}`, `lines 936–940`)**:
   Propagating the $\min(n, k)$ bound from Theorem 4.1 (`line 956`), Theorem 5.4 writes the upper
   summation limit as $\min(n, k)$. Because $\mathcal{R}_{n+1}^{l+1}(-x; m) +
   x\,\mathcal{R}_n^{l+1}(-x; m) = \sum_{i=0}^{n} (-1)^{n-i}\binom{n}{i}
   \mathcal{R}_{i+1}^{l+1}(m)\,x^{n-i}$ vanishes in general only for $l > n + m$, the sharp upper
   summation limit is $\min(n + m, k)$
   (`Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_eq_sum`),
   reducing to $\min(n, k)$ at $m = 0$
   (`Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_zero_m_eq_sum`). At
   $(n, m, k, x, a) = (1, 1, 2, 1, 1)$, $\mathbb{B}_{1,1}^{(-2)}(1; 1) = 5 / 2$ whereas truncating
   at $\min(1, 2) = 1$ gives $3 / 2$
   (`Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_min_discrepancy` and
   `Papers.arxiv_2310_02762.mHurwitzPolyBernoulliEval_neg_natCast_min_discrepancy_complex`).
-/

@[expose] public section

open Finset
open scoped Polynomial PowerSeries

namespace Papers.arxiv_2310_02762

/-! ### Exponential generating series of $m$-Hurwitz-type poly-Bernoulli polynomials -/

section GeneratingSeries

private lemma rescale_neg_exp_mul_mk_div_factorial {K : Type*} [Field K] [CharZero K]
    (b : ℕ → K) (x : K) :
    PowerSeries.rescale (-x) (PowerSeries.exp K) *
        (PowerSeries.mk fun n ↦ b n / (n.factorial : K)) =
      PowerSeries.mk fun n ↦
        (∑ i ∈ Finset.range (n + 1),
          (-1 : K) ^ (n - i) * (n.choose i : K) * b i * x ^ (n - i)) / (n.factorial : K) := by
  rw [mul_comm]
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (n.choose i : K) * (i.factorial : K) * ((n - i).factorial : K) =
      (n.factorial : K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hfi : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hfni : ((n - i).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - i).factorial_ne_zero
  have hfn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one,
    map_natCast, show (-x) ^ (n - i) = (-1 : K) ^ (n - i) * x ^ (n - i) by
      rw [neg_eq_neg_one_mul, mul_pow]]
  field_simp [hfi, hfni, hfn]
  rw [← hch]; ring

/-- Formal Cauchy-product generating series identity
$e^{-x X} \sum_{n=0}^{\infty} \mathbb{B}_{n,m}^{(k)}(a) \frac{X^n}{n!} =
\sum_{n=0}^{\infty} \mathbb{B}_{n,m}^{(k)}(x; a) \frac{X^n}{n!}$ in $K\llbracket X \rrbracket$
over any characteristic-zero field `K`. -/
theorem mHurwitzPolyBernoulliEvalSeries_eq_mul {K : Type*} [Field K] [CharZero K]
    (k : ℤ) (m : ℕ) (x a : K) :
    PowerSeries.rescale (-x) (PowerSeries.exp K) *
        (PowerSeries.mk fun n ↦ mHurwitzPolyBernoulli k n m a / (n.factorial : K)) =
      PowerSeries.mk fun n ↦ mHurwitzPolyBernoulliEval k n m x a / (n.factorial : K) := by
  rw [rescale_neg_exp_mul_mk_div_factorial]
  congr 1; ext n; rw [mHurwitzPolyBernoulliEval_def]

/-- Formal Rodrigues-type exponential generating series identity
$\frac{1}{m!} e^{-(m + x) X} (1 + \frac{m}{a})^k (e^X \frac{\mathrm{d}}{\mathrm{d}X})^m
[(1 - e^{-X})^m \Phi(1 - e^{-X}, k, m + a)] =
\sum_{n=0}^{\infty} \mathbb{B}_{n,m}^{(k)}(x; a) \frac{X^n}{n!}$ in $K\llbracket X \rrbracket$
over any characteristic-zero field `K` when $a \notin \{0, -1, -2, \dots\}$. -/
theorem mHurwitzPolyBernoulliEvalSeries_eq {K : Type*} [Field K] [CharZero K]
    (k : ℤ) (m : ℕ) (x : K) {a : K} (ha : ∀ j : ℕ, (j : K) + a ≠ 0) :
    (1 / (m.factorial : K)) •
        (PowerSeries.rescale (-((m : K) + x)) (PowerSeries.exp K) *
          PowerSeries.C ((1 + (m : K) / a) ^ k) *
          ((PowerSeries.expMulDerivOp K)^[m]
            ((1 - PowerSeries.rescale (-1 : K) (PowerSeries.exp K)) ^ m *
              (PowerSeries.hurwitzLerchSeries K k ((m : K) + a)).subst
                (1 - PowerSeries.rescale (-1 : K) (PowerSeries.exp K))))) =
      PowerSeries.mk fun n ↦ mHurwitzPolyBernoulliEval k n m x a / (n.factorial : K) := by
  have hexp : PowerSeries.rescale (-((m : K) + x)) (PowerSeries.exp K) =
      PowerSeries.rescale (-x) (PowerSeries.exp K) *
        PowerSeries.rescale (-(m : K)) (PowerSeries.exp K) := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add]
    congr 2; ring
  rw [hexp, mul_assoc (PowerSeries.rescale (-x) (PowerSeries.exp K)),
    mul_assoc (PowerSeries.rescale (-x) (PowerSeries.exp K)),
    ← mul_smul_comm, mHurwitzPolyBernoulliSeries_eq k m ha,
    mHurwitzPolyBernoulliEvalSeries_eq_mul]

private lemma hasFPowerSeriesOnBall_exp_mul_local (c : ℂ) :
    HasFPowerSeriesOnBall (fun w : ℂ ↦ Complex.exp (c * w))
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n ↦ PowerSeries.coeff n (PowerSeries.rescale c (PowerSeries.exp ℂ))))
      0 (ENNReal.ofReal (Real.log 2)) where
  r_le := ENNReal.le_of_forall_pos_nnreal_lt fun r _ _ ↦ by
    refine FormalMultilinearSeries.le_radius_of_summable_norm _
      ((Real.summable_pow_div_factorial (‖c‖ * (r : ℝ))).congr fun n ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      map_div₀, map_one, map_natCast, norm_mul, norm_div, norm_one, norm_pow,
      Complex.norm_natCast, mul_pow]; ring
  r_pos := ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)
  hasSum := fun {y} _ ↦ by
    rw [zero_add]
    have hexp : HasSum (fun n : ℕ ↦ (c * y) ^ n / (n.factorial : ℂ)) (Complex.exp (c * y)) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp (c * y)
    refine hexp.congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, mul_pow]; ring

private lemma taylorSeries_exp_mul_zero (c : ℂ) :
    TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp (c * w)) 0 =
      PowerSeries.rescale c (PowerSeries.exp ℂ) :=
  ((hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries
    (Real.log_pos one_lt_two)).mp (hasFPowerSeriesOnBall_exp_mul_local c)).2

/-- Complex analytic Rodrigues-type exponential generating series: for $k \in \mathbb{Z}$,
$m \in \mathbb{N}$, $a \notin \{0, -1, -2, \dots\}$, $x \in \mathbb{C}$, and $\|z\| < \log 2$,
$\sum_{n=0}^{\infty} \mathbb{B}_{n,m}^{(k)}(x; a) \frac{z^n}{n!} =
\frac{1}{m!} e^{-(m + x) z} (1 + \frac{m}{a})^k (e^z \frac{\mathrm{d}}{\mathrm{d}z})^m
[(1 - e^{-z})^m \Phi(1 - e^{-z}, k, m + a)]$. -/
theorem hasSum_mHurwitzPolyBernoulliEval_div_factorial (k : ℤ) (m : ℕ) {a : ℂ}
    (ha : ∀ j : ℕ, (j : ℂ) + a ≠ 0) (x : ℂ) {z : ℂ} (hz : ‖z‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦ mHurwitzPolyBernoulliEval k n m x a * z ^ n / (n.factorial : ℂ))
      ((1 / (m.factorial : ℂ)) * Complex.exp (-((m : ℂ) + x) * z) * (1 + (m : ℂ) / a) ^ k *
        (((fun f w ↦ Complex.exp w * deriv f w)^[m])
          (fun w ↦ (1 - Complex.exp (-w)) ^ m *
            hurwitzLerchZeta (1 - Complex.exp (-w)) (k : ℂ) ((m : ℂ) + a)) z)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hball : Metric.ball (0 : ℂ) (Real.log 2) ∈ nhds (0 : ℂ) := Metric.ball_mem_nhds 0 hlog2
  have hma : ∀ n : ℕ, (n : ℂ) + ((m : ℂ) + a) ≠ 0 := fun n ↦ by
    simpa [Nat.cast_add, add_assoc] using ha (n + m)
  obtain ⟨hd_hlz, ht_hlz⟩ :=
    (hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hlog2).mp
      (hasFPowerSeriesOnBall_hurwitzLerchZeta_one_sub_exp_neg k hma)
  let uFn : ℂ → ℂ := fun w ↦ 1 - Complex.exp (-w)
  have hd_u : Differentiable ℂ uFn :=
    (differentiable_const 1).sub (Complex.differentiable_exp.comp differentiable_neg)
  have ht_u : TauCeti.taylorSeries uFn 0 =
      1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) := by
    have hrew : uFn = (fun _ : ℂ ↦ (1 : ℂ)) +
        (fun _ : ℂ ↦ (-1 : ℂ)) * (fun w : ℂ ↦ Complex.exp (-1 * w)) := by
      ext w; simp [uFn, sub_eq_add_neg]
    have han_neg : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (-1 * w)) 0 :=
      (Complex.differentiable_exp.comp ((differentiable_const (-1)).mul differentiable_id))
        |>.analyticAt 0
    rw [hrew, TauCeti.taylorSeries_add analyticAt_const (analyticAt_const.mul han_neg),
      TauCeti.taylorSeries_mul analyticAt_const han_neg, TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_const, taylorSeries_exp_mul_zero (-1 : ℂ), map_one, map_neg, map_one]
    ring
  have hf_inner : HasFPowerSeriesOnBall
      (fun w ↦ (1 - Complex.exp (-w)) ^ m *
        hurwitzLerchZeta (1 - Complex.exp (-w)) (k : ℂ) ((m : ℂ) + a))
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ PowerSeries.coeff n
        ((1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) ^ m *
          (PowerSeries.hurwitzLerchSeries ℂ k ((m : ℂ) + a)).subst
            (1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)))))
      0 (ENNReal.ofReal (Real.log 2)) := by
    rw [hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hlog2]
    refine ⟨(hd_u.pow m).differentiableOn.mul hd_hlz, ?_⟩
    change TauCeti.taylorSeries ((uFn ^ m) * _) 0 = _
    rw [TauCeti.taylorSeries_mul ((hd_u.analyticAt 0).pow m) (hd_hlz.analyticAt hball),
      TauCeti.taylorSeries_pow (hd_u.analyticAt 0) m, ht_u, ht_hlz]
  obtain ⟨hd_iter, ht_iter⟩ :=
    (hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hlog2).mp
      (hasFPowerSeriesOnBall_iterate_exp_mul_deriv hlog2 hf_inner m)
  let preFn : ℂ → ℂ := fun w ↦
    ((1 / (m.factorial : ℂ)) * (1 + (m : ℂ) / a) ^ k) * Complex.exp (-((m : ℂ) + x) * w)
  have hd_exp : Differentiable ℂ (fun w : ℂ ↦ Complex.exp (-((m : ℂ) + x) * w)) :=
    Complex.differentiable_exp.comp
      ((differentiable_const (-((m : ℂ) + x))).mul differentiable_id)
  have hd_pre : Differentiable ℂ preFn := (differentiable_const _).mul hd_exp
  have hf_full : HasFPowerSeriesOnBall
      (fun w ↦ preFn w *
        (((fun f u ↦ Complex.exp u * deriv f u)^[m])
          (fun u ↦ (1 - Complex.exp (-u)) ^ m *
            hurwitzLerchZeta (1 - Complex.exp (-u)) (k : ℂ) ((m : ℂ) + a)) w))
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦
        mHurwitzPolyBernoulliEval k n m x a / (n.factorial : ℂ)))
      0 (ENNReal.ofReal (Real.log 2)) := by
    have hEqP : PowerSeries.C ((1 / (m.factorial : ℂ)) * (1 + (m : ℂ) / a) ^ k) *
          PowerSeries.rescale (-((m : ℂ) + x)) (PowerSeries.exp ℂ) *
          ((PowerSeries.expMulDerivOp ℂ)^[m]
            ((1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)) ^ m *
              (PowerSeries.hurwitzLerchSeries ℂ k ((m : ℂ) + a)).subst
                (1 - PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ)))) =
        PowerSeries.mk fun n ↦ mHurwitzPolyBernoulliEval k n m x a / (n.factorial : ℂ) := by
      rw [← mHurwitzPolyBernoulliEvalSeries_eq k m x ha, PowerSeries.smul_eq_C_mul, map_mul]
      ring
    have hcoeff : (fun n ↦ mHurwitzPolyBernoulliEval k n m x a / (n.factorial : ℂ)) =
        fun n ↦ PowerSeries.coeff n
          (PowerSeries.mk fun j ↦ mHurwitzPolyBernoulliEval k j m x a / (j.factorial : ℂ)) := by
      ext n; rw [PowerSeries.coeff_mk]
    rw [hcoeff, hasFPowerSeriesOnBall_ofScalars_iff_differentiableOn_and_taylorSeries hlog2]
    refine ⟨hd_pre.differentiableOn.mul hd_iter, ?_⟩
    rw [← hEqP]
    change TauCeti.taylorSeries (preFn * _) 0 = _
    have hpre_ts : TauCeti.taylorSeries preFn 0 =
        PowerSeries.C ((1 / (m.factorial : ℂ)) * (1 + (m : ℂ) / a) ^ k) *
          PowerSeries.rescale (-((m : ℂ) + x)) (PowerSeries.exp ℂ) := by
      have hpre_eq : preFn =
          (fun _ : ℂ ↦ (1 / (m.factorial : ℂ)) * (1 + (m : ℂ) / a) ^ k) *
            (fun w : ℂ ↦ Complex.exp (-((m : ℂ) + x) * w)) := rfl
      rw [hpre_eq, TauCeti.taylorSeries_mul analyticAt_const (hd_exp.analyticAt 0),
        TauCeti.taylorSeries_const, taylorSeries_exp_mul_zero]
    rw [TauCeti.taylorSeries_mul (hd_pre.analyticAt 0) (hd_iter.analyticAt hball), hpre_ts,
      ht_iter]
  have hz_eball : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal (Real.log 2)) := by
    rwa [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right]
  have hsum := hf_full.hasSum hz_eball
  rw [zero_add] at hsum
  refine (hsum.congr_fun fun n ↦ ?_).trans_eq ?_
  · rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_mul_eq_mul_div]
  · dsimp only [preFn]; ac_rfl

/-- Complex analytic Cauchy-product generating series: for $k \in \mathbb{Z}$, $m \in \mathbb{N}$,
$a \notin \{0, -1, -2, \dots\}$, $x \in \mathbb{C}$, and $\|z\| < \log 2$,
$\sum_{n=0}^{\infty} \mathbb{B}_{n,m}^{(k)}(x; a) \frac{z^n}{n!} =
e^{-x z} \sum_{n=0}^{\infty} \mathbb{B}_{n,m}^{(k)}(a) \frac{z^n}{n!}$. -/
theorem hasSum_mHurwitzPolyBernoulliEval_div_factorial_eq_mul (k : ℤ) (m : ℕ) {a : ℂ}
    (ha : ∀ j : ℕ, (j : ℂ) + a ≠ 0) (x : ℂ) {z : ℂ} (hz : ‖z‖ < Real.log 2) :
    HasSum (fun n : ℕ ↦ mHurwitzPolyBernoulliEval k n m x a * z ^ n / (n.factorial : ℂ))
      (Complex.exp (-x * z) *
        ∑' n : ℕ, mHurwitzPolyBernoulli k n m a * z ^ n / (n.factorial : ℂ)) := by
  refine (hasSum_mHurwitzPolyBernoulliEval_div_factorial k m ha x hz).trans_eq ?_
  rw [(hasSum_mHurwitzPolyBernoulli_div_factorial k m ha hz).tsum_eq]
  have hexp : Complex.exp (-((m : ℂ) + x) * z) =
      Complex.exp (-x * z) * Complex.exp (-(m : ℂ) * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; ac_rfl

end GeneratingSeries

/-! ### Explicit formula via Carlitz's weighted Stirling numbers -/

section WeightedStirlingFormula

private lemma weightedStirlingSecond_comp_eq_eval {R : Type*} [CommSemiring R]
    (n i : ℕ) (p : R[X]) :
    (Polynomial.weightedStirlingSecond R n i).comp p = weightedStirlingSecond n i p := by
  rw [Polynomial.weightedStirlingSecond_def, weightedStirlingSecond_def, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Nat.cast_mul, map_mul, map_natCast, map_natCast, mul_assoc]

/-- Polynomial representation
$\mathbb{B}_{n,m}^{(k)}(X; a) = \frac{(m + a)^k}{m!\, a^k} \sum_{i=0}^{n}
\frac{(-1)^{n - i} (i + m)!}{(i + m + a)^k} \mathcal{S}_n^i(X + m)$ in $K[X]$ over any field
`K`. -/
theorem mHurwitzPolyBernoulliPoly_eq_sum_weightedStirlingSecond {K : Type*} [Field K]
    (k : ℤ) (n m : ℕ) (a : K) :
    mHurwitzPolyBernoulliPoly k n m a =
      Polynomial.C (((m : K) + a) ^ k / ((m.factorial : K) * a ^ k)) *
        ∑ i ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : K) ^ (n - i) * ((i + m).factorial : K) / ((i + m : K) + a) ^ k) *
            (Polynomial.weightedStirlingSecond K n i).comp
              (Polynomial.X + Polynomial.C (m : K)) := by
  symm
  have hexpand : ∀ i ∈ Finset.range (n + 1),
      (Polynomial.weightedStirlingSecond K n i).comp (Polynomial.X + Polynomial.C (m : K)) =
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C ((n.choose j : K) * (Nat.rStirlingSecond m (j + m) (i + m) : K)) *
            Polynomial.X ^ (n - j) := fun i _ ↦ by
    rw [weightedStirlingSecond_comp_eq_eval, add_comm Polynomial.X (Polynomial.C (m : K)),
      Polynomial.C_eq_natCast, weightedStirlingSecond_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [weightedStirlingSecond_natCast_eq_rStirlingSecond, ← Polynomial.C_eq_natCast,
      ← Polynomial.C_eq_natCast, ← map_mul]
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hexpand i hi, Finset.mul_sum]]
  rw [Finset.sum_comm, Finset.mul_sum, mHurwitzPolyBernoulliPoly_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have htrunc : (∑ i ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : K) ^ (n - i) * ((i + m).factorial : K) / ((i + m : K) + a) ^ k) *
          (Polynomial.C ((n.choose j : K) * (Nat.rStirlingSecond m (j + m) (i + m) : K)) *
            Polynomial.X ^ (n - j))) =
      ∑ i ∈ Finset.range (j + 1),
        Polynomial.C ((-1 : K) ^ (n - i) * ((i + m).factorial : K) / ((i + m : K) + a) ^ k) *
          (Polynomial.C ((n.choose j : K) * (Nat.rStirlingSecond m (j + m) (i + m) : K)) *
            Polynomial.X ^ (n - j)) :=
    (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hjn)) fun i _ hij ↦ by
      have hlt : j + m < i + m := by simp only [Finset.mem_range, not_lt] at hij; omega
      simp [Nat.rStirlingSecond_eq_zero_of_lt hlt]).symm
  rw [htrunc, mHurwitzPolyBernoulli_def, Finset.mul_sum, ← mul_assoc, Finset.mul_sum,
    map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (-1 : K) ^ (n - i) = (-1 : K) ^ (n - j) * (-1 : K) ^ (j - i) := by
    rw [← pow_add, show n - i = (n - j) + (j - i) by omega]
  rw [hpow, ← mul_assoc (Polynomial.C _) (Polynomial.C _) (Polynomial.X ^ (n - j)),
    ← map_mul, ← mul_assoc (Polynomial.C _) (Polynomial.C _) (Polynomial.X ^ (n - j)), ← map_mul]
  congr 2; ring

/-- Explicit weighted-Stirling formula
$$\mathbb{B}_{n,m}^{(k)}(x; a) = \frac{(m + a)^k}{m!\, a^k} \sum_{i=0}^{n}
\frac{(-1)^{n - i} (i + m)!}{(i + m + a)^k}\, \mathcal{S}_n^i(x + m)$$
over any field `K`. -/
theorem mHurwitzPolyBernoulliEval_eq_sum_weightedStirlingSecond {K : Type*} [Field K]
    (k : ℤ) (n m : ℕ) (x a : K) :
    mHurwitzPolyBernoulliEval k n m x a =
      (((m : K) + a) ^ k / ((m.factorial : K) * a ^ k)) *
        ∑ i ∈ Finset.range (n + 1),
          ((-1 : K) ^ (n - i) * ((i + m).factorial : K) / ((i + m : K) + a) ^ k) *
            weightedStirlingSecond n i (x + (m : K)) := by
  have h := congrArg (Polynomial.eval x)
    (mHurwitzPolyBernoulliPoly_eq_sum_weightedStirlingSecond k n m a)
  simpa only [eval_mHurwitzPolyBernoulliPoly, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_weightedStirlingSecond] using h

end WeightedStirlingFormula

/-! ### Appell derivative, three-term recurrence, and source discrepancy witnesses -/

section RecurrenceAndDerivative

/-- Appell derivative identity
$\frac{\mathrm{d}}{\mathrm{d}X} \mathbb{B}_{n+1,m}^{(k)}(X; a) =
-(n + 1)\, \mathbb{B}_{n,m}^{(k)}(X; a)$ in $K[X]$ over any field `K`. -/
theorem derivative_mHurwitzPolyBernoulliPoly {K : Type*} [Field K]
    (k : ℤ) (n m : ℕ) (a : K) :
    Polynomial.derivative (mHurwitzPolyBernoulliPoly k (n + 1) m a) =
      -(((n + 1 : ℕ) : K) • mHurwitzPolyBernoulliPoly k n m a) := by
  rw [mHurwitzPolyBernoulliPoly_def k (n + 1) m a, mHurwitzPolyBernoulliPoly_def k n m a,
    Finset.sum_range_succ _ (n + 1)]
  simp only [Nat.sub_self, pow_zero, mul_one]
  rw [map_add, Polynomial.derivative_C, add_zero, map_sum, Polynomial.smul_eq_C_mul,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have habs_nat : (n + 1).choose i * (n - i + 1) = (n + 1) * n.choose i := by
    rw [← Nat.choose_symm (by omega : i ≤ n + 1), ← Nat.choose_symm hin,
      show n + 1 - i = n - i + 1 by omega]
    exact (Nat.add_one_mul_choose_eq n (n - i)).symm
  have habs : ((n + 1).choose i : K) * ((n - i + 1 : ℕ) : K) =
      ((n + 1 : ℕ) : K) * (n.choose i : K) := by
    simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := K)) habs_nat
  rw [show n + 1 - i = (n - i) + 1 by omega, Polynomial.derivative_C_mul_X_pow,
    Nat.add_sub_cancel, ← mul_assoc (Polynomial.C _) (Polynomial.C _) _, ← map_mul,
    ← neg_mul, ← map_neg, pow_succ (-1 : K)]
  congr 2
  calc
    (-1 : K) ^ (n - i) * -1 * ((n + 1).choose i : K) * mHurwitzPolyBernoulli k i m a *
          ((n - i + 1 : ℕ) : K)
        = -((((n + 1).choose i : K) * ((n - i + 1 : ℕ) : K)) *
            ((-1 : K) ^ (n - i) * mHurwitzPolyBernoulli k i m a)) := by ring
    _ = -(((n + 1 : ℕ) : K) * ((-1 : K) ^ (n - i) * (n.choose i : K) *
          mHurwitzPolyBernoulli k i m a)) := by rw [habs]; ring

/-- At order $n = 0$ with $m + a \ne 0$ over a characteristic-zero field `K`,
$\mathbb{B}_{0,m}^{(k)}(X; a) = 1 / a^k$. -/
theorem mHurwitzPolyBernoulliPoly_zero_index {K : Type*} [Field K] [CharZero K]
    (k : ℤ) (m : ℕ) {a : K} (hma : (m : K) + a ≠ 0) :
    mHurwitzPolyBernoulliPoly k 0 m a = Polynomial.C (1 / a ^ k) := by
  simp [mHurwitzPolyBernoulliPoly_def, mHurwitzPolyBernoulli_zero_left k m hma]

/-- Three-term polynomial recurrence relation
$$\mathbb{B}_{n+1,m}^{(k)}(X; a) = \frac{(m + 1)(m + a)^k}{(m + a + 1)^k}
\mathbb{B}_{n,m+1}^{(k)}(X; a) - (X + m)\, \mathbb{B}_{n,m}^{(k)}(X; a)$$
in $K[X]$ over any characteristic-zero field `K` when $a \notin \{0, -1, -2, \dots\}$. -/
theorem mHurwitzPolyBernoulliPoly_succ_left {K : Type*} [Field K] [CharZero K]
    (k : ℤ) (n m : ℕ) {a : K} (ha : ∀ j : ℕ, (j : K) + a ≠ 0) :
    mHurwitzPolyBernoulliPoly k (n + 1) m a =
      Polynomial.C ((m + 1 : K) * ((m : K) + a) ^ k / ((m : K) + a + 1) ^ k) *
        mHurwitzPolyBernoulliPoly k n (m + 1) a -
      (Polynomial.X + Polynomial.C (m : K)) * mHurwitzPolyBernoulliPoly k n m a := by
  set c : K := (m + 1 : K) * ((m : K) + a) ^ k / ((m : K) + a + 1) ^ k
  rw [mHurwitzPolyBernoulliPoly_def k (n + 1) m a, Finset.sum_range_succ' _ (n + 1)]
  have hpascal : (∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : K) ^ (n + 1 - (j + 1)) * ((n + 1).choose (j + 1) : K) *
          mHurwitzPolyBernoulli k (j + 1) m a) * Polynomial.X ^ (n + 1 - (j + 1))) =
      (∑ j ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : K) ^ (n - j) * (n.choose (j + 1) : K) *
            mHurwitzPolyBernoulli k (j + 1) m a) * Polynomial.X ^ (n - j)) +
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : K) ^ (n - j) * (n.choose j : K) *
            mHurwitzPolyBernoulli k (j + 1) m a) * Polynomial.X ^ (n - j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ n j, Nat.cast_add,
      show (-1 : K) ^ (n - j) * ((n.choose j : K) + (n.choose (j + 1) : K)) *
          mHurwitzPolyBernoulli k (j + 1) m a =
        (-1 : K) ^ (n - j) * (n.choose (j + 1) : K) * mHurwitzPolyBernoulli k (j + 1) m a +
          (-1 : K) ^ (n - j) * (n.choose j : K) * mHurwitzPolyBernoulli k (j + 1) m a by ring,
      map_add, add_mul]
  have hXpart : (∑ j ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : K) ^ (n - j) * (n.choose (j + 1) : K) *
            mHurwitzPolyBernoulli k (j + 1) m a) * Polynomial.X ^ (n - j)) +
        Polynomial.C ((-1 : K) ^ (n + 1 - 0) * ((n + 1).choose 0 : K) *
          mHurwitzPolyBernoulli k 0 m a) * Polynomial.X ^ (n + 1 - 0) =
      -(Polynomial.X * mHurwitzPolyBernoulliPoly k n m a) := by
    rw [Finset.sum_range_succ _ n, Nat.choose_succ_self n, Nat.cast_zero, mul_zero, zero_mul,
      map_zero, zero_mul, add_zero, mHurwitzPolyBernoulliPoly_def k n m a,
      Finset.mul_sum, Finset.sum_range_succ' _ n, neg_add]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj
      rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ (-1 : K), pow_succ Polynomial.X]
      simp only [mul_neg, mul_one, neg_mul, map_neg]; ring
    · simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_succ (-1 : K),
        pow_succ Polynomial.X, mul_neg, neg_mul, map_neg]
      ring
  have hrecpart : (∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : K) ^ (n - j) * (n.choose j : K) *
          mHurwitzPolyBernoulli k (j + 1) m a) * Polynomial.X ^ (n - j)) =
      Polynomial.C c * mHurwitzPolyBernoulliPoly k n (m + 1) a -
        Polynomial.C (m : K) * mHurwitzPolyBernoulliPoly k n m a := by
    rw [mHurwitzPolyBernoulliPoly_def k n (m + 1) a, mHurwitzPolyBernoulliPoly_def k n m a,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mHurwitzPolyBernoulli_succ_left k j m ha,
      ← mul_assoc (Polynomial.C c), ← map_mul, ← mul_assoc (Polynomial.C (m : K)), ← map_mul,
      ← sub_mul, ← map_sub]
    congr 2; dsimp only [c]; ring
  rw [hpascal, add_right_comm, hXpart, hrecpart]
  ring

/-- Three-term recurrence relation
$$\mathbb{B}_{n+1,m}^{(k)}(x; a) = \frac{(m + 1)(m + a)^k}{(m + a + 1)^k}
\mathbb{B}_{n,m+1}^{(k)}(x; a) - (x + m)\, \mathbb{B}_{n,m}^{(k)}(x; a)$$
over any characteristic-zero field `K` when $a \notin \{0, -1, -2, \dots\}$. -/
theorem mHurwitzPolyBernoulliEval_succ_left {K : Type*} [Field K] [CharZero K]
    (k : ℤ) (n m : ℕ) (x : K) {a : K} (ha : ∀ j : ℕ, (j : K) + a ≠ 0) :
    mHurwitzPolyBernoulliEval k (n + 1) m x a =
      ((m + 1 : K) * ((m : K) + a) ^ k / ((m : K) + a + 1) ^ k) *
        mHurwitzPolyBernoulliEval k n (m + 1) x a -
      (x + (m : K)) * mHurwitzPolyBernoulliEval k n m x a := by
  have h := congrArg (Polynomial.eval x) (mHurwitzPolyBernoulliPoly_succ_left k n m ha)
  simpa only [eval_mHurwitzPolyBernoulliPoly, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X] using h

/-- Concrete counterexample over $\mathbb{Q}$ at $(k, n, m, x, a) = (1, 0, 1, 1, 1)$ satisfying
$j + 1 \ne 0$ for all $j \in \mathbb{N}$: $\mathbb{B}_{1,1}^{(1)}(1; 1) = -2 / 3$, whereas
replacing $-(x + m)$ by $+(x - m)$ in the three-term recurrence yields $4 / 3 \ne -2 / 3$. -/
theorem mHurwitzPolyBernoulliEval_recx_sign_discrepancy :
    (∀ j : ℕ, (j : ℚ) + (1 : ℚ) ≠ 0) ∧
    mHurwitzPolyBernoulliEval 1 1 1 (1 : ℚ) (1 : ℚ) = -2 / 3 ∧
    (((1 : ℚ) + 1) * ((1 : ℚ) + 1) ^ (1 : ℤ) / ((1 : ℚ) + 1 + 1) ^ (1 : ℤ)) *
        mHurwitzPolyBernoulliEval 1 0 2 (1 : ℚ) (1 : ℚ) +
      ((1 : ℚ) - (1 : ℚ)) * mHurwitzPolyBernoulliEval 1 0 1 (1 : ℚ) (1 : ℚ) = 4 / 3 ∧
    mHurwitzPolyBernoulliEval 1 1 1 (1 : ℚ) (1 : ℚ) ≠
      (((1 : ℚ) + 1) * ((1 : ℚ) + 1) ^ (1 : ℤ) / ((1 : ℚ) + 1 + 1) ^ (1 : ℤ)) *
          mHurwitzPolyBernoulliEval 1 0 2 (1 : ℚ) (1 : ℚ) +
        ((1 : ℚ) - (1 : ℚ)) * mHurwitzPolyBernoulliEval 1 0 1 (1 : ℚ) (1 : ℚ) := by
  have ha : ∀ j : ℕ, (j : ℚ) + (1 : ℚ) ≠ 0 := fun j ↦ by exact_mod_cast Nat.succ_ne_zero j
  have h02 : mHurwitzPolyBernoulliEval 1 0 2 (1 : ℚ) (1 : ℚ) = 1 := by
    simpa using mHurwitzPolyBernoulliEval_zero_index 1 2 (1 : ℚ) (ha 2)
  have h01 : mHurwitzPolyBernoulliEval 1 0 1 (1 : ℚ) (1 : ℚ) = 1 := by
    simpa using mHurwitzPolyBernoulliEval_zero_index 1 1 (1 : ℚ) (ha 1)
  have hlhs : mHurwitzPolyBernoulliEval 1 1 1 (1 : ℚ) (1 : ℚ) = -2 / 3 := by
    have h := mHurwitzPolyBernoulliEval_succ_left 1 0 1 (1 : ℚ) ha
    rw [h02, h01] at h
    linear_combination h
  have hrhs : (((1 : ℚ) + 1) * ((1 : ℚ) + 1) ^ (1 : ℤ) / ((1 : ℚ) + 1 + 1) ^ (1 : ℤ)) *
        mHurwitzPolyBernoulliEval 1 0 2 (1 : ℚ) (1 : ℚ) +
      ((1 : ℚ) - (1 : ℚ)) * mHurwitzPolyBernoulliEval 1 0 1 (1 : ℚ) (1 : ℚ) = 4 / 3 := by
    rw [h02, h01]; norm_num
  refine ⟨ha, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

/-- Concrete counterexample over $\mathbb{C}$ at $(k, n, m, x, a) = (1, 0, 1, 1, 1)$ satisfying
$j + 1 \ne 0$ for all $j \in \mathbb{N}$: $\mathbb{B}_{1,1}^{(1)}(1; 1) = -2 / 3$, whereas
replacing $-(x + m)$ by $+(x - m)$ in the three-term recurrence yields $4 / 3 \ne -2 / 3$. -/
theorem mHurwitzPolyBernoulliEval_recx_sign_discrepancy_complex :
    (∀ j : ℕ, (j : ℂ) + (1 : ℂ) ≠ 0) ∧
    mHurwitzPolyBernoulliEval 1 1 1 (1 : ℂ) (1 : ℂ) = -2 / 3 ∧
    (((1 : ℂ) + 1) * ((1 : ℂ) + 1) ^ (1 : ℤ) / ((1 : ℂ) + 1 + 1) ^ (1 : ℤ)) *
        mHurwitzPolyBernoulliEval 1 0 2 (1 : ℂ) (1 : ℂ) +
      ((1 : ℂ) - (1 : ℂ)) * mHurwitzPolyBernoulliEval 1 0 1 (1 : ℂ) (1 : ℂ) = 4 / 3 ∧
    mHurwitzPolyBernoulliEval 1 1 1 (1 : ℂ) (1 : ℂ) ≠
      (((1 : ℂ) + 1) * ((1 : ℂ) + 1) ^ (1 : ℤ) / ((1 : ℂ) + 1 + 1) ^ (1 : ℤ)) *
          mHurwitzPolyBernoulliEval 1 0 2 (1 : ℂ) (1 : ℂ) +
        ((1 : ℂ) - (1 : ℂ)) * mHurwitzPolyBernoulliEval 1 0 1 (1 : ℂ) (1 : ℂ) := by
  obtain ⟨_, hq_lhs, hq_rhs, _⟩ := mHurwitzPolyBernoulliEval_recx_sign_discrepancy
  have ha : ∀ j : ℕ, (j : ℂ) + (1 : ℂ) ≠ 0 := fun j ↦ by exact_mod_cast Nat.succ_ne_zero j
  have hlhs : mHurwitzPolyBernoulliEval 1 1 1 (1 : ℂ) (1 : ℂ) = -2 / 3 := by
    have hm := map_mHurwitzPolyBernoulliEval (Rat.castHom ℂ) 1 1 1 (1 : ℚ) (1 : ℚ)
    rw [hq_lhs] at hm; simpa using hm.symm
  have hrhs : (((1 : ℂ) + 1) * ((1 : ℂ) + 1) ^ (1 : ℤ) / ((1 : ℂ) + 1 + 1) ^ (1 : ℤ)) *
        mHurwitzPolyBernoulliEval 1 0 2 (1 : ℂ) (1 : ℂ) +
      ((1 : ℂ) - (1 : ℂ)) * mHurwitzPolyBernoulliEval 1 0 1 (1 : ℂ) (1 : ℂ) = 4 / 3 := by
    have hm := congrArg (Rat.castHom ℂ) hq_rhs
    simpa only [map_add, map_sub, map_mul, map_div₀, map_zpow₀, map_one,
      map_mHurwitzPolyBernoulliEval, map_ofNat] using hm
  refine ⟨ha, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

/-- Concrete counterexample over $\mathbb{Q}$ at $(k, n, x, a) = (1, 1, 1, 1)$ satisfying
$j + 1 \ne 0$ for all $j \in \mathbb{N}$: $\mathbb{B}_{1,0}^{(1)}(1; 1) = -1 / 2 \ne 1 / 1^1$,
showing that the constant value $1 / a^k$ holds along the $n = 0$ row $\mathbb{B}_{0,m}^{(k)}(x; a)$
rather than the $m = 0$ column $\mathbb{B}_{n,0}^{(k)}(x; a)$. -/
theorem mHurwitzPolyBernoulliEval_zero_m_init_discrepancy :
    (∀ j : ℕ, (j : ℚ) + (1 : ℚ) ≠ 0) ∧
    mHurwitzPolyBernoulliEval 1 1 0 (1 : ℚ) (1 : ℚ) = -1 / 2 ∧
    mHurwitzPolyBernoulliEval 1 1 0 (1 : ℚ) (1 : ℚ) ≠ 1 / (1 : ℚ) ^ (1 : ℤ) := by
  have ha : ∀ j : ℕ, (j : ℚ) + (1 : ℚ) ≠ 0 := fun j ↦ by exact_mod_cast Nat.succ_ne_zero j
  have hval : mHurwitzPolyBernoulliEval 1 1 0 (1 : ℚ) (1 : ℚ) = -1 / 2 := by
    rw [mHurwitzPolyBernoulliEval_def, Finset.sum_range_succ, Finset.sum_range_one,
      mHurwitzPolyBernoulli_one_zero_one, mHurwitzPolyBernoulli_one_zero_m_one, bernoulli'_one]
    norm_num
  refine ⟨ha, hval, ?_⟩
  rw [hval]; norm_num

/-- Concrete counterexample over $\mathbb{C}$ at $(k, n, x, a) = (1, 1, 1, 1)$ satisfying
$j + 1 \ne 0$ for all $j \in \mathbb{N}$: $\mathbb{B}_{1,0}^{(1)}(1; 1) = -1 / 2 \ne 1 / 1^1$,
showing that the constant value $1 / a^k$ holds along the $n = 0$ row $\mathbb{B}_{0,m}^{(k)}(x; a)$
rather than the $m = 0$ column $\mathbb{B}_{n,0}^{(k)}(x; a)$. -/
theorem mHurwitzPolyBernoulliEval_zero_m_init_discrepancy_complex :
    (∀ j : ℕ, (j : ℂ) + (1 : ℂ) ≠ 0) ∧
    mHurwitzPolyBernoulliEval 1 1 0 (1 : ℂ) (1 : ℂ) = -1 / 2 ∧
    mHurwitzPolyBernoulliEval 1 1 0 (1 : ℂ) (1 : ℂ) ≠ 1 / (1 : ℂ) ^ (1 : ℤ) := by
  obtain ⟨_, hq_val, _⟩ := mHurwitzPolyBernoulliEval_zero_m_init_discrepancy
  have ha : ∀ j : ℕ, (j : ℂ) + (1 : ℂ) ≠ 0 := fun j ↦ by exact_mod_cast Nat.succ_ne_zero j
  have hval : mHurwitzPolyBernoulliEval 1 1 0 (1 : ℂ) (1 : ℂ) = -1 / 2 := by
    have hm := map_mHurwitzPolyBernoulliEval (Rat.castHom ℂ) 1 1 0 (1 : ℚ) (1 : ℚ)
    rw [hq_val] at hm; simpa using hm.symm
  refine ⟨ha, hval, ?_⟩
  rw [hval]; norm_num

end RecurrenceAndDerivative

/-! ### Alternating binomial-transform identities -/

section BinomialTransformLemma

/-- Alternating binomial transform of $m$-Stirling numbers of the second kind:
$\sum_{i=0}^{n} (-1)^{n - i} \binom{n}{i} \mathcal{R}_{i+1}^{l+1}(m)\, x^{n - i} =
\mathcal{R}_{n+1}^{l+1}(-x; m) + x\, \mathcal{R}_n^{l+1}(-x; m)$ over any characteristic-zero
field `K`. -/
theorem sum_neg_one_pow_choose_mStirlingSecond_mul_pow {K : Type*} [Field K] [CharZero K]
    (n l m : ℕ) (x : K) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : K) ^ (n - i) * (n.choose i : K) *
          mStirlingSecond (K := K) (i + 1) (l + 1) m * x ^ (n - i) =
      weightedMStirlingSecond (n + 1) (l + 1) (-x) m +
        x * weightedMStirlingSecond n (l + 1) (-x) m := by
  simp_rw [mStirlingSecond_eq_sum_ascPochhammer]
  have hswap : (∑ i ∈ Finset.range (n + 1),
        (-1 : K) ^ (n - i) * (n.choose i : K) *
          ((1 / ((l + 1).factorial : K)) * ∑ j ∈ Finset.range (l + 1 + 1),
            (-1 : K) ^ (l + 1 - j) * ((l + 1).choose j : K) * (j : K) ^ (i + 1) *
              (ascPochhammer K m).eval (j : K)) * x ^ (n - i)) =
      (1 / ((l + 1).factorial : K)) * ∑ j ∈ Finset.range (l + 1 + 1),
        (-1 : K) ^ (l + 1 - j) * ((l + 1).choose j : K) *
          ((j : K) * ∑ i ∈ Finset.range (n + 1), (j : K) ^ i * (-x) ^ (n - i) * (n.choose i : K)) *
          (ascPochhammer K m).eval (j : K) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ (j : K) i, show (-x) ^ (n - i) = (-1 : K) ^ (n - i) * x ^ (n - i) by
      rw [neg_eq_neg_one_mul, mul_pow]]; ring
  rw [hswap, weightedMStirlingSecond_def, weightedMStirlingSecond_def,
    mul_left_comm x (1 / ((l + 1).factorial : K)), ← mul_add,
    Finset.mul_sum (Finset.range (l + 1 + 1)) _ x, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← add_pow (j : K) (-x) n, pow_succ ((j : K) + -x) n]; ring

/-- Alternating binomial transform of classical Stirling numbers of the second kind:
$\sum_{i=0}^{n} (-1)^{n - i} \binom{n}{i} S(i + 1, l + 1)\, x^{n - i} =
\mathcal{S}_n^l(1 - x)$ over any commutative ring `R`. -/
theorem sum_neg_one_pow_choose_stirlingSecond_mul_pow {R : Type*} [CommRing R]
    (n l : ℕ) (x : R) :
    ∑ i ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - i) * (n.choose i : R) *
          (Nat.stirlingSecond (i + 1) (l + 1) : R) * x ^ (n - i) =
      weightedStirlingSecond n l (1 - x) := by
  rw [sub_eq_add_neg, weightedStirlingSecond_add n l (1 : R) (-x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedStirlingSecond_one_eval,
    show (-x) ^ (n - i) = (-1 : R) ^ (n - i) * x ^ (n - i) by rw [neg_eq_neg_one_mul, mul_pow]]
  ring

end BinomialTransformLemma

/-! ### Explicit formula at negative upper indices and source discrepancy witnesses -/

section NegativeIndicesPolynomials

variable {K : Type*} [Field K] [CharZero K]

/-- Explicit finite-sum formula
$$\mathbb{B}_{n,m}^{(-k)}(x; a) = \frac{a^k}{m!\, (m + a)^k} \sum_{l=0}^{k}
(l!)^2\, \mathcal{S}_k^l(a)\,
\left(\mathcal{R}_{n+1}^{l+1}(-x; m) + x\, \mathcal{R}_n^{l+1}(-x; m)\right)$$
over any characteristic-zero field `K` when $a \notin \{0, -1, -2, \dots\}$. -/
theorem mHurwitzPolyBernoulliEval_neg_natCast_eq_sum_range (k n m : ℕ) (x : K) {a : K}
    (ha : ∀ j : ℕ, (j : K) + a ≠ 0) :
    mHurwitzPolyBernoulliEval (-(k : ℤ)) n m x a =
      (a ^ k / ((m.factorial : K) * ((m : K) + a) ^ k)) *
        ∑ l ∈ Finset.range (k + 1),
          (l.factorial : K) ^ 2 * weightedStirlingSecond k l a *
            (weightedMStirlingSecond (n + 1) (l + 1) (-x) m +
              x * weightedMStirlingSecond n (l + 1) (-x) m) := by
  rw [mHurwitzPolyBernoulliEval_def]
  simp_rw [mHurwitzPolyBernoulli_neg_natCast_eq_sum_range _ _ _ ha]
  have hswap : (∑ i ∈ Finset.range (n + 1),
        (-1 : K) ^ (n - i) * (n.choose i : K) *
          ((a ^ k / ((m.factorial : K) * ((m : K) + a) ^ k)) * ∑ l ∈ Finset.range (k + 1),
            (l.factorial : K) ^ 2 * weightedStirlingSecond k l a *
              mStirlingSecond (K := K) (i + 1) (l + 1) m) * x ^ (n - i)) =
      (a ^ k / ((m.factorial : K) * ((m : K) + a) ^ k)) * ∑ l ∈ Finset.range (k + 1),
        (l.factorial : K) ^ 2 * weightedStirlingSecond k l a * ∑ i ∈ Finset.range (n + 1),
          (-1 : K) ^ (n - i) * (n.choose i : K) *
            mStirlingSecond (K := K) (i + 1) (l + 1) m * x ^ (n - i) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by
    rw [sum_neg_one_pow_choose_mStirlingSecond_mul_pow])

/-- Sharp explicit finite-sum formula
$$\mathbb{B}_{n,m}^{(-k)}(x; a) = \frac{a^k}{m!\, (m + a)^k} \sum_{l=0}^{\min(n + m, k)}
(l!)^2\, \mathcal{S}_k^l(a)\,
\left(\mathcal{R}_{n+1}^{l+1}(-x; m) + x\, \mathcal{R}_n^{l+1}(-x; m)\right)$$
over any characteristic-zero field `K` when $a \notin \{0, -1, -2, \dots\}$. -/
theorem mHurwitzPolyBernoulliEval_neg_natCast_eq_sum (k n m : ℕ) (x : K) {a : K}
    (ha : ∀ j : ℕ, (j : K) + a ≠ 0) :
    mHurwitzPolyBernoulliEval (-(k : ℤ)) n m x a =
      (a ^ k / ((m.factorial : K) * ((m : K) + a) ^ k)) *
        ∑ l ∈ Finset.range (min (n + m) k + 1),
          (l.factorial : K) ^ 2 * weightedStirlingSecond k l a *
            (weightedMStirlingSecond (n + 1) (l + 1) (-x) m +
              x * weightedMStirlingSecond n (l + 1) (-x) m) := by
  rw [mHurwitzPolyBernoulliEval_neg_natCast_eq_sum_range k n m x ha]
  refine congrArg _ ((Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_right (n + m) k))) fun l hl hnot ↦ ?_).symm)
  rw [← sum_neg_one_pow_choose_mStirlingSecond_mul_pow, Finset.sum_eq_zero fun i hi ↦ ?_, mul_zero]
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hgt : (i + 1) + m < l + 1 := by simp only [Finset.mem_range, not_lt] at hl hnot; omega
  rw [mStirlingSecond_eq_zero_of_gt hgt, mul_zero, zero_mul]

end NegativeIndicesPolynomials

/-! ### Cenkci–Young specialization at $m = 0$ and intended-domain evaluation -/

section CenkciYoungSpecialization

/-- Polynomial formula
$\mathcal{HB}_n^{(-k)}(X; a) = \sum_{l=0}^{\min(n, k)} (l!)^2\, \mathcal{S}_k^l(a)\,
\mathcal{S}_n^l(1 - X)$ in $K[X]$ for Hurwitz-type poly-Bernoulli polynomials at nonpositive
integer upper index $-k$ over any field `K`. -/
theorem hurwitzPolyBernoulliPoly_neg_natCast_eq_sum {K : Type*} [Field K]
    (k n : ℕ) (a : K) :
    hurwitzPolyBernoulliPoly (-(k : ℤ)) n a =
      ∑ l ∈ Finset.range (min n k + 1),
        Polynomial.C ((l.factorial : K) ^ 2 * weightedStirlingSecond k l a) *
          (Polynomial.weightedStirlingSecond K n l).comp (1 - Polynomial.X) := by
  rw [hurwitzPolyBernoulliPoly_def]
  simp_rw [hurwitzPolyBernoulli_neg_natCast_eq_sum_range]
  have hswap : (∑ i ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : K) ^ (n - i) * (n.choose i : K) *
          ∑ l ∈ Finset.range (k + 1),
            (l.factorial : K) ^ 2 * weightedStirlingSecond k l a *
              (Nat.stirlingSecond (i + 1) (l + 1) : K)) *
          Polynomial.X ^ (n - i)) =
      ∑ l ∈ Finset.range (k + 1),
        Polynomial.C ((l.factorial : K) ^ 2 * weightedStirlingSecond k l a) *
          ∑ i ∈ Finset.range (n + 1),
            (-1 : K[X]) ^ (n - i) * (n.choose i : K[X]) *
              (Nat.stirlingSecond (i + 1) (l + 1) : K[X]) * Polynomial.X ^ (n - i) := by
    simp_rw [Finset.mul_sum, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hswap]
  simp_rw [sum_neg_one_pow_choose_stirlingSecond_mul_pow]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_right n k)))
    fun l hl hnot ↦ ?_).symm.trans (Finset.sum_congr rfl fun l _ ↦ by
      rw [weightedStirlingSecond_comp_eq_eval])
  have hlt : n < l := by simp only [Finset.mem_range, not_lt] at hl hnot; omega
  rw [weightedStirlingSecond_eq_zero_of_lt hlt, mul_zero]

/-- Explicit finite-sum formula
$\mathcal{HB}_n^{(-k)}(x; a) = \sum_{l=0}^{\min(n, k)} (l!)^2\, \mathcal{S}_k^l(a)\,
\mathcal{S}_n^l(1 - x)$ for Hurwitz-type poly-Bernoulli polynomials at nonpositive integer upper
index $-k$ over any field `K`. -/
theorem hurwitzPolyBernoulliEval_neg_natCast_eq_sum {K : Type*} [Field K]
    (k n : ℕ) (x a : K) :
    hurwitzPolyBernoulliEval (-(k : ℤ)) n x a =
      ∑ l ∈ Finset.range (min n k + 1),
        (l.factorial : K) ^ 2 * weightedStirlingSecond k l a *
          weightedStirlingSecond n l (1 - x) := by
  have h := congrArg (Polynomial.eval x) (hurwitzPolyBernoulliPoly_neg_natCast_eq_sum k n a)
  simpa only [eval_hurwitzPolyBernoulliPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_weightedStirlingSecond] using h

/-- At $m = 0$ and $a \ne 0$ over a characteristic-zero field `K`, the upper summation limit
$\min(n, k)$ holds:
$\mathbb{B}_{n,0}^{(-k)}(x; a) = \sum_{l=0}^{\min(n, k)} (l!)^2\, \mathcal{S}_k^l(a)\,
\left(\mathcal{R}_{n+1}^{l+1}(-x; 0) + x\, \mathcal{R}_n^{l+1}(-x; 0)\right)$. -/
theorem mHurwitzPolyBernoulliEval_neg_natCast_zero_m_eq_sum {K : Type*} [Field K] [CharZero K]
    (k n : ℕ) (x : K) {a : K} (ha : a ≠ 0) :
    mHurwitzPolyBernoulliEval (-(k : ℤ)) n 0 x a =
      ∑ l ∈ Finset.range (min n k + 1),
        (l.factorial : K) ^ 2 * weightedStirlingSecond k l a *
          (weightedMStirlingSecond (n + 1) (l + 1) (-x) 0 +
            x * weightedMStirlingSecond n (l + 1) (-x) 0) := by
  rw [mHurwitzPolyBernoulliEval_zero_m (-(k : ℤ)) n x ha,
    hurwitzPolyBernoulliEval_neg_natCast_eq_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← sum_neg_one_pow_choose_mStirlingSecond_mul_pow,
    ← sum_neg_one_pow_choose_stirlingSecond_mul_pow]
  simp only [mStirlingSecond_zero_right]

/-- Cenkci–Young polynomial formula at $a = 1$:
$\mathcal{HB}_n^{(-k)}(X; 1) = \sum_{l=0}^{\min(n, k)} (l!)^2\, S(k + 1, l + 1)\,
\mathcal{S}_n^l(1 - X)$ in $K[X]$ over any field `K`. -/
theorem hurwitzPolyBernoulliPoly_neg_natCast_one_eq_sum {K : Type*} [Field K] (k n : ℕ) :
    hurwitzPolyBernoulliPoly (-(k : ℤ)) n (1 : K) =
      ∑ l ∈ Finset.range (min n k + 1),
        Polynomial.C ((l.factorial : K) ^ 2 * (Nat.stirlingSecond (k + 1) (l + 1) : K)) *
          (Polynomial.weightedStirlingSecond K n l).comp (1 - Polynomial.X) := by
  rw [hurwitzPolyBernoulliPoly_neg_natCast_eq_sum]; simp only [weightedStirlingSecond_one_eval]

/-- Cenkci–Young poly-Bernoulli polynomial evaluation formula at $a = 1$:
$\mathcal{HB}_n^{(-k)}(x; 1) = \sum_{l=0}^{\min(n, k)} (l!)^2\, S(k + 1, l + 1)\,
\mathcal{S}_n^l(1 - x)$ over any field `K`. -/
theorem hurwitzPolyBernoulliEval_neg_natCast_one_eq_sum {K : Type*} [Field K] (k n : ℕ) (x : K) :
    hurwitzPolyBernoulliEval (-(k : ℤ)) n x (1 : K) =
      ∑ l ∈ Finset.range (min n k + 1),
        (l.factorial : K) ^ 2 * (Nat.stirlingSecond (k + 1) (l + 1) : K) *
          weightedStirlingSecond n l (1 - x) := by
  rw [hurwitzPolyBernoulliEval_neg_natCast_eq_sum]; simp only [weightedStirlingSecond_one_eval]

/-- Specialization of $m$-Hurwitz-type poly-Bernoulli polynomials at $m = 0$ and $a = 1$:
$\mathbb{B}_{n,0}^{(-k)}(x; 1) = \sum_{l=0}^{\min(n, k)} (l!)^2\, S(k + 1, l + 1)\,
\mathcal{S}_n^l(1 - x)$ over any field `K`. -/
theorem mHurwitzPolyBernoulliEval_neg_natCast_zero_m_one_eq_sum {K : Type*} [Field K]
    (k n : ℕ) (x : K) :
    mHurwitzPolyBernoulliEval (-(k : ℤ)) n 0 x (1 : K) =
      ∑ l ∈ Finset.range (min n k + 1),
        (l.factorial : K) ^ 2 * (Nat.stirlingSecond (k + 1) (l + 1) : K) *
          weightedStirlingSecond n l (1 - x) := by
  rw [mHurwitzPolyBernoulliEval_zero_m _ _ _ one_ne_zero,
    hurwitzPolyBernoulliEval_neg_natCast_one_eq_sum]

end CenkciYoungSpecialization

/-! ### Negative-index upper-bound counterexamples and non-integer parameter witness -/

/-- Concrete counterexample over $\mathbb{Q}$ at $(n, m, k, x, a) = (1, 1, 2, 1, 1)$ satisfying
$j + 1 \ne 0$ for all $j \in \mathbb{N}$: $\mathbb{B}_{1,1}^{(-2)}(1; 1) = 5 / 2$, whereas
truncating the negative-index weighted-$m$-Stirling sum at $\min(1, 2) = 1$ yields
$3 / 2 \ne 5 / 2$. -/
theorem mHurwitzPolyBernoulliEval_neg_natCast_min_discrepancy :
    (∀ j : ℕ, (j : ℚ) + (1 : ℚ) ≠ 0) ∧
    mHurwitzPolyBernoulliEval (-2) 1 1 (1 : ℚ) (1 : ℚ) = 5 / 2 ∧
    ((1 : ℚ) ^ 2 / (((1 : ℕ).factorial : ℚ) * ((1 : ℚ) + 1) ^ 2)) *
        ∑ l ∈ Finset.range (min 1 2 + 1),
          (l.factorial : ℚ) ^ 2 * weightedStirlingSecond 2 l (1 : ℚ) *
            (weightedMStirlingSecond (1 + 1) (l + 1) (-1 : ℚ) 1 +
              (1 : ℚ) * weightedMStirlingSecond 1 (l + 1) (-1 : ℚ) 1) = 3 / 2 ∧
    mHurwitzPolyBernoulliEval (-2) 1 1 (1 : ℚ) (1 : ℚ) ≠
      ((1 : ℚ) ^ 2 / (((1 : ℕ).factorial : ℚ) * ((1 : ℚ) + 1) ^ 2)) *
        ∑ l ∈ Finset.range (min 1 2 + 1),
          (l.factorial : ℚ) ^ 2 * weightedStirlingSecond 2 l (1 : ℚ) *
            (weightedMStirlingSecond (1 + 1) (l + 1) (-1 : ℚ) 1 +
              (1 : ℚ) * weightedMStirlingSecond 1 (l + 1) (-1 : ℚ) 1) := by
  obtain ⟨ha, hb1, _, _⟩ := mHurwitzPolyBernoulli_neg_natCast_min_discrepancy
  have hb0 : mHurwitzPolyBernoulli (-2) 0 1 (1 : ℚ) = 1 := by
    simpa using mHurwitzPolyBernoulli_neg_natCast_zero_left 2 1 ha
  have hlhs : mHurwitzPolyBernoulliEval (-2) 1 1 (1 : ℚ) (1 : ℚ) = 5 / 2 := by
    rw [mHurwitzPolyBernoulliEval_def, Finset.sum_range_succ, Finset.sum_range_one, hb0, hb1]
    norm_num
  have hs21 : Nat.stirlingSecond 2 1 = 1 := by decide
  have hs22 : Nat.stirlingSecond 2 2 = 1 := by decide
  have hs31 : Nat.stirlingSecond 3 1 = 1 := by decide
  have hs32 : Nat.stirlingSecond 3 2 = 3 := by decide
  have hrhs : ((1 : ℚ) ^ 2 / (((1 : ℕ).factorial : ℚ) * ((1 : ℚ) + 1) ^ 2)) *
        ∑ l ∈ Finset.range (min 1 2 + 1),
          (l.factorial : ℚ) ^ 2 * weightedStirlingSecond 2 l (1 : ℚ) *
            (weightedMStirlingSecond (1 + 1) (l + 1) (-1 : ℚ) 1 +
              (1 : ℚ) * weightedMStirlingSecond 1 (l + 1) (-1 : ℚ) 1) = 3 / 2 := by
    simp_rw [← sum_neg_one_pow_choose_mStirlingSecond_mul_pow 1 _ 1 (1 : ℚ)]
    rw [show min 1 2 + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Finset.sum_range_succ, weightedStirlingSecond_one_eval,
      mStirlingSecond_one_right, hs21, hs22, hs31, hs32]
    norm_num
  refine ⟨ha, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

/-- Concrete counterexample over $\mathbb{C}$ at $(n, m, k, x, a) = (1, 1, 2, 1, 1)$ satisfying
$j + 1 \ne 0$ for all $j \in \mathbb{N}$: $\mathbb{B}_{1,1}^{(-2)}(1; 1) = 5 / 2$, whereas
truncating the negative-index weighted-$m$-Stirling sum at $\min(1, 2) = 1$ yields
$3 / 2 \ne 5 / 2$. -/
theorem mHurwitzPolyBernoulliEval_neg_natCast_min_discrepancy_complex :
    (∀ j : ℕ, (j : ℂ) + (1 : ℂ) ≠ 0) ∧
    mHurwitzPolyBernoulliEval (-2) 1 1 (1 : ℂ) (1 : ℂ) = 5 / 2 ∧
    ((1 : ℂ) ^ 2 / (((1 : ℕ).factorial : ℂ) * ((1 : ℂ) + 1) ^ 2)) *
        ∑ l ∈ Finset.range (min 1 2 + 1),
          (l.factorial : ℂ) ^ 2 * weightedStirlingSecond 2 l (1 : ℂ) *
            (weightedMStirlingSecond (1 + 1) (l + 1) (-1 : ℂ) 1 +
              (1 : ℂ) * weightedMStirlingSecond 1 (l + 1) (-1 : ℂ) 1) = 3 / 2 ∧
    mHurwitzPolyBernoulliEval (-2) 1 1 (1 : ℂ) (1 : ℂ) ≠
      ((1 : ℂ) ^ 2 / (((1 : ℕ).factorial : ℂ) * ((1 : ℂ) + 1) ^ 2)) *
        ∑ l ∈ Finset.range (min 1 2 + 1),
          (l.factorial : ℂ) ^ 2 * weightedStirlingSecond 2 l (1 : ℂ) *
            (weightedMStirlingSecond (1 + 1) (l + 1) (-1 : ℂ) 1 +
              (1 : ℂ) * weightedMStirlingSecond 1 (l + 1) (-1 : ℂ) 1) := by
  obtain ⟨_, hq_lhs, hq_rhs, _⟩ := mHurwitzPolyBernoulliEval_neg_natCast_min_discrepancy
  have ha : ∀ j : ℕ, (j : ℂ) + (1 : ℂ) ≠ 0 := fun j ↦ by exact_mod_cast Nat.succ_ne_zero j
  have hlhs : mHurwitzPolyBernoulliEval (-2) 1 1 (1 : ℂ) (1 : ℂ) = 5 / 2 := by
    have hm := map_mHurwitzPolyBernoulliEval (Rat.castHom ℂ) (-2) 1 1 (1 : ℚ) (1 : ℚ)
    rw [hq_lhs] at hm; simpa using hm.symm
  have hrhs : ((1 : ℂ) ^ 2 / (((1 : ℕ).factorial : ℂ) * ((1 : ℂ) + 1) ^ 2)) *
        ∑ l ∈ Finset.range (min 1 2 + 1),
          (l.factorial : ℂ) ^ 2 * weightedStirlingSecond 2 l (1 : ℂ) *
            (weightedMStirlingSecond (1 + 1) (l + 1) (-1 : ℂ) 1 +
              (1 : ℂ) * weightedMStirlingSecond 1 (l + 1) (-1 : ℂ) 1) = 3 / 2 := by
    have hm := congrArg (Rat.castHom ℂ) hq_rhs
    simpa only [map_mul, map_div₀, map_pow, map_add, map_neg, map_one, map_natCast, map_sum,
      RingHom.map_weightedStirlingSecond, map_weightedMStirlingSecond, map_ofNat] using hm
  refine ⟨ha, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

/-- Non-integer parameter evaluation check at $(k, n, m, x, a) = (2, 1, 1, 2, 1 / 2)$ over
$\mathbb{Q}$: $(j : \mathbb{Q}) + 1 / 2 \ne 0$ for every $j \in \mathbb{N}$ and
$\mathbb{B}_{1,1}^{(-2)}(2; 1 / 2) = 23 / 36$. -/
theorem mHurwitzPolyBernoulliEval_neg_two_one_one_two_half :
    (∀ j : ℕ, (j : ℚ) + (1 / 2 : ℚ) ≠ 0) ∧
    mHurwitzPolyBernoulliEval (-2) 1 1 (2 : ℚ) (1 / 2 : ℚ) = 23 / 36 := by
  have ha : ∀ j : ℕ, (j : ℚ) + (1 / 2 : ℚ) ≠ 0 := fun j ↦ by positivity
  have h02 : mHurwitzPolyBernoulliEval (-2) 0 2 (2 : ℚ) (1 / 2 : ℚ) = 1 / 4 := by
    have h := mHurwitzPolyBernoulliEval_zero_index (-2) 2 (2 : ℚ) (ha 2)
    norm_num at h; exact h
  have h01 : mHurwitzPolyBernoulliEval (-2) 0 1 (2 : ℚ) (1 / 2 : ℚ) = 1 / 4 := by
    have h := mHurwitzPolyBernoulliEval_zero_index (-2) 1 (2 : ℚ) (ha 1)
    norm_num at h; exact h
  have hval : mHurwitzPolyBernoulliEval (-2) 1 1 (2 : ℚ) (1 / 2 : ℚ) = 23 / 36 := by
    have h := mHurwitzPolyBernoulliEval_succ_left (-2) 0 1 (2 : ℚ) ha
    rw [h02, h01] at h
    norm_num at h; exact h
  exact ⟨ha, hval⟩

end Papers.arxiv_2310_02762
