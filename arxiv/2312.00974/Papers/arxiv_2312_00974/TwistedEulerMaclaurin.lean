module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Nguyen, "Polynomial formulations of
   Multivariable Arithmetic Progressions of Alternating Powers", arXiv:2312.00974,
   https://arxiv.org/abs/2312.00974. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerMaclaurin
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Twisted Bernoulli Polynomials and Twisted Euler–Maclaurin Summation

This module formalizes the twisted Bernoulli polynomials $C_{n,k}(x; a)$, the periodic twisted
Bernoulli functions $\widetilde{C}_{n,k}(x; a) = \sum_{l=0}^{k-1} B_n(\{x - l/k\}) e^{2\pi i a l/k}$
(using `bernoulliFun n (Int.fract y)` directly so that $\widetilde{B}_1(0) = -1/2$), the star
coefficients $C^*_{m,k}(a)$ and $C^*_{m,k}(A_r)$ with their formal exponential generating series
and low-degree vanishing, and the repaired twisted Euler–Maclaurin summation formulas
(`theorem2_f` and `theorem2_g`).
Counterexamples to the unamended statements are proved in
`Papers.arxiv_2312_00974.TwistedEulerMaclaurinErrata`.

## Main declarations

- `twistedBernoulliPoly`, `twistedBernoulli`, `twistedBernoulliZero`,
  `periodicTwistedBernoulli`: twisted Bernoulli polynomials, values at $0$, and periodic functions
- `twistedBernoulliStar`, `mvTwistedBernoulliStar`, `twistedBernoulliStarSum`: star twisted
  Bernoulli coefficients and multivariable asymptotic sum polynomials
- `twistedBernoulli_egf_formal`, `twistedBernoulli_egf_formal_simplified`,
  `mvTwistedBernoulliStar_egf_formal`, `mvTwistedBernoulliStar_egf_formal_uncancelled`,
  `mvTwistedBernoulliStar_eq_zero_of_lt`: formal exponential generating series and vanishing
- `theorem2_f`, `theorem2_g`: repaired twisted Euler–Maclaurin summation formulas

## Source correspondence

- `main.tex` (Section 1, lines 177–214; Section 3, lines 362–404):
  definitions of $C_{n,k}(x; a)$, $\widetilde{C}_{n,k}(x; a)$, generating functions, Theorem 2,
  and star coefficients $C^*_{m,k}(a)$, $C^*_{m,k}(A_r)$, $C^*_{s,m,k}(x; A_r)$.

## Formalization Notes

In `main.tex` (Theorem 2, lines 191–201; Section 3, lines 387–403):
1. Part 1 sums over $r = m$ to $n$ instead of $r = m$ to $n - 1$, and uses $C_{l,k}(a)$ instead of
   $\widetilde{C}_{l,k}(0; a)$ for the boundary terms (failing both at $l = 1$, where
   $\widetilde{C}_{1,k}(0; a) = C_{1,k}(a) - 1$, and at $l \ge 2$, where
   $\widetilde{C}_{l,k}(0; a) = C_{l,k}(1; a) \ne C_{l,k}(0; a)$).
2. Part 2 uses $C_{l,k}(a)$ instead of $\widetilde{C}_{l,k}(0; a)$ in the boundary sum, and writes
   $k^q$ and $\widetilde{C}_{q,k}(x; a)$ instead of $k^{q-1}$ and $\widetilde{C}_{q,k}(x/k; a)$ in
   the integral remainder $R$, as well as writing $f$ for $g$ in the lower boundary and remainder.
3. Regularity requires $f \in C^q([m, n])$ (respectively $g \in C^q([mk, nk])$) rather than
   $q - 1$ times differentiability.
-/

@[expose] public section

namespace Papers.arxiv_2312_00974

open Finset MeasureTheory intervalIntegral
open scoped BigOperators Interval

/-! ### 1. Roots of unity and twisted Bernoulli definitions -/

section Definitions

private noncomputable def rootOfUnity (k : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / k)

private lemma exp_two_pi_I_mul_div_eq_pow (k : ℕ) (a : ℤ) (l : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) = rootOfUnity k a ^ l := by
  rw [rootOfUnity, ← Complex.exp_nat_mul]; congr 1; ring

private lemma rootOfUnity_pow_eq_one {k : ℕ} (hk : 0 < k) (a : ℤ) : rootOfUnity k a ^ k = 1 := by
  rw [rootOfUnity, ← Complex.exp_nat_mul, show (k : ℂ) * (2 * Real.pi * Complex.I * (a : ℂ) / k) =
    (a : ℂ) * (2 * Real.pi * Complex.I) by field_simp [Nat.cast_ne_zero.mpr hk.ne'],
    Complex.exp_eq_one_iff]; exact ⟨a, rfl⟩

private lemma rootOfUnity_ne_one {k : ℕ} (hk : 0 < k) {a : ℤ} (ha : ¬ (k : ℤ) ∣ a) :
    rootOfUnity k a ≠ 1 := by
  intro h; rw [rootOfUnity, Complex.exp_eq_one_iff] at h; rcases h with ⟨m, hm⟩
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have haC : (a : ℂ) = ((m * k : ℤ) : ℂ) := mul_left_cancel₀ Complex.two_pi_I_ne_zero (by
    have hmul := congrArg (· * (k : ℂ)) hm
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / k * k =
        (2 * Real.pi * Complex.I) * (a : ℂ) := by field_simp [hk0]
    have h2 : (m : ℂ) * (2 * Real.pi * Complex.I) * k =
        (2 * Real.pi * Complex.I) * ((m * k : ℤ) : ℂ) := by push_cast; ring
    rw [← h1, ← h2]; exact hmul)
  exact ha ⟨m, by rw [Int.cast_injective haC, mul_comm]⟩

private lemma sum_range_exp_two_pi_I_mul_div_eq_zero {k : ℕ} (hk : 0 < k) {a : ℤ}
    (ha : ¬ (k : ℤ) ∣ a) :
    ∑ l ∈ Finset.range k, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) = 0 := by
  simp_rw [exp_two_pi_I_mul_div_eq_pow]
  rw [geom_sum_eq (rootOfUnity_ne_one hk ha), rootOfUnity_pow_eq_one hk a, sub_self, zero_div]

private lemma sum_Ico_exp_two_pi_I_mul_div_eq_neg_one {k : ℕ} (hk : 0 < k) {a : ℤ}
    (ha : ¬ (k : ℤ) ∣ a) :
    ∑ l ∈ Finset.Ico 1 k, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) = -1 := by
  have h0 := sum_range_exp_two_pi_I_mul_div_eq_zero hk ha
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hk] at h0
  simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero] at h0
  exact eq_neg_of_add_eq_zero_right h0

/-- The $n$-th twisted Bernoulli polynomial
$C_{n,k}(X; a) = \sum_{l=0}^{k-1} e^{2\pi i a l / k} B_n(X - l/k) \in \mathbb{C}[X]$. -/
noncomputable def twistedBernoulliPoly (n k : ℕ) (a : ℤ) : Polynomial ℂ :=
  ∑ l ∈ Finset.range k, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) •
    ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).comp (Polynomial.X - Polynomial.C ((l : ℂ) / k))

/-- Definitional unfolding of `twistedBernoulliPoly`. -/
theorem twistedBernoulliPoly_def (n k : ℕ) (a : ℤ) :
    twistedBernoulliPoly n k a = ∑ l ∈ Finset.range k, Complex.exp (2 * Real.pi * Complex.I *
      (a : ℂ) * (l : ℂ) / k) • ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).comp
        (Polynomial.X - Polynomial.C ((l : ℂ) / k)) := rfl

/-- Evaluation of the $n$-th twisted Bernoulli polynomial $C_{n,k}(x; a)$ at $x \in \mathbb{C}$. -/
noncomputable def twistedBernoulli (n k : ℕ) (a : ℤ) (x : ℂ) : ℂ :=
  (twistedBernoulliPoly n k a).eval x

/-- Definitional unfolding of `twistedBernoulli`. -/
theorem twistedBernoulli_def (n k : ℕ) (a : ℤ) (x : ℂ) :
    twistedBernoulli n k a x = (twistedBernoulliPoly n k a).eval x := rfl

/-- Explicit sum expansion of `twistedBernoulli n k a x`. -/
theorem twistedBernoulli_eq_sum (n k : ℕ) (a : ℤ) (x : ℂ) :
    twistedBernoulli n k a x = ∑ l ∈ Finset.range k,
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) *
        ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval (x - (l : ℂ) / k) := by
  simp only [twistedBernoulli_def, twistedBernoulliPoly_def, Polynomial.eval_finsetSum,
    Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]

/-- The twisted Bernoulli number $C_{n,k}(a) = C_{n,k}(0; a) \in \mathbb{C}$. -/
noncomputable def twistedBernoulliZero (n k : ℕ) (a : ℤ) : ℂ := twistedBernoulli n k a 0

/-- Definitional unfolding of `twistedBernoulliZero`. -/
theorem twistedBernoulliZero_def (n k : ℕ) (a : ℤ) :
    twistedBernoulliZero n k a = twistedBernoulli n k a 0 := rfl

/-- The periodic twisted Bernoulli function
$\widetilde{C}_{n,k}(x; a) = \sum_{l=0}^{k-1} B_n(\{x - l/k\}) e^{2\pi i a l / k}$ for
$x \in \mathbb{R}$. -/
noncomputable def periodicTwistedBernoulli (n k : ℕ) (a : ℤ) (x : ℝ) : ℂ :=
  ∑ l ∈ Finset.range k, ((bernoulliFun n (Int.fract (x - (l : ℝ) / k)) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k)

/-- Definitional unfolding of `periodicTwistedBernoulli`. -/
theorem periodicTwistedBernoulli_def (n k : ℕ) (a : ℤ) (x : ℝ) :
    periodicTwistedBernoulli n k a x = ∑ l ∈ Finset.range k,
      ((bernoulliFun n (Int.fract (x - (l : ℝ) / k)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) := rfl

/-- The rescaled twisted Bernoulli coefficient $C^*_{m,k}(a) = C_{m,k}(a) a^{m-1}$ for $m \ge 1$
and $0$ for $m = 0$. -/
noncomputable def twistedBernoulliStar (m k : ℕ) (a : ℤ) : ℂ :=
  if m = 0 then 0 else twistedBernoulliZero m k a * (a : ℂ) ^ (m - 1)

/-- Definitional unfolding of `twistedBernoulliStar`. -/
theorem twistedBernoulliStar_def (m k : ℕ) (a : ℤ) : twistedBernoulliStar m k a =
    if m = 0 then 0 else twistedBernoulliZero m k a * (a : ℂ) ^ (m - 1) := rfl

/-- The multivariable star twisted Bernoulli coefficient
$C^*_{m,k}(A) = \sum_{l_1+\dots+l_r = m} \binom{m}{l_1,\dots,l_r} \prod_{p=1}^r C^*_{l_p, k}(A_p)$.
-/
noncomputable def mvTwistedBernoulliStar {r : ℕ} (m k : ℕ) (A : Fin r → ℤ) : ℂ :=
  ∑ l ∈ Finset.Nat.antidiagonalTuple r m,
    (Nat.multinomial Finset.univ l : ℂ) * ∏ p : Fin r, twistedBernoulliStar (l p) k (A p)

/-- Definitional unfolding of `mvTwistedBernoulliStar`. -/
theorem mvTwistedBernoulliStar_def {r : ℕ} (m k : ℕ) (A : Fin r → ℤ) :
    mvTwistedBernoulliStar m k A = ∑ l ∈ Finset.Nat.antidiagonalTuple r m,
      (Nat.multinomial Finset.univ l : ℂ) * ∏ p : Fin r, twistedBernoulliStar (l p) k (A p) := rfl

/-- The multivariable asymptotic polynomial sum
$C^*_{s,m,k}(x; A) = \sum_{j=0}^m (-k)^j \binom{s}{j} C^*_{j,k}(A) x^{s-j}$. -/
noncomputable def twistedBernoulliStarSum {r : ℕ} (s : ℂ) (m k : ℕ) (x : ℂ) (A : Fin r → ℤ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1),
    (-(k : ℂ)) ^ j * Ring.choose s j * mvTwistedBernoulliStar j k A * x ^ (s - (j : ℂ))

/-- Definitional unfolding of `twistedBernoulliStarSum`. -/
theorem twistedBernoulliStarSum_def {r : ℕ} (s : ℂ) (m k : ℕ) (x : ℂ) (A : Fin r → ℤ) :
    twistedBernoulliStarSum s m k x A = ∑ j ∈ Finset.range (m + 1),
      (-(k : ℂ)) ^ j * Ring.choose s j * mvTwistedBernoulliStar j k A * x ^ (s - (j : ℂ)) := rfl

end Definitions

/-! ### 2. Basic evaluation, periodicity, and uniform bound API -/

section BasicAPI

/-- For $k > 0$ and $k \nmid a$, the $0$-th twisted Bernoulli polynomial vanishes identically. -/
@[simp, grind =]
theorem twistedBernoulli_zero_of_not_dvd {k : ℕ} (hk : 0 < k) {a : ℤ} (ha : ¬ (k : ℤ) ∣ a)
    (x : ℂ) : twistedBernoulli 0 k a x = 0 := by
  rw [twistedBernoulli_eq_sum]; simp only [Polynomial.bernoulli_zero, Polynomial.map_one,
    Polynomial.eval_one, mul_one]; exact sum_range_exp_two_pi_I_mul_div_eq_zero hk ha

/-- For $k > 0$ and $k \nmid a$, $C_{0,k}(a) = 0$. -/
@[simp, grind =]
theorem twistedBernoulliZero_zero_of_not_dvd {k : ℕ} (hk : 0 < k) {a : ℤ} (ha : ¬ (k : ℤ) ∣ a) :
    twistedBernoulliZero 0 k a = 0 := twistedBernoulli_zero_of_not_dvd hk ha 0

/-- For $k > 0$ and $k \nmid a$, the $0$-th periodic twisted Bernoulli function vanishes. -/
@[simp, grind =]
theorem periodicTwistedBernoulli_zero_of_not_dvd {k : ℕ} (hk : 0 < k) {a : ℤ}
    (ha : ¬ (k : ℤ) ∣ a) (x : ℝ) : periodicTwistedBernoulli 0 k a x = 0 := by
  rw [periodicTwistedBernoulli_def]; simp only [bernoulliFun_zero, Complex.ofReal_one, one_mul]
  exact sum_range_exp_two_pi_I_mul_div_eq_zero hk ha

/-- At $m = 0$, $C^*_{0,k}(a) = 0$. -/
@[simp, grind =]
theorem twistedBernoulliStar_zero (k : ℕ) (a : ℤ) : twistedBernoulliStar 0 k a = 0 := by
  simp [twistedBernoulliStar_def]

/-- For $m \ge 1$, $C^*_{m,k}(a) = C_{m,k}(a) a^{m-1}$. -/
theorem twistedBernoulliStar_of_pos {m : ℕ} (hm : 0 < m) (k : ℕ) (a : ℤ) :
    twistedBernoulliStar m k a = twistedBernoulliZero m k a * (a : ℂ) ^ (m - 1) := by
  rw [twistedBernoulliStar_def, ite_eq_right_iff]; exact fun h ↦ absurd h hm.ne'

/-- At $m = 1$, $C^*_{1,k}(a) = C_{1,k}(a)$. -/
@[simp, grind =]
theorem twistedBernoulliStar_one (k : ℕ) (a : ℤ) :
    twistedBernoulliStar 1 k a = twistedBernoulliZero 1 k a := by
  simp [twistedBernoulliStar_of_pos Nat.zero_lt_one]

/-- Integer periodicity of `periodicTwistedBernoulli`:
$\widetilde{C}_{n,k}(x + z; a) = \widetilde{C}_{n,k}(x; a)$ for $z \in \mathbb{Z}$. -/
@[simp]
theorem periodicTwistedBernoulli_add_intCast (n k : ℕ) (a : ℤ) (x : ℝ) (z : ℤ) :
    periodicTwistedBernoulli n k a (x + (z : ℝ)) = periodicTwistedBernoulli n k a x :=
  Finset.sum_congr rfl fun l _ ↦ by
    rw [show x + (z : ℝ) - (l : ℝ) / k = (x - (l : ℝ) / k) + (z : ℝ) by ring,
      Int.fract_add_intCast]

/-- Unit periodicity of `periodicTwistedBernoulli`:
$\widetilde{C}_{n,k}(x + 1; a) = \widetilde{C}_{n,k}(x; a)$. -/
@[simp, grind =]
theorem periodicTwistedBernoulli_add_one (n k : ℕ) (a : ℤ) (x : ℝ) :
    periodicTwistedBernoulli n k a (x + 1) = periodicTwistedBernoulli n k a x := by
  simpa using periodicTwistedBernoulli_add_intCast n k a x 1

/-- `periodicTwistedBernoulli n k a` is $1$-periodic on $\mathbb{R}$. -/
theorem periodic_periodicTwistedBernoulli (n k : ℕ) (a : ℤ) :
    Function.Periodic (periodicTwistedBernoulli n k a) 1 :=
  periodicTwistedBernoulli_add_one n k a

private lemma ofReal_bernoulliFun_eq_eval (n : ℕ) (y : ℝ) :
    ((bernoulliFun n y : ℝ) : ℂ) =
      ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval (y : ℂ) := by
  rw [bernoulliFun, Polynomial.eval_map, Polynomial.eval_map]
  change Complex.ofRealHom ((Polynomial.bernoulli n).eval₂ (algebraMap ℚ ℝ) y) = _
  rw [Polynomial.hom_eval₂, Subsingleton.elim (Complex.ofRealHom.comp (algebraMap ℚ ℝ))
    (algebraMap ℚ ℂ)]; rfl

private lemma fract_neg_natCast_div {k l : ℕ} (hl0 : 1 ≤ l) (hlk : l < k) :
    Int.fract (0 - (l : ℝ) / k) = 1 - (l : ℝ) / k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le l) hlk)
  rw [zero_sub]; exact Int.fract_eq_iff.mpr ⟨sub_nonneg.mpr ((div_le_one hk_pos).mpr
    (mod_cast hlk.le)), sub_lt_self 1 (div_pos (Nat.cast_pos.mpr hl0) hk_pos),
    ⟨-1, by push_cast; ring⟩⟩

/-- For $k > 0$ and $n \ne 1$, $\widetilde{C}_{n,k}(0; a) = C_{n,k}(1; a)$. -/
theorem periodicTwistedBernoulli_eval_zero_eq_twistedBernoulli_one {n k : ℕ} (hk : 0 < k)
    (hn : n ≠ 1) (a : ℤ) : periodicTwistedBernoulli n k a 0 = twistedBernoulli n k a 1 := by
  rw [periodicTwistedBernoulli_def, twistedBernoulli_eq_sum, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hk, Finset.sum_eq_sum_Ico_succ_bot hk]
  congr 1
  · simp only [Nat.cast_zero, zero_div, sub_zero, Int.fract_zero, mul_zero, Complex.exp_zero,
      mul_one, one_mul]
    rw [← bernoulliFun_endpoints_eq_of_ne_one hn, ofReal_bernoulliFun_eq_eval, Complex.ofReal_one]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mem_Ico] at hl
    rw [fract_neg_natCast_div hl.1 hl.2, ofReal_bernoulliFun_eq_eval, mul_comm]; push_cast; rfl

/-- At $n = 0$, $\widetilde{C}_{0,k}(0; a) = C_{0,k}(a)$. -/
theorem periodicTwistedBernoulli_eval_zero_zero (k : ℕ) (a : ℤ) :
    periodicTwistedBernoulli 0 k a 0 = twistedBernoulliZero 0 k a := by
  simp [periodicTwistedBernoulli_def, twistedBernoulliZero_def, twistedBernoulli_eq_sum]

/-- For $k > 0$ and $k \nmid a$, $\widetilde{C}_{1,k}(0; a) = C_{1,k}(a) - 1$. -/
theorem periodicTwistedBernoulli_eval_zero_one {k : ℕ} (hk : 0 < k) {a : ℤ} (ha : ¬ (k : ℤ) ∣ a) :
    periodicTwistedBernoulli 1 k a 0 = twistedBernoulliZero 1 k a - 1 := by
  rw [periodicTwistedBernoulli_def, twistedBernoulliZero_def, twistedBernoulli_eq_sum,
    ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hk, Finset.sum_eq_sum_Ico_succ_bot hk]
  have hIco : ∑ l ∈ Finset.Ico 1 k, ((bernoulliFun 1 (Int.fract (0 - (l : ℝ) / k)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) =
      ∑ l ∈ Finset.Ico 1 k, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) *
        ((Polynomial.bernoulli 1).map (algebraMap ℚ ℂ)).eval (0 - (l : ℂ) / k) +
      ∑ l ∈ Finset.Ico 1 k, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Ico] at hl; rw [fract_neg_natCast_div hl.1 hl.2, bernoulliFun_one]
    simp only [Polynomial.bernoulli_one, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, eq_ratCast]; push_cast; ring
  rw [hIco, sum_Ico_exp_two_pi_I_mul_div_eq_neg_one hk ha]
  simp [bernoulliFun_one, Polynomial.bernoulli_one]; ring

/-- Exact discrepancy between $\widetilde{C}_{n,k}(0; a)$ and $C_{n,k}(a)$ for $k > 0$:
$\widetilde{C}_{n,k}(0; a) - C_{n,k}(a) = n \sum_{l=1}^{k-1} (-l/k)^{n-1} e^{2\pi i a l / k}$.
-/
theorem periodicTwistedBernoulli_eval_zero_sub_twistedBernoulliZero {n k : ℕ} (hk : 0 < k)
    (a : ℤ) : periodicTwistedBernoulli n k a 0 - twistedBernoulliZero n k a =
      (n : ℂ) * ∑ l ∈ Finset.Ico 1 k, (-(l : ℂ) / k) ^ (n - 1) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) := by
  rw [periodicTwistedBernoulli_def, twistedBernoulliZero_def, twistedBernoulli_eq_sum,
    ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hk, Finset.sum_eq_sum_Ico_succ_bot hk]
  have h0 : ((bernoulliFun n (Int.fract (0 - ((0 : ℕ) : ℝ) / k)) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((0 : ℕ) : ℂ) / k) =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((0 : ℕ) : ℂ) / k) *
        ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval (0 - ((0 : ℕ) : ℂ) / k) := by
    simp only [Nat.cast_zero, zero_div, sub_zero, Int.fract_zero, mul_zero, Complex.exp_zero,
      mul_one, one_mul]; rw [ofReal_bernoulliFun_eq_eval, Complex.ofReal_zero]
  rw [h0, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mem_Ico] at hl
  rw [fract_neg_natCast_div hl.1 hl.2, ofReal_bernoulliFun_eq_eval]
  have heval (q : ℚ) : algebraMap ℚ ℂ ((Polynomial.bernoulli n).eval q) =
      ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval (q : ℂ) := by
    rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂]; rfl
  have hev := congrArg (algebraMap ℚ ℂ) (Polynomial.bernoulli_eval_one_add n (-(l : ℚ) / k))
  rw [map_add, map_mul, map_natCast, map_pow, heval, heval] at hev; simp only [eq_ratCast] at hev
  push_cast at hev ⊢; rw [zero_sub, sub_eq_add_neg (1 : ℂ), ← neg_div, hev]; ring

/-- Uniform bound on `periodicTwistedBernoulli n k a`: there exists $C \in \mathbb{R}$ such that
$\|\widetilde{C}_{n,k}(x; a)\| \le C$ for all $x \in \mathbb{R}$. -/
theorem norm_periodicTwistedBernoulli_le (n k : ℕ) (a : ℤ) :
    ∃ C : ℝ, ∀ x : ℝ, ‖periodicTwistedBernoulli n k a x‖ ≤ C := by
  obtain ⟨M, hM⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuous_bernoulliFun n).continuousOn
  refine ⟨(k : ℝ) * max M 0, fun x ↦ (norm_sum_le _ _).trans ?_⟩
  calc ∑ l ∈ Finset.range k, ‖((bernoulliFun n (Int.fract (x - (l : ℝ) / k)) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k)‖
      ≤ ∑ _l ∈ Finset.range k, max M 0 := Finset.sum_le_sum fun l _ ↦ by
          rw [norm_mul, Complex.norm_real, show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) *
            (l : ℂ) / k = ((2 * Real.pi * (a : ℝ) * (l : ℝ) / k : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact (hM _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩).trans (le_max_left M 0)
    _ = (k : ℝ) * max M 0 := by simp

end BasicAPI

/-! ### 3. Formal exponential generating functions and low-degree vanishing -/

section GeneratingFunctions

private lemma twistedBernoulli_egf_eq_sum_bernoulli (k : ℕ) (a : ℤ) (x : ℂ) :
    (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * twistedBernoulli n k a x) =
      ∑ l ∈ Finset.range k, PowerSeries.C (rootOfUnity k a ^ l) * PowerSeries.mk fun n ↦
        (n.factorial : ℂ)⁻¹ *
          ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval (x - (l : ℂ) / k) := by
  ext n; simp only [PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul]
  rw [twistedBernoulli_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [exp_two_pi_I_mul_div_eq_pow]; ring

private lemma bernoulli_egf_mul_exp_sub_one (t : ℂ) :
    (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ *
        ((Polynomial.bernoulli n).map (algebraMap ℚ ℂ)).eval t) * (PowerSeries.exp ℂ - 1) =
    PowerSeries.X * PowerSeries.rescale t (PowerSeries.exp ℂ) := by
  convert Polynomial.bernoulli_generating_function t using 3
  ext n; simp only [Algebra.smul_def, map_mul, Polynomial.aeval_def, Polynomial.eval_map]; simp

/-- Formal exponential generating function for `twistedBernoulli` (matching the uncancelled
generating-series identity in the source):
$(e^X - 1)(e^{2\pi i a/k} e^{-X/k} - 1) \sum_{n=0}^{\infty} C_{n,k}(x; a)\frac{X^n}{n!}
= X e^{x X}(e^{-X} - 1)$ for $k > 0$. -/
theorem twistedBernoulli_egf_formal {k : ℕ} (hk : 0 < k) (a : ℤ) (x : ℂ) :
    (PowerSeries.exp ℂ - 1) *
      (PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / k)) *
        PowerSeries.rescale (-(k : ℂ)⁻¹) (PowerSeries.exp ℂ) - 1) *
      (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * twistedBernoulli n k a x) =
    PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℂ) *
      (PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) - 1) := by
  let F : PowerSeries ℂ := PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * twistedBernoulli n k a x
  let u : PowerSeries ℂ :=
    PowerSeries.C (rootOfUnity k a) * PowerSeries.rescale (-(k : ℂ)⁻¹) (PowerSeries.exp ℂ)
  have hu_pow (l : ℕ) : u ^ l = PowerSeries.C (rootOfUnity k a ^ l) *
      PowerSeries.rescale (-(l : ℂ) / k) (PowerSeries.exp ℂ) := by
    dsimp only [u]; rw [mul_pow, ← map_pow, ← map_pow, PowerSeries.exp_pow_eq_rescale_exp,
      PowerSeries.rescale_rescale, show (l : ℂ) * -(k : ℂ)⁻¹ = -(l : ℂ) / k by ring]
  have huk : u ^ k = PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) := by
    rw [hu_pow, rootOfUnity_pow_eq_one hk a, map_one, one_mul, neg_div,
      div_self (Nat.cast_ne_zero.mpr hk.ne')]
  have hF_mul : F * (PowerSeries.exp ℂ - 1) =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℂ) * ∑ l ∈ Finset.range k, u ^ l := by
    dsimp only [F]; rw [twistedBernoulli_egf_eq_sum_bernoulli, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_assoc, bernoulli_egf_mul_exp_sub_one, sub_eq_add_neg,
      ← PowerSeries.exp_mul_exp_eq_exp_add, hu_pow, neg_div]; ring
  calc (PowerSeries.exp ℂ - 1) * (u - 1) * F = (u - 1) * (F * (PowerSeries.exp ℂ - 1)) := by ring
    _ = PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℂ) *
          ((∑ l ∈ Finset.range k, u ^ l) * (u - 1)) := by rw [hF_mul]; ring
    _ = PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℂ) *
          (PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) - 1) := by rw [geom_sum_mul, huk]

/-- Simplified formal exponential generating function for `twistedBernoulli` after cancelling
$e^X - 1$:
$(e^{2\pi i a/k} e^{-X/k} - 1) \sum_{n=0}^{\infty} C_{n,k}(x; a)\frac{X^n}{n!}
= -X e^{(x - 1) X}$ for $k > 0$. -/
theorem twistedBernoulli_egf_formal_simplified {k : ℕ} (hk : 0 < k) (a : ℤ) (x : ℂ) :
    (PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / k)) *
        PowerSeries.rescale (-(k : ℂ)⁻¹) (PowerSeries.exp ℂ) - 1) *
      (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * twistedBernoulli n k a x) =
    -PowerSeries.X * PowerSeries.rescale (x - 1) (PowerSeries.exp ℂ) := by
  refine mul_left_cancel₀ (fun h ↦ by have h1 := congrArg (PowerSeries.coeff 1) h; simp at h1 :
      PowerSeries.exp ℂ - 1 ≠ 0) ?_
  have hsub : PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) - 1 =
      -(PowerSeries.exp ℂ - 1) * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) := by
    have hinv : PowerSeries.exp ℂ * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ) = 1 := by
      simpa using PowerSeries.exp_mul_exp_eq_exp_add (1 : ℂ) (-1)
    linear_combination hinv
  rw [← mul_assoc, twistedBernoulli_egf_formal hk a x, hsub]
  calc PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp ℂ) *
          (-(PowerSeries.exp ℂ - 1) * PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ))
      = (PowerSeries.exp ℂ - 1) * (-PowerSeries.X * (PowerSeries.rescale x (PowerSeries.exp ℂ) *
          PowerSeries.rescale (-1 : ℂ) (PowerSeries.exp ℂ))) := by ring
    _ = (PowerSeries.exp ℂ - 1) * (-PowerSeries.X * PowerSeries.rescale (x - 1)
          (PowerSeries.exp ℂ)) := by rw [PowerSeries.exp_mul_exp_eq_exp_add, ← sub_eq_add_neg]

/-- Unit-inversion form of the formal exponential generating function for `twistedBernoulli` when
$k > 0$ and $k \nmid a$. -/
theorem twistedBernoulli_egf_eq_mul_inv {k : ℕ} (hk : 0 < k) {a : ℤ} (ha : ¬ (k : ℤ) ∣ a)
    (x : ℂ) :
    (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * twistedBernoulli n k a x) =
      (-PowerSeries.X * PowerSeries.rescale (x - 1) (PowerSeries.exp ℂ)) *
        (PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / k)) *
          PowerSeries.rescale (-(k : ℂ)⁻¹) (PowerSeries.exp ℂ) - 1)⁻¹ := by
  have hc : PowerSeries.constantCoeff
      (PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / k)) *
        PowerSeries.rescale (-(k : ℂ)⁻¹) (PowerSeries.exp ℂ) - 1) ≠ 0 := by
    simp only [map_sub, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_C, ↓reduceIte, PowerSeries.coeff_rescale, pow_zero, PowerSeries.coeff_exp,
      Nat.factorial_zero, Nat.cast_one, div_one, map_one, mul_one]
    exact sub_ne_zero.mpr (rootOfUnity_ne_one hk ha)
  rw [← twistedBernoulli_egf_formal_simplified hk a x, mul_comm, ← mul_assoc,
    PowerSeries.inv_mul_cancel _ hc, one_mul]

private lemma multinomial_univ_cons {k i j : ℕ} {x : Fin k → ℕ} (hx : ∑ r : Fin k, x r = j) :
    Nat.multinomial (Finset.univ : Finset (Fin (k + 1))) (Fin.cons (α := fun _ ↦ ℕ) i x) =
      (i + j).choose i * Nat.multinomial (Finset.univ : Finset (Fin k)) x := by
  let y : Fin (k + 1) → ℕ := Fin.cons i x; change Nat.multinomial Finset.univ y = _
  refine Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos i) (Finset.prod_pos
    (s := (Finset.univ : Finset (Fin k))) fun r _ ↦ Nat.factorial_pos (x r))) ?_
  have h1 := Nat.multinomial_spec (Finset.univ : Finset (Fin (k + 1))) y
  have h2 := Nat.multinomial_spec (Finset.univ : Finset (Fin k)) x
  rw [show (∏ r : Fin (k + 1), (y r).factorial) = i.factorial * ∏ r : Fin k, (x r).factorial by
      rw [Fin.prod_univ_succ]; rfl,
    show (∑ r : Fin (k + 1), y r) = i + j by rw [Fin.sum_univ_succ, ← hx]; rfl] at h1
  rw [hx] at h2
  have hch : (i + j).choose i * i.factorial * j.factorial = (i + j).factorial := by
    rw [Nat.choose_symm_add]; exact Nat.add_choose_mul_factorial_mul_factorial i j
  calc (i.factorial * ∏ r : Fin k, (x r).factorial) * Nat.multinomial Finset.univ y
      = (i + j).choose i * i.factorial * j.factorial := h1.trans hch.symm
    _ = (i.factorial * ∏ r : Fin k, (x r).factorial) *
          ((i + j).choose i * Nat.multinomial Finset.univ x) := by rw [← h2]; ring

private lemma sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] (k n : ℕ)
    (F : (Fin (k + 1) → ℕ) → M) :
    ∑ l ∈ Finset.Nat.antidiagonalTuple (k + 1) n, F l = ∑ p ∈ Finset.antidiagonal n,
      ∑ x ∈ Finset.Nat.antidiagonalTuple k p.2, F (Fin.cons p.1 x) := by
  refine (Finset.sum_bij (fun s _ ↦ Fin.cons (α := fun _ ↦ ℕ) s.1.1 s.2) ?_ ?_ ?_
    fun _ _ ↦ rfl).symm.trans (Finset.sum_sigma (Finset.antidiagonal n)
      (fun p ↦ Finset.Nat.antidiagonalTuple k p.2) (fun s ↦ F (Fin.cons s.1.1 s.2)))
  · rintro ⟨⟨i, j⟩, x⟩ hs
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hs
    rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ, Fin.cons_zero]
    exact by change i + ∑ r : Fin k, x r = n; rw [hs.2, hs.1]
  · rintro ⟨⟨i₁, j₁⟩, x₁⟩ hs₁ ⟨⟨i₂, j₂⟩, x₂⟩ hs₂ heq
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hs₁ hs₂
    obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp heq; obtain rfl := hs₁.2.symm.trans hs₂.2; rfl
  · intro l hl; rw [Finset.Nat.mem_antidiagonalTuple] at hl
    refine ⟨⟨(l 0, ∑ r : Fin k, l r.succ), Fin.tail l⟩, ?_, Fin.cons_self_tail l⟩
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple]
    exact ⟨by simpa [Fin.sum_univ_succ] using hl, rfl⟩

private lemma prod_egf_eq_mk_multinomial (r : ℕ) (f : Fin r → ℕ → ℂ) :
    (∏ p : Fin r, PowerSeries.mk fun m ↦ (m.factorial : ℂ)⁻¹ * f p m) =
      PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * ∑ l ∈ Finset.Nat.antidiagonalTuple r n,
        (Nat.multinomial Finset.univ l : ℂ) * ∏ p : Fin r, f p (l p) := by
  ext n; rw [PowerSeries.coeff_mk, eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero n))]
  induction r generalizing n with
  | zero => cases n <;> simp [Finset.Nat.antidiagonalTuple_zero_succ]
  | succ r ih =>
    rw [Fin.prod_univ_succ, PowerSeries.coeff_mul, Finset.mul_sum, sum_antidiagonalTuple_succ]
    refine Finset.sum_congr rfl fun p hp ↦ ?_; rcases p with ⟨i, j⟩
    obtain rfl : i + j = n := Finset.mem_antidiagonal.mp hp
    have hch : ((i + j).choose i : ℂ) * (i.factorial : ℂ) * (j.factorial : ℂ) =
        ((i + j).factorial : ℂ) := by
      rw [Nat.choose_symm_add]; exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
    have hfac : ((i + j).factorial : ℂ) * (i.factorial : ℂ)⁻¹ = ((i + j).choose i : ℂ) *
        (j.factorial : ℂ) := by
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)]; rw [← hch]; ring
    rw [PowerSeries.coeff_mk, show ((i + j).factorial : ℂ) * ((i.factorial : ℂ)⁻¹ * f 0 i *
        PowerSeries.coeff j (∏ q : Fin r, PowerSeries.mk fun m ↦ (m.factorial : ℂ)⁻¹ *
          f q.succ m)) = ((i + j).choose i : ℂ) * f 0 i * ((j.factorial : ℂ) *
            PowerSeries.coeff j (∏ q : Fin r, PowerSeries.mk fun m ↦ (m.factorial : ℂ)⁻¹ *
              f q.succ m)) by rw [← mul_assoc, ← mul_assoc, hfac]; ring,
      ih (fun q ↦ f q.succ) j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hprod : (∏ q : Fin (r + 1), f q (Fin.cons (α := fun _ ↦ ℕ) i x q)) =
        f 0 i * ∏ q : Fin r, f q.succ (x q) := by rw [Fin.prod_univ_succ]; rfl
    rw [multinomial_univ_cons (Finset.Nat.mem_antidiagonalTuple.mp hx), hprod, Nat.cast_mul]; ring

private lemma rescale_C (r c : ℂ) : PowerSeries.rescale r (PowerSeries.C c) = PowerSeries.C c := by
  ext n; cases n <;> simp

private lemma twistedBernoulliStar_egf_mul {k : ℕ} (hk : 0 < k) {a : ℤ} (ha : ¬ (k : ℤ) ∣ a) :
    (PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / k)) *
        PowerSeries.rescale (-(a : ℂ) / k) (PowerSeries.exp ℂ) - 1) *
      (PowerSeries.mk fun m ↦ (m.factorial : ℂ)⁻¹ * twistedBernoulliStar m k a) =
    -PowerSeries.X * PowerSeries.rescale (-(a : ℂ)) (PowerSeries.exp ℂ) := by
  have ha0 : (a : ℂ) ≠ 0 := fun h ↦ ha ((by exact_mod_cast h : a = 0) ▸ dvd_zero _)
  let E0 : PowerSeries ℂ := PowerSeries.mk fun m ↦ (m.factorial : ℂ)⁻¹ * twistedBernoulliZero m k a
  let Fa : PowerSeries ℂ := PowerSeries.mk fun m ↦ (m.factorial : ℂ)⁻¹ * twistedBernoulliStar m k a
  have hres : PowerSeries.rescale (a : ℂ) E0 = PowerSeries.C (a : ℂ) * Fa := by
    ext m; cases m with
    | zero => simp [E0, Fa, twistedBernoulliZero_zero_of_not_dvd hk ha]
    | succ m => simp only [E0, Fa, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
        PowerSeries.coeff_C_mul, twistedBernoulliStar_of_pos (Nat.succ_pos m), Nat.succ_sub_one,
        pow_succ']; ring
  have hsimp :=
    congrArg (PowerSeries.rescale (a : ℂ)) (twistedBernoulli_egf_formal_simplified hk a 0)
  simp only [map_mul, map_sub, map_one, map_neg, rescale_C, PowerSeries.rescale_rescale,
    PowerSeries.rescale_X, zero_sub, show (-(k : ℂ)⁻¹ * (a : ℂ)) = -(a : ℂ) / k by ring,
    show ((-1 : ℂ) * (a : ℂ)) = -(a : ℂ) by ring] at hsimp
  change (PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / k)) *
      PowerSeries.rescale (-(a : ℂ) / k) (PowerSeries.exp ℂ) - 1) * PowerSeries.rescale (a : ℂ) E0 =
    -(PowerSeries.C (a : ℂ) * PowerSeries.X) * PowerSeries.rescale (-(a : ℂ)) (PowerSeries.exp ℂ)
    at hsimp
  rw [hres] at hsimp
  refine mul_left_cancel₀ (fun h ↦ ha0 (by simpa using congrArg PowerSeries.constantCoeff h) :
    PowerSeries.C (a : ℂ) ≠ 0) ?_; linear_combination hsimp

private lemma twistedBernoulliStar_egf_mul_uncancelled {k : ℕ} (hk : 0 < k) {a : ℤ}
    (ha : ¬ (k : ℤ) ∣ a) :
    (PowerSeries.rescale (a : ℂ) (PowerSeries.exp ℂ) - 1) *
      (PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) / k)) *
        PowerSeries.rescale (-(a : ℂ) / k) (PowerSeries.exp ℂ) - 1) *
      (PowerSeries.mk fun m ↦ (m.factorial : ℂ)⁻¹ * twistedBernoulliStar m k a) =
    PowerSeries.X * (PowerSeries.rescale (-(a : ℂ)) (PowerSeries.exp ℂ) - 1) := by
  have h1 := twistedBernoulliStar_egf_mul hk ha
  have hinv : PowerSeries.rescale (a : ℂ) (PowerSeries.exp ℂ) *
      PowerSeries.rescale (-(a : ℂ)) (PowerSeries.exp ℂ) = 1 := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, add_neg_cancel, PowerSeries.rescale_zero_apply,
      PowerSeries.constantCoeff_exp, map_one]
  linear_combination
    (PowerSeries.rescale (a : ℂ) (PowerSeries.exp ℂ) - 1) * h1 - PowerSeries.X * hinv

/-- Formal exponential generating function for `mvTwistedBernoulliStar` (simplified form):
for $k > 0$ and $k \nmid A_p$ for all $p$,
$\prod_{p=1}^r (e^{2\pi i A_p/k} e^{-A_p X/k} - 1) \sum_{n=0}^{\infty} C^*_{n,k}(A)\frac{X^n}{n!}
= \prod_{p=1}^r (-X e^{-A_p X})$. -/
theorem mvTwistedBernoulliStar_egf_formal {r k : ℕ} (hk : 0 < k) {A : Fin r → ℤ}
    (hA : ∀ p : Fin r, ¬ (k : ℤ) ∣ A p) :
    (∏ p : Fin r, (PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I * (A p : ℂ) / k)) *
        PowerSeries.rescale (-(A p : ℂ) / k) (PowerSeries.exp ℂ) - 1)) *
      (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * mvTwistedBernoulliStar n k A) =
    ∏ p : Fin r, (-PowerSeries.X * PowerSeries.rescale (-(A p : ℂ)) (PowerSeries.exp ℂ)) := by
  have hG : (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * mvTwistedBernoulliStar n k A) =
      ∏ p : Fin r, PowerSeries.mk fun m ↦ (m.factorial : ℂ)⁻¹ * twistedBernoulliStar m k (A p) :=
    (prod_egf_eq_mk_multinomial r (fun p m ↦ twistedBernoulliStar m k (A p))).symm
  rw [hG, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ twistedBernoulliStar_egf_mul hk (hA p)

/-- Uncancelled formal exponential generating function for `mvTwistedBernoulliStar` matching the
source generating product:
$\prod_{p=1}^r (e^{A_p X} - 1)(e^{2\pi i A_p/k} e^{-A_p X/k} - 1)
\sum_{n=0}^{\infty} C^*_{n,k}(A)\frac{X^n}{n!}
= \prod_{p=1}^r X (e^{-A_p X} - 1)$. -/
theorem mvTwistedBernoulliStar_egf_formal_uncancelled {r k : ℕ} (hk : 0 < k) {A : Fin r → ℤ}
    (hA : ∀ p : Fin r, ¬ (k : ℤ) ∣ A p) :
    (∏ p : Fin r, ((PowerSeries.rescale (A p : ℂ) (PowerSeries.exp ℂ) - 1) *
          (PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I * (A p : ℂ) / k)) *
            PowerSeries.rescale (-(A p : ℂ) / k) (PowerSeries.exp ℂ) - 1))) *
      (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * mvTwistedBernoulliStar n k A) =
    ∏ p : Fin r, (PowerSeries.X * (PowerSeries.rescale (-(A p : ℂ)) (PowerSeries.exp ℂ) - 1)) := by
  have hG : (PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * mvTwistedBernoulliStar n k A) =
      ∏ p : Fin r, PowerSeries.mk fun m ↦ (m.factorial : ℂ)⁻¹ * twistedBernoulliStar m k (A p) :=
    (prod_egf_eq_mk_multinomial r (fun p m ↦ twistedBernoulliStar m k (A p))).symm
  rw [hG, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ twistedBernoulliStar_egf_mul_uncancelled hk (hA p)

/-- Low-degree vanishing of the multivariable star twisted Bernoulli coefficients:
$C^*_{j,k}(A) = 0$ whenever $j < r$. -/
@[simp, grind =]
theorem mvTwistedBernoulliStar_eq_zero_of_lt {r j k : ℕ} {A : Fin r → ℤ} (hj : j < r) :
    mvTwistedBernoulliStar j k A = 0 := by
  rw [mvTwistedBernoulliStar_def]; refine Finset.sum_eq_zero fun l hl ↦ ?_
  rw [Finset.Nat.mem_antidiagonalTuple] at hl
  have hex : ∃ p : Fin r, l p = 0 := by
    by_contra h; push Not at h
    have hge : ∑ _p : Fin r, 1 ≤ ∑ p : Fin r, l p :=
      Finset.sum_le_sum fun p _ ↦ Nat.pos_of_ne_zero (h p)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, hl]
      at hge; omega
  rcases hex with ⟨p, hp⟩
  rw [Finset.prod_eq_zero (Finset.mem_univ p) (by rw [hp, twistedBernoulliStar_zero]), mul_zero]

/-- Closed-form evaluation at the diagonal index $j = r$: for $k > 0$ and $k \nmid A_p$ for all
$p$, $C^*_{r,k}(A) = r! \prod_{p=1}^r (1 - e^{2\pi i A_p/k})^{-1}$. -/
theorem mvTwistedBernoulliStar_self {r k : ℕ} (hk : 0 < k) {A : Fin r → ℤ}
    (hA : ∀ p : Fin r, ¬ (k : ℤ) ∣ A p) :
    mvTwistedBernoulliStar r k A = (r.factorial : ℂ) *
      ∏ p : Fin r, (-(Complex.exp (2 * Real.pi * Complex.I * (A p : ℂ) / k) - 1)⁻¹) := by
  let G : PowerSeries ℂ :=
    PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ * mvTwistedBernoulliStar n k A
  let P : PowerSeries ℂ := ∏ p : Fin r, (PowerSeries.C (Complex.exp (2 * Real.pi * Complex.I *
    (A p : ℂ) / k)) * PowerSeries.rescale (-(A p : ℂ) / k) (PowerSeries.exp ℂ) - 1)
  have hcoeff := congrArg (PowerSeries.coeff r) (mvTwistedBernoulliStar_egf_formal hk hA)
  change PowerSeries.coeff r (P * G) = _ at hcoeff
  have hLHS : PowerSeries.coeff r (P * G) =
      PowerSeries.constantCoeff P * PowerSeries.coeff r G := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff]
    · intro i hi _; rw [Finset.mem_range_succ_iff] at hi
      simp [G, mvTwistedBernoulliStar_eq_zero_of_lt (by omega : r - i < r)]
    · simp
  have hP0 : PowerSeries.constantCoeff P =
      ∏ p : Fin r, (Complex.exp (2 * Real.pi * Complex.I * (A p : ℂ) / k) - 1) := by
    simp only [P, map_prod, map_sub, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_C, ↓reduceIte, PowerSeries.coeff_rescale, pow_zero, PowerSeries.coeff_exp,
      Nat.factorial_zero, Nat.cast_one, div_one, map_one, mul_one]
  have hRHS : PowerSeries.coeff r (∏ p : Fin r, (-PowerSeries.X *
      PowerSeries.rescale (-(A p : ℂ)) (PowerSeries.exp ℂ))) = (-1 : ℂ) ^ r := by
    rw [show (∏ p : Fin r, (-PowerSeries.X * PowerSeries.rescale (-(A p : ℂ))
        (PowerSeries.exp ℂ))) = (PowerSeries.C ((-1 : ℂ) ^ r) * ∏ p : Fin r, PowerSeries.rescale
          (-(A p : ℂ)) (PowerSeries.exp ℂ)) * PowerSeries.X ^ r by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        show (-PowerSeries.X : PowerSeries ℂ) = PowerSeries.C (-1 : ℂ) * PowerSeries.X by simp,
        mul_pow, ← map_pow]; ring]
    nth_rw 1 [← zero_add r]
    rw [PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [map_mul, map_prod, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_C, ↓reduceIte, PowerSeries.coeff_rescale, pow_zero, PowerSeries.coeff_exp,
      Nat.factorial_zero, Nat.cast_one, div_one, map_one, mul_one, Finset.prod_const_one]
  have hP0_ne : PowerSeries.constantCoeff P ≠ 0 :=
    hP0 ▸ Finset.prod_ne_zero_iff.mpr fun p _ ↦ sub_ne_zero.mpr (rootOfUnity_ne_one hk (hA p))
  rw [hLHS, hRHS, show PowerSeries.coeff r G = (r.factorial : ℂ)⁻¹ * mvTwistedBernoulliStar r k A
    from PowerSeries.coeff_mk _ _] at hcoeff
  have hG_eq : mvTwistedBernoulliStar r k A =
      (r.factorial : ℂ) * ((-1 : ℂ) ^ r * (PowerSeries.constantCoeff P)⁻¹) := by
    have hfac : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    calc mvTwistedBernoulliStar r k A = (r.factorial : ℂ) * ((PowerSeries.constantCoeff P)⁻¹ *
          (PowerSeries.constantCoeff P * ((r.factorial : ℂ)⁻¹ *
            mvTwistedBernoulliStar r k A))) := by field_simp [hfac, hP0_ne]
      _ = (r.factorial : ℂ) * ((-1 : ℂ) ^ r * (PowerSeries.constantCoeff P)⁻¹) := by
          rw [hcoeff]; ring
  rw [hG_eq, hP0, ← Finset.prod_inv_distrib, show (-1 : ℂ) ^ r = ∏ _p : Fin r, (-1 : ℂ) by simp,
    ← Finset.prod_mul_distrib]; congr 1; exact Finset.prod_congr rfl fun p _ ↦ by ring

end GeneratingFunctions

/-! ### 4. Piecewise polynomial structure and repaired Theorem 2 -/

section TwistedEulerMaclaurin

private noncomputable def pieceTwistedBernoulli (n k j : ℕ) (a : ℤ) (x : ℝ) : ℂ :=
  ∑ l ∈ Finset.range k, ((bernoulliFun n (x - (l : ℝ) / k + if l ≤ j then 0 else 1) : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k)

private lemma continuous_pieceTwistedBernoulli (n k j : ℕ) (a : ℤ) :
    Continuous (pieceTwistedBernoulli n k j a) := by unfold pieceTwistedBernoulli; fun_prop

private lemma hasDerivAt_pieceTwistedBernoulli (n k j : ℕ) (a : ℤ) (x : ℝ) :
    HasDerivAt (pieceTwistedBernoulli (n + 1) k j a)
      ((n + 1 : ℂ) * pieceTwistedBernoulli n k j a x) x := by
  unfold pieceTwistedBernoulli; rw [Finset.mul_sum]; refine HasDerivAt.fun_sum fun l _ ↦ ?_
  have h1 : HasDerivAt (fun t : ℝ ↦ t - (l : ℝ) / k + if l ≤ j then (0 : ℝ) else 1) 1 x := by
    simpa using ((hasDerivAt_id' x).sub_const ((l : ℝ) / k)).add_const
      (if l ≤ j then (0 : ℝ) else 1)
  have hb := (((hasDerivAt_bernoulliFun (n + 1) (x - (l : ℝ) / k +
    if l ≤ j then 0 else 1)).comp x h1).ofReal_comp).mul_const
      (Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k))
  change HasDerivAt (fun t : ℝ ↦ ((bernoulliFun (n + 1) (t - (l : ℝ) / k +
      if l ≤ j then 0 else 1) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
        (a : ℂ) * (l : ℂ) / k)) _ x at hb
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one] at hb
  convert hb using 1; push_cast; ring

private lemma periodicTwistedBernoulli_eq_piece_on_Ico {n k j : ℕ} {a : ℤ} (hj : j < k)
    {x : ℝ} (hx : x ∈ Set.Ico ((j : ℝ) / k) (((j : ℝ) + 1) / k)) :
    periodicTwistedBernoulli n k a x = pieceTwistedBernoulli n k j a x := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le j) hj)
  refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mem_range] at hl
  suffices Int.fract (x - (l : ℝ) / k) = x - (l : ℝ) / k + if l ≤ j then 0 else 1 by rw [this]
  split_ifs with hlj
  · have h0 := sub_nonneg.mpr (le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlj)
      hk_pos.le) hx.1)
    have hjk : ((j : ℝ) + 1) / k ≤ 1 := (div_le_one hk_pos).mpr (mod_cast hj)
    have hl0 : 0 ≤ (l : ℝ) / k := div_nonneg (Nat.cast_nonneg l) hk_pos.le
    rw [add_zero]; exact Int.fract_eq_self.mpr ⟨h0, by linarith [hx.2]⟩
  · have hle : ((j : ℝ) + 1) / k ≤ (l : ℝ) / k :=
      div_le_div_of_nonneg_right (mod_cast (by omega : j + 1 ≤ l)) hk_pos.le
    have hlk : (l : ℝ) / k < 1 := (div_lt_one hk_pos).mpr (mod_cast hl)
    have hj0 : 0 ≤ (j : ℝ) / k := div_nonneg (Nat.cast_nonneg j) hk_pos.le
    exact Int.fract_eq_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2], ⟨-1, by push_cast; ring⟩⟩

private lemma periodicTwistedBernoulli_eq_piece_on_Icc {n k j : ℕ} {a : ℤ} (hn : n ≠ 1)
    (hj : j < k) {x : ℝ} (hx : x ∈ Set.Icc ((j : ℝ) / k) (((j : ℝ) + 1) / k)) :
    periodicTwistedBernoulli n k a x = pieceTwistedBernoulli n k j a x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le j) hj)
    refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mem_range] at hl
    suffices bernoulliFun n (Int.fract (((j : ℝ) + 1) / k - (l : ℝ) / k)) =
        bernoulliFun n (((j : ℝ) + 1) / k - (l : ℝ) / k + if l ≤ j then 0 else 1) by rw [this]
    split_ifs with hlj
    · have hpos : 0 < ((j : ℝ) + 1) / k - (l : ℝ) / k :=
        sub_pos.mpr (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_of_le hlj) hk_pos)
      have hjk : ((j : ℝ) + 1) / k ≤ 1 := (div_le_one hk_pos).mpr (mod_cast hj)
      have hl0 : 0 ≤ (l : ℝ) / k := div_nonneg (Nat.cast_nonneg l) hk_pos.le
      rcases lt_or_eq_of_le (show ((j : ℝ) + 1) / k - (l : ℝ) / k ≤ 1 by linarith) with h1 | h1
      · rw [add_zero, Int.fract_eq_self.mpr ⟨hpos.le, h1⟩]
      · rw [add_zero, h1, Int.fract_one, bernoulliFun_endpoints_eq_of_ne_one hn]
    · rcases eq_or_lt_of_le (by omega : j + 1 ≤ l) with hjeq | hjlt
      · rw [show ((j : ℝ) + 1) / k - (l : ℝ) / k = 0 by rw [← hjeq]; push_cast; ring,
          zero_add, Int.fract_zero, bernoulliFun_endpoints_eq_of_ne_one hn]
      · have hlt : ((j : ℝ) + 1) / k - (l : ℝ) / k < 0 :=
          sub_neg.mpr (div_lt_div_of_pos_right (mod_cast hjlt) hk_pos)
        have hlk : (l : ℝ) / k < 1 := (div_lt_one hk_pos).mpr (mod_cast hl)
        have hj0 : 0 < ((j : ℝ) + 1) / k := div_pos (by positivity) hk_pos
        have hfr : Int.fract (((j : ℝ) + 1) / k - (l : ℝ) / k) =
            ((j : ℝ) + 1) / k - (l : ℝ) / k + 1 :=
          Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨-1, by push_cast; ring⟩⟩
        rw [hfr]
  · exact periodicTwistedBernoulli_eq_piece_on_Ico hj ⟨hx.1, hlt⟩

private noncomputable def pieceConstOne (k j : ℕ) (a : ℤ) : ℂ :=
  ∑ l ∈ Finset.range k, (-(1 / 2 : ℂ) - (l : ℂ) / k + if l ≤ j then 0 else 1) *
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k)

private lemma pieceTwistedBernoulli_one_eq_const {k j : ℕ} (hk : 0 < k) {a : ℤ}
    (ha : ¬ (k : ℤ) ∣ a) (x : ℝ) : pieceTwistedBernoulli 1 k j a x = pieceConstOne k j a := by
  unfold pieceTwistedBernoulli pieceConstOne
  rw [show ∑ l ∈ Finset.range k, ((bernoulliFun 1 (x - (l : ℝ) / k + if l ≤ j then 0 else 1) :
        ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) = (x : ℂ) *
      ∑ l ∈ Finset.range k, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) +
      ∑ l ∈ Finset.range k, (-(1 / 2 : ℂ) - (l : ℂ) / k + if l ≤ j then 0 else 1) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [bernoulliFun_one]; split_ifs <;> · push_cast; ring,
    sum_range_exp_two_pi_I_mul_div_eq_zero hk ha, mul_zero, zero_add]

private lemma pieceConstOne_zero {k : ℕ} (hk : 0 < k) (a : ℤ) :
    pieceConstOne k 0 a = periodicTwistedBernoulli 1 k a 0 := by
  rw [pieceConstOne, periodicTwistedBernoulli_def, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot hk, Finset.sum_eq_sum_Ico_succ_bot hk]
  congr 1
  · simp [bernoulliFun_one]
  · refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mem_Ico] at hl
    rw [fract_neg_natCast_div hl.1 hl.2, bernoulliFun_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; push_cast; ring

private lemma pieceConstOne_sub_succ (k j : ℕ) (hj : j + 1 < k) (a : ℤ) :
    pieceConstOne k j a - pieceConstOne k (j + 1) a =
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((j + 1 : ℕ) : ℂ) / k) := by
  unfold pieceConstOne; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (j + 1)]
  · simp [show ¬ (j + 1 ≤ j) by omega]; ring
  · exact fun l _ hl ↦ by simp [show l ≤ j ↔ l ≤ j + 1 by omega]
  · exact fun hmem ↦ absurd (Finset.mem_range.mpr hj) hmem

private lemma pieceConstOne_sub_one {k : ℕ} (hk : 0 < k) {a : ℤ} (ha : ¬ (k : ℤ) ∣ a) :
    pieceConstOne k (k - 1) a = pieceConstOne k 0 a + 1 := by
  rw [add_comm]; refine eq_add_of_sub_eq ?_; unfold pieceConstOne
  rw [← Finset.sum_sub_distrib, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hk]
  simp only [Nat.zero_le, ↓reduceIte, add_zero, Nat.cast_zero, zero_div, sub_zero, mul_zero,
    Complex.exp_zero, mul_one, sub_self, zero_add]
  rw [show ∑ l ∈ Finset.Ico 1 k, ((-(1 / 2 : ℂ) - (l : ℂ) / k + if l ≤ k - 1 then 0 else 1) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) -
        (-(1 / 2 : ℂ) - (l : ℂ) / k + if l ≤ 0 then 0 else 1) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k)) =
      -∑ l ∈ Finset.Ico 1 k, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [Finset.mem_Ico] at hl; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : l ≤ k - 1) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]; ring,
    sum_Ico_exp_two_pi_I_mul_div_eq_neg_one hk ha, neg_neg]

private lemma Icc_div_subset_Icc_zero_one {k j : ℕ} (hj : j < k) :
    Set.Icc ((j : ℝ) / k) (((j : ℝ) + 1) / k) ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦
  ⟨(div_nonneg (Nat.cast_nonneg j) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)).le).trans hx.1,
    hx.2.trans ((div_le_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj))).mpr (mod_cast hj))⟩

private lemma intervalIntegrable_periodicTwistedBernoulli_sub {n k j : ℕ} (a : ℤ) (hj : j < k)
    {h : ℝ → ℂ} (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun x ↦ periodicTwistedBernoulli n k a x * h x)
      volume ((j : ℝ) / k) (((j + 1 : ℕ) : ℝ) / k) := by
  push_cast; have hle : (j : ℝ) / k ≤ ((j : ℝ) + 1) / k := by gcongr; linarith
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
  have hint := (((continuous_pieceTwistedBernoulli n k j a).continuousOn.mul
    (hh.mono (Icc_div_subset_Icc_zero_one hj))).intervalIntegrable_of_Icc (μ := volume) hle).def'
  rw [Set.uIoc_of_le hle] at hint
  refine (hint.mono_set Set.Ioo_subset_Ioc_self).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
  rw [Pi.mul_apply, periodicTwistedBernoulli_eq_piece_on_Ico hj ⟨hx.1.le, hx.2⟩]

private lemma integral_periodicTwistedBernoulli_mul_eq_sum {n k : ℕ} (hk : 0 < k) (a : ℤ)
    {h : ℝ → ℂ} (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, periodicTwistedBernoulli n k a x * h x) = ∑ j ∈ Finset.range k,
      ∫ x in ((j : ℝ) / k)..(((j : ℝ) + 1) / k), pieceTwistedBernoulli n k j a x * h x := by
  have hsum := sum_integral_adjacent_intervals (a := fun j : ℕ ↦ (j : ℝ) / k) (n := k)
    (μ := volume) (f := fun x ↦ periodicTwistedBernoulli n k a x * h x)
    (fun j hj ↦ intervalIntegrable_periodicTwistedBernoulli_sub a hj hh)
  simp only [Nat.cast_zero, zero_div, div_self (Nat.cast_ne_zero.mpr hk.ne' : (k : ℝ) ≠ 0),
    Nat.cast_add, Nat.cast_one] at hsum
  rw [← hsum]; refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
  refine integral_congr_Ioo_of_le (by gcongr; linarith) fun x hx ↦ ?_
  rw [periodicTwistedBernoulli_eq_piece_on_Ico hj ⟨hx.1.le, hx.2⟩]

private lemma intervalIntegrable_periodicTwistedBernoulli_mul_shift {n k : ℕ} (hk : 0 < k)
    (a r : ℤ) {h : ℝ → ℂ} (hh : ContinuousOn h (Set.Icc (r : ℝ) ((r : ℝ) + 1))) :
    IntervalIntegrable (fun x ↦ periodicTwistedBernoulli n k a x * h x)
      volume (r : ℝ) ((r : ℝ) + 1) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ h (t + (r : ℝ))) (Set.Icc 0 1) :=
    hh.comp (by fun_prop) fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h01 := IntervalIntegrable.trans_iterate_Ico (a := fun j : ℕ ↦ (j : ℝ) / k)
    (f := fun t ↦ periodicTwistedBernoulli n k a t * h (t + (r : ℝ)))
    (m := 0) (n := k) (μ := volume) (Nat.zero_le k)
    (fun j hj ↦ intervalIntegrable_periodicTwistedBernoulli_sub (n := n) a hj.2 hcont)
  simp only [Nat.cast_zero, zero_div,
    div_self (Nat.cast_ne_zero.mpr hk.ne' : (k : ℝ) ≠ 0)] at h01
  have hr := h01.comp_add_right (-(r : ℝ))
  rw [sub_neg_eq_add, sub_neg_eq_add, zero_add, add_comm (1 : ℝ)] at hr
  convert hr using 1; ext x; rw [← sub_eq_add_neg, sub_add_cancel,
    show x - (r : ℝ) = x + ((-r : ℤ) : ℝ) by push_cast; ring, periodicTwistedBernoulli_add_intCast]

private lemma integral_periodicTwistedBernoulli_one_unit {k : ℕ} (hk : 0 < k) {a : ℤ}
    (ha : ¬ (k : ℤ) ∣ a) {u u' : ℝ → ℂ} (hu : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hu' : ContinuousOn u' (Set.Icc (0 : ℝ) 1))
    (hdu : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (u' x) x) :
    (∫ x in (0 : ℝ)..1, periodicTwistedBernoulli 1 k a x * u' x) =
      periodicTwistedBernoulli 1 k a 0 * (u 1 - u 0) + ∑ l ∈ Finset.Icc 1 k,
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) * u ((l : ℝ) / k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have hk' : (k : ℝ) ≠ 0 := hk_pos.ne'
  rw [integral_periodicTwistedBernoulli_mul_eq_sum hk a hu']
  have hpiece : ∀ j ∈ Finset.range k, (∫ x in ((j : ℝ) / k)..(((j : ℝ) + 1) / k),
        pieceTwistedBernoulli 1 k j a x * u' x) =
      pieceConstOne k j a * (u (((j + 1 : ℕ) : ℝ) / k) - u ((j : ℝ) / k)) := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    have hle : (j : ℝ) / k ≤ ((j : ℝ) + 1) / k := by gcongr; linarith
    have hsub := Icc_div_subset_Icc_zero_one hj
    have hcongr : (∫ x in ((j : ℝ) / k)..(((j : ℝ) + 1) / k), pieceTwistedBernoulli 1 k j a x *
        u' x) = pieceConstOne k j a * ∫ x in ((j : ℝ) / k)..(((j : ℝ) + 1) / k), u' x := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_congr fun x _ ↦ by rw [pieceTwistedBernoulli_one_eq_const hk ha]
    rw [hcongr, integral_eq_sub_of_hasDerivAt_of_le hle (hu.mono hsub)
      (fun x hx ↦ hdu x ⟨(div_nonneg (Nat.cast_nonneg j) hk_pos.le).trans_lt hx.1,
        hx.2.trans_le ((div_le_one hk_pos).mpr (mod_cast hj))⟩)
      (hu'.mono (by rw [Set.uIcc_of_le hle]; exact hsub)).intervalIntegrable]; push_cast; rfl
  rw [Finset.sum_congr rfl hpiece]; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [Finset.sum_range_succ (f := fun j ↦ pieceConstOne (k' + 1) j a *
      u (((j + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ))), Finset.sum_range_succ' (f := fun j ↦
      pieceConstOne (k' + 1) j a * u ((j : ℝ) / ((k' + 1 : ℕ) : ℝ))), Nat.cast_zero, zero_div]
  have h1 : (((k' + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) = 1 := div_self hk'
  have hlast : pieceConstOne (k' + 1) k' a = periodicTwistedBernoulli 1 (k' + 1) a 0 + 1 := by
    have hp : pieceConstOne (k' + 1) k' a = pieceConstOne (k' + 1) ((k' + 1) - 1) a := by simp
    rw [hp, pieceConstOne_sub_one hk ha, pieceConstOne_zero hk]
  have hIcc : ∑ l ∈ Finset.Icc 1 (k' + 1), Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) *
          (l : ℂ) / ((k' + 1 : ℕ) : ℂ)) * u ((l : ℝ) / ((k' + 1 : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range k', Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((j + 1 : ℕ) : ℂ) /
        ((k' + 1 : ℕ) : ℂ)) * u (((j + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) + u 1 := by
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k'), exp_two_pi_I_mul_div_eq_pow,
      rootOfUnity_pow_eq_one hk, one_mul, h1]; congr 1
    symm; refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
    intro l hl; rw [Finset.mem_Icc] at hl; exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
  have hmid : (∑ j ∈ Finset.range k', pieceConstOne (k' + 1) j a *
          u (((j + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) - ∑ j ∈ Finset.range k',
          pieceConstOne (k' + 1) (j + 1) a * u (((j + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ))) =
      ∑ j ∈ Finset.range k', Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * ((j + 1 : ℕ) : ℂ) /
        ((k' + 1 : ℕ) : ℂ)) * u (((j + 1 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← sub_mul, pieceConstOne_sub_succ (k' + 1) j (Nat.succ_lt_succ (Finset.mem_range.mp hj))]
  rw [hlast, pieceConstOne_zero hk a, h1, hIcc, ← hmid]; ring

private lemma integral_periodicTwistedBernoulli_succ_unit {q k : ℕ} (hq : 1 ≤ q) (hk : 0 < k)
    (a : ℤ) {u u' : ℝ → ℂ} (hu : ContinuousOn u (Set.Icc (0 : ℝ) 1))
    (hu' : ContinuousOn u' (Set.Icc (0 : ℝ) 1))
    (hdu : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (u' x) x) :
    ((q : ℂ) + 1) * (∫ x in (0 : ℝ)..1, periodicTwistedBernoulli q k a x * u x) =
      periodicTwistedBernoulli (q + 1) k a 0 * (u 1 - u 0) -
        ∫ x in (0 : ℝ)..1, periodicTwistedBernoulli (q + 1) k a x * u' x := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have hk' : (k : ℝ) ≠ 0 := hk_pos.ne'
  rw [integral_periodicTwistedBernoulli_mul_eq_sum hk a hu,
    integral_periodicTwistedBernoulli_mul_eq_sum hk a hu', Finset.mul_sum]
  have hpiece : ∀ j ∈ Finset.range k, ((q : ℂ) + 1) *
          (∫ x in ((j : ℝ) / k)..(((j : ℝ) + 1) / k), pieceTwistedBernoulli q k j a x * u x) =
        periodicTwistedBernoulli (q + 1) k a (((j + 1 : ℕ) : ℝ) / k) * u (((j + 1 : ℕ) : ℝ) / k) -
          periodicTwistedBernoulli (q + 1) k a ((j : ℝ) / k) * u ((j : ℝ) / k) - ∫ x in
            ((j : ℝ) / k)..(((j : ℝ) + 1) / k), pieceTwistedBernoulli (q + 1) k j a x * u' x := by
    intro j hj; rw [Finset.mem_range] at hj
    have hle : (j : ℝ) / k ≤ ((j : ℝ) + 1) / k := by gcongr; linarith
    have hsub := Icc_div_subset_Icc_zero_one hj
    have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := (j : ℝ) / k)
      (b := ((j : ℝ) + 1) / k) (u := pieceTwistedBernoulli (q + 1) k j a)
      (u' := fun x ↦ ((q : ℂ) + 1) * pieceTwistedBernoulli q k j a x) (v := u) (v' := u')
      ((continuous_pieceTwistedBernoulli (q + 1) k j a).continuousOn)
      (by rw [Set.uIcc_of_le hle]; exact hu.mono hsub)
      (fun x _ ↦ hasDerivAt_pieceTwistedBernoulli q k j a x)
      (fun x hx ↦ by
        rw [min_eq_left hle, max_eq_right hle] at hx
        exact hdu x ⟨(div_nonneg (Nat.cast_nonneg j) hk_pos.le).trans_lt hx.1,
          hx.2.trans_le ((div_le_one hk_pos).mpr (mod_cast hj))⟩)
      ((continuous_const.mul (continuous_pieceTwistedBernoulli q k j a)).intervalIntegrable _ _)
      ((hu'.mono (by rw [Set.uIcc_of_le hle]; exact hsub)).intervalIntegrable)
    simp_rw [mul_assoc] at hibp; rw [intervalIntegral.integral_const_mul] at hibp
    rw [hibp, ← periodicTwistedBernoulli_eq_piece_on_Icc (by omega) hj ⟨le_rfl, hle⟩,
      ← periodicTwistedBernoulli_eq_piece_on_Icc (by omega) hj ⟨hle, le_rfl⟩]; push_cast; ring
  rw [Finset.sum_congr rfl hpiece, Finset.sum_sub_distrib, Finset.sum_range_sub
    (fun j : ℕ ↦ periodicTwistedBernoulli (q + 1) k a ((j : ℝ) / k) * u ((j : ℝ) / k)) k]
  simp only [Nat.cast_zero, zero_div, div_self hk']
  rw [show periodicTwistedBernoulli (q + 1) k a 1 = periodicTwistedBernoulli (q + 1) k a 0 by
    simpa using periodicTwistedBernoulli_add_one (q + 1) k a 0]; ring

private lemma integral_periodicTwistedBernoulli_shift {n k : ℕ} (a r : ℤ) (h : ℝ → ℂ) :
    (∫ x in (r : ℝ)..((r : ℝ) + 1), periodicTwistedBernoulli n k a x * h x) =
      ∫ t in (0 : ℝ)..1, periodicTwistedBernoulli n k a t * h (t + (r : ℝ)) := by
  rw [show (∫ t in (0 : ℝ)..1, periodicTwistedBernoulli n k a t * h (t + (r : ℝ))) =
      ∫ t in (0 : ℝ)..1, periodicTwistedBernoulli n k a (t + (r : ℝ)) * h (t + (r : ℝ)) from
    integral_congr fun t _ ↦ by rw [periodicTwistedBernoulli_add_intCast],
    integral_comp_add_right (fun x ↦ periodicTwistedBernoulli n k a x * h x) (r : ℝ),
    zero_add, add_comm (1 : ℝ) (r : ℝ)]

private lemma sum_Ico_int_eq_sum_range {M : Type*} [AddCommMonoid M] {m n : ℤ} (hmn : m ≤ n)
    (F : ℤ → M) :
    ∑ r ∈ Finset.Ico m n, F r = ∑ i ∈ Finset.range (n - m).toNat, F (m + (i : ℤ)) := by
  symm; refine Finset.sum_bij (fun i _ ↦ m + (i : ℤ)) (fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]
      have := Int.toNat_of_nonneg (sub_nonneg.mpr hmn); omega)
    (fun _ _ _ _ h ↦ by omega) (fun r hr ↦ by
      rw [Finset.mem_Ico] at hr; have := Int.toNat_of_nonneg (sub_nonneg.mpr hr.1)
      exact ⟨(r - m).toNat, Finset.mem_range.mpr (by omega), by omega⟩) (fun _ _ ↦ rfl)

private lemma sum_Ico_int_sub {m n : ℤ} (hmn : m ≤ n) (F : ℤ → ℂ) :
    ∑ r ∈ Finset.Ico m n, (F (r + 1) - F r) = F n - F m := by
  rw [sum_Ico_int_eq_sum_range hmn (fun r ↦ F (r + 1) - F r)]
  simp_rw [show ∀ i : ℕ, m + (i : ℤ) + 1 = m + ((i + 1 : ℕ) : ℤ) from fun i ↦ by push_cast; ring]
  rw [Finset.sum_range_sub (fun i : ℕ ↦ F (m + (i : ℤ))) (n - m).toNat,
    show m + ((n - m).toNat : ℤ) = n by have := Int.toNat_of_nonneg (sub_nonneg.mpr hmn); omega,
    Nat.cast_zero, add_zero]

private lemma integral_periodicTwistedBernoulli_Ico_split {q k : ℕ} (hk : 0 < k) (a : ℤ)
    {m n : ℤ} (hmn : m ≤ n) {h : ℝ → ℂ} (hh : ContinuousOn h (Set.Icc (m : ℝ) (n : ℝ))) :
    (∫ x in (m : ℝ)..(n : ℝ), periodicTwistedBernoulli q k a x * h x) = ∑ r ∈ Finset.Ico m n,
      ∫ x in (r : ℝ)..((r : ℝ) + 1), periodicTwistedBernoulli q k a x * h x := by
  set N : ℕ := (n - m).toNat
  have hN := Int.toNat_of_nonneg (sub_nonneg.mpr hmn)
  have hNR : (m : ℝ) + (N : ℝ) = (n : ℝ) := by exact_mod_cast (show m + (N : ℤ) = n by omega)
  have hadj := sum_integral_adjacent_intervals (a := fun i : ℕ ↦ (m : ℝ) + i) (n := N)
    (μ := volume) (f := fun x ↦ periodicTwistedBernoulli q k a x * h x) fun i hi ↦ by
      have hsub : Set.Icc ((m + (i : ℤ) : ℤ) : ℝ) (((m + (i : ℤ) : ℤ) : ℝ) + 1) ⊆
          Set.Icc (m : ℝ) (n : ℝ) := fun x hx ↦
        ⟨le_trans (by exact_mod_cast (by omega : m ≤ m + (i : ℤ))) hx.1,
         hx.2.trans (by exact_mod_cast (by omega : m + (i : ℤ) + 1 ≤ n))⟩
      simpa [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, add_assoc] using
        intervalIntegrable_periodicTwistedBernoulli_mul_shift (n := q) hk a (m + i) (hh.mono hsub)
  simp only [Nat.cast_zero, add_zero, hNR] at hadj; rw [← hadj, sum_Ico_int_eq_sum_range hmn]
  exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rw [add_assoc]

private lemma hasDerivAt_iteratedDerivWithin_shift {q j : ℕ} {m n r : ℤ} (hmn : m < n)
    (hr : r ∈ Finset.Ico m n) {f : ℝ → ℂ} (hf : ContDiffOn ℝ q f (Set.Icc (m : ℝ) (n : ℝ)))
    (hj : j < q) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ iteratedDerivWithin j f (Set.Icc (m : ℝ) (n : ℝ)) (s + (r : ℝ)))
      (iteratedDerivWithin (j + 1) f (Set.Icc (m : ℝ) (n : ℝ)) (t + (r : ℝ))) t := by
  rw [Finset.mem_Ico] at hr
  have hrn : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hr.2
  have hx : t + (r : ℝ) ∈ Set.Ioo (m : ℝ) (n : ℝ) :=
    ⟨lt_of_le_of_lt (Int.cast_le.mpr hr.1) (lt_add_of_pos_left (r : ℝ) ht.1),
      lt_of_lt_of_le (by linarith [ht.2]) hrn⟩
  have hdt : HasDerivAt (iteratedDerivWithin j f (Set.Icc (m : ℝ) (n : ℝ)))
      (iteratedDerivWithin (j + 1) f (Set.Icc (m : ℝ) (n : ℝ)) (t + (r : ℝ))) (t + (r : ℝ)) := by
    rw [iteratedDerivWithin_succ]
    exact ((hf.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hj)
      (uniqueDiffOn_Icc (Int.cast_lt.mpr hmn)) (t + (r : ℝ))
      (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hcomp := hdt.scomp t ((hasDerivAt_id' t).add_const (r : ℝ))
  change HasDerivAt (fun s ↦ iteratedDerivWithin j f (Set.Icc (m : ℝ) (n : ℝ)) (s + (r : ℝ)))
    _ t at hcomp; simpa only [one_smul] using hcomp

/-- Repaired twisted Euler–Maclaurin summation formula (`f` form):
for $q \ge 1$, $k > 0$, integers $m < n$, $a \in \mathbb{Z}$ with $k \nmid a$, and
$f \in C^q([m, n], \mathbb{C})$,
$$\sum_{r=m}^{n-1} \sum_{l=1}^k e^{2\pi i a l / k} f(r + l/k)
= \sum_{l=1}^q \frac{\widetilde{C}_{l,k}(0; a) (-1)^l}{l!}
    \bigl(f^{(l-1)}(n) - f^{(l-1)}(m)\bigr)
  + \frac{(-1)^{q+1}}{q!} \int_m^n \widetilde{C}_{q,k}(x; a) f^{(q)}(x)\, \mathrm{d}x.$$
-/
theorem theorem2_f {q k : ℕ} (hq : 1 ≤ q) (hk : 0 < k) {m n : ℤ} (hmn : m < n)
    {a : ℤ} (ha : ¬ (k : ℤ) ∣ a) {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ q f (Set.Icc (m : ℝ) (n : ℝ))) :
    ∑ r ∈ Finset.Ico m n, ∑ l ∈ Finset.Icc 1 k,
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) *
          f ((r : ℝ) + (l : ℝ) / k) =
      ∑ l ∈ Finset.Icc 1 q,
        periodicTwistedBernoulli l k a 0 * (-1 : ℂ) ^ l / (l.factorial : ℂ) *
          (iteratedDerivWithin (l - 1) f (Set.Icc (m : ℝ) (n : ℝ)) n -
           iteratedDerivWithin (l - 1) f (Set.Icc (m : ℝ) (n : ℝ)) m) +
        (-1 : ℂ) ^ (q + 1) / (q.factorial : ℂ) *
          ∫ x in (m : ℝ)..(n : ℝ),
            periodicTwistedBernoulli q k a x *
              iteratedDerivWithin q f (Set.Icc (m : ℝ) (n : ℝ)) x := by
  let s : Set ℝ := Set.Icc (m : ℝ) (n : ℝ)
  have hud : UniqueDiffOn ℝ s := uniqueDiffOn_Icc (Int.cast_lt.mpr hmn)
  have hsub_of : ∀ r ∈ Finset.Ico m n, Set.Icc (r : ℝ) ((r : ℝ) + 1) ⊆ s := fun r hr x hx ↦ by
    rw [Finset.mem_Ico] at hr
    exact ⟨(Int.cast_le.mpr hr.1).trans hx.1, hx.2.trans (by exact_mod_cast hr.2)⟩
  induction q, hq using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      tsub_self, iteratedDerivWithin_zero]
    have hf1 := hf.continuousOn_iteratedDerivWithin le_rfl hud
    have hstep : ∀ r ∈ Finset.Ico m n, (∫ x in (r : ℝ)..((r : ℝ) + 1),
          periodicTwistedBernoulli 1 k a x * iteratedDerivWithin 1 f s x) =
        periodicTwistedBernoulli 1 k a 0 * (f ((r : ℝ) + 1) - f (r : ℝ)) + ∑ l ∈ Finset.Icc 1 k,
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) / k) *
            f ((r : ℝ) + (l : ℝ) / k) := fun r hr ↦ by
      rw [integral_periodicTwistedBernoulli_shift]
      have hv := integral_periodicTwistedBernoulli_one_unit hk ha
        (u := fun t ↦ f (t + (r : ℝ))) (u' := fun t ↦ iteratedDerivWithin 1 f s (t + (r : ℝ)))
        ((hf.continuousOn.mono (hsub_of r hr)).comp (by fun_prop) fun _ ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        ((hf1.mono (hsub_of r hr)).comp (by fun_prop) fun _ ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        fun t ht ↦ by simpa using hasDerivAt_iteratedDerivWithin_shift hmn hr hf Nat.zero_lt_one ht
      rw [hv, zero_add, add_comm (1 : ℝ) (r : ℝ)]; congr 1
      exact Finset.sum_congr rfl fun l _ ↦ by rw [add_comm ((l : ℝ) / k) (r : ℝ)]
    rw [integral_periodicTwistedBernoulli_Ico_split hk a hmn.le hf1, Finset.sum_congr rfl hstep,
      Finset.sum_add_distrib, ← Finset.mul_sum, show ∑ r ∈ Finset.Ico m n, (f ((r : ℝ) + 1) -
        f (r : ℝ)) = f (n : ℝ) - f (m : ℝ) from by
          simpa using sum_Ico_int_sub hmn.le (fun r : ℤ ↦ f (r : ℝ))]; ring
  | succ q hq ih =>
    have hf_le := hf.of_le (Nat.cast_le.mpr (Nat.le_succ q))
    have hfq := hf.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr (Nat.le_succ q)) hud
    have hfq1 := hf.continuousOn_iteratedDerivWithin le_rfl hud
    have hstep : ∀ r ∈ Finset.Ico m n, ((q : ℂ) + 1) * (∫ x in (r : ℝ)..((r : ℝ) + 1),
          periodicTwistedBernoulli q k a x * iteratedDerivWithin q f s x) =
        periodicTwistedBernoulli (q + 1) k a 0 * (iteratedDerivWithin q f s ((r : ℝ) + 1) -
          iteratedDerivWithin q f s (r : ℝ)) - ∫ x in (r : ℝ)..((r : ℝ) + 1),
            periodicTwistedBernoulli (q + 1) k a x * iteratedDerivWithin (q + 1) f s x := by
      intro r hr
      rw [integral_periodicTwistedBernoulli_shift, integral_periodicTwistedBernoulli_shift]
      have hv := integral_periodicTwistedBernoulli_succ_unit hq hk a
        (u := fun t ↦ iteratedDerivWithin q f s (t + (r : ℝ)))
        (u' := fun t ↦ iteratedDerivWithin (q + 1) f s (t + (r : ℝ)))
        ((hfq.mono (hsub_of r hr)).comp (by fun_prop) fun _ ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        ((hfq1.mono (hsub_of r hr)).comp (by fun_prop) fun _ ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        fun t ht ↦ hasDerivAt_iteratedDerivWithin_shift hmn hr hf (Nat.lt_succ_self q) ht
      simpa [add_comm (1 : ℝ) (r : ℝ)] using hv
    have hibp_mn : ((q : ℂ) + 1) * (∫ x in (m : ℝ)..(n : ℝ), periodicTwistedBernoulli q k a x *
          iteratedDerivWithin q f s x) = periodicTwistedBernoulli (q + 1) k a 0 *
          (iteratedDerivWithin q f s (n : ℝ) - iteratedDerivWithin q f s (m : ℝ)) - ∫ x in
          (m : ℝ)..(n : ℝ), periodicTwistedBernoulli (q + 1) k a x *
            iteratedDerivWithin (q + 1) f s x := by
      rw [integral_periodicTwistedBernoulli_Ico_split hk a hmn.le hfq, Finset.mul_sum,
        Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← integral_periodicTwistedBernoulli_Ico_split hk a hmn.le hfq1,
        show ∑ r ∈ Finset.Ico m n, (iteratedDerivWithin q f s ((r : ℝ) + 1) -
          iteratedDerivWithin q f s (r : ℝ)) = iteratedDerivWithin q f s (n : ℝ) -
            iteratedDerivWithin q f s (m : ℝ) from by
          simpa using sum_Ico_int_sub hmn.le (fun r : ℤ ↦ iteratedDerivWithin q f s (r : ℝ))]
    have hq_ne : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
    have hqfac_ne : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hdiv : (-1 : ℂ) ^ (q + 1) / (q.factorial : ℂ) * (∫ x in (m : ℝ)..(n : ℝ),
          periodicTwistedBernoulli q k a x * iteratedDerivWithin q f s x) =
        periodicTwistedBernoulli (q + 1) k a 0 * (-1 : ℂ) ^ (q + 1) / ((q + 1).factorial : ℂ) *
            (iteratedDerivWithin q f s (n : ℝ) - iteratedDerivWithin q f s (m : ℝ)) +
          (-1 : ℂ) ^ (q + 1 + 1) / ((q + 1).factorial : ℂ) * ∫ x in (m : ℝ)..(n : ℝ),
            periodicTwistedBernoulli (q + 1) k a x * iteratedDerivWithin (q + 1) f s x := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hq_ne, hqfac_ne]; linear_combination (-1 : ℂ) ^ (q + 1) * hibp_mn
    rw [ih hf_le, hdiv, Finset.sum_Icc_succ_top (Nat.le_succ_of_le hq), Nat.add_sub_cancel]; ring

private lemma iteratedDerivWithin_comp_natCast_mul {k q : ℕ} (hk : 0 < k) {m n : ℤ} (hmn : m < n)
    {g : ℝ → ℂ} (hg : ContDiffOn ℝ q g (Set.Icc ((m * k : ℤ) : ℝ) ((n * k : ℤ) : ℝ)))
    {j : ℕ} (hj : j ≤ q) {x : ℝ} (hx : x ∈ Set.Icc (m : ℝ) (n : ℝ)) :
    iteratedDerivWithin j (fun t ↦ g ((k : ℝ) * t)) (Set.Icc (m : ℝ) (n : ℝ)) x =
      (k : ℂ) ^ j *
        iteratedDerivWithin j g (Set.Icc ((m * k : ℤ) : ℝ) ((n * k : ℤ) : ℝ)) ((k : ℝ) * x) := by
  let s₁ : Set ℝ := Set.Icc (m : ℝ) (n : ℝ)
  let s₂ : Set ℝ := Set.Icc ((m * k : ℤ) : ℝ) ((n * k : ℤ) : ℝ)
  change iteratedDerivWithin j (fun t ↦ g ((k : ℝ) * t)) s₁ x =
    (k : ℂ) ^ j * iteratedDerivWithin j g s₂ ((k : ℝ) * x)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hmaps : Set.MapsTo (fun t : ℝ ↦ (k : ℝ) * t) s₁ s₂ := fun t ht ↦ by
    simp only [s₂, Set.mem_Icc, Int.cast_mul, Int.cast_natCast]
    exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hus₁ : UniqueDiffOn ℝ s₁ := uniqueDiffOn_Icc (Int.cast_lt.mpr hmn)
  have hus₂ : UniqueDiffOn ℝ s₂ := uniqueDiffOn_Icc (by
    exact_mod_cast mul_lt_mul_of_pos_right hmn (by exact_mod_cast hk : (0 : ℤ) < k))
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have hj_le : j ≤ q := Nat.le_of_succ_le hj
    have hEqOn : s₁.EqOn (iteratedDerivWithin j (fun t ↦ g ((k : ℝ) * t)) s₁)
        (fun t ↦ (k : ℂ) ^ j * iteratedDerivWithin j g s₂ ((k : ℝ) * t)) := fun _ ht ↦ ih hj_le ht
    have hdiff_j := hg.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hj) hus₂ _ (hmaps hx)
    have hmul : HasDerivWithinAt (fun t : ℝ ↦ (k : ℝ) * t) (k : ℝ) s₁ x := by
      simpa using ((hasDerivWithinAt_id x s₁).const_mul (k : ℝ))
    have hcomp := hdiff_j.hasDerivWithinAt.scomp x hmul hmaps
    change HasDerivWithinAt (fun t ↦ iteratedDerivWithin j g s₂ ((k : ℝ) * t))
      ((k : ℝ) • derivWithin (iteratedDerivWithin j g s₂) s₂ ((k : ℝ) * x)) s₁ x at hcomp
    rw [Complex.real_smul, show ((k : ℝ) : ℂ) = (k : ℂ) from rfl] at hcomp
    rw [iteratedDerivWithin_succ, derivWithin_congr hEqOn (ih hj_le hx),
      (hcomp.const_mul ((k : ℂ) ^ j)).derivWithin (hus₁ x hx), iteratedDerivWithin_succ, pow_succ]
    ring

/-- Repaired twisted Euler–Maclaurin summation formula (`g` form):
for $q \ge 1$, $k > 0$, integers $m < n$, $a \in \mathbb{Z}$ with $k \nmid a$, and
$g \in C^q([mk, nk], \mathbb{C})$,
$$\sum_{r = mk+1}^{nk} e^{2\pi i a r / k} g(r)
= \sum_{l=1}^q \frac{\widetilde{C}_{l,k}(0; a) (-1)^l k^{l-1}}{l!}
    \bigl(g^{(l-1)}(nk) - g^{(l-1)}(mk)\bigr)
  + \frac{(-1)^{q+1} k^{q-1}}{q!}
    \int_{mk}^{nk} \widetilde{C}_{q,k}(x/k; a) g^{(q)}(x)\, \mathrm{d}x.$$
-/
theorem theorem2_g {q k : ℕ} (hq : 1 ≤ q) (hk : 0 < k) {m n : ℤ} (hmn : m < n)
    {a : ℤ} (ha : ¬ (k : ℤ) ∣ a) {g : ℝ → ℂ}
    (hg : ContDiffOn ℝ q g (Set.Icc ((m * k : ℤ) : ℝ) ((n * k : ℤ) : ℝ))) :
    ∑ r ∈ Finset.Ioc (m * (k : ℤ)) (n * (k : ℤ)),
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (r : ℂ) / k) * g (r : ℝ) =
      ∑ l ∈ Finset.Icc 1 q,
        periodicTwistedBernoulli l k a 0 * (-1 : ℂ) ^ l * (k : ℂ) ^ (l - 1) / (l.factorial : ℂ) *
          (iteratedDerivWithin (l - 1) g (Set.Icc ((m * k : ℤ) : ℝ) ((n * k : ℤ) : ℝ))
              ((n * k : ℤ) : ℝ) -
           iteratedDerivWithin (l - 1) g (Set.Icc ((m * k : ℤ) : ℝ) ((n * k : ℤ) : ℝ))
              ((m * k : ℤ) : ℝ)) +
        (-1 : ℂ) ^ (q + 1) * (k : ℂ) ^ (q - 1) / (q.factorial : ℂ) *
          ∫ x in ((m * k : ℤ) : ℝ)..((n * k : ℤ) : ℝ),
            periodicTwistedBernoulli q k a (x / k) *
              iteratedDerivWithin q g (Set.Icc ((m * k : ℤ) : ℝ) ((n * k : ℤ) : ℝ)) x := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have hk' : (k : ℝ) ≠ 0 := hk_pos.ne'
  let f : ℝ → ℂ := fun x ↦ g ((k : ℝ) * x)
  have hmaps : Set.MapsTo (fun x : ℝ ↦ (k : ℝ) * x) (Set.Icc (m : ℝ) (n : ℝ))
      (Set.Icc ((m * k : ℤ) : ℝ) ((n * k : ℤ) : ℝ)) := fun x hx ↦ by
    simp only [Set.mem_Icc, Int.cast_mul, Int.cast_natCast]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hf : ContDiffOn ℝ q f (Set.Icc (m : ℝ) (n : ℝ)) :=
    hg.comp (contDiff_const.mul contDiff_id).contDiffOn hmaps
  have hLHS : ∑ r ∈ Finset.Ioc (m * (k : ℤ)) (n * (k : ℤ)),
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (r : ℂ) / k) * g (r : ℝ) =
      ∑ r ∈ Finset.Ico m n, ∑ l ∈ Finset.Icc 1 k, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) *
        (l : ℂ) / k) * f ((r : ℝ) + (l : ℝ) / k) := by
    rw [← Finset.sum_product']; symm
    refine Finset.sum_bij (fun p _ ↦ p.1 * (k : ℤ) + (p.2 : ℤ)) ?_ ?_ ?_ fun p _ ↦ ?_
    · intro p hp; rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      rw [Finset.mem_Ico] at hp1; rw [Finset.mem_Icc] at hp2; rw [Finset.mem_Ioc]
      have hkZ : (0 : ℤ) < k := by exact_mod_cast hk
      constructor <;> nlinarith
    · intro p₁ hp₁ p₂ hp₂ h
      rcases Finset.mem_product.mp hp₁ with ⟨_, hp₁2⟩
      rcases Finset.mem_product.mp hp₂ with ⟨_, hp₂2⟩
      rw [Finset.mem_Icc] at hp₁2 hp₂2; have hkZ : (0 : ℤ) < k := by exact_mod_cast hk
      have hdiff : (p₁.1 - p₂.1) * (k : ℤ) = (p₂.2 : ℤ) - (p₁.2 : ℤ) := by linarith
      have h1 : p₁.1 = p₂.1 := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      have h2 : (p₂.2 : ℤ) = (p₁.2 : ℤ) := by rw [h1, sub_self, zero_mul] at hdiff; linarith
      exact Prod.ext h1 (by omega)
    · intro s hs; rw [Finset.mem_Ioc] at hs; have hkZ : (0 : ℤ) < k := by exact_mod_cast hk
      have hrem_nn := Int.emod_nonneg (s - 1) hkZ.ne'
      have hrem_lt := Int.emod_lt_of_pos (s - 1) hkZ
      have hdiv := Int.ediv_mul_add_emod (s - 1) (k : ℤ)
      refine ⟨((s - 1) / (k : ℤ), ((s - 1) % (k : ℤ)).toNat + 1), Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
      have hrem_eq := Int.toNat_of_nonneg hrem_nn; push_cast; linarith
    · rw [(show Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (p.2 : ℂ) / k) =
          Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) *
            ((p.1 * (k : ℤ) + (p.2 : ℤ) : ℤ) : ℂ) / k) by
        rw [show 2 * Real.pi * Complex.I * (a : ℂ) * ((p.1 * (k : ℤ) + (p.2 : ℤ) : ℤ) : ℂ) / k =
            2 * Real.pi * Complex.I * (a : ℂ) * (p.2 : ℂ) / k +
              ((a * p.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
            push_cast; field_simp [Nat.cast_ne_zero.mpr hk.ne']; ring,
          Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨a * p.1, rfl⟩, mul_one]),
        (show f ((p.1 : ℝ) + (p.2 : ℝ) / k) = g (((p.1 * (k : ℤ) + (p.2 : ℤ) : ℤ) : ℝ)) by
          simp only [f]; congr 1; push_cast; field_simp [hk'])]
  have hmk : (k : ℝ) * (m : ℝ) = ((m * k : ℤ) : ℝ) := by push_cast; ring
  have hnk : (k : ℝ) * (n : ℝ) = ((n * k : ℤ) : ℝ) := by push_cast; ring
  have hbd : ∑ l ∈ Finset.Icc 1 q, periodicTwistedBernoulli l k a 0 * (-1 : ℂ) ^ l /
          (l.factorial : ℂ) * (iteratedDerivWithin (l - 1) f (Set.Icc (m : ℝ) (n : ℝ)) n -
           iteratedDerivWithin (l - 1) f (Set.Icc (m : ℝ) (n : ℝ)) m) =
        ∑ l ∈ Finset.Icc 1 q, periodicTwistedBernoulli l k a 0 * (-1 : ℂ) ^ l *
          (k : ℂ) ^ (l - 1) / (l.factorial : ℂ) * (iteratedDerivWithin (l - 1) g
              (Set.Icc ((m * k : ℤ) : ℝ) ((n * k : ℤ) : ℝ)) ((n * k : ℤ) : ℝ) -
            iteratedDerivWithin (l - 1) g (Set.Icc ((m * k : ℤ) : ℝ) ((n * k : ℤ) : ℝ))
              ((m * k : ℤ) : ℝ)) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mem_Icc] at hl
    rw [iteratedDerivWithin_comp_natCast_mul hk hmn hg (by omega)
        ⟨(Int.cast_lt.mpr hmn).le, le_rfl⟩,
      iteratedDerivWithin_comp_natCast_mul hk hmn hg (by omega)
        ⟨le_rfl, (Int.cast_lt.mpr hmn).le⟩, hmk, hnk]; ring
  have hrem : (-1 : ℂ) ^ (q + 1) / (q.factorial : ℂ) * (∫ x in (m : ℝ)..(n : ℝ),
          periodicTwistedBernoulli q k a x * iteratedDerivWithin q f (Set.Icc (m : ℝ) (n : ℝ)) x) =
        (-1 : ℂ) ^ (q + 1) * (k : ℂ) ^ (q - 1) / (q.factorial : ℂ) *
          ∫ x in ((m * k : ℤ) : ℝ)..((n * k : ℤ) : ℝ), periodicTwistedBernoulli q k a (x / k) *
            iteratedDerivWithin q g (Set.Icc ((m * k : ℤ) : ℝ) ((n * k : ℤ) : ℝ)) x := by
    have hcomp := smul_integral_comp_mul_left (fun x ↦ periodicTwistedBernoulli q k a (x / k) *
      iteratedDerivWithin q g (Set.Icc ((m * k : ℤ) : ℝ) ((n * k : ℤ) : ℝ)) x)
      (k : ℝ) (a := (m : ℝ)) (b := (n : ℝ))
    rw [Complex.real_smul, show ((k : ℝ) : ℂ) = (k : ℂ) from rfl, hmk, hnk] at hcomp
    rw [show (∫ x in (m : ℝ)..(n : ℝ), periodicTwistedBernoulli q k a x *
          iteratedDerivWithin q f (Set.Icc (m : ℝ) (n : ℝ)) x) = (k : ℂ) ^ q *
        ∫ x in (m : ℝ)..(n : ℝ), periodicTwistedBernoulli q k a (((k : ℝ) * x) / k) *
          iteratedDerivWithin q g (Set.Icc ((m * k : ℤ) : ℝ) ((n * k : ℤ) : ℝ)) ((k : ℝ) * x) by
        rw [← intervalIntegral.integral_const_mul]; refine integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le (Int.cast_lt.mpr hmn).le] at hx
        rw [iteratedDerivWithin_comp_natCast_mul hk hmn hg le_rfl hx, mul_div_cancel_left₀ _ hk']
        ring,
      show (k : ℂ) ^ q = (k : ℂ) ^ (q - 1) * (k : ℂ) by
        conv_lhs => rw [← Nat.sub_add_cancel hq, pow_add, pow_one],
      mul_assoc ((k : ℂ) ^ (q - 1)), hcomp]; ring
  rw [hLHS, theorem2_f hq hk hmn ha hf, hbd, hrem]

end TwistedEulerMaclaurin

end Papers.arxiv_2312_00974
