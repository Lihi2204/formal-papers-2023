module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, David Callan,
   "Gaussian inequality", arXiv:2304.03395, https://arxiv.org/abs/2304.03395. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.GaussianBinomial.Basic
public import PaperLib.Combinatorics.Enumerative.GaussianBinomial.Unimodality
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2304_03395.IntroAndBetaTwoNat

import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Gaussian $q$-Analogues for $\beta = 2$ and the $\beta = 2$ Positivity Theorem

This module formalizes Section 3 (*$q$-Analogues when $\beta = 2$*) of Tewodros Amdeberhan and
David Callan, *"Gaussian inequality"*, `arXiv:2304.03395`, in Lean with standard Lean axioms.

Let $\binom{n}{k}_q$ denote the Gaussian $q$-binomial polynomial (`QAnalogue.polyQBinom`). Setting
$b = a + i$, the $\beta = 2$ specialization of Bergeron's positivity conjecture asserts that the
difference
$$P(q) = \binom{3a + i}{a + i}_q - \binom{3a + 2i}{a}_q \in \mathbb{Z}[q]$$
has nonnegative coefficients for all nonnegative integers $a$ and $i$. Following Section 3 of
`arXiv:2304.03395`, we establish:

1. **Shifted $q$-Chu–Vandermonde expansion of $\binom{3a + 2i}{a}_q$**: both the finite-interval
   polynomial form in $\mathbb{Z}[X]$ and the unbounded integer-exponent Laurent series form in
   $\mathbb{Z}[T; T^{-1}]$.
2. **Wilf–Zeilberger expansion of $\binom{3a + i}{a + i}_q$**: the rational-function Wilf–Zeilberger
   certificate pair $(F(i, k), G(i, k))$ in $\mathbb{Q}(X)$, the exact telescoping recurrence
   $F(i + 1, k) - F(i, k) = G(i, k + 1) - G(i, k)$ for $i \ge 1$ and $k \in \mathbb{Z}$, constancy
   $\sum_{k = 0}^a F(i, k) = 1$, and the resulting polynomial and Laurent expansions of
   $\binom{3a + i}{a + i}_q$.
3. **Cascading $q$-Pascal identity for $\binom{i + k}{2k}_q$**: telescoping
   $r \mapsto \binom{i + r}{k + r}_X$ yields
   $\binom{i + k}{2k}_X = \binom{i}{k}_X + \sum_{r = 1}^k X^{k + r} \binom{i + r - 1}{k + r}_X$.
4. **Upper-index Gaussian monotonicity $\binom{i}{i - k}_X \le_{\mathrm{coeff}}
   \binom{i + k}{i - k}_X$**: proved together with its explicit bit-word inversion complement sum.
5. **Main positivity theorem and resolution of the $\beta$-Conjecture at $\beta = 2$**: explicit
   positive expansion of $P(X)$, coefficientwise nonnegativity, palindromicity at degree
   $2a(a + i)$, unconditional proof of `QAnalogue.BetaGaussianConjectureAt 2`, and the concrete
   strict positivity witness $\binom{4}{2}_X - \binom{5}{1}_X = X^2$ at $(a, b) = (1, 2)$.

## Main declarations

- `Papers.arxiv_2304_03395.polyQBinom_three_mul_add_two_mul`,
  `Papers.arxiv_2304_03395.finsum_laurent_qBinomInt_three_mul_add_two_mul`,
  `Papers.arxiv_2304_03395.tsum_laurent_qBinomInt_three_mul_add_two_mul`: polynomial and
  unbounded Laurent $q$-Chu–Vandermonde expansions of $\binom{3a + 2i}{a}_q$.
- `Papers.arxiv_2304_03395.wzQF`, `Papers.arxiv_2304_03395.wzQG`,
  `Papers.arxiv_2304_03395.wzQF_succ_sub_eq_wzQG_succ_sub`,
  `Papers.arxiv_2304_03395.sum_wzQF_one`, `Papers.arxiv_2304_03395.sum_wzQF_eq_one`:
  Wilf–Zeilberger rational-function certificate pair, difference identity, $i = 1$ evaluation, and
  summation identity.
- `Papers.arxiv_2304_03395.polyQBinom_three_mul_add_eq_sum`,
  `Papers.arxiv_2304_03395.finsum_laurent_qBinomInt_three_mul_add`,
  `Papers.arxiv_2304_03395.tsum_laurent_qBinomInt_three_mul_add`: polynomial and unbounded
  Laurent expansions of $\binom{3a + i}{a + i}_q$.
- `Papers.arxiv_2304_03395.polyQBinom_add_eq_add_sum`,
  `Papers.arxiv_2304_03395.polyQBinom_add_two_mul_eq`: cascading $q$-Pascal identities for
  $\binom{i + m}{k + m}_X$ and $\binom{i + k}{2k}_X$.
- `Papers.arxiv_2304_03395.exists_finset_bitWord_polyQBinom_add_sub`,
  `Papers.arxiv_2304_03395.polyQBinomInt_sub_coeffLe_add`,
  `Papers.arxiv_2304_03395.polyQBinom_sub_coeffLe_add`: bit-word inversion decomposition and
  coefficientwise monotonicity $\binom{i}{i - k}_X \le_{\mathrm{coeff}} \binom{i + k}{i - k}_X$.
- `Papers.arxiv_2304_03395.polyQBinom_three_mul_add_sub_eq_sum`,
  `Papers.arxiv_2304_03395.coeff_polyQBinom_three_mul_add_sub_nonneg`,
  `Papers.arxiv_2304_03395.polyQBinom_three_mul_add_two_mul_coeffLe`,
  `Papers.arxiv_2304_03395.isPalindromicAt_polyQBinom_three_mul_add_sub`,
  `Papers.arxiv_2304_03395.betaGaussianConjectureAt_two`,
  `Papers.arxiv_2304_03395.polyQBinom_four_two_sub_five_one`,
  `Papers.arxiv_2304_03395.not_coeffLe_polyQBinom_four_two_five_one`: main $\beta = 2$ Gaussian
  positivity theorem, palindromicity, resolution of `BetaGaussianConjectureAt 2`, and
  intended-domain strict witness.

## Source correspondence

In `main.tex`, Section 3 (*$q$-Analogues when $\beta = 2$*):
- Lemma 4 (`main.tex` lines 205–210):
  `polyQBinom_three_mul_add_two_mul`, `finsum_laurent_qBinomInt_three_mul_add_two_mul`,
  `tsum_laurent_qBinomInt_three_mul_add_two_mul`.
- Lemma 5 and Wilf–Zeilberger proof (`main.tex` lines 212–233):
  `wzQF`, `wzQF_def`, `wzQF_natCast`, `wzQF_of_neg`, `wzQG`, `wzQG_def`, `wzQG_zero`,
  `wzQG_natCast_succ`, `wzQG_of_nonpos`, `wzQF_succ_sub_eq_wzQG_succ_sub`, `sum_wzQF_one`,
  `sum_wzQF_range_eq_one`, `sum_wzQF_eq_one`, `polyQBinom_three_mul_add_eq_sum`,
  `finsum_laurent_qBinomInt_three_mul_add`, `tsum_laurent_qBinomInt_three_mul_add`.
- Lemma 6 (`main.tex` lines 235–241):
  `polyQBinom_add_eq_add_sum`, `polyQBinom_add_two_mul_eq`.
- Lemma 7 (`main.tex` lines 243–256):
  `exists_finset_bitWord_polyQBinom_add_sub`, `polyQBinomInt_sub_coeffLe_add`,
  `polyQBinom_sub_coeffLe_add`.
- Theorem 3 and $\beta = 2$ Corollary (`main.tex` lines 259–272):
  `polyQBinom_inner_factor_eq_sub_complement`, `coeff_polyQBinom_inner_factor_nonneg`,
  `polyQBinom_three_mul_add_sub_eq_sum`, `coeff_polyQBinom_three_mul_add_sub_nonneg`,
  `polyQBinom_three_mul_add_two_mul_coeffLe`, `isPalindromicAt_polyQBinom_three_mul_add_sub`,
  `betaGaussianConjectureAt_two`, `polyQBinom_four_two_sub_five_one`,
  `not_coeffLe_polyQBinom_four_two_five_one`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial Papers.arxiv_2304_03395

namespace Papers.arxiv_2304_03395

/-! ### 1. Shifted $q$-Chu–Vandermonde Expansion of $\binom{3a + 2i}{a}_q$ -/

section ChuVandermondeBetaTwo

/-- Polynomial $q$-Chu–Vandermonde expansion of $\binom{3a + 2i}{a}_X$ in $\mathbb{Z}[X]$:
$$\binom{3a + 2i}{a}_X = \sum_{k = 0}^{\min(a, i)} X^{(a - k)(i - k)} \binom{i}{k}_X
\binom{3a + i}{a - k}_X.$$ -/
theorem polyQBinom_three_mul_add_two_mul (a i : ℕ) :
    QAnalogue.polyQBinom ℤ (3 * a + 2 * i) a =
      ∑ k ∈ Finset.Icc 0 (min a i),
        Polynomial.X ^ ((a - k) * (i - k)) *
          QAnalogue.polyQBinom ℤ i k *
          QAnalogue.polyQBinom ℤ (3 * a + i) (a - k) := by
  have hsplit : 3 * a + 2 * i = i + (3 * a + i) := by omega
  rw [hsplit, QAnalogue.polyQBinom_add ℤ i (3 * a + i) a]
  refine Finset.sum_bij (fun j _ ↦ a - j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_Icc] at hj₁ hj₂
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨a - k, ?_, by omega⟩
    rw [Finset.mem_Icc]
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    have hsub1 : a - (a - j) = j := by omega
    have hsub2 : i + j - a = i - (a - j) := by omega
    rw [hsub1, hsub2]
    ring

private lemma laurent_term_three_mul_add_two_mul_eq_zero {a i k : ℕ}
    (hk : k ∉ Finset.Icc 0 (min a i)) :
    LaurentPolynomial.T (((a : ℤ) - k) * ((i : ℤ) - k)) *
        (QAnalogue.polyQBinom ℤ i k).toLaurent *
        (QAnalogue.polyQBinomInt ℤ (3 * a + i) ((a : ℤ) - k)).toLaurent = 0 := by
  rw [Finset.mem_Icc] at hk
  rcases lt_or_ge i k with hik | hik
  · rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_eq_zero_of_lt _ hik, map_zero, mul_zero,
      zero_mul]
  · have hak : (a : ℤ) - k < 0 := by omega
    rw [QAnalogue.polyQBinomInt_of_neg ℤ (3 * a + i) hak, map_zero, mul_zero]

private lemma sub_mul_sub_cast_of_mem_Icc_min {a i k : ℕ} (hk : k ∈ Finset.Icc 0 (min a i)) :
    ((a : ℤ) - k) * ((i : ℤ) - k) = (((a - k) * (i - k) : ℕ) : ℤ) ∧
      (a : ℤ) - k = ((a - k : ℕ) : ℤ) := by
  rw [Finset.mem_Icc] at hk
  have hka : k ≤ a := le_trans hk.2 (min_le_left a i)
  have hki : k ≤ i := le_trans hk.2 (min_le_right a i)
  refine ⟨?_, (Nat.cast_sub hka).symm⟩
  rw [← Nat.cast_sub hka, ← Nat.cast_sub hki, ← Nat.cast_mul]

private lemma laurent_term_three_mul_add_two_mul_eq_toLaurent {a i k : ℕ}
    (hk : k ∈ Finset.Icc 0 (min a i)) :
    LaurentPolynomial.T (((a : ℤ) - k) * ((i : ℤ) - k)) *
        (QAnalogue.polyQBinom ℤ i k).toLaurent *
        (QAnalogue.polyQBinomInt ℤ (3 * a + i) ((a : ℤ) - k)).toLaurent =
      (Polynomial.X ^ ((a - k) * (i - k)) *
          QAnalogue.polyQBinom ℤ i k *
          QAnalogue.polyQBinom ℤ (3 * a + i) (a - k)).toLaurent := by
  obtain ⟨hexp, hsub⟩ := sub_mul_sub_cast_of_mem_Icc_min hk
  rw [hexp, hsub, QAnalogue.polyQBinomInt_natCast, map_mul, map_mul, Polynomial.toLaurent_X_pow]

/-- Support-unbounded `finsum` Laurent identity for $\binom{3a + 2i}{a}_q$ in
$\mathbb{Z}[T; T^{-1}]$ with exact integer-exponent monomials $T^{(a - k)(i - k)}$ over all
$k \in \mathbb{N}$. -/
theorem finsum_laurent_qBinomInt_three_mul_add_two_mul (a i : ℕ) :
    (∑ᶠ k : ℕ,
        LaurentPolynomial.T (((a : ℤ) - k) * ((i : ℤ) - k)) *
          (QAnalogue.polyQBinom ℤ i k).toLaurent *
          (QAnalogue.polyQBinomInt ℤ (3 * a + i) ((a : ℤ) - k)).toLaurent) =
      (QAnalogue.polyQBinom ℤ (3 * a + 2 * i) a).toLaurent := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc 0 (min a i))]
  · rw [polyQBinom_three_mul_add_two_mul, map_sum]
    exact Finset.sum_congr rfl fun k hk ↦ laurent_term_three_mul_add_two_mul_eq_toLaurent hk
  · intro k hk
    rw [Function.mem_support] at hk
    by_contra hnot
    exact hk (laurent_term_three_mul_add_two_mul_eq_zero hnot)

/-- Unbounded `tsum` integer-exponent Laurent expansion of $\binom{3a + 2i}{a}_q$ in
$\mathbb{Z}[T; T^{-1}]$:
$$\sum_{k = 0}^{\infty} T^{(a - k)(i - k)} \binom{i}{k}_T \binom{3a + i}{a - k}_T =
\binom{3a + 2i}{a}_T.$$ -/
theorem tsum_laurent_qBinomInt_three_mul_add_two_mul (a i : ℕ) :
    (∑' k : ℕ,
        LaurentPolynomial.T (((a : ℤ) - k) * ((i : ℤ) - k)) *
          (QAnalogue.polyQBinom ℤ i k).toLaurent *
          (QAnalogue.polyQBinomInt ℤ (3 * a + i) ((a : ℤ) - k)).toLaurent) =
      (QAnalogue.polyQBinom ℤ (3 * a + 2 * i) a).toLaurent := by
  rw [tsum_eq_sum (s := Finset.Icc 0 (min a i)) fun k hk ↦
    laurent_term_three_mul_add_two_mul_eq_zero hk]
  rw [polyQBinom_three_mul_add_two_mul, map_sum]
  exact Finset.sum_congr rfl fun k hk ↦ laurent_term_three_mul_add_two_mul_eq_toLaurent hk

end ChuVandermondeBetaTwo

/-! ### 2. Wilf–Zeilberger Certificate Pair and Expansion of $\binom{3a + i}{a + i}_q$ -/

section WilfZeilbergerBetaTwo

private noncomputable abbrev qX : RatFunc ℚ := RatFunc.X

private lemma one_sub_qX_pow_ne_zero {d : ℕ} (hd : 1 ≤ d) : 1 - qX ^ d ≠ 0 := by
  have hpoly : (1 - Polynomial.X ^ d : ℚ[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h0
    simp only [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero] at hc
    rw [ite_eq_right (by omega : ¬ 0 = d)] at hc
    norm_num at hc
  have hmap : algebraMap ℚ[X] (RatFunc ℚ) (1 - Polynomial.X ^ d) = 1 - qX ^ d := by
    simp [qX]
  rw [← hmap]
  exact RatFunc.algebraMap_ne_zero hpoly

private lemma one_sub_qX_ne_zero : 1 - qX ≠ 0 := by
  simpa using one_sub_qX_pow_ne_zero (le_refl 1)

private lemma qInt_qX_eq_div (d : ℕ) :
    QAnalogue.qInt qX d = (1 - qX ^ d) / (1 - qX) := by
  rw [eq_div_iff one_sub_qX_ne_zero, mul_comm, QAnalogue.one_sub_mul_qInt]

private lemma qInt_qX_ne_zero {d : ℕ} (hd : 1 ≤ d) : QAnalogue.qInt qX d ≠ 0 := by
  rw [qInt_qX_eq_div]
  exact div_ne_zero (one_sub_qX_pow_ne_zero hd) one_sub_qX_ne_zero

private lemma qFactorial_qX_ne_zero (n : ℕ) : QAnalogue.qFactorial qX n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [QAnalogue.qFactorial_succ]
    exact mul_ne_zero ih (qInt_qX_ne_zero (Nat.succ_pos n))

private lemma qBinom_qX_ne_zero {n k : ℕ} (hk : k ≤ n) : QAnalogue.qBinom qX n k ≠ 0 := by
  intro h0
  have hfac := QAnalogue.qBinom_mul_qFactorial qX hk
  rw [h0, zero_mul] at hfac
  exact qFactorial_qX_ne_zero n hfac.symm

private lemma qBinom_qX_succ_left_eq {n k : ℕ} (hk : k ≤ n) :
    QAnalogue.qBinom qX (n + 1) k =
      QAnalogue.qBinom qX n k * ((1 - qX ^ (n + 1)) / (1 - qX ^ (n + 1 - k))) := by
  have h1 := QAnalogue.qBinom_mul_qInt_sub qX n k
  have hpos : 1 ≤ n + 1 - k := by omega
  have hne : 1 - qX ^ (n + 1 - k) ≠ 0 := one_sub_qX_pow_ne_zero hpos
  rw [qInt_qX_eq_div, qInt_qX_eq_div] at h1
  have h2 := congrArg (· * (1 - qX)) h1
  rw [mul_assoc, div_mul_cancel₀ _ one_sub_qX_ne_zero, mul_right_comm,
    div_mul_cancel₀ _ one_sub_qX_ne_zero] at h2
  rw [← mul_div_assoc, eq_div_iff hne, h2, mul_comm]

private lemma qBinom_qX_succ_succ_eq (n k : ℕ) :
    QAnalogue.qBinom qX (n + 1) (k + 1) =
      QAnalogue.qBinom qX n k * ((1 - qX ^ (n + 1)) / (1 - qX ^ (k + 1))) := by
  have h1 := QAnalogue.qBinom_succ_mul_qInt qX n k
  have hne : 1 - qX ^ (k + 1) ≠ 0 := one_sub_qX_pow_ne_zero (Nat.succ_pos k)
  rw [qInt_qX_eq_div, qInt_qX_eq_div] at h1
  have h2 := congrArg (· * (1 - qX)) h1
  rw [mul_assoc, div_mul_cancel₀ _ one_sub_qX_ne_zero, mul_right_comm,
    div_mul_cancel₀ _ one_sub_qX_ne_zero] at h2
  rw [← mul_div_assoc, eq_div_iff hne, h2, mul_comm]

private lemma qBinomInt_qX_sub_one_eq {N r : ℕ} (hr : r ≤ N) :
    QAnalogue.qBinomInt qX N ((r : ℤ) - 1) =
      QAnalogue.qBinom qX N r * ((1 - qX ^ r) / (1 - qX ^ (N - r + 1))) := by
  cases r with
  | zero =>
    rw [Nat.cast_zero, zero_sub, QAnalogue.qBinomInt_of_neg qX N (by omega : (-1 : ℤ) < 0),
      pow_zero, sub_self, zero_div, mul_zero]
  | succ s =>
    have hcast : ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) := by omega
    rw [hcast, QAnalogue.qBinomInt_natCast]
    obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, by omega⟩
    have hsM : s ≤ M := by omega
    have hsub : M + 1 - (s + 1) + 1 = M + 1 - s := by omega
    rw [hsub]
    have hne : 1 - qX ^ (M + 1 - s) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
    have hstep1 := qBinom_qX_succ_left_eq hsM
    have hstep2 := qBinom_qX_succ_succ_eq M s
    have hne_s1 : 1 - qX ^ (s + 1) ≠ 0 := one_sub_qX_pow_ne_zero (Nat.succ_pos s)
    have hne_M1 : 1 - qX ^ (M + 1) ≠ 0 := one_sub_qX_pow_ne_zero (Nat.succ_pos M)
    rw [hstep1, hstep2]
    field_simp [hne, hne_s1, hne_M1]

/-- The Wilf–Zeilberger summand rational function $F(i, k) \in \mathbb{Q}(X)$ at parameter
$a \in \mathbb{N}$:
$$F(i, k) = X^{(a - k)(i - k)} \left(1 + X^{a + i} \frac{1 - X^{2k}}{1 - X^{i + k}}\right)
\frac{\binom{i + k}{2k}_X \binom{3a + i}{a - k}_X}{\binom{3a + i}{a + i}_X}$$
for integer $k \ge 0$, and $0$ for $k < 0$. -/
noncomputable def wzQF (a i : ℕ) : ℤ → RatFunc ℚ
  | Int.ofNat m =>
    (RatFunc.X : RatFunc ℚ) ^ (((a : ℤ) - m) * ((i : ℤ) - m)) *
      (1 + (RatFunc.X : RatFunc ℚ) ^ (a + i) *
        ((1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m)) /
          (1 - (RatFunc.X : RatFunc ℚ) ^ (i + m)))) *
      (QAnalogue.qBinom (RatFunc.X : RatFunc ℚ) (i + m) (2 * m) *
        QAnalogue.qBinomInt (RatFunc.X : RatFunc ℚ) (3 * a + i) ((a : ℤ) - m)) /
      QAnalogue.qBinom (RatFunc.X : RatFunc ℚ) (3 * a + i) (a + i)
  | Int.negSucc _ => 0

/-- Structural unfolding of `wzQF`. -/
lemma wzQF_def (a i : ℕ) (k : ℤ) :
    wzQF a i k =
      match k with
      | Int.ofNat m =>
        (RatFunc.X : RatFunc ℚ) ^ (((a : ℤ) - m) * ((i : ℤ) - m)) *
          (1 + (RatFunc.X : RatFunc ℚ) ^ (a + i) *
            ((1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m)) /
              (1 - (RatFunc.X : RatFunc ℚ) ^ (i + m)))) *
          (QAnalogue.qBinom (RatFunc.X : RatFunc ℚ) (i + m) (2 * m) *
            QAnalogue.qBinomInt (RatFunc.X : RatFunc ℚ) (3 * a + i) ((a : ℤ) - m)) /
          QAnalogue.qBinom (RatFunc.X : RatFunc ℚ) (3 * a + i) (a + i)
      | Int.negSucc _ => 0 := by
  cases k <;> rfl

/-- Evaluation of `wzQF` on natural-number indices $m \in \mathbb{N}$. -/
@[simp, grind =] lemma wzQF_natCast (a i m : ℕ) :
    wzQF a i (m : ℤ) =
      (RatFunc.X : RatFunc ℚ) ^ (((a : ℤ) - m) * ((i : ℤ) - m)) *
        (1 + (RatFunc.X : RatFunc ℚ) ^ (a + i) *
          ((1 - (RatFunc.X : RatFunc ℚ) ^ (2 * m)) /
            (1 - (RatFunc.X : RatFunc ℚ) ^ (i + m)))) *
        (QAnalogue.qBinom (RatFunc.X : RatFunc ℚ) (i + m) (2 * m) *
          QAnalogue.qBinomInt (RatFunc.X : RatFunc ℚ) (3 * a + i) ((a : ℤ) - m)) /
        QAnalogue.qBinom (RatFunc.X : RatFunc ℚ) (3 * a + i) (a + i) := by
  rw [wzQF_def]

/-- Vanishing of `wzQF` on negative integer indices $k < 0$. -/
lemma wzQF_of_neg (a i : ℕ) {k : ℤ} (hk : k < 0) : wzQF a i k = 0 := by
  cases k with
  | ofNat n =>
    change (n : ℤ) < 0 at hk
    omega
  | negSucc _ => rw [wzQF_def]

/-- The Wilf–Zeilberger companion rational function $G(i, k) \in \mathbb{Q}(X)$ at parameter
$a \in \mathbb{N}$:
$$G(i, k) = - X^{(a - k + 1)(i - k + 1)}
\frac{\binom{i + k - 1}{2k - 2}_X \binom{3a + i}{a - k}_X}{\binom{3a + i}{a + i}_X}$$
for integer $k \ge 1$, and $0$ for $k \le 0$ (where $2k - 2 < 0$). -/
noncomputable def wzQG (a i : ℕ) : ℤ → RatFunc ℚ
  | Int.ofNat 0 => 0
  | Int.ofNat (m + 1) =>
    -(RatFunc.X : RatFunc ℚ) ^ (((a : ℤ) - m) * ((i : ℤ) - m)) *
      (QAnalogue.qBinom (RatFunc.X : RatFunc ℚ) (i + m) (2 * m) *
        QAnalogue.qBinomInt (RatFunc.X : RatFunc ℚ) (3 * a + i) ((a : ℤ) - (m + 1 : ℕ))) /
      QAnalogue.qBinom (RatFunc.X : RatFunc ℚ) (3 * a + i) (a + i)
  | Int.negSucc _ => 0

/-- Structural unfolding of `wzQG`. -/
lemma wzQG_def (a i : ℕ) (k : ℤ) :
    wzQG a i k =
      match k with
      | Int.ofNat 0 => 0
      | Int.ofNat (m + 1) =>
        -(RatFunc.X : RatFunc ℚ) ^ (((a : ℤ) - m) * ((i : ℤ) - m)) *
          (QAnalogue.qBinom (RatFunc.X : RatFunc ℚ) (i + m) (2 * m) *
            QAnalogue.qBinomInt (RatFunc.X : RatFunc ℚ) (3 * a + i) ((a : ℤ) - (m + 1 : ℕ))) /
          QAnalogue.qBinom (RatFunc.X : RatFunc ℚ) (3 * a + i) (a + i)
      | Int.negSucc _ => 0 := by
  cases k with
  | ofNat n => cases n <;> rfl
  | negSucc _ => rfl

/-- Vanishing of `wzQG` at $k = 0$. -/
@[simp, grind =] lemma wzQG_zero (a i : ℕ) : wzQG a i 0 = 0 := by
  rw [wzQG_def]

/-- Evaluation of `wzQG` at successor natural indices $m + 1$. -/
@[grind =] lemma wzQG_natCast_succ (a i m : ℕ) :
    wzQG a i ((m + 1 : ℕ) : ℤ) =
      -(RatFunc.X : RatFunc ℚ) ^ (((a : ℤ) - m) * ((i : ℤ) - m)) *
        (QAnalogue.qBinom (RatFunc.X : RatFunc ℚ) (i + m) (2 * m) *
          QAnalogue.qBinomInt (RatFunc.X : RatFunc ℚ) (3 * a + i) ((a : ℤ) - (m + 1 : ℕ))) /
        QAnalogue.qBinom (RatFunc.X : RatFunc ℚ) (3 * a + i) (a + i) := by
  rw [wzQG_def]

/-- Vanishing of `wzQG` on nonpositive integer indices $k \le 0$. -/
lemma wzQG_of_nonpos (a i : ℕ) {k : ℤ} (hk : k ≤ 0) : wzQG a i k = 0 := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact wzQG_zero a i
    | succ m =>
      change ((m + 1 : ℕ) : ℤ) ≤ 0 at hk
      omega
  | negSucc _ => rw [wzQG_def]

private lemma wzQF_eq_zero_of_gt_a {a i m : ℕ} (hm : a < m) : wzQF a i (m : ℤ) = 0 := by
  rw [wzQF_natCast, QAnalogue.qBinomInt_of_neg _ _ (by omega : (a : ℤ) - m < 0), mul_zero,
    mul_zero, zero_div]

private lemma wzQF_eq_zero_of_gt_i {a i m : ℕ} (hm : i < m) : wzQF a i (m : ℤ) = 0 := by
  rw [wzQF_natCast, QAnalogue.qBinom_eq_zero_of_lt _ (by omega : i + m < 2 * m), zero_mul,
    mul_zero, zero_div]

private lemma wzQG_succ_eq_zero_of_gt_a {a i m : ℕ} (hm : a < m + 1) :
    wzQG a i ((m + 1 : ℕ) : ℤ) = 0 := by
  rw [wzQG_natCast_succ, QAnalogue.qBinomInt_of_neg _ _ (by omega : (a : ℤ) - (m + 1 : ℕ) < 0),
    mul_zero, mul_zero, zero_div]

private lemma wzQG_succ_eq_zero_of_gt_i {a i m : ℕ} (hm : i < m) :
    wzQG a i ((m + 1 : ℕ) : ℤ) = 0 := by
  rw [wzQG_natCast_succ, QAnalogue.qBinom_eq_zero_of_lt _ (by omega : i + m < 2 * m), zero_mul,
    mul_zero, zero_div]

private lemma wz_step_at_zero (a : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    wzQF a (i + 1) 0 - wzQF a i 0 = wzQG a i 1 - wzQG a i 0 := by
  change wzQF a (i + 1) ((0 : ℕ) : ℤ) - wzQF a i ((0 : ℕ) : ℤ) =
    wzQG a i ((0 + 1 : ℕ) : ℤ) - wzQG a i 0
  rw [wzQG_zero, sub_zero, wzQF_natCast, wzQF_natCast, wzQG_natCast_succ]
  simp only [Nat.cast_zero, sub_zero, mul_zero, pow_zero, sub_self, zero_div, add_zero, mul_one,
    QAnalogue.qBinom_zero_right, one_mul, QAnalogue.qBinomInt_natCast]
  have hexp1 : (a : ℤ) * ((i + 1 : ℕ) : ℤ) = ((a * (i + 1) : ℕ) : ℤ) := by push_cast; ring
  have hexp0 : (a : ℤ) * (i : ℤ) = ((a * i : ℕ) : ℤ) := by push_cast; ring
  rw [hexp1, zpow_natCast, hexp0, zpow_natCast]
  have hle_a : a ≤ 3 * a + i := by omega
  have hle_ai : a + i ≤ 3 * a + i := by omega
  have hnum1 : QAnalogue.qBinom qX (3 * a + (i + 1)) a =
      QAnalogue.qBinom qX (3 * a + i) a *
        ((1 - qX ^ (3 * a + i + 1)) / (1 - qX ^ (2 * a + i + 1))) := by
    have h := qBinom_qX_succ_left_eq hle_a
    have hsub : 3 * a + i + 1 - a = 2 * a + i + 1 := by omega
    rwa [hsub] at h
  have hden1 : QAnalogue.qBinom qX (3 * a + (i + 1)) (a + (i + 1)) =
      QAnalogue.qBinom qX (3 * a + i) (a + i) *
        ((1 - qX ^ (3 * a + i + 1)) / (1 - qX ^ (a + i + 1))) :=
    qBinom_qX_succ_succ_eq (3 * a + i) (a + i)
  have hG1 : QAnalogue.qBinomInt qX (3 * a + i) ((a : ℤ) - (0 + 1 : ℕ)) =
      QAnalogue.qBinom qX (3 * a + i) a *
        ((1 - qX ^ a) / (1 - qX ^ (2 * a + i + 1))) := by
    have h := qBinomInt_qX_sub_one_eq hle_a
    have hsub : 3 * a + i - a + 1 = 2 * a + i + 1 := by omega
    simpa [hsub] using h
  rw [hnum1, hden1, hG1]
  have hBden : QAnalogue.qBinom qX (3 * a + i) (a + i) ≠ 0 := qBinom_qX_ne_zero hle_ai
  have hne_3ai : 1 - qX ^ (3 * a + i + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  have hne_2ai : 1 - qX ^ (2 * a + i + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  have hne_ai : 1 - qX ^ (a + i + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  have hp1 : qX ^ (a * (i + 1)) = qX ^ (a * i) * qX ^ a := by
    rw [← pow_add]; exact congrArg (qX ^ ·) (by ring)
  have hp2 : qX ^ (a + i + 1) = qX ^ a * qX ^ (i + 1) := by
    rw [← pow_add]; exact congrArg (qX ^ ·) (by omega)
  have hp3 : qX ^ (2 * a + i + 1) = qX ^ a * qX ^ a * qX ^ (i + 1) := by
    rw [← pow_add, ← pow_add]; exact congrArg (qX ^ ·) (by omega)
  rw [hp1]
  field_simp [hBden, hne_3ai, hne_2ai, hne_ai]
  rw [hp2, hp3]
  ring

private lemma wz_step_at_top {a i : ℕ} (hi : 1 ≤ i) (ha : i + 1 ≤ a) :
    wzQF a (i + 1) ((i + 1 : ℕ) : ℤ) - wzQF a i ((i + 1 : ℕ) : ℤ) =
      wzQG a i ((i + 2 : ℕ) : ℤ) - wzQG a i ((i + 1 : ℕ) : ℤ) := by
  rw [wzQF_eq_zero_of_gt_i (Nat.lt_succ_self i), sub_zero,
    show ((i + 2 : ℕ) : ℤ) = (((i + 1) + 1 : ℕ) : ℤ) from rfl,
    wzQG_succ_eq_zero_of_gt_i (Nat.lt_succ_self i), zero_sub,
    wzQF_natCast, wzQG_natCast_succ]
  have hsub_a : (a : ℤ) - ((i + 1 : ℕ) : ℤ) = ((a - (i + 1) : ℕ) : ℤ) := by omega
  have h2i2 : i + 1 + (i + 1) = 2 * (i + 1) := by omega
  have h2i : i + i = 2 * i := by omega
  have hne_2i2 : 1 - qX ^ (2 * (i + 1)) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  rw [sub_self, mul_zero, zpow_zero, one_mul, sub_self, mul_zero, zpow_zero, neg_one_mul, neg_div,
    neg_neg, h2i2, div_self hne_2i2, mul_one, QAnalogue.qBinom_self, one_mul, h2i,
    QAnalogue.qBinom_self, one_mul, hsub_a, QAnalogue.qBinomInt_natCast,
    QAnalogue.qBinomInt_natCast]
  have hle_sub : a - (i + 1) ≤ 3 * a + i := by omega
  have hle_ai : a + i ≤ 3 * a + i := by omega
  have hnum1 : QAnalogue.qBinom qX (3 * a + (i + 1)) (a - (i + 1)) =
      QAnalogue.qBinom qX (3 * a + i) (a - (i + 1)) *
        ((1 - qX ^ (3 * a + i + 1)) / (1 - qX ^ (2 * a + 2 * i + 2))) := by
    have h := qBinom_qX_succ_left_eq hle_sub
    have hs : 3 * a + i + 1 - (a - (i + 1)) = 2 * a + 2 * i + 2 := by omega
    rwa [hs] at h
  have hden1 : QAnalogue.qBinom qX (3 * a + (i + 1)) (a + (i + 1)) =
      QAnalogue.qBinom qX (3 * a + i) (a + i) *
        ((1 - qX ^ (3 * a + i + 1)) / (1 - qX ^ (a + i + 1))) :=
    qBinom_qX_succ_succ_eq (3 * a + i) (a + i)
  rw [hnum1, hden1]
  have hBden : QAnalogue.qBinom qX (3 * a + i) (a + i) ≠ 0 := qBinom_qX_ne_zero hle_ai
  have hne_3ai : 1 - qX ^ (3 * a + i + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  have hne_2a2i : 1 - qX ^ (2 * a + 2 * i + 2) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  have hne_ai : 1 - qX ^ (a + i + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  have hsq : qX ^ (2 * a + 2 * i + 2) = qX ^ (a + (i + 1)) * qX ^ (a + (i + 1)) := by
    rw [← pow_add]; exact congrArg (qX ^ ·) (by omega)
  have ha1 : a + i + 1 = a + (i + 1) := by omega
  rw [ha1] at hne_ai ⊢
  field_simp [hBden, hne_3ai, hne_2a2i, hne_ai]
  rw [hsq]
  ring

private lemma qBinom_qX_double_pred_eq {i s : ℕ} (hs : s + 1 ≤ i) :
    QAnalogue.qBinom qX (i + s) (2 * s) =
      QAnalogue.qBinom qX (i + (s + 1)) (2 * (s + 1)) *
        (((1 - qX ^ (2 * (s + 1))) * (1 - qX ^ (2 * s + 1))) /
          ((1 - qX ^ (i + (s + 1))) * (1 - qX ^ (i - s)))) := by
  have h1 : QAnalogue.qBinom qX (i + (s + 1)) (2 * (s + 1)) =
      QAnalogue.qBinom qX (i + s) (2 * s + 1) *
        ((1 - qX ^ (i + (s + 1))) / (1 - qX ^ (2 * (s + 1)))) := by
    simpa [show i + (s + 1) = (i + s) + 1 by omega, show 2 * (s + 1) = (2 * s + 1) + 1 by omega]
      using qBinom_qX_succ_succ_eq (i + s) (2 * s + 1)
  have h2 : QAnalogue.qBinom qX (i + s) (2 * s) =
      QAnalogue.qBinom qX (i + s) (2 * s + 1) *
        ((1 - qX ^ (2 * s + 1)) / (1 - qX ^ (i - s))) := by
    obtain ⟨M, hM⟩ : ∃ M : ℕ, i + s = M + 1 := ⟨i + s - 1, by omega⟩
    have hsM : 2 * s ≤ M := by omega
    have hl := qBinom_qX_succ_left_eq hsM
    have hr := qBinom_qX_succ_succ_eq M (2 * s)
    rw [← hM] at hl hr
    have hsub : i + s - 2 * s = i - s := by omega
    rw [hsub] at hl
    have hne1 : 1 - qX ^ (i + s) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
    have hne2 : 1 - qX ^ (i - s) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
    have hne3 : 1 - qX ^ (2 * s + 1) ≠ 0 := one_sub_qX_pow_ne_zero (Nat.succ_pos _)
    rw [hl, hr]
    field_simp [hne1, hne2, hne3]
  have hne_is1 : 1 - qX ^ (i + (s + 1)) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  have hne_2s2 : 1 - qX ^ (2 * (s + 1)) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  have hne_is : 1 - qX ^ (i - s) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  rw [h1, h2]
  field_simp [hne_is1, hne_2s2, hne_is]

private lemma wz_step_interior {a i m : ℕ} (hm1 : 1 ≤ m) (hmi : m ≤ i) (hma : m ≤ a) :
    wzQF a (i + 1) (m : ℤ) - wzQF a i (m : ℤ) =
      wzQG a i ((m + 1 : ℕ) : ℤ) - wzQG a i (m : ℤ) := by
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, m = s + 1 := ⟨m - 1, by omega⟩
  set m := s + 1
  rw [wzQF_natCast, wzQF_natCast, wzQG_natCast_succ, wzQG_natCast_succ]
  have hexp_i : ((a : ℤ) - m) * ((i : ℤ) - m) = (((a - m) * (i - m) : ℕ) : ℤ) := by
    rw [← Nat.cast_sub hma, ← Nat.cast_sub hmi, ← Nat.cast_mul]
  have hexp_i1 : ((a : ℤ) - m) * (((i + 1 : ℕ) : ℤ) - m) =
      (((a - m) * (i - m) + (a - m) : ℕ) : ℤ) := by
    have hi1 : m ≤ i + 1 := by omega
    rw [← Nat.cast_sub hma, ← Nat.cast_sub hi1]
    push_cast
    have hs1 : i + 1 - m = (i - m) + 1 := by omega
    rw [hs1, Nat.cast_add, Nat.cast_one]
    ring
  have hexp_s : ((a : ℤ) - s) * ((i : ℤ) - s) =
      (((a - m) * (i - m) + (a - m) + (i - m) + 1 : ℕ) : ℤ) := by
    have hsa : s ≤ a := by omega
    have hsi : s ≤ i := by omega
    rw [← Nat.cast_sub hsa, ← Nat.cast_sub hsi]
    have ha_s : a - s = (a - m) + 1 := by omega
    have hi_s : i - s = (i - m) + 1 := by omega
    rw [ha_s, hi_s]
    push_cast
    ring
  have hsub_am : (a : ℤ) - (m : ℤ) = ((a - m : ℕ) : ℤ) := (Nat.cast_sub hma).symm
  have hsub_am1 : (a : ℤ) - ((m + 1 : ℕ) : ℤ) = ((a - m : ℕ) : ℤ) - 1 := by omega
  rw [hexp_i, hexp_i1, hexp_s, zpow_natCast, zpow_natCast, zpow_natCast, hsub_am,
    QAnalogue.qBinomInt_natCast, QAnalogue.qBinomInt_natCast, hsub_am1]
  have hle_2m : 2 * m ≤ i + m := by omega
  have hle_am : a - m ≤ 3 * a + i := by omega
  have hle_ai : a + i ≤ 3 * a + i := by omega
  have hb_im : QAnalogue.qBinom qX (i + 1 + m) (2 * m) =
      QAnalogue.qBinom qX (i + m) (2 * m) *
        ((1 - qX ^ (i + m + 1)) / (1 - qX ^ (i - m + 1))) := by
    have h := qBinom_qX_succ_left_eq hle_2m
    have h1 : i + 1 + m = (i + m) + 1 := by omega
    have h2 : i + m + 1 - 2 * m = i - m + 1 := by omega
    rw [h1, h, h2]
  have hb_3a : QAnalogue.qBinom qX (3 * a + (i + 1)) (a - m) =
      QAnalogue.qBinom qX (3 * a + i) (a - m) *
        ((1 - qX ^ (3 * a + i + 1)) / (1 - qX ^ (2 * a + i + m + 1))) := by
    have h := qBinom_qX_succ_left_eq hle_am
    have h2 : 3 * a + i + 1 - (a - m) = 2 * a + i + m + 1 := by omega
    rwa [h2] at h
  have hb_den : QAnalogue.qBinom qX (3 * a + (i + 1)) (a + (i + 1)) =
      QAnalogue.qBinom qX (3 * a + i) (a + i) *
        ((1 - qX ^ (3 * a + i + 1)) / (1 - qX ^ (a + i + 1))) :=
    qBinom_qX_succ_succ_eq (3 * a + i) (a + i)
  have hb_G1 : QAnalogue.qBinomInt qX (3 * a + i) (((a - m : ℕ) : ℤ) - 1) =
      QAnalogue.qBinom qX (3 * a + i) (a - m) *
        ((1 - qX ^ (a - m)) / (1 - qX ^ (2 * a + i + m + 1))) := by
    have h := qBinomInt_qX_sub_one_eq hle_am
    have h2 : 3 * a + i - (a - m) + 1 = 2 * a + i + m + 1 := by omega
    rwa [h2] at h
  have hb_G0 : QAnalogue.qBinom qX (i + s) (2 * s) =
      QAnalogue.qBinom qX (i + m) (2 * m) *
        (((1 - qX ^ (2 * m)) * (1 - qX ^ (2 * s + 1))) /
          ((1 - qX ^ (i + m)) * (1 - qX ^ (i - m + 1)))) := by
    have h := qBinom_qX_double_pred_eq hmi
    have his : i - s = i - m + 1 := by omega
    rwa [his] at h
  rw [hb_im, hb_3a, hb_den, hb_G1, hb_G0]
  have hBden : QAnalogue.qBinom qX (3 * a + i) (a + i) ≠ 0 := qBinom_qX_ne_zero hle_ai
  have hne_im : 1 - qX ^ (i + m) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  have hne_im1 : 1 - qX ^ (i + m + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  have hne_ism1 : 1 - qX ^ (i - m + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  have hne_3ai : 1 - qX ^ (3 * a + i + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  have hne_2aim : 1 - qX ^ (2 * a + i + m + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  have hne_ai1 : 1 - qX ^ (a + i + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
  set x := qX ^ (a - m)
  set y := qX ^ (i - m)
  set z := qX ^ s
  set P₀ := qX ^ ((a - m) * (i - m))
  have hP1 : qX ^ ((a - m) * (i - m) + (a - m)) = P₀ * x := pow_add _ _ _
  have hP2 : qX ^ ((a - m) * (i - m) + (a - m) + (i - m) + 1) = P₀ * x * y * qX := by
    simp only [pow_add, pow_one, P₀, x, y]
  have he_2s1 : qX ^ (2 * s + 1) = z ^ 2 * qX := by
    dsimp only [z]; simp only [← pow_mul, ← pow_succ]; exact congrArg (qX ^ ·) (by omega)
  have he_2m : qX ^ (2 * m) = z ^ 2 * qX ^ 2 := by
    dsimp only [z]; simp only [← pow_mul, ← pow_add]; exact congrArg (qX ^ ·) (by omega)
  have he_im : qX ^ (i + m) = y * z ^ 2 * qX ^ 2 := by
    dsimp only [y, z]; simp only [← pow_mul, ← pow_add]; exact congrArg (qX ^ ·) (by omega)
  have he_im1 : qX ^ (i + 1 + m) = y * z ^ 2 * qX ^ 3 := by
    dsimp only [y, z]; simp only [← pow_mul, ← pow_add]; exact congrArg (qX ^ ·) (by omega)
  have he_im1' : qX ^ (i + m + 1) = y * z ^ 2 * qX ^ 3 := by
    dsimp only [y, z]; simp only [← pow_mul, ← pow_add]; exact congrArg (qX ^ ·) (by omega)
  have he_ism1 : qX ^ (i - m + 1) = y * qX := by dsimp only [y]; rw [pow_add, pow_one]
  have he_ai : qX ^ (a + i) = x * y * z ^ 2 * qX ^ 2 := by
    dsimp only [x, y, z]; simp only [← pow_mul, ← pow_add]; exact congrArg (qX ^ ·) (by omega)
  have he_ai1 : qX ^ (a + (i + 1)) = x * y * z ^ 2 * qX ^ 3 := by
    dsimp only [x, y, z]; simp only [← pow_mul, ← pow_add]; exact congrArg (qX ^ ·) (by omega)
  have he_ai1' : qX ^ (a + i + 1) = x * y * z ^ 2 * qX ^ 3 := by
    dsimp only [x, y, z]; simp only [← pow_mul, ← pow_add]; exact congrArg (qX ^ ·) (by omega)
  have he_2aim : qX ^ (2 * a + i + m + 1) = x ^ 2 * y * z ^ 4 * qX ^ 5 := by
    dsimp only [x, y, z]; simp only [← pow_mul, ← pow_add]; exact congrArg (qX ^ ·) (by omega)
  have hne_im1'' : 1 - qX ^ (i + 1 + m) ≠ 0 := by rwa [show i + 1 + m = i + m + 1 by omega]
  have hne_ai1'' : 1 - qX ^ (a + (i + 1)) ≠ 0 := by rwa [show a + (i + 1) = a + i + 1 by omega]
  rw [hP1, hP2]
  field_simp [hBden, hne_im, hne_im1, hne_im1'', hne_ism1, hne_3ai, hne_2aim, hne_ai1, hne_ai1'']
  simp only [he_2s1, he_2m, he_im, he_im1, he_im1', he_ism1, he_ai, he_ai1, he_ai1', he_2aim]
  ring

/-- **Wilf–Zeilberger telescoping certificate identity**: for every $a \in \mathbb{N}$, $i \ge 1$,
and $k \in \mathbb{Z}$,
$$F(i + 1, k) - F(i, k) = G(i, k + 1) - G(i, k).$$ -/
theorem wzQF_succ_sub_eq_wzQG_succ_sub {a i : ℕ} (hi : 1 ≤ i) (k : ℤ) :
    wzQF a (i + 1) k - wzQF a i k = wzQG a i (k + 1) - wzQG a i k := by
  rcases lt_or_ge k 0 with hneg | hk0
  · rw [wzQF_of_neg _ _ hneg, wzQF_of_neg _ _ hneg, wzQG_of_nonpos _ _ (by omega),
      wzQG_of_nonpos _ _ hneg.le]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    have hm1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
    rcases lt_or_ge a m with hgt_a | hle_a
    · rw [hm1, wzQF_eq_zero_of_gt_a hgt_a, wzQF_eq_zero_of_gt_a hgt_a,
        wzQG_succ_eq_zero_of_gt_a (by omega)]
      cases m with
      | zero => omega
      | succ s => rw [wzQG_succ_eq_zero_of_gt_a hgt_a]
    · rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · exact wz_step_at_zero a hi
      · rcases le_or_gt m i with hle_i | hgt_i
        · rw [hm1]
          exact wz_step_interior hm_pos hle_i hle_a
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt_i) with rfl | hgt_i1
          · rw [hm1]
            exact wz_step_at_top hi hle_a
          · obtain ⟨s, hs⟩ : ∃ s : ℕ, m = s + 1 := ⟨m - 1, by omega⟩
            rw [hm1, wzQF_eq_zero_of_gt_i hgt_i1, wzQF_eq_zero_of_gt_i hgt_i,
              wzQG_succ_eq_zero_of_gt_i hgt_i, hs, wzQG_succ_eq_zero_of_gt_i (by omega)]

/-- Base-case evaluation $\sum_{k = 0}^1 F(1, k) = 1$ in $\mathbb{Q}(X)$ at $i = 1$. -/
theorem sum_wzQF_one (a : ℕ) : wzQF a 1 0 + wzQF a 1 1 = 1 := by
  cases a with
  | zero =>
    change wzQF 0 1 ((0 : ℕ) : ℤ) + wzQF 0 1 ((1 : ℕ) : ℤ) = 1
    rw [wzQF_eq_zero_of_gt_a Nat.zero_lt_one, add_zero, wzQF_natCast]
    simp
  | succ b =>
    set a := b + 1
    change wzQF a 1 ((0 : ℕ) : ℤ) + wzQF a 1 ((1 : ℕ) : ℤ) = 1
    rw [wzQF_natCast, wzQF_natCast]
    have hexp0 : ((a : ℤ) - (0 : ℕ)) * (((1 : ℕ) : ℤ) - (0 : ℕ)) = (a : ℤ) := by
      push_cast; ring
    have hsub1 : (a : ℤ) - (1 : ℕ) = ((b : ℕ) : ℤ) := by omega
    have hne_2 : 1 - qX ^ (1 + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by decide)
    rw [hexp0, zpow_natCast, Nat.cast_zero, sub_zero, mul_zero, pow_zero, sub_self, zero_div,
      mul_zero, add_zero, mul_one, QAnalogue.qBinom_zero_right, one_mul,
      QAnalogue.qBinomInt_natCast, sub_self, mul_zero, zpow_zero, one_mul,
      show 2 * 1 = 1 + 1 from rfl, div_self hne_2, mul_one, QAnalogue.qBinom_self, one_mul,
      hsub1, QAnalogue.qBinomInt_natCast]
    have hb0 : QAnalogue.qBinom qX (3 * a + 1) (a + 1) =
        QAnalogue.qBinom qX (3 * a + 1) a *
          ((1 - qX ^ (2 * a + 1)) / (1 - qX ^ (a + 1))) := by
      have hle1 : a ≤ 3 * a := by omega
      have hl := qBinom_qX_succ_left_eq hle1
      have hr := qBinom_qX_succ_succ_eq (3 * a) a
      have hsub : 3 * a + 1 - a = 2 * a + 1 := by omega
      rw [hsub] at hl
      have hne_3a1 : 1 - qX ^ (3 * a + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
      have hne_2a1 : 1 - qX ^ (2 * a + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
      have hne_a1 : 1 - qX ^ (a + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
      rw [hl, hr]
      field_simp [hne_3a1, hne_2a1, hne_a1]
    have hb1 : QAnalogue.qBinom qX (3 * a + 1) b =
        QAnalogue.qBinom qX (3 * a + 1) a *
          ((1 - qX ^ a) / (1 - qX ^ (2 * a + 2))) := by
      have hle_a : a ≤ 3 * a + 1 := by omega
      have h := qBinomInt_qX_sub_one_eq hle_a
      have hcast : ((a : ℤ) - 1) = (b : ℤ) := by omega
      have hsub : 3 * a + 1 - a + 1 = 2 * a + 2 := by omega
      rw [hcast, QAnalogue.qBinomInt_natCast, hsub] at h
      exact h
    have hBa_ne : QAnalogue.qBinom qX (3 * a + 1) a ≠ 0 := qBinom_qX_ne_zero (by omega)
    have hne_2a1 : 1 - qX ^ (2 * a + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
    have hne_2a2 : 1 - qX ^ (2 * a + 2) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
    have hne_a1 : 1 - qX ^ (a + 1) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
    have hp1 : qX ^ (2 * a + 1) = qX ^ a * qX ^ (a + 1) := by
      rw [← pow_add]; exact congrArg (qX ^ ·) (by omega)
    have hp2 : qX ^ (2 * a + 2) = qX ^ (a + 1) * qX ^ (a + 1) := by
      rw [← pow_add]; exact congrArg (qX ^ ·) (by omega)
    rw [hb0, hb1]
    field_simp [hBa_ne, hne_2a1, hne_2a2, hne_a1]
    rw [hp1, hp2]
    ring

/-- Constancy of the Wilf–Zeilberger sum over `Finset.range (a + 1)`: for every $a \in \mathbb{N}$
and $i \ge 1$, $\sum_{m = 0}^a F(i, m) = 1$. -/
theorem sum_wzQF_range_eq_one {a i : ℕ} (hi : 1 ≤ i) :
    ∑ m ∈ Finset.range (a + 1), wzQF a i (m : ℤ) = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, i = d + 1 := ⟨i - 1, by omega⟩
  induction d with
  | zero =>
    cases a with
    | zero =>
      rw [Finset.sum_range_one]
      have h := sum_wzQF_one 0
      change wzQF 0 1 ((0 : ℕ) : ℤ) + wzQF 0 1 ((1 : ℕ) : ℤ) = 1 at h
      rw [wzQF_eq_zero_of_gt_a Nat.zero_lt_one, add_zero] at h
      exact h
    | succ b =>
      have hsub : ∑ m ∈ Finset.range (b + 1 + 1), wzQF (b + 1) 1 (m : ℤ) =
          ∑ m ∈ ({0, 1} : Finset ℕ), wzQF (b + 1) 1 (m : ℤ) := by
        symm
        refine Finset.sum_subset (fun m hm ↦ ?_) (fun m _ hnot ↦ ?_)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rw [Finset.mem_range]
          omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
          exact wzQF_eq_zero_of_gt_i (by omega)
      rw [hsub, Finset.sum_pair (by decide)]
      exact sum_wzQF_one (b + 1)
  | succ d ih =>
    have hstep : ∑ m ∈ Finset.range (a + 1),
        (wzQF a (d + 2) (m : ℤ) - wzQF a (d + 1) (m : ℤ)) = 0 := by
      calc
        ∑ m ∈ Finset.range (a + 1), (wzQF a (d + 2) (m : ℤ) - wzQF a (d + 1) (m : ℤ))
          = ∑ m ∈ Finset.range (a + 1),
              (wzQG a (d + 1) ((m + 1 : ℕ) : ℤ) - wzQG a (d + 1) (m : ℤ)) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have h := wzQF_succ_sub_eq_wzQG_succ_sub (a := a) (Nat.succ_pos d) (m : ℤ)
            have hm1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
            rwa [hm1] at h
        _ = wzQG a (d + 1) ((a + 1 : ℕ) : ℤ) - wzQG a (d + 1) ((0 : ℕ) : ℤ) :=
            Finset.sum_range_sub (fun m : ℕ ↦ wzQG a (d + 1) (m : ℤ)) (a + 1)
        _ = 0 := by
            rw [wzQG_succ_eq_zero_of_gt_a (Nat.lt_succ_self a), Nat.cast_zero, wzQG_zero, sub_self]
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hstep
    exact hstep.trans (ih (Nat.succ_pos d))

/-- Support-trimmed Wilf–Zeilberger summation identity: for $i \ge 1$,
$\sum_{m = 0}^{\min(a, i)} F(i, m) = 1$ in $\mathbb{Q}(X)$. -/
theorem sum_wzQF_eq_one {a i : ℕ} (hi : 1 ≤ i) :
    ∑ m ∈ Finset.Icc 0 (min a i), wzQF a i (m : ℤ) = 1 := by
  rw [← sum_wzQF_range_eq_one hi]
  refine Finset.sum_subset (fun m hm ↦ ?_) (fun m hm hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_range] at hm
    rw [Finset.mem_Icc] at hnot
    exact wzQF_eq_zero_of_gt_i (by omega)

private lemma bracket_qBinom_qX_eq {a i k : ℕ} (hi : 1 ≤ i) :
    (1 + qX ^ (a + i) * ((1 - qX ^ (2 * k)) / (1 - qX ^ (i + k)))) *
        QAnalogue.qBinom qX (i + k) (2 * k) =
      QAnalogue.qBinom qX (i + k) (2 * k) +
        qX ^ (a + i) * QAnalogue.qBinomInt qX (i + k - 1) (2 * (k : ℤ) - 1) := by
  cases k with
  | zero =>
    simp [QAnalogue.qBinomInt_of_neg _ _ (by omega : (-1 : ℤ) < 0)]
  | succ s =>
    have hcast : 2 * ((s + 1 : ℕ) : ℤ) - 1 = ((2 * s + 1 : ℕ) : ℤ) := by omega
    have his : i + (s + 1) - 1 = i + s := by omega
    rw [hcast, his, QAnalogue.qBinomInt_natCast]
    have hstep : QAnalogue.qBinom qX (i + (s + 1)) (2 * (s + 1)) =
        QAnalogue.qBinom qX (i + s) (2 * s + 1) *
          ((1 - qX ^ (i + (s + 1))) / (1 - qX ^ (2 * (s + 1)))) := by
      simpa [show i + (s + 1) = (i + s) + 1 by omega, show 2 * (s + 1) = (2 * s + 1) + 1 by omega]
        using qBinom_qX_succ_succ_eq (i + s) (2 * s + 1)
    have hne_ik : 1 - qX ^ (i + (s + 1)) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
    have hne_2k : 1 - qX ^ (2 * (s + 1)) ≠ 0 := one_sub_qX_pow_ne_zero (by omega)
    rw [hstep]
    field_simp [hne_ik, hne_2k]

private noncomputable def intPolyToRatFunc : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))

private lemma intPolyToRatFunc_injective : Function.Injective intPolyToRatFunc :=
  (RatFunc.algebraMap_injective ℚ).comp (Polynomial.map_injective _ Int.cast_injective)

private lemma intPolyToRatFunc_X : intPolyToRatFunc Polynomial.X = qX := by
  simp [intPolyToRatFunc, qX]

private lemma intPolyToRatFunc_polyQBinom (n k : ℕ) :
    intPolyToRatFunc (QAnalogue.polyQBinom ℤ n k) = QAnalogue.qBinom qX n k := by
  simp only [intPolyToRatFunc, RingHom.coe_comp, Function.comp_apply,
    Polynomial.coe_mapRingHom, QAnalogue.map_polyQBinom, ← RatFunc.aeval_X_left_eq_algebraMap,
    QAnalogue.aeval_polyQBinom, qX]

private lemma intPolyToRatFunc_polyQBinomInt (n : ℕ) (k : ℤ) :
    intPolyToRatFunc (QAnalogue.polyQBinomInt ℤ n k) = QAnalogue.qBinomInt qX n k := by
  simp only [intPolyToRatFunc, RingHom.coe_comp, Function.comp_apply,
    Polynomial.coe_mapRingHom, QAnalogue.map_polyQBinomInt, ← RatFunc.aeval_X_left_eq_algebraMap,
    QAnalogue.aeval_polyQBinomInt, qX]

/-- Polynomial Wilf–Zeilberger expansion of $\binom{3a + i}{a + i}_X$ in $\mathbb{Z}[X]$:
$$\binom{3a + i}{a + i}_X = \sum_{k = 0}^{\min(a, i)} X^{(a - k)(i - k)}
\left(\binom{i + k}{2k}_X + X^{a + i} \binom{i + k - 1}{2k - 1}_X\right)
\binom{3a + i}{a - k}_X.$$ -/
theorem polyQBinom_three_mul_add_eq_sum (a i : ℕ) :
    QAnalogue.polyQBinom ℤ (3 * a + i) (a + i) =
      ∑ k ∈ Finset.Icc 0 (min a i),
        Polynomial.X ^ ((a - k) * (i - k)) *
          (QAnalogue.polyQBinom ℤ (i + k) (2 * k) +
            Polynomial.X ^ (a + i) *
              QAnalogue.polyQBinomInt ℤ (i + k - 1) (2 * (k : ℤ) - 1)) *
          QAnalogue.polyQBinom ℤ (3 * a + i) (a - k) := by
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
  · simp only [Nat.min_zero, Finset.Icc_self, Finset.sum_singleton, Nat.sub_zero, mul_zero,
      pow_zero, one_mul, add_zero, Nat.cast_zero, zero_sub,
      QAnalogue.polyQBinomInt_of_neg ℤ 0 (by omega : (-1 : ℤ) < 0), mul_zero,
      QAnalogue.polyQBinom_zero_right]
  · apply intPolyToRatFunc_injective
    rw [intPolyToRatFunc_polyQBinom, map_sum]
    have hden_ne : QAnalogue.qBinom qX (3 * a + i) (a + i) ≠ 0 :=
      qBinom_qX_ne_zero (by omega)
    have hwz := congrArg (· * QAnalogue.qBinom qX (3 * a + i) (a + i))
      (sum_wzQF_eq_one (a := a) hi_pos)
    rw [one_mul, Finset.sum_mul] at hwz
    rw [← hwz]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hexp, hsub⟩ := sub_mul_sub_cast_of_mem_Icc_min hk
    rw [wzQF_natCast, div_mul_cancel₀ _ hden_ne, hexp, zpow_natCast, hsub,
      QAnalogue.qBinomInt_natCast]
    simp only [map_mul, map_add, map_pow, intPolyToRatFunc_X, intPolyToRatFunc_polyQBinom,
      intPolyToRatFunc_polyQBinomInt]
    rw [← bracket_qBinom_qX_eq (a := a) (k := k) hi_pos]
    ring

private lemma laurent_term_three_mul_add_eq_zero {a i k : ℕ}
    (hk : k ∉ Finset.Icc 0 (min a i)) :
    LaurentPolynomial.T (((a : ℤ) - k) * ((i : ℤ) - k)) *
        ((QAnalogue.polyQBinom ℤ (i + k) (2 * k)).toLaurent +
          LaurentPolynomial.T ((a + i : ℕ) : ℤ) *
            (QAnalogue.polyQBinomInt ℤ (i + k - 1) (2 * (k : ℤ) - 1)).toLaurent) *
        (QAnalogue.polyQBinomInt ℤ (3 * a + i) ((a : ℤ) - k)).toLaurent = 0 := by
  rw [Finset.mem_Icc] at hk
  rcases lt_or_ge a k with hak | hak
  · rw [QAnalogue.polyQBinomInt_of_neg ℤ (3 * a + i) (by omega : (a : ℤ) - k < 0), map_zero,
      mul_zero]
  · have hik : i < k := by omega
    have h1 : QAnalogue.polyQBinom ℤ (i + k) (2 * k) = 0 := by
      rw [QAnalogue.polyQBinom_def]
      exact QAnalogue.qBinom_eq_zero_of_lt _ (by omega)
    have h2 : QAnalogue.polyQBinomInt ℤ (i + k - 1) (2 * (k : ℤ) - 1) = 0 :=
      QAnalogue.polyQBinomInt_eq_zero_of_gt ℤ (by omega : ((i + k - 1 : ℕ) : ℤ) < 2 * (k : ℤ) - 1)
    rw [h1, h2, map_zero, mul_zero, add_zero, mul_zero, zero_mul]

private lemma laurent_term_three_mul_add_eq_toLaurent {a i k : ℕ}
    (hk : k ∈ Finset.Icc 0 (min a i)) :
    LaurentPolynomial.T (((a : ℤ) - k) * ((i : ℤ) - k)) *
        ((QAnalogue.polyQBinom ℤ (i + k) (2 * k)).toLaurent +
          LaurentPolynomial.T ((a + i : ℕ) : ℤ) *
            (QAnalogue.polyQBinomInt ℤ (i + k - 1) (2 * (k : ℤ) - 1)).toLaurent) *
        (QAnalogue.polyQBinomInt ℤ (3 * a + i) ((a : ℤ) - k)).toLaurent =
      (Polynomial.X ^ ((a - k) * (i - k)) *
          (QAnalogue.polyQBinom ℤ (i + k) (2 * k) +
            Polynomial.X ^ (a + i) *
              QAnalogue.polyQBinomInt ℤ (i + k - 1) (2 * (k : ℤ) - 1)) *
          QAnalogue.polyQBinom ℤ (3 * a + i) (a - k)).toLaurent := by
  obtain ⟨hexp, hsub⟩ := sub_mul_sub_cast_of_mem_Icc_min hk
  rw [hexp, hsub, QAnalogue.polyQBinomInt_natCast]
  simp only [map_mul, map_add, Polynomial.toLaurent_X_pow]

/-- Support-unbounded `finsum` Laurent identity for $\binom{3a + i}{a + i}_q$ in
$\mathbb{Z}[T; T^{-1}]$ over all $k \in \mathbb{N}$. -/
theorem finsum_laurent_qBinomInt_three_mul_add (a i : ℕ) :
    (∑ᶠ k : ℕ,
        LaurentPolynomial.T (((a : ℤ) - k) * ((i : ℤ) - k)) *
          ((QAnalogue.polyQBinom ℤ (i + k) (2 * k)).toLaurent +
            LaurentPolynomial.T ((a + i : ℕ) : ℤ) *
              (QAnalogue.polyQBinomInt ℤ (i + k - 1) (2 * (k : ℤ) - 1)).toLaurent) *
          (QAnalogue.polyQBinomInt ℤ (3 * a + i) ((a : ℤ) - k)).toLaurent) =
      (QAnalogue.polyQBinom ℤ (3 * a + i) (a + i)).toLaurent := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc 0 (min a i))]
  · rw [polyQBinom_three_mul_add_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun k hk ↦ laurent_term_three_mul_add_eq_toLaurent hk
  · intro k hk
    rw [Function.mem_support] at hk
    by_contra hnot
    exact hk (laurent_term_three_mul_add_eq_zero hnot)

/-- Unbounded `tsum` integer-exponent Laurent expansion of $\binom{3a + i}{a + i}_q$ in
$\mathbb{Z}[T; T^{-1}]$:
$$\sum_{k = 0}^{\infty} T^{(a - k)(i - k)}
\left(\binom{i + k}{2k}_T + T^{a + i} \binom{i + k - 1}{2k - 1}_T\right)
\binom{3a + i}{a - k}_T = \binom{3a + i}{a + i}_T.$$ -/
theorem tsum_laurent_qBinomInt_three_mul_add (a i : ℕ) :
    (∑' k : ℕ,
        LaurentPolynomial.T (((a : ℤ) - k) * ((i : ℤ) - k)) *
          ((QAnalogue.polyQBinom ℤ (i + k) (2 * k)).toLaurent +
            LaurentPolynomial.T ((a + i : ℕ) : ℤ) *
              (QAnalogue.polyQBinomInt ℤ (i + k - 1) (2 * (k : ℤ) - 1)).toLaurent) *
          (QAnalogue.polyQBinomInt ℤ (3 * a + i) ((a : ℤ) - k)).toLaurent) =
      (QAnalogue.polyQBinom ℤ (3 * a + i) (a + i)).toLaurent := by
  rw [tsum_eq_sum (s := Finset.Icc 0 (min a i)) fun k hk ↦
    laurent_term_three_mul_add_eq_zero hk]
  rw [polyQBinom_three_mul_add_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun k hk ↦ laurent_term_three_mul_add_eq_toLaurent hk

end WilfZeilbergerBetaTwo

/-! ### 3. Cascading $q$-Pascal Identity for $\binom{i + k}{2k}_q$ -/

section CascadingQPascal

/-- Diagonal-shift telescoping $q$-Pascal identity over any semiring `R`:
$$\binom{i + m}{k + m}_X = \binom{i}{k}_X +
\sum_{r = 1}^m X^{k + r} \binom{i + r - 1}{k + r}_X.$$ -/
theorem polyQBinom_add_eq_add_sum (R : Type*) [Semiring R] (i k m : ℕ) :
    QAnalogue.polyQBinom R (i + m) (k + m) =
      QAnalogue.polyQBinom R i k +
        ∑ r ∈ Finset.Icc 1 m,
          Polynomial.X ^ (k + r) * QAnalogue.polyQBinom R (i + r - 1) (k + r) := by
  induction m with
  | zero => simp
  | succ s ih =>
    have htop := QAnalogue.polyQBinom_succ_succ R (i + s) (k + s)
    have hi_s : (i + s) + 1 = i + (s + 1) := by omega
    have hk_s : (k + s) + 1 = k + (s + 1) := by omega
    have his_sub : i + (s + 1) - 1 = i + s := by omega
    rw [hi_s, hk_s] at htop
    rw [htop, ih, Finset.sum_Icc_succ_top (Nat.succ_pos s), his_sub]
    ac_rfl

/-- Cascading $q$-Pascal expansion of $\binom{i + k}{2k}_X$ in $\mathbb{Z}[X]$:
$$\binom{i + k}{2k}_X = \binom{i}{k}_X +
\sum_{r = 1}^k X^{k + r} \binom{i + r - 1}{k + r}_X.$$ -/
theorem polyQBinom_add_two_mul_eq (i k : ℕ) :
    QAnalogue.polyQBinom ℤ (i + k) (2 * k) =
      QAnalogue.polyQBinom ℤ i k +
        ∑ r ∈ Finset.Icc 1 k,
          Polynomial.X ^ (k + r) * QAnalogue.polyQBinom ℤ (i + r - 1) (k + r) := by
  rw [two_mul]
  exact polyQBinom_add_eq_add_sum ℤ i k k

end CascadingQPascal

/-! ### 4. Bit-Word Inversion Decomposition and Monotonicity $\binom{i}{i - k}_q \le
\binom{i + k}{i - k}_q$ -/

section BitWordMonotonicity

/-- Explicit binary-word inversion decomposition of $\binom{i + k}{i - k}_X$ into
$\binom{i}{i - k}_X$ plus a sum of pure monomials $X^{\mathrm{inv}(w')}$ over the binary words in
$\mathcal{W}_{i + k, i - k}$ outside the image of the trailing-ones embedding:
$$\binom{i + k}{i - k}_X = \binom{i}{i - k}_X + \sum_{w' \in S} X^{\mathrm{inv}(w')}.$$ -/
theorem exists_finset_bitWord_polyQBinom_add_sub (i k : ℕ) :
    ∃ S : Finset (QAnalogue.BitWord (i + k) (i - k)),
      QAnalogue.polyQBinom ℤ (i + k) (i - k) =
        QAnalogue.polyQBinom ℤ i (i - k) +
          ∑ w ∈ S, (Polynomial.X : ℤ[X]) ^ w.invCount := by
  classical
  let emb := QAnalogue.BitWord.appendOnesEmb i k (i - k)
  let T := (Finset.univ : Finset (QAnalogue.BitWord i (i - k))).map emb
  refine ⟨Finset.univ \ T, ?_⟩
  rw [← QAnalogue.BitWord.sum_X_pow_invCount_eq_polyQBinom ℤ (i + k) (i - k),
    ← QAnalogue.BitWord.sum_X_pow_invCount_eq_polyQBinom ℤ i (i - k)]
  have himg : (∑ u : QAnalogue.BitWord i (i - k), (Polynomial.X : ℤ[X]) ^ u.invCount) =
      ∑ w ∈ T, (Polynomial.X : ℤ[X]) ^ w.invCount := by
    dsimp only [T]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [QAnalogue.BitWord.invCount_appendOnesEmb]
  rw [himg, add_comm (∑ w ∈ T, _), Finset.sum_sdiff (Finset.subset_univ T)]

/-- Integer-lower-index coefficientwise monotonicity
$\binom{i}{i - k}_X \le_{\mathrm{coeff}} \binom{i + k}{i - k}_X$ in $\mathbb{Z}[X]$ for all
$i, k \in \mathbb{N}$. -/
theorem polyQBinomInt_sub_coeffLe_add (i k : ℕ) :
    (QAnalogue.polyQBinomInt ℤ i ((i : ℤ) - k)).CoeffLe
      (QAnalogue.polyQBinomInt ℤ (i + k) ((i : ℤ) - k)) :=
  QAnalogue.polyQBinomInt_coeffLe_add_left i k ((i : ℤ) - k)

/-- Coefficientwise monotonicity $\binom{i}{i - k}_X \le_{\mathrm{coeff}} \binom{i + k}{i - k}_X$
in $\mathbb{Z}[X]$ whenever $k \le i$. -/
theorem polyQBinom_sub_coeffLe_add {i k : ℕ} (hk : k ≤ i) :
    (QAnalogue.polyQBinom ℤ i (i - k)).CoeffLe
      (QAnalogue.polyQBinom ℤ (i + k) (i - k)) := by
  have hcast : (i : ℤ) - k = ((i - k : ℕ) : ℤ) := (Nat.cast_sub hk).symm
  have h := polyQBinomInt_sub_coeffLe_add i k
  rwa [hcast, QAnalogue.polyQBinomInt_natCast, QAnalogue.polyQBinomInt_natCast] at h

end BitWordMonotonicity

/-! ### 5. Main Positivity Theorem and Resolution of the $\beta$-Conjecture for $\beta = 2$ -/

section MainTheoremBetaTwo

private lemma coeff_X_pow_nonneg (d m : ℕ) : 0 ≤ ((Polynomial.X : ℤ[X]) ^ d).coeff m := by
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> omega

private lemma coeff_mul_nonneg {p q : ℤ[X]} (hp : ∀ m : ℕ, 0 ≤ p.coeff m)
    (hq : ∀ m : ℕ, 0 ≤ q.coeff m) (m : ℕ) :
    0 ≤ (p * q).coeff m := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

/-- Complement-index rewriting of the inner summand factor for $k \le i$:
$$\binom{i + k}{2k}_X + X^{a + i} \binom{i + k - 1}{2k - 1}_X - \binom{i}{k}_X =
\binom{i + k}{i - k}_X - \binom{i}{i - k}_X + X^{a + i} \binom{i + k - 1}{2k - 1}_X.$$ -/
theorem polyQBinom_inner_factor_eq_sub_complement {a i k : ℕ} (hk : k ≤ i) :
    QAnalogue.polyQBinom ℤ (i + k) (2 * k) +
        Polynomial.X ^ (a + i) * QAnalogue.polyQBinom ℤ (i + k - 1) (2 * k - 1) -
        QAnalogue.polyQBinom ℤ i k =
      QAnalogue.polyQBinom ℤ (i + k) (i - k) - QAnalogue.polyQBinom ℤ i (i - k) +
        Polynomial.X ^ (a + i) * QAnalogue.polyQBinom ℤ (i + k - 1) (2 * k - 1) := by
  have h1 : QAnalogue.polyQBinom ℤ (i + k) (2 * k) = QAnalogue.polyQBinom ℤ (i + k) (i - k) := by
    have hle : 2 * k ≤ i + k := by omega
    have hsub : i + k - 2 * k = i - k := by omega
    rw [QAnalogue.polyQBinom_def, QAnalogue.polyQBinom_def, ← QAnalogue.qBinom_sub_self _ hle, hsub]
  have h2 : QAnalogue.polyQBinom ℤ i k = QAnalogue.polyQBinom ℤ i (i - k) := by
    rw [QAnalogue.polyQBinom_def, QAnalogue.polyQBinom_def, ← QAnalogue.qBinom_sub_self _ hk]
  rw [h1, h2]
  ring

/-- Nonnegativity of all coefficients of the inner summand factor
$\binom{i + k}{2k}_X + X^{a + i} \binom{i + k - 1}{2k - 1}_X - \binom{i}{k}_X \in \mathbb{Z}[X]$:
for $k \le i$ via complement symmetry and upper-index monotonicity, and unconditionally for all
$i, k \in \mathbb{N}$ via the cascading $q$-Pascal expansion. -/
theorem coeff_polyQBinom_inner_factor_nonneg (a i k m : ℕ) :
    0 ≤ (QAnalogue.polyQBinom ℤ (i + k) (2 * k) +
          Polynomial.X ^ (a + i) * QAnalogue.polyQBinom ℤ (i + k - 1) (2 * k - 1) -
          QAnalogue.polyQBinom ℤ i k).coeff m := by
  rcases le_or_gt k i with hk | hgt
  · rw [polyQBinom_inner_factor_eq_sub_complement hk, Polynomial.coeff_add, Polynomial.coeff_sub]
    have hdiff : 0 ≤ (QAnalogue.polyQBinom ℤ (i + k) (i - k)).coeff m -
        (QAnalogue.polyQBinom ℤ i (i - k)).coeff m :=
      sub_nonneg.mpr (Polynomial.coeffLe_iff.mp (polyQBinom_sub_coeffLe_add hk) m)
    have hshift : 0 ≤ (Polynomial.X ^ (a + i) *
        QAnalogue.polyQBinom ℤ (i + k - 1) (2 * k - 1)).coeff m :=
      coeff_mul_nonneg (coeff_X_pow_nonneg (a + i))
        (QAnalogue.polyQBinom_coeff_nonneg (i + k - 1) (2 * k - 1)) m
    exact add_nonneg hdiff hshift
  · rw [polyQBinom_add_two_mul_eq i k]
    have hring : QAnalogue.polyQBinom ℤ i k +
          (∑ r ∈ Finset.Icc 1 k,
            Polynomial.X ^ (k + r) * QAnalogue.polyQBinom ℤ (i + r - 1) (k + r)) +
          Polynomial.X ^ (a + i) * QAnalogue.polyQBinom ℤ (i + k - 1) (2 * k - 1) -
          QAnalogue.polyQBinom ℤ i k =
        (∑ r ∈ Finset.Icc 1 k,
          Polynomial.X ^ (k + r) * QAnalogue.polyQBinom ℤ (i + r - 1) (k + r)) +
          Polynomial.X ^ (a + i) * QAnalogue.polyQBinom ℤ (i + k - 1) (2 * k - 1) := by ring
    rw [hring, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    exact add_nonneg
      (Finset.sum_nonneg fun r _ ↦ coeff_mul_nonneg (coeff_X_pow_nonneg (k + r))
        (QAnalogue.polyQBinom_coeff_nonneg (i + r - 1) (k + r)) m)
      (coeff_mul_nonneg (coeff_X_pow_nonneg (a + i))
        (QAnalogue.polyQBinom_coeff_nonneg (i + k - 1) (2 * k - 1)) m)

/-- **Positive difference expansion for $\beta = 2$**:
$$\binom{3a + i}{a + i}_X - \binom{3a + 2i}{a}_X =
\sum_{k = 1}^{\min(a, i)} X^{(a - k)(i - k)}
\left(\binom{i + k}{2k}_X + X^{a + i} \binom{i + k - 1}{2k - 1}_X - \binom{i}{k}_X\right)
\binom{3a + i}{a - k}_X.$$ -/
theorem polyQBinom_three_mul_add_sub_eq_sum (a i : ℕ) :
    QAnalogue.polyQBinom ℤ (3 * a + i) (a + i) -
        QAnalogue.polyQBinom ℤ (3 * a + 2 * i) a =
      ∑ k ∈ Finset.Icc 1 (min a i),
        Polynomial.X ^ ((a - k) * (i - k)) *
          (QAnalogue.polyQBinom ℤ (i + k) (2 * k) +
            Polynomial.X ^ (a + i) * QAnalogue.polyQBinom ℤ (i + k - 1) (2 * k - 1) -
            QAnalogue.polyQBinom ℤ i k) *
          QAnalogue.polyQBinom ℤ (3 * a + i) (a - k) := by
  have hIcc : Finset.Icc 0 (min a i) = insert 0 (Finset.Icc 1 (min a i)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 (min a i) := by
    simp only [Finset.mem_Icc]
    omega
  rw [polyQBinom_three_mul_add_eq_sum, polyQBinom_three_mul_add_two_mul, hIcc,
    Finset.sum_insert hnot0, Finset.sum_insert hnot0]
  have hzero :
      Polynomial.X ^ ((a - 0) * (i - 0)) *
          (QAnalogue.polyQBinom ℤ (i + 0) (2 * 0) +
            Polynomial.X ^ (a + i) *
              QAnalogue.polyQBinomInt ℤ (i + 0 - 1) (2 * ((0 : ℕ) : ℤ) - 1)) *
          QAnalogue.polyQBinom ℤ (3 * a + i) (a - 0) =
        Polynomial.X ^ ((a - 0) * (i - 0)) *
          QAnalogue.polyQBinom ℤ i 0 *
          QAnalogue.polyQBinom ℤ (3 * a + i) (a - 0) := by
    simp [QAnalogue.polyQBinomInt_of_neg ℤ (i - 1) (by omega : (-1 : ℤ) < 0)]
  rw [hzero, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hcast : 2 * (k : ℤ) - 1 = ((2 * k - 1 : ℕ) : ℤ) := by omega
  rw [hcast, QAnalogue.polyQBinomInt_natCast]
  ring

/-- **Main Positivity Theorem ($\beta = 2$)**: every coefficient of
$P(X) = \binom{3a + i}{a + i}_X - \binom{3a + 2i}{a}_X \in \mathbb{Z}[X]$ is nonnegative for all
$a, i, m \in \mathbb{N}$. -/
theorem coeff_polyQBinom_three_mul_add_sub_nonneg (a i m : ℕ) :
    0 ≤ (QAnalogue.polyQBinom ℤ (3 * a + i) (a + i) -
          QAnalogue.polyQBinom ℤ (3 * a + 2 * i) a).coeff m := by
  rw [polyQBinom_three_mul_add_sub_eq_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact coeff_mul_nonneg
    (coeff_mul_nonneg (coeff_X_pow_nonneg ((a - k) * (i - k)))
      (coeff_polyQBinom_inner_factor_nonneg a i k))
    (QAnalogue.polyQBinom_coeff_nonneg (3 * a + i) (a - k)) m

/-- Coefficientwise Gaussian inequality $\binom{3a + 2i}{a}_X \le_{\mathrm{coeff}}
\binom{3a + i}{a + i}_X$ in $\mathbb{Z}[X]$ for all $a, i \in \mathbb{N}$. -/
theorem polyQBinom_three_mul_add_two_mul_coeffLe (a i : ℕ) :
    (QAnalogue.polyQBinom ℤ (3 * a + 2 * i) a).CoeffLe
      (QAnalogue.polyQBinom ℤ (3 * a + i) (a + i)) := by
  rw [Polynomial.coeffLe_iff]
  intro m
  have hnn := coeff_polyQBinom_three_mul_add_sub_nonneg a i m
  rw [Polynomial.coeff_sub] at hnn
  exact sub_nonneg.mp hnn

/-- Palindromicity of $P(X) = \binom{3a + i}{a + i}_X - \binom{3a + 2i}{a}_X$ at formal degree
$2 a (a + i)$. -/
theorem isPalindromicAt_polyQBinom_three_mul_add_sub (a i : ℕ) :
    PaperLib.Polynomial.IsPalindromicAt (a * (2 * (a + i)))
      (QAnalogue.polyQBinom ℤ (3 * a + i) (a + i) -
        QAnalogue.polyQBinom ℤ (3 * a + 2 * i) a) := by
  have hb : 3 * a + i = (a + i) + 2 * a := by omega
  have ha : 3 * a + 2 * i = a + 2 * (a + i) := by omega
  rw [hb, ha]
  exact QAnalogue.isPalindromicAt_polyQBinom_sub_of_mul_eq (by ring)

/-- **Resolution of the $\beta$-Gaussian Positivity Conjecture for $\beta = 2$**: for all integers
$0 < a < b$, $\binom{a + 2b}{a}_X \le_{\mathrm{coeff}} \binom{b + 2a}{b}_X$ in $\mathbb{Z}[X]$. -/
theorem betaGaussianConjectureAt_two : QAnalogue.BetaGaussianConjectureAt 2 := by
  rw [QAnalogue.betaGaussianConjectureAt_iff]
  intro a b _ hab
  set i := b - a
  have h1 : a + 2 * b = 3 * a + 2 * i := by omega
  have h2 : b + 2 * a = 3 * a + i := by omega
  have h3 : b = a + i := by omega
  clear_value i
  rw [h1, h2, h3]
  exact polyQBinom_three_mul_add_two_mul_coeffLe a i

/-- Concrete intended-domain evaluation at $a = 1$, $b = 2$ ($i = 1$):
$\binom{4}{2}_X - \binom{5}{1}_X = X^2$ in $\mathbb{Z}[X]$. -/
theorem polyQBinom_four_two_sub_five_one :
    QAnalogue.polyQBinom ℤ (3 * 1 + 1) (1 + 1) -
      QAnalogue.polyQBinom ℤ (3 * 1 + 2 * 1) 1 = Polynomial.X ^ 2 := by
  rw [polyQBinom_three_mul_add_sub_eq_sum 1 1]
  simp [QAnalogue.polyQBinom_def]

/-- Strictness witness at $a = 1$, $b = 2$: $\binom{4}{2}_X \not\le_{\mathrm{coeff}} \binom{5}{1}_X$
because $[X^2]\binom{4}{2}_X - [X^2]\binom{5}{1}_X = 1 > 0$. -/
theorem not_coeffLe_polyQBinom_four_two_five_one :
    ¬ (QAnalogue.polyQBinom ℤ (3 * 1 + 1) (1 + 1)).CoeffLe
        (QAnalogue.polyQBinom ℤ (3 * 1 + 2 * 1) 1) := by
  intro h
  have h2 := Polynomial.coeffLe_iff.mp h 2
  have hdiff := congrArg (fun p : ℤ[X] ↦ p.coeff 2) polyQBinom_four_two_sub_five_one
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte] at hdiff
  omega

end MainTheoremBetaTwo

end Papers.arxiv_2304_03395
