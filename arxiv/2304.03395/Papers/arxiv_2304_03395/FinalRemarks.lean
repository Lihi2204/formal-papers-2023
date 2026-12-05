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
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.PolynomialAlgebra

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Final Remarks: Rational Product Formulation, Partial Fractions, and Algebraic Unimodality

This module formalizes Section 4 ("Final remarks") of Tewodros Amdeberhan and David Callan,
*Gaussian inequality*, `arXiv:2304.03395` (`main.tex`,
lines 274–332), in Lean with standard Lean axioms:

- **Conjecture 4 and rational equivalence**: embedding Gaussian $q$-binomial polynomials into the
  rational function field $\mathbb{Q}(X)$ (`Papers.arxiv_2304_03395.ratFuncQBinom`), proving the
  polynomial $q$-factorial cancellation identity
  $\binom{a + b}{b - k}_X \binom{a + k}{k}_X = \binom{b}{k}_X \binom{b + a}{b}_X$ for $k \le b$
  and the exact rational-function identity equating
  $\binom{a}{k}_q \binom{b}{k}_q \binom{b + a}{b}_q
  \bigl(\binom{a + k}{k}_q^{-1} - \binom{b + k}{k}_q^{-1}\bigr)$
  to $\binom{a}{k}_q \binom{a + b}{b - k}_q - \binom{b}{k}_q \binom{a + b}{a - k}_q$ for
  $0 \le k \le a \le b$, deducing the equivalence between the two formulations of Conjecture 4
  (`QAnalogue.AmdeberhanCallanProductConjecture`), and verifying a strict positive witness at
  $(k, a, b) = (1, 1, 2)$.
- **Lemma 8 (partial-fraction / telescoping expansion)**: proving the rational identity
  $$\frac{1}{\binom{a + k}{k}_q} - \frac{1}{\binom{b + k}{k}_q}
    = \sum_{i = 1}^k q^{a + i} \frac{1 - q^{b - a}}{1 - q^{b + i}}
        \prod_{j = i}^k \frac{1 - q^j}{1 - q^{a + j}}
        \prod_{j = 1}^{i - 1} \frac{1 - q^j}{1 - q^{b + j}}$$
  in $\mathbb{Q}(X)$ for $a \le b$ and combining it with the Conjecture 4 numerator identity.
- **Examples 1 and 2 ($k = 1, 2, 3$)**: deriving the explicit rational expansions for
  $\binom{a + 1}{1}_q^{-1} - \binom{b + 1}{1}_q^{-1}$,
  $\binom{a + 2}{2}_q^{-1} - \binom{b + 2}{2}_q^{-1}$, and
  $\binom{a + 3}{3}_q^{-1} - \binom{b + 3}{3}_q^{-1}$.
- **Section 4 Remark and Lemma 9 (algebraic proof of $\binom{n}{k}_q - \binom{n}{k - 1}_q \ge 0$ for
  $0 \le 2 k \le n$)**: writing $n = \alpha k + d$ with $\alpha = \lfloor n / k \rfloor \ge 2$ and
  $0 \le d < k$, extracting the unique quotient polynomial $V(X) \in \mathbb{Z}[X]$ satisfying
  $(1 - X^k) V(X) = \binom{n}{k - 1}_X (1 - X^{d + 1})$, establishing the Euclidean decomposition
  in both $\mathbb{Z}[X]$ and $\mathbb{Q}(X)$, proving palindromicity of $V(X)$ at formal degree
  $(k - 1)(n - k + 1) + (d + 1) - k$, deducing coefficientwise nonnegativity of $V(X)$ from
  Sylvester's unimodality theorem (`QAnalogue.isLefschetzAt_polyQBinom`), and concluding
  $\binom{n}{k - 1}_X \le_{\mathrm{coeff}} \binom{n}{k}_X$ for $0 \le 2 k \le n$.

## Main declarations

- `Papers.arxiv_2304_03395.ratFuncQBinom`: Gaussian $q$-binomial coefficient in $\mathbb{Q}(X)$.
- `Papers.arxiv_2304_03395.polyQBinom_add_sub_mul_polyQBinom`,
  `Papers.arxiv_2304_03395.polyQBinom_mul_polyQBinom_sub_mul_polyQBinom`,
  `Papers.arxiv_2304_03395.ratFuncQBinom_product_mul_inv_sub_inv`,
  `Papers.arxiv_2304_03395.coeffLe_product_iff_ratFunc`,
  `Papers.arxiv_2304_03395.amdeberhanCallanProductConjecture_iff_ratFunc`,
  `Papers.arxiv_2304_03395.polyQBinom_product_diff_one_one_two`,
  `Papers.arxiv_2304_03395.coeffLe_product_one_one_two`: polynomial and rational equivalence of
  the two forms of Conjecture 4 and positive witness at $(k, a, b) = (1, 1, 2)$.
- `Papers.arxiv_2304_03395.inv_ratFuncQBinom_add_eq_prod`,
  `Papers.arxiv_2304_03395.inv_ratFuncQBinom_sub_inv`,
  `Papers.arxiv_2304_03395.ratFuncQBinom_product_diff_eq_sum`: Lemma 8 telescoping expansion and
  combined rational product identity.
- `Papers.arxiv_2304_03395.inv_ratFuncQBinom_sub_inv_one`,
  `Papers.arxiv_2304_03395.inv_ratFuncQBinom_sub_inv_two`,
  `Papers.arxiv_2304_03395.inv_ratFuncQBinom_sub_inv_three`: Examples 1 and 2 ($k = 1, 2, 3$).
- `Papers.arxiv_2304_03395.one_sub_X_pow_mul_polyQBinom`,
  `Papers.arxiv_2304_03395.one_sub_X_pow_mul_polyQBinom_sub_pred_sub`,
  `Papers.arxiv_2304_03395.successiveDiffQuotientPoly`,
  `Papers.arxiv_2304_03395.one_sub_X_pow_mul_successiveDiffQuotientPoly`,
  `Papers.arxiv_2304_03395.eq_successiveDiffQuotientPoly_of_mul_eq`,
  `Papers.arxiv_2304_03395.polyQBinom_sub_pred_eq_euclidean`,
  `Papers.arxiv_2304_03395.ratFuncQBinom_sub_pred_eq_euclidean`,
  `Papers.arxiv_2304_03395.isPalindromicAt_successiveDiffQuotientPoly`,
  `Papers.arxiv_2304_03395.coeff_polyQBinom_mul_one_sub_X_pow_nonneg_of_two_mul_le`,
  `Papers.arxiv_2304_03395.coeff_successiveDiffQuotientPoly_nonneg`,
  `Papers.arxiv_2304_03395.coeff_polyQBinom_sub_pred_nonneg`,
  `Papers.arxiv_2304_03395.polyQBinom_sub_one_coeffLe_of_two_mul_le`,
  `Papers.arxiv_2304_03395.polyQBinomInt_pred_coeffLe_of_two_mul_le`,
  `Papers.arxiv_2304_03395.not_polyQBinom_sub_one_coeffLe_four_three`: Lemma 9 algebraic
  unimodality decomposition, positivity of successive Gaussian polynomial differences, and
  hypothesis sharpness.

## Source correspondence

In `main.tex`, Section 4 ("Final remarks", lines 274–332):
- Conjecture 4 (lines 279–283): `QAnalogue.AmdeberhanCallanProductConjecture` (re-referenced via
  `amdeberhanCallanProductConjecture_iff_ratFunc`), `ratFuncQBinom`,
  `polyQBinom_add_sub_mul_polyQBinom`, `polyQBinom_mul_polyQBinom_sub_mul_polyQBinom`,
  `ratFuncQBinom_product_mul_inv_sub_inv`, `coeffLe_product_iff_ratFunc`,
  `polyQBinom_product_diff_one_one_two`, `coeffLe_product_one_one_two`.
- Lemma 8 (lines 288–294): `inv_ratFuncQBinom_add_eq_prod`, `inv_ratFuncQBinom_sub_inv`,
  `ratFuncQBinom_product_diff_eq_sum`.
- Example 1 (lines 296–303): `inv_ratFuncQBinom_sub_inv_one`, `inv_ratFuncQBinom_sub_inv_two`.
- Example 2 (lines 305–312): `inv_ratFuncQBinom_sub_inv_three`.
- Section 4 Remark and Lemma 9 (lines 316–331): `one_sub_X_pow_mul_polyQBinom`,
  `one_sub_X_pow_mul_polyQBinom_sub_pred_sub`, `successiveDiffQuotientPoly`,
  `one_sub_X_pow_mul_successiveDiffQuotientPoly`, `eq_successiveDiffQuotientPoly_of_mul_eq`,
  `polyQBinom_sub_pred_eq_euclidean`, `ratFuncQBinom_sub_pred_eq_euclidean`,
  `isPalindromicAt_successiveDiffQuotientPoly`,
  `coeff_polyQBinom_mul_one_sub_X_pow_nonneg_of_two_mul_le`,
  `coeff_successiveDiffQuotientPoly_nonneg`, `coeff_polyQBinom_sub_pred_nonneg`,
  `polyQBinom_sub_one_coeffLe_of_two_mul_le`, `polyQBinomInt_pred_coeffLe_of_two_mul_le`,
  `not_polyQBinom_sub_one_coeffLe_four_three`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2304_03395

/-- Scoped `ℤ[X]`-algebra structure on `ℚ[X]` within `Papers.arxiv_2304_03395`, enabling the
scalar-tower map `algebraMap ℤ[X] (RatFunc ℚ)`. -/
@[reducible]
noncomputable scoped instance instAlgebraIntPolyRatPoly : Algebra ℤ[X] ℚ[X] :=
  Polynomial.algebra ℤ ℚ

/-! ### 1. Conjecture 4 and Rational Equivalence -/

/-- The Gaussian $q$-binomial coefficient $\binom{n}{k}_q$ viewed in the rational function field
$\mathbb{Q}(X)$ via $\mathbb{Q}[X] \hookrightarrow \mathbb{Q}(X)$. -/
noncomputable def ratFuncQBinom (n k : ℕ) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQBinom ℚ n k)

/-- Definitional unfolding of `ratFuncQBinom`. -/
lemma ratFuncQBinom_def (n k : ℕ) :
    ratFuncQBinom n k = algebraMap ℚ[X] (RatFunc ℚ) (QAnalogue.polyQBinom ℚ n k) := by
  rfl

/-- Right-zero boundary value $\binom{n}{0}_q = 1$ in $\mathbb{Q}(X)$. -/
@[simp, grind =]
lemma ratFuncQBinom_zero_right (n : ℕ) : ratFuncQBinom n 0 = 1 := by
  simp [ratFuncQBinom_def]

/-- Diagonal value $\binom{n}{n}_q = 1$ in $\mathbb{Q}(X)$. -/
@[simp, grind =]
lemma ratFuncQBinom_self (n : ℕ) : ratFuncQBinom n n = 1 := by
  simp [ratFuncQBinom_def, QAnalogue.polyQBinom_def]

/-- Evaluating `QAnalogue.qBinom` at the indeterminate `RatFunc.X` in $\mathbb{Q}(X)$ agrees with
`ratFuncQBinom`. -/
lemma ratFuncQBinom_eq_qBinom_X (n k : ℕ) :
    ratFuncQBinom n k = QAnalogue.qBinom (RatFunc.X : RatFunc ℚ) n k := by
  have hm := QAnalogue.map_qBinom (algebraMap ℚ[X] (RatFunc ℚ)) (Polynomial.X : ℚ[X]) n k
  rw [ratFuncQBinom_def, QAnalogue.polyQBinom_def, ← RatFunc.algebraMap_X]
  exact hm

/-- Embedding the integer Gaussian polynomial $\binom{n}{k}_X \in \mathbb{Z}[X]$ into
$\mathbb{Q}(X)$ recovers `ratFuncQBinom n k`. -/
lemma ratFuncQBinom_eq_algebraMap_int (n k : ℕ) :
    ratFuncQBinom n k = algebraMap ℤ[X] (RatFunc ℚ) (QAnalogue.polyQBinom ℤ n k) := by
  rw [ratFuncQBinom_def, IsScalarTower.algebraMap_apply ℤ[X] ℚ[X] (RatFunc ℚ),
    Polynomial.algebraMap_def, Polynomial.coe_mapRingHom, QAnalogue.map_polyQBinom]

private lemma algebraMap_intPoly_ratFunc_injective :
    Function.Injective (algebraMap ℤ[X] (RatFunc ℚ)) := by
  rw [IsScalarTower.algebraMap_eq ℤ[X] ℚ[X] (RatFunc ℚ), RingHom.coe_comp]
  exact (RatFunc.algebraMap_injective ℚ).comp
    (Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective)

/-- Whenever $k \le n$, the rational Gaussian $q$-binomial $\binom{n}{k}_q \in \mathbb{Q}(X)$ is
nonzero. -/
lemma ratFuncQBinom_ne_zero {n k : ℕ} (hk : k ≤ n) : ratFuncQBinom n k ≠ 0 := by
  rw [ratFuncQBinom_def]
  refine RatFunc.algebraMap_ne_zero fun h0 ↦ ?_
  have hev := congrArg (Polynomial.eval (1 : ℚ)) h0
  rw [QAnalogue.polyQBinom_eval_one, Polynomial.eval_zero] at hev
  exact (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne') hev

private lemma polyQBinom_mul_polyQFactorial (n k : ℕ) (hk : k ≤ n) :
    QAnalogue.polyQBinom ℤ n k *
        (QAnalogue.polyQFactorial ℤ k * QAnalogue.polyQFactorial ℤ (n - k)) =
      QAnalogue.polyQFactorial ℤ n := by
  rw [QAnalogue.polyQBinom_def, QAnalogue.polyQFactorial_def, QAnalogue.polyQFactorial_def,
    QAnalogue.polyQFactorial_def]
  exact QAnalogue.qBinom_mul_qFactorial (Polynomial.X : ℤ[X]) hk

private lemma polyQBinom_add_swap_int (a b : ℕ) :
    QAnalogue.polyQBinom ℤ (b + a) b = QAnalogue.polyQBinom ℤ (a + b) a := by
  rw [add_comm b a, QAnalogue.polyQBinom_def, QAnalogue.polyQBinom_def]
  simpa [Nat.add_sub_cancel_left] using
    QAnalogue.qBinom_sub_self (Polynomial.X : ℤ[X]) (Nat.le_add_right a b)

/-- Polynomial $q$-factorial cancellation identity: for $k \le b$ and all $a \in \mathbb{N}$,
$\binom{a + b}{b - k}_X \binom{a + k}{k}_X = \binom{b}{k}_X \binom{b + a}{b}_X$ in
$\mathbb{Z}[X]$. -/
theorem polyQBinom_add_sub_mul_polyQBinom {k a b : ℕ} (hkb : k ≤ b) :
    QAnalogue.polyQBinom ℤ (a + b) (b - k) * QAnalogue.polyQBinom ℤ (a + k) k =
      QAnalogue.polyQBinom ℤ b k * QAnalogue.polyQBinom ℤ (b + a) b := by
  let F := QAnalogue.polyQFactorial ℤ
  let D := F (b - k) * F (a + k) * F k * F a * F b
  have hreg : IsRegular D :=
    ((((QAnalogue.isRegular_polyQFactorial ℤ (b - k)).mul
        (QAnalogue.isRegular_polyQFactorial ℤ (a + k))).mul
        (QAnalogue.isRegular_polyQFactorial ℤ k)).mul
        (QAnalogue.isRegular_polyQFactorial ℤ a)).mul
      (QAnalogue.isRegular_polyQFactorial ℤ b)
  apply hreg.right
  have h1 : QAnalogue.polyQBinom ℤ (a + b) (b - k) * (F (b - k) * F (a + k)) = F (a + b) := by
    have hsub : a + b - (b - k) = a + k := by omega
    simpa only [F, hsub] using polyQBinom_mul_polyQFactorial (a + b) (b - k) (by omega)
  have h2 : QAnalogue.polyQBinom ℤ (a + k) k * (F k * F a) = F (a + k) := by
    simpa only [F, Nat.add_sub_cancel_right] using
      polyQBinom_mul_polyQFactorial (a + k) k (Nat.le_add_left k a)
  have h3 : QAnalogue.polyQBinom ℤ b k * (F k * F (b - k)) = F b :=
    polyQBinom_mul_polyQFactorial b k hkb
  have h4 : QAnalogue.polyQBinom ℤ (b + a) b * (F b * F a) = F (a + b) := by
    have h4' := polyQBinom_mul_polyQFactorial (b + a) b (Nat.le_add_right b a)
    rw [Nat.add_sub_cancel_left] at h4'
    rw [add_comm a b]
    exact h4'
  calc
    QAnalogue.polyQBinom ℤ (a + b) (b - k) * QAnalogue.polyQBinom ℤ (a + k) k * D
      = (QAnalogue.polyQBinom ℤ (a + b) (b - k) * (F (b - k) * F (a + k))) *
          (QAnalogue.polyQBinom ℤ (a + k) k * (F k * F a)) * F b := by
        dsimp only [D]
        ring
    _ = F (a + b) * F (a + k) * F b := by rw [h1, h2]
    _ = (QAnalogue.polyQBinom ℤ b k * (F k * F (b - k))) *
          (QAnalogue.polyQBinom ℤ (b + a) b * (F b * F a)) * F (a + k) := by
        rw [h3, h4]
        ring
    _ = QAnalogue.polyQBinom ℤ b k * QAnalogue.polyQBinom ℤ (b + a) b * D := by
        dsimp only [D]
        ring

/-- Three-factor polynomial $q$-factorial identity: for $k \le a \le b$,
$\binom{a}{k}_X \binom{a + b}{b - k}_X \binom{a + k}{k}_X
= \binom{a}{k}_X \binom{b}{k}_X \binom{b + a}{b}_X$ in $\mathbb{Z}[X]$. -/
theorem polyQBinom_mul_polyQBinom_sub_mul_polyQBinom {k a b : ℕ} (hk : k ≤ a) (hab : a ≤ b) :
    QAnalogue.polyQBinom ℤ a k * QAnalogue.polyQBinom ℤ (a + b) (b - k) *
        QAnalogue.polyQBinom ℤ (a + k) k =
      QAnalogue.polyQBinom ℤ a k * QAnalogue.polyQBinom ℤ b k *
        QAnalogue.polyQBinom ℤ (b + a) b := by
  rw [mul_assoc, polyQBinom_add_sub_mul_polyQBinom (hk.trans hab), ← mul_assoc]

/-- Exact rational-function identity equating the factored reciprocal difference
$\binom{a}{k}_q \binom{b}{k}_q \binom{b + a}{b}_q
\bigl(\binom{a + k}{k}_q^{-1} - \binom{b + k}{k}_q^{-1}\bigr)$
in $\mathbb{Q}(X)$ to the integer polynomial difference
$\binom{a}{k}_X \binom{a + b}{b - k}_X - \binom{b}{k}_X \binom{a + b}{a - k}_X$ for
$0 \le k \le a \le b$. -/
theorem ratFuncQBinom_product_mul_inv_sub_inv {k a b : ℕ} (hk : k ≤ a) (hab : a ≤ b) :
    ratFuncQBinom a k * ratFuncQBinom b k * ratFuncQBinom (b + a) b *
        ((ratFuncQBinom (a + k) k)⁻¹ - (ratFuncQBinom (b + k) k)⁻¹) =
      algebraMap ℤ[X] (RatFunc ℚ)
        (QAnalogue.polyQBinom ℤ a k * QAnalogue.polyQBinom ℤ (a + b) (b - k) -
          QAnalogue.polyQBinom ℤ b k * QAnalogue.polyQBinom ℤ (a + b) (a - k)) := by
  have ha_ne : ratFuncQBinom (a + k) k ≠ 0 := ratFuncQBinom_ne_zero (Nat.le_add_left k a)
  have hb_ne : ratFuncQBinom (b + k) k ≠ 0 := ratFuncQBinom_ne_zero (Nat.le_add_left k b)
  have h1 := congrArg (algebraMap ℤ[X] (RatFunc ℚ))
    (polyQBinom_mul_polyQBinom_sub_mul_polyQBinom hk hab)
  simp only [map_mul, ← ratFuncQBinom_eq_algebraMap_int] at h1
  have h2_poly :
      QAnalogue.polyQBinom ℤ b k * QAnalogue.polyQBinom ℤ (a + b) (a - k) *
          QAnalogue.polyQBinom ℤ (b + k) k =
        QAnalogue.polyQBinom ℤ a k * QAnalogue.polyQBinom ℤ b k *
          QAnalogue.polyQBinom ℤ (b + a) b := by
    calc
      QAnalogue.polyQBinom ℤ b k * QAnalogue.polyQBinom ℤ (a + b) (a - k) *
          QAnalogue.polyQBinom ℤ (b + k) k
        = QAnalogue.polyQBinom ℤ b k *
            (QAnalogue.polyQBinom ℤ (b + a) (a - k) * QAnalogue.polyQBinom ℤ (b + k) k) := by
          rw [add_comm a b, mul_assoc]
      _ = QAnalogue.polyQBinom ℤ b k *
            (QAnalogue.polyQBinom ℤ a k * QAnalogue.polyQBinom ℤ (a + b) a) := by
          rw [polyQBinom_add_sub_mul_polyQBinom hk]
      _ = QAnalogue.polyQBinom ℤ a k * QAnalogue.polyQBinom ℤ b k *
            QAnalogue.polyQBinom ℤ (b + a) b := by
          rw [← polyQBinom_add_swap_int a b]
          ring
  have h2 := congrArg (algebraMap ℤ[X] (RatFunc ℚ)) h2_poly
  simp only [map_mul, ← ratFuncQBinom_eq_algebraMap_int] at h2
  rw [mul_sub, map_sub, map_mul, map_mul, ← ratFuncQBinom_eq_algebraMap_int,
    ← ratFuncQBinom_eq_algebraMap_int, ← ratFuncQBinom_eq_algebraMap_int,
    ← ratFuncQBinom_eq_algebraMap_int]
  have ht1 :
      ratFuncQBinom a k * ratFuncQBinom b k * ratFuncQBinom (b + a) b *
          (ratFuncQBinom (a + k) k)⁻¹ =
        ratFuncQBinom a k * ratFuncQBinom (a + b) (b - k) := by
    rw [← h1, mul_assoc _ (ratFuncQBinom (a + k) k), mul_inv_cancel₀ ha_ne, mul_one]
  have ht2 :
      ratFuncQBinom a k * ratFuncQBinom b k * ratFuncQBinom (b + a) b *
          (ratFuncQBinom (b + k) k)⁻¹ =
        ratFuncQBinom b k * ratFuncQBinom (a + b) (a - k) := by
    rw [← h2, mul_assoc _ (ratFuncQBinom (b + k) k), mul_inv_cancel₀ hb_ne, mul_one]
  rw [ht1, ht2]

/-- Pointwise equivalence between the polynomial product inequality
$\binom{b}{k}_X \binom{a + b}{a - k}_X \le_{\mathrm{coeff}} \binom{a}{k}_X \binom{a + b}{b - k}_X$
and the existence of a coefficientwise-nonnegative polynomial $P \in \mathbb{Z}[X]$ representing
$\binom{a}{k}_q \binom{b}{k}_q \binom{b + a}{b}_q
\bigl(\binom{a + k}{k}_q^{-1} - \binom{b + k}{k}_q^{-1}\bigr)$ for $k \le a \le b$. -/
theorem coeffLe_product_iff_ratFunc {k a b : ℕ} (hk : k ≤ a) (hab : a ≤ b) :
    (QAnalogue.polyQBinom ℤ b k * QAnalogue.polyQBinom ℤ (a + b) (a - k)).CoeffLe
        (QAnalogue.polyQBinom ℤ a k * QAnalogue.polyQBinom ℤ (a + b) (b - k)) ↔
      ∃ P : ℤ[X], (0 : ℤ[X]).CoeffLe P ∧
        ratFuncQBinom a k * ratFuncQBinom b k * ratFuncQBinom (b + a) b *
            ((ratFuncQBinom (a + k) k)⁻¹ - (ratFuncQBinom (b + k) k)⁻¹) =
          algebraMap ℤ[X] (RatFunc ℚ) P := by
  rw [ratFuncQBinom_product_mul_inv_sub_inv hk hab]
  refine ⟨fun hle ↦ ?_, ?_⟩
  · refine ⟨QAnalogue.polyQBinom ℤ a k * QAnalogue.polyQBinom ℤ (a + b) (b - k) -
      QAnalogue.polyQBinom ℤ b k * QAnalogue.polyQBinom ℤ (a + b) (a - k), ?_, rfl⟩
    rw [Polynomial.coeffLe_iff] at hle ⊢
    intro j
    rw [Polynomial.coeff_zero, Polynomial.coeff_sub]
    exact sub_nonneg.mpr (hle j)
  · rintro ⟨P, hP, hEq⟩
    have hP_eq := algebraMap_intPoly_ratFunc_injective hEq
    rw [Polynomial.coeffLe_iff] at hP ⊢
    intro j
    have hj := hP j
    rw [← hP_eq, Polynomial.coeff_zero, Polynomial.coeff_sub] at hj
    exact sub_nonneg.mp hj

/-- Logical equivalence between `QAnalogue.AmdeberhanCallanProductConjecture` and the rational
reciprocal-difference formulation for all $0 \le k \le a < b$. -/
theorem amdeberhanCallanProductConjecture_iff_ratFunc :
    QAnalogue.AmdeberhanCallanProductConjecture ↔
      ∀ ⦃k a b : ℕ⦄, k ≤ a → a < b →
        ∃ P : ℤ[X], (0 : ℤ[X]).CoeffLe P ∧
          ratFuncQBinom a k * ratFuncQBinom b k * ratFuncQBinom (b + a) b *
              ((ratFuncQBinom (a + k) k)⁻¹ - (ratFuncQBinom (b + k) k)⁻¹) =
            algebraMap ℤ[X] (RatFunc ℚ) P := by
  rw [QAnalogue.amdeberhanCallanProductConjecture_iff]
  refine ⟨fun h k a b hk hab ↦ (coeffLe_product_iff_ratFunc hk hab.le).mp (h hk hab),
    fun h k a b hk hab ↦ (coeffLe_product_iff_ratFunc hk hab.le).mpr (h hk hab)⟩

/-- Explicit evaluation at $(k, a, b) = (1, 1, 2)$ ($0 \le 1 \le 1 < 2$):
$\binom{1}{1}_X \binom{3}{1}_X - \binom{2}{1}_X \binom{3}{0}_X = X^2$ in $\mathbb{Z}[X]$. -/
theorem polyQBinom_product_diff_one_one_two :
    QAnalogue.polyQBinom ℤ 1 1 * QAnalogue.polyQBinom ℤ (1 + 2) (2 - 1) -
        QAnalogue.polyQBinom ℤ 2 1 * QAnalogue.polyQBinom ℤ (1 + 2) (1 - 1) =
      Polynomial.X ^ 2 := by
  change QAnalogue.polyQBinom ℤ 1 1 * QAnalogue.polyQBinom ℤ 3 1 -
    QAnalogue.polyQBinom ℤ 2 1 * QAnalogue.polyQBinom ℤ 3 0 = Polynomial.X ^ 2
  simp only [QAnalogue.polyQBinom_def, QAnalogue.qBinom_self, QAnalogue.qBinom_zero_right,
    QAnalogue.qBinom_one_right, QAnalogue.qInt_def, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Concrete non-boundary positive witness for `QAnalogue.AmdeberhanCallanProductConjecture` at
$(k, a, b) = (1, 1, 2)$ satisfying $0 < k \le a < b$. -/
theorem coeffLe_product_one_one_two :
    (QAnalogue.polyQBinom ℤ 2 1 * QAnalogue.polyQBinom ℤ (1 + 2) (1 - 1)).CoeffLe
      (QAnalogue.polyQBinom ℤ 1 1 * QAnalogue.polyQBinom ℤ (1 + 2) (2 - 1)) := by
  rw [Polynomial.coeffLe_iff]
  intro j
  have hsub :
      (QAnalogue.polyQBinom ℤ 1 1 * QAnalogue.polyQBinom ℤ (1 + 2) (2 - 1) -
          QAnalogue.polyQBinom ℤ 2 1 * QAnalogue.polyQBinom ℤ (1 + 2) (1 - 1)).coeff j =
        (Polynomial.X ^ 2 : ℤ[X]).coeff j :=
    congrArg (fun p : ℤ[X] ↦ p.coeff j) polyQBinom_product_diff_one_one_two
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow] at hsub
  split_ifs at hsub <;> omega

/-! ### 2. Lemma 8: Telescoping Rational Expansion of Reciprocal Gaussian Binomials -/

private lemma one_sub_ratFuncX_pow_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    1 - (RatFunc.X : RatFunc ℚ) ^ m ≠ 0 := by
  have hpoly : (1 - Polynomial.X ^ m : ℚ[X]) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ℚ)) h0
    simp [zero_pow (by omega : m ≠ 0)] at hev
  have hmap := RatFunc.algebraMap_ne_zero hpoly
  simpa using hmap

/-- Multiplicative expansion of the reciprocal Gaussian $q$-binomial $\binom{a + k}{k}_q^{-1}$ in
$\mathbb{Q}(X)$:
$$\frac{1}{\binom{a + k}{k}_q} = \prod_{j = 1}^k \frac{1 - q^j}{1 - q^{a + j}}.$$ -/
theorem inv_ratFuncQBinom_add_eq_prod (a k : ℕ) :
    (ratFuncQBinom (a + k) k)⁻¹ =
      ∏ j ∈ Finset.Icc 1 k,
        (1 - (RatFunc.X : RatFunc ℚ) ^ j) / (1 - (RatFunc.X : RatFunc ℚ) ^ (a + j)) := by
  let q : RatFunc ℚ := RatFunc.X
  induction k with
  | zero =>
    have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [hemp, Finset.prod_empty, Nat.add_zero, ratFuncQBinom_zero_right, inv_one]
  | succ k ih =>
    have hstep_qInt :
        QAnalogue.qBinom q (a + k + 1) (k + 1) * QAnalogue.qInt q (k + 1) =
          QAnalogue.qInt q (a + k + 1) * QAnalogue.qBinom q (a + k) k :=
      QAnalogue.qBinom_succ_mul_qInt q (a + k) k
    have hmul :
        ratFuncQBinom (a + (k + 1)) (k + 1) * (1 - q ^ (k + 1)) =
          (1 - q ^ (a + (k + 1))) * ratFuncQBinom (a + k) k := by
      rw [ratFuncQBinom_eq_qBinom_X, ratFuncQBinom_eq_qBinom_X, ← Nat.add_assoc a k 1]
      change QAnalogue.qBinom q (a + k + 1) (k + 1) * (1 - q ^ (k + 1)) =
        (1 - q ^ (a + k + 1)) * QAnalogue.qBinom q (a + k) k
      rw [← QAnalogue.one_sub_mul_qInt q (k + 1), ← QAnalogue.one_sub_mul_qInt q (a + k + 1)]
      calc
        QAnalogue.qBinom q (a + k + 1) (k + 1) * ((1 - q) * QAnalogue.qInt q (k + 1))
          = (1 - q) * (QAnalogue.qBinom q (a + k + 1) (k + 1) * QAnalogue.qInt q (k + 1)) := by
            ring
        _ = (1 - q) * QAnalogue.qInt q (a + k + 1) * QAnalogue.qBinom q (a + k) k := by
            rw [hstep_qInt, mul_assoc]
    have hb1 : ratFuncQBinom (a + (k + 1)) (k + 1) ≠ 0 :=
      ratFuncQBinom_ne_zero (Nat.le_add_left (k + 1) a)
    have hb0 : ratFuncQBinom (a + k) k ≠ 0 :=
      ratFuncQBinom_ne_zero (Nat.le_add_left k a)
    have hden : 1 - q ^ (a + (k + 1)) ≠ 0 :=
      one_sub_ratFuncX_pow_ne_zero (by omega)
    have hinv_step :
        (ratFuncQBinom (a + (k + 1)) (k + 1))⁻¹ =
          (ratFuncQBinom (a + k) k)⁻¹ * ((1 - q ^ (k + 1)) / (1 - q ^ (a + (k + 1)))) := by
      apply mul_left_cancel₀ hb1
      rw [mul_inv_cancel₀ hb1]
      calc
        1 = ((1 - q ^ (a + (k + 1))) * ratFuncQBinom (a + k) k) *
              (ratFuncQBinom (a + k) k)⁻¹ / (1 - q ^ (a + (k + 1))) := by
            rw [mul_assoc, mul_inv_cancel₀ hb0, mul_one, div_self hden]
        _ = (ratFuncQBinom (a + (k + 1)) (k + 1) * (1 - q ^ (k + 1))) *
              (ratFuncQBinom (a + k) k)⁻¹ / (1 - q ^ (a + (k + 1))) := by
            rw [hmul]
        _ = ratFuncQBinom (a + (k + 1)) (k + 1) *
              ((ratFuncQBinom (a + k) k)⁻¹ * ((1 - q ^ (k + 1)) / (1 - q ^ (a + (k + 1))))) := by
            simp only [div_eq_mul_inv]
            ring
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ← ih]
    exact hinv_step

private lemma sum_Icc_sub_succ {G : Type*} [AddCommGroup G] (T : ℕ → G) (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (T (i - 1) - T i) = T 0 - T k := by
  induction k with
  | zero =>
    have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [hemp, Finset.sum_empty, sub_self]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih, Nat.add_sub_cancel]
    abel

/-- Telescoping rational expansion of the reciprocal difference
$\binom{a + k}{k}_q^{-1} - \binom{b + k}{k}_q^{-1}$ in $\mathbb{Q}(X)$ for $a \le b$. -/
theorem inv_ratFuncQBinom_sub_inv (k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (ratFuncQBinom (a + k) k)⁻¹ - (ratFuncQBinom (b + k) k)⁻¹ =
      ∑ i ∈ Finset.Icc 1 k,
        (RatFunc.X : RatFunc ℚ) ^ (a + i) *
          ((1 - (RatFunc.X : RatFunc ℚ) ^ (b - a)) /
            (1 - (RatFunc.X : RatFunc ℚ) ^ (b + i))) *
          (∏ j ∈ Finset.Icc i k,
            (1 - (RatFunc.X : RatFunc ℚ) ^ j) /
              (1 - (RatFunc.X : RatFunc ℚ) ^ (a + j))) *
          (∏ j ∈ Finset.Icc 1 (i - 1),
            (1 - (RatFunc.X : RatFunc ℚ) ^ j) /
              (1 - (RatFunc.X : RatFunc ℚ) ^ (b + j))) := by
  let q : RatFunc ℚ := RatFunc.X
  let fa : ℕ → RatFunc ℚ := fun j ↦ (1 - q ^ j) / (1 - q ^ (a + j))
  let fb : ℕ → RatFunc ℚ := fun j ↦ (1 - q ^ j) / (1 - q ^ (b + j))
  let T : ℕ → RatFunc ℚ := fun i ↦
    (∏ j ∈ Finset.Icc (i + 1) k, fa j) * (∏ j ∈ Finset.Icc 1 i, fb j)
  have hT0 : T 0 = (ratFuncQBinom (a + k) k)⁻¹ := by
    dsimp only [T, fa, fb, q]
    have hemp : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [zero_add, hemp, Finset.prod_empty, mul_one, inv_ratFuncQBinom_add_eq_prod]
  have hTk : T k = (ratFuncQBinom (b + k) k)⁻¹ := by
    dsimp only [T, fa, fb, q]
    have hemp : Finset.Icc (k + 1) k = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [hemp, Finset.prod_empty, one_mul, inv_ratFuncQBinom_add_eq_prod]
  rw [← hT0, ← hTk, ← sum_Icc_sub_succ T k]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hi_sub : i - 1 + 1 = i := by omega
  have hIcc_a : Finset.Icc i k = insert i (Finset.Icc (i + 1) k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot_a : i ∉ Finset.Icc (i + 1) k := by
    simp only [Finset.mem_Icc]
    omega
  have hIcc_b : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot_b : i ∉ Finset.Icc 1 (i - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hpa : ∏ j ∈ Finset.Icc i k, fa j = fa i * ∏ j ∈ Finset.Icc (i + 1) k, fa j := by
    rw [hIcc_a, Finset.prod_insert hnot_a]
  have hpb : ∏ j ∈ Finset.Icc 1 i, fb j = fb i * ∏ j ∈ Finset.Icc 1 (i - 1), fb j := by
    rw [hIcc_b, Finset.prod_insert hnot_b]
  have hden_a : 1 - q ^ (a + i) ≠ 0 := one_sub_ratFuncX_pow_ne_zero (by omega)
  have hden_b : 1 - q ^ (b + i) ≠ 0 := one_sub_ratFuncX_pow_ne_zero (by omega)
  have hpow : q ^ (a + i) * q ^ (b - a) = q ^ (b + i) := by
    rw [← pow_add, show a + i + (b - a) = b + i by omega]
  have hdiff_i :
      fa i - fb i = q ^ (a + i) * ((1 - q ^ (b - a)) / (1 - q ^ (b + i))) * fa i := by
    dsimp only [fa, fb]
    field_simp [hden_a, hden_b]
    rw [← hpow]
    ring
  change T (i - 1) - T i =
    q ^ (a + i) * ((1 - q ^ (b - a)) / (1 - q ^ (b + i))) *
      (∏ j ∈ Finset.Icc i k, fa j) * (∏ j ∈ Finset.Icc 1 (i - 1), fb j)
  dsimp only [T]
  rw [hi_sub, hpa, hpb]
  calc
    (fa i * ∏ j ∈ Finset.Icc (i + 1) k, fa j) * (∏ j ∈ Finset.Icc 1 (i - 1), fb j) -
        (∏ j ∈ Finset.Icc (i + 1) k, fa j) * (fb i * ∏ j ∈ Finset.Icc 1 (i - 1), fb j)
      = (fa i - fb i) * (∏ j ∈ Finset.Icc (i + 1) k, fa j) *
          (∏ j ∈ Finset.Icc 1 (i - 1), fb j) := by ring
    _ = q ^ (a + i) * ((1 - q ^ (b - a)) / (1 - q ^ (b + i))) *
          (fa i * ∏ j ∈ Finset.Icc (i + 1) k, fa j) *
          (∏ j ∈ Finset.Icc 1 (i - 1), fb j) := by
        rw [hdiff_i]
        ring

/-- Combined rational identity for $0 \le k \le a < b$ expressing the integer polynomial difference
$\binom{a}{k}_X \binom{a + b}{b - k}_X - \binom{b}{k}_X \binom{a + b}{a - k}_X$ in $\mathbb{Q}(X)$
as $\binom{a}{k}_q \binom{b}{k}_q \binom{b + a}{b}_q$ times the telescoping rational sum. -/
theorem ratFuncQBinom_product_diff_eq_sum {k a b : ℕ} (hk : k ≤ a) (hab : a < b) :
    algebraMap ℤ[X] (RatFunc ℚ)
        (QAnalogue.polyQBinom ℤ a k * QAnalogue.polyQBinom ℤ (a + b) (b - k) -
          QAnalogue.polyQBinom ℤ b k * QAnalogue.polyQBinom ℤ (a + b) (a - k)) =
      ratFuncQBinom a k * ratFuncQBinom b k * ratFuncQBinom (b + a) b *
        ∑ i ∈ Finset.Icc 1 k,
          (RatFunc.X : RatFunc ℚ) ^ (a + i) *
            ((1 - (RatFunc.X : RatFunc ℚ) ^ (b - a)) /
              (1 - (RatFunc.X : RatFunc ℚ) ^ (b + i))) *
            (∏ j ∈ Finset.Icc i k,
              (1 - (RatFunc.X : RatFunc ℚ) ^ j) /
                (1 - (RatFunc.X : RatFunc ℚ) ^ (a + j))) *
            (∏ j ∈ Finset.Icc 1 (i - 1),
              (1 - (RatFunc.X : RatFunc ℚ) ^ j) /
                (1 - (RatFunc.X : RatFunc ℚ) ^ (b + j))) := by
  rw [← ratFuncQBinom_product_mul_inv_sub_inv hk hab.le, inv_ratFuncQBinom_sub_inv k hab.le]

/-! ### 3. Examples 1 and 2: Explicit Rational Expansions at $k = 1, 2, 3$ -/

/-- Explicit rational formula for $\binom{a + 1}{1}_q^{-1} - \binom{b + 1}{1}_q^{-1}$ in
$\mathbb{Q}(X)$ when $a \le b$. -/
theorem inv_ratFuncQBinom_sub_inv_one {a b : ℕ} (hab : a ≤ b) :
    (ratFuncQBinom (a + 1) 1)⁻¹ - (ratFuncQBinom (b + 1) 1)⁻¹ =
      ((RatFunc.X : RatFunc ℚ) ^ (a + 1) * (1 - (RatFunc.X : RatFunc ℚ)) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ (b - a))) /
        ((1 - (RatFunc.X : RatFunc ℚ) ^ (a + 1)) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ (b + 1))) := by
  rw [inv_ratFuncQBinom_sub_inv 1 hab]
  have h11 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have h10 : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
  rw [h11, Finset.sum_singleton, h11, Finset.prod_singleton, Nat.sub_self, h10, Finset.prod_empty,
    pow_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Explicit two-term rational expansion for $\binom{a + 2}{2}_q^{-1} - \binom{b + 2}{2}_q^{-1}$
in $\mathbb{Q}(X)$ when $a \le b$. -/
theorem inv_ratFuncQBinom_sub_inv_two {a b : ℕ} (hab : a ≤ b) :
    (ratFuncQBinom (a + 2) 2)⁻¹ - (ratFuncQBinom (b + 2) 2)⁻¹ =
      ((RatFunc.X : RatFunc ℚ) ^ (a + 1) * (1 - (RatFunc.X : RatFunc ℚ)) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ 2) * (1 - (RatFunc.X : RatFunc ℚ) ^ (b - a))) /
        ((1 - (RatFunc.X : RatFunc ℚ) ^ (a + 1)) * (1 - (RatFunc.X : RatFunc ℚ) ^ (a + 2)) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ (b + 1))) +
      ((RatFunc.X : RatFunc ℚ) ^ (a + 2) * (1 - (RatFunc.X : RatFunc ℚ)) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ 2) * (1 - (RatFunc.X : RatFunc ℚ) ^ (b - a))) /
        ((1 - (RatFunc.X : RatFunc ℚ) ^ (a + 2)) * (1 - (RatFunc.X : RatFunc ℚ) ^ (b + 1)) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ (b + 2))) := by
  rw [inv_ratFuncQBinom_sub_inv 2 hab]
  have h12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have h11 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have h22 : Finset.Icc 2 2 = ({2} : Finset ℕ) := by decide
  have h10 : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
  rw [h12, Finset.sum_insert (by decide), Finset.sum_singleton, h12,
    Finset.prod_insert (by decide), Finset.prod_singleton, h22, Finset.prod_singleton]
  change _ * (_ * _) * (∏ j ∈ Finset.Icc 1 0, _) + _ * _ * (∏ j ∈ Finset.Icc 1 1, _) = _
  rw [h10, Finset.prod_empty, h11, Finset.prod_singleton, pow_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Explicit three-term rational expansion for $\binom{a + 3}{3}_q^{-1} - \binom{b + 3}{3}_q^{-1}$
in $\mathbb{Q}(X)$ when $a \le b$. -/
theorem inv_ratFuncQBinom_sub_inv_three {a b : ℕ} (hab : a ≤ b) :
    (ratFuncQBinom (a + 3) 3)⁻¹ - (ratFuncQBinom (b + 3) 3)⁻¹ =
      ((RatFunc.X : RatFunc ℚ) ^ (a + 1) * (1 - (RatFunc.X : RatFunc ℚ)) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ 2) * (1 - (RatFunc.X : RatFunc ℚ) ^ 3) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ (b - a))) /
        ((1 - (RatFunc.X : RatFunc ℚ) ^ (a + 1)) * (1 - (RatFunc.X : RatFunc ℚ) ^ (a + 2)) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ (a + 3)) * (1 - (RatFunc.X : RatFunc ℚ) ^ (b + 1))) +
      ((RatFunc.X : RatFunc ℚ) ^ (a + 2) * (1 - (RatFunc.X : RatFunc ℚ)) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ 2) * (1 - (RatFunc.X : RatFunc ℚ) ^ 3) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ (b - a))) /
        ((1 - (RatFunc.X : RatFunc ℚ) ^ (a + 2)) * (1 - (RatFunc.X : RatFunc ℚ) ^ (a + 3)) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ (b + 1)) * (1 - (RatFunc.X : RatFunc ℚ) ^ (b + 2))) +
      ((RatFunc.X : RatFunc ℚ) ^ (a + 3) * (1 - (RatFunc.X : RatFunc ℚ)) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ 2) * (1 - (RatFunc.X : RatFunc ℚ) ^ 3) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ (b - a))) /
        ((1 - (RatFunc.X : RatFunc ℚ) ^ (a + 3)) * (1 - (RatFunc.X : RatFunc ℚ) ^ (b + 1)) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ (b + 2)) * (1 - (RatFunc.X : RatFunc ℚ) ^ (b + 3))) := by
  rw [inv_ratFuncQBinom_sub_inv 3 hab]
  have h13 : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have h12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have h23 : Finset.Icc 2 3 = ({2, 3} : Finset ℕ) := by decide
  have h11 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  have h33 : Finset.Icc 3 3 = ({3} : Finset ℕ) := by decide
  have h10 : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
  rw [h13, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h13, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    h23, Finset.prod_insert (by decide), Finset.prod_singleton, h33, Finset.prod_singleton]
  change _ * (_ * (_ * _)) * (∏ j ∈ Finset.Icc 1 0, _) +
      (_ * (_ * _) * (∏ j ∈ Finset.Icc 1 1, _) +
        _ * _ * (∏ j ∈ Finset.Icc 1 2, _)) = _
  rw [h10, Finset.prod_empty, h11, Finset.prod_singleton, h12, Finset.prod_insert (by decide),
    Finset.prod_singleton, pow_one]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-! ### 4. Section 4 Remark and Lemma 9: Algebraic Proof of Unimodal Positivity -/

private lemma isRegular_one_sub_X_pow {k : ℕ} (hk : 1 ≤ k) :
    IsRegular (1 - (Polynomial.X : ℤ[X]) ^ k) := by
  have heq : (1 - (Polynomial.X : ℤ[X]) ^ k) =
      (-1 : ℤ[X]) * (Polynomial.X ^ k - Polynomial.C 1) := by
    simp only [map_one]
    ring
  rw [heq]
  exact (isUnit_one.neg.isRegular).mul
    (Polynomial.monic_X_pow_sub_C (1 : ℤ) (by omega)).isRegular

private lemma coeff_X_pow_mul_eq_zero_of_lt (p : ℤ[X]) :
    ∀ {r j : ℕ}, j < r → (Polynomial.X ^ r * p).coeff j = 0
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | r + 1, 0, _ => by
    rw [pow_succ', mul_assoc]
    simp
  | r + 1, j + 1, hj => by
    rw [pow_succ', mul_assoc, Polynomial.coeff_X_mul]
    exact coeff_X_pow_mul_eq_zero_of_lt p (Nat.lt_of_succ_lt_succ hj)

private lemma one_sub_X_pow_dvd_of_dvd_X_pow_mul {k : ℕ} (hk : 1 ≤ k) :
    ∀ (m : ℕ) {p : ℤ[X]},
      (1 - (Polynomial.X : ℤ[X]) ^ k) ∣ Polynomial.X ^ m * p →
        (1 - (Polynomial.X : ℤ[X]) ^ k) ∣ p
  | 0, p, h => by simpa using h
  | m + 1, p, h => by
    obtain ⟨q, hq⟩ := h
    have hq_eq : Polynomial.X * (Polynomial.X ^ m * p) = (1 - Polynomial.X ^ k) * q := by
      rw [← hq, pow_succ', mul_assoc]
    have hq0 : q.coeff 0 = 0 := by
      have hc := congrArg (fun f : ℤ[X] ↦ f.coeff 0) hq_eq
      rw [Polynomial.coeff_X_mul_zero, sub_mul, one_mul, Polynomial.coeff_sub,
        coeff_X_pow_mul_eq_zero_of_lt q (by omega : 0 < k), sub_zero] at hc
      exact hc.symm
    obtain ⟨q', rfl⟩ := Polynomial.X_dvd_iff.mpr hq0
    have hcancel : Polynomial.X ^ m * p = (1 - Polynomial.X ^ k) * q' := by
      apply (Polynomial.monic_X (R := ℤ)).isRegular.left
      calc
        Polynomial.X * (Polynomial.X ^ m * p) = (1 - Polynomial.X ^ k) * (Polynomial.X * q') :=
          hq_eq
        _ = Polynomial.X * ((1 - Polynomial.X ^ k) * q') := by ring
    exact one_sub_X_pow_dvd_of_dvd_X_pow_mul hk m ⟨q', hcancel⟩

/-- Denominator-cleared adjacent-lower-index identity for Gaussian polynomials: whenever
$1 \le k$ and $1 \le n$,
$(1 - X^k) \binom{n}{k}_X = (1 - X^{n + 1 - k}) \binom{n}{k - 1}_X$ in $\mathbb{Z}[X]$. -/
lemma one_sub_X_pow_mul_polyQBinom {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (1 - (Polynomial.X : ℤ[X]) ^ k) * QAnalogue.polyQBinom ℤ n k =
      (1 - (Polynomial.X : ℤ[X]) ^ (n + 1 - k)) * QAnalogue.polyQBinom ℤ n (k - 1) := by
  let X : ℤ[X] := Polynomial.X
  have hk_eq : (k - 1) + 1 = k := by omega
  have hn_eq : (n - 1) + 1 = n := by omega
  have h1 := QAnalogue.qBinom_succ_mul_qInt X (n - 1) (k - 1)
  have h2 := QAnalogue.qBinom_mul_qInt_sub X (n - 1) (k - 1)
  rw [hk_eq, hn_eq] at h1
  rw [hn_eq, show n - (k - 1) = n + 1 - k by omega] at h2
  have h12 :
      QAnalogue.polyQBinom ℤ n k * QAnalogue.qInt X k =
        QAnalogue.polyQBinom ℤ n (k - 1) * QAnalogue.qInt X (n + 1 - k) := by
    rw [QAnalogue.polyQBinom_def, QAnalogue.polyQBinom_def]
    exact h1.trans h2.symm
  calc
    (1 - X ^ k) * QAnalogue.polyQBinom ℤ n k
      = (1 - X) * (QAnalogue.polyQBinom ℤ n k * QAnalogue.qInt X k) := by
        rw [← QAnalogue.one_sub_mul_qInt X k]
        ring
    _ = (1 - X) * (QAnalogue.polyQBinom ℤ n (k - 1) * QAnalogue.qInt X (n + 1 - k)) := by
        rw [h12]
    _ = (1 - X ^ (n + 1 - k)) * QAnalogue.polyQBinom ℤ n (k - 1) := by
        rw [← QAnalogue.one_sub_mul_qInt X (n + 1 - k)]
        ring

/-- Denominator-cleared Euclidean decomposition identity for $1 \le k$ and $2 k \le n$: setting
$\alpha = \lfloor n / k \rfloor$ and $d = n \bmod k$,
$$(1 - X^k) \left(\binom{n}{k}_X - \binom{n}{k - 1}_X
  - X^k \binom{n}{k - 1}_X [\alpha - 2]_{X^k}\right)
  = X^{(\alpha - 1) k} \binom{n}{k - 1}_X (1 - X^{d + 1}).$$ -/
theorem one_sub_X_pow_mul_polyQBinom_sub_pred_sub {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    (1 - (Polynomial.X : ℤ[X]) ^ k) *
        (QAnalogue.polyQBinom ℤ n k - QAnalogue.polyQBinom ℤ n (k - 1) -
          Polynomial.X ^ k * QAnalogue.polyQBinom ℤ n (k - 1) *
            QAnalogue.qInt (Polynomial.X ^ k) (n / k - 2)) =
      Polynomial.X ^ ((n / k - 1) * k) *
        (QAnalogue.polyQBinom ℤ n (k - 1) * (1 - Polynomial.X ^ (n % k + 1))) := by
  let X : ℤ[X] := Polynomial.X
  set α := n / k
  set d := n % k
  have hdiv : α * k + d = n := by
    have hd := Nat.div_add_mod n k
    rwa [mul_comm] at hd
  have hd_lt : d < k := Nat.mod_lt n (by omega)
  have hα : 2 ≤ α := (Nat.le_div_iff_mul_le (by omega)).mpr h
  have hn1 : 1 ≤ n := by omega
  have hgeom : (1 - X ^ k) * QAnalogue.qInt (X ^ k) (α - 2) = 1 - X ^ ((α - 2) * k) := by
    rw [QAnalogue.one_sub_mul_qInt (X ^ k) (α - 2), ← pow_mul, mul_comm k (α - 2)]
  have hexp1 : k + (α - 2) * k = (α - 1) * k := by
    have hα_sub : 1 + (α - 2) = α - 1 := by omega
    calc
      k + (α - 2) * k = (1 + (α - 2)) * k := by ring
      _ = (α - 1) * k := by rw [hα_sub]
  have hexp2 : (α - 1) * k + (d + 1) = n + 1 - k := by
    have hmul_sub : (α - 1) * k + k = α * k := by
      calc
        (α - 1) * k + k = ((α - 1) + 1) * k := by ring
        _ = α * k := by rw [show α - 1 + 1 = α by omega]
    omega
  calc
    (1 - X ^ k) *
        (QAnalogue.polyQBinom ℤ n k - QAnalogue.polyQBinom ℤ n (k - 1) -
          X ^ k * QAnalogue.polyQBinom ℤ n (k - 1) * QAnalogue.qInt (X ^ k) (α - 2))
      = (1 - X ^ k) * QAnalogue.polyQBinom ℤ n k -
          (1 - X ^ k) * QAnalogue.polyQBinom ℤ n (k - 1) -
          X ^ k * QAnalogue.polyQBinom ℤ n (k - 1) *
            ((1 - X ^ k) * QAnalogue.qInt (X ^ k) (α - 2)) := by
        ring
    _ = ((1 - X ^ (n + 1 - k)) - (1 - X ^ k) -
          (X ^ k - X ^ k * X ^ ((α - 2) * k))) * QAnalogue.polyQBinom ℤ n (k - 1) := by
        rw [one_sub_X_pow_mul_polyQBinom hk hn1, hgeom]
        ring
    _ = (X ^ ((α - 1) * k) - X ^ ((α - 1) * k + (d + 1))) *
          QAnalogue.polyQBinom ℤ n (k - 1) := by
        rw [← pow_add X k ((α - 2) * k), hexp1, ← hexp2]
        ring
    _ = X ^ ((α - 1) * k) * (QAnalogue.polyQBinom ℤ n (k - 1) * (1 - X ^ (d + 1))) := by
        rw [pow_add X ((α - 1) * k) (d + 1)]
        ring

/-- Existence of a polynomial quotient $V(X) \in \mathbb{Z}[X]$ satisfying
$(1 - X^k) V(X) = \binom{n}{k - 1}_X (1 - X^{d + 1})$ when $1 \le k$ and $2 k \le n$. -/
lemma exists_one_sub_X_pow_mul_eq {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    ∃ V : ℤ[X],
      (1 - (Polynomial.X : ℤ[X]) ^ k) * V =
        QAnalogue.polyQBinom ℤ n (k - 1) * (1 - Polynomial.X ^ (n % k + 1)) := by
  have hdvd_shift :
      (1 - (Polynomial.X : ℤ[X]) ^ k) ∣
        Polynomial.X ^ ((n / k - 1) * k) *
          (QAnalogue.polyQBinom ℤ n (k - 1) * (1 - Polynomial.X ^ (n % k + 1))) :=
    ⟨_, (one_sub_X_pow_mul_polyQBinom_sub_pred_sub hk h).symm⟩
  obtain ⟨V, hV⟩ := one_sub_X_pow_dvd_of_dvd_X_pow_mul hk ((n / k - 1) * k) hdvd_shift
  exact ⟨V, hV.symm⟩

/-- For $1 \le k$ and $2 k \le n$ with $d = n \bmod k$, the unique polynomial
$V(X) \in \mathbb{Z}[X]$ satisfying
$(1 - X^k) V(X) = \binom{n}{k - 1}_X (1 - X^{d + 1})$ (and `0` outside that range). -/
noncomputable def successiveDiffQuotientPoly (n k : ℕ) : ℤ[X] :=
  if h : 1 ≤ k ∧ 2 * k ≤ n then
    Classical.choose (exists_one_sub_X_pow_mul_eq h.1 h.2)
  else 0

/-- Explicit unfolding of `successiveDiffQuotientPoly`. -/
lemma successiveDiffQuotientPoly_def (n k : ℕ) :
    successiveDiffQuotientPoly n k =
      if h : 1 ≤ k ∧ 2 * k ≤ n then
        Classical.choose (exists_one_sub_X_pow_mul_eq h.1 h.2)
      else 0 := by
  rfl

/-- Defining polynomial relation
$(1 - X^k) V(X) = \binom{n}{k - 1}_X (1 - X^{d + 1})$ for `successiveDiffQuotientPoly` when
$1 \le k$ and $2 k \le n$. -/
theorem one_sub_X_pow_mul_successiveDiffQuotientPoly {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    (1 - (Polynomial.X : ℤ[X]) ^ k) * successiveDiffQuotientPoly n k =
      QAnalogue.polyQBinom ℤ n (k - 1) * (1 - Polynomial.X ^ (n % k + 1)) := by
  have hcond : 1 ≤ k ∧ 2 * k ≤ n := ⟨hk, h⟩
  rw [successiveDiffQuotientPoly_def, dite_eq_left hcond]
  exact Classical.choose_spec (exists_one_sub_X_pow_mul_eq hk h)

/-- Uniqueness of `successiveDiffQuotientPoly`: any polynomial $W \in \mathbb{Z}[X]$ satisfying
$(1 - X^k) W = \binom{n}{k - 1}_X (1 - X^{d + 1})$ for $1 \le k$ and $2 k \le n$ equals
`successiveDiffQuotientPoly n k`. -/
theorem eq_successiveDiffQuotientPoly_of_mul_eq {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n)
    {W : ℤ[X]}
    (hW : (1 - (Polynomial.X : ℤ[X]) ^ k) * W =
      QAnalogue.polyQBinom ℤ n (k - 1) * (1 - Polynomial.X ^ (n % k + 1))) :
    W = successiveDiffQuotientPoly n k :=
  (isRegular_one_sub_X_pow hk).left
    (hW.trans (one_sub_X_pow_mul_successiveDiffQuotientPoly hk h).symm)

/-- Polynomial Euclidean decomposition of $\binom{n}{k}_X - \binom{n}{k - 1}_X$ in $\mathbb{Z}[X]$
for $1 \le k$ and $2 k \le n$: writing $\alpha = \lfloor n / k \rfloor$,
$$\binom{n}{k}_X - \binom{n}{k - 1}_X
  = X^k \binom{n}{k - 1}_X [\alpha - 2]_{X^k} + X^{(\alpha - 1) k} V(X).$$ -/
theorem polyQBinom_sub_pred_eq_euclidean {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    QAnalogue.polyQBinom ℤ n k - QAnalogue.polyQBinom ℤ n (k - 1) =
      Polynomial.X ^ k * QAnalogue.polyQBinom ℤ n (k - 1) *
          QAnalogue.qInt (Polynomial.X ^ k) (n / k - 2) +
        Polynomial.X ^ ((n / k - 1) * k) * successiveDiffQuotientPoly n k := by
  apply (isRegular_one_sub_X_pow hk).left
  have h1 := one_sub_X_pow_mul_polyQBinom_sub_pred_sub hk h
  have h2 := one_sub_X_pow_mul_successiveDiffQuotientPoly hk h
  calc
    (1 - (Polynomial.X : ℤ[X]) ^ k) *
        (QAnalogue.polyQBinom ℤ n k - QAnalogue.polyQBinom ℤ n (k - 1))
      = (1 - (Polynomial.X : ℤ[X]) ^ k) *
          (QAnalogue.polyQBinom ℤ n k - QAnalogue.polyQBinom ℤ n (k - 1) -
            Polynomial.X ^ k * QAnalogue.polyQBinom ℤ n (k - 1) *
              QAnalogue.qInt (Polynomial.X ^ k) (n / k - 2)) +
          (1 - (Polynomial.X : ℤ[X]) ^ k) *
            (Polynomial.X ^ k * QAnalogue.polyQBinom ℤ n (k - 1) *
              QAnalogue.qInt (Polynomial.X ^ k) (n / k - 2)) := by
        ring
    _ = Polynomial.X ^ ((n / k - 1) * k) *
          ((1 - (Polynomial.X : ℤ[X]) ^ k) * successiveDiffQuotientPoly n k) +
          (1 - (Polynomial.X : ℤ[X]) ^ k) *
            (Polynomial.X ^ k * QAnalogue.polyQBinom ℤ n (k - 1) *
              QAnalogue.qInt (Polynomial.X ^ k) (n / k - 2)) := by
        rw [h1, h2]
    _ = (1 - (Polynomial.X : ℤ[X]) ^ k) *
          (Polynomial.X ^ k * QAnalogue.polyQBinom ℤ n (k - 1) *
            QAnalogue.qInt (Polynomial.X ^ k) (n / k - 2) +
            Polynomial.X ^ ((n / k - 1) * k) * successiveDiffQuotientPoly n k) := by
        ring

/-- Rational Euclidean decomposition of $\binom{n}{k}_q - \binom{n}{k - 1}_q$ in $\mathbb{Q}(X)$
for $1 \le k$ and $2 k \le n$: writing $\alpha = \lfloor n / k \rfloor$ and $d = n \bmod k$,
$$\binom{n}{k}_q - \binom{n}{k - 1}_q
  = q^k \binom{n}{k - 1}_q \frac{1 - q^{(\alpha - 2) k}}{1 - q^k}
    + q^{(\alpha - 1) k} \binom{n}{k - 1}_q \frac{1 - q^{d + 1}}{1 - q^k}.$$ -/
theorem ratFuncQBinom_sub_pred_eq_euclidean {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    ratFuncQBinom n k - ratFuncQBinom n (k - 1) =
      (RatFunc.X : RatFunc ℚ) ^ k * ratFuncQBinom n (k - 1) *
          ((1 - (RatFunc.X : RatFunc ℚ) ^ ((n / k - 2) * k)) /
            (1 - (RatFunc.X : RatFunc ℚ) ^ k)) +
        (RatFunc.X : RatFunc ℚ) ^ ((n / k - 1) * k) * ratFuncQBinom n (k - 1) *
          ((1 - (RatFunc.X : RatFunc ℚ) ^ (n % k + 1)) /
            (1 - (RatFunc.X : RatFunc ℚ) ^ k)) := by
  let q : RatFunc ℚ := RatFunc.X
  have hden : 1 - q ^ k ≠ 0 := one_sub_ratFuncX_pow_ne_zero hk
  have hX : algebraMap ℤ[X] (RatFunc ℚ) Polynomial.X = q := by
    rw [IsScalarTower.algebraMap_apply ℤ[X] ℚ[X] (RatFunc ℚ), Polynomial.algebraMap_def,
      Polynomial.coe_mapRingHom, Polynomial.map_X, RatFunc.algebraMap_X]
  have hqInt :
      algebraMap ℤ[X] (RatFunc ℚ) (QAnalogue.qInt (Polynomial.X ^ k) (n / k - 2)) =
        (1 - q ^ ((n / k - 2) * k)) / (1 - q ^ k) := by
    have hgeom :
        (1 - (Polynomial.X : ℤ[X]) ^ k) * QAnalogue.qInt (Polynomial.X ^ k) (n / k - 2) =
          1 - Polynomial.X ^ ((n / k - 2) * k) := by
      rw [QAnalogue.one_sub_mul_qInt, ← pow_mul, mul_comm k]
    have hmap := congrArg (algebraMap ℤ[X] (RatFunc ℚ)) hgeom
    simp only [map_mul, map_sub, map_one, map_pow, hX] at hmap
    exact (eq_div_iff hden).mpr (by rw [mul_comm]; exact hmap)
  have hV :
      algebraMap ℤ[X] (RatFunc ℚ) (successiveDiffQuotientPoly n k) =
        ratFuncQBinom n (k - 1) * ((1 - q ^ (n % k + 1)) / (1 - q ^ k)) := by
    have hmap := congrArg (algebraMap ℤ[X] (RatFunc ℚ))
      (one_sub_X_pow_mul_successiveDiffQuotientPoly hk h)
    simp only [map_mul, map_sub, map_one, map_pow, hX, ← ratFuncQBinom_eq_algebraMap_int] at hmap
    calc
      algebraMap ℤ[X] (RatFunc ℚ) (successiveDiffQuotientPoly n k)
        = (ratFuncQBinom n (k - 1) * (1 - q ^ (n % k + 1))) / (1 - q ^ k) :=
          (eq_div_iff hden).mpr (by rw [mul_comm]; exact hmap)
      _ = ratFuncQBinom n (k - 1) * ((1 - q ^ (n % k + 1)) / (1 - q ^ k)) :=
          mul_div_assoc _ _ _
  have heucl := congrArg (algebraMap ℤ[X] (RatFunc ℚ)) (polyQBinom_sub_pred_eq_euclidean hk h)
  simp only [map_sub, map_add, map_mul, map_pow, hX, ← ratFuncQBinom_eq_algebraMap_int, hqInt,
    hV] at heucl
  rw [heucl]
  ring

private lemma natDegree_one_sub_X_pow_le (m : ℕ) :
    (1 - (Polynomial.X : ℤ[X]) ^ m).natDegree ≤ m := by
  rw [sub_eq_add_neg]
  exact Polynomial.natDegree_add_le_of_degree_le
    (by simp) ((Polynomial.natDegree_neg _).le.trans (Polynomial.natDegree_X_pow_le m))

private lemma reflect_one_sub_X_pow (m : ℕ) :
    (1 - (Polynomial.X : ℤ[X]) ^ m).reflect m = -(1 - (Polynomial.X : ℤ[X]) ^ m) := by
  ext j
  rw [Polynomial.coeff_reflect, Polynomial.coeff_neg, Polynomial.coeff_sub, Polynomial.coeff_sub,
    Polynomial.coeff_one, Polynomial.coeff_one, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  by_cases hj : j ≤ m
  · rw [Polynomial.revAt_le hj]
    split_ifs <;> omega
  · rw [Polynomial.revAt_eq_self_of_lt (Nat.lt_of_not_ge hj)]
    split_ifs <;> omega

private lemma le_formalDegree_add_rem {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    k ≤ (k - 1) * (n - (k - 1)) + (n % k + 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · have h1 : 1 ≤ k - 1 := by omega
    have h2 : k + 1 ≤ n - (k - 1) := by omega
    have hprod : k + 1 ≤ (k - 1) * (n - (k - 1)) := by
      calc
        k + 1 = 1 * (k + 1) := (one_mul _).symm
        _ ≤ (k - 1) * (n - (k - 1)) := Nat.mul_le_mul h1 h2
    omega

/-- Palindromicity of `successiveDiffQuotientPoly`: for $1 \le k$ and $2 k \le n$ with
$d = n \bmod k$, the quotient polynomial $V(X) = \text{`successiveDiffQuotientPoly n k`}$ is
palindromic at formal degree $(k - 1)(n - (k - 1)) + (d + 1) - k \le (k - 1)(n - (k - 1))$. -/
theorem isPalindromicAt_successiveDiffQuotientPoly {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    PaperLib.Polynomial.IsPalindromicAt
      ((k - 1) * (n - (k - 1)) + (n % k + 1) - k) (successiveDiffQuotientPoly n k) := by
  let U := QAnalogue.polyQBinom ℤ n (k - 1)
  let V := successiveDiffQuotientPoly n k
  let d := n % k
  let DU := (k - 1) * (n - (k - 1))
  let DV := DU + (d + 1) - k
  have hk_le_sum : k ≤ DU + (d + 1) := le_formalDegree_add_rem hk h
  have hsum_eq : k + DV = DU + (d + 1) := by
    dsimp only [DV]
    omega
  have hU_pal : PaperLib.Polynomial.IsPalindromicAt DU U :=
    QAnalogue.isPalindromicAt_polyQBinom ℤ (by omega : k - 1 ≤ n)
  have hrel : (1 - (Polynomial.X : ℤ[X]) ^ k) * V = U * (1 - Polynomial.X ^ (d + 1)) :=
    one_sub_X_pow_mul_successiveDiffQuotientPoly hk h
  have hdegV : V.natDegree ≤ DV := by
    rcases eq_or_ne V 0 with hV0 | hVne
    · simp [hV0]
    · have hmon : ((Polynomial.X : ℤ[X]) ^ k - Polynomial.C 1).Monic :=
        Polynomial.monic_X_pow_sub_C (1 : ℤ) (by omega)
      have hdeg_mon : ((Polynomial.X : ℤ[X]) ^ k - Polynomial.C 1).natDegree = k :=
        Polynomial.natDegree_X_pow_sub_C (a := (1 : ℤ))
      have hneg_eq :
          (1 - (Polynomial.X : ℤ[X]) ^ k) * V =
            -(((Polynomial.X : ℤ[X]) ^ k - Polynomial.C 1) * V) := by
        simp only [map_one]
        ring
      have hlhs : ((1 - (Polynomial.X : ℤ[X]) ^ k) * V).natDegree = k + V.natDegree := by
        rw [hneg_eq, Polynomial.natDegree_neg, hmon.natDegree_mul' hVne, hdeg_mon]
      have hrhs :
          (U * (1 - (Polynomial.X : ℤ[X]) ^ (d + 1))).natDegree ≤ DU + (d + 1) :=
        Polynomial.natDegree_mul_le.trans
          (add_le_add hU_pal.natDegree_le (natDegree_one_sub_X_pow_le (d + 1)))
      rw [hrel] at hlhs
      omega
  rw [PaperLib.Polynomial.isPalindromicAt_iff]
  refine ⟨hdegV, ?_⟩
  have href_lhs :
      ((1 - (Polynomial.X : ℤ[X]) ^ k) * V).reflect (k + DV) =
        -((1 - (Polynomial.X : ℤ[X]) ^ k) * V.reflect DV) := by
    rw [Polynomial.reflect_mul _ _ (natDegree_one_sub_X_pow_le k) hdegV, reflect_one_sub_X_pow,
      neg_mul]
  have href_rhs :
      (U * (1 - (Polynomial.X : ℤ[X]) ^ (d + 1))).reflect (DU + (d + 1)) =
        -(U * (1 - (Polynomial.X : ℤ[X]) ^ (d + 1))) := by
    rw [Polynomial.reflect_mul _ _ hU_pal.natDegree_le (natDegree_one_sub_X_pow_le (d + 1)),
      hU_pal.reflect_eq, reflect_one_sub_X_pow, mul_neg]
  have href_eq :
      -((1 - (Polynomial.X : ℤ[X]) ^ k) * V.reflect DV) =
        -((1 - (Polynomial.X : ℤ[X]) ^ k) * V) := by
    rw [← href_lhs, hrel, hsum_eq, href_rhs]
  exact (isRegular_one_sub_X_pow hk).left (neg_inj.mp href_eq)

/-- Lower-half coefficient nonnegativity of $\binom{n}{k - 1}_X (1 - X^{d + 1})$ via Sylvester's
unimodality theorem (`QAnalogue.isLefschetzAt_polyQBinom`): for $k - 1 \le n$, any $m \in
\mathbb{N}$, and $2 j \le (k - 1)(n - (k - 1))$,
$[X^j]\bigl(\binom{n}{k - 1}_X (1 - X^m)\bigr) \ge 0$. -/
theorem coeff_polyQBinom_mul_one_sub_X_pow_nonneg_of_two_mul_le {n k m j : ℕ}
    (hk : k - 1 ≤ n) (hj : 2 * j ≤ (k - 1) * (n - (k - 1))) :
    0 ≤ (QAnalogue.polyQBinom ℤ n (k - 1) * (1 - Polynomial.X ^ m)).coeff j := by
  let U := QAnalogue.polyQBinom ℤ n (k - 1)
  let DU := (k - 1) * (n - (k - 1))
  have hLef : PaperLib.Polynomial.IsLefschetzAt DU U := QAnalogue.isLefschetzAt_polyQBinom hk
  have hsub : U * (1 - Polynomial.X ^ m) = U - Polynomial.X ^ m * U := by ring
  change 0 ≤ (U * (1 - Polynomial.X ^ m)).coeff j
  rw [hsub, Polynomial.coeff_sub]
  rcases lt_or_ge j m with hlt | hge
  · rw [coeff_X_pow_mul_eq_zero_of_lt U hlt, sub_zero]
    exact hLef.coeff_nonneg j
  · have hshift : (Polynomial.X ^ m * U).coeff j = U.coeff (j - m) := by
      have hidx : j = (j - m) + m := by omega
      conv_lhs => rw [hidx]
      exact Polynomial.coeff_X_pow_mul U m (j - m)
    rw [hshift]
    have hle : U.coeff (j - m) ≤ U.coeff j :=
      hLef.isModeOfFin_half.mono_left
        (i := ⟨j - m, by omega⟩) (j := ⟨j, by omega⟩)
        (by simp only [Fin.mk_le_mk]; omega)
        (by simp only [Fin.mk_le_mk]; omega)
    exact sub_nonneg.mpr hle

/-- Every coefficient of `successiveDiffQuotientPoly n k` is nonnegative when $1 \le k$ and
$2 k \le n$. -/
theorem coeff_successiveDiffQuotientPoly_nonneg {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n) (j : ℕ) :
    0 ≤ (successiveDiffQuotientPoly n k).coeff j := by
  let U := QAnalogue.polyQBinom ℤ n (k - 1)
  let V := successiveDiffQuotientPoly n k
  let d := n % k
  let DU := (k - 1) * (n - (k - 1))
  let DV := DU + (d + 1) - k
  have hd_lt : d < k := Nat.mod_lt n (by omega)
  have hDV_le_DU : DV ≤ DU := by
    dsimp only [DV]
    omega
  have hrec : V = U * (1 - Polynomial.X ^ (d + 1)) + Polynomial.X ^ k * V := by
    have hrel := one_sub_X_pow_mul_successiveDiffQuotientPoly hk h
    calc
      V = (1 - (Polynomial.X : ℤ[X]) ^ k) * V + Polynomial.X ^ k * V := by ring
      _ = U * (1 - Polynomial.X ^ (d + 1)) + Polynomial.X ^ k * V := by rw [hrel]
  have hlower : ∀ m : ℕ, 2 * m ≤ DV → 0 ≤ V.coeff m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hW : 0 ≤ (U * (1 - Polynomial.X ^ (d + 1))).coeff m :=
        coeff_polyQBinom_mul_one_sub_X_pow_nonneg_of_two_mul_le (by omega)
          (hm.trans hDV_le_DU)
      have hcoeff_rec :
          V.coeff m = (U * (1 - Polynomial.X ^ (d + 1))).coeff m +
            (Polynomial.X ^ k * V).coeff m := by
        conv_lhs => rw [hrec]
        rw [Polynomial.coeff_add]
      rw [hcoeff_rec]
      rcases lt_or_ge m k with hlt | hge
      · rw [coeff_X_pow_mul_eq_zero_of_lt V hlt, add_zero]
        exact hW
      · have hshift : (Polynomial.X ^ k * V).coeff m = V.coeff (m - k) := by
          have hidx : m = (m - k) + k := by omega
          conv_lhs => rw [hidx]
          exact Polynomial.coeff_X_pow_mul V k (m - k)
        rw [hshift]
        exact add_nonneg hW (ih (m - k) (by omega) (by omega))
  have hpal : PaperLib.Polynomial.IsPalindromicAt DV V :=
    isPalindromicAt_successiveDiffQuotientPoly hk h
  rcases le_or_gt (2 * j) DV with hj_low | hj_high
  · exact hlower j hj_low
  · rcases le_or_gt j DV with hj_le | hj_gt
    · rw [← hpal.coeff_sub hj_le]
      exact hlower (DV - j) (by omega)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hpal.natDegree_le.trans_lt hj_gt)]

private lemma coeff_mul_nonneg {p q : ℤ[X]} (hp : ∀ m : ℕ, 0 ≤ p.coeff m)
    (hq : ∀ m : ℕ, 0 ≤ q.coeff m) (j : ℕ) :
    0 ≤ (p * q).coeff j := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

private lemma coeff_X_pow_nonneg (r j : ℕ) : 0 ≤ ((Polynomial.X : ℤ[X]) ^ r).coeff j := by
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> omega

private lemma coeff_qInt_X_pow_nonneg (k m j : ℕ) :
    0 ≤ (QAnalogue.qInt ((Polynomial.X : ℤ[X]) ^ k) m).coeff j := by
  rw [QAnalogue.qInt_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [← pow_mul]
  exact coeff_X_pow_nonneg (k * i) j

/-- Coefficientwise nonnegativity of $\binom{n}{k}_X - \binom{n}{k - 1}_X \in \mathbb{Z}[X]$ for
$1 \le k$ and $2 k \le n$. -/
theorem coeff_polyQBinom_sub_pred_nonneg {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n) (j : ℕ) :
    0 ≤ (QAnalogue.polyQBinom ℤ n k - QAnalogue.polyQBinom ℤ n (k - 1)).coeff j := by
  rw [polyQBinom_sub_pred_eq_euclidean hk h, Polynomial.coeff_add]
  have h1 :
      0 ≤ (Polynomial.X ^ k * QAnalogue.polyQBinom ℤ n (k - 1) *
          QAnalogue.qInt (Polynomial.X ^ k) (n / k - 2)).coeff j :=
    coeff_mul_nonneg
      (coeff_mul_nonneg (coeff_X_pow_nonneg k) (QAnalogue.polyQBinom_coeff_nonneg n (k - 1)))
      (coeff_qInt_X_pow_nonneg k (n / k - 2)) j
  have h2 :
      0 ≤ (Polynomial.X ^ ((n / k - 1) * k) * successiveDiffQuotientPoly n k).coeff j :=
    coeff_mul_nonneg (coeff_X_pow_nonneg ((n / k - 1) * k))
      (coeff_successiveDiffQuotientPoly_nonneg hk h) j
  exact add_nonneg h1 h2

/-- Coefficientwise Gaussian polynomial monotonicity $\binom{n}{k - 1}_X \le_{\mathrm{coeff}}
\binom{n}{k}_X$ for $1 \le k$ and $2 k \le n$. -/
theorem polyQBinom_sub_one_coeffLe_of_two_mul_le {n k : ℕ} (hk : 1 ≤ k) (h : 2 * k ≤ n) :
    (QAnalogue.polyQBinom ℤ n (k - 1)).CoeffLe (QAnalogue.polyQBinom ℤ n k) := by
  rw [Polynomial.coeffLe_iff]
  intro j
  have hnn := coeff_polyQBinom_sub_pred_nonneg hk h j
  rw [Polynomial.coeff_sub] at hnn
  exact sub_nonneg.mp hnn

/-- Integer-lower-index coefficientwise Gaussian polynomial monotonicity
$\binom{n}{k - 1}_X \le_{\mathrm{coeff}} \binom{n}{k}_X$ for all $k, n \in \mathbb{N}$ satisfying
$0 \le 2 k \le n$ (covering both $k = 0$, where $\binom{n}{-1}_X = 0$, and $k \ge 1$). -/
theorem polyQBinomInt_pred_coeffLe_of_two_mul_le {n k : ℕ} (h : 2 * k ≤ n) :
    (QAnalogue.polyQBinomInt ℤ n ((k : ℤ) - 1)).CoeffLe (QAnalogue.polyQBinom ℤ n k) := by
  cases k with
  | zero =>
    rw [Nat.cast_zero, zero_sub, QAnalogue.polyQBinomInt_of_neg ℤ n (by omega : (-1 : ℤ) < 0),
      Polynomial.coeffLe_iff]
    intro j
    rw [Polynomial.coeff_zero]
    exact QAnalogue.polyQBinom_coeff_nonneg n 0 j
  | succ r =>
    have hcast : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
    rw [hcast, QAnalogue.polyQBinomInt_natCast]
    exact polyQBinom_sub_one_coeffLe_of_two_mul_le (Nat.succ_pos r) h

/-- Sharpness of the hypothesis $2 k \le n$: at $(n, k) = (4, 3)$ where $k < n$ holds but
$2 k = 6 > 4 = n$, $\binom{4}{2}_X \not\le_{\mathrm{coeff}} \binom{4}{3}_X$ because
$[X^4]\binom{4}{2}_X = 1 > 0 = [X^4]\binom{4}{3}_X$. -/
theorem not_polyQBinom_sub_one_coeffLe_four_three :
    ¬ (QAnalogue.polyQBinom ℤ 4 2).CoeffLe (QAnalogue.polyQBinom ℤ 4 3) := by
  intro hle
  have h4 := Polynomial.coeffLe_iff.mp hle 4
  have hdeg3 : (QAnalogue.polyQBinom ℤ 4 3).natDegree < 4 := by
    rw [QAnalogue.natDegree_polyQBinom ℤ (by decide : 3 ≤ 4)]
    decide
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg3, QAnalogue.polyQBinom_four_two_eq] at h4
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    show (2 : ℤ[X]) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at h4
  norm_num at h4

end Papers.arxiv_2304_03395
