module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malvina Vamvakari, "On q-Order Statistics", arXiv:2311.12634 (published in Seminaire Lotharingien
de Combinatoire 87B, 2023, Article 9), https://arxiv.org/abs/2311.12634. Original paper copyright
(c) 2023 Malvina Vamvakari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.RingTheory.HabiroRing.QMultinomial

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# $q$-Series, $q^{-1}$-Conversions, Subset Sums, and Jackson Calculus Helpers

Formalization of the basic $q$-series notation, real-parameter $q$-numbers, $q^{-1}$-conversion
identities, weighted $k$-subset sums, and Jackson $q$-calculus helpers from Section 2.1 of
Malvina Vamvakari, *On $q$-Order Statistics* (`arXiv:2311.12634`).

## Main declarations

* **Real-parameter $q$-analogues**: `Papers.arxiv_2311_12634.qReal`,
  `Papers.arxiv_2311_12634.qFallingReal`, `Papers.arxiv_2311_12634.qBinomReal`,
  `Papers.arxiv_2311_12634.qReal_natCast`, `Papers.arxiv_2311_12634.qBinomReal_natCast`.
* **Multiple $q$-Pochhammer symbols and $q^{-1}$-conversions**:
  `Papers.arxiv_2311_12634.qPochhammerMulti`, `Papers.arxiv_2311_12634.qInt_inv`,
  `Papers.arxiv_2311_12634.qFactorial_inv`, `Papers.arxiv_2311_12634.qBinom_inv`,
  `Papers.arxiv_2311_12634.qMultinom_eq_div_prod_qFactorial`,
  `Papers.arxiv_2311_12634.tailPairSum`, `Papers.arxiv_2311_12634.qMultinom_inv_eq_tailPairSum`,
  `Papers.arxiv_2311_12634.qMultinom_inv_eq_choose`,
  `Papers.arxiv_2311_12634.qMultinom_inv_three`.
* **Weighted $k$-subset sums**: `Papers.arxiv_2311_12634.sum_powersetCard_qBinom`,
  `Papers.arxiv_2311_12634.sum_powersetCard_add_one_qBinom`,
  `Papers.arxiv_2311_12634.sum_powersetCard_Icc_qBinom`,
  `Papers.arxiv_2311_12634.sum_powersetCard_qBinom_inv`,
  `Papers.arxiv_2311_12634.sum_powersetCard_Icc_qBinom_inv`,
  `Papers.arxiv_2311_12634.summable_finset_card_pow_sum`,
  `Papers.arxiv_2311_12634.tsum_finset_card_pow_sum`.
* **Jackson $q$-calculus helpers**: `Papers.arxiv_2311_12634.jacksonIntegralIcc`,
  `Papers.arxiv_2311_12634.jacksonIntegralIoi`,
  `Papers.arxiv_2311_12634.tendsto_qDeriv_nhds_one`,
  `Papers.arxiv_2311_12634.summable_pow_mul_pow`,
  `Papers.arxiv_2311_12634.jacksonIntegral_pow`,
  `Papers.arxiv_2311_12634.jacksonIntegralIcc_pow`,
  `Papers.arxiv_2311_12634.jacksonIntegral_add`,
  `Papers.arxiv_2311_12634.jacksonIntegral_sub`,
  `Papers.arxiv_2311_12634.jacksonIntegral_const_mul`,
  `Papers.arxiv_2311_12634.jacksonIntegral_finset_sum`.

## Source correspondence

From `Vamvakari.tex` (Section 2.1, lines 62--178):

* Lines 65--69: `Papers.arxiv_2311_12634.qPochhammerMulti` (extending `TauCeti.qPochhammer`).
* Lines 71--82: `Papers.arxiv_2311_12634.qReal`, `Papers.arxiv_2311_12634.qFallingReal`,
  `Papers.arxiv_2311_12634.qBinomReal`.
* Lines 84--86: `Papers.arxiv_2311_12634.qInt_inv`, `Papers.arxiv_2311_12634.qFactorial_inv`,
  `Papers.arxiv_2311_12634.qBinom_inv`.
* Eq. (2) (line 92): `Papers.arxiv_2311_12634.sum_powersetCard_qBinom`,
  `Papers.arxiv_2311_12634.sum_powersetCard_add_one_qBinom`,
  `Papers.arxiv_2311_12634.sum_powersetCard_Icc_qBinom`,
  `Papers.arxiv_2311_12634.sum_powersetCard_qBinom_inv`,
  `Papers.arxiv_2311_12634.sum_powersetCard_Icc_qBinom_inv`, and the infinite $k$-subset sum
  `Papers.arxiv_2311_12634.tsum_finset_card_pow_sum`.
* Eqs. (6) and (7) (lines 121, 126--127):
  `Papers.arxiv_2311_12634.qMultinom_eq_div_prod_qFactorial`,
  `Papers.arxiv_2311_12634.tailPairSum`, `Papers.arxiv_2311_12634.qMultinom_inv_eq_tailPairSum`,
  `Papers.arxiv_2311_12634.qMultinom_inv_eq_choose`,
  `Papers.arxiv_2311_12634.qMultinom_inv_three`.
* Eqs. (11) and (13) (lines 155--178):
  `Papers.arxiv_2311_12634.tendsto_qDeriv_nhds_one`,
  `Papers.arxiv_2311_12634.jacksonIntegralIcc`, `Papers.arxiv_2311_12634.jacksonIntegralIoi`,
  `Papers.arxiv_2311_12634.summable_pow_mul_pow`,
  `Papers.arxiv_2311_12634.jacksonIntegral_pow`,
  `Papers.arxiv_2311_12634.jacksonIntegralIcc_pow`,
  `Papers.arxiv_2311_12634.jacksonIntegral_add`,
  `Papers.arxiv_2311_12634.jacksonIntegral_sub`,
  `Papers.arxiv_2311_12634.jacksonIntegral_const_mul`,
  `Papers.arxiv_2311_12634.jacksonIntegral_finset_sum`.

## Formalization Notes

* Line 71 prints $\nu$ on the left-hand side and $n$ on the right-hand side and omits the factorial
  symbol on $[n-k]_q$; line 121 omits the factorial symbol on $[k_1]_q$.
-/

public section

namespace Papers.arxiv_2311_12634

open QCalculus

/-! ### Real-parameter $q$-numbers, $q$-falling factorials, and $q$-binomial coefficients -/

section RealQAnalogues

/-- Real-parameter $q$-number $[t]_q = \frac{1 - q^t}{1 - q}$ for $q, t \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore] noncomputable def qReal (q t : ℝ) : ℝ := (1 - q ^ t) / (1 - q)

/-- Defining quotient formula for `QCalculus.qReal`. -/
theorem qReal_def (q t : ℝ) : qReal q t = (1 - q ^ t) / (1 - q) := rfl

/-- Zero evaluation $[0]_q = 0$ for `QCalculus.qReal`. -/
@[simp, grind =]
theorem qReal_zero (q : ℝ) : qReal q 0 = 0 := by
  simp [qReal_def]

/-- Unit evaluation $[1]_q = 1$ for `QCalculus.qReal` when $q \ne 1$. -/
theorem qReal_one {q : ℝ} (hq : q ≠ 1) : qReal q 1 = 1 := by
  rw [qReal_def, Real.rpow_one, div_self (sub_ne_zero.mpr hq.symm)]

/-- Agreement of `QCalculus.qReal` with `QAnalogue.qInt` at natural numbers when $q \ne 1$. -/
theorem qReal_natCast {q : ℝ} (hq : q ≠ 1) (n : ℕ) : qReal q (n : ℝ) = QAnalogue.qInt q n := by
  rw [qReal_def, Real.rpow_natCast, qInt_eq_one_sub_pow_div hq]

/-- Nonvanishing of $[t]_q$ for $0 < q$, $q \ne 1$, and $t \ne 0$. -/
theorem qReal_ne_zero {q t : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (ht : t ≠ 0) : qReal q t ≠ 0 := by
  rw [qReal_def]
  have hqt : q ^ t ≠ 1 := fun h ↦ by
    rw [← Real.one_rpow t, Real.rpow_left_inj hq0.le zero_le_one ht] at h
    exact hq1 h
  exact div_ne_zero (sub_ne_zero.mpr hqt.symm) (sub_ne_zero.mpr hq1.symm)

/-- Strict positivity $0 < [t]_q$ for $0 < q$, $q \ne 1$, and $0 < t$. -/
theorem qReal_pos {q t : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (ht : 0 < t) : 0 < qReal q t := by
  rw [qReal_def]
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · exact div_pos (sub_pos.mpr (Real.rpow_lt_one hq0.le hlt ht)) (sub_pos.mpr hlt)
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.one_lt_rpow hgt ht)) (sub_neg.mpr hgt)

/-- Base-inversion identity $[t]_{q^{-1}} = q^{1 - t} [t]_q$ for $0 < q$ and $q \ne 1$. -/
theorem qReal_inv {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (t : ℝ) :
    qReal q⁻¹ t = q ^ (1 - t) * qReal q t := by
  rw [qReal_def, qReal_def, Real.inv_rpow hq0.le]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hqt : q ^ t ≠ 0 := (Real.rpow_pos_of_pos hq0 t).ne'
  rw [Real.rpow_sub hq0, Real.rpow_one]
  field_simp [hq0.ne', h1q, hqt]
  ring

/-- Real-parameter $q$-falling factorial $[x]_{q, k} = \prod_{j = 0}^{k - 1} [x - j]_q$. -/
@[expose, nolint defsWithUnderscore] noncomputable def qFallingReal (q x : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, qReal q (x - j)

/-- Defining product formula for `QCalculus.qFallingReal`. -/
theorem qFallingReal_def (q x : ℝ) (k : ℕ) :
    qFallingReal q x k = ∏ j ∈ Finset.range k, qReal q (x - j) := rfl

/-- Degree-zero evaluation $[x]_{q, 0} = 1$ for `QCalculus.qFallingReal`. -/
@[simp, grind =]
theorem qFallingReal_zero (q x : ℝ) : qFallingReal q x 0 = 1 := by
  simp [qFallingReal_def]

/-- Degree-one evaluation $[x]_{q, 1} = [x]_q$ for `QCalculus.qFallingReal`. -/
@[simp, grind =]
theorem qFallingReal_one (q x : ℝ) : qFallingReal q x 1 = qReal q x := by
  simp [qFallingReal_def]

/-- Rightward recurrence $[x]_{q, k + 1} = [x]_{q, k} [x - k]_q$ for `QCalculus.qFallingReal`. -/
@[grind =]
theorem qFallingReal_succ (q x : ℝ) (k : ℕ) :
    qFallingReal q x (k + 1) = qFallingReal q x k * qReal q (x - k) :=
  Finset.prod_range_succ (fun j ↦ qReal q (x - j)) k

/-- Leftward shift recurrence $[x]_{q, k + 1} = [x]_q [x - 1]_{q, k}$. -/
theorem qFallingReal_succ_left (q x : ℝ) (k : ℕ) :
    qFallingReal q x (k + 1) = qReal q x * qFallingReal q (x - 1) k := by
  rw [qFallingReal_def, qFallingReal_def, Finset.prod_range_succ', Nat.cast_zero, sub_zero,
    mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, add_comm, sub_sub]

/-- Natural-number falling-factorial bridge: $[m]_{q, n} [m - n]_q! = [m]_q!$ for $n \le m$ and
$q \ne 1$. -/
theorem qFallingReal_natCast_mul {q : ℝ} (hq : q ≠ 1) {m n : ℕ} (hnm : n ≤ m) :
    qFallingReal q (m : ℝ) n * QAnalogue.qFactorial q (m - n) = QAnalogue.qFactorial q m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hle : n ≤ m := Nat.le_of_succ_le hnm
    have hsub : m - n = (m - (n + 1)) + 1 := by omega
    have hcast : (m : ℝ) - n = ((m - n : ℕ) : ℝ) := (Nat.cast_sub hle).symm
    rw [qFallingReal_succ, mul_assoc, hcast, qReal_natCast hq (m - n), hsub,
      mul_comm (QAnalogue.qInt q _), ← QAnalogue.qFactorial_succ q (m - (n + 1)), ← hsub]
    exact ih hle

/-- Real-parameter Gaussian $q$-binomial coefficient $\binom{x}{n}_q = [x]_{q, n} / [n]_q!$. -/
@[expose, nolint defsWithUnderscore] noncomputable def qBinomReal (q x : ℝ) (n : ℕ) : ℝ :=
  qFallingReal q x n / QAnalogue.qFactorial q n

/-- Defining quotient formula for `QCalculus.qBinomReal`. -/
theorem qBinomReal_def (q x : ℝ) (n : ℕ) :
    qBinomReal q x n = qFallingReal q x n / QAnalogue.qFactorial q n := rfl

/-- Zero-order evaluation $\binom{x}{0}_q = 1$ for `QCalculus.qBinomReal`. -/
@[simp, grind =]
theorem qBinomReal_zero (q x : ℝ) : qBinomReal q x 0 = 1 := by
  simp [qBinomReal_def]

/-- Agreement of `QCalculus.qBinomReal` with `QAnalogue.qBinom` at natural numbers $n \le m$ for
$0 \le q$ and $q \ne 1$. -/
theorem qBinomReal_natCast_of_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≠ 1) {m n : ℕ} (hnm : n ≤ m) :
    qBinomReal q (m : ℝ) n = QAnalogue.qBinom q m n := by
  rw [qBinomReal_def]
  have hfn : QAnalogue.qFactorial q n ≠ 0 := (qFactorial_pos hq0 n).ne'
  have hfmn : QAnalogue.qFactorial q (m - n) ≠ 0 := (qFactorial_pos hq0 (m - n)).ne'
  refine (div_eq_iff hfn).mpr ?_
  refine mul_right_cancel₀ hfmn ?_
  rw [mul_assoc, qFallingReal_natCast_mul hq1 hnm]
  exact (QAnalogue.qBinom_mul_qFactorial q hnm).symm

/-- Agreement of `QCalculus.qBinomReal` with `QAnalogue.qBinom` at natural numbers $n \le m$ for
$0 < q$ and $q \ne 1$. -/
theorem qBinomReal_natCast {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) {m n : ℕ} (hnm : n ≤ m) :
    qBinomReal q (m : ℝ) n = QAnalogue.qBinom q m n :=
  qBinomReal_natCast_of_nonneg hq0.le hq1 hnm

end RealQAnalogues

/-! ### Multiple $q$-shifted factorials and $q^{-1}$-conversion identities -/

section QPochhammerAndInversion

/-- Multiple $q$-shifted factorial
$(a_1, \ldots, a_k; q)_n = \prod_{j=1}^k (a_j; q)_n$ over a commutative ring `R`. -/
@[expose, nolint defsWithUnderscore]
def qPochhammerMulti {R : Type*} [CommRing R] (as : List R) (q : R) (n : ℕ) : R :=
  (as.map fun a ↦ TauCeti.qPochhammer a q n).prod

/-- Defining list-product formula for `QCalculus.qPochhammerMulti`. -/
theorem qPochhammerMulti_def {R : Type*} [CommRing R] (as : List R) (q : R) (n : ℕ) :
    qPochhammerMulti as q n = (as.map fun a ↦ TauCeti.qPochhammer a q n).prod := rfl

/-- Empty-list evaluation of `QCalculus.qPochhammerMulti`. -/
@[simp, grind =]
theorem qPochhammerMulti_nil {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qPochhammerMulti ([] : List R) q n = 1 := rfl

/-- Cons unfolding of `QCalculus.qPochhammerMulti`. -/
@[simp, grind =]
theorem qPochhammerMulti_cons {R : Type*} [CommRing R] (a : R) (as : List R) (q : R) (n : ℕ) :
    qPochhammerMulti (a :: as) q n =
      TauCeti.qPochhammer a q n * qPochhammerMulti as q n := rfl

/-- Order-zero evaluation `(as; q)_0 = 1`. -/
@[simp, grind =]
theorem qPochhammerMulti_zero {R : Type*} [CommRing R] (as : List R) (q : R) :
    qPochhammerMulti as q 0 = 1 := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih]

/-- Step relation for `QCalculus.qPochhammerMulti`. -/
theorem qPochhammerMulti_succ {R : Type*} [CommRing R] (as : List R) (q : R) (n : ℕ) :
    qPochhammerMulti as q (n + 1) =
      qPochhammerMulti as q n * (as.map fun a ↦ 1 - a * q ^ n).prod := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [qPochhammerMulti_cons, TauCeti.qPochhammer_succ, ih, List.map_cons, List.prod_cons]
    ring

variable {K : Type*} [Field K]

/-- Successor form of $q$-integer base inversion: $[n + 1]_{q^{-1}} = q^{-n} [n + 1]_q$ in any
field `K` with $q \ne 0$. -/
theorem qInt_inv_succ {q : K} (hq : q ≠ 0) (n : ℕ) :
    QAnalogue.qInt q⁻¹ (n + 1) = (q ^ n)⁻¹ * QAnalogue.qInt q (n + 1) := by
  rw [QAnalogue.qInt_def, QAnalogue.qInt_def, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n = (n - i) + i := (Nat.sub_add_cancel hin).symm
  rw [h1, inv_pow]
  conv_rhs => rw [h2, pow_add]
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero i hq), mul_one]

/-- Base-inversion identity $[n]_{q^{-1}} = q^{-(n - 1)} [n]_q$ for $1 \le n$ in any field `K`
with $q \ne 0$. -/
theorem qInt_inv {q : K} (hq : q ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    QAnalogue.qInt q⁻¹ n = (q ^ (n - 1))⁻¹ * QAnalogue.qInt q n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using qInt_inv_succ hq m

/-- Base-inversion identity $[n]_{q^{-1}}! = q^{-\binom{n}{2}} [n]_q!$ in any field `K` with
$q \ne 0$. -/
theorem qFactorial_inv {q : K} (hq : q ≠ 0) (n : ℕ) :
    QAnalogue.qFactorial q⁻¹ n = (q ^ (n.choose 2))⁻¹ * QAnalogue.qFactorial q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [QAnalogue.qFactorial_succ, ih, qInt_inv_succ hq n, QAnalogue.qFactorial_succ, hch,
      pow_add, mul_inv]
    ring

/-- Base-inversion identity $\binom{n}{k}_{q^{-1}} = q^{-k(n - k)} \binom{n}{k}_q$ for $k \le n$
in any field `K` with $q \ne 0$. -/
theorem qBinom_inv {q : K} (hq : q ≠ 0) {n k : ℕ} (hkn : k ≤ n) :
    QAnalogue.qBinom q⁻¹ n k = (q ^ (k * (n - k)))⁻¹ * QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_lt_of_le hkn with heq | hlt
      · rw [heq]; simp
      · have hkn' : k ≤ n := by omega
        have hk1n : k + 1 ≤ n := by omega
        rw [QAnalogue.qBinom_succ_succ, ih hk1n, ih hkn', QAnalogue.qBinom_succ_succ',
          Nat.add_sub_add_right]
        have hexp1 : (k + 1) + (k + 1) * (n - (k + 1)) = (k + 1) * (n - k) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega]; ring
        have hexp2 : k * (n - k) + (n - k) = (k + 1) * (n - k) := by ring
        have h1 : (q⁻¹) ^ (k + 1) * (q ^ ((k + 1) * (n - (k + 1))))⁻¹ =
            (q ^ ((k + 1) * (n - k)))⁻¹ := by
          rw [inv_pow, ← mul_inv, ← pow_add, hexp1]
        have h2 : (q ^ (k * (n - k)))⁻¹ = (q ^ ((k + 1) * (n - k)))⁻¹ * q ^ (n - k) := by
          rw [← hexp2, pow_add, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero (n - k) hq), mul_one]
        rw [← mul_assoc ((q⁻¹) ^ (k + 1)), h1, h2]
        ring

/-- Quotient expression for Gaussian $q$-multinomial coefficients when the $q$-factorial
denominator is nonzero. -/
theorem qMultinom_eq_div_prod_qFactorial (q : K) {l : List ℕ}
    (hden : (l.map (QAnalogue.qFactorial q)).prod ≠ 0) :
    QAnalogue.qMultinom q l =
      QAnalogue.qFactorial q l.sum / (l.map (QAnalogue.qFactorial q)).prod :=
  eq_div_of_mul_eq hden (QAnalogue.qMultinom_mul_prod_qFactorial q l)

private lemma choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a * b + a.choose 2 + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : (a + b + 1).choose 2 = (a + b).choose 2 + (a + b) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have h2 : (b + 1).choose 2 = b.choose 2 + b := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [Nat.add_succ, h1, h2, ih, Nat.mul_succ]
    omega

/-- Tail-product exponent $\sum_{j=1}^r k_j (n - k_1 - \cdots - k_j)$ appearing in the second
$q^{-1}$-multinomial conversion formula, defined recursively by
$\mathrm{tailPairSum}\,[] = 0$ and $\mathrm{tailPairSum}\,(a :: l) = a \cdot \sum l +
\mathrm{tailPairSum}\,l$. -/
@[expose, nolint defsWithUnderscore] def tailPairSum : List ℕ → ℕ
  | [] => 0
  | a :: l => a * l.sum + tailPairSum l

/-- Defining recurrence for `QCalculus.tailPairSum`. -/
theorem tailPairSum_def (l : List ℕ) :
    tailPairSum l = match l with
      | [] => 0
      | a :: l => a * l.sum + tailPairSum l := by
  cases l <;> rfl

/-- Base evaluation `tailPairSum [] = 0`. -/
@[simp, grind =]
theorem tailPairSum_nil : tailPairSum [] = 0 := rfl

/-- Head-splitting evaluation `tailPairSum (a :: l) = a * l.sum + tailPairSum l`. -/
@[simp, grind =]
theorem tailPairSum_cons (a : ℕ) (l : List ℕ) :
    tailPairSum (a :: l) = a * l.sum + tailPairSum l := rfl

/-- Closed form relating `QCalculus.tailPairSum` to $\binom{\sum l}{2} - \sum_{a \in l}
\binom{a}{2}$. -/
theorem tailPairSum_add_sum_choose (l : List ℕ) :
    tailPairSum l + (l.map fun a ↦ a.choose 2).sum = l.sum.choose 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [tailPairSum_cons, List.map_cons, List.sum_cons, choose_two_add]
    omega

/-- Explicit indexed sum identity for `QCalculus.tailPairSum`:
$\mathrm{tailPairSum}(l) = \sum_{j = 0}^{|l| - 1} l[j] (\sum l - \sum_{i = 0}^j l[i])$. -/
theorem tailPairSum_eq_sum_range (l : List ℕ) :
    tailPairSum l =
      ∑ j ∈ Finset.range l.length,
        l.getD j 0 * (l.sum - ∑ i ∈ Finset.range (j + 1), l.getD i 0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,
      Finset.sum_range_succ' (fun j ↦
        (a :: l).getD j 0 * ((a :: l).sum - ∑ i ∈ Finset.range (j + 1), (a :: l).getD i 0))]
    simp only [zero_add, Finset.sum_range_one, List.getD_cons_zero, List.sum_cons,
      Nat.add_sub_cancel_left]
    rw [add_comm _ (a * l.sum), tailPairSum_cons, ih]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_range_succ' (fun i ↦ (a :: l).getD i 0)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_comm _ a, Nat.add_sub_add_left]

/-- Second base-inversion identity for Gaussian $q$-multinomial coefficients:
$\binom{\sum l}{l}_{q^{-1}} = q^{-\mathrm{tailPairSum}(l)} \binom{\sum l}{l}_q$ for $q \ne 0$. -/
theorem qMultinom_inv_eq_tailPairSum {q : K} (hq : q ≠ 0) (l : List ℕ) :
    QAnalogue.qMultinom q⁻¹ l = (q ^ tailPairSum l)⁻¹ * QAnalogue.qMultinom q l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [QAnalogue.qMultinom_cons, qBinom_inv hq (Nat.le_add_right a l.sum),
      Nat.add_sub_cancel_left, ih, QAnalogue.qMultinom_cons, tailPairSum_cons, pow_add, mul_inv]
    ring

/-- First base-inversion identity for Gaussian $q$-multinomial coefficients in terms of
$\binom{a}{2}$:
$\binom{\sum l}{l}_{q^{-1}} = q^{-\binom{\sum l}{2}} \bigl(\prod_{a \in l} q^{\binom{a}{2}}\bigr)
\binom{\sum l}{l}_q$ for $q \ne 0$. -/
theorem qMultinom_inv_eq_choose {q : K} (hq : q ≠ 0) (l : List ℕ) :
    QAnalogue.qMultinom q⁻¹ l =
      (q ^ (l.sum.choose 2))⁻¹ * (l.map fun a ↦ q ^ a.choose 2).prod *
        QAnalogue.qMultinom q l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hch : (a + l.sum).choose 2 = a * l.sum + a.choose 2 + l.sum.choose 2 :=
      choose_two_add a l.sum
    rw [QAnalogue.qMultinom_cons, qBinom_inv hq (Nat.le_add_right a l.sum),
      Nat.add_sub_cancel_left, ih, QAnalogue.qMultinom_cons, List.sum_cons, List.map_cons,
      List.prod_cons, hch, pow_add, pow_add, mul_inv, mul_inv]
    have ha : q ^ a.choose 2 * (q ^ a.choose 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero (a.choose 2) hq)
    linear_combination ((q ^ (a * l.sum))⁻¹ * (q ^ l.sum.choose 2)⁻¹ *
      (l.map fun x ↦ q ^ x.choose 2).prod * QAnalogue.qBinom q (a + l.sum) a *
      QAnalogue.qMultinom q l) * ha.symm

/-- Three-part base-inversion identity for Gaussian $q$-multinomial coefficients:
$\binom{a + b + c}{a, b, c}_{q^{-1}} = q^{-(a(b + c) + bc)} \binom{a + b + c}{a, b, c}_q$ for
$q \ne 0$. -/
theorem qMultinom_inv_three {q : K} (hq : q ≠ 0) (a b c : ℕ) :
    QAnalogue.qMultinom q⁻¹ [a, b, c] =
      (q ^ (a * (b + c) + b * c))⁻¹ * QAnalogue.qMultinom q [a, b, c] := by
  simpa [tailPairSum_cons, tailPairSum_nil, List.sum_cons, List.sum_nil] using
    qMultinom_inv_eq_tailPairSum hq [a, b, c]

end QPochhammerAndInversion

/-! ### Weighted $k$-subset sums for $q$-binomial coefficients -/

section SubsetSums

private lemma choose_two_le_sum_of_card_eq :
    ∀ {k : ℕ} {S : Finset ℕ}, S.card = k → k.choose 2 ≤ ∑ x ∈ S, x
  | 0, S, hS => by simp
  | k + 1, S, hS => by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℕ := S.min' hne
    have hm : m ∈ S := Finset.min'_mem S hne
    have hm_le : ∀ x ∈ S, m ≤ x := fun x hx ↦ Finset.min'_le S x hx
    let T : Finset ℕ := (S.erase m).image (· - 1)
    have hT_inj : Set.InjOn (· - 1) (S.erase m) := fun x hx y hy hxy ↦ by
      have hx1 : 1 ≤ x := by
        have hxne : x ≠ m := (Finset.mem_erase.mp hx).1
        have hxge : m ≤ x := hm_le x (Finset.mem_erase.mp hx).2
        omega
      have hy1 : 1 ≤ y := by
        have hyne : y ≠ m := (Finset.mem_erase.mp hy).1
        have hyge : m ≤ y := hm_le y (Finset.mem_erase.mp hy).2
        omega
      dsimp at hxy
      omega
    have hT_card : T.card = k := by
      rw [Finset.card_image_of_injOn hT_inj, Finset.card_erase_of_mem hm, hS, Nat.add_sub_cancel]
    have hIH := choose_two_le_sum_of_card_eq hT_card
    have hT_sum : ∑ x ∈ T, x + k = ∑ x ∈ S.erase m, x := by
      have hcard : k = ∑ _x ∈ S.erase m, 1 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hm, hS,
          Nat.add_sub_cancel]
      rw [Finset.sum_image hT_inj, hcard, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxne : x ≠ m := (Finset.mem_erase.mp hx).1
      have hxge : m ≤ x := hm_le x (Finset.mem_erase.mp hx).2
      omega
    have hS_sum : ∑ x ∈ S, x = m + ∑ x ∈ S.erase m, x := (Finset.add_sum_erase S id hm).symm
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    omega

private lemma choose_two_le_sum_val {n k : ℕ} {S : Finset (Fin n)} (hS : S.card = k) :
    k.choose 2 ≤ ∑ i ∈ S, (i : ℕ) := by
  let T : Finset ℕ := S.image Fin.val
  have hT_card : T.card = k := by
    rw [Finset.card_image_of_injective _ Fin.val_injective, hS]
  have hT_sum : ∑ x ∈ T, x = ∑ i ∈ S, (i : ℕ) :=
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.val_injective h)
  rw [← hT_sum]
  exact choose_two_le_sum_of_card_eq hT_card

/-- Weighted $k$-subset sum formula for `QAnalogue.qBinom` in 0-based coordinates on `Fin n` over
any commutative semiring `A`:
$\sum_{|S| = k} q^{\sum_{i \in S} i - \binom{k}{2}} = \binom{n}{k}_q$. -/
theorem sum_powersetCard_qBinom {A : Type*} [CommSemiring A] (q : A) {n k : ℕ} (hkn : k ≤ n) :
    (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        q ^ ((∑ i ∈ S, (i : ℕ)) - k.choose 2)) = QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hkn' : k ≤ n := Nat.le_of_succ_le_succ hkn
      let e0 : Finset (Fin n) ↪ Finset (Fin (n + 1)) :=
        Finset.mapEmbedding Fin.castSuccEmb |>.toEmbedding
      let e1 : Finset (Fin n) ↪ Finset (Fin (n + 1)) :=
        ⟨fun T ↦ insert (Fin.last n) (T.map Fin.castSuccEmb), fun T₁ T₂ h ↦ by
          have h1 : ∀ T : Finset (Fin n), Fin.last n ∉ T.map Fin.castSuccEmb := fun T hmem ↦ by
            obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hmem
            exact (Fin.castSucc_lt_last j).ne (by simp at hj)
          have her := congrArg (fun U ↦ U.erase (Fin.last n)) h
          dsimp only at her
          rw [Finset.erase_insert (h1 T₁), Finset.erase_insert (h1 T₂)] at her
          exact Finset.map_injective Fin.castSuccEmb her⟩
      have he0 : ∀ T : Finset (Fin n), e0 T = T.map Fin.castSuccEmb := fun _ ↦ rfl
      have he1 : ∀ T : Finset (Fin n), e1 T = insert (Fin.last n) (T.map Fin.castSuccEmb) :=
        fun _ ↦ rfl
      let P0 : Finset (Finset (Fin (n + 1))) :=
        (Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n))).map e0
      let P1 : Finset (Finset (Fin (n + 1))) :=
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).map e1
      have hdisj : Disjoint P0 P1 := by
        rw [Finset.disjoint_left]
        intro S hS0 hS1
        obtain ⟨T0, -, rfl⟩ := Finset.mem_map.mp hS0
        obtain ⟨T1, -, hT1⟩ := Finset.mem_map.mp hS1
        have hmem : Fin.last n ∈ e0 T0 := by
          rw [← hT1]; exact Finset.mem_insert_self _ _
        rw [he0] at hmem
        obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hmem
        exact (Fin.castSucc_lt_last j).ne (by simp at hj)
      have hpart : Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (n + 1))) = P0 ∪ P1 := by
        ext S
        simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_union,
          Finset.mem_map, P0, P1]
        constructor
        · intro hcard
          by_cases hlast : Fin.last n ∈ S
          · right
            let T : Finset (Fin n) := (S.erase (Fin.last n)).preimage Fin.castSuccEmb
              (fun _ _ _ _ h ↦ Fin.castSuccEmb.injective h)
            have hmapT : T.map Fin.castSuccEmb = S.erase (Fin.last n) := by
              ext x
              simp only [Finset.mem_map, Finset.mem_erase, T, Fin.castSuccEmb_apply]
              constructor
              · rintro ⟨j, hj, rfl⟩
                exact Finset.mem_erase.mp (Finset.mem_preimage.mp hj)
              · intro ⟨hxne, hxS⟩
                obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hxne
                exact ⟨j, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨hxne, hxS⟩), rfl⟩
            refine ⟨T, ?_, ?_⟩
            · have hc : (T.map Fin.castSuccEmb).card = k := by
                rw [hmapT, Finset.card_erase_of_mem hlast, hcard, Nat.add_sub_cancel]
              rwa [Finset.card_map] at hc
            · rw [he1, hmapT, Finset.insert_erase hlast]
          · left
            let T : Finset (Fin n) := S.preimage Fin.castSuccEmb
              (fun _ _ _ _ h ↦ Fin.castSuccEmb.injective h)
            have hmapT : T.map Fin.castSuccEmb = S := by
              ext x
              simp only [Finset.mem_map, T, Fin.castSuccEmb_apply]
              constructor
              · rintro ⟨j, hj, rfl⟩
                exact Finset.mem_preimage.mp hj
              · intro hxS
                have hxne : x ≠ Fin.last n := fun h ↦ hlast (h ▸ hxS)
                obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hxne
                exact ⟨j, Finset.mem_preimage.mpr hxS, rfl⟩
            refine ⟨T, ?_, (he0 T).trans hmapT⟩
            have hc : (T.map Fin.castSuccEmb).card = k + 1 := by rw [hmapT, hcard]
            rwa [Finset.card_map] at hc
        · rintro (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩)
          · rw [he0, Finset.card_map, hT]
          · have hnot : Fin.last n ∉ T.map Fin.castSuccEmb := fun hmem ↦ by
              obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hmem
              exact (Fin.castSucc_lt_last j).ne (by simp at hj)
            rw [he1, Finset.card_insert_of_notMem hnot, Finset.card_map, hT]
      have hsum0 : (∑ S ∈ P0, q ^ ((∑ i ∈ S, (i : ℕ)) - (k + 1).choose 2)) =
          QAnalogue.qBinom q n (k + 1) := by
        dsimp only [P0]
        rw [Finset.sum_map]
        by_cases hk1n : k + 1 ≤ n
        · refine (Finset.sum_congr rfl fun T _ ↦ ?_).trans (ih hk1n)
          rw [he0]
          simp only [Finset.sum_map, Fin.castSuccEmb_apply, Fin.val_castSucc]
        · have hlt : n < k + 1 := Nat.lt_of_not_ge hk1n
          rw [Finset.powersetCard_eq_empty.mpr (by simpa using hlt), Finset.sum_empty,
            QAnalogue.qBinom_eq_zero_of_lt q hlt]
      have hsum1 : (∑ S ∈ P1, q ^ ((∑ i ∈ S, (i : ℕ)) - (k + 1).choose 2)) =
          q ^ (n - k) * QAnalogue.qBinom q n k := by
        dsimp only [P1]
        rw [Finset.sum_map, ← ih hkn', Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hT_card : T.card = k := (Finset.mem_powersetCard.mp hT).2
        have hnot : Fin.last n ∉ T.map Fin.castSuccEmb := fun hmem ↦ by
          obtain ⟨j, -, hj⟩ := Finset.mem_map.mp hmem
          exact (Fin.castSucc_lt_last j).ne (by simp at hj)
        have hle : k.choose 2 ≤ ∑ i ∈ T, (i : ℕ) := choose_two_le_sum_val hT_card
        have hch : (k + 1).choose 2 = k.choose 2 + k := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
        rw [he1, Finset.sum_insert hnot, Finset.sum_map]
        simp only [Fin.castSuccEmb_apply, Fin.val_last, Fin.val_castSucc]
        rw [hch, show n + (∑ i ∈ T, (i : ℕ)) - (k.choose 2 + k) =
            (n - k) + ((∑ i ∈ T, (i : ℕ)) - k.choose 2) by omega, pow_add]
      rw [hpart, Finset.sum_union hdisj, hsum0, hsum1, QAnalogue.qBinom_succ_succ']

/-- Weighted $k$-subset sum formula for `QAnalogue.qBinom` in 1-based coordinates on `Fin n`:
$\sum_{|S| = k} q^{\sum_{i \in S} (i + 1) - \binom{k + 1}{2}} = \binom{n}{k}_q$. -/
theorem sum_powersetCard_add_one_qBinom {A : Type*} [CommSemiring A] (q : A) {n k : ℕ}
    (hkn : k ≤ n) :
    (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        q ^ ((∑ i ∈ S, ((i : ℕ) + 1)) - (k + 1).choose 2)) = QAnalogue.qBinom q n k := by
  rw [← sum_powersetCard_qBinom q hkn]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hScard, hch,
    Nat.add_sub_add_right]

/-- Weighted $k$-subset sum formula on `Finset.Icc 1 n` over any commutative semiring `A`:
$\sum_{S \subseteq [1, n],\, |S| = k} q^{\sum_{m \in S} m - \binom{k + 1}{2}} = \binom{n}{k}_q$. -/
theorem sum_powersetCard_Icc_qBinom {A : Type*} [CommSemiring A] (q : A) {n k : ℕ} (hkn : k ≤ n) :
    (∑ S ∈ Finset.powersetCard k (Finset.Icc 1 n),
        q ^ ((∑ i ∈ S, i) - (k + 1).choose 2)) = QAnalogue.qBinom q n k := by
  rw [← sum_powersetCard_add_one_qBinom q hkn]
  let f : Fin n ↪ ℕ := ⟨fun i ↦ (i : ℕ) + 1, fun _ _ h ↦ Fin.ext (by dsimp at h; omega)⟩
  have hf : ∀ i : Fin n, f i = (i : ℕ) + 1 := fun _ ↦ rfl
  have himg : (Finset.univ : Finset (Fin n)).map f = Finset.Icc 1 n := by
    ext m
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨i, hi⟩; rw [← hi, hf]; exact ⟨Nat.succ_pos _, i.isLt⟩
    · rintro ⟨hm1, hmn⟩
      refine ⟨⟨m - 1, by omega⟩, ?_⟩
      rw [hf]
      change m - 1 + 1 = m
      omega
  rw [← himg, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.sum_map]
  simp_rw [hf]

/-- Base-inverted weighted $k$-subset sum formula over a field `K` with $q \ne 0$:
$\sum_{|S| = k} \bigl(q^{\sum_{i \in S} i - \binom{k}{2}}\bigr)^{-1} =
q^{-k(n - k)} \binom{n}{k}_q$. -/
theorem sum_powersetCard_qBinom_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {n k : ℕ}
    (hkn : k ≤ n) :
    (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (q ^ ((∑ i ∈ S, (i : ℕ)) - k.choose 2))⁻¹) =
      (q ^ (k * (n - k)))⁻¹ * QAnalogue.qBinom q n k := by
  rw [← qBinom_inv hq hkn, ← sum_powersetCard_qBinom q⁻¹ hkn]
  refine Finset.sum_congr rfl fun S _ ↦ (inv_pow q _).symm

/-- Base-inverted weighted $k$-subset sum formula on `Finset.Icc 1 n` over a field `K` with
$q \ne 0$:
$\sum_{S \subseteq [1, n],\, |S| = k} \bigl(q^{\sum_{m \in S} m - \binom{k + 1}{2}}\bigr)^{-1} =
q^{-k(n - k)} \binom{n}{k}_q$. -/
theorem sum_powersetCard_Icc_qBinom_inv {K : Type*} [Field K] {q : K} (hq : q ≠ 0) {n k : ℕ}
    (hkn : k ≤ n) :
    (∑ S ∈ Finset.powersetCard k (Finset.Icc 1 n),
        (q ^ ((∑ i ∈ S, i) - (k + 1).choose 2))⁻¹) =
      (q ^ (k * (n - k)))⁻¹ * QAnalogue.qBinom q n k := by
  rw [← qBinom_inv hq hkn, ← sum_powersetCard_Icc_qBinom q⁻¹ hkn]
  refine Finset.sum_congr rfl fun S _ ↦ (inv_pow q _).symm

end SubsetSums

section SubsetPowSums

private noncomputable def finsetCardConsEquiv (k : ℕ) :
    ℕ × {S' : Finset ℕ // S'.card = k} ≃ {S : Finset ℕ // S.card = k + 1} := by
  classical
  refine
    { toFun := fun ⟨m, S'⟩ ↦ ⟨insert m (S'.1.image (· + (m + 1))), ?_⟩
      invFun := fun S ↦
        let m := S.1.min' (Finset.card_pos.mp (by rw [S.2]; exact Nat.succ_pos k))
        ⟨m, ⟨(S.1.erase m).image (· - (m + 1)), ?_⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hm_not : m ∉ S'.1.image (· + (m + 1)) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro x _ hx; omega
    have hinj : Function.Injective (· + (m + 1)) := fun a b h ↦ by
      dsimp at h; omega
    rw [Finset.card_insert_of_notMem hm_not, Finset.card_image_of_injective _ hinj, S'.2]
  · set m := S.1.min' (Finset.card_pos.mp (by rw [S.2]; exact Nat.succ_pos k))
    have hm_mem : m ∈ S.1 := Finset.min'_mem _ _
    have hinjOn : Set.InjOn (· - (m + 1)) (S.1.erase m : Set ℕ) := by
      intro a ha b hb hab
      have ha' : m < a := lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase ha))
        (Finset.ne_of_mem_erase ha).symm
      have hb' : m < b := lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase hb))
        (Finset.ne_of_mem_erase hb).symm
      dsimp at hab
      omega
    rw [Finset.card_image_of_injOn hinjOn, Finset.card_erase_of_mem hm_mem, S.2]
    exact Nat.add_sub_cancel k 1
  · intro ⟨m, ⟨S', hS'⟩⟩
    ext1
    · dsimp
      have hne : (insert m (S'.image (· + (m + 1)))).Nonempty := Finset.insert_nonempty _ _
      refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
        (Finset.le_min' _ _ _ fun y hy ↦ ?_)
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact le_rfl
      · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy'
        omega
    · apply Subtype.ext
      dsimp
      have hm_not : m ∉ S'.image (· + (m + 1)) := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro x _ hx; omega
      have hne : (insert m (S'.image (· + (m + 1)))).Nonempty := Finset.insert_nonempty _ _
      have hmin : (insert m (S'.image (· + (m + 1)))).min' hne = m := by
        refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
          (Finset.le_min' _ _ _ fun y hy ↦ ?_)
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact le_rfl
        · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy'
          omega
      rw [hmin, Finset.erase_insert hm_not, Finset.image_image]
      ext x
      simp only [Finset.mem_image, Function.comp_apply]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ by convert hy using 1; omega, fun hx ↦ ⟨x, hx, by omega⟩⟩
  · intro ⟨S, hS⟩
    apply Subtype.ext
    dsimp
    set m := S.min' (Finset.card_pos.mp (by rw [hS]; exact Nat.succ_pos k))
    have hm_mem : m ∈ S := Finset.min'_mem _ _
    rw [Finset.image_image]
    ext y
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Function.comp_apply]
    constructor
    · rintro (rfl | ⟨x, ⟨hxm, hxS⟩, rfl⟩)
      · exact hm_mem
      · have hxgt : m < x := lt_of_le_of_ne (Finset.min'_le _ _ hxS) hxm.symm
        convert hxS using 1; omega
    · intro hy
      rcases eq_or_lt_of_le (Finset.min'_le _ _ hy) with hmy | hmy
      · exact Or.inl hmy.symm
      · exact Or.inr ⟨y, ⟨hmy.ne', hy⟩, by omega⟩

private lemma finsetCardConsEquiv_sum (k : ℕ) (m : ℕ) (S' : {S' : Finset ℕ // S'.card = k}) :
    (∑ n ∈ (finsetCardConsEquiv k (m, S')).1, n) =
      (k + 1) * m + k + ∑ x ∈ S'.1, x := by
  classical
  have hm_not : m ∉ S'.1.image (· + (m + 1)) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro x _ hx; omega
  have hinj : Function.Injective (· + (m + 1)) := fun a b h ↦ by
    dsimp at h; omega
  change (∑ n ∈ insert m (S'.1.image (· + (m + 1))), n) = _
  rw [Finset.sum_insert hm_not, Finset.sum_image (fun a _ b _ h ↦ hinj h),
    Finset.sum_add_distrib, Finset.sum_const, S'.2, smul_eq_mul]
  ring

/-- Summability of $q^{\sum_{n \in S} n}$ over all $k$-element subsets $S \subset \mathbb{N}$
when $0 < q < 1$. -/
theorem summable_finset_card_pow_sum {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    ∀ k : ℕ, Summable fun S : {S : Finset ℕ // S.card = k} ↦ q ^ (∑ n ∈ S.1, n)
  | 0 => (summable_of_finite_alias : _)
  | k + 1 => by
    have ih := summable_finset_card_pow_sum hq₀ hq₁ k
    rw [← (finsetCardConsEquiv k).summable_iff]
    have hgeom : Summable fun m : ℕ ↦ ‖(q ^ (k + 1)) ^ m * q ^ k‖ := by
      have hqk1 : ‖q ^ (k + 1)‖ < 1 := by
        rw [norm_pow, Real.norm_of_nonneg hq₀.le]
        exact pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero k)
      exact ((summable_geometric_of_lt_one (norm_nonneg _) hqk1).mul_right ‖q ^ k‖).congr
        fun m ↦ by simp only [norm_mul, norm_pow]
    have hih_norm : Summable fun S' : {S' : Finset ℕ // S'.card = k} ↦
        ‖q ^ (∑ n ∈ S'.1, n)‖ :=
      ih.congr fun S' ↦ (Real.norm_of_nonneg (pow_nonneg hq₀.le _)).symm
    refine (summable_mul_of_summable_norm hgeom hih_norm).congr fun p ↦ ?_
    dsimp only [Function.comp_apply]
    rw [finsetCardConsEquiv_sum, pow_add q ((k + 1) * p.1 + k), pow_add q ((k + 1) * p.1) k,
      pow_mul]
where
  summable_of_finite_alias :
      Summable fun S : {S : Finset ℕ // S.card = 0} ↦ q ^ (∑ n ∈ S.1, n) := by
    have : Finite {S : Finset ℕ // S.card = 0} := by
      refine Finite.of_equiv Unit ⟨fun _ ↦ ⟨∅, rfl⟩, fun _ ↦ (), fun _ ↦ rfl, ?_⟩
      intro ⟨S, hS⟩; exact Subtype.ext (Finset.card_eq_zero.mp hS).symm
    exact Summable.of_finite

/-- Exact generating sum over $k$-element subsets of $\mathbb{N}$:
$\sum_{|S| = k} q^{\sum_{n \in S} n} = \frac{q^{\binom{k}{2}}}{(1 - q)^k [k]_q!}$
for $0 < q < 1$ and $k \in \mathbb{N}$. -/
theorem tsum_finset_card_pow_sum {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    ∀ k : ℕ,
      (∑' S : {S : Finset ℕ // S.card = k}, q ^ (∑ n ∈ S.1, n)) =
        q ^ (k.choose 2) / ((1 - q) ^ k * QAnalogue.qFactorial q k)
  | 0 => by
    rw [tsum_eq_single (⟨∅, rfl⟩ : {S : Finset ℕ // S.card = 0})
      fun ⟨S, hS⟩ hne ↦ absurd (Subtype.ext (Finset.card_eq_zero.mp hS)) hne]
    simp
  | k + 1 => by
    have ih := tsum_finset_card_pow_sum hq₀ hq₁ k
    rw [← (finsetCardConsEquiv k).tsum_eq]
    have hgeom_val : Summable fun m : ℕ ↦ (q ^ (k + 1)) ^ m * q ^ k := by
      have hqk1 : 0 ≤ q ^ (k + 1) := pow_nonneg hq₀.le _
      have hqk1_lt : q ^ (k + 1) < 1 := pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero k)
      exact (summable_geometric_of_lt_one hqk1 hqk1_lt).mul_right (q ^ k)
    have hgeom_norm : Summable fun m : ℕ ↦ ‖(q ^ (k + 1)) ^ m * q ^ k‖ :=
      hgeom_val.congr fun m ↦ (Real.norm_of_nonneg (by positivity)).symm
    have hih_norm : Summable fun S' : {S' : Finset ℕ // S'.card = k} ↦
        ‖q ^ (∑ n ∈ S'.1, n)‖ :=
      (summable_finset_card_pow_sum hq₀ hq₁ k).congr fun S' ↦
        (Real.norm_of_nonneg (pow_nonneg hq₀.le _)).symm
    have hprod := tsum_mul_tsum_of_summable_norm hgeom_norm hih_norm
    have hcongr : (∑' p : ℕ × {S' : Finset ℕ // S'.card = k},
        q ^ (∑ n ∈ (finsetCardConsEquiv k p).1, n)) =
        ∑' p : ℕ × {S' : Finset ℕ // S'.card = k},
          ((q ^ (k + 1)) ^ p.1 * q ^ k) * q ^ (∑ n ∈ p.2.1, n) := by
      refine tsum_congr fun p ↦ ?_
      rw [finsetCardConsEquiv_sum, pow_add q ((k + 1) * p.1 + k), pow_add q ((k + 1) * p.1) k,
        pow_mul]
    rw [hcongr, ← hprod, tsum_mul_right,
      tsum_geometric_of_lt_one (pow_nonneg hq₀.le _) (pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero k)),
      ih]
    have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq₁).ne'
    have hfac : QAnalogue.qFactorial q k ≠ 0 := (QCalculus.qFactorial_pos hq₀.le k).ne'
    have h1qk : 1 - q ^ (k + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (Nat.succ_ne_zero k))).ne'
    have hch : (k + 1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
    rw [QAnalogue.qFactorial_succ, pow_succ (1 - q) k, hch, pow_add]
    have hstep : (1 - q) ^ k * (1 - q) * (QAnalogue.qFactorial q k * QAnalogue.qInt q (k + 1)) =
        ((1 - q) * QAnalogue.qInt q (k + 1)) * ((1 - q) ^ k * QAnalogue.qFactorial q k) := by ring
    rw [hstep, QAnalogue.one_sub_mul_qInt]
    field_simp

end SubsetPowSums

/-! ### Jackson $q$-derivative limit, definite/improper $q$-integrals, and linearity -/

section QCalculusHelpers

/-- Definite Jackson $q$-integral over $[a, b]$:
$\int_a^b f(x)\,d_q x = \int_0^b f(x)\,d_q x - \int_0^a f(x)\,d_q x$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def jacksonIntegralIcc {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (f : 𝕜 → 𝕜)
    (a b : 𝕜) : 𝕜 :=
  jacksonIntegral q f b - jacksonIntegral q f a

/-- Defining difference formula for `QCalculus.jacksonIntegralIcc`. -/
theorem jacksonIntegralIcc_def {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (f : 𝕜 → 𝕜) (a b : 𝕜) :
    jacksonIntegralIcc q f a b = jacksonIntegral q f b - jacksonIntegral q f a := rfl

/-- Reduction $\int_0^b f(x)\,d_q x$ of `QCalculus.jacksonIntegralIcc` at lower limit `0`. -/
@[simp, grind =]
theorem jacksonIntegralIcc_zero_left {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (f : 𝕜 → 𝕜) (b : 𝕜) :
    jacksonIntegralIcc q f 0 b = jacksonIntegral q f b := by
  simp [jacksonIntegralIcc_def]

/-- Vanishing of `QCalculus.jacksonIntegralIcc` on a degenerate interval $[a, a]$. -/
@[simp, grind =]
theorem jacksonIntegralIcc_self {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) :
    jacksonIntegralIcc q f a a = 0 := by
  simp [jacksonIntegralIcc_def]

/-- Vanishing of `QCalculus.jacksonIntegralIcc` at $q = 1$. -/
@[simp, grind =]
theorem jacksonIntegralIcc_one_left {𝕜 : Type*} [NormedField 𝕜] (f : 𝕜 → 𝕜) (a b : 𝕜) :
    jacksonIntegralIcc 1 f a b = 0 := by
  simp [jacksonIntegralIcc_def]

/-- Interval additivity $\int_a^b f\,d_q x + \int_b^c f\,d_q x = \int_a^c f\,d_q x$. -/
theorem jacksonIntegralIcc_add_jacksonIntegralIcc {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜)
    (f : 𝕜 → 𝕜) (a b c : 𝕜) :
    jacksonIntegralIcc q f a b + jacksonIntegralIcc q f b c = jacksonIntegralIcc q f a c := by
  simp only [jacksonIntegralIcc_def]; ring

/-- Improper Jackson $q$-integral over $[0, \infty)$:
$\int_0^\infty f(x)\,d_q x = (1 - q) \sum_{n = -\infty}^\infty q^n f(q^n)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def jacksonIntegralIoi {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (f : 𝕜 → 𝕜) : 𝕜 :=
  (1 - q) * ∑' n : ℤ, q ^ n * f (q ^ n)

/-- Defining bilateral series formula for `QCalculus.jacksonIntegralIoi`. -/
theorem jacksonIntegralIoi_def {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (f : 𝕜 → 𝕜) :
    jacksonIntegralIoi q f = (1 - q) * ∑' n : ℤ, q ^ n * f (q ^ n) := rfl

/-- Vanishing of `QCalculus.jacksonIntegralIoi` at $q = 1$. -/
@[simp, grind =]
theorem jacksonIntegralIoi_one_left {𝕜 : Type*} [NormedField 𝕜] (f : 𝕜 → 𝕜) :
    jacksonIntegralIoi 1 f = 0 := by
  simp [jacksonIntegralIoi_def]

/-- Classical limit of the Jackson $q$-derivative as $q \to 1$: if `f` has derivative `f'` at
`x ≠ 0`, then $D_q f(x) \to f'(x)$ along `nhdsWithin 1 {1}ᶜ`. -/
theorem tendsto_qDeriv_nhds_one {𝕜 : Type*} [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜} {f' x : 𝕜}
    (hf : HasDerivAt f f' x) (hx : x ≠ 0) :
    Filter.Tendsto (fun q : 𝕜 ↦ qDeriv q f x) (nhdsWithin 1 {1}ᶜ) (nhds f') := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf
  have hmap : Filter.Tendsto (fun q : 𝕜 ↦ q * x) (nhdsWithin 1 {1}ᶜ) (nhdsWithin x {x}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa only [one_mul] using
        ((continuous_mul_const x).tendsto (1 : 𝕜)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with q hq
      intro hqx
      rw [Set.mem_singleton_iff] at hqx
      exact hq (mul_right_cancel₀ hx (by simpa only [one_mul] using hqx))
  refine (hslope.comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  dsimp only [Function.comp_apply]
  rw [slope_def_field, qDeriv_of_ne_zero hx]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have hqm1 : q * x - x = -((1 - q) * x) := by ring
  have hqx : q * x - x ≠ 0 := by rw [hqm1]; exact neg_ne_zero.mpr (mul_ne_zero h1q hx)
  rw [hqm1]
  field_simp [h1q, hx]
  ring

/-- Summability of the Jackson integral series for $x^k$ when $\lVert q \rVert < 1$ over any
normed field `𝕜`. -/
theorem summable_pow_mul_pow_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    (k : ℕ) (a : 𝕜) : Summable fun n : ℕ ↦ q ^ n * (a * q ^ n) ^ k := by
  have hqpow : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  have hgeom : Summable fun n : ℕ ↦ a ^ k * (q ^ (k + 1)) ^ n :=
    (summable_geometric_of_norm_lt_one hqpow).mul_left (a ^ k)
  refine hgeom.congr fun n ↦ ?_
  calc a ^ k * (q ^ (k + 1)) ^ n
      = a ^ k * (q ^ n * (q ^ n) ^ k) := by
        rw [← pow_mul, mul_comm (k + 1) n, pow_mul, pow_succ]; ring
    _ = q ^ n * (a * q ^ n) ^ k := by rw [mul_pow]; ring

/-- Summability of the Jackson integral series for $x^k$ on `ℝ` when $0 < q < 1$. -/
theorem summable_pow_mul_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) (a : ℝ) :
    Summable fun n : ℕ ↦ q ^ n * (a * q ^ n) ^ k :=
  summable_pow_mul_pow_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq0.le]) k a

/-- Jackson $q$-integral of a monomial $x^k$ over any normed field `𝕜` with
$\lVert q \rVert < 1$: $\int_0^a x^k\,d_q x = \frac{a^{k + 1}}{[k + 1]_q}$. -/
theorem jacksonIntegral_pow_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (k : ℕ) (a : 𝕜) :
    jacksonIntegral q (fun x ↦ x ^ k) a = a ^ (k + 1) / QAnalogue.qInt q (k + 1) := by
  have hqpow : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  have hq1 : q ≠ 1 := fun h ↦ by simp [h] at hq
  have hterm : (fun n : ℕ ↦ q ^ n * (a * q ^ n) ^ k) =
      fun n : ℕ ↦ a ^ k * (q ^ (k + 1)) ^ n := funext fun n ↦ by
    calc q ^ n * (a * q ^ n) ^ k
        = a ^ k * (q ^ n * (q ^ n) ^ k) := by rw [mul_pow]; ring
      _ = a ^ k * (q ^ (k + 1)) ^ n := by
        rw [← pow_succ', ← pow_mul, mul_comm n (k + 1), pow_mul]
  rw [jacksonIntegral_def, hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hqpow,
    qInt_eq_one_sub_pow_div hq1]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have h1qk : 1 - q ^ (k + 1) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [← h, norm_one] at hqpow; exact lt_irrefl 1 hqpow
  field_simp [h1q, h1qk]
  ring

/-- Jackson $q$-integral of a monomial $x^k$ on `ℝ` for $0 < q < 1$:
$\int_0^a x^k\,d_q x = \frac{a^{k + 1}}{[k + 1]_q}$. -/
theorem jacksonIntegral_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) (a : ℝ) :
    jacksonIntegral q (fun x ↦ x ^ k) a = a ^ (k + 1) / QAnalogue.qInt q (k + 1) :=
  jacksonIntegral_pow_of_norm_lt_one (by rwa [Real.norm_of_nonneg hq0.le]) k a

/-- Definite Jackson $q$-integral of a monomial $x^k$ over $[a, b]$ on `ℝ` for $0 < q < 1$:
$\int_a^b x^k\,d_q x = \frac{b^{k + 1} - a^{k + 1}}{[k + 1]_q}$. -/
theorem jacksonIntegralIcc_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) (a b : ℝ) :
    jacksonIntegralIcc q (fun x ↦ x ^ k) a b =
      (b ^ (k + 1) - a ^ (k + 1)) / QAnalogue.qInt q (k + 1) := by
  rw [jacksonIntegralIcc_def, jacksonIntegral_pow hq0 hq1, jacksonIntegral_pow hq0 hq1, sub_div]

/-- Additivity of `QCalculus.jacksonIntegral` under summability of the defining series. -/
theorem jacksonIntegral_add {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} {f g : 𝕜 → 𝕜} {a : 𝕜}
    (hf : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n))
    (hg : Summable fun n : ℕ ↦ q ^ n * g (a * q ^ n)) :
    jacksonIntegral q (fun t ↦ f t + g t) a =
      jacksonIntegral q f a + jacksonIntegral q g a := by
  rw [jacksonIntegral_def, jacksonIntegral_def, jacksonIntegral_def]
  have hsum : (∑' n : ℕ, q ^ n * (f (a * q ^ n) + g (a * q ^ n))) =
      (∑' n : ℕ, q ^ n * f (a * q ^ n)) + ∑' n : ℕ, q ^ n * g (a * q ^ n) := by
    simp_rw [mul_add]
    exact hf.tsum_add hg
  rw [hsum, mul_add]

/-- Subtractivity of `QCalculus.jacksonIntegral` under summability of the defining series. -/
theorem jacksonIntegral_sub {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} {f g : 𝕜 → 𝕜} {a : 𝕜}
    (hf : Summable fun n : ℕ ↦ q ^ n * f (a * q ^ n))
    (hg : Summable fun n : ℕ ↦ q ^ n * g (a * q ^ n)) :
    jacksonIntegral q (fun t ↦ f t - g t) a =
      jacksonIntegral q f a - jacksonIntegral q g a := by
  rw [jacksonIntegral_def, jacksonIntegral_def, jacksonIntegral_def]
  have hsum : (∑' n : ℕ, q ^ n * (f (a * q ^ n) - g (a * q ^ n))) =
      (∑' n : ℕ, q ^ n * f (a * q ^ n)) - ∑' n : ℕ, q ^ n * g (a * q ^ n) := by
    simp_rw [mul_sub]
    exact hf.tsum_sub hg
  rw [hsum, mul_sub]

/-- Left scalar linearity of `QCalculus.jacksonIntegral`. -/
theorem jacksonIntegral_const_mul {𝕜 : Type*} [NormedField 𝕜] (q c : 𝕜) (f : 𝕜 → 𝕜) (a : 𝕜) :
    jacksonIntegral q (fun t ↦ c * f t) a = c * jacksonIntegral q f a := by
  rw [jacksonIntegral_def, jacksonIntegral_def]
  simp_rw [mul_left_comm (q ^ _) c, tsum_mul_left]
  ring

/-- Finite-sum linearity of `QCalculus.jacksonIntegral` under summability of each summand's
defining series. -/
theorem jacksonIntegral_finset_sum {𝕜 : Type*} [NormedField 𝕜] {ι : Type*} (s : Finset ι)
    (q : 𝕜) (f : ι → 𝕜 → 𝕜) (a : 𝕜)
    (hf : ∀ i ∈ s, Summable fun n : ℕ ↦ q ^ n * f i (a * q ^ n)) :
    jacksonIntegral q (fun t ↦ ∑ i ∈ s, f i t) a =
      ∑ i ∈ s, jacksonIntegral q (f i) a := by
  rw [jacksonIntegral_def]
  simp_rw [Finset.mul_sum, jacksonIntegral_def]
  have hsum : (∑' n : ℕ, ∑ i ∈ s, q ^ n * f i (a * q ^ n)) =
      ∑ i ∈ s, ∑' n : ℕ, q ^ n * f i (a * q ^ n) :=
    Summable.tsum_finsetSum hf
  rw [hsum, Finset.mul_sum]

end QCalculusHelpers

end Papers.arxiv_2311_12634
