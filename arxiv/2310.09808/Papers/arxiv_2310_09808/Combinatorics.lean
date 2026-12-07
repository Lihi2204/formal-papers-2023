module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadJavad Vaez, Alireza Hosseini, Kamal
   Jamshidi, "An Alternative Approach to Inverse Z-Transform of Rational Functions",
   arXiv:2310.09808, https://arxiv.org/abs/2310.09808. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Combinatorics.Enumerative.Twelvefold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Combinatorial Identities for Rational Inverse Z-Transforms

This module formalizes the extended binomial coefficients, falling factorials, alternating
ball-in-box sums, and Appendix A polynomial-interpolation identities from
Vaez--Hosseini--Jamshidi (`arXiv:2310.09808v3`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_09808.paperChoose`: integer-argument binomial coefficient matching Remark 1
  (zero whenever $\kappa > \nu$ or either argument is negative), with symmetry and
  falling-factorial division identities.
- `Papers.arxiv_2310_09808.fallingFact`: falling factorial (Eq. (2.9)) over any
  commutative ring, plus the factorization identity Eq. (A.41) and its vanishing for $n < 2k$.
- `Papers.arxiv_2310_09808.alternating_sum_choose_mul_sub_pow_eq_zero`: alternating sum
  Eq. (A.37) derived from `Nat.factorial_mul_stirlingSecond_eq_alternating_sum`.
- `Papers.arxiv_2310_09808.internalSum`, `Papers.arxiv_2310_09808.internalSumPoly`,
  `Papers.arxiv_2310_09808.internalSumPoly_eq`, `Papers.arxiv_2310_09808.internalSum_eq`,
  `Papers.arxiv_2310_09808.internalSum_div_factorial_eq`: Appendix A internal summation Lemma A.2
  (Eq. (A.24)) and leading-coefficient Corollary A.3 (Eq. (A.38)) proved via degree
  counting on `k - 1` distinct rational roots.

## Source correspondence

Source: `main.tex` (`arXiv:2310.09808v3`):

- Eq. (2.9) (L168--170): `fallingFact`, `fallingFact_def`,
  `fallingFact_zero`, `fallingFact_one`, `fallingFact_succ`, `fallingFact_natCast`,
  `fallingFact_eq_factorial_mul_choose`, `fallingFact_int_eq_factorial_mul_paperChoose`.
- Remark 1 (L216--218) and Theorem 3.1, Eq. (3.3)--(3.4)
  (L212--213): `paperChoose`, `paperChoose_def`, `paperChoose_natCast`, `paperChoose_zero_right`,
  `paperChoose_eq_zero_of_lt`, `paperChoose_eq_zero_of_neg_left`,
  `paperChoose_eq_zero_of_neg_right`, `paperChoose_symm`, `paperChoose_pred_symm`,
  `paperChoose_eq_falling_div`.
- Eq. (A.37) (L613): `alternating_sum_choose_mul_sub_pow_eq_zero`.
- Lemma A.2 (Eq. (A.24), L532--615) and Corollary A.3 (Eq. (A.38), L617--630):
  `internalSum`, `paperInternalCoeff`, `fallingFactPoly`, `internalSumPoly`, `internalSumPoly_eq`,
  `internalSum_eq`.
- Corollary A.4, Eq. (A.41) (L642--646) and Remark 2 (L325--327):
  `internalFactor_eq_paperChoose_mul`, `internalSum_div_factorial_eq`,
  `paperChoose_prod_eq_zero_of_lt`.
-/

@[expose] public section

namespace Papers.arxiv_2310_09808

open scoped Nat Polynomial Finset

/-! ### Extended binomial coefficients -/

/-- Extended integer binomial coefficient $\binom{\nu}{\kappa}$: equals
`Nat.choose ν.toNat κ.toNat` when `0 ≤ ν` and `0 ≤ κ`, and `0` otherwise. -/
def paperChoose (ν κ : ℤ) : ℕ :=
  if 0 ≤ ν ∧ 0 ≤ κ then Nat.choose ν.toNat κ.toNat else 0

/-- Unfolding identity for `paperChoose`. -/
theorem paperChoose_def (ν κ : ℤ) :
    paperChoose ν κ = if 0 ≤ ν ∧ 0 ≤ κ then Nat.choose ν.toNat κ.toNat else 0 := rfl

@[simp]
theorem paperChoose_natCast (n k : ℕ) : paperChoose (n : ℤ) (k : ℤ) = Nat.choose n k := by
  simp [paperChoose_def]

@[simp]
theorem paperChoose_zero_right (ν : ℤ) : paperChoose ν 0 = if 0 ≤ ν then 1 else 0 := by
  simp [paperChoose_def]

/-- `paperChoose` vanishes when its upper argument is negative. -/
theorem paperChoose_eq_zero_of_neg_left {ν κ : ℤ} (h : ν < 0) : paperChoose ν κ = 0 := by
  simp [paperChoose_def, h.not_ge]

/-- `paperChoose` vanishes when its lower argument is negative. -/
theorem paperChoose_eq_zero_of_neg_right {ν κ : ℤ} (h : κ < 0) : paperChoose ν κ = 0 := by
  simp [paperChoose_def, h.not_ge]

@[simp]
theorem paperChoose_eq_zero_of_lt {ν κ : ℤ} (h : ν < κ) : paperChoose ν κ = 0 := by
  rw [paperChoose_def]
  split_ifs with hnonneg
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · rfl

/-- Symmetry of `paperChoose` across all integer arguments:
$\binom{\nu}{\kappa} = \binom{\nu}{\nu - \kappa}$. -/
theorem paperChoose_symm (ν κ : ℤ) : paperChoose ν κ = paperChoose ν (ν - κ) := by
  rw [paperChoose_def, paperChoose_def]
  by_cases hν : 0 ≤ ν
  · by_cases hκ0 : 0 ≤ κ
    · by_cases hκν : κ ≤ ν
      · have hsub : 0 ≤ ν - κ := sub_nonneg.mpr hκν
        simp only [hν, hκ0, hsub, and_self, ↓reduceIte]
        rw [show (ν - κ).toNat = ν.toNat - κ.toNat by omega, Nat.choose_symm (by omega)]
      · simp [hν, hκ0, hκν, Nat.choose_eq_zero_of_lt (by omega : ν.toNat < κ.toNat)]
    · simp [hν, hκ0, Nat.choose_eq_zero_of_lt (by omega : ν.toNat < (ν - κ).toNat)]
  · simp [hν]

/-- Shifted symmetry $\binom{n - 1}{k - 1} = \binom{n - 1}{n - k}$ for all integers `n` and `k`. -/
theorem paperChoose_pred_symm (n k : ℤ) :
    paperChoose (n - 1) (k - 1) = paperChoose (n - 1) (n - k) := by
  simpa [sub_sub_sub_cancel_right] using paperChoose_symm (n - 1) (k - 1)

/-! ### Falling factorials and rational binomial factorizations -/

/-- Falling factorial $(x)_l = \prod_{i=0}^{l-1} (x - i)$ in a commutative ring `R`. -/
def fallingFact {R : Type*} [CommRing R] (x : R) (l : ℕ) : R :=
  ∏ i ∈ Finset.range l, (x - (i : R))

/-- Unfolding identity for `fallingFact`. -/
theorem fallingFact_def {R : Type*} [CommRing R] (x : R) (l : ℕ) :
    fallingFact x l = ∏ i ∈ Finset.range l, (x - (i : R)) := rfl

@[simp]
theorem fallingFact_zero {R : Type*} [CommRing R] (x : R) : fallingFact x 0 = 1 := by
  simp [fallingFact_def]

@[simp]
theorem fallingFact_one {R : Type*} [CommRing R] (x : R) : fallingFact x 1 = x := by
  simp [fallingFact_def]

/-- Recurrence step $(x)_{l+1} = (x)_l (x - l)$ for the falling factorial. -/
theorem fallingFact_succ {R : Type*} [CommRing R] (x : R) (l : ℕ) :
    fallingFact x (l + 1) = fallingFact x l * (x - (l : R)) := by
  simp [fallingFact_def, Finset.prod_range_succ]

private lemma fallingFact_intCast {R : Type*} [CommRing R] (x : ℤ) (l : ℕ) :
    ((fallingFact x l : ℤ) : R) = fallingFact (x : R) l := by
  simp [fallingFact_def]

/-- On natural numbers cast into any commutative ring `R`, `fallingFact` equals
`Nat.descFactorial`. -/
theorem fallingFact_natCast {R : Type*} [CommRing R] (n l : ℕ) :
    fallingFact (n : R) l = (n.descFactorial l : R) := by
  rw [fallingFact_def, ← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial]

/-- Factorization $(n)_k = k! \binom{n}{k}$ for natural numbers cast into any commutative ring
`R`. -/
theorem fallingFact_eq_factorial_mul_choose {R : Type*} [CommRing R] (n k : ℕ) :
    fallingFact (n : R) k = (k ! : R) * (Nat.choose n k : R) := by
  rw [fallingFact_natCast, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]

/-- Factorization $(\nu)_l = l! \binom{\nu}{l}$ for any nonnegative integer `ν` cast into a
commutative ring `R`. -/
theorem fallingFact_int_eq_factorial_mul_paperChoose {R : Type*} [CommRing R] {ν : ℤ}
    (hν : 0 ≤ ν) (l : ℕ) :
    fallingFact (ν : R) l = (l ! : R) * (paperChoose ν l : R) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hν
  simpa using fallingFact_eq_factorial_mul_choose (R := R) n l

/-- Over any field of characteristic zero, `paperChoose ν k` equals `(ν)_k / k!` whenever
`0 ≤ ν`. -/
theorem paperChoose_eq_fallingFact_div {R : Type*} [Field R] [CharZero R] {ν : ℤ}
    (hν : 0 ≤ ν) (k : ℕ) :
    (paperChoose ν k : R) = fallingFact (ν : R) k / (k ! : R) := by
  rw [fallingFact_int_eq_factorial_mul_paperChoose hν, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)

/-- Falling-factorial product formula for `paperChoose ν k` over any field of characteristic zero
when `k ≤ ν`. -/
theorem paperChoose_eq_falling_div {R : Type*} [Field R] [CharZero R] {ν : ℤ} {k : ℕ}
    (hk : (k : ℤ) ≤ ν) :
    (paperChoose ν k : R) = (∏ i ∈ Finset.range k, ((ν : R) - (i : R))) / (k ! : R) := by
  rw [← fallingFact_def,
    paperChoose_eq_fallingFact_div (le_trans (Int.natCast_nonneg k) hk) k]

/-- When `n < 2 * k`, the product $\binom{n-1}{j}\binom{n-(k+1+j)}{k-1-j}$ vanishes because the
second lower index exceeds the upper index. -/
theorem paperChoose_prod_eq_zero_of_lt {n k j : ℕ} (hn : n < 2 * k) :
    paperChoose ((n : ℤ) - 1) j *
      paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) = 0 := by
  rw [paperChoose_eq_zero_of_lt (by omega : (n : ℤ) - (k + 1 + j) < (k : ℤ) - 1 - j), mul_zero]

/-- Conversion of the simplified falling-factorial summand into the product of two extended
binomial coefficients for `2 * k ≤ n`. -/
theorem internalFactor_eq_paperChoose_mul {R : Type*} [Field R] [CharZero R] {n k j : ℕ}
    (hk : 1 ≤ k) (hj : j < k) (hn : 2 * k ≤ n) :
    ((k - 1)! : R)⁻¹ * (Nat.choose (k - 1) j : R) * fallingFact ((n : R) - 1) j *
        fallingFact ((n : R) - (k + 1 + j : R)) (k - 1 - j) =
      (paperChoose ((n : ℤ) - 1) j : R) *
        (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : R) := by
  have hn1 : 0 ≤ (n : ℤ) - 1 := by omega
  have hn2 : 0 ≤ (n : ℤ) - (k + 1 + j) := by omega
  have hkj : ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - (j : ℤ) := by omega
  rw [show (n : R) - 1 = (((n : ℤ) - 1 : ℤ) : R) by push_cast; rfl,
    show (n : R) - (k + 1 + j : R) = (((n : ℤ) - (k + 1 + j) : ℤ) : R) by push_cast; rfl,
    fallingFact_int_eq_factorial_mul_paperChoose hn1 j,
    fallingFact_int_eq_factorial_mul_paperChoose hn2 (k - 1 - j), hkj]
  have hcm : (Nat.choose (k - 1) j : R) * (j ! : R) * ((k - 1 - j)! : R) = ((k - 1)! : R) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ k - 1)
  have hkne : ((k - 1)! : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  calc
    _ = ((k - 1)! : R)⁻¹ * ((Nat.choose (k - 1) j : R) * (j ! : R) * ((k - 1 - j)! : R)) *
          ((paperChoose ((n : ℤ) - 1) j : R) *
            (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : R)) := by ring
    _ = _ := by rw [hcm, inv_mul_cancel₀ hkne, one_mul]

/-! ### Alternating ball-in-box sum -/

/-- Alternating binomial power sum $\sum_{w=0}^{\sigma} (-1)^w \binom{\sigma}{w} (\sigma - w)^p$
vanishes whenever `p < σ`. -/
theorem alternating_sum_choose_mul_sub_pow_eq_zero {p σ : ℕ} (hp : p < σ) :
    ∑ w ∈ Finset.range (σ + 1),
      (-1 : ℤ) ^ w * (Nat.choose σ w : ℤ) * ((σ - w : ℕ) : ℤ) ^ p = 0 := by
  have hst := Nat.factorial_mul_stirlingSecond_eq_alternating_sum p σ
  rw [Nat.stirlingSecond_eq_zero_of_lt hp, mul_zero, Nat.cast_zero] at hst
  rw [hst, ← Finset.sum_range_reflect
    (fun j ↦ (-1 : ℤ) ^ (σ - j) * (Nat.choose σ j : ℤ) * (j : ℤ) ^ p) (σ + 1)]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw_le : w ≤ σ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  rw [show σ + 1 - 1 - w = σ - w by omega, show σ - (σ - w) = w by omega,
    Nat.choose_symm hw_le]

/-! ### Appendix A internal summation identity -/

/-- Internal integer summation
$\sum_{t=j}^{k-1} \binom{n-1}{t} \frac{(2k-2-t)!}{(k-1-t)!} \binom{t}{j} (-1)^t$. -/
def internalSum (k j : ℕ) (n : ℤ) : ℤ :=
  ∑ t ∈ Finset.Ico j k,
    (paperChoose (n - 1) t : ℤ) *
      (((2 * k - 2 - t)! / (k - 1 - t)! : ℕ) : ℤ) *
      (Nat.choose t j : ℤ) * (-1 : ℤ) ^ t

/-- Unfolding identity for `internalSum`. -/
theorem internalSum_def (k j : ℕ) (n : ℤ) :
    internalSum k j n = ∑ t ∈ Finset.Ico j k, (paperChoose (n - 1) t : ℤ) *
      (((2 * k - 2 - t)! / (k - 1 - t)! : ℕ) : ℤ) * (Nat.choose t j : ℤ) * (-1 : ℤ) ^ t := rfl

/-- Leading coefficient $(-1)^{k-1} \binom{k-1}{j}$ in the internal summation factorization. -/
def paperInternalCoeff (k j : ℕ) : ℤ :=
  (-1 : ℤ) ^ (k - 1) * (Nat.choose (k - 1) j : ℤ)

/-- Unfolding identity for `paperInternalCoeff`. -/
theorem paperInternalCoeff_def (k j : ℕ) :
    paperInternalCoeff k j = (-1 : ℤ) ^ (k - 1) * (Nat.choose (k - 1) j : ℤ) := rfl

/-- Shifted falling-factorial polynomial $\prod_{i=0}^{l-1} (X - (a + i))$ in `ℚ[X]`. -/
noncomputable def fallingFactPoly (a : ℚ) (l : ℕ) : ℚ[X] :=
  ∏ i ∈ Finset.range l, (Polynomial.X - Polynomial.C (a + (i : ℚ)))

/-- Unfolding identity for `fallingFactPoly`. -/
theorem fallingFactPoly_def (a : ℚ) (l : ℕ) :
    fallingFactPoly a l =
      ∏ i ∈ Finset.range l, (Polynomial.X - Polynomial.C (a + (i : ℚ))) := rfl

@[simp]
theorem fallingFactPoly_eval (a x : ℚ) (l : ℕ) :
    (fallingFactPoly a l).eval x = fallingFact (x - a) l := by
  rw [fallingFactPoly_def, Polynomial.eval_prod, fallingFact_def]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [sub_sub]

/-- `fallingFactPoly a l` is monic for every shift `a` and length `l`. -/
theorem fallingFactPoly_monic (a : ℚ) (l : ℕ) : (fallingFactPoly a l).Monic :=
  Polynomial.monic_prod_X_sub_C _ _

/-- `fallingFactPoly a l` has `natDegree` equal to `l`. -/
theorem fallingFactPoly_natDegree (a : ℚ) (l : ℕ) : (fallingFactPoly a l).natDegree = l := by
  rw [fallingFactPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C _),
    Finset.sum_congr rfl fun i _ ↦ Polynomial.natDegree_X_sub_C _]
  simp

/-- Rational polynomial interpolating `internalSum k j n` at all integers `n ≥ 1`. -/
noncomputable def internalSumPoly (k j : ℕ) : ℚ[X] :=
  ∑ t ∈ Finset.Ico j k,
    Polynomial.C (((((2 * k - 2 - t)! / (k - 1 - t)! : ℕ) * Nat.choose t j : ℕ) : ℚ) *
      (-1 : ℚ) ^ t / (t ! : ℚ)) * fallingFactPoly 1 t

/-- Unfolding identity for `internalSumPoly`. -/
theorem internalSumPoly_def (k j : ℕ) :
    internalSumPoly k j = ∑ t ∈ Finset.Ico j k,
      Polynomial.C (((((2 * k - 2 - t)! / (k - 1 - t)! : ℕ) * Nat.choose t j : ℕ) : ℚ) *
        (-1 : ℚ) ^ t / (t ! : ℚ)) * fallingFactPoly 1 t := rfl

/-- Evaluation of `internalSumPoly k j` at any integer `n ≥ 1` agrees with `internalSum k j n`. -/
theorem internalSumPoly_eval_eq {k j : ℕ} {n : ℤ} (hn : 1 ≤ n) :
    (internalSumPoly k j).eval (n : ℚ) = (internalSum k j n : ℚ) := by
  rw [internalSumPoly_def, internalSum_def, Polynomial.eval_finsetSum, Int.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, fallingFactPoly_eval, Int.cast_mul,
    Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [show (n : ℚ) - 1 = ((n - 1 : ℤ) : ℚ) by push_cast; rfl,
    paperChoose_eq_fallingFact_div (R := ℚ) (by omega) t]
  push_cast
  ring

private lemma internalSum_root_low {k j r : ℕ} (hrj : r ≤ j) :
    internalSum k j (r : ℤ) = 0 := by
  rw [internalSum_def]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  have hjt : j ≤ t := (Finset.mem_Ico.mp ht).1
  rw [paperChoose_eq_zero_of_lt (by omega : (r : ℤ) - 1 < (t : ℤ)),
    Nat.cast_zero, zero_mul, zero_mul, zero_mul]

private lemma internalSum_high_nat_mul {k j ρ w : ℕ} (hj : j < k) (hρ1 : j + 1 ≤ ρ)
    (hρk : ρ ≤ k - 1) (hw : w ≤ k - 1 - j) :
    (k + ρ - 1).choose (j + w) * ((2 * k - 2 - (j + w))! / (k - 1 - (j + w))!) *
        (j + w).choose j * (j ! * (k - 1 - j)!) =
      (k + ρ - 1)! * (k - 1 - j).choose w *
        (2 * (k - 1 - j) + j - w).descFactorial (k - 1 - ρ) := by
  set t := j + w; set σ := k - 1 - j; set m := k - 1 - ρ
  apply Nat.mul_right_cancel (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos t)
    (Nat.factorial_pos (k + ρ - 1 - t))) (Nat.factorial_pos (k - 1 - t))) (Nat.factorial_pos w))
  have hdiv := Nat.div_mul_cancel
    (Nat.factorial_dvd_factorial (by omega : k - 1 - t ≤ 2 * k - 2 - t))
  have hch1 := Nat.choose_mul_factorial_mul_factorial (by omega : t ≤ k + ρ - 1)
  have hch2 : t.choose j * j ! * w ! = t ! := by
    simpa [show t - j = w by omega] using Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ t)
  have hch3 : σ.choose w * w ! * (k - 1 - t)! = σ ! := by
    simpa [show σ - w = k - 1 - t by omega] using Nat.choose_mul_factorial_mul_factorial hw
  have hdesc : (k + ρ - 1 - t)! * (2 * σ + j - w).descFactorial m = (2 * k - 2 - t)! := by
    rw [show 2 * σ + j - w = 2 * k - 2 - t by omega,
      ← show (2 * k - 2 - t) - m = k + ρ - 1 - t by omega]
    exact Nat.factorial_mul_descFactorial (by omega)
  calc
    (k + ρ - 1).choose t * ((2 * k - 2 - t)! / (k - 1 - t)!) * t.choose j * (j ! * σ !) *
          (t ! * (k + ρ - 1 - t)! * (k - 1 - t)! * w !)
        = ((k + ρ - 1).choose t * t ! * (k + ρ - 1 - t)!) *
            (((2 * k - 2 - t)! / (k - 1 - t)!) * (k - 1 - t)!) *
            (t.choose j * j ! * w !) * σ ! := by ring
    _ = _ := by rw [hch1, hdiv, hch2, ← hch3, ← hdesc]; ring

private lemma internalSum_root_high {k j ρ : ℕ} (hj : j < k) (hρ1 : j + 1 ≤ ρ)
    (hρk : ρ ≤ k - 1) :
    internalSum k j ((k + ρ : ℕ) : ℤ) = 0 := by
  set σ := k - 1 - j; set m := k - 1 - ρ
  have hm_lt : m < σ := by omega
  have hfac_ne : ((j ! * σ ! : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos σ))
  apply mul_left_cancel₀ hfac_ne
  rw [mul_zero, internalSum_def, Finset.mul_sum, Finset.sum_Ico_eq_sum_range,
    show k - j = σ + 1 by omega]
  have hsum_eq :
      ∑ w ∈ Finset.range (σ + 1), ((j ! * σ ! : ℕ) : ℤ) *
          ((paperChoose (((k + ρ : ℕ) : ℤ) - 1) ↑(j + w) : ℤ) *
            (((2 * k - 2 - (j + w))! / (k - 1 - (j + w))! : ℕ) : ℤ) *
            (Nat.choose (j + w) j : ℤ) * (-1 : ℤ) ^ (j + w)) =
        (-1 : ℤ) ^ j * ((k + ρ - 1)! : ℤ) * ∑ w ∈ Finset.range (σ + 1),
          (-1 : ℤ) ^ w * (σ.choose w : ℤ) * ((2 * σ + j - w).descFactorial m : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hw_le : w ≤ σ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    rw [show ((k + ρ : ℕ) : ℤ) - 1 = ((k + ρ - 1 : ℕ) : ℤ) by omega, paperChoose_natCast, pow_add]
    have hnat : ((j ! * σ ! : ℕ) : ℤ) * (((k + ρ - 1).choose (j + w) : ℤ) *
          (((2 * k - 2 - (j + w))! / (k - 1 - (j + w))! : ℕ) : ℤ) * ((j + w).choose j : ℤ)) =
        ((k + ρ - 1)! : ℤ) * (σ.choose w : ℤ) * ((2 * σ + j - w).descFactorial m : ℤ) := by
      exact_mod_cast (mul_comm (j ! * σ !) _).trans (internalSum_high_nat_mul hj hρ1 hρk hw_le)
    calc
      _ = (((j ! * σ ! : ℕ) : ℤ) * (↑((k + ρ - 1).choose (j + w)) *
            ↑((2 * k - 2 - (j + w))! / (k - 1 - (j + w))!) * ↑((j + w).choose j))) *
          ((-1 : ℤ) ^ j * (-1 : ℤ) ^ w) := by ring
      _ = _ := by rw [hnat]; ring
  rw [hsum_eq]
  let poly : ℤ[X] := ∏ i ∈ Finset.range m, (Polynomial.X - Polynomial.C ((i : ℤ) - (σ + j : ℤ)))
  have hpoly_deg : poly.natDegree ≤ m := (Polynomial.natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_X_sub_C_le _).trans (by simp)
  have hpoly_eq : poly =
      ∑ p ∈ Finset.range (m + 1), Polynomial.C (poly.coeff p) * Polynomial.X ^ p :=
    (Polynomial.sum_C_mul_X_pow_eq poly).symm.trans (Polynomial.sum_eq_of_subset _ (fun _ ↦ by simp)
      fun p hp ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Polynomial.le_natDegree_of_mem_supp p hp).trans hpoly_deg)))
  have hpoly_eval : ∀ w ≤ σ, ((2 * σ + j - w).descFactorial m : ℤ) = poly.eval ((σ - w : ℕ) : ℤ) :=
    fun w hw ↦ by
      rw [← fallingFact_natCast (R := ℤ), fallingFact_def, Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp; omega
  have hsum_zero : ∑ w ∈ Finset.range (σ + 1),
      (-1 : ℤ) ^ w * (σ.choose w : ℤ) * ((2 * σ + j - w).descFactorial m : ℤ) = 0 := by
    calc
      _ = ∑ w ∈ Finset.range (σ + 1), ∑ p ∈ Finset.range (m + 1),
            poly.coeff p * ((-1 : ℤ) ^ w * (σ.choose w : ℤ) * ((σ - w : ℕ) : ℤ) ^ p) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [hpoly_eval w (Nat.lt_succ_iff.mp (Finset.mem_range.mp hw))]
        conv_lhs => rw [hpoly_eq, Polynomial.eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        ring
      _ = ∑ p ∈ Finset.range (m + 1), poly.coeff p * ∑ w ∈ Finset.range (σ + 1),
            (-1 : ℤ) ^ w * (σ.choose w : ℤ) * ((σ - w : ℕ) : ℤ) ^ p := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun p hp ↦ by
        rw [alternating_sum_choose_mul_sub_pow_eq_zero ((Finset.mem_range.mp hp).trans_le hm_lt),
          mul_zero]
  rw [hsum_zero, mul_zero]

/-- Appendix A polynomial identity combining Lemma A.2 (Eq. (A.24)) and
Corollary A.3 (Eq. (A.38)) in `ℚ[X]`: for `j < k`, `internalSumPoly k j` factors into
`paperInternalCoeff k j` times two shifted falling-factorial polynomials. -/
theorem internalSumPoly_eq {k j : ℕ} (hj : j < k) :
    internalSumPoly k j =
      Polynomial.C (paperInternalCoeff k j : ℚ) *
        (fallingFactPoly 1 j * fallingFactPoly ((k + 1 + j : ℕ) : ℚ) (k - 1 - j)) := by
  let P := internalSumPoly k j
  let M : ℚ[X] := fallingFactPoly 1 j * fallingFactPoly ((k + 1 + j : ℕ) : ℚ) (k - 1 - j)
  let Q : ℚ[X] := Polynomial.C (paperInternalCoeff k j : ℚ) * M
  change P = Q
  have hM_monic : M.Monic := (fallingFactPoly_monic _ _).mul (fallingFactPoly_monic _ _)
  have hM_deg : M.natDegree = k - 1 := by
    rw [show M = _ from rfl, (fallingFactPoly_monic _ _).natDegree_mul'
      (fallingFactPoly_monic _ _).ne_zero, fallingFactPoly_natDegree, fallingFactPoly_natDegree]
    omega
  have hc_ne : (paperInternalCoeff k j : ℚ) ≠ 0 := by
    rw [paperInternalCoeff_def]; push_cast
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega)))
  have hQ_deg : Q.natDegree = k - 1 := by rw [Polynomial.natDegree_C_mul hc_ne, hM_deg]
  have hQ_coeff : Q.coeff (k - 1) = (paperInternalCoeff k j : ℚ) := by
    dsimp only [Q]; rw [Polynomial.coeff_C_mul, ← hM_deg, hM_monic.coeff_natDegree, mul_one]
  have hP_deg_le : P.natDegree ≤ k - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun t ht ↦
      (Polynomial.natDegree_C_mul_le _ _).trans ((fallingFactPoly_natDegree _ _).le.trans
        (by have htk : t < k := (Finset.mem_Ico.mp ht).2; omega))
  have hP_coeff : P.coeff (k - 1) = (paperInternalCoeff k j : ℚ) := by
    rw [show P = internalSumPoly k j from rfl, internalSumPoly_def, Polynomial.finsetSum_coeff,
      show Finset.Ico j k = Finset.Ico j ((k - 1) + 1) by congr 1; omega,
      Finset.sum_Ico_succ_top (by omega : j ≤ k - 1)]
    have hlow : ∑ t ∈ Finset.Ico j (k - 1),
        (Polynomial.C (((((2 * k - 2 - t)! / (k - 1 - t)! : ℕ) * Nat.choose t j : ℕ) : ℚ) *
            (-1 : ℚ) ^ t / (t ! : ℚ)) * fallingFactPoly 1 t).coeff (k - 1) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ Polynomial.coeff_eq_zero_of_natDegree_lt <|
        (Polynomial.natDegree_C_mul_le _ _).trans_lt
          ((fallingFactPoly_natDegree _ _).trans_lt (Finset.mem_Ico.mp ht).2)
    have htop : (fallingFactPoly 1 (k - 1)).coeff (k - 1) = 1 := by
      simpa only [fallingFactPoly_natDegree] using (fallingFactPoly_monic 1 (k - 1)).coeff_natDegree
    have hfac_ne : (((k - 1)! : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hlow, zero_add, Polynomial.coeff_C_mul, htop, mul_one,
      show 2 * k - 2 - (k - 1) = k - 1 by omega, show k - 1 - (k - 1) = 0 by omega,
      Nat.factorial_zero, Nat.div_one, paperInternalCoeff_def]
    push_cast
    rw [mul_assoc, mul_div_cancel_left₀ _ hfac_ne, mul_comm]
  have hP_ne : P ≠ 0 := fun h0 ↦ hc_ne (by rw [← hP_coeff, h0, Polynomial.coeff_zero])
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hc_ne (by rw [← hQ_coeff, h0, Polynomial.coeff_zero])
  have hP_deg : P.natDegree = k - 1 :=
    le_antisymm hP_deg_le (Polynomial.le_natDegree_of_ne_zero (hP_coeff ▸ hc_ne))
  have hdeg_eq : P.degree = Q.degree := by
    rw [Polynomial.degree_eq_natDegree hP_ne, Polynomial.degree_eq_natDegree hQ_ne, hP_deg, hQ_deg]
  have hlc_eq : P.leadingCoeff = Q.leadingCoeff := by
    rw [← Polynomial.coeff_natDegree (p := P), ← Polynomial.coeff_natDegree (p := Q),
      hP_deg, hQ_deg, hP_coeff, hQ_coeff]
  have hsub_deg' : (P - Q).degree < ((k - 1 : ℕ) : WithBot ℕ) := by
    have hsub := Polynomial.degree_sub_lt_left hdeg_eq hP_ne hlc_eq
    rwa [Polynomial.degree_eq_natDegree hP_ne, hP_deg] at hsub
  rw [← sub_eq_zero]
  by_cases hk1 : k = 1
  · subst hk1; by_contra h0; rw [Polynomial.degree_eq_natDegree h0] at hsub_deg'
    exact absurd hsub_deg' (not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le _)))
  · by_cases hPQ0 : P - Q = 0
    · exact hPQ0
    let lowRoots : Finset ℚ := (Finset.Icc 1 j).image (fun r : ℕ ↦ (r : ℚ))
    let highRoots : Finset ℚ :=
      (Finset.Icc (j + 1) (k - 1)).image (fun ρ : ℕ ↦ ((k + ρ : ℕ) : ℚ))
    have hlow_card : lowRoots.card = j := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc]; omega
    have hhigh_card : highRoots.card = k - 1 - j := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa using Nat.cast_injective h),
        Nat.card_Icc]; omega
    have hdisj : Disjoint lowRoots highRoots := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨ρ, _, hEq⟩ := Finset.mem_image.mp hx2
      have hrr : r = k + ρ := Nat.cast_injective hEq.symm
      have hrj : r ≤ j := (Finset.mem_Icc.mp hr).2; omega
    have hroot_card : (lowRoots ∪ highRoots).card = k - 1 := by
      rw [Finset.card_union_of_disjoint hdisj, hlow_card, hhigh_card]; omega
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P - Q)
      (lowRoots ∪ highRoots) ?_
      (hroot_card.symm ▸ (Polynomial.natDegree_lt_iff_degree_lt hPQ0).mpr hsub_deg')
    intro x hx; rw [Polynomial.eval_sub, sub_eq_zero]
    rcases Finset.mem_union.mp hx with hx_low | hx_high
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx_low
      obtain ⟨hr1, hrj⟩ := Finset.mem_Icc.mp hr
      have hP0 : P.eval (r : ℚ) = 0 := by
        rw [show P = internalSumPoly k j from rfl, ← Int.cast_natCast r,
          internalSumPoly_eval_eq (by omega : 1 ≤ (r : ℤ)), internalSum_root_low hrj, Int.cast_zero]
      have hM0 : (fallingFactPoly 1 j).eval (r : ℚ) = 0 := by
        rw [fallingFactPoly_eval, show (r : ℚ) - 1 = ((r - 1 : ℕ) : ℚ) by push_cast [hr1]; rfl,
          fallingFact_natCast, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
      simp only [Q, M, Polynomial.eval_mul, hP0, hM0, zero_mul, mul_zero]
    · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx_high
      obtain ⟨hρ1, hρk⟩ := Finset.mem_Icc.mp hρ
      have hP0 : P.eval ((k + ρ : ℕ) : ℚ) = 0 := by
        rw [show P = internalSumPoly k j from rfl, ← Int.cast_natCast (k + ρ),
          internalSumPoly_eval_eq (by omega : 1 ≤ ((k + ρ : ℕ) : ℤ)),
          internalSum_root_high hj hρ1 hρk, Int.cast_zero]
      have hM0 : (fallingFactPoly ((k + 1 + j : ℕ) : ℚ) (k - 1 - j)).eval ((k + ρ : ℕ) : ℚ) =
          0 := by
        rw [fallingFactPoly_eval, show ((k + ρ : ℕ) : ℚ) - ((k + 1 + j : ℕ) : ℚ) =
            ((ρ - (j + 1) : ℕ) : ℚ) by exact_mod_cast (by omega :
              (k + ρ : ℤ) - (k + 1 + j : ℤ) = ((ρ - (j + 1) : ℕ) : ℤ)),
          fallingFact_natCast, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero]
      simp only [Q, M, Polynomial.eval_mul, hP0, hM0, mul_zero]

/-- Appendix A internal summation identity for all integers `n ≥ 1` and `j < k`. -/
theorem internalSum_eq {k j : ℕ} (hj : j < k) {n : ℤ} (hn : 1 ≤ n) :
    internalSum k j n =
      paperInternalCoeff k j * fallingFact (n - 1) j *
        fallingFact (n - (k + 1 + j : ℤ)) (k - 1 - j) := by
  apply Int.cast_injective (α := ℚ)
  rw [← internalSumPoly_eval_eq hn, internalSumPoly_eq hj]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, fallingFactPoly_eval, Int.cast_mul,
    fallingFact_intCast]
  push_cast
  ring

/-- Simplified form of the internal summation divided by `(k - 1)!` over any field of
characteristic zero for `2 * k ≤ n`. -/
theorem internalSum_div_factorial_eq {R : Type*} [Field R] [CharZero R] {n k j : ℕ}
    (hk : 1 ≤ k) (hj : j < k) (hn : 2 * k ≤ n) :
    (internalSum k j (n : ℤ) : R) / ((k - 1)! : R) =
      (-1 : R) ^ (k - 1) * (paperChoose ((n : ℤ) - 1) j : R) *
        (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : R) := by
  have hcast := congrArg (Int.cast (R := R)) (internalSum_eq hj (by omega : 1 ≤ (n : ℤ)))
  rw [paperInternalCoeff_def] at hcast
  simp only [Int.cast_mul, fallingFact_intCast] at hcast
  rw [div_eq_inv_mul, hcast]
  push_cast
  calc
    _ = (-1 : R) ^ (k - 1) * (((k - 1)! : R)⁻¹ * (Nat.choose (k - 1) j : R) *
          fallingFact ((n : R) - 1) j *
          fallingFact ((n : R) - (k + 1 + j : R)) (k - 1 - j)) := by ring
    _ = _ := by rw [internalFactor_eq_paperChoose_mul (R := R) hk hj hn]; ring

end Papers.arxiv_2310_09808
