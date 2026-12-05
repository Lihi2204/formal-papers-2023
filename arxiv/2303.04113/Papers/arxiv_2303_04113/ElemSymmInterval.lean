module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Ehrhart positivity for a
   certain class of panhandle matroids", arXiv:2303.04113, https://arxiv.org/abs/2303.04113.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis,
"Ehrhart positivity for a certain class of panhandle matroids",
arXiv:2303.04113 (2023-03-07 preprint), https://arxiv.org/abs/2303.04113.
Original paper copyright (c) 2023 Daniel McGinnis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2303_04113/README.md.
-/

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Elementary Symmetric Sums on Integer Intervals and Subset Weight Multiplicities

This module formalizes the elementary symmetric integer-interval sums $P^r_{a, b}$ and subset
weight multiplicities $\rho_{\mathbf{c}, i}(v)$ used in Sections 2–4 of Daniel McGinnis,
*Ehrhart positivity for a certain class of panhandle matroids* (`arXiv:2303.04113`), including
polynomial rising-product expansions, Stirling first-kind specializations, and signed interval
splitting.

## Main declarations

- `Papers.arxiv_2303_04113.Combinatorics.elemSymmInterval`,
  `Papers.arxiv_2303_04113.Combinatorics.prod_X_add_int_eq_sum_elemSymmInterval`,
  `Papers.arxiv_2303_04113.Combinatorics.factorial_mul_choose_eq_sum_elemSymmInterval`,
  `Papers.arxiv_2303_04113.Combinatorics.elemSymmInterval_one_sub_one_eq_stirlingFirst`,
  `Papers.arxiv_2303_04113.Combinatorics.elemSymmInterval_eq_sum_neg_mul`,
  `Papers.arxiv_2303_04113.Combinatorics.neg_one_pow_mul_elemSymmInterval_eq_sum_stirlingFirst`:
  elementary symmetric sums $P^r_{a, b}$ on integer intervals, polynomial expansion, Stirling
  first-kind specialization, and signed interval splitting.
- `Papers.arxiv_2303_04113.Combinatorics.subsetWeightCount`,
  `Papers.arxiv_2303_04113.Combinatorics.subsetWeightCount_def`,
  `Papers.arxiv_2303_04113.Combinatorics.subsetWeightCount_eq_zero_of_gt`,
  `Papers.arxiv_2303_04113.Combinatorics.subsetWeightCount_ones`:
  subset weight multiplicities $\rho_{\mathbf{c}, i}(v)$.

## Source correspondence

In `main.tex`:

- `\label{hypersimplex formula}` (lines 175–182): `Combinatorics.elemSymmInterval`,
  `Combinatorics.elemSymmInterval_one_sub_one_eq_stirlingFirst`.
- `\label{eq:def-rho}` (lines 276–277): `Combinatorics.subsetWeightCount`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open scoped Finset Polynomial
open Polynomial

namespace Combinatorics

/-- Elementary symmetric sum of degree `r` over the integer interval `[a, b] ∩ ℤ`,
$P^r_{a, b} = \sum_{a \le i_1 < \dots < i_r \le b} i_1 \cdots i_r$. -/
def elemSymmInterval (r : ℕ) (a b : ℤ) : ℤ :=
  ∑ s ∈ (Finset.Icc a b).powersetCard r, ∏ x ∈ s, x

/-- Unfolded finset-powerset definition of `Combinatorics.elemSymmInterval`. -/
theorem elemSymmInterval_def (r : ℕ) (a b : ℤ) :
    elemSymmInterval r a b = ∑ s ∈ (Finset.Icc a b).powersetCard r, ∏ x ∈ s, x := rfl

@[simp, grind =]
theorem elemSymmInterval_zero (a b : ℤ) : elemSymmInterval 0 a b = 1 := by
  simp [elemSymmInterval_def]

/-- When `#(Finset.Icc a b) < r`, the degree-`r` elementary symmetric sum vanishes. -/
theorem elemSymmInterval_eq_zero_of_card_lt {r : ℕ} {a b : ℤ}
    (h : #(Finset.Icc a b) < r) : elemSymmInterval r a b = 0 := by
  rw [elemSymmInterval_def, Finset.powersetCard_eq_empty.mpr h, Finset.sum_empty]

/-- For `0 < r` and `b < a`, `elemSymmInterval r a b = 0`. -/
theorem elemSymmInterval_of_gt {r : ℕ} {a b : ℤ} (hr : 0 < r) (hab : b < a) :
    elemSymmInterval r a b = 0 :=
  elemSymmInterval_eq_zero_of_card_lt <| by
    rw [Finset.Icc_eq_empty (not_le.mpr hab), Finset.card_empty]; exact hr

private lemma coeff_prod_one_add_C_mul_X (S : Finset ℤ) (r : ℕ) :
    (∏ x ∈ S, (1 + C x * (X : ℤ[X]))).coeff r = ∑ s ∈ S.powersetCard r, ∏ x ∈ s, x := by
  induction S using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ n => rw [Finset.powersetCard_eq_empty.mpr (by simp)]; simp [Polynomial.coeff_one]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    cases r with
    | zero =>
      rw [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero,
        add_zero, ih 0]; simp
    | succ r =>
      have hdisj : Disjoint (S.powersetCard (r + 1)) ((S.powersetCard r).image (insert a)) :=
        Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hs₂
          exact ha ((Finset.mem_powersetCard.mp hs₁).1 (Finset.mem_insert_self a t))
      have hinj : Set.InjOn (insert a) (S.powersetCard r : Set (Finset ℤ)) := fun t₁ ht₁ t₂ ht₂ h ↦
        by
          have ha₁ : a ∉ t₁ := fun hm ↦ ha ((Finset.mem_powersetCard.mp ht₁).1 hm)
          have ha₂ : a ∉ t₂ := fun hm ↦ ha ((Finset.mem_powersetCard.mp ht₂).1 hm)
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using congr_arg (·.erase a) h
      rw [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul, ih (r + 1), ih r,
        Finset.powersetCard_succ_insert ha r, Finset.sum_union hdisj, Finset.sum_image hinj,
        Finset.mul_sum]
      exact congr_arg _ (Finset.sum_congr rfl fun t ht ↦
        (Finset.prod_insert (f := fun x : ℤ ↦ x)
          (fun hm ↦ ha ((Finset.mem_powersetCard.mp ht).1 hm))).symm)

/-- Right-endpoint recurrence $P^{r + 1}_{a, b} = P^{r + 1}_{a, b - 1} + b \cdot P^r_{a, b - 1}$
for `a ≤ b`. -/
theorem elemSymmInterval_succ_right (r : ℕ) {a b : ℤ} (hab : a ≤ b) :
    elemSymmInterval (r + 1) a b =
      elemSymmInterval (r + 1) a (b - 1) + b * elemSymmInterval r a (b - 1) := by
  have hins : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  simp_rw [elemSymmInterval_def, ← coeff_prod_one_add_C_mul_X]
  rw [hins, Finset.prod_insert (by simp), add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul,
    coeff_X_mul]

private lemma prod_X_add_int_eq_sum_elemSymmInterval_int (N : ℕ) (a : ℤ) :
    ∏ j ∈ Finset.range N, (X + C (a + (j : ℤ)) : ℤ[X]) =
      ∑ m ∈ Finset.range (N + 1),
        C (elemSymmInterval (N - m) a (a + (N : ℤ) - 1)) * (X : ℤ[X]) ^ m := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, Finset.sum_mul,
      show a + ((N + 1 : ℕ) : ℤ) - 1 = a + (N : ℤ) by push_cast; ring]
    have hmul :
        ∑ x ∈ Finset.range (N + 1),
            C (elemSymmInterval (N - x) a (a + (N : ℤ) - 1)) * (X : ℤ[X]) ^ x *
              (X + C (a + (N : ℤ))) =
          (∑ x ∈ Finset.range (N + 1),
              C (elemSymmInterval (N - x) a (a + (N : ℤ) - 1)) * (X : ℤ[X]) ^ (x + 1)) +
            ∑ x ∈ Finset.range (N + 1),
              C ((a + (N : ℤ)) * elemSymmInterval (N - x) a (a + (N : ℤ) - 1)) *
                (X : ℤ[X]) ^ x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_add, mul_assoc, ← pow_succ, map_mul]; ring
    rw [hmul]; ext k
    simp only [coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rcases k with _ | m
    · rw [show ∑ x ∈ Finset.range (N + 1),
          elemSymmInterval (N - x) a (a + (N : ℤ) - 1) * (if 0 = x + 1 then 1 else 0) = 0 by simp,
        zero_add]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.zero_lt_succ,
        ↓reduceIte, Nat.sub_zero]
      have hrec := elemSymmInterval_succ_right N (a := a) (b := a + (N : ℤ)) (by omega)
      have hcard : #(Finset.Icc a (a + (N : ℤ) - 1)) < N + 1 := by rw [Int.card_Icc]; omega
      rw [elemSymmInterval_eq_zero_of_card_lt hcard, zero_add] at hrec; exact hrec.symm
    · simp only [Nat.add_right_cancel_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_range, Nat.succ_sub_succ_eq_sub]
      rcases lt_trichotomy m N with hmN | rfl | hgt
      · rw [ite_eq_left (by omega : m < N + 1), ite_eq_left (by omega : m + 1 < N + 1),
          ite_eq_left (by omega : m + 1 < N + 1 + 1)]
        have hrec := elemSymmInterval_succ_right (N - (m + 1)) (a := a) (b := a + (N : ℤ))
          (by omega)
        rw [show N - (m + 1) + 1 = N - m by omega] at hrec; exact hrec.symm
      · simp
      · rw [ite_eq_right (by omega : ¬ m < N + 1), ite_eq_right (by omega : ¬ m + 1 < N + 1),
          ite_eq_right (by omega : ¬ m + 1 < N + 1 + 1), add_zero]

/-- Monomial expansion of a shifted rising linear product over any commutative ring `R`:
$\prod_{j = 0}^{N - 1} (X + (a + j)) = \sum_{m = 0}^N P^{N - m}_{a, a + N - 1} X^m$. -/
theorem prod_X_add_int_eq_sum_elemSymmInterval (R : Type*) [CommRing R] (N : ℕ) (a : ℤ) :
    ∏ j ∈ Finset.range N, (X + C ((a + (j : ℤ) : ℤ) : R) : R[X]) =
      ∑ m ∈ Finset.range (N + 1),
        C (elemSymmInterval (N - m) a (a + (N : ℤ) - 1) : R) * (X : R[X]) ^ m := by
  simpa [Polynomial.map_prod, Polynomial.map_sum] using
    congr_arg (Polynomial.map (Int.castRingHom R)) (prod_X_add_int_eq_sum_elemSymmInterval_int N a)

private lemma cast_descFactorial_eq_prod (d M : ℕ) :
    (M.descFactorial d : ℤ) = ∏ k ∈ Finset.range d, ((M : ℤ) - (k : ℤ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
    by_cases hMd : d ≤ M
    · rw [Nat.cast_sub hMd, mul_comm]
    · have hlt : M < d := not_le.mp hMd
      rw [Nat.sub_eq_zero_of_le hlt.le, Nat.cast_zero, zero_mul,
        Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _), zero_mul]

/-- Polynomial expansion of scaled-shifted binomial coefficients: for `i ≤ d` and any `u, t : ℕ`,
$d! \binom{t u + d - i}{d} = \sum_{m = 0}^d u^m P^{d - m}_{1 - i, d - i} t^m$. -/
theorem factorial_mul_choose_eq_sum_elemSymmInterval {d i : ℕ} (hi : i ≤ d) (u t : ℕ) :
    ((d.factorial * (t * u + (d - i)).choose d : ℕ) : ℤ) =
      ∑ m ∈ Finset.range (d + 1),
        (u : ℤ) ^ m * elemSymmInterval (d - m) (1 - (i : ℤ)) ((d : ℤ) - (i : ℤ)) * (t : ℤ) ^ m := by
  set M : ℕ := t * u + (d - i)
  rw [← Nat.descFactorial_eq_factorial_mul_choose, cast_descFactorial_eq_prod]
  have href : ∏ k ∈ Finset.range d, ((M : ℤ) - (k : ℤ)) =
      ∏ j ∈ Finset.range d, ((t * u : ℤ) + ((1 - (i : ℤ)) + (j : ℤ))) := by
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · rw [← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjd : j < d := Finset.mem_range.mp hj
      rw [show (M : ℤ) = (t * u : ℤ) + ((d : ℤ) - (i : ℤ)) by simp [M, Nat.cast_sub hi],
        show ((d - 1 - j : ℕ) : ℤ) = (d : ℤ) - 1 - (j : ℤ) by omega]; ring
  have heval := congr_arg (Polynomial.eval ((t * u : ℤ)))
    (prod_X_add_int_eq_sum_elemSymmInterval_int d (1 - (i : ℤ)))
  simp only [eval_prod, eval_add, eval_X, eval_C, eval_finsetSum, eval_mul, eval_pow] at heval
  rw [href, heval, show (1 - (i : ℤ)) + (d : ℤ) - 1 = (d : ℤ) - (i : ℤ) by ring]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

private lemma ascPochhammer_succ_eq_X_mul_prod (d : ℕ) :
    ascPochhammer ℤ (d + 1) = X * ∏ j ∈ Finset.range d, (X + C (1 + (j : ℤ)) : ℤ[X]) := by
  induction d with
  | zero => simp [ascPochhammer_one]
  | succ d ih =>
    rw [ascPochhammer_succ_right, ih, Finset.prod_range_succ, mul_assoc]; congr 2; simp [add_comm]

/-- For `m ≤ n`, the positive-interval elementary symmetric sum $P^{n - m}_{1, n - 1}$ equals the
unsigned Stirling number of the first kind $\genfrac{[}{]}{0pt}{}{n}{m}$. -/
theorem elemSymmInterval_one_sub_one_eq_stirlingFirst {n m : ℕ} (hm : m ≤ n) :
    elemSymmInterval (n - m) 1 ((n : ℤ) - 1) = (n.stirlingFirst m : ℤ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm; simp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [Nat.sub_zero, Nat.stirlingFirst_succ_zero, Nat.cast_zero]
      exact elemSymmInterval_eq_zero_of_card_lt (by rw [Int.card_Icc]; omega)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have hkd : k ≤ d := Nat.le_of_succ_le_succ hm
      have hcoeff := congr_arg (fun p : ℤ[X] ↦ p.coeff (k + 1)) (ascPochhammer_succ_eq_X_mul_prod d)
      rw [coeff_ascPochhammer, coeff_X_mul, prod_X_add_int_eq_sum_elemSymmInterval_int d 1,
        finsetSum_coeff] at hcoeff
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_range, Nat.lt_succ_iff.mpr hkd, ↓reduceIte] at hcoeff
      simpa [Nat.succ_sub_succ_eq_sub,
        show (1 : ℤ) + (d : ℤ) - 1 = ((d + 1 : ℕ) : ℤ) - 1 by push_cast; ring] using hcoeff.symm

/-- Signed interval-splitting identity for elementary symmetric sums: for `a ≤ 1` and `-1 ≤ b`,
$P^r_{a, b} = \sum_{j = 0}^r (-1)^j P^j_{1, -a} P^{r - j}_{1, b}$. -/
theorem elemSymmInterval_eq_sum_neg_mul (r : ℕ) {a b : ℤ} (ha : a ≤ 1) (hb : -1 ≤ b) :
    elemSymmInterval r a b =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ j * elemSymmInterval j 1 (-a) * elemSymmInterval (r - j) 1 b := by
  have hprod0 : ∏ x ∈ Finset.Icc a b, (1 + C x * (X : ℤ[X])) =
      ∏ x ∈ (Finset.Icc a b).erase 0, (1 + C x * (X : ℤ[X])) := by
    by_cases h0 : (0 : ℤ) ∈ Finset.Icc a b
    · rw [← Finset.insert_erase h0, Finset.prod_insert (Finset.notMem_erase 0 _)]; simp
    · rw [Finset.erase_eq_of_notMem h0]
  have hpart : (Finset.Icc a b).erase 0 = Finset.Icc a (-1) ∪ Finset.Icc 1 b := by
    ext x; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc a (-1)) (Finset.Icc 1 b) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hneg_prod : ∏ x ∈ Finset.Icc a (-1), (1 + C x * (X : ℤ[X])) =
      (∏ y ∈ Finset.Icc 1 (-a), (1 + C y * (X : ℤ[X]))).comp (-X) := by
    rw [Polynomial.prod_comp]
    refine Finset.prod_bij (fun x _ ↦ -x)
      (fun x hx ↦ by
        have hxI := Finset.mem_Icc.mp hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ neg_injective h)
      (fun y hy ↦ ⟨-y, by
        have hyI := Finset.mem_Icc.mp hy; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        neg_neg y⟩)
      (fun x _ ↦ by simp [add_comp, mul_comp, X_comp])
  have hcoeff_neg : ∀ j : ℕ,
      ((∏ y ∈ Finset.Icc 1 (-a), (1 + C y * (X : ℤ[X]))).comp (-X)).coeff j =
        (-1 : ℤ) ^ j * elemSymmInterval j 1 (-a) := fun j ↦ by
    have hcomp : ∀ P : ℤ[X], (P.comp (-X)).coeff j = (-1 : ℤ) ^ j * P.coeff j := fun P ↦ by
      induction P using Polynomial.induction_on' with
      | add p q ihp ihq => rw [add_comp, coeff_add, coeff_add, ihp, ihq, mul_add]
      | monomial n c =>
        rw [monomial_comp, ← C_mul_X_pow_eq_monomial,
          show (-X : ℤ[X]) = C (-1 : ℤ) * X by simp, mul_pow, ← mul_assoc, ← C_pow, ← C_mul,
          coeff_C_mul_X_pow, coeff_C_mul_X_pow]
        split_ifs with hnj <;> [subst hnj; skip] <;> ring
    rw [hcomp, coeff_prod_one_add_C_mul_X, ← elemSymmInterval_def]
  rw [elemSymmInterval_def, ← coeff_prod_one_add_C_mul_X, hprod0, hpart, Finset.prod_union hdisj,
    hneg_prod, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k ↦ ((∏ y ∈ Finset.Icc 1 (-a), (1 + C y * (X : ℤ[X]))).comp (-X)).coeff j *
        (∏ x ∈ Finset.Icc 1 b, (1 + C x * (X : ℤ[X]))).coeff k)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [hcoeff_neg j, coeff_prod_one_add_C_mul_X, ← elemSymmInterval_def]

/-- Unified signed Stirling expansion of $P^{p + q - M}_{1 - p, q - 1}$ for `M ≤ p + q`:
$(-1)^p P^{p + q - M}_{1 - p, q - 1} = \sum_{s = 0}^M (-1)^s \genfrac{[}{]}{0pt}{}{p}{s}
\genfrac{[}{]}{0pt}{}{q}{M - s}$. -/
theorem neg_one_pow_mul_elemSymmInterval_eq_sum_stirlingFirst {p q M : ℕ} (hM : M ≤ p + q) :
    (-1 : ℤ) ^ p * elemSymmInterval (p + q - M) (1 - (p : ℤ)) ((q : ℤ) - 1) =
      ∑ s ∈ Finset.range (M + 1),
        (-1 : ℤ) ^ s * (p.stirlingFirst s : ℤ) * (q.stirlingFirst (M - s) : ℤ) := by
  set r : ℕ := p + q - M
  rw [elemSymmInterval_eq_sum_neg_mul r (by omega) (by omega),
    show -(1 - (p : ℤ)) = (p : ℤ) - 1 by ring, Finset.mul_sum]
  have hterm_j : ∀ j ∈ Finset.range (r + 1),
      (-1 : ℤ) ^ p * ((-1 : ℤ) ^ j * elemSymmInterval j 1 ((p : ℤ) - 1) *
          elemSymmInterval (r - j) 1 ((q : ℤ) - 1)) =
        if j ≤ p ∧ p - j ≤ M then
          (-1 : ℤ) ^ (p - j) * (p.stirlingFirst (p - j) : ℤ) *
            (q.stirlingFirst (M - (p - j)) : ℤ)
        else 0 := fun j hj ↦ by
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjp : j ≤ p
    · by_cases hpm : p - j ≤ M
      · rw [ite_eq_left ⟨hjp, hpm⟩]
        have hpj : j = p - (p - j) := by omega
        have hrj : r - j = q - (M - (p - j)) := by omega
        have hsign : (-1 : ℤ) ^ p * (-1 : ℤ) ^ j = (-1 : ℤ) ^ (p - j) := by
          nth_rw 1 [show p = (p - j) + j by omega]
          rw [pow_add, mul_assoc, ← mul_pow]; simp
        rw [hpj, elemSymmInterval_one_sub_one_eq_stirlingFirst (Nat.sub_le p j),
          ← hpj, hrj, elemSymmInterval_one_sub_one_eq_stirlingFirst (by omega)]
        calc (-1 : ℤ) ^ p * ((-1 : ℤ) ^ j * (p.stirlingFirst (p - j) : ℤ) *
              (q.stirlingFirst (M - (p - j)) : ℤ))
            = ((-1 : ℤ) ^ p * (-1 : ℤ) ^ j) * (p.stirlingFirst (p - j) : ℤ) *
                (q.stirlingFirst (M - (p - j)) : ℤ) := by ring
          _ = _ := by rw [hsign]
      · rw [ite_eq_right (fun h ↦ hpm h.2),
          elemSymmInterval_eq_zero_of_card_lt (by rw [Int.card_Icc]; omega : _ < r - j),
          mul_zero, mul_zero]
    · rw [ite_eq_right (fun h ↦ hjp h.1),
        elemSymmInterval_eq_zero_of_card_lt (by rw [Int.card_Icc]; omega : _ < j),
        mul_zero, zero_mul, mul_zero]
  rw [Finset.sum_congr rfl hterm_j, ← Finset.sum_filter]; symm
  have hterm_s : ∀ s ∈ Finset.range (M + 1),
      (-1 : ℤ) ^ s * (p.stirlingFirst s : ℤ) * (q.stirlingFirst (M - s) : ℤ) =
        if s ≤ p ∧ M - s ≤ q then
          (-1 : ℤ) ^ s * (p.stirlingFirst s : ℤ) * (q.stirlingFirst (M - s) : ℤ)
        else 0 := fun s _ ↦ by
    split_ifs with hsq
    · rfl
    · rcases not_and_or.mp hsq with hsp | hmsq
      · rw [Nat.stirlingFirst_eq_zero_of_lt (not_le.mp hsp), Nat.cast_zero, mul_zero, zero_mul]
      · rw [Nat.stirlingFirst_eq_zero_of_lt (not_le.mp hmsq), Nat.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm_s, ← Finset.sum_filter]
  exact Finset.sum_bij (fun s _ ↦ p - s)
    (fun s hs ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega)
    (fun s₁ hs₁ s₂ hs₂ _ ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hs₁ hs₂; omega)
    (fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      exact ⟨p - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩,
        by omega⟩)
    (fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hs
      rw [show p - (p - s) = s by omega])

/-- Subset weight count $\rho_{\mathbf{c}, i}(v) = \#\{I \subseteq \mathrm{Fin}\ n :
\#I = i,\ \sum_{j \in I} c_j = v\}$. -/
def subsetWeightCount {n : ℕ} (c : Fin n → ℕ) (i v : ℕ) : ℕ :=
  #{I ∈ (Finset.univ : Finset (Fin n)).powersetCard i | ∑ j ∈ I, c j = v}

/-- Unfolded filter-cardinality definition of `Combinatorics.subsetWeightCount`. -/
theorem subsetWeightCount_def {n : ℕ} (c : Fin n → ℕ) (i v : ℕ) :
    subsetWeightCount c i v =
      #{I ∈ (Finset.univ : Finset (Fin n)).powersetCard i | ∑ j ∈ I, c j = v} := rfl

/-- When `m < i`, `subsetWeightCount c i v = 0`. -/
theorem subsetWeightCount_eq_zero_of_gt {m i v : ℕ} (c : Fin m → ℕ) (hi : m < i) :
    subsetWeightCount c i v = 0 := by
  rw [subsetWeightCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro I hI
  have hle : I.card ≤ m := I.card_le_univ.trans_eq (Fintype.card_fin m)
  have hcard := (Finset.mem_powersetCard.mp hI).2
  omega

@[simp]
theorem subsetWeightCount_ones (n i v : ℕ) :
    subsetWeightCount (fun _ : Fin n ↦ 1) i v = if i = v then n.choose i else 0 := by
  rw [subsetWeightCount_def]
  have hsum : ∀ I ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
      (∑ _ ∈ I, (1 : ℕ) = v) ↔ i = v := fun I hI ↦ by
    rw [Finset.sum_const, smul_eq_mul, mul_one, (Finset.mem_powersetCard.mp hI).2]
  split_ifs with hiv
  · rw [Finset.filter_true_of_mem (fun I hI ↦ (hsum I hI).mpr hiv), Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  · rw [Finset.filter_false_of_mem (fun I hI ↦ mt (hsum I hI).mp hiv), Finset.card_empty]

end Combinatorics

end Papers.arxiv_2303_04113
