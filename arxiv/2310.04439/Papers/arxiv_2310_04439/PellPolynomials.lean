module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter A. Kehowski, "Fibonacci Cycles and
   Fixed Points", arXiv:2310.04439 (v1), https://arxiv.org/abs/2310.04439. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04439.ArithmeticCycles

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pell Polynomial Identities, Fixed Points, and Cycles

This module formalizes Section 1.4 and Section 8 (`s:pell`) of Walter A. Kehowski, *Fibonacci
Cycles and Fixed Points* (`arXiv:2310.04439v1`):

* `pellPoly_cassini`, `pellPoly_catalan`, `pellPoly_vajda`, `pellPoly_lucas`, `pellPoly_docagne`,
  `pellPoly_docagne_general`: classical Pell polynomial identities (`thm:pell-identities`),
  derived uniformly from `LinearRecurrence.lucasU (2 * X) (-1)` via `pellPoly_eq_lucasU`.
* `pell_type_I`: Type I two-square Pell polynomial identity (`thm:pell-type-I`).
* `pell_type_II`: Type II two-square Pell polynomial identity (`thm:pell-type-II`).
* `pellplus_one_fixedPt`, `thm_pellplus`: Type I Pell polynomial cycles in base `b = p_{2n}(x)`
  (`thm:pellplus`).
* `pellminus_two_fixedPt`, `thm_pellminus`: Type II Pell polynomial cycles in base `b = p_{2n}(x)`
  (`thm:pellminus`).
* `pell_fixed_points_a`, `pell_fixed_points_b`, `pell_fixed_points_c`, `pell_fixed_points`:
  the three families of fixed points of `polySumSqDigits` (`thm:pell-fixed-points`).
* `arith_pell_fixed`, `arith_pell_fixed_nat`: arithmetic progression of Pell polynomial fixed
  points in base `b = p_{4n}(x) + p_{2n+1}(x) p_{4n+1}(x) k` for arbitrary `k : K[X]`
  (`cor:arithpellfixed`).
* `pellfibcycle_i_eq`, `pellfibcycle_i`: Type I arithmetic Pell step identity for all `1 ≤ n`,
  `k : K[X]`, and `0 ≤ i ≤ n - 1` (`thm:pellfibcycle-i`).
* `arithpellplus_one_fixedPt`, `thm_arithpellplus`: Type I arithmetic Pell polynomial cycles in
  base `b = p_{N+1}(x) + p_{N+2}(x) k` for arbitrary `k : K[X]` (`thm:arithpellplus`).
* `pellfibcycle_ii_eq`, `pellfibcycle_ii`, `pellfibcycle_ii_nat`: Type II arithmetic Pell step
  identity for `1 ≤ n` and `1 ≤ i ≤ n` (`thm:pellfibcycle-ii`).
* `arithpellminus_two_fixedPt_poly`, `arithpellminus_two_fixedPt`, `thm_arithpellminus_poly`,
  `thm_arithpellminus`: Type II arithmetic Pell polynomial cycles in base
  `b = p_{N-1}(x) + p_{N-2}(x) k` (`thm:arithpellminus`).

## Source correspondence

Corresponds to Section 1.4 (`thm:pell-fixed-points` through `thm:arithpellminus`) and Section 8
(`thm:pell-identities` through `thm:arithpellminus`) of `arXiv:2310.04439v1`.

## Formalization notes

In `thm:pellfibcycle-ii` (`main.tex:1003`), the index range is stated as `1 ≤ i ≤ n + 1`, whereas
for `i = n + 1` one has `N - 2i = 0` in `ℕ` and the `k^2` coefficient `p_n^2 + p_{n-1}^2 = p_{2n-1}`
is nonzero; the identity holds for `1 ≤ i ≤ n` (matching `thm:arithfibcycle-ii` at `main.tex:806`,
which covers every step of the cycle). In `thm:pellplus` / `thm:arithpellplus`, `n = 1` gives a
fixed point and `2 ≤ n` gives a cycle of length at least `2`; in `thm:pellminus` /
`thm:arithpellminus`, `n = 2` gives a fixed point and `3 ≤ n` gives a cycle of length at least `2`.
See `README.md#formalization-notes` and `Papers/arxiv-2310.04439/Errata.lean`.
-/

namespace Papers.arxiv_2310_04439

open Polynomial

public section

/-! ### Classical Pell polynomial identities (`thm:pell-identities`) -/

/-- Pell-Cassini identity `p_n(x)^2 = p_{n+1}(x) p_{n-1}(x) + (-1)^{n+1}` for `1 ≤ n`
(`thm:pell-identities`, `eqn:pell-cassini`). -/
theorem pellPoly_cassini {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    pellPoly R n ^ 2 =
      pellPoly R (n + 1) * pellPoly R (n - 1) + (-1 : R[X]) ^ (n + 1) := by
  have h := lucasU_cassini (2 * X : R[X]) hn
  simp only [← pellPoly_eq_lucasU R] at h
  have hpow : (-1 : R[X]) ^ (n + 1) = -((-1 : R[X]) ^ n) := by
    rw [pow_succ]; ring
  rw [hpow]
  linear_combination h

/-- Pell-Catalan identity `p_n(x)^2 = p_{n+r}(x) p_{n-r}(x) + (-1)^{n-r} p_r(x)^2` for `r ≤ n`
(`thm:pell-identities`, `eqn:pell-catalan`). -/
theorem pellPoly_catalan {R : Type*} [CommRing R] {n r : ℕ} (hr : r ≤ n) :
    pellPoly R n ^ 2 =
      pellPoly R (n + r) * pellPoly R (n - r) +
        (-1 : R[X]) ^ (n - r) * pellPoly R r ^ 2 := by
  have h := lucasU_catalan (2 * X : R[X]) hr
  simpa only [← pellPoly_eq_lucasU R] using h

/-- Pell-Vajda identity `p_{n+r}(x) p_{n+s}(x) = p_n(x) p_{n+r+s}(x) + (-1)^n p_r(x) p_s(x)`
(`thm:pell-identities`, `eqn:pell-vajda`). -/
theorem pellPoly_vajda {R : Type*} [CommRing R] (n r s : ℕ) :
    pellPoly R (n + r) * pellPoly R (n + s) =
      pellPoly R n * pellPoly R (n + r + s) +
        (-1 : R[X]) ^ n * pellPoly R r * pellPoly R s := by
  have h := lucasU_vajda (2 * X : R[X]) n r s
  simpa only [← pellPoly_eq_lucasU R] using h

/-- Pell-Lucas identity `p_{2n+1}(x) = p_{n+1}(x)^2 + p_n(x)^2`
(`thm:pell-identities`, `eqn:pell-lucas`). -/
theorem pellPoly_lucas {R : Type*} [CommRing R] (n : ℕ) :
    pellPoly R (2 * n + 1) = pellPoly R (n + 1) ^ 2 + pellPoly R n ^ 2 := by
  have h := lucasU_lucas (2 * X : R[X]) n
  simpa only [← pellPoly_eq_lucasU R] using h

/-- Pell-d'Ocagne doubling identity `2x p_{2n}(x) = p_{n+1}(x)^2 - p_{n-1}(x)^2` for `1 ≤ n`
(`thm:pell-identities`, `eqn:pell-docagne`). -/
theorem pellPoly_docagne {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    2 * X * pellPoly R (2 * n) = pellPoly R (n + 1) ^ 2 - pellPoly R (n - 1) ^ 2 := by
  have h := lucasU_docagne (2 * X : R[X]) hn
  simpa only [← pellPoly_eq_lucasU R] using h

/-- General Pell-d'Ocagne identity `p_m(x) p_{n+1}(x) - p_{m+1}(x) p_n(x) = (-1)^n p_{m-n}(x)`
for `n ≤ m`. -/
theorem pellPoly_docagne_general {R : Type*} [CommRing R] {m n : ℕ} (hnm : n ≤ m) :
    pellPoly R m * pellPoly R (n + 1) - pellPoly R (m + 1) * pellPoly R n =
      (-1 : R[X]) ^ n * pellPoly R (m - n) := by
  have h := lucasU_docagne_general (2 * X : R[X]) hnm
  simpa only [← pellPoly_eq_lucasU R] using h

/-! ### Type I and Type II Pell polynomial identities (`thm:pell-type-I`, `thm:pell-type-II`) -/

/-- Theorem `thm:pell-type-I` (`main.tex:890`): for `N = 2 * n - 1` (`1 ≤ n`), `0 ≤ i ≤ n - 1`,
and `j = min i (N - i)`, `p_{N-i}(x)^2 + p_i(x)^2 = p_{N-(2j+1)}(x) p_{N+1}(x) + p_{2j+1}(x)`. -/
theorem pell_type_I (R : Type*) [CommRing R] {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n - 1) :
    let N := 2 * n - 1
    let j := min i (N - i)
    pellPoly R (N - i) ^ 2 + pellPoly R i ^ 2 =
      pellPoly R (N - (2 * j + 1)) * pellPoly R (N + 1) + pellPoly R (2 * j + 1) := by
  intro N j
  have hj : j = i := Nat.min_eq_left (by dsimp [N]; omega)
  rw [hj]
  have hcat := pellPoly_catalan (R := R) (n := N - i) (r := i + 1) (by dsimp [N]; omega)
  have heven : Even (N - (2 * i + 1)) := ⟨n - 1 - i, by dsimp [N]; omega⟩
  rw [show N - i + (i + 1) = N + 1 by dsimp [N]; omega,
    show N - i - (i + 1) = N - (2 * i + 1) by dsimp [N]; omega,
    heven.neg_one_pow, one_mul, mul_comm (pellPoly R (N + 1))] at hcat
  have hluc := pellPoly_lucas (R := R) i
  calc
    pellPoly R (N - i) ^ 2 + pellPoly R i ^ 2
      = (pellPoly R (N - (2 * i + 1)) * pellPoly R (N + 1) + pellPoly R (i + 1) ^ 2) +
          pellPoly R i ^ 2 := by rw [hcat]
    _ = pellPoly R (N - (2 * i + 1)) * pellPoly R (N + 1) +
          (pellPoly R (i + 1) ^ 2 + pellPoly R i ^ 2) := by ring
    _ = pellPoly R (N - (2 * i + 1)) * pellPoly R (N + 1) + pellPoly R (2 * i + 1) := by
        rw [← hluc]

/-- Theorem `thm:pell-type-II` (`main.tex:902`): for `N = 2 * n + 1` (`1 ≤ n`), `1 ≤ i ≤ n + 1`,
and `j = min i (N - i)`, `p_{N-i}(x)^2 + p_i(x)^2 = p_{N-(2j-1)}(x) p_{N-1}(x) + p_{2j-1}(x)`. -/
theorem pell_type_II (R : Type*) [CommRing R] {n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i)
    (hi2 : i ≤ n + 1) :
    let N := 2 * n + 1
    let j := min i (N - i)
    pellPoly R (N - i) ^ 2 + pellPoly R i ^ 2 =
      pellPoly R (N - (2 * j - 1)) * pellPoly R (N - 1) + pellPoly R (2 * j - 1) := by
  intro N j
  have hj1 : 1 ≤ j := by dsimp [j, N]; omega
  have hj2 : j ≤ n := by dsimp [j, N]; omega
  have hswap : pellPoly R (N - i) ^ 2 + pellPoly R i ^ 2 =
      pellPoly R (N - j) ^ 2 + pellPoly R j ^ 2 := by
    by_cases hle : i ≤ N - i
    · have : j = i := Nat.min_eq_left hle
      rw [this]
    · have : j = N - i := Nat.min_eq_right (by omega)
      rw [this, show N - (N - i) = i by dsimp [N]; omega, add_comm]
  rw [hswap]
  have hcat := pellPoly_catalan (R := R) (n := N - j) (r := j - 1) (by dsimp [N]; omega)
  have heven : Even (N - (2 * j - 1)) := ⟨n + 1 - j, by dsimp [N]; omega⟩
  rw [show N - j + (j - 1) = N - 1 by dsimp [N]; omega,
    show N - j - (j - 1) = N - (2 * j - 1) by dsimp [N]; omega,
    heven.neg_one_pow, one_mul, mul_comm (pellPoly R (N - 1))] at hcat
  have hluc := pellPoly_lucas (R := R) (j - 1)
  rw [show 2 * (j - 1) + 1 = 2 * j - 1 by omega, show j - 1 + 1 = j by omega] at hluc
  calc
    pellPoly R (N - j) ^ 2 + pellPoly R j ^ 2
      = (pellPoly R (N - (2 * j - 1)) * pellPoly R (N - 1) + pellPoly R (j - 1) ^ 2) +
          pellPoly R j ^ 2 := by rw [hcat]
    _ = pellPoly R (N - (2 * j - 1)) * pellPoly R (N - 1) +
          (pellPoly R j ^ 2 + pellPoly R (j - 1) ^ 2) := by ring
    _ = pellPoly R (N - (2 * j - 1)) * pellPoly R (N - 1) + pellPoly R (2 * j - 1) := by
        rw [← hluc]

/-! ### Pell polynomial fixed points (`thm:pell-fixed-points`, `cor:arithpellfixed`) -/

private theorem natDegree_pellPoly_pos {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {m : ℕ}
    (hm : 2 ≤ m) : 0 < (pellPoly K m).natDegree := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  rw [natDegree_pellPoly h2 k]
  omega

/-- Part `(a)` of `thm:pell-fixed-points` (`main.tex:920`): for `1 ≤ n`,
`p_{2n}(x).p_{4n-1}(x)|_{p_{6n-2}(x)}` is a fixed point of
`polySumSqDigits (pellPoly K (6 * n - 2))`. -/
theorem pell_fixed_points_a {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Function.IsFixedPt (polySumSqDigits (pellPoly K (6 * n - 2)))
      (pellPoly K (2 * n) * pellPoly K (6 * n - 2) + pellPoly K (4 * n - 1)) := by
  have hb_deg : 0 < (pellPoly K (6 * n - 2)).natDegree := natDegree_pellPoly_pos h2 (by omega)
  have hd1 : (pellPoly K (2 * n)).degree < (pellPoly K (6 * n - 2)).degree :=
    degree_pellPoly_lt h2 (by omega)
  have hd0 : (pellPoly K (4 * n - 1)).degree < (pellPoly K (6 * n - 2)).degree :=
    degree_pellPoly_lt h2 (by omega)
  have hsq := pell_type_II K (n := 3 * n - 1) (i := 2 * n) (by omega) (by omega) (by omega)
  dsimp only at hsq
  have hmin : min (2 * n) (2 * (3 * n - 1) + 1 - 2 * n) = 2 * n := Nat.min_eq_left (by omega)
  rw [hmin, show 2 * (3 * n - 1) + 1 - 2 * n = 4 * n - 1 by omega,
    show 2 * (3 * n - 1) + 1 - (2 * (2 * n) - 1) = 2 * n by omega,
    show 2 * (3 * n - 1) + 1 - 1 = 6 * n - 2 by omega,
    show 2 * (2 * n) - 1 = 4 * n - 1 by omega] at hsq
  change polySumSqDigits (pellPoly K (6 * n - 2)) _ = _
  rw [polySumSqDigits_two_digits hb_deg hd1 hd0]
  linear_combination hsq

/-- Part `(b)` of `thm:pell-fixed-points` (`main.tex:921`): for `1 ≤ n`,
`p_{2n}(x).p_{4n+1}(x)|_{p_{6n+2}(x)}` is a fixed point of
`polySumSqDigits (pellPoly K (6 * n + 2))`. -/
theorem pell_fixed_points_b {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Function.IsFixedPt (polySumSqDigits (pellPoly K (6 * n + 2)))
      (pellPoly K (2 * n) * pellPoly K (6 * n + 2) + pellPoly K (4 * n + 1)) := by
  have hb_deg : 0 < (pellPoly K (6 * n + 2)).natDegree := natDegree_pellPoly_pos h2 (by omega)
  have hd1 : (pellPoly K (2 * n)).degree < (pellPoly K (6 * n + 2)).degree :=
    degree_pellPoly_lt h2 (by omega)
  have hd0 : (pellPoly K (4 * n + 1)).degree < (pellPoly K (6 * n + 2)).degree :=
    degree_pellPoly_lt h2 (by omega)
  have hsq := pell_type_I K (n := 3 * n + 1) (i := 2 * n) (by omega) (by omega)
  dsimp only at hsq
  have hmin : min (2 * n) (2 * (3 * n + 1) - 1 - 2 * n) = 2 * n := Nat.min_eq_left (by omega)
  rw [hmin, show 2 * (3 * n + 1) - 1 - 2 * n = 4 * n + 1 by omega,
    show 2 * (3 * n + 1) - 1 - (2 * (2 * n) + 1) = 2 * n by omega,
    show 2 * (3 * n + 1) - 1 + 1 = 6 * n + 2 by omega,
    show 2 * (2 * n) + 1 = 4 * n + 1 by omega] at hsq
  change polySumSqDigits (pellPoly K (6 * n + 2)) _ = _
  rw [polySumSqDigits_two_digits hb_deg hd1 hd0]
  linear_combination hsq

private theorem pellPoly_four_mul_add_one_mul_pred (R : Type*) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    pellPoly R (4 * n + 1) * pellPoly R (2 * n - 1) =
      pellPoly R (2 * n) * pellPoly R (4 * n) + pellPoly R (2 * n + 1) := by
  have hv := pellPoly_vajda (R := R) (2 * n - 1) 1 (2 * n + 1)
  have hodd : Odd (2 * n - 1) := ⟨n - 1, by omega⟩
  rw [show 2 * n - 1 + 1 = 2 * n by omega,
    show 2 * n - 1 + (2 * n + 1) = 4 * n by omega,
    show 2 * n + (2 * n + 1) = 4 * n + 1 by omega,
    hodd.neg_one_pow, pellPoly_one] at hv
  linear_combination -hv

/-- Part `(c)` of `thm:pell-fixed-points` (`main.tex:922`): for `1 ≤ n`,
`p_{2n}(x)p_{2n-1}(x).p_{2n+1}(x)p_{2n-1}(x)|_{p_{4n}(x)}` is a fixed point of
`polySumSqDigits (pellPoly K (4 * n))`. -/
theorem pell_fixed_points_c {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Function.IsFixedPt (polySumSqDigits (pellPoly K (4 * n)))
      ((pellPoly K (2 * n) * pellPoly K (2 * n - 1)) * pellPoly K (4 * n) +
        pellPoly K (2 * n + 1) * pellPoly K (2 * n - 1)) := by
  have hb_deg : 0 < (pellPoly K (4 * n)).natDegree := natDegree_pellPoly_pos h2 (by omega)
  have h4n : 4 * n = (4 * n - 1) + 1 := by omega
  have h2n : 2 * n = (2 * n - 1) + 1 := by omega
  have h2n1 : 2 * n - 1 = (2 * n - 2) + 1 := by omega
  have hb_eq : (pellPoly K (4 * n)).degree = ((4 * n - 1 : ℕ) : WithBot ℕ) := by
    conv_lhs => rw [h4n]
    rw [degree_pellPoly_succ h2 (4 * n - 1)]
  have hpred_deg : (pellPoly K (2 * n - 1)).degree = ((2 * n - 2 : ℕ) : WithBot ℕ) := by
    conv_lhs => rw [h2n1]
    rw [degree_pellPoly_succ h2 (2 * n - 2)]
  have hd1 : (pellPoly K (2 * n) * pellPoly K (2 * n - 1)).degree <
      (pellPoly K (4 * n)).degree := by
    rw [Polynomial.degree_mul, hpred_deg, hb_eq]
    have hdeg2n : (pellPoly K (2 * n)).degree = ((2 * n - 1 : ℕ) : WithBot ℕ) := by
      conv_lhs => rw [h2n]
      rw [degree_pellPoly_succ h2 (2 * n - 1)]
    rw [hdeg2n]
    exact_mod_cast (show 2 * n - 1 + (2 * n - 2) < 4 * n - 1 by omega)
  have hd0 : (pellPoly K (2 * n + 1) * pellPoly K (2 * n - 1)).degree <
      (pellPoly K (4 * n)).degree := by
    rw [Polynomial.degree_mul, degree_pellPoly_succ h2 (2 * n), hpred_deg, hb_eq]
    exact_mod_cast (show 2 * n + (2 * n - 2) < 4 * n - 1 by omega)
  have hluc := pellPoly_lucas (R := K) (2 * n)
  rw [show 2 * (2 * n) + 1 = 4 * n + 1 by omega] at hluc
  have hv := pellPoly_four_mul_add_one_mul_pred K hn
  change polySumSqDigits (pellPoly K (4 * n)) _ = _
  rw [polySumSqDigits_two_digits hb_deg hd1 hd0]
  calc
    (pellPoly K (2 * n) * pellPoly K (2 * n - 1)) ^ 2 +
        (pellPoly K (2 * n + 1) * pellPoly K (2 * n - 1)) ^ 2
      = (pellPoly K (2 * n + 1) ^ 2 + pellPoly K (2 * n) ^ 2) *
          pellPoly K (2 * n - 1) * pellPoly K (2 * n - 1) := by ring
    _ = (pellPoly K (4 * n + 1) * pellPoly K (2 * n - 1)) * pellPoly K (2 * n - 1) := by
        rw [← hluc]
    _ = (pellPoly K (2 * n) * pellPoly K (4 * n) + pellPoly K (2 * n + 1)) *
          pellPoly K (2 * n - 1) := by rw [hv]
    _ = (pellPoly K (2 * n) * pellPoly K (2 * n - 1)) * pellPoly K (4 * n) +
          pellPoly K (2 * n + 1) * pellPoly K (2 * n - 1) := by ring

/-- Combined Theorem `thm:pell-fixed-points` (`main.tex:114, 914`). -/
theorem pell_fixed_points {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Function.IsFixedPt (polySumSqDigits (pellPoly K (6 * n - 2)))
      (pellPoly K (2 * n) * pellPoly K (6 * n - 2) + pellPoly K (4 * n - 1)) ∧
    Function.IsFixedPt (polySumSqDigits (pellPoly K (6 * n + 2)))
      (pellPoly K (2 * n) * pellPoly K (6 * n + 2) + pellPoly K (4 * n + 1)) ∧
    Function.IsFixedPt (polySumSqDigits (pellPoly K (4 * n)))
      ((pellPoly K (2 * n) * pellPoly K (2 * n - 1)) * pellPoly K (4 * n) +
        pellPoly K (2 * n + 1) * pellPoly K (2 * n - 1)) :=
  ⟨pell_fixed_points_a h2 hn, pell_fixed_points_b h2 hn, pell_fixed_points_c h2 hn⟩

/-- Corollary `cor:arithpellfixed` (`main.tex:127, 944`): for `1 ≤ n` and any polynomial `k : K[X]`,
`p_{2n}(x) u . p_{2n+1}(x) u|_b` is a fixed point of `polySumSqDigits b`, where
`u = p_{2n-1}(x) + p_{2n}(x) p_{2n+1}(x) k` and `b = p_{4n}(x) + p_{2n+1}(x) p_{4n+1}(x) k`. -/
theorem arith_pell_fixed {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (k : K[X]) :
    let u := pellPoly K (2 * n - 1) + pellPoly K (2 * n) * pellPoly K (2 * n + 1) * k
    let b := pellPoly K (4 * n) + pellPoly K (2 * n + 1) * pellPoly K (4 * n + 1) * k
    Function.IsFixedPt (polySumSqDigits b)
      ((pellPoly K (2 * n) * u) * b + pellPoly K (2 * n + 1) * u) := by
  intro u b
  by_cases hk : k = 0
  · subst hk
    simpa [u, b] using pell_fixed_points_c h2 hn
  · have hdeg_k : k.degree = (k.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hk
    have h4n : 4 * n = (4 * n - 1) + 1 := by omega
    have h2n : 2 * n = (2 * n - 1) + 1 := by omega
    have h2n1 : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    have hdeg_b0 : (pellPoly K (4 * n)).degree = ((4 * n - 1 : ℕ) : WithBot ℕ) := by
      conv_lhs => rw [h4n]
      rw [degree_pellPoly_succ h2 (4 * n - 1)]
    have hdeg_b1 : (pellPoly K (2 * n + 1) * pellPoly K (4 * n + 1) * k).degree =
        ((6 * n + k.natDegree : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_mul, Polynomial.degree_mul, degree_pellPoly_succ h2 (2 * n),
        degree_pellPoly_succ h2 (4 * n), hdeg_k]
      exact_mod_cast (show 2 * n + 4 * n + k.natDegree = 6 * n + k.natDegree by omega)
    have hlt_b : (pellPoly K (4 * n)).degree <
        (pellPoly K (2 * n + 1) * pellPoly K (4 * n + 1) * k).degree := by
      rw [hdeg_b0, hdeg_b1]
      exact_mod_cast (show 4 * n - 1 < 6 * n + k.natDegree by omega)
    have hdeg_b : b.degree = ((6 * n + k.natDegree : ℕ) : WithBot ℕ) := by
      dsimp [b]
      rw [Polynomial.degree_add_eq_right_of_degree_lt hlt_b, hdeg_b1]
    have hb_nat : 0 < b.natDegree := by
      rw [Polynomial.natDegree_eq_of_degree_eq_some hdeg_b]; omega
    have hdeg_u0 : (pellPoly K (2 * n - 1)).degree = ((2 * n - 2 : ℕ) : WithBot ℕ) := by
      conv_lhs => rw [h2n1]
      rw [degree_pellPoly_succ h2 (2 * n - 2)]
    have hdeg2n : (pellPoly K (2 * n)).degree = ((2 * n - 1 : ℕ) : WithBot ℕ) := by
      conv_lhs => rw [h2n]
      rw [degree_pellPoly_succ h2 (2 * n - 1)]
    have hdeg_u1 : (pellPoly K (2 * n) * pellPoly K (2 * n + 1) * k).degree =
        ((4 * n - 1 + k.natDegree : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_mul, Polynomial.degree_mul, hdeg2n, degree_pellPoly_succ h2 (2 * n),
        hdeg_k]
      exact_mod_cast
        (show 2 * n - 1 + 2 * n + k.natDegree = 4 * n - 1 + k.natDegree by omega)
    have hlt_u : (pellPoly K (2 * n - 1)).degree <
        (pellPoly K (2 * n) * pellPoly K (2 * n + 1) * k).degree := by
      rw [hdeg_u0, hdeg_u1]
      exact_mod_cast (show 2 * n - 2 < 4 * n - 1 + k.natDegree by omega)
    have hdeg_u : u.degree = ((4 * n - 1 + k.natDegree : ℕ) : WithBot ℕ) := by
      dsimp [u]
      rw [Polynomial.degree_add_eq_right_of_degree_lt hlt_u, hdeg_u1]
    have hd1 : (pellPoly K (2 * n) * u).degree < b.degree := by
      rw [Polynomial.degree_mul, hdeg2n, hdeg_u, hdeg_b]
      exact_mod_cast (show 2 * n - 1 + (4 * n - 1 + k.natDegree) < 6 * n + k.natDegree by omega)
    have hd0 : (pellPoly K (2 * n + 1) * u).degree < b.degree := by
      rw [Polynomial.degree_mul, degree_pellPoly_succ h2 (2 * n), hdeg_u, hdeg_b]
      exact_mod_cast (show 2 * n + (4 * n - 1 + k.natDegree) < 6 * n + k.natDegree by omega)
    have hluc := pellPoly_lucas (R := K) (2 * n)
    rw [show 2 * (2 * n) + 1 = 4 * n + 1 by omega] at hluc
    have hv := pellPoly_four_mul_add_one_mul_pred K hn
    change polySumSqDigits b _ = _
    rw [polySumSqDigits_two_digits hb_nat hd1 hd0]
    calc
      (pellPoly K (2 * n) * u) ^ 2 + (pellPoly K (2 * n + 1) * u) ^ 2
        = (pellPoly K (2 * n + 1) ^ 2 + pellPoly K (2 * n) ^ 2) * u * u := by ring
      _ = (pellPoly K (4 * n + 1) * pellPoly K (2 * n - 1) +
            pellPoly K (2 * n) * pellPoly K (2 * n + 1) * pellPoly K (4 * n + 1) * k) * u := by
          rw [← hluc]; dsimp [u]; ring
      _ = ((pellPoly K (2 * n) * pellPoly K (4 * n) + pellPoly K (2 * n + 1)) +
            pellPoly K (2 * n) * pellPoly K (2 * n + 1) * pellPoly K (4 * n + 1) * k) * u := by
          rw [hv]
      _ = (pellPoly K (2 * n) * u) * b + pellPoly K (2 * n + 1) * u := by dsimp [b]; ring

/-- Scalar `k : ℕ` specialization of `cor:arithpellfixed` (`main.tex:127, 944`). -/
theorem arith_pell_fixed_nat {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    let u := pellPoly K (2 * n - 1) + pellPoly K (2 * n) * pellPoly K (2 * n + 1) * (k : K[X])
    let b := pellPoly K (4 * n) + pellPoly K (2 * n + 1) * pellPoly K (4 * n + 1) * (k : K[X])
    Function.IsFixedPt (polySumSqDigits b)
      ((pellPoly K (2 * n) * u) * b + pellPoly K (2 * n + 1) * u) :=
  arith_pell_fixed h2 hn (k : K[X])

/-! ### Arithmetic Type I and Type II Pell step theorems (`thm:pellfibcycle-i`–`ii`) -/

private theorem pellPoly_odd_docagne (R : Type*) [CommRing R] {n i : ℕ} (hn : 1 ≤ n)
    (hi : i ≤ n - 1) :
    let N := 2 * n - 1
    pellPoly R (N - 2 * i) * pellPoly R (N + 1) =
      pellPoly R (N + 2) * pellPoly R (N - 2 * i - 1) + pellPoly R (2 * i + 2) := by
  intro N
  have hd := pellPoly_docagne_general (R := R) (m := N + 1) (n := N - 2 * i - 1)
    (by dsimp [N]; omega)
  have heven : Even (N - 2 * i - 1) := ⟨n - 1 - i, by dsimp [N]; omega⟩
  rw [show N - 2 * i - 1 + 1 = N - 2 * i by dsimp [N]; omega,
    show N + 1 + 1 = N + 2 by omega,
    show N + 1 - (N - 2 * i - 1) = 2 * i + 2 by dsimp [N]; omega,
    heven.neg_one_pow, one_mul] at hd
  linear_combination hd

private theorem pellPoly_odd_vajda (R : Type*) [CommRing R] {n i : ℕ} (hn : 1 ≤ n)
    (hi : i ≤ n - 1) :
    let N := 2 * n - 1
    pellPoly R (N - 2 * i) * pellPoly R (N + 1) =
      pellPoly R (N - i) * pellPoly R (N - i + 1) + pellPoly R i * pellPoly R (i + 1) := by
  intro N
  have hv := pellPoly_vajda (R := R) (N - 2 * i) i (i + 1)
  have hodd : Odd (N - 2 * i) := ⟨n - 1 - i, by dsimp [N]; omega⟩
  rw [show N - 2 * i + i = N - i by dsimp [N]; omega,
    show N - 2 * i + (i + 1) = N - i + 1 by dsimp [N]; omega,
    show N - i + (i + 1) = N + 1 by dsimp [N]; omega,
    hodd.neg_one_pow] at hv
  linear_combination -hv

/-- Pure ring identity underlying `thm:pellfibcycle-i` (`main.tex:950`). -/
theorem pellfibcycle_i_eq (R : Type*) [CommRing R] {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n - 1)
    (k : R[X]) :
    let N := 2 * n - 1
    let b := pellPoly R (N + 1) + pellPoly R (N + 2) * k
    let x₀ := pellPoly R i + pellPoly R (i + 1) * k
    let x₁ := pellPoly R (N - i) + pellPoly R (N - i + 1) * k
    let y₀ := pellPoly R (2 * i + 1) + pellPoly R (2 * i + 2) * k
    let y₁ := pellPoly R (N - (2 * i + 1)) + pellPoly R (N - 2 * i) * k
    x₁ ^ 2 + x₀ ^ 2 = y₁ * b + y₀ := by
  intro N b x₀ x₁ y₀ y₁
  have h0 := pell_type_I R hn hi
  have hd := pellPoly_odd_docagne R hn hi
  have hv := pellPoly_odd_vajda R hn hi
  have hcat := pellPoly_catalan (R := R) (n := N - i + 1) (r := i + 1) (by dsimp [N]; omega)
  have hodd : Odd (N - 2 * i) := ⟨n - 1 - i, by dsimp [N]; omega⟩
  rw [show N - i + 1 + (i + 1) = N + 2 by dsimp [N]; omega,
    show N - i + 1 - (i + 1) = N - 2 * i by dsimp [N]; omega,
    hodd.neg_one_pow] at hcat
  dsimp only [N] at h0 hd hv hcat
  rw [Nat.min_eq_left (by omega)] at h0
  have hrew : 2 * n - 1 - (2 * i + 1) = 2 * n - 1 - 2 * i - 1 := by omega
  change (pellPoly R (2 * n - 1 - i) + pellPoly R (2 * n - 1 - i + 1) * k) ^ 2 +
    (pellPoly R i + pellPoly R (i + 1) * k) ^ 2 =
    (pellPoly R (2 * n - 1 - (2 * i + 1)) + pellPoly R (2 * n - 1 - 2 * i) * k) *
      (pellPoly R (2 * n - 1 + 1) + pellPoly R (2 * n - 1 + 2) * k) +
      (pellPoly R (2 * i + 1) + pellPoly R (2 * i + 2) * k)
  rw [hrew] at h0 ⊢
  linear_combination h0 - (2 * k) * hv + k * hd + (k ^ 2) * hcat

private theorem arithPlusBase_deg {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (k : K[X]) :
    let N := 2 * n - 1
    let b := pellPoly K (N + 1) + pellPoly K (N + 2) * k
    0 < b.natDegree ∧ ∀ r ≤ N, (pellPoly K r + pellPoly K (r + 1) * k).degree < b.degree := by
  intro N b
  by_cases hk : k = 0
  · subst hk
    refine ⟨?_, ?_⟩
    · simpa [b, N] using natDegree_pellPoly_pos h2 (show 2 ≤ 2 * n - 1 + 1 by omega)
    · intro r hr
      simpa [b] using degree_pellPoly_lt h2 (by omega : r < N + 1)
  · have hdeg_k : k.degree = (k.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hk
    have hdeg_p1 : (pellPoly K (N + 1)).degree = (N : WithBot ℕ) := by
      rw [degree_pellPoly_succ h2 N]
    have hdeg_p2 : (pellPoly K (N + 2) * k).degree =
        ((N + 1 + k.natDegree : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_mul, show N + 2 = (N + 1) + 1 by omega, degree_pellPoly_succ h2 (N + 1),
        hdeg_k]
      exact_mod_cast (show N + 1 + k.natDegree = N + 1 + k.natDegree by rfl)
    have hlt_b : (pellPoly K (N + 1)).degree < (pellPoly K (N + 2) * k).degree := by
      rw [hdeg_p1, hdeg_p2]
      exact_mod_cast (show N < N + 1 + k.natDegree by omega)
    have hdeg_b : b.degree = ((N + 1 + k.natDegree : ℕ) : WithBot ℕ) := by
      dsimp [b]
      rw [Polynomial.degree_add_eq_right_of_degree_lt hlt_b, hdeg_p2]
    refine ⟨by rw [Polynomial.natDegree_eq_of_degree_eq_some hdeg_b]; omega, ?_⟩
    intro r hr
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_lt_of_le (degree_pellPoly_lt h2 (by omega : r < N + 1)) ?_
      rw [hdeg_p1, hdeg_b]
      exact_mod_cast (show N ≤ N + 1 + k.natDegree by omega)
    · rw [Polynomial.degree_mul, degree_pellPoly_succ h2 r, hdeg_k, hdeg_b]
      exact_mod_cast (show r + k.natDegree < N + 1 + k.natDegree by omega)

/-- Theorem `thm:pellfibcycle-i` (`main.tex:950`): for `N = 2 * n - 1` (`1 ≤ n`), `0 ≤ i ≤ n - 1`,
and any `k : K[X]`, `polySumSqDigits b (x₁ * b + x₀) = y₁ * b + y₀`. -/
theorem pellfibcycle_i {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n i : ℕ} (hn : 1 ≤ n)
    (hi : i ≤ n - 1) (k : K[X]) :
    let N := 2 * n - 1
    let b := pellPoly K (N + 1) + pellPoly K (N + 2) * k
    let x₀ := pellPoly K i + pellPoly K (i + 1) * k
    let x₁ := pellPoly K (N - i) + pellPoly K (N - i + 1) * k
    let y₀ := pellPoly K (2 * i + 1) + pellPoly K (2 * i + 2) * k
    let y₁ := pellPoly K (N - (2 * i + 1)) + pellPoly K (N - 2 * i) * k
    polySumSqDigits b (x₁ * b + x₀) = y₁ * b + y₀ := by
  intro N b x₀ x₁ y₀ y₁
  obtain ⟨hb_pos, hdigit⟩ := arithPlusBase_deg h2 hn k
  rw [polySumSqDigits_two_digits hb_pos (hdigit (N - i) (by omega))
    (hdigit i (by omega)), pellfibcycle_i_eq K hn hi k]

private theorem pellPoly_even_docagne (R : Type*) [CommRing R] {n i : ℕ} (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    let N := 2 * n + 1
    pellPoly R (N - 2 * i) * pellPoly R (N - 1) =
      pellPoly R (N - (2 * i - 1)) * pellPoly R (N - 2) + pellPoly R (2 * i - 2) := by
  intro N
  have hd := pellPoly_docagne_general (R := R) (m := N - 2) (n := N - 2 * i)
    (by dsimp [N]; omega)
  have hodd : Odd (N - 2 * i) := ⟨n - i, by dsimp [N]; omega⟩
  rw [show N - 2 + 1 = N - 1 by dsimp [N]; omega,
    show N - 2 * i + 1 = N - (2 * i - 1) by dsimp [N]; omega,
    show N - 2 - (N - 2 * i) = 2 * i - 2 by dsimp [N]; omega,
    hodd.neg_one_pow] at hd
  linear_combination -hd

private theorem pellPoly_even_vajda (R : Type*) [CommRing R] {n i : ℕ} (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hi2 : i ≤ n) :
    let N := 2 * n + 1
    pellPoly R i * pellPoly R (i - 1) + pellPoly R (N - i) * pellPoly R (N - i - 1) =
      pellPoly R (N - 2 * i) * pellPoly R (N - 1) := by
  intro N
  have hv := pellPoly_vajda (R := R) (N - 2 * i) (i - 1) i
  have hodd : Odd (N - 2 * i) := ⟨n - i, by dsimp [N]; omega⟩
  have hsum : N - 2 * i + (i - 1) + i = N - 1 := by dsimp [N]; omega
  rw [hsum, show N - 2 * i + (i - 1) = N - i - 1 by dsimp [N]; omega,
    show N - 2 * i + i = N - i by dsimp [N]; omega,
    hodd.neg_one_pow] at hv
  calc
    pellPoly R i * pellPoly R (i - 1) + pellPoly R (N - i) * pellPoly R (N - i - 1)
      = pellPoly R i * pellPoly R (i - 1) +
          (pellPoly R (N - 2 * i) * pellPoly R (N - 1) +
            (-1 : R[X]) * pellPoly R (i - 1) * pellPoly R i) := by
        rw [mul_comm (pellPoly R (N - i)), hv]
    _ = pellPoly R (N - 2 * i) * pellPoly R (N - 1) := by ring

/-- Pure ring identity underlying `thm:pellfibcycle-ii` (`main.tex:990`) for `1 ≤ i ≤ n`. -/
theorem pellfibcycle_ii_eq (R : Type*) [CommRing R] {n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i)
    (hi2 : i ≤ n) (k : R[X]) :
    let N := 2 * n + 1
    let b := pellPoly R (N - 1) + pellPoly R (N - 2) * k
    let x₀ := pellPoly R i + pellPoly R (i - 1) * k
    let x₁ := pellPoly R (N - i) + pellPoly R (N - i - 1) * k
    let y₀ := pellPoly R (2 * i - 1) + pellPoly R (2 * i - 2) * k
    let y₁ := pellPoly R (N - (2 * i - 1)) + pellPoly R (N - 2 * i) * k
    x₁ ^ 2 + x₀ ^ 2 = y₁ * b + y₀ := by
  intro N b x₀ x₁ y₀ y₁
  have h0 := pell_type_II R hn hi1 (by omega)
  have hd := pellPoly_even_docagne R hn hi1 hi2
  have hv := pellPoly_even_vajda R hn hi1 hi2
  have hcat := pellPoly_catalan (R := R) (n := N - i - 1) (r := i - 1) (by dsimp [N]; omega)
  have hodd : Odd (N - 2 * i) := ⟨n - i, by dsimp [N]; omega⟩
  rw [show N - i - 1 + (i - 1) = N - 2 by dsimp [N]; omega,
    show N - i - 1 - (i - 1) = N - 2 * i by dsimp [N]; omega,
    hodd.neg_one_pow] at hcat
  dsimp only [N] at h0 hd hv hcat
  rw [Nat.min_eq_left (by omega)] at h0
  change (pellPoly R (2 * n + 1 - i) + pellPoly R (2 * n + 1 - i - 1) * k) ^ 2 +
    (pellPoly R i + pellPoly R (i - 1) * k) ^ 2 =
    (pellPoly R (2 * n + 1 - (2 * i - 1)) + pellPoly R (2 * n + 1 - 2 * i) * k) *
      (pellPoly R (2 * n + 1 - 1) + pellPoly R (2 * n + 1 - 2) * k) +
      (pellPoly R (2 * i - 1) + pellPoly R (2 * i - 2) * k)
  linear_combination h0 + (2 * k) * hv + k * hd + (k ^ 2) * hcat

/-- Theorem `thm:pellfibcycle-ii` (`main.tex:990`) under the non-cancelling degree hypothesis on
`k : K[X]`. -/
theorem pellfibcycle_ii {K : Type*} [Field K] {n i : ℕ} (hn : 1 ≤ n) (hi1 : 1 ≤ i)
    (hi2 : i ≤ n) (k : K[X])
    (hb_pos : 0 < (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k).natDegree)
    (hx₀ : (pellPoly K i + pellPoly K (i - 1) * k).degree <
      (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k).degree)
    (hx₁ : (pellPoly K (2 * n + 1 - i) + pellPoly K (2 * n + 1 - i - 1) * k).degree <
      (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k).degree) :
    let N := 2 * n + 1
    let b := pellPoly K (N - 1) + pellPoly K (N - 2) * k
    let x₀ := pellPoly K i + pellPoly K (i - 1) * k
    let x₁ := pellPoly K (N - i) + pellPoly K (N - i - 1) * k
    let y₀ := pellPoly K (2 * i - 1) + pellPoly K (2 * i - 2) * k
    let y₁ := pellPoly K (N - (2 * i - 1)) + pellPoly K (N - 2 * i) * k
    polySumSqDigits b (x₁ * b + x₀) = y₁ * b + y₀ := by
  intro N b x₀ x₁ y₀ y₁
  rw [polySumSqDigits_two_digits hb_pos hx₁ hx₀, pellfibcycle_ii_eq K hn hi1 hi2 k]

private theorem arithMinusBase_nat_deg {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (k : ℕ) :
    let N := 2 * n + 1
    let b := pellPoly K (N - 1) + pellPoly K (N - 2) * (k : K[X])
    0 < b.natDegree ∧
      ∀ r ≤ N - 2, (pellPoly K r + pellPoly K (r - 1) * (k : K[X])).degree < b.degree := by
  intro N b
  have hdeg_p1 : (pellPoly K (N - 1)).degree = ((N - 2 : ℕ) : WithBot ℕ) := by
    rw [show N - 1 = (N - 2) + 1 by dsimp [N]; omega, degree_pellPoly_succ h2 (N - 2)]
  have hdeg_p2 : (pellPoly K (N - 2) * (k : K[X])).degree < (pellPoly K (N - 1)).degree := by
    rw [Polynomial.degree_mul, show (k : K[X]) = C (k : K) by simp]
    have hle : (pellPoly K (N - 2)).degree + (C (k : K)).degree ≤
        (pellPoly K (N - 2)).degree + 0 :=
      add_le_add_right Polynomial.degree_C_le _
    rw [add_zero] at hle
    exact lt_of_le_of_lt hle (degree_pellPoly_lt h2 (by dsimp [N]; omega))
  have hb_eq : b.degree = (pellPoly K (N - 1)).degree := by
    dsimp [b]
    rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg_p2]
  have hb_pos : 0 < b.natDegree := by
    have hdeg_b : b.degree = ((N - 2 : ℕ) : WithBot ℕ) := hb_eq.trans hdeg_p1
    rw [Polynomial.natDegree_eq_of_degree_eq_some hdeg_b]; dsimp [N]; omega
  refine ⟨hb_pos, ?_⟩
  intro r hr
  rw [hb_eq]
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · exact degree_pellPoly_lt h2 (by omega)
  · rw [Polynomial.degree_mul, show (k : K[X]) = C (k : K) by simp]
    have hle : (pellPoly K (r - 1)).degree + (C (k : K)).degree ≤
        (pellPoly K (r - 1)).degree + 0 :=
      add_le_add_right Polynomial.degree_C_le _
    rw [add_zero] at hle
    exact lt_of_le_of_lt hle (degree_pellPoly_lt h2 (by omega))

/-- Scalar `k : ℕ` specialization of `thm:pellfibcycle-ii` (`main.tex:990`), where no leading-term
cancellation can occur. -/
theorem pellfibcycle_ii_nat {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n i : ℕ} (hn : 2 ≤ n)
    (hi1 : 2 ≤ i) (hi2 : i ≤ n) (k : ℕ) :
    let N := 2 * n + 1
    let b := pellPoly K (N - 1) + pellPoly K (N - 2) * (k : K[X])
    let x₀ := pellPoly K i + pellPoly K (i - 1) * (k : K[X])
    let x₁ := pellPoly K (N - i) + pellPoly K (N - i - 1) * (k : K[X])
    let y₀ := pellPoly K (2 * i - 1) + pellPoly K (2 * i - 2) * (k : K[X])
    let y₁ := pellPoly K (N - (2 * i - 1)) + pellPoly K (N - 2 * i) * (k : K[X])
    polySumSqDigits b (x₁ * b + x₀) = y₁ * b + y₀ := by
  intro N b x₀ x₁ y₀ y₁
  obtain ⟨hb_pos, hdigit⟩ := arithMinusBase_nat_deg h2 (show 1 ≤ n by omega) k
  have hi_le : i ≤ 2 * n + 1 - 2 := by omega
  have hNi_le : 2 * n + 1 - i ≤ 2 * n + 1 - 2 := by omega
  exact pellfibcycle_ii (show 1 ≤ n by omega) (show 1 ≤ i by omega) hi2 (k : K[X])
    hb_pos (hdigit i hi_le) (hdigit (2 * n + 1 - i) hNi_le)

/-! ### Pell cycles of Type I and Type II (`thm:pellplus`, `thm:pellminus`) -/

private noncomputable def pellPsiPlus {K : Type*} [Field K] {N : ℕ} (z : PairsPlus N) : K[X] :=
  pellPoly K z.fst * pellPoly K (N + 1) + pellPoly K z.snd

private theorem pellPsiPlus_injective {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) : Function.Injective (pellPsiPlus (K := K) (N := 2 * n - 1)) := by
  intro z₁ z₂ h
  have hn2 : 2 ≤ 2 * n - 1 + 1 := by omega
  have hb_pos : 0 < (pellPoly K (2 * n - 1 + 1)).natDegree := natDegree_pellPoly_pos h2 hn2
  have hs₁_deg : (pellPoly K z₁.snd).degree < (pellPoly K (2 * n - 1 + 1)).degree :=
    degree_pellPoly_lt h2 (by have := z₁.sum_eq; omega)
  have hs₂_deg : (pellPoly K z₂.snd).degree < (pellPoly K (2 * n - 1 + 1)).degree :=
    degree_pellPoly_lt h2 (by have := z₂.sum_eq; omega)
  have hs₁_ne : pellPoly K z₁.snd ≠ 0 :=
    pellPoly_ne_zero h2 (by obtain ⟨k, hk⟩ := z₁.odd_snd; omega)
  have hs₂_ne : pellPoly K z₂.snd ≠ 0 :=
    pellPoly_ne_zero h2 (by obtain ⟨k, hk⟩ := z₂.odd_snd; omega)
  have hd₁ := polyDigits_add_mul (d₁ := pellPoly K z₁.fst) hb_pos hs₁_deg (Or.inr hs₁_ne)
  have hd₂ := polyDigits_add_mul (d₁ := pellPoly K z₂.fst) hb_pos hs₂_deg (Or.inr hs₂_ne)
  have hlist : polyDigits (pellPoly K (2 * n - 1 + 1)) (pellPsiPlus z₁) =
      polyDigits (pellPoly K (2 * n - 1 + 1)) (pellPsiPlus z₂) := congrArg _ h
  rw [pellPsiPlus, hd₁, pellPsiPlus, hd₂] at hlist
  have hs_poly : pellPoly K z₁.snd = pellPoly K z₂.snd := (List.cons.inj hlist).1
  have hs_eq : z₁.snd = z₂.snd := pellPoly_injective h2 hs_poly
  ext
  · have := z₁.sum_eq; have := z₂.sum_eq; omega
  · exact hs_eq

private theorem polySumSqDigits_pellPsiPlus {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) (z : PairsPlus (2 * n - 1)) :
    polySumSqDigits (pellPoly K (2 * n - 1 + 1)) (pellPsiPlus z) =
      pellPsiPlus (psiPlus (odd_two_mul_sub_one (by omega)) z) := by
  have hn2 : 2 ≤ 2 * n - 1 + 1 := by omega
  have hb_pos : 0 < (pellPoly K (2 * n - 1 + 1)).natDegree := natDegree_pellPoly_pos h2 hn2
  have hr_deg : (pellPoly K z.fst).degree < (pellPoly K (2 * n - 1 + 1)).degree :=
    degree_pellPoly_lt h2 (by have := z.sum_eq; omega)
  have hs_deg : (pellPoly K z.snd).degree < (pellPoly K (2 * n - 1 + 1)).degree :=
    degree_pellPoly_lt h2 (by have := z.sum_eq; omega)
  rw [pellPsiPlus, polySumSqDigits_two_digits hb_pos hr_deg hs_deg]
  have hsum := z.sum_eq
  set t := min z.fst z.snd
  have hid := pell_type_I K (n := n) (i := t) (by omega) (by omega)
  dsimp only at hid
  rw [Nat.min_eq_left (by omega)] at hid
  have hsq : pellPoly K z.fst ^ 2 + pellPoly K z.snd ^ 2 =
      pellPoly K (2 * n - 1 - t) ^ 2 + pellPoly K t ^ 2 := by
    by_cases hle : z.fst ≤ z.snd
    · have ht : t = z.fst := Nat.min_eq_left hle
      rw [ht, show 2 * n - 1 - z.fst = z.snd by omega, add_comm]
    · have ht : t = z.snd := Nat.min_eq_right (by omega)
      rw [ht, show 2 * n - 1 - z.snd = z.fst by omega]
  rw [hsq, hid, pellPsiPlus, psiPlus_fst, psiPlus_snd]

private def pellInitPlus (n : ℕ) (hn : 1 ≤ n) : PairsPlus (2 * n - 1) :=
  ⟨0, 2 * n - 1, by omega, odd_two_mul_sub_one hn⟩

private def pellTermPlus (n : ℕ) (hn : 1 ≤ n) : PairsPlus (2 * n - 1) := by
  classical
  exact ⟨if Even n then n else n - 1, if Even n then n - 1 else n, by split_ifs <;> omega, by
    split_ifs with hev
    · obtain ⟨k, hk⟩ := hev
      refine ⟨k - 1, ?_⟩
      omega
    · by_contra hodd
      exact hev (Nat.not_odd_iff_even.mp hodd)⟩

private theorem pell_psiPlus_cycle {n : ℕ} (hn : 2 ≤ n) :
    IsCycleWithTerminal (psiPlus (odd_two_mul_sub_one (by omega)))
      (pellInitPlus n (by omega)) (pellTermPlus n (by omega)) := by
  classical
  refine isCycleWithTerminal_of_bijective (psiPlus_bijective _) ?_ ?_
  · intro hfix
    have h0 := congrArg PairsPlus.fst hfix
    simp only [psiPlus_fst] at h0
    dsimp [pellInitPlus] at h0
    omega
  · ext
    · simp only [psiPlus_fst]; dsimp [pellTermPlus, pellInitPlus]; split_ifs <;> omega
    · simp only [psiPlus_snd]; dsimp [pellTermPlus, pellInitPlus]; split_ifs <;> omega

/-- Degenerate `n = 1` case of `thm:pellplus` (`main.tex:131, 898`):
`p_0(x).p_1(x)|_{p_2(x)} = 1` is a fixed point of `polySumSqDigits (pellPoly K 2)`. -/
theorem pellplus_one_fixedPt {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.IsFixedPt (polySumSqDigits (pellPoly K 2))
      (pellPoly K 0 * pellPoly K 2 + pellPoly K 1) := by
  have hb_pos : 0 < (pellPoly K 2).natDegree := natDegree_pellPoly_pos h2 le_rfl
  have hd : (pellPoly K 1).degree < (pellPoly K 2).degree := degree_pellPoly_lt h2 (by omega)
  change polySumSqDigits (pellPoly K 2) _ = _
  rw [pellPoly_zero, zero_mul, zero_add, polySumSqDigits_of_degree_lt hb_pos hd,
    pellPoly_one, one_pow]

/-- Theorem `thm:pellplus` (`main.tex:131, 898`): for `2 ≤ n` and `b = p_{2n}(x)`, the iterates of
`polySumSqDigits b` starting at `p_0(x).p_{2n-1}(x)|_b` form a cycle of length at least `2` with
terminal element `p_n(x).p_{n-1}(x)|_b` (`n` even) or `p_{n-1}(x).p_n(x)|_b` (`n` odd). -/
theorem thm_pellplus {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    IsCycleWithTerminal (polySumSqDigits (pellPoly K (2 * n)))
      (pellPoly K 0 * pellPoly K (2 * n) + pellPoly K (2 * n - 1))
      (if Even n then
        pellPoly K n * pellPoly K (2 * n) + pellPoly K (n - 1)
      else
        pellPoly K (n - 1) * pellPoly K (2 * n) + pellPoly K n) := by
  classical
  have hcyc := (pell_psiPlus_cycle hn).map_of_semiconj_inj
    (pellPsiPlus_injective h2 hn) (fun w ↦ (polySumSqDigits_pellPsiPlus h2 hn w).symm)
  have hN1 : 2 * n - 1 + 1 = 2 * n := by omega
  have hinit : pellPsiPlus (K := K) (pellInitPlus n (by omega)) =
      pellPoly K 0 * pellPoly K (2 * n) + pellPoly K (2 * n - 1) := by
    dsimp only [pellPsiPlus, pellInitPlus]
    rw [hN1]
  have hterm : pellPsiPlus (K := K) (pellTermPlus n (by omega)) =
      if Even n then
        pellPoly K n * pellPoly K (2 * n) + pellPoly K (n - 1)
      else
        pellPoly K (n - 1) * pellPoly K (2 * n) + pellPoly K n := by
    dsimp only [pellPsiPlus, pellTermPlus]
    rw [hN1]
    split_ifs <;> rfl
  rw [hN1, hinit, hterm] at hcyc
  exact hcyc

private noncomputable def pellPsiMinusSub {K : Type*} [Field K] {n : ℕ}
    (w : { z : PairsMinus (2 * n + 1) // z.fst < 2 * n }) : K[X] :=
  pellPoly K w.1.fst * pellPoly K (2 * n) + pellPoly K w.1.snd

private theorem pellPsiMinusSub_injective {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) : Function.Injective (pellPsiMinusSub (K := K) (n := n)) := by
  intro w₁ w₂ h
  have hn2 : 2 ≤ 2 * n := by omega
  have hb_pos : 0 < (pellPoly K (2 * n)).natDegree := natDegree_pellPoly_pos h2 hn2
  have hs₁_lt : w₁.1.snd < 2 * n := by
    have hr := w₁.1.pos_fst; have hsum := w₁.1.sum_eq
    obtain ⟨k, hk⟩ := w₁.1.odd_snd; omega
  have hs₂_lt : w₂.1.snd < 2 * n := by
    have hr := w₂.1.pos_fst; have hsum := w₂.1.sum_eq
    obtain ⟨k, hk⟩ := w₂.1.odd_snd; omega
  have hs₁_deg : (pellPoly K w₁.1.snd).degree < (pellPoly K (2 * n)).degree :=
    degree_pellPoly_lt h2 hs₁_lt
  have hs₂_deg : (pellPoly K w₂.1.snd).degree < (pellPoly K (2 * n)).degree :=
    degree_pellPoly_lt h2 hs₂_lt
  have hs₁_ne : pellPoly K w₁.1.snd ≠ 0 :=
    pellPoly_ne_zero h2 (by obtain ⟨k, hk⟩ := w₁.1.odd_snd; omega)
  have hs₂_ne : pellPoly K w₂.1.snd ≠ 0 :=
    pellPoly_ne_zero h2 (by obtain ⟨k, hk⟩ := w₂.1.odd_snd; omega)
  have hd₁ := polyDigits_add_mul (d₁ := pellPoly K w₁.1.fst) hb_pos hs₁_deg (Or.inr hs₁_ne)
  have hd₂ := polyDigits_add_mul (d₁ := pellPoly K w₂.1.fst) hb_pos hs₂_deg (Or.inr hs₂_ne)
  have hlist : polyDigits (pellPoly K (2 * n)) (pellPsiMinusSub w₁) =
      polyDigits (pellPoly K (2 * n)) (pellPsiMinusSub w₂) := congrArg _ h
  rw [pellPsiMinusSub, hd₁, pellPsiMinusSub, hd₂] at hlist
  have hs_poly : pellPoly K w₁.1.snd = pellPoly K w₂.1.snd := (List.cons.inj hlist).1
  have hs_eq : w₁.1.snd = w₂.1.snd := pellPoly_injective h2 hs_poly
  apply Subtype.ext
  ext
  · have := w₁.1.sum_eq; have := w₂.1.sum_eq; omega
  · exact hs_eq

private def pellPairsMinusSubStep {n : ℕ}
    (w : { z : PairsMinus (2 * n + 1) // z.fst < 2 * n }) :
    { z : PairsMinus (2 * n + 1) // z.fst < 2 * n } :=
  ⟨psiMinus (odd_two_mul_add_one n) w.1, by
    have hr := w.1.pos_fst
    have hsum := w.1.sum_eq
    have hw_lt := w.2
    obtain ⟨k, hk⟩ := w.1.odd_snd
    have hmin : 2 ≤ min w.1.fst w.1.snd := by omega
    rw [psiMinus_fst]
    omega⟩

private theorem polySumSqDigits_pellPsiMinusSub {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) (w : { z : PairsMinus (2 * n + 1) // z.fst < 2 * n }) :
    polySumSqDigits (pellPoly K (2 * n)) (pellPsiMinusSub w) =
      pellPsiMinusSub (pellPairsMinusSubStep w) := by
  have hn2 : 2 ≤ 2 * n := by omega
  have hb_pos : 0 < (pellPoly K (2 * n)).natDegree := natDegree_pellPoly_pos h2 hn2
  have hr_deg : (pellPoly K w.1.fst).degree < (pellPoly K (2 * n)).degree :=
    degree_pellPoly_lt h2 w.2
  have hr := w.1.pos_fst
  have hsum := w.1.sum_eq
  obtain ⟨k, hk⟩ := w.1.odd_snd
  have hs_lt : w.1.snd < 2 * n := by omega
  have hs_deg : (pellPoly K w.1.snd).degree < (pellPoly K (2 * n)).degree :=
    degree_pellPoly_lt h2 hs_lt
  rw [pellPsiMinusSub, polySumSqDigits_two_digits hb_pos hr_deg hs_deg]
  set t := min w.1.fst w.1.snd
  have hid := pell_type_II K (n := n) (i := t) (by omega) (by omega) (by omega)
  dsimp only at hid
  rw [Nat.min_eq_left (by omega), show 2 * n + 1 - 1 = 2 * n by omega] at hid
  have hsq : pellPoly K w.1.fst ^ 2 + pellPoly K w.1.snd ^ 2 =
      pellPoly K (2 * n + 1 - t) ^ 2 + pellPoly K t ^ 2 := by
    by_cases hle : w.1.fst ≤ w.1.snd
    · have ht : t = w.1.fst := Nat.min_eq_left hle
      rw [ht, show 2 * n + 1 - w.1.fst = w.1.snd by omega, add_comm]
    · have ht : t = w.1.snd := Nat.min_eq_right (by omega)
      rw [ht, show 2 * n + 1 - w.1.snd = w.1.fst by omega]
  rw [hsq, hid, pellPsiMinusSub, pellPairsMinusSubStep, psiMinus_fst, psiMinus_snd]

private def pellInitMinus (n : ℕ) (hn : 1 ≤ n) : PairsMinus (2 * n + 1) :=
  ⟨2, 2 * n - 1, by omega, by omega, odd_two_mul_sub_one hn⟩

private def pellTermMinus (n : ℕ) (hn : 1 ≤ n) : PairsMinus (2 * n + 1) := by
  classical
  exact ⟨if Even n then n else n + 1, if Even n then n + 1 else n,
    by split_ifs <;> omega, by split_ifs <;> omega, by
    split_ifs with hev
    · obtain ⟨k, hk⟩ := hev
      refine ⟨k, ?_⟩
      omega
    · by_contra hodd
      exact hev (Nat.not_odd_iff_even.mp hodd)⟩

private theorem pell_psiMinusSub_cycle {n : ℕ} (hn : 3 ≤ n) :
    let ha_lt : (pellInitMinus n (by omega)).fst < 2 * n := by dsimp [pellInitMinus]; omega
    let hz_lt : (pellTermMinus n (by omega)).fst < 2 * n := by
      classical dsimp [pellTermMinus]; split_ifs <;> omega
    IsCycleWithTerminal (pellPairsMinusSubStep (n := n))
      ⟨pellInitMinus n (by omega), ha_lt⟩ ⟨pellTermMinus n (by omega), hz_lt⟩ := by
  classical
  intro ha_lt hz_lt
  refine isCycleWithTerminal_of_bijective ?_ ?_ ?_
  · refine ⟨fun w₁ w₂ h ↦ Subtype.ext
      ((psiMinus_bijective _).injective (congrArg Subtype.val h)), fun w ↦ ?_⟩
    obtain ⟨u, hu⟩ := (psiMinus_bijective (odd_two_mul_add_one n)).surjective w.1
    have hu_lt : u.fst < 2 * n := by
      have hw_lt := w.2
      have hsum := u.sum_eq
      have h1 : (psiMinus (odd_two_mul_add_one n) u).fst = w.1.fst :=
        congrArg PairsMinus.fst hu
      simp only [psiMinus_fst] at h1
      omega
    exact ⟨⟨u, hu_lt⟩, Subtype.ext hu⟩
  · intro hfix
    have h0 := congrArg (fun x ↦ x.1.fst) hfix
    dsimp [pellPairsMinusSubStep] at h0
    simp only [psiMinus_fst] at h0
    dsimp [pellInitMinus] at h0
    omega
  · apply Subtype.ext
    ext
    · dsimp [pellPairsMinusSubStep]; simp only [psiMinus_fst]
      dsimp [pellTermMinus, pellInitMinus]; split_ifs <;> omega
    · dsimp [pellPairsMinusSubStep]; simp only [psiMinus_snd]
      dsimp [pellTermMinus, pellInitMinus]; split_ifs <;> omega

/-- Degenerate `n = 2` case of `thm:pellminus` (`main.tex:151, 910`):
`p_2(x).p_3(x)|_{p_4(x)}` is a fixed point of `polySumSqDigits (pellPoly K 4)`. -/
theorem pellminus_two_fixedPt {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.IsFixedPt (polySumSqDigits (pellPoly K 4))
      (pellPoly K 2 * pellPoly K 4 + pellPoly K 3) := by
  let w : { z : PairsMinus (2 * 2 + 1) // z.fst < 2 * 2 } :=
    ⟨pellInitMinus 2 (by omega), by dsimp [pellInitMinus]; omega⟩
  have hsc := polySumSqDigits_pellPsiMinusSub h2 (n := 2) le_rfl w
  have hfix : pellPairsMinusSubStep w = w := by
    apply Subtype.ext
    ext
    · dsimp [pellPairsMinusSubStep]; simp only [psiMinus_fst]; dsimp [w, pellInitMinus]; omega
    · dsimp [pellPairsMinusSubStep]; simp only [psiMinus_snd]; dsimp [w, pellInitMinus]; omega
  rw [hfix] at hsc
  exact hsc

/-- Theorem `thm:pellminus` (`main.tex:151, 910`): for `3 ≤ n` and `b = p_{2n}(x)`, the iterates of
`polySumSqDigits b` starting at `p_2(x).p_{2n-1}(x)|_b` form a cycle of length at least `2` with
terminal element `p_n(x).p_{n+1}(x)|_b` (`n` even) or `p_{n+1}(x).p_n(x)|_b` (`n` odd). -/
theorem thm_pellminus {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 3 ≤ n) :
    IsCycleWithTerminal (polySumSqDigits (pellPoly K (2 * n)))
      (pellPoly K 2 * pellPoly K (2 * n) + pellPoly K (2 * n - 1))
      (if Even n then
        pellPoly K n * pellPoly K (2 * n) + pellPoly K (n + 1)
      else
        pellPoly K (n + 1) * pellPoly K (2 * n) + pellPoly K n) := by
  classical
  have hcyc := (pell_psiMinusSub_cycle hn).map_of_semiconj_inj
    (pellPsiMinusSub_injective h2 (show 2 ≤ n by omega))
    (fun w ↦ (polySumSqDigits_pellPsiMinusSub h2 (show 2 ≤ n by omega) w).symm)
  have hinit : pellPsiMinusSub (K := K)
      ⟨pellInitMinus n (by omega), by dsimp [pellInitMinus]; omega⟩ =
      pellPoly K 2 * pellPoly K (2 * n) + pellPoly K (2 * n - 1) := rfl
  have hterm : pellPsiMinusSub (K := K)
      ⟨pellTermMinus n (by omega), by dsimp [pellTermMinus]; split_ifs <;> omega⟩ =
      if Even n then
        pellPoly K n * pellPoly K (2 * n) + pellPoly K (n + 1)
      else
        pellPoly K (n + 1) * pellPoly K (2 * n) + pellPoly K n := by
    dsimp only [pellPsiMinusSub, pellTermMinus]
    split_ifs <;> rfl
  rw [hinit, hterm] at hcyc
  exact hcyc

/-! ### Arithmetic Pell cycles of Type I and Type II (`thm:arithpellplus`, `thm:arithpellminus`) -/

private noncomputable def pellPsiPlusArith {K : Type*} [Field K] {N : ℕ} (k : K[X])
    (z : PairsPlusArith N) : K[X] :=
  (pellPoly K z.fst + pellPoly K z.fstSucc * k) *
      (pellPoly K (N + 1) + pellPoly K (N + 2) * k) +
    (pellPoly K z.snd + pellPoly K z.sndSucc * k)

private theorem pellPlusDigit_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (k : K[X]) {s : ℕ} (hs : 1 ≤ s) :
    pellPoly K s + pellPoly K (s + 1) * k ≠ 0 := by
  classical
  by_cases hk : k = 0
  · subst hk; simpa using pellPoly_ne_zero h2 hs
  · have hs_eq : s = (s - 1) + 1 := by omega
    have hdeg_s : (pellPoly K s).degree = ((s - 1 : ℕ) : WithBot ℕ) := by
      conv_lhs => rw [hs_eq]
      rw [degree_pellPoly_succ h2 (s - 1)]
    have hdeg_k : k.degree = (k.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hk
    have hdeg_s1 : (pellPoly K (s + 1) * k).degree = ((s + k.natDegree : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_mul, degree_pellPoly_succ h2 s, hdeg_k]
      exact_mod_cast (show s + k.natDegree = s + k.natDegree by rfl)
    have hlt : (pellPoly K s).degree < (pellPoly K (s + 1) * k).degree := by
      rw [hdeg_s, hdeg_s1]
      exact_mod_cast (show s - 1 < s + k.natDegree by omega)
    have hdeg : (pellPoly K s + pellPoly K (s + 1) * k).degree =
        ((s + k.natDegree : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_add_eq_right_of_degree_lt hlt, hdeg_s1]
    refine Polynomial.degree_ne_bot.mp ?_
    rw [hdeg]
    exact WithBot.coe_ne_bot

private theorem pellPlusDigit_deg_of_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {k : K[X]} (hk : k ≠ 0) {s : ℕ} (hs : 1 ≤ s) :
    (pellPoly K s + pellPoly K (s + 1) * k).degree = ((s + k.natDegree : ℕ) : WithBot ℕ) := by
  have hs_eq : s = (s - 1) + 1 := by omega
  have hdeg_s : (pellPoly K s).degree = ((s - 1 : ℕ) : WithBot ℕ) := by
    conv_lhs => rw [hs_eq]
    rw [degree_pellPoly_succ h2 (s - 1)]
  have hdeg_k : k.degree = (k.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hk
  have hdeg_s1 : (pellPoly K (s + 1) * k).degree = ((s + k.natDegree : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_mul, degree_pellPoly_succ h2 s, hdeg_k]
    exact_mod_cast (show s + k.natDegree = s + k.natDegree by rfl)
  have hlt : (pellPoly K s).degree < (pellPoly K (s + 1) * k).degree := by
    rw [hdeg_s, hdeg_s1]
    exact_mod_cast (show s - 1 < s + k.natDegree by omega)
  rw [Polynomial.degree_add_eq_right_of_degree_lt hlt, hdeg_s1]

private theorem pellPsiPlusArith_injective {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) (k : K[X]) :
    Function.Injective (pellPsiPlusArith (K := K) (N := 2 * n - 1) k) := by
  classical
  intro z₁ z₂ h
  obtain ⟨hb_pos, hdigit⟩ := arithPlusBase_deg h2 (show 1 ≤ n by omega) k
  have hs₁_pos : 1 ≤ z₁.snd := by obtain ⟨a, ha⟩ := z₁.odd_snd; omega
  have hs₂_pos : 1 ≤ z₂.snd := by obtain ⟨a, ha⟩ := z₂.odd_snd; omega
  have hd₁_deg : (pellPoly K z₁.snd + pellPoly K z₁.sndSucc * k).degree <
      (pellPoly K (2 * n - 1 + 1) + pellPoly K (2 * n - 1 + 2) * k).degree := by
    rw [z₁.sndSucc_eq]; exact hdigit z₁.snd (by have := z₁.sum_eq; omega)
  have hd₂_deg : (pellPoly K z₂.snd + pellPoly K z₂.sndSucc * k).degree <
      (pellPoly K (2 * n - 1 + 1) + pellPoly K (2 * n - 1 + 2) * k).degree := by
    rw [z₂.sndSucc_eq]; exact hdigit z₂.snd (by have := z₂.sum_eq; omega)
  have hne₁' : pellPoly K z₁.snd + pellPoly K z₁.sndSucc * k ≠ 0 := by
    rw [z₁.sndSucc_eq]; exact pellPlusDigit_ne_zero h2 k hs₁_pos
  have hne₂' : pellPoly K z₂.snd + pellPoly K z₂.sndSucc * k ≠ 0 := by
    rw [z₂.sndSucc_eq]; exact pellPlusDigit_ne_zero h2 k hs₂_pos
  have hd₁ := polyDigits_add_mul (d₁ := pellPoly K z₁.fst + pellPoly K z₁.fstSucc * k)
    hb_pos hd₁_deg (Or.inr hne₁')
  have hd₂ := polyDigits_add_mul (d₁ := pellPoly K z₂.fst + pellPoly K z₂.fstSucc * k)
    hb_pos hd₂_deg (Or.inr hne₂')
  have hlist : polyDigits (pellPoly K (2 * n - 1 + 1) + pellPoly K (2 * n - 1 + 2) * k)
      (pellPsiPlusArith k z₁) =
      polyDigits (pellPoly K (2 * n - 1 + 1) + pellPoly K (2 * n - 1 + 2) * k)
        (pellPsiPlusArith k z₂) := congrArg _ h
  rw [pellPsiPlusArith, hd₁, pellPsiPlusArith, hd₂] at hlist
  have hpoly_eq : pellPoly K z₁.snd + pellPoly K (z₁.snd + 1) * k =
      pellPoly K z₂.snd + pellPoly K (z₂.snd + 1) * k := by
    rw [← z₁.sndSucc_eq, ← z₂.sndSucc_eq]
    exact (List.cons.inj hlist).1
  have hs_eq : z₁.snd = z₂.snd := by
    by_cases hk : k = 0
    · subst hk
      simp only [mul_zero, add_zero] at hpoly_eq
      exact pellPoly_injective h2 hpoly_eq
    · have hdeg_eq := congrArg Polynomial.degree hpoly_eq
      rw [pellPlusDigit_deg_of_ne_zero h2 hk hs₁_pos,
        pellPlusDigit_deg_of_ne_zero h2 hk hs₂_pos] at hdeg_eq
      have hsub : z₁.snd + k.natDegree = z₂.snd + k.natDegree := WithBot.coe_inj.mp hdeg_eq
      omega
  have hr_eq : z₁.fst = z₂.fst := by
    have := z₁.sum_eq; have := z₂.sum_eq; omega
  ext
  · exact hr_eq
  · rw [z₁.fstSucc_eq, z₂.fstSucc_eq, hr_eq]
  · exact hs_eq
  · rw [z₁.sndSucc_eq, z₂.sndSucc_eq, hs_eq]

private theorem polySumSqDigits_pellPsiPlusArith {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (hn : 2 ≤ n) (k : K[X]) (z : PairsPlusArith (2 * n - 1)) :
    polySumSqDigits (pellPoly K (2 * n - 1 + 1) + pellPoly K (2 * n - 1 + 2) * k)
        (pellPsiPlusArith k z) =
      pellPsiPlusArith k (psiPlusArith (odd_two_mul_sub_one (by omega)) z) := by
  obtain ⟨hb_pos, hdigit⟩ := arithPlusBase_deg h2 (show 1 ≤ n by omega) k
  have hsum := z.sum_eq
  have hd₁_deg : (pellPoly K z.fst + pellPoly K z.fstSucc * k).degree <
      (pellPoly K (2 * n - 1 + 1) + pellPoly K (2 * n - 1 + 2) * k).degree := by
    rw [z.fstSucc_eq]; exact hdigit z.fst (by omega)
  have hd₀_deg : (pellPoly K z.snd + pellPoly K z.sndSucc * k).degree <
      (pellPoly K (2 * n - 1 + 1) + pellPoly K (2 * n - 1 + 2) * k).degree := by
    rw [z.sndSucc_eq]; exact hdigit z.snd (by omega)
  rw [pellPsiPlusArith, polySumSqDigits_two_digits hb_pos hd₁_deg hd₀_deg]
  set t := min z.fst z.snd
  have hid := pellfibcycle_i_eq K (n := n) (i := t) (by omega) (by omega) k
  dsimp only at hid
  have hsq : (pellPoly K z.fst + pellPoly K z.fstSucc * k) ^ 2 +
      (pellPoly K z.snd + pellPoly K z.sndSucc * k) ^ 2 =
      (pellPoly K (2 * n - 1 - t) + pellPoly K (2 * n - 1 - t + 1) * k) ^ 2 +
        (pellPoly K t + pellPoly K (t + 1) * k) ^ 2 := by
    rw [z.fstSucc_eq, z.sndSucc_eq]
    by_cases hle : z.fst ≤ z.snd
    · have ht : t = z.fst := Nat.min_eq_left hle
      rw [ht, show 2 * n - 1 - z.fst = z.snd by omega, add_comm]
    · have ht : t = z.snd := Nat.min_eq_right (by omega)
      rw [ht, show 2 * n - 1 - z.snd = z.fst by omega]
  rw [hsq, hid, pellPsiPlusArith, psiPlusArith_fst, psiPlusArith_fstSucc,
    psiPlusArith_snd, psiPlusArith_sndSucc]

private def pellInitPlusArith (n : ℕ) (hn : 1 ≤ n) : PairsPlusArith (2 * n - 1) :=
  ⟨0, 1, 2 * n - 1, 2 * n, rfl, by omega, by omega, odd_two_mul_sub_one hn⟩

private def pellTermPlusArith (n : ℕ) (hn : 1 ≤ n) : PairsPlusArith (2 * n - 1) := by
  classical
  exact ⟨if Even n then n else n - 1, if Even n then n + 1 else n,
    if Even n then n - 1 else n, if Even n then n else n + 1,
    by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega, by
    split_ifs with hev
    · obtain ⟨k, hk⟩ := hev
      refine ⟨k - 1, ?_⟩
      omega
    · by_contra hodd
      exact hev (Nat.not_odd_iff_even.mp hodd)⟩

private theorem pell_psiPlusArith_cycle {n : ℕ} (hn : 2 ≤ n) :
    IsCycleWithTerminal (psiPlusArith (odd_two_mul_sub_one (by omega)))
      (pellInitPlusArith n (by omega)) (pellTermPlusArith n (by omega)) := by
  classical
  refine isCycleWithTerminal_of_bijective (psiPlusArith_bijective _) ?_ ?_
  · intro hfix
    have h0 := congrArg PairsPlusArith.fst hfix
    simp only [psiPlusArith_fst] at h0
    dsimp [pellInitPlusArith] at h0
    omega
  · ext
    · simp only [psiPlusArith_fst]; dsimp [pellTermPlusArith, pellInitPlusArith]
      split_ifs <;> omega
    · simp only [psiPlusArith_fstSucc]; dsimp [pellTermPlusArith, pellInitPlusArith]
      split_ifs <;> omega
    · simp only [psiPlusArith_snd]; dsimp [pellTermPlusArith, pellInitPlusArith]
      split_ifs <;> omega
    · simp only [psiPlusArith_sndSucc]; dsimp [pellTermPlusArith, pellInitPlusArith]
      split_ifs <;> omega

/-- Degenerate `n = 1` case of `thm:arithpellplus` (`main.tex:135, 972`): for any `k : K[X]`,
`(p_0(x) + p_1(x) k).(p_1(x) + p_2(x) k)|_b` is a fixed point of `polySumSqDigits b`, where
`b = p_2(x) + p_3(x) k`. -/
theorem arithpellplus_one_fixedPt {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k : K[X]) :
    let b := pellPoly K 2 + pellPoly K 3 * k
    Function.IsFixedPt (polySumSqDigits b)
      ((pellPoly K 0 + pellPoly K 1 * k) * b + (pellPoly K 1 + pellPoly K 2 * k)) := by
  intro b
  change polySumSqDigits b _ = _
  obtain ⟨hb_pos, hdigit⟩ := arithPlusBase_deg h2 le_rfl k
  have hd₀ : (pellPoly K 0 + pellPoly K 1 * k).degree < b.degree := hdigit 0 (by omega)
  have hd₁ : (pellPoly K 1 + pellPoly K 2 * k).degree < b.degree := hdigit 1 (by omega)
  rw [polySumSqDigits_two_digits hb_pos hd₀ hd₁, add_comm,
    ← polySumSqDigits_two_digits hb_pos hd₁ hd₀]
  have h := pellfibcycle_i h2 (n := 1) (i := 0) le_rfl le_rfl k
  dsimp only at h
  simpa [b] using h

/-- Theorem `thm:arithpellplus` (`main.tex:135, 972`): for `N = 2n - 1` (`2 ≤ n`), any `k : K[X]`,
and `b = p_{N+1}(x) + p_{N+2}(x) k`, the iterates of `polySumSqDigits b` starting at
`(p_0(x) + p_1(x) k).(p_N(x) + p_{N+1}(x) k)|_b` form a cycle of length at least `2` with terminal
element `(p_n(x) + p_{n+1}(x) k).(p_{n-1}(x) + p_n(x) k)|_b` (`n` even) or
`(p_{n-1}(x) + p_n(x) k).(p_n(x) + p_{n+1}(x) k)|_b` (`n` odd). -/
theorem thm_arithpellplus {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 2 ≤ n)
    (k : K[X]) :
    let N := 2 * n - 1
    let b := pellPoly K (N + 1) + pellPoly K (N + 2) * k
    IsCycleWithTerminal (polySumSqDigits b)
      ((pellPoly K 0 + pellPoly K 1 * k) * b + (pellPoly K N + pellPoly K (N + 1) * k))
      (if Even n then
        (pellPoly K n + pellPoly K (n + 1) * k) * b + (pellPoly K (n - 1) + pellPoly K n * k)
      else
        (pellPoly K (n - 1) + pellPoly K n * k) * b + (pellPoly K n + pellPoly K (n + 1) * k)) := by
  classical
  have hcyc := (pell_psiPlusArith_cycle hn).map_of_semiconj_inj
    (pellPsiPlusArith_injective h2 hn k)
    (fun w ↦ (polySumSqDigits_pellPsiPlusArith h2 hn k w).symm)
  have hN1 : 2 * n - 1 + 1 = 2 * n := by omega
  have hinit : pellPsiPlusArith (K := K) k (pellInitPlusArith n (by omega)) =
      (pellPoly K 0 + pellPoly K 1 * k) *
        (pellPoly K (2 * n - 1 + 1) + pellPoly K (2 * n - 1 + 2) * k) +
      (pellPoly K (2 * n - 1) + pellPoly K (2 * n - 1 + 1) * k) := by
    dsimp only [pellPsiPlusArith, pellInitPlusArith]
    rw [hN1]
  have hterm : pellPsiPlusArith (K := K) k (pellTermPlusArith n (by omega)) =
      if Even n then
        (pellPoly K n + pellPoly K (n + 1) * k) *
          (pellPoly K (2 * n - 1 + 1) + pellPoly K (2 * n - 1 + 2) * k) +
        (pellPoly K (n - 1) + pellPoly K n * k)
      else
        (pellPoly K (n - 1) + pellPoly K n * k) *
          (pellPoly K (2 * n - 1 + 1) + pellPoly K (2 * n - 1 + 2) * k) +
        (pellPoly K n + pellPoly K (n + 1) * k) := by
    dsimp only [pellPsiPlusArith, pellTermPlusArith]
    split_ifs <;> rfl
  rw [hinit, hterm] at hcyc
  exact hcyc

private theorem pellPairsMinusArith_bounds {n : ℕ} (z : PairsMinusArith (2 * n + 1)) :
    2 ≤ z.fst ∧ 1 ≤ z.snd ∧ z.snd ≤ 2 * n - 1 := by
  have hr := z.pos_fst
  have hsum := z.sum_eq
  obtain ⟨k, hk⟩ := z.odd_snd
  omega

private noncomputable def pellPsiMinusArithSub {K : Type*} [Field K] {n : ℕ} (k : K[X])
    (w : { z : PairsMinusArith (2 * n + 1) // z.fst < 2 * n }) : K[X] :=
  (pellPoly K w.1.fst + pellPoly K w.1.fstPred * k) *
      (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k) +
    (pellPoly K w.1.snd + pellPoly K w.1.sndPred * k)

private def pellPairsMinusArithSubStep {n : ℕ}
    (w : { z : PairsMinusArith (2 * n + 1) // z.fst < 2 * n }) :
    { z : PairsMinusArith (2 * n + 1) // z.fst < 2 * n } :=
  ⟨psiMinusArith (odd_two_mul_add_one n) w.1, by
    have hr := w.1.pos_fst
    have hsum := w.1.sum_eq
    have hw_lt := w.2
    obtain ⟨k, hk⟩ := w.1.odd_snd
    have hmin : 2 ≤ min w.1.fst w.1.snd := by omega
    rw [psiMinusArith_fst]
    omega⟩

private theorem pellPsiMinusArithSub_injective {K : Type*} [Field K] {n : ℕ} (k : K[X])
    (hb_pos : 0 < (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k).natDegree)
    (hdigit : ∀ r ≤ 2 * n + 1 - 2,
      (pellPoly K r + pellPoly K (r - 1) * k).degree <
        (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k).degree)
    (hd₀_ne : ∀ r, 1 ≤ r → r ≤ 2 * n + 1 - 2 → Odd r →
      pellPoly K r + pellPoly K (r - 1) * k ≠ 0)
    (hd₀_inj : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ 2 * n + 1 - 2 → 1 ≤ r₂ → r₂ ≤ 2 * n + 1 - 2 →
      Odd r₁ → Odd r₂ →
      pellPoly K r₁ + pellPoly K (r₁ - 1) * k = pellPoly K r₂ + pellPoly K (r₂ - 1) * k →
      r₁ = r₂) :
    Function.Injective (pellPsiMinusArithSub (K := K) (n := n) k) := by
  intro w₁ w₂ h
  obtain ⟨_, hs1_ge, hs1_le⟩ := pellPairsMinusArith_bounds w₁.1
  obtain ⟨_, hs2_ge, hs2_le⟩ := pellPairsMinusArith_bounds w₂.1
  have hs1_pred : w₁.1.sndPred = w₁.1.snd - 1 := by have := w₁.1.snd_eq; omega
  have hs2_pred : w₂.1.sndPred = w₂.1.snd - 1 := by have := w₂.1.snd_eq; omega
  have hd₁_deg : (pellPoly K w₁.1.snd + pellPoly K w₁.1.sndPred * k).degree <
      (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k).degree := by
    rw [hs1_pred]; exact hdigit w₁.1.snd (by omega)
  have hd₂_deg : (pellPoly K w₂.1.snd + pellPoly K w₂.1.sndPred * k).degree <
      (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k).degree := by
    rw [hs2_pred]; exact hdigit w₂.1.snd (by omega)
  have hne₁ : pellPoly K w₁.1.snd + pellPoly K w₁.1.sndPred * k ≠ 0 := by
    rw [hs1_pred]; exact hd₀_ne w₁.1.snd hs1_ge hs1_le w₁.1.odd_snd
  have hne₂ : pellPoly K w₂.1.snd + pellPoly K w₂.1.sndPred * k ≠ 0 := by
    rw [hs2_pred]; exact hd₀_ne w₂.1.snd hs2_ge hs2_le w₂.1.odd_snd
  have hd₁ := polyDigits_add_mul
    (d₁ := pellPoly K w₁.1.fst + pellPoly K w₁.1.fstPred * k) hb_pos hd₁_deg (Or.inr hne₁)
  have hd₂ := polyDigits_add_mul
    (d₁ := pellPoly K w₂.1.fst + pellPoly K w₂.1.fstPred * k) hb_pos hd₂_deg (Or.inr hne₂)
  have hlist : polyDigits (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k)
      (pellPsiMinusArithSub k w₁) =
      polyDigits (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k)
        (pellPsiMinusArithSub k w₂) := congrArg _ h
  rw [pellPsiMinusArithSub, hd₁, pellPsiMinusArithSub, hd₂] at hlist
  have hpoly_eq : pellPoly K w₁.1.snd + pellPoly K (w₁.1.snd - 1) * k =
      pellPoly K w₂.1.snd + pellPoly K (w₂.1.snd - 1) * k := by
    rw [← hs1_pred, ← hs2_pred]
    exact (List.cons.inj hlist).1
  have hs_eq : w₁.1.snd = w₂.1.snd :=
    hd₀_inj w₁.1.snd w₂.1.snd hs1_ge hs1_le hs2_ge hs2_le w₁.1.odd_snd w₂.1.odd_snd hpoly_eq
  have hr_eq : w₁.1.fst = w₂.1.fst := by
    have := w₁.1.sum_eq; have := w₂.1.sum_eq; omega
  apply Subtype.ext
  ext
  · exact hr_eq
  · have := w₁.1.fst_eq; have := w₂.1.fst_eq; omega
  · exact hs_eq
  · have := w₁.1.snd_eq; have := w₂.1.snd_eq; omega

private theorem polySumSqDigits_pellPsiMinusArithSub {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    (k : K[X])
    (hb_pos : 0 < (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k).natDegree)
    (hdigit : ∀ r ≤ 2 * n + 1 - 2,
      (pellPoly K r + pellPoly K (r - 1) * k).degree <
        (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k).degree)
    (w : { z : PairsMinusArith (2 * n + 1) // z.fst < 2 * n }) :
    polySumSqDigits (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k)
        (pellPsiMinusArithSub k w) =
      pellPsiMinusArithSub k (pellPairsMinusArithSubStep w) := by
  have hb := pellPairsMinusArith_bounds w.1
  have hsum := w.1.sum_eq
  have hw_lt := w.2
  have hf_pred : w.1.fstPred = w.1.fst - 1 := by have := w.1.fst_eq; omega
  have hs_pred : w.1.sndPred = w.1.snd - 1 := by have := w.1.snd_eq; omega
  have hd₁_deg : (pellPoly K w.1.fst + pellPoly K w.1.fstPred * k).degree <
      (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k).degree := by
    rw [hf_pred]; exact hdigit w.1.fst (by omega)
  have hd₀_deg : (pellPoly K w.1.snd + pellPoly K w.1.sndPred * k).degree <
      (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k).degree := by
    rw [hs_pred]; exact hdigit w.1.snd (by omega)
  rw [pellPsiMinusArithSub, polySumSqDigits_two_digits hb_pos hd₁_deg hd₀_deg]
  set t := min w.1.fst w.1.snd
  have hid := pellfibcycle_ii_eq K hn (i := t) (by omega) (by omega) k
  dsimp only at hid
  have hsq : (pellPoly K w.1.fst + pellPoly K w.1.fstPred * k) ^ 2 +
      (pellPoly K w.1.snd + pellPoly K w.1.sndPred * k) ^ 2 =
      (pellPoly K (2 * n + 1 - t) + pellPoly K (2 * n + 1 - t - 1) * k) ^ 2 +
        (pellPoly K t + pellPoly K (t - 1) * k) ^ 2 := by
    rw [hf_pred, hs_pred]
    by_cases hle : w.1.fst ≤ w.1.snd
    · have ht : t = w.1.fst := Nat.min_eq_left hle
      rw [ht, show 2 * n + 1 - w.1.fst = w.1.snd by omega, add_comm]
    · have ht : t = w.1.snd := Nat.min_eq_right (by omega)
      rw [ht, show 2 * n + 1 - w.1.snd = w.1.fst by omega]
  rw [hsq, hid, pellPsiMinusArithSub, pellPairsMinusArithSubStep, psiMinusArith_fst,
    psiMinusArith_fstPred, psiMinusArith_snd, psiMinusArith_sndPred]

private def pellInitMinusArith (n : ℕ) (hn : 1 ≤ n) : PairsMinusArith (2 * n + 1) :=
  ⟨2, 1, 2 * n - 1, 2 * n - 2, by omega, rfl, by omega, by omega, odd_two_mul_sub_one hn⟩

private def pellTermMinusArith (n : ℕ) (hn : 1 ≤ n) : PairsMinusArith (2 * n + 1) := by
  classical
  exact ⟨if Even n then n else n + 1, if Even n then n - 1 else n,
    if Even n then n + 1 else n, if Even n then n else n - 1,
    by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
    by split_ifs <;> omega, by
    split_ifs with hev
    · obtain ⟨k, hk⟩ := hev
      refine ⟨k, ?_⟩
      omega
    · by_contra hodd
      exact hev (Nat.not_odd_iff_even.mp hodd)⟩

private theorem pell_psiMinusArithSub_cycle {n : ℕ} (hn : 3 ≤ n) :
    let ha_lt : (pellInitMinusArith n (by omega)).fst < 2 * n := by
      dsimp [pellInitMinusArith]; omega
    let hz_lt : (pellTermMinusArith n (by omega)).fst < 2 * n := by
      classical dsimp [pellTermMinusArith]; split_ifs <;> omega
    IsCycleWithTerminal (pellPairsMinusArithSubStep (n := n))
      ⟨pellInitMinusArith n (by omega), ha_lt⟩ ⟨pellTermMinusArith n (by omega), hz_lt⟩ := by
  classical
  intro ha_lt hz_lt
  refine isCycleWithTerminal_of_bijective ?_ ?_ ?_
  · refine ⟨fun w₁ w₂ h ↦ Subtype.ext
      ((psiMinusArith_bijective _).injective (congrArg Subtype.val h)), fun w ↦ ?_⟩
    obtain ⟨u, hu⟩ := (psiMinusArith_bijective (odd_two_mul_add_one n)).surjective w.1
    have hu_lt : u.fst < 2 * n := by
      have hw_lt := w.2
      have hsum := u.sum_eq
      have h1 : (psiMinusArith (odd_two_mul_add_one n) u).fst = w.1.fst :=
        congrArg PairsMinusArith.fst hu
      simp only [psiMinusArith_fst] at h1
      omega
    exact ⟨⟨u, hu_lt⟩, Subtype.ext hu⟩
  · intro hfix
    have h0 := congrArg (fun x ↦ x.1.fst) hfix
    dsimp [pellPairsMinusArithSubStep] at h0
    simp only [psiMinusArith_fst] at h0
    dsimp [pellInitMinusArith] at h0
    omega
  · apply Subtype.ext
    ext
    · dsimp [pellPairsMinusArithSubStep]; simp only [psiMinusArith_fst]
      dsimp [pellTermMinusArith, pellInitMinusArith]; split_ifs <;> omega
    · dsimp [pellPairsMinusArithSubStep]; simp only [psiMinusArith_fstPred]
      dsimp [pellTermMinusArith, pellInitMinusArith]; split_ifs <;> omega
    · dsimp [pellPairsMinusArithSubStep]; simp only [psiMinusArith_snd]
      dsimp [pellTermMinusArith, pellInitMinusArith]; split_ifs <;> omega
    · dsimp [pellPairsMinusArithSubStep]; simp only [psiMinusArith_sndPred]
      dsimp [pellTermMinusArith, pellInitMinusArith]; split_ifs <;> omega

/-- Degenerate `n = 2` case of `thm:arithpellminus` (`main.tex:155, 1012`) for general `k : K[X]`
under non-cancelling digit-degree bounds. -/
theorem arithpellminus_two_fixedPt_poly {K : Type*} [Field K] (k : K[X])
    (hb_pos : 0 < (pellPoly K 4 + pellPoly K 3 * k).natDegree)
    (hdigit : ∀ r ≤ 3,
      (pellPoly K r + pellPoly K (r - 1) * k).degree <
        (pellPoly K 4 + pellPoly K 3 * k).degree) :
    let b := pellPoly K 4 + pellPoly K 3 * k
    Function.IsFixedPt (polySumSqDigits b)
      ((pellPoly K 2 + pellPoly K 1 * k) * b + (pellPoly K 3 + pellPoly K 2 * k)) := by
  let w : { z : PairsMinusArith (2 * 2 + 1) // z.fst < 2 * 2 } :=
    ⟨pellInitMinusArith 2 (by omega), by dsimp [pellInitMinusArith]; omega⟩
  have hsc := polySumSqDigits_pellPsiMinusArithSub (n := 2) (by omega) k hb_pos hdigit w
  have hfix : pellPairsMinusArithSubStep w = w := by
    apply Subtype.ext
    ext
    · dsimp [pellPairsMinusArithSubStep]; simp only [psiMinusArith_fst]
      dsimp [w, pellInitMinusArith]; omega
    · dsimp [pellPairsMinusArithSubStep]; simp only [psiMinusArith_fstPred]
      dsimp [w, pellInitMinusArith]; omega
    · dsimp [pellPairsMinusArithSubStep]; simp only [psiMinusArith_snd]
      dsimp [w, pellInitMinusArith]; omega
    · dsimp [pellPairsMinusArithSubStep]; simp only [psiMinusArith_sndPred]
      dsimp [w, pellInitMinusArith]; omega
  rw [hfix] at hsc
  exact hsc

/-- Degenerate `n = 2` scalar `k : ℕ` case of `thm:arithpellminus` (`main.tex:155, 1012`). -/
theorem arithpellminus_two_fixedPt {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k : ℕ) :
    let b := pellPoly K 4 + pellPoly K 3 * (k : K[X])
    Function.IsFixedPt (polySumSqDigits b)
      ((pellPoly K 2 + pellPoly K 1 * (k : K[X])) * b +
        (pellPoly K 3 + pellPoly K 2 * (k : K[X]))) := by
  obtain ⟨hb_pos, hdigit⟩ := arithMinusBase_nat_deg h2 (n := 2) (by omega) k
  exact arithpellminus_two_fixedPt_poly (k : K[X]) hb_pos hdigit

/-- Theorem `thm:arithpellminus` (`main.tex:155, 1012`) for general `k : K[X]` under non-cancelling
digit-degree bounds (`N = 2n + 1`, `3 ≤ n`, `b = p_{N-1}(x) + p_{N-2}(x) k`). -/
theorem thm_arithpellminus_poly {K : Type*} [Field K] {n : ℕ} (hn : 3 ≤ n) (k : K[X])
    (hb_pos : 0 < (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k).natDegree)
    (hdigit : ∀ r ≤ 2 * n + 1 - 2,
      (pellPoly K r + pellPoly K (r - 1) * k).degree <
        (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k).degree)
    (hd₀_ne : ∀ r, 1 ≤ r → r ≤ 2 * n + 1 - 2 → Odd r →
      pellPoly K r + pellPoly K (r - 1) * k ≠ 0)
    (hd₀_inj : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ 2 * n + 1 - 2 → 1 ≤ r₂ → r₂ ≤ 2 * n + 1 - 2 →
      Odd r₁ → Odd r₂ →
      pellPoly K r₁ + pellPoly K (r₁ - 1) * k = pellPoly K r₂ + pellPoly K (r₂ - 1) * k →
      r₁ = r₂) :
    let N := 2 * n + 1
    let b := pellPoly K (N - 1) + pellPoly K (N - 2) * k
    IsCycleWithTerminal (polySumSqDigits b)
      ((pellPoly K 2 + pellPoly K 1 * k) * b + (pellPoly K (N - 2) + pellPoly K (N - 3) * k))
      (if Even n then
        (pellPoly K n + pellPoly K (n - 1) * k) * b + (pellPoly K (n + 1) + pellPoly K n * k)
      else
        (pellPoly K (n + 1) + pellPoly K n * k) * b + (pellPoly K n + pellPoly K (n - 1) * k)) := by
  classical
  have hcyc := (pell_psiMinusArithSub_cycle hn).map_of_semiconj_inj
    (pellPsiMinusArithSub_injective k hb_pos hdigit hd₀_ne hd₀_inj)
    (fun w ↦ (polySumSqDigits_pellPsiMinusArithSub (show 1 ≤ n by omega) k hb_pos hdigit w).symm)
  have hinit : pellPsiMinusArithSub (K := K) k
      ⟨pellInitMinusArith n (by omega), by dsimp [pellInitMinusArith]; omega⟩ =
      (pellPoly K 2 + pellPoly K 1 * k) *
        (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k) +
      (pellPoly K (2 * n + 1 - 2) + pellPoly K (2 * n + 1 - 3) * k) := rfl
  have hterm : pellPsiMinusArithSub (K := K) k
      ⟨pellTermMinusArith n (by omega), by dsimp [pellTermMinusArith]; split_ifs <;> omega⟩ =
      if Even n then
        (pellPoly K n + pellPoly K (n - 1) * k) *
          (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k) +
        (pellPoly K (n + 1) + pellPoly K n * k)
      else
        (pellPoly K (n + 1) + pellPoly K n * k) *
          (pellPoly K (2 * n + 1 - 1) + pellPoly K (2 * n + 1 - 2) * k) +
        (pellPoly K n + pellPoly K (n - 1) * k) := by
    dsimp only [pellPsiMinusArithSub, pellTermMinusArith]
    split_ifs <;> rfl
  rw [hinit, hterm] at hcyc
  exact hcyc

private theorem arithMinusDigit_nat_ne_and_deg {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k : ℕ)
    {r : ℕ} (hr : 1 ≤ r) :
    pellPoly K r + pellPoly K (r - 1) * (k : K[X]) ≠ 0 ∧
      (pellPoly K r + pellPoly K (r - 1) * (k : K[X])).degree = ((r - 1 : ℕ) : WithBot ℕ) := by
  rcases eq_or_ne r 1 with rfl | hr1
  · simp
  · have hr2 : 2 ≤ r := by omega
    have hr_eq : r = (r - 1) + 1 := by omega
    have hr1_eq : r - 1 = (r - 2) + 1 := by omega
    have hdeg_r : (pellPoly K r).degree = ((r - 1 : ℕ) : WithBot ℕ) := by
      conv_lhs => rw [hr_eq]
      rw [degree_pellPoly_succ h2 (r - 1)]
    have hlt : (pellPoly K (r - 1) * (k : K[X])).degree < (pellPoly K r).degree := by
      rw [Polynomial.degree_mul, show (k : K[X]) = C (k : K) by simp]
      conv_lhs =>
        arg 1
        rw [hr1_eq]
      rw [degree_pellPoly_succ h2 (r - 2), hdeg_r]
      have hle : ((r - 2 : ℕ) : WithBot ℕ) + (C (k : K)).degree ≤
          ((r - 2 : ℕ) : WithBot ℕ) + 0 := add_le_add_right Polynomial.degree_C_le _
      rw [add_zero] at hle
      exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (show r - 2 < r - 1 by omega))
    have hdeg : (pellPoly K r + pellPoly K (r - 1) * (k : K[X])).degree =
        ((r - 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, hdeg_r]
    refine ⟨Polynomial.degree_ne_bot.mp ?_, hdeg⟩
    rw [hdeg]
    exact WithBot.coe_ne_bot

/-- Theorem `thm:arithpellminus` (`main.tex:155, 1012`) for scalar `k : ℕ`: for `N = 2n + 1`
(`3 ≤ n`) and `b = p_{N-1}(x) + p_{N-2}(x) k`, the iterates of `polySumSqDigits b` starting at
`(p_2(x) + p_1(x) k).(p_{N-2}(x) + p_{N-3}(x) k)|_b` form a cycle of length at least `2` with
terminal element `(p_n(x) + p_{n-1}(x) k).(p_{n+1}(x) + p_n(x) k)|_b` (`n` even) or
`(p_{n+1}(x) + p_n(x) k).(p_n(x) + p_{n-1}(x) k)|_b` (`n` odd). -/
theorem thm_arithpellminus {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 3 ≤ n)
    (k : ℕ) :
    let N := 2 * n + 1
    let b := pellPoly K (N - 1) + pellPoly K (N - 2) * (k : K[X])
    IsCycleWithTerminal (polySumSqDigits b)
      ((pellPoly K 2 + pellPoly K 1 * (k : K[X])) * b +
        (pellPoly K (N - 2) + pellPoly K (N - 3) * (k : K[X])))
      (if Even n then
        (pellPoly K n + pellPoly K (n - 1) * (k : K[X])) * b +
          (pellPoly K (n + 1) + pellPoly K n * (k : K[X]))
      else
        (pellPoly K (n + 1) + pellPoly K n * (k : K[X])) * b +
          (pellPoly K n + pellPoly K (n - 1) * (k : K[X]))) := by
  obtain ⟨hb_pos, hdigit⟩ := arithMinusBase_nat_deg h2 (show 1 ≤ n by omega) k
  refine thm_arithpellminus_poly hn (k : K[X]) hb_pos hdigit
    (fun r hr1 _ _ ↦ (arithMinusDigit_nat_ne_and_deg h2 k hr1).1)
    (fun r₁ r₂ hr1 _ hr2 _ _ _ heq ↦ ?_)
  have hdeg := congrArg Polynomial.degree heq
  rw [(arithMinusDigit_nat_ne_and_deg h2 k hr1).2,
    (arithMinusDigit_nat_ne_and_deg h2 k hr2).2] at hdeg
  have hsub : r₁ - 1 = r₂ - 1 := WithBot.coe_inj.mp hdeg
  omega

end

end Papers.arxiv_2310_04439
